"""Run the Lean benchmark obligations in isolated processes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def relevant_definitions(name, definitions):
    seen = {name}
    pending = [name]
    rules = []
    while pending:
        for symbol in re.findall(r"[A-Za-z]\w*", definitions[pending.pop()]):
            if symbol in definitions and symbol not in seen:
                seen.add(symbol)
                rules.append(symbol)
                pending.append(symbol)
    return ", ".join(rules)


def tip_cases(selection):
    cases = {}
    for path in sorted((ROOT / "LithiumBench/TIP").glob("*.lean")):
        for block in path.read_text().split("-- TIP ")[1:]:
            key, body = block.split("\n", 1)
            encoding = "definitions" if "\ndef v" in body else "equations"
            if selection == "all" or selection == encoding:
                cases[key] = body
    return cases


def tip_source(body, mode, depth, effort):
    namespace = body.splitlines()[0].split()[1]
    prefix = "set_option linter.all false\nset_option maxHeartbeats 600000\n"
    goal = f"{namespace}.problem"
    if mode == "lithium":
        return ("import LithiumBench.Probe\n" + prefix + body +
                f"set_option inox.timeout 2\n#bounded_counterexample {depth} in {goal}\n")
    rules = ", ".join(re.findall(r"^def (v\w+) ", body, re.M))
    if mode == "waterfall":
        imports = "import waterfall\n"
        proof = f"waterfall (effort := {effort}) [{rules}]"
    else:
        imports = "import Lithium.Horn\n"
        # Try the visible data binders. Lean checks that each is an actual
        # induction variable and that the suggested proof closes the goal.
        statement = body.split("def problem : Prop := ")[1]
        xs = list(dict.fromkeys(re.findall(r"\((v\w+) : ", statement)))
        if not xs:
            return None
        proof = "intros\n  expose_names\n  first" + "".join(
            f"\n  | lithium_horn? {x} [{rules}]" for x in xs)
    return (imports + prefix + body + f"namespace {namespace}\n"
            f"theorem benchmark : problem := by\n  unfold problem\n  {proof}\n"
            f"#print axioms benchmark\nend {namespace}\n")


def run(name, mode, timeout, depth, effort, definitions):
    if "/" in name:
        source = tip_source(definitions[name], mode, depth, effort)
        if source is None:
            return name, mode, "no induction variable", ""
    elif mode == "waterfall":
        rules = relevant_definitions(name, definitions)
        source = ("import LithiumBench\nimport waterfall\nopen LithiumBench\n"
                  + f"theorem benchmark : {name} := by\n"
                    f"  unfold {name}\n  waterfall (effort := {effort}) [{rules}]\n"
                    "#print axioms benchmark\n")
    else:
        source = ("import LithiumBench.Probe\nopen LithiumBench\nset_option inox.timeout 2\n"
                  f"#bounded_counterexample {depth} in {name}\n")
    with tempfile.TemporaryDirectory(prefix="lithium-bench-") as directory:
        path = Path(directory) / "Benchmark.lean"
        path.write_text(source)
        try:
            result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        except subprocess.TimeoutExpired:
            return name, mode, "process timeout", ""
    if result.returncode:
        if mode == "waterfall" and "waterfall exhausted" in result.stdout:
            status = "open"
        elif "ambient resource limit" in result.stdout or "maximum number of heartbeats" in result.stdout:
            status = "resource limit"
        else:
            status = "error"
    elif mode in ("waterfall", "horn"):
        status = "proof" if "sorryAx" not in result.stdout else "incomplete"
    else:
        status = next((status for status in ("confirmed", "unconfirmed", "no model", "unknown")
                       if re.search(rf"^(?:.*info: )?{status}\b", result.stdout, re.M)), "error")
    return name, mode, status, result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("lithium", "waterfall", "both", "horn"), default="lithium")
    parser.add_argument("--tip", choices=("definitions", "equations", "all"))
    parser.add_argument("--depth", type=int, default=12)
    parser.add_argument("--effort", type=int, default=1000)
    parser.add_argument("--timeout", type=int, default=15)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--logs", type=Path)
    parser.add_argument("cases", nargs="*")
    args = parser.parse_args()
    if min(args.jobs, args.timeout, args.effort) < 1 or args.depth < 0:
        parser.error("expected positive budgets and a nonnegative depth")
    source = (ROOT / "LithiumBench/Problems.lean").read_text()
    definitions = dict(re.findall(r"^def (\w+)(.*?)(?=^def |^end |\Z)", source, re.M | re.S))
    names = re.findall(r"^def (\w+) : Prop :=", source, re.M)
    if args.tip:
        definitions = tip_cases(args.tip)
        names = sorted(definitions)
    elif args.mode == "horn":
        parser.error("automatic Horn attempts require --tip definitions")
    elif not args.cases:
        names = [n for n in names if n not in ("fibonacciShift", "sequencePolynomial")]
    if unknown := set(args.cases) - set(names):
        parser.error(f"unknown cases: {', '.join(sorted(unknown))}")
    modes = ("lithium", "waterfall") if args.mode == "both" else (args.mode,)
    targets = [(name, mode) for name in args.cases or names for mode in modes]
    if args.logs:
        args.logs.mkdir(parents=True, exist_ok=True)
    print("case\tmode\tstatus", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        for name, mode, status, output in pool.map(
                lambda target: run(*target, args.timeout, args.depth, args.effort, definitions), targets):
            print(f"{name}\t{mode}\t{status}", flush=True)
            if args.logs:
                (args.logs / f"{name.replace('/', '__')}-{mode}.log").write_text(output)


if __name__ == "__main__":
    main()
