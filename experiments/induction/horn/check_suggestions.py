"""Check native discovery, saved-model replay and standalone source replay."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
EXAMPLE = Path(__file__).with_name("Discover.lean")


def check(directory, source):
    path = directory / "Example.lean"
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
    result = subprocess.run(["lean", str(path)], cwd=directory, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    if result.returncode or "sorryAx" in result.stdout:
        raise RuntimeError(result.stdout)
    return result.stdout


def main():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        # Elan resolves the toolchain from the subprocess working directory.
        (directory / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        (directory / ".lake").mkdir()
        src = EXAMPLE.read_text().replace("lithium_horn ", "lithium_horn? ")
        src = src.replace("namespace HornExamples",
                          "set_option lithium.horn.unroll 0\nnamespace HornExamples")
        attempts = src.count("lithium_horn? ")
        first = check(directory, src)
        traced = src.replace("namespace HornExamples",
                             "set_option lithium.horn.trace true\nnamespace HornExamples")
        replay = check(directory, traced)
        if first.count("Try this:") != attempts or replay.count("Replayed saved invariant") != attempts:
            raise RuntimeError(replay)
        print(f"{attempts} checked suggestions replayed from cache")
        # Check an editor replacement in isolation without importing Lithium.
        fuel = src[src.index("def fuel"):src.index("-- Both guards")]
        output = check(directory, "import Lithium.Horn\n" + fuel)
        suggestion = output.split("Try this:\n  [apply] ")[1].rstrip()
        standalone = fuel.replace("lithium_horn? n [fuel]", suggestion)
        check(directory, standalone + "\n#print axioms fuelCap\n")
        print("Standalone fuel proof passed")
        # A well-formed but false saved predicate cannot close the theorem.
        for path in (directory / ".lake/lithium-horn").glob("*.smt2"):
            path.write_text("sat ((define-fun summary ((x Int) (y Int)) Bool false))")
        retry = check(directory, traced)
        if "Horn query" not in retry or retry.count("Try this:") != attempts:
            raise RuntimeError(retry)
        print("Rejected stale candidates and recovered")


if __name__ == "__main__":
    main()
