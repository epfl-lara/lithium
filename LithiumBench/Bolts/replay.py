"""Replace the Bolts discovery calls by their suggestions and check with Lean alone."""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / ".lake" / "bolts"


def check(path):
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or "sorry" in result.stdout:
        raise SystemExit(result.stdout)
    return result.stdout


def replay(path):
    output = check(path)
    scripts = re.findall(r"^Try this:\n  \[apply\] (.*(?:\n +.*)*)", output, re.M)
    source = path.read_text().replace("import Lithium.Discover", "import Lean")
    source = re.sub(r"^set_option lithium\.horn\..*\n", "", source, flags=re.M)
    calls = re.compile(r"^  lithium\?.*$", re.M)
    if not scripts or len(scripts) != len(calls.findall(source)):
        raise SystemExit(f"Missing or extra suggestions for {path}\n{output}")
    replacements = iter(scripts)
    standalone = calls.sub(lambda _: "  " + next(replacements), source)
    destination = OUT / path.name
    destination.write_text(standalone)
    check(destination)
    print(f"Replayed {len(scripts)} proofs in {destination.relative_to(ROOT)}")


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    for name in ("Compiler.lean", "Trees.lean"):
        replay(HERE / name)
