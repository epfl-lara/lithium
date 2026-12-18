"""Check discovery, saved-model replay and standalone Lean source replay."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
EXAMPLE = Path(__file__).with_name("Discover.lean")


def check(directory, source, offline):
    path = directory / "Example.lean"
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
    if offline:
        env["ELDARICA_JAR"] = str(directory / "missing.jar")
        source = source.replace("import Lithium.Horn\n",
                                'import Lithium.Horn\nset_option inox.cmd "missing-inox"\n')
        # All imports must precede options.
        source = source.replace('set_option inox.cmd "missing-inox"\nimport LithiumBench',
                                'import LithiumBench\nset_option inox.cmd "missing-inox"')
        path.write_text(source)
    result = subprocess.run(["lean", str(path)], cwd=directory, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    if result.returncode or "sorryAx" in result.stdout:
        raise RuntimeError(result.stdout)
    return result.stdout


def main():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / ".lake").mkdir()
        src = EXAMPLE.read_text().replace("lithium_horn ", "lithium_horn? ")
        src = src.replace("namespace HornExamples", "set_option linter.unusedSimpArgs false\nnamespace HornExamples")
        attempts = src.count("lithium_horn? ")
        first = check(directory, src, False)
        # The full-system budget example can replace the first model for this key.
        replay = check(directory, src, True)
        if first.count("Try this:") != attempts or replay.count("Try this:") != attempts:
            raise RuntimeError(replay)
        print(f"{attempts} checked suggestions replayed with solvers disabled")
        # Recreate one editor replacement and check it without importing Lithium.
        fuel = src[src.index("def fuel"):src.index("-- Both guards")]
        suggestion = replay.split("Try this:\n  [apply] ")[2].split("\nTry this:")[0].rstrip()
        standalone = fuel.replace("lithium_horn? n [fuel]", suggestion)
        check(directory, standalone + "\n#print axioms fuelCap\n", True)
        print("Standalone fuel proof passed")


if __name__ == "__main__":
    main()
