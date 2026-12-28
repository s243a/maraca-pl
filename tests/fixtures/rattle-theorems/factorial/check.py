"""Check the archived inputs and Maraca syntax only. Never invoke Rattle."""
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CASES = ("final_suite", "checked_base", "checked_false")
PARTS = ("BUILD.bazel", "src/lib.rt", "specs/Lib.antt", "proofs/Lib.antt")


def check():
    files = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))["files"]
    paths = ["reference/Lib.antt", "reference/factorial.pl"]
    paths.extend(f"{case}/{part}" for case in CASES for part in PARTS)
    if set(paths) != set(files):
        raise SystemExit("Incomplete or unexpected fixture inventory in manifest")
    for name in paths:
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != files[name]:
            raise SystemExit(f"SHA-256 mismatch in {name}")

    # The false control changes only the numeral in the consumer's type.
    for part in PARTS:
        expected = (HERE / "checked_base" / part).read_bytes()
        if part == "proofs/Lib.antt":
            if expected.count(b"pos 1") != 1:
                raise SystemExit("Expected one base conclusion with pos 1")
            expected = expected.replace(b"pos 1", b"pos 2")
        if (HERE / "checked_false" / part).read_bytes() != expected:
            raise SystemExit(f"Controls differ unexpectedly in {part}")

    for name in paths:
        if not name.endswith((".rt", ".antt")):
            continue
        script = "maraca_check.pl" if name.endswith(".rt") else "antt_check.pl"
        cmd = ["swipl", str(ROOT / "scripts" / script), str(HERE / name)]
        result = subprocess.run(cmd, stdout=subprocess.PIPE, text=True)
        # A partial check may also exit 0.
        if result.returncode or result.stdout.strip().split(maxsplit=1) != ["ok", str(HERE / name)]:
            raise SystemExit(f"Syntax check failed for {name}: {result.stdout}")
    print("14 input hashes, paired controls and 10 syntax checks passed.")
    print("No theorem checks ran. checked_false is expected to fail in Rattle.")


if __name__ == "__main__":
    check()
