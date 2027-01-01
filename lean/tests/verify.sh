#!/bin/sh
# Test the source checks in disposable copies. Does not invoke Lean or use the network.
set -eu
cd "$(dirname "$0")/.."
exec python3 - <<'PY'
from pathlib import Path
import shutil
import subprocess
import tempfile

with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    for name in ("verify.sh", "Challenge.lean", "Solution.lean", "comparator.json"):
        shutil.copy2(name, root / name)
    shutil.copytree("Proof", root / "Proof")
    command = ["./verify.sh", "--scan-only"]
    subprocess.run(command, cwd=root, check=True)

    def rejected(name, old, new, diagnostic):
        file = root / name
        source = file.read_text(encoding="utf-8")
        if old not in source:
            raise SystemExit(f"Obsolete test fixture in {name}")
        file.write_text(source.replace(old, new, 1), encoding="utf-8")
        test = subprocess.run(command, cwd=root, capture_output=True, encoding="utf-8")
        file.write_text(source, encoding="utf-8")
        if test.returncode != 1 or diagnostic not in test.stderr:
            raise SystemExit(f"Unexpected result for {name}: {test.stderr}")

    rejected("Solution.lean", "public import Proof.Lifetime",
             "public import Proof.Lifetime\naxiom untrusted : False", "unexpected source text")
    rejected("Challenge.lean", "theorem theorem15 ", "theorem replaced ",
             "do not match comparator.json")
    rejected("Challenge.lean", "  sorry", "  sorry\n  sorry", "number of placeholders")
    rejected("Proof/Definitions.lean", "def NormData", "def OtherData",
             "definition block differs")
    rejected("comparator.json", "Quot.sound", "extraAxiom", "Unexpected modules")
    print("All five negative tests passed.")
PY
