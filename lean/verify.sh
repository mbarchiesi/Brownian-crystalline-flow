#!/bin/sh
# Usage: ./verify.sh [--scan-only]
# Building Lean files can run code. Only build a checkout you trust.
set -eu
cd "$(dirname "$0")"
exec python3 - "$@" <<'PY'
import json
from pathlib import Path
import re
import subprocess
import sys

if sys.argv[1:] not in ([], ["--scan-only"]):
    sys.exit("usage: ./verify.sh [--scan-only]")

targets = ["BCF.theorem11", "BCF.theorem12Family", "BCF.theorem13",
           "BCF.theorem14", "BCF.theorem15"]
axioms = ["Classical.choice", "Quot.sound", "propext"]
config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
if (config["challenge_module"] != "Challenge" or config["solution_module"] != "Solution"
        or config["theorem_names"] != targets or config.get("definition_names", [])
        or sorted(config["permitted_axioms"]) != axioms):
    sys.exit("Unexpected modules, targets, definition holes or axiom list in comparator.json")

# This conservative text check includes comments. Only the five compared theorem
# bodies may be placeholders. Their definitions must match the solution verbatim.
challenge = Path("Challenge.lean").read_text(encoding="utf-8")
definitions = Path("Proof/Definitions.lean").read_text(encoding="utf-8")
if not challenge.startswith(definitions):
    sys.exit("The definition block differs between Challenge and Proof.Definitions")
if challenge.count("sorry") != len(targets):
    sys.exit("Unexpected number of placeholders in Challenge.lean")
parts = re.split(r"^theorem (\w+) ", challenge, flags=re.MULTILINE)
if ["BCF." + name for name in parts[1::2]] != targets:
    sys.exit("The five Challenge theorems do not match comparator.json")
for name, body in zip(targets, parts[2::2]):
    if body.count(":= by\n  sorry\n") != 1:
        sys.exit(f"Expected exactly one theorem placeholder in {name}")
forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|"
                       r"implemented_by|extern|opaque|set_option)\b")
for path in sorted([*Path(".").glob("*.lean"), *Path("Proof").rglob("*.lean")]):
    source = path.read_text(encoding="utf-8")
    if path == Path("Challenge.lean"):
        source = source.replace(":= by\n  sorry\n", ":= by\n\n")
    for number, line in enumerate(source.splitlines(), 1):
        if line == "set_option autoImplicit false":
            continue
        if forbidden.search(line):
            sys.exit(f"{path}:{number}: unexpected source text: {line.strip()}")
print("Source check passed for all five targets.", flush=True)
if sys.argv[1:]:
    sys.exit(0)

subprocess.run(["lake", "build", "Challenge", "Solution"], check=True)
commands = "import Solution\n" + "".join(f"#print axioms {n}\n" for n in targets)
result = subprocess.run(["lake", "env", "lean", "--stdin"], input=commands,
                        encoding="utf-8", stdout=subprocess.PIPE)
print(result.stdout, end="")
result.check_returncode()
for name in targets:
    pattern = rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]$"
    reports = re.findall(pattern, result.stdout, flags=re.MULTILINE)
    if len(reports) != 1 or sorted(a.strip() for a in reports[0].split(",")) != axioms:
        sys.exit(f"Missing or unexpected axiom report for {name}")
print("All five theorems use exactly propext, Classical.choice and Quot.sound.")
PY
