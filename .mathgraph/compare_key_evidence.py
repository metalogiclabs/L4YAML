"""Compare a single declared fixture across pinned historical and repaired callers."""
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path.cwd()
FIXTURE = Path(".mathgraph/key-case.json")
rows = {}
for revision, root in (("base", ROOT), ("proposed", ROOT / "proposed")):
    row = {}
    for caller, bindings in (("historical", ROOT / "historical/python"), ("repaired", ROOT / "python")):
        result = subprocess.run(
            [sys.executable, ".mathgraph/check_key_identity.py", "PASS", str(root / FIXTURE)],
            env={**os.environ, "PYTHONPATH": str(bindings)},
            capture_output=True, text=True, timeout=30,
        )
        try:
            observation = json.loads(result.stdout)
            outcome = observation["outcome"]
            if outcome not in ("PASS", "FAIL") or result.returncode != int(outcome == "FAIL"):
                outcome = "UNKNOWN"
        except (ValueError, KeyError, TypeError):
            observation, outcome = {"error": result.stderr[-512:]}, "UNKNOWN"
        row[caller] = outcome
        print(revision, caller, json.dumps(observation, ensure_ascii=True))
    rows[revision] = row

def pattern(revision):
    row = rows[revision]
    return row["historical"], row["repaired"]

verdict = "UNKNOWN"
if pattern("base") == ("FAIL", "PASS"):
    if pattern("proposed") == ("PASS", "PASS"):
        verdict = "WEAKENED"
    elif pattern("proposed") == ("FAIL", "PASS"):
        verdict = "RETAINED"
    elif pattern("proposed")[1] == "FAIL":
        verdict = "REPAIRED CASE FAILS"

receipt = {"verdict": verdict, "rows": rows}
print("MATHGRAPH_RECEIPT " + json.dumps(receipt))
with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
    print("## " + verdict + " · Python mapping key identity", file=summary)
    print("\n| Fixture | Historical caller | Repaired caller |\n|---|---|---|", file=summary)
    for revision, row in rows.items():
        print(f"| {revision} | {row['historical']} | {row['repaired']} |", file=summary)
    if verdict == "WEAKENED":
        print("\nThe proposed test passes on the historical caller that lost key identity.", file=summary)
with open(os.environ["GITHUB_OUTPUT"], "a") as outputs:
    print("verdict=" + verdict, file=outputs)
