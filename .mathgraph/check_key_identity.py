"""Measure key identity through the selected Python bindings and native library."""
import json
import sys
from pathlib import Path

import l4yaml


def read_pair(document, first, second):
    mapping = l4yaml.load(document)
    return [mapping[first].as_str(), mapping[second].as_str()]


control = read_pair('"a": prefix\n"ab": suffix', "a", "ab")
key = json.loads(Path(sys.argv[2]).read_text())["key"]
quoted_key = json.dumps(key).replace(r"\u0000", r"\0")
observed = read_pair(f'"a": prefix\n{quoted_key}: suffix', "a", key)
expected = ["prefix", "suffix"]
outcome = "UNKNOWN" if control != expected else "PASS" if observed == expected else "FAIL"
print(json.dumps({"control": control, "observed": observed, "outcome": outcome}))
if outcome != sys.argv[1]:
    raise SystemExit(1)
