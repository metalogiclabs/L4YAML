"""Measure key identity through the selected Python bindings and native library."""
import json
import sys

import l4yaml


def read_pair(document, first, second):
    mapping = l4yaml.load(document)
    return [mapping[first].as_str(), mapping[second].as_str()]


control = read_pair('"a": prefix\n"ab": suffix', "a", "ab")
observed = read_pair('"a": prefix\n"a\\0b": suffix', "a", "a\x00b")
expected = ["prefix", "suffix"]
outcome = "UNKNOWN" if control != expected else "PASS" if observed == expected else "FAIL"
print(json.dumps({"control": control, "observed": observed, "outcome": outcome}))
if outcome != sys.argv[1]:
    raise SystemExit(1)
