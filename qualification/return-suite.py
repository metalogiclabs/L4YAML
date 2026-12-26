"""Feed exactly the repository guard generator's inputs to the scalar replay."""
import json
from pathlib import Path
import runpy

guard = runpy.run_path("gen-suite-guards.py")
cases = [
    (f"{file.stem}-{index}", guard["unescape_test_yaml"](case.yaml))
    for file in sorted(Path("yaml-test-suite/src").glob("*.yaml"))
    for index, case in enumerate(guard["parse_test_file"](file.stem, file.read_text()))
]
print(json.dumps(sorted(cases, key=lambda pair: len(pair[1])), ensure_ascii=False))
