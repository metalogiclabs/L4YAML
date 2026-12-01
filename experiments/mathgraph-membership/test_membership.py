"""Native membership controls for the isolated MathGraph experiment."""
import json
import os
from pathlib import Path

import pytest
import l4yaml
import l4yaml.types
from l4yaml import _ffi


def test_runtime_identity():
    root = Path(os.environ["MATHGRAPH_SOURCE_ROOT"]).resolve()
    expected_library = Path(os.environ["L4YAML_LIB"]).resolve()
    actual_library = Path(_ffi.get_lib()._name).resolve()
    package = Path(l4yaml.__file__).resolve()
    types = Path(l4yaml.types.__file__).resolve()
    assert package == root / "python/l4yaml/__init__.py"
    assert types == root / "python/l4yaml/types.py"
    assert expected_library.is_file()
    assert actual_library == expected_library
    print("MATHGRAPH_RUNTIME " + json.dumps({
        "package": str(package),
        "types": str(types),
        "library": str(actual_library),
    }, sort_keys=True))


@pytest.mark.parametrize(
    "document,query,expected",
    [
        ('"a": prefix\n"a\\0b": suffix', "a\x00b", True),
        ('"a": prefix\n"a\\0b": suffix', "a\x00c", False),
        ('"a\\0b": suffix', "a\x00b", True),
        ('"a": prefix\n"a\\0b": suffix', "missing", False),
    ],
    ids=[
        "present-nul-prefix-present",
        "absent-nul-prefix-present",
        "present-nul-prefix-absent",
        "ordinary-missing",
    ],
)
def test_membership(document, query, expected):
    value = l4yaml.load(document)
    observed = query in value
    try:
        lookup = value[query].as_str()
    except KeyError:
        lookup = None
    print("MATHGRAPH_CASE " + json.dumps({
        "keys": value.keys(),
        "query": query,
        "expected": expected,
        "observed": observed,
        "lookup": lookup,
    }, sort_keys=True))
    assert observed is expected, (
        f"MEMBERSHIP query={query!r}: expected {expected}, observed {observed}"
    )

