"""Compare exact ordered signed lines per file; do not normalize whitespace."""
import pathlib
import re
import sys

ALLOWED = {
    b"DOCS.md",
    b"L4YAML/Proofs/Serialization/TraceOf/StreamBridge.lean",
    b"Scripts/Docs/ClosureLog.lean",
    b"Tests/AdversarialInstantiation.lean",
}
def edits(data):
    result = {}
    path = None
    hunk = False
    for line in data.splitlines(keepends=True):
        if line.startswith(b"diff --git "):
            m = re.fullmatch(rb"diff --git a/(\S+) b/(\S+)\n",line)
            assert m and m[1] == m[2] and m[1] in ALLOWED
            path = m[1]
            assert path not in result
            result[path] = []
            hunk = False
        elif line.startswith(b"@@ "):
            assert path is not None
            hunk = True
        elif hunk and line[:1] in (b"+",b"-",b"\\"):
            result[path].append(line)
        elif hunk:
            assert line.startswith(b" "), line
        else:
            assert line.startswith((b"index ",b"--- a/",b"+++ b/")), line
    return result

def compare(a,b):
    x,y=edits(a),edits(b)
    assert set(x)==set(y)==ALLOWED, "owner path set mismatch"
    for p in sorted(x):
        assert x[p] and x[p]==y[p], "owner edit mismatch: "+p.decode()
        print(p.decode(),len(x[p]),"exact signed lines")

if __name__=="__main__":
    a,b=(pathlib.Path(x).read_bytes() for x in sys.argv[1:])
    compare(a,b)
    # Exercise negative controls against the real patches, not synthetic alone.
    for bad in (b.replace(b"+",b"-",1), b+b, b.replace(b"diff --git a/DOCS.md",b"diff --git a/OTHER.md",1)):
        try:
            compare(a,bad)
        except AssertionError:
            pass
        else:
            raise AssertionError("invalid owner patch passed")
    print("Exact edit comparison and three negative controls passed")
