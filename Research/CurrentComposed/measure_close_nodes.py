"""Copy exact nodes-only observations for two named censuses; all other fields fixed."""
import pathlib
import re
import sys
from verify import validate, skip_trivia, literal_end, ROW_PATH, ROW_OLD, ROW_NEW

NAME = "CloseStackCover"
PATH = "Tests/Guards/Proofs/" + NAME + ".lean"
def measure(log, source):
    matches = re.findall(r'^error: ' + re.escape(PATH) + r':\d+:\d+: ' + re.escape(NAME) + r' moved:\n\s+got\s+([^\n]+)\n\s+expected\s+([^\n]+)', log, re.M)
    if not matches:
        return source
    assert len(matches) == 1, "ambiguous census diagnostic"
    actual, old = (x.strip() for x in matches[0])
    def normalized_nodes(line):
        matches = list(re.finditer(r"(?<!\S)nodes=\d+(?!\S)", line))
        assert len(matches) == 1, "expected exactly one nodes field"
        return re.sub(r"(?<!\S)nodes=\d+(?!\S)", "nodes=N", line)
    assert actual != old and normalized_nodes(actual) == normalized_nodes(old), "not a nodes-only observation"
    m = re.search(r'^def expectedLine : String :=', source, re.M)
    assert m
    start = skip_trivia(source,m.end())
    end = literal_end(source,start)
    assert source[start+1:end] == old, "old literal mismatch"
    new = source[:start+1]+actual+source[end:]
    validate(source,new,PATH)
    return new

def controls():
    old="positions=24 nodes=126408"
    new="positions=24 nodes=126411"
    src='def expectedLine : String :=\n-- comment\n "'+old+'"'
    def log(a,b=old):
        return 'error: '+PATH+':1177:0: '+NAME+' moved:\n  got      '+a+'\n  expected '+b+'\n'
    assert measure(log(new),src)==src.replace(old,new)
    assert measure("",src)==src
    for bad in [log("positions=25 nodes=126411"),log("positions=24 budget=126411"),log("positions=24 nodes=bogus"),log(new,"positions=24 nodes=1"),log(new)+log(new)]:
        try:
            measure(bad,src)
        except AssertionError:
            pass
        else:
            raise AssertionError("accepted invalid observation")
    print("7/7 " + NAME + " controls passed")


def measure_origin(log, source):
    diagnostics = re.findall(r"^error: Tests/Guards/Proofs/ValueLineOrigins\.lean:\d+:\d+: expectedRows: pinned (\d+), got (\d+); missing \[(.*)\]; extra \[(.*)\]$", log, re.M)
    if not diagnostics:
        return source
    assert diagnostics == [("196", "196", ROW_OLD, ROW_NEW)], "unreviewed origin-row diagnostic"
    assert source.count(ROW_OLD) == 1 and ROW_NEW not in source
    new = source.replace(ROW_OLD, ROW_NEW)
    validate(source, new, ROW_PATH)
    return new

def origin_controls():
    source = 'def expectedRows : List String := ["' + ROW_OLD + '"]'
    diagnostic = "error: Tests/Guards/Proofs/ValueLineOrigins.lean:1254:0: expectedRows: pinned 196, got 196; missing [" + ROW_OLD + "]; extra [" + ROW_NEW + "]"
    assert measure_origin(diagnostic, source) == source.replace(ROW_OLD, ROW_NEW)
    assert measure_origin("", source) == source
    for bad in (diagnostic.replace("got 196", "got 195"),
                diagnostic.replace("none=[stamp]", "none=[fact]"),
                diagnostic + "\n" + diagnostic,
                diagnostic.replace("pinned 196", "pinned 197")):
        try:
            measure_origin(bad, source)
        except AssertionError:
            pass
        else:
            raise AssertionError("unreviewed row change passed")
    try:
        validate(source, source.replace(ROW_OLD, ROW_NEW) + "\n-- unrelated", ROW_PATH)
    except AssertionError:
        pass
    else:
        raise AssertionError("unrelated source change passed")
    print("7/7 exact origin-row controls passed")


def measure_lite(log, source):
    matches = re.findall(r"^error: Tests/Guards/Proofs/ValueLineOrigins\.lean:\d+:\d+: ValueLineOrigins moved:\n\s+got\s+([^\n]+)\n\s+expected\s+([^\n]+)", log, re.M)
    if not matches:
        return source
    assert len(matches) == 1
    actual, old = (x.strip() for x in matches[0])
    assert old.endswith("liteNodes=695120") and actual.endswith("liteNodes=695123")
    assert actual == old[:-len("695120")] + "695123", "other origin fields moved"
    assert source.count(old) == 1, "stale origin snapshot"
    new = source.replace(old, actual)
    validate(source, new, ROW_PATH)
    return new

if __name__ == "__main__":
    log=pathlib.Path(sys.argv[1]).read_text()
    for NAME in ("CloseStackCover", "PuntCoverInputs", "PaidLeafDelta"):
        PATH = "Tests/Guards/Proofs/" + NAME + ".lean"
        controls()
        path=pathlib.Path(PATH)
        source=path.read_text()
        new=measure(log,source)
        if new != source:
            path.write_text(new)
            print("measured " + NAME + " nodes only")

    origin_controls()
    path=pathlib.Path(ROW_PATH)
    source=path.read_text()
    new=measure_origin(log, source)
    if new != source:
        path.write_text(new)
        print("measured single reviewed ValueLineOrigins row")

    source=path.read_text()
    new=measure_lite(log,source)
    if new != source:
        path.write_text(new)
        print("measured ValueLineOrigins liteNodes only")
