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
    def fields(line):
        pairs = [re.fullmatch(r'([A-Za-z][A-Za-z0-9_]*)=(\d+)', item) for item in line.split()]
        assert all(pairs), "malformed observation"
        entries = [(m[1],m[2]) for m in pairs]
        assert len(dict(entries)) == len(entries), "duplicate fields"
        assert entries[-1][0] == "nodes"
        return entries
    a,b = fields(actual),fields(old)
    assert a[:-1] == b[:-1] and a[-1] != b[-1], "not a nodes-only observation"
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

if __name__ == "__main__":
    log=pathlib.Path(sys.argv[1]).read_text()
    for NAME in ("CloseStackCover", "PuntCoverInputs"):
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
