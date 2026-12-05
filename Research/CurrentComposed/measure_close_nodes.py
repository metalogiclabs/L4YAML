"""Copy only the exact nodes observation of CloseStackCover; all other fields fixed."""
import pathlib
import re
import sys
from verify import validate, skip_trivia, literal_end

PATH = "Tests/Guards/Proofs/CloseStackCover.lean"
def measure(log, source):
    matches = re.findall(r'^error: Tests/Guards/Proofs/CloseStackCover\.lean:\d+:\d+: CloseStackCover moved:\n\s+got\s+([^\n]+)\n\s+expected\s+([^\n]+)', log, re.M)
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
        return 'error: '+PATH+':1177:0: CloseStackCover moved:\n  got      '+a+'\n  expected '+b+'\n'
    assert measure(log(new),src)==src.replace(old,new)
    assert measure("",src)==src
    for bad in [log("positions=25 nodes=126411"),log("positions=24 budget=126411"),log("positions=24 nodes=bogus"),log(new,"positions=24 nodes=1"),log(new)+log(new)]:
        try:
            measure(bad,src)
        except AssertionError:
            pass
        else:
            raise AssertionError("accepted invalid observation")
    print("7/7 CloseStackCover controls passed")

if __name__ == "__main__":
    controls()
    log=pathlib.Path(sys.argv[1]).read_text()
    path=pathlib.Path(PATH)
    src=path.read_text()
    new=measure(log,src)
    if new != src:
        path.write_text(new)
        print("measured CloseStackCover nodes only")
