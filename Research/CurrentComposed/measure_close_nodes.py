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
    # Native PR384 profile: semantic fields match the fully qualified combined source.
    reviewed_old = "positions=52 packaged=7 packConsts=[ImplicitKeyPack,PropsKeyPack] rows=195 ctorRows=104 paramRows=91 packagedRows=29 punt=4 stamp=38 built=153 origins=70 originRows=35 route=12 frames=29 tail=15 other=0 concl=8 invariant=6 heldOrigins=15 allHeld=2 someHeld=122 noneHeld=13 unbornRows=0 relayedPunt=0 relayedStamp=10 relayedAbsurd=6 relayedFact=0 deadRows=0 unbornPos=0 rounds=4 follows=399 lets=760 lapps=1235 alts=5692 nodes=14441 liteNodes=695438"
    reviewed_384 = "positions=52 packaged=7 packConsts=[ImplicitKeyPack,PropsKeyPack] rows=196 ctorRows=104 paramRows=92 packagedRows=29 punt=4 stamp=36 built=156 origins=70 originRows=35 route=12 frames=29 tail=15 other=0 concl=8 invariant=6 heldOrigins=14 allHeld=2 someHeld=123 noneHeld=13 unbornRows=0 relayedPunt=0 relayedStamp=10 relayedAbsurd=8 relayedFact=0 deadRows=0 unbornPos=0 rounds=4 follows=403 lets=769 lapps=1231 alts=5686 nodes=14558 liteNodes=695035"
    if old == reviewed_old and actual == reviewed_384:
        assert source.count(old) == 1, "stale reviewed origin snapshot"
        new = source.replace(old, actual)
        validate(source, new, ROW_PATH)
        return new
    if old.endswith("liteNodes=695120"):
        assert actual == old[:-len("695120")] + "695123", "other origin fields moved"
    else:
        old_tail = "follows=399 lets=760 lapps=1235 alts=5692 nodes=14441 liteNodes=695438"
        new_tail = "follows=398 lets=760 lapps=1236 alts=5691 nodes=14465 liteNodes=695523"
        assert old.endswith(old_tail), "unreviewed origin shape"
        assert actual == old[:-len(old_tail)] + new_tail, "other origin fields moved"
    assert source.count(old) == 1, "stale origin snapshot"
    new = source.replace(old, actual)
    validate(source, new, ROW_PATH)
    return new


def measure_commented_pin(log, source, module="HypothesisReaderCensus"):
    configs = {
        "HypothesisReaderCensus": ("the MODULE CENSUS moved.", "expectedModuleTally"),
        "PremiseNecessityCensus": ("the PEELED module census moved.", "expectedModuleTallyP"),
    }
    title, pin = configs[module]
    path = "Tests/Guards/Proofs/" + module + ".lean"
    pattern = r"^error: " + re.escape(path) + r":\d+:\d+: " + re.escape(title) + r"\nexpected:\s*([^\n]+)\ngot:\s*([^\n]+)\n"
    matches = list(re.finditer(pattern, log, re.M))
    if not matches:
        return source, log
    assert len(matches) == 1, "ambiguous module census diagnostic"
    match = matches[0]
    old, actual = (x.strip() for x in match.groups())
    def fields(text):
        items = [re.fullmatch(r"([A-Za-z][A-Za-z0-9_]*)=(\d+)", x) for x in text.split()]
        assert all(items), "malformed module census observation"
        result = [(x[1], x[2]) for x in items]
        assert len(dict(result)) == len(result), "duplicate module census field"
        return result
    before, after = fields(old), fields(actual)
    assert [x[0] for x in before] == [x[0] for x in after], "module field set changed"
    header = re.search(r"^def " + pin + r" : String :=", source, re.M)
    assert header
    start = skip_trivia(source, header.end())
    end = literal_end(source, start)
    body = source[start+1:end]
    runtime = lambda text: re.sub(r"\\\r?\n[ \t]*", "", text)
    assert runtime(body) == old, "module census source is stale"
    values = dict(after)
    new_body = re.sub(r"([A-Za-z][A-Za-z0-9_]*)=(\d+)",
                      lambda m: m[1] + "=" + values[m[1]], body)
    assert runtime(new_body) == actual
    new = source[:start+1] + new_body + source[end:]
    validate(source, new, path)
    return new, log[:match.start()] + log[match.end():]

def commented_controls():
    src = 'def expectedModuleTally : String :=\n-- a quoted "comment"\n "constants=1 \\\nREAD=2"\n'
    def diagnostic(actual="constants=3 READ=4", old="constants=1 READ=2"):
        return "error: Tests/Guards/Proofs/HypothesisReaderCensus.lean:702:0: the MODULE CENSUS moved.\nexpected: "+old+"\ngot: "+actual+"\n"
    new, filtered = measure_commented_pin(diagnostic(), src)
    assert new == src.replace("constants=1", "constants=3").replace("READ=2", "READ=4")
    assert filtered == ""
    assert measure_commented_pin("", src) == (src, "")
    for bad, source in [(diagnostic("constants=3 budget=4"), src),
                        (diagnostic("constants=no READ=4"), src),
                        (diagnostic()+diagnostic(), src),
                        (diagnostic(), src.replace("constants=1", "constants=9"))]:
        try:
            measure_commented_pin(bad, source)
        except AssertionError:
            pass
        else:
            raise AssertionError("invalid module census update accepted")
    assert new.count('"') == src.count('"')
    print("7/7 commented module-pin controls passed")

def measure_per_function(log, source):
    title = r"^error: Tests/Guards/Proofs/DispatchPrice\.lean:\d+:\d+: the per-function reading moved:\n  got      ([^\n]+)\n  expected ([^\n]+)\n"
    matches = list(re.finditer(title, log, re.M))
    if not matches:
        return source, log
    assert len(matches) == 1
    match = matches[0]
    old = '[scanNextToken_dispatchContent decls=198 chain=1, scanNextToken_preprocess decls=263 chain=4]'
    new = old.replace('decls=263', 'decls=264')
    assert match[1] == new and match[2] == old, 'unexpected per-function observation'
    row_old = '"scanNextToken_preprocess decls=263 chain=4"'
    row_new = '"scanNextToken_preprocess decls=264 chain=4"'
    assert source.count(row_old) == 1 and row_new not in source
    changed = source.replace(row_old, row_new)
    validate(source, changed, 'Tests/Guards/Proofs/DispatchPrice.lean')
    return changed, log[:match.start()] + log[match.end():]

def measure_carrier_mentions(log, source):
    pattern = r"^error: Tests/Guards/Proofs/CarrierArmPrice\.lean:\d+:\d+: the carrier's price moved:\n  got      ([^\n]+)\n  expected ([^\n]+)\n"
    matches = list(re.finditer(pattern, log, re.M))
    if not matches:
        return source, log
    assert len(matches) == 1
    match = matches[0]
    actual, old = match[1], match[2]
    assert old.count('mentions=49') == 1 and actual == old.replace('mentions=49', 'mentions=48')
    assert source.count('"' + old + '"') == 1
    new = source.replace('"' + old + '"', '"' + actual + '"')
    validate(source, new, 'Tests/Guards/Proofs/CarrierArmPrice.lean')
    return new, log[:match.start()] + log[match.end():]

if __name__ == "__main__":
    if sys.argv[1] == "--commented":
        commented_controls()
        log = pathlib.Path(sys.argv[2]).read_text()
        for module in ("HypothesisReaderCensus", "PremiseNecessityCensus"):
            path = pathlib.Path("Tests/Guards/Proofs/" + module + ".lean")
            old = path.read_text()
            new, log = measure_commented_pin(log, old, module)
            if new != old:
                path.write_text(new)
                print("measured " + module + "; comments and literal layout preserved")
        path = pathlib.Path('Tests/Guards/Proofs/DispatchPrice.lean')
        old = path.read_text()
        new, log = measure_per_function(log, old)
        if new != old:
            path.write_text(new)
            print('measured exact preprocess declaration count 263 -> 264; chains unchanged')
        path = pathlib.Path('Tests/Guards/Proofs/CarrierArmPrice.lean')
        old = path.read_text()
        new, log = measure_carrier_mentions(log, old)
        if new != old:
            path.write_text(new)
            print('measured carrier mentions 49 -> 48; all other fields unchanged')
        pathlib.Path(sys.argv[3]).write_text(log)
        sys.exit(0)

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
        print("measured exact reviewed ValueLineOrigins syntax counts")

