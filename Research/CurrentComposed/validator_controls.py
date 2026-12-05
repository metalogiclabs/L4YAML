import importlib.util
import pathlib
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('receipt_validator', here/'verify.py')
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
fn = 'Tests/Guards/Proofs/ProducerDerivation.lean'
source = subprocess.check_output(['git', '-C', sys.argv[1] if len(sys.argv)>1 else '/tmp/l4-all-current-3a3e', 'show', 'HEAD:'+fn], text=True)
old = 'corrHyp=646 streamConcl=92 both=45 free=0 pairConcl=1 held=3 pairAny=8'
new = 'corrHyp=645 streamConcl=91 both=44 free=0 pairConcl=1 held=3 pairAny=8'
if source.count(old) == 0:
    assert source.count(new) == 1, 'unrecognized producer census fixture'
    old, new = new, old
assert source.count(old) == 1
v.validate(source, source.replace(old, new), fn)
count = 1
for label, a, b, allowed in [
    ('colon population', 'def expectedRoots : String := "capstone:28 blueprint:224"', 'def expectedRoots : String := "capstone:29 blueprint:225"', True),
    ('line comment', 'def expectedCensus : String :=\n-- quotes "x" =42\n "population=1"', 'def expectedCensus : String :=\n-- quotes "x" =42\n "population=2"', True),
    ('nested block comment', 'def expectedCensus : String := /- "x" /- nested -/ -/ "population=1"', 'def expectedCensus : String := /- "x" /- nested -/ -/ "population=2"', True),
    ('proof code', 'theorem t : True := by trivial', 'theorem t : False := by trivial', False),
    ('comment mutation', 'def expectedCensus : String :=\n-- version 1\n"population=1"', 'def expectedCensus : String :=\n-- version 2\n"population=2"', False),
    ('field renaming', 'def expectedCensus : String := "population=1"', 'def expectedCensus : String := "other=2"', False),
    ('mixed text', 'def expectedCensus : String := "population=1 x"', 'def expectedCensus : String := "population=2 y"', False),
]:
    accepted = v.normalized(a) == v.normalized(b)
    assert accepted == allowed, label
    count += 1
for field in ['ceiling','limit','budget','threshold','expectedOn','allow','refused']:
    for a,b in [(f'def expected{field} : String := "population=1"', f'def expected{field} : String := "population=2"'),
                (f'def expectedCensus : String := "{field}=1"',f'def expectedCensus : String := "{field}=2"')]:
        assert v.normalized(a) != v.normalized(b), field
        count += 1
print(f'{count}/{count} validator controls passed, including the actual commented declaration and protected fields')
sys.path.insert(0, str(here))
from measure_ladder import measure
root = sys.argv[1] if len(sys.argv)>1 else '/tmp/l4-all-current-3a3e'
ladder_source = subprocess.check_output(['git','-C',root,'show','HEAD:Tests/Guards/Proofs/ParkGapWidth.lean'],text=True)
rows = ['scanNextToken_dispatchBlockIndicators holders=153 edge=1 chain=0',
        'scanNextToken_dispatchContent holders=198 edge=3 chain=1',
        'scanNextToken_preprocess holders=265 edge=18 chain=4']
log = 'error: Tests/Guards/Proofs/ParkGapWidth.lean:602:0: the ladder moved:\n'+'\n'.join(rows)+'\n'
measured = measure(log, ladder_source)
fixture_holders = '153'
if measured == ladder_source:
    # A fully measured source already has the retained compiler fixture; test a synthetic delta.
    fixture_holders = '154'
    log = log.replace('holders=153', 'holders=154', 1)
    measured = measure(log, ladder_source)
assert measured != ladder_source
v.validate(ladder_source, measured, 'Tests/Guards/Proofs/ParkGapWidth.lean')
assert measure('', ladder_source) == ladder_source
for label, mutated in [('renamed function', measured.replace(f'scanNextToken_dispatchBlockIndicators holders={fixture_holders}', f'scanNextToken_other holders={fixture_holders}')),
                       ('protected field', measured.replace(f'holders={fixture_holders}', f'budget={fixture_holders}')),
                       ('non-numeric count', measured.replace(f'holders={fixture_holders}', 'holders=bogus'))]:
    try:
        v.validate(ladder_source, mutated, 'Tests/Guards/Proofs/ParkGapWidth.lean')
    except AssertionError:
        pass
    else:
        raise AssertionError(label)
for bad in [log.replace(f'holders={fixture_holders}',f'budget={fixture_holders}'), log.replace('scanNextToken_preprocess','wrongFunction')]:
    try:
        measure(bad, ladder_source)
    except AssertionError:
        pass
    else:
        raise AssertionError('accepted malformed measurement')
print('7/7 ladder controls passed, including actual source, a changed population fixture and rejection of altered names/fields')
