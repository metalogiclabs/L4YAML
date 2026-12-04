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
