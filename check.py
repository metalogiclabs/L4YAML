#!/usr/bin/env python3
import sys, json, subprocess, pathlib, os
from casebook import observe, load
p = pathlib.Path
root = p.cwd()
modes = ['original','permit-unbound','forbid-valid','or-true','leak-anchor','forbid-rebinding','permit-handle','forbid-tag','and-true','star-as-letter','bang-as-letter','drop-escape','drop-start','ampersand-as-letter','drop-end','bracket-as-brace','newline-as-space']
if '--observe-cases' in sys.argv:
    inputs = json.load(sys.stdin)['inputs']
    table = json.loads(p('observations.json').read_text())
    print(json.dumps({'observed': {k:table[s][modes.index(sys.argv[1])] for k,s in inputs.items()}}))
    sys.exit(0)

cases = load(p('claims.json'),{'acceptance':1})['acceptance']
if '--regression' in sys.argv:
    # Follow-up after original 15-case panel missed the drop-end variant.
    cases['suffix-content'] = {'input': '---\n... bad\n', 'expected':False}
paths = sorted(p('yaml-test-suite/data').glob('**/in.yaml'))
assert len(paths)==402
files = []
for k,case in cases.items():
    f = p('input-'+k)
    f.write_text(case['input'])
    files.append(f)
files += paths
rows = subprocess.check_output(['lake','env','lean','--run','Measure.lean',*map(str,files)],text=True)
data = [json.loads(line[4:]) for line in rows.splitlines() if line.startswith('ROW ')]
assert len(data)==len(files)
p('observations.json').write_text(json.dumps({v['input']:row for v,row in zip(cases.values(),data)}))
results={}
for i,m in enumerate(modes):
    result = observe(root, root/'check.py', m, cases, 20)
    errors = [str(f.parent) for f,row in zip(paths,data[len(cases):]) if row[i] == (f.parent/'error').exists()]
    print('AUDIT',m,result['status'],result.get('passed'),list(result.get('failures',{})), 'suite',len(paths)-len(errors),'of',len(paths),errors[:1], result.get('reason',''))
    results[m]=result
assert results['original']['status']==results['and-true']['status']=='PASS'
assert all(results[m]['status']=='FAIL' for m in modes[1:8])

assert all(results[m]['status']=='FAIL' for m in modes[9:] if m!='drop-end')
assert results['drop-end']['status']==('FAIL' if '--regression' in sys.argv else 'PASS')
