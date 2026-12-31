#!/usr/bin/env python3
from casebook import observe
from pathlib import Path
import subprocess, sys, json

if '--observe-cases' in sys.argv:
    table = json.loads(Path("counts.json").read_text())
    print(json.dumps({"observed":{k:table[s][int(sys.argv[1])] for k,s in json.load(sys.stdin)["inputs"].items()}}))
    sys.exit(0)

# YAML 1.2.2 section 9.2, productions 210-211
cases={k:dict(input=s,expected=n) for k,s,n in [
    ('empty','',0),('comment','# only\n',0),('bare','a',1),('explicit','--- a\n...\n',1),
    ('two','--- a\n--- b\n',2),('three','a\n...\n--- b\n--- c\n',3)]}
fixtures=sorted(Path('yaml-test-suite/data').glob('**/in.yaml'))
assert len(fixtures)==402
probes=[]
for k,c in cases.items():
    f=Path("stream-"+k)
    f.write_text(c['input'])
    probes.append(f)
lines=subprocess.check_output(['lake','env','lean','--run','Erase.lean',*map(str,probes+fixtures)],text=True)
rows=[json.loads(l[4:]) for l in lines.splitlines() if l.startswith('ROW ')]
assert len(rows)==len(fixtures)+len(probes)
Path('counts.json').write_text(json.dumps({c['input']:row for c,row in zip(cases.values(),rows)}))
for i in [0,1]:
    correct=sum((row[i] is None)==(f.parent/'error').exists() for row,f in zip(rows[len(probes):],fixtures))
    result=observe(Path.cwd(),Path.cwd()/'counts.py',str(i),cases,20)
    print('AUDIT',i,'acceptance',correct,'count',result)
    assert correct==402 and result['passed']==[6,2][i]
