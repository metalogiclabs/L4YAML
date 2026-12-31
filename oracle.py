#!/usr/bin/env python3
import json,itertools as it,subprocess,sys,yaml
from pathlib import Path
from repair import Repair
from casebook import observe
cases={}
def add(src,expected,kind):
    cases[str(len(cases))]={'input':src,'expected':[expected,expected,True,True,True,True]}
    family.append(kind)
family=[]
for outer,inner,kind,child,val in it.product(['a','b'], ['a','b'],['seq','map'],['[]','[leaf]','{x: v}'],['a','b']):
    if val not in (outer,inner): continue
    v=yaml.safe_load(child)
    c='[&'+inner+' '+child+']' if kind=='seq' else '{k: &'+inner+' '+child+'}'
    parent=[v] if kind=='seq' else {'k':v}
    add('[&'+outer+' '+c+', *'+val+']',[parent,v if val==inner else parent],'nested')
for name in ['b','alpha','z']:
    for key in ['K','c','text']:
        for sep in [' ','\n','\n ',' # note\n ', '\r\n']:
            for pre,post in [('{','}'),('[{','}]'),('{item: {','}}')]:
                m={key:'value'}
                add(pre+'&'+name+sep+key+': value'+post,m if pre=='{' else [m] if pre=='[{' else {'item':m},'key')
for alias in ['a','z','name']:
    add(f'[&{alias} one, *{alias}, &{alias} two, *{alias}]',['one','one','two','two'],'sibling')
    add(f'[&{alias} one, &{alias} [two], *{alias}]',['one',['two'],['two']],'sibling')
    add(f'[&{alias} [one], [&{alias} two], *{alias}]',[['one'],['two'],'two'],'sibling')
if '--observe-cases' in sys.argv:
    observed=json.loads(Path('data.json').read_text())
    print(json.dumps({'observed':{k:observed[s] for k,s in json.load(sys.stdin)['inputs'].items()}}))
    sys.exit()
paths=[]
for k,row in cases.items():
    f=Path('doc-'+k)
    f.write_bytes(row['input'].encode())
    paths.append(f)
run=subprocess.check_output(['lake','env','lean','--run','Independent.lean',*map(str,paths)],text=True)
rows=[json.loads(l[4:]) for l in run.splitlines() if l.startswith('OBS ')]
assert len(rows)==len(paths)
data={}
for row,obs in zip(cases.values(),rows):
    data[row['input']]=[json.loads(x) if x is not None else None for x in obs[:2]]+obs[2:]
Path('data.json').write_text(json.dumps(data))
total=0
for kind in sorted(set(family)):
    focus={k:v for k,v in cases.items() if family[int(k)]==kind}
    res=observe(Path.cwd(),Path.cwd()/'oracle.py',kind,focus,25)
    assert 'passed' in res,res
    print('AUDIT',sys.argv[1],kind,res['passed'],len(focus),list(res['failures'].values())[:1])
    total+=len(res['failures'])
    # How much information is missing from the observed pair of JSON outputs?
    code=lambda v:json.dumps(v,sort_keys=True)
    rep=Repair.fit((code(data[c['input']][:2]),code(c['expected'][0])) for c in focus.values())
    print('AUDIT supplement',kind,rep.bits)
if sys.argv[1]=='candidate':assert total==0
else:assert total>0
