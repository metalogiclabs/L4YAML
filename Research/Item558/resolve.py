"""Combine two pinned branches. Only observation literals and roster entries conflict."""
import hashlib, json, re, subprocess, sys
from pathlib import Path

pr, old, owner = sys.argv[1:]
def git(*args):
    return subprocess.check_output(['git',*args],text=True)
def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()
base = git('merge-base',old,owner).strip()
assert base=='881d6dc5ebc4808bcd22f735f9cdbe0feab40be9'
conf = git('diff','--name-only','--diff-filter=U').splitlines()
expected={'302':4,'361':2,'384':10,'392':6}
assert len(conf)==expected[pr]
# Census strings may wrap with Lean line continuations. Keep each side's ordering.
atom=re.compile(r'"[^"]*"|(?<=:= )\d+',re.S)
def atoms(s):
    return atom.findall('\n'.join(l.split('--')[0] for l in s.splitlines()))
def sig(s):
    return re.sub(r'\d+','#',re.sub(r'\s+|\\','',s))
def predicted(c,l,r):
    assert sig(c)==sig(l)==sig(r)
    lc=list(map(int,re.findall(r'\d+',l)))
    bc=list(map(int,re.findall(r'\d+',c)))
    delta=iter([a-b for a,b in zip(lc,bc,strict=True)])
    return re.sub(r'\d+',lambda m:str(int(m[0])+next(delta)),r)
group=re.compile(r'(?ms)^<<<<<<< [^\n]+\n(.*?)^=======\n(.*?)^>>>>>>> [^\n]+\n')
receipt=[]
for path in conf:
    assert path.startswith('Tests/Guards/Proofs/')
    p=Path(path); s=p.read_text()
    stages=[git('show',f':{i}:{path}') for i in [1,2,3]]
    def resolve(m):
        left,right=m.groups()
        if p.stem=='DeadDeclarationRoster':
            assert pr=='361' and not right.strip()
            assert all(re.fullmatch(r'[\w.]+ (thm|def)',l) for l in left.splitlines())
            return right
        def executable(t):
            t='\n'.join(l.split('--')[0] for l in t.splitlines())
            return re.sub(r'"(?:[A-Za-z]+=\d+\s*)+\\\s*$', 'EXACT', atom.sub('EXACT',t))
        assert all(re.fullmatch(r'(?:\s|\[|\]|,|EXACT|def expected\w+ : (?:String|Nat) := )*',executable(side)) for side in [left,right]),(path,left,right)
        # Preserve historical comments that are unique to the reviewed head.
        notes=[l for l in left.splitlines() if l.lstrip().startswith('--') and l.strip() not in [r.strip() for r in right.splitlines()] and l.strip() not in stages[0]]
        result=right
        if p.stem!='DeadDeclarationCensus':
            for l in atoms(left):
                matches=[r for r in atoms(right) if sig(r)==sig(l)]
                if len(matches)!=1: continue
                r=matches[0]
                if l==r: continue
                if l.isdigit():
                    decl=re.search(r'def (expected\w+)',left)[1]
                    base_atom=re.search(r'def '+decl+r' : Nat := (\d+)',stages[0])[1]
                    result=result.replace(':= '+r,':= '+predicted(base_atom,l,r),1)
                else:
                    hits=[b for b in atoms(stages[0]) if sig(b)==sig(l)]
                    if len(hits)==1: result=result.replace(r,predicted(hits[0],l,r),1)
        receipt.append([path,sha(left),sha(right),sha(result)])
        return ''.join(l+'\n' for l in notes)+result
    merged,count=group.subn(resolve,s);assert count and '<<<<<<<' not in merged
    p.write_text(merged);git('add','--',path)
assert not git('diff','--name-only','--diff-filter=U').strip()
print(json.dumps({'conflicts':conf,'resolutions':receipt,'tree':git('write-tree').strip()},indent=2))
