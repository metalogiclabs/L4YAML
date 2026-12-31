from pathlib import Path
import re,json
d=Path("Tests/Guards/Proofs/Section77")
base='Tests.Guards.Proofs.Section77.'
used={l.split('\t')[0].split('.')[-1] for l in Path('used.log').read_text().splitlines()}
src={p.stem:p.read_text() for p in d.glob('*.lean')}
drop=set(src)-used
print("Absent from proof term",len(drop),sorted(drop),flush=True)
def expand(m):
    if m not in drop: return [base+m]
    result=[]
    for n in re.findall(r'(?m)^(?:public )?import ([\w.]+)',src[m]):
        result.extend(expand(n[len(base):]) if n.startswith(base) else [n])
    return list(dict.fromkeys(result))
for p in [*d.glob('*.lean'),d.with_suffix('.lean')]:
    if p.stem in drop:
        p.unlink()
        continue
    s=p.read_text()
    def rewrite(a):
        return '\n'.join('import '+n for n in expand(a[1]))
    s=re.sub(r'(?m)^import Tests\.Guards\.Proofs\.Section77\.(\w+) *$',rewrite,s)
    for n in drop:
        s=s.replace('open L4YAML.Tests.Guards.'+n+'\n','')
    p.write_text(s)
print("Retained files",len(list(d.glob('*.lean')))+1)
