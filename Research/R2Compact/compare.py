import re,json,sys,hashlib
from pathlib import Path
def profile(p):
 s=Path(p).read_text()
 return {n:sorted(re.findall(r'[^,\s]+',vals)) for n,vals in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)}
a,b=[profile(p) for p in sys.argv[1:3]]
dat={k:{'before':len(v),'after':len(b.get(k,[])),'added':sorted(set(b.get(k,[]))-set(v)),'removed':sorted(set(v)-set(b.get(k,[])))} for k,v in a.items()}
print(json.dumps({'exact_set_matches':a==b,'profiles':dat},indent=1))
