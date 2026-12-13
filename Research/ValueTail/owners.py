from itertools import product
from subprocess import run
from collections import Counter
import json
counts=Counter()
fails=[]
for depth in range(1,6):
 for inner in product('?-',repeat=depth-1):
  frames='?'+''.join(inner)
  for space in (1,2):
   for content in ('','a'):
    for idx,t in enumerate(frames):
     if t!='?':continue
     for offset in (0,1):
      col=(space+1)*idx+offset
      src=(' '*space).join(frames)+(' '+content if content else '')+'\n'+' '*col+': w\n'
      expected=['+STR','+DOC']+['+MAP' if f=='?' else '+SEQ' for f in frames]+['=VAL :'+content]
      for i in reversed(range(depth)):
       if frames[i]=='?': expected+=['=VAL :'+('w' if i==idx else ''),'-MAP']
       else: expected+=['-SEQ']
      expected+=['-DOC','-STR']
      for exe in ['l4yaml-event','l4yaml-event-ix']:
       proc=run(['.lake/build/bin/'+exe],input=src,capture_output=True,text=True,timeout=120)
       ok=(proc.returncode == 1 if offset else proc.returncode==0 and proc.stdout.splitlines()==expected)
       key=(exe,'off-column' if offset else 'own' if idx==depth-1 else 'ancestor',ok)
       counts[key]+=1
       if sum(counts.values())%100==0:print(sum(counts.values()),len(fails),flush=True)
       if not ok:fails.append([src,key,proc.returncode,expected,proc.stdout,proc.stderr])
print(counts)
print('failures',len(fails))
print(fails[:1])
with open('../results/owners-failures.json','w') as f:json.dump(fails,f,indent=2)

if fails or sum(counts.values()) != 1280: raise SystemExit(1)
