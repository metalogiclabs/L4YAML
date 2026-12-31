import itertools, json, yaml
P=['','k: ','k:\n ','k:\n  ','- ','-\n ','- k: ','- k:\n   ','k:\n - ','k:\n - a: ','? ','? a\n: ','--- ','---\n','a: b\nk: ','a:\n  k: ','- - ','!t ','&a ','k: !t ','k: &a ']
B=['a','a b','a:','a [','a {','a#','a :x','a\t','a #c','a #\n','a\n','|','>','|+','|-','|1','|2','|3','|9','>1','>2','|1-','|2+']
E=['[','{','[x','{x','[a, b','[a: b','{a: b','[a # c','[\n','{\n','[a\n','[a\n#c','[a\n...','[a\n---','[abc ] {','[\t','[x #c\n','[x\r\n','] [','} {','[\n  x']
M=['','x\n','x\r\n','# c\n','\t\n',' \t\n','\r\n','\n','x\n\n','x\r',' x\n','x # c\n']
S=[' '*n for n in range(8)]
# deterministic finite structured generation; external parser is only a search prefilter.
seen=set(); checked=valid=0
with open('qualification/flow-eof-valid-candidates.jsonl','w') as f:
 for p,b,w,n,t,e in itertools.product(P,B,['\n','\r','\r\n'],S,['','\t'],E):
  x=p+b+w+n+t+e
  if x in seen: continue
  seen.add(x);checked+=1
  try:list(yaml.compose_all(x,Loader=yaml.CSafeLoader))
  except yaml.YAMLError:continue
  valid+=1;f.write(json.dumps(x)+'\n')
 for p,b,n,m,nn,e in itertools.product(P,B,S,M,S,E[:5]):
  x=p+b+'\n'+n+m+nn+e
  if x in seen: continue
  seen.add(x);checked+=1
  try:list(yaml.compose_all(x,Loader=yaml.CSafeLoader))
  except yaml.YAMLError:continue
  valid+=1;f.write(json.dumps(x)+'\n')
print('unique=',checked,'external_syntax_accepted=',valid)
