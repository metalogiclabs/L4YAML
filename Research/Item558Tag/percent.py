from pathlib import Path
import json,subprocess,yaml,re,sys
exe=sys.argv[1]; res=[]
tokens=['A','%41','%2f','%2F','a%252Fb','%C3%A9','%FF','%C3%28','%','%2','%2G','%GG','%4+']
for tok in tokens:
 for form,source in {'URI':f'!<tag:x,2026:{tok}> v','named':f'%TAG !e! tag:x,2026:\n---\n!e!{tok} v','prefix':f'%TAG !e! tag:x,2026:{tok}\n---\n!e!z v'}.items():
  p=subprocess.run([exe,source],capture_output=True,text=True)
  r={'token':tok,'form':form,'source':source,'syntax_valid':re.search('%(?![0-9a-fA-F]{2})',tok) is None,'exit':p.returncode}
  try:r['python_tag']=yaml.compose(source,Loader=yaml.SafeLoader).tag
  except Exception as e:r['python_error']=str(e)
  try:r['cyaml_tag']=yaml.compose(source,Loader=yaml.CSafeLoader).tag
  except Exception as e:r['cyaml_error']=str(e)
  if p.returncode:r['native_error']=p.stderr
  else:
   obj=json.loads(p.stdout);r['stored']=obj['tag'];r['written']=[x['legacy'] for x in obj['rows']]
   q=subprocess.run([exe,r['written'][0]],capture_output=True,text=True)
   if not q.returncode:r['reparsed_stored']=json.loads(q.stdout)['tag']
  res.append(r)
Path(sys.argv[2]).write_text(json.dumps(res,indent=1))
for v in [True,False]:
 rows=[r for r in res if r['syntax_valid']==v]
 print('syntax',v,'total',len(rows),'native completed',sum(r['exit']==0 for r in rows),'exact native tag',sum('stored' in r and r['stored']==r.get('reparsed_stored') for r in rows),'PyYAML accepts',sum('python_tag' in r for r in rows))

assert sum(r['exit']==0 for r in res)==24
assert all((r['exit']==0)==r['syntax_valid'] for r in res)
assert all(r['stored']==r.get('reparsed_stored') for r in res if r['syntax_valid'])
