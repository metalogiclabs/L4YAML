import itertools,json,sys,subprocess
from pathlib import Path
import yaml
cases={}
types=[('null','null'),('bool','true'),('int','5'),('float','1.5')]
for typ,val in types:
 for name,s in {
 'rebound':f'%TAG !! !!\n---\n!!{typ} {val}',
 'named':f'%TAG !e! !!\n---\n!e!{typ} {val}',
 'ordinary':f'!!{typ} {val}',
 'expanded':f'!<tag:yaml.org,2002:{typ}> {val}',
 'verbatim-local':f'!<!!{typ}> {val}'}.items():cases[name+'/'+typ]=s
cases.update({'local':'!local x','nonredundant':'!!str 5','nested':'%TAG !! !!\n---\na: [&r !!int 5]',
 'mapping-keys':'%TAG !! !!\n---\n{ !!int 5: !!str five }','flow':'%TAG !! !!\n---\n[!!int 5, {x: !!bool true}]',
 'multiple-anchors':'%TAG !! !!\n---\n- &anchor !!int 5\n- *anchor','block-key':'%TAG !! !!\n---\n? !!int 5\n: !!str five',
 'percent-escaped':'!<tag:x,2026:a%2525> x','percent-unicode':'!<tag:x,2026:caf%C3%A9> x'})
for i,(a,b) in enumerate(itertools.product(['ordinary/int','named/int','rebound/int'],repeat=2)):
 def doc(name):return cases[name] if cases[name].startswith('%') else '---\n'+cases[name]
 cases['stream/'+str(i)]=doc(a)+'\n...\n'+doc(b)+'\n...'
cases['comment-stream']='---\n# first\n!!int 5\n...\n%TAG !! !!\n---\n# second\n!!int 5\n...'
def view(n):
 if isinstance(n,yaml.ScalarNode): return ['s',n.tag,n.value]
 if isinstance(n,yaml.SequenceNode): return ['q',n.tag,[view(i) for i in n.value]]
 return ['m',n.tag,[[view(k),view(v)] for k,v in n.value]]
def compose(s,ld):
 try:return [view(n) for n in yaml.compose_all(s,Loader=ld)]
 except yaml.YAMLError as e:return {'error':str(e)}
def both(s):
 a,b=[compose(s,l) for l in [yaml.SafeLoader,yaml.CSafeLoader]]
 if isinstance(a,dict) and isinstance(b,dict):return {'error':'reference parse rejected'}
 assert a==b,(s,a,b)
 return a
dest=Path(sys.argv[2])
r=subprocess.run([sys.argv[1],*cases.values()],text=True,check=True,capture_output=True)
results=[]
for (name,src),line in zip(cases.items(),r.stdout.splitlines(),strict=True):
 row=json.loads(line);assert row['input']==src
 orig=row['original']; before=both(src)
 for a in row['rows']:
  actual=a['reparse']; ok=isinstance(actual,list); ref=both(a['out'])
  a.update(native_accept=ok,reference_accept=isinstance(ref,list),semantic_equal=before==ref,
   native_schema_equal=ok and [x['schema'] for x in orig]==[x['schema'] for x in actual],
   raw_values_equal=ok and [x['value'] for x in orig]==[x['value'] for x in actual],
   stored_tags_equal=ok and [x['tags'] for x in orig]==[x['tags'] for x in actual],reference=ref)
 results.append(dict(name=name,source_semantics=before,**row))
dest.write_text(json.dumps(results))
rows=[a for r in results for a in r['rows']]
assert len(rows)==780 and all(a['native_accept'] and a['reference_accept'] and a['semantic_equal'] for a in rows)
print('780/780 accepted and reference tag/value preserved')
