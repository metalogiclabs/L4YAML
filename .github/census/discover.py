import itertools as it
import json, subprocess, yaml
from mathgraph_check.repair import Repair

names = 'source raw commented composed typed content graph edit ordered_edit'.split()
def part(xs):
    ids={}
    return tuple(ids.setdefault(x,len(ids)) for x in xs)

def refine(base,edges):
    p=part(base)
    rounds=0
    while True:
        q=part((p[i],p[a],p[b]) for i,(a,b) in enumerate(edges))
        if p==q:return p,rounds
        p=q
        rounds+=1

def family(transfer):
    data={}
    for s in it.product(range(2),repeat=8):
        w,c,a,h,o,x,y,share=s
        if share and x!=y: continue
        ident=("uv" if transfer else "ab")[a]
        spell=lambda v: (hex if h else str)(v+(23 if transfer else 11))
        right="*"+ident if share else "["+spell(y)+"]"
        pair="x: [&"+ident+" ["+spell(x)+"], "+right+"]"
        body=(",  " if w else ", ").join([pair,"z: 0"][::1-2*o])
        data[s]="{"+body+"} # "+("one","two")[c]
    return data

def oracle(doc):
    events=list(yaml.parse(doc,Loader=yaml.CLoader))
    raw=tuple((type(e).__name__,getattr(e,'anchor',None),getattr(e,'value',None)) for e in events)
    root=yaml.compose(doc,Loader=yaml.CLoader)
    graph={k.value:v for k,v in root.value}
    a,b=graph['x'].value
    order=tuple(graph)
    spelled=(a.value[0].value,b.value[0].value)
    nums=tuple(int(x,0) for x in spelled)
    shared=a is b
    # Independent direct mutation on a fresh object graph.
    edits=[]
    for j in (0,1):
        obj=yaml.load(doc,Loader=yaml.CSafeLoader)['x']
        obj[j][0]+=1
        edits.append((obj[0][0],obj[1][0]))
    return [doc,raw,(spelled,order,doc.split('#')[1]),(spelled,order),
            (nums,order),nums,(nums,shared),(nums,tuple(edits)),(nums,tuple(edits),order)]

def suite(parts):
    # Compress all input pairs with identical yes/no responses.
    reps={}
    for a,b in it.combinations(range(len(parts[0])),2):
        pattern=tuple(int(p[a]==p[b]) for p in parts)
        if len(set(pattern))>1:reps.setdefault(pattern,(a,b))
    for n in range(1,len(parts)):
        for keys in it.combinations(reps,n):
            if len(set(zip(*keys)))==len(parts):
                return [(reps[key],''.join(map(str,key))) for key in keys]
    raise AssertionError

def discover(transfer):
    data=family(transfer)
    ix={s:i for i,s in enumerate(data)}
    run=subprocess.run(['lean','--run','.github/census/Probe.lean'],
        input=''.join(x+'\n' for x in data.values()),text=True,capture_output=True)
    if run.returncode: raise RuntimeError(run.stderr[:1000]+run.stdout[:1200])
    rows=[json.loads(t[4:]) for t in run.stdout.splitlines() if t.startswith('ROW ')]
    assert [r[0] for r in rows]==list(data.values())
    native=[]; reference=[]; edges=[]
    for s,(doc,r,c,v,t) in zip(data,rows):
        x,y,g=s[-3:]
        assert ('alias' in r)==bool(g) and 'alias' not in v
        # Sort this two-key schema by selecting the native typed result
        # with x first. Key z is constant throughout.
        unordered=rows[ix[s[:4]+(0,)+s[5:]]][4]
        native.append([doc,r,(c,v),v,t,unordered,(unordered,int("alias" in r))])
        reference.append(oracle(doc))
        edges.append((ix[s[:5]+(1-x,y^g,g)],ix[s[:5]+(x^g,1-y,g)]))
    parts=[part(col) for col in zip(*native)]
    for j in (5,4):
        p,d=refine(parts[j],edges)
        print("closure",names[j],d)
        parts.append(p)
    for name,p,col in zip(names,parts,zip(*reference),strict=True):
        print(name,len(set(p)),len(set(col)))
        assert p==part(col),name
    ids=part(parts)
    distinct=list(dict.fromkeys(parts))
    witnesses=suite(distinct)
    print("CLIENTS",ids,"witnesses",witnesses)
    for (a,b),pattern in witnesses:
        print("PAIR",pattern,rows[a][0],rows[b][0])
    joins={}
    for mask in range(1,1<<len(parts)):
        p=part(zip(*(p for i,p in enumerate(parts) if mask>>i&1)))
        joins.setdefault(p,mask)
    print("JOINS",len(joins),[(mask,len(set(p))) for p,mask in joins.items()])
    # Infer axes from all one-coordinate interventions, then require the
    # resulting mask to reproduce every equality (including joint changes).
    import re
    lean=open('.github/catalog/Catalog.lean').read()
    expected=json.loads(re.search(r'def clients : List Nat := (.*)',lean)[1])
    words=[int(''.join(map(str,s)),2) for s in data]
    assert set(words)=={z for z in range(256) if not z&1 or z>>1&1==z>>2&1}
    def infer(p):
        m=0
        for i,j in it.combinations(range(len(words)),2):
            delta=words[i]^words[j]
            if delta.bit_count()==1 and p[i]!=p[j]: m |= delta
        assert part(z&m for z in words)==p
        return m
    masks=list(map(infer,parts))
    print("MASKS",masks)
    assert masks==expected
    for mask in range(1,512):
        union=0
        for j,m in enumerate(masks):
            if mask>>j&1: union |= m
        combined=part(zip(*(p for j,p in enumerate(parts) if mask>>j&1)))
        assert combined==part(z&union for z in words)
    assert len(witnesses)==4
    assert [words[b]^words[a] for (a,b),_ in witnesses]==[1,8,16,64]
    print("CERTIFIED MODEL INPUT matched all 511 nonempty requests")
    for name,p in zip(names,parts):
        rep=Repair.fit(zip(parts[3],p))
        assert all(rep.read(r,rep.tag(r,a))==a for r,a in zip(parts[3],p))
        print("SUPPLEMENT",name,rep.bits)
    print("NATIVE",len(rows),"pairs",len(rows)*(len(rows)-1)//2)
    return parts

assert discover(False)==discover(True)
print("PASS transfer")

# Additional native replay for the strict hierarchy. Follow raw sequence
# identities using the LibYAML event stack, independently of L4YAML.
from yaml.events import SequenceStartEvent,AliasEvent
rings=["&a "+"["*p+"*a"+"]"*p for p in range(1,34)]
rr=subprocess.run(['lean','--run','.github/census/Probe.lean'],
        input='\n'.join(rings)+'\n',text=True,capture_output=True,check=True)
ringrows=[json.loads(t[4:]) for t in rr.stdout.splitlines() if t.startswith("ROW ")]
assert len(ringrows)==33
for p,(doc,r,c,v,t) in enumerate(ringrows,1):
    assert doc==rings[p-1]
    events=list(yaml.parse(doc,Loader=yaml.CLoader))
    openings=[e.anchor for e in events if isinstance(e,SequenceStartEvent)]
    aliases=[e.anchor for e in events if isinstance(e,AliasEvent)]
    assert openings==["a"]+[None]*(p-1) and aliases==["a"]
    assert "alias" in r and "alias" in v
    node=yaml.compose(doc,Loader=yaml.CLoader)
    seen=[]
    for _ in range(2*p+1):
        seen.append(node)
        node=node.value[0]
    assert all((seen[i] is seen[i+d])==(d%p==0)
               for i in range(p+1) for d in range(p+1))
print("RINGS 33 native raw parses and independent graph checks, 32 adjacent separations")
