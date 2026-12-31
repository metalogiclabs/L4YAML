import itertools as it, json, subprocess, yaml
from pathlib import Path
from repair import Repair

def oracle(s):
    tree = yaml.compose(s,Loader=yaml.CSafeLoader)
    assert all(x.tag == 'tag:yaml.org,2002:str' for pair in tree.value for x in pair)
    ordered=tuple((k.value,v.value) for k,v in tree.value)
    assert dict(ordered)==yaml.safe_load(s)
    return s,ordered,tuple(sorted(ordered))

def panel(keys,values,notes):
    docs=[]
    for note,order,value in it.product(notes,it.permutations(keys),values):
        d=dict(zip(keys,values))
        d[keys[0]]=value
        docs.append(note+''.join(k+': '+d[k]+'\n' for k in order))
    files=[Path('sample'+str(i)) for i in range(len(docs))]
    for f,s in zip(files,docs): f.write_text(s,encoding='utf-8')
    out=subprocess.check_output(['lake','env','lean','--run','Views.lean',*map(str,files)],text=True)
    native=[json.loads(l[4:]) for l in out.splitlines() if l.startswith('ROW ')]
    assert len(native)==len(docs)
    ref=list(map(oracle,docs))
    obs=[]
    for s,(e,g),(_,o,r) in zip(docs,native,ref):
        assert e and g and tuple(map(tuple,g))==r
        vals=[x[6:] for x in e.splitlines() if x.startswith('=VAL :')]
        assert vals==[w for pair in o for w in pair],(vals,o)
        obs.append((s,e,r))
    pairs=list(it.combinations(range(len(docs)),2))
    def kernel(xs): return tuple(xs[i]==xs[j] for i,j in pairs)
    cols=list(zip(*obs))
    K=list(map(kernel,cols))
    assert K==list(map(kernel,zip(*ref)))
    costs=[]
    for x in cols:
        row=[]
        for y in cols:
            rep=Repair.fit(zip(x,y))
            assert all(rep.read(a,rep.tag(a,b))==b for a,b in zip(x,y))
            row.append(rep.bits)
        costs.append(row)
    # Independent factorability check on held-out operations using all pairs.
    for op,want in [(lambda s,o,r:s.startswith('#'),[True,False,False]),
                      (lambda s,o,r:o[0][0],[True,True,False]),
                      (lambda s,o,r:r[0][1],[True,True,True])]:
        targets=[op(*row) for row in ref]
        widths=[Repair.fit(zip(xs,targets)).bits for xs in cols]
        valid=[all(not ker[n] or targets[i]==targets[j] for n,(i,j) in enumerate(pairs)) for ker in K]
        assert valid==want==[w==0 for w in widths]
        print("AUDIT operation",valid,"extra bits",widths)
    # Coalesce exactly the mutually reconstructible outputs.
    groups={tuple(i for i,c in enumerate(row) if c==costs[i][j]==0) for j,row in enumerate(costs)}
    assert len(groups)==len(set(K))
    # Independent full search over partitions into labelled equality rules.
    optimum=next(n for n in range(1,len(K)+1) if any(
      all(ix[i]!=ix[j] or K[i]==K[j] for i,j in it.combinations(range(len(K)),2))
      for ix in it.product(range(n),repeat=len(K))))
    print('AUDIT inputs',len(docs),'pairs',len(pairs),'classes',[len(set(x)) for x in cols],
          'supplement bits',costs,'exact views',len(groups),'independent',optimum)
    assert len(groups)==optimum==3
panel(['a','b'],['x','y'],['','# note\n'])
panel(['fruit','colour','place'],['apple','green','Paris'],['','# varied\n','# another\n'])
