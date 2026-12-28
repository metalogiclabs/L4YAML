from mathgraph_check.repair import Repair
rows = [s.strip().split('|') for s in open('/tmp/raw') if '|' in s]
print('observed',len(rows))
assert len(rows)==114

from itertools import combinations, product
from collections import Counter
# Parse the native unary projection without consulting document labels or source.
def graph(raw):
    front,rest=raw.split('*')
    assert rest[1:]==']'*front.count('[')
    assert front.count(rest[0])==1 and front.replace(rest[0],'')=='['*front.count('[')
    return tuple(range(1,front.count('[')))+(front.index(rest[0]),)

def visit(g,k):
    path=[0]
    for _ in range(k): path.append(g[path[-1]])
    return path

def tests(k):
    return [(i,j) for j in range(1,k+1) for i in range(j)]

def sig(g,k):
    v=visit(g,k)
    return tuple(v[i]==v[j] for i,j in tests(k))

def first(g,k):
    return next((pair for pair,yes in zip(tests(k),sig(g,k)) if yes),None)

graphs=[]
for doc,raw,res in rows[:-4]:
    g=graph(raw)
    assert res=='['*len(g)+'*'+raw.split('*')[1]
    graphs.append((doc,g,res))
assert len(set(g for _,g,_ in graphs))==55
assert rows[-3][2]==rows[-2][2] and rows[-3][1]!=rows[-2][1]
assert rows[-1][2]=='[[],[],[s],[s]]'
# Infer receiver partitions from answers, then compare against first-return codes.
for k in range(11):
    table=[(res,sig(g,k)) for _,g,res in graphs]
    repair=Repair.fit(table)
    assert all(repair.read(r,repair.tag(r,a))==a for r,a in table)
    answer={sig(g,k):first(g,k) for _,g,_ in graphs}
    assert len(answer)==len(set(answer.values()))==k*(k+1)//2+(k<10)
    assert repair.bits==max(0,k-1).bit_length()
    print("DEPTH",k,"classes",len(answer),"bits after composition",repair.bits)
# Find smallest same-record pair separated by any path identity query.
hits=[]
for (s,g,r),(t,h,u) in combinations(graphs,2):
    if r!=u: continue
    delta=[p for p,a,b in zip(tests(10),sig(g,10),sig(h,10)) if a!=b]
    if delta: hits.append((delta[0][1],len(s)+len(t),s,t,delta[0]))
print("MIN",min(hits),"changed pairs",len(hits))
assert min(hits)[0]==2 and len(hits)==330
# Acyclic read of kind and arity is identical forever for all unary states.
# Compare rooted graph isomorphism and greatest bisimulation independently.
def bisim(g,h):
    rel=set(product(range(len(g)),range(len(h))))
    while True:
        new={(i,j) for i,j in rel if (g[i],h[j]) in rel}
        if rel==new: return (0,0) in rel
        rel=new

def iso(g,h):
    assoc={}; rev={}
    a=b=0
    while a not in assoc and b not in rev:
        assoc[a]=b; rev[b]=a
        a,b=g[a],h[b]
    return assoc.get(a)==b and rev.get(b)==a

keys=list(map(graph,rows[-4][1].split(';')))
assert bisim(*keys) and not iso(*keys)
print("KEY",rows[-4],"equal under unfolding, distinct under topology")
policies=Counter()
for (_,g,_),(_,h,_) in combinations(graphs,2):
    assert iso(g,h)==(sig(g,10)==sig(h,10))
    policies[bisim(g,h),iso(g,h)]+=1
print("POLICY",policies)
# Independent transfer to arbitrary successor arrays, including unreachable nodes.
count=0
for n in range(1,6):
    for g in product(range(n),repeat=n):
        for k in range(6):
            answer=first(g,k)
            v=visit(g,k)
            if answer is None: assert len(set(v))==len(v)
            else:
                i,j=answer
                assert sig(g,k)==sig(tuple(range(1,j))+(i,),k)
        count+=1
print("TRANSFER",count)
assert count==3413
