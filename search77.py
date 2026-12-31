from warrant_resolution import Claim, Receipt, Route, reclose
from itertools import product
atoms='GAST'
edges=list(product(atoms,repeat=2))
def theory(bits):
    g,a,s,t=bits
    if (a and not s) or (a and t and not g): return None
    return ((not g or s) and (not(g and s and t) or a) and (not((a or g) and s) or t))
rows=[(set(k for k,b in zip(atoms,v) if b),theory(v)) for v in product((False,True),repeat=4) if theory(v)!=None]
def stable(facts,es):
    rs=[Route(k,('base',)) for k in sorted(facts)]+[Route(b,('link',),(a,)) for a,b in sorted(set(es))]
    states=reclose([Claim(k,'formal','truth table') for k in atoms],rs,[Receipt(k,'formal','truth table') for k in ('base','link')])
    return {k for k,v in states.items() if v!='UNKNOWN'}==facts
for size in (0,1,2):
    ok=[es for es in product(edges,repeat=size) if all(stable(facts,es)==want for facts,want in rows)]
    print(size,len(ok),ok)
    if size<2: assert not ok
    else: assert len(ok)==2 and all(set(es)=={('G','A'),('A','T')} for es in ok)
print('Truth table',rows)
