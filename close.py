from pathlib import Path
import re,sys,json,os
from warrant_resolution import Claim,Receipt,Route,reclose
base=os.environ["BASE"]
q=Path("qualification")
out=Path("Tests/Guards/Proofs/Section77")
out.mkdir(exist_ok=False)
prefix="Tests.Guards.Proofs.Section77."
c=Path("Tests/Guards/Proofs/IffGapCensus.lean").read_text()
native=dict(re.findall(r'\("([^"]+)", '+chr(96)*2+r'([\w.]+)\)',c.split('def leafPayers')[1].split('/--')[0]))
assert len(native)==59
paid={k:'L4YAML.Tests.Guards.IffGapCensus.'+v for k,v in native.items()}
roots=set()
for line in Path('../fields.txt').read_text().splitlines():
    k,m,d,*_=line.split()
    if k in native: continue
    if m=='CompleteParserCensus':
        m='ActualTripleSeparation'
        d='L4YAML.Tests.Guards.ActualTripleSeparation.actual_last_two.'+('1' if k=='shape.30' else '2')
    paid[k]=d
    roots.add(m)
assert len(paid)==97
src={p.stem:p.read_text() for p in q.glob('*.lean')}
imp=r'(?m)^((?:public )?import )(\w+)(?=\s*(?:--.*)?$)'
deps={m:set(n for _,n in re.findall(imp,s) if n in src) for m,s in src.items()}
# Prefer the upstream proofs over the previous fork's alias/fuel modules.
if 'UniversalParserPaid' in deps:
    src['UniversalParserPaid']='''import UniversalShape27
import FuelClosure
namespace L4YAML.Tests.Guards.UniversalParserPaid
open L4YAML.Tests.Guards.IffGapCensus
lemma shapeAt_28 : ShapeAt 28 := L4YAML.Tests.Guards.IffGapCensus.shapeAt_28
lemma shapeAt_41 : ShapeAt 41 := L4YAML.Tests.Guards.IffGapCensus.shapeAt_41
end L4YAML.Tests.Guards.UniversalParserPaid
'''
    deps['UniversalParserPaid']={'UniversalShape27','FuelClosure'}
def reach(seeds):
    seen=set()
    todo=list(seeds)
    while todo:
        n=todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(deps[n])
    return seen
old=reach(['DirectSection77'])
needed=reach(roots)
top=sorted(m for m in roots if m not in reach(roots-{m}))
assert reach(top)==needed
print('MODULES',len(src),len(old),len(needed),'ROOTS',top,flush=True)
print('removed',sorted(old-needed))
# Reverse routes propagate the requirement to each imported module.
claims=[Claim(m,'formal',base) for m in sorted(src)]
ev=[Receipt('target','formal',base)]
routes=[Route(m,('target',)) for m in top]
routes.extend(Route(n,('target',),(m,)) for m in sorted(src) for n in sorted(deps[m]))
states=reclose(claims,routes,ev)
assert {m for m,v in states.items() if v=='WARRANTED_BOUNDED'}==needed
assert set(reclose(claims,routes,ev,withdrawn=frozenset(['target'])).values())=={'UNKNOWN'}
# Every retained module is forced by a root or by a retained parent.
for m in needed:
    assert m in top or any(m in deps[p] for p in needed-{m})
Path('closure.log').write_text(json.dumps(dict(top=top,required={m:sorted(deps[m]) for m in sorted(needed)},paid=paid),indent=2))
loose=set(Path('../loose.txt').read_text().split())
for m in sorted(needed):
    s=re.sub(imp,lambda a:a[1]+prefix+a[2] if a[2] in needed else a[0],src[m])
    s=re.sub(r'(?m)^#(?:print axioms|check) [^\n]*\n','',s)
    if 'let payers := leafPayers' in s:
        s=re.sub(r'(?m)^open Meta in\nrun_cmd do\n(?:[ \t].*\n|\n)*','',s)
    if m in loose:
        lines=s.splitlines()
        i=max(i for i,l in enumerate(lines) if l.startswith(('import ','public import ')))
        lines.insert(i+1,'set_option autoImplicit true')
        s='\n'.join(lines)
    (out/(m+'.lean')).write_text('\n'.join(l.rstrip() for l in s.strip().splitlines())+'\n')
root='\n'.join('import '+prefix+m for m in top)+'''
import Tests.Guards.Proofs.IffGapCensus

open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse

namespace L4YAML.Tests.Guards.Section77
'''
check='import Tests.Guards.Proofs.Section77\nopen L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Tests.Guards.IffGapCensus\nopen L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse\n'
for leg,ty in [('scans','ScansAt'),('shape','ShapeAt')]:
    root+=f'\nprivate lemma {leg} : ∀ k, k < errorCtors → {ty} k\n'
    for i in range(47):
        k=f'{leg}.{i}'
        root+=f'  | {i}, _ => '+paid[k]+'\n'
        check+=f'example : {ty} {i} := '+paid[k]+'\n'
    root+='  | n + 47, h => by unfold errorCtors at h; omega\n'
for k,ty in [('shape.props','ShapeProps'),('shape.blocks','ShapeBlocks'),('trace','TraceAll')]:
    check+=f'example : {ty} := '+paid[k]+'\n'
root+='''
/-- Section 7.7, with all three obligations discharged for every input. -/
lemma parse_iff_grammar (input : String) :
    (∃ docs, parseYaml input = .ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input :=
  parse_iff_grammar_of_gap input
    (iffGap_of_leaves scans shapeProps shapeBlocks shape
      L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal input)

end L4YAML.Tests.Guards.Section77
'''
out.with_suffix('.lean').write_text(root)
assert check.count('example :')==97
check+='''
theorem independent_section77 (s : String) :
    (∃ docs, parseYaml s = .ok docs) ↔ ExactSurfaceLanguage s ∧ TraceWellFormed s :=
  L4YAML.Tests.Guards.Section77.parse_iff_grammar s
#print axioms independent_section77
'''
Path('Audit97.lean').write_text(check)
print('Independent statements',check.count('example :'),'lines',sum(len(p.read_text().splitlines()) for p in out.glob('*.lean')))
