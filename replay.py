from pathlib import Path
import re
root=Path('reference/Section77')
mods={}
def visit(n):
    p=root/(n+'.lean')
    if not p.is_file() or n in mods: return
    mods[n]=p.read_text()
    for dep in re.findall(r'^(?:public )?import (\S+)', mods[n], re.M): visit(dep)
visit('KeyContentComplete')
for n,s in mods.items():
    s=s.replace("exact (L4YAML.Tests.Guards.TraceColonRest.block_colon_owed_false B hp hg hin (hk _ hp hin)).elim", """exfalso
          rcases (hk _ hp hin).split with x | x | x | x | x
          · exact sideColonKeySide input _ _ _ B h0' hp hg hin x
          · exact sideColonExplicit input _ _ _ B h0' hp hg hin x
          · exact sideColonLine input _ _ _ B h0' hp hg hin x
          · exact sideColonNoKey input _ _ _ B h0' hp hg hin x
          · exact L4YAML.Tests.Guards.TraceColonRest.not_colonOwedRest B hp hg hin x""")
    f=Path(n+'.lean')
    assert not f.exists()
    f.write_text(s)
with open('suite/lakefile.lean','a') as f:
    f.write('\nlean_lib TraceReplay where\n  allowNonModules := true\n  roots := #['+', '.join('`'+n for n in [*mods,'TraceReplay'])+']\n')
print(len(mods), 'proof modules')
