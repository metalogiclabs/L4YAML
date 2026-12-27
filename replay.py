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
    f=Path(n+'.lean')
    assert not f.exists()
    f.write_text(s)
with open('suite/lakefile.lean','a') as f:
    f.write('\nlean_lib TraceReplay where\n  allowNonModules := true\n  roots := #['+', '.join('`'+n for n in [*mods,'TraceReplay'])+']\n')
print(len(mods), 'proof modules')
