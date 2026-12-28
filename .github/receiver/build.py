import re, subprocess, pathlib
seen=set()
def build(name):
    if name in seen: return
    seen.add(name)
    p=pathlib.Path(name.replace('.','/')+'.lean')
    for dep in re.findall(r'^(?:(?:public|meta) )*import (?:all )?(L4YAML[.\w]+)',p.read_text(),re.M):
        build(dep)
    print(name,flush=True)
    subprocess.run(['lean','-DautoImplicit=false','-o',str(p.with_suffix('.olean')),str(p)],check=True)
build('L4YAML.Parser.Composition')
build('L4YAML.Algebra.Equivalence')
