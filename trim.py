from pathlib import Path
import re,json
d=Path("Tests/Guards/Proofs/Section77")
base='Tests.Guards.Proofs.Section77.'
used={l.split('\t')[0].split('.')[-1] for l in Path('used.log').read_text().splitlines()}
src={p.stem:p.read_text() for p in d.glob('*.lean')}
drop=set(src)-used
print("Absent from proof term",len(drop),sorted(drop),flush=True)
unused={}
for line in Path('unused.log').read_text().splitlines():
    m,n,a,b=line.split('\t')
    unused.setdefault(m.split('.')[-1],[]).append((n,int(a)-1,int(b)))
live={l.split('\t')[1] for l in Path('used.log').read_text().splitlines()}
removed=set()
def prune(m,s):
    if m in {'GrammarQuoteTrailing','SkipLineSound'}: return s
    lines=s.splitlines()
    kill=set()
    for n,a,b in unused.get(m,[]):
        if a<0 or b>len(lines): continue
        chunk='\n'.join(lines[a:b])
        match=re.search(r'(?m)^(?:private |protected |noncomputable )?(?:lemma|theorem|def|abbrev) ([^\s(:{]+)',chunk)
        if not match or not n.endswith('.'+match[1]): continue
        if re.search(r'(?m)^(?:namespace|end |open |import |section )',chunk): continue
        if not lines[a].startswith(('/--','lemma ','theorem ','def ','abbrev ','private ','noncomputable ')): continue
        if a>0 and lines[a-1].endswith(' in') and lines[a-1].startswith(('open ','set_option ')): a-=1
        if m=='GrammarContextTape' and (match[1].lower().startswith('safe') or match[1].startswith('end')): continue
        kill.update(range(a,b))
    start=None
    for i,l in enumerate(lines):
        if l=='mutual': start=i
        if start is not None and l=='end':
            group=range(start,i+1)
            names=re.findall(r'(?m)^(?:lemma|theorem|def) (\w+)', '\n'.join(lines[start:i]))
            if names and not any(l.split('\t')[0]==base+m and l.split('\t')[1].split('.')[-1] in names for l in Path('used.log').read_text().splitlines()):
                kill.update(group)
            else:
                kill.difference_update(group)
            start=None
    # Preserve source-level tactics and implicit elaborator references.
    while True:
        before=len(kill)
        refs=set(re.findall(r"[\w']+",'\n'.join(l for i,l in enumerate(lines) if i not in kill)))
        for n,a,b in unused.get(m,[]):
            name=n.split('.')[-1]
            if a in kill and ((name in refs and m not in ('GrammarSpanColonAccept','GrammarLicensedStreamRun')) or name in ('blockColon','oneDash','oneOutside','oneQuestionBlock','oneSep','oneProp','empty','seq','bcast','sepProps','propsSep') or (name.startswith('safe') and 'safe_boundary' in s)):
                kill.difference_update(range(a,b))
                if a and lines[a-1].endswith(' in'): kill.discard(a-1)
        if len(kill)==before: break
    for n,a,b in unused.get(m,[]):
        if a in kill: removed.add(n)
    if not kill: return s
    return '\n'.join(l for i,l in enumerate(lines) if i not in kill)+'\n'
def expand(m):
    if m not in drop: return [base+m]
    result=[]
    for n in re.findall(r'(?m)^(?:public )?import ([\w.]+)',src[m]):
        result.extend(expand(n[len(base):]) if n.startswith(base) else [n])
    return list(dict.fromkeys(result))
for p in [*d.glob('*.lean'),d.with_suffix('.lean')]:
    if p.stem in drop:
        p.unlink()
        continue
    s=prune(p.stem,p.read_text())
    def rewrite(a):
        return '\n'.join('import '+n for n in expand(a[1]))
    s=re.sub(r'(?m)^import Tests\.Guards\.Proofs\.Section77\.(\w+) *$',rewrite,s)
    for n in drop:
        s=re.sub(r'(?m)^open L4YAML\.Tests\.Guards\.'+n+r'(?: +\(.*\))? *$','',s)
    s=re.sub(r'(?m)^mutual\s+end[ \t]*$','',s)
    s=re.sub(r'(?m)^open [^\n]+ in\s*(?=^end )','',s)
    s=s.replace('open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (PhaseCut)','open L4YAML.Tests.Guards.GrammarAlignedEntryPhase')
    s=s.replace('SourceColonFollower colon_fragment adOf','SourceColonFollower adOf')
    s=s.replace('open L4YAML.Tests.Guards.GrammarSpanColonAccept (fresh_flow_flags)','')
    if p.stem=='GrammarLicensedStreamRun':
        s=re.sub(r'(?ms)^inductive StreamCursor .*?(?=^(?:lemma |theorem |end |/--))','',s)
    p.write_text(s)

for p in d.glob('*.lean'):
    def select(a):
        names=[n for n in a[2].split() if a[1]+'.'+n not in removed]
        return 'open '+a[1]+' ('+' '.join(names)+')' if names else ''
    p.write_text(re.sub(r'(?m)^open (L4YAML\.Tests\.Guards\.\w+) \(([\w \x27]+)\)$',select,p.read_text()))

    def clean(a):
        items=[n for n in a[1].split() if n.removeprefix('L4YAML.Tests.Guards.') not in drop]
        return 'open '+' '.join(items) if items and items!=['in'] else ''
    p.write_text(re.sub(r'(?m)^open ([\w. ]+)$',clean,p.read_text()))
