import yaml
from yaml.events import SequenceStartEvent, SequenceEndEvent, AliasEvent, ScalarEvent
from collections import Counter
def resolve(s,at_end):
    edges=[]; env={}; stack=[]
    for event in yaml.parse(s,Loader=yaml.CLoader):
        if isinstance(event,SequenceEndEvent):
            idx,name=stack.pop()
            if at_end and name: env[name]=idx
            continue
        if isinstance(event,AliasEvent): v=env[event.anchor]
        elif isinstance(event,ScalarEvent): v=None
        elif isinstance(event,SequenceStartEvent):
            v=len(edges); edges.append([])
            if not at_end and event.anchor: env[event.anchor]=v
        else: continue
        if stack: edges[stack[-1][0]].append(v)
        if isinstance(event,SequenceStartEvent): stack.append((v,event.anchor))
    def show(v,seen):
        if v is None:return 's'
        if v in seen:return 'cycle'
        return '['+','.join(show(x,seen|{v}) for x in edges[v])+']'
    return show(0,set())
rows=[s.strip().split('|') for s in open('/tmp/raw') if s.startswith('[&')]
assert len(rows)==36
print("LibYAML",yaml._yaml.get_version_string())
stats=Counter()
for idx,(s,raw,actual) in enumerate(rows):
    start=resolve(s,False)
    kind=['nested','recursive','siblings'][idx%3]
    if idx<12:print(kind,s,raw,actual,start)
    if 'cycle' in start and '*' in actual: outcome='residual'
    elif start==actual: outcome='agree'
    else: outcome='different'
    stats[kind,outcome]+=1
    if kind=='nested':
        assert actual==resolve(s,True)
print('BINDINGS',stats)
assert stats['nested','different']==6 and stats['siblings','agree']==12
