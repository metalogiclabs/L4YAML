from mathgraph_check.repair import Repair
rows = [s.strip().split('|') for s in open('/tmp/raw') if '|' in s]
print('observed',len(rows))
assert len(rows)==114
