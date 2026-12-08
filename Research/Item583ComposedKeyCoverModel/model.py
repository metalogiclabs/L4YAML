"""Finite structural model: canonical typed stacks at widths 0..5.
Not a grammar derivation or a reachable scanner census.
1 = mapping, 2 = sequence; sentinel omitted.
"""
from itertools import product
from collections import Counter

counts = Counter()
for kinds in product(range(3), repeat=6):
    stack = [(j,t) for j,t in enumerate(kinds) if t]
    maps = {j for j,t in stack if t==1}
    for nv in maps:
        upper = [(j,t) for j,t in reversed(stack) if j>nv]
        lower = [(j,1) for j in sorted(maps,reverse=True) if j<nv]
        joint = upper + [(nv,1)] + lower
        counts["key_witnesses"] += 1
        assert maps <= {j for j,t in joint if t==1}
        if not maps <= {j for j,t in upper+[(nv,1)] if t==1}:
            counts["lower_required"] += 1
        for k in maps:
            if k>nv:
                counts["above"] += 1
                assert (k,1) in upper
                surviving = upper[upper.index((k,1))+1:]
                new = [(k,1)]+surviving+[(nv,1)]+lower
                assert {j for j in maps if j<=k} <= {j for j,t in new if t==1}
            elif k<nv:
                counts["below"] += 1
                assert (k,1) in lower
            else:
                counts["own"] += 1
assert counts == Counter(key_witnesses=1458, own=1458, above=1215,
                         below=1215, lower_required=793)
print(dict(counts))
