"""Exhaustive base cases of the three-hole triangular torus theorem (Python 3).

Translation places one hole at site 0. Vertex 3*j+i has color i in column j.
No other symmetry reductions are used. Print the number of seed minima of each size.
"""
from itertools import combinations
from collections import Counter
import json

def minimum(b, holes):
    live = [x for x in range(3*b) if x not in holes]
    neighbors = {}
    for v in live:
        j,i = divmod(v,3)
        adjacent = [3*j+(i+d)%3 for d in (-1,1)] + [3*((j+d)%b)+i for d in (-1,1)]
        neighbors[v] = sum(1<<w for w in adjacent if w not in holes)
    full = sum(1<<v for v in live)
    def fills(seed):
        active = sum(1<<v for v in seed)
        while True:
            new = active
            for v in live:
                if (active & neighbors[v]).bit_count() >= 2:
                    new |= 1<<v
            if new == full: return True
            if new == active: return False
            active = new
    # Restoring the three holes proves the intact-torus lower bound.
    for k in range(b//2+1,len(live)+1):
        if any(fills(seed) for seed in combinations(live,k)): return k
    raise AssertionError('The full set must fill.')

if __name__ == '__main__':
    rows = {}
    for b in (3,4,5,6):
        counts=Counter(minimum(b,{0,x,y}) for x,y in combinations(range(1,3*b),2))
        assert min(counts)==b//2+1 and max(counts)==(b+1)//2+1
        rows[b]=dict(counts)
    print(json.dumps(dict(summary='All anchored triples at lengths three through six checked',counts=rows)))
