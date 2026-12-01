"""Construct the global sunflowers independently from affine lines; check all incidences."""
from collections import Counter
from itertools import product
from math import gcd


def verify(p, dimension):
    points = list(product(range(p), repeat=dimension))
    indices = {x:i for i,x in enumerate(points)}
    h = (p-1)//2
    directions = [x for x in points if next((v for v in x if v),0)==1]
    by_center = [[] for _ in points]
    for v in directions:
        pivot = next(i for i,s in enumerate(v) if s)
        for origin in points:
            if origin[pivot]:
                continue
            row = [indices[tuple((a+j*b)%p for a,b in zip(origin,v))] for j in range(p)]
            # Two rooted edges at each point. The sets at starts i and i+1
            # coincide when attached to their shared pair of neighboring roots.
            for i,c in enumerate(row):
                for start in (i,i-1):
                    edge = tuple(sorted(row[(start+k)%p] for k in range(0,2*h+1)
                                        if k==0 or k%2==1))
                    assert c in edge
                    by_center[c].append(edge)
    incidence = Counter()
    for c,edges in enumerate(by_center):
        covered = [x for edge in edges for x in edge if x!=c]
        assert len(edges) == (len(points)-1)//h
        assert sorted(covered) == [x for x in range(len(points)) if x!=c]
        incidence.update(edges)
    assert all(v%2==0 for v in incidence.values())
    return len(points), sum(incidence.values())


for h in range(1,151):
    u,b,c = 2*h+1,4*(8*h+1),5*(10*h+1)
    assert gcd(gcd(u,b),c)==1 and (1-2*h+7*h*h)*u-2*h*h*b+h*h*c==1
examples = [verify(p,r) for p,r in ((5,2),(5,3),(13,2),(17,2))]
print('150 Wilson congruences;', sum(n for n,_ in examples), 'spanning stars,',
      sum(k for _,k in examples),'rooted edge incidences across four affine geometries')
