"""Finite graph homology over F2, using exact integer filtration values."""
from itertools import combinations
from math import inf


def distances(n, edges):
    d = [[0 if i==j else inf for j in range(n)] for i in range(n)]
    for i,j,w in edges:
        d[i][j] = d[j][i] = w
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j],d[i][k]+d[k][j])
    return d


def barcode(d, landmarks, witnesses=None):
    # A two-skeleton suffices for H0 and H1. Face dimension breaks filtration ties.
    filtration = []
    for size in (1,2,3):
        for simplex in combinations(landmarks,size):
            if witnesses is None:
                birth = max(d[a][b] for a in simplex for b in simplex)
            else:
                birth = min(max(d[w][a] for a in simplex) for w in witnesses)
            filtration.append((birth,size,simplex))
    filtration.sort()
    indices = {simplex:i for i,(_,_,simplex) in enumerate(filtration)}
    pivots = {}
    result = [[],[]]
    for time,size,simplex in filtration:
        if size==1:
            continue
        column = sum(1 << indices[simplex[:i]+simplex[i+1:]] for i in range(size))
        while column:
            low = column.bit_length()-1
            if low not in pivots:
                pivots[low] = column
                birth,_,_ = filtration[low]
                if birth<time:
                    result[size-2].append((birth,time))
                break
            column ^= pivots[low]
    return [sorted(bars) for bars in result]


def cycle_checks():
    checked = 0
    for n in range(3,25):
        vertices = list(range(n))
        d = [[min((i-j)%n,(j-i)%n) for j in vertices] for i in vertices]
        rips = barcode(d,vertices)[1]
        assert rips == ([(1,(n+2)//3)] if n>=4 else [])
        for q in range(1,n+1):
            m,rem = divmod(n,q)
            if rem or m<3:
                continue
            b,death = (q+1)//2,(q*((m+1)//2)+1)//2
            result = barcode(d,vertices[::q],vertices)[1]
            assert result == ([(b,death)] if b<death else []), (n,q,result,b,death)
            checked += 1
    return checked


def perturbation_and_nets():
    vertices = list(range(4))
    possible = list(combinations(vertices,2))
    subsets = [s for k in range(1,5) for s in combinations(vertices,k)]
    cases = 0
    for mask in range(1<<len(possible)):
        edges = [(a,b,1+(i%3)) for i,(a,b) in enumerate(possible) if mask>>i&1]
        d = distances(4,edges)
        if inf in d[0]:
            continue
        d2 = distances(4,[(a,b,w+1) for a,b,w in edges])
        assert max(abs(d[i][j]-d2[i][j]) for i in vertices for j in vertices)<=3
        independent = {frozenset(s) for s in subsets if all(d[a][b]>2 for a,b in combinations(s,2))}
        maximal = {s for s in independent if not any(s<t for t in independent)}
        nets = {s for s in independent if all(min(d[a][v] for a in s)<=2 for v in vertices)}
        assert nets==maximal
        # Find a spanning tree, then compute its additive detour bound.
        included = []
        for a,b,w in sorted(edges,key=lambda x:x[2]):
            if distances(4,included)[a][b]==inf:
                included.append((a,b,w))
        tree = distances(4,included)
        detour = sum(max(0,tree[a][b]-w) for a,b,w in edges if (a,b,w) not in included)
        for s in subsets:
            bars = barcode(d,s,vertices)[1]
            assert all(death-birth<=detour for birth,death in bars)
            assert not barcode(tree,s,vertices)[1]
        cases += 1
    return cases


def obstructions():
    for n in range(3,8):
        v = list(range(n))
        d = [[int(i!=j) for j in v] for i in v]
        for k in range(1,n+1):
            for landmarks in combinations(v,k):
                assert not barcode(d,landmarks,v)[1]
        path = [(i,i+1,3) for i in range(n-1)]
        d1 = distances(n,path)
        d2 = distances(n,[(a,b,w+1) for a,b,w in path])
        ends = [0,n-1]
        assert barcode(d1,ends,ends)[0] == [(0,3*(n-1))]
        assert barcode(d2,ends,ends)[0] == [(0,4*(n-1))]


if __name__=="__main__":
    print(cycle_checks(),"cycle landmark grids, each checked by full boundary reduction")
    print(perturbation_and_nets(),"connected four-vertex graph supports with weighted nets and tree checks")
    obstructions()
    print("Equilateral and sharp path witnesses passed")
