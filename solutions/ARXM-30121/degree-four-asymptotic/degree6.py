"""Exact degree-six limiting-body certificate. Only the Python standard library is needed."""
from collections import deque
from fractions import Fraction
from itertools import product
from math import comb, factorial
from check import hull_geometry, partitions

# A bit mask is a subset of the variable roles. The listed masks are the
# maximal unqualified subsets; every other subset not contained in one qualifies.
WITNESSES = [
    ((4,1,1), (1,2,4)), ((3,1,1,1), (1,2,4,8)),
    ((4,1,1), (2,4)), ((3,1,1,1), (2,4,8)),
    ((5,1), (0,)), ((4,2), (0,)), ((3,3), (0,)),
    ((4,1,1), (0,)), ((2,2,2), (0,)), ((3,1,1,1), (0,)),
]
# For a closed facet inequality L(v)+b<=0, add alpha*(p1-p2) and
# beta*(p3-p4). Here pj counts variables whose jth pure power occurs.
# All unlisted facets take alpha=beta=0.
CORRECTIONS = {
    (-7,31,-24,6,-15,0):(7,0), (-6,15,-9,-1,-5,0):(6,0),
    (-5,15,-12,2,-5,0):(5,2), (-5,59,-45,16,-40,0):(5,0),
    (-2,5,-3,-1,1,-6):(2,0), (-2,8,-6,0,3,-18):(2,0),
    (-2,8,-6,2,-5,0):(2,0), (-2,20,-15,6,-15,0):(2,0),
    (-1,3,-2,0,-1,0):(1,0), (-1,5,-4,0,1,-6):(1,0),
    (-1,9,-7,2,-5,0):(1,0),
}


def box(shape):
    return list(product(*(range(a+1) for a in shape)))


def lower_point(shape, unauthorized):
    counts = [0]*5
    for x in box(shape):
        degree = sum(x)
        support = sum(1<<j for j,v in enumerate(x) if v)
        if 0 < degree < 6 and all((support & u) != support for u in unauthorized):
            counts[degree-1] += 1
    return tuple(counts)


def maximum_filter_weight(shape, form):
    divisors = box(shape)
    index = {x:i for i,x in enumerate(divisors)}
    source, sink = len(divisors), len(divisors)+1
    residual = [{} for _ in range(sink+1)]

    def edge(i,j,cap):
        residual[i][j], residual[j][i] = cap, 0

    alpha, beta = CORRECTIONS.get(form,(0,0))
    corrections = {1:alpha, 2:-alpha, 3:beta, 4:-beta}
    positive = 0
    for i,x in enumerate(divisors):
        d = sum(x)
        w = form[d-1] if 1 <= d <= 5 else 0
        if sum(v>0 for v in x) == 1:
            w += corrections.get(d,0)
        if w > 0:
            edge(source,i,w)
            positive += w
        elif w < 0:
            edge(i,sink,-w)
    for i,x in enumerate(divisors):
        for j,limit in enumerate(shape):
            if x[j] < limit:
                y = x[:j]+(x[j]+1,)+x[j+1:]
                edge(i,index[y],positive+1)

    flow = 0
    while True:
        parent = {source:source}
        queue = deque([source])
        while queue and sink not in parent:
            i = queue.popleft()
            for j,cap in residual[i].items():
                if cap and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if sink not in parent:
            return positive-flow
        path = []
        j = sink
        while j != source:
            i = parent[j]
            path.append((i,j))
            j = i
        augment = min(residual[i][j] for i,j in path)
        for i,j in path:
            residual[i][j] -= augment
            residual[j][i] += augment
        flow += augment


def main():
    threshold = [tuple(comb(6,i) if i>=j else 0 for i in range(1,6)) for j in range(1,7)]
    extra = [lower_point(sh,f) for sh,f in WITNESSES]
    assert len(set(threshold+extra)) == 16
    norm, facets = hull_geometry(threshold,extra)
    assert len(facets) == 29 and set(CORRECTIONS) <= facets
    shapes = list(partitions(6,6))
    for f in facets:
        for sh in shapes:
            assert maximum_filter_weight(sh,f) + f[-1] <= 0, (f,sh)
    vol = Fraction(norm,factorial(5))
    assert vol == Fraction(19159,10)
    print(f"16 attained or limiting profiles, {len(facets)} facets, {len(facets)*len(shapes)} exact maximum-closure checks.")
    print(f"Normalized volume {norm}; leading coefficient {vol}.")


if __name__ == "__main__":
    main()
