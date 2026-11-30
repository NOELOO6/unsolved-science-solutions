"""Tribone count and 120-degree fixed-tiling count by frontier recurrence."""
from collections import Counter
from itertools import combinations


def geometry(k):
    a = k*(3*k-1)//2
    b = a+k
    cells = set()
    for i in range(-b,b+1):
        for j in range(-b,b+1):
            h = 1-i-j
            delta = (i-j,j-h,h-i)
            if min(delta) >= 1-a and max(delta) <= b-1:
                cells.add((i,j,h))
    bones = []
    for p in cells:
        for v in ((1,-1,0),(1,0,-1),(0,1,-1)):
            tile = tuple(tuple(x+t*y for x,y in zip(p,v)) for t in (-1,0,1))
            if all(q in cells for q in tile):
                bones.append(tuple(sorted(tile)))
    return cells,bones


def rotate(p):
    return p[1],p[2],p[0]


def orbit(p):
    return p, rotate(p), rotate(rotate(p))


def quotient(cells, bones):
    projected = {p:min(orbit(p)) for p in cells}
    rep_tiles = []
    for tile in bones:
        rotations = [tuple(sorted(rotate(p) for p in tile))]
        rotations.append(tuple(sorted(rotate(p) for p in rotations[0])))
        if min(tile,*rotations) != tile:
            continue
        orbits = tuple(sorted(projected[p] for p in tile))
        if len(set(orbits)) == 3:
            rep_tiles.append(orbits)
    return set(projected.values()), rep_tiles


def ordering(cells, bones):
    # Compare axial, face-parallel and radial sweeps by largest live frontier.
    def frontier(order):
        ids = {p:i for i,p in enumerate(order)}
        ends = [i for i in range(len(order))]
        for tile in bones:
            s = sorted(ids[p] for p in tile)
            for j in s[1:]:
                ends[j] = min(ends[j],s[0])
        diffs = [0]*(len(order)+1)
        for j,i in enumerate(ends):
            diffs[i] += 1
            diffs[j] -= 1
        size = high = area = 0
        for d in diffs:
            size += d
            high = max(high,size)
            area += size
        return high,area
    keys = [
        lambda p:(p[0],p[1]), lambda p:(p[1],p[2]), lambda p:(p[2],p[0]),
        lambda p:(p[0]-p[1],p[2]),lambda p:(p[1]-p[2],p[0]),lambda p:(p[2]-p[0],p[1]),
        lambda p:(max(p),min(p),p),lambda p:(min(p),max(p),p),
        lambda p:(max(p)-min(p),p)]
    orders = [sorted(cells,key=f,reverse=r) for f in keys for r in (False,True)]
    return min(orders,key=frontier)


def indexed(k, fixed):
    cells,bones = geometry(k)
    if fixed:
        cells,bones = quotient(cells,bones)
    order = ordering(cells,bones)
    ids = {p:i for i,p in enumerate(order)}
    tiles = [tuple(sorted(ids[p] for p in tile)) for tile in bones]
    return order,tiles


def count(k, fixed=False, forbid=None):
    order, tiles = indexed(k,fixed)
    starts = [[] for _ in order]
    for x,y,z in tiles:
        if (x,y,z) != forbid:
            starts[x].append((1 | 1<<(y-x) | 1<<(z-x)))
    current = {0:1}
    for choices in starts:
        following = Counter()
        for mask,weight in current.items():
            if mask & 1:
                following[mask>>1] += weight
            else:
                for tile in choices:
                    if not (mask & tile):
                        following[(mask|tile)>>1] += weight
        current = following
    return current.get(0,0)


if __name__ == '__main__':
    import sys
    if len(sys.argv)>1:
        k = int(sys.argv[1])
        if '--cnf' in sys.argv:
            order,tiles = indexed(k,'--fixed' in sys.argv)
            incident = [[] for p in order]
            for index, tile in enumerate(tiles,1):
                for v in tile:
                    incident[v].append(index)
            clauses = list(incident)
            for choices in incident:
                clauses.extend((-a,-b) for a,b in combinations(choices,2))
            print('p cnf',len(tiles),len(clauses))
            for c in clauses:
                print(*c,0)
        elif '--input' in sys.argv:
            order,tiles = indexed(k,'--fixed' in sys.argv)
            print(len(order),len(tiles))
            for tile in tiles:
                print(*tile)
        else:
            print(count(k,'--fixed' in sys.argv))
    else:
        for k in (2,3):
            total,fixed = count(k),count(k,True)
            assert total == (2 if k==2 else 42705)
            assert (total-fixed)%3==0
            print(f"k={k} total={total} fixed={fixed}")
