"""Independent coloring and disjoint-packing recurrences on small graphs."""
from functools import lru_cache
from itertools import combinations
from random import Random


def complement(g):
    all_vertices = (1 << len(g))-1
    return tuple(all_vertices ^ (1 << i) ^ v for i,v in enumerate(g))


def class_masks(g,k):
    ok = [True]*(1 << len(g))
    for mask in range(1,len(ok)):
        bit = mask & -mask
        rest = mask ^ bit
        ok[mask] = ok[rest] and all((v & mask).bit_count() <= k
                                   for i,v in enumerate(g) if mask >> i & 1)
    return ok


def chromatic(g,k):
    ok = class_masks(g,k)
    @lru_cache(None)
    def color(mask):
        if not mask or ok[mask]:
            return int(bool(mask))
        low = mask & -mask
        rem = mask ^ low
        group = rem
        best = mask.bit_count()
        while True:
            if ok[group | low]:
                best = min(best,1+color(rem ^ group))
            if not group:
                return best
            group = (group-1) & rem
    return color(len(ok)-1)


def packing(g,k):
    s = k+1
    valid = class_masks(complement(g),k)
    blocks = [m for m in range(1,len(valid)) if m.bit_count()>s and valid[m]]
    @lru_cache(None)
    def pack(remaining):
        return max((b.bit_count()-s+pack(remaining^b) for b in blocks if b & remaining == b), default=0)
    return pack(len(valid)-1)


def graph(n,edges):
    rows = [0]*n
    for i,j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def triangle_free(g):
    return not any(g[i] & g[j] for i in range(len(g)) for j in range(i) if g[i] >> j & 1)


def verify():
    graphs = set()
    for n in range(1,6):
        pairs = list(combinations(range(n),2))
        for bits in range(1 << len(pairs)):
            g = graph(n,[edge for i,edge in enumerate(pairs) if bits >> i & 1])
            if triangle_free(g):
                graphs.add(g)
    rng = Random(21232)
    for n in range(6,9):
        for _ in range(10):
            edges = list(combinations(range(n),2)); rng.shuffle(edges)
            chosen = []
            for edge in edges:
                if rng.randrange(3) and triangle_free(graph(n,chosen+[edge])):
                    chosen.append(edge)
            graphs.add(graph(n,chosen))
    checks = strict = 0
    for g in sorted(graphs):
        for k in (1,2,3):
            n,s = len(g),k+1
            b = packing(g,k)
            for extra in range(3):
                actual = chromatic(complement(g+(0,)*extra),k)
                assert actual == (n+extra-b+s-1)//s
                checks += 1
            strict += b>0
    cycles = 0
    for k in (1,2,3):
        for n in (5,7,9,11):
            g = graph(n,[(i,(i+1)%n) for i in range(n)])
            b = packing(g,k)
            s = k+1
            expected = 2 if n == s+2 else n//(s+1)
            assert b == expected
            cycles += 1
    print(f'{len(graphs)} triangle-free graphs, {checks} exact padded colorings, '
          f'{strict} positive packings, {cycles} exact odd-cycle bonuses')


if __name__ == '__main__':
    verify()
