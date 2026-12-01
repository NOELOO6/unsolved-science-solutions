"""Exact complement-stripping tests and all labeled graphs through six vertices."""
from itertools import combinations, permutations


def adjacency(n,edges):
    rows = [0]*n
    for a,b in edges:
        rows[a] |= 1<<b
        rows[b] |= 1<<a
    return rows


def edges_of(rows):
    return [(v,w) for v,row in enumerate(rows) for w in range(v) if row>>w & 1]


def score(rows,deleted):
    return min(sum(bool(row & ~mask) for i,row in enumerate(rows) if not (mask>>i & 1))
               for mask in deleted)


def critical(rows,r,m):
    deleted = [sum(1<<v for v in group) for group in combinations(range(len(rows)),r)]
    if score(rows,deleted)<=m:
        return False
    for i,j in edges_of(rows):
        copy = list(rows)
        copy[i] ^= 1<<j
        copy[j] ^= 1<<i
        if score(copy,deleted)>m:
            return False
    return True


def model(m,h):
    edges = [(v,2+j) for v in (0,1) for j in range(m-h)]
    tail = 2+m-h
    edges += [(v,tail+v*h+j) for v in (0,1) for j in range(h)]
    return adjacency(m+h+2,edges)


def special(m,h):
    if (m,h)==(2,1):
        return adjacency(5,[(0,1),(2,3),(3,4),(4,2)])
    if (m,h)==(3,0):
        return adjacency(5,[(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)])
    if (m,h)==(3,1):
        return adjacency(6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)])
    return None


def census():
    total = extrema = 0
    for n in range(2,7):
        pairs = list(combinations(range(n),2))
        bits = {edge:1<<j for j,edge in enumerate(pairs)}
        expected = {}
        for m in range(2,n-1):
            h = n-m-2
            possible = [model(m,h),special(m,h)] if 0<=h<=m else []
            expected[m] = set()
            for mat in filter(lambda x:x is not None,possible):
                edges = edges_of(mat)
                for perm in permutations(range(n)):
                    expected[m].add(sum(bits[tuple(sorted((perm[i],perm[j])))] for i,j in edges))
        seen = {m:set() for m in expected}
        deletion = [1<<i for i in range(n)]
        scores = bytearray(1<<len(pairs))
        for mask in range(1<<len(pairs)):
            rows = adjacency(n,(e for j,e in enumerate(pairs) if mask>>j & 1))
            scores[mask] = score(rows,deletion)
            total += 1
            if not all(rows):
                continue
            for m in expected:
                if scores[mask]<=m or mask.bit_count()<2*m:
                    continue
                if any(scores[mask^(1<<j)]>m for j in range(len(pairs)) if mask>>j & 1):
                    continue
                assert mask.bit_count()==2*m and mask in expected[m]
                seen[m].add(mask)
                extrema += 1
        assert seen==expected
    return total,extrema


def main():
    total,extrema = census()
    for m in range(2,8):
        for h in range(m+1):
            assert critical(model(m,h),1,m)
    for q in range(1,5):
        for m in range(q,q+3):
            # Cyclic, overlapping m-subsets of the page side.
            page_count = m+2
            graph = adjacency(q+page_count,[(v,q+(v+j)%page_count) for v in range(q) for j in range(m)])
            assert critical(graph,q-1,m)
    print(f"{total} labeled graphs classified through order 6; {extrema} labeled isolate-free one-spare extremizers recognized.")


if __name__=="__main__":
    main()
