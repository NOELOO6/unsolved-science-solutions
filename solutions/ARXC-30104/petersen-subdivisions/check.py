"""Exact certificates for the six perfect-matchings model of the Petersen graph."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

VERTICES = list(combinations(range(5), 2))
EDGES = [(i, j) for i, j in combinations(range(10), 2) if set(VERTICES[i]).isdisjoint(VERTICES[j])]
MATCHINGS = [frozenset(s) for s in combinations(range(15), 5)
             if len({v for e in s for v in EDGES[e]}) == 10]


def cycles(k):
    """Enumerate simple cycles once, modulo rotation and reversal."""
    adjacency = {v: [] for v in range(10)}
    for e, (u, v) in enumerate(EDGES):
        adjacency[u].append((v,e))
        adjacency[v].append((u,e))
    def paths(vs, es):
        for w, e in adjacency[vs[-1]]:
            if len(vs) == k:
                if w == vs[0] and vs[1] < vs[-1]:
                    yield frozenset(es + [e])
            elif w > vs[0] and w not in vs:
                yield from paths(vs + [w], es + [e])
    return [c for root in adjacency for c in paths([root], [])]


def rank(matrix):
    rows = [[Fraction(x) for x in r] for r in matrix]
    pivot = 0
    for j in range(len(rows[0])):
        k = next((k for k in range(pivot, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[pivot], rows[k] = rows[k], rows[pivot]
        for r in range(pivot+1, len(rows)):
            scale = rows[r][j] / rows[pivot][j]
            rows[r] = [x-scale*y for x, y in zip(rows[r], rows[pivot])]
        pivot += 1
    return pivot


def action():
    result = []
    for permutation in permutations(range(5)):
        vertices = [VERTICES.index(tuple(sorted(permutation[k] for k in v))) for v in VERTICES]
        edges = [EDGES.index(tuple(sorted((vertices[u], vertices[v])))) for u, v in EDGES]
        result.append(tuple(MATCHINGS.index(frozenset(edges[e] for e in m)) for m in MATCHINGS))
    assert len(set(result)) == 120
    return result


def cycle_type(perm):
    remaining = set(range(len(perm)))
    sizes = []
    while remaining:
        v = next(iter(remaining))
        size = 0
        while v in remaining:
            remaining.remove(v)
            size += 1
            v = perm[v]
        sizes.append(size)
    return tuple(sorted(sizes))


def assignments(total, slots):
    if slots == 1:
        yield (total,)
        return
    for first in range(total+1):
        for tail in assignments(total-first, slots-1):
            yield (first,) + tail


def lengths(labels):
    return tuple(1 + sum(labels[i] for i, m in enumerate(MATCHINGS) if e in m) for e in range(15))


def diameter_if_geodetic(edge_lengths):
    graph = [[] for _ in VERTICES]
    for (u,v), length in zip(EDGES, edge_lengths):
        for _ in range(length-1):
            w = len(graph)
            graph.append([u])
            graph[u].append(w)
            u = w
        graph[u].append(v)
        graph[v].append(u)
    diameter = 0
    for root in range(len(graph)):
        distance = [-1]*len(graph)
        ways = [0]*len(graph)
        distance[root], ways[root] = 0, 1
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if distance[v] < 0:
                    distance[v] = distance[u]+1
                    queue.append(v)
                if distance[v] == distance[u]+1:
                    ways[v] += ways[u]
        if any(c != 1 for c in ways):
            return None
        diameter = max(diameter, max(distance))
    return diameter


def coefficient(cycle_lengths, total):
    ways = [1] + [0]*total
    for length in cycle_lengths:
        for i in range(length, total+1):
            ways[i] += ways[i-length]
    return ways[total]


def check():
    five, six = cycles(5), cycles(6)
    assert (len(MATCHINGS), len(five), len(six)) == (6, 12, 10)
    assert all(len(a & b) == 1 for a, b in combinations(MATCHINGS, 2))
    assert all(sum(e in m for m in MATCHINGS) == 2 for e in range(15))
    assert all(sorted(len(c & m) for m in MATCHINGS) == [0,2,2,2,2,2] for c in five)
    assert all(len(c & m) == 2 for c in six for m in MATCHINGS)
    assert all(len([c for c in five if not m & c]) == 2 for m in MATCHINGS)
    sides = []
    for matching in MATCHINGS:
        complements = [c for c in five if not matching & c]
        side = {v for e in complements[0] for v in EDGES[e]}
        other = {v for e in complements[1] for v in EDGES[e]}
        assert len(side) == len(other) == 5 and not side & other
        assert all(((u in side) != (v in side)) == (e in matching)
                   for e, (u, v) in enumerate(EDGES))
        sides.append(side)
    for u, v in combinations(range(10), 2):
        assert sum((u in s) != (v in s) for s in sides) == (2 if (u,v) in EDGES else 4)
    induced = 0
    for e, f in combinations(range(15), 2):
        if any({e, f} <= c for c in five):
            continue
        assert all(u != v and tuple(sorted((u, v))) not in EDGES for u in EDGES[e] for v in EDGES[f])
        assert all(not {e,f} <= m for m in MATCHINGS)
        induced += 1
    assert induced
    matrix = [[int(e in c)-int(e in six[0]) for e in range(15)] for c in six[1:]]
    assert rank(matrix) == 9
    group = action()
    counts = Counter(cycle_type(p) for p in group)
    print('Cycle index:', sorted(counts.items()))
    split = []
    for total in range(9):
        labelings = list(assignments(total,6))
        assert len(labelings) == comb(total+5,5)
        reps = {min(tuple(x[i] for i in p) for p in group) for x in labelings}
        fixed_sum = sum(freq*coefficient(typ, total) for typ, freq in counts.items())
        assert len(reps)*120 == fixed_sum
        assert all(diameter_if_geodetic(lengths(x)) == total+2 for x in reps)
        partitions = {tuple(sorted(x)) for x in reps}
        print(f'D={total+2}: {len(labelings)} labelled, {len(reps)} orbits, {len(partitions)} partitions')
        if total == 6:
            assert len(reps) == 12 and len(partitions) == 11
            split = sorted(x for x in reps if sorted(x) == [0,0,1,1,2,2])
    assert len(split) == 2
    print('Inequivalent diameter-eight representatives of the same partition:', split)


if __name__ == '__main__':
    check()
