"""Exact finite checks for odd-cycle exclusive sum labelings. Standard library."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb


def best_packing(candidates, clash):
    """Return a largest compatible subfamily, using the remaining-size bound."""
    def extend(family, picked):
        best = picked
        for i, cycle in enumerate(family):
            if len(picked) + len(family) - i <= len(best):
                break
            tail = [other for other in family[i+1:] if not clash(cycle, other)]
            selection = extend(tail, picked + [cycle])
            if len(selection) > len(best):
                best = selection
        return best
    return extend(candidates, [])


def rainbow(size):
    def vertices(order):
        return frozenset(sum(1 << order[(i+j) % size] for j in range(1, size, 2))
                         for i in range(size))
    cycles = sorted({vertices((0,) + tail) for tail in permutations(range(1, size))},
                    key=sorted)
    base = cycles[0]
    def clash(a, b, induced):
        return not a.isdisjoint(b) or (induced and any(not (x & y) for x in a for y in b))
    for induced in (True, False):
        remaining = [c for c in cycles[1:] if not clash(base, c, induced)]
        best = [base] + best_packing(remaining, lambda a, b: clash(a, b, induced))
        expected = {3: (1, 1), 5: (1, 2), 7: (3, 5)}[size][not induced]
        assert len(best) == expected
        if size == 7:
            assert len(cycles) == 360
            assert len(remaining) == (2 if induced else 121)
            print("heptagons", "exclusive" if induced else "ordinary",
                  [sorted(c) for c in best])


def formal_cycles(size, k, units):
    groups = defaultdict(dict)
    for word in product(range(k), repeat=size):
        if any(c == word[i-1] for i, c in enumerate(word)):
            continue
        vector = tuple(sum((1 if j % 2 == 0 else -1) for j, c in enumerate(word) if c == i)
                       for i in range(k))
        ordered = []
        for c in word:
            ordered.append(vector)
            vector = tuple(2*int(i == c)-v for i, v in enumerate(vector))
        assert vector == ordered[0]
        vertices = frozenset(ordered)
        if len(vertices) != size:
            continue
        def add(a, b):
            return tuple(x+y for x, y in zip(a, b))
        chord = any(add(ordered[i], ordered[j]) in units for i, j in combinations(range(size), 2)
                    if j-i not in (1, size-1))
        assert not chord  # all valid 3- and 5-vertex patterns at these budgets
        key = tuple(v % 2 for v in vector)
        assert all(tuple(x % 2 for x in v) == key for v in vertices)
        groups[key][vertices] = ordered
    return groups


def capacity(k):
    units = {tuple(2*int(i == c) for i in range(k)) for c in range(k)}
    tri = formal_cycles(3, k, units)
    pent = formal_cycles(5, k, units)
    support = sorted(set(tri) | set(pent))
    for induced in (True, False):
        def clash(a, b):
            if not a.isdisjoint(b):
                return True
            return induced and any(tuple(x+y for x, y in zip(v, w)) in units
                                   for v in a for w in b)
        full = []
        for key in support:
            if key in tri:
                assert len(tri[key]) == 1
                triangle = next(iter(tri[key]))
                assert all(not triangle.isdisjoint(c) for c in pent[key])
            best = best_packing(list(pent[key]), clash)
            expected = {1: int(k >= 3), 3: int(k >= 4), 5: 1 if induced else 2}[sum(key)]
            assert len(best) == expected
            full.extend(pent[key][c] for c in best)
        total = (k if k >= 3 else 0) + (comb(k, 3) if k >= 4 else 0)
        total += (1 if induced else 2)*comb(k, 5)
        assert len(full) == total
        verify_numeric(full, k, induced)
        # Fill all possible triangles, plus pentagons in the other sectors.
        mixed = [next(iter(options.values())) for options in tri.values()]
        mixed.extend(c for c in full if sum(x % 2 for x in c[0]) != 3)
        verify_numeric(mixed, k, induced)
    print("verified witness budget", k)


def verify_numeric(cycles, k, induced):
    powers = [17**j for j in range(k)]
    shift = 20 * max(powers, default=1)
    witness = {2*shift + 2*q for q in powers}
    vertices = []
    edges = set()
    for cycle in cycles:
        numeric = [shift + sum(a*b for a, b in zip(v, powers)) for v in cycle]
        edges.update(tuple(sorted((a, numeric[i-1]))) for i, a in enumerate(numeric))
        vertices.extend(numeric)
    assert len(set(vertices)) == len(vertices) and not witness.intersection(vertices)
    assert all(v > 0 for v in vertices)
    if induced:
        labels = set(vertices) | witness
        realized = {(a, b) for a, b in combinations(sorted(labels), 2) if a+b in labels}
        assert realized == edges and all(a+b in witness for a, b in edges)
    else:
        assert all(a+b in witness for a, b in edges)


if __name__ == "__main__":
    for k in range(1, 6):
        capacity(k)
    for length in (3, 5, 7):
        rainbow(length)
