"""Exact finite checks for the symmetry-number manuscript. Standard library only."""
from itertools import combinations, permutations, product
from math import comb
from random import Random


def group_reflections(group, multiply, unit):
    inverse = {x: next(y for y in group if multiply(x, y) == unit) for x in group}
    return [[group.index(multiply(multiply(g, inverse[x]), g)) for x in group] for g in group]


def exercise_odd_group():
    # Nonabelian semidirect product C7 ⋊ C3, acting by multiplication by 2.
    group = list(product(range(7), range(3)))

    def multiply(x, y):
        return ((x[0] + 2**x[1] * y[0]) % 7, (x[1] + y[1]) % 3)

    reflections = group_reflections(group, multiply, (0, 0))
    assert all(sorted(column) == list(range(21)) for column in zip(*reflections))
    for center, mapping in enumerate(reflections):
        assert [i for i, j in enumerate(mapping) if i == j] == [center]
        assert all(mapping[j] == i for i, j in enumerate(mapping))
    rng = Random(21)
    for _ in range(256):
        chosen = {i for i in range(21) if rng.randrange(2)}
        overlaps = [sum(row[i] in chosen for i in chosen) for row in reflections]
        assert sum(overlaps) == len(chosen)**2
        assert all(value % 2 == (g in chosen) for g, value in enumerate(overlaps))
        if 0 < len(chosen) < 21:
            assert max(overlaps) * 21 > len(chosen)**2


def exercise_quaternions():
    # Index 0,1,2,3 denotes the axes 1,i,j,k.
    group = list(product((1, -1), range(4)))

    def multiply(x, y):
        s, i = x
        t, j = y
        if i == 0 or j == 0:
            return (s*t, i+j)
        if i == j:
            return (-s*t, 0)
        sign = 1 if (i, j) in ((1, 2), (2, 3), (3, 1)) else -1
        return (s*t*sign, 6-i-j)

    reflections = group_reflections(group, multiply, (1, 0))

    def worst(mask):
        return max(sum((mask >> i & 1) == color == (mask >> j & 1)
                       for i, j in enumerate(row))
                   for row in reflections for color in (0, 1))

    assert worst(15) == min(worst(mask) for mask in range(256)) == 1


def harmonic_trace(dimension, negatives, degree):
    def homogeneous(k):
        if k < 0:
            return 0
        pos = dimension-negatives
        return sum((-1)**j * comb(negatives+j-1, j)
                   * comb(pos+k-j-1, k-j) for j in range(k+1))
    return homogeneous(degree) - homogeneous(degree-2)


def harmonic_checks():
    for d in range(4, 11):
        for degree in range(17):
            axis = harmonic_trace(d, d-1, degree)
            assert axis == (-1)**degree * comb(degree+d-3, d-3)
            codim_two = harmonic_trace(d, 2, degree)
            if d == 4:
                expected = int(degree % 2 == 0)
            else:
                expected = sum(comb(d-5+degree-2*j, d-5) for j in range(degree//2+1))
            assert codim_two == expected >= 0
    n = 2**20
    dim = 4*n*(n+1)*(2*n+1)//6
    trace_magnitude = n*(n+1)
    assert trace_magnitude**2 >= 8192*32*dim
    assert trace_magnitude+256*n*dim <= 2**51*trace_magnitude
    assert 4*51 < 8192-1 and dim > 8


def tetrahedral_check():
    group = list(permutations(range(4)))
    pairs = list(combinations(range(4), 2))
    parity = {g: sum(g[i] > g[j] for i, j in pairs) % 2 for g in group}
    counts = []
    for s in group[1:]:
        for color in (0, 1):
            hits = 0
            for g in group:
                orbit = [g]
                current = tuple(s[i] for i in g)
                while current != g:
                    orbit.append(current)
                    current = tuple(s[i] for i in current)
                for pair in pairs:
                    hits += all((parity[h] ^ (h[0] in pair)) == color for h in orbit)
            counts.append(hits)
    assert len(counts) == 46 and max(counts) == len(pairs)*len(group)//6


if __name__ == "__main__":
    exercise_odd_group()
    exercise_quaternions()
    harmonic_checks()
    tetrahedral_check()
    print("Order-21 midpoints and parity, all Q8 colorings, harmonic traces, "
          "Gaussian net budget, and 46 tetrahedral symmetry/color pairs passed.")
