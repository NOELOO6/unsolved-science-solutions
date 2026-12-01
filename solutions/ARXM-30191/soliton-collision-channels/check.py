"""Independent finite tests for the electrical, NP and amplitude criteria."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

rng = Random(13041182)
signs = (-1, 1)


def solve(matrix, rhs):
    a = [[F(x) for x in row] + [F(y)] for row, y in zip(matrix, rhs)]
    for k in range(len(a)):
        i = next(i for i in range(k, len(a)) if a[i][k])
        a[k], a[i] = a[i], a[k]
        a[k] = [x / a[k][k] for x in a[k]]
        for j, row in enumerate(a):
            if j != k:
                a[j] = [x - row[k] * y for x, y in zip(row, a[k])]
    return [row[-1] for row in a]


def currents(n, edges, lead_sums):
    if sum(lead_sums):
        return None
    mat = [[F(0)] * n for _ in range(n)]
    for i, j, length in edges:
        for a, b in ((i, j), (j, i)):
            mat[a][a] += F(1, length)
            mat[a][b] -= F(1, length)
    heights = solve([row[:-1] for row in mat[:-1]], lead_sums[:-1]) + [0]
    return tuple((heights[j] - heights[i]) / F(length) for i, j, length in edges)


def enumerate_heights(n, edges):
    result = {}
    for slopes in product(signs, repeat=len(edges)):
        heights = {0: 0}
        divergence = [0] * n
        for (i, j, _), s in zip(edges, slopes):
            divergence[i] -= s
            divergence[j] += s
        for _ in range(n):
            for (i, j, length), s in zip(edges, slopes):
                if i in heights and j not in heights:
                    heights[j] = heights[i] + s * length
                elif j in heights and i not in heights:
                    heights[i] = heights[j] - s * length
        if all(heights[j] - heights[i] == s * l for (i,j,l), s in zip(edges, slopes)):
            key = tuple(divergence)
            assert key not in result
            result[key] = slopes
    return result


electrical = polygons = tree_checks = cubic = 0
for _ in range(32):
    n = rng.randrange(2, 6)
    edges = [(rng.randrange(j), j, rng.randrange(1, 5)) for j in range(1, n)]
    edges += [(*rng.sample(range(n), 2), rng.randrange(1, 5)) for _ in range(rng.randrange(3))]
    actual = enumerate_heights(n, edges)
    for b in list(actual) + [tuple(rng.randrange(-3, 4) for _ in range(n-1)) for _ in range(10)]:
        if len(b) < n:
            b += (-sum(b),)
        response = currents(n, edges, b)
        permitted = all(abs(x) == 1 for x in response)
        assert permitted == (b in actual)
        if permitted:
            assert response == actual[b]
        electrical += 1

for _ in range(100):
    n = rng.randrange(3, 8)
    lengths = [rng.randrange(1, 9) for _ in range(n)]
    graph = [(i, (i+1) % n, l) for i, l in enumerate(lengths)]
    actual = enumerate_heights(n, graph)
    possible = {0}
    for l in lengths:
        possible |= {t+l for t in possible}
    assert bool(actual) == (sum(lengths) % 2 == 0 and sum(lengths)//2 in possible)
    for b, slopes in actual.items():
        completions = 1
        for val in b:
            completions *= sum(sum(pair) == val for pair in product(signs, repeat=2))
        assert completions == 2**sum(s == slopes[i-1] for i,s in enumerate(slopes))
    polygons += 1

for n in range(1, 6):
    for _ in range(4):
        edges = [(rng.randrange(j), j, 1) for j in range(1,n)]
        internal = Counter(k for i,j,_ in edges for k in (i,j))
        leads = [1 + (internal[v]+1) % 2 for v in range(n)]
        degrees = [leads[v] + internal[v] for v in range(n)]
        total = 0
        for b in enumerate_heights(n, edges):
            ways = 1
            for v, demand in enumerate(b):
                ways *= sum(sum(a)==demand for a in product(signs, repeat=leads[v]))
            total += ways
        expected = comb(degrees[0], degrees[0]//2)
        for d in degrees[1:]:
            expected *= comb(d-1,d//2)
        assert total == expected
        tree_checks += 1

def nonlin(z):
    return z * (z.real**2+z.imag**2)

for d in range(2,8):
    for _ in range(40):
        phases = [rng.choice([1,-1,1j,-1j]) for _ in range(d)]
        z, w = [complex(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(2)]
        values = [phase*z for phase in phases]
        assert all(nonlin(x)==phase*nonlin(z) for phase,x in zip(phases,values))
        assert (sum(phase*w for phase in phases)==0) == (sum(phases)==0 or not w)
        cubic += 1

print(electrical, 'electrical tests,', polygons, 'partition polygons,',
      tree_checks, 'tree counts,', cubic, 'cubic phase checks')
