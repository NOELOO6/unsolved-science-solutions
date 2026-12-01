"""Exact graph-energy comparison using ascending integer coefficient tuples."""
from fractions import Fraction
from math import comb, gcd
import json
import sys


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(p, q, scale=1):
    out = list(p) + [0] * max(0, len(q) - len(p))
    for j, a in enumerate(q):
        out[j] += scale * a
    return trim(out)


def mul(p, q):
    out = [0] * (len(p) + len(q))
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i+j] += a*b
    return trim(out)


def product(factors):
    out = (1,)
    for f in factors:
        out = mul(out, f)
    return out


def primitive(p):
    p = trim(p)
    if not p:
        return p
    common = gcd(*p)
    if p[-1] < 0:
        common = -common
    return tuple(x // common for x in p)


def poly_gcd(a, b):
    """Primitive pseudo-remainders preserve the gcd in Q[x]."""
    a, b = primitive(a), primitive(b)
    while b:
        while a and len(a) >= len(b):
            offset = len(a) - len(b)
            left, right = b[-1], a[-1]
            common = gcd(left, right)
            a = primitive(add([v*(left//common) for v in a],
                              (0,)*offset + b, -right//common))
        a, b = b, a
    return a


def quotient(a, b):
    assert b and b[-1] == 1
    out = [0] * max(0, len(a)-len(b)+1)
    while len(a) >= len(b):
        shift = len(a)-len(b)
        out[shift] = a[-1]
        a = add(a, (0,)*shift+b, -a[-1])
    assert not a
    return trim(out)


def from_sums(sums):
    """Newton identities, sums[0] is the desired degree."""
    coefs = [1]
    for i in range(1, sums[0]+1):
        a = -sum(coefs[i-j]*sums[j] for j in range(1, i+1))
        assert a % i == 0
        coefs.append(a//i)
    return tuple(reversed(coefs))


def graph_poly(n, edges):
    """Use traces of powers of the symmetric adjacency matrix."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v and v not in adj[u]):
            raise ValueError("Expected distinct edges of a simple graph")
        adj[u].add(v)
        adj[v].add(u)
    mat = [[int(i == j) for j in range(n)] for i in range(n)]
    sums = [n]
    for _ in range(n):
        mat = [[sum(mat[v][j] for v in adj[i]) for j in range(n)] for i in range(n)]
        sums.append(sum(row[i] for i, row in enumerate(mat)))
    return from_sums(sums)


def power_sums(p, limit):
    n = len(p)-1
    a = tuple(reversed(p))
    sums = [n]
    for i in range(1, limit+1):
        val = sum(a[j]*sums[i-j] for j in range(1, min(i, n+1)))
        if i <= n:
            val += i*a[i]
        sums.append(-val)
    return sums


def variations(seq):
    signs = [x > 0 for x in seq if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def roots_above(p, num, den=1):
    """Descartes is exact for real-rooted p. Count roots strictly above num/den."""
    if num == 0:
        return variations(p)
    # Homogeneous Taylor shift: den^n p((y+num)/den).
    n = len(p)-1
    a = [p[i] * den**(n-i) for i in range(n+1)]
    for i in range(n):
        for j in range(n-1, i-1, -1):
            a[j] += num*a[j+1]
    return variations(a)


def subset_poly(p):
    """Polynomial with roots the k-term indexed sums, k = positive inertia."""
    k = variations(p)
    degree = comb(len(p)-1, k)
    sums = power_sums(p, degree)
    h = [[1]+[0]*degree]
    for r in range(1, k+1):
        row = []
        for m in range(degree+1):
            value = 0
            for j in range(1, r+1):
                sign = 1 if j % 2 else -1
                value += sign*sum(comb(m,l)*j**l*sums[l]*h[r-j][m-l]
                                  for l in range(m+1))
            assert value % r == 0
            row.append(value//r)
        h.append(row)
    return from_sums(h[k])


def energy_certificate(p, q):
    """The traces of graph adjacency matrices agree. Return an exact comparison."""
    if not p or not q or p[-1] != 1 or q[-1] != 1:
        raise ValueError("Expected monic graph polynomials")
    if (p[-2] if len(p) > 1 else 0) != (q[-2] if len(q) > 1 else 0):
        raise ValueError("Expected monic graph polynomials with equal trace")
    common = poly_gcd(p, q)
    left = subset_poly(quotient(p, common))
    right = subset_poly(quotient(q, common))
    union = mul(left, right)
    derivative = tuple(i*union[i] for i in range(1, len(union)))
    radical = quotient(union, poly_gcd(union, derivative))
    # Cauchy's bound encloses every root. Find one cut separating the top
    # distinct root from all smaller roots of either polynomial.
    radius = 2 + max(map(abs, radical[:-1]), default=0)
    lo, hi = Fraction(-radius), Fraction(radius)
    while roots_above(radical, lo.numerator, lo.denominator) != 1:
        mid = (lo+hi)/2
        if roots_above(radical, mid.numerator, mid.denominator):
            lo = mid
        else:
            hi = mid
    hits = [roots_above(t, lo.numerator, lo.denominator) for t in (left,right)]
    return dict(order=(hits[0] > 0)-(hits[1] > 0), common=common,
                subset_left=left, subset_right=right, cut=str(lo), roots_above=hits)


if __name__ == '__main__':
    data = json.load(sys.stdin)
    polys = [graph_poly(g['n'],g['edges']) for g in data]
    print(json.dumps(energy_certificate(*polys), indent=2))
