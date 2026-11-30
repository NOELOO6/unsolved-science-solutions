"""Exact rational certificate for entropy per site, with unit lattice spacing."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
import json


START = (0, 0, 0)
END = (1, 0, 0)
STEPS = [d for d in product((-1, 0, 1), repeat=3) if sum(map(abs, d)) == 1]
GRID = 262144
SCALE = 10**15


def distance(a, b):
    return sum(abs(x - y) for x, y in zip(a, b))


def paths(steps_left, path):
    """Simple paths joining the reference edge's endpoints in exactly this length."""
    point = path[-1]
    if point == END:
        if steps_left == 0:
            yield path
        return
    if distance(point, END) > steps_left:
        return
    for step in STEPS:
        other = tuple(x + y for x, y in zip(point, step))
        if other not in path:
            yield from paths(steps_left - 1, path + (other,))


def classify(path):
    occupied = set(path)
    axes = [range(min(axis), max(axis) + 1) for axis in zip(*path)]
    shape = sorted(len(axis) for axis in axes)
    size = len(occupied)
    if size == 4 and shape == [1, 2, 2]:
        return "square"
    if size == 6 and shape == [1, 2, 3]:
        # Extend the rectangle by one row at its positive long end.
        axes = [range(a.start, a.stop + (len(a) == 3)) for a in axes]
    elif not (shape == [2, 2, 2] or size == 8 and shape == [1, 2, 4]):
        return "unused"
    box = set(product(*axes))
    remainder = box - occupied
    if size == 8 and not remainder:
        return "full"
    if size != 6 or len(remainder) != 2:
        raise ValueError("Unexpected short-cycle geometry")
    v, w = sorted(remainder)

    def outside_neighbors(vertex):
        return {tuple(x + y for x, y in zip(vertex, step)) for step in STEPS} - box

    first, second = outside_neighbors(v), outside_neighbors(w)
    assert first.isdisjoint(second)
    return (int(distance(v, w) == 1), len(first), len(second))


def floor_at_scale(value):
    return value.numerator * SCALE // value.denominator


# Butera and Pernici, Table I (2012), absolute values of the simple cubic
# dimer-density coefficients. The covered-vertex density is twice that density.
DENSITY_COEFFICIENTS = (
    3, 33, 438, 6381, 98298, 1571646, 25804572, 432195261,
    7351521882, 126601633818, 2202345302028, 38634960958878,
    682589371293612, 12133302712160964, 216812614019536368,
    3892138971898300893, 70154203323444808578, 1269064065215177023170,
    23030962300401009234828, 419178020538794595807786,
    7649309116068955304095452, 139919791900565246008916796,
    2564949986696274806668222464, 47113178583259985664916986702,
)


def verify_short_moments():
    """Independent low-order check from the local matching deletion identity."""
    def monomer_series(path, depth):
        if depth == 0:
            return [1]
        neighbors = [0]*depth
        for step in STEPS:
            other = tuple(x+y for x,y in zip(path[-1],step))
            if other not in path:
                child = monomer_series(path + (other,), depth-1)
                for j, coefficient in enumerate(child):
                    neighbors[j] += coefficient
        result = [1]
        for n in range(1, depth+1):
            result.append(-sum(neighbors[k]*result[n-1-k] for k in range(n)))
        return result

    coeffs = monomer_series((START,), 7)
    assert coeffs[1:] == [2*(-1)**k*DENSITY_COEFFICIENTS[k-1] for k in range(1,8)]


def density_polynomials():
    """Rational lower approximant from orthogonality for x times the matching measure."""
    moments = [1] + [2*v for v in DENSITY_COEFFICIENTS]
    n = len(DENSITY_COEFFICIENTS) // 2
    rows = [[F(moments[i+j+1]) for j in range(n)] + [-F(moments[i+n+1])]
            for i in range(n)]
    for k in range(n):
        pivot = rows[k][k]
        assert pivot > 0
        rows[k] = [v/pivot for v in rows[k]]
        for i in range(n):
            if i != k:
                factor = rows[i][k]
                rows[i] = [a - factor*b for a, b in zip(rows[i], rows[k])]
    c = [row[-1] for row in rows] + [F(1)]
    assert all(sum(c[j]*moments[i+j+1] for j in range(n+1)) == 0 for i in range(n))
    denominator = [c[n-j]*(-1)**j for j in range(n+1)]
    series = [0] + [(-1)**(j-1)*moments[j] for j in range(1, 2*n+1)]
    product_coeffs = [sum(denominator[j]*series[k-j] for j in range(min(k,n)+1))
                      for k in range(2*n+1)]
    assert all(v == 0 for v in product_coeffs[n+1:])
    assert all(v > 0 for v in denominator)
    scale = lcm(*(v.denominator for v in denominator))
    return ([int(scale*v) for v in product_coeffs[:n+1]],
            [int(scale*v) for v in denominator])


def value(coeffs, t):
    result = 0
    for c in reversed(coeffs):
        result = result*t + c
    return result


class DensityBound:
    def __init__(self):
        a, b = density_polynomials()
        common = max(b)
        self.numeric = ([v/common for v in a], [v/common for v in b])
        self.scale = 1 << 32
        self.exact = [[c*self.scale**(len(row)-1-j) for j,c in enumerate(row)]
                      for row in (a,b)]

    def inverse_upper(self, numerator, denominator):
        """Propose a dyadic activity numerically, then certify it by integer comparison."""
        p = numerator/denominator
        if p < 0.15 or p > 0.90:
            return None
        a, b = self.numeric
        left, right = 0.0, 32.0
        for _ in range(38):
            t = (left+right)/2
            if value(a,t) >= p*value(b,t):
                right = t
            else:
                left = t
        k = int(right*self.scale) + 2
        aa, bb = self.exact
        if value(aa,k)*denominator >= numerator*value(bb,k):
            return F(k,self.scale)
        return None


def sqrt_upper(v):
    return F(isqrt(v.numerator*SCALE**2 // v.denominator)+1, SCALE)


def reflected_cycle_bound(x, h, u_min, counts):
    # Whenever r/Q >= 1/16 the capped result already holds.
    cap = F(1,16)
    u_hi = (1-6*x)**2 / (x*(1-x)*(1-cap))
    single = u_min / (5+u_min)
    double = min(u/(5+u)**2 for u in (u_min,u_hi))
    opposite = u_min + 6*single + 9*double
    rest = (counts["full"] + counts[(0,3,3)]*opposite**2)*x**7*h**6/(1-x)
    s0 = x*h
    # A crossing next to one transverse edge blocks that edge. Its mirror
    # square for the opposite direction is the six-vertex rectangle event.
    rectangle = u_min + 1 + 8*single + 16*double
    gain = x**3*h**3*rectangle
    coeff = F(4,9)/(1-s0)**2

    def tangent_bound(offset, radicand, multiplier, shift):
        root = sqrt_upper(radicand*multiplier)
        positive = max(F(0), 1-2*s0+gain-offset-root)
        beta = 2+root/(2*(s0-shift))
        slope = 8*s0-4*coeff*positive**3*beta
        return 4*s0**2+coeff*positive**4-min(F(0),slope)**2/16

    estimate = tangent_bound(0, s0, u_hi, 0)
    kappa = x/(1-x)
    if s0 > kappa:
        estimate = max(estimate, tangent_bound((1-6*x)/(1-x), s0-kappa,
                                               u_hi*cap, kappa))
    return min(cap, x/(1-x)*max(F(0),estimate) + rest)


def entropy_gap_lower(counts):
    density = DensityBound()
    sum_scaled = 0
    # Cell zero contributes a valid zero lower bound.
    for i in range(1, GRID):
        den = 6 * GRID
        x, y = F(i, den), F(i + 1, den)
        disc = (den - 2 * i)**2 + 4 * i**2
        root_ceil = isqrt(disc * SCALE**2) + 1
        h = F(2 * den * SCALE, (den - 2 * i) * SCALE + root_ceil)
        q_upper = y * (1 - y)
        assert q_upper > 4*x**4*h**2
        u_min = (1 - 6*y)**2 / (q_upper - 4*x**4*h**2)
        u_max = (1 - 6*x) / x
        assert 0 <= u_min <= u_max
        single = u_min / (5 + u_min)
        double = min(u / (5 + u)**2 for u in (u_min, u_max))
        factor = F(counts["full"])
        for kind, number in counts.items():
            if isinstance(kind, tuple):
                adjacent, d1, d2 = kind
                completion = adjacent + u_min + (d1+d2)*single + d1*d2*double
                factor += number * completion**2
        z = (counts["square"] * x**3 * h**2 + x**7 * h**6 * factor) / (1-x)
        z = max(z, reflected_cycle_bound(x, h, u_min, counts))
        upper_t = density.inverse_upper(i+1, GRID)
        if upper_t is not None:
            z = max(z, 1-upper_t*(1-6*x)**2/(x*(1-x)))
        assert 0 <= z < 1
        # Round down before powers to keep integers small.
        z = F(floor_at_scale(z), SCALE)
        log_lower = sum(z**k / k for k in range(1, 7))
        sum_scaled += floor_at_scale(log_lower)
    return F(sum_scaled, 2 * SCALE * GRID)


def main():
    verify_short_moments()
    counts = Counter(classify(path) for length in (3, 5, 7)
                     for path in paths(length, (START,)))
    expected = {"square": 4, (1, 3, 3): 24, (0, 3, 3): 8,
                (1, 4, 4): 12, "full": 32, "unused": 520}
    assert counts == expected
    # Half the log of 3125/1296 from the positive atanh series.
    t = F(3125 - 1296, 3125 + 1296)
    base = sum(t**(2*k+1) / (2*k+1) for k in range(20))
    lower = base + entropy_gap_lower(counts)
    units = lower.numerator * 10**6 // lower.denominator
    print(f"Lower endpoint before rounding: at least {units}/1000000.")
    # He, arXiv:2607.28810v2, supplies the upper endpoint.
    print(json.dumps([str(F(units, 10**6)), "0.452130"]))


if __name__ == "__main__":
    main()
