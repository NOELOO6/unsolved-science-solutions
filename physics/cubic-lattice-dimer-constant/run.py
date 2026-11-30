"""Exact rational certificate for entropy per site, with unit lattice spacing."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json


START = (0, 0, 0)
END = (1, 0, 0)
STEPS = [d for d in product((-1, 0, 1), repeat=3) if sum(map(abs, d)) == 1]
GRID = 65536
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


def entropy_gap_lower(counts):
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
        assert 0 <= z < 1
        # Round down before powers to keep integers small.
        z = F(floor_at_scale(z), SCALE)
        log_lower = sum(z**k / k for k in range(1, 7))
        sum_scaled += floor_at_scale(log_lower)
    return F(sum_scaled, 2 * SCALE * GRID)


def main():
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
