"""Finite exact checks for the two encoded series and the weighted-density criterion."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def stage(j, extra):
    z = Q(1, 2**j)
    return [z]*extra + [z*(1-Q(m, 2*j)) for m in range(j)]


def harmonic(lo, hi):
    return sum((Q(1, v) for v in range(lo, hi)), Q(0))


def cell_moment(k, n):
    left = Q(1, 2**(k+1))
    right = Q(1, 2**k)
    return ((1-left)**(n+1)-(1-right)**(n+1))/(n+1)


def integrated_difference(k, n, order):
    left, right = Q(1, 2**(k+1)), Q(1, 2**k)
    return sum((-1)**j*comb(n, j)*(right**(j+order+1)-left**(j+order+1))/(j+order+1)
               for j in range(n+1))


def encoded_series():
    tested = 0
    for events in product((False, True), repeat=5):
        weights = []
        for j, event in enumerate(events, 1):
            weights.extend(stage(j, 2**j if event else 0))
            tail = Q(3*j+7, 4*2**j)
            assert sum(weights) == Q(7, 4)-tail+sum(events[:j])
        assert all(x >= y >= x/2 for x, y in zip(weights, weights[1:]))
        values = []
        for k, weight in enumerate(weights[:6]):
            m = 2**k
            bin_sum = harmonic(m, 2*m)
            block = [weight/(v*bin_sum) for v in range(m, 2*m)]
            assert sum(block) == weight
            assert bin_sum/harmonic(2*m, 4*m) <= 1+Q(1, 4*m+1)
            values.extend(block)
        assert all(x > y for x, y in zip(values, values[1:]))
        tested += 1
    return tested


def moment_certificates():
    for k in range(5):
        for n in range(6):
            for order in range(5):
                diff = sum((-1)**j*comb(order, j)*cell_moment(k, n+j)
                           for j in range(order+1))
                assert diff == integrated_difference(k, n, order) > 0
        assert cell_moment(k, 0) == Q(1, 2**(k+1))


def density_certificates():
    for costs in ([9, 2, 4, 1, 8, 3], [Q(1, i) for i in range(1, 9)]):
        for n in range(1, len(costs)+1):
            for k in range(n+1):
                minimum = min(sum(subset) for subset in combinations(costs[:n], k))
                assert minimum == sum(sorted(costs[:n])[:k])
    # Pick a concrete rapidly growing endpoint using log2 for the sample.
    for j in range(2, 8):
        exponent = 2**(3*j)
        n = 1 << exponent
        length = (2**j*n + exponent-1)//exponent
        assert length * exponent >= 2**j*n
        assert Q(length, n-length+1) <= Q(4, 2**(2*j))


if __name__ == "__main__":
    schedules = encoded_series()
    moment_certificates()
    density_certificates()
    print(f"{schedules} event schedules, exact dyadic bin masses, 150 signed moment "
          "differences, and weighted-density certificates passed.")
