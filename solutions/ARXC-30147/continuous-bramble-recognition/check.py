"""Exact order checks using a grid and a common point of expanded intervals."""
from fractions import Fraction
from itertools import combinations
from math import ceil


def hitting_number(intervals):
    previous_hit = None
    count = 0
    for left, right in sorted(intervals, key=lambda x: x[1]):
        if previous_hit is None or left > previous_hit:
            count += 1
            previous_hit = right
    return count


def grid_optimum(n, length, radius):
    intervals = [(a, b) for a in range(n + 1) for b in range(a + length, n + 1)]
    # Pairwise distance <= radius iff the intervals expanded on both ends
    # by radius/2 have common intersection. A left or right endpoint suffices.
    candidates = {2 * a - radius for a, _ in intervals}
    return max(hitting_number([(a, b) for a, b in intervals
                               if 2 * a - radius <= point <= 2 * b + radius])
               for point in candidates)


def fine_witness(length, radius, count):
    if count == 1:
        return [(0, length)]
    slack = min(1 - count * length, radius - (count - 2) * length)
    gap = slack / (2 * (count - 1))
    assert gap > 0
    return [(i * (length + gap), i * (length + gap) + length) for i in range(count)]


def main():
    cases = 0
    for n in range(1, 13):
        for ell in range(1, n + 1):
            for reach in range(1, n + 2):
                observed = grid_optimum(n, ell, reach)
                integer_optimum = max([1] + [m for m in range(2, n + 1)
                    if m * ell + m - 1 <= n and (m - 2) * ell + m - 1 <= reach])
                assert observed == integer_optimum
                length, radius = Fraction(ell, n), Fraction(reach, n)
                extremum = min(max(1, ceil(1 / length) - 1), ceil(radius / length) + 1)
                witness = fine_witness(length, radius, extremum)
                assert hitting_number(witness) == extremum >= observed
                assert all(0 <= a < b <= 1 and b - a == length for a, b in witness)
                assert all(c - b <= radius for (_, b), (c, _) in combinations(witness, 2))
                cases += 1
    examples = 0
    for radius in map(Fraction, ['1/1024', '3/20', '1/2', '1', '9/2']):
        for m in range(1, 65):
            scale = min(1, radius) / (3 * m + 3)
            family = [((3 * i + 1) * scale, (3 * i + 2) * scale) for i in range(m)]
            assert 0 < family[0][0] and family[-1][1] < min(1, radius)
            assert hitting_number(family) == m
            examples += 1
    print(f'{examples} arbitrary-order witnesses and {cases} independent finite-scale grid optima passed')


if __name__ == '__main__':
    main()
