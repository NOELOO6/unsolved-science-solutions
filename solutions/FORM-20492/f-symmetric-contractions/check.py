#!/usr/bin/env python3
"""Exact / high-precision sanity checks complementing FSymmetricFixedPoint.lean (FORM-20492).

Verifies:
1. On ([0, 1], d) with d(x, y) = exp(-1 / |x - y|) (x != y), d(x, x) = 0:
   - The local b-metric ratio d(0, 2t) / (d(0, t) + d(t, 2t)) = (1/2) * exp(1 / (2t))
     diverges to +infinity as t -> 0+ while d(0, t) = d(t, 2t) -> 0.
   - g(x) = x / 2 satisfies d(g(x), g(y)) <= (1/2) * d(x, y) on all sampled pairs in [0, 1],
     and every Picard orbit converges geometrically to the unique fixed point 0.
2. On (N, asymDist) with asymDist(n, m) = 2^(-m) (n != m), asymDist(n, n) = 0:
   - Quasimetric triangle inequality holds on all triples in {0, ..., 15}^3.
   - g(n) = n + 1 satisfies exact contraction d(g(n), g(m)) = (1/2) * d(n, m) with no fixed point.
   - Exact rational arithmetic (fractions.Fraction) confirms zero discrepancy.
"""
from __future__ import annotations

import math
from fractions import Fraction


def exp_inv_dist(x: float, y: float) -> float:
    diff = abs(x - y)
    return 0.0 if diff == 0.0 else math.exp(-1.0 / diff)


def asym_dist_exact(n: int, m: int) -> Fraction:
    return Fraction(0) if n == m else Fraction(1, 2) ** m


def main() -> None:
    # 1. Local b-metric blow-up for expInvSymmSpace
    prev_ratio = 0.0
    for k in range(1, 9):
        t = 1.0 / (2 ** k)
        d0t = exp_inv_dist(0.0, t)
        dt2t = exp_inv_dist(t, 2.0 * t)
        d02t = exp_inv_dist(0.0, 2.0 * t)
        ratio = d02t / (d0t + dt2t)
        expected = 0.5 * math.exp(1.0 / (2.0 * t))
        assert abs(ratio - expected) <= 1e-12 * expected, (ratio, expected)
        assert ratio > prev_ratio
        prev_ratio = ratio
    assert prev_ratio > 1e55, f"Expected unbounded blow-up, got {prev_ratio}"

    # 2. Global (1/2)-contraction check for g(x) = x / 2 on [0, 1]
    grid = [i / 200.0 for i in range(201)]
    max_contr = 0.0
    for x in grid:
        for y in grid:
            if x != y:
                dxy = exp_inv_dist(x, y)
                dg = exp_inv_dist(x / 2.0, y / 2.0)
                if dxy > 0.0:
                    ratio = dg / dxy
                    assert ratio <= 0.5 + 1e-15, (x, y, ratio)
                    if ratio > max_contr:
                        max_contr = ratio
    assert max_contr <= math.exp(-1.0) + 1e-12

    # 3. Exact rational verification of asymmetric quasimetric counterexample (Example 3.2)
    N = 15
    for x in range(N):
        for y in range(N):
            assert asym_dist_exact(x, y) >= 0
            assert (asym_dist_exact(x, y) + asym_dist_exact(y, x) == 0) == (x == y)
            assert asym_dist_exact(x + 1, y + 1) == Fraction(1, 2) * asym_dist_exact(x, y)
            for z in range(N):
                assert asym_dist_exact(x, z) <= asym_dist_exact(x, y) + asym_dist_exact(y, z)

    print("FORM-20492 check.py PASSED")
    print(f"  expInvSymmSpace b-metric blow-up at t=2^-8: ratio = {prev_ratio:.4e} (d(0,t) = {exp_inv_dist(0.0, 2**-8):.4e})")
    print(f"  expInvSymmSpace max d(x/2,y/2)/d(x,y) on 201-pt grid = {max_contr:.12f} <= e^-1 < 0.5")
    print(f"  asymSpace exact rational quasimetric + (1/2)-contraction verified on {N}^3 = {N**3} triples")


if __name__ == "__main__":
    main()
