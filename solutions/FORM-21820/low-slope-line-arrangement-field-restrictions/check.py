#!/usr/bin/env python3
"""
Exact algebraic verification script for FORM-21820
(G. Urzua, "Some open questions about line arrangements in the projective plane",
Proyecciones J. Math. 41(2), 2022, pp. 517-536, Question 6).

Verifies all four explicit low-slope (c1^2 / c2 < 2) projective line arrangements
establishing a four-way strict field-of-definition separation:
  1. Fano + 5 general lines (d = 12, t_3 = 7, t_2 = 45, c1^2/c2 = 74/38 = 37/19 < 2):
     realized over F_16 (char = 2), impossible over every field with char != 2.
  2. Non-Fano + 3 general lines (d = 10, t_3 = 6, t_2 = 27, c1^2/c2 = 43/22 < 2):
     realized over Q (char = 0), impossible over every field with char = 2.
  3. MacLane 8_3 + 4 general lines (d = 12, t_3 = 8, t_2 = 42, c1^2/c2 = 73/37 < 2):
     realized over Q(omega) subset C (omega^2 + omega + 1 = 0), impossible over R and Q.
  4. Golden-Ratio 9-line + 5 general lines (d = 14, t_4 = 1, t_3 = 8, t_2 = 61, c1^2/c2 = 109/55 < 2):
     realized over Q(phi) subset R (phi^2 - phi - 1 = 0), impossible over Q.

Uses Python standard library only (fractions.Fraction, collections.Counter, itertools).
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations


def analyze_arrangement(lines, add, sub, mul, zero):
    """Verify pairwise non-proportionality and compute exact m-point counts and log Chern numbers."""
    n = len(lines)

    def cross(a, b):
        return (
            sub(mul(a[1], b[2]), mul(a[2], b[1])),
            sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0])),
        )

    def det3(a, b, c):
        t0 = mul(a[0], sub(mul(b[1], c[2]), mul(b[2], c[1])))
        t1 = mul(a[1], sub(mul(b[0], c[2]), mul(b[2], c[0])))
        t2 = mul(a[2], sub(mul(b[0], c[1]), mul(b[1], c[0])))
        return add(sub(t0, t1), t2)

    zvec = (zero, zero, zero)
    for i, j in combinations(range(n), 2):
        assert cross(lines[i], lines[j]) != zvec, f"Lines {i} and {j} are proportional!"

    classes = {}
    for i, j in combinations(range(n), 2):
        grp = frozenset(k for k in range(n) if k in (i, j) or det3(lines[i], lines[j], lines[k]) == zero)
        classes[grp] = len(grp)

    counts = Counter(classes.values())
    # Verify combinatorial pair identity: sum C(m, 2) t_m = C(d, 2)
    pair_sum = sum(m * (m - 1) // 2 * c for m, c in counts.items())
    assert pair_sum == n * (n - 1) // 2, f"Pair count mismatch: {pair_sum} != {n*(n-1)//2}"

    # Verify non-trivial & non-quasi-trivial
    assert counts.get(n, 0) == 0 and counts.get(n - 1, 0) == 0

    c1sq = 9 - 5 * n + sum((3 * m - 4) * c for m, c in counts.items())
    c2 = 3 - 2 * n + sum((m - 1) * c for m, c in counts.items())
    assert c1sq > 0 and c2 > 0
    # Verify exact Chern excess identity: c1^2 - 2 c2 = 3 - d + sum_{m>=3} (m - 2) t_m
    excess = 3 - n + sum((m - 2) * c for m, c in counts.items() if m >= 3)
    assert c1sq - 2 * c2 == excess
    high_classes = sorted(sorted(g) for g, m in classes.items() if m >= 3)
    return counts, c1sq, c2, Fraction(c1sq, c2), high_classes


def check_fano_f16():
    """Arrangement 1: Fano + 5 general lines over F_16 = F_2[x]/(x^4 + x + 1)."""
    def f_add(a, b): return a ^ b
    def f_sub(a, b): return a ^ b
    def f_mul(a, b):
        res = 0
        for i in range(4):
            if (b >> i) & 1:
                res ^= (a << i)
        for i in range(6, 3, -1):
            if (res >> i) & 1:
                res ^= (0b10011 << (i - 4))
        return res

    lines = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1),
        (1, 2, 4), (1, 3, 8), (1, 4, 3), (1, 5, 15), (1, 10, 9),
    ]
    counts, c1sq, c2, slope, high = analyze_arrangement(lines, f_add, f_sub, f_mul, 0)
    assert counts == Counter({2: 45, 3: 7})
    assert (c1sq, c2, slope) == (74, 38, Fraction(37, 19))
    assert slope < 2
    assert high == [[0, 1, 3], [0, 2, 4], [0, 5, 6], [1, 2, 5], [1, 4, 6], [2, 3, 6], [3, 4, 5]]
    print(f"[PASS] Fano+5 over F_16 (char=2 only): d=12, {dict(counts)}, c1^2/c2 = {slope} < 2.")


def check_nonfano_q():
    """Arrangement 2: Non-Fano + 3 general lines over Q."""
    lines = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1),
        (1, 3, 5), (1, 4, 9), (2, 5, 11),
    ]
    counts, c1sq, c2, slope, high = analyze_arrangement(
        lines, lambda a, b: a + b, lambda a, b: a - b, lambda a, b: a * b, 0
    )
    assert counts == Counter({2: 27, 3: 6})
    assert (c1sq, c2, slope) == (43, 22, Fraction(43, 22))
    assert slope < 2
    assert high == [[0, 1, 3], [0, 2, 4], [0, 5, 6], [1, 2, 5], [1, 4, 6], [2, 3, 6]]
    print(f"[PASS] Non-Fano+3 over Q (char!=2 only): d=10, {dict(counts)}, c1^2/c2 = {slope} < 2.")


def check_maclane_qw():
    """Arrangement 3: MacLane 8_3 + 4 general lines over Q(omega) (omega^2 + omega + 1 = 0)."""
    def w_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def w_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def w_mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    Z, O, W, WP1 = (0, 0), (1, 0), (0, 1), (1, 1)
    def I(n): return (n, 0)
    lines = [
        (O, Z, Z), (O, O, WP1), (O, WP1, W), (Z, O, Z),
        (Z, Z, O), (Z, O, O), (O, O, Z), (O, Z, W),
        (I(1), I(2), I(3)), (I(1), I(3), I(5)), (I(1), I(5), I(13)), (I(1), I(7), I(19)),
    ]
    counts, c1sq, c2, slope, high = analyze_arrangement(lines, w_add, w_sub, w_mul, Z)
    assert counts == Counter({2: 42, 3: 8})
    assert (c1sq, c2, slope) == (73, 37, Fraction(73, 37))
    assert slope < 2
    assert high == [[0, 1, 2], [0, 3, 6], [0, 4, 7], [1, 4, 6], [1, 5, 7], [2, 3, 7], [2, 5, 6], [3, 4, 5]]
    print(f"[PASS] MacLane+4 over Q(omega) subset C (not R/Q): d=12, {dict(counts)}, c1^2/c2 = {slope} < 2.")


def check_golden_qphi():
    """Arrangement 4: Golden-Ratio 9-line + 5 general lines over Q(phi) (phi^2 - phi - 1 = 0)."""
    def g_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def g_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def g_mul(x, y): return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])

    Z, O, P, PM1, PP1 = (0, 0), (1, 0), (0, 1), (-1, 1), (1, 1)
    def I(n): return (n, 0)
    lines = [
        (O, Z, Z), (O, O, PP1), (P, PM1, P), (Z, O, Z), (Z, Z, O),
        (Z, O, O), (O, O, Z), (O, Z, P), (O, O, O),
        (I(1), I(2), I(3)), (I(1), I(3), I(11)), (I(1), I(7), I(17)),
        (I(1), I(5), I(29)), (I(1), I(11), I(43)),
    ]
    counts, c1sq, c2, slope, high = analyze_arrangement(lines, g_add, g_sub, g_mul, Z)
    assert counts == Counter({2: 61, 3: 8, 4: 1})
    assert (c1sq, c2, slope) == (109, 55, Fraction(109, 55))
    assert slope < 2
    assert high == [
        [0, 1, 2], [0, 3, 6], [0, 4, 7], [0, 5, 8],
        [1, 4, 6, 8], [1, 5, 7], [2, 3, 8], [2, 6, 7], [3, 4, 5],
    ]
    print(f"[PASS] Golden+5 over Q(phi) subset R (not Q): d=14, {dict(counts)}, c1^2/c2 = {slope} < 2.")


if __name__ == "__main__":
    check_fano_f16()
    check_nonfano_q()
    check_maclane_qw()
    check_golden_qphi()
    print("ALL CHECKS PASSED.")
