#!/usr/bin/env python3
"""Exact rational/integer verification for FORM-20124 (Holtz & Schneider 2002).

Verifies with ZERO floating-point arithmetic (pure Python stdlib `fractions.Fraction` / `int`):
  1. B4 (4x4): strict GKK, strict tau-matrix, positively stable, violates Newton's inequality
     (c_2^2 < c_1 c_3) with 3*e_1*e_3 > 2*e_2^2 (yielding stable GKK tau-matrix counterexamples
     to Problems 5 and 5b for EVERY order n >= 4 via B4 (+) delta * I_{n-4}).
  2. B5 (5x5): strict GKK, strict tau-matrix, UNSTABLE (three IVT-certified real roots satisfy
     r_1 + r_2 + r_3 > tr(B5), forcing a complex eigenvalue with Re(lambda) < 0), resolving
     Problems 1a, 3a(ii-iv), and 3b(ii-iv) at the sharp minimal order n = 5 (and all n >= 5).
  3. S5 (5x5): strict GKK, strict tau-matrix, POSITIVELY STABLE (all eigenvalues have Re(lambda) > 0
     via IVT + Vieta), yet violates Varga's sector inequality |arg(lambda - l(S5))| <= pi/2 - pi/5
     with |arg(lambda - l(S5))| > pi/3 > 3*pi/10, resolving Problem 3c(ii-iv) at n = 5.
"""

from fractions import Fraction
from itertools import combinations
import math
import sys


def det_exact(M):
    n = len(M)
    if n == 0:
        return Fraction(1)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    A = [row[:] for row in M]
    sign = 1
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            sign = -sign
        for r in range(i + 1, n):
            fac = A[r][i] / A[i][i]
            for c in range(i + 1, n):
                A[r][c] -= fac * A[i][c]
    res = Fraction(sign)
    for i in range(n):
        res *= A[i][i]
    return res


def submat(A, rows, cols):
    return [[A[r][c] for c in cols] for r in rows]


def make_family(n, M, r, dc, rho):
    """Construct the n x n rational matrix with symmetrizable top-left (n-1)x(n-1) block."""
    c = (1 - r) - dc
    y = M * (1 - r)
    A = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n - 1):
        A[i][i] = Fraction(1)
        for j in range(i):
            A[i][j] = c
        for j in range(i + 1, n - 1):
            A[i][j] = c * (rho ** (j - i))
        A[i][n - 1] = Fraction(1)
    for j in range(n - 1):
        A[n - 1][j] = y
    A[n - 1][n - 1] = M
    return A


def verify_strict_gkk(name, A):
    n = len(A)
    pm_count = 0
    min_pm = None
    for k in range(1, n + 1):
        for alpha in combinations(range(n), k):
            d = det_exact(submat(A, alpha, alpha))
            assert d > 0, f"{name}: non-positive principal minor at {alpha}: {d}"
            pm_count += 1
            if min_pm is None or d < min_pm:
                min_pm = d

    ap_count = 0
    min_ap = None
    for k in range(1, n):
        for alpha in combinations(range(n), k):
            sa = set(alpha)
            for beta in combinations(range(n), k):
                if len(sa & set(beta)) == k - 1 and alpha < beta:
                    p = det_exact(submat(A, alpha, beta)) * det_exact(submat(A, beta, alpha))
                    assert p > 0, f"{name}: non-positive almost-principal product at {alpha},{beta}: {p}"
                    ap_count += 1
                    if min_ap is None or p < min_ap:
                        min_ap = p
    print(f"[PASS] {name}: Strict GKK verified ({pm_count} principal minors > 0; {ap_count} dispersal-1 products > 0)")


def charpoly_coeffs(A):
    """Monic characteristic polynomial det(xI - A) = sum_{i=0}^n c[i] x^{n-i}."""
    n = len(A)
    e = []
    for k in range(n + 1):
        s = Fraction(0)
        for alpha in combinations(range(n), k):
            s += det_exact(submat(A, alpha, alpha))
        e.append(s)
    return [((-1) ** k) * e[k] for k in range(n + 1)]


def eval_poly(coeffs, x):
    v = Fraction(0)
    for c in coeffs:
        v = v * x + c
    return v


def shifted_neg_coeffs(coeffs, a):
    """Coefficients of q(t) = (-1)^n p(a - t) in increasing powers of t.

    If all coefficients are > 0, then p(x) != 0 for all real x <= a.
    """
    n = len(coeffs) - 1
    res = [Fraction(0)] * (n + 1)
    for i, ci in enumerate(coeffs):
        d = n - i
        for k in range(d + 1):
            res[k] += ci * math.comb(d, k) * (a ** (d - k)) * ((-1) ** k)
    sign = (-1) ** n
    return [sign * x for x in res]


def verify_tau_by_intervals(name, A, intervals):
    """Verify exact tau-matrix property via Taylor-at-a_alpha (no root <= a_alpha) + IVT on [a_alpha, b_alpha]."""
    n = len(A)
    assert len(intervals) == 2 ** n - 1, f"{name}: expected {2**n - 1} submatrices"
    for k in range(1, n + 1):
        for alpha in combinations(range(n), k):
            a, b = intervals[alpha]
            assert a >= 0, f"{name}: negative lower bound for {alpha}"
            cp = charpoly_coeffs(submat(A, alpha, alpha))
            if k == 1:
                assert a == b and eval_poly(cp, a) == 0, f"{name}: 1x1 exact root mismatch at {alpha}"
            else:
                assert a < b, f"{name}: invalid interval at {alpha}"
                sc = shifted_neg_coeffs(cp, a)
                assert all(c > 0 for c in sc), f"{name}: Taylor-at-a failed at {alpha}: a={a}"
                fa = eval_poly(cp, a)
                fb = eval_poly(cp, b)
                assert fa * fb < 0, f"{name}: IVT sign change failed at {alpha}: fa={fa}, fb={fb}"
    # Verify monotonicity b_alpha <= a_beta for every strict inclusion beta subset alpha
    inc_count = 0
    for k in range(2, n + 1):
        for alpha in combinations(range(n), k):
            _, ba = intervals[alpha]
            for i in range(k):
                beta = alpha[:i] + alpha[i + 1 :]
                ab, _ = intervals[beta]
                assert ba <= ab, f"{name}: inclusion gap failed for {beta} subset {alpha}: {ba} > {ab}"
                inc_count += 1
    print(f"[PASS] {name}: Strict tau-matrix verified ({2**n - 1} submatrices Taylor+IVT certified, {inc_count} inclusions strictly monotone)")


def main():
    # 1. B4: 4x4 strict GKK, strict tau, positively stable, Newton-violating (and 3*e1*e3 > 2*e2^2 for all n >= 4!)
    B4 = make_family(4, Fraction(25), Fraction(1, 25), Fraction(1, 50000), Fraction(1, 100))
    verify_strict_gkk("B4", B4)
    B4_intervals = {
        (0,): (Fraction(1), Fraction(1)),
        (1,): (Fraction(1), Fraction(1)),
        (2,): (Fraction(1), Fraction(1)),
        (3,): (Fraction(25), Fraction(25)),
        (0, 1): (Fraction(90, 100), Fraction(91, 100)),
        (1, 2): (Fraction(90, 100), Fraction(91, 100)),
        (0, 2): (Fraction(99, 100), Fraction(995, 1000)),
        (0, 3): (Fraction(35, 1000), Fraction(4, 100)),
        (1, 3): (Fraction(35, 1000), Fraction(4, 100)),
        (2, 3): (Fraction(35, 1000), Fraction(4, 100)),
        (0, 1, 2): (Fraction(86, 100), Fraction(88, 100)),
        (0, 1, 3): (Fraction(1, 100), Fraction(2, 100)),
        (1, 2, 3): (Fraction(1, 100), Fraction(2, 100)),
        (0, 2, 3): (Fraction(1, 100), Fraction(2, 100)),
        (0, 1, 2, 3): (Fraction(9, 10000), Fraction(11, 10000)),
    }
    verify_tau_by_intervals("B4", B4, B4_intervals)
    cp4 = charpoly_coeffs(B4)
    e1, e2, e3, e4 = -cp4[1], cp4[2], -cp4[3], cp4[4]
    c1, c2, c3 = e1 / 4, e2 / 6, e3 / 4
    assert c2 * c2 < c1 * c3, "B4 failed Newton violation!"
    assert 3 * e1 * e3 > 2 * e2 * e2, "B4 failed universal n>=4 Newton condition!"
    # Positive stability of B4 via 2 real roots + no real root <= 0 + Vieta sum > 0:
    assert eval_poly(cp4, Fraction(9, 10000)) > 0 and eval_poly(cp4, Fraction(11, 10000)) < 0
    assert eval_poly(cp4, Fraction(277, 10)) < 0 and eval_poly(cp4, Fraction(278, 10)) > 0
    assert e1 - (Fraction(11, 10000) + Fraction(278, 10)) > 0
    print(f"[PASS] B4: Positively stable (Vieta sum > 0) & violates Newton (c2^2 < c1*c3, 3*e1*e3 > 2*e2^2 for all n>=4)")

    # 2. B5: 5x5 strict GKK, strict tau, UNSTABLE (Problems 1a, 3a, 3b)
    B5 = make_family(5, Fraction(100), Fraction(1, 30), Fraction(1, 2000000), Fraction(1, 500))
    verify_strict_gkk("B5", B5)
    B5_intervals = {
        (0,): (Fraction(1), Fraction(1)),
        (1,): (Fraction(1), Fraction(1)),
        (2,): (Fraction(1), Fraction(1)),
        (3,): (Fraction(1), Fraction(1)),
        (4,): (Fraction(100), Fraction(100)),
        (0, 1): (Fraction(23919, 25000), Fraction(95677, 100000)),
        (1, 2): (Fraction(23919, 25000), Fraction(95677, 100000)),
        (2, 3): (Fraction(23919, 25000), Fraction(95677, 100000)),
        (0, 2): (Fraction(499, 500), Fraction(999, 1000)),
        (1, 3): (Fraction(499, 500), Fraction(999, 1000)),
        (0, 3): (Fraction(99991, 100000), Fraction(12499, 12500)),
        (0, 4): (Fraction(3, 100), Fraction(1, 25)),
        (1, 4): (Fraction(3, 100), Fraction(1, 25)),
        (2, 4): (Fraction(3, 100), Fraction(1, 25)),
        (3, 4): (Fraction(3, 100), Fraction(1, 25)),
        (0, 1, 2): (Fraction(939, 1000), Fraction(47, 50)),
        (1, 2, 3): (Fraction(939, 1000), Fraction(47, 50)),
        (0, 1, 3): (Fraction(11959, 12500), Fraction(95673, 100000)),
        (0, 2, 3): (Fraction(11959, 12500), Fraction(95673, 100000)),
        (0, 1, 4): (Fraction(19, 1000), Fraction(1, 50)),
        (1, 2, 4): (Fraction(19, 1000), Fraction(1, 50)),
        (2, 3, 4): (Fraction(19, 1000), Fraction(1, 50)),
        (0, 2, 4): (Fraction(19, 1000), Fraction(1, 50)),
        (1, 3, 4): (Fraction(19, 1000), Fraction(1, 50)),
        (0, 3, 4): (Fraction(19, 1000), Fraction(1, 50)),
        (0, 1, 2, 3): (Fraction(931, 1000), Fraction(233, 250)),
        (0, 1, 2, 4): (Fraction(1, 500), Fraction(3, 1000)),
        (1, 2, 3, 4): (Fraction(1, 500), Fraction(3, 1000)),
        (0, 1, 3, 4): (Fraction(1, 500), Fraction(3, 1000)),
        (0, 2, 3, 4): (Fraction(1, 500), Fraction(3, 1000)),
        (0, 1, 2, 3, 4): (Fraction(7, 100000), Fraction(1, 12500)),
    }
    verify_tau_by_intervals("B5", B5, B5_intervals)
    cp5 = charpoly_coeffs(B5)
    # 3 disjoint real roots r1 in (7/100000, 1/12500), r2 in (202/1000, 203/1000), r3 in (10381/100, 10382/100)
    assert eval_poly(cp5, Fraction(7, 100000)) < 0 and eval_poly(cp5, Fraction(1, 12500)) > 0
    assert eval_poly(cp5, Fraction(202, 1000)) > 0 and eval_poly(cp5, Fraction(203, 1000)) < 0
    assert eval_poly(cp5, Fraction(10381, 100)) < 0 and eval_poly(cp5, Fraction(10382, 100)) > 0
    tr5 = -cp5[1]
    assert tr5 == 104
    assert Fraction(7, 100000) + Fraction(202, 1000) + Fraction(10381, 100) > tr5
    print(f"[PASS] B5: UNSTABLE verified via Vieta+IVT (r1+r2+r3 > 104.01207 > 104 = tr(B5) => Re(lambda) < -0.006)")

    # 3. S5: 5x5 strict GKK, strict tau, POSITIVELY STABLE, violates Varga's inequality (Problem 3c)
    S5 = make_family(5, Fraction(25), Fraction(1, 10), Fraction(1, 50000), Fraction(1, 200))
    verify_strict_gkk("S5", S5)
    S5_intervals = {
        (0,): (Fraction(1), Fraction(1)),
        (1,): (Fraction(1), Fraction(1)),
        (2,): (Fraction(1), Fraction(1)),
        (3,): (Fraction(1), Fraction(1)),
        (4,): (Fraction(25), Fraction(25)),
        (0, 1): (Fraction(9363, 10000), Fraction(2341, 2500)),
        (1, 2): (Fraction(9363, 10000), Fraction(2341, 2500)),
        (2, 3): (Fraction(9363, 10000), Fraction(2341, 2500)),
        (0, 2): (Fraction(199, 200), Fraction(249, 250)),
        (1, 3): (Fraction(199, 200), Fraction(249, 250)),
        (0, 3): (Fraction(2499, 2500), Fraction(9997, 10000)),
        (0, 4): (Fraction(9, 100), Fraction(1, 10)),
        (1, 4): (Fraction(9, 100), Fraction(1, 10)),
        (2, 4): (Fraction(9, 100), Fraction(1, 10)),
        (3, 4): (Fraction(9, 100), Fraction(1, 10)),
        (0, 1, 2): (Fraction(91, 100), Fraction(23, 25)),
        (1, 2, 3): (Fraction(91, 100), Fraction(23, 25)),
        (0, 1, 3): (Fraction(46811, 50000), Fraction(93623, 100000)),
        (0, 2, 3): (Fraction(46811, 50000), Fraction(93623, 100000)),
        (0, 1, 4): (Fraction(1, 20), Fraction(3, 50)),
        (1, 2, 4): (Fraction(1, 20), Fraction(3, 50)),
        (2, 3, 4): (Fraction(1, 20), Fraction(3, 50)),
        (0, 2, 4): (Fraction(1, 20), Fraction(3, 50)),
        (1, 3, 4): (Fraction(1, 20), Fraction(3, 50)),
        (0, 3, 4): (Fraction(1, 20), Fraction(3, 50)),
        (0, 1, 2, 3): (Fraction(9, 10), Fraction(901, 1000)),
        (0, 1, 2, 4): (Fraction(1, 100), Fraction(1, 50)),
        (1, 2, 3, 4): (Fraction(1, 100), Fraction(1, 50)),
        (0, 1, 3, 4): (Fraction(1, 100), Fraction(1, 50)),
        (0, 2, 3, 4): (Fraction(1, 100), Fraction(1, 50)),
        (0, 1, 2, 3, 4): (Fraction(18, 10000), Fraction(19, 10000)),
    }
    verify_tau_by_intervals("S5", S5, S5_intervals)
    cps5 = charpoly_coeffs(S5)
    r1_lo, r1_hi = Fraction(18, 10000), Fraction(19, 10000)
    r2_lo, r2_hi = Fraction(32, 100), Fraction(33, 100)
    r3_lo, r3_hi = Fraction(2844, 100), Fraction(2845, 100)
    assert eval_poly(cps5, r1_lo) < 0 and eval_poly(cps5, r1_hi) > 0
    assert eval_poly(cps5, r2_lo) > 0 and eval_poly(cps5, r2_hi) < 0
    assert eval_poly(cps5, r3_lo) < 0 and eval_poly(cps5, r3_hi) > 0
    a1_s5, a5_s5 = -cps5[1], -cps5[5]
    alpha_lo = (a1_s5 - (r1_hi + r2_hi + r3_hi)) / 2
    alpha_hi = (a1_s5 - (r1_lo + r2_lo + r3_lo)) / 2
    norm_sq_lo = a5_s5 / (r1_hi * r2_hi * r3_hi)
    beta_sq_lo = norm_sq_lo - alpha_hi * alpha_hi
    assert alpha_lo > 0, "S5 failed positive stability!"
    assert beta_sq_lo > 3 * (alpha_hi - r1_lo) ** 2, "S5 failed Varga violation (> pi/3 > 3*pi/10)!"
    print(f"[PASS] S5: Positively stable (alpha >= {float(alpha_lo):.5f} > 0) & violates Varga (beta^2 >= {float(beta_sq_lo):.5f} > 3*(alpha-r1)^2 <= {float(3*(alpha_hi-r1_lo)**2):.5f} => |arg| > pi/3 > 3*pi/10)")

    print("\nALL EXACT RATIONAL CHECKS PASSED WITH ZERO FLOATING-POINT ARITHMETIC.")


if __name__ == "__main__":
    main()
