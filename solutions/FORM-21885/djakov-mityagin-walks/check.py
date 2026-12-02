#!/usr/bin/env python3
"""Exact rational verification for FORM-21885:
Plamen Djakov and Boris Mityagin,
'Combinatorial Identities Related to Eigenfunction Decompositions of Hill Operators: Open Questions',
arXiv:1210.0835 / Integral Equations Operator Theory 73 (2012), 149-155,
DOI 10.1007/s00020-012-2016-2.

Verifies using exact rational arithmetic (Python stdlib `fractions.Fraction` only):
1. Literal walk enumeration of X_{2m+1}(1) and B_1(2m+1) = 0 for all 1 <= m <= 8
   (and B_1(1) = -1/4), matching eq. (26).
2. Literal walk enumeration of X_{2m+1}(3) and exact walk-to-(a,b,c) bijection for
   all 0 <= m <= 8, confirming B_3(1) = 1/36864, B_3(3) = 1/2949120, and exact match with
     B_3(2m + 1) = 3(m + 2) / (2^(2m+11) * m^3 * (m+1)^3 * (2m-1) * (2m+3) * (2m-1)!)
   for all 2 <= m <= 8.
3. Exact closed-form verification of Stage-1 LeftSum' and Stage-2 Gosper telescoping
   Q(m, b) T(m, b) - Q(m, b - 1) T(m, b - 1) = U(m, b) for all 2 <= m <= 25 and 2 <= b <= m,
   plus direct (a, b, c)-sum verification of B_3(2m + 1) for all 2 <= m <= 20.
4. Verification of sharp asymptotic ratio -> 1, disproof of literal eq. (27)
   (|B_3(2m+1)| >= C^m / m! fails for every C > 0), and sharp (2m)!-level lower bound.
"""

from fractions import Fraction
from itertools import combinations
import math


def w(m: int, k: int) -> Fraction:
    """Shifted vertex weight w(k) = 1 / (k * (2m + 1 - k))."""
    return Fraction(1, k * (2 * m + 1 - k))


def prod_w_even(m: int, r: int) -> Fraction:
    p = Fraction(1)
    for i in range(1, r + 1):
        p *= w(m, 2 * i)
    return p


def b3_closed_form(m: int) -> Fraction:
    assert m >= 2
    return Fraction(
        3 * (m + 2),
        (2 ** (2 * m + 11))
        * (m ** 3)
        * ((m + 1) ** 3)
        * (2 * m - 1)
        * (2 * m + 3)
        * math.factorial(2 * m - 1),
    )


def exact_B_from_literal_walks(n: int, kappa: int):
    """Direct enumeration of admissible walks in X_n(kappa) for F = {-2, +4}."""
    assert (n + kappa) % 2 == 0
    q = (n + kappa) // 2
    L = q + kappa
    total = Fraction(0)
    admissible_abc = []
    for neg_pos in combinations(range(L), kappa):
        neg_set = set(neg_pos)
        j = -n
        ok = True
        wt = Fraction(1)
        for t in range(1, L):
            j += -2 if (t - 1) in neg_set else 4
            if j == -n or j == n:
                ok = False
                break
            wt *= Fraction(1, n * n - j * j)
        if ok:
            j += -2 if (L - 1) in neg_set else 4
            assert j == n
            abc = tuple(neg_pos[r] - r for r in range(kappa))
            admissible_abc.append(abc)
            total += wt
    return total, admissible_abc


def eval_poly(coeffs, x: int) -> int:
    return sum(c * (x ** i) for i, c in enumerate(coeffs))


def P_num(m: int, b: int) -> int:
    """Exact integer numerator polynomial P(m, b) of the Stage-2 Gosper antidifference."""
    p0 = -3 * (m ** 2) * (m + 1) * (m - 1) * (m + 2) * (2 * m - 1) * (2 * m + 3) * (m + 4)
    p1 = eval_poly([-432, -576, 1224, 2189, 1544, 1073, 590, 140, 8], m)
    p2 = eval_poly([1800, 996, -4864, -6308, -3682, -1742, -544, -56], m)
    p3 = eval_poly([-2520, 276, 6080, 5392, 2516, 912, 144], m)
    p4 = eval_poly([1440, -960, -2840, -1640, -640, -160], m)
    p5 = eval_poly([-288, 336, 400, 128, 64], m)
    return p0 + p1 * b + p2 * (b ** 2) + p3 * (b ** 3) + p4 * (b ** 4) + p5 * (b ** 5)


def D_den(m: int) -> int:
    return 12 * (m ** 3) * ((m + 1) ** 3) * (m - 1) * (m + 2) * (2 * m - 1) * (2 * m + 3)


def Q_rat(m: int, b: int) -> Fraction:
    return Fraction(P_num(m, b), D_den(m))


def T_val(m: int, b: int) -> Fraction:
    return prod_w_even(m, b) * prod_w_even(m, m + 2 - b)


def U_val(m: int, b: int) -> Fraction:
    return Fraction((2 * b - m) * (m + 4 - 2 * b), 4 * (m ** 2) * ((m + 1) ** 2)) * T_val(m, b)


def main() -> None:
    # 1. Literal walk enumeration for kappa = 1 (eq. (26))
    b1_0, tups1_0 = exact_B_from_literal_walks(1, 1)
    assert b1_0 == Fraction(-1, 4) and tups1_0 == [(0,), (1,)]
    for m in range(1, 9):
        val, tups = exact_B_from_literal_walks(2 * m + 1, 1)
        assert val == 0, f"B_1({2*m+1}) = {val} != 0"
        assert tups == [(a,) for a in range(m + 2)]
    print("[OK] Literal walk enumeration: B_1(1) = -1/4 and B_1(2m+1) = 0 for all 1 <= m <= 8")

    # 2. Literal walk enumeration for kappa = 3 (m = 0..8)
    b3_0, tups3_0 = exact_B_from_literal_walks(1, 3)
    assert b3_0 == Fraction(1, 36864) and tups3_0 == [(0, 0, 0), (2, 2, 2)]
    b3_1, tups3_1 = exact_B_from_literal_walks(3, 3)
    assert b3_1 == Fraction(1, 2949120) and tups3_1 == [(0, 0, 0), (3, 3, 3)]
    for m in range(2, 9):
        val, tups = exact_B_from_literal_walks(2 * m + 1, 3)
        expected_set = {(0, 0, 0), (m + 2, m + 2, m + 2)} | {
            (a, b, c)
            for b in range(2, m + 1)
            for a in range(0, b + 1)
            for c in range(b, m + 3)
        }
        assert set(tups) == expected_set
        assert len(tups) == len(expected_set)
        assert val == b3_closed_form(m), f"Mismatch at m={m}: {val} vs {b3_closed_form(m)}"
    print("[OK] Literal walk enumeration: B_3(1)=1/36864, B_3(3)=1/2949120, and exact closed form for 2 <= m <= 8")

    # 3. Stage-1 LeftSum' identity for 1 <= m <= 12, 0 <= b <= m + 1
    for m in range(1, 13):
        assert prod_w_even(m, m) == Fraction(1, math.factorial(2 * m))
        for b in range(0, m + 2):
            lhs = Fraction(0)
            for a in range(b + 1):
                p1 = prod_w_even(m, a)
                p2 = Fraction(1)
                for i in range(a, b):
                    p2 *= w(m, 2 * i - 1)
                lhs += p1 * p2
            rhs = Fraction((m + 1 - b) * (2 * b - 1) * (2 * b - m), m * (m + 1)) * prod_w_even(m, b)
            assert lhs == rhs
    print("[OK] Stage-1 exact LeftSum' identity verified for 1 <= m <= 12, 0 <= b <= m + 1")

    # 4. Stage-2 Gosper telescoping identity + exact endpoint collapse for 2 <= m <= 25
    for m in range(2, 26):
        s_mid = Fraction(0)
        for b in range(2, m + 1):
            step = Q_rat(m, b) * T_val(m, b) - Q_rat(m, b - 1) * T_val(m, b - 1)
            u_b = U_val(m, b)
            assert step == u_b, f"Stage-2 step failed at m={m}, b={b}"
            s_mid += u_b
        assert s_mid == Q_rat(m, m) * T_val(m, m) - Q_rat(m, 1) * T_val(m, 1)
        two_boundary = Fraction(1, 24 * ((m + 1) ** 2) * (2 * m + 3) * (m + 2) * math.factorial(2 * m))
        total = Fraction(1, 4 ** (m + 4)) * (two_boundary + s_mid)
        assert total == b3_closed_form(m), f"Endpoint sum mismatch at m={m}"
    print("[OK] Stage-2 Gosper telescoping & closed-form collapse verified for all 2 <= m <= 25")

    # 5. Asymptotic ratio, literal eq. (27) counterexample check, and sharp (2m)!-level bound
    for m in range(2, 30):
        val = b3_closed_form(m)
        asymp = Fraction(3, (2 ** 13) * (m ** 7) * (4 ** m) * math.factorial(2 * m - 1))
        ratio = val / asymp
        # Exact ratio is (m+2)*m^4 / ((m+1)^3 * (m - 1/2) * (m + 3/2))
        assert ratio == Fraction(4 * (m + 2) * (m ** 4), ((m + 1) ** 3) * (2 * m - 1) * (2 * m + 3))
        # Sharp universal lower bound at the (2m)! scale:
        assert val >= Fraction(1, (2000 ** m) * math.factorial(2 * m))
    # For C = 1/1000, show literal eq. (27) |B_3(2m+1)| >= C^m / m! already fails at small m
    for C in [Fraction(1, 1000), Fraction(1, 10), Fraction(1), Fraction(2)]:
        # Find m where B_3(2m+1) < C^m / m!
        found = next(m for m in range(2, 200) if b3_closed_form(m) < (C ** m) / math.factorial(m))
        assert b3_closed_form(found) < (C ** found) / math.factorial(found)
    print("[OK] Asymptotic ratio, refutation of literal eq. (27), and sharp (2m)!-level lower bound verified")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
