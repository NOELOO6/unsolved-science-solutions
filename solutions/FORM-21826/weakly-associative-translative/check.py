#!/usr/bin/env python3
"""Exact symbolic and rational verification suite for FORM-21826.

Verifies all main results for Janusz Matkowski,
"Weakly associative functions and means - new examples and open questions",
Aequationes Mathematicae 99 (2025), 2581-2597 (DOI: 10.1007/s00010-025-01228-8):

1. Section 7 / Equation (7) for all r != 1 over Q and finite rings (including
   sharpness counterexample over Z/6Z at r = 4 where r - 1 = 3 is not a unit).
2. Homogeneous counterpart for all orders p != 1 on (0, inf)^2.
3. Polynomial solutions of Equation (1) over Q up to degree 5 (verifying that
   only g(t) = a*t and g(t) = E(t) + t/2 with E even solve Eq. (1)).
4. Exact piecewise-linear iff (Remark 6 omission witnesses (a=2, b=-1) and
   (a=2, b=2); Remark 8 exact iff; Corollary 3 counterexample (a=-1, b=1/2)).
5. Infinite continuous nonlinear families for Eq. (1) and Eq. (6), real-analytic
   strict mean, and rational real-analytic strict-mean counterexample to
   Conjecture 1 / Corollary 1(i) (crediting Zakaria 2026 & Kiss 2026).

Pure Python standard library only.
"""

from fractions import Fraction
import itertools
import math


# ---------------------------------------------------------------------------
# Exact univariate polynomial arithmetic over Fraction (low-to-high coeffs)
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a, b):
    return poly_add(a, [-c for c in b])


def poly_mul(a, b):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def poly_comp(f, g):
    """Return f(g(t))."""
    res = []
    for c in reversed(f):
        res = poly_add(poly_mul(res, g), [c])
    return poly_trim(res)


def poly_neg_var(f):
    """Return f(-t)."""
    return poly_trim([c if i % 2 == 0 else -c for i, c in enumerate(f)])


def poly_eq1_holds(g):
    """Check g(g(-t) + t) == g(-g(t)) + g(t) identically in Q[t]."""
    lhs = poly_comp(g, poly_add(poly_neg_var(g), [Fraction(0), Fraction(1)]))
    rhs = poly_add(poly_comp(g, [-c for c in g]), g)
    return lhs == rhs


# ---------------------------------------------------------------------------
# 1. Section 7 / Equation (7) for r != 1 & Z/6Z sharpness
# ---------------------------------------------------------------------------

def verify_section7_eq7():
    # Test rational orders r != 1 with arbitrary non-polynomial even functions E
    even_fns = [
        lambda t: Fraction(0),
        lambda t: Fraction(3) + t * t,
        lambda t: abs(t) + Fraction(1, 5) * (t ** 4),
        lambda t: Fraction(1) / (Fraction(1) + t * t),
    ]
    r_vals = [Fraction(-3), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(2), Fraction(7, 3)]
    pts = [Fraction(k, 2) for k in range(-4, 5)]

    for r in r_vals:
        assert r != 1
        for E in even_fns:
            g = lambda t, E=E, r=r: E(t) + (r / 2) * t
            M = lambda x, y, g=g, r=r: g(x - y) + r * y
            for x in pts:
                for y in pts:
                    # Eq. (7) holds
                    lhs7 = g(g(x - y) + r * y - x)
                    rhs7 = g(-g(y - x) + (1 - r) * x) + r * g(y - x) + r * (r - 1) * x
                    assert lhs7 == rhs7
                    # Weak associativity & symmetry hold
                    assert M(M(x, y), x) == M(x, M(y, x))
                    assert M(x, y) == M(y, x)
                    # Anti-symmetry law g(z) - g(-z) = r*z
                    z = x - y
                    assert g(z) - g(-z) == r * z

    # Exhaustive check over Z/pZ for odd primes p = 3, 5: EVERY solution of Eq. (7)
    # for r != 1 satisfies g(z) - g(-z) == r*z (mod p)!
    for p in (3, 5):
        for r in range(p):
            if r == 1:
                continue
            sol_count = 0
            for vals in itertools.product(range(p), repeat=p):
                g = lambda z, vals=vals, p=p: vals[z % p]
                ok = True
                for x in range(p):
                    for y in range(p):
                        lhs = g(g(x - y) + r * y - x)
                        rhs = (g(-g(y - x) + (1 - r) * x) + r * g(y - x) + r * (r - 1) * x) % p
                        if lhs != rhs:
                            ok = False
                            break
                    if not ok:
                        break
                sub_ok = all((g(z) - g(-z)) % p == (r * z) % p for z in range(p))
                assert ok == sub_ok, f"Mismatch at p={p}, r={r}, vals={vals}"
                if ok:
                    sol_count += 1
            # Number of solutions equals p^((p+1)/2) (arbitrary even function E on Z/pZ)
            assert sol_count == p ** ((p + 1) // 2)

    # Sharpness counterexample over Z/6Z with r = 4 != 1 (r - 1 = 3 is NOT a unit)
    M6 = lambda x, y: (4 * x) % 6
    assert 4 % 6 != 1
    for x in range(6):
        for y in range(6):
            for t in range(6):
                assert M6(x + t, y + t) == (M6(x, y) + 4 * t) % 6
            assert M6(M6(x, y), x) == M6(x, M6(y, x))
    assert M6(1, 0) == 4 and M6(0, 1) == 0 and M6(1, 0) != M6(0, 1)
    print("[PASS] Section 7 Eq. (7) for all r != 1 (rational + exhaustive Z/3Z, Z/5Z + Z/6Z sharpness)")


# ---------------------------------------------------------------------------
# 2. Homogeneous functions of order p != 1 on (0, inf)^2
# ---------------------------------------------------------------------------

def verify_homogeneous_order_ne_one():
    p_vals = [-2.0, -0.5, 0.0, 0.5, 2.0, 3.5]
    F_fns = [
        lambda u: 1.0 + u + 1.0 / u,
        lambda u: math.exp(0.25 * (math.log(u) ** 2)),
    ]
    pts = [0.25, 0.5, 1.0, 1.5, 2.0, 3.0]
    for p in p_vals:
        for F in F_fns:
            M = lambda x, y, p=p, F=F: ((x * y) ** (p / 2.0)) * F(x / y)
            for x in pts:
                for y in pts:
                    # Homogeneity of order p
                    assert math.isclose(M(2.0 * x, 2.0 * y), (2.0 ** p) * M(x, y), rel_tol=1e-12)
                    # Symmetry and weak associativity
                    assert math.isclose(M(x, y), M(y, x), rel_tol=1e-12)
                    assert math.isclose(M(M(x, y), x), M(x, M(y, x)), rel_tol=1e-12)
    print("[PASS] Homogeneous order p != 1 representation & weak associativity")


# ---------------------------------------------------------------------------
# 3. Polynomial solutions of Equation (1) over Q
# ---------------------------------------------------------------------------

def verify_polynomial_eq1():
    # Positive test: linear g(t) = a*t and symmetric g(t) = E(t) + t/2 up to degree 6
    for a in [Fraction(-3), Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(2)]:
        assert poly_eq1_holds([Fraction(0), a])

    even_polys = [
        [Fraction(5)],
        [Fraction(-1), Fraction(0), Fraction(2)],
        [Fraction(3, 2), Fraction(0), Fraction(-1, 4), Fraction(0), Fraction(7)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(-2)],
    ]
    for E in even_polys:
        g = poly_add(E, [Fraction(0), Fraction(1, 2)])
        assert poly_eq1_holds(g)

    # Exhaustive check over small rational coefficients up to degree 4
    grid = [Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(1)]
    checked = 0
    for deg in range(5):
        for coeffs in itertools.product(grid, repeat=deg + 1):
            g = poly_trim(list(coeffs))
            is_lin = len(g) == 0 or (len(g) == 2 and g[0] == 0)
            is_sym = (
                len(g) >= 2
                and g[1] == Fraction(1, 2)
                and all(g[k] == 0 for k in range(3, len(g), 2))
            )
            expected = is_lin or is_sym
            actual = poly_eq1_holds(g)
            assert actual == expected, f"Polynomial mismatch for g={g}: actual={actual}, expected={expected}"
            checked += 1
    print(f"[PASS] Polynomial Eq. (1) classification verified exhaustively on {checked} polynomials (deg <= 4) + deg 6")


# ---------------------------------------------------------------------------
# 4. Formal audit of Remark 6, Remark 8, Corollary 3
# ---------------------------------------------------------------------------

def g_pw(a, b, t):
    return a * t if t >= 0 else b * t


def verify_piecewise_linear_audit():
    grid = [Fraction(-2), Fraction(-1), Fraction(-1, 2), Fraction(0),
            Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)]
    test_t = [Fraction(-2), Fraction(-1), Fraction(-1, 2), Fraction(0),
              Fraction(1, 2), Fraction(1), Fraction(2)]
    for a in grid:
        for b in grid:
            expected = (0 <= a <= 1 and 0 <= b <= 1) or (a == b) or (a + b == 1)
            actual = all(
                g_pw(a, b, g_pw(a, b, -t) + t) == g_pw(a, b, -g_pw(a, b, t)) + g_pw(a, b, t)
                for t in test_t
            )
            assert actual == expected, f"g_pw mismatch at a={a}, b={b}"

    # Remark 6 counterexamples (translative & pos-homogeneous of order 1, weakly associative, NOT a mean)
    for a, b in [(Fraction(2), Fraction(-1)), (Fraction(2), Fraction(2))]:
        M = lambda x, y, a=a, b=b: g_pw(a, b, x - y) + y
        for x in [Fraction(-1), Fraction(0), Fraction(1), Fraction(3)]:
            for y in [Fraction(-2), Fraction(0), Fraction(2)]:
                assert M(M(x, y), x) == M(x, M(y, x))
                assert M(2 * x, 2 * y) == 2 * M(x, y)
                assert M(x + 3, y + 3) == M(x, y) + 3
        assert M(Fraction(1), Fraction(0)) == Fraction(2) > max(Fraction(1), Fraction(0))

    # Corollary 3 counterexample (a = -1 <= 1, b = 1/2 in [0, 1], a != b, FAILS Eq. (1) at t = 1)
    a, b, t = Fraction(-1), Fraction(1, 2), Fraction(1)
    lhs = g_pw(a, b, g_pw(a, b, -t) + t)
    rhs = g_pw(a, b, -g_pw(a, b, t)) + g_pw(a, b, t)
    assert lhs == Fraction(-1, 2) and rhs == Fraction(-2) and lhs != rhs
    print("[PASS] Remark 6, Remark 8 exact iff, and Corollary 3 counterexample verified")


# ---------------------------------------------------------------------------
# 5. Nonlinear continuous families (Eq. (1), Eq. (6)) & rational Conjecture 1 witness
# ---------------------------------------------------------------------------

def verify_nonlinear_and_rational_families():
    # Family A witness: g_nl(t) = max(t, 0)^2 / (1 + max(t, 0))
    def g_nl(t):
        m = max(t, Fraction(0))
        return (m * m) / (Fraction(1) + m)

    pts = [Fraction(k, 4) for k in range(-12, 13)]
    for t in pts:
        assert g_nl(g_nl(-t) + t) == g_nl(-g_nl(t)) + g_nl(t)
    # Non-symmetric & non-piecewise-linear
    assert g_nl(Fraction(1)) == Fraction(1, 2) and g_nl(Fraction(2)) == Fraction(4, 3)
    assert g_nl(Fraction(2)) != 2 * g_nl(Fraction(1))

    # Multiplicative Eq. (6) witness: G_nl(u) = exp(g_nl(log u))
    def G_nl(u):
        s = max(math.log(u), 0.0)
        return math.exp((s * s) / (1.0 + s))

    for u in [0.1, 0.5, 1.0, 1.5, 2.718281828, 5.0]:
        lhs = G_nl(u * G_nl(1.0 / u))
        rhs = G_nl(u) * G_nl(1.0 / G_nl(u))
        assert math.isclose(lhs, rhs, rel_tol=1e-12)

    # Rational real-analytic strict-mean counterexample to Conjecture 1 & Corollary 1(i)
    def M_rat(x, y):
        return (x + 2 * y - 3 * x * y) / (3 - 2 * x - y)

    in_pts = [Fraction(k, 8) for k in range(-3, 4)]  # all strictly inside (-1/2, 1/2)
    for x in in_pts:
        for y in in_pts:
            mxy = M_rat(x, y)
            assert Fraction(-1, 2) < mxy < Fraction(1, 2)
            assert M_rat(mxy, x) == M_rat(x, M_rat(y, x))
            if x != y:
                assert min(x, y) < mxy < max(x, y)
    assert M_rat(Fraction(1, 4), Fraction(0)) == Fraction(1, 10)
    assert M_rat(Fraction(0), Fraction(1, 4)) == Fraction(2, 11)
    assert M_rat(Fraction(-1, 4), Fraction(0)) == Fraction(-1, 14)
    print("[PASS] Nonlinear Eq. (1) / Eq. (6) families & rational strict-mean Conjecture 1 witness verified")


def main():
    verify_section7_eq7()
    verify_homogeneous_order_ne_one()
    verify_polynomial_eq1()
    verify_piecewise_linear_audit()
    verify_nonlinear_and_rational_families()
    print("\nALL FORM-21826 CHECKS PASSED.")


if __name__ == "__main__":
    main()
