#!/usr/bin/env python3
"""Exact rational and numerical verification for PHYS-20931:
Disproof and Complete Classification of Blondel-Megretski Problem 1.1 (Problem 3 / Conjecture)
by G. Fernandez-Anaya & J. C. Martinez-Garcia (2004).
Zero external dependencies (Python 3 stdlib only).
"""
from fractions import Fraction
import cmath
import math


def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def poly_eval_q(coeffs, x):
    acc = Fraction(0)
    xp = Fraction(1)
    for c in coeffs:
        acc += c * xp
        xp *= x
    return acc


def coeff_map(q_coeffs, p_coeffs):
    return [poly_eval_q(q_coeffs, a) for a in p_coeffs]


def top_hurwitz_minor(p):
    # p = [a_0, a_1, ..., a_n], n >= 3
    n = len(p) - 1
    assert n >= 3
    return p[n - 1] * p[n - 2] - p[n] * p[n - 3]


def quartic_rh_det(p):
    # p = [a_0, a_1, a_2, a_3, a_4]
    a0, a1, a2, a3, a4 = p
    return a3 * a2 * a1 - a4 * a1 * a1 - a3 * a3 * a0


def complex_roots_cubic_cardano_check(a3, a2, a1, a0):
    # Verify roots of a3 z^3 + a2 z^2 + a1 z + a0 via Durand-Kerner in complex float
    coeffs = [float(a0), float(a1), float(a2), float(a3)]
    def ev(z):
        return ((coeffs[3] * z + coeffs[2]) * z + coeffs[1]) * z + coeffs[0]
    roots = [complex(0.4, 0.9) ** k for k in range(1, 4)]
    for _ in range(300):
        for i in range(3):
            denom = complex(1, 0)
            for j in range(3):
                if i != j:
                    denom *= (roots[i] - roots[j])
            roots[i] -= ev(roots[i]) / (coeffs[3] * denom)
    for r in roots:
        assert abs(ev(r)) < 1e-9, f"Residual too large: {ev(r)}"
    return roots


def verify_concrete_counterexamples():
    print("=== 1. Concrete exact Q-arithmetic counterexamples to Problem 1.1 Conjecture 3 ===")
    # Counterexample A: zero constant term, strictly positive coefficients q(x) = x + x^2
    p = [Fraction(19), Fraction(10), Fraction(2), Fraction(1)]  # s^3 + 2 s^2 + 10 s + 19
    q = [Fraction(0), Fraction(1), Fraction(1)]                 # x + x^2
    assert all(a > 0 for a in p)
    assert top_hurwitz_minor(p) == Fraction(1) > 0              # 2*10 - 1*19 = 1 > 0 -> Hurwitz
    qp = coeff_map(q, p)
    assert qp == [Fraction(380), Fraction(110), Fraction(6), Fraction(2)]
    assert top_hurwitz_minor(qp) == Fraction(-100) < 0          # 6*110 - 2*380 = -100 < 0 -> NOT Hurwitz
    r_p = complex_roots_cubic_cardano_check(1, 2, 10, 19)
    r_qp = complex_roots_cubic_cardano_check(2, 6, 110, 380)
    assert all(r.real < -1e-3 for r in r_p), f"p roots not all LHP: {r_p}"
    assert any(r.real > 1e-3 for r in r_qp), f"T_q(p) has no RHP root: {r_qp}"
    print(f"  p(s) = s^3 + 2s^2 + 10s + 19: Delta_2 = {top_hurwitz_minor(p)} > 0, max Re(root) = {max(r.real for r in r_p):.6f} < 0")
    print(f"  q(x) = x + x^2 -> T_q(p)(s) = 2s^3 + 6s^2 + 110s + 380: Delta_2 = {top_hurwitz_minor(qp)} < 0, max Re(root) = {max(r.real for r in r_qp):.6f} > 0")

    # Counterexample B: degree-1 affine q(x) = 2 + x (strictly positive coefficients!)
    p2 = [Fraction(39), Fraction(20), Fraction(20), Fraction(10)]  # 10s^3 + 20s^2 + 20s + 39
    q2 = [Fraction(2), Fraction(1)]                                # 2 + x
    assert top_hurwitz_minor(p2) == Fraction(10) > 0
    qp2 = coeff_map(q2, p2)
    assert qp2 == [Fraction(41), Fraction(22), Fraction(22), Fraction(12)]
    assert top_hurwitz_minor(qp2) == Fraction(-8) < 0              # 22*22 - 12*41 = 484 - 492 = -8 < 0
    print(f"  p2(s) = 10s^3 + 20s^2 + 20s + 39, q2(x) = 2 + x -> Delta_2(T_q2(p2)) = {top_hurwitz_minor(qp2)} < 0")

    # Counterexample C: constant positive q(x) = c > 0 for all degrees n = 3..12
    for n in range(3, 13):
        # p = (s + 1)^n is strictly Hurwitz; T_c(p) = c * (1 + s + ... + s^n) has Delta_2 = c^2 - c^2 = 0
        q_const = [Fraction(5)]
        p_binom = [Fraction(1)]
        for _ in range(n):
            p_binom = poly_mul(p_binom, [Fraction(1), Fraction(1)])
        qp_c = coeff_map(q_const, p_binom)
        assert top_hurwitz_minor(qp_c) == Fraction(0)
    print("  Verified constant q(x) = 5 fails Hurwitz top minor (Delta_2 = 0) for all n = 3..12.")


def verify_lagrange_and_all_degree_obstruction():
    print("=== 2. Lagrange strict log-convexity & universal all-degree (n >= 3) necessity ===")
    test_qs = [
        [Fraction(1), Fraction(1)],                      # 1 + x
        [Fraction(0), Fraction(1), Fraction(1)],         # x + x^2
        [Fraction(0), Fraction(1), Fraction(0), Fraction(3)],  # x + 3 x^3
        [Fraction(2), Fraction(0), Fraction(5), Fraction(0), Fraction(7)],  # 2 + 5 x^2 + 7 x^4
        [Fraction(0), Fraction(0), Fraction(1, 3), Fraction(2, 5)],         # (1/3)x^2 + (2/5)x^3
    ]
    for q in test_qs:
        # Check exact Lagrange identity: q(1)*q(t^2) - q(t)^2 = sum_{i<j} c_i c_j (t^j - t^i)^2
        for t in [Fraction(2), Fraction(3), Fraction(5, 2)]:
            lhs = poly_eval_q(q, Fraction(1)) * poly_eval_q(q, t * t) - poly_eval_q(q, t) ** 2
            rhs = sum(
                q[i] * q[j] * (t ** j - t ** i) ** 2
                for i in range(len(q)) for j in range(i + 1, len(q))
            )
            assert lhs == rhs and lhs > 0, f"Lagrange identity mismatch: {lhs} vs {rhs}"

        # Construct explicit Hurwitz p_n(s) = (s^3 + 2s^2 + 2s + (4 - eps)) * (s + delta)^(n-3) for n = 3..8
        # Pick eps small enough that q(1)*q(4 - eps) > q(2)^2
        eps = Fraction(1, 10)
        while poly_eval_q(q, Fraction(1)) * poly_eval_q(q, Fraction(4) - eps) <= poly_eval_q(q, Fraction(2)) ** 2:
            eps /= 2
        p3 = [Fraction(4) - eps, Fraction(2), Fraction(2), Fraction(1)]
        assert top_hurwitz_minor(p3) == eps > 0
        for n in range(3, 9):
            delta = Fraction(1, 100)
            while True:
                pn = p3[:]
                for _ in range(n - 3):
                    pn = poly_mul(pn, [delta, Fraction(1)])
                qpn = coeff_map(q, pn)
                if top_hurwitz_minor(qpn) < 0:
                    break
                delta /= 2
                assert delta > Fraction(1, 10 ** 18)
            assert top_hurwitz_minor(pn) > 0 and top_hurwitz_minor(qpn) < 0
    print(f"  Verified exact Lagrange identity and universal n=3..8 top-minor failure for all {len(test_qs)} non-monomial families.")


def verify_monomial_sufficiency_deg3_deg4():
    print("=== 3. Exact monomial sufficiency (q(x) = c * x^m, c > 0, m >= 1) for n = 3, 4 ===")
    # Cubic: a2*a1 > a3*a0 => (c a2^m)(c a1^m) > (c a3^m)(c a0^m)
    # Quartic: a3*a2*a1 > a4*a1^2 + a3^2*a0 => u + v < 1 => u^m + v^m < 1
    quartics = [
        [Fraction(1), Fraction(2), Fraction(3), Fraction(2), Fraction(1)],
        [Fraction(1, 2), Fraction(1), Fraction(2), Fraction(1), Fraction(1)],
        [Fraction(5), Fraction(7), Fraction(11), Fraction(4), Fraction(2)],
        [Fraction(1, 10), Fraction(1), Fraction(5), Fraction(2), Fraction(3)],
    ]
    for p in quartics:
        assert quartic_rh_det(p) > 0
        for m in range(1, 8):
            c = Fraction(3, 2)
            q = [Fraction(0)] * m + [c]
            qp = coeff_map(q, p)
            assert quartic_rh_det(qp) > 0
    # Verify exact quartic factorization identity
    for (u1, v1, u2, v2) in [(Fraction(1), Fraction(2), Fraction(3), Fraction(5)),
                             (Fraction(1, 2), Fraction(7, 3), Fraction(4, 5), Fraction(1, 4))]:
        p = poly_mul([v1, u1, Fraction(1)], [v2, u2, Fraction(1)])
        lhs = quartic_rh_det(p)
        rhs = u1 * u2 * ((v1 - v2) ** 2 + (u1 + u2) * (u1 * v2 + u2 * v1))
        assert lhs == rhs and lhs > 0
    print("  Verified cubic/quartic monomial preservation (m=1..7) and exact quartic SOS determinant identity.")


def verify_schur_disproof_even_for_monomials():
    print("=== 4. Discrete-time Schur stability fails EVEN for monomials q(x) = x^m (m >= 2) ===")
    # p(z) = 3 z^2 + 4 z + 2 has roots (-2 +/- i*sqrt(2))/3 with |z|^2 = 6/9 = 2/3 < 1
    for m in range(2, 15):
        a2, a1, a0 = 3 ** m, 4 ** m, 2 ** m
        # Value at z = -1 is 3^m - 4^m + 2^m < 0 while leading coeff 3^m > 0 -> real root in (-inf, -1)
        val_neg1 = a2 - a1 + a0
        assert val_neg1 < 0, f"Expected < 0 at m={m}, got {val_neg1}"
        # Real root formula: (-4^m - sqrt(16^m - 4*6^m)) / (2*3^m) < -1
        disc = a1 * a1 - 4 * a2 * a0
        assert disc > 0
        r_min = (-a1 - math.sqrt(disc)) / (2 * a2)
        assert r_min < -1.0
    print("  Verified p(z) = 3z^2 + 4z + 2 (|z| = sqrt(2/3) < 1) loses Schur stability under q(x) = x^m for all m = 2..14.")


def verify_spr0_composition_preservation():
    print("=== 5. Problem 1.1 (Problems 1 & 2): SPR_0 rational composition preserves Hurwitz stability ===")
    # Example SPR_0 rational function: H(s) = (s + 2) / (s + 1)
    # Re(H(x + i y)) = ((x+2)(x+1) + y^2) / ((x+1)^2 + y^2) > 0 for all x >= 0!
    # Compose p(s) = s^3 + 2 s^2 + 10 s + 19 with H(s) = (s+2)/(s+1):
    # Numerator: P(s)^3 + 2 P(s)^2 Q(s) + 10 P(s) Q(s)^2 + 19 Q(s)^3
    P = [Fraction(2), Fraction(1)]  # s + 2
    Q = [Fraction(1), Fraction(1)]  # s + 1
    def pow_poly(a, k):
        r = [Fraction(1)]
        for _ in range(k):
            r = poly_mul(r, a)
        return r
    p_coeffs = [Fraction(19), Fraction(10), Fraction(2), Fraction(1)]
    comp = [Fraction(0)] * 4
    for j, aj in enumerate(p_coeffs):
        term = poly_mul(pow_poly(P, j), pow_poly(Q, 3 - j))
        for k in range(4):
            comp[k] += aj * term[k]
    assert all(c > 0 for c in comp)
    assert top_hurwitz_minor(comp) > 0
    roots = complex_roots_cubic_cardano_check(*reversed(comp))
    assert all(r.real < -1e-3 for r in roots)
    print(f"  Composed cubic numerator: {[int(c) for c in comp]}, Delta_2 = {top_hurwitz_minor(comp)} > 0, max Re(root) = {max(r.real for r in roots):.6f} < 0")


if __name__ == "__main__":
    verify_concrete_counterexamples()
    verify_lagrange_and_all_degree_obstruction()
    verify_monomial_sufficiency_deg3_deg4()
    verify_schur_disproof_even_for_monomials()
    verify_spr0_composition_preservation()
    print("\nALL CHECKS PASSED.")
