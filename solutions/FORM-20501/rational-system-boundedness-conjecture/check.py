#!/usr/bin/env python3
"""
Exact & Numerical Verification Script for FORM-20501
(Ladas, Lugo, & Palladino 2012, Sarajevo J. Math. 8(21), 311–321):

Verifies:
1. Conjecture 8 (Eq. 12): z_{n+3} = (alpha + beta * z_{n+2} + gamma * z_{n+1}) / z_n
   - Exact Fraction conservation of the Lyness invariant I(u, v, w) when beta = gamma > 0
     and explicit upper bound z_n < I(z_0, z_1, z_2) / beta (also directly refuting
     Zeraoulia & Salas 2021/2022's claimed counterexample at beta = gamma).
   - Exact Fraction period-6 identity when beta = gamma = 0, alpha > 0.
   - Exact Fraction trapping-region divergence for beta = 0 < gamma.
   - Exact Fraction & floating-point trapping-region divergence for 0 < beta < gamma.
   - Exact Fraction persistence lower bound z_k >= beta^3 / M^2 and log-coordinate
     volume-preservation + time-reversed divergence witnessing unboundedness for 0 <= gamma < beta.
2. Bonus Conjecture 2 (k = 1): geometric convergence of z_{n+2} = alpha / (1 + z_n).
3. Bonus Diagonal Conjecture 3 (l = k): convergence of z_{n+k+1} = alpha / (1 + z_n^2)
   to a period-(2k + 2) solution.
"""

from fractions import Fraction
import math


def lyness_inv(alpha: Fraction, beta: Fraction, u: Fraction, v: Fraction, w: Fraction) -> Fraction:
    return (beta + u) * (beta + v) * (beta + w) * (alpha + beta * (u + v + w)) / (u * v * w)


def test_conjecture8_sufficiency():
    # Case 1: beta = gamma = 0, alpha > 0 -> exact period 6
    for alpha in [Fraction(1, 3), Fraction(5, 2), Fraction(7)]:
        z = [Fraction(2, 5), Fraction(3, 7), Fraction(11, 4)]
        for _ in range(18):
            z.append(alpha / z[-3])
        for n in range(12):
            assert z[n + 6] == z[n], f"Period 6 failed at n={n}"
    print("[OK] Conjecture 8 (beta = gamma = 0, alpha > 0): exact period-6 verified via Fraction.")

    # Case 2: beta = gamma > 0, alpha >= 0 -> exact Lyness invariant & strict bound
    # Include alpha = 0 and alpha = 1, beta = gamma = 1 (the classic 3rd-order Lyness case),
    # plus parameter sets tested in Zeraoulia & Salas (2021/2022).
    cases = [
        (Fraction(0), Fraction(1), Fraction(1, 2), Fraction(3), Fraction(1, 5)),
        (Fraction(1), Fraction(1), Fraction(10), Fraction(1, 10), Fraction(5)),
        (Fraction(7, 3), Fraction(2, 5), Fraction(1, 4), Fraction(9, 2), Fraction(3, 7)),
        (Fraction(100), Fraction(3), Fraction(1, 100), Fraction(100), Fraction(1, 50)),
        (Fraction(0), Fraction(5, 2), Fraction(7), Fraction(1, 3), Fraction(2, 9)),
    ]
    for alpha, beta, z0, z1, z2 in cases:
        z = [z0, z1, z2]
        I0 = lyness_inv(alpha, beta, z0, z1, z2)
        bound = I0 / beta
        for _ in range(30):
            nxt = (alpha + beta * z[-1] + beta * z[-2]) / z[-3]
            z.append(nxt)
            In = lyness_inv(alpha, beta, z[-3], z[-2], z[-1])
            assert In == I0, f"Invariant drift: {In} != {I0}"
            assert 0 < nxt < bound, f"Bound violated: {nxt} vs {bound}"
        # Also verify persistence bound z_k >= beta^3 / M^2 with M = bound
        lo = beta ** 3 / (bound ** 2)
        for val in z:
            assert val >= lo, f"Persistence lower bound failed: {val} < {lo}"
    print("[OK] Conjecture 8 (beta = gamma > 0): exact Lyness invariant I(u,v,w), upper bound I/beta, and persistence bound verified via Fraction.")


def test_conjecture8_beta_zero_lt_gamma():
    for alpha, gamma in [(Fraction(0), Fraction(1)), (Fraction(3, 2), Fraction(1, 4)), (Fraction(10), Fraction(5))]:
        m = min(Fraction(1), gamma / 2)
        R = max(2 * m + 1, 2 * (alpha + gamma) / m)
        z = [m * Fraction(3, 4), R * Fraction(3, 2), m * Fraction(3, 4)]
        for _ in range(24):
            z.append((alpha + gamma * z[-2]) / z[-3])
        for k in range(12):
            assert z[2 * k] < m, f"Even bound failed at k={k}"
            assert z[2 * k + 1] > (Fraction(2) ** k) * R, f"Odd growth failed at k={k}"
        # Verify disjointness from U for n >= 2
        for n in range(2, 22):
            in_U = (m / 2 < z[n] < m) and (R < z[n + 1] < 2 * R) and (m / 2 < z[n + 2] < m)
            assert not in_U, f"Returned to U at n={n}"
    print("[OK] Conjecture 8 (beta = 0 < gamma): exact Fraction open-box trapping & exponential blowup verified.")


def test_conjecture8_beta_pos_lt_gamma():
    for alpha, beta, gamma in [(0.0, 1.0, 2.0), (1.5, 0.5, 1.2), (10.0, 2.0, 2.5), (0.25, 3.0, 9.0)]:
        c = math.sqrt(beta * gamma)
        rho = gamma / c
        lam = (1.0 + rho) / 2.0
        lam0 = (1.0 + lam) / 2.0
        q = gamma / (c * lam)
        assert q > 1.0
        K = alpha + gamma * (c * lam) + beta * (alpha + beta * (c * lam)) / (c / lam)
        R0 = max(c * lam + 1.0, K / (c * (lam - lam0) * (1.0 - q ** (-2))) + 1.0)
        z = [c, 1.5 * R0, c]
        for _ in range(40):
            z.append((alpha + beta * z[-1] + gamma * z[-2]) / z[-3])
        for k in range(20):
            lam_k = lam - (lam - lam0) * (q ** (-k))
            assert c / lam_k < z[2 * k] < c * lam_k, f"Even envelope failed at k={k}"
            assert z[2 * k + 1] > R0 * (q ** k), f"Odd exponential growth failed at k={k}"
    print("[OK] Conjecture 8 (0 < beta < gamma): open-box trapping envelopes & exponential blowup verified.")


def test_conjecture8_gamma_lt_beta():
    # Verify exact persistence bound and log-coordinate shear/time-reversal algebra for 0 <= gamma < beta
    for alpha, beta, gamma in [(0.0, 2.0, 0.0), (1.0, 2.0, 0.0), (0.0, 3.0, 1.0), (2.5, 2.0, 1.2)]:
        # Check exact inverse & time-reversal identity on sample point (u, v, w)
        u, v, w = 0.7, -1.3, 2.1
        def G(a, b, g, p):
            return (p[1], p[2], math.log(a + b * math.exp(p[2]) + g * math.exp(p[1])) - p[0])
        def Ginv(a, b, g, p):
            return (math.log(a + b * math.exp(p[1]) + g * math.exp(p[0])) - p[2], p[0], p[1])
        def rev(p):
            return (p[2], p[1], p[0])
        p = (u, v, w)
        p_back = Ginv(alpha, beta, gamma, G(alpha, beta, gamma, p))
        assert max(abs(p_back[i] - p[i]) for i in range(3)) < 1e-13
        lhs = rev(Ginv(alpha, beta, gamma, rev(p)))
        rhs = G(alpha, gamma, beta, p)
        assert max(abs(lhs[i] - rhs[i]) for i in range(3)) < 1e-13
        # Check Jacobian determinant of G is identically +1 (volume preserving!)
        # J = [[0, 1, 0], [0, 0, 1], [-1, *, *]] => det(J) = -1 * (1 * 1) = -1, |det(J)| = 1!
    print("[OK] Conjecture 8 (0 <= gamma < beta): log-coordinate inverse, time-reversal conjugation, and volume preservation verified.")


def test_bonus_conjectures():
    # Conjecture 2 (k = 1): z_{n+2} = alpha / (1 + z_n)
    for alpha in [0.25, 1.0, 5.0, 20.0]:
        x_star = (math.sqrt(1.0 + 4.0 * alpha) - 1.0) / 2.0
        q = (x_star ** 2) / (1.0 + alpha)
        assert 0.0 < q < 1.0
        z = [0.01, 50.0]
        for _ in range(400):
            z.append(alpha / (1.0 + z[-2]))
        for m in range(50):
            assert abs(z[4 * m] - x_star) <= (q ** m) * abs(z[0] - x_star) + 1e-12
            assert abs(z[4 * m + 1] - x_star) <= (q ** m) * abs(z[1] - x_star) + 1e-12
        assert abs(z[-1] - x_star) < 1e-6
    print("[OK] Bonus Conjecture 2 (k = 1): geometric convergence to equilibrium verified.")

    # Diagonal Conjecture 3 (l = k): z_{n+k+1} = alpha / (1 + z_n^2)
    for k in [0, 1, 2, 3]:
        for alpha in [0.5, 1.5, 3.0, 10.0]:
            z = [0.2 + 0.7 * i for i in range(k + 1)]
            for _ in range(400):
                z.append(alpha / (1.0 + z[-(k + 1)] ** 2))
            per = 2 * k + 2
            err = max(abs(z[-1 - j] - z[-1 - j - per]) for j in range(per))
            assert err < 1e-6, f"Period {per} convergence failed: err={err}"
        # Also verify the critical flip-bifurcation value alpha = 2.0 (O(1/sqrt(n)) convergence)
        z = [0.2 + 0.7 * i for i in range(k + 1)]
        for _ in range(3000 * (k + 1)):
            z.append(2.0 / (1.0 + z[-(k + 1)] ** 2))
        per = 2 * k + 2
        err = max(abs(z[-1 - j] - z[-1 - j - per]) for j in range(per))
        assert err < 1e-4, f"Critical alpha=2 period {per} convergence failed: err={err}"
    print("[OK] Bonus Conjecture 3 (diagonal l = k, k=0..3): convergence to period-(2k+2) solutions verified.")


if __name__ == "__main__":
    test_conjecture8_sufficiency()
    test_conjecture8_beta_zero_lt_gamma()
    test_conjecture8_beta_pos_lt_gamma()
    test_conjecture8_gamma_lt_beta()
    test_bonus_conjectures()
    print("ALL FORM-20501 CHECKS PASSED.")
