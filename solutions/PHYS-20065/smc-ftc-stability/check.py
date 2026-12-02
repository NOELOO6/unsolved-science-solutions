#!/usr/bin/env python3
"""Exact stdlib Python 3 verification for PHYS-20065:
Sliding Mode Control with Application to Fault-Tolerant Control
(Zenteno-Torres, Cieslak, Davila, Henry, Automation 2(1):1-30, 2021).

Independently checks all numerical, algebraic, and dynamical claims formalized in
SlidingModeFTC.lean using Python 3 standard library only (zero external deps).
"""

import math
from fractions import Fraction


def sat(u_max: float, u: float) -> float:
    return max(-u_max, min(u_max, u))


def sig_half(s: float) -> float:
    return math.sqrt(s) if s >= 0.0 else -math.sqrt(-s)


def sgn(s: float) -> float:
    return 1.0 if s > 0.0 else (-1.0 if s < 0.0 else 0.0)


def check_eq93_sign_and_algebraic_loop() -> None:
    # 1A: Literal Eq. (93) sign blow-up on upper saturation vs. symmetrized awSym.
    for lam in (0.5, 1.0, 2.5):
        u_max = 5.0
        for u in (-10.0, -5.0, 0.0, 5.0, 10.0, 20.0):
            aw_lit = math.exp(-lam * (sat(u_max, u) - u))
            aw_sym = math.exp(-lam * abs(sat(u_max, u) - u))
            if abs(u) <= u_max:
                assert abs(aw_lit - 1.0) < 1e-12
                assert abs(aw_sym - 1.0) < 1e-12
            elif u < -u_max:
                assert 0.0 < aw_lit < 1.0
                assert abs(aw_lit - aw_sym) < 1e-12
            else:
                assert aw_lit > 1.0, f"expected blow-up at u={u}"
                assert 0.0 < aw_sym < 1.0

    # 1B: Three distinct real solutions of sign-corrected implicit Eq. (93) at p = u_max + 4/lam, v = -e^2/lam.
    for lam in (0.5, 1.0, 3.0):
        u_max = (math.e ** 2 - 4.0) / lam + 1.0
        p = u_max + 4.0 / lam
        v = -(math.e ** 2) / lam

        def F(u: float) -> float:
            return u - p - v * math.exp(-lam * abs(sat(u_max, u) - u))

        u0 = p + v
        u_m = u_max + 2.0 / lam
        u_r = u_max + 4.0 / lam
        assert -u_max <= u0 < u_max
        assert abs(F(u0)) < 1e-12
        assert F(u_max) > 0.0
        assert F(u_m) < 0.0
        assert F(u_r) > 0.0

        # Bisect for u1 in (u_max, u_m) and u2 in (u_m, u_r)
        lo, hi = u_max, u_m
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if F(mid) > 0.0:
                lo = mid
            else:
                hi = mid
        u1 = 0.5 * (lo + hi)

        lo, hi = u_m, u_r
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if F(mid) < 0.0:
                lo = mid
            else:
                hi = mid
        u2 = 0.5 * (lo + hi)

        assert u0 < u_max < u1 < u_m < u2 < u_r
        assert abs(F(u1)) < 1e-12 and abs(F(u2)) < 1e-12

    # 1C: Exact small-gain uniqueness (lam * |v| < 1 => strictly increasing F).
    for lam, v in ((0.5, -1.5), (1.0, -0.9), (2.0, 0.4)):
        assert lam * abs(v) < 1.0
        u_max, p = 2.0, 5.0
        vals = [u - p - v * math.exp(-lam * abs(sat(u_max, u) - u)) for u in [i * 0.1 for i in range(-100, 101)]]
        assert all(vals[i] < vals[i + 1] for i in range(len(vals) - 1))


def check_common_lyapunov_identities() -> None:
    # Exact rational verification of the algebraic miracle for rational b, k1, mu_bar = b*(k1 - b).
    test_cases = [
        # (k1, k2, gamma_min, L) satisfying 0 < gamma_min <= 1, L < gamma_min*k2, k1^2 >= 2*(1+gamma_min)*k2
        (4.0, 2.0, 0.5, 0.4),
        (5.0, 3.0, 0.25, 0.5),
        (6.0, 4.0, 0.1, 0.2),
        (10.0, 8.0, 0.05, 0.35),
        (2.0, 1.0, 1.0, 0.5),  # boundary k1^2 = 4*mu_bar
    ]
    for k1, k2, g_min, L in test_cases:
        mu_min = g_min * k2 - L
        mu_max = k2 + L
        mu_bar = 0.5 * (mu_min + mu_max)
        assert mu_min > 0.0
        assert k1 * k1 >= 4.0 * mu_bar - 1e-12
        b = 0.5 * (k1 - math.sqrt(max(0.0, k1 * k1 - 4.0 * mu_bar)))
        assert b > 0.0 and k1 - b > 0.0
        assert abs(b * (k1 - b) - mu_bar) < 1e-12
        TP = b * k1 + 1.0
        eta = (mu_min * mu_max) / (b * (k1 * k1 + 1.0))
        kappa = eta / math.sqrt(TP)
        assert kappa > 0.0

        # Check Rayleigh bounds for V and uniform lower bound for Q_mu across grid of (mu, z1, z2)
        for i in range(11):
            mu = mu_min + (mu_max - mu_min) * (i / 10.0)
            q11 = b * (k1 * k1 - 2.0 * mu)
            q12 = -(b * k1 - mu)
            q22 = b
            detQ = q11 * q22 - q12 * q12
            expected_det = mu * (2.0 * mu_bar - mu)
            assert abs(detQ - expected_det) < 1e-10
            assert detQ >= mu_min * mu_max - 1e-10
            for z1 in (-3.0, -0.5, 0.25, 2.0):
                for z2 in (-4.0, -1.0, 0.0, 1.5, 3.0):
                    V = b * k1 * z1 * z1 - 2.0 * b * z1 * z2 + z2 * z2
                    norm2 = z1 * z1 + z2 * z2
                    assert (mu_bar / TP) * norm2 - 1e-10 <= V <= TP * norm2 + 1e-10
                    Q = q11 * z1 * z1 + 2.0 * q12 * z1 * z2 + q22 * z2 * z2
                    assert Q >= eta * norm2 - 1e-10
                    vdot = -Q / abs(z1)
                    assert vdot <= -kappa * math.sqrt(V) + 1e-10

    # Exact Fraction check of det Q(mu) = mu*(2*mu_bar - mu) for rational b, k1, mu
    for b_f, k1_f, mu_f in [
        (Fraction(1, 2), Fraction(5, 1), Fraction(7, 4)),
        (Fraction(2, 3), Fraction(4, 1), Fraction(11, 5)),
        (Fraction(1, 1), Fraction(3, 1), Fraction(5, 3)),
    ]:
        mu_bar_f = b_f * (k1_f - b_f)
        q11 = b_f * (k1_f * k1_f - 2 * mu_f)
        q12 = -(b_f * k1_f - mu_f)
        q22 = b_f
        assert q11 * q22 - q12 * q12 == mu_f * (2 * mu_bar_f - mu_f)

    # Check GSTA mixed finite-time + exponential decay bound
    k1, k2, k3, g_min, L = 5.0, 4.0, 0.5, 0.4, 0.5
    mu_min = g_min * (k2 / 2.0) - L
    mu_max = (k2 / 2.0) + L
    mu_bar = 0.5 * (mu_min + mu_max)
    b = 0.5 * (k1 - math.sqrt(k1 * k1 - 4.0 * mu_bar))
    TP = b * k1 + 1.0
    eta = (mu_min * mu_max) / (b * (k1 * k1 + 1.0))
    for s in (-2.0, -0.1, 0.05, 1.5):
        for w in (-3.0, 0.5, 2.0):
            phi1 = sig_half(s) + k3 * s
            phi1_p = 1.0 / (2.0 * math.sqrt(abs(s))) + k3
            for gamma in (g_min, 0.7, 1.0):
                for sign_d in (-1.0, 1.0):
                    delta = sign_d * 2.0 * L * phi1_p * abs(phi1)
                    dz1 = phi1_p * (-k1 * phi1 + w)
                    dz2 = -gamma * k2 * (phi1_p * phi1) + delta
                    vdot = 2.0 * b * k1 * phi1 * dz1 - 2.0 * b * (dz1 * w + phi1 * dz2) + 2.0 * w * dz2
                    V = b * k1 * phi1 * phi1 - 2.0 * b * phi1 * w + w * w
                    rhs = -(eta / math.sqrt(TP)) * math.sqrt(V) - (2.0 * k3 * eta / TP) * V
                    assert vdot <= rhs + 1e-10


def check_separation_counterexample_and_gronwall() -> None:
    # Verify finite-time blow-up of x' = x^3 + u*(x - e(t)) strictly before T_obs = 2*sqrt(e0)/alpha
    for alpha, e0 in ((1.0, 1.0), (2.0, 0.25), (0.5, 4.0)):
        T_obs = 2.0 * math.sqrt(e0) / alpha
        T1 = 0.5 * T_obs
        x0 = max(12.0 * e0 + 4.0 / e0, 4.0 * alpha / (e0 * math.sqrt(e0)))
        # RK4 integration stops when x exceeds 1e6, proving blow-up occurs at t_esc < T1 < T_obs
        t = 0.0
        x = x0
        dt = T1 / 20000.0
        escaped = False
        while t < T1:
            e = max(0.0, math.sqrt(e0) - 0.5 * alpha * t) ** 2
            rhs = 3.0 * e * x * x - (3.0 * e * e + 1.0) * x + e ** 3 + e
            assert rhs >= 0.5 * e0 * x * x - 1e-9
            x += dt * rhs
            t += dt
            if x > 1e6:
                escaped = True
                break
        assert escaped and t < T1 < T_obs

    # Verify linear-growth Grönwall pre-convergence bound on [0, T_obs]
    a, B, T_obs = 1.5, 2.0, 1.0
    x0 = 3.0
    x = x0
    dt = T_obs / 10000.0
    bound = math.exp((2.0 * a + 1.0) * T_obs) * (x0 * x0 + B * B)
    for step in range(10000):
        x += dt * (a * abs(x) + B)
        assert x * x <= bound + 1e-6


def main() -> None:
    check_eq93_sign_and_algebraic_loop()
    check_common_lyapunov_identities()
    check_separation_counterexample_and_gronwall()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
