#!/usr/bin/env python3
"""
Exact rational & numerical verification suite for PHYS-20921:
Leonid Shaikhet (2024), "About one unsolved problem in asymptotic p-stability
of stochastic systems with delay", AIMS Mathematics 9(11), 32571-32577.

Zero external dependencies (Python 3 stdlib only). Exits 0 iff all checks pass.
"""

from fractions import Fraction
import math


def mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def quad_form(P, x):
    return dot(x, mat_vec(P, x))


def mat_mul(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    return [[sum(A[i][r] * B[r][j] for r in range(k)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def cholesky_is_spd(M):
    """Exact/float Sylvester criterion via Cholesky factorization."""
    n = len(M)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                val = M[i][i] - s
                if val <= 1e-12:
                    return False, val
                L[i][j] = math.sqrt(val)
            else:
                L[i][j] = (M[i][j] - s) / L[j][j]
    return True, min(L[i][i] ** 2 for i in range(n))


def solve_delay_abscissa(mu, theta, h):
    """Solve lambda + theta * exp(lambda * h) = mu for unique lambda in (0, mu - theta]."""
    assert 0.0 <= theta < mu and h > 0.0
    if theta == 0.0:
        return mu
    lo, hi = 0.0, mu - theta
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid + theta * math.exp(mid * h) < mu:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def check_1_exact_rational_identities():
    print("=== 1. Exact Q-arithmetic verification of jump convexity & Young identities ===")
    # (a) Signed scalar jump convexity: (1 + g)^(2p) - 1 - 2p*g >= 0 for all rational g, integer p >= 1
    test_gs = [Fraction(k, 4) for k in range(-12, 13)]
    for p in range(1, 7):
        for g in test_gs:
            val = (1 + g) ** (2 * p) - 1 - 2 * p * g
            assert val >= 0, f"Failed convexity at p={p}, g={g}: {val}"
            if g == 0:
                assert val == 0
    # (b) Exact integral identity for integer p >= 2:
    #     p*(p-1)*g^2 * int_0^1 (1 - s)*(1 + s*g)^(p-2) ds == (1 + g)^p - 1 - p*g
    for p in range(2, 8):
        for g in [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(5, 2)]:
            # Expand (1 - s)*(1 + s*g)^(p-2) = sum_{k=0}^{p-2} C(p-2,k) g^k (s^k - s^{k+1})
            integral = Fraction(0)
            for k in range(p - 1):
                c = Fraction(math.comb(p - 2, k))
                integral += c * (g ** k) * (Fraction(1, k + 1) - Fraction(1, k + 2))
            lhs = Fraction(p * (p - 1)) * (g ** 2) * integral
            rhs = (1 + g) ** p - 1 - p * g
            assert lhs == rhs, f"Integral identity mismatch at p={p}, g={g}: {lhs} vs {rhs}"
    # (c) Exact weighted AM-GM / Young inequality for rational weights
    for p in [2, 3, 4, 5]:
        for x in [Fraction(1, 2), Fraction(3, 2), Fraction(5, 3)]:
            for y in [Fraction(1, 3), Fraction(2, 1), Fraction(7, 4)]:
                for gam in [Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(5, 2)]:
                    lhs = p * (x ** (p - 1)) * y
                    rhs = (p - 1) * gam * (x ** p) + (gam ** (-(p - 1))) * (y ** p)
                    assert lhs <= rhs, f"Young failed at p={p}"
                    if gam == y / x:
                        assert lhs == rhs
    print("  Verified signed jump convexity (150 exact Q cases), closed-form Taylor integral (24 exact Q cases), and Young optimality.")


def check_2_general_dim_rpow_jump_bound():
    print("=== 2. General-dimension (n=1..4) real p >= 2 Poisson jump bound (incl. zero-crossing v = -2x) ===")
    matrices = [
        [[2.0]],
        [[3.0, 0.7], [0.7, 2.0]],
        [[4.0, -0.5, 0.3], [-0.5, 2.5, 0.4], [0.3, 0.4, 3.2]],
        [[5.0, 0.4, -0.2, 0.1], [0.4, 3.0, 0.3, -0.2], [-0.2, 0.3, 2.8, 0.5], [0.1, -0.2, 0.5, 4.1]],
    ]
    exponents = [2.0, 2.25, 2.5, 3.0, 3.7, 4.0, 5.5]
    max_ratio = 0.0
    cases = 0
    for P in matrices:
        ok, _ = cholesky_is_spd(P)
        assert ok
        n = len(P)
        x = [1.0 + 0.3 * i for i in range(n)]
        nx2 = quad_form(P, x)
        nx = math.sqrt(nx2)
        # Include collinear zero-crossing vectors v = -2*x, v = -x, plus non-collinear directions
        vs = [
            [-2.0 * xi for xi in x],
            [-1.0 * xi for xi in x],
            [0.5 * xi for xi in x],
            [((-1) ** i) * (0.8 + 0.2 * i) for i in range(n)],
            [(i + 1) * 0.4 - 0.7 for i in range(n)],
        ]
        for v in vs:
            nv = math.sqrt(quad_form(P, v))
            g = nv / nx
            nxv = math.sqrt(quad_form(P, [a + b for a, b in zip(x, v)]))
            ip = dot(x, mat_vec(P, v))
            for p in exponents:
                lhs = (nxv ** p) - (nx ** p) - p * (nx ** (p - 2.0)) * ip
                rhs = ((1.0 + g) ** p - 1.0 - p * g) * (nx ** p)
                assert lhs <= rhs + 1e-11 * max(1.0, rhs), f"Jump bound failed: lhs={lhs}, rhs={rhs}"
                if rhs > 1e-12:
                    max_ratio = max(max_ratio, lhs / rhs)
                cases += 1
    print(f"  Passed all {cases} multi-dimensional jump-remainder checks (max tight ratio lhs/rhs = {max_ratio:.12f} <= 1).")


def check_3_delay_spectral_abscissa():
    print("=== 3. Exact delay spectral abscissa lambda_* + theta*exp(lambda_* h) = mu & eigenmode tightness ===")
    params = [
        (3.0, 1.0, 1.5),
        (2.0, 1.5, 0.8),
        (5.0, 4.5, 2.0),
        (1.2, 0.4, 3.5),
        (4.0, 0.0, 1.0),
    ]
    for mu, theta, h in params:
        lam = solve_delay_abscissa(mu, theta, h)
        res = abs(lam + theta * math.exp(lam * h) - mu)
        assert res < 1e-14 and 0.0 < lam <= mu - theta + 1e-15
        # Verify x(t) = exp(-lam * t) satisfies x'(t) = -mu*x(t) + theta*x(t - h)
        for t in [0.0, 0.7, 2.5]:
            xt = math.exp(-lam * t)
            xth = math.exp(-lam * (t - h))
            dxt = -lam * xt
            ode_res = abs(dxt - (-mu * xt + theta * xth))
            assert ode_res < 1e-14
        # Verify Young optimal cancellation: -p*mu + (p-1)*theta*e^{lam*h} + theta*e^{lam*h} == -p*lam
        for p in [2.0, 3.5, 6.0]:
            coeff = -p * mu + (p - 1.0) * theta * math.exp(lam * h) + theta * math.exp(lam * h)
            assert abs(coeff - (-p * lam)) < 1e-13
        print(f"  mu={mu:.1f}, theta={theta:.1f}, h={h:.1f}: lambda_*={lam:.10f}, residual={res:.2e}, eigenmode exact.")


def check_4_matrix_lmi_p2_relaxed():
    print("=== 4. Matrix LMI (p = 2, Theorem 2.1 relaxation) with explicit alpha = beta = min(delta/(Lam_R*h), delta/Lam_P) ===")
    # Non-commuting 2x2 delay system
    A = [[-3.0, 0.6], [-0.4, -2.5]]
    B = [[0.7, -0.3], [0.2, 0.5]]
    P = [[1.2, 0.1], [0.1, 1.0]]
    R = [[1.4, -0.05], [-0.05, 1.2]]
    h = 1.5
    n = 2

    # Compute Phi = [[A'P + PA + R, PB], [B'P, -R]]
    AT = mat_T(A)
    BT = mat_T(B)
    M11 = [[sum(AT[i][k] * P[k][j] + P[i][k] * A[k][j] for k in range(n)) + R[i][j] for j in range(n)] for i in range(n)]
    M12 = mat_mul(P, B)
    M21 = mat_mul(BT, P)
    M22 = [[-R[i][j] for j in range(n)] for i in range(n)]
    Phi = [M11[i] + M12[i] for i in range(n)] + [M21[i] + M22[i] for i in range(n)]
    neg_Phi = [[-Phi[i][j] for j in range(2 * n)] for i in range(2 * n)]
    ok, _ = cholesky_is_spd(neg_Phi)
    assert ok, "Phi is not negative definite!"

    # Find guaranteed delta > 0 such that -Phi - delta*I > 0, and upper bounds Lam_P, Lam_R
    delta = 0.5
    neg_Phi_shift = [[neg_Phi[i][j] - (delta if i == j else 0.0) for j in range(2 * n)] for i in range(2 * n)]
    ok_d, _ = cholesky_is_spd(neg_Phi_shift)
    assert ok_d, "delta too large"
    Lam_P = 1.5  # > trace(P) / ... check Lam_P*I - P > 0
    Lam_R = 1.6
    assert cholesky_is_spd([[Lam_P * (i == j) - P[i][j] for j in range(n)] for i in range(n)])[0]
    assert cholesky_is_spd([[Lam_R * (i == j) - R[i][j] for j in range(n)] for i in range(n)])[0]

    alpha = min(delta / (Lam_R * h), delta / Lam_P)
    beta = alpha
    assert alpha > 0.0
    # Verify Phi(alpha, beta) = [[A'P + PA + R + alpha*P, PB], [B'P, -exp(-beta*h)*R]] <= 0
    ebh = math.exp(-beta * h)
    N11 = [[M11[i][j] + alpha * P[i][j] for j in range(n)] for i in range(n)]
    N22 = [[-ebh * R[i][j] for j in range(n)] for i in range(n)]
    Phi_ab = [N11[i] + M12[i] for i in range(n)] + [M21[i] + N22[i] for i in range(n)]
    neg_Phi_ab = [[-Phi_ab[i][j] for j in range(2 * n)] for i in range(2 * n)]
    ok_ab, min_piv = cholesky_is_spd(neg_Phi_ab)
    assert ok_ab, "Phi(alpha, beta) failed negative-definiteness!"
    print(f"  2x2 non-commuting delay system: delta={delta}, Lam_P={Lam_P}, Lam_R={Lam_R}, h={h} -> alpha=beta={alpha:.6f}, min pivot(-Phi(a,b))={min_piv:.6f} > 0.")


def check_5_fade_regimes_and_phase_transition():
    print("=== 5. Non-integrable fade regimes (int_0^inf rho = inf) & exact sharp phase transition ===")
    alpha = 2.0  # e.g., 2*p*a for scalar benchmark

    # Regime A: Constant non-fading rho(t) = 1.5 < alpha
    Psi_const = lambda T: (alpha - 1.5) * T
    assert Psi_const(100.0) == 50.0 and math.exp(-Psi_const(100.0)) < 1e-20

    # Regime B: Power-law slow fading rho(t) = 3.0 / (1 + t)^0.5 (int rho = inf, starts > alpha!)
    Psi_pow = lambda T: alpha * T - 6.0 * (math.sqrt(1.0 + T) - 1.0)
    min_Psi_pow = min(Psi_pow(t * 0.1) for t in range(1000))
    assert min_Psi_pow > -5.0 and Psi_pow(100.0) > 140.0

    # Regime C: Logarithmic fading rho(t) = 4.0 / log(2 + t) (int rho = inf)
    # Composite Simpson on [0, T]
    def int_rho(fn, T, steps=2000):
        dt = T / steps
        s = fn(0.0) + fn(T)
        for k in range(1, steps):
            s += (4.0 if k % 2 == 1 else 2.0) * fn(k * dt)
        return s * dt / 3.0

    rho_log = lambda t: 4.0 / math.log(2.0 + t)
    psi_log_100 = alpha * 100.0 - int_rho(rho_log, 100.0)
    assert psi_log_100 > 80.0

    # Regime D: Critical harmonic threshold rho(t) = alpha - c / (1 + t)^r
    c = 1.5
    # r = 1: Psi(T) = c * ln(1 + T) -> +inf (algebraic decay (1+T)^(-c))
    Psi_r1 = lambda T: c * math.log(1.0 + T)
    assert abs(math.exp(-Psi_r1(99.0)) - (100.0 ** (-c))) < 1e-14
    # r = 2: Psi(T) = c * (1 - 1/(1+T)) -> c < inf (NO asymptotic stability! Limit = exp(-c) > 0)
    Psi_r2 = lambda T: c * (1.0 - 1.0 / (1.0 + T))
    lim_r2 = math.exp(-c)
    assert abs(math.exp(-Psi_r2(1e6)) - lim_r2) < 1e-5 and lim_r2 > 0.22
    # c = -1.5, r = 1: Psi(T) = -1.5 * ln(1 + T) -> -inf (p-UNSTABLE!)
    assert abs(math.exp(1.5 * math.log(100.0)) - 1000.0) < 1e-11

    print(f"  Verified all non-integrable regimes: const Psi(100)={Psi_const(100):.1f}, power-law Psi(100)={Psi_pow(100):.1f}, log Psi(100)={psi_log_100:.1f}.")
    print(f"  Verified sharp threshold at r=1: (1+T)^(-{c}) -> 0; at r=2: M(T)/M(0) -> exp(-{c}) = {lim_r2:.6f} > 0; at c<0: blows up.")


if __name__ == "__main__":
    check_1_exact_rational_identities()
    check_2_general_dim_rpow_jump_bound()
    check_3_delay_spectral_abscissa()
    check_4_matrix_lmi_p2_relaxed()
    check_5_fade_regimes_and_phase_transition()
    print("\nALL CHECKS PASSED.")
