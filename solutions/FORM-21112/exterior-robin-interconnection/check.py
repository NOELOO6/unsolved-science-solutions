#!/usr/bin/env python3
"""Exact rational and high-precision numerical verifier for FORM-21112:
Butzer & Stens (2019, arXiv:1901.04450) — Exterior Robin Problem Approximation
Equivalences and Non-Semigroup Interconnection Theorems.
"""
from fractions import Fraction
import math


def verify_semigroup_defect():
    """Exact verification of the semigroup defect identity for robinMult."""
    cases = [
        (Fraction(1), Fraction(-1)),
        (Fraction(2), Fraction(-3)),
        (Fraction(-5), Fraction(2)),
        (Fraction(3), Fraction(2)),   # same-sign non-resonant (c = 3/2)
        (Fraction(7), Fraction(2)),   # same-sign non-resonant (c = 7/2)
        (Fraction(1), Fraction(0)),   # Dirichlet (defect = 0)
        (Fraction(0), Fraction(1)),   # Neumann (defect = 0)
    ]
    for a, b in cases:
        for k in range(10):
            denom = a - b * (k + 1)
            assert denom != 0, f"Resonant (a={a}, b={b}, k={k})"
            for t in [0.01, 0.25, 1.3]:
                for s in [0.02, 0.5, 0.9]:
                    def m(u):
                        return (float(a) * math.exp(-(k + 1) * u)
                                - float(b) * (k + 1) * math.exp(-(k + 2) * u)) / float(denom)
                    lhs = m(t) * m(s) - m(t + s)
                    rhs = (float(a * b * (k + 1)) / float(denom * denom)
                           * math.exp(-(k + 1) * (t + s))
                           * (1.0 - math.exp(-t)) * (1.0 - math.exp(-s)))
                    assert abs(lhs - rhs) < 1e-13, f"Defect mismatch: {lhs} vs {rhs}"
                    if a == 0 or b == 0:
                        assert abs(lhs) < 1e-15
                    else:
                        assert abs(lhs) > 0.0
    print("[OK] Theorem 1 (Semigroup defect identity & Dirichlet/Neumann iff): verified.")


def verify_robin_spectral_bounds():
    """Verify exact eigenvalue signs, universal opposite-sign bounds, and same-sign unique negative mode."""
    # Opposite-sign regime: k+1 <= mu_k <= k+2 and (1/4) min(1, mu_k t) <= 1 - m_k(t) <= 2 min(1, mu_k t)
    for a, b in [(1.0, -1.0), (5.0, -0.3), (-0.1, 4.0), (1.0, 0.0), (0.0, 1.0)]:
        for k in range(50):
            denom = a - b * (k + 1)
            mu = (k + 1) * (a - b * (k + 2)) / denom
            assert k + 1 - 1e-12 <= mu <= k + 2 + 1e-12, f"mu out of range: {mu}"
            for t in [1e-5, 1e-3, 0.05, 0.3, 1.0, 5.0]:
                mk = (a * math.exp(-(k + 1) * t) - b * (k + 1) * math.exp(-(k + 2) * t)) / denom
                err = 1.0 - mk
                u = mu * t
                target = min(1.0, u)
                assert 0.25 * target - 1e-12 <= err <= 2.0 * target + 1e-12, (
                    f"Bound failed: a={a}, b={b}, k={k}, t={t}, err={err}, target={target}"
                )

    # Same-sign non-resonant regime: unique negative eigenvalue at k0 = floor(a/b) - 1 when a/b > 1
    for a_num, b_den, expected_neg in [(3, 2, 0), (5, 2, 1), (9, 2, 3), (1, 2, None)]:
        a, b = Fraction(a_num), Fraction(b_den)
        neg_modes = []
        for k in range(30):
            mu = Fraction(k + 1) * (a - b * (k + 2)) / (a - b * (k + 1))
            assert mu != 0
            if mu < 0:
                neg_modes.append(k)
        if expected_neg is None:
            assert neg_modes == []
        else:
            assert neg_modes == [expected_neg], f"Expected {[expected_neg]}, got {neg_modes}"
    print("[OK] Theorem 2 (Robin derivative spectrum & opposite-sign / same-sign bounds): verified.")


def verify_scalar_equivalences_and_dyadic_witness():
    """Verify the 3 universal scalar inequalities and dyadic sharpness witness for gamma in (0, 1]."""
    for u in [1e-6, 1e-4, 0.01, 0.2, 0.5, 1.0, 1.5, 3.0, 10.0, 1000.0]:
        m = min(1.0, u)
        v1 = 1.0 - math.exp(-u)
        v2 = u / (1.0 + u)
        v3 = u * (1.0 - math.exp(-1.0 / u))
        for name, val in [("exp", v1), ("res", v2), ("cesaro", v3)]:
            assert 0.5 * m - 1e-12 <= val <= m + 1e-12, f"{name} failed at u={u}: {val} vs {m}"

    # Verify Cesaro integral formula: (1/log r) int_1^r rho^(-1/mu - 1) d rho = (mu/log r)(1 - exp(-log r / mu))
    for mu in [1.0, 1.5, 3.7, 12.0]:
        for r in [1.1, 2.0, 10.0, 100.0]:
            t = math.log(r)
            # Antiderivative of rho^(-1/mu - 1) is -mu * rho^(-1/mu)
            exact_int = (-mu * (r ** (-1.0 / mu)) - (-mu * 1.0)) / t
            formula = (mu / t) * (1.0 - math.exp(-t / mu))
            assert abs(exact_int - formula) < 1e-13

    # Verify dyadic witness h_gamma achieves Theta(s^gamma) for gamma in (0, 1)
    for gamma in [0.2, 0.5, 0.75, 0.9]:
        a, b = 2.0, -3.0
        mus = [(2 ** j + 1) * (a - b * (2 ** j + 2)) / (a - b * (2 ** j + 1)) for j in range(40)]
        coeffs_sq = [2.0 ** (-2.0 * j * gamma) for j in range(40)]
        ratios = []
        for s in [1e-2, 1e-3, 1e-4, 1e-5]:
            norm_sq = sum((min(1.0, mus[j] * s) ** 2) * coeffs_sq[j] for j in range(40))
            ratios.append(math.sqrt(norm_sq) / (s ** gamma))
        assert min(ratios) > 0.25 and max(ratios) < 50.0, f"Dyadic witness out of bounds: {ratios}"
    print("[OK] Theorems 3 & 4 (Scalar equivalences, Cesaro identity, dyadic witness): verified.")


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_add(A, B, c1=Fraction(1), c2=Fraction(1)):
    n = len(A)
    return [[c1 * A[i][j] + c2 * B[i][j] for j in range(n)] for i in range(n)]


def mat_inv(M):
    """Exact rational Gauss-Jordan inverse."""
    n = len(M)
    aug = [list(M[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def verify_interconnection_theorems():
    """Exact rational matrix checks of Eq. (9) for injective, a-Drazin (k=1), and ascent-k Drazin inverses."""
    I3 = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]

    # 1. Injective non-semigroup-type matrix (positive & negative eigenvalues)
    A_inj = [
        [Fraction(3), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(-2), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(5)],
    ]
    A_inv = mat_inv(A_inj)
    for lam in [Fraction(1, 7), Fraction(-2, 11), Fraction(4, 3)]:
        R_A = mat_inv(mat_add(I3, A_inj, Fraction(1) / lam, Fraction(-1)))
        R_inv = mat_inv(mat_add(I3, A_inv, lam, Fraction(-1)))
        lhs = mat_add(R_inv, I3, lam, Fraction(0))
        rhs = mat_add(I3, R_A, Fraction(1), -(Fraction(1) / lam))
        assert lhs == rhs, f"Injective Eq. (9) failed at lam={lam}"

    # 2. Butzer-Westphal-Koliha a-Drazin inverse (ascent k = 1, non-trivial kernel)
    # A = diag(0, 3, -5) conjugated by invertible S
    S = [
        [Fraction(1), Fraction(2), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(3)],
        [Fraction(1), Fraction(0), Fraction(2)],
    ]
    S_inv = mat_inv(S)
    D_A = [[Fraction(0), Fraction(0), Fraction(0)],
           [Fraction(0), Fraction(3), Fraction(0)],
           [Fraction(0), Fraction(0), Fraction(-5)]]
    D_Ad = [[Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1, 3), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(-1, 5)]]
    D_P = [[Fraction(1), Fraction(0), Fraction(0)],
           [Fraction(0), Fraction(0), Fraction(0)],
           [Fraction(0), Fraction(0), Fraction(0)]]
    A_ad = mat_mul(mat_mul(S, D_A), S_inv)
    Ad = mat_mul(mat_mul(S, D_Ad), S_inv)
    P = mat_mul(mat_mul(S, D_P), S_inv)
    assert mat_mul(P, P) == P and mat_mul(A_ad, P) == [[Fraction(0)] * 3 for _ in range(3)]
    for lam in [Fraction(1, 7), Fraction(-3, 13), Fraction(2, 5)]:
        R_A = mat_inv(mat_add(I3, A_ad, Fraction(1) / lam, Fraction(-1)))
        R_Ad = mat_inv(mat_add(I3, Ad, lam, Fraction(-1)))
        lhs = mat_add(R_Ad, I3, lam, Fraction(0))
        rhs = mat_add(mat_add(I3, P, Fraction(1), Fraction(1)), R_A, Fraction(1), -(Fraction(1) / lam))
        assert lhs == rhs, f"a-Drazin Eq. (9) failed at lam={lam}"

    # 3. General ascent k = 2 Drazin inverse (nilpotent Jordan block of size 2 on range P)
    D_A2 = [[Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(-4)]]
    D_AD2 = [[Fraction(0), Fraction(0), Fraction(0)],
             [Fraction(0), Fraction(0), Fraction(0)],
             [Fraction(0), Fraction(0), Fraction(-1, 4)]]
    D_P2 = [[Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0)]]
    A2 = mat_mul(mat_mul(S, D_A2), S_inv)
    AD2 = mat_mul(mat_mul(S, D_AD2), S_inv)
    P2 = mat_mul(mat_mul(S, D_P2), S_inv)
    A2P2 = mat_mul(A2, P2)
    assert mat_mul(A2, A2P2) == [[Fraction(0)] * 3 for _ in range(3)]
    for lam in [Fraction(1, 5), Fraction(-2, 9), Fraction(3, 7)]:
        R_A = mat_inv(mat_add(I3, A2, Fraction(1) / lam, Fraction(-1)))
        R_AD = mat_inv(mat_add(I3, AD2, lam, Fraction(-1)))
        lhs = mat_add(R_AD, I3, lam, Fraction(0))
        rhs = mat_add(
            mat_add(mat_add(I3, P2, Fraction(1), Fraction(1)), R_A, Fraction(1), -(Fraction(1) / lam)),
            A2P2, Fraction(1), lam
        )
        assert lhs == rhs, f"Ascent-2 Drazin Eq. (9) failed at lam={lam}"

    print("[OK] Theorems 5 & 6 (Injective, a-Drazin k=1, and ascent-2 Drazin interconnection Eq. 9): exact rational verified.")


if __name__ == "__main__":
    verify_semigroup_defect()
    verify_robin_spectral_bounds()
    verify_scalar_equivalences_and_dyadic_witness()
    verify_interconnection_theorems()
    print("ALL FORM-21112 CHECKS PASSED.")
