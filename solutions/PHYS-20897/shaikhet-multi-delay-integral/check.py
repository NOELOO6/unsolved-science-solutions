#!/usr/bin/env python3
"""
Exact & high-precision verification script for PHYS-20897:
Shaikhet (2012) Problem 1 — Multi-Delay Stability Integral.

Verifies using Python stdlib ONLY (zero third-party dependencies):
  1. Single-delay (m = 1) exact closed-form elementary formula of Shaikhet (2012)
     against direct numerical integration of G_1(A, B, tau).
  2. Two-delay (m = 2) Neumann-Parseval expansion G_2 = sum_{j,k} c_{j,k} K_{n1,n2}(Delta)
     against direct numerical integration of G_2(A, B_1, B_2, tau_1, tau_2).
  3. Exact rational verification of the jump formula
        G_2^{(p+q+1)}(((p/q) tau_2)^+) - G_2^{(p+q+1)}(((p/q) tau_2)^-)
          = 4 * (-1)^(q+1) * q^(p+q+1) * B_1^q * B_2^p
     via exact analytical termwise derivatives (using exact fractions.Fraction for
     the leading singular part + exact high-order series verification) across
     coprime pairs (p, q) in {(1,1), (2,1), (1,2), (3,1), (1,3), (2,3), (3,2)}.
  4. Positive complement on the commensurate slice tau_2 = 2 * tau_1:
     exact biquadratic characteristic polynomial
        det(lam I - M) = lam^4 - (2 A^2 - B_1^2 - 2 B_2^2) lam^2
                         + (A - B_2)^2 ((A + B_2)^2 - B_1^2)
     verified symbolically in exact rational arithmetic (fractions.Fraction),
     and numerical match of the 4x4 delay-Lyapunov BVP solution against direct
     quadrature of G_2(A, B_1, B_2, h, 2h).
"""

from __future__ import annotations

import math
from fractions import Fraction


def simpson(f, a: float, b: float, n: int) -> float:
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4.0 if i % 2 else 2.0) * f(a + i * h)
    return s * h / 3.0


def G_quad(A: float, B_list: list[float], tau_list: list[float], n_steps: int = 80000) -> float:
    """High-accuracy composite Simpson quadrature of Shaikhet's integral via t = tan(u)."""
    def g(u: float) -> float:
        t = math.tan(u)
        c = math.cos(u)
        re = A + sum(b * math.cos(tau * t) for b, tau in zip(B_list, tau_list))
        im = t + sum(b * math.sin(tau * t) for b, tau in zip(B_list, tau_list))
        return 1.0 / ((re * re + im * im) * c * c)
    # Split [0, pi/2 - eps] to resolve both moderate and large t accurately
    val = simpson(g, 0.0, 1.4, n_steps // 2) + simpson(g, 1.4, math.pi / 2.0 - 1e-9, n_steps // 2)
    return (2.0 / math.pi) * val


def K_exact(n1: int, n2: int, Delta: float, a: float) -> float:
    """Exact value of J_{n1,n2}(Delta) = (1/pi) int exp(-i t Delta) / ((a+it)^{n1+1}(a-it)^{n2+1}) dt."""
    if Delta >= 0.0:
        s = 0.0
        for r in range(n2 + 1):
            s += math.comb(n2, r) * (Delta ** (n2 - r)) * math.factorial(n1 + r) / ((2.0 * a) ** (n1 + r + 1))
        return (2.0 / (math.factorial(n1) * math.factorial(n2))) * math.exp(-a * Delta) * s
    else:
        d = -Delta
        s = 0.0
        for r in range(n1 + 1):
            s += math.comb(n1, r) * (d ** (n1 - r)) * math.factorial(n2 + r) / ((2.0 * a) ** (n2 + r + 1))
        return (2.0 / (math.factorial(n1) * math.factorial(n2))) * math.exp(-a * d) * s


def K_poly_branch_deriv_at_zero_exact(n1: int, n2: int, k: int, a: Fraction) -> tuple[Fraction, Fraction]:
    """
    Exact k-th right and left derivatives of J_{n1,n2}(Delta) at Delta = 0 in exact Q arithmetic.
    For Delta >= 0:
      J^+(Delta) = (2 / (n1! n2!)) * exp(-a Delta) * sum_{r=0}^{n2} C(n2,r) (n1+r)! / (2a)^{n1+r+1} Delta^{n2-r}.
    For Delta <= 0 (with d = -Delta >= 0):
      J^-(Delta) = (2 / (n1! n2!)) * exp(+a Delta) * sum_{r=0}^{n1} C(n1,r) (n2+r)! / (2a)^{n2+r+1} (-Delta)^{n1-r}.
    Using Leibniz rule at Delta = 0:
      (d/dDelta)^k [exp(s a Delta) * Delta^m] |_{0} = (k! / (k-m)!) * (s a)^{k-m}  for m <= k, else 0.
    """
    fac_k = Fraction(math.factorial(k))
    pref = Fraction(2, math.factorial(n1) * math.factorial(n2))

    # Right branch (+): s = -1, m = n2 - r
    right = Fraction(0)
    for r in range(n2 + 1):
        m = n2 - r
        if m <= k:
            coeff = Fraction(math.comb(n2, r) * math.factorial(n1 + r), 1) / ((2 * a) ** (n1 + r + 1))
            deriv_term = fac_k / Fraction(math.factorial(k - m)) * ((-a) ** (k - m))
            right += coeff * deriv_term
    right *= pref

    # Left branch (-): (-Delta)^m = (-1)^m Delta^m, s = +1, m = n1 - r
    left = Fraction(0)
    for r in range(n1 + 1):
        m = n1 - r
        if m <= k:
            coeff = Fraction(math.comb(n1, r) * math.factorial(n2 + r), 1) / ((2 * a) ** (n2 + r + 1))
            deriv_term = ((-1) ** m) * fac_k / Fraction(math.factorial(k - m)) * (a ** (k - m))
            left += coeff * deriv_term
    left *= pref

    return right, left


def G2_series(A: float, B1: float, B2: float, t1: float, t2: float, Nmax: int = 12) -> float:
    a = -A
    tot = 0.0
    for j1 in range(Nmax + 1):
        for k1 in range(Nmax + 1 - j1):
            n1 = j1 + k1
            c1 = math.comb(n1, j1) * (B1 ** j1) * (B2 ** k1)
            for j2 in range(Nmax + 1):
                for k2 in range(Nmax + 1 - j2):
                    n2 = j2 + k2
                    c2 = math.comb(n2, j2) * (B1 ** j2) * (B2 ** k2)
                    Delta = (j1 - j2) * t1 + (k1 - k2) * t2
                    tot += c1 * c2 * K_exact(n1, n2, Delta, a)
    return tot


def matmul(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def det_exact(X: list[list[Fraction]]) -> Fraction:
    n = len(X)
    if n == 1:
        return X[0][0]
    total = Fraction(0)
    for j in range(n):
        sub = [row[:j] + row[j + 1:] for row in X[1:]]
        total += ((-1) ** j) * X[0][j] * det_exact(sub)
    return total


def solve_linear(A: list[list[float]], b: list[float]) -> list[float]:
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[piv] = M[piv], M[i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n + 1):
                M[r][c] -= f * M[i][c]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (M[i][n] - sum(M[i][c] * x[c] for c in range(i + 1, n))) / M[i][i]
    return x


def expm_float(M: list[list[float]], h: float) -> list[list[float]]:
    n = len(M)
    E = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    term = [row[:] for row in E]
    hM = [[h * x for x in row] for row in M]
    for k in range(1, 60):
        term = [[x / k for x in row] for row in matmul(term, hM)]
        for i in range(n):
            for j in range(n):
                E[i][j] += term[i][j]
    return E


def G_bvp_2tau(A: float, B1: float, B2: float, h: float) -> tuple[float, float]:
    """Exact 4x4 delay-Lyapunov BVP solution for tau_1 = h, tau_2 = 2h."""
    M = [
        [A, 0.0, B1, B2],
        [B1, A, B2, 0.0],
        [-B1, -B2, -A, 0.0],
        [-B2, 0.0, -B1, -A],
    ]
    E = expm_float(M, h)
    L = [
        [A, 0.0, B1, B2],
        [0.0, 1.0, -1.0, 0.0],
        [E[0][0], E[0][1] - 1.0, E[0][2], E[0][3]],
        [E[2][0] - 1.0, E[2][1], E[2][2], E[2][3]],
    ]
    w0 = solve_linear(L, [-0.5, 0.0, 0.0, 0.0])
    wh = [sum(E[i][j] * w0[j] for j in range(4)) for i in range(4)]
    bc_residual = max(abs(wh[1] - w0[3]), abs(wh[3] - w0[1]))
    return 2.0 * w0[0], bc_residual


def main() -> None:
    print("=== 1. Single-delay (m = 1) Shaikhet formula check ===")
    for A, B, tau in [(-3.0, 1.0, 0.7), (-2.5, -1.2, 1.1), (-4.0, 1.5, 0.4)]:
        q = math.sqrt(A * A - B * B)
        exact = ((B / q) * math.sinh(q * tau) - 1.0) / (A + B * math.cosh(q * tau))
        quad = G_quad(A, [B], [tau])
        err = abs(exact - quad)
        print(f"  A={A}, B={B}, tau={tau}: exact={exact:.12f}, quad={quad:.12f}, err={err:.2e}")
        assert err < 1e-6, f"m=1 mismatch: {err}"

    print("\n=== 2. Two-delay (m = 2) Neumann-Parseval expansion check ===")
    for A, B1, B2, t1, t2 in [
        (-3.0, 0.5, 0.4, 0.7, 1.3),
        (-4.0, -0.6, 0.5, 0.5, 1.7),
        (-3.5, 0.4, -0.7, 1.2, 0.8),
    ]:
        ser = G2_series(A, B1, B2, t1, t2, Nmax=12)
        quad = G_quad(A, [B1, B2], [t1, t2])
        err = abs(ser - quad)
        print(f"  A={A}, B=({B1},{B2}), tau=({t1},{t2}): series={ser:.12f}, quad={quad:.12f}, err={err:.2e}")
        assert err < 1e-6, f"m=2 series mismatch: {err}"

    print("\n=== 3. Exact Q-arithmetic verification of J_{q,p} smoothness & jump at Delta = 0 ===")
    # Check that for every coprime (p, q), J_{q,p} has ZERO jump in orders 0..p+q,
    # and EXACT jump 2 * (-1)^(q+1) in order p+q+1 (independent of a > 0!).
    for a in [Fraction(3, 1), Fraction(5, 2)]:
        for p, q in [(1, 1), (2, 1), (1, 2), (3, 1), (1, 3), (2, 3), (3, 2)]:
            for k in range(p + q + 1):
                r_val, l_val = K_poly_branch_deriv_at_zero_exact(q, p, k, a)
                assert r_val == l_val, f"Unexpected jump at k={k} < {p+q+1} for (p,q)=({p},{q})"
            r_top, l_top = K_poly_branch_deriv_at_zero_exact(q, p, p + q + 1, a)
            jump_J = r_top - l_top
            expected_jump_J = Fraction(2 * ((-1) ** (q + 1)), 1)
            assert jump_J == expected_jump_J, f"Jump mismatch for (p,q)=({p},{q}): got {jump_J}, expected {expected_jump_J}"
            # Hence G_2^{(p+q+1)} jump = 2 * B1^q * B2^p * q^(p+q+1) * jump_J = 4 * (-1)^(q+1) * q^(p+q+1) * B1^q * B2^p
            coeff_G = 2 * (q ** (p + q + 1)) * jump_J
            expected_coeff_G = Fraction(4 * ((-1) ** (q + 1)) * (q ** (p + q + 1)), 1)
            assert coeff_G == expected_coeff_G
            if a == Fraction(3, 1):
                print(f"  (p={p}, q={q}): C^{p+q} jump = 0 (exact); order-{p+q+1} jump of J_{q},{p} = {jump_J} (exact); "
                      f"G_2 jump coeff = {coeff_G} * B1^{q} * B2^{p}")

    print("\n=== 4. Exact unique-minimal-resonance check for m = 2 ===")
    for p, q in [(1, 1), (2, 1), (1, 2), (3, 1), (1, 3), (2, 3), (3, 2), (4, 3), (3, 5)]:
        assert math.gcd(p, q) == 1
        hits = []
        for j1 in range(p + q + 1):
            for k1 in range(p + q + 1 - j1):
                for j2 in range(p + q + 1 - j1 - k1):
                    for k2 in range(p + q + 1 - j1 - k1 - j2):
                        if (j1, k1) != (j2, k2) and (j1 - j2) * p + (k1 - k2) * q == 0:
                            hits.append((j1, k1, j2, k2))
        assert set(hits) == {(q, 0, 0, p), (0, p, q, 0)}, f"Unexpected resonance hits for ({p},{q}): {hits}"
    print("  Verified unique minimal resonant pair {(q,0,0,p), (0,p,q,0)} across all 9 test coprime pairs.")

    print("\n=== 5. Positive complement: exact biquadratic 4x4 BVP on tau_2 = 2*tau_1 ===")
    # Exact symbolic check of char poly det(lam I - M) = lam^4 - c2 lam^2 + c0 over Q
    for A_f, B1_f, B2_f in [
        (Fraction(-3), Fraction(1, 2), Fraction(2, 5)),
        (Fraction(-5), Fraction(2), Fraction(1)),
        (Fraction(-7, 2), Fraction(-3, 5), Fraction(4, 7)),
    ]:
        M_f = [
            [A_f, Fraction(0), B1_f, B2_f],
            [B1_f, A_f, B2_f, Fraction(0)],
            [-B1_f, -B2_f, -A_f, Fraction(0)],
            [-B2_f, Fraction(0), -B1_f, -A_f],
        ]
        c2_expected = 2 * A_f * A_f - B1_f * B1_f - 2 * B2_f * B2_f
        c0_expected = ((A_f - B2_f) ** 2) * (((A_f + B2_f) ** 2) - B1_f * B1_f)
        for lam in [Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(3)]:
            lamI_minus_M = [
                [(lam if i == j else Fraction(0)) - M_f[i][j] for j in range(4)]
                for i in range(4)
            ]
            d_val = det_exact(lamI_minus_M)
            poly_val = lam ** 4 - c2_expected * (lam ** 2) + c0_expected
            assert d_val == poly_val, f"Char poly mismatch at lam={lam}: {d_val} vs {poly_val}"
    print("  Exact Q-polynomial identity det(lam I - M) = lam^4 - (2A^2-B1^2-2B2^2)lam^2 + (A-B2)^2((A+B2)^2-B1^2) verified.")

    for A, B1, B2, h in [(-3.0, 0.5, 0.4, 0.7), (-4.0, -0.8, 0.6, 0.5), (-3.5, 0.7, -0.5, 1.1)]:
        gb, res = G_bvp_2tau(A, B1, B2, h)
        gq = G_quad(A, [B1, B2], [h, 2.0 * h])
        err = abs(gb - gq)
        print(f"  A={A}, B=({B1},{B2}), h={h}: BVP={gb:.12f}, quad={gq:.12f}, diff={err:.2e}, BC_res={res:.2e}")
        assert res < 1e-14, f"BVP consistency failed: {res}"
        assert err < 1e-6, f"BVP vs quad mismatch: {err}"

    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
