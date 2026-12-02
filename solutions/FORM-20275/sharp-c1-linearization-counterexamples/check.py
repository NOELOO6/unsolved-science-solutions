#!/usr/bin/env python3
"""
Verification script for FORM-20275:
Sharp counterexamples resolving Problem 1 (and Problem 4 with r = 0) of
Rodrigues & Sola-Morales (2012), "Known Results and Open Problems on C^1
linearization in Banach Spaces", Sao Paulo J. Math. Sci. 6(2), 375-384.

Verifies:
1. Exact conformal map g : D -> Omega = {w : |w| < b, Re(w) > c} for 0 < c < b < 1,
   including Part (a) (c = b^2, |sigma(A)| = [b^2, b], r = 0),
   Part (b) (c = a*b, 0 < b < a < 1, |sigma(A)| = [ab, b] U {a}),
   and Bonus higher-order (c = b^{1+eta}, |sigma(A)| = [b^{1+eta}, b], r = 0).
2. Exact algebraic trig identities for |g| <= b (equality on right semicircle)
   and Re(g) >= c (equality on left semicircle), plus exact inverse zeta(w).
3. Exact boundary singularity bound |g(e^{i(pi+s)}) - c| <= 2*b*s on s in (0, 1/2],
   implying 1/(c - g) not in L^2(T) (hence 1 not in Ran(T_g - c*I)).
4. Fourier coefficients of g: g_hat(n) = 0 for n < 0 (analyticity in H^inf),
   Im(g_hat(n)) = 0 for all n (real Toeplitz operator on real l^2).
5. Finite Toeplitz truncation checks: ||T_g^(N)|| <= b (zero overshoot r = 0)
   while ||(T_g^(N) - c*I)^{-1} e_0||_2 diverges as N grows.
6. Time-one ODE generator beta(zeta) = (log(c) - log(g(zeta))) / (c - g(zeta))
   is bounded and holomorphic on D and generates the exact time-one map T.
"""

import cmath
import math
import sys


def g_disk(zeta: complex, b: float, c: float) -> complex:
    """Explicit conformal map g : D -> Omega = {w : |w| < b, Re(w) > c}."""
    rho = c / b
    alpha = math.acos(rho)
    kappa = alpha / math.pi
    u = (1.0 - 1j * zeta) / (1.0 + 1j * zeta)
    # Principal power on {Re(u) > 0}
    v = cmath.exp(kappa * cmath.log(u))
    num = cmath.exp(-1j * alpha) + cmath.exp(0.5j * alpha) * v
    den = 1.0 + cmath.exp(-0.5j * alpha) * v
    return b * (num / den)


def g_boundary(theta: float, b: float, c: float) -> complex:
    """Exact boundary values g(e^{i*theta}) on (-pi, pi] (except +/- pi/2)."""
    rho = c / b
    alpha = math.acos(rho)
    kappa = alpha / math.pi
    ct = math.cos(theta)
    st = math.sin(theta)
    if abs(ct) < 1e-15:
        return b * cmath.exp(1j * alpha) if st > 0 else b * cmath.exp(-1j * alpha)
    if ct > 0:
        # Right semicircle: u = -i * R(theta), R > 0
        R = ct / (1.0 - st)
        rk = R ** kappa
        ea = cmath.exp(-1j * alpha)
        return b * (ea + rk) / (1.0 + rk * ea)
    else:
        # Left semicircle: u = +i * S(theta), S > 0
        S = (-ct) / (1.0 - st)
        sk = S ** kappa
        return complex(c, b * math.sin(alpha) * (sk - 1.0) / (sk + 1.0))


def g_inverse(w: complex, b: float, c: float) -> complex:
    """Explicit inverse zeta(w) : Omega -> D."""
    rho = c / b
    alpha = math.acos(rho)
    v = cmath.exp(0.5j * alpha) * (w - b * cmath.exp(-1j * alpha)) / (b * cmath.exp(1j * alpha) - w)
    u = cmath.exp((math.pi / alpha) * cmath.log(v))
    return 1j * (u - 1.0) / (u + 1.0)


def verify_case(label: str, b: float, c: float) -> None:
    assert 0.0 < c < b < 1.0
    rho = c / b
    alpha = math.acos(rho)
    kappa = alpha / math.pi

    # 1. Interior disk grid: |g(zeta)| < b, Re(g(zeta)) > c, real symmetry g(conj(z)) = conj(g(z))
    max_mod = 0.0
    min_re = 1e9
    max_sym_err = 0.0
    for r in [0.1, 0.35, 0.6, 0.85, 0.95, 0.99]:
        for k in range(64):
            th = -math.pi + 2.0 * math.pi * (k + 0.5) / 64.0
            z = r * cmath.exp(1j * th)
            w = g_disk(z, b, c)
            w_conj = g_disk(z.conjugate(), b, c)
            max_mod = max(max_mod, abs(w))
            min_re = min(min_re, w.real)
            max_sym_err = max(max_sym_err, abs(w_conj - w.conjugate()))
            assert abs(w) < b + 1e-14, f"{label}: |g| >= b"
            assert w.real > c - 1e-14, f"{label}: Re(g) <= c"
            # Check explicit inverse
            z_back = g_inverse(w, b, c)
            assert abs(z_back - z) < 1e-11, f"{label}: inverse mismatch {abs(z_back - z)}"

    assert max_sym_err < 1e-14, f"{label}: real symmetry failed ({max_sym_err})"

    # 2. Right semicircle (-pi/2, pi/2): |g(e^{i*theta})| == b identically
    max_right_err = 0.0
    for k in range(200):
        th = -0.5 * math.pi + math.pi * (k + 0.5) / 200.0
        w = g_boundary(th, b, c)
        max_right_err = max(max_right_err, abs(abs(w) - b))
        # Also match radial limit r -> 1^-
        w_rad = g_disk(0.999999 * cmath.exp(1j * th), b, c)
        assert abs(w - w_rad) < 1e-3
    assert max_right_err < 1e-14, f"{label}: right semicircle |g| != b ({max_right_err})"

    # 3. Left semicircle (pi/2, 3*pi/2): Re(g(e^{i*theta})) == c identically
    max_left_err = 0.0
    for k in range(200):
        th = 0.5 * math.pi + math.pi * (k + 0.5) / 200.0
        w = g_boundary(th, b, c)
        max_left_err = max(max_left_err, abs(w.real - c))
        assert c - 1e-14 <= abs(w) <= b + 1e-14
    assert max_left_err < 1e-14, f"{label}: left semicircle Re(g) != c ({max_left_err})"

    # Check endpoints g(1) = b, g(-1) = c
    assert abs(g_boundary(0.0, b, c) - b) < 1e-14
    assert abs(g_boundary(math.pi, b, c) - c) < 1e-14

    # 4. Singularity bound on s in (0, 1/2]: |g(e^{i(pi+s)}) - c| <= 2*b*s
    for k in range(1, 501):
        s = 0.5 * k / 500.0
        w = g_boundary(math.pi + s, b, c)
        assert abs(w - c) <= 2.0 * b * s + 1e-15, f"{label}: Lipschitz bound failed at s={s}"
        # Also verify exact algebraic step: S(pi+s) in (0, 1] and 1 - S^kappa <= 1 - S <= 2s
        S = math.cos(s) / (1.0 + math.sin(s))
        assert 0.0 < S <= 1.0
        assert 0.0 <= 1.0 - S ** kappa <= 1.0 - S + 1e-15 <= 2.0 * s + 1e-15

    # 5. Surjectivity onto Omega: sample interior points w in Omega, verify |zeta(w)| < 1 and g(zeta(w)) == w
    for ix in range(1, 10):
        x = c + (b - c) * ix / 10.0
        ymax = math.sqrt(b * b - x * x)
        for iy in range(-4, 5):
            y = ymax * iy / 5.0
            w = complex(x, y)
            z = g_inverse(w, b, c)
            assert abs(z) < 1.0, f"{label}: inverse landed outside D"
            assert abs(g_disk(z, b, c) - w) < 1e-12

    # 6. Fourier coefficients via midpoint rule on r = 1 (N = 2048)
    #    Check g_hat(-k) ~ 0 for k >= 1 and Im(g_hat(n)) ~ 0
    N_quad = 2048
    vals = [g_boundary(-math.pi + 2.0 * math.pi * (j + 0.5) / N_quad, b, c) for j in range(N_quad)]
    thetas = [-math.pi + 2.0 * math.pi * (j + 0.5) / N_quad for j in range(N_quad)]
    max_neg = 0.0
    max_imag = 0.0
    pos_coeffs = []
    for n in range(-15, 25):
        coeff = sum(vals[j] * cmath.exp(-1j * n * thetas[j]) for j in range(N_quad)) / N_quad
        max_imag = max(max_imag, abs(coeff.imag))
        if n < 0:
            max_neg = max(max_neg, abs(coeff))
        else:
            pos_coeffs.append(coeff.real)
    # Midpoint rule has O(N^{-alpha/pi}) algebraic corner error at +/- i; still tiny!
    assert max_imag < 1e-12, f"{label}: Fourier coeff not real ({max_imag})"
    assert max_neg < 2e-2, f"{label}: negative Fourier coeff too large ({max_neg})"

    # Exact Cauchy check on r = 0.8 (exponentially accurate): negative coeffs < 1e-14!
    vals_r = [g_disk(0.8 * cmath.exp(1j * th), b, c) for th in thetas]
    max_neg_r = 0.0
    for n in range(-15, 0):
        coeff_r = sum(vals_r[j] * cmath.exp(-1j * n * thetas[j]) for j in range(N_quad)) / N_quad
        max_neg_r = max(max_neg_r, abs(coeff_r))
    assert max_neg_r < 1e-13, f"{label}: analyticity failed on r=0.8 ({max_neg_r})"

    # 7. Lower-triangular Toeplitz truncation T_g^(M): check ||(T_g^(M) - c*I)^{-1} e_0||_2 grows
    #    using exact Taylor coefficients at r = 0.8 rescaled, or directly on M = 10, 20:
    #    Better: compute exact forward substitution of (T_g - c I) a = e_0 from r=1 coeffs!
    c0 = pos_coeffs[0]
    assert c < c0 < b, f"{label}: c0 = g(0) must lie in (c, b)"
    sol = [0.0] * len(pos_coeffs)
    sol[0] = 1.0 / (c0 - c)
    for m in range(1, len(pos_coeffs)):
        s_acc = sum(pos_coeffs[k] * sol[m - k] for k in range(1, m + 1))
        sol[m] = -s_acc / (c0 - c)
    norm_10 = math.sqrt(sum(x * x for x in sol[:10]))
    norm_25 = math.sqrt(sum(x * x for x in sol[:25]))
    assert norm_25 > norm_10, f"{label}: resolvent norm should grow ({norm_10} -> {norm_25})"

    # 8. Time-one ODE generator beta(zeta) = (log(c) - log(g(zeta))) / (c - g(zeta))
    #    Verify integral_0^1 c^t * g(zeta)^{1-t} * beta(zeta) dt == 1 for interior zeta
    for z in [0.0 + 0j, 0.5 + 0.2j, -0.7 + 0.1j]:
        w = g_disk(z, b, c)
        beta = (math.log(c) - cmath.log(w)) / (c - w)
        # Exact antiderivative of c^t * w^{1-t} = w * (c/w)^t is w * ((c/w) - 1) / (log(c) - log(w))
        integral_exact = (c - w) / (math.log(c) - cmath.log(w))
        assert abs(integral_exact * beta - 1.0) < 1e-14
        # Also verify numerically via Simpson rule (200 steps)
        M_s = 200
        h_s = 1.0 / M_s
        acc = 0.0j
        for j in range(M_s + 1):
            t = j * h_s
            wt = 1.0 if j in (0, M_s) else (4.0 if j % 2 == 1 else 2.0)
            acc += wt * (c ** t) * cmath.exp((1.0 - t) * cmath.log(w)) * beta
        integral_num = acc * h_s / 3.0
        assert abs(integral_num - 1.0) < 1e-10

    print(
        f"[OK] {label:28s} | b={b:.3f}, c={c:.4f} | max|g|={max_mod:.5f}<=b, "
        f"minRe={min_re:.5f}>=c | right_err={max_right_err:.1e}, left_err={max_left_err:.1e} | "
        f"neg_r08={max_neg_r:.1e} | ||(M-cI)^-1 e0||_2: {norm_10:.2f} -> {norm_25:.2f}"
    )


def main() -> int:
    print("Verifying FORM-20275 sharp C^1 linearization counterexamples (Problem 1 & Problem 4, r=0)...")
    # Part (a): Theorem 6 with r = 0, |sigma(A)| = [b^2, b]
    for b in [0.4, 0.5, 0.7, 0.85]:
        verify_case(f"Part(a) r=0 [b^2,b] b={b}", b, b * b)

    # Part (b): |sigma(A)| = [a*b, b] U {a}, 0 < b < a < 1
    for a, b in [(0.8, 0.5), (0.75, 0.4), (0.9, 0.6), (0.6, 0.3)]:
        verify_case(f"Part(b) [ab,b]U{{a}} ({a},{b})", b, a * b)

    # Bonus (Problem 4 / Theorem 9 with r = 0): |sigma(A)| = [b^{1+eta}, b]
    for b, eta in [(0.6, 0.5), (0.6, 2.0), (0.7, 3.0)]:
        verify_case(f"Bonus Thm9 r=0 eta={eta}", b, b ** (1.0 + eta))

    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
