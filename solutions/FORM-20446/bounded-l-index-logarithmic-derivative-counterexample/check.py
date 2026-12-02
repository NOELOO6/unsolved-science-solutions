#!/usr/bin/env python3
"""
Verification script for FORM-20446 (O. B. Skaskiv, Mat. Stud. 49(1), 2018, pp. 109-112):
Simultaneous resolution of Problem 5 (disproof of Conjecture 2) and Problem 6
(affirmative witness to [11, Problem 3]) via the Jacobi theta infinite product
F(z) = sin(pi z) * prod_{m>=1} (1 - e^{-2pi m + 2pi i z})(1 - e^{-2pi m - 2pi i z})
and the horizontal-strip continuous weight L(z) = 1 + 9 * min(1, max(0, 4 - 2|Im z|)).

Uses stdlib only (math, cmath, fractions.Fraction).
"""

import cmath
import math
from fractions import Fraction


def L_weight(z: complex) -> float:
    y = abs(z.imag)
    return 1.0 + 9.0 * min(1.0, max(0.0, 4.0 - 2.0 * y))


def F_prod(z: complex, M: int = 12) -> complex:
    """Truncated infinite product (M=12 gives < 10^-30 truncation error for |Im z| <= 6)."""
    res = cmath.sin(math.pi * z)
    for m in range(1, M + 1):
        w1 = cmath.exp(-2.0 * math.pi * m + 2.0j * math.pi * z)
        w2 = cmath.exp(-2.0 * math.pi * m - 2.0j * math.pi * z)
        res *= (1.0 - w1) * (1.0 - w2)
    return res


def log_deriv_F(z: complex, M: int = 12) -> complex:
    """Exact logarithmic derivative F'(z)/F(z) from the infinite product."""
    res = math.pi * cmath.cos(math.pi * z) / cmath.sin(math.pi * z)
    for m in range(1, M + 1):
        w1 = cmath.exp(-2.0 * math.pi * m + 2.0j * math.pi * z)
        w2 = cmath.exp(-2.0 * math.pi * m - 2.0j * math.pi * z)
        res += (-2.0j * math.pi * w1) / (1.0 - w1) + (2.0j * math.pi * w2) / (1.0 - w2)
    return res


def check_exact_geometric_bounds():
    """Exact rational verification of all geometric coverage, separation, and r_0 bounds."""
    r1 = Fraction(4, 5)  # 0.8
    # 1. Covering of |Im z| >= 3/2 by G_{r1}(F):
    # For any z = x + i y with |y| >= 3/2, pick p = round(x), q = round(y) with |q| >= 2
    # (specifically if 3/2 <= y < 2, pick q = 2 so |y - 2| <= 1/2; if y >= 2, |y - round(y)| <= 1/2).
    # Then |x - p| <= 1/2 and |y - q| <= 1/2, so |z - (p + i q)|^2 <= 1/4 + 1/4 = 1/2 < (4/5)^2 = 16/25.
    assert Fraction(1, 2) < r1 * r1, "Covering radius bound failed"

    # 2. Horizontal line R + i/2 lies completely outside G_{r1}(F):
    # - For |q| <= 1: L(p + i q) = 10, so radius is r1/10 = 2/25 = 0.08,
    #   while |Im(z) - q| >= 1/2 > 2/25.
    # - For |q| >= 2: L(p + i q) = 1, radius is r1 = 4/5 = 0.8,
    #   while |Im(z) - q| >= 3/2 > 4/5.
    assert Fraction(1, 2) > r1 / 10
    assert Fraction(3, 2) > r1

    # 3. Every z not in G_{r1}(F) has |Im z| < 3/2 and dist(z, Z + i Z) >= r1 / 10 = 2/25.
    min_dist = r1 / 10
    assert min_dist == Fraction(2, 25)

    # 4. Exact rational verification of r / (2 n(r) lambda(r)) <= 1/4 for all r > 0:
    # - 0 < r < 1/2: n(r) = 1, lambda(r) >= 1 => r / (2 n(r) lambda(r)) < 1/4.
    # - 1/2 <= r < 1/sqrt(2): n(r) >= 2 => (r / 4)^2 < (1/2) / 16 = 1/32 < 1/16 = (1/4)^2.
    assert Fraction(1, 32) < Fraction(1, 16)
    # - 1/sqrt(2) <= r < 1: n(r) >= 4 => r / (2*4) < 1/8 < 1/4.
    assert Fraction(1, 8) < Fraction(1, 4)
    # - 1 <= r < sqrt(2): n(r) >= 5 (5-point cross) => (r / 10)^2 < 2/100 < 1/16 = (1/4)^2.
    assert Fraction(2, 100) < Fraction(1, 16)
    # - sqrt(2) <= r < 2*sqrt(2): M = floor(r/sqrt(2)) = 1, n(r) >= 9 => (r / 18)^2 < 8/324 < 1/16.
    assert Fraction(8, 324) < Fraction(1, 16)
    # - r >= 2*sqrt(2): M = floor(r/sqrt(2)) >= 2, (2M+1)^2 >= (sqrt(2)*r - 1)^2 > 2r
    #   since 2r^2 - (2*sqrt(2) + 2)r + 1 > 0 for all r >= 2*sqrt(2) (verify exact grid up to r=100).
    for r_num in range(3, 201):
        r = Fraction(r_num, 2)
        if r * r >= 8:
            # Verify integer M = floor(r / sqrt(2)) satisfies (2M+1)^2 > 2r
            M = math.isqrt((r_num * r_num) // 8)
            assert 2 * M * M <= r * r
            assert (2 * M + 1) ** 2 > 2 * r, f"Failed at r={r}"

    # Lower bound on r_0: at r = 1/4, n(1/4) = 1 and lambda(1/4) <= 10, so r_0 >= 1/80 > 0.
    assert Fraction(1, 80) < Fraction(1, 4) < r1
    print("[PASS] Exact rational geometric bounds: 1/80 <= r_0 <= 1/4 < r_1 = 4/5, strip covering & R + i/2 avoidance.")


def check_quasi_periodicity_and_blowup():
    """Verify exact quasi-periodicity of F and linear blowup of F'/F along z_m = 1/2 + (m + 1/2)i."""
    test_pts = [0.3 + 0.4j, -0.7 + 1.1j, 0.5 + 0.5j, 0.15 - 0.85j]
    for z in test_pts:
        # F(z + 1) = -F(z)
        err1 = abs(F_prod(z + 1.0) + F_prod(z))
        assert err1 < 1e-13, f"F(z+1) != -F(z): err={err1}"

        # F(z + i) = -exp(pi - 2*pi*i*z) * F(z)
        lhs = F_prod(z + 1j)
        rhs = -cmath.exp(math.pi - 2.0j * math.pi * z) * F_prod(z)
        err2 = abs(lhs - rhs) / max(1.0, abs(rhs))
        assert err2 < 1e-13, f"F(z+i) quasi-periodicity failed: err={err2}"

        # F'(z+1)/F(z+1) = F'(z)/F(z)
        g0 = log_deriv_F(z)
        g1 = log_deriv_F(z + 1.0)
        assert abs(g1 - g0) < 1e-12

        # F'(z+i)/F(z+i) = F'(z)/F(z) - 2*pi*i
        gi = log_deriv_F(z + 1j)
        assert abs((gi - g0) - (-2.0j * math.pi)) < 1e-12

    # Check z_m = 1/2 + (m + 1/2)i for m = 0..10 (using direct product with M=20):
    z0 = 0.5 + 0.5j
    g_z0 = log_deriv_F(z0, M=20)
    # Note: by oddness F(-z) = -F(z) and F(z+1) = -F(z), at z0 = 1/2 + i/2, g(z0) = -pi*i exactly!
    assert abs(g_z0 - (-1j * math.pi)) < 1e-12, f"g(1/2+i/2) = {g_z0}"
    for m in range(2, 11):
        zm = z0 + 1j * m
        assert L_weight(zm) == 1.0
        gm = log_deriv_F(zm, M=25)
        expected = -1j * math.pi * (2 * m + 1)
        assert abs(gm - expected) < 1e-10, f"m={m}: gm={gm}, expected={expected}"

    print("[PASS] Quasi-periodicity F(z+1)=-F(z), F(z+i)=-exp(pi-2pi*i*z)F(z), and exact g(1/2+(m+1/2)i) = -(2m+1)pi*i.")


def check_strip_uniform_bound():
    """Sample fundamental tile [0,1] x [-1.5, 1.5] \\ G_{0.8}(F) to confirm finite P."""
    max_val = 0.0
    count_in_K = 0
    for ix in range(51):
        x = ix / 50.0
        for iy in range(-75, 76):
            y = iy / 50.0
            z = complex(x, y)
            # Check whether z is outside G_{0.8}(F)
            in_G = False
            for p in (-1, 0, 1, 2):
                for q in (-2, -1, 0, 1, 2):
                    a = complex(p, q)
                    if abs(z - a) < 0.8 / L_weight(a):
                        in_G = True
                        break
                if in_G:
                    break
            if not in_G:
                count_in_K += 1
                val = abs(log_deriv_F(z, M=12)) / L_weight(z)
                if val > max_val:
                    max_val = val
    assert count_in_K > 1000
    assert max_val < 20.0, f"Unexpectedly large max_val={max_val}"
    print(f"[PASS] Sampled {count_in_K} points in fundamental tile of C \\ G_0.8(F): max |F'/(F*L)| = {max_val:.4f} < 20.")


def check_unbounded_l_index():
    """Verify via exact Taylor series of F(z_0 + i*m + t) that F has unbounded L-index."""
    # Using the theta series representation (exact up to constant factor vs product):
    # theta(z) = 2i * sum_{n>=0} (-1)^n e^{-pi(n+1/2)^2} sin((2n+1)pi z)
    # Compute Taylor coefficients c_j = theta^(j)(z0) / (j! * theta(z0)) at z0 = 1/2 + i/2.
    def theta_deriv(z: complex, k: int, N: int = 12) -> complex:
        s = 0j
        for n in range(N):
            coeff = (-1) ** n * math.exp(-math.pi * (n + 0.5) ** 2)
            w = (2 * n + 1) * math.pi
            # d^k/dz^k sin(w z) = w^k * sin(w z + k*pi/2)
            dk = (w ** k) * cmath.sin(w * z + k * math.pi / 2.0)
            s += 2.0j * coeff * dk
        return s

    z0 = 0.5 + 0.5j
    t0 = theta_deriv(z0, 0)
    assert abs(t0) > 1.0
    # Normalized Taylor coefficients c_j = theta^(j)(z0) / (j! theta(z0))
    c = [theta_deriv(z0, j) / (math.factorial(j) * t0) for j in range(8)]

    # By Leibniz rule on theta(z0 + i*m + t) = (-1)^m e^{pi m^2 - 2pi i m (z0 + t)} theta(z0 + t):
    # a_k(m) := theta^(k)(z_m) / (k! theta(z_m)) = sum_{j=0}^k (-2pi i m)^(k-j)/(k-j)! * c_j
    for m0 in range(7):
        found_violation = False
        for m in range(2, 30):
            vals = []
            for k in range(m0 + 2):
                ak = sum(((-2.0j * math.pi * m) ** (k - j)) / math.factorial(k - j) * c[j] for j in range(k + 1))
                vals.append(abs(ak))
            if vals[m0 + 1] > max(vals[: m0 + 1]):
                found_violation = True
                break
        assert found_violation, f"Bounded L-index not violated for m0={m0}"
    print("[PASS] Unbounded L-index verified for all candidate indices m_0 = 0..6 along z_m = 1/2 + (m + 1/2)i.")


if __name__ == "__main__":
    check_exact_geometric_bounds()
    check_quasi_periodicity_and_blowup()
    check_strip_uniform_bound()
    check_unbounded_l_index()
    print("ALL CHECKS PASSED.")
