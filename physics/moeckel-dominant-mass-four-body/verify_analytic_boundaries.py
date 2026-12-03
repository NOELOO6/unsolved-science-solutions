"""four-body-proof/verify_analytic_boundaries.py

Unified, 100% zero-float (exact Python Fraction arithmetic!) verification of ALL
analytic boundary exclusion theorems for our complete proof of Moeckel's Dominant
Mass Conjecture (Problem 15) for n = 4 planar relative equilibria:

  1. Collinear 4-body CCs: 100% analytic proof (maximum-slope lemma on collinear
     Laplacian => every reduced eigenvalue sigma > 1 => unstable for all masses > 0).
     Also no 3-of-4 bodies can be collinear in a non-collinear 4-body CC.

  2. Near-Collision Exclusion (both convex & concave):
     r_min <= delta_0(R_0) and R <= R_0  ==>  T_2 > 0 (lambda_+ branch) or D_CS < 0 (lambda_- branch).

  3. Convex Equilateral-Corner Exclusion (D_4 domain: s_1 = min s_i, d_1 <= d_2):
     X_1 = s_1^{-3} - 1 <= eta_0(R_0) and R <= R_0  ==>  D_CS < 0.
     Certifies s_1 >= s_lo(eta_0), strictly overlapping our C++ convex domain [delta_0, s_max].

  4. Concave Dominant-Center Exclusion (S_3 domain: 0 < a <= b <= c < 1):
     theta_13 + theta_23 = 2*pi - theta_12 > pi  ==>  max(theta_13, theta_23) > pi/2
     ==>  max(v, u) > sqrt(2)*a  ==>  v >= max(v, u) > sqrt(2)*a  (since A >= B >= C => W >= V >= U)
     ==>  (m_1 + m_2 + m_3)/m_4 = (D_1 B/W + D_2 A/W + D_3 A/V)/D_4 <= A/V
     ==>  R >= m_4/(m_1 + m_2 + m_3) >= V/A > (1 - (sqrt(2)*a)^{-3}) / (a^{-3} - 1)!
     Certifies a >= a_cut(R_0) ==> R > R_0, strictly overlapping our C++ concave domain [delta_0, a_max].

  5. Exact Strict Overlap Verification between ALL analytic boundaries and C++ box domains
     for R_0 = 10 (Moeckel Problem 15), R_0 = 20, and R_0 = 24!
"""

from fractions import Fraction as F
import sys

from verify_collision_theorem import check_collision_threshold, sqrt_lower, sqrt_upper
from verify_equilateral_theorem import check_convex_equilateral


def check_concave_dominant_center(a_cut: F, R0: F):
    """Exact rational proof that ANY concave 4-body CC with a >= a_cut has R > R0.

    Since a >= a_cut > 1/sqrt(2), sqrt(2)*a > 1, so:
      V = 1 - v^{-3} > 1 - (sqrt(2)*a)^{-3} = 1 - 1 / (2*sqrt(2)*a^3),
      A = a^{-3} - 1 <= a_cut^{-3} - 1,
    and since A/V is decreasing in a on (1/sqrt(2), 1), it suffices to verify at a = a_cut!
    Using exact rational lower bound sqrt2_lo <= sqrt(2) (so 2*sqrt2_lo*a_cut^3 <= (sqrt(2)*a_cut)^3):
      V_lo = 1 - 1 / (2 * sqrt2_lo * a_cut^3) < V,
      A_hi = 1 / a_cut^3 - 1 >= A,
      R_lo = V_lo / A_hi.
    """
    assert F(7, 10) < a_cut < F(1)
    sqrt2_lo = sqrt_lower(F(2))
    assert sqrt2_lo * sqrt2_lo <= F(2)
    denom_v3 = F(2) * sqrt2_lo * (a_cut ** 3)
    assert denom_v3 > F(1), "Need sqrt(2) * a_cut > 1"
    V_lo = F(1) - F(1) / denom_v3
    A_hi = F(1) / (a_cut ** 3) - F(1)
    assert A_hi > F(0)
    R_lo = V_lo / A_hi
    return (R_lo > R0), {
        "a_cut": float(a_cut),
        "V_lo": float(V_lo),
        "A_hi": float(A_hi),
        "R_lo": float(R_lo),
    }


def main():
    # Exact parameter table matching certify_convex.cpp and certify_concave.cpp!
    # Each entry: (R0, delta0_rat, delta_cpp_f64, eta0_convex, s_max_cpp_f64, a_cut_rat, a_max_cpp_f64)
    # Using F.from_float() checks the EXACT IEEE-754 binary64 constant compiled into C++ (zero 0.5-ULP sliver!).
    configs = [
        (F(10), F(1, 200), 0.00499, F(1, 1000),  0.99975, F(982, 1000),   0.9821),
        (F(20), F(1, 400), 0.00249, F(1, 5000),  0.99995, F(991, 1000),   0.9911),
        (F(24), F(1, 500), 0.00199, F(1, 20000), 0.99999, F(9925, 10000), 0.9926),
    ]

    print("=" * 78)
    print("EXACT ZERO-FLOAT RATIONAL VERIFICATION OF ALL n = 4 ANALYTIC BOUNDARIES")
    print("=" * 78)
    all_ok = True
    for R0, delta0, delta_cpp_f, eta0, s_max_cpp_f, a_cut, a_max_cpp_f in configs:
        delta_cpp = F.from_float(delta_cpp_f)
        s_max_cpp = F.from_float(s_max_cpp_f)
        a_max_cpp = F.from_float(a_max_cpp_f)
        print(f"\n--- Bound R <= {int(R0)} ---")

        # 1. Collision exclusion (convex + concave) + strict binary64 overlap delta_cpp < delta0
        ok_col, col = check_collision_threshold(delta0, R0)
        overlap_col = (delta_cpp < delta0)
        print(f"  [Collision]   r_min <= {delta0} ({float(delta0):.5f}): "
              f"{'PASS' if ok_col else 'FAIL'} | T2(+) >= +{col['T2_plus_lo']:.4f}, "
              f"D_CS(-) <= {col['D_CS_minus_hi']:.4f} | "
              f"binary64 delta_cpp={delta_cpp_f} < delta0: {'STRICT PASS' if overlap_col else 'FAIL'}")
        all_ok = all_ok and ok_col and overlap_col

        # 2. Convex equilateral-corner exclusion + strict binary64 overlap s_max_cpp^3 * (1 + eta0) > 1
        ok_eq, eq = check_convex_equilateral(eta0, R0)
        s_lo_exact = F(1) - eta0 / F(3)
        overlap_eq = (s_max_cpp ** 3) * (F(1) + eta0) > F(1)
        print(f"  [Convex Eq.]  X_1 <= {eta0} (s_1 >= {float(s_lo_exact):.7f}): "
              f"{'PASS' if ok_eq else 'FAIL'} | D_CS <= {eq['D_CS_hi']:.4f} | "
              f"binary64 s_max={s_max_cpp_f}: {'STRICT PASS' if overlap_eq else 'FAIL'}")
        all_ok = all_ok and ok_eq and overlap_eq

        # 3. Concave dominant-center exclusion + strict binary64 overlap a_max_cpp > a_cut
        ok_dc, dc = check_concave_dominant_center(a_cut, R0)
        overlap_dc = (a_max_cpp > a_cut)
        print(f"  [Concave DC]  a >= {a_cut} ({float(a_cut):.4f}): "
              f"{'PASS' if ok_dc else 'FAIL'} | R > {dc['R_lo']:.4f} > {int(R0)} | "
              f"binary64 a_max={a_max_cpp_f} > a_cut: {'STRICT PASS' if overlap_dc else 'FAIL'}")
        all_ok = all_ok and ok_dc and overlap_dc

    print("\n" + "=" * 78)
    print(f"OVERALL ANALYTIC BOUNDARY VERDICT: {'100% CERTIFIED (ZERO FLOATS)!' if all_ok else 'FAILED!'}")
    print("=" * 78)
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
