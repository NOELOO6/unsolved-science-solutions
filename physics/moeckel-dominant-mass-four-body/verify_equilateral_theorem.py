"""four-body-proof/verify_equilateral_theorem.py

100% rigorous, zero-float (exact Python Fraction arithmetic!) verification of the
Convex Equilateral-Corner Exclusion Theorem for planar 4-body central configurations:

In the D_4 fundamental domain (s_1 = min(s_1, s_2, s_3, s_4), d_1 <= d_2):
Whenever X_1 = s_1^{-3} - 1 <= eta_0 and R <= R_0:
  - All four sides satisfy s_1, s_2, s_3, s_4 in [(1 + eta_0)^{-1/3}, 1]
  - Shorter diagonal satisfies d_1 in [1, (1 - eta_0)^{-1/3}] (since Y_1^2 <= Y_1 Y_2 = X_1 X_3 <= eta_0^2)
  - Longer diagonal satisfies d_2 = sqrt(3) + O(eta_0)
  - Masses m_2, m_4 = O(eta_0), while m_1, m_3 carry 1 - O(eta_0) mass with m_1 m_3 >= R_0/(1+R_0)^2 - O(eta_0)
  - Hence D_CS = 4 tr(H^2) - tr(H)^2 - 14 tr(H) - 5 < 0 strictly!
"""

from fractions import Fraction as F
import math


def sqrt_upper(x: F) -> F:
    assert x >= 0
    if x == 0:
        return F(0)
    S = 10**16
    q = (x.numerator * S * S + x.denominator - 1) // x.denominator
    r = math.isqrt(q)
    if r * r < q:
        r += 1
    res = F(r, S)
    assert res * res >= x
    return res


def sqrt_lower(x: F) -> F:
    assert x >= 0
    if x == 0:
        return F(0)
    S = 10**16
    q = (x.numerator * S * S) // x.denominator
    r = math.isqrt(q)
    res = F(r, S)
    assert res * res <= x
    return res


def check_convex_equilateral(eta0: F, R0: F):
    """Exact rational verification that X_1 <= eta0 and R <= R0 implies D_CS < 0."""
    assert F(0) < eta0 < F(1, 5)

    # 1. Exact bounds on all 4 sides s_i in [s_lo, 1] and d_1 in [1, d1_hi]:
    # s_lo^3 >= 1 / (1 + eta0) -> check simple rational s_lo = 1 - eta0/3 (actually (1-e)^3 <= 1/(1+eta0))
    # Use s_lo = 1 - eta0 / 3? Wait: (1 - eta0/3)^3 = 1 - eta0 + eta0^2/3 - eta0^3/27,
    # whereas 1/(1+eta0) = 1 - eta0 + eta0^2 - ... > (1 - eta0/3)^3! Check directly!
    s_lo = F(1) - eta0 / F(3)
    assert s_lo > F(0) and (s_lo ** 3) * (F(1) + eta0) <= F(1), "s_lo must satisfy s_lo <= (1+eta0)^(-1/3)"

    # Since Y_1 <= Y_2 and Y_1 * Y_2 = X_1 * X_3 <= eta0^2, we have Y_1 <= eta0!
    # So d_1 <= (1 - eta0)^(-1/3). Check d1_hi = 1 + eta0 / 2:
    d1_hi = F(1) + eta0 / F(2)
    assert (d1_hi ** 3) * (F(1) - eta0) >= F(1), "d1_hi must satisfy d1_hi >= (1-eta0)^(-1/3)"

    # 2. Exact coordinate bounds for q1=(0,0), q3=(d1,0), q2=(x2, y2), q4=(x4, -y4):
    # x2 = (d1^2 + s1^2 - s2^2) / (2 d1)
    # Since s1, s2 in [s_lo, 1] and d1 in [1, d1_hi]:
    x2_lo = (F(1) + s_lo ** 2 - F(1)) / (F(2) * d1_hi)
    x2_hi = (d1_hi ** 2 + F(1) - s_lo ** 2) / F(2)
    # y2^2 = s1^2 - x2^2
    y2_sq_lo = s_lo ** 2 - max(abs(x2_lo), abs(x2_hi)) ** 2
    y2_sq_hi = F(1) - min(x2_lo, x2_hi) ** 2
    assert y2_sq_lo > F(0)
    y2_lo = sqrt_lower(y2_sq_lo)
    y2_hi = sqrt_upper(y2_sq_hi)
    # Identical bounds hold for (x4, y4)!
    # Distance d2 = sqrt((x2 - x4)^2 + (y2 + y4)^2) >= y2 + y4 >= 2 * y2_lo!
    d2_lo = F(2) * y2_lo
    d2_hi = sqrt_upper((x2_hi - x2_lo) ** 2 + (F(2) * y2_hi) ** 2)
    assert d2_lo > F(1)
    Y2_lo = F(1) - F(1) / (d2_lo ** 3)
    assert Y2_lo > F(1, 2)

    # 3. Exact area bounds D1, D2, D3, D4:
    # D4 = (1/2) d1 y2, D2 = (1/2) d1 y4 -> both in [y2_lo/2, d1_hi*y2_hi/2]
    # D1 = area(2,3,4) = (1/2) * (d1 - x_cross) * (y2 + y4),
    # D3 = area(1,2,4) = (1/2) * x_cross * (y2 + y4),
    # where x_cross = (x2*y4 + x4*y2) / (y2 + y4) in [x2_lo, x2_hi]!
    D_min = min(y2_lo / F(2), x2_lo * y2_lo, (F(1) - x2_hi) * y2_lo)
    D_max = max(d1_hi * y2_hi / F(2), x2_hi * y2_hi, (d1_hi - x2_lo) * y2_hi)
    assert D_min > F(0)

    # 4. Exact upper bound on m2 + m4 (from scaled masses m_tilde):
    # Recall m_tilde = (D1*w2*Y2, |D2|*w2*w4*X1, D3*Y2, |D4|*w2*X1) where w2 = X2/X1 <= 1, w4 = X4/X1 <= 1!
    # Therefore:
    #   m_tilde_2 + m_tilde_4 <= 2 * D_max * eta0
    #   m_tilde_1 + m_tilde_3 >= D3 * Y2 >= D_min * Y2_lo
    # Hence mu24 := m2 + m4 <= (2 * D_max * eta0) / (D_min * Y2_lo + 2 * D_max * eta0) < (2 * D_max * eta0) / (D_min * Y2_lo)!
    mu24_max = (F(2) * D_max * eta0) / (D_min * Y2_lo)
    if mu24_max >= F(1, 10):
        return False, {}

    # Lower bound on beta = m1_tilde * m3_tilde (where m1_tilde = m1/(m1+m3), m3_tilde = m3/(m1+m3)):
    p_max = R0 / ((F(1) + R0) * (F(1) - mu24_max))
    if p_max >= F(1):
        return False, {}
    beta_min = p_max * (F(1) - p_max)
    if beta_min <= F(1, 27):
        return False, {}

    # 5. Exact comparison of H with the exact limit matrix H_0:
    # Place exact reference points:
    #   q1_0 = (0, 0), q3_0 = (1, 0), q2_0 = (1/2, sqrt(3)/2), q4_0 = (1/2, -sqrt(3)/2)!
    # Reference masses: (m1_tilde, 0, m3_tilde, 0)!
    # Wait: in the limit (m1_tilde, 0, m3_tilde, 0), the exact 8x8 mass-symmetrized Hessian H_0 is BLOCK-DIAGONAL:
    #   - (1, 3) 4x4 block: H_2body(m1_t, m3_t), tr = 1, ||.||_F^2 = 5
    #   - (2) 2x2 block: T_eq(2) = m1_t P(q2_0-q1_0) + m3_t P(q2_0-q3_0), tr = 1, ||.||_F^2 = 5 - (27/2)*beta
    #   - (4) 2x2 block: T_eq(4) = m1_t P(q4_0-q1_0) + m3_t P(q4_0-q3_0), tr = 1, ||.||_F^2 = 5 - (27/2)*beta
    # Exact limit traces:
    #   tr(H_0) = 3,  tr(H_0^2) = 15 - 27*beta,
    #   D_CS(H_0) = 4*(15 - 27*beta) - 9 - 42 - 5 = 4*(1 - 27*beta)!
    D_ideal_hi = F(4) * (F(1) - F(27) * beta_min)
    assert D_ideal_hi < F(0)

    # 6. Direct exact perturbation bounds on |tr(H) - 3| and |tr(H^2) - tr(H_0^2)|!
    # a) tr(H) = sum_{i<j} (m_i + m_j) / r_{ij}^3:
    #    Note sum_{i<j} (m_i + m_j) = 3*(m1+m2+m3+m4) = 3!
    #    - Edges (1,3), (1,2), (2,3), (1,4), (3,4) ALL have |r_{ij}^{-3} - 1| <= eta0!
    #      (Because s_i^{-3} - 1 <= eta0 and 1 - d_1^{-3} <= eta0!)
    #    - Edge (2,4) has weight (m2 + m4) <= mu24_max and |d_2^{-3} - 1| <= 1!
    #    Therefore: |tr(H) - 3| <= 3 * eta0 + mu24_max!
    d_trH = F(3) * eta0 + mu24_max

    # b) Bound ||H - H_0||_F directly block-by-block!
    #    First bound position shift of all 4 vertices from q_k_0:
    #    - |q1 - q1_0| = 0
    #    - |q3 - q3_0| = d1 - 1 <= eta0 / 2
    #    - |q2 - q2_0| <= |x2 - 1/2| + |y2 - sqrt(3)/2|
    s3_half_lo = sqrt_lower(F(3, 4))
    s3_half_hi = sqrt_upper(F(3, 4))
    dx2 = max(abs(x2_lo - F(1, 2)), abs(x2_hi - F(1, 2)))
    dy2 = max(abs(y2_lo - s3_half_hi), abs(y2_hi - s3_half_lo))
    dq2 = dx2 + dy2
    dq3 = d1_hi - F(1)
    # Pair separation shift |(q_i - q_j) - (q_i_0 - q_j_0)| <= dq_i + dq_j <= dq2 + dq3 for all edges except (2,4)!
    d_edge = dq2 + dq3
    # Minimum norm on segment between (q_i - q_j) and (q_i_0 - q_j_0) >= 1 - d_edge (since |q_i_0 - q_j_0| = 1):
    rho_edge = F(1) - d_edge
    assert rho_edge > F(1, 2)
    # Therefore for all 5 edges (1,3), (1,2), (2,3), (1,4), (3,4):
    # ||P_{ij} - P_{ij,0}||_2 <= 6 * d_edge / rho_edge^4 =: dP_edge!
    dP_edge = (F(6) * d_edge) / (rho_edge ** 4)
    # Spectral norm upper bound on P_{ij} for all 6 edges: <= 2 / s_lo^3 =: P_max!
    P_max = F(2) / (s_lo ** 3)

    # Now compute Frobenius square upper bound tr(H^2) = sum_{i} ||H_{ii}||_F^2 + 2 sum_{i<j} ||H_{ij}||_F^2!
    # Notice: H_{0} has ONLY diagonal blocks (1,1), (3,3), (2,2), (4,4) and off-diagonal (1,3)!
    # ALL other off-diagonal blocks (1,2), (1,4), (3,2), (3,4), (2,4) are ZERO in H_0, so they ONLY enter at O(mu24_max)!
    # Let's bound each block's difference ||H_{ab} - H_{0,ab}||_2:
    # - H_{11} - H_{0,11} = (m3 P_{13} - m3_t P_{13,0}) + m2 P_{12} + m4 P_{14}:
    #   ||.||_2 <= dP_edge + 2 * mu24_max + mu24_max * P_max
    # - Same for H_{33} - H_{0,33}!
    # - H_{13} - H_{0,13} = -sqrt(m1 m3) P_{13} + sqrt(m1_t m3_t) P_{13,0}:
    #   Since sqrt(m1 m3) = (1 - mu24)*sqrt(m1_t m3_t), diff <= (1/2)*dP_edge + mu24_max!
    # - H_{22} - H_{0,22} = (m1 P_{12} - m1_t P_{12,0}) + (m3 P_{23} - m3_t P_{23,0}) + m4 P_{24}:
    #   ||.||_2 <= dP_edge + 2 * mu24_max + mu24_max * P_max!
    # - Same for H_{44} - H_{0,44}!
    dB = dP_edge + mu24_max * (F(2) + P_max)
    dB13 = dP_edge / F(2) + mu24_max

    # For the 4x4 block (1,3): ||H_{0,(1,3)}||_F = sqrt(5), and
    # ||Delta_{(1,3)}||_F <= sqrt(2) * sqrt(2*dB^2 + 2*dB13^2) <= 2*(dB + dB13)
    dF_13 = F(2) * (dB + dB13)
    # For 2x2 blocks (2,2) and (4,4): ||H_{0,22}||_F <= sqrt(5), ||Delta||_F <= sqrt(2) * dB
    sqrt2_hi = sqrt_upper(F(2))
    sqrt5_hi = sqrt_upper(F(5))
    dF_22 = sqrt2_hi * dB

    # Off-diagonal blocks not in H_0:
    # - 2 * sum_{i in {1,3}, j in {2,4}} ||H_{ij}||_F^2:
    #   Each ||H_{ij}||_F^2 = m_i m_j ||P_{ij}||_F^2 <= m_i m_j * (5 / s_lo^6)!
    #   Sum over i in {1,3}, j in {2,4}: (m1+m3)*(m2+m4) * (5/s_lo^6) <= mu24_max * (5/s_lo^6)!
    #   Multiply by 2 (symmetry H_{ij}, H_{ji}) -> 10 * mu24_max / s_lo^6!
    # - 2 * ||H_{24}||_F^2 = 2 * m2 * m4 * ||P_{24}||_F^2 <= 2 * (mu24_max^2 / 4) * (5 / d2_lo^6)
    off_F2 = F(10) * mu24_max / (s_lo ** 6) + (F(5, 2) * (mu24_max ** 2)) / (d2_lo ** 6)

    d_trH2 = (
        F(2) * sqrt5_hi * dF_13 + dF_13 ** 2
        + F(2) * (F(2) * sqrt5_hi * dF_22 + dF_22 ** 2)
        + off_F2
    )

    # Final upper bound on D_CS = 4 tr(H^2) - tr(H)^2 - 14 tr(H) - 5:
    # -(tr(H)^2 + 14 tr(H)) + (3^2 + 14*3) <= (2*3 + 14)*d_trH = 20 * d_trH (since -(d)^2 <= 0!)
    D_CS_hi = D_ideal_hi + F(4) * d_trH2 + F(20) * d_trH

    return (D_CS_hi < F(0)), {
        "eta0": float(eta0),
        "s_lo": float(s_lo),
        "mu24_max": float(mu24_max),
        "dP_edge": float(dP_edge),
        "D_ideal_hi": float(D_ideal_hi),
        "D_CS_hi": float(D_CS_hi),
    }


if __name__ == "__main__":
    print("=== Exact Rational Verification of Convex Equilateral-Corner Exclusion ===")
    for R0_int in [10, 20, 24]:
        R0 = F(R0_int)
        best = None
        for denom in [50, 100, 200, 300, 500, 1000, 2000, 5000, 10000]:
            eta0 = F(1, denom)
            ok, info = check_convex_equilateral(eta0, R0)
            if ok:
                best = (eta0, info)
                break
        if best:
            eta0, info = best
            print(f"  R0 = {R0_int:2d}: CERTIFIED for all X_1 <= {eta0} (s_1 >= {info['s_lo']:.6f})! "
                  f"D_CS <= {info['D_CS_hi']:.4f} (ideal {info['D_ideal_hi']:.4f}, mu24 <= {info['mu24_max']:.4f})")
        else:
            print(f"  R0 = {R0_int:2d}: need smaller eta0")
