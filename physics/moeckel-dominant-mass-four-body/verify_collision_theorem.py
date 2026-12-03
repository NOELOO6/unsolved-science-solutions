"""four-body-proof/verify_collision_theorem.py

100% rigorous, zero-float (exact Python Fraction arithmetic!) verification of the
Analytic Collision Exclusion Theorem for ALL non-collinear planar 4-body central
configurations (both convex and concave) with min_{i<j} r_{ij} <= delta_0 and R <= R_0.

Proves that whenever r = r_{12} = min r_{ij} <= delta_0 and R <= R_0:
  - On the lambda_+ branch: T_2 = 2 tr(H) - 10 > 0 strictly (even for ALL R > 0!).
  - On the lambda_- branch: D_CS = 4 tr(H^2) - tr(H)^2 - 14 tr(H) - 5 < 0 strictly!
Hence EVERY near-collision planar 4-body relative equilibrium with R <= R_0 is
spectrally (and linearly) unstable!
"""

from fractions import Fraction as F
import math


def sqrt_upper(x: F) -> F:
    """Exact rational upper bound on sqrt(x) for x >= 0."""
    assert x >= 0
    if x == 0:
        return F(0)
    # Use integer isqrt with 10^16 scaling
    S = 10**16
    num = x.numerator * S * S
    den = x.denominator
    # ceil(sqrt(num / den))
    q = (num + den - 1) // den
    r = math.isqrt(q)
    if r * r < q:
        r += 1
    res = F(r, S)
    assert res * res >= x
    return res


def sqrt_lower(x: F) -> F:
    """Exact rational lower bound on sqrt(x) for x >= 0."""
    assert x >= 0
    if x == 0:
        return F(0)
    S = 10**16
    num = x.numerator * S * S
    den = x.denominator
    q = num // den
    r = math.isqrt(q)
    res = F(r, S)
    assert res * res <= x
    return res


def check_collision_threshold(delta0: F, R0: F):
    """Verify exact sufficient conditions proving instability for all r <= delta0, R <= R0.

    Returns (ok, details_dict).
    """
    assert F(0) < delta0 <= F(1, 20)

    # ------------------------------------------------------------------
    # Step 1: Universal distance bounds (proven for both convex & concave)
    # All 5 other pairs satisfy r_ij in [1 - r, 1 + r], and |r_34 - 1| <= eps_34.
    # ------------------------------------------------------------------
    # Exact check of Dziobek bound on |r_34 - 1|:
    # Convex: s3^-3 - 1 <= (1 - (1+r)^-3)^2 / (r^-3 - 1)
    # Concave: 1 - r34^-3 <= ((1-r)^-3 - 1)*(1 - (1+r)^-3) / (r^-3 - 1)
    # Note (1-r)^-3 - 1 > 1 - (1+r)^-3, so concave bound dominates!
    one_m_r = F(1) - delta0
    one_p_r = F(1) + delta0
    X_max = F(1) / (one_m_r ** 3) - F(1)      # upper bound on (1-r)^-3 - 1
    Y_max = F(1) - F(1) / (one_p_r ** 3)      # upper bound on 1 - (1+r)^-3
    S_min = F(1) / (delta0 ** 3) - F(1)       # lower bound on r^-3 - 1
    z34_max = (X_max * Y_max) / S_min         # upper bound on |r_34^-3 - 1|
    assert z34_max < F(1, 10)
    # If |r_34^-3 - 1| <= z, then r_34 in [(1+z)^(-1/3), (1-z)^(-1/3)]
    # Elementary convexity: (1 - z)^(-1/3) <= 1 + z / (3*(1-z)^(4/3)) <= 1 + z / (2*(1-z)^2)
    # Check directly: let eps34 = z34_max / 2; verify (1 + eps34)^3 * (1 - z34_max) >= 1 and (1 - eps34)^3 * (1 + z34_max) <= 1
    eps34 = z34_max
    assert (F(1) + eps34) ** 3 * (F(1) - z34_max) >= F(1)
    assert (F(1) - eps34) ** 3 * (F(1) + z34_max) <= F(1)
    # Hence |r_34 - 1| <= eps34!

    # Segment distance lower bound: for q(s) on [q_1, q_2], |q(s) - q_k|^2 >= (1-r)^2 - r^2/4 = rho^2
    rho2 = one_m_r ** 2 - (delta0 ** 2) / F(4)
    rho = sqrt_lower(rho2)
    assert rho > F(0)

    # ------------------------------------------------------------------
    # Step 2: Mass sum mu = m1 + m2 and alpha = mu / r^3
    # ------------------------------------------------------------------
    # |alpha - 1| <= 2 / rho^3  =>  alpha <= 1 + 2 / rho^3
    alpha_upper = F(1) + F(2) / (rho ** 3)
    mu_max = alpha_upper * (delta0 ** 3)
    assert mu_max < F(1, 100)

    # Lower bound on beta = m3_tilde * m4_tilde from R <= R0:
    # m_max <= R0 / (1 + R0), M_34 = 1 - mu >= 1 - mu_max
    p_max = R0 / ((F(1) + R0) * (F(1) - mu_max))
    assert p_max < F(1)
    beta_min = p_max * (F(1) - p_max)
    assert beta_min > F(1, 27), f"Need beta_min > 1/27, got {float(beta_min)}"

    # ------------------------------------------------------------------
    # Step 3: Exact Lipschitz bound on ||T_* - T_eq||_2
    # Align x-axis with the angle bisector of angle(q3, q*, q4)!
    # l3, l4 in [rho, 1 + delta0], r34 in [1 - eps34, 1 + eps34].
    # cos(theta) = (l3^2 + l4^2 - r34^2) / (2 l3 l4)
    #            = 1/2 * (l3/l4 + l4/l3) - r34^2 / (2 l3 l4)
    # Since l3, l4 in [rho, 1+delta0], l3/l4 + l4/l3 in [2, rho/(1+d) + (1+d)/rho].
    # ------------------------------------------------------------------
    ratio_max = one_p_r / rho
    sum_ratio_max = ratio_max + F(1) / ratio_max
    cos_lo = F(1) - ((F(1) + eps34) ** 2) / (F(2) * rho2)
    cos_hi = sum_ratio_max / F(2) - ((F(1) - eps34) ** 2) / (F(2) * one_p_r ** 2)
    assert cos_lo > F(0) and cos_hi < F(1)
    # Exact bound on |cos(theta) - 1/2|
    dcos = max(abs(cos_lo - F(1, 2)), abs(cos_hi - F(1, 2)))
    # Since sin(t) >= sin(theta_min) on [theta_min, theta_max]:
    # |theta - pi/3| <= dcos / sin_min, where sin_min = sqrt(1 - max(cos_lo, cos_hi)^2)
    sin_min = sqrt_lower(F(1) - max(abs(cos_lo), abs(cos_hi)) ** 2)
    dtheta = dcos / sin_min
    # In angle-bisector coordinates:
    # u_3 = (cos(pi/6), -sin(pi/6)), u_4 = (cos(pi/6), +sin(pi/6))
    # q_3 - q_* = l3*(cos(th/2), -sin(th/2)), q_4 - q_* = l4*(cos(th/2), +sin(th/2))
    # Distance |(q_k - q_*) - u_k| <= |l_k - 1| + |th/2 - pi/6| (since |e^{ia} - e^{ib}| <= |a-b|)
    dl_max = max(F(1) - rho, delta0)
    dx_eq = dl_max + dtheta / F(2)
    # Minimum norm on the straight segment between u_k (norm 1) and q_k - q_* (norm >= rho):
    # Norm along segment >= rho * cos(dtheta / 4) >= rho * (1 - dtheta^2 / 32)
    rho_seg = rho * (F(1) - (dtheta ** 2) / F(32))
    assert rho_seg > F(0)

    # ||P(q_* - q_k) - P(u_k)||_2 <= 6 / rho_seg^4 * dx_eq
    dP_eq = (F(6) / (rho_seg ** 4)) * dx_eq
    # Also T_* = m3 P(*,3) + m4 P(*,4) vs T_eq = m3_t P(u3) + m4_t P(u4):
    # ||T_* - T_eq||_2 <= (m3+m4)*dP_eq + mu_max * 2 <= dP_eq + 2 * mu_max
    eps_T = dP_eq + F(2) * mu_max

    # Perturbation from q(s) to q_* inside integral: ||P(q(s)-q_k) - P(q_*-q_k)||_2 <= 6 * delta0 / rho^4
    dP_pair = (F(6) * delta0) / (rho ** 4)
    # Total residual in tidal eigenvector equation: ||((1 - alpha) I + T_eq) e||_2 <= eps_eq
    eps_eq = eps_T + dP_pair

    # ------------------------------------------------------------------
    # Step 4: Exact bounds on alpha and tr(H), tr(H^2)
    # T_eq has eigenvalues lam_+, lam_- with lam_+ - lam_- = sqrt(9 - 27*beta) >= 3/2!
    # So alpha lies within eps_eq of either 1 + lam_+ or 1 + lam_-!
    # ------------------------------------------------------------------
    gap_min = F(3, 2)
    assert eps_eq < F(1, 2), f"eps_eq too large: {float(eps_eq)}"

    # Direct bound on |tr(H) - (3 + alpha)|:
    # tr(H) = alpha + (m3+m4)/r34^3 + sum_{k=3,4} ((m1+mk)/r1k^3 + (m2+mk)/r2k^3)
    # Exact sum of weights on the 4 cross edges = 2*(m1+m2) + 2*(m3+m4) = 2!
    # Wait: check! (m1+m3)+(m2+m3)+(m1+m4)+(m2+m4) = 2(m1+m2+m3+m4) = 2!
    # So tr(H) - (3 + alpha) = (1 - mu)/r34^3 - 1 + sum_{4 cross} w_e (r_e^-3 - 1)
    # Upper bound on |r_e^-3 - 1| for r_e in [1-r, 1+r] is X_max!
    # Upper bound on |(1-mu)/r34^3 - 1| <= z34_max + mu_max / (1 - eps34)^3
    d_trH = z34_max + mu_max / ((F(1) - eps34) ** 3) + F(2) * X_max

    # --- BRANCH (+): alpha in [2.25 - eps_eq, 3 + eps_eq] ---
    # T_2 = 2 tr(H) - 10 >= 2*(3 + 9/4 - eps_eq - d_trH) - 10 = 1/2 - 2*(eps_eq + d_trH)
    T2_plus_lo = F(1, 2) - F(2) * (eps_eq + d_trH)

    # --- BRANCH (-): alpha near alpha_-(beta) = (3 - sqrt(9 - 27*beta))/2 ---
    # For beta in [beta_min, 1/4], alpha_-(beta) lies in [alpha_lo, 3/4]
    alpha_minus_lo = (F(3) - sqrt_upper(F(9) - F(27) * beta_min)) / F(2)
    alpha_minus_hi = F(3, 4)
    # So true alpha lies in [alpha_minus_lo - eps_eq, alpha_minus_hi + eps_eq], and alpha > 0.
    a_lo = max(F(0), alpha_minus_lo - eps_eq)
    a_hi = alpha_minus_hi + eps_eq

    # Angle error sin/cos of e relative to v_-:
    # From (1 - alpha + lam_+)^2 cos^2(gamma) <= eps_eq^2, and |1 - alpha + lam_+| >= gap_min - eps_eq:
    cos_gamma_max = eps_eq / (gap_min - eps_eq)
    assert cos_gamma_max < F(1)

    # Now bound tr(H^2) = ||H_jac||_F^2 from ABOVE (since D_CS = 4 tr(H^2) - tr(H)^2 - 14 tr(H) - 5,
    # we need an UPPER bound on tr(H^2) and a LOWER bound on tr(H) -- wait: tr(H)^2 + 14 tr(H) is
    # strictly increasing for tr(H) > 0, so a LOWER bound on tr(H) gives an UPPER bound on D_CS!).
    # Wait: even better, bound |tr(H^2) - tr(H_0^2)| explicitly!
    # 1. Exact tr(H_0^2) on branch (-):
    #    H_0 = diag(alpha*(3 e e^T - I) + T_eq,  T_eq,  H_2body)
    #    - ||H_2body||_F^2 = 4 + 1 = 5
    #    - ||T_eq||_F^2 = 5 - (27/2)*beta
    #    - ||alpha*(3 e e^T - I) + T_eq||_F^2:
    #      Expand Frobenius square using Tr(T_eq) = 1, ||3 e e^T - I||_F^2 = 5:
    #      = 5*alpha^2 + (5 - 27/2*beta) + 2*alpha * Tr((3 e e^T - I) T_eq)
    #      Note Tr((3 e e^T - I) T_eq) = 3 (e^T T_eq e) - Tr(T_eq) = 3 (lam_- + (lam_+ - lam_-) cos^2(gamma)) - 1!
    #      Since lam_- = alpha_- - 1, 3 lam_- - 1 = 3 alpha_- - 4.
    #      And lam_+ - lam_- <= 3, so 3*(lam_+ - lam_-)*cos^2(gamma) <= 9 * cos_gamma_max^2!
    #      So ||H_rel,0||_F^2 <= 5*alpha^2 + 5 - (27/2)*beta + 2*alpha*(3*alpha_- - 4) + 18*alpha*cos_gamma_max^2!
    #      Check at alpha = alpha_-, cos_gamma = 0:
    #      5*a^2 + 5 - (27/2)*beta + 6*a^2 - 8*a = 11*a^2 - 8*a + 5 - (27/2)*beta.
    #      Wait: check against earlier 13*a^2 - 14*a + 5!
    #      Remember 27*beta = 12*a - 4*a^2 => -(27/2)*beta = 2*a^2 - 6*a!
    #      11*a^2 - 8*a + 5 + 2*a^2 - 6*a = 13*a^2 - 14*a + 5!! EXACT MATCH!!

    # 2. Explicit perturbation bounds on the 3 diagonal blocks and 3 off-diagonal blocks of H_jac:
    #    a) H_rel,rel - (alpha*(3ee^T - I) + T_eq) = (m2/mu)(sum m_k P_{1k}) + (m1/mu)(sum m_k P_{2k}) - T_eq:
    #       Each P_{ik} differs from P(*,k) by <= dP_pair, and T_* differs from T_eq by <= eps_T,
    #       so ||Delta H_rel,rel||_2 <= dP_pair + eps_T = eps_eq => ||Delta||_F <= sqrt(2) * eps_eq!
    #    b) H_*,* - T_eq: same bound, ||Delta H_*,*||_F <= sqrt(2) * eps_eq!
    #    c) H_{(3,4),(3,4)} - H_2body(m3_t, m4_t):
    #       H_{33} = m4 P_{34} + m1 P_{13} + m2 P_{23}, H_{34} = -sqrt(m3 m4) P_{34}, etc.
    #       Difference from exact unit-distance H_2body(m3_t, m4_t):
    #       - From P_{34} - P_{unit} (dist r34 in [1-eps34, 1+eps34]): ||P_{34} - P_{unit}||_2 <= 2 * z34_max
    #       - From m_k vs m_k_tilde: |m_k - m_k_tilde| <= mu_max, |sqrt(m3 m4) - sqrt(m3_t m4_t)| <= mu_max
    #       - From m1 P_{13} + m2 P_{23}: spectral norm <= mu_max * 2 / one_m_r^3
    #       Total Frobenius difference on the 4x4 block <= 4*(2*z34_max + 2*mu_max + 2*mu_max/one_m_r^3)
    sqrt2_hi = sqrt_upper(F(2))
    dF_rel = sqrt2_hi * eps_eq
    dF_star = sqrt2_hi * eps_eq
    dF_34 = F(4) * (F(2) * z34_max + F(2) * mu_max * (F(1) + F(1) / (one_m_r ** 3)))

    #    d) Off-diagonal blocks of H_jac:
    #       - ||H_{rel,*}||_2 <= (1/2) * (6 * delta0 / rho^4) = 3*delta0/rho^4 => ||.||_F <= sqrt2 * 3*delta0/rho^4
    #       - ||H_{rel,k}||_2 <= (1/2)*sqrt(mu_max)*sqrt(m_k)*(6*delta0/rho^4), summed over k=3,4:
    #         sum_k ||H_{rel,k}||_F^2 <= 2 * (1/4) * mu_max * (6*delta0/rho^4)^2 = (1/2)*mu_max*dP_pair^2
    #       - ||H_{*,k}||_2 <= sqrt(mu_max * m_k) * (2 / one_m_r^3), summed over k=3,4:
    #         sum_k ||H_{*,k}||_F^2 <= 2 * mu_max * (2 / one_m_r^3)^2
    off_F2 = (F(2) * F(2) * ((F(3) * delta0 / (rho ** 4)) ** 2)
              + F(2) * (F(1, 2) * mu_max * (dP_pair ** 2))
              + F(2) * (F(2) * mu_max * ((F(2) / (one_m_r ** 3)) ** 2)))

    # Norm upper bounds for the 3 reference diagonal blocks (for ||A + D||_F^2 <= ||A||_F^2 + 2||A||_F||D||_F + ||D||_F^2):
    # ||H_2body||_F = sqrt(5) <= 2.24, ||T_eq||_F <= sqrt(5) <= 2.24,
    # ||H_rel,0||_F <= sqrt(5)*a_hi + sqrt(5) = sqrt(5)*(1 + a_hi)
    sqrt5_hi = sqrt_upper(F(5))
    norm_rel0_hi = sqrt5_hi * (F(1) + a_hi)
    norm_star0_hi = sqrt5_hi
    norm_34_hi = sqrt5_hi

    d_trH2_blocks = (
        F(2) * norm_rel0_hi * dF_rel + dF_rel ** 2
        + F(2) * norm_star0_hi * dF_star + dF_star ** 2
        + F(2) * norm_34_hi * dF_34 + dF_34 ** 2
        + off_F2
    )

    # Now bound D_CS(H) <= D_CS_ideal(alpha_-) + perturbation_error across ALL alpha_- in [alpha_minus_lo, 3/4]!
    # Exact ideal D_CS_ideal(a) = 59 a^2 - 100 a + 4.
    # It is a convex parabola on [alpha_minus_lo, 3/4], so its MAXIMUM on [alpha_minus_lo, 3/4] is at an ENDPOINT!
    def D_ideal(a):
        return F(59) * a * a - F(100) * a + F(4)

    D_ideal_max = max(D_ideal(alpha_minus_lo), D_ideal(alpha_minus_hi))

    # Difference between true D_CS and D_ideal(alpha_-) due to:
    # (i) |alpha - alpha_-| <= eps_eq in H_rel,0 and in tr(H) = 3 + alpha:
    #     In 4 ||H_rel,0||_F^2 - (3 + alpha)^2 - 14(3 + alpha):
    #     Exact diff when replacing alpha_- by alpha = alpha_- + da (|da| <= eps_eq):
    #     4*(5*(alpha^2 - alpha_-^2) + 2*da*(3*alpha_- - 4)) - ((3+alpha)^2 - (3+alpha_-)^2) - 14*da
    #     = 19*da^2 + (62*alpha_- - 52)*da
    #     Plus 4 * 18 * alpha * cos_gamma_max^2 = 72 * a_hi * cos_gamma_max^2!
    #     Note for alpha_- in [0, 3/4]: |62*alpha_- - 52| <= 52!
    d_DCS_alpha = F(19) * (eps_eq ** 2) + F(52) * eps_eq + F(72) * a_hi * (cos_gamma_max ** 2)
    # (ii) |tr(H) - (3 + alpha)| <= d_trH in -(tr(H)^2 + 14 tr(H)):
    #     Since tr(H) >= 3 + a_lo - d_trH > 0, replacing tr(H) by 3+alpha changes -(t^2+14t) by at most:
    #     (2*(3 + a_hi) + 14) * d_trH + d_trH^2 = (20 + 2*a_hi)*d_trH + d_trH^2
    d_DCS_trH = (F(20) + F(2) * a_hi) * d_trH + d_trH ** 2
    # (iii) 4 * d_trH2_blocks
    d_DCS_trH2 = F(4) * d_trH2_blocks

    D_CS_minus_hi = D_ideal_max + d_DCS_alpha + d_DCS_trH + d_DCS_trH2

    ok = (T2_plus_lo > F(0)) and (D_CS_minus_hi < F(0))
    return ok, {
        "delta0": float(delta0),
        "R0": float(R0),
        "eps_T": float(eps_T),
        "eps_eq": float(eps_eq),
        "d_trH": float(d_trH),
        "T2_plus_lo": float(T2_plus_lo),
        "D_ideal_max": float(D_ideal_max),
        "D_CS_minus_hi": float(D_CS_minus_hi),
        "d_DCS_alpha": float(d_DCS_alpha),
        "d_DCS_trH": float(d_DCS_trH),
        "d_DCS_trH2": float(d_DCS_trH2),
    }


if __name__ == "__main__":
    print("=== Exact Rational Verification of Collision Exclusion Theorem (n = 4) ===")
    for R0_int in [10, 20, 24]:
        R0 = F(R0_int)
        best = None
        for denom in [100, 200, 300, 400, 500, 800, 1000]:
            d0 = F(1, denom)
            ok, info = check_collision_threshold(d0, R0)
            if ok:
                best = (d0, info)
                break
        if best:
            d0, info = best
            print(f"  R0 = {R0_int:2d}: CERTIFIED for all r_min <= {d0} ({float(d0):.5f})! "
                  f"T2(+) >= +{info['T2_plus_lo']:.4f}, D_CS(-) <= {info['D_CS_minus_hi']:.4f} "
                  f"(ideal {info['D_ideal_max']:.3f}, err_a={info['d_DCS_alpha']:.3f}, "
                  f"err_trH={info['d_DCS_trH']:.3f}, err_trH2={info['d_DCS_trH2']:.3f})")
        else:
            print(f"  R0 = {R0_int:2d}: need smaller delta0")
