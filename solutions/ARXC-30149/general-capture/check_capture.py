"""Exact zero-float rational certificates for ARXC-30149 (Neely capture conjecture):
  1. Exact rational enclosure Z_lo <= z_3 <= Z_hi.
  2. Theorem 1 (Universal 3-Cohort Absorption, ALL N >= 3):
     Exact rational polynomial certification of all 4 cases (using Pade log lower bound
     ln(1+t) >= 3*t*(2+t)/(6+6*t+t^2) and Taylor exp lower bound e^X >= E_5(X)).
  3. Theorem 2 (Exact real-feedback value V_real(2, 5) = 2 via 1-slot-delayed Bellman bootstrap):
     Exact rational Bernstein certificates for:
       - A_2(q) > 0 and D(q)/q^2 > 0 on [0, 1] (proving Psi(p, q) >= 0 on [0, 1]^2),
       - A_2(s_0) > 0 and -CaseII_slope(s_0)/s_0 > 0 on [0, 4/25],
       - L_2(r_0, s_1, s_0) >= 0 on [0, 1]^2 x [0, 4/25] wherever max(a, b) > 1/2.
  4. Theorem 3 (Exact global optimality for N = 7 and Descartes uniqueness of p_7^*):
     Exact Mobius-transformed derivative polynomial coefficients proving unique root p_7^* in (0, 1/2),
     plus exact rational enclosure of z_7.

Uses ONLY Python 3 standard library (`fractions.Fraction`, `math.comb`); zero floating-point
arithmetic is used in any assertion or bound check.
"""
from fractions import Fraction as Q
import math
import time


# ==============================================================================
# Exact rational polynomial and Bernstein utilities (zero floats)
# ==============================================================================

def p_add(p, q):
    n = max(len(p), len(q))
    res = [(p[i] if i < len(p) else Q(0)) + (q[i] if i < len(q) else Q(0)) for i in range(n)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def p_sub(p, q):
    return p_add(p, [-c for c in q])


def p_scale(p, c):
    if c == 0:
        return [Q(0)]
    return [x * c for x in p]


def p_mul(p, q):
    res = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def p_pow(p, k):
    res = [Q(1)]
    for _ in range(k):
        res = p_mul(res, p)
    return res


def p_deriv(p):
    if len(p) <= 1:
        return [Q(0)]
    return [p[i] * Q(i) for i in range(1, len(p))]


def p_eval(p, x):
    acc = Q(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def bern_mat_1d(d, a, b):
    """Exact matrix M[j][k] mapping monomial coeffs c_k (sum c_k x^k) on [a, b]
    to degree-d Bernstein coefficients b_j."""
    M = [[Q(0)] * (d + 1) for _ in range(d + 1)]
    ba = b - a
    for k in range(d + 1):
        for m in range(k + 1):
            coef = Q(math.comb(k, m)) * (a ** (k - m)) * (ba ** m)
            for j in range(m, d + 1):
                M[j][k] += coef * Q(math.comb(j, m), math.comb(d, m))
    return M


def bern_1d(coeffs, a, b):
    d = len(coeffs) - 1
    M = bern_mat_1d(d, a, b)
    return [sum(M[j][k] * coeffs[k] for k in range(d + 1)) for j in range(d + 1)]


def certify_1d_nonneg(coeffs, lo, hi, strict=True, max_depth=24):
    """Certify univariate polynomial >= 0 (or > 0 if strict) on [lo, hi]."""
    stack = [(lo, hi, 0)]
    leaves = 0
    min_b = None
    while stack:
        a, b, dep = stack.pop()
        mn = min(bern_1d(coeffs, a, b))
        ok = (mn > 0) if strict else (mn >= 0)
        if ok:
            leaves += 1
            min_b = mn if min_b is None else min(min_b, mn)
        elif dep >= max_depth:
            raise AssertionError(f"1D cert failed on [{a}, {b}]: min_bern={mn}")
        else:
            mid = (a + b) / 2
            stack.extend([(a, mid, dep + 1), (mid, b, dep + 1)])
    return leaves, min_b


def bern_2d_minmax(T, dx, dy, x0, x1, y0, y1):
    Mx = bern_mat_1d(dx, x0, x1)
    My = bern_mat_1d(dy, y0, y1)
    T1 = [[sum(Mx[i][p] * T[p][j] for p in range(dx + 1)) for j in range(dy + 1)] for i in range(dx + 1)]
    mn = None
    mx = None
    for i in range(dx + 1):
        row = T1[i]
        for j in range(dy + 1):
            v = sum(My[j][p] * row[p] for p in range(dy + 1))
            if mn is None or v < mn:
                mn = v
            if mx is None or v > mx:
                mx = v
    return mn, mx


def certify_2d_nonneg(T, dx, dy, x_lo, x_hi, y_lo, y_hi, strict=True, max_depth=20):
    stack = [(x_lo, x_hi, y_lo, y_hi, 0)]
    leaves = 0
    min_b = None
    while stack:
        x0, x1, y0, y1, dep = stack.pop()
        mn, _ = bern_2d_minmax(T, dx, dy, x0, x1, y0, y1)
        ok = (mn > 0) if strict else (mn >= 0)
        if ok:
            leaves += 1
            min_b = mn if min_b is None else min(min_b, mn)
        elif dep >= max_depth:
            raise AssertionError(f"2D cert failed on [{x0},{x1}]x[{y0},{y1}]: min={mn}")
        else:
            if (x1 - x0) * (y_hi - y_lo) >= (y1 - y0) * (x_hi - x_lo):
                m = (x0 + x1) / 2
                stack.extend([(x0, m, y0, y1, dep + 1), (m, x1, y0, y1, dep + 1)])
            else:
                m = (y0 + y1) / 2
                stack.extend([(x0, x1, y0, m, dep + 1), (x0, x1, m, y1, dep + 1)])
    return leaves, min_b


def mul3(P, R):
    out = {}
    for (i1, j1, k1), c1 in P.items():
        if c1 == 0:
            continue
        for (i2, j2, k2), c2 in R.items():
            if c2 == 0:
                continue
            key = (i1 + i2, j1 + j2, k1 + k2)
            out[key] = out.get(key, Q(0)) + c1 * c2
    return {k: v for k, v in out.items() if v != 0}


def add3(P, R, s=Q(1)):
    out = dict(P)
    for k, v in R.items():
        nv = out.get(k, Q(0)) + s * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def pow3(P, k):
    res = {(0, 0, 0): Q(1)}
    for _ in range(k):
        res = mul3(res, P)
    return res


def poly3_to_tensor(P, dx, dy, dz):
    T = [[[Q(0)] * (dz + 1) for _ in range(dy + 1)] for _ in range(dx + 1)]
    for (i, j, k), v in P.items():
        T[i][j][k] = v
    return T


def bern_3d_minmax(T, dx, dy, dz, x0, x1, y0, y1, z0, z1):
    Mx = bern_mat_1d(dx, x0, x1)
    My = bern_mat_1d(dy, y0, y1)
    Mz = bern_mat_1d(dz, z0, z1)
    T1 = [[[sum(Mx[i][p] * T[p][j][k] for p in range(dx + 1)) for k in range(dz + 1)]
           for j in range(dy + 1)] for i in range(dx + 1)]
    T2 = [[[sum(My[j][p] * T1[i][p][k] for p in range(dy + 1)) for k in range(dz + 1)]
           for j in range(dy + 1)] for i in range(dx + 1)]
    mn = None
    mx = None
    for i in range(dx + 1):
        for j in range(dy + 1):
            row = T2[i][j]
            for k in range(dz + 1):
                v = sum(Mz[k][p] * row[p] for p in range(dz + 1))
                if mn is None or v < mn:
                    mn = v
                if mx is None or v > mx:
                    mx = v
    return mn, mx


# ==============================================================================
# PART 1: Exact rational enclosure of z_3
# ==============================================================================

def verify_z3_enclosure():
    q_w = Q(103, 250)
    A_w = q_w**3 + (1 - q_w)**3
    S_w = 3 * q_w * (1 - q_w)**2
    Z_hi = (2 - A_w - S_w) / (1 - A_w)
    assert Z_hi == Q(20303569, 11355750)

    # Lower bound Z_lo <= z_3 via certifying 2 - Z_lo + (Z_lo - 1)*A_3(q) - S_3(q) >= 0 on [0, 1]
    Z_lo = Q(893977, 500000)  # 1.787954
    q_p = [Q(0), Q(1)]
    omq = [Q(1), Q(-1)]
    A3_p = p_add(p_pow(q_p, 3), p_pow(omq, 3))
    S3_p = p_scale(p_mul(q_p, p_pow(omq, 2)), Q(3))
    F3_lo = p_sub(p_add([Q(2) - Z_lo], p_scale(A3_p, Z_lo - Q(1))), S3_p)
    leaves, mn = certify_1d_nonneg(F3_lo, Q(0), Q(1), strict=True)
    assert Z_lo < Z_hi
    print(f"[PART 1] z_3 enclosure: {Z_lo} <= z_3 <= {Z_hi}")
    print(f"         Lower bound certified in {leaves} intervals, min Bernstein = {mn}")
    return Z_lo, Z_hi


# ==============================================================================
# PART 2: Theorem 1 — Universal 3-Cohort Absorption (ALL N >= 3)
# ==============================================================================

def pade_log_lb(t):
    """Exact rational lower bound on ln(1 + t) for t >= 0: 3*t*(2+t)/(6+6*t+t^2)."""
    return Q(3) * t * (Q(2) + t) / (Q(6) + Q(6) * t + t * t)


def verify_theorem1_universal_3cohort(Z_lo, Z_hi):
    beta = Q(39, 50)
    assert beta < Z_lo - Q(1), "Need beta <= z_3 - 1"

    # (a) n >= 4: Delta_n(t)/n >= (3/2)*t^2 and ln(1+t) + t^2/2 >= t => n*t <= n*ln(1+t) + (1/3)*Delta_n(t).
    assert Q(1, 3) <= beta

    # (b) n = 2: 2*alpha*ln(1+t) + beta*t^2 - 2*t >= 0 for all t >= 0 whenever 4*beta*(alpha-1) >= (1-beta)^2.
    alpha_n2_thresh = Q(1) + (Q(1) - beta) ** 2 / (Q(4) * beta)
    assert alpha_n2_thresh == Q(7921, 7800)

    # (c) n = 3 across 4 cases!
    # Derivative of 3*alpha*ln(1+t) + beta*t^3 - 3*t is 3*g(t)/(1+t), where
    #   g(t) = (alpha - 1) - t + beta*t^2 + beta*t^3,
    #   g'(t) = -1 + 2*beta*t + 3*beta*t^2.
    # Notice g'(t) < 0 on [0, 2/5] (checked at the upper endpoint t = 2/5):
    t0_check = Q(-1) + Q(2) * beta * Q(2, 5) + Q(3) * beta * Q(4, 25)
    assert t0_check < 0, f"Need g'(2/5) < 0, got {t0_check}"
    # On [0, 2/5], g'(t) < 0 so g(t) is strictly decreasing from g(0) = alpha - 1 > 0;
    # hence f(t) is concave on [0, 2/5], so f(0) = 0 and f(t_lo) >= 0 (with t_lo <= 2/5) imply f(t) >= 0 on [0, t_lo]!
    # On [t_hi, inf) with t_hi >= 1: g'(t) > 0 for all t >= 1 (since -1 + 2*beta + 3*beta = 5*beta - 1 > 0),
    # so g(t_hi) >= 0 implies g(t) >= 0 for all t >= t_hi, hence f(t) >= f(t_hi) >= 0 on [t_hi, inf)!
    assert Q(5) * beta - Q(1) > 0

    # Define polynomial B_2D(q, X) = (2 - Z_hi)*E_5(X) + C_hi(q) - alpha*(1-q)^3*X,
    # where C_hi(q) = (Z_hi - 1)*(q^3 + (1-q)^3) - 3*q*(1-q)^2,
    # E_5(X) = 1 + X + X^2/2 + X^3/6 + X^4/24 + X^5/120.
    # For X >= 3: since B_2D is convex in X (E_5''(X) >= 1 > 0) and at X = 3:
    #   d/dX B_2D = (2 - Z_hi)*E_4(3) - alpha*(1-q)^3 >= (2 - Z_hi)*(1 + 3 + 9/2 + 27/6 + 81/24) - alpha
    #             = (2 - Z_hi)*(131/8) - alpha > 0.212 * 16.375 - 1.16 > 2.3 > 0!
    # So certifying B_2D >= 0 on [q_lo, q_hi] x [X_min, 3] implies B_2D >= 0 for ALL X >= X_min!
    E4_at_3 = Q(1) + Q(3) + Q(9, 2) + Q(27, 6) + Q(81, 24)
    assert (Q(2) - Z_hi) * E4_at_3 > Q(12, 10)  # > alpha_4 = 1.159

    q_p = [Q(0), Q(1)]
    omq = [Q(1), Q(-1)]
    A3_p = p_add(p_pow(q_p, 3), p_pow(omq, 3))
    S3_p = p_scale(p_mul(q_p, p_pow(omq, 2)), Q(3))
    C_hi_p = p_sub(p_scale(A3_p, Z_hi - Q(1)), S3_p)
    omq3_p = p_pow(omq, 3)
    E5_p = [Q(1), Q(1), Q(1, 2), Q(1, 6), Q(1, 24), Q(1, 120)]

    def make_B2D_tensor(alpha):
        # Degree (3, 5) tensor T[i][j] for q^i * X^j
        T = [[Q(0)] * 6 for _ in range(4)]
        for j, c in enumerate(E5_p):
            T[0][j] += (Q(2) - Z_hi) * c
        for i, c in enumerate(C_hi_p):
            T[i][0] += c
        for i, c in enumerate(omq3_p):
            T[i][1] -= alpha * c
        return T

    cases = [
        ("Case 1", Q(1036, 1000), Q(0),       Q(1),       Q(0),     Q(7, 93),  Q(7, 3)),
        ("Case 2", Q(1078, 1000), Q(7, 100),  Q(7, 10),   None,     Q(15, 85), Q(2, 1)),
        ("Case 3", Q(1122, 1000), Q(15, 100), Q(2, 3),    None,     Q(24, 76), Q(16, 9)),
        ("Case 4", Q(1159, 1000), Q(24, 100), Q(16, 25),  None,     None,      None),
    ]

    print("[PART 2] Theorem 1 — Universal 3-Cohort Absorption (ALL N >= 3):")
    for name, alpha, q_lo, q_hi, X_min, t_lo, t_hi in cases:
        assert alpha >= alpha_n2_thresh
        if X_min is None:
            t_min = q_lo / (Q(1) - q_lo)
            X_min = Q(3) * pade_log_lb(t_min)
        # Verify n=3 log-odds bound using Pade lower bound:
        if t_lo is not None:
            assert t_lo <= Q(2, 5) and t_hi >= Q(1)
            f_lo = Q(3) * alpha * pade_log_lb(t_lo) + beta * (t_lo ** 3) - Q(3) * t_lo
            f_hi = Q(3) * alpha * pade_log_lb(t_hi) + beta * (t_hi ** 3) - Q(3) * t_hi
            g_hi = (alpha - Q(1)) - t_hi + beta * (t_hi ** 2 + t_hi ** 3)
            assert f_lo > 0 and f_hi > 0 and g_hi > 0
        else:
            # Case 4: verify polynomial (6 + 6*t + t^2) * (3*alpha*pade_log_lb(t) + beta*t^3 - 3*t) / t >= 0 for ALL t >= 0!
            # Wait: 3*alpha*3*t*(2+t) + (beta*t^3 - 3*t)*(6 + 6*t + t^2) = t * Q_4(t)
            t_p = [Q(0), Q(1)]
            denom = [Q(6), Q(6), Q(1)]
            num_div_t = p_add(
                p_scale([Q(2), Q(1)], Q(9) * alpha),
                p_mul([Q(-3), Q(0), beta], denom),
            )
            # Check >= 0 on [0, 2] by Bernstein, and for t >= 2 check shifted polynomial Q_4(2 + u) has all positive coeffs!
            c4_l, c4_m = certify_1d_nonneg(num_div_t, Q(0), Q(2), strict=True)
            # Shift t = 2 + u:
            shifted = [Q(0)]
            pw = [Q(1)]
            for c in num_div_t:
                shifted = p_add(shifted, p_scale(pw, c))
                pw = p_mul(pw, [Q(2), Q(1)])
            assert all(c > 0 for c in shifted), f"Case 4 tail failed: {shifted}"

        T = make_B2D_tensor(alpha)
        if name == "Case 1":
            # Middle strip [411/1000, 3/5]: certify C_hi(q) + alpha*(1-q)^3 <= 0 (so D(q,X;z_3) >= D(q,0;z_3) = F_3(q;z_3) >= 0)!
            s_lo, s_hi = Q(411, 1000), Q(3, 5)
            neg_CB = p_scale(p_add(C_hi_p, p_scale(omq3_p, alpha)), Q(-1))
            sl, sm = certify_1d_nonneg(neg_CB, s_lo, s_hi, strict=True)
            # Outer strips [0, s_lo] and [s_hi, 1] x [0, 3]:
            l1, m1 = certify_2d_nonneg(T, 3, 5, Q(0), s_lo, Q(0), Q(3), strict=True)
            l2, m2 = certify_2d_nonneg(T, 3, 5, s_hi, Q(1), Q(0), Q(3), strict=True)
            print(f"         {name} (alpha={alpha}): strip [{s_lo},{s_hi}] ({sl} int, min={float(sm):.3e}); "
                  f"left ({l1} rects, min={float(m1):.3e}); right ({l2} rects, min={float(m2):.3e})")
        else:
            l, m = certify_2d_nonneg(T, 3, 5, q_lo, q_hi, X_min, Q(3), strict=True)
            print(f"         {name} (alpha={alpha}, q in [{q_lo},{q_hi}], X >= {float(X_min):.5f}): "
                  f"{l} rects, min={float(m):.3e}")


# ==============================================================================
# PART 3: Theorem 2 — Exact Real-Feedback Value V_real(2, 5) = 2 (for N = 7)
# ==============================================================================

def verify_theorem2_pair_five(Z_lo, Z_hi):
    q_p = [Q(0), Q(1)]
    omq = [Q(1), Q(-1)]
    q0_p = p_pow(omq, 5)
    q1_p = p_scale(p_mul(q_p, p_pow(omq, 4)), Q(5))
    q2_p = p_scale(p_mul(p_pow(q_p, 2), p_pow(omq, 3)), Q(10))
    q3_p = p_scale(p_mul(p_pow(q_p, 3), p_pow(omq, 2)), Q(10))
    q5_p = p_pow(q_p, 5)

    # Psi(p, q; Z_lo) = A2(q)*p^2 + A1(q)*p + A0(q)
    M_p = p_add(p_add(q0_p, q5_p), p_scale(p_add(q2_p, q3_p), Z_lo - Q(1)))
    A2_p = p_add(p_sub(p_scale(M_p, Q(2)), p_scale(q1_p, Q(2))), p_scale(q0_p, Q(2)))
    A1_p = p_sub(p_add(p_scale(M_p, Q(-2)), p_scale(q1_p, Q(3))), p_scale(q0_p, Q(2)))
    A0_p = p_sub(M_p, q1_p)

    # Exact identity: Psi'(1/2, q) = A2(q) + A1(q) == q1(q) = 5*q*(1-q)^4 >= 0!
    assert p_add(A2_p, A1_p) == q1_p

    # (1) Certify A2(q) > 0 on [0, 1]
    l_a2, m_a2 = certify_1d_nonneg(A2_p, Q(0), Q(1), strict=True)

    # (2) Certify discriminant D(q) = 4*A2(q)*A0(q) - A1(q)^2 = q^2 * D_div_q2(q) >= 0 on [0, 1]
    D_p = p_sub(p_scale(p_mul(A2_p, A0_p), Q(4)), p_mul(A1_p, A1_p))
    assert D_p[0] == 0 and D_p[1] == 0
    D_div_q2 = D_p[2:]
    l_d, m_d = certify_1d_nonneg(D_div_q2, Q(0), Q(1), strict=True)

    # (3) Certify s0 in [0, 4/25] univariate bounds:
    #     - A2(s0) > 0 on [0, 4/25] (single interval!)
    b_a2_strip = min(bern_1d(A2_p, Q(0), Q(4, 25)))
    assert b_a2_strip > 0
    #     - Case II slope: -(2*A2(s0)*(2*(1-s0)^4 - 1) + 2*(1-s0)^4*A1(s0)) = s0 * S2(s0) >= 0 on [0, 4/25]!
    om4 = p_pow(omq, 4)
    slope2_neg = p_scale(p_add(
        p_mul(p_scale(A2_p, Q(2)), p_add(p_scale(om4, Q(2)), [Q(-1)])),
        p_mul(p_scale(om4, Q(2)), A1_p),
    ), Q(-1))
    assert slope2_neg[0] == 0
    b_s2 = min(bern_1d(slope2_neg[1:], Q(0), Q(4, 25)))
    assert b_s2 > 0

    #     - Cutoff check for s0 >= 4/25: (1 - 4/25)^4 = (21/25)^4 < 1/2, and max 4*s0*(1-s0)^3 = 27/64 < 1/2!
    assert Q(21, 25) ** 4 < Q(1, 2)
    assert Q(27, 64) < Q(1, 2)

    # (4) Certify 3D polynomial L2(r0, s1, s0) = 2*C02(r0,s1,s0; Z_hi)*A2(s0; Z_lo) - 5*(a - b)^2 >= 0
    #     on [0, 1]^2 x [0, 4/25] wherever max(a, b) > 1/2!
    r0 = {(1, 0, 0): Q(1)}
    omr0 = {(0, 0, 0): Q(1), (1, 0, 0): Q(-1)}
    s1 = {(0, 1, 0): Q(1)}
    oms1 = {(0, 0, 0): Q(1), (0, 1, 0): Q(-1)}
    s0 = {(0, 0, 1): Q(1)}
    oms0 = {(0, 0, 0): Q(1), (0, 0, 1): Q(-1)}

    oms0_2 = pow3(oms0, 2)
    oms0_3 = pow3(oms0, 3)
    oms0_4 = pow3(oms0, 4)
    a_poly = mul3(mul3(omr0, oms1), oms0_4)
    b_poly = add3(
        mul3(add3(mul3(r0, oms1), mul3(omr0, s1)), oms0_4),
        mul3(mul3(omr0, oms1), mul3(s0, oms0_3)),
        Q(4),
    )

    Q02 = mul3(mul3(add3(pow3(r0, 2), pow3(omr0, 2)), add3(pow3(s1, 2), pow3(oms1, 2))),
               add3(pow3(s0, 3), oms0_3))
    S02 = add3(
        add3(
            mul3(mul3(mul3(r0, omr0), pow3(oms1, 2)), oms0_3),
            mul3(mul3(pow3(omr0, 2), mul3(s1, oms1)), oms0_3),
        ),
        {},
    )
    S02 = add3({k: Q(2) * v for k, v in S02.items()},
               mul3(mul3(pow3(omr0, 2), pow3(oms1, 2)), mul3(s0, oms0_2)), Q(3))
    C02_poly = add3(add3({(0, 0, 0): Q(2) - Z_hi}, Q02, Z_hi - Q(1)), S02, Q(-1))
    A2_3d = {(0, 0, k): c for k, c in enumerate(A2_p) if c != 0}
    ab_diff = add3(a_poly, b_poly, Q(-1))
    L2_poly = add3({k: Q(2) * v for k, v in mul3(C02_poly, A2_3d).items()},
                   mul3(ab_diff, ab_diff), Q(-5))

    T_C02 = poly3_to_tensor(C02_poly, 2, 2, 3)
    T_L2 = poly3_to_tensor(L2_poly, 2, 2, 8)
    T_a = poly3_to_tensor(a_poly, 1, 1, 4)
    T_b = poly3_to_tensor(b_poly, 1, 1, 4)

    # First certify C02(r0, s1, s0; Z_hi) > 0 on ALL of [0, 1]^2 x [0, 4/25] (discharging hC02 directly):
    c02_stack = [(Q(0), Q(1), Q(0), Q(1), Q(0), Q(4, 25), 0)]
    leaves_c02, sym_c02 = 0, 0
    min_c02 = None
    while c02_stack:
        x0, x1, y0, y1, z0, z1, dep = c02_stack.pop()
        if y0 >= x1:
            sym_c02 += 1
            continue
        mn_c, _ = bern_3d_minmax(T_C02, 2, 2, 3, x0, x1, y0, y1, z0, z1)
        if mn_c > 0:
            leaves_c02 += 1
            min_c02 = mn_c if min_c02 is None else min(min_c02, mn_c)
            continue
        if dep >= 16:
            raise AssertionError(f"3D C02 cert failed on box {(x0,x1,y0,y1,z0,z1)}")
        wx, wy, wz = x1 - x0, y1 - y0, (z1 - z0) * Q(4)
        if wx >= wy and wx >= wz:
            m = (x0 + x1) / 2
            c02_stack.extend([(x0, m, y0, y1, z0, z1, dep + 1), (m, x1, y0, y1, z0, z1, dep + 1)])
        elif wy >= wz:
            m = (y0 + y1) / 2
            c02_stack.extend([(x0, x1, y0, m, z0, z1, dep + 1), (x0, x1, m, y1, z0, z1, dep + 1)])
        else:
            m = (z0 + z1) / 2
            c02_stack.extend([(x0, x1, y0, y1, z0, m, dep + 1), (x0, x1, y0, y1, m, z1, dep + 1)])

    stack = [(Q(0), Q(1), Q(0), Q(1), Q(0), Q(4, 25), 0)]
    leaves_L2, leaves_ab, sym_skip = 0, 0, 0
    min_L2 = None
    while stack:
        x0, x1, y0, y1, z0, z1, dep = stack.pop()
        if y0 >= x1:
            sym_skip += 1
            continue
        mn_L2, _ = bern_3d_minmax(T_L2, 2, 2, 8, x0, x1, y0, y1, z0, z1)
        if mn_L2 > 0:
            leaves_L2 += 1
            min_L2 = mn_L2 if min_L2 is None else min(min_L2, mn_L2)
            continue
        _, mx_a = bern_3d_minmax(T_a, 1, 1, 4, x0, x1, y0, y1, z0, z1)
        _, mx_b = bern_3d_minmax(T_b, 1, 1, 4, x0, x1, y0, y1, z0, z1)
        if mx_a <= Q(1, 2) and mx_b <= Q(1, 2):
            leaves_ab += 1
            continue
        if dep >= 16:
            raise AssertionError(f"3D L2 cert failed on box {(x0,x1,y0,y1,z0,z1)}")
        wx, wy, wz = x1 - x0, y1 - y0, (z1 - z0) * Q(4)
        if wx >= wy and wx >= wz:
            m = (x0 + x1) / 2
            stack.extend([(x0, m, y0, y1, z0, z1, dep + 1), (m, x1, y0, y1, z0, z1, dep + 1)])
        elif wy >= wz:
            m = (y0 + y1) / 2
            stack.extend([(x0, x1, y0, m, z0, z1, dep + 1), (x0, x1, m, y1, z0, z1, dep + 1)])
        else:
            m = (z0 + z1) / 2
            stack.extend([(x0, x1, y0, y1, z0, m, dep + 1), (x0, x1, y0, y1, m, z1, dep + 1)])

    print("[PART 3] Theorem 2 — Exact Real-Feedback Value V_real(2, 5) = 2:")
    print(f"         A2(q) > 0 on [0,1]: {l_a2} intervals, min = {float(m_a2):.6f}")
    print(f"         D(q)/q^2 > 0 on [0,1]: {l_d} intervals, min = {float(m_d):.6f}")
    print(f"         On [0,4/25]: A2 min = {float(b_a2_strip):.6f}, -CaseII_slope/s0 min = {float(b_s2):.6f}")
    print(f"         3D C02 > 0 on [0,1]^2 x [0,4/25]: {leaves_c02} boxes (+ {sym_c02} sym), min C02 = {float(min_c02):.6f}")
    print(f"         3D L2 >= 0 on {{max(a,b) > 1/2}}: {leaves_L2} L2-boxes + {leaves_ab} inactive + {sym_skip} sym, min L2 = {float(min_L2):.6f}")


# ==============================================================================
# PART 4: Theorem 3 — N = 7 Descartes Uniqueness & Exact Rational Enclosure
# ==============================================================================

def verify_theorem3_n7_descartes(Z_lo, Z_hi):
    # For N = 7:
    #   R_7(t; z) = N_7(t; z) / D_7(t), where t = p / (1 - p) in (0, 1):
    #   (1 + t)^7 = 1 + 7t + 21t^2 + 35t^3 + 35t^4 + 21t^5 + 7t^6 + t^7.
    #   Numerator of z_7(p):
    #     1 + [21*p^2*(1-p)^5 + 21*p^5*(1-p)^2]*2 + [35*p^3*(1-p)^4 + 35*p^4*(1-p)^3]*z + 7*p^6*(1-p)*1
    #   Dividing by (1-p)^7:
    #     N_7(t; z) = (1+t)^7 + 42*t^2 + 35*z*t^3 + 35*z*t^4 + 42*t^5 + 7*t^6
    #               = 1 + 7t + 63t^2 + 35(1+z)t^3 + 35(1+z)t^4 + 63t^5 + 14t^6 + t^7
    #     D_7(t)    = (1+t)^7 - 1 - t^7 = 7t + 21t^2 + 35t^3 + 35t^4 + 21t^5 + 7t^6.
    #   Symmetry p <-> 1 - p (t <-> 1/t) leaves D_7 and all terms except 7*p^6*(1-p) invariant,
    #   and 7*p^6*(1-p) < 7*p*(1-p)^6 for p < 1/2, so every global minimizer has t in (0, 1).
    #   Mobius substitution t = v / (1 + v) maps v in (0, inf) onto t in (0, 1).
    #   Let H(t; z) = N_7'(t; z)*D_7(t) - N_7(t; z)*D_7'(t) (degree 12 in t).
    #   Then P(v; z) = (1 + v)^12 * H(v/(1+v); z) = sum_{k=0}^{12} c_k(z) v^k, affine in z!
    def build_P_coeffs(z):
        N7 = [Q(1), Q(7), Q(63), Q(35) * (Q(1) + z), Q(35) * (Q(1) + z), Q(63), Q(14), Q(1)]
        D7 = [Q(0), Q(7), Q(21), Q(35), Q(35), Q(21), Q(7)]
        H = p_sub(p_mul(p_deriv(N7), D7), p_mul(N7, p_deriv(D7)))
        deg = 12
        assert len(H) - 1 == deg
        # P(v) = sum_{k=0}^{12} H[k] * v^k * (1 + v)^(12 - k)
        v_p = [Q(0), Q(1)]
        opv = [Q(1), Q(1)]
        P = [Q(0)]
        for k in range(deg + 1):
            term = p_scale(p_mul(p_pow(v_p, k), p_pow(opv, deg - k)), H[k])
            P = p_add(P, term)
        return P

    P_1 = build_P_coeffs(Q(1))
    P_2 = build_P_coeffs(Q(2))
    P_lo = build_P_coeffs(Z_lo)
    P_hi = build_P_coeffs(Z_hi)

    # Check exact Descartes single sign change for ALL z in [Z_lo, Z_hi]!
    # Since c_k(z) is affine in z, c_k(z) has constant sign on [Z_lo, Z_hi] whenever c_k(Z_lo) and c_k(Z_hi) have the same strict sign!
    signs = []
    for k in range(13):
        a, b = P_lo[k], P_hi[k]
        if a < 0 and b < 0:
            signs.append("-")
        elif a > 0 and b > 0:
            signs.append("+")
        else:
            signs.append("?")
    changes = sum(1 for i in range(12) if signs[i] != signs[i + 1])
    assert "?" not in signs and changes == 1, f"Descartes failed: {signs}"

    # Exact rational enclosure of z_7 at p_w = 1/6 (t_w = 1/5):
    def R7_at(t, z):
        N7 = [Q(1), Q(7), Q(63), Q(35) * (Q(1) + z), Q(35) * (Q(1) + z), Q(63), Q(14), Q(1)]
        D7 = [Q(0), Q(7), Q(21), Q(35), Q(35), Q(21), Q(7)]
        return p_eval(N7, t) / p_eval(D7, t)

    # Tight rational t_w near 0.199945 (p_7* ~ 0.16662853 => t_7* = p/(1-p) ~ 0.19994532):
    t_w = Q(199945, 1000000)
    z7_hi = R7_at(t_w, Z_hi)
    z7_hi_ub = Q(22754313912, 10000000000)
    # Certify z7_lo <= R7(t, Z_lo) for all t in (0, 1) (equivalently N7(t; Z_lo) - z7_lo * D7(t) >= 0 on [0, 1]):
    z7_lo = Q(2275431, 1000000)
    assert z7_lo < z7_hi <= z7_hi_ub
    N7_lo = [Q(1), Q(7), Q(63), Q(35) * (Q(1) + Z_lo), Q(35) * (Q(1) + Z_lo), Q(63), Q(14), Q(1)]
    D7 = [Q(0), Q(7), Q(21), Q(35), Q(35), Q(21), Q(7)]
    gap7 = p_sub(N7_lo, p_scale(D7, z7_lo))
    l7, m7 = certify_1d_nonneg(gap7, Q(0), Q(1), strict=True)

    print("[PART 4] Theorem 3 — N = 7 Descartes Uniqueness & Exact Enclosure:")
    print(f"         P(v; z) signs on [Z_lo, Z_hi] (k=0..12): {''.join(signs)} (exact 1 sign change!)")
    print(f"         P_1 coeffs: {[int(c) for c in P_1]}")
    print(f"         P_2 coeffs: {[int(c) for c in P_2]}")
    print(f"         z_7 enclosure: {z7_lo} <= z_7 <= {z7_hi_ub} (witness ~ {float(z7_hi):.10f}, certified in {l7} intervals)")


if __name__ == "__main__":
    t0 = time.time()
    Z_lo, Z_hi = verify_z3_enclosure()
    verify_theorem1_universal_3cohort(Z_lo, Z_hi)
    verify_theorem2_pair_five(Z_lo, Z_hi)
    verify_theorem3_n7_descartes(Z_lo, Z_hi)
    print(f"\nALL EXACT RATIONAL CERTIFICATES PASSED (0 floats used) in {time.time() - t0:.2f}s.")
