#!/usr/bin/env python3
"""
Exact high-precision (80-digit Decimal) reference and full 2D (1+N)-body
central configuration epsilon -> 0+ lifting verifier for Albouy-Cabral-Santos
Problem 14 (planar 1+N co-orbital central configurations).

Mathematical setup:
  N infinitesimal bodies at q_i = (cos theta_i, sin theta_i) on S^1,
  0 = theta_1 < theta_2 < ... < theta_N < 2*pi.
  Potential:
    V_0(phi) = 1 / (2 |sin(phi/2)|)
    V(phi)   = V_0(phi) - cos(phi)
    Phi(theta) = sum_{i<j} V(theta_i - theta_j)
               = sum_{i<j} V_0(theta_i - theta_j) - (1/2) |Z|^2 + N/2
  where Z = sum_{j=1}^N exp(i theta_j) = r exp(i psi).

  Equilibrium equations:
    F_i(theta) = -dPhi/dtheta_i = sum_{j != i} f(theta_i - theta_j) = 0
  where
    g(phi) = sin(phi) / (8 |sin(phi/2)|^3)
           = sgn(sin(phi/2)) * cos(phi/2) / (4 sin^2(phi/2))
    f(phi) = g(phi) - sin(phi)
  Equivalently:
    sum_{j != i} g(theta_i - theta_j) = r sin(theta_i - psi).

  Full 2D (1+N)-body central configuration (m_0 = 1, m_1=...=m_N = eps, lambda = 1):
    q_0 = -eps * sum_{i=1}^N q_i
    E_i = q_i + (q_0 - q_i)/|q_0 - q_i|^3 + eps * sum_{j!=i} (q_j - q_i)/|q_j - q_i|^3 = 0.
  With q_i = (1 + eps*rho_i) u(theta_i), the O(eps) limit has block-triangular Jacobian
    det D G(rho*, theta*; 0) = 3^N * det H_red(theta*)
  so det H_red(theta*) != 0 guarantees a unique analytic lift to true eps > 0 CCs.
"""

from decimal import Decimal, getcontext
import math

PREC = 90
getcontext().prec = PREC


def dec_pi():
    """Compute pi to current Decimal precision via Machin's formula."""
    getcontext().prec = PREC + 10
    def atan_inv(n):
        inv_n2 = Decimal(1) / Decimal(n * n)
        term = Decimal(1) / Decimal(n)
        total = term
        k = 1
        while term != 0:
            term = -term * inv_n2
            add = term / (2 * k + 1)
            if add == 0:
                break
            total += add
            k += 1
        return total
    p = 4 * (4 * atan_inv(5) - atan_inv(239))
    getcontext().prec = PREC
    return +p


PI = dec_pi()
TWO_PI = 2 * PI
HALF_PI = PI / 2


def dec_sin_cos(x):
    """Compute (sin(x), cos(x)) to high Decimal precision."""
    getcontext().prec = PREC + 10
    x = Decimal(x) % TWO_PI
    if x < 0:
        x += TWO_PI
    # Reduce to [-pi/4, pi/4]
    quad = int((x + PI / 4) // HALF_PI) % 4
    r = x - quad * HALF_PI
    if r > PI:
        r -= TWO_PI
    r2 = r * r
    # sin(r)
    s_term = r
    s_sum = s_term
    k = 1
    while True:
        s_term = -s_term * r2 / ((2 * k) * (2 * k + 1))
        if s_term == 0:
            break
        s_sum += s_term
        k += 1
    # cos(r)
    c_term = Decimal(1)
    c_sum = c_term
    k = 1
    while True:
        c_term = -c_term * r2 / ((2 * k - 1) * (2 * k))
        if c_term == 0:
            break
        c_sum += c_term
        k += 1
    if quad == 0:
        res = (s_sum, c_sum)
    elif quad == 1:
        res = (c_sum, -s_sum)
    elif quad == 2:
        res = (-s_sum, -c_sum)
    else:
        res = (-c_sum, s_sum)
    getcontext().prec = PREC
    return (+res[0], +res[1])


def dec_atan2(y, x):
    """Compute atan2(y, x) to high Decimal precision via Newton on sin/cos."""
    y = Decimal(y)
    x = Decimal(x)
    # initial float guess
    ang = Decimal(str(math.atan2(float(y), float(x))))
    r = (x * x + y * y).sqrt()
    if r == 0:
        return Decimal(0)
    cx = x / r
    cy = y / r
    for _ in range(8):
        s, c = dec_sin_cos(ang)
        # sin(ang - target) = s*cx - c*cy
        err = s * cx - c * cy
        ang -= err
        if abs(err) < Decimal(10) ** (-(PREC - 5)):
            break
    return ang


def g_val(phi):
    """g(phi) = sin(phi) / (8 |sin(phi/2)|^3) for phi not in 2*pi*Z."""
    s_half, c_half = dec_sin_cos(phi / 2)
    abs_s = abs(s_half)
    # sin(phi) = 2 s_half c_half
    return (s_half * c_half) / (4 * abs_s * abs_s * abs_s)


def gp_val(phi):
    """g'(phi) = -V_0''(phi) = -(1 + cos^2(phi/2)) / (8 |sin(phi/2)|^3)."""
    s_half, c_half = dec_sin_cos(phi / 2)
    abs_s = abs(s_half)
    return -(1 + c_half * c_half) / (8 * abs_s * abs_s * abs_s)


def f_val(phi):
    """f(phi) = g(phi) - sin(phi)."""
    s, _ = dec_sin_cos(phi)
    return g_val(phi) - s


def fp_val(phi):
    """f'(phi) = g'(phi) - cos(phi)."""
    _, c = dec_sin_cos(phi)
    return gp_val(phi) - c


def V0_val(phi):
    s_half, _ = dec_sin_cos(phi / 2)
    return Decimal(1) / (2 * abs(s_half))


def V_val(phi):
    _, c = dec_sin_cos(phi)
    return V0_val(phi) - c


def eval_F_and_Hess(thetas):
    """
    Evaluate F_i = sum_{j!=i} f(theta_i - theta_j) = -dPhi/dtheta_i
    and Hessian H_{ij} = d^2 Phi / (dtheta_i dtheta_j) = -dF_i / dtheta_j.
    Also returns Phi, Z = (Zx, Zy), r = |Z|.
    Precomputes half-angle sin/cos O(N) times for speed at 90-digit precision.
    """
    n = len(thetas)
    th = [Decimal(t) for t in thetas]
    sh = [Decimal(0)] * n
    ch = [Decimal(0)] * n
    s1 = [Decimal(0)] * n
    c1 = [Decimal(0)] * n
    Zx = Decimal(0)
    Zy = Decimal(0)
    for i in range(n):
        si, ci = dec_sin_cos(th[i] / 2)
        sh[i] = si
        ch[i] = ci
        # sin(th) = 2 sh ch, cos(th) = ch^2 - sh^2
        s1[i] = 2 * si * ci
        c1[i] = ci * ci - si * si
        Zx += c1[i]
        Zy += s1[i]

    F = [Decimal(0)] * n
    H = [[Decimal(0)] * n for _ in range(n)]
    Phi = Decimal(0)
    for i in range(n):
        shi, chi = sh[i], ch[i]
        for j in range(i + 1, n):
            shj, chj = sh[j], ch[j]
            # half-angle difference d = (th_i - th_j)/2
            sd = shi * chj - chi * shj
            cd = chi * chj + shi * shj
            abs_sd = abs(sd)
            s_full = 2 * sd * cd
            c_full = cd * cd - sd * sd
            abs_sd3 = abs_sd * abs_sd * abs_sd
            gv = (sd * cd) / (4 * abs_sd3)
            gpv = -(1 + cd * cd) / (8 * abs_sd3)
            fv = gv - s_full
            fpv = gpv - c_full
            F[i] += fv
            F[j] -= fv
            H[i][i] -= fpv
            H[j][j] -= fpv
            H[i][j] += fpv
            H[j][i] += fpv
            Phi += Decimal(1) / (2 * abs_sd) - c_full
    r = (Zx * Zx + Zy * Zy).sqrt()
    return F, H, Phi, (Zx, Zy), r


def solve_linear_dec(A, b):
    """Gaussian elimination with partial pivoting over Decimal."""
    m = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(M[r][col]))
        if M[piv][col] == 0:
            raise ValueError("Singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, m):
            factor = M[r][col] / pv
            for c in range(col, m + 1):
                M[r][c] -= factor * M[col][c]
    x = [Decimal(0)] * m
    for r in range(m - 1, -1, -1):
        s = M[r][m]
        for c in range(r + 1, m):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def det_dec(A):
    """Determinant over Decimal via partial-pivoting elimination."""
    m = len(A)
    M = [row[:] for row in A]
    sign = Decimal(1)
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(M[r][col]))
        if M[piv][col] == 0:
            return Decimal(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        pv = M[col][col]
        for r in range(col + 1, m):
            factor = M[r][col] / pv
            for c in range(col, m):
                M[r][c] -= factor * M[col][c]
    det = sign
    for i in range(m):
        det *= M[i][i]
    return det


def newton_refine(thetas_init, max_iter=30, tol=Decimal('1e-75')):
    """Refine equilibrium fixing theta_0 = thetas_init[0] using exact Decimal Newton."""
    th = [Decimal(str(t)) if not isinstance(t, Decimal) else t for t in thetas_init]
    n = len(th)
    for it in range(max_iter):
        F, H, Phi, Z, r = eval_F_and_Hess(th)
        res = max(abs(v) for v in F)
        if res < tol:
            break
        # dF_i / dtheta_j = -H_{ij}, so H_red * dtheta = F_red
        H_red = [[H[i][j] for j in range(1, n)] for i in range(1, n)]
        F_red = [F[i] for i in range(1, n)]
        step = solve_linear_dec(H_red, F_red)
        # Damping if step is huge
        max_step = max(abs(s) for s in step)
        scale = Decimal(1)
        if max_step > Decimal('0.2'):
            scale = Decimal('0.2') / max_step
        for i in range(1, n):
            th[i] += scale * step[i - 1]
    F, H, Phi, Z, r = eval_F_and_Hess(th)
    H_red = [[H[i][j] for j in range(1, n)] for i in range(1, n)]
    det_H_red = det_dec(H_red)
    # Normalize angles mod 2*pi, sorted relative to theta_0
    return {
        "thetas": th,
        "max_abs_F": max(abs(v) for v in F),
        "Phi": Phi,
        "Z": Z,
        "r": r,
        "det_H_red": det_H_red,
    }


def rotate_to_positive_Z(thetas):
    """Rotate angles so Z = sum exp(i theta_j) lies on the positive real axis."""
    th = [Decimal(t) for t in thetas]
    Zx = sum(dec_sin_cos(t)[1] for t in th)
    Zy = sum(dec_sin_cos(t)[0] for t in th)
    psi = dec_atan2(Zy, Zx)
    out = []
    for t in th:
        v = (t - psi) % TWO_PI
        if v > PI:
            v -= TWO_PI
        out.append(v)
    out.sort()
    return out


def check_reflection_symmetry(thetas, tol=Decimal('1e-50')):
    """
    Check if a configuration on S^1 has a reflection symmetry axis.
    For r > 0, the unique possible symmetry axis passes through Z (so after
    rotating Z to +x, the set {-theta_i} must match {theta_i} mod 2*pi).
    Returns (is_sym, max_asym_err).
    """
    th = rotate_to_positive_Z(thetas)
    n = len(th)
    # Compare sorted th with sorted (-t normalized to (-pi, pi])
    neg = []
    for t in th:
        v = (-t) % TWO_PI
        if v > PI:
            v -= TWO_PI
        neg.append(v)
    neg.sort()
    # Handle boundary +/- pi carefully via circular distance
    def circ_dist(a, b):
        d = abs(a - b) % TWO_PI
        return min(d, TWO_PI - d)
    # Best circular shift between th and neg
    best = Decimal('10')
    for shift in range(n):
        err = max(circ_dist(th[i], neg[(i + shift) % n]) for i in range(n))
        if err < best:
            best = err
    return (best < tol, best)


def lift_to_full_2d_cc(thetas_eq, eps_str='1e-6', max_iter=20):
    """
    Verify lifting of a limiting equilibrium theta* to a genuine full 2D
    (1+N)-body central configuration with m_0 = 1, m_1=...=m_N = eps, lambda = 1.

    Uses polar coordinates q_i = (1 + eps*rho_i)*(cos theta_i, sin theta_i),
    fixing theta_0 = thetas_eq[0], q_0 = -eps * sum q_i, and solving the exact
    2N-1 nonlinear equations (N radial + N-1 tangential) via Decimal Newton,
    then verifying ALL 2N+2 components (including q_0 and body 0 tangential)
    vanish to < 1e-70!
    """
    eps = Decimal(eps_str)
    th = [Decimal(t) for t in thetas_eq]
    n = len(th)
    # Compute O(eps) initial guess for rho_i
    u = [dec_sin_cos(t) for t in th]  # (sin, cos) -> note u_i = (c, s)
    ux = [c for s, c in u]
    uy = [s for s, c in u]
    Zx = sum(ux)
    Zy = sum(uy)
    rho = [Decimal(0)] * n
    for i in range(n):
        s_inv = Decimal(0)
        for j in range(n):
            if j == i:
                continue
            dx = ux[j] - ux[i]
            dy = uy[j] - uy[i]
            dist = (dx * dx + dy * dy).sqrt()
            s_inv += Decimal(1) / dist
        rho[i] = (-2 * (ux[i] * Zx + uy[i] * Zy) + s_inv / 2) / 3

    def eval_full_residual(rho_vec, th_vec):
        # Compute q_i, q_0, and full E_i = q_i + (q_0-q_i)/|q_0-q_i|^3 + eps*sum_{j!=i} (q_j-q_i)/|q_j-q_i|^3
        qx = []
        qy = []
        ux_l = []
        uy_l = []
        for i in range(n):
            si, ci = dec_sin_cos(th_vec[i])
            ux_l.append(ci)
            uy_l.append(si)
            ri = 1 + eps * rho_vec[i]
            qx.append(ri * ci)
            qy.append(ri * si)
        q0x = -eps * sum(qx)
        q0y = -eps * sum(qy)
        Ex = [Decimal(0)] * n
        Ey = [Decimal(0)] * n
        for i in range(n):
            dx0 = q0x - qx[i]
            dy0 = q0y - qy[i]
            d0_2 = dx0 * dx0 + dy0 * dy0
            d0_3 = d0_2 * d0_2.sqrt()
            fx = qx[i] + dx0 / d0_3
            fy = qy[i] + dy0 / d0_3
            for j in range(n):
                if j == i:
                    continue
                dx = qx[j] - qx[i]
                dy = qy[j] - qy[i]
                d2 = dx * dx + dy * dy
                d3 = d2 * d2.sqrt()
                fx += eps * dx / d3
                fy += eps * dy / d3
            Ex[i] = fx
            Ey[i] = fy
        # Project onto radial u_i = (ci, si) and tangent t_i = (-si, ci), divided by eps
        G = []
        for i in range(n):
            G.append((Ex[i] * ux_l[i] + Ey[i] * uy_l[i]) / eps)
        for i in range(1, n):
            G.append((-Ex[i] * uy_l[i] + Ey[i] * ux_l[i]) / eps)
        # Also compute q_0 equation residual
        E0x = q0x
        E0y = q0y
        for i in range(n):
            dx = qx[i] - q0x
            dy = qy[i] - q0y
            d2 = dx * dx + dy * dy
            d3 = d2 * d2.sqrt()
            E0x += eps * dx / d3
            E0y += eps * dy / d3
        max_E_all = max(
            [abs(v) for v in Ex] + [abs(v) for v in Ey] + [abs(E0x), abs(E0y)]
        )
        return G, max_E_all, (q0x, q0y, qx, qy)

    # Solve via Newton using central finite-difference Jacobian (fast & exact to ~40+ digits, or analytical?
    # Wait: let's use exact analytical Jacobian of the full 2D forces for 80-digit accuracy!)
    def eval_full_G_and_J(rho_vec, th_vec):
        qx = []
        qy = []
        ux_l = []
        uy_l = []
        tx_l = []
        ty_l = []
        rad_l = []
        for i in range(n):
            si, ci = dec_sin_cos(th_vec[i])
            ux_l.append(ci)
            uy_l.append(si)
            tx_l.append(-si)
            ty_l.append(ci)
            ri = 1 + eps * rho_vec[i]
            rad_l.append(ri)
            qx.append(ri * ci)
            qy.append(ri * si)
        q0x = -eps * sum(qx)
        q0y = -eps * sum(qy)
        # Helper for force derivative: d/dv (v/|v|^3) = (I - 3 vv^T/|v|^2) / |v|^3
        def force_and_mat(dx, dy):
            d2 = dx * dx + dy * dy
            d = d2.sqrt()
            d3 = d2 * d
            d5 = d3 * d2
            fx = dx / d3
            fy = dy / d3
            mxx = (d2 - 3 * dx * dx) / d5
            mxy = (-3 * dx * dy) / d5
            myy = (d2 - 3 * dy * dy) / d5
            return fx, fy, mxx, mxy, myy

        Ex = [Decimal(0)] * n
        Ey = [Decimal(0)] * n
        # dE_i / dq_k (2x2 matrix for each i, k)
        dEx_dqx = [[Decimal(0)] * n for _ in range(n)]
        dEx_dqy = [[Decimal(0)] * n for _ in range(n)]
        dEy_dqx = [[Decimal(0)] * n for _ in range(n)]
        dEy_dqy = [[Decimal(0)] * n for _ in range(n)]

        for i in range(n):
            # q_i term
            Ex[i] += qx[i]
            Ey[i] += qy[i]
            dEx_dqx[i][i] += 1
            dEy_dqy[i][i] += 1
            # (q_0 - q_i) / |q_0 - q_i|^3, where dq_0/dq_k = -eps * I
            fx, fy, mxx, mxy, myy = force_and_mat(q0x - qx[i], q0y - qy[i])
            Ex[i] += fx
            Ey[i] += fy
            # contribution from -q_i
            dEx_dqx[i][i] -= mxx
            dEx_dqy[i][i] -= mxy
            dEy_dqx[i][i] -= mxy
            dEy_dqy[i][i] -= myy
            # contribution from q_0 = -eps sum_k q_k
            for k in range(n):
                dEx_dqx[i][k] -= eps * mxx
                dEx_dqy[i][k] -= eps * mxy
                dEy_dqx[i][k] -= eps * mxy
                dEy_dqy[i][k] -= eps * myy
            # pairwise terms eps * (q_j - q_i)/|q_j - q_i|^3
            for j in range(n):
                if j == i:
                    continue
                fx, fy, mxx, mxy, myy = force_and_mat(qx[j] - qx[i], qy[j] - qy[i])
                Ex[i] += eps * fx
                Ey[i] += eps * fy
                dEx_dqx[i][j] += eps * mxx
                dEx_dqy[i][j] += eps * mxy
                dEy_dqx[i][j] += eps * mxy
                dEy_dqy[i][j] += eps * myy
                dEx_dqx[i][i] -= eps * mxx
                dEx_dqy[i][i] -= eps * mxy
                dEy_dqx[i][i] -= eps * mxy
                dEy_dqy[i][i] -= eps * myy

        # dq_k / drho_k = eps * u_k, dq_k / dtheta_k = rad_k * t_k
        m = 2 * n - 1
        G = [Decimal(0)] * m
        J = [[Decimal(0)] * m for _ in range(m)]
        for i in range(n):
            G[i] = (Ex[i] * ux_l[i] + Ey[i] * uy_l[i]) / eps
            for k in range(n):
                # d/drho_k
                dEx = dEx_dqx[i][k] * (eps * ux_l[k]) + dEx_dqy[i][k] * (eps * uy_l[k])
                dEy = dEy_dqx[i][k] * (eps * ux_l[k]) + dEy_dqy[i][k] * (eps * uy_l[k])
                J[i][k] = (dEx * ux_l[i] + dEy * uy_l[i]) / eps
            for k in range(1, n):
                # d/dtheta_k
                dEx = dEx_dqx[i][k] * (rad_l[k] * tx_l[k]) + dEx_dqy[i][k] * (rad_l[k] * ty_l[k])
                dEy = dEy_dqx[i][k] * (rad_l[k] * tx_l[k]) + dEy_dqy[i][k] * (rad_l[k] * ty_l[k])
                val = (dEx * ux_l[i] + dEy * uy_l[i]) / eps
                if k == i:
                    # du_i / dtheta_i = t_i
                    val += (Ex[i] * tx_l[i] + Ey[i] * ty_l[i]) / eps
                J[i][n + k - 1] = val

        for i in range(1, n):
            row = n + i - 1
            G[row] = (Ex[i] * tx_l[i] + Ey[i] * ty_l[i]) / eps
            for k in range(n):
                dEx = dEx_dqx[i][k] * (eps * ux_l[k]) + dEx_dqy[i][k] * (eps * uy_l[k])
                dEy = dEy_dqx[i][k] * (eps * ux_l[k]) + dEy_dqy[i][k] * (eps * uy_l[k])
                J[row][k] = (dEx * tx_l[i] + dEy * ty_l[i]) / eps
            for k in range(1, n):
                dEx = dEx_dqx[i][k] * (rad_l[k] * tx_l[k]) + dEx_dqy[i][k] * (rad_l[k] * ty_l[k])
                dEy = dEy_dqx[i][k] * (rad_l[k] * tx_l[k]) + dEy_dqy[i][k] * (rad_l[k] * ty_l[k])
                val = (dEx * tx_l[i] + dEy * ty_l[i]) / eps
                if k == i:
                    # dt_i / dtheta_i = -u_i
                    val += (-Ex[i] * ux_l[i] - Ey[i] * uy_l[i]) / eps
                J[row][n + k - 1] = val

        return G, J

    for it in range(max_iter):
        G, J = eval_full_G_and_J(rho, th)
        res = max(abs(v) for v in G)
        if res < Decimal('1e-72'):
            break
        neg_G = [-v for v in G]
        step = solve_linear_dec(J, neg_G)
        for i in range(n):
            rho[i] += step[i]
        for i in range(1, n):
            th[i] += step[n + i - 1]

    G, max_E_all, coords = eval_full_residual(rho, th)
    return {
        "eps": eps,
        "rho": rho,
        "thetas": th,
        "max_G": max(abs(v) for v in G),
        "max_full_2d_E": max_E_all,
        "max_angle_shift": max(abs(th[i] - Decimal(thetas_eq[i])) for i in range(n)),
    }


def self_test():
    print("=== Step 0 Verification of Problem 14 Exact Equations & Lifting ===")
    # 1. Check regular N-gons for N = 3..10
    for n in [3, 4, 5, 6, 7, 8, 9, 10]:
        th = [TWO_PI * i / n for i in range(n)]
        F, H, Phi, Z, r = eval_F_and_Hess(th)
        H_red = [[H[i][j] for j in range(1, n)] for i in range(1, n)]
        d = det_dec(H_red)
        print(f"Regular N={n:2d}: max|F|={max(abs(v) for v in F):.2e}, r={r:.2e}, det(H_red)={d:.6e}")

    # 2. Check Salo-Yoder non-regular symmetric solutions for N = 3..8 and lift them!
    # Type I (single arc around theta=0, local minimum of Phi): start from uniform arc in [-a, a]
    print("\n--- Non-regular Salo-Yoder equilibria (80-digit Newton + eps=1e-6 full 2D lift) ---")
    test_seeds = {
        3: [
            ("arc3", [-0.6, 0.0, 0.6]),
            ("2+1_opp", [-0.4, 0.4, math.pi]),
        ],
        4: [
            ("arc4", [-0.9, -0.3, 0.3, 0.9]),
            ("3+1_opp", [-0.7, 0.0, 0.7, math.pi]),
        ],
        5: [
            ("arc5", [-1.2, -0.6, 0.0, 0.6, 1.2]),
        ],
        6: [
            ("arc6", [-1.5, -0.9, -0.3, 0.3, 0.9, 1.5]),
        ],
        7: [
            ("arc7", [-1.7, -1.1, -0.55, 0.0, 0.55, 1.1, 1.7]),
        ],
        8: [
            ("arc8", [-1.9, -1.35, -0.8, -0.25, 0.25, 0.8, 1.35, 1.9]),
        ],
    }
    for n, seeds in test_seeds.items():
        for label, seed in seeds:
            res = newton_refine(seed, max_iter=40)
            is_sym, asym_err = check_reflection_symmetry(res["thetas"])
            lift = lift_to_full_2d_cc(res["thetas"], eps_str='1e-6')
            th_rot = rotate_to_positive_Z(res["thetas"])
            gaps = [th_rot[i + 1] - th_rot[i] for i in range(n - 1)] + [TWO_PI - (th_rot[-1] - th_rot[0])]
            print(
                f"N={n} [{label:8s}]: max|F|={res['max_abs_F']:.2e}, r={float(res['r']):.10f}, "
                f"detH={float(res['det_H_red']):.4e}, sym={is_sym} ({asym_err:.1e}), "
                f"dmin={float(min(gaps)):.6f}, dmax={float(max(gaps)):.6f}, "
                f"lift(1e-6) max|E|={lift['max_full_2d_E']:.2e}"
            )


if __name__ == "__main__":
    self_test()
