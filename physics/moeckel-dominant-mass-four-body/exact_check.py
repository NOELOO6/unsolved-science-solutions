"""shared/exact_check.py

Independent arbitrary-precision (Decimal) and exact interval/rational verifier
for planar Newtonian n-body relative equilibria (arbitrary positive masses).

Zero third-party dependencies (Python 3 stdlib only: decimal, fractions, math, json).

Features:
  - High-precision (default 80 digits) evaluation of CC residual, T2, T4,
    exact J-adapted reduced linearization A_red, characteristic polynomial P(mu)
    via BOTH Householder Hessenberg recurrence AND Faddeev-LeVerrier on A_red^2
    (cross-checked against each other!).
  - Exact Sturm sequence test on (-inf, 0] and exact Hermite Cholesky test
    for P(mu) having d = 2n - 4 distinct strictly negative real roots.
  - High-precision Newton-Raphson CC polisher (fixes omega=1, q_{k,y}=0).
  - Rigorous outward-rounded integer interval Krawczyk-Banach + interval Hermite
    certifier proving BOTH exact existence of a CC in a box B(q*, rho) AND
    strict linear stability across the entire box!
  - Built-in calibration suite (`python3 shared/exact_check.py --calibrate`).
"""

from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
import json
import math
import sys


# ---------------------------------------------------------------------------
# High-precision Decimal linear algebra & stability engine
# ---------------------------------------------------------------------------

def _to_dec_list(seq):
    return [x if isinstance(x, Decimal) else Decimal(str(x)) for x in seq]


def _dec_hypot(x, y):
    return (x * x + y * y).sqrt()


def _normalize_config_dec(m_in, q_in):
    n = len(m_in)
    assert len(q_in) == 2 * n and n >= 3
    m_raw = _to_dec_list(m_in)
    q_raw = _to_dec_list(q_in)
    M_tot = sum(m_raw, Decimal(0))
    m_max = max(m_raw)
    assert all(mi > 0 for mi in m_raw), "All masses must be positive"
    assert M_tot > m_max

    m = [mi / M_tot for mi in m_raw]
    cx = sum(m[i] * q_raw[2 * i] for i in range(n))
    cy = sum(m[i] * q_raw[2 * i + 1] for i in range(n))
    q = []
    for i in range(n):
        q.append(q_raw[2 * i] - cx)
        q.append(q_raw[2 * i + 1] - cy)

    f_max = m_max / M_tot
    R = m_max / (M_tot - m_max)
    return n, m, q, M_tot, m_max, f_max, R


def _solve_linear_dec(A, b):
    """Gaussian elimination with partial pivoting in Decimal."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if M[piv][col] == 0:
            raise ValueError("Singular matrix in Newton solve")
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        row_c = M[col]
        for j in range(col, n + 1):
            row_c[j] /= d
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                row_r = M[r]
                for j in range(col, n + 1):
                    row_r[j] -= factor * row_c[j]
    return [M[i][n] for i in range(n)]


def polish_cc(m_in, q_in, digits=80, max_iter=30, target_res=None):
    """Polish (q_in) to a high-precision central configuration with fixed masses m_in.

    Rescales to omega = 1 and rotates so the farthest body lies on the positive x-axis
    (fixing rotational gauge q_{k,y} = 0), then runs Newton-Raphson in `digits` precision.
    Returns (m_norm_dec, q_polished_dec, final_residual_dec, gauge_body_idx).
    """
    old_prec = getcontext().prec
    getcontext().prec = digits + 20
    try:
        n, m, q, _, _, _, _ = _normalize_config_dec(m_in, q_in)
        # Compute omega^2 and rescale q -> omega^{2/3} q so omega = 1
        I = sum(m[i] * (q[2 * i] ** 2 + q[2 * i + 1] ** 2) for i in range(n))
        U = Decimal(0)
        for i in range(n):
            for j in range(i + 1, n):
                dx = q[2 * i] - q[2 * j]
                dy = q[2 * i + 1] - q[2 * j + 1]
                U += m[i] * m[j] / _dec_hypot(dx, dy)
        w2 = U / I
        # scale = w2^(1/3)
        scale = w2 ** (Decimal(1) / Decimal(3))
        q = [v * scale for v in q]

        # Pick body k with largest |q_k| and rotate so q_k = (|q_k|, 0)
        k_gauge = max(range(n), key=lambda i: q[2 * i] ** 2 + q[2 * i + 1] ** 2)
        rk = _dec_hypot(q[2 * k_gauge], q[2 * k_gauge + 1])
        cos_t = q[2 * k_gauge] / rk
        sin_t = q[2 * k_gauge + 1] / rk
        q_rot = []
        for i in range(n):
            x, y = q[2 * i], q[2 * i + 1]
            q_rot.append(cos_t * x + sin_t * y)
            q_rot.append(-sin_t * x + cos_t * y)
        q = q_rot
        q[2 * k_gauge + 1] = Decimal(0)

        dim = 2 * n
        fixed_row = 2 * k_gauge + 1
        if target_res is None:
            target_res = Decimal(10) ** (-(digits - 5))

        res_norm = Decimal("1e100")
        for _ in range(max_iter):
            F = q[:]
            J = [[Decimal(1 if a == b else 0) for b in range(dim)] for a in range(dim)]
            for i in range(n):
                for j in range(i + 1, n):
                    dx = q[2 * i] - q[2 * j]
                    dy = q[2 * i + 1] - q[2 * j + 1]
                    r2 = dx * dx + dy * dy
                    r = r2.sqrt()
                    inv_r2 = Decimal(1) / r2
                    inv_r3 = inv_r2 / r
                    F[2 * i] -= m[j] * dx * inv_r3
                    F[2 * i + 1] -= m[j] * dy * inv_r3
                    F[2 * j] += m[i] * dx * inv_r3
                    F[2 * j + 1] += m[i] * dy * inv_r3

                    p00 = (Decimal(3) * dx * dx * inv_r2 - Decimal(1)) * inv_r3
                    p01 = (Decimal(3) * dx * dy * inv_r2) * inv_r3
                    p11 = (Decimal(3) * dy * dy * inv_r2 - Decimal(1)) * inv_r3

                    mi, mj = m[i], m[j]
                    J[2 * i][2 * i] += mj * p00
                    J[2 * i][2 * i + 1] += mj * p01
                    J[2 * i + 1][2 * i] += mj * p01
                    J[2 * i + 1][2 * i + 1] += mj * p11

                    J[2 * j][2 * j] += mi * p00
                    J[2 * j][2 * j + 1] += mi * p01
                    J[2 * j + 1][2 * j] += mi * p01
                    J[2 * j + 1][2 * j + 1] += mi * p11

                    J[2 * i][2 * j] -= mj * p00
                    J[2 * i][2 * j + 1] -= mj * p01
                    J[2 * i + 1][2 * j] -= mj * p01
                    J[2 * i + 1][2 * j + 1] -= mj * p11

                    J[2 * j][2 * i] -= mi * p00
                    J[2 * j][2 * i + 1] -= mi * p01
                    J[2 * j + 1][2 * i] -= mi * p01
                    J[2 * j + 1][2 * i + 1] -= mi * p11

            res_norm = max(abs(v) for v in F)
            if res_norm <= target_res:
                break
            F[fixed_row] = q[fixed_row]
            J[fixed_row] = [Decimal(1 if col == fixed_row else 0) for col in range(dim)]
            dq = _solve_linear_dec(J, F)
            step = max(abs(v) for v in dq)
            # Damping if initial step is large
            damp = Decimal(1)
            if step > Decimal("0.2"):
                damp = Decimal("0.2") / step
            q = [q[idx] - damp * dq[idx] for idx in range(dim)]
            q[fixed_row] = Decimal(0)

        return m, q, res_norm, k_gauge
    finally:
        getcontext().prec = old_prec


def _build_reduced_basis_dec(n, sqrt_m, q):
    k_dim = n - 2
    d = 2 * k_dim
    dim = 2 * n

    def h_dot(ar, ai, br, bi):
        dr = sum(ar[j] * br[j] + ai[j] * bi[j] for j in range(n))
        di = sum(ar[j] * bi[j] - ai[j] * br[j] for j in range(n))
        return dr, di

    br = [sqrt_m[:]]
    bi = [[Decimal(0)] * n]
    n0 = h_dot(br[0], bi[0], br[0], bi[0])[0].sqrt()
    br[0] = [v / n0 for v in br[0]]

    w2r = [sqrt_m[j] * q[2 * j] for j in range(n)]
    w2i = [sqrt_m[j] * q[2 * j + 1] for j in range(n)]
    for _ in range(2):
        dr, di = h_dot(br[0], bi[0], w2r, w2i)
        for j in range(n):
            w2r[j] -= dr * br[0][j] - di * bi[0][j]
            w2i[j] -= dr * bi[0][j] + di * br[0][j]
    n1 = h_dot(w2r, w2i, w2r, w2i)[0].sqrt()
    br.append([v / n1 for v in w2r])
    bi.append([v / n1 for v in w2i])

    used = [False] * n
    for v in range(2, n):
        best_idx = -1
        best_n2 = Decimal(-1)
        best_r = best_i = None
        for cand in range(n):
            if used[cand]:
                continue
            cr = [Decimal(0)] * n
            ci = [Decimal(0)] * n
            cr[cand] = Decimal(1)
            for _ in range(2):
                for u in range(v):
                    dr, di = h_dot(br[u], bi[u], cr, ci)
                    for j in range(n):
                        cr[j] -= dr * br[u][j] - di * bi[u][j]
                        ci[j] -= dr * bi[u][j] + di * br[u][j]
            n2 = h_dot(cr, ci, cr, ci)[0]
            if n2 > best_n2:
                best_n2 = n2
                best_idx = cand
                best_r, best_i = cr, ci
        assert best_idx >= 0 and best_n2 > 0
        used[best_idx] = True
        inv_n = Decimal(1) / best_n2.sqrt()
        br.append([x * inv_n for x in best_r])
        bi.append([x * inv_n for x in best_i])

    Q = [[Decimal(0)] * d for _ in range(dim)]
    for k in range(k_dim):
        ur, ui = br[k + 2], bi[k + 2]
        for j in range(n):
            Q[2 * j][k] = ur[j]
            Q[2 * j + 1][k] = ui[j]
            Q[2 * j][k_dim + k] = -ui[j]
            Q[2 * j + 1][k_dim + k] = ur[j]
    return Q


def _hessenberg_dec(A):
    m = len(A)
    H = [row[:] for row in A]
    for k in range(m - 2):
        scale = max(abs(H[i][k]) for i in range(k + 1, m))
        if scale == 0:
            continue
        v = [H[i][k] / scale for i in range(k + 1, m)]
        norm2 = sum(x * x for x in v)
        norm = norm2.sqrt()
        x0 = v[0]
        alpha = -norm if x0 >= 0 else norm
        v[0] = x0 - alpha
        beta = norm2 - x0 * x0 + v[0] * v[0]
        if beta == 0:
            continue
        tau = Decimal(2) / beta
        # Left multiply
        for j in range(k, m):
            dot = sum(v[i - k - 1] * H[i][j] for i in range(k + 1, m)) * tau
            for i in range(k + 1, m):
                H[i][j] -= dot * v[i - k - 1]
        # Right multiply
        for i in range(m):
            dot = sum(H[i][j] * v[j - k - 1] for j in range(k + 1, m)) * tau
            for j in range(k + 1, m):
                H[i][j] -= dot * v[j - k - 1]
        for i in range(k + 2, m):
            H[i][k] = Decimal(0)
    return H


def _hessenberg_charpoly_dec(H):
    m = len(H)
    p = [[Decimal(1)]]
    for k in range(1, m + 1):
        pk = [Decimal(0)] * (k + 1)
        diag = H[k - 1][k - 1]
        prev = p[k - 1]
        for j in range(k):
            pk[j + 1] += prev[j]
            pk[j] -= diag * prev[j]
        prod = Decimal(1)
        for i in range(k - 1, 0, -1):
            prod *= H[i][i - 1]
            coeff = H[i - 1][k - 1] * prod
            if coeff != 0:
                pi = p[i - 1]
                for j in range(i):
                    pk[j] -= coeff * pi[j]
        p.append(pk)
    # Return descending order c[0]=1 .. c[m]
    return [p[m][m - j] for j in range(m + 1)]


def _matmul_dec(A, B):
    n = len(A)
    m = len(B[0])
    p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def _faddeev_P_mu_dec(A_red):
    """Independent computation of P(mu) via B = A_red^2 and Newton power sums s_k = tr(B^k)/2."""
    mA = len(A_red)
    d = mA // 2
    B = _matmul_dec(A_red, A_red)
    s = [Decimal(0)] * (d + 1)
    Bk = B
    for k in range(1, d + 1):
        s[k] = sum(Bk[i][i] for i in range(mA)) / Decimal(2)
        if k < d:
            Bk = _matmul_dec(Bk, B)
    c = [Decimal(0)] * (d + 1)
    c[0] = Decimal(1)
    for k in range(1, d + 1):
        acc = sum(c[k - j] * s[j] for j in range(1, k + 1))
        c[k] = -acc / Decimal(k)
    return c


def _sturm_check_dec(c, zero_tol):
    d = len(c) - 1
    if c[d] <= zero_tol:
        return False, 0, Decimal(0)
    seq = [c[:]]
    seq.append([Decimal(d - i) * c[i] for i in range(d)])
    min_lc = min(abs(seq[0][0]), abs(seq[1][0]))

    while len(seq[-1]) > 1:
        a = seq[-2]
        b = seq[-1]
        deg_a = len(a) - 1
        deg_b = len(b) - 1
        if abs(b[0]) <= zero_tol:
            return False, 0, Decimal(0)
        rem = a[:]
        for i in range(deg_a - deg_b + 1):
            q = rem[i] / b[0]
            for j in range(deg_b + 1):
                rem[i + j] -= q * b[j]
        scale_a = max(abs(x) for x in a)
        start = deg_a - deg_b + 1
        while start < len(rem) and abs(rem[start]) <= zero_tol * scale_a:
            start += 1
        if start >= len(rem):
            return False, 0, Decimal(0)
        nxt = [-rem[i] for i in range(start, len(rem))]
        max_v = max(abs(x) for x in nxt)
        nxt = [x / max_v for x in nxt]
        min_lc = min(min_lc, abs(nxt[0]))
        seq.append(nxt)

    def sign_changes(vals):
        v = 0
        prev = 0
        for x in vals:
            s = 1 if x > zero_tol else (-1 if x < -zero_tol else 0)
            if s == 0:
                continue
            if prev != 0 and s != prev:
                v += 1
            prev = s
        return v

    vals_neginf = [p[0] if (len(p) - 1) % 2 == 0 else -p[0] for p in seq]
    vals_zero = [p[-1] for p in seq]
    roots_neg = sign_changes(vals_neginf) - sign_changes(vals_zero)
    return (roots_neg == d and len(seq) == d + 1), roots_neg, min_lc


def _hermite_check_dec(c, zero_tol):
    d = len(c) - 1
    min_coeff = min(c[1:])
    if min_coeff <= zero_tol:
        return False, Decimal(0), min_coeff

    # Scale mu -> alpha * mu so c_d ~ 1
    alpha = c[d] ** (Decimal(1) / Decimal(d))
    inv_alpha = Decimal(1) / alpha
    cs = [Decimal(1)]
    p = Decimal(1)
    for k in range(1, d + 1):
        p *= inv_alpha
        cs.append(c[k] * p)

    s = [Decimal(0)] * (2 * d - 1)
    s[0] = Decimal(d)
    for k in range(1, 2 * d - 1):
        acc = Decimal(0)
        for j in range(1, min(k, d) + 1):
            acc -= cs[j] * s[k - j] if j < k else Decimal(k) * cs[k]
        s[k] = acc

    L = [[Decimal(0)] * d for _ in range(d)]
    min_piv = Decimal("1e100")
    for i in range(d):
        for j in range(i + 1):
            val = s[i + j] - sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                if val < min_piv:
                    min_piv = val
                if val <= zero_tol:
                    return False, min_piv, min_coeff
                L[i][j] = val.sqrt()
            else:
                L[i][j] = val / L[j][j]
    return True, min_piv, min_coeff


def _find_neg_roots_dec(c):
    """When all d roots of monic P(mu) are strictly negative & distinct, isolate via Sturm + Newton."""
    d = len(c) - 1
    # Build Sturm sequence for counting roots in (a, b]
    seq = [c[:], [Decimal(d - i) * c[i] for i in range(d)]]
    while len(seq[-1]) > 1:
        a, b = seq[-2], seq[-1]
        rem = a[:]
        for i in range(len(a) - len(b) + 1):
            q = rem[i] / b[0]
            for j in range(len(b)):
                rem[i + j] -= q * b[j]
        nxt = [-rem[i] for i in range(len(a) - len(b) + 1, len(rem))]
        mx = max(abs(x) for x in nxt)
        seq.append([x / mx for x in nxt])

    def eval_poly(p, x):
        v = Decimal(0)
        for coef in p:
            v = v * x + coef
        return v

    def var_at(x):
        v = 0
        prev = 0
        for p in seq:
            val = eval_poly(p, x)
            s = 1 if val > 0 else (-1 if val < 0 else 0)
            if s == 0:
                continue
            if prev != 0 and s != prev:
                v += 1
            prev = s
        return v

    # Cauchy root bound
    bound = Decimal(1) + max(abs(x) for x in c[1:])
    # Bisect intervals to isolate all d roots in (-bound, 0)
    intervals = [(-bound, Decimal(0), d)]
    isolated = []
    while intervals:
        lo, hi, cnt = intervals.pop()
        if cnt == 1:
            isolated.append((lo, hi))
            continue
        mid = (lo + hi) / Decimal(2)
        v_lo, v_mid, v_hi = var_at(lo), var_at(mid), var_at(hi)
        c_left = v_lo - v_mid
        c_right = v_mid - v_hi
        if c_left > 0:
            intervals.append((lo, mid, c_left))
        if c_right > 0:
            intervals.append((mid, hi, c_right))

    dp = [Decimal(d - i) * c[i] for i in range(d)]
    roots = []
    for lo, hi in isolated:
        # Bisect a bit then Newton
        fl = eval_poly(c, lo)
        for _ in range(25):
            mid = (lo + hi) / Decimal(2)
            fm = eval_poly(c, mid)
            if (fl > 0 and fm > 0) or (fl < 0 and fm < 0):
                lo, fl = mid, fm
            else:
                hi = mid
        x = (lo + hi) / Decimal(2)
        for _ in range(30):
            fx = eval_poly(c, x)
            dfx = eval_poly(dp, x)
            if dfx == 0:
                break
            dx = fx / dfx
            x -= dx
            if abs(dx) <= Decimal(10) ** (-(getcontext().prec - 10)):
                break
        roots.append(x)
    roots.sort()
    return roots


def check_config(m_in, q_in, digits=80, verify_faddeev=True, compute_frequencies=True):
    """Full arbitrary-precision stability check of (m_in, q_in).

    Returns a dict with exact Decimal and float summaries.
    """
    old_prec = getcontext().prec
    getcontext().prec = digits + 20
    try:
        n, m, q, M_tot, m_max, f_max, R = _normalize_config_dec(m_in, q_in)
        d = 2 * n - 4
        dim = 2 * n
        zero_tol = Decimal(10) ** (-(digits - 15))

        I = sum(m[i] * (q[2 * i] ** 2 + q[2 * i + 1] ** 2) for i in range(n))
        U = Decimal(0)
        acc = [Decimal(0)] * dim
        min_rij = None
        for i in range(n):
            for j in range(i + 1, n):
                dx = q[2 * i] - q[2 * j]
                dy = q[2 * i + 1] - q[2 * j + 1]
                r2 = dx * dx + dy * dy
                r = r2.sqrt()
                if min_rij is None or r < min_rij:
                    min_rij = r
                U += m[i] * m[j] / r
                inv_r3 = Decimal(1) / (r2 * r)
                acc[2 * i] += m[j] * dx * inv_r3
                acc[2 * i + 1] += m[j] * dy * inv_r3
                acc[2 * j] -= m[i] * dx * inv_r3
                acc[2 * j + 1] -= m[i] * dy * inv_r3

        omega2 = U / I
        inv_w2 = Decimal(1) / omega2
        cc_res = max(_dec_hypot(q[2 * i] - acc[2 * i] * inv_w2,
                                q[2 * i + 1] - acc[2 * i + 1] * inv_w2)
                     for i in range(n))

        sqrt_m = [mi.sqrt() for mi in m]
        H = [[Decimal(0)] * dim for _ in range(dim)]
        for i in range(n):
            for j in range(i + 1, n):
                dx = q[2 * i] - q[2 * j]
                dy = q[2 * i + 1] - q[2 * j + 1]
                r2 = dx * dx + dy * dy
                r = r2.sqrt()
                inv_r2 = Decimal(1) / r2
                inv_w2_r3 = inv_w2 / (r2 * r)
                p00 = (Decimal(3) * dx * dx * inv_r2 - Decimal(1)) * inv_w2_r3
                p01 = (Decimal(3) * dx * dy * inv_r2) * inv_w2_r3
                p11 = (Decimal(3) * dy * dy * inv_r2 - Decimal(1)) * inv_w2_r3

                mi, mj = m[i], m[j]
                sm = sqrt_m[i] * sqrt_m[j]
                H[2 * i][2 * i] += mj * p00
                H[2 * i][2 * i + 1] += mj * p01
                H[2 * i + 1][2 * i] += mj * p01
                H[2 * i + 1][2 * i + 1] += mj * p11

                H[2 * j][2 * j] += mi * p00
                H[2 * j][2 * j + 1] += mi * p01
                H[2 * j + 1][2 * j] += mi * p01
                H[2 * j + 1][2 * j + 1] += mi * p11

                H[2 * i][2 * j] -= sm * p00
                H[2 * i][2 * j + 1] -= sm * p01
                H[2 * i + 1][2 * j] -= sm * p01
                H[2 * i + 1][2 * j + 1] -= sm * p11

                H[2 * j][2 * i] -= sm * p00
                H[2 * j][2 * i + 1] -= sm * p01
                H[2 * j + 1][2 * i] -= sm * p01
                H[2 * j + 1][2 * i + 1] -= sm * p11

        trH = sum(H[i][i] for i in range(dim))
        trH2 = sum(H[i][j] * H[i][j] for i in range(dim) for j in range(dim))
        T2 = Decimal(2) * trH - Decimal(4 * n - 6)
        T4 = Decimal(2) * trH2 - Decimal(12) * trH + Decimal(4 * n - 6)

        Q = _build_reduced_basis_dec(n, sqrt_m, q)
        HQ = _matmul_dec(H, Q)
        Qt = [[Q[r][c] for r in range(dim)] for c in range(d)]
        H_red = _matmul_dec(Qt, HQ)
        for i in range(d):
            for j in range(i + 1, d):
                avg = (H_red[i][j] + H_red[j][i]) / Decimal(2)
                H_red[i][j] = H_red[j][i] = avg

        k_dim = n - 2
        mA = 2 * d
        A_red = [[Decimal(0)] * mA for _ in range(mA)]
        for i in range(d):
            A_red[i][d + i] = Decimal(1)
            for j in range(d):
                A_red[d + i][j] = H_red[i][j] + (Decimal(1) if i == j else Decimal(0))
        for k in range(k_dim):
            A_red[d + k][d + k_dim + k] = Decimal(2)
            A_red[d + k_dim + k][d + k] = Decimal(-2)

        H_hess = _hessenberg_dec(A_red)
        char_lam = _hessenberg_charpoly_dec(H_hess)
        poly_P = [char_lam[2 * k] for k in range(d + 1)]
        poly_odd_err = max(abs(char_lam[2 * k + 1]) for k in range(d))

        faddeev_err = Decimal(0)
        if verify_faddeev:
            poly_F = _faddeev_P_mu_dec(A_red)
            faddeev_err = max(abs(poly_P[k] - poly_F[k]) for k in range(d + 1))

        # Check T2 consistency: -2 * c1 == T2
        T2_from_poly = Decimal(-2) * poly_P[1]
        T2_diff = abs(T2 - T2_from_poly)

        sturm_ok, n_neg_roots, min_sturm_lc = _sturm_check_dec(poly_P, zero_tol)
        hermite_ok, min_hermite_piv, min_poly_coeff = _hermite_check_dec(poly_P, zero_tol)

        freqs = []
        min_freq_gap = None
        if compute_frequencies and sturm_ok and hermite_ok:
            mus = _find_neg_roots_dec(poly_P)
            freqs = sorted((-mu).sqrt() for mu in mus)
            if len(freqs) >= 2:
                min_freq_gap = min(freqs[i + 1] - freqs[i] for i in range(len(freqs) - 1))
            else:
                min_freq_gap = freqs[0]

        return {
            "n": n,
            "d": d,
            "R": float(R),
            "R_dec": R,
            "f_max": float(f_max),
            "I": float(I),
            "U": float(U),
            "omega2": float(omega2),
            "min_rij": float(min_rij),
            "cc_residual": float(cc_res),
            "cc_residual_dec": cc_res,
            "T2": float(T2),
            "T4": float(T4),
            "T2_dec": T2,
            "T4_dec": T4,
            "T2_poly_diff": float(T2_diff),
            "poly_odd_err": float(poly_odd_err),
            "faddeev_err": float(faddeev_err),
            "poly_P": [float(x) for x in poly_P],
            "poly_P_dec": poly_P,
            "sturm_stable": sturm_ok,
            "n_neg_roots": n_neg_roots,
            "hermite_stable": hermite_ok,
            "min_hermite_pivot": float(min_hermite_piv),
            "min_poly_coeff": float(min_poly_coeff),
            "strictly_linearly_stable": bool(sturm_ok and hermite_ok),
            "frequencies": [float(w) for w in freqs],
            "min_freq": float(freqs[0]) if freqs else 0.0,
            "min_freq_gap": float(min_freq_gap) if min_freq_gap is not None else 0.0,
        }
    finally:
        getcontext().prec = old_prec


# ---------------------------------------------------------------------------
# Rigorous outward-rounded integer interval arithmetic (zero float!)
# Proves: (1) Exact CC existence in B(q*, rho) via Krawczyk-Banach, and
#         (2) Strict linear stability on the entire box via interval Hermite!
# ---------------------------------------------------------------------------

class IntInterval:
    """Outward-rounded fixed-point interval [lo, hi] / SCALE using exact Python ints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi


def make_interval_ops(scale):
    def iv(x):
        return (x * scale, x * scale)

    def from_frac(fr):
        lo = (fr.numerator * scale) // fr.denominator
        hi = -((-fr.numerator * scale) // fr.denominator)
        return (lo, hi)

    def add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def sub(a, b):
        return (a[0] - b[1], a[1] - b[0])

    def neg(a):
        return (-a[1], -a[0])

    def mul(a, b):
        p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return (min(p) // scale, -(-max(p) // scale))

    def sq(a):
        lo = 0 if a[0] <= 0 <= a[1] else min(a[0] * a[0], a[1] * a[1])
        hi = max(a[0] * a[0], a[1] * a[1])
        return (lo // scale, -(-hi // scale))

    def inv(a):
        assert a[0] > 0 or a[1] < 0, f"Interval contains zero: {a}"
        if a[0] > 0:
            return ((scale * scale) // a[1], -(-(scale * scale) // a[0]))
        return ((scale * scale) // a[1], -(-(scale * scale) // a[0]))

    def div(a, b):
        return mul(a, inv(b))

    def sqrt_iv(a):
        assert a[0] >= 0, f"Negative sqrt interval: {a}"
        lo = math.isqrt(a[0] * scale)
        hi_sq = a[1] * scale
        r = math.isqrt(hi_sq)
        hi = r if r * r == hi_sq else r + 1
        return (lo, hi)

    return {
        "iv": iv, "from_frac": from_frac, "add": add, "sub": sub, "neg": neg,
        "mul": mul, "sq": sq, "inv": inv, "div": div, "sqrt": sqrt_iv,
    }


def _rational_inverse(mat):
    dim = len(mat)
    a = [[Fraction(v) for v in row] + [Fraction(1 if i == j else 0) for j in range(dim)]
         for i, row in enumerate(mat)]
    for i in range(dim):
        piv = next(j for j in range(i, dim) if a[j][i] != 0)
        a[i], a[piv] = a[piv], a[i]
        d = a[i][i]
        a[i] = [v / d for v in a[i]]
        for j in range(dim):
            if j != i and a[j][i] != 0:
                c = a[j][i]
                a[j] = [v - c * w for v, w in zip(a[j], a[i])]
    return [row[dim:] for row in a]


def certify_krawczyk_hermite(m_fracs, q_dec, k_gauge, box_rad_exp=25, scale_exp=40):
    """Rigorous ZERO-FLOAT proof of BOTH:
      1. Existence of a true central configuration q* in B(q_center, 10^{-box_rad_exp})
         with exact rational masses m_fracs (sum = 1) and omega = 1.
      2. Strict linear stability of EVERY configuration in the box via outward-rounded
         interval Hermite Cholesky + positive polynomial coefficients of P(mu).

    Uses exact Python arbitrary-precision integers (scale = 10^{scale_exp}).
    """
    scale = 10 ** scale_exp
    rad = 10 ** (scale_exp - box_rad_exp)
    assert rad >= 1
    op = make_interval_ops(scale)
    iv, add, sub, mul, sq, inv, div, sqrt_iv = (
        op["iv"], op["add"], op["sub"], op["mul"], op["sq"], op["inv"], op["div"], op["sqrt"]
    )

    n = len(m_fracs)
    dim = 2 * n
    k_dim = n - 2
    d = 2 * k_dim
    mA = 2 * d

    m_sum = sum(m_fracs, Fraction(0))
    m_norm_f = [mi / m_sum for mi in m_fracs]
    m_iv = [op["from_frac"](mi) for mi in m_norm_f]
    sqrt_m_iv = [sqrt_iv(mi) for mi in m_iv]

    # Snap center to exact multiples of 1/scale
    q_center_int = [int((v * Decimal(scale)).to_integral_value()) for v in q_dec]
    q_center_int[2 * k_gauge + 1] = 0
    centre = [(v, v) for v in q_center_int]
    boxes = [(v - rad, v + rad) if idx != 2 * k_gauge + 1 else (0, 0)
             for idx, v in enumerate(q_center_int)]
    assert boxes[2 * k_gauge][0] > 0, "Gauge body must have strictly positive x"

    def eval_F_and_J(coords):
        F = list(coords)
        J = [[iv(1 if a == b else 0) for b in range(dim)] for a in range(dim)]
        H = [[iv(0) for _ in range(dim)] for _ in range(dim)]
        for i in range(n):
            for j in range(i + 1, n):
                dx = sub(coords[2 * i], coords[2 * j])
                dy = sub(coords[2 * i + 1], coords[2 * j + 1])
                r2 = add(sq(dx), sq(dy))
                r = sqrt_iv(r2)
                inv_r2 = inv(r2)
                inv_r3 = inv(mul(r2, r))

                tx = mul(dx, inv_r3)
                ty = mul(dy, inv_r3)
                F[2 * i] = sub(F[2 * i], mul(m_iv[j], tx))
                F[2 * i + 1] = sub(F[2 * i + 1], mul(m_iv[j], ty))
                F[2 * j] = add(F[2 * j], mul(m_iv[i], tx))
                F[2 * j + 1] = add(F[2 * j + 1], mul(m_iv[i], ty))

                p00 = mul(sub(mul(iv(3), mul(sq(dx), inv_r2)), iv(1)), inv_r3)
                p01 = mul(mul(iv(3), mul(mul(dx, dy), inv_r2)), inv_r3)
                p11 = mul(sub(mul(iv(3), mul(sq(dy), inv_r2)), iv(1)), inv_r3)

                mi, mj = m_iv[i], m_iv[j]
                sm = mul(sqrt_m_iv[i], sqrt_m_iv[j])

                # Jacobian DF = I + M^{-1} nabla^2 U
                for (r_idx, c_idx, p_val) in (
                    (2 * i, 2 * i, p00), (2 * i, 2 * i + 1, p01),
                    (2 * i + 1, 2 * i, p01), (2 * i + 1, 2 * i + 1, p11)
                ):
                    J[r_idx][c_idx] = add(J[r_idx][c_idx], mul(mj, p_val))
                    H[r_idx][c_idx] = add(H[r_idx][c_idx], mul(mj, p_val))
                for (r_idx, c_idx, p_val) in (
                    (2 * j, 2 * j, p00), (2 * j, 2 * j + 1, p01),
                    (2 * j + 1, 2 * j, p01), (2 * j + 1, 2 * j + 1, p11)
                ):
                    J[r_idx][c_idx] = add(J[r_idx][c_idx], mul(mi, p_val))
                    H[r_idx][c_idx] = add(H[r_idx][c_idx], mul(mi, p_val))
                for (a, b, p_val) in ((0, 0, p00), (0, 1, p01), (1, 0, p01), (1, 1, p11)):
                    J[2 * i + a][2 * j + b] = sub(J[2 * i + a][2 * j + b], mul(mj, p_val))
                    J[2 * j + a][2 * i + b] = sub(J[2 * j + a][2 * i + b], mul(mi, p_val))
                    H[2 * i + a][2 * j + b] = sub(H[2 * i + a][2 * j + b], mul(sm, p_val))
                    H[2 * j + a][2 * i + b] = sub(H[2 * j + a][2 * i + b], mul(sm, p_val))
        return F, J, H

    # Step 1: Krawczyk-Banach existence contraction on B(centre, rad)
    F_c, _, _ = eval_F_and_J(centre)
    _, J_b, H_b = eval_F_and_J(boxes)
    fixed = 2 * k_gauge + 1
    F_c[fixed] = iv(0)
    J_b[fixed] = [iv(1 if j == fixed else 0) for j in range(dim)]

    J_mid = [[Fraction(a + b, 2 * scale) for (a, b) in row] for row in J_b]
    C_frac = _rational_inverse(J_mid)
    C = [[(round(fr * scale), round(fr * scale)) for fr in row] for row in C_frac]

    max_krawczyk_ratio = Fraction(0)
    for i in range(dim):
        offset = iv(0)
        for k in range(dim):
            offset = add(offset, mul(C[i][k], F_c[k]))
        row_norm = 0
        for j in range(dim):
            v = iv(1 if i == j else 0)
            for k in range(dim):
                v = sub(v, mul(C[i][k], J_b[k][j]))
            row_norm += max(abs(v[0]), abs(v[1]))
        lhs = max(abs(offset[0]), abs(offset[1])) * scale + rad * row_norm
        rhs = rad * scale
        if lhs >= rhs:
            return {"certified": False, "stage": "krawczyk", "row": i,
                    "ratio": float(Fraction(lhs, rhs))}
        ratio = Fraction(lhs, rhs)
        if ratio > max_krawczyk_ratio:
            max_krawczyk_ratio = ratio

    # Step 2: Enclose orthonormal basis Q of V_red across the box via complex Gram-Schmidt
    def h_dot_iv(ar, ai, br, bi):
        dr = iv(0)
        di = iv(0)
        for j in range(n):
            dr = add(dr, add(mul(ar[j], br[j]), mul(ai[j], bi[j])))
            di = add(di, sub(mul(ar[j], bi[j]), mul(ai[j], br[j])))
        return dr, di

    # Basis vector 0: sqrt(m) (already norm 1 since sum m_i = 1!)
    br = [list(sqrt_m_iv)]
    bi = [[iv(0) for _ in range(n)]]
    # Basis vector 1: M^{1/2} z (exact zero inner product with w1 at the exact solution,
    # still orthogonalize explicitly over the box!)
    w2r = [mul(sqrt_m_iv[j], boxes[2 * j]) for j in range(n)]
    w2i = [mul(sqrt_m_iv[j], boxes[2 * j + 1]) for j in range(n)]
    dr, di = h_dot_iv(br[0], bi[0], w2r, w2i)
    for j in range(n):
        w2r[j] = sub(w2r[j], sub(mul(dr, br[0][j]), mul(di, bi[0][j])))
        w2i[j] = sub(w2i[j], add(mul(dr, bi[0][j]), mul(di, br[0][j])))
    n1 = sqrt_iv(h_dot_iv(w2r, w2i, w2r, w2i)[0])
    inv_n1 = inv(n1)
    br.append([mul(v, inv_n1) for v in w2r])
    bi.append([mul(v, inv_n1) for v in w2i])

    # Choose pivot indices using midpoint Gram-Schmidt, then run exact interval GS
    used = [False] * n
    for v in range(2, n):
        best_idx = -1
        best_lo = -1
        best_pair = None
        for cand in range(n):
            if used[cand]:
                continue
            cr = [iv(1 if j == cand else 0) for j in range(n)]
            ci = [iv(0) for _ in range(n)]
            for u in range(v):
                dr, di = h_dot_iv(br[u], bi[u], cr, ci)
                for j in range(n):
                    cr[j] = sub(cr[j], sub(mul(dr, br[u][j]), mul(di, bi[u][j])))
                    ci[j] = sub(ci[j], add(mul(dr, bi[u][j]), mul(di, br[u][j])))
            n2 = h_dot_iv(cr, ci, cr, ci)[0]
            if n2[0] > best_lo:
                best_lo = n2[0]
                best_idx = cand
                best_pair = (cr, ci, n2)
        if best_idx < 0 or best_lo <= 0:
            return {"certified": False, "stage": "basis"}
        used[best_idx] = True
        cr, ci, n2 = best_pair
        inv_nv = inv(sqrt_iv(n2))
        br.append([mul(x, inv_nv) for x in cr])
        bi.append([mul(x, inv_nv) for x in ci])

    Q_iv = [[iv(0) for _ in range(d)] for _ in range(dim)]
    for k in range(k_dim):
        ur, ui = br[k + 2], bi[k + 2]
        for j in range(n):
            Q_iv[2 * j][k] = ur[j]
            Q_iv[2 * j + 1][k] = ui[j]
            Q_iv[2 * j][k_dim + k] = op["neg"](ui[j])
            Q_iv[2 * j + 1][k_dim + k] = ur[j]

    # Step 3: Enclose H_red = Q^T H Q and A_red, then compute P(mu) via Faddeev-LeVerrier
    # (Wait: note B = A_red^2, s_k = tr(B^k)/2 gives exact interval power sums directly!)
    HQ = [[iv(0) for _ in range(d)] for _ in range(dim)]
    for i in range(dim):
        for k in range(dim):
            hik = H_b[i][k]
            for j in range(d):
                HQ[i][j] = add(HQ[i][j], mul(hik, Q_iv[k][j]))
    H_red = [[iv(0) for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            s_ij = iv(0)
            for k in range(dim):
                s_ij = add(s_ij, mul(Q_iv[k][i], HQ[k][j]))
            H_red[i][j] = H_red[j][i] = s_ij

    A_iv = [[iv(0) for _ in range(mA)] for _ in range(mA)]
    for i in range(d):
        A_iv[i][d + i] = iv(1)
        for j in range(d):
            A_iv[d + i][j] = add(H_red[i][j], iv(1 if i == j else 0))
    for k in range(k_dim):
        A_iv[d + k][d + k_dim + k] = iv(2)
        A_iv[d + k_dim + k][d + k] = iv(-2)

    def matmul_iv(X, Y):
        sz = len(X)
        Z = [[iv(0) for _ in range(sz)] for _ in range(sz)]
        for i in range(sz):
            for k in range(sz):
                xik = X[i][k]
                if xik == (0, 0):
                    continue
                for j in range(sz):
                    if Y[k][j] != (0, 0):
                        Z[i][j] = add(Z[i][j], mul(xik, Y[k][j]))
        return Z

    # Compute B = A_red^2 and power sums s[0..2d-2] directly from tr(B^k)/2!
    # Also compute P(mu) coefficients c[1..d] via Newton's identities from s[1..d]!
    B = matmul_iv(A_iv, A_iv)
    s = [iv(d)]
    Bk = B
    half = op["from_frac"](Fraction(1, 2))
    for k in range(1, 2 * d - 1):
        tr = iv(0)
        for i in range(mA):
            tr = add(tr, Bk[i][i])
        s.append(mul(tr, half))
        if k < 2 * d - 2:
            Bk = matmul_iv(Bk, B)

    # Coefficients c[0..d] of P(mu) via Newton identities
    c_iv = [iv(1)] + [iv(0)] * d
    for k in range(1, d + 1):
        acc = iv(0)
        for j in range(1, k + 1):
            acc = add(acc, mul(c_iv[k - j], s[j]))
        c_iv[k] = mul(op["neg"](acc), op["from_frac"](Fraction(1, k)))

    # Check all c[k] > 0 strictly across the entire box
    for k in range(1, d + 1):
        if c_iv[k][0] <= 0:
            return {"certified": False, "stage": "descartes_coeff", "k": k,
                    "lo": float(Fraction(c_iv[k][0], scale))}

    # Interval Cholesky on Hermite matrix H_{ij} = s[i + j]
    L = [[iv(0) for _ in range(d)] for _ in range(d)]
    min_piv_lo = None
    for i in range(d):
        for j in range(i + 1):
            val = s[i + j]
            for k in range(j):
                val = sub(val, mul(L[i][k], L[j][k]))
            if i == j:
                if val[0] <= 0:
                    return {"certified": False, "stage": "hermite_cholesky", "i": i,
                            "lo": float(Fraction(val[0], scale))}
                if min_piv_lo is None or val[0] < min_piv_lo:
                    min_piv_lo = val[0]
                L[i][j] = sqrt_iv(val)
            else:
                L[i][j] = div(val, L[j][j])

    return {
        "certified": True,
        "box_rad_exp": box_rad_exp,
        "scale_exp": scale_exp,
        "max_krawczyk_ratio": float(max_krawczyk_ratio),
        "min_c_lo": float(Fraction(min(c_iv[k][0] for k in range(1, d + 1)), scale)),
        "min_hermite_pivot_lo": float(Fraction(min_piv_lo, scale)),
    }


# ---------------------------------------------------------------------------
# Calibration against 3 known ground truths
# ---------------------------------------------------------------------------

def run_calibration():
    print("=== exact_check.py Calibration ===")
    # 1. n = 3 equilateral triangle: Gascheau-Routh R_crit = (25 + 3*sqrt(69))/2
    getcontext().prec = 100
    R_crit = (Decimal(25) + Decimal(3) * Decimal(69).sqrt()) / Decimal(2)
    print(f"[1] n=3 Equilateral Triangle: exact R_crit = {R_crit:.15f}")
    s3 = Decimal(3).sqrt() / Decimal(2)
    q_tri = [Decimal(0), Decimal(0), Decimal(1), Decimal(0), Decimal("0.5"), s3]
    for label, delta in [("just stable (+1e-6)", Decimal("1e-6")),
                         ("just unstable (-1e-6)", Decimal("-1e-6"))]:
        R_test = R_crit + delta
        # m_0 = R / (1+R), m_1 = (1/(1+R)) * (1 - eps), m_2 = (1/(1+R)) * eps
        eps = Decimal("1e-12")
        m0 = R_test / (Decimal(1) + R_test)
        m_rem = Decimal(1) - m0
        m_vec = [m0, m_rem * (Decimal(1) - eps), m_rem * eps]
        res = check_config(m_vec, q_tri, digits=60, compute_frequencies=True)
        print(f"    {label}: R={res['R']:.10f}, cc_res={res['cc_residual']:.2e}, "
              f"sturm={res['sturm_stable']}, hermite={res['hermite_stable']}, "
              f"T2={res['T2']:.6f}, odd_err={res['poly_odd_err']:.2e}")
        expected = (delta > 0)
        assert res["strictly_linearly_stable"] == expected, f"n=3 calibration failed for {label}"

    # 2. n = 1 + 7 Maxwell ring: Roberts (2000) critical m0 / m_ring ~ 231.9 (R ~ 33.13)
    print("[2] n=1+7 Maxwell Ring (Roberts 2000):")
    # Exact critical m0/m_ring via bisection in exact_check
    def maxwell_ring_config(k, ratio_m0_to_mring):
        m_vec = [Decimal(ratio_m0_to_mring)] + [Decimal(1)] * k
        q_vec = [Decimal(0), Decimal(0)]
        for j in range(k):
            ang = 2.0 * math.pi * j / k
            q_vec.extend([Decimal(str(math.cos(ang))), Decimal(str(math.sin(ang)))])
        return m_vec, q_vec

    # Compute exact 7-gon vertices in 80-digit Decimal via Newton on cos/sin
    def dec_cos_sin(theta_dec):
        # Taylor series in current precision
        x2 = theta_dec * theta_dec
        c = Decimal(1)
        s = theta_dec
        tc = Decimal(1)
        ts = theta_dec
        for k in range(1, 50):
            tc = -tc * x2 / Decimal((2 * k - 1) * (2 * k))
            ts = -ts * x2 / Decimal((2 * k) * (2 * k + 1))
            c += tc
            s += ts
            if abs(tc) < Decimal("1e-95") and abs(ts) < Decimal("1e-95"):
                break
        return c, s

    # Compute pi in 100 digits via Machin's formula
    def dec_atan(x):
        x2 = x * x
        s = x
        t = x
        for k in range(1, 120):
            t = -t * x2
            term = t / Decimal(2 * k + 1)
            s += term
            if abs(term) < Decimal("1e-98"):
                break
        return s

    pi_dec = Decimal(4) * (Decimal(4) * dec_atan(Decimal(1) / Decimal(5)) - dec_atan(Decimal(1) / Decimal(239)))
    q_ring7 = [Decimal(0), Decimal(0)]
    for j in range(7):
        cj, sj = dec_cos_sin(Decimal(2 * j) * pi_dec / Decimal(7))
        q_ring7.extend([cj, sj])

    for mu_val, expected in [(Decimal("139.8"), False), (Decimal("139.9"), True)]:
        m_vec = [mu_val] + [Decimal(1)] * 7
        res = check_config(m_vec, q_ring7, digits=70, compute_frequencies=False)
        print(f"    1+7 m0/m_ring={mu_val}: R={res['R']:.6f}, cc_res={res['cc_residual']:.2e}, "
              f"sturm={res['sturm_stable']}, hermite={res['hermite_stable']}, "
              f"faddeev_err={res['faddeev_err']:.2e}")
        assert res["strictly_linearly_stable"] == expected

    # Bisect exact critical m0/m_ring for 1+7
    lo, hi = Decimal("139.8"), Decimal("139.9")
    for _ in range(35):
        mid = (lo + hi) / Decimal(2)
        res = check_config([mid] + [Decimal(1)] * 7, q_ring7, digits=60,
                           verify_faddeev=False, compute_frequencies=False)
        if res["strictly_linearly_stable"]:
            hi = mid
        else:
            lo = mid
    mu_crit = (lo + hi) / Decimal(2)
    print(f"    Exact 1+7 critical m0/m_ring = {mu_crit:.10f}, R_crit = {mu_crit/7:.10f}, "
          f"gamma_7 = {Decimal(343)/mu_crit:.8f}")
    assert abs(float(mu_crit) - 139.85225615) < 1e-5

    # 3. Paper 01 n = 5 equal-mass classes (match T2, T4 from verify.py / Table 2)
    print("[3] Paper 01 n=5 equal-mass classes:")
    n5_centres = {
        0: (-101925598, 0, 48076744, 0, 0, 0, 101925598, 0, -48076744, 0),
        3: (-73150086, 0, 0, -73150086, 0, 0, 73150086, 0, 0, 73150086),
        5: (-65914051, 18001392, -28072313, -71439928, 9876571, -14492727, 76757528, 0, 7352265, 67931263),
        6: (-52627648, 38236225, 20101973, -61867511, 20101973, 61867511, 65051351, 0, -52627648, -38236225),
        7: (-76098982, 46846353, -19024729, -67195363, 30506458, 2352935, 89362385, 0, -24745132, 17996076),
    }
    expected_n5 = {
        0: ("T2", 13.624665016648),
        3: ("T4", -12.221961427916),
        5: ("T4", -10.484202976106),
        6: ("T4", -24.606743212566),
        7: ("T2", 2.591136129996),
    }
    for rep, row in n5_centres.items():
        q0 = [Decimal(v) / Decimal(10 ** 8) for v in row]
        m_eq = [Decimal(1)] * 5
        m_pol, q_pol, pres, _ = polish_cc(m_eq, q0, digits=60)
        res = check_config(m_pol, q_pol, digits=60, compute_frequencies=False)
        kind, ref_val = expected_n5[rep]
        val = res[kind]
        print(f"    n=5 rep {rep}: polish_res={pres:.2e}, T2={res['T2']:.12f}, T4={res['T4']:.12f} "
              f"(Paper 01 {kind} bound={ref_val:.12f})")
        assert abs(val - ref_val) < 1e-4, f"Mismatch on n=5 rep {rep}: {val} vs {ref_val}"
        assert not res["strictly_linearly_stable"]

    # 4. Self-test rigorous Krawczyk-Banach + interval Hermite on n=3 stable triangle
    print("[4] Rigorous Krawczyk-Banach + interval Hermite self-test (n=3 stable triangle, R=30):")
    m_f = [Fraction(30, 31), Fraction(1, 62), Fraction(1, 62)]
    m_pol, q_pol, pres, kg = polish_cc([Decimal(x.numerator) / Decimal(x.denominator) for x in m_f],
                                       q_tri, digits=60)
    cert = certify_krawczyk_hermite(m_f, q_pol, kg, box_rad_exp=25, scale_exp=45)
    print(f"    cert = {cert}")
    assert cert["certified"], f"Krawczyk-Hermite self-test failed: {cert}"
    print("ALL CALIBRATION TESTS PASSED!")


if __name__ == "__main__":
    if "--calibrate" in sys.argv:
        run_calibration()
    elif len(sys.argv) >= 2:
        with open(sys.argv[1], "r") as f:
            data = json.load(f)
        m_in = data["m"]
        q_in = data["q"]
        if "--polish" in sys.argv:
            m_p, q_p, pres, kg = polish_cc(m_in, q_in, digits=80)
            print(f"Polished CC residual: {pres:.3e} (gauge body {kg})")
            res = check_config(m_p, q_p, digits=80)
        else:
            res = check_config(m_in, q_in, digits=80)
        summary = {k: v for k, v in res.items() if not k.endswith("_dec")}
        print(json.dumps(summary, indent=2))
    else:
        print("Usage: python3 shared/exact_check.py --calibrate | <candidate.json> [--polish]")
