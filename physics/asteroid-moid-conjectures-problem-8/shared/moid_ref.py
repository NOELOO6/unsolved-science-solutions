#!/usr/bin/env python3
"""
Exact reference solver and algebraic resultants for Albouy-Cabral-Santos Problem 8
(Gronchi's MOID Conjectures for two confocal — or general — ellipses in R^3).

Conventions:
  Ellipse 1 (in xy-plane, a1 = 1, eccentricity e1 in [0, 1), b1 = sqrt(1 - e1^2)):
    r1(u) = (cos u - e1, b1 * sin u, 0)
  Ellipse 2 (semi-major axis a2 > 0, eccentricity e2 in [0, 1), b2 = sqrt(1 - e2^2),
             orthonormal axes P, Q in R^3, optional focus shift c = (cx, cy, cz)):
    r2(v) = c + a2 * ((cos v - e2) * P + b2 * sin v * Q)
  Confocal iff c = (0, 0, 0).

Standard orbital elements (Omega, I, omega):
  P = (cos O cos w - sin O sin w cos I,  sin O cos w + cos O sin w cos I,  sin w sin I)
  Q = (-cos O sin w - sin O cos w cos I, -sin O sin w + cos O cos w cos I, cos w sin I)

Key algebraic elimination:
  F1(u,v) = 0  <=>  A(u) cos v + B(u) sin v + C(u) = 0
  F2(u,v) = 0  <=>  E0 sin v cos v + Ds(u) sin v + Dc(u) cos v = 0
  Exact eliminated trigonometric polynomial (degree 8 in u, zero extraneous factors):
    G_trig(u) = E0^2 (C^2 - A^2)(C^2 - B^2)
              - 2 E0 C [ B Dc (C^2 - B^2) + A Ds (C^2 - A^2) ]
              + (A^2 + B^2) [ (C^2 - B^2) Dc^2 + (C^2 - A^2) Ds^2 + 2 A B Dc Ds ]

Two equivalent univariate degree-16 representations:
  1. G(s) = (1 + s^2)^8 * G_trig(u) in R[s], s = tan(u/2). Ideal for exact rational Sturm counts.
  2. H(z) = z^8 * G_trig(u) in C[z], z = exp(i*u). Hermitian-palindromic (h_{16-k} = conj(h_k)),
     no coordinate singularity at u = pi, and |Im(u)| = |ln|z|| for complex roots!
"""

import math
import cmath
from fractions import Fraction


def pq_from_euler(Omega, inc, omega):
    """Return orthonormal vectors P, Q in R^3 from orbital elements (Omega, I, omega)."""
    cO, sO = math.cos(Omega), math.sin(Omega)
    cI, sI = math.cos(inc), math.sin(inc)
    cw, sw = math.cos(omega), math.sin(omega)
    P = (
        cO * cw - sO * sw * cI,
        sO * cw + cO * sw * cI,
        sw * sI,
    )
    Q = (
        -cO * sw - sO * cw * cI,
        -sO * sw + cO * cw * cI,
        cw * sI,
    )
    return P, Q


# --- Univariate polynomial arithmetic (low-to-high degree lists) ---

def poly_add(a, b):
    n = max(len(a), len(b))
    z = a[0] * 0 if a else (b[0] * 0 if b else 0)
    out = [z] * n
    for i in range(len(a)):
        out[i] = out[i] + a[i]
    for i in range(len(b)):
        out[i] = out[i] + b[i]
    return out


def poly_sub(a, b):
    n = max(len(a), len(b))
    z = a[0] * 0 if a else (b[0] * 0 if b else 0)
    out = [z] * n
    for i in range(len(a)):
        out[i] = out[i] + a[i]
    for i in range(len(b)):
        out[i] = out[i] - b[i]
    return out


def poly_mul(a, b):
    z = a[0] * 0 if a else 0
    out = [z] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            out[i + j] = out[i + j] + ai * bj
    return out


def poly_scale(a, k):
    return [x * k for x in a]


def poly_eval(p, x):
    val = 0
    for c in reversed(p):
        val = val * x + c
    return val


def build_resultant_poly_s(e1, b1, a2, e2, b2, P, Q, c=(0.0, 0.0, 0.0)):
    """
    Build exact degree-16 resultant polynomial G(s) = (1+s^2)^8 G_trig(u) in s = tan(u/2).
    Returns [g_0, ..., g_16]. Works identically with float OR exact Fraction!
    """
    zero = e1 * 0
    one = zero + 1
    two = one + one

    Px, Py, Pz = P
    Qx, Qy, Qz = Q
    cx, cy, cz = c
    cP = cx * Px + cy * Py + cz * Pz
    cQ = cx * Qx + cy * Qy + cz * Qz

    W = [one, zero, one]        # 1 + s^2
    W2 = poly_mul(W, W)         # (1 + s^2)^2
    cu = [one, zero, -one]      # 1 - s^2
    su = [zero, two, zero]      # 2s

    At = poly_scale(poly_add(poly_scale(su, -Px), poly_scale(cu, b1 * Py)), a2)
    Bt = poly_scale(poly_add(poly_scale(su, -Qx), poly_scale(cu, b1 * Qy)), a2 * b2)

    inner_C = poly_add(
        poly_scale(At, -e2),
        poly_add(poly_scale(su, -(cx + e1)), poly_scale(cu, b1 * cy)),
    )
    Ct = poly_add(poly_mul(W, inner_C), poly_scale(poly_mul(su, cu), e1 * e1))

    Dst = poly_add(
        poly_scale(W, a2 * e2 - e1 * Px - cP),
        poly_add(poly_scale(cu, Px), poly_scale(su, b1 * Py)),
    )
    Dct = poly_add(
        poly_scale(W, b2 * (cQ + e1 * Qx)),
        poly_add(poly_scale(cu, -b2 * Qx), poly_scale(su, -b1 * b2 * Qy)),
    )

    E0 = -a2 * e2 * e2

    At2 = poly_mul(At, At)
    Bt2 = poly_mul(Bt, Bt)
    Ct2 = poly_mul(Ct, Ct)
    R2 = poly_add(At2, Bt2)

    KA = poly_sub(Ct2, poly_mul(W2, At2))
    KB = poly_sub(Ct2, poly_mul(W2, Bt2))

    T1 = poly_scale(poly_mul(KA, KB), E0 * E0)
    T2_in = poly_add(
        poly_mul(poly_mul(Bt, Dct), KB),
        poly_mul(poly_mul(At, Dst), KA),
    )
    T2 = poly_scale(poly_mul(Ct, T2_in), -two * E0)
    T3_in = poly_add(
        poly_add(
            poly_mul(KB, poly_mul(Dct, Dct)),
            poly_mul(KA, poly_mul(Dst, Dst)),
        ),
        poly_scale(poly_mul(poly_mul(W2, poly_mul(At, Bt)), poly_mul(Dct, Dst)), two),
    )
    T3 = poly_mul(R2, T3_in)

    G = poly_add(poly_add(T1, T2), T3)
    while len(G) < 17:
        G.append(zero)
    return G[:17]


# Backward-compatible alias
build_resultant_poly = build_resultant_poly_s


def build_resultant_poly_z(e1, b1, a2, e2, b2, P, Q, c=(0.0, 0.0, 0.0)):
    """
    Build exact degree-16 Hermitian-palindromic polynomial H(z) = (4z)^8 * G_trig(u)
    where z = exp(i*u).
    Real u in [0, 2*pi) corresponds to roots on the unit circle |z| = 1, with NO
    singularity at u = pi, and |Im(u)| = |ln|z|| for complex roots!
    Returns [h_0, ..., h_16] in complex floats (exact scaling: z^8 * 256^? — normalized to clean scale).
    """
    Px, Py, Pz = P
    Qx, Qy, Qz = Q
    cx, cy, cz = c
    cP = cx * Px + cy * Py + cz * Pz
    cQ = cx * Qx + cy * Qy + cz * Qz

    # With z = e^{iu}:
    #   2z cos u = 1 + z^2
    #   2z sin u = i (1 - z^2) = i - i z^2
    #   4z^2 sin u cos u = i (1 - z^4)
    # Wait: check! sin u = (z - z^{-1})/(2i) = -i(z^2 - 1)/(2z) = i(1 - z^2)/(2z).
    # Check at u = pi/2 (z = i): 1 - z^2 = 2, i*2/(2i) = 1. EXACT!
    # sin u cos u = i(1 - z^4)/(4z^2). Check at u = pi/4 (z^4 = -1, z^2 = i): i*2/(4i) = 1/2. EXACT!
    Z = [0j, 2.0 + 0j]                 # 2z
    Z2 = [0j, 0j, 4.0 + 0j]            # (2z)^2 = 4 z^2
    cu = [1.0 + 0j, 0j, 1.0 + 0j]      # 2z cos u = 1 + z^2
    su = [1j, 0j, -1j]                 # 2z sin u = i - i z^2

    # Hat quantities: A_h = 2z A, B_h = 2z B, Ds_h = 2z Ds, Dc_h = 2z Dc, C_h = 4z^2 C
    Ah = poly_scale(poly_add(poly_scale(su, -Px), poly_scale(cu, b1 * Py)), a2)
    Bh = poly_scale(poly_add(poly_scale(su, -Qx), poly_scale(cu, b1 * Qy)), a2 * b2)

    inner_C = poly_add(
        poly_scale(Ah, -e2),
        poly_add(poly_scale(su, -(cx + e1)), poly_scale(cu, b1 * cy)),
    )
    # 4z^2 C = (2z) * inner_C + e1^2 * (4z^2 sin u cos u) = Z * inner_C + e1^2 * [i, 0, 0, 0, -i]
    sincos = [1j * e1 * e1, 0j, 0j, 0j, -1j * e1 * e1]
    Ch = poly_add(poly_mul(Z, inner_C), sincos)

    Dsh = poly_add(
        poly_scale(Z, a2 * e2 - e1 * Px - cP),
        poly_add(poly_scale(cu, Px), poly_scale(su, b1 * Py)),
    )
    Dch = poly_add(
        poly_scale(Z, b2 * (cQ + e1 * Qx)),
        poly_add(poly_scale(cu, -b2 * Qx), poly_scale(su, -b1 * b2 * Qy)),
    )

    E0 = -a2 * e2 * e2

    Ah2 = poly_mul(Ah, Ah)
    Bh2 = poly_mul(Bh, Bh)
    Ch2 = poly_mul(Ch, Ch)
    R2 = poly_add(Ah2, Bh2)

    # K_A = (4z^2)^2 (C^2 - A^2) = Ch^2 - Z2 * Ah^2
    # Wait: (4z^2 C)^2 = 16 z^4 C^2; (4z^2)^2 A^2 = 16 z^4 A^2 = (4z^2) * (2z A)^2 = Z2 * Ah^2!
    KA = poly_sub(Ch2, poly_mul(Z2, Ah2))
    KB = poly_sub(Ch2, poly_mul(Z2, Bh2))

    # Overall factor is (4z^2)^4 = 256 z^8 = 16^2 z^8.
    # Term 1: E0^2 * KA * KB  -> 256 z^8 * E0^2 (C^2-A^2)(C^2-B^2)
    T1 = poly_scale(poly_mul(KA, KB), E0 * E0)
    # Term 2: -2 E0 * Ch * (Bh * Dch * KB + Ah * Dsh * KA)
    #   factor: (4z^2)*(2z)*(2z)*(16z^4) = 256 z^8. EXACT!
    T2_in = poly_add(
        poly_mul(poly_mul(Bh, Dch), KB),
        poly_mul(poly_mul(Ah, Dsh), KA),
    )
    T2 = poly_scale(poly_mul(Ch, T2_in), -2.0 * E0)
    # Term 3: R2 * (KB * Dch^2 + KA * Dsh^2 + 2 * Z2 * Ah * Bh * Dch * Dsh)
    #   factor: (4z^2) * [(16z^4)*(4z^2) ...] = 256 z^8. EXACT!
    T3_in = poly_add(
        poly_add(
            poly_mul(KB, poly_mul(Dch, Dch)),
            poly_mul(KA, poly_mul(Dsh, Dsh)),
        ),
        poly_scale(poly_mul(poly_mul(Z2, poly_mul(Ah, Bh)), poly_mul(Dch, Dsh)), 2.0),
    )
    T3 = poly_mul(R2, T3_in)

    H = poly_add(poly_add(T1, T2), T3)
    while len(H) < 17:
        H.append(0j)
    # Divide by 256 so H(z) = z^8 * G_trig(u)
    return [c / 256.0 for c in H[:17]]


def eval_trig_coeffs(u, e1, b1, a2, e2, b2, P, Q, c=(0.0, 0.0, 0.0)):
    """Evaluate A(u), B(u), C(u), Ds(u), Dc(u), E0 directly at angle u."""
    cu, su = math.cos(u), math.sin(u)
    Px, Py, Pz = P
    Qx, Qy, Qz = Q
    cx, cy, cz = c
    cP = cx * Px + cy * Py + cz * Pz
    cQ = cx * Qx + cy * Qy + cz * Qz

    A = a2 * (-Px * su + b1 * Py * cu)
    B = a2 * b2 * (-Qx * su + b1 * Qy * cu)
    C = -e2 * A + (-cx * su + b1 * cy * cu) - e1 * su + e1 * e1 * su * cu
    Ds = (a2 * e2 - e1 * Px - cP) + Px * cu + b1 * Py * su
    Dc = b2 * (cQ + e1 * Qx) - b2 * Qx * cu - b1 * b2 * Qy * su
    E0 = -a2 * e2 * e2
    return A, B, C, Ds, Dc, E0


def eval_D_grad_hess(u, v, e1, b1, a2, e2, b2, P, Q, c=(0.0, 0.0, 0.0)):
    """Return D(u,v), (F1, F2) = 0.5*grad D, and (Huu, Huv, Hvv) = 0.5*Hess D."""
    cu, su = math.cos(u), math.sin(u)
    cv, sv = math.cos(v), math.sin(v)
    Px, Py, Pz = P
    Qx, Qy, Qz = Q
    cx, cy, cz = c

    r1 = (cu - e1, b1 * su, 0.0)
    r1p = (-su, b1 * cu, 0.0)
    r1pp = (-cu, -b1 * su, 0.0)

    r2 = (
        cx + a2 * ((cv - e2) * Px + b2 * sv * Qx),
        cy + a2 * ((cv - e2) * Py + b2 * sv * Qy),
        cz + a2 * ((cv - e2) * Pz + b2 * sv * Qz),
    )
    r2p = (
        a2 * (-sv * Px + b2 * cv * Qx),
        a2 * (-sv * Py + b2 * cv * Qy),
        a2 * (-sv * Pz + b2 * cv * Qz),
    )
    r2pp = (
        a2 * (-cv * Px - b2 * sv * Qx),
        a2 * (-cv * Py - b2 * sv * Qy),
        a2 * (-cv * Pz - b2 * sv * Qz),
    )

    d = (r1[0] - r2[0], r1[1] - r2[1], r1[2] - r2[2])
    D = d[0] * d[0] + d[1] * d[1] + d[2] * d[2]
    F1 = d[0] * r1p[0] + d[1] * r1p[1] + d[2] * r1p[2]
    F2 = -(d[0] * r2p[0] + d[1] * r2p[1] + d[2] * r2p[2])

    Huu = (r1p[0]**2 + r1p[1]**2 + r1p[2]**2) + (d[0]*r1pp[0] + d[1]*r1pp[1] + d[2]*r1pp[2])
    Huv = -(r1p[0]*r2p[0] + r1p[1]*r2p[1] + r1p[2]*r2p[2])
    Hvv = (r2p[0]**2 + r2p[1]**2 + r2p[2]**2) - (d[0]*r2pp[0] + d[1]*r2pp[1] + d[2]*r2pp[2])
    return D, (F1, F2), (Huu, Huv, Hvv)


def aberth_roots(coeffs, max_iter=600, tol=1e-13, zero_trim=1e-13):
    """Find all complex roots of polynomial coeffs (low-to-high) via Aberth-Ehrlich."""
    p = [complex(c) for c in coeffs]
    max_c = max((abs(c) for c in p), default=0.0)
    if max_c == 0.0:
        return []
    # Strip near-zero leading coefficients (roots at infinity)
    while len(p) > 1 and abs(p[-1]) <= zero_trim * max_c:
        p.pop()
    n = len(p) - 1
    if n <= 0:
        return []
    # Strip near-zero trailing coefficients (roots at zero)
    zeros = []
    while len(p) > 1 and abs(p[0]) <= zero_trim * max_c:
        zeros.append(0.0 + 0.0j)
        p.pop(0)
    n = len(p) - 1
    if n <= 0:
        return zeros

    # Normalize monic
    lead = p[-1]
    p = [c / lead for c in p]

    # Geometric mean radius estimate (Fujiwara bound)
    fbound = max(
        (abs(p[k]) ** (1.0 / (n - k)) if abs(p[k]) > 0 else 0.0)
        for k in range(n)
    )
    radius = max(0.5, 1.5 * fbound)
    roots = [
        radius * cmath.exp(1j * (2.0 * math.pi * k / n + 0.1234567))
        for k in range(n)
    ]

    for _ in range(max_iter):
        max_step = 0.0
        for i in range(n):
            z = roots[i]
            pv = p[-1]
            dpv = 0.0j
            for k in range(n - 1, -1, -1):
                dpv = dpv * z + pv
                pv = pv * z + p[k]
            if abs(pv) < 1e-300:
                continue
            if abs(dpv) < 1e-300:
                roots[i] += 1e-7 * (1.0 + 1j)
                continue
            w = pv / dpv
            s = 0.0j
            for j in range(n):
                if j != i:
                    diff = z - roots[j]
                    if abs(diff) > 1e-300:
                        s += 1.0 / diff
            denom = 1.0 - w * s
            step = w / denom if abs(denom) > 1e-300 else w
            roots[i] -= step
            if abs(step) > max_step:
                max_step = abs(step)
        if max_step < tol:
            break
    return zeros + roots


def sturm_real_root_count_exact(coeffs_frac):
    """Exact count of distinct real roots of polynomial with Fraction/int coeffs on (-inf, inf)."""
    p = list(coeffs_frac)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    if len(p) <= 1:
        return 0

    def p_deriv(f):
        return [f[i] * i for i in range(1, len(f))] if len(f) > 1 else [Fraction(0)]

    def p_rem(a, b):
        a = list(a)
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        while len(b) > 1 and b[-1] == 0:
            b.pop()
        db = len(b) - 1
        lb = b[-1]
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            da = len(a) - 1
            coef = a[-1] / lb
            shift = da - db
            for i in range(db + 1):
                a[shift + i] -= coef * b[i]
            while len(a) > 1 and a[-1] == 0:
                a.pop()
        return a

    def norm_pos(f):
        if all(x == 0 for x in f):
            return [Fraction(0)]
        scale = abs(f[-1])
        return [x / scale for x in f]

    p0 = norm_pos(p)
    p1 = norm_pos(p_deriv(p0))
    seq = [p0, p1]
    while len(seq[-1]) > 1:
        r = p_rem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(norm_pos([-x for x in r]))

    def sign_changes(signs):
        nz = [s for s in signs if s != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    s_neg, s_pos = [], []
    for f in seq:
        deg = len(f) - 1
        ls = 1 if f[-1] > 0 else (-1 if f[-1] < 0 else 0)
        s_pos.append(ls)
        s_neg.append(ls if deg % 2 == 0 else -ls)
    return sign_changes(s_neg) - sign_changes(s_pos)


def newton_2d(u, v, e1, b1, a2, e2, b2, P, Q, c=(0.0, 0.0, 0.0), max_iter=20):
    """Refine (u, v) by 2D Newton on F1 = F2 = 0."""
    for _ in range(max_iter):
        _, (F1, F2), (Huu, Huv, Hvv) = eval_D_grad_hess(u, v, e1, b1, a2, e2, b2, P, Q, c)
        if abs(F1) + abs(F2) < 1e-14:
            break
        det = Huu * Hvv - Huv * Huv
        if abs(det) < 1e-18:
            break
        du = (Hvv * F1 - Huv * F2) / det
        dv = (-Huv * F1 + Huu * F2) / det
        u -= du
        v -= dv
        if abs(du) + abs(dv) < 1e-14:
            break
    u = (u + math.pi) % (2.0 * math.pi) - math.pi
    v = (v + math.pi) % (2.0 * math.pi) - math.pi
    return u, v


def complex_partner_im_v(z, e1, b1, a2, e2, b2, P, Q, c=(0.0, 0.0, 0.0)):
    """
    Given a complex root z = e^{iu} of H(z) = 0, recover its complex partner w = e^{iv}
    and return |Im(v)| = |ln|w|| (or inf if singular).
    This prevents adversarial optimizers from being fooled by I -> pi/2 where Im(u) -> 0
    while Im(v) stays large!
    """
    if abs(z) < 1e-30:
        return float("inf")
    inv_z = 1.0 / z
    cu = 0.5 * (z + inv_z)
    su = -0.5j * (z - inv_z)
    Px, Py, Pz = P
    Qx, Qy, Qz = Q
    cx, cy, cz = c
    cP = cx * Px + cy * Py + cz * Pz
    cQ = cx * Qx + cy * Qy + cz * Qz

    A = a2 * (-Px * su + b1 * Py * cu)
    B = a2 * b2 * (-Qx * su + b1 * Qy * cu)
    C = -e2 * A + (-cx * su + b1 * cy * cu) - e1 * su + e1 * e1 * su * cu
    Ds = (a2 * e2 - e1 * Px - cP) + Px * cu + b1 * Py * su
    Dc = b2 * (cQ + e1 * Qx) - b2 * Qx * cu - b1 * b2 * Qy * su
    E0 = -a2 * e2 * e2

    R2 = A * A + B * B
    if abs(R2) < 1e-18:
        return float("inf")
    U = E0 * A * B * (2.0 * C * C - R2) - R2 * C * (A * Dc + B * Ds)
    V = E0 * C * (A * A - B * B) + R2 * (B * Dc - A * Ds)
    if abs(V) > 1e-15 * (abs(U) + abs(R2) + 1e-30):
        sig = -U / V
        X = (-A * C + B * sig) / R2
        Y = (-B * C - A * sig) / R2
        w = X + 1j * Y
        if abs(w) > 1e-30:
            return abs(math.log(abs(w)))
    # Fallback: try both +/- sqrt(R2 - C^2) and pick the one minimizing |F2|
    sd = cmath.sqrt(R2 - C * C)
    best_im = float("inf")
    best_res = float("inf")
    for sig in (sd, -sd):
        X = (-A * C + B * sig) / R2
        Y = (-B * C - A * sig) / R2
        res = abs(E0 * X * Y + Ds * Y + Dc * X)
        w = X + 1j * Y
        if abs(w) > 1e-30 and res < best_res:
            best_res = res
            best_im = abs(math.log(abs(w)))
    return best_im


def solve_critical_points(e1, a2, e2, P, Q, c=(0.0, 0.0, 0.0), unit_tol=2e-3):
    """
    Solve ALL critical points of D(u, v) on T^2 via the exact degree-16 unit-circle
    resultant H(z) (z = e^{iu}), recover v(u) analytically, refine by 2D Newton,
    deduplicate, and classify Morse indices.
    """
    b1 = math.sqrt(1.0 - e1 * e1)
    b2 = math.sqrt(1.0 - e2 * e2)
    H = build_resultant_poly_z(e1, b1, a2, e2, b2, P, Q, c)
    roots_z = aberth_roots(H)

    candidate_u = []
    off_unit_log = []
    off_T2_dists = []
    for z in roots_z:
        az = abs(z)
        if az > 0.0:
            im_u = abs(math.log(az))
            if im_u < unit_tol:
                candidate_u.append(math.atan2(z.imag, z.real))
            else:
                off_unit_log.append(im_u)
                im_v = complex_partner_im_v(z, e1, b1, a2, e2, b2, P, Q, c)
                off_T2_dists.append(max(im_u, im_v))

    raw_pts = []
    for u in candidate_u:
        A, B, C, Ds, Dc, E0 = eval_trig_coeffs(u, e1, b1, a2, e2, b2, P, Q, c)
        R2 = A * A + B * B
        if R2 > 1e-12:
            Delta = R2 - C * C
            if Delta >= -1e-4 * R2:
                sd = math.sqrt(max(0.0, Delta))
                for sgn in (+1.0, -1.0):
                    sig = sgn * sd
                    X = (-A * C + B * sig) / R2
                    Y = (-B * C - A * sig) / R2
                    v = math.atan2(Y, X)
                    F2_chk = E0 * X * Y + Ds * Y + Dc * X
                    if abs(F2_chk) < 5e-2 * (abs(E0) + abs(Ds) + abs(Dc) + 1.0):
                        ur, vr = newton_2d(u, v, e1, b1, a2, e2, b2, P, Q, c)
                        _, (F1, F2), _ = eval_D_grad_hess(ur, vr, e1, b1, a2, e2, b2, P, Q, c)
                        if abs(F1) + abs(F2) < 1e-9:
                            raw_pts.append((ur, vr))
        # Also handle near-singular A ~ B ~ C ~ 0 (e.g. exact perpendicular quadruple roots
        # where numerical splitting gives |u - u0| ~ eps^{1/4} ~ 1e-4 and R2 ~ 1e-8).
        if R2 < 1e-5 and abs(C) < 1e-2:
            q = [
                1j * E0,
                2.0 * (Dc + 1j * Ds),
                0j,
                2.0 * (Dc - 1j * Ds),
                -1j * E0,
            ]
            for wz in aberth_roots(q):
                if abs(wz) > 0.0 and abs(math.log(abs(wz))) < 5e-2:
                    v = math.atan2(wz.imag, wz.real)
                    ur, vr = newton_2d(u, v, e1, b1, a2, e2, b2, P, Q, c)
                    _, (F1, F2), _ = eval_D_grad_hess(ur, vr, e1, b1, a2, e2, b2, P, Q, c)
                    if abs(F1) + abs(F2) < 1e-9:
                        raw_pts.append((ur, vr))

    # Deduplicate on T^2
    pts = []
    for ur, vr in raw_pts:
        dup = False
        for p in pts:
            du = abs((ur - p["u"] + math.pi) % (2.0 * math.pi) - math.pi)
            dv = abs((vr - p["v"] + math.pi) % (2.0 * math.pi) - math.pi)
            if du < 1e-5 and dv < 1e-5:
                dup = True
                break
        if not dup:
            D, (F1, F2), (Huu, Huv, Hvv) = eval_D_grad_hess(ur, vr, e1, b1, a2, e2, b2, P, Q, c)
            detH = Huu * Hvv - Huv * Huv
            trH = Huu + Hvv
            if abs(detH) < 1e-11:
                ctype = "degenerate"
            elif detH < 0:
                ctype = "saddle"
            elif trH > 0:
                ctype = "min"
            else:
                ctype = "max"
            pts.append({
                "u": ur, "v": vr, "D": D, "F_norm": abs(F1) + abs(F2),
                "Huu": Huu, "Huv": Huv, "Hvv": Hvv, "detH": detH, "type": ctype,
            })

    pts.sort(key=lambda x: x["D"])
    counts = {
        "total": len(pts),
        "min": sum(1 for p in pts if p["type"] == "min"),
        "saddle": sum(1 for p in pts if p["type"] == "saddle"),
        "max": sum(1 for p in pts if p["type"] == "max"),
        "degenerate": sum(1 for p in pts if p["type"] == "degenerate"),
    }
    return {
        "H": H,
        "roots_z": roots_z,
        "min_off_unit_im_u": min(off_unit_log) if off_unit_log else float("inf"),
        "min_complex_dist_T2": min(off_T2_dists) if off_T2_dists else float("inf"),
        "critical_points": pts,
        "counts": counts,
    }


def brute_force_2d_verify(e1, a2, e2, P, Q, c=(0.0, 0.0, 0.0), ngrid=48):
    """Independent 2D multi-start Newton solver on T^2 to verify zero missed roots."""
    b1 = math.sqrt(1.0 - e1 * e1)
    b2 = math.sqrt(1.0 - e2 * e2)
    pts = []
    step = 2.0 * math.pi / ngrid
    for i in range(ngrid):
        u0 = -math.pi + (i + 0.5) * step
        for j in range(ngrid):
            v0 = -math.pi + (j + 0.5) * step
            ur, vr = newton_2d(u0, v0, e1, b1, a2, e2, b2, P, Q, c, max_iter=15)
            _, (F1, F2), _ = eval_D_grad_hess(ur, vr, e1, b1, a2, e2, b2, P, Q, c)
            if abs(F1) + abs(F2) < 1e-10:
                dup = False
                for p in pts:
                    du = abs((ur - p[0] + math.pi) % (2.0 * math.pi) - math.pi)
                    dv = abs((vr - p[1] + math.pi) % (2.0 * math.pi) - math.pi)
                    if du < 1e-5 and dv < 1e-5:
                        dup = True
                        break
                if not dup:
                    pts.append((ur, vr))
    return pts


if __name__ == "__main__":
    import random

    print("=== 1. Stress-Test ALL Symmetric Edge Cases vs 2D Brute-Force Newton ===")
    cases = [
        ("perp opp e=0.30", math.pi, math.pi/2, 0.0, 1.0, 0.30, 0.30),
        ("perp opp e=0.60 (12pt!)", math.pi, math.pi/2, 0.0, 1.0, 0.60, 0.60),
        ("perp opp e=0.80 (12pt!)", math.pi, math.pi/2, 0.0, 1.0, 0.80, 0.80),
        ("perp opp generic pert", math.pi+0.02, math.pi/2-0.05, 0.03, 0.98, 0.60, 0.582),
        ("coplanar opp", math.pi, 0.0, 0.0, 1.0, 0.80, 0.80),
        ("coplanar 90deg", math.pi/2, 0.0, 0.0, 1.0, 0.80, 0.80),
        ("coplanar aligned diff-e", 0.0, 0.0, 0.0, 0.90, 0.90, 0.60),
        ("near-coplanar aligned", 0.05, 0.1, 0.05, 0.95, 0.85, 0.85),
        ("perp aligned", 0.0, math.pi/2, 0.0, 1.0, 0.80, 0.80),
        ("perp 90deg Q=z", math.pi/2, math.pi/2, 0.0, 1.0, 0.80, 0.80),
        ("perp w=90", 0.0, math.pi/2, math.pi/2, 1.0, 0.80, 0.80),
        ("inclined 30deg opp", math.pi, 0.5, 0.0, 0.98, 0.85, 0.85),
        ("inclined 60deg opp", math.pi, 1.0, 0.0, 0.98, 0.85, 0.85),
        ("inclined 80deg opp", math.pi, 1.4, 0.0, 0.98, 0.85, 0.85),
    ]
    all_ok = True
    for name, O, I, w, a2, e1, e2 in cases:
        P, Q = pq_from_euler(O, I, w)
        res = solve_critical_points(e1, a2, e2, P, Q)
        bf = brute_force_2d_verify(e1, a2, e2, P, Q, ngrid=36)
        ok = (res["counts"]["total"] == len(bf))
        all_ok = all_ok and ok
        print(f"{name:26s}: H(z)={res['counts']}, bf={len(bf)}, min|Im u|={res['min_off_unit_im_u']:.4f}, minDistT2={res['min_complex_dist_T2']:.4f} {'OK' if ok else 'FAIL'}")

    print("\n=== 2. Check G(s) vs H(z) Consistency & Exact Rational Sturm ===")
    e1f, b1f = Fraction(3, 5), Fraction(4, 5)
    e2f, b2f = Fraction(5, 13), Fraction(12, 13)
    a2f = Fraction(4, 5)
    cO, sO = Fraction(3, 5), Fraction(4, 5)
    cI, sI = Fraction(4, 5), Fraction(3, 5)
    cw, sw = Fraction(5, 13), Fraction(12, 13)
    Pf = (cO * cw - sO * sw * cI, sO * cw + cO * sw * cI, sw * sI)
    Qf = (-cO * sw - sO * cw * cI, -sO * sw + cO * cw * cI, cw * sI)
    Gf = build_resultant_poly_s(e1f, b1f, a2f, e2f, b2f, Pf, Qf)
    n_sturm = sturm_real_root_count_exact(Gf)
    res_f = solve_critical_points(
        float(e1f), float(a2f), float(e2f),
        tuple(float(x) for x in Pf), tuple(float(x) for x in Qf),
    )
    print(f"Exact rational Sturm(G(s)) = {n_sturm}, H(z) solver = {res_f['counts']}")

    print("\n=== 3. Exact Rational 12-Point / 4-Minima Confocal Benchmark ===")
    # Pythagorean triple (2m, m^2-1, m^2+1) with m=50: (100, 2499, 2501), so cI = 100/2501 ~ 0.04
    e1b, b1b = Fraction(3, 5), Fraction(4, 5)
    e2b, b2b = Fraction(3, 5), Fraction(4, 5)
    a2b = Fraction(49, 50)
    cO, sO = Fraction(-2499, 2501), Fraction(100, 2501)
    cI, sI = Fraction(100, 2501), Fraction(2499, 2501)
    cw, sw = Fraction(2499, 2501), Fraction(100, 2501)
    Pb = (cO * cw - sO * sw * cI, sO * cw + cO * sw * cI, sw * sI)
    Qb = (-cO * sw - sO * cw * cI, -sO * sw + cO * cw * cI, cw * sI)
    Gb = build_resultant_poly_s(e1b, b1b, a2b, e2b, b2b, Pb, Qb)
    n_sturm_b = sturm_real_root_count_exact(Gb)
    res_b = solve_critical_points(
        float(e1b), float(a2b), float(e2b),
        tuple(float(x) for x in Pb), tuple(float(x) for x in Qb),
    )
    print(f"Rational generic 12-pt benchmark: Sturm={n_sturm_b}, H(z)={res_b['counts']}, minDistT2={res_b['min_complex_dist_T2']:.4f}")
    assert n_sturm_b == 12 and res_b["counts"]["total"] == 12 and res_b["counts"]["min"] == 4
    assert all_ok, "Some edge case mismatched!"
    print("ALL CALIBRATION TESTS PASSED 100%!")
