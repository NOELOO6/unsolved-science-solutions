"""four-body-proof/audit_boxes_rational.py

100% ZERO-FLOAT, pure-Python exact rational (`fractions.Fraction`) independent auditor
for our computer-assisted proof of Moeckel's Dominant Mass Conjecture (n = 4).

This script uses ZERO IEEE-754 floating-point operations inside any mathematical
bound: every interval endpoint is an exact `fractions.Fraction`, with:
  - Exact integer-arithmetic `sqrt_dn/sqrt_up` (certified by `r*r <= x`, `r*r >= x`)
  - Exact integer-arithmetic `cbrt_dn/cbrt_up` (certified by `r^3 <= x`, `r^3 >= x`)
  - 100% TRANSCENDENTAL-FREE (ZERO acos, ZERO cos, ZERO sin, ZERO pi!) algebraic concave Phi sign test
  - Exact rational `D_CS` (convex & concave), `T_2`, Mobius-canceled `R > R_0`, direct 6-edge
    root-free LDL^T Cholesky + Weyl/Perron-Frobenius `det(K + 2 vh vh^T) < 0`, centered `c_3 < 0`,
    and pure-`Fraction` Degree-2 3-variable Taylor Model (`TM2F`) + 4x4 symplectic `K_4` + quartic discriminant!

Usage:
  python3 four-body-proof/audit_boxes_rational.py --file <boxes.txt>
  python3 four-body-proof/audit_boxes_rational.py --self-test
"""

from fractions import Fraction as F
import math
import sys
import time


# ==============================================================================
# 1. Exact Rational Outward-Rounded Interval Arithmetic (ZERO FLOATS!)
# ==============================================================================

PREC_BITS = 60  # ~18 decimal digits of exact rational precision per rounded endpoint
PREC_DEN = 1 << PREC_BITS


def round_dn(x: F, bits: int = PREC_BITS) -> F:
    """Exact rational lower bound with denominator 2^bits."""
    den = 1 << bits
    num = (x.numerator * den) // x.denominator
    res = F(num, den)
    assert res <= x
    return res


def round_up(x: F, bits: int = PREC_BITS) -> F:
    """Exact rational upper bound with denominator 2^bits."""
    den = 1 << bits
    num = -((-x.numerator * den) // x.denominator)
    res = F(num, den)
    assert res >= x
    return res


def icbrt(n: int) -> int:
    """Exact floor(n^(1/3)) for nonnegative integer n."""
    assert n >= 0
    if n == 0:
        return 0
    # Integer binary search with exact bit-length upper bound
    hi = 1 << ((n.bit_length() + 2) // 3)
    lo = hi >> 1
    while hi * hi * hi <= n:
        lo = hi
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    assert lo * lo * lo <= n < (lo + 1) ** 3
    return lo


def sqrt_dn(x: F, bits: int = PREC_BITS) -> F:
    assert x >= 0
    if x == 0:
        return F(0)
    S = 1 << bits
    q = (x.numerator * S * S) // x.denominator
    r = math.isqrt(q)
    res = F(r, S)
    assert res * res <= x
    return res


def sqrt_up(x: F, bits: int = PREC_BITS) -> F:
    assert x >= 0
    if x == 0:
        return F(0)
    S = 1 << bits
    q = (x.numerator * S * S + x.denominator - 1) // x.denominator
    r = math.isqrt(q)
    if r * r < q:
        r += 1
    res = F(r, S)
    assert res * res >= x
    return res


def cbrt_dn(x: F, bits: int = PREC_BITS) -> F:
    assert x >= 0
    if x == 0:
        return F(0)
    S = 1 << bits
    q = (x.numerator * S * S * S) // x.denominator
    r = icbrt(q)
    res = F(r, S)
    assert res * res * res <= x
    return res


def cbrt_up(x: F, bits: int = PREC_BITS) -> F:
    assert x >= 0
    if x == 0:
        return F(0)
    S = 1 << bits
    q = (x.numerator * S * S * S + x.denominator - 1) // x.denominator
    r = icbrt(q)
    if r * r * r < q:
        r += 1
    res = F(r, S)
    assert res * res * res >= x
    return res


class FI:
    """Exact rational interval [lo, hi] with controlled denominator growth."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: F, hi: F = None):
        if hi is None:
            hi = lo
        assert isinstance(lo, F) and isinstance(hi, F)
        assert lo <= hi, f"Invalid FI: [{lo}, {hi}]"
        self.lo = lo
        self.hi = hi

    def compact(self, bits: int = PREC_BITS) -> "FI":
        if self.lo.denominator > (1 << (bits + 12)) or self.hi.denominator > (1 << (bits + 12)):
            return FI(round_dn(self.lo, bits), round_up(self.hi, bits))
        return self

    def __neg__(self) -> "FI":
        return FI(-self.hi, -self.lo)

    def __add__(self, o: "FI") -> "FI":
        return FI(self.lo + o.lo, self.hi + o.hi).compact()

    def __sub__(self, o: "FI") -> "FI":
        return FI(self.lo - o.hi, self.hi - o.lo).compact()

    def __mul__(self, o: "FI") -> "FI":
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return FI(min(ps), max(ps)).compact()

    def inv(self) -> "FI":
        assert self.lo > 0 or self.hi < 0, f"Division by zero interval [{self.lo}, {self.hi}]"
        return FI(F(1) / self.hi, F(1) / self.lo).compact()

    def __truediv__(self, o: "FI") -> "FI":
        return self * o.inv()

    def sq(self) -> "FI":
        if self.lo >= 0:
            return FI(self.lo * self.lo, self.hi * self.hi).compact()
        if self.hi <= 0:
            return FI(self.hi * self.hi, self.lo * self.lo).compact()
        m = max(-self.lo, self.hi)
        return FI(F(0), m * m).compact()

    def cube(self) -> "FI":
        return FI(self.lo ** 3, self.hi ** 3).compact()

    def sqrt(self) -> "FI":
        assert self.lo >= 0
        return FI(sqrt_dn(self.lo), sqrt_up(self.hi))

    def cbrt(self) -> "FI":
        assert self.lo >= 0
        return FI(cbrt_dn(self.lo), cbrt_up(self.hi))

    def mid(self) -> F:
        return (self.lo + self.hi) / F(2)

    def abs_hi(self) -> F:
        return max(abs(self.lo), abs(self.hi))


def round_near_err(x: F, bits: int = PREC_BITS):
    """Round exact Fraction x to nearest multiple of 2^-bits, returning (rounded, exact_abs_err)."""
    den = 1 << bits
    if x.denominator <= (1 << (bits + 8)):
        return x, F(0)
    num = (x.numerator * den * 2 + x.denominator) // (2 * x.denominator)
    r = F(num, den)
    return r, abs(x - r)


def frac_from_hex_or_str(s: str) -> F:
    """Parse exact decimal or C99 hex-float string (e.g. '0x1.8p-1') into exact Fraction!"""
    s = s.strip()
    if s.startswith(("0x", "-0x", "+0x", "0X", "-0X", "+0X")):
        sign = -1 if s[0] == "-" else 1
        body = s.lstrip("+-")[2:]
        mant, exp_s = body.lower().split("p")
        exp = int(exp_s)
        if "." in mant:
            int_p, frac_p = mant.split(".")
            val = int(int_p + frac_p, 16)
            shift = exp - 4 * len(frac_p)
        else:
            val = int(mant, 16)
            shift = exp
        if shift >= 0:
            return F(sign * (val << shift), 1)
        return F(sign * val, 1 << (-shift))
    return F(s)


# ==============================================================================
# 2. Exact Zero-Float Convex Box Verifier
# ==============================================================================

def altitude_monotone_fi(a: FI, b: FI, d: FI) -> FI:
    def eval_at(xs: F, ys: F) -> FI:
        a2, b2, d2 = FI(xs * xs), FI(ys * ys), d.sq()
        diff = d2 - a2 - b2
        num = FI(F(4)) * a2 * b2 - diff.sq()
        if num.hi <= 0:
            return FI(F(0), F(0))
        return FI(max(F(0), num.lo), num.hi).sqrt() / (FI(F(2)) * d)
    return FI(eval_at(a.lo, b.lo).lo, eval_at(a.hi, b.hi).hi)


def eval_convex_gap_fi(s1: FI, d1: FI, X1: FI, X2: FI, Y1: FI, x2: FI, y2: FI,
                       d2_val: F, clamp_D4: bool):
    d2 = FI(d2_val)
    Y2 = FI(F(1)) - d2.cube().inv()
    Y2 = FI(max(F(0), Y2.lo), Y2.hi)
    t = Y1 * Y2

    X3 = t / X1
    X3_hi = min(X3.hi, X1.hi) if clamp_D4 else X3.hi
    if max(F(0), X3.lo) > X3_hi:
        return 0, None
    X3 = FI(max(F(0), X3.lo), X3_hi)
    s3 = (FI(F(1)) + X3).cbrt().inv()
    s3_lo = max(s1.lo, s3.lo) if clamp_D4 else s3.lo
    s3_hi = min(F(1), s3.hi)
    if s3_lo > s3_hi:
        return 0, None
    s3 = FI(s3_lo, s3_hi)

    X4_lo = (t.lo / X2.hi) if X2.hi > 0 else F(0)
    X4_hi = (t.hi / X2.lo) if X2.lo > 0 else (X1.hi if clamp_D4 else F(10**18))
    if clamp_D4:
        X4_hi = min(X4_hi, X1.hi)
    if X4_lo > X4_hi:
        return 0, None
    X4 = FI(max(F(0), X4_lo), X4_hi)
    s4 = (FI(F(1)) + X4).cbrt().inv()
    s4_lo = max(s1.lo, s4.lo) if clamp_D4 else s4.lo
    s4_hi = min(F(1), s4.hi)
    if s4_lo > s4_hi:
        return 0, None
    s4 = FI(s4_lo, s4_hi)

    if s3.hi + s4.hi <= d1.lo:
        return 0, None
    y4 = altitude_monotone_fi(s4, s3, d1)
    if y4.hi <= 0:
        return 0, None
    x4 = (d1.sq() + s4.sq() - s3.sq()) / (FI(F(2)) * d1)
    x4_lo, x4_hi = max(F(0), x4.lo), min(d1.hi, x4.hi)
    if x4_lo > x4_hi:
        return 0, None
    x4 = FI(x4_lo, x4_hi)
    D_eucl = ((x2 - x4).sq() + (y2 + y4).sq()).sqrt()
    return 1, D_eucl - d2


def audit_convex_box(s1_lo: F, s1_hi: F, s2_lo: F, s2_hi: F, d1_lo: F, d1_hi: F, R0: F):
    """Independently certify a convex box in 100% exact Fraction interval arithmetic."""
    s1, s2, d1 = FI(s1_lo, s1_hi), FI(s2_lo, s2_hi), FI(d1_lo, d1_hi)
    if s2.hi < s1.lo or d1.lo >= s1.hi + s2.hi:
        return "geom"
    s2 = FI(max(s2.lo, s1.lo), s2.hi)
    d1 = FI(d1.lo, min(d1.hi, s1.hi + s2.hi))
    if s2.lo > s2.hi or d1.lo > d1.hi:
        return "geom"

    X1 = s1.cube().inv() - FI(F(1))
    X2 = s2.cube().inv() - FI(F(1))
    X2 = FI(max(F(0), X2.lo), X2.hi)
    Y1 = FI(F(1)) - d1.cube().inv()
    Y1 = FI(max(F(0), Y1.lo), Y1.hi)
    if X1.lo <= 0:
        return "UNRESOLVED"
    if Y1.lo * Y1.lo > X1.hi * X2.hi:
        return "geom"

    d2_cap = min(F(2), s1.hi + F(1), s2.hi + F(1))
    if Y1.lo > 0:
        Y2_cap = (X1.hi * X2.hi) / Y1.lo
        if Y2_cap < Y1.lo:
            return "geom"
        if Y2_cap < F(7, 8):
            om = F(1) - Y2_cap
            if om > 0:
                d2_cap = min(d2_cap, F(1) / cbrt_dn(om))
    if d2_cap < d1.lo:
        return "geom"

    y2 = altitude_monotone_fi(s1, s2, d1)
    y2_stew = (s1.lo * s2.lo) / F(4)
    if y2.hi <= y2_stew:
        return "geom"
    y2 = FI(max(y2.lo, y2_stew), y2.hi)
    x2 = (d1.sq() + s1.sq() - s2.sq()) / (FI(F(2)) * d1)
    x2 = FI(max(F(0), x2.lo), min(d1.hi, x2.hi))

    st0, g0 = eval_convex_gap_fi(s1, d1, X1, X2, Y1, x2, y2, d1.lo, True)
    if st0 != 1 or g0.hi < 0:
        return "geom"
    if d2_cap < F(2):
        stc, gc = eval_convex_gap_fi(s1, d1, X1, X2, Y1, x2, y2, d2_cap, False)
        if stc == 1 and gc.lo > 0:
            return "geom"

    box_w = max(s1_hi - s1_lo, s2_hi - s2_lo, d1_hi - d1_lo)
    bis_tol = max(F(1, 10**12), box_w / F(20))

    d2_lo = d1.lo
    if g0.lo > 0:
        a, b = d1.lo, d2_cap
        for _ in range(32):
            if b - a <= bis_tol:
                break
            mid = (a + b) / F(2)
            st, gm = eval_convex_gap_fi(s1, d1, X1, X2, Y1, x2, y2, mid, False)
            if st == 1 and gm.lo > 0:
                a = mid
            else:
                b = mid
        d2_lo = a

    a, b = d2_lo, d2_cap
    for _ in range(32):
        if b - a <= bis_tol:
            break
        mid = (a + b) / F(2)
        st, gm = eval_convex_gap_fi(s1, d1, X1, X2, Y1, x2, y2, mid, True)
        if st != 1 or gm.hi < 0:
            b = mid
        else:
            a = mid
    d2_hi = b
    if d2_lo > d2_hi:
        return "geom"
    sth, gh = eval_convex_gap_fi(s1, d1, X1, X2, Y1, x2, y2, d2_hi, False)
    if sth == 1 and gh.lo > 0:
        return "geom"

    d2 = FI(d2_lo, d2_hi)
    Y2 = FI(F(1)) - d2.cube().inv()
    Y2 = FI(max(F(0), Y2.lo), Y2.hi)
    t = Y1 * Y2
    if t.lo > X1.hi * X2.hi:
        return "geom"
    X3 = t / X1
    if X3.lo > X1.hi:
        return "geom"
    X3 = FI(max(F(0), X3.lo), min(X3.hi, X1.hi))
    s3 = (FI(F(1)) + X3).cbrt().inv()
    s3 = FI(max(s1.lo, s3.lo, d2.lo - s2.hi), min(F(1), s3.hi))
    if s3.lo > s3.hi:
        return "geom"

    X4_lo = (t.lo / X2.hi) if X2.hi > 0 else F(0)
    X4_hi = min(t.hi / X2.lo, X1.hi) if X2.lo > 0 else X1.hi
    if X4_lo > X4_hi:
        return "geom"
    X4 = FI(max(F(0), X4_lo), X4_hi)
    s4 = (FI(F(1)) + X4).cbrt().inv()
    s4 = FI(max(s1.lo, s4.lo, d2.lo - s1.hi), min(F(1), s4.hi))
    if s4.lo > s4.hi:
        return "geom"
    X4_f = s4.cube().inv() - FI(F(1))
    X4 = FI(max(X4.lo, max(F(0), X4_f.lo)), min(X4.hi, X4_f.hi))
    if X4.lo > X4.hi:
        return "geom"
    if s3.hi + s4.hi <= d1.lo:
        return "geom"

    y4 = altitude_monotone_fi(s4, s3, d1)
    y4_stew = (s3.lo * s4.lo) / F(4)
    if y4.hi <= y4_stew:
        return "geom"
    y4 = FI(max(y4.lo, y4_stew), y4.hi)
    x4 = (d1.sq() + s4.sq() - s3.sq()) / (FI(F(2)) * d1)
    x4 = FI(max(F(0), x4.lo), min(d1.hi, x4.hi))

    half = FI(F(1, 2))
    D4 = half * d1 * y2
    D2 = half * d1 * y4
    D3 = half * (x2 * y4 + x4 * y2)
    D1 = half * ((d1 - x2) * y4 + (d1 - x4) * y2)
    if D1.hi <= 0 or D3.hi <= 0:
        return "geom"
    D1, D3 = FI(max(F(0), D1.lo), D1.hi), FI(max(F(0), D3.lo), D3.hi)

    mA = [D1 * X2 * Y2, D2 * Y1 * Y2, D3 * X1 * Y2, D4 * X1 * X2]
    mB = [D1 * X2 * X4, D2 * Y1 * X4, D3 * X1 * X4, D4 * X1 * Y1]
    mh = mA if sum(v.lo for v in mA) >= sum(v.lo for v in mB) else mB
    has_pos = sum(v.lo for v in mh) > 0
    if has_pos:
        for i in range(4):
            rest_hi = sum(mh[j].hi for j in range(4) if j != i)
            if (rest_hi == 0 and mh[i].lo > 0) or (rest_hi > 0 and mh[i].lo > R0 * rest_hi):
                return "R>R0"

    if not has_pos or (s4.hi - s4.lo) > F(1, 50):
        all_p = True
        NS = 8
        for is_ in range(NS):
            sa = s4.lo + (s4.hi - s4.lo) * F(is_, NS)
            sb = s4.hi if is_ == NS - 1 else (s4.lo + (s4.hi - s4.lo) * F(is_ + 1, NS))
            s4s = FI(sa, sb)
            X4s = s4s.cube().inv() - FI(F(1))
            X4s = FI(max(F(0), X4s.lo), X4s.hi)
            if s3.hi + s4s.hi <= d1.lo:
                continue
            y4s = altitude_monotone_fi(s4s, s3, d1)
            y4s_st = (s3.lo * s4s.lo) / F(4)
            if y4s.hi <= y4s_st:
                continue
            y4s = FI(max(y4s.lo, y4s_st), y4s.hi)
            x4s = (d1.sq() + s4s.sq() - s3.sq()) / (FI(F(2)) * d1)
            if max(F(0), x4s.lo) > min(d1.hi, x4s.hi):
                continue
            x4s = FI(max(F(0), x4s.lo), min(d1.hi, x4s.hi))
            d2s = ((x2 - x4s).sq() + (y2 + y4s).sq()).sqrt()
            if d2s.hi <= d1.lo or max(d1.lo, d2s.lo) > min(d2.hi, d2s.hi):
                continue
            d2s = FI(max(d1.lo, d2s.lo), min(d2.hi, d2s.hi))
            Y2s = FI(F(1)) - d2s.cube().inv()
            Y2s = FI(max(F(0), Y2s.lo), Y2s.hi)
            D2s = half * d1 * y4s
            D3s = half * (x2 * y4s + x4s * y2)
            D1s = half * ((d1 - x2) * y4s + (d1 - x4s) * y2)
            if D1s.hi <= 0 or D3s.hi <= 0:
                continue
            D1s, D3s = FI(max(F(0), D1s.lo), D1s.hi), FI(max(F(0), D3s.lo), D3s.hi)
            mAs = [D1s * X2 * Y2s, D2s * Y1 * Y2s, D3s * X1 * Y2s, D4 * X1 * X2]
            mBs = [D1s * X2 * X4s, D2s * Y1 * X4s, D3s * X1 * X4s, D4 * X1 * Y1]
            sl_ok = False
            for ms in (mAs, mBs):
                for i in range(4):
                    rh = sum(ms[j].hi for j in range(4) if j != i)
                    if (rh == 0 and ms[i].lo > 0) or (rh > 0 and ms[i].lo > R0 * rh):
                        sl_ok = True
                        break
                if sl_ok:
                    break
            if not sl_ok:
                all_p = False
                break
        if all_p:
            return "R>R0"
        if not has_pos:
            return "UNRESOLVED"

    m = []
    for i in range(4):
        rl = sum(mh[j].lo for j in range(4) if j != i)
        rh = sum(mh[j].hi for j in range(4) if j != i)
        lo = (mh[i].lo / (mh[i].lo + rh)) if mh[i].lo > 0 else F(0)
        hi = (mh[i].hi / (mh[i].hi + rl)) if rl > 0 else F(1)
        m.append(FI(max(F(0), lo), min(F(1), hi)).compact())

    re = [s1, d1, s4, s2, d2, s3]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    inv_r3 = [r.cube().inv() for r in re]
    trH = FI(F(0))
    for e, (i, j) in enumerate(pairs):
        trH = trH + (m[i] + m[j]) * inv_r3[e]
    if F(2) * trH.lo - F(10) > 0:
        return "T2>0"

    qx = [FI(F(0)), x2, d1, x4]
    qy = [FI(F(0)), y2, FI(F(0)), -y4]
    sm = [mi.sqrt() for mi in m]
    H = [[FI(F(0)) for _ in range(8)] for _ in range(8)]
    for e, (i, j) in enumerate(pairs):
        inv_r = re[e].inv()
        ex = (qx[i] - qx[j]) * inv_r
        ey = (qy[i] - qy[j]) * inv_r
        if ex.lo > F(1) or ex.hi < F(-1) or ey.lo > F(1) or ey.hi < F(-1):
            return "geom"
        ex = FI(max(F(-1), ex.lo), min(F(1), ex.hi))
        ey = FI(max(F(-1), ey.lo), min(F(1), ey.hi))
        p00 = (FI(F(3)) * ex.sq() - FI(F(1))) * inv_r3[e]
        p01 = (FI(F(3)) * ex * ey) * inv_r3[e]
        p11 = (FI(F(3)) * ey.sq() - FI(F(1))) * inv_r3[e]
        mi, mj, sij = m[i], m[j], sm[i] * sm[j]
        H[2*i][2*i] = H[2*i][2*i] + mj * p00
        H[2*i][2*i+1] = H[2*i][2*i+1] + mj * p01
        H[2*i+1][2*i] = H[2*i][2*i+1]
        H[2*i+1][2*i+1] = H[2*i+1][2*i+1] + mj * p11
        H[2*j][2*j] = H[2*j][2*j] + mi * p00
        H[2*j][2*j+1] = H[2*j][2*j+1] + mi * p01
        H[2*j+1][2*j] = H[2*j][2*j+1]
        H[2*j+1][2*j+1] = H[2*j+1][2*j+1] + mi * p11
        H[2*i][2*j] = H[2*i][2*j] - sij * p00
        H[2*i][2*j+1] = H[2*i][2*j+1] - sij * p01
        H[2*i+1][2*j] = H[2*i+1][2*j] - sij * p01
        H[2*i+1][2*j+1] = H[2*i+1][2*j+1] - sij * p11
        H[2*j][2*i] = H[2*i][2*j]
        H[2*j][2*i+1] = H[2*i+1][2*j]
        H[2*j+1][2*i] = H[2*i][2*j+1]
        H[2*j+1][2*i+1] = H[2*i+1][2*j+1]

    trH2 = FI(F(0))
    for a in range(8):
        trH2 = trH2 + H[a][a].sq()
        for b in range(a + 1, 8):
            trH2 = trH2 + FI(F(2)) * H[a][b].sq()
    trH_lo = max(F(0), trH.lo)
    DCS_hi = F(4) * trH2.hi - trH_lo * (trH_lo + F(14)) - F(5)
    if DCS_hi < 0:
        return "D_CS<0"
    return "UNRESOLVED"


# ==============================================================================
# 3. Exact Zero-Float Concave Box Verifier
# ==============================================================================

def cos_monotone_fi(x: FI, y: FI, z: FI) -> FI:
    def ep(xs: F, ys: F, zs: F) -> FI:
        return FI(xs * xs + ys * ys - zs * zs) / FI(F(2) * xs * ys)
    return FI(ep(x.lo, y.lo, z.hi).lo, ep(x.hi, y.hi, z.lo).hi)


def eval_concave_phi_sign_fi(a: FI, b: FI, c: FI, A: FI, B: FI, g: FI, tau_v: F, clamp_only: bool) -> int:
    """100% ALGEBRAIC (ZERO acos, ZERO cos, ZERO pi!) zero-wrapping exact rational sign test for Phi(tau) vs 2*pi!
    Since psi = theta13 + theta23 is strictly decreasing in (c13, c23), its exact extrema occur at the scalar
    endpoints (c13.hi, c23.hi) [psi_min] and (c13.lo, c23.lo) [psi_max]!
    Returns -1 (Phi < 2*pi), +1 (Phi > 2*pi or collapsed), or 0 (straddles 2*pi).
    """
    tau = FI(tau_v)
    om_w = FI(F(1)) - tau
    if om_w.hi <= 0:
        return +1
    w = FI(max(F(1, 10**18), om_w.lo), om_w.hi).cbrt().inv()
    gt = g * tau
    om_v = FI(F(1)) - gt
    if om_v.hi <= 0:
        return +1
    v = FI(max(F(1, 10**18), om_v.lo), om_v.hi).cbrt().inv()
    om_u = FI(F(1)) - (gt * B) / A
    if om_u.hi <= 0:
        return +1
    u = FI(max(F(1, 10**18), om_u.lo), om_u.hi).cbrt().inv()
    if not clamp_only and (w.lo >= a.hi + b.hi or v.lo >= a.hi + c.hi or u.lo >= b.hi + c.hi):
        return +1
    c12 = cos_monotone_fi(a, b, w)
    c13 = cos_monotone_fi(a, c, v)
    c23 = cos_monotone_fi(b, c, u)
    if not clamp_only and (c12.hi <= -1 or c13.hi <= -1 or c23.hi <= -1):
        return +1

    c12_lo = max(F(-1), min(F(1), c12.lo))
    c12_hi = max(F(-1), min(F(1), c12.hi))
    c13_lo = max(F(-1), min(F(1), c13.lo))
    c13_hi = max(F(-1), min(F(1), c13.hi))
    c23_lo = max(F(-1), min(F(1), c23.lo))
    c23_hi = max(F(-1), min(F(1), c23.hi))

    def sc_sum(x: F, y: F):
        sx = FI(sqrt_dn(max(F(0), F(1) - x * x)), sqrt_up(max(F(0), F(1) - x * x)))
        sy = FI(sqrt_dn(max(F(0), F(1) - y * y)), sqrt_up(max(F(0), F(1) - y * y)))
        ix, iy = FI(x), FI(y)
        return sx * iy + ix * sy, ix * iy - sx * sy

    # psi_max at (c13_lo, c23_lo):
    S_max, C_max = sc_sum(c13_lo, c23_lo)
    if S_max.lo > 0:
        return -1
    if c12_lo > F(-1) and c12_lo > C_max.hi:
        return -1

    # psi_min at (c13_hi, c23_hi):
    S_min, C_min = sc_sum(c13_hi, c23_hi)
    if S_min.hi < 0 and c12_hi < C_min.lo:
        return +1

    return 0


def interval_det8_fi(M_in):
    a = [[M_in[i][j] for j in range(8)] for i in range(8)]
    sign = 1
    for col in range(8):
        piv = -1
        best = F(0)
        for r in range(col, 8):
            if a[r][col].lo <= 0 <= a[r][col].hi:
                continue
            mag = min(abs(a[r][col].lo), abs(a[r][col].hi))
            if mag > best:
                best = mag
                piv = r
        if piv < 0:
            return False, None
        if piv != col:
            sign = -sign
            a[col], a[piv] = a[piv], a[col]
        inv_p = a[col][col].inv()
        for r in range(col + 1, 8):
            fac = a[r][col] * inv_p
            for j in range(col + 1, 8):
                a[r][j] = a[r][j] - fac * a[col][j]
    det = FI(F(sign))
    for i in range(8):
        det = det * a[i][i]
    return True, det


def certify_sym8_weyl_fi(M):
    """100% zero-float exact rational Decoupled Weyl + Perron-Frobenius inertia test for det(M) < 0."""
    # Exact rational midpoint matrix Mc (symmetrized)
    Mc = [[(M[i][j].lo + M[i][j].hi) / F(2) for j in range(8)] for i in range(8)]
    for i in range(8):
        for j in range(i + 1, 8):
            c = (Mc[i][j] + Mc[j][i]) / F(2)
            Mc[i][j] = Mc[j][i] = c

    # Exact rational positive diagonal d_i ~ 1 / sqrt(max(1/2, |Mc[i][i]|))
    d = [round_dn(F(1) / sqrt_up(max(F(1, 2), abs(Mc[i][i]))), 32) for i in range(8)]
    d = [max(F(1, 10**6), di) for di in d]

    # Use float ONLY to generate approximate scalar hint eigenvectors V (converted to exact Fractions!)
    # Rigor comes 100% from exact rational interval verification below!
    A = [[float(d[i] * Mc[i][j] * d[j]) for j in range(8)] for i in range(8)]
    Vf = [[1.0 if i == j else 0.0 for j in range(8)] for i in range(8)]
    for _ in range(25):
        off = sum(A[p][q] * A[p][q] for p in range(8) for q in range(p + 1, 8))
        if off < 1e-26:
            break
        for p in range(8):
            for q in range(p + 1, 8):
                apq = A[p][q]
                if abs(apq) < 1e-16:
                    continue
                tau = (A[q][q] - A[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] -= t * apq
                A[q][q] += t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(8):
                    if r != p and r != q:
                        arp, arq = A[r][p], A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
                    vrp, vrq = Vf[r][p], Vf[r][q]
                    Vf[r][p] = c * vrp - s * vrq
                    Vf[r][q] = s * vrp + c * vrq

    neg_idx = [j for j in range(8) if A[j][j] < 0.0]
    pos_idx = [j for j in range(8) if A[j][j] >= 0.0]
    if len(neg_idx) % 2 == 0:
        return False

    # Freeze exact rational hint matrix V (denominators 2^40)
    V = [[F(int(round(Vf[i][j] * (1 << 40))), 1 << 40) for j in range(8)] for i in range(8)]

    # Exact rational radius matrix Del[i][j] >= d_i * Rad[i][j] * d_j
    Del = [[d[i] * max(F(0), M[i][j].hi - Mc[i][j], Mc[i][j] - M[i][j].lo) * d[j]
            for j in range(8)] for i in range(8)]

    # Exact positive hint vector w > 0 via float power iteration, frozen to rationals
    wf = [1.0] * 8
    Delf = [[float(Del[i][j]) for j in range(8)] for i in range(8)]
    for _ in range(8):
        nw = [1e-12 + sum(Delf[i][j] * wf[j] for j in range(8)) for i in range(8)]
        mx = max(nw)
        wf = [v / mx for v in nw]
    w = [max(F(1, 10**6), F(int(round(v * (1 << 30))), 1 << 30)) for v in wf]

    # Exact rational Perron-Frobenius spectral norm bound eta >= ||D (M - Mc) D||_2
    eta = max(sum(Del[i][j] * w[j] for j in range(8)) / w[i] for i in range(8))

    # Exact scaled midpoint matrix D Mc D
    S_Mc = [[d[i] * Mc[i][j] * d[j] for j in range(8)] for i in range(8)]

    # Check negative block V_-^T (D M D) V_- < 0
    kn = len(neg_idx)
    if kn == 1:
        col = neg_idx[0]
        v = [V[i][col] for i in range(8)]
        q_val = sum(v[i] * S_Mc[i][j] * v[j] for i in range(8) for j in range(8))
        quad_del = sum(abs(v[i]) * Del[i][j] * abs(v[j]) for i in range(8) for j in range(8))
        norm2 = sum(vi * vi for vi in v)
        if not (q_val + min(quad_del, eta * norm2) < 0):
            return False
    else:
        Cn = [[sum(V[i][neg_idx[a]] * S_Mc[i][j] * V[j][neg_idx[b]]
                   for i in range(8) for j in range(8)) for b in range(kn)] for a in range(kn)]
        Gn = max(sum(abs(sum(V[m][neg_idx[a]] * V[m][neg_idx[b]] for m in range(8)))
                     for b in range(kn)) for a in range(kn))
        sh = eta * Gn
        for a in range(kn):
            r = sum(abs(Cn[a][b]) for b in range(kn) if b != a)
            if not (Cn[a][a] + r + sh < 0):
                return False

    # Check positive block V_+^T (D M D) V_+ > 0
    kp = len(pos_idx)
    Cp = [[sum(V[i][pos_idx[a]] * S_Mc[i][j] * V[j][pos_idx[b]]
               for i in range(8) for j in range(8)) for b in range(kp)] for a in range(kp)]
    Gp = max(sum(abs(sum(V[m][pos_idx[a]] * V[m][pos_idx[b]] for m in range(8)))
                 for b in range(kp)) for a in range(kp))
    sh = eta * Gp
    for a in range(kp):
        r = sum(abs(Cp[a][b]) for b in range(kp) if b != a)
        if not (Cp[a][a] - r - sh > 0):
            return False
    return True


def certify_sym_spd_ldlt_fi(C, k: int) -> bool:
    """Root-free exact rational LDL^T Cholesky SPD certificate (ZERO sqrt, ZERO float!)."""
    D = [None] * k
    L = [[FI(F(0)) for _ in range(k)] for _ in range(k)]
    for i in range(k):
        diag = C[i][i]
        for m in range(i):
            diag = diag - D[m] * L[i][m].sq()
        if not (diag.lo > 0):
            return False
        D[i] = diag
        inv_d = diag.inv()
        for j in range(i + 1, k):
            s = C[j][i]
            for m in range(i):
                s = s - D[m] * L[j][m] * L[i][m]
            L[j][i] = s * inv_d
    return True


def certify_sym8_ldlt_fi(M, vh, sm, ex_e, ey_e, inv_r3) -> bool:
    """Zero-float exact rational Direct 6-Edge Bilinear + Root-Free LDL^T Inertia Certificate for det(M) < 0."""
    Mc = [[(M[i][j].lo + M[i][j].hi) / F(2) for j in range(8)] for i in range(8)]
    for i in range(8):
        for j in range(i + 1, 8):
            c = (Mc[i][j] + Mc[j][i]) / F(2)
            Mc[i][j] = Mc[j][i] = c
    d = [max(F(1, 10**6), round_dn(F(1) / sqrt_up(max(F(1, 2), abs(Mc[i][i]))), 32)) for i in range(8)]

    # Float ONLY for untrusted hint eigenvectors V, frozen to exact Fractions before rigorous LDL^T!
    A = [[float(d[i] * Mc[i][j] * d[j]) for j in range(8)] for i in range(8)]
    Vf = [[1.0 if i == j else 0.0 for j in range(8)] for i in range(8)]
    for _ in range(25):
        off = sum(A[p][q] * A[p][q] for p in range(8) for q in range(p + 1, 8))
        if off < 1e-26:
            break
        for p in range(8):
            for q in range(p + 1, 8):
                apq = A[p][q]
                if abs(apq) < 1e-16:
                    continue
                tau = (A[q][q] - A[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] -= t * apq
                A[q][q] += t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(8):
                    if r != p and r != q:
                        arp, arq = A[r][p], A[r][q]
                        A[r][p] = A[p][r] = c * arp - s * arq
                        A[r][q] = A[q][r] = s * arp + c * arq
                    vrp, vrq = Vf[r][p], Vf[r][q]
                    Vf[r][p] = c * vrp - s * vrq
                    Vf[r][q] = s * vrp + c * vrq

    neg_idx = sorted([j for j in range(8) if A[j][j] < 0.0], key=lambda j: -A[j][j], reverse=True)
    pos_idx = sorted([j for j in range(8) if A[j][j] >= 0.0], key=lambda j: A[j][j], reverse=True)
    if len(neg_idx) % 2 == 0:
        return False

    Rad = [[max(F(0), M[i][j].hi - Mc[i][j], Mc[i][j] - M[i][j].lo) for j in range(8)] for i in range(8)]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

    def build_block(idxs, sign_mul: F):
        k = len(idxs)
        W = []
        for col in idxs:
            sc = 1.0 / math.sqrt(max(1e-12, abs(A[col][col])))
            W.append([F(int(round(float(d[r]) * Vf[r][col] * sc * (1 << 36))), 1 << 36) for r in range(8)])
        wvh = [sum(W[a][r] * vh[r] for r in range(8)) for a in range(k)]
        p_e = [[None] * k for _ in range(6)]
        q_e = [[None] * k for _ in range(6)]
        for e, (i, j) in enumerate(pairs):
            for a in range(k):
                ux = sm[j] * FI(W[a][2 * i]) - sm[i] * FI(W[a][2 * j])
                uy = sm[j] * FI(W[a][2 * i + 1]) - sm[i] * FI(W[a][2 * j + 1])
                p_e[e][a] = ux * ex_e[e] + uy * ey_e[e]
                q_e[e][a] = ux * ey_e[e] - uy * ex_e[e]
        C = [[None] * k for _ in range(k)]
        for a in range(k):
            for b in range(a, k):
                dot = sum(W[a][r] * W[b][r] for r in range(8)) + F(2) * wvh[a] * wvh[b]
                s6 = FI(dot).compact()
                for e in range(6):
                    if a == b:
                        s6 = s6 + (FI(F(2)) * p_e[e][a].sq() - q_e[e][a].sq()) * inv_r3[e]
                    else:
                        s6 = s6 + (FI(F(2)) * p_e[e][a] * p_e[e][b] - q_e[e][a] * q_e[e][b]) * inv_r3[e]
                mc_ab = sum(W[a][r] * Mc[r][c] * W[b][c] for r in range(8) for c in range(8))
                rad_ab = sum(abs(W[a][r]) * Rad[r][c] * abs(W[b][c]) for r in range(8) for c in range(8))
                lo = max(s6.lo, mc_ab - rad_ab)
                hi = min(s6.hi, mc_ab + rad_ab)
                if lo > hi:
                    return None
                iv = FI(lo, hi).compact()
                if sign_mul < 0:
                    iv = -iv
                C[a][b] = C[b][a] = iv
        return C

    Cn = build_block(neg_idx, F(-1))
    if Cn is None or not certify_sym_spd_ldlt_fi(Cn, len(neg_idx)):
        return False
    Cp = build_block(pos_idx, F(1))
    if Cp is None or not certify_sym_spd_ldlt_fi(Cp, len(pos_idx)):
        return False
    return True


# ==============================================================================
# 3b. Pure-Fraction Degree-2 3-Variable Taylor Model (TM2F) + 4x4 Symplectic K4
# ==============================================================================

class TM2F:
    """100% ZERO-FLOAT exact rational degree-2 3-variable Taylor Model!
    Monomials: c[0]=1, c[1..3]=e1,e2,e3, c[4..9]=e1^2, e1*e2, e1*e3, e2^2, e2*e3, e3^2.
    """
    __slots__ = ("c", "rad")

    def __init__(self, c, rad: F = F(0)):
        assert len(c) == 10 and rad >= 0
        self.c = c
        self.rad = rad

    @staticmethod
    def constant(v: F) -> "TM2F":
        c0, e0 = round_near_err(v)
        return TM2F([c0, F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(0)], round_up(e0))

    @staticmethod
    def from_var(idx: int, lo: F, hi: F) -> "TM2F":
        m = (lo + hi) / F(2)
        hw = (hi - lo) / F(2)
        c = [F(0)] * 10
        c[0] = m
        c[idx] = hw
        return TM2F(c, F(0))

    def compact(self) -> "TM2F":
        nc = []
        r = self.rad
        for v in self.c:
            rv, ev = round_near_err(v)
            nc.append(rv)
            r += ev
        return TM2F(nc, round_up(r) if r.denominator > (1 << (PREC_BITS + 8)) else r)

    def l1(self) -> F:
        return abs(self.c[1]) + abs(self.c[2]) + abs(self.c[3])

    def l2(self) -> F:
        return sum(abs(self.c[k]) for k in range(4, 10))

    def dev_hi(self) -> F:
        return self.l1() + self.l2() + self.rad

    def range(self) -> FI:
        lo, hi = self.c[0], self.c[0]
        for k in (4, 7, 9):
            if self.c[k] >= 0:
                hi += self.c[k]
            else:
                lo += self.c[k]
        sym = self.l1() + abs(self.c[5]) + abs(self.c[6]) + abs(self.c[8]) + self.rad
        return FI(lo - sym, hi + sym).compact()

    def __neg__(self) -> "TM2F":
        return TM2F([-v for v in self.c], self.rad)

    def __add__(self, o: "TM2F") -> "TM2F":
        return TM2F([self.c[k] + o.c[k] for k in range(10)], self.rad + o.rad).compact()

    def __sub__(self, o: "TM2F") -> "TM2F":
        return TM2F([self.c[k] - o.c[k] for k in range(10)], self.rad + o.rad).compact()

    def scale(self, s: F) -> "TM2F":
        return TM2F([v * s for v in self.c], abs(s) * self.rad).compact()

    def __mul__(self, o: "TM2F") -> "TM2F":
        a, b = self.c, o.c
        a0, b0 = a[0], b[0]
        nc = [
            a0 * b0,
            a0 * b[1] + a[1] * b0,
            a0 * b[2] + a[2] * b0,
            a0 * b[3] + a[3] * b0,
            a0 * b[4] + a[4] * b0 + a[1] * b[1],
            a0 * b[5] + a[5] * b0 + a[1] * b[2] + a[2] * b[1],
            a0 * b[6] + a[6] * b0 + a[1] * b[3] + a[3] * b[1],
            a0 * b[7] + a[7] * b0 + a[2] * b[2],
            a0 * b[8] + a[8] * b0 + a[2] * b[3] + a[3] * b[2],
            a0 * b[9] + a[9] * b0 + a[3] * b[3],
        ]
        L1a, L2a = self.l1(), self.l2()
        L1b, L2b = o.l1(), o.l2()
        r = abs(a0) * o.rad + abs(b0) * self.rad \
          + L1a * L2b + L2a * L1b + L2a * L2b \
          + (L1a + L2a) * o.rad + self.rad * (L1b + L2b) + self.rad * o.rad
        return TM2F(nc, r).compact()

    def sq(self) -> "TM2F":
        return self * self


def tm2f_univar(a: TM2F, f0: FI, fp0: FI, hfpp0: FI, sixth_M3: F) -> TM2F:
    d = TM2F([F(0)] + a.c[1:], a.rad)
    d2 = d * d
    nc = [F(0)] * 10
    r = F(0)
    v0 = f0 + hfpp0 * FI(d2.c[0])
    m0 = v0.mid()
    nc[0] = m0
    r += max(v0.hi - m0, m0 - v0.lo)
    for k in range(1, 10):
        vk = fp0 * FI(d.c[k]) + hfpp0 * FI(d2.c[k])
        mk = vk.mid()
        nc[k] = mk
        r += max(vk.hi - mk, mk - vk.lo)
    da = a.dev_hi()
    r += fp0.abs_hi() * d.rad + hfpp0.abs_hi() * d2.rad + sixth_M3 * (da ** 3)
    return TM2F(nc, r).compact()


def tm2f_inv(a: TM2F):
    rng = a.range()
    if not (rng.lo > F(1, 10**12) or rng.hi < F(-1, 10**12)):
        return None
    lo = rng.lo if rng.lo > 0 else -rng.hi
    x0 = FI(a.c[0])
    ix = x0.inv()
    ix2 = ix.sq()
    return tm2f_univar(a, ix, -ix2, ix2 * ix, F(1) / (lo ** 4))


def tm2f_sqrt(a: TM2F):
    rng = a.range()
    if not (rng.lo > F(1, 10**12)):
        return None
    x0 = FI(a.c[0])
    s0 = x0.sqrt()
    fp = (FI(F(2)) * s0).inv()
    hfpp = -(FI(F(8)) * x0 * s0).inv()
    slo = sqrt_dn(rng.lo)
    return tm2f_univar(a, s0, fp, hfpp, F(1) / (F(16) * rng.lo * rng.lo * slo))


def tm2f_inv_cbrt(a: TM2F):
    rng = a.range()
    if not (rng.lo > F(1, 10**12)):
        return None
    x0 = FI(a.c[0])
    f0 = x0.cbrt().inv()
    ix = x0.inv()
    fp = -(f0 * ix) * FI(F(1, 3))
    hfpp = (f0 * ix.sq()) * FI(F(2, 9))
    clo = cbrt_dn(rng.lo)
    return tm2f_univar(a, f0, fp, hfpp, F(14) / (F(81) * (rng.lo ** 3) * clo))


def tm2f_inv_cube(a: TM2F):
    rng = a.range()
    if not (rng.lo > F(1, 10**12)):
        return None
    x0 = FI(a.c[0])
    ix = x0.inv()
    ix2 = ix.sq()
    ix3 = ix2 * ix
    return tm2f_univar(a, ix3, -FI(F(3)) * ix2 * ix2, FI(F(6)) * ix3 * ix2, F(10) / (rng.lo ** 6))


def tm2f_div(a: TM2F, b: TM2F):
    ib = tm2f_inv(b)
    return None if ib is None else (a * ib)


def eval_F_dF_tm2f(a: TM2F, B: TM2F, g: TM2F, tau: TM2F):
    one = TM2F.constant(F(1))
    ic_a = tm2f_inv_cube(a)
    b = tm2f_inv_cbrt(one + B)
    c = tm2f_inv_cbrt(one + g * B)
    if ic_a is None or b is None or c is None:
        return None
    A = ic_a - one
    omw = one - tau
    omv = one - g * tau
    gBA = tm2f_div(g * B, A)
    if gBA is None:
        return None
    omu = one - gBA * tau
    w, v, u = tm2f_inv_cbrt(omw), tm2f_inv_cbrt(omv), tm2f_inv_cbrt(omu)
    if w is None or v is None or u is None:
        return None
    c12 = tm2f_div(a.sq() + b.sq() - w.sq(), (a * b).scale(F(2)))
    c13 = tm2f_div(a.sq() + c.sq() - v.sq(), (a * c).scale(F(2)))
    c23 = tm2f_div(b.sq() + c.sq() - u.sq(), (b * c).scale(F(2)))
    if c12 is None or c13 is None or c23 is None:
        return None
    s13 = tm2f_sqrt(one - c13.sq())
    s23 = tm2f_sqrt(one - c23.sq())
    if s13 is None or s23 is None:
        return None
    F_val = c12 - (c13 * c23 - s13 * s23)
    dc12 = tm2f_div(-w.sq(), (a * b * omw).scale(F(3)))
    dc13 = tm2f_div(-(g * v.sq()), (a * c * omv).scale(F(3)))
    dc23 = tm2f_div(-(gBA * u.sq()), (b * c * omu).scale(F(3)))
    t1 = tm2f_div(c13 * s23, s13)
    t2 = tm2f_div(c23 * s13, s23)
    if dc12 is None or dc13 is None or dc23 is None or t1 is None or t2 is None:
        return None
    dFdt = dc12 - ((c23 + t1) * dc13 + (c13 + t2) * dc23)
    return F_val, dFdt


def certify_tm2_k4_fi(a0: F, a1: F, B0: F, B1: F, g0: F, g1: F, tlo: F, thi: F, R0: F):
    """100% ZERO-FLOAT exact rational TM2F + Exact MVT Krawczyk + 4x4 Symplectic K4 certifier!"""
    one = TM2F.constant(F(1))
    a = TM2F.from_var(1, a0, a1)
    B = TM2F.from_var(2, B0, B1)
    g = TM2F.from_var(3, g0, g1)

    # 1. Untrusted degree-2 polynomial hint tau_p (pure Fraction polynomial!)
    tau_p = TM2F.constant((tlo + thi) / F(2))
    for _ in range(2):
        res_h = eval_F_dF_tm2f(a, B, g, tau_p)
        if res_h is None:
            return None
        step = tm2f_div(res_h[0], res_h[1])
        if step is None:
            return None
        tau_p = TM2F((tau_p - step).c, F(0))

    # 2. Rigorous 2-step Exact MVT Krawczyk enclosing tau*(a, B, g) from exact bracket [tlo, thi]
    tp_rng = tau_p.range()
    delta_max = max(thi - tp_rng.lo, tp_rng.hi - tlo)
    if delta_max > F(1, 4):
        return None
    tau_cert = tau_p
    for _ in range(2):
        rp = eval_F_dF_tm2f(a, B, g, tau_p)
        rh = eval_F_dF_tm2f(a, B, g, TM2F(tau_p.c, delta_max))
        if rp is None or rh is None:
            return None
        delta_tm = tm2f_div(-rp[0], rh[1])
        if delta_tm is None:
            return None
        tau_cert = tau_p + delta_tm
        dr = delta_tm.range()
        delta_max = max(abs(dr.lo), abs(dr.hi))
        if delta_max > F(1, 4):
            return None

    # 3. Exact geometry, masses, and complex orthonormal symplectic basis in pure Fraction TM2F
    ic_a = tm2f_inv_cube(a)
    b = tm2f_inv_cbrt(one + B)
    c = tm2f_inv_cbrt(one + g * B)
    if ic_a is None or b is None or c is None:
        return None
    A = ic_a - one
    gBtau_A = tm2f_div(g * B * tau_cert, A)
    if gBtau_A is None:
        return None
    w = tm2f_inv_cbrt(one - tau_cert)
    v = tm2f_inv_cbrt(one - g * tau_cert)
    u = tm2f_inv_cbrt(one - gBtau_A)
    if w is None or v is None or u is None:
        return None
    c12 = tm2f_div(a.sq() + b.sq() - w.sq(), (a * b).scale(F(2)))
    c13 = tm2f_div(a.sq() + c.sq() - v.sq(), (a * c).scale(F(2)))
    c23 = tm2f_div(b.sq() + c.sq() - u.sq(), (b * c).scale(F(2)))
    if c12 is None or c13 is None or c23 is None:
        return None
    s13 = tm2f_sqrt(one - c13.sq())
    s23 = tm2f_sqrt(one - c23.sq())
    if s13 is None or s23 is None:
        return None
    s12 = -(s13 * c23 + c13 * s23)
    if not (s12.range().lo > 0):
        return None

    D1 = (b * c * s23).scale(F(1, 2))
    D2 = (a * c * s13).scale(F(1, 2))
    D3 = (a * b * s12).scale(F(1, 2))
    D4 = D1 + D2 + D3
    if g0 > F(1, 10**6):
        Q = tm2f_div(A, g)
        if Q is None:
            return None
        mh = [D1 * B, D2 * A, D3 * Q, D4 * tau_cert]
    else:
        mh = [D1 * g * B, D2 * A * g, D3 * A, D4 * g * tau_cert]
    invM = tm2f_inv(mh[0] + mh[1] + mh[2] + mh[3])
    if invM is None:
        return None
    m = [mh[0] * invM, mh[1] * invM, mh[2] * invM, None]
    m[3] = one - m[0] - m[1] - m[2]
    for mi in m:
        lo_m = mi.range().lo
        if lo_m > 0 and lo_m > R0 * (F(1) - lo_m):
            return "R>R0"
    sm = [tm2f_sqrt(mi) for mi in m]
    if any(s is None for s in sm):
        return None

    zero = TM2F.constant(F(0))
    qx = [a, b * c12, c * c13, zero]
    qy = [zero, b * s12, -(c * s13), zero]
    cx = m[0] * qx[0] + m[1] * qx[1] + m[2] * qx[2]
    cy = m[1] * qy[1] + m[2] * qy[2]
    Imom = m[0] * a.sq() + m[1] * b.sq() + m[2] * c.sq() - cx.sq() - cy.sq()
    sI = tm2f_sqrt(Imom)
    inv_sI = None if sI is None else tm2f_inv(sI)
    if inv_sI is None:
        return None
    w1r = [sm[i] for i in range(4)]
    w1i = [zero] * 4
    w2r = [sm[i] * (qx[i] - cx) * inv_sI for i in range(4)]
    w2i = [sm[i] * (qy[i] - cy) * inv_sI for i in range(4)]

    # Untrusted float midpoint hints w30, w40 frozen to exact Fractions
    u1r = [float(w1r[i].c[0]) for i in range(4)]
    u1i = [0.0] * 4
    u2r = [float(w2r[i].c[0]) for i in range(4)]
    u2i = [float(w2i[i].c[0]) for i in range(4)]
    cand_r, cand_i, cnorm = [], [], []
    for k in range(4):
        cr = [1.0 if i == k else 0.0 for i in range(4)]
        ci = [0.0] * 4
        d1r, d1i = u1r[k], -u1i[k]
        d2r, d2i = u2r[k], -u2i[k]
        for i in range(4):
            cr[i] -= (d1r * u1r[i] - d1i * u1i[i]) + (d2r * u2r[i] - d2i * u2i[i])
            ci[i] -= (d1r * u1i[i] + d1i * u1r[i]) + (d2r * u2i[i] + d2i * u2r[i])
        cand_r.append(cr)
        cand_i.append(ci)
        cnorm.append(sum(cr[i] ** 2 + ci[i] ** 2 for i in range(4)))
    best1 = max(range(4), key=lambda k: cnorm[k])
    if cnorm[best1] <= 1e-8:
        return None
    invn1 = 1.0 / math.sqrt(cnorm[best1])
    w30r = [cand_r[best1][i] * invn1 for i in range(4)]
    w30i = [cand_i[best1][i] * invn1 for i in range(4)]
    best2n, w40r, w40i = -1.0, None, None
    for k in range(4):
        if k == best1:
            continue
        dr = sum(w30r[i] * cand_r[k][i] + w30i[i] * cand_i[k][i] for i in range(4))
        di = sum(w30r[i] * cand_i[k][i] - w30i[i] * cand_r[k][i] for i in range(4))
        tr = [cand_r[k][i] - (dr * w30r[i] - di * w30i[i]) for i in range(4)]
        ti = [cand_i[k][i] - (dr * w30i[i] + di * w30r[i]) for i in range(4)]
        n2 = sum(tr[i] ** 2 + ti[i] ** 2 for i in range(4))
        if n2 > best2n:
            best2n, w40r, w40i = n2, tr, ti
    if best2n <= 1e-8:
        return None
    invn2 = 1.0 / math.sqrt(best2n)
    w40r = [v * invn2 for v in w40r]
    w40i = [v * invn2 for v in w40i]

    def hdot(ur, ui, vr, vi):
        dr, di = zero, zero
        for i in range(4):
            dr = dr + ur[i] * vr[i] + ui[i] * vi[i]
            di = di + ur[i] * vi[i] - ui[i] * vr[i]
        return dr, di

    w3r = [TM2F.constant(F(int(round(v * (1 << 36))), 1 << 36)) for v in w30r]
    w3i = [TM2F.constant(F(int(round(v * (1 << 36))), 1 << 36)) for v in w30i]
    p1r, p1i = hdot(w1r, w1i, w3r, w3i)
    p2r, p2i = hdot(w2r, w2i, w3r, w3i)
    n3sq = zero
    for i in range(4):
        w3r[i] = w3r[i] - (p1r * w1r[i] - p1i * w1i[i]) - (p2r * w2r[i] - p2i * w2i[i])
        w3i[i] = w3i[i] - (p1r * w1i[i] + p1i * w1r[i]) - (p2r * w2i[i] + p2i * w2r[i])
        n3sq = n3sq + w3r[i].sq() + w3i[i].sq()
    sn3 = tm2f_sqrt(n3sq)
    inv_n3 = None if sn3 is None else tm2f_inv(sn3)
    if inv_n3 is None:
        return None
    w3r = [x * inv_n3 for x in w3r]
    w3i = [x * inv_n3 for x in w3i]

    w4r = [TM2F.constant(F(int(round(v * (1 << 36))), 1 << 36)) for v in w40r]
    w4i = [TM2F.constant(F(int(round(v * (1 << 36))), 1 << 36)) for v in w40i]
    p1r, p1i = hdot(w1r, w1i, w4r, w4i)
    p2r, p2i = hdot(w2r, w2i, w4r, w4i)
    p3r, p3i = hdot(w3r, w3i, w4r, w4i)
    n4sq = zero
    for i in range(4):
        w4r[i] = w4r[i] - (p1r * w1r[i] - p1i * w1i[i]) - (p2r * w2r[i] - p2i * w2i[i]) - (p3r * w3r[i] - p3i * w3i[i])
        w4i[i] = w4i[i] - (p1r * w1i[i] + p1i * w1r[i]) - (p2r * w2i[i] + p2i * w2r[i]) - (p3r * w3i[i] + p3i * w3r[i])
        n4sq = n4sq + w4r[i].sq() + w4i[i].sq()
    sn4 = tm2f_sqrt(n4sq)
    inv_n4 = None if sn4 is None else tm2f_inv(sn4)
    if inv_n4 is None:
        return None
    w4r = [x * inv_n4 for x in w4r]
    w4i = [x * inv_n4 for x in w4i]

    vx = [[w3r[i], -w3i[i], w4r[i], -w4i[i]] for i in range(4)]
    vy = [[w3i[i], w3r[i], w4i[i], w4r[i]] for i in range(4)]
    re = [w, v, a, u, b, c]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    K4 = [[one if r == col else zero for col in range(4)] for r in range(4)]
    for e, (i, j) in enumerate(pairs):
        ir = tm2f_inv(re[e])
        ir3 = tm2f_inv_cube(re[e])
        if ir is None or ir3 is None:
            return None
        ex = (qx[i] - qx[j]) * ir
        ey = (qy[i] - qy[j]) * ir
        pp, qq = [], []
        for col in range(4):
            ux = sm[j] * vx[i][col] - sm[i] * vx[j][col]
            uy = sm[j] * vy[i][col] - sm[i] * vy[j][col]
            pp.append(ux * ex + uy * ey)
            qq.append(ux * ey - uy * ex)
        for r in range(4):
            for col in range(r, 4):
                term = (pp[r].sq().scale(F(2)) - qq[r].sq()) if r == col else ((pp[r] * pp[col]).scale(F(2)) - qq[r] * qq[col])
                K4[r][col] = K4[r][col] + term * ir3
                if col != r:
                    K4[col][r] = K4[r][col]

    def det2(x00, x01, x10, x11):
        return x00 * x11 - x01 * x10

    def det3(d0, d1, d2):
        return K4[d0][d0] * det2(K4[d1][d1], K4[d1][d2], K4[d2][d1], K4[d2][d2]) \
             - K4[d0][d1] * det2(K4[d1][d0], K4[d1][d2], K4[d2][d0], K4[d2][d2]) \
             + K4[d0][d2] * det2(K4[d1][d0], K4[d1][d1], K4[d2][d0], K4[d2][d1])

    trK = K4[0][0] + K4[1][1] + K4[2][2] + K4[3][3]
    e2 = zero
    for i in range(4):
        for j in range(i + 1, 4):
            e2 = e2 + (K4[i][i] * K4[j][j] - K4[i][j].sq())
    e3 = det3(1, 2, 3) + det3(0, 2, 3) + det3(0, 1, 3) + det3(0, 1, 2)
    detA = det2(K4[0][0], K4[0][1], K4[1][0], K4[1][1])
    detC = det2(K4[2][2], K4[2][3], K4[3][2], K4[3][3])
    detB = det2(K4[0][2], K4[0][3], K4[1][2], K4[1][3])
    m02 = det2(K4[0][0], K4[0][2], K4[1][0], K4[1][2])
    m03 = det2(K4[0][0], K4[0][3], K4[1][0], K4[1][3])
    m12 = det2(K4[0][1], K4[0][2], K4[1][1], K4[1][2])
    m13 = det2(K4[0][1], K4[0][3], K4[1][1], K4[1][3])
    n13 = det2(K4[2][1], K4[2][3], K4[3][1], K4[3][3])
    n12 = det2(K4[2][1], K4[2][2], K4[3][1], K4[3][2])
    n03 = det2(K4[2][0], K4[2][3], K4[3][0], K4[3][3])
    n02 = det2(K4[2][0], K4[2][2], K4[3][0], K4[3][2])
    n01 = det2(K4[2][0], K4[2][1], K4[3][0], K4[3][1])

    c1 = TM2F.constant(F(8)) - trK
    c2 = e2 - trK.scale(F(4)) + TM2F.constant(F(16))
    c3 = -e3 + (detA + detC + detB.scale(F(2))).scale(F(4))
    c4 = detA * detC - m02 * n13 + m03 * n12 + m12 * n03 - m13 * n02 + detB * n01

    if c1.range().hi < 0:
        return "tm2:c1<0"
    if c4.range().hi < 0:
        return "tm2:c4<0"
    if c3.range().hi < 0:
        return "tm2:c3<0"
    if c2.range().hi < 0:
        return "tm2:c2<0"
    if (c1.sq().scale(F(3)) - c2.scale(F(8))).range().hi < 0:
        return "tm2:D_CS<0"
    if (c1 * c2 - c3.scale(F(6))).range().hi < 0:
        return "tm2:mac<0"
    if (c2.sq().scale(F(4)) - (c1 * c3).scale(F(9))).range().hi < 0:
        return "tm2:newt2<0"
    if (c3.sq().scale(F(3)) - (c2 * c4).scale(F(8))).range().hi < 0:
        return "tm2:newt3<0"
    p = c2.sq() - (c1 * c3).scale(F(3)) + c4.scale(F(12))
    q = (c2.sq() * c2).scale(F(2)) - (c1 * c2 * c3).scale(F(9)) \
      + (c1.sq() * c4).scale(F(27)) + c3.sq().scale(F(27)) - (c2 * c4).scale(F(72))
    disc27 = (p.sq() * p).scale(F(4)) - q.sq()
    if disc27.range().hi < 0:
        return "tm2:disc<0"
    return None


def audit_concave_box(a_lo: F, a_hi: F, B_lo: F, B_hi: F, g_lo: F, g_hi: F, R0: F):
    """Independently certify a concave box in 100% exact Fraction interval arithmetic."""
    a, B, g = FI(a_lo, a_hi), FI(B_lo, B_hi), FI(g_lo, g_hi)
    A = a.cube().inv() - FI(F(1))
    if B.lo > A.hi:
        return "geom"
    B = FI(B.lo, min(B.hi, A.hi))
    b = (FI(F(1)) + B).cbrt().inv()
    if b.hi < a.lo or a.hi + b.hi <= F(1):
        return "geom"
    b_min = max(a.lo, F(1) - a.hi)
    if b.hi <= b_min and b_min > a.lo:
        return "geom"
    b = FI(max(b.lo, b_min), b.hi)
    B_fb = b.cube().inv() - FI(F(1))
    if max(B.lo, max(F(0), B_fb.lo)) > min(B.hi, B_fb.hi):
        return "geom"
    B = FI(max(B.lo, max(F(0), B_fb.lo)), min(B.hi, B_fb.hi))
    c = (FI(F(1)) + g * B).cbrt().inv()
    c = FI(max(c.lo, b.lo), min(F(1), c.hi))
    if c.lo > c.hi:
        return "geom"

    ab_hi = a.hi + b.hi
    if ab_hi <= F(1):
        return "geom"
    tau_cap = min(F(7, 8), F(1) - F(1) / (ab_hi ** 3))
    if tau_cap <= 0:
        return "geom"

    if eval_concave_phi_sign_fi(a, b, c, A, B, g, F(0), True) == +1:
        return "geom"
    if eval_concave_phi_sign_fi(a, b, c, A, B, g, tau_cap, True) == -1:
        return "geom"

    bis_tol = max(F(1, 10**12), tau_cap / F(50000))
    lo, hi = F(0), tau_cap
    for _ in range(28):
        if hi - lo <= bis_tol:
            break
        mid = (lo + hi) / F(2)
        if eval_concave_phi_sign_fi(a, b, c, A, B, g, mid, False) == -1:
            lo = mid
        else:
            hi = mid
    tau_lo = lo

    lo, hi = tau_lo, tau_cap
    for _ in range(28):
        if hi - lo <= bis_tol:
            break
        mid = (lo + hi) / F(2)
        if eval_concave_phi_sign_fi(a, b, c, A, B, g, mid, False) == +1:
            hi = mid
        else:
            lo = mid
    tau_hi = hi
    if tau_lo > tau_hi:
        return "geom"

    tau = FI(tau_lo, tau_hi)
    om_w = FI(F(1)) - tau
    om_v = FI(F(1)) - g * tau
    om_u = FI(F(1)) - (g * tau * B) / A
    if om_w.lo <= 0 or om_v.lo <= 0 or om_u.lo <= 0:
        return "UNRESOLVED"
    w, v, u = om_w.cbrt().inv(), om_v.cbrt().inv(), om_u.cbrt().inv()
    if w.lo >= a.hi + b.hi or v.lo >= a.hi + c.hi or u.lo >= b.hi + c.hi:
        return "geom"

    c12 = cos_monotone_fi(a, b, w)
    c13 = cos_monotone_fi(a, c, v)
    c23 = cos_monotone_fi(b, c, u)
    if c12.hi <= -1 or c13.hi <= -1 or c23.hi <= -1 or c12.lo >= 1 or c13.lo >= 1 or c23.lo >= 1:
        return "geom"
    c12 = FI(max(F(-1), c12.lo), min(F(1), c12.hi))
    c13 = FI(max(F(-1), c13.lo), min(F(1), c13.hi))
    c23 = FI(max(F(-1), c23.lo), min(F(1), c23.hi))

    def sfc(cs: FI) -> FI:
        s2 = FI(F(1)) - cs.sq()
        return FI(max(F(0), s2.lo), max(F(0), s2.hi)).sqrt()

    def isect(x: FI, y: FI):
        lo_, hi_ = max(x.lo, y.lo), min(x.hi, y.hi)
        return None if lo_ > hi_ else FI(lo_, hi_)

    s12, s13, s23 = sfc(c12), sfc(c13), sfc(c23)
    s12 = isect(s12, -(s13 * c23 + c13 * s23))
    if s12 is None or s12.hi <= 0:
        return "geom"
    s12 = FI(max(F(0), s12.lo), min(F(1), s12.hi))
    s13 = isect(s13, -(s12 * c23 + c12 * s23))
    if s13 is None or s13.hi <= 0:
        return "geom"
    s13 = FI(max(F(0), s13.lo), min(F(1), s13.hi))
    s23 = isect(s23, -(s12 * c13 + c12 * s13))
    if s23 is None or s23.hi <= 0:
        return "geom"
    s23 = FI(max(F(0), s23.lo), min(F(1), s23.hi))
    c12 = isect(c12, c13 * c23 - s13 * s23)
    c13 = isect(c13, c12 * c23 - s12 * s23) if c12 else None
    c23 = isect(c23, c12 * c13 - s12 * s13) if c13 else None
    if c23 is None:
        return "geom"

    half = FI(F(1, 2))
    D1 = half * b * c * s23
    D2 = half * a * c * s13
    D3 = half * a * b * s12
    D4 = D1 + D2 + D3
    mh = [D1 * g * B, D2 * A * g, D3 * A, D4 * g * tau]
    if sum(x.lo for x in mh) <= 0:
        return "UNRESOLVED"
    for i in range(4):
        rh = sum(mh[j].hi for j in range(4) if j != i)
        if (rh == 0 and mh[i].lo > 0) or (rh > 0 and mh[i].lo > R0 * rh):
            return "R>R0"

    m = []
    for i in range(4):
        rl = sum(mh[j].lo for j in range(4) if j != i)
        rh = sum(mh[j].hi for j in range(4) if j != i)
        lo = (mh[i].lo / (mh[i].lo + rh)) if mh[i].lo > 0 else F(0)
        hi = (mh[i].hi / (mh[i].hi + rl)) if rl > 0 else F(1)
        m.append(FI(max(F(0), lo), min(F(1), hi)).compact())
    if g.lo > 0:
        Q = A / g
        if B.hi <= A.hi <= Q.hi and D1.lo >= 0:
            def r4_lo_at(d2v):
                num = (D1.lo + d2v + D3.hi) * tau.lo
                den = D1.lo * B.hi + d2v * A.hi + D3.hi * Q.hi
                return (num / den) if den > 0 else F(0)
            R4_lo = min(r4_lo_at(D2.lo), r4_lo_at(D2.hi))
            if R4_lo > R0:
                return "R>R0"
            m[3] = FI(max(m[3].lo, R4_lo / (F(1) + R4_lo)), m[3].hi).compact()
        if B.lo <= A.lo <= Q.lo and D3.lo >= 0:
            def r4_hi_at(d2v):
                num = (D1.hi + d2v + D3.lo) * tau.hi
                den = D1.hi * B.lo + d2v * A.lo + D3.lo * Q.lo
                return (num / den) if den > 0 else None
            r_a, r_b = r4_hi_at(D2.lo), r4_hi_at(D2.hi)
            if r_a is not None and r_b is not None:
                R4_hi = max(r_a, r_b)
                m[3] = FI(m[3].lo, min(m[3].hi, R4_hi / (F(1) + R4_hi))).compact()
        # Monotone canceled-g bounds on m0, m1, m2
        for idx_, (Di, Xi) in enumerate(((D1, B), (D2, A), (D3, Q))):
            n_lo = Di.lo * Xi.lo
            d_hi = (D1.lo * (B.lo + tau.hi) if idx_ == 0 else D1.hi * (B.hi + tau.hi)) \
                 + (D2.lo * (A.lo + tau.hi) if idx_ == 1 else D2.hi * (A.hi + tau.hi)) \
                 + (D3.lo * (Q.lo + tau.hi) if idx_ == 2 else D3.hi * (Q.hi + tau.hi))
            n_hi = Di.hi * Xi.hi
            d_lo = (D1.hi * (B.hi + tau.lo) if idx_ == 0 else D1.lo * (B.lo + tau.lo)) \
                 + (D2.hi * (A.hi + tau.lo) if idx_ == 1 else D2.lo * (A.lo + tau.lo)) \
                 + (D3.hi * (Q.hi + tau.lo) if idx_ == 2 else D3.lo * (Q.lo + tau.lo))
            lo_new = max(m[idx_].lo, n_lo / d_hi) if d_hi > 0 else m[idx_].lo
            hi_new = min(m[idx_].hi, n_hi / d_lo) if d_lo > 0 else m[idx_].hi
            if lo_new > hi_new:
                return "geom"
            m[idx_] = FI(lo_new, hi_new).compact()
        for mi in m:
            if mi.lo > mi.hi:
                return "geom"
            if mi.lo > 0 and mi.lo > R0 * (F(1) - mi.lo):
                return "R>R0"
    sm = [mi.sqrt() for mi in m]

    re = [w, v, a, u, b, c]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    inv_r3 = [r.cube().inv() for r in re]
    trH = FI(F(0))
    for e, (i, j) in enumerate(pairs):
        trH = trH + (m[i] + m[j]) * inv_r3[e]
    if F(2) * trH.lo - F(10) > 0:
        return "T2>0"

    qx = [a, b * c12, c * c13, FI(F(0))]
    qy = [FI(F(0)), b * s12, -(c * s13), FI(F(0))]
    H = [[FI(F(0)) for _ in range(8)] for _ in range(8)]
    ex_e, ey_e = [], []
    for e, (i, j) in enumerate(pairs):
        inv_r = re[e].inv()
        ex = (qx[i] - qx[j]) * inv_r
        ey = (qy[i] - qy[j]) * inv_r
        if ex.lo > F(1) or ex.hi < F(-1) or ey.lo > F(1) or ey.hi < F(-1):
            return "geom"
        ex = FI(max(F(-1), ex.lo), min(F(1), ex.hi))
        ey = FI(max(F(-1), ey.lo), min(F(1), ey.hi))
        ex_e.append(ex)
        ey_e.append(ey)
        p00 = (FI(F(3)) * ex.sq() - FI(F(1))) * inv_r3[e]
        p01 = (FI(F(3)) * ex * ey) * inv_r3[e]
        p11 = (FI(F(3)) * ey.sq() - FI(F(1))) * inv_r3[e]
        mi, mj, sij = m[i], m[j], sm[i] * sm[j]
        H[2*i][2*i] = H[2*i][2*i] + mj * p00
        H[2*i][2*i+1] = H[2*i][2*i+1] + mj * p01
        H[2*i+1][2*i] = H[2*i][2*i+1]
        H[2*i+1][2*i+1] = H[2*i+1][2*i+1] + mj * p11
        H[2*j][2*j] = H[2*j][2*j] + mi * p00
        H[2*j][2*j+1] = H[2*j][2*j+1] + mi * p01
        H[2*j+1][2*j] = H[2*j][2*j+1]
        H[2*j+1][2*j+1] = H[2*j+1][2*j+1] + mi * p11
        H[2*i][2*j] = H[2*i][2*j] - sij * p00
        H[2*i][2*j+1] = H[2*i][2*j+1] - sij * p01
        H[2*i+1][2*j] = H[2*i+1][2*j] - sij * p01
        H[2*i+1][2*j+1] = H[2*i+1][2*j+1] - sij * p11
        H[2*j][2*i] = H[2*i][2*j]
        H[2*j][2*i+1] = H[2*i+1][2*j]
        H[2*j+1][2*i] = H[2*i][2*j+1]
        H[2*j+1][2*i+1] = H[2*i+1][2*j+1]

    trH2 = FI(F(0))
    for r in range(8):
        trH2 = trH2 + H[r][r].sq()
        for col in range(r + 1, 8):
            trH2 = trH2 + FI(F(2)) * H[r][col].sq()
    trH_lo = max(F(0), trH.lo)
    if F(4) * trH2.hi - trH_lo * (trH_lo + F(14)) - F(5) < 0:
        return "D_CS<0"

    K = [[H[r][col] + (FI(F(1)) if r == col else FI(F(0))) for col in range(8)] for r in range(8)]

    # Exact rank-1 constant shift M = K + 2 v_hat v_hat^T
    cx = sum(m[i].mid() * qx[i].mid() for i in range(4))
    cy = sum(m[i].mid() * qy[i].mid() for i in range(4))
    vh_raw = []
    for i in range(4):
        vh_raw.append(-sm[i].mid() * (qy[i].mid() - cy))
        vh_raw.append(sm[i].mid() * (qx[i].mid() - cx))
    vn = sqrt_up(sum(x * x for x in vh_raw))
    vh = [round_dn(x / vn, 32) if vn > 0 else F(0) for x in vh_raw]
    M = [[K[r][col] + FI(F(2) * vh[r] * vh[col]) for col in range(8)] for r in range(8)]

    ok_ge, detM = interval_det8_fi(M)
    if ok_ge and detM.hi < 0:
        return "c4<0"
    if certify_sym8_ldlt_fi(M, vh, sm, ex_e, ey_e, inv_r3):
        return "c4<0"
    if certify_sym8_weyl_fi(M):
        return "c4<0"

    # c2 and centered Taylor c3(Kc + E) via exact zero-projection T6 (zero cancellation loss!)
    s1 = trH - FI(F(5))
    s2 = trH2 - FI(F(6)) * trH + FI(F(5))
    c2 = (s1.sq() - s2) * FI(F(1, 2))
    if c2.hi < 0:
        return "c2<0"

    Kc = [[(K[r][col].lo + K[r][col].hi) / F(2) for col in range(8)] for r in range(8)]
    for r in range(8):
        for col in range(r + 1, 8):
            c_m = (Kc[r][col] + Kc[col][r]) / F(2)
            Kc[r][col] = Kc[col][r] = c_m
    E = [[FI(K[r][col].lo - Kc[r][col], K[r][col].hi - Kc[r][col]).compact() for col in range(8)] for r in range(8)]

    Kc2 = [[sum(Kc[r][k] * Kc[k][col] for k in range(8)) for col in range(8)] for r in range(8)]
    trKc = sum(Kc[r][r] for r in range(8))
    trKc2 = sum(Kc2[r][r] for r in range(8))
    trKc3 = sum(Kc2[r][r] * Kc[r][r] for r in range(8)) + F(2) * sum(Kc2[r][col] * Kc[r][col] for r in range(8) for col in range(r + 1, 8))
    JKc = [[F(0)] * 8 for _ in range(8)]
    for i in range(4):
        for b_ in range(8):
            JKc[2 * i][b_] = -Kc[2 * i + 1][b_]
            JKc[2 * i + 1][b_] = Kc[2 * i][b_]
    JKcJ = [[F(0)] * 8 for _ in range(8)]
    for a_ in range(8):
        for j in range(4):
            JKcJ[a_][2 * j] = JKc[a_][2 * j + 1]
            JKcJ[a_][2 * j + 1] = -JKc[a_][2 * j]
    trKcJKcJ = sum(Kc[r][col] * JKcJ[col][r] for r in range(8) for col in range(8))

    s1c = trKc - F(13)
    s2c = trKc2 - F(8) * trKc + F(61)
    T6c = F(2) * trKc3 - F(24) * trKc2 + F(96) * trKc + F(12) * trKcJKcJ - F(506)
    F0 = FI(s1c ** 3 - F(3) * s1c * s2c + T6c).compact()

    cI = F(3) * s1c * s1c - F(3) * s2c + F(24) * s1c + F(96)
    cK = -F(6) * s1c - F(48)
    F1 = FI(F(0))
    for r in range(8):
        Gaa = cI + cK * Kc[r][r] + F(6) * Kc2[r][r] + F(24) * JKcJ[r][r]
        F1 = F1 + FI(Gaa).compact() * E[r][r]
        for col in range(r + 1, 8):
            Gab = cK * Kc[r][col] + F(6) * Kc2[r][col] + F(24) * JKcJ[r][col]
            F1 = F1 + FI(F(2) * Gab).compact() * E[r][col]

    d1 = sum((E[r][r] for r in range(8)), FI(F(0)))
    d2_lin = FI(F(0))
    for r in range(8):
        d2_lin = d2_lin + FI(F(2) * Kc[r][r] - F(8)).compact() * E[r][r]
        for col in range(r + 1, 8):
            d2_lin = d2_lin + FI(F(4) * Kc[r][col]).compact() * E[r][col]
    E2 = [[FI(F(0)) for _ in range(8)] for _ in range(8)]
    for r in range(8):
        E2[r][r] = sum((E[r][k].sq() for k in range(8)), FI(F(0)))
        for col in range(r + 1, 8):
            s_ = sum((E[r][k] * E[k][col] for k in range(8)), FI(F(0)))
            E2[r][col] = E2[col][r] = s_
    trE2 = sum((E2[r][r] for r in range(8)), FI(F(0)))
    trKcE2 = sum((FI(Kc[r][r]).compact() * E2[r][r] for r in range(8)), FI(F(0))) + sum(
        (FI(F(2) * Kc[r][col]).compact() * E2[r][col] for r in range(8) for col in range(r + 1, 8)), FI(F(0))
    )
    trE3 = sum((E[r][r] * E2[r][r] for r in range(8)), FI(F(0))) + sum(
        (FI(F(2)) * E[r][col] * E2[r][col] for r in range(8) for col in range(r + 1, 8)), FI(F(0))
    )
    EJ = [[FI(F(0)) for _ in range(8)] for _ in range(8)]
    for r in range(8):
        for j in range(4):
            EJ[r][2 * j] = E[r][2 * j + 1]
            EJ[r][2 * j + 1] = -E[r][2 * j]
    trEJEJ = sum((EJ[r][col] * EJ[col][r] for r in range(8) for col in range(8)), FI(F(0)))

    F23 = (FI(F(3) * s1c).compact() + d1) * d1.sq() \
        - FI(F(3)) * d1 * (d2_lin + trE2) \
        + FI(F(6)) * trKcE2 - FI(F(3) * s1c + F(24)).compact() * trE2 \
        + FI(F(12)) * trEJEJ + FI(F(2)) * trE3
    c3 = -(F0 + F1 + F23) * FI(F(1, 6))
    if c3.hi < 0:
        return "c3<0"
    # Maclaurin (c1*c2 - 6*c3 >= 0) and Newton (4*c2^2 - 9*c1*c3 >= 0) for all roots mu_k <= 0:
    c1 = FI(F(5)) - trH
    if (c1 * c2 - FI(F(6)) * c3).hi < 0:
        return "maclaurin<0"
    if (FI(F(4)) * c2.sq() - FI(F(9)) * c1 * c3).hi < 0:
        return "newton<0"

    # Zero-float pure-Fraction Degree-2 Taylor Model (TM2F) + 4x4 symplectic K4 fallback!
    res_tm2 = certify_tm2_k4_fi(a.lo, a.hi, B.lo, B.hi, g.lo, g.hi, tau_lo, tau_hi, R0)
    if res_tm2 is not None:
        return res_tm2
    return "UNRESOLVED"


def run_self_test():
    print("=== Pure-Python ZERO-FLOAT Exact Rational Auditor Self-Test ===")
    t0 = time.time()
    # 1. Convex interior + boundary-adjacent boxes
    conv_cases = [
        ("Convex interior (R<=10)",    F(600,1000), F(602,1000), F(750,1000), F(752,1000), F(1100,1000), F(1102,1000), F(10)),
        ("Convex near-L4 (R<=20)",     F(990,1000), F(991,1000), F(995,1000), F(996,1000), F(1002,1000), F(1003,1000), F(20)),
        ("Convex binary-L4 (R<=10)",   F(78222,1000000), F(78237,1000000), F(99903,100000), F(99915,100000), F(10037,10000), F(10038,10000), F(10)),
    ]
    for name, *args in conv_cases:
        res = audit_convex_box(*args)
        print(f"  [CONVEX]  {name:28s} -> {res}")
        assert res != "UNRESOLVED", f"Failed on {name}"

    # 2. Concave interior, collinear-edge, and 1+3 worst-spot boxes
    conc_cases = [
        ("Concave worst-spot (R<=10)", F(96686,100000), F(96688,100000), F(5749,100000), F(5751,100000), F(9779,10000), F(9781,10000), F(10)),
        ("Concave collinear-edge",     F(100,1000), F(101,1000), F(0), F(1,1000), F(580,1000), F(583,1000), F(10)),
        ("Concave small-a (T2>0)",     F(51465,10000000), F(51562,10000000), F(7,1000000), F(10,1000000), F(529,1000), F(531,1000), F(10)),
        ("Concave bulk (c4<0)",        F(5755,10000), F(5765,10000), F(630,1000), F(634,1000), F(900,1000), F(903,1000), F(10)),
        ("Concave 1+3 Mac/Newt",       F(7099,10000), F(7101,10000), F(1792,1000), F(1795,1000), F(998,1000), F(1), F(10)),
        ("Concave TM2 K4 (d=21)",      F(972553,1000000), F(972700,1000000), F(79375,1000000), F(80000,1000000), F(888021,1000000), F(889323,1000000), F(10)),
    ]
    for name, *args in conc_cases:
        res = audit_concave_box(*args)
        print(f"  [CONCAVE] {name:28s} -> {res}")
        assert res != "UNRESOLVED", f"Failed on {name}"
    print(f"Self-test PASSED 100% in {time.time() - t0:.2f} s!\n")


def _audit_one_line(item):
    idx, line = item
    parts = line.split()
    kind = parts[0]
    R0 = frac_from_hex_or_str(parts[1])
    vals = [frac_from_hex_or_str(x) for x in parts[2:8]]
    if kind == "convex":
        res = audit_convex_box(*vals, R0)
    elif kind == "concave":
        res = audit_concave_box(*vals, R0)
    else:
        raise ValueError(f"Unknown kind: {kind}")
    return idx, line, res


def audit_file(path: str):
    from concurrent.futures import ProcessPoolExecutor
    import os
    t0 = time.time()
    items = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            items.append((len(items) + 1, line))
    counts = {}
    n_workers = min(os.cpu_count() or 1, 16, max(1, len(items)))
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for idx, line, res in ex.map(_audit_one_line, items, chunksize=4):
            counts[res] = counts.get(res, 0) + 1
            if res == "UNRESOLVED":
                print(f"AUDIT FAILURE on line {idx}: {line}")
                sys.exit(1)
    print(f"ZERO-FLOAT RATIONAL AUDIT PASSED on {len(items)} boxes in {time.time() - t0:.2f} s! Counts: {counts}")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--file":
        audit_file(sys.argv[2])
    else:
        run_self_test()
