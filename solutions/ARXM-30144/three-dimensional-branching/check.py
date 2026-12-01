"""Exact zero-float certificate for a degree-12 optimal Gilbert-Steiner star in R^3.

Certifies an explicit 11-sink single-source star in R^3 with exponent p = 255/256,
1 heavy sink of mass 1, and N = 10 light sinks of equal mass t = 2^-1024.
Every 256th-root power enclosure and square-root enclosure is verified directly by
exact integer powering (fractions.Fraction + math.isqrt, zero floating point), and
every one of the 2^11 = 2048 sink subsets is checked directly from its literal 3D
coordinate intervals.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt

P_NUM = 255
P_DEN = 256          # 2^8
P_LOG2 = 8
P = F(P_NUM, P_DEN)

# Light mass t = 2^-1024 => t^(1/256) = 2^-4 and t^p = 2^-1020 (exact rationals).
MASS_SHIFT = 1024
MASS = F(1, 1 << MASS_SHIFT)
LIGHT_WEIGHT_SHIFT = 1020
LIGHT_WEIGHT = F(1, 1 << LIGHT_WEIGHT_SHIFT)
assert LIGHT_WEIGHT_SHIFT * P_DEN == MASS_SHIFT * P_NUM

# N = 10 exact rational unit vectors on the symmetric arc tan(phi/2) in [-1/2, 1/2]:
# u_j = (-c_j, s_j) where c_j = (1 - q_j^2)/(1 + q_j^2), s_j = 2 q_j/(1 + q_j^2).
QS = [F(2 * j - 9, 18) for j in range(10)]
ARC = [(F(1 - q * q, 1 + q * q), F(2 * q, 1 + q * q)) for q in QS]
N = len(ARC)

assert N == 10
assert len(set(ARC)) == N
assert all(c * c + s * s == 1 and c > 0 for c, s in ARC)
assert sum(s for _, s in ARC) == 0
CBAR = sum(c for c, _ in ARC) / N
assert 0 < CBAR < 1


@cache
def int_power_bounds(k, prec=64):
    """Certify exact rational bounds lo < k^(255/256) <= hi via 256th-power check."""
    scaled = k << (P_DEN * prec)
    root = scaled
    for _ in range(P_LOG2):
        root = isqrt(root)
    assert root ** P_DEN <= scaled < (root + 1) ** P_DEN
    return F(k << prec, root + 1), F(k << prec, root)


@cache
def heavy_power_bounds(k, prec=2120):
    """Certify exact rational bounds lo < (1 + k * 2^-1024)^(255/256) <= hi.

    Since x = (2^1024 + k) / 2^1024, we enclose x^(1/256) = (2^1024 + k)^(1/256) / 2^4
    by taking 8 iterated integer square roots and checking root^256 <= scaled < (root+1)^256,
    then compute x^(255/256) = x / x^(1/256).
    """
    num = (1 << MASS_SHIFT) + k
    shift = P_DEN * (prec - (MASS_SHIFT // P_DEN))
    scaled = num << shift
    root = scaled
    for _ in range(P_LOG2):
        root = isqrt(root)
    assert root ** P_DEN <= scaled < (root + 1) ** P_DEN
    scale_shift = prec - MASS_SHIFT
    return F(num << scale_shift, root + 1), F(num << scale_shift, root)


def sqrt_bounds(x, prec=1140):
    """Certify exact rational bounds lo <= sqrt(x) <= hi via integer squaring."""
    scaled = x * (1 << (2 * prec))
    root = isqrt(scaled.numerator // scaled.denominator)
    lo = F(root, 1 << prec)
    hi = F(root + 1, 1 << prec)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def trim_lo(x, bits):
    """Sound downward dyadic rounding: returns d <= x with denominator 2^bits."""
    n = (x.numerator << bits) // x.denominator
    res = F(n, 1 << bits)
    assert res <= x
    return res


def trim_hi(x, bits):
    """Sound upward dyadic rounding: returns d >= x with denominator 2^bits."""
    n = -((-x.numerator << bits) // x.denominator)
    res = F(n, 1 << bits)
    assert res >= x
    return res


# Step 1: Enclose total mass power M^p = (1 + N*MASS)^(255/256).
MP_LO, MP_HI = heavy_power_bounds(N)
NTP = N * LIGHT_WEIGHT
NTPC2 = (NTP * CBAR) ** 2


def balance_quad(h, mu):
    """F(h; mu) = (mu - N*t^p*h)^2 + (N*t^p*cbar)^2 * (1 - h^2) - 1."""
    return (mu - NTP * h) ** 2 + NTPC2 * (1 - h * h) - 1


def solve_quad_bound(mu, upper, sq_prec=2160):
    """Compute a rational lower/upper bound on the smaller root of balance_quad(h, mu) = 0."""
    a = (NTP * NTP) * (1 - CBAR * CBAR)
    b = -2 * NTP * mu
    c = mu * mu - 1 + NTPC2
    disc = b * b - 4 * a * c
    assert disc > 0
    sq_lo, sq_hi = sqrt_bounds(disc, prec=sq_prec)
    # Cancellation-free formula: h = 2*c / (-b + sqrt(disc)), with -b > 0 and c > 0.
    assert -b > 0 and c > 0
    return (2 * c) / (-b + sq_lo) if upper else (2 * c) / (-b + sq_hi)


# Step 2: Independently certify a tight dyadic enclosure [H_LO, H_HI] for the exact root h.
H_LO = trim_lo(solve_quad_bound(MP_LO, upper=False), 1140)
H_HI = trim_hi(solve_quad_bound(MP_HI, upper=True), 1140)

# Monotonicity certificate on [H_LO, H_HI] x [MP_LO, MP_HI]:
#   mu - N*t^p*h >= MP_LO - NTP*H_HI > 0  ==>  dF/dmu > 0 and dF/dh < 0 everywhere on the box.
# Together with F(H_LO; MP_LO) > 0 and F(H_HI; MP_HI) < 0, the unique root h solving
# balance_quad(h, M^p) = 0 is strictly trapped in (H_LO, H_HI) subset (0, 1/2).
assert 0 < H_LO < H_HI < F(1, 2)
assert MP_LO - NTP * H_HI > 0
assert balance_quad(H_LO, MP_LO) > 0
assert balance_quad(H_HI, MP_HI) < 0

# Step 3: Enclose s = sqrt(1 - h^2) and heavy direction e_0 = (x_0, y_0, 0).
S_LO, _ = sqrt_bounds(1 - H_HI * H_HI, prec=1140)
_, S_HI = sqrt_bounds(1 - H_LO * H_LO, prec=1140)
S_LO = trim_lo(S_LO, 1140)
S_HI = trim_hi(S_HI, 1140)
assert 0 < S_LO < S_HI < 1
assert S_LO * S_LO <= 1 - H_HI * H_HI and 1 - H_LO * H_LO <= S_HI * S_HI

# Heavy direction coordinates satisfy x_0 = M^p - N*t^p*h > 0 and y_0 = N*t^p*s*cbar > 0,
# with x_0^2 + y_0^2 = balance_quad(h, M^p) + 1 = 1 identically.
X0_LO = MP_LO - NTP * H_HI
X0_HI = MP_HI - NTP * H_LO
Y0_LO = NTP * S_LO * CBAR
Y0_HI = NTP * S_HI * CBAR
assert 0 < X0_LO < X0_HI < 1 and 0 < Y0_LO < Y0_HI < 1

# Step 4: Precompute exact power lower bounds for all subset cardinalities.
HEAVY_LOWER_SQ = {k: heavy_power_bounds(k)[0] ** 2 for k in range(1, N)}
LIGHT_LOWER_SQ = {k: int_power_bounds(k)[0] ** 2 for k in range(2, N + 1)}
assert all(v > 0 for v in HEAVY_LOWER_SQ.values())
assert all(v > 0 for v in LIGHT_LOWER_SQ.values())

# Step 5: Certify ALL 2^(N+1) = 2048 subsets directly from literal 3D coordinate bounds.
total_subsets = 0
min_Q = None
for k in range(N + 1):
    for subset in combinations(ARC, k):
        sum_c = sum(c for c, _ in subset)
        sum_s = sum(s for _, s in subset)
        u_sq = sum_c * sum_c + sum_s * sum_s

        # (a) r = 0 (no heavy sink): w_I = t^p * (k*h, -s*sum_c, s*sum_s).
        total_subsets += 1
        if k >= 2:
            # ||w_I||^2 / t^{2p} = k^2*h^2 + (1 - h^2)*||U||^2 <= k^2*H_HI^2 + (1 - H_LO^2)*u_sq.
            upper_r0 = k * k * H_HI * H_HI + (1 - H_LO * H_LO) * u_sq
            assert upper_r0 < LIGHT_LOWER_SQ[k], (0, k)

        # (b) r = 1 (with heavy sink e_0):
        #     w_z = x_0 + k*t^p*h = M^p - (N - k)*t^p*h  (exact by axial balance)
        #     w_x = y_0 - t^p*s*sum_c = t^p*s*(N*cbar - sum_c)  (exact by x-balance)
        #     w_y = t^p*s*sum_s
        total_subsets += 1
        if 1 <= k <= N - 1:
            c_bar_L = sum_c / k
            s_bar_L = sum_s / k
            Q_L = 2 * CBAR * c_bar_L - CBAR * CBAR - F(k, N) * (c_bar_L * c_bar_L + s_bar_L * s_bar_L)
            assert Q_L > 0, ("Q_L <= 0", k)
            if min_Q is None or Q_L < min_Q:
                min_Q = Q_L

            wz_lo = MP_LO - (N - k) * LIGHT_WEIGHT * H_HI
            wz_hi = MP_HI - (N - k) * LIGHT_WEIGHT * H_LO
            assert wz_lo > 0

            diff_c = N * CBAR - sum_c
            if diff_c >= 0:
                wx_lo = LIGHT_WEIGHT * S_LO * diff_c
                wx_hi = LIGHT_WEIGHT * S_HI * diff_c
            else:
                wx_lo = LIGHT_WEIGHT * S_HI * diff_c
                wx_hi = LIGHT_WEIGHT * S_LO * diff_c
            wx_sq_hi = max(wx_lo * wx_lo, wx_hi * wx_hi)

            wy_hi = LIGHT_WEIGHT * S_HI * abs(sum_s)
            upper_r1 = wz_hi * wz_hi + wx_sq_hi + wy_hi * wy_hi
            assert upper_r1 < HEAVY_LOWER_SQ[k], (1, k)

assert total_subsets == 1 << (N + 1)
assert min_Q > F(1, 16)
print(
    f"Degree {N + 2} in R^3: verified all {total_subsets} subsets "
    f"(1 heavy + {N} light sinks, p = {P_NUM}/{P_DEN}, t = 2^-{MASS_SHIFT}, "
    f"min Q(L) > 1/16) with exact 256th-root and square-root intervals."
)
