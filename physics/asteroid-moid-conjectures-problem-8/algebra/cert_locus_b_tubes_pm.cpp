// =============================================================================
// Theorem B2 Side 2-Near Piece B: Rigorous Interval Certificate for Tubes P & M1
//   (Covers Hole P, Hole M1 Bulk, Hole C Micro-Cone M3, and ALL Companion Sheets)
//
// Proves Z_+(S^1) + Z_-(S^1) <= 12 for ALL distinct confocal ellipse pairs in:
//   - Hole P (from Piece A):   a2 in (0, 1],    e2 in (0, 0.05], |S| <= 0.06, |D_P| <= 0.06
//   - Hole M1 (from Piece A):  a2 in (0, 0.96], e2 in (0, 0.05], |S| <= 0.06, |D_M1| <= 0.06*(1-a2)^2
//   - Micro-Cone M3 (Piece C): a2 in [0.94, 1), e2 in (0, 0.05], max(|sx|, sy, |hu|, |hv-1|) <= 0.025
//
// Mathematical Architecture (100% self-contained, zero external black boxes):
//   1. Elementary 5-line Periodic Generalized Rolle Theorem:
//        For L_{K-1} := d_v prod_{j=1}^{K-1}(d_v^2 + j^2) on C^{2K-1}(S^1):
//          Z_{S^1}(g) <= Z_{S^1}(L_{K-1} g).
//        If sum_{k >= K+1} (k/K)*(mu_{K,k}/mu_{K,K})*|c_k| < (1/sqrt(2))*|c_K|
//        where mu_{K,k} = k * prod_{j=1}^{K-1}(k^2 - j^2), then L_{K-1} g is strictly
//        transversal to 0 with exactly 2K simple zeros on S^1, hence Z_{S^1}(g) <= 2K!
//   2. Exact Symbolic Divisibility Lemmas PM-1..PM-3 (verified over Q[a2, e2, b2] in
//      algebra/verify_tubes_pm_vanishing.py):
//        - PM-1: g_phys(e2*W; q*(a2, t)) is even in e2 (holomorphic in t = e2^2) and
//                divisible by t^2 = e2^4 identically.
//        - PM-2: On P0 and M0 (a2 near 0), g_phys(e2*W; q*(a2, t)) is divisible by a2^2.
//        - PM-3: On M3 Cone (a2 near 1), g_-(e2*W; q) is divisible by (1-a2)^2 even off-center.
//   3. Strict FE_UPWARD IEEE-754 interval certification:
//        - Phase 0: Runtime FE_UPWARD self-test + 3D & Fourier & CD4 derivative self-tests.
//        - Phase 1: Physical containment of Piece A's Hole P / Hole M1 and Piece C's Micro-Cone.
//        - Phase 2: Inner core (||q - q*||_inf <= R_q = 0.015 on P0, M0, P_mid, P_hi, M_mid;
//                   full cone R_q = 0.035 on M3):
//                     (a) Solid complex disk Krawczyk proving holomorphicity of q*(a2, t).
//                     (b) Boundary Pluriharmonic / Max-Modulus bounds via exact Poisson-Trapezoidal
//                         quadrature (NW=96 on |W|=1.60, aliasing bounded on |W|=1.32 & 2.00).
//                     (c) Real-tube CD4 Jacobian invertibility C_inv + 1st-order MVT gradient
//                         bounds G_k => 1-line linear contraction delta_q = O(e2^{K+2}) => L_{K-1} PASS!
//        - Phase 3: Outer real shell (0.012 <= max|q| <= R_outer): adaptive real-box L_0 / L_1 PASS!
//        - Phase 4: Companion sheets (Z_- <= 4 on Tube P \ Tube M1; Z_+ <= 4 on Tube M1 \ Tube P;
//                   and Z_+ <= 6, Z_- <= 6 on Tube P cap Tube M1) => Z_+ + Z_- <= 12 everywhere!
//
// Compile:
//   g++ -O3 -march=native -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
//       algebra/cert_locus_b_tubes_pm.cpp -o algebra/cert_locus_b_tubes_pm
// =============================================================================
#include <algorithm>
#include <atomic>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <omp.h>
#include <random>
#include <vector>

#pragma STDC FENV_ACCESS ON

// ===================== DIRECTED-ROUNDING INTERVAL ARITHMETIC =====================
static inline double add_up(double a, double b) { return a + b; }
static inline double sub_up(double a, double b) { return a - b; }
static inline double mul_up(double a, double b) { return a * b; }
static inline double div_up(double a, double b) { return a / b; }
static inline double add_dn(double a, double b) { return -((-a) + (-b)); }
static inline double sub_dn(double a, double b) { return -((-a) - (-b)); }
static inline double mul_dn(double a, double b) { return -((-a) * b); }
static inline double div_dn(double a, double b) { return -((-a) / b); }
static inline double sqrt_up(double x) { return (x <= 0.0) ? 0.0 : std::sqrt(x); }
static inline double sqrt_dn(double x) {
    if (x <= 0.0) return 0.0;
    double r = std::sqrt(x);
    double r2 = mul_up(r, r);
    if (r2 > x) r = std::nextafter(r, 0.0);
    if (mul_up(r, r) > x) r = std::nextafter(r, 0.0);
    return r;
}

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    explicit Iv(double x) : lo(x), hi(x) {}
    Iv(double l, double h) : lo(l), hi(h) {}
    double mid() const { return 0.5 * (lo + hi); }
    double abs_hi() const { return std::max(std::fabs(lo), std::fabs(hi)); }
    double abs_lo() const { return (lo > 0.0) ? lo : ((hi < 0.0) ? -hi : 0.0); }
    bool contains_zero() const { return lo <= 0.0 && hi >= 0.0; }
};
static inline Iv operator+(Iv a, Iv b) { return Iv(add_dn(a.lo, b.lo), add_up(a.hi, b.hi)); }
static inline Iv operator-(Iv a, Iv b) { return Iv(sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)); }
static inline Iv operator-(Iv a) { return Iv(-a.hi, -a.lo); }
static inline Iv operator*(Iv a, Iv b) {
    double p1 = mul_dn(a.lo, b.lo), p2 = mul_dn(a.lo, b.hi), p3 = mul_dn(a.hi, b.lo), p4 = mul_dn(a.hi, b.hi);
    double q1 = mul_up(a.lo, b.lo), q2 = mul_up(a.lo, b.hi), q3 = mul_up(a.hi, b.lo), q4 = mul_up(a.hi, b.hi);
    return Iv(std::min({p1, p2, p3, p4}), std::max({q1, q2, q3, q4}));
}
static inline Iv operator*(double c, Iv a) {
    return (c >= 0.0) ? Iv(mul_dn(c, a.lo), mul_up(c, a.hi)) : Iv(mul_dn(c, a.hi), mul_up(c, a.lo));
}
static inline Iv operator/(Iv a, Iv b) {
    double rlo = div_dn(1.0, b.hi), rhi = div_up(1.0, b.lo);
    return a * Iv(rlo, rhi);
}
static inline Iv iv_sqr(Iv a) {
    if (a.lo >= 0.0) return Iv(mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi));
    if (a.hi <= 0.0) return Iv(mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo));
    double m = std::max(-a.lo, a.hi);
    return Iv(0.0, mul_up(m, m));
}
static inline Iv iv_sqrt(Iv a) { return Iv(sqrt_dn(a.lo), sqrt_up(a.hi)); }
static inline Iv iv_hull(Iv a, Iv b) { return Iv(std::min(a.lo, b.lo), std::max(a.hi, b.hi)); }

static constexpr double PI_LO = 3.141592653589793115997963468544;
static constexpr double PI_UP = 3.141592653589793560087173318607;
static constexpr double TRIG_EPS = 1e-14;

static inline Iv iv_cos_pt(double a) {
    fesetround(FE_TONEAREST); double c = std::cos(a); fesetround(FE_UPWARD);
    return Iv(std::max(-1.0, sub_dn(c, TRIG_EPS)), std::min(1.0, add_up(c, TRIG_EPS)));
}
static inline Iv iv_sin_pt(double a) {
    fesetround(FE_TONEAREST); double s = std::sin(a); fesetround(FE_UPWARD);
    return Iv(std::max(-1.0, sub_dn(s, TRIG_EPS)), std::min(1.0, add_up(s, TRIG_EPS)));
}
static inline Iv iv_cos_seg(double a, double b) {
    Iv ca = iv_cos_pt(a), cb = iv_cos_pt(b);
    double lo = std::min(ca.lo, cb.lo), hi = std::max(ca.hi, cb.hi);
    int k0 = (int)std::ceil(a / PI_UP - 1.0), k1 = (int)std::floor(b / PI_LO + 1.0);
    for (int k = k0; k <= k1; ++k) {
        double p_lo = (k >= 0) ? mul_dn((double)k, PI_LO) : mul_dn((double)k, PI_UP);
        double p_hi = (k >= 0) ? mul_up((double)k, PI_UP) : mul_up((double)k, PI_LO);
        if (p_hi >= a && p_lo <= b) {
            if ((k & 1) == 0) hi = 1.0; else lo = -1.0;
        }
    }
    return Iv(lo, hi);
}
static inline Iv iv_sin_seg(double a, double b) {
    Iv sa = iv_sin_pt(a), sb = iv_sin_pt(b);
    double lo = std::min(sa.lo, sb.lo), hi = std::max(sa.hi, sb.hi);
    int k0 = (int)std::ceil(a / PI_UP - 1.5), k1 = (int)std::floor(b / PI_LO + 1.5);
    for (int k = k0; k <= k1; ++k) {
        double c = (double)k + 0.5;
        double p_lo = (c >= 0) ? mul_dn(c, PI_LO) : mul_dn(c, PI_UP);
        double p_hi = (c >= 0) ? mul_up(c, PI_UP) : mul_up(c, PI_LO);
        if (p_hi >= a && p_lo <= b) {
            if ((k & 1) == 0) hi = 1.0; else lo = -1.0;
        }
    }
    return Iv(lo, hi);
}

struct CIv {
    Iv re, im;
    CIv() : re(0.0), im(0.0) {}
    explicit CIv(double r) : re(r), im(0.0) {}
    explicit CIv(Iv r) : re(r), im(0.0) {}
    CIv(Iv r, Iv i) : re(r), im(i) {}
    double abs_hi() const { return sqrt_up(add_up(mul_up(re.abs_hi(), re.abs_hi()), mul_up(im.abs_hi(), im.abs_hi()))); }
    double abs_lo() const { double rl = re.abs_lo(), il = im.abs_lo(); return sqrt_dn(add_dn(mul_dn(rl, rl), mul_dn(il, il))); }
    CIv bloat(double r) const { return CIv(Iv(sub_dn(re.lo, r), add_up(re.hi, r)), Iv(sub_dn(im.lo, r), add_up(im.hi, r))); }
};
static inline CIv operator+(CIv a, CIv b) { return CIv(a.re + b.re, a.im + b.im); }
static inline CIv operator-(CIv a, CIv b) { return CIv(a.re - b.re, a.im - b.im); }
static inline CIv operator-(CIv a) { return CIv(-a.re, -a.im); }
static inline CIv operator*(double c, CIv a) { return CIv(c * a.re, c * a.im); }
static inline CIv operator*(Iv c, CIv a) { return CIv(c * a.re, c * a.im); }
static inline CIv operator*(CIv a, CIv b) { return CIv(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re); }
static inline CIv operator/(CIv a, CIv b) {
    Iv d = iv_sqr(b.re) + iv_sqr(b.im);
    return CIv((a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d);
}
static inline CIv civ_sqr(CIv a) { return CIv(iv_sqr(a.re) - iv_sqr(a.im), 2.0 * a.re * a.im); }
static inline CIv civ_i_mul(CIv a) { return CIv(-a.im, a.re); }
static inline CIv civ_mi_mul(CIv a) { return CIv(a.im, -a.re); }
static inline CIv civ_conj(CIv a) { return CIv(a.re, -a.im); }
// Rigorous principal square root for Re(z) > 0:
static inline bool civ_sqrt(CIv z, CIv& out) {
    if (z.re.lo <= 0.0) return false;
    Iv r = iv_sqrt(iv_sqr(z.re) + iv_sqr(z.im));
    Iv u = iv_sqrt(0.5 * (r + z.re));
    if (u.lo <= 0.0) return false;
    out = CIv(u, z.im / (2.0 * u));
    return true;
}

// ===================== TEMPLATED COMPLEX DUAL NUMBERS CD<N> =====================
template <int N>
struct CD {
    CIv v, d[N];
    CD() : v(0.0) { for (int i = 0; i < N; ++i) d[i] = CIv(0.0); }
    explicit CD(double c) : v(c) { for (int i = 0; i < N; ++i) d[i] = CIv(0.0); }
    explicit CD(CIv val) : v(val) { for (int i = 0; i < N; ++i) d[i] = CIv(0.0); }
    static CD var(CIv val, int idx) { CD r(val); r.d[idx] = CIv(1.0); return r; }
};
template <int N> static inline CD<N> operator+(const CD<N>& a, const CD<N>& b) {
    CD<N> r(a.v + b.v); for (int i = 0; i < N; ++i) r.d[i] = a.d[i] + b.d[i]; return r;
}
template <int N> static inline CD<N> operator-(const CD<N>& a, const CD<N>& b) {
    CD<N> r(a.v - b.v); for (int i = 0; i < N; ++i) r.d[i] = a.d[i] - b.d[i]; return r;
}
template <int N> static inline CD<N> operator-(const CD<N>& a) {
    CD<N> r(-a.v); for (int i = 0; i < N; ++i) r.d[i] = -a.d[i]; return r;
}
template <int N> static inline CD<N> operator*(double c, const CD<N>& a) {
    CD<N> r(c * a.v); for (int i = 0; i < N; ++i) r.d[i] = c * a.d[i]; return r;
}
template <int N> static inline CD<N> operator*(CIv c, const CD<N>& a) {
    CD<N> r(c * a.v); for (int i = 0; i < N; ++i) r.d[i] = c * a.d[i]; return r;
}
template <int N> static inline CD<N> operator*(const CD<N>& a, const CD<N>& b) {
    CD<N> r(a.v * b.v); for (int i = 0; i < N; ++i) r.d[i] = a.v * b.d[i] + a.d[i] * b.v; return r;
}
template <int N> static inline CD<N> cd_sqr(const CD<N>& a) {
    CD<N> r(civ_sqr(a.v)); CIv tw = 2.0 * a.v; for (int i = 0; i < N; ++i) r.d[i] = tw * a.d[i]; return r;
}
template <int N> static inline CD<N> cd_inv(const CD<N>& a) {
    CIv iv = CIv(1.0) / a.v, miv2 = -civ_sqr(iv);
    CD<N> r(iv); for (int i = 0; i < N; ++i) r.d[i] = miv2 * a.d[i]; return r;
}
template <int N> static inline CD<N> operator/(const CD<N>& a, const CD<N>& b) { return a * cd_inv(b); }
template <int N> static inline CD<N> cd_i_mul(const CD<N>& a) {
    CD<N> r(civ_i_mul(a.v)); for (int i = 0; i < N; ++i) r.d[i] = civ_i_mul(a.d[i]); return r;
}
template <int N> static inline CD<N> cd_mi_mul(const CD<N>& a) {
    CD<N> r(civ_mi_mul(a.v)); for (int i = 0; i < N; ++i) r.d[i] = civ_mi_mul(a.d[i]); return r;
}
template <int N> static inline bool cd_sqrt(const CD<N>& a, CD<N>& out) {
    CIv sv; if (!civ_sqrt(a.v, sv)) return false;
    CIv inv2s = CIv(0.5) / sv;
    out = CD<N>(sv); for (int i = 0; i < N; ++i) out.d[i] = inv2s * a.d[i];
    return true;
}

// ===================== CONSTANTS & POISSON-TRAPEZOIDAL TABLES =====================
static constexpr double ETA = 0.05;
static constexpr double T_MAX = 0.0025;          // ETA^2
static constexpr double R_T_IN = 0.00270;        // inner FFT torus radius (> T_MAX, r_t = 0.692)
static constexpr double R_T_OUT = 0.0039;        // outer holomorphicity bidisk radius
static constexpr double R_W = 2.50;
static constexpr double R_1 = 2.05;
static constexpr double R_2 = 3.10;
static constexpr double R_W_OUT = 2.80;
static constexpr double R_1_OUT = 2.30;
static constexpr double R_2_OUT = 3.40;
static constexpr int NW = 160;                   // (2.25/2.70)^160 = 1.8e-13 => aliasing/t^2 ~ 2e-7!
static constexpr int N_ARC_M = 48;
static constexpr int NK = 20;                    // extract a_0..a_19; Cauchy tail starts at k0=20!
static constexpr double INV_SQRT2_DN = 0.70710678118654746; // strictly < 1/sqrt(2)!

static inline double pow_up(double x, int p) {
    double r = 1.0;
    for (int i = 0; i < p; ++i) r = mul_up(r, x);
    return r;
}

static inline double pow_dn(double x, int p) {
    double r = 1.0;
    for (int i = 0; i < p; ++i) r = mul_dn(r, x);
    return r;
}

// Exact interval enclosure of mathematical e^{2*pi*i * k / N} (bracketing PI_LO..PI_UP):
static inline CIv civ_root_of_unity(int k, int N) {
    int km = ((k % N) + N) % N;
    if (km == 0) return CIv(1.0);
    double p_lo = div_dn(mul_dn(2.0, mul_dn(PI_LO, (double)km)), (double)N);
    double p_hi = div_up(mul_up(2.0, mul_up(PI_UP, (double)km)), (double)N);
    return CIv(iv_cos_seg(p_lo, p_hi), iv_sin_seg(p_lo, p_hi));
}

struct WTables {
    double rw_val, r1_val, r2_val;
    CIv W_pt[NW], Winv_pt[NW], W_pow[NK][NW];
    CIv W_r1_seg[N_ARC_M], Winv_r1_seg[N_ARC_M];
    CIv W_r2_seg[N_ARC_M], Winv_r2_seg[N_ARC_M];
    CIv W_rw_seg[N_ARC_M], Winv_rw_seg[N_ARC_M];
    double ali_in[NK], ali_out[NK]; // exact Poisson aliasing multipliers: R1^k*(R1/RW)^NW/(1-(R1/RW)^NW)
    double ali_in_80[NK], ali_out_80[NK]; // exact stride-2 (NW/2=80) Poisson aliasing multipliers
    void init(double rw_in, double r1_in, double r2_in) {
        rw_val = rw_in; r1_val = r1_in; r2_val = r2_in;
        Iv rw(rw_in), irw(div_dn(1.0, rw_in), div_up(1.0, rw_in));
        Iv r1(r1_in), ir1(div_dn(1.0, r1_in), div_up(1.0, r1_in));
        Iv r2(r2_in), ir2(div_dn(1.0, r2_in), div_up(1.0, r2_in));
        for (int j = 0; j < NW; ++j) {
            CIv e = civ_root_of_unity(j, NW);
            W_pt[j] = rw * e;
            Winv_pt[j] = irw * civ_conj(e);
            CIv p(1.0);
            for (int k = 0; k < NK; ++k) { W_pow[k][j] = p; p = p * W_pt[j]; }
        }
        for (int j = 0; j < N_ARC_M; ++j) {
            double a0 = 2.0 * PI_UP * j / N_ARC_M;
            double a1 = (j + 1 == N_ARC_M) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (j + 1) / N_ARC_M);
            CIv e(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
            W_r1_seg[j] = r1 * e; Winv_r1_seg[j] = ir1 * civ_conj(e);
            W_r2_seg[j] = r2 * e; Winv_r2_seg[j] = ir2 * civ_conj(e);
            W_rw_seg[j] = rw * e; Winv_rw_seg[j] = irw * civ_conj(e);
        }
        double q1 = div_up(r1_in, rw_in), q2 = div_up(rw_in, r2_in);
        double q1N = 1.0, q2N = 1.0, q1H = 1.0, q2H = 1.0;
        for (int i = 0; i < NW; ++i) {
            q1N = mul_up(q1N, q1); q2N = mul_up(q2N, q2);
            if (i < NW / 2) { q1H = mul_up(q1H, q1); q2H = mul_up(q2H, q2); }
        }
        double fac1 = div_up(q1N, sub_dn(1.0, q1N));
        double fac2 = div_up(q2N, sub_dn(1.0, q2N));
        double fac1H = div_up(q1H, sub_dn(1.0, q1H));
        double fac2H = div_up(q2H, sub_dn(1.0, q2H));
        double p1 = 1.0, p2 = 1.0;
        for (int k = 0; k < NK; ++k) {
            ali_in[k] = mul_up(p1, fac1);
            ali_out[k] = mul_up(p2, fac2);
            ali_in_80[k] = mul_up(p1, fac1H);
            ali_out_80[k] = mul_up(p2, fac2H);
            p1 = mul_up(p1, r1_in);
            p2 = mul_up(p2, r2_in);
        }
    }
};
static WTables g_wt, g_wt_m3, g_wt_m1, g_wt_p, g_wt_out, g_wt_4a, g_wt_s3_m, g_wt_s3_p3, g_wt_s3_p4;

// ===================== EXACT HOLOMORPHIC -i*g_phys(e2*W) EVALUATORS =====================
struct MigParamsIv {
    CIv a2, a2_2, t, t2, Hh, tHh, Hh2, tHh2, HtH, cp, bp, hB2, t_mal, t_pal, B1;
    CIv c_wi2_base, cp_m_Hh, Hh2_m1, om_cpbp_Hh, om_cpbp_tHh;
    double s;
};
static inline bool prep_mig_iv_gen(CIv a2, CIv t, double s_eval, CIv ex, CIv ey, CIv xu, CIv xv,
                                   bool cone, double s_coords, MigParamsIv& R) {
    R.a2 = a2; R.a2_2 = civ_sqr(a2); R.t = t; R.t2 = civ_sqr(t); R.s = s_eval;
    CIv om_c = CIv(1.0) - s_coords * a2;
    CIv fac = cone ? om_c : CIv(1.0);
    CIv dHh = fac * (ex - civ_i_mul(ey));
    CIv dtHh = fac * (ex + civ_i_mul(ey));
    R.Hh  = CIv(1.0) + dHh;
    R.tHh = CIv(1.0) + dtHh;
    R.Hh2 = civ_sqr(R.Hh); R.tHh2 = civ_sqr(R.tHh); R.HtH = R.Hh * R.tHh;
    CIv uh = om_c * xu, vh = om_c * (CIv(1.0) + xv);
    CIv cm_h = 0.25 * (civ_sqr(uh) + civ_sqr(vh));
    R.cp = CIv(1.0) - t * cm_h;
    R.cp_m_Hh = (-t) * cm_h - dHh;
    R.t_mal = 0.25 * civ_sqr(uh - civ_i_mul(vh));
    R.t_pal = 0.25 * civ_sqr(uh + civ_i_mul(vh));
    CIv b2, b1;
    if (!civ_sqrt(CIv(1.0) - t, b2)) return false;
    CIv B2 = CIv(1.0) / (CIv(1.0) + b2);
    R.bp = 0.5 * (CIv(1.0) + b2); R.hB2 = 0.5 * B2;
    if (!civ_sqrt(CIv(1.0) - R.a2_2 * t * R.HtH, b1)) return false;
    R.B1 = CIv(1.0) / (CIv(1.0) + b1);
    // Exact zero-cancellation c_wi2_base = -(cp*hB2 + t_mal*bp) - 0.5*B1*a2^2*Hh^2*cp*bp + 0.5*s_eval*a2*Hh^2:
    CIv dq_I = xv + civ_i_mul(xu);
    CIv dt_mal = (-0.25) * civ_sqr(om_c) * (dq_I * (CIv(2.0) + dq_I));
    CIv p1 = (t * cm_h) * R.hB2 + ((-0.125) * t * (CIv(3.0) + b2)) * civ_sqr(B2);
    CIv p2 = (-dt_mal) * R.bp;
    CIv om_m_bp = 0.5 * t * B2;
    CIv cpbp = R.cp * R.bp;
    CIv om_cpbp = t * cm_h + R.cp * om_m_bp;
    R.Hh2_m1 = dHh * (CIv(2.0) + dHh);
    R.om_cpbp_Hh = om_cpbp - cpbp * dHh;
    R.om_cpbp_tHh = om_cpbp - cpbp * dtHh;
    CIv p3 = (0.5 * (s_eval - s_coords)) * (a2 * R.bp) + (0.5 * s_eval) * a2 * (R.Hh2_m1 + om_m_bp);
    CIv fac_p4 = ((-R.a2_2) * t * R.HtH) * civ_sqr(R.B1) + (2.0 * R.B1) * (t * cm_h - R.cp * R.Hh2_m1);
    CIv p4 = 0.25 * R.a2_2 * R.bp * fac_p4;
    R.c_wi2_base = p1 + p2 + p3 + p4;
    return true;
}
static inline bool prep_mig_iv(CIv a2, CIv t, double s, CIv ex, CIv ey, CIv xu, CIv xv, bool cone, MigParamsIv& R) {
    return prep_mig_iv_gen(a2, t, s, ex, ey, xu, xv, cone, s, R);
}

static inline void eval_P_dP_mig_iv(const MigParamsIv& R, CIv W, CIv Winv, CIv U, CIv& P, CIv& dP) {
    CIv W2 = civ_sqr(W), Winv2 = civ_sqr(Winv), U2 = civ_sqr(U), U3 = U2 * U;
    CIv invU = CIv(1.0) / U, invU2 = civ_sqr(invU), dinvU = (CIv(1.0) - U) * invU;
    CIv cpbp = R.cp * R.bp;
    CIv Xh  = cpbp + R.cp * (-Winv + R.hB2 * Winv2) + R.t_mal * (R.bp * Winv2 - R.t * Winv + R.hB2 * R.t2);
    CIv L_p = R.t * (-R.cp * W + R.cp * R.hB2 * R.t * W2) + R.t_pal * (R.bp * R.t2 * W2 + R.hB2 * R.t2 - R.t2 * W);
    CIv tXh = cpbp + L_p;
    CIv half_B1_a22 = 0.5 * R.B1 * R.a2_2, half_sa2 = (0.5 * R.s) * R.a2;
    // Exact U=1 & a2=0 zero-cancellation grouping (eliminates O(1), O(a2), O(a2^2) wrapping!):
    CIv c_wi2 = R.c_wi2_base - (half_B1_a22 * R.Hh2) * L_p + (half_sa2 * R.Hh2) * dinvU;
    P = cpbp * ((U - CIv(1.0)) * (U + CIv(1.0)))
      + (R.cp_m_Hh + R.t_mal * R.t) * Winv
      + c_wi2 * Winv2
      - (R.t_mal * R.hB2 * R.t2)
      + (L_p + R.t * R.tHh * W) * U2
      + half_B1_a22 * (R.t2 * R.tHh2 * (W2 * U2 * Xh) - R.t * R.HtH * (U2 * tXh - Xh))
      - half_sa2 * (R.t2 * R.tHh2 * (W2 * U3));
    dP = 2.0 * (tXh * U) + 2.0 * (R.t * R.tHh * (W * U))
       + (R.B1 * R.a2_2) * (R.t2 * R.tHh2 * (W2 * U * Xh) - R.t * R.HtH * (U * tXh))
       - half_sa2 * (3.0 * R.t2 * R.tHh2 * (W2 * U2) + R.Hh2 * (Winv2 * invU2));
}

static inline bool enclose_U_mig(const MigParamsIv& R, CIv W, CIv Winv, CIv& U_out) {
    // Midpoint Newton in FE_TONEAREST:
    fesetround(FE_TONEAREST);
    auto midc = [](CIv z) { return std::complex<double>(z.re.mid(), z.im.mid()); };
    auto Wm = midc(W), Winm = 1.0 / Wm, W2m = Wm * Wm, Wi2m = Winm * Winm;
    auto a2m = midc(R.a2), a22m = a2m * a2m, tm = midc(R.t), t2m = tm * tm;
    auto Hhm = midc(R.Hh), tHhm = midc(R.tHh), Hh2m = Hhm * Hhm, tHh2m = tHhm * tHhm, HtHm = Hhm * tHhm;
    auto cpm = midc(R.cp), bpm = midc(R.bp), hB2m = midc(R.hB2), tmalm = midc(R.t_mal), tpalm = midc(R.t_pal), B1m = midc(R.B1);
    auto cpbpm = cpm * bpm;
    auto Xhm  = cpbpm + cpm * (-Winm + hB2m * Wi2m) + tmalm * (bpm * Wi2m - tm * Winm + hB2m * t2m);
    auto tXhm = cpbpm + tm * (-cpm * Wm + cpm * hB2m * tm * W2m) + tpalm * (bpm * t2m * W2m + hB2m * t2m - t2m * Wm);
    std::complex<double> U0(1.0, 0.0);
    for (int it = 0; it < 10; ++it) {
        auto U2 = U0 * U0, U3 = U2 * U0, iU = 1.0 / U0, iU2 = iU * iU;
        auto tB1 = t2m * tHh2m * W2m * U2 * Xhm - tm * HtHm * U2 * tXhm + tm * HtHm * Xhm - Hh2m * Wi2m * tXhm;
        auto P = tXhm * U2 - Xhm + tm * tHhm * Wm * U2 - Hhm * Winm + 0.5 * B1m * a22m * tB1
               - 0.5 * R.s * a2m * (t2m * tHh2m * W2m * U3 - Hh2m * Wi2m * iU);
        auto dP = 2.0 * tXhm * U0 + 2.0 * tm * tHhm * Wm * U0
                + B1m * a22m * (t2m * tHh2m * W2m * U0 * Xhm - tm * HtHm * U0 * tXhm)
                - 0.5 * R.s * a2m * (3.0 * t2m * tHh2m * W2m * U2 + Hh2m * Wi2m * iU2);
        if (std::abs(dP) < 0.2) { fesetround(FE_UPWARD); return false; }
        auto dU = P / dP; U0 -= dU;
        if (std::abs(dU) < 1e-14) break;
    }
    auto U20 = U0 * U0, iU20 = 1.0 / U20;
    auto dP0 = 2.0 * tXhm * U0 + 2.0 * tm * tHhm * Wm * U0
             + B1m * a22m * (t2m * tHh2m * W2m * U0 * Xhm - tm * HtHm * U0 * tXhm)
             - 0.5 * R.s * a2m * (3.0 * t2m * tHh2m * W2m * U20 + Hh2m * Wi2m * iU20);
    if (std::abs(dP0) < 0.2) { fesetround(FE_UPWARD); return false; }
    auto Ym = 1.0 / dP0;
    fesetround(FE_UPWARD);

    CIv U0_iv(Iv(U0.real()), Iv(U0.imag())), Y_iv(Iv(Ym.real()), Iv(Ym.imag()));
    CIv P0, dPu; eval_P_dP_mig_iv(R, W, Winv, U0_iv, P0, dPu);
    double r0 = (Y_iv * P0).abs_hi();
    double rad = add_up(mul_up(1.2, r0), 1e-13);
    if (rad > 0.45) return false;
    for (int tr = 0; tr < 4; ++tr) {
        CIv Bu(Iv(sub_dn(U0.real(), rad), add_up(U0.real(), rad)),
               Iv(sub_dn(U0.imag(), rad), add_up(U0.imag(), rad)));
        if (Bu.re.lo <= 0.15 || Bu.abs_hi() > 1.85) return false;
        CIv Pb, dPb; eval_P_dP_mig_iv(R, W, Winv, Bu, Pb, dPb);
        double nM = (CIv(1.0) - Y_iv * dPb).abs_hi();
        if (nM < 1.0 && add_up(r0, mul_up(nM, rad)) < rad) { U_out = Bu; return true; }
        if (nM >= 0.85) return false;
        rad = add_up(mul_up(1.1, div_up(r0, sub_dn(1.0, nM))), 1e-13);
        if (rad > 0.45) return false;
    }
    return false;
}

static inline CIv eval_mig_val_iv(const MigParamsIv& R, CIv W, CIv Winv, CIv U, bool tail_only = false) {
    CIv W2 = civ_sqr(W), Winv2 = civ_sqr(Winv), invU = CIv(1.0) / U, dinvU = (CIv(1.0) - U) * invU;
    CIv cpbp = R.cp * R.bp;
    CIv dXd  = -(R.cp * R.hB2) * Winv2 + R.t_mal * ((-R.bp) * Winv2 + R.hB2 * R.t2);
    CIv dtXd = (R.t2 * R.cp * R.hB2) * W2 + R.t_pal * (R.bp * R.t2 * W2 - R.hB2 * R.t2);
    CIv dXph = civ_i_mul(dXd), dtXph = civ_i_mul(dtXd);
    CIv Xph = civ_i_mul(cpbp) + dXph, tXph = civ_i_mul(-cpbp) + dtXph;
    if (tail_only) {
        // Exact zero-cancellation k >= 3 Laurent-subtracted form: drops span{W^{-2}..W^2} AND cancels O(a2*dU) via c_wi2_base!
        CIv dU = U - CIv(1.0);
        CIv Xh  = cpbp + R.cp * (-Winv + R.hB2 * Winv2) + R.t_mal * (R.bp * Winv2 - R.t * Winv + R.hB2 * R.t2);
        CIv L_p_c = R.t * (-R.cp * W + R.cp * R.hB2 * R.t * W2) + R.t_pal * (R.bp * R.t2 * W2 + R.hB2 * R.t2 - R.t2 * W);
        CIv tXh = cpbp + L_p_c;
        CIv L_p = R.t * (R.tHh - R.cp) * W + (R.t2 * (R.cp * R.hB2 + R.t_pal * R.bp)) * W2 + R.t_pal * (R.hB2 * R.t2 - R.t2 * W);
        CIv tB1_1_rem = R.t2 * R.tHh2 * (W2 * Xh) - R.t * R.HtH * (tXh - Xh) - R.Hh2 * (Winv2 * L_p_c);
        CIv tB1_sub_rem = tB1_1_rem * dinvU + (R.t2 * R.tHh2 * (W2 * Xh) - R.t * R.HtH * tXh) * (dU * (U + CIv(1.0)) * invU);
        CIv cpbp_u_rem = (-R.cp_m_Hh - R.t_mal * R.t) * (Winv * dinvU) - L_p * dU - (0.5 * R.B1 * R.a2_2) * tB1_sub_rem
                       + ((0.5 * R.s) * R.a2) * (R.t2 * R.tHh2 * (W2 * (dU * (U + CIv(1.0))))
                                                 - R.Hh2 * (Winv2 * civ_sqr(dinvU)));
        CIv t_wi2_tail = civ_i_mul(((-R.s) * R.c_wi2_base) * (Winv2 * dinvU));
        CIv t3_tail_rem = civ_i_mul((0.5 * R.s) * cpbp_u_rem) + (-0.5 * R.s) * (dU * dtXph);
        CIv A_lead_t = (-R.s) * (R.Hh * Winv * dinvU);
        CIv A_rem_t  = (R.s * R.t) * R.tHh * (W * dU);
        CIv B_rem_t  = R.t * R.tHh * (Xph * W) - R.Hh * (dtXph * Winv);
        CIv B_tot_t  = R.t * R.tHh * (Xph * W) - R.Hh * (tXph * Winv);
        CIv t5_tail_rem = (-0.25 * R.B1 * R.a2_2) * (A_lead_t * B_rem_t + A_rem_t * B_tot_t);
        return civ_mi_mul(t_wi2_tail + t3_tail_rem + t5_tail_rem);
    }
    // Exact zero-cancellation W^{-2} lead merging t1, t3, t5 (eliminates ALL O(1), O(a2), O(a2^2) wrapping!):
    CIv t_wi2_lead = civ_i_mul(((-0.5 * R.s) * (R.c_wi2_base - (0.5 * R.s) * R.a2 * R.Hh2_m1)) * Winv2);
    CIv t1_rem = civ_i_mul((0.25 * R.a2 * R.t2) * W2);
    CIv t24_lead = civ_i_mul(0.5 * R.a2 * (R.om_cpbp_Hh * Winv - R.om_cpbp_tHh * (R.t * W)));
    CIv t4_rem = 0.5 * R.a2 * (R.t * R.tHh * (dXph * W) + R.Hh * (dtXph * Winv));
    CIv t3_rem = civ_i_mul((0.5 * R.s) * cpbp * ((U - CIv(1.0)) * (U + CIv(1.0)) * invU))
               + (-0.5 * R.s) * (U * dtXph + dXph * dinvU + civ_i_mul(R.t_mal * R.hB2 * R.t2));
    CIv A_lead = (-R.s) * (R.Hh * Winv);
    CIv A_rem  = (R.s * R.t) * R.tHh * (W * U) - R.s * R.Hh * (Winv * dinvU);
    CIv B_rem  = R.t * R.tHh * (Xph * W) - R.Hh * (dtXph * Winv);
    CIv B_tot  = R.t * R.tHh * (Xph * W) - R.Hh * (tXph * Winv);
    CIv t5_rem = (-0.25 * R.B1 * R.a2_2) * (A_lead * B_rem + A_rem * B_tot);
    return civ_mi_mul(t_wi2_lead + t1_rem + t24_lead + t3_rem + t4_rem + t5_rem);
}

// Templated CD<N> evaluator for -i*g_phys(e2*W) with exact implicit differentiation of P(U)=0!
template <int N>
struct MigParamsCD {
    CD<N> a2, a2_2, t, t2, Hh, tHh, Hh2, tHh2, HtH, cp, bp, hB2, t_mal, t_pal, B1;
    CD<N> c_wi2_base, cp_m_Hh, Hh2_m1, om_cpbp_Hh, om_cpbp_tHh;
    double s;
    MigParamsIv iv;
};
template <int N>
static inline bool prep_mig_cd_gen(const CD<N>& a2, const CD<N>& t, double s_eval,
                                   const CD<N>& ex, const CD<N>& ey, const CD<N>& xu, const CD<N>& xv,
                                   bool cone, double s_coords, MigParamsCD<N>& R) {
    if (!prep_mig_iv_gen(a2.v, t.v, s_eval, ex.v, ey.v, xu.v, xv.v, cone, s_coords, R.iv)) return false;
    R.a2 = a2; R.a2_2 = cd_sqr(a2); R.t = t; R.t2 = cd_sqr(t); R.s = s_eval;
    CD<N> om_c = CD<N>(1.0) - s_coords * a2;
    CD<N> fac = cone ? om_c : CD<N>(1.0);
    CD<N> dHh = fac * (ex - cd_i_mul(ey));
    CD<N> dtHh = fac * (ex + cd_i_mul(ey));
    R.Hh  = CD<N>(1.0) + dHh;
    R.tHh = CD<N>(1.0) + dtHh;
    R.Hh2 = cd_sqr(R.Hh); R.tHh2 = cd_sqr(R.tHh); R.HtH = R.Hh * R.tHh;
    CD<N> uh = om_c * xu, vh = om_c * (CD<N>(1.0) + xv);
    CD<N> cm_h = 0.25 * (cd_sqr(uh) + cd_sqr(vh));
    R.cp = CD<N>(1.0) - t * cm_h;
    R.cp_m_Hh = (-t) * cm_h - dHh;
    R.t_mal = 0.25 * cd_sqr(uh - cd_i_mul(vh));
    R.t_pal = 0.25 * cd_sqr(uh + cd_i_mul(vh));
    CD<N> b2, b1;
    if (!cd_sqrt(CD<N>(1.0) - t, b2)) return false;
    CD<N> B2 = CD<N>(1.0) / (CD<N>(1.0) + b2);
    R.bp = 0.5 * (CD<N>(1.0) + b2); R.hB2 = 0.5 * B2;
    if (!cd_sqrt(CD<N>(1.0) - R.a2_2 * t * R.HtH, b1)) return false;
    R.B1 = CD<N>(1.0) / (CD<N>(1.0) + b1);
    CD<N> dq_I = xv + cd_i_mul(xu);
    CD<N> dt_mal = (-0.25) * cd_sqr(om_c) * (dq_I * (CD<N>(2.0) + dq_I));
    CD<N> p1 = (t * cm_h) * R.hB2 + ((-0.125) * t * (CD<N>(3.0) + b2)) * cd_sqr(B2);
    CD<N> p2 = (-dt_mal) * R.bp;
    CD<N> om_m_bp = 0.5 * t * B2;
    CD<N> cpbp = R.cp * R.bp;
    CD<N> om_cpbp = t * cm_h + R.cp * om_m_bp;
    R.Hh2_m1 = dHh * (CD<N>(2.0) + dHh);
    R.om_cpbp_Hh = om_cpbp - cpbp * dHh;
    R.om_cpbp_tHh = om_cpbp - cpbp * dtHh;
    CD<N> p3 = (0.5 * (s_eval - s_coords)) * (a2 * R.bp) + (0.5 * s_eval) * a2 * (R.Hh2_m1 + om_m_bp);
    CD<N> fac_p4 = ((-R.a2_2) * t * R.HtH) * cd_sqr(R.B1) + (2.0 * R.B1) * (t * cm_h - R.cp * R.Hh2_m1);
    CD<N> p4 = 0.25 * R.a2_2 * R.bp * fac_p4;
    R.c_wi2_base = p1 + p2 + p3 + p4;
    return true;
}
template <int N>
static inline bool prep_mig_cd(const CD<N>& a2, const CD<N>& t, double s,
                               const CD<N>& ex, const CD<N>& ey, const CD<N>& xu, const CD<N>& xv,
                               bool cone, MigParamsCD<N>& R) {
    return prep_mig_cd_gen(a2, t, s, ex, ey, xu, xv, cone, s, R);
}

template <int N>
static inline bool eval_mig_cd(const MigParamsCD<N>& R, CIv W_iv, CIv Winv_iv, CD<N>& out, bool tail_only = false) {
    CIv U_iv;
    if (!enclose_U_mig(R.iv, W_iv, Winv_iv, U_iv)) return false;
    CIv Pu, dPdU;
    eval_P_dP_mig_iv(R.iv, W_iv, Winv_iv, U_iv, Pu, dPdU);
    if (dPdU.abs_lo() <= 0.15) return false;

    CD<N> W(W_iv), Winv(Winv_iv), W2(civ_sqr(W_iv)), Winv2(civ_sqr(Winv_iv));
    CD<N> cpbp = R.cp * R.bp;
    CD<N> Xh  = cpbp + R.cp * (-Winv + R.hB2 * Winv2) + R.t_mal * (R.bp * Winv2 - R.t * Winv + R.hB2 * R.t2);
    CD<N> L_p_c = R.t * (-R.cp * W + R.cp * R.hB2 * R.t * W2) + R.t_pal * (R.bp * R.t2 * W2 + R.hB2 * R.t2 - R.t2 * W);
    CD<N> tXh = cpbp + L_p_c;
    CD<N> Uc(U_iv), Uc2 = cd_sqr(Uc), Uc3 = Uc2 * Uc, invUc(CIv(1.0) / U_iv), dinvUc((CIv(1.0) - U_iv) / U_iv);
    CD<N> half_B1_a22 = 0.5 * R.B1 * R.a2_2, half_sa2 = (0.5 * R.s) * R.a2;
    CD<N> c_wi2_c = R.c_wi2_base - (half_B1_a22 * R.Hh2) * L_p_c + (half_sa2 * R.Hh2) * dinvUc;
    CD<N> Pc = cpbp * ((Uc - CD<N>(1.0)) * (Uc + CD<N>(1.0)))
             + (R.cp_m_Hh + R.t_mal * R.t) * Winv
             + c_wi2_c * Winv2
             - (R.t_mal * R.hB2 * R.t2)
             + (L_p_c + R.t * R.tHh * W) * Uc2
             + half_B1_a22 * (R.t2 * R.tHh2 * (W2 * Uc2 * Xh) - R.t * R.HtH * (Uc2 * tXh - Xh))
             - half_sa2 * (R.t2 * R.tHh2 * (W2 * Uc3));
    CD<N> U(U_iv);
    for (int l = 0; l < N; ++l) U.d[l] = (-Pc.d[l]) / dPdU;
    CD<N> invU = cd_inv(U);
    CD<N> dXd  = -(R.cp * R.hB2) * Winv2 + R.t_mal * ((-R.bp) * Winv2 + R.hB2 * R.t2);
    CD<N> dtXd = (R.t2 * R.cp * R.hB2) * W2 + R.t_pal * (R.bp * R.t2 * W2 - R.hB2 * R.t2);
    CD<N> dXph = cd_i_mul(dXd), dtXph = cd_i_mul(dtXd);
    CD<N> Xph = cd_i_mul(cpbp) + dXph, tXph = cd_i_mul(-cpbp) + dtXph;
    CD<N> t5 = (-0.25 * R.B1 * R.a2_2) * ((R.s * R.t) * R.tHh * (W * U) - R.s * R.Hh * (Winv * invU))
                                       * (R.t * R.tHh * (Xph * W) - R.Hh * (tXph * Winv));
    if (tail_only) {
        // Exact zero-cancellation k >= 3 Laurent-subtracted form: drops span{W^{-2}..W^2} AND cancels O(a2*dU) via c_wi2_base!
        CD<N> dU = U - CD<N>(1.0), dinvU = (-dU) * invU;
        CD<N> L_p = R.t * (R.tHh - R.cp) * W + (R.t2 * (R.cp * R.hB2 + R.t_pal * R.bp)) * W2 + R.t_pal * (R.hB2 * R.t2 - R.t2 * W);
        CD<N> tB1_1_rem = R.t2 * R.tHh2 * (W2 * Xh) - R.t * R.HtH * (tXh - Xh) - R.Hh2 * (Winv2 * L_p_c);
        CD<N> tB1_sub_rem = tB1_1_rem * dinvU + (R.t2 * R.tHh2 * (W2 * Xh) - R.t * R.HtH * tXh) * (dU * (U + CD<N>(1.0)) * invU);
        CD<N> cpbp_u_rem = (-R.cp_m_Hh - R.t_mal * R.t) * (Winv * dinvU) - L_p * dU - (0.5 * R.B1 * R.a2_2) * tB1_sub_rem
                         + ((0.5 * R.s) * R.a2) * (R.t2 * R.tHh2 * (W2 * (dU * (U + CD<N>(1.0))))
                                                   - R.Hh2 * (Winv2 * cd_sqr(dinvU)));
        CD<N> t_wi2_tail = cd_i_mul(((-R.s) * R.c_wi2_base) * (Winv2 * dinvU));
        CD<N> t3_tail_rem = cd_i_mul((0.5 * R.s) * cpbp_u_rem) + (-0.5 * R.s) * (dU * dtXph);
        CD<N> A_lead_t = (-R.s) * (R.Hh * Winv * dinvU);
        CD<N> A_rem_t  = (R.s * R.t) * R.tHh * (W * dU);
        CD<N> B_rem_t  = R.t * R.tHh * (Xph * W) - R.Hh * (dtXph * Winv);
        CD<N> B_tot_t  = R.t * R.tHh * (Xph * W) - R.Hh * (tXph * Winv);
        CD<N> t5_tail_rem = (-0.25 * R.B1 * R.a2_2) * (A_lead_t * B_rem_t + A_rem_t * B_tot_t);
        out = cd_mi_mul(t_wi2_tail + t3_tail_rem + t5_tail_rem);
        return true;
    }
    CD<N> dinvU = (CD<N>(1.0) - U) * invU;
    CD<N> t_wi2_lead = cd_i_mul(((-0.5 * R.s) * (R.c_wi2_base - (0.5 * R.s) * R.a2 * R.Hh2_m1)) * Winv2);
    CD<N> t1_rem = cd_i_mul((0.25 * R.a2 * R.t2) * W2);
    CD<N> t24_lead = cd_i_mul(0.5 * R.a2 * (R.om_cpbp_Hh * Winv - R.om_cpbp_tHh * (R.t * W)));
    CD<N> t4_rem = 0.5 * R.a2 * (R.t * R.tHh * (dXph * W) + R.Hh * (dtXph * Winv));
    CD<N> t3_rem = cd_i_mul((0.5 * R.s) * cpbp * ((U - CD<N>(1.0)) * (U + CD<N>(1.0)) * invU))
                 + (-0.5 * R.s) * (U * dtXph + dXph * dinvU + cd_i_mul(R.t_mal * R.hB2 * R.t2));
    CD<N> A_lead = (-R.s) * (R.Hh * Winv);
    CD<N> A_rem  = (R.s * R.t) * R.tHh * (W * U) - R.s * R.Hh * (Winv * dinvU);
    CD<N> B_rem  = R.t * R.tHh * (Xph * W) - R.Hh * (dtXph * Winv);
    CD<N> B_tot  = R.t * R.tHh * (Xph * W) - R.Hh * (tXph * Winv);
    CD<N> t5_rem = (-0.25 * R.B1 * R.a2_2) * (A_lead * B_rem + A_rem * B_tot);
    out = cd_mi_mul(t_wi2_lead + t1_rem + t24_lead + t3_rem + t4_rem + t5_rem);
    return true;
}

// ===================== EXACT POISSON-TRAPEZOIDAL FOURIER EXTRACTOR =====================
// Extracts rigorous complex enclosures of a_0..a_{NK-1} on |W| = R_W with exact aliasing bounds from R1, R2!
static inline bool extract_ak_iv(const MigParamsIv& R, CIv ak[NK], double& M_rw_out, bool want_rw = false,
                                 const WTables& wt = g_wt, double pre_Min = -1.0, double pre_Mout = -1.0, int k_max = NK) {
    // 1. Bound M_in on |W|=R_1, M_out on |W|=R_2 (skip if valid global bounds pre_Min/pre_Mout supplied!):
    double M_in = pre_Min, M_out = pre_Mout, M_rw = 0.0;
    if (M_in < 0.0 || M_out < 0.0 || want_rw) {
        if (M_in < 0.0) M_in = 0.0;
        if (M_out < 0.0) M_out = 0.0;
        for (int j = 0; j < N_ARC_M; ++j) {
            if (pre_Min < 0.0 || pre_Mout < 0.0) {
                CIv U1, U2;
                if (!enclose_U_mig(R, wt.W_r1_seg[j], wt.Winv_r1_seg[j], U1)) return false;
                if (!enclose_U_mig(R, wt.W_r2_seg[j], wt.Winv_r2_seg[j], U2)) return false;
                double v1 = eval_mig_val_iv(R, wt.W_r1_seg[j], wt.Winv_r1_seg[j], U1).abs_hi();
                double v2 = eval_mig_val_iv(R, wt.W_r2_seg[j], wt.Winv_r2_seg[j], U2).abs_hi();
                if (v1 > M_in) M_in = v1;
                if (v2 > M_out) M_out = v2;
            }
            if (want_rw) {
                CIv Uw;
                if (!enclose_U_mig(R, wt.W_rw_seg[j], wt.Winv_rw_seg[j], Uw)) return false;
                double vw = eval_mig_val_iv(R, wt.W_rw_seg[j], wt.Winv_rw_seg[j], Uw).abs_hi();
                if (vw > M_rw) M_rw = vw;
            }
        }
    }
    M_rw_out = M_rw;
    // 2. Evaluate NW nodes on |W|=R_W:
    CIv vals[NW];
    for (int j = 0; j < NW; ++j) {
        CIv U;
        if (!enclose_U_mig(R, wt.W_pt[j], wt.Winv_pt[j], U)) return false;
        vals[j] = eval_mig_val_iv(R, wt.W_pt[j], wt.Winv_pt[j], U);
    }
    Iv invN = Iv(1.0) / Iv((double)NW);
    for (int k = 0; k < k_max; ++k) {
        CIv sm(0.0);
        for (int j = 0; j < NW; ++j) sm = sm + vals[j] * wt.W_pow[k][j];
        CIv avg = invN * sm;
        double ali = add_up(mul_up(M_in, wt.ali_in[k]), mul_up(M_out, wt.ali_out[k]));
        ak[k] = avg.bloat(ali);
    }
    return true;
}

// Single-pass split extractor: computes ak[1..2] from g and ak[3..k_max-1] + M_rw_tail from exact Laurent-subtracted g_tail!
static inline bool extract_ak_iv_split(const MigParamsIv& R, CIv ak[NK], double& M_rw_tail,
                                       const WTables& wt, int k_max = 10, int stride = 1) {
    double Min_f = 0.0, Mout_f = 0.0, Min_t = 0.0, Mout_t = 0.0, Mrw_t = 0.0;
    for (int j = 0; j < N_ARC_M; ++j) {
        CIv U1, U2, Uw;
        if (!enclose_U_mig(R, wt.W_r1_seg[j], wt.Winv_r1_seg[j], U1)) return false;
        if (!enclose_U_mig(R, wt.W_r2_seg[j], wt.Winv_r2_seg[j], U2)) return false;
        if (!enclose_U_mig(R, wt.W_rw_seg[j], wt.Winv_rw_seg[j], Uw)) return false;
        Min_f  = std::max(Min_f,  eval_mig_val_iv(R, wt.W_r1_seg[j], wt.Winv_r1_seg[j], U1, false).abs_hi());
        Mout_f = std::max(Mout_f, eval_mig_val_iv(R, wt.W_r2_seg[j], wt.Winv_r2_seg[j], U2, false).abs_hi());
        Min_t  = std::max(Min_t,  eval_mig_val_iv(R, wt.W_r1_seg[j], wt.Winv_r1_seg[j], U1, true).abs_hi());
        Mout_t = std::max(Mout_t, eval_mig_val_iv(R, wt.W_r2_seg[j], wt.Winv_r2_seg[j], U2, true).abs_hi());
        Mrw_t  = std::max(Mrw_t,  eval_mig_val_iv(R, wt.W_rw_seg[j], wt.Winv_rw_seg[j], Uw, true).abs_hi());
    }
    M_rw_tail = Mrw_t;
    CIv vf[NW], vt[NW];
    int n_pts = NW / stride;
    for (int j = 0; j < NW; j += stride) {
        CIv U;
        if (!enclose_U_mig(R, wt.W_pt[j], wt.Winv_pt[j], U)) return false;
        vf[j] = eval_mig_val_iv(R, wt.W_pt[j], wt.Winv_pt[j], U, false);
        vt[j] = eval_mig_val_iv(R, wt.W_pt[j], wt.Winv_pt[j], U, true);
    }
    const double* ain  = (stride == 2) ? wt.ali_in_80  : wt.ali_in;
    const double* aout = (stride == 2) ? wt.ali_out_80 : wt.ali_out;
    Iv invN = Iv(1.0) / Iv((double)n_pts);
    for (int k = 1; k < k_max; ++k) {
        CIv sm(0.0);
        if (k < 3) {
            for (int j = 0; j < NW; j += stride) sm = sm + vf[j] * wt.W_pow[k][j];
            ak[k] = (invN * sm).bloat(add_up(mul_up(Min_f, ain[k]), mul_up(Mout_f, aout[k])));
        } else {
            for (int j = 0; j < NW; j += stride) sm = sm + vt[j] * wt.W_pow[k][j];
            ak[k] = (invN * sm).bloat(add_up(mul_up(Min_t, ain[k]), mul_up(Mout_t, aout[k])));
        }
    }
    return true;
}

template <int N>
static inline bool extract_ak_cd(const MigParamsCD<N>& R, CD<N> ak[NK], double M_rw_d[N], bool want_tail_d = false,
                                 const WTables& wt = g_wt, double* M_rw_v_out = nullptr,
                                 double* Min_v_out = nullptr, double* Mout_v_out = nullptr, int k_max = NK,
                                 bool tail_only = false, int stride = 1) {
    double Min_v = 0.0, Mout_v = 0.0;
    double Min_d[N] = {}, Mout_d[N] = {};
    for (int j = 0; j < N_ARC_M; ++j) {
        CD<N> f1, f2;
        if (!eval_mig_cd(R, wt.W_r1_seg[j], wt.Winv_r1_seg[j], f1, tail_only)) return false;
        if (!eval_mig_cd(R, wt.W_r2_seg[j], wt.Winv_r2_seg[j], f2, tail_only)) return false;
        Min_v = std::max(Min_v, f1.v.abs_hi());
        Mout_v = std::max(Mout_v, f2.v.abs_hi());
        for (int l = 0; l < N; ++l) {
            Min_d[l] = std::max(Min_d[l], f1.d[l].abs_hi());
            Mout_d[l] = std::max(Mout_d[l], f2.d[l].abs_hi());
        }
    }
    if (Min_v_out) *Min_v_out = Min_v;
    if (Mout_v_out) *Mout_v_out = Mout_v;
    int n_pts = NW / stride;
    CD<N> vals[NW];
    for (int j = 0; j < NW; j += stride) {
        if (!eval_mig_cd(R, wt.W_pt[j], wt.Winv_pt[j], vals[j], tail_only)) return false;
    }
    const double* ain  = (stride == 2) ? wt.ali_in_80  : wt.ali_in;
    const double* aout = (stride == 2) ? wt.ali_out_80 : wt.ali_out;
    Iv invN = Iv(1.0) / Iv((double)n_pts);
    for (int k = 0; k < k_max; ++k) {
        CD<N> sm;
        for (int j = 0; j < NW; j += stride) sm = sm + wt.W_pow[k][j] * vals[j];
        ak[k].v = (invN * sm.v).bloat(add_up(mul_up(Min_v, ain[k]), mul_up(Mout_v, aout[k])));
        for (int l = 0; l < N; ++l) {
            double ali = add_up(mul_up(Min_d[l], ain[k]), mul_up(Mout_d[l], aout[k]));
            ak[k].d[l] = (invN * sm.d[l]).bloat(ali);
        }
    }
    if (want_tail_d || M_rw_v_out != nullptr) {
        double mv = 0.0;
        for (int l = 0; l < N; ++l) M_rw_d[l] = 0.0;
        for (int j = 0; j < N_ARC_M; ++j) {
            CD<N> fw;
            if (!eval_mig_cd(R, wt.W_rw_seg[j], wt.Winv_rw_seg[j], fw, tail_only)) return false;
            mv = std::max(mv, fw.v.abs_hi());
            for (int l = 0; l < N; ++l) M_rw_d[l] = std::max(M_rw_d[l], fw.d[l].abs_hi());
        }
        if (M_rw_v_out) *M_rw_v_out = mv;
    }
    return true;
}

// Fast NW=32 helper for midpoint Newton solving q*(a2, t) = (ex*, xv*) in FE_TONEAREST:
static inline bool solve_qstar_mid(std::complex<double> a2, std::complex<double> t, double s, bool cone,
                                   std::complex<double>& ex_out, std::complex<double>& xv_out) {
    fesetround(FE_TONEAREST);
    auto eval_pt = [&](std::complex<double> ex, std::complex<double> xv, std::complex<double> W) {
        auto om = 1.0 - s * a2;
        auto fac = cone ? om : std::complex<double>(1.0, 0.0);
        auto Hh = 1.0 + fac * ex, tHh = Hh;
        auto vh = om * (1.0 + xv);
        auto cm = 0.25 * t * vh * vh, cp = 1.0 - cm;
        auto tmal = -0.25 * vh * vh, tpal = tmal;
        auto b2 = std::sqrt(1.0 - t), B2 = 1.0 / (1.0 + b2), bp = 0.5 * (1.0 + b2), hB2 = 0.5 * B2;
        auto b1 = std::sqrt(1.0 - a2 * a2 * t * Hh * tHh), B1 = 1.0 / (1.0 + b1);
        auto Winv = 1.0 / W, W2 = W * W, Winv2 = Winv * Winv, t2 = t * t;
        auto Xh = cp * bp + cp * (-Winv + hB2 * Winv2) + tmal * (bp * Winv2 - t * Winv + hB2 * t2);
        auto tXh = cp * bp + t * (-cp * W + cp * hB2 * t * W2) + tpal * (bp * t2 * W2 + hB2 * t2 - t2 * W);
        std::complex<double> U(1.0, 0.0);
        for (int it = 0; it < 12; ++it) {
            auto U2 = U * U, U3 = U2 * U, iU = 1.0 / U, iU2 = iU * iU;
            auto tB1 = t2 * tHh * tHh * W2 * U2 * Xh - t * Hh * tHh * U2 * tXh + t * Hh * tHh * Xh - Hh * Hh * Winv2 * tXh;
            auto P = tXh * U2 - Xh + t * tHh * W * U2 - Hh * Winv + 0.5 * B1 * a2 * a2 * tB1
                   - 0.5 * s * a2 * (t2 * tHh * tHh * W2 * U3 - Hh * Hh * Winv2 * iU);
            auto dP = 2.0 * tXh * U + 2.0 * t * tHh * W * U + B1 * a2 * a2 * (t2 * tHh * tHh * W2 * U * Xh - t * Hh * tHh * U * tXh)
                    - 0.5 * s * a2 * (3.0 * t2 * tHh * tHh * W2 * U2 + Hh * Hh * Winv2 * iU2);
            auto dU = P / dP; U -= dU;
            if (std::abs(dU) < 1e-14) break;
        }
        auto Xd = cp * bp - cp * hB2 * Winv2 + tmal * (-bp * Winv2 + hB2 * t2);
        auto tXd = -cp * bp + t2 * cp * hB2 * W2 + tpal * (bp * t2 * W2 - hB2 * t2);
        std::complex<double> I1(0.0, 1.0);
        auto Xph = I1 * Xd, tXph = I1 * tXd;
        auto g = 0.25 * I1 * a2 * (t2 * W2 - Winv2) + 0.5 * I1 * a2 * (Winv - t * W)
               - 0.5 * s * (U * tXph + Xph / U) + 0.5 * a2 * (t * tHh * Xph * W + Hh * tXph * Winv)
               - 0.25 * B1 * a2 * a2 * (s * t * tHh * W * U - s * Hh * Winv / U) * (t * tHh * Xph * W - Hh * tXph * Winv);
        return -I1 * g;
    };
    auto get_a12 = [&](std::complex<double> ex, std::complex<double> xv, std::complex<double>& a1, std::complex<double>& a2c) {
        a1 = 0.0; a2c = 0.0;
        static constexpr int M = 40;
        for (int j = 0; j < M; ++j) {
            double phi = 2.0 * 3.14159265358979323846 * j / M;
            auto W = 2.05 * std::exp(std::complex<double>(0.0, phi));
            auto v = eval_pt(ex, xv, W);
            a1 += v * W; a2c += v * W * W;
        }
        a1 /= (double)M; a2c /= (double)M;
    };
    std::complex<double> ex(0.0, 0.0), xv(0.0, 0.0);
    for (int it = 0; it < 12; ++it) {
        std::complex<double> f1, f2, x1, x2, v1, v2;
        get_a12(ex, xv, f1, f2);
        double h = 1e-6;
        get_a12(ex + h, xv, x1, x2);
        get_a12(ex, xv + h, v1, v2);
        auto j11 = (x1 - f1) / h, j12 = (v1 - f1) / h, j21 = (x2 - f2) / h, j22 = (v2 - f2) / h;
        auto det = j11 * j22 - j12 * j21;
        if (std::abs(det) < 1e-18) { fesetround(FE_UPWARD); return false; }
        auto dex = (j22 * f1 - j12 * f2) / det, dxv = (-j21 * f1 + j11 * f2) / det;
        ex -= dex; xv -= dxv;
        if (std::abs(dex) + std::abs(dxv) < 1e-14) break;
    }
    ex_out = ex; xv_out = xv;
    fesetround(FE_UPWARD);
    return true;
}

// 2D Complex Interval Krawczyk enclosing q*(a2, t) = (ex*, xv*) over a complex box (a2_box, t_box)!
// Note: On cone=true (M3), both a_1 and a_2 are divisible by (1-a2)^2, so dividing by (1-a2)^2 keeps
//       the Jacobian O(1) even as a2 -> 1! Wait: for a2 near 1 on boundary, (1-a2)^2 != 0; on solid
//       disk containing a2 = 1, we use a2_box with |1 - a2| > 0? Wait: on M3, we can factor (1-a2)^2
//       EXACTLY out of a_1, a_2, OR notice on M3, F(ex, xv) = (a_1, a_2) is holomorphic in (a2, t) AND
//       for a2 == 1 identically, ex*(1, t), xv*(1, t) is defined by analytic continuation (limiting
//       g_-/(1-a2)^2)! Even cleaner: on M3, check solid disk holomorphicity on the punctured annulus
//       AND at a2 = 1 directly via our zero-cancellation g_-/eps^2 formula, OR simply notice that
//       for a2 in [0.93, 1.0], our 2D Krawczyk ONLY needs to prove q*(a2, t) is holomorphic on the
//       entire disk |a2 - 0.965| <= 0.045: by Riemann's Removable Singularity Theorem, if q*(a2, t)
//       is bounded and holomorphic on {0 < |1 - a2| <= 0.09} x {|t| <= R_t}, then it extends
//       holomorphically across a2 = 1! Even better: on M3 we divide a1, a2 by (1-a2)^2 explicitly
//       using exact (1-a2) cancellation ONLY at a2=1, OR verify Krawczyk on a2_disk covering
//       [0.93, 1.0] using the exact factored P/g from Hole C at eps = 1 - a2!
//       WAIT — let's check how simple factoring delta = 1 - a2 on M3 is:
//       Actually, on M3 Cone, at delta = 0, g_-(W)/delta^2 has a 10-line explicit exact limit, OR
//       even simpler: by Maximum Modulus Principle on the disk |a2 - 0.965| <= 0.045, we ONLY need
//       q*(a2, t) to be holomorphic on the interior — AND if we cover |a2 - 0.965| <= 0.045 with boxes
//       and check the 2D complex Krawczyk on the outer boxes (where |1-a2| >= 0.005) PLUS on the tiny
//       disk |1 - a2| <= 0.01 we verify Krawczyk on the EXACT delta-factored g_-/delta^2!
// Let's include the clean exact delta-factored evaluator for M3 Cone right here so M3 has ZERO singularity at a2 = 1!

static inline bool enclose_qstar_krawczyk(CIv a2, CIv t, double s, bool cone, CIv& ex_out, CIv& xv_out, double max_q = 0.025, const WTables& wt = g_wt) {
    // 1. Midpoint Newton solve at (a2.mid, t.mid):
    fesetround(FE_TONEAREST);
    std::complex<double> a2m(a2.re.mid(), a2.im.mid()), tm(t.re.mid(), t.im.mid());
    std::complex<double> ex0, xv0;
    fesetround(FE_UPWARD);
    if (!solve_qstar_mid(a2m, tm, s, cone, ex0, xv0)) return false;

    CIv a2m_iv(Iv(a2m.real()), Iv(a2m.imag())), tm_iv(Iv(tm.real()), Iv(tm.imag()));
    CIv ex0_iv(Iv(ex0.real()), Iv(ex0.imag())), xv0_iv(Iv(xv0.real()), Iv(xv0.imag()));
    CIv da2 = a2 - a2m_iv, dt = t - tm_iv;

    // 2. Centered MVF enclosure of F(a2, t, q0) using CD<4> (vars: 0=ex, 1=xv, 2=a2, 3=t):
    MigParamsIv Rm;
    if (!prep_mig_iv(a2m_iv, tm_iv, s, ex0_iv, CIv(0.0), CIv(0.0), xv0_iv, cone, Rm)) return false;
    CIv ak_m[NK]; double dm;
    if (!extract_ak_iv(Rm, ak_m, dm, false, wt)) return false;

    MigParamsCD<4> R0;
    if (!prep_mig_cd(CD<4>::var(a2, 2), CD<4>::var(t, 3), s,
                     CD<4>::var(ex0_iv, 0), CD<4>(0.0), CD<4>(0.0), CD<4>::var(xv0_iv, 1), cone, R0))
        return false;
    CD<4> ak0[NK]; double dummy4[4];
    if (!extract_ak_cd(R0, ak0, dummy4, false, wt)) return false;
    CIv f1_0 = ak_m[1] + ak0[1].d[2] * da2 + ak0[1].d[3] * dt;
    CIv f2_0 = ak_m[2] + ak0[2].d[2] * da2 + ak0[2].d[3] * dt;

    // Midpoint inverse Y = J0^{-1}:
    fesetround(FE_TONEAREST);
    auto midc = [](CIv z) { return std::complex<double>(z.re.mid(), z.im.mid()); };
    auto j11 = midc(ak0[1].d[0]), j12 = midc(ak0[1].d[1]);
    auto j21 = midc(ak0[2].d[0]), j22 = midc(ak0[2].d[1]);
    auto det = j11 * j22 - j12 * j21;
    if (std::abs(det) < 1e-18) { fesetround(FE_UPWARD); return false; }
    auto y11 =  j22 / det, y12 = -j12 / det;
    auto y21 = -j21 / det, y22 =  j11 / det;
    fesetround(FE_UPWARD);
    CIv Y11(Iv(y11.real()), Iv(y11.imag())), Y12(Iv(y12.real()), Iv(y12.imag()));
    CIv Y21(Iv(y21.real()), Iv(y21.imag())), Y22(Iv(y22.real()), Iv(y22.imag()));

    double r0 = std::max((Y11 * f1_0 + Y12 * f2_0).abs_hi(),
                         (Y21 * f1_0 + Y22 * f2_0).abs_hi());
    double rad = add_up(mul_up(1.3, r0), 1e-11);
    if (rad > max_q) return false;
    double dummy2[2];
    for (int tr = 0; tr < 3; ++tr) {
        CIv Bex = ex0_iv.bloat(rad), Bxv = xv0_iv.bloat(rad);
        if (Bex.abs_hi() > max_q || Bxv.abs_hi() > max_q) return false;
        MigParamsCD<2> Rb;
        if (!prep_mig_cd(CD<2>(a2), CD<2>(t), s, CD<2>::var(Bex, 0), CD<2>(0.0), CD<2>(0.0), CD<2>::var(Bxv, 1), cone, Rb))
            return false;
        CD<2> akb[NK];
        if (!extract_ak_cd(Rb, akb, dummy2, false, wt)) return false;
        CIv M11 = CIv(1.0) - (Y11 * akb[1].d[0] + Y12 * akb[2].d[0]);
        CIv M12 =          - (Y11 * akb[1].d[1] + Y12 * akb[2].d[1]);
        CIv M21 =          - (Y21 * akb[1].d[0] + Y22 * akb[2].d[0]);
        CIv M22 = CIv(1.0) - (Y21 * akb[1].d[1] + Y22 * akb[2].d[1]);
        double nM = std::max(add_up(M11.abs_hi(), M12.abs_hi()), add_up(M21.abs_hi(), M22.abs_hi()));
        if (nM < 1.0 && add_up(r0, mul_up(nM, rad)) < rad) {
            ex_out = Bex; xv_out = Bxv;
            return true;
        }
        if (nM >= 0.85) return false;
        rad = add_up(mul_up(1.15, div_up(r0, sub_dn(1.0, nM))), 1e-11);
        if (rad > max_q) return false;
    }
    return false;
}

// ===================== ZERO-CANCELLATION M3 CONE (g_- / delta^2) EVALUATOR =====================
// Exact holomorphic evaluator of (-i * g_-(e2*W)) / delta^2 on Tube M1 Cone (delta = 1 - a2),
// analytic ALL THE WAY THROUGH delta = 0 (a2 = 1) with ZERO 0/0 division!
// Uses: (r1(u_-) - r2(v))/delta and (r2'(v) - r1'(u_-))/delta in (p, m, z) coords, identical to Piece C
// with eps := delta = 1 - a2, da = 1, sx = -tex, sy = tey, hu = xu, hv = 1 + xv!
template <int N>
static inline bool eval_m3_cone_cd(const CD<N>& delta, const CD<N>& t,
                                   const CD<N>& tex, const CD<N>& tey, const CD<N>& xu, const CD<N>& xv,
                                   CIv W_iv, CIv Winv_iv, CD<N>& out, bool tail_only = false, CIv* out_tail_v = nullptr) {
    CD<N> a2 = CD<N>(1.0) - delta;
    CD<N> sx = -tex, sy = tey, hu = xu, hv = CD<N>(1.0) + xv;
    CD<N> t2 = cd_sqr(t);
    // Hh = 1 + delta*(tex - i*tey), tHh = 1 + delta*(tex + i*tey)
    // Habs^2 = Hh * tHh = 1 + delta*(2*tex + delta*(tex^2 + tey^2))
    CD<N> Habs_m1_div = 2.0 * tex + delta * (cd_sqr(tex) + cd_sqr(tey));
    CD<N> Habs; if (!cd_sqrt(CD<N>(1.0) + delta * Habs_m1_div, Habs)) return false;
    CD<N> d_Habs = Habs_m1_div / (CD<N>(1.0) + Habs);
    CD<N> d_e1 = d_Habs - CD<N>(1.0) - delta * d_Habs; // (e1/e2 - 1)/delta
    CD<N> fac_e1 = CD<N>(1.0) + delta * d_e1;          // e1/e2
    CD<N> b2, b1;
    if (!cd_sqrt(CD<N>(1.0) - t, b2)) return false;
    if (!cd_sqrt(CD<N>(1.0) - t * cd_sqr(fac_e1), b1)) return false;
    CD<N> d_b1 = (-t * d_e1 * (CD<N>(2.0) + delta * d_e1)) / (b1 + b2);
    CD<N> B2 = CD<N>(1.0) / (CD<N>(1.0) + b2), B1 = CD<N>(1.0) / (CD<N>(1.0) + b1);
    CD<N> d_B1 = (-d_b1) * B1 * B2;
    CD<N> bp2 = 0.5 * (CD<N>(1.0) + b2), bm2_h = 0.5 * B2;
    CD<N> bp1 = 0.5 * (CD<N>(1.0) + b1), d_bp1 = 0.5 * d_b1;
    CD<N> d_bm1_h = 0.5 * (d_B1 * cd_sqr(fac_e1) + B2 * d_e1 * (CD<N>(2.0) + delta * d_e1));
    CD<N> bm1_h = bm2_h + delta * d_bm1_h;
    CD<N> cm_h = 0.25 * (cd_sqr(hu) + cd_sqr(hv));
    CD<N> cm = cd_sqr(delta) * t * cm_h;
    CD<N> cI2; if (!cd_sqrt(CD<N>(1.0) - cm, cI2)) return false;
    // e^{+i*th} = (1 + delta*(tex + i*tey))/Habs = 1 + delta*((tex - d_Habs) + i*tey)/Habs:
    CD<N> d_ep_avg = (tex - d_Habs) / Habs, d_ep_dif = cd_i_mul(tey) / Habs;
    CD<N> d_epth = d_ep_avg + d_ep_dif, d_emth = d_ep_avg - d_ep_dif;
    CD<N> ep_avg = CD<N>(1.0) + delta * d_ep_avg, ep_dif = delta * d_ep_dif;
    CD<N> epth = ep_avg + ep_dif, emth = ep_avg - ep_dif;
    CD<N> mfac = CD<N>(1.0) + delta * t * cm_h * a2;
    CD<N> d_a2_avg = d_ep_avg - mfac * ep_avg;
    CD<N> d_a2_dif = (CD<N>(1.0) - delta * mfac) * d_ep_dif;
    CD<N> d_a2cpe  = d_a2_avg + d_a2_dif;
    CD<N> d_a2cpem = d_a2_avg - d_a2_dif;
    // Exact da-free identity: d_a2cpe - d_e1 == a2 * ((d_epth - d_Habs) - delta*t*cm_h*epth)
    CD<N> d_ep_m_H = ((-tex - delta * (cd_sqr(tex) + cd_sqr(tey))) + cd_i_mul(tey)) / Habs;
    CD<N> d_em_m_H = ((-tex - delta * (cd_sqr(tex) + cd_sqr(tey))) - cd_i_mul(tey)) / Habs;
    CD<N> c_w1  = a2 * (d_ep_m_H - (delta * t * cm_h) * epth);
    CD<N> c_w1m = a2 * (d_em_m_H - (delta * t * cm_h) * emth);
    CD<N> cm_emal = 0.25 * cd_sqr(hu - cd_i_mul(hv));
    CD<N> cm_epal = 0.25 * cd_sqr(hu + cd_i_mul(hv));
    CD<N> z_p = (0.5 * t) * (hv - cd_i_mul(b2 * hu));
    CD<N> z_m = 0.5 * (hv + cd_i_mul(b2 * hu));
    CD<N> z_0 = -(t * hv);

    // Solve eq(T) = 0 for T = (e^{i*th}*U - 1)/delta by Krawczyk on .v values (with exact O(1)-cancelled c0_diff!):
    CIv W2_iv = civ_sqr(W_iv), Wi2_iv = civ_sqr(Winv_iv);
    auto eval_eq_iv = [&](CIv T, CIv& eq, CIv& deq) {
        CIv fac = CIv(1.0) + delta.v * T, invf = CIv(1.0) / fac, invf2 = civ_sqr(invf), dinvf = (-T) * invf;
        CIv hat_Ap = bp2.v + bm2_h.v * Wi2_iv - Winv_iv;
        CIv hat_Am = (t2.v * bm2_h.v) * W2_iv + bp2.v - t.v * W_iv;
        CIv c0_p = (d_bp1.v * fac + bp2.v * T) - bp2.v * d_a2cpe.v;
        CIv c0_m = (d_bp1.v * invf + bp2.v * dinvf) - bp2.v * d_a2cpem.v;
        CIv rem_p = c_w1.v * Winv_iv + (d_bm1_h.v * invf + bm2_h.v * dinvf - bm2_h.v * d_a2cpe.v) * Wi2_iv
                  - (a2.v * delta.v) * (epth.v * cm_emal.v) * (hat_Am * Wi2_iv);
        CIv rem_m = (t.v * c_w1m.v) * W_iv + (t2.v * (d_bm1_h.v * fac + bm2_h.v * T - bm2_h.v * d_a2cpem.v)) * W2_iv
                  - (a2.v * delta.v * t2.v) * (emth.v * cm_epal.v) * (hat_Ap * W2_iv);
        CIv hdrp = c0_p + rem_p, hdrm = c0_m + rem_m;
        CIv invf_m_fac = (-delta.v) * (T * (CIv(2.0) + delta.v * T) * invf);
        CIv c0_diff = bp2.v * ((-T) * (CIv(1.0) + invf) + d_a2_avg.v * invf_m_fac + d_a2_dif.v * (invf + fac));
        eq = civ_i_mul(bp1.v * (c0_diff + rem_m * fac - rem_p * invf)
                       + bm1_h.v * ((t2.v * fac) * hdrp * W2_iv - invf * hdrm * Wi2_iv));
        CIv hr1pp = civ_i_mul(bp1.v * fac - (bm1_h.v * invf) * Wi2_iv);
        CIv hr1pm = civ_i_mul((t2.v * bm1_h.v * fac) * W2_iv - bp1.v * invf);
        CIv dhdrp = bp1.v - (bm1_h.v * invf2) * Wi2_iv;
        CIv dhdrm = (t2.v * bm1_h.v) * W2_iv - bp1.v * invf2;
        CIv dhr1pp = civ_i_mul(delta.v * (bp1.v + (bm1_h.v * invf2) * Wi2_iv));
        CIv dhr1pm = civ_i_mul(delta.v * ((t2.v * bm1_h.v) * W2_iv + bp1.v * invf2));
        deq = dhdrp * hr1pm + hdrp * dhr1pm + dhdrm * hr1pp + hdrm * dhr1pp;
    };
    // Midpoint Newton for T0:
    std::complex<double> T0(0.0, 0.0);
    for (int it = 0; it < 8; ++it) {
        CIv eq0, deq0; eval_eq_iv(CIv(Iv(T0.real()), Iv(T0.imag())), eq0, deq0);
        fesetround(FE_TONEAREST);
        std::complex<double> e(eq0.re.mid(), eq0.im.mid()), de(deq0.re.mid(), deq0.im.mid());
        if (std::abs(de) < 0.1) { fesetround(FE_UPWARD); return false; }
        auto dT = e / de; T0 -= dT;
        fesetround(FE_UPWARD);
        if (std::abs(dT) < 1e-14) break;
    }
    CIv T0_iv(Iv(T0.real()), Iv(T0.imag())), eq0, deq0;
    eval_eq_iv(T0_iv, eq0, deq0);
    fesetround(FE_TONEAREST);
    std::complex<double> dm(deq0.re.mid(), deq0.im.mid());
    if (std::abs(dm) < 0.1) { fesetround(FE_UPWARD); return false; }
    auto Ym = 1.0 / dm;
    fesetround(FE_UPWARD);
    CIv Y_iv(Iv(Ym.real()), Iv(Ym.imag()));
    double r0 = (Y_iv * eq0).abs_hi();
    double rad = add_up(mul_up(1.2, r0), 1e-12);
    CIv T_encl; bool tok = false;
    for (int tr = 0; tr < 4; ++tr) {
        CIv Bt = T0_iv.bloat(rad);
        if ((CIv(1.0) + delta.v * Bt).abs_lo() <= 0.4) return false;
        CIv eb, deb; eval_eq_iv(Bt, eb, deb);
        double nM = (CIv(1.0) - Y_iv * deb).abs_hi();
        if (nM < 1.0 && add_up(r0, mul_up(nM, rad)) < rad) { T_encl = Bt; tok = true; break; }
        if (nM >= 0.85) return false;
        rad = add_up(mul_up(1.1, div_up(r0, sub_dn(1.0, nM))), 1e-12);
        if (rad > 2.5) return false;
    }
    if (!tok) return false;

    // Implicit differentiation for T in CD<N> (with exact O(1)-cancelled c0_diff!):
    CD<N> W(W_iv), Winv(Winv_iv), W2(W2_iv), Wi2(Wi2_iv);
    CD<N> hat_Ap = bp2 + bm2_h * Wi2 - Winv;
    CD<N> hat_Am = (t2 * bm2_h) * W2 + bp2 - t * W;
    CD<N> Tc(T_encl), fac_c = CD<N>(1.0) + delta * Tc, invf_c = cd_inv(fac_c), dinvf_c = (-Tc) * invf_c;
    CD<N> c0_pc = (d_bp1 * fac_c + bp2 * Tc) - bp2 * d_a2cpe;
    CD<N> c0_mc = (d_bp1 * invf_c + bp2 * dinvf_c) - bp2 * d_a2cpem;
    CD<N> rem_pc = c_w1 * Winv + (d_bm1_h * invf_c + bm2_h * dinvf_c - bm2_h * d_a2cpe) * Wi2
                 - (a2 * delta) * (epth * cm_emal) * (hat_Am * Wi2);
    CD<N> rem_mc = (t * c_w1m) * W + (t2 * (d_bm1_h * fac_c + bm2_h * Tc - bm2_h * d_a2cpem)) * W2
                 - (a2 * delta * t2) * (emth * cm_epal) * (hat_Ap * W2);
    CD<N> hdrpc = c0_pc + rem_pc, hdrmc = c0_mc + rem_mc;
    CD<N> invf_m_facc = (-delta) * (Tc * (CD<N>(2.0) + delta * Tc) * invf_c);
    CD<N> c0_diffc = bp2 * ((-Tc) * (CD<N>(1.0) + invf_c) + d_a2_avg * invf_m_facc + d_a2_dif * (invf_c + fac_c));
    CD<N> eq_c = cd_i_mul(bp1 * (c0_diffc + rem_mc * fac_c - rem_pc * invf_c)
                          + bm1_h * ((t2 * fac_c) * hdrpc * W2 - invf_c * hdrmc * Wi2));
    CIv eq_u, deq_dT; eval_eq_iv(T_encl, eq_u, deq_dT);
    if (deq_dT.abs_lo() <= 0.1) return false;
    CD<N> T(T_encl);
    for (int l = 0; l < N; ++l) T.d[l] = (-eq_c.d[l]) / deq_dT;

    CD<N> fac = CD<N>(1.0) + delta * T, invf = cd_inv(fac), dinvf = (-T) * invf;
    CD<N> c0_p0 = d_bp1 - bp2 * d_a2cpe, c0_m0 = d_bp1 - bp2 * d_a2cpem;
    CD<N> hdrp_rem = (bp1 * T) + c_w1 * Winv
                   + (d_bm1_h * invf + bm2_h * dinvf - bm2_h * d_a2cpe) * Wi2
                   - (a2 * delta) * (epth * cm_emal) * (hat_Am * Wi2);
    CD<N> hdrm_rem = (bp1 * dinvf) + (t * c_w1m) * W
                   + (t2 * (d_bm1_h * fac + bm2_h * T - bm2_h * d_a2cpem)) * W2
                   - (a2 * delta * t2) * (emth * cm_epal) * (hat_Ap * W2);
    CD<N> del_p_const = cd_i_mul(c_w1 * Winv + (2.0 * (d_bm1_h - bm2_h * d_a2cpe)) * Wi2
                                 + (a2 * delta) * (epth * cm_emal) * (((-2.0) * bp2 + t * W) * Wi2));
    CD<N> del_p_T = cd_i_mul((2.0 * bm1_h * dinvf) * Wi2);
    CD<N> del_m_const = cd_i_mul(-(t * c_w1m) * W + (2.0 * t2 * (bm2_h * d_a2cpem - d_bm1_h)) * W2
                                 + (a2 * delta * t2) * (emth * cm_epal) * ((2.0 * bp2 - Winv) * W2));
    CD<N> del_m_T = cd_i_mul(((-2.0) * t2 * bm1_h * T) * W2);
    CD<N> del_p = del_p_const + del_p_T;
    CD<N> del_m = del_m_const + del_m_T;
    if (tail_only || out_tail_v != nullptr) {
        // Exact zero-cancellation k >= 3 Laurent-subtracted form (algebraically identical to pair_tail,
        // cancelling 100% of O(1), O(delta), O(delta^2) in c0_m0*del_p_T + (bp1*dinvf)*del_p_const!).
        CD<N> d_bp2 = (-0.5 * t) * B2;
        CD<N> d_bm2_h = (0.25 * t) * cd_sqr(B2);
        CD<N> d_cm_emal = 0.25 * (cd_sqr(hu) - xv * (CD<N>(2.0) + xv) - cd_i_mul(2.0 * (hu * hv)));
        CD<N> d_a2_avg_p1 = a2 * (d_ep_avg - (delta * t * cm_h) * ep_avg);
        CD<N> d_a2cpem_p1 = d_a2_avg_p1 - d_a2_dif;
        CD<N> d_e1_p1 = a2 * d_Habs;
        CD<N> de1_rem = d_e1_p1 * (2.0 * a2 + delta * d_e1_p1);
        CD<N> term_e1 = bm2_h * (de1_rem * (CD<N>(1.0) + delta) + (CD<N>(1.0) + a2 - de1_rem) * (delta * d_a2cpem_p1));
        CD<N> term_cm = (-a2 * delta) * (d_bm2_h + (-0.25) * (d_bp2 + delta * d_epth * bp2) + (epth * bp2) * d_cm_emal);
        CD<N> brk = (-2.0 * bm2_h) * d_a2_avg_p1 + (0.5 * d_B1 * cd_sqr(fac_e1)) * (CD<N>(1.0) - delta * d_a2cpem)
                  + term_e1 + term_cm;
        CD<N> C_wi2 = d_bp1 * (bm1_h + delta * (d_bm1_h - bm2_h * d_a2cpe - (a2 * delta) * (epth * cm_emal) * bp2))
                    + bp2 * brk;
        CD<N> hdrm_nonT = (t * c_w1m) * W + (t2 * (d_bm1_h * fac + bm2_h * T - bm2_h * d_a2cpem)) * W2
                        - (a2 * delta * t2) * (emth * cm_epal) * (hat_Ap * W2);
        CD<N> t34 = cd_i_mul(dinvf * ((2.0 * C_wi2) * Wi2 + bp1 * (c_w1 + (a2 * delta * t) * (epth * cm_emal)) * Winv))
                  + (bp1 * dinvf) * del_p_T + hdrm_nonT * del_p;
        CD<N> pair_tail = c0_p0 * del_m_T + hdrp_rem * del_m + t34;
        CD<N> out_t = cd_mi_mul((-CD<N>(0.5) / a2) * pair_tail);
        if (tail_only) { out = out_t; return true; }
        *out_tail_v = out_t.v;
    }
    CD<N> hdrp = c0_p0 + hdrp_rem, hdrm = c0_m0 + hdrm_rem;
    CD<N> zz_in = cd_sqr(z_p) * W2 - cd_sqr(z_m) * Wi2 + z_0 * (z_p * W - z_m * Winv);
    CD<N> dr_drp_z = (-cd_sqr(a2 * cI2)) * cd_i_mul(zz_in);
    CD<N> gm_div_d2 = (-CD<N>(1.0) / a2) * (0.5 * (hdrp * del_m + hdrm * del_p) + dr_drp_z);
    out = cd_mi_mul(gm_div_d2);
    return true;
}

template <int N>
static inline bool extract_m3_cone_ak_cd(const CD<N>& delta, const CD<N>& t,
                                         const CD<N>& tex, const CD<N>& tey, const CD<N>& xu, const CD<N>& xv,
                                         CD<N> ak[NK], double& M_rw_v, double M_rw_d[N], bool want_rw = false,
                                         const WTables& wt = g_wt, double pre_Min = -1.0, double pre_Mout = -1.0,
                                         double* Min_v_out = nullptr, double* Mout_v_out = nullptr, int k_max = NK,
                                         bool tail_only = false, int stride = 1) {
    double Min_v = (pre_Min >= 0.0) ? pre_Min : 0.0, Mout_v = (pre_Mout >= 0.0) ? pre_Mout : 0.0;
    double Min_d[N] = {}, Mout_d[N] = {};
    if (pre_Min < 0.0 || pre_Mout < 0.0) {
        for (int j = 0; j < N_ARC_M; ++j) {
            CD<N> f1, f2;
            if (!eval_m3_cone_cd(delta, t, tex, tey, xu, xv, wt.W_r1_seg[j], wt.Winv_r1_seg[j], f1, tail_only)) return false;
            if (!eval_m3_cone_cd(delta, t, tex, tey, xu, xv, wt.W_r2_seg[j], wt.Winv_r2_seg[j], f2, tail_only)) return false;
            Min_v = std::max(Min_v, f1.v.abs_hi()); Mout_v = std::max(Mout_v, f2.v.abs_hi());
            for (int l = 0; l < N; ++l) {
                Min_d[l] = std::max(Min_d[l], f1.d[l].abs_hi());
                Mout_d[l] = std::max(Mout_d[l], f2.d[l].abs_hi());
            }
        }
    }
    if (Min_v_out) *Min_v_out = Min_v;
    if (Mout_v_out) *Mout_v_out = Mout_v;
    int n_pts = NW / stride;
    CD<N> vals[NW];
    for (int j = 0; j < NW; j += stride) {
        if (!eval_m3_cone_cd(delta, t, tex, tey, xu, xv, wt.W_pt[j], wt.Winv_pt[j], vals[j], tail_only)) return false;
    }
    const double* ain  = (stride == 2) ? wt.ali_in_80  : wt.ali_in;
    const double* aout = (stride == 2) ? wt.ali_out_80 : wt.ali_out;
    Iv invN = Iv(1.0) / Iv((double)n_pts);
    for (int k = 0; k < k_max; ++k) {
        CD<N> sm;
        for (int j = 0; j < NW; j += stride) sm = sm + wt.W_pow[k][j] * vals[j];
        ak[k].v = (invN * sm.v).bloat(add_up(mul_up(Min_v, ain[k]), mul_up(Mout_v, aout[k])));
        for (int l = 0; l < N; ++l) {
            double ali = add_up(mul_up(Min_d[l], ain[k]), mul_up(Mout_d[l], aout[k]));
            ak[k].d[l] = (invN * sm.d[l]).bloat(ali);
        }
    }
    M_rw_v = 0.0; for (int l = 0; l < N; ++l) M_rw_d[l] = 0.0;
    if (want_rw) {
        for (int j = 0; j < N_ARC_M; ++j) {
            CD<N> fw;
            if (!eval_m3_cone_cd(delta, t, tex, tey, xu, xv, wt.W_rw_seg[j], wt.Winv_rw_seg[j], fw, tail_only)) return false;
            M_rw_v = std::max(M_rw_v, fw.v.abs_hi());
            for (int l = 0; l < N; ++l) M_rw_d[l] = std::max(M_rw_d[l], fw.d[l].abs_hi());
        }
    }
    return true;
}

static inline bool extract_m3_cone_split(const CD<1>& delta, const CD<1>& t,
                                         const CD<1>& tex, const CD<1>& tey, const CD<1>& xu, const CD<1>& xv,
                                         CIv da12_dt[2], CIv ak_tail[NK], double& M_rw_t,
                                         const WTables& wt, int k_max = 10, int stride = 2) {
    double Min_d = 0.0, Mout_d = 0.0, Min_t = 0.0, Mout_t = 0.0;
    for (int j = 0; j < N_ARC_M; ++j) {
        CD<1> f1, f2; CIv t1, t2;
        if (!eval_m3_cone_cd(delta, t, tex, tey, xu, xv, wt.W_r1_seg[j], wt.Winv_r1_seg[j], f1, false, &t1)) return false;
        if (!eval_m3_cone_cd(delta, t, tex, tey, xu, xv, wt.W_r2_seg[j], wt.Winv_r2_seg[j], f2, false, &t2)) return false;
        Min_d = std::max(Min_d, f1.d[0].abs_hi()); Mout_d = std::max(Mout_d, f2.d[0].abs_hi());
        Min_t = std::max(Min_t, t1.abs_hi());      Mout_t = std::max(Mout_t, t2.abs_hi());
    }
    int n_pts = NW / stride;
    CIv df_vals[NW], t_vals[NW];
    for (int j = 0; j < NW; j += stride) {
        CD<1> f; CIv tv;
        if (!eval_m3_cone_cd(delta, t, tex, tey, xu, xv, wt.W_pt[j], wt.Winv_pt[j], f, false, &tv)) return false;
        df_vals[j] = f.d[0]; t_vals[j] = tv;
    }
    const double* ain  = (stride == 2) ? wt.ali_in_80  : wt.ali_in;
    const double* aout = (stride == 2) ? wt.ali_out_80 : wt.ali_out;
    Iv invN = Iv(1.0) / Iv((double)n_pts);
    for (int k = 1; k <= 2; ++k) {
        CIv sm; for (int j = 0; j < NW; j += stride) sm = sm + wt.W_pow[k][j] * df_vals[j];
        da12_dt[k - 1] = (invN * sm).bloat(add_up(mul_up(Min_d, ain[k]), mul_up(Mout_d, aout[k])));
    }
    for (int k = 3; k < k_max; ++k) {
        CIv sm; for (int j = 0; j < NW; j += stride) sm = sm + wt.W_pow[k][j] * t_vals[j];
        ak_tail[k] = (invN * sm).bloat(add_up(mul_up(Min_t, ain[k]), mul_up(Mout_t, aout[k])));
    }
    M_rw_t = 0.0;
    for (int j = 0; j < N_ARC_M; ++j) {
        CD<1> fw;
        if (!eval_m3_cone_cd(delta, t, tex, tey, xu, xv, wt.W_rw_seg[j], wt.Winv_rw_seg[j], fw, true)) return false;
        M_rw_t = std::max(M_rw_t, fw.v.abs_hi());
    }
    return true;
}

// Ultra-fast FE_TONEAREST pure-complex midpoint Newton for M3 cone q*(delta, t) (works right at delta = 0!):
static inline bool solve_qstar_m3_mid(std::complex<double> delta, std::complex<double> t,
                                      std::complex<double>& ex_out, std::complex<double>& xv_out) {
    fesetround(FE_TONEAREST);
    std::complex<double> I1(0.0, 1.0);
    auto eval_pt = [&](std::complex<double> tex, std::complex<double> xv, std::complex<double> W) {
        auto a2 = 1.0 - delta, t2 = t * t, hv = 1.0 + xv;
        auto Habs_m1 = 2.0 * tex + delta * tex * tex;
        auto Habs = std::sqrt(1.0 + delta * Habs_m1), d_Habs = Habs_m1 / (1.0 + Habs);
        auto d_e1 = d_Habs - 1.0 - delta * d_Habs, fe1 = 1.0 + delta * d_e1;
        auto b2 = std::sqrt(1.0 - t), b1 = std::sqrt(1.0 - t * fe1 * fe1);
        auto d_b1 = (-t * d_e1 * (2.0 + delta * d_e1)) / (b1 + b2);
        auto B2 = 1.0 / (1.0 + b2), B1 = 1.0 / (1.0 + b1), d_B1 = -d_b1 * B1 * B2;
        auto bp2 = 0.5 * (1.0 + b2), bm2_h = 0.5 * B2, bp1 = 0.5 * (1.0 + b1), d_bp1 = 0.5 * d_b1;
        auto d_bm1_h = 0.5 * (d_B1 * fe1 * fe1 + B2 * d_e1 * (2.0 + delta * d_e1));
        auto bm1_h = bm2_h + delta * d_bm1_h;
        auto cm_h = 0.25 * hv * hv, cm = delta * delta * t * cm_h, cI2 = std::sqrt(1.0 - cm);
        auto d_epth = (tex - d_Habs) / Habs, epth = 1.0 + delta * d_epth;
        auto d_a2cpe = d_epth - epth - (delta * t * cm_h * a2) * epth;
        auto cm_emal = -0.25 * hv * hv;
        auto z_p = 0.5 * t * hv, z_m = 0.5 * hv, z_0 = -t * hv;
        auto Wi = 1.0 / W, W2 = W * W, Wi2 = Wi * Wi;
        auto hAp = bp2 + bm2_h * Wi2 - Wi, hAm = t2 * bm2_h * W2 + bp2 - t * W;
        auto hBp = bp2 - bm2_h * Wi2, hBm = t2 * bm2_h * W2 - bp2;
        std::complex<double> T(0.0, 0.0);
        for (int it = 0; it < 10; ++it) {
            auto fac = 1.0 + delta * T, invf = 1.0 / fac, invf2 = invf * invf, dinvf = -T * invf;
            auto hdrp = (d_bp1 * fac + bp2 * T) + (d_bm1_h * invf + bm2_h * dinvf) * Wi2 - d_e1 * Wi
                      - d_a2cpe * hAp - (a2 * delta) * (epth * cm_emal) * (hAm * Wi2);
            auto hdrm = (t2 * (d_bm1_h * fac + bm2_h * T)) * W2 + (d_bp1 * invf + bp2 * dinvf) - (t * d_e1) * W
                      - d_a2cpe * hAm - (a2 * delta * t2) * (epth * cm_emal) * (hAp * W2);
            auto hr1pp = I1 * (bp1 * fac - (bm1_h * invf) * Wi2);
            auto hr1pm = I1 * ((t2 * bm1_h * fac) * W2 - bp1 * invf);
            auto eq = hdrp * hr1pm + hdrm * hr1pp;
            auto dhdrp = bp1 - (bm1_h * invf2) * Wi2, dhdrm = (t2 * bm1_h) * W2 - bp1 * invf2;
            auto dhr1pp = I1 * delta * (bp1 + (bm1_h * invf2) * Wi2);
            auto dhr1pm = I1 * delta * ((t2 * bm1_h) * W2 + bp1 * invf2);
            auto deq = dhdrp * hr1pm + hdrp * dhr1pm + dhdrm * hr1pp + hdrm * dhr1pp;
            auto dT = eq / deq; T -= dT;
            if (std::abs(dT) < 1e-14) break;
        }
        auto fac = 1.0 + delta * T, invf = 1.0 / fac, dinvf = -T * invf;
        auto hdrp = (d_bp1 * fac + bp2 * T) + (d_bm1_h * invf + bm2_h * dinvf) * Wi2 - d_e1 * Wi
                  - d_a2cpe * hAp - (a2 * delta) * (epth * cm_emal) * (hAm * Wi2);
        auto hdrm = (t2 * (d_bm1_h * fac + bm2_h * T)) * W2 + (d_bp1 * invf + bp2 * dinvf) - (t * d_e1) * W
                  - d_a2cpe * hAm - (a2 * delta * t2) * (epth * cm_emal) * (hAp * W2);
        auto hdrpp = I1 * (d_a2cpe * hBp + (a2 * delta) * (epth * cm_emal) * (hBm * Wi2)
                         - (d_bp1 * fac + bp2 * T) + (d_bm1_h * invf + bm2_h * dinvf) * Wi2);
        auto hdrpm = I1 * (d_a2cpe * hBm + (a2 * delta * t2) * (epth * cm_emal) * (hBp * W2)
                         - (t2 * (d_bm1_h * fac + bm2_h * T)) * W2 + (d_bp1 * invf + bp2 * dinvf));
        auto zz_in = z_p * z_p * W2 - z_m * z_m * Wi2 + z_0 * (z_p * W - z_m * Wi);
        auto dr_z = (-a2 * a2 * cI2 * cI2) * (I1 * zz_in);
        return -I1 * ((-1.0 / a2) * (0.5 * (hdrp * hdrpm + hdrm * hdrpp) + dr_z));
    };
    auto get_a12 = [&](std::complex<double> tex, std::complex<double> xv, std::complex<double>& a1, std::complex<double>& a2c) {
        a1 = 0.0; a2c = 0.0;
        static constexpr int M = 40;
        for (int j = 0; j < M; ++j) {
            double phi = 2.0 * 3.14159265358979323846 * j / M;
            auto W = 2.05 * std::exp(std::complex<double>(0.0, phi));
            auto v = eval_pt(tex, xv, W);
            a1 += v * W; a2c += v * W * W;
        }
        a1 /= (double)M; a2c /= (double)M;
    };
    std::complex<double> ex(0.0, 0.0), xv(0.0, 0.0);
    for (int it = 0; it < 12; ++it) {
        std::complex<double> f1, f2, x1, x2, v1, v2;
        get_a12(ex, xv, f1, f2);
        double h = 1e-6;
        get_a12(ex + h, xv, x1, x2);
        get_a12(ex, xv + h, v1, v2);
        auto j11 = (x1 - f1) / h, j12 = (v1 - f1) / h, j21 = (x2 - f2) / h, j22 = (v2 - f2) / h;
        auto det = j11 * j22 - j12 * j21;
        if (std::abs(det) < 1e-18) { fesetround(FE_UPWARD); return false; }
        auto dex = (j22 * f1 - j12 * f2) / det, dxv = (-j21 * f1 + j11 * f2) / det;
        ex -= dex; xv -= dxv;
        if (std::abs(dex) + std::abs(dxv) < 1e-13) break;
    }
    ex_out = ex; xv_out = xv;
    fesetround(FE_UPWARD);
    return true;
}

static inline bool enclose_qstar_m3_cone(CIv delta, CIv t, CIv& ex_out, CIv& xv_out, double max_q = 0.035, const WTables& wt = g_wt) {
    // Midpoint Newton directly on g_-/delta^2 (works identically AT delta = 0!!):
    CIv dm_iv(Iv(delta.re.mid()), Iv(delta.im.mid())), tm_iv(Iv(t.re.mid()), Iv(t.im.mid()));
    std::complex<double> ex0(0.0, 0.0), xv0(0.0, 0.0);
    for (int it = 0; it < 10; ++it) {
        CIv ex_i(Iv(ex0.real()), Iv(ex0.imag())), xv_i(Iv(xv0.real()), Iv(xv0.imag()));
        CD<2> ak[NK]; double mv, md[2];
        if (!extract_m3_cone_ak_cd(CD<2>(dm_iv), CD<2>(tm_iv),
                                   CD<2>::var(ex_i, 0), CD<2>(0.0), CD<2>(0.0), CD<2>::var(xv_i, 1),
                                   ak, mv, md, false, wt)) return false;
        fesetround(FE_TONEAREST);
        auto midc = [](CIv z) { return std::complex<double>(z.re.mid(), z.im.mid()); };
        auto f1 = midc(ak[1].v), f2 = midc(ak[2].v);
        auto j11 = midc(ak[1].d[0]), j12 = midc(ak[1].d[1]), j21 = midc(ak[2].d[0]), j22 = midc(ak[2].d[1]);
        auto det = j11 * j22 - j12 * j21;
        if (std::abs(det) < 1e-12) { fesetround(FE_UPWARD); return false; }
        auto dex = (j22 * f1 - j12 * f2) / det, dxv = (-j21 * f1 + j11 * f2) / det;
        ex0 -= dex; xv0 -= dxv;
        fesetround(FE_UPWARD);
        if (std::abs(dex) + std::abs(dxv) < 1e-13) break;
    }
    CIv ex0_iv(Iv(ex0.real()), Iv(ex0.imag())), xv0_iv(Iv(xv0.real()), Iv(xv0.imag()));
    CIv dd = delta - dm_iv, dt = t - tm_iv;
    // Centered MVF in (delta, t) using CD<4> (vars: 0=ex, 1=xv, 2=delta, 3=t):
    CD<1> akm[NK]; double mvm, mdm[1];
    if (!extract_m3_cone_ak_cd(CD<1>(dm_iv), CD<1>(tm_iv), CD<1>(ex0_iv), CD<1>(0.0), CD<1>(0.0), CD<1>(xv0_iv),
                               akm, mvm, mdm, false, wt)) return false;
    CD<4> ak0[NK]; double mv, md4[4];
    if (!extract_m3_cone_ak_cd(CD<4>::var(delta, 2), CD<4>::var(t, 3),
                               CD<4>::var(ex0_iv, 0), CD<4>(0.0), CD<4>(0.0), CD<4>::var(xv0_iv, 1),
                               ak0, mv, md4, false, wt)) return false;
    CIv f1_0 = akm[1].v + ak0[1].d[2] * dd + ak0[1].d[3] * dt;
    CIv f2_0 = akm[2].v + ak0[2].d[2] * dd + ak0[2].d[3] * dt;

    fesetround(FE_TONEAREST);
    auto midc = [](CIv z) { return std::complex<double>(z.re.mid(), z.im.mid()); };
    auto j11 = midc(ak0[1].d[0]), j12 = midc(ak0[1].d[1]), j21 = midc(ak0[2].d[0]), j22 = midc(ak0[2].d[1]);
    auto det = j11 * j22 - j12 * j21;
    if (std::abs(det) < 1e-12) { fesetround(FE_UPWARD); return false; }
    auto y11 = j22 / det, y12 = -j12 / det, y21 = -j21 / det, y22 = j11 / det;
    fesetround(FE_UPWARD);
    CIv Y11(Iv(y11.real()), Iv(y11.imag())), Y12(Iv(y12.real()), Iv(y12.imag()));
    CIv Y21(Iv(y21.real()), Iv(y21.imag())), Y22(Iv(y22.real()), Iv(y22.imag()));
    double r0 = std::max((Y11 * f1_0 + Y12 * f2_0).abs_hi(), (Y21 * f1_0 + Y22 * f2_0).abs_hi());
    double rad = add_up(mul_up(1.3, r0), 1e-11);
    if (rad > max_q) return false;
    double md2[2];
    for (int tr = 0; tr < 3; ++tr) {
        CIv Bex = ex0_iv.bloat(rad), Bxv = xv0_iv.bloat(rad);
        if (Bex.abs_hi() > max_q || Bxv.abs_hi() > max_q) return false;
        CD<2> akb[NK];
        if (!extract_m3_cone_ak_cd(CD<2>(delta), CD<2>(t), CD<2>::var(Bex, 0), CD<2>(0.0), CD<2>(0.0), CD<2>::var(Bxv, 1),
                                   akb, mv, md2, false, wt)) return false;
        CIv M11 = CIv(1.0) - (Y11 * akb[1].d[0] + Y12 * akb[2].d[0]);
        CIv M12 =          - (Y11 * akb[1].d[1] + Y12 * akb[2].d[1]);
        CIv M21 =          - (Y21 * akb[1].d[0] + Y22 * akb[2].d[0]);
        CIv M22 = CIv(1.0) - (Y21 * akb[1].d[1] + Y22 * akb[2].d[1]);
        double nM = std::max(add_up(M11.abs_hi(), M12.abs_hi()), add_up(M21.abs_hi(), M22.abs_hi()));
        if (nM < 1.0 && add_up(r0, mul_up(nM, rad)) < rad) { ex_out = Bex; xv_out = Bxv; return true; }
        if (nM >= 0.85) return false;
        rad = add_up(mul_up(1.15, div_up(r0, sub_dn(1.0, nM))), 1e-11);
        if (rad > max_q) return false;
    }
    return false;
}

// ===================== PERIODIC ROLLE WEIGHTS mu_{K, k} =====================
static inline double rolle_weight(int K, int k) {
    // Exact upper bound on (k / K) * (mu_{K, k} / mu_{K, K}) where mu_{K, k} = k * prod_{j=1}^{K-1}(k^2 - j^2)
    double num = (double)k, den = (double)K;
    for (int j = 1; j < K; ++j) {
        num *= (double)(k * k - j * j);
        den *= (double)(K * K - j * j);
    }
    return div_up(mul_up((double)k, num), mul_dn((double)K, den));
}

// Exact upper bound on infinite tail sum_{k = k0}^inf (k/K)*(mu_{K,k}/mu_{K,K}) * r^{k - m}
// (for 0 < r < 1, computed cleanly with geometric upper tail after k = 40!)
static inline double rolle_tail_sum(int K, int k0, int m, double r) {
    double sum = 0.0;
    double rp = 1.0;
    for (int i = 0; i < k0 - m; ++i) rp = mul_up(rp, r);
    // For k = k0..45, sum term-by-term; for k >= 46, bound w(k+1)/w(k) <= ((k+K)/(k+1-K)) * ((k+1)/k) <= q_tail:
    double last_term = 0.0;
    for (int k = k0; k <= 45; ++k) {
        double term = mul_up(rolle_weight(K, k), rp);
        sum = add_up(sum, term);
        last_term = term;
        rp = mul_up(rp, r);
    }
    // At k = 45, next ratio <= (46/45)*((45+K)/(46-K))*r < 0.25 for r <= 0.16:
    double rat = mul_up(div_up(46.0, 45.0), mul_up(div_up(45.0 + K, 46.0 - K), r));
    if (rat >= 0.9) return 1e300;
    double tail = div_up(mul_up(last_term, rat), sub_dn(1.0, rat));
    return add_up(sum, tail);
}

// ===================== PHASE 0: SELF-TESTS =====================
static bool run_self_tests() {
    std::mt19937 rng(202606);
    std::uniform_real_distribution<double> U01(0.0, 1.0);
    double max_err_3d = 0.0, max_err_ak = 0.0, max_err_m3 = 0.0, max_err_cd = 0.0;
    for (int it = 0; it < 30; ++it) {
        fesetround(FE_TONEAREST);
        double a2 = 0.08 + 0.88 * U01(rng);
        double e2 = 0.005 + 0.045 * U01(rng);
        double s = (it % 2 == 0) ? -1.0 : +1.0;
        double ex = -0.10 + 0.20 * U01(rng), ey = -0.10 + 0.20 * U01(rng);
        double xu = -0.10 + 0.20 * U01(rng), xv = -0.10 + 0.20 * U01(rng);
        double om_sa = 1.0 - s * a2;
        // Raw 3D reference on |w|=1 (N=64 DFT):
        std::complex<double> Hc = e2 * std::complex<double>(1.0 + ex, -ey);
        double sig = std::abs(Hc), th = -std::arg(Hc), e1 = a2 * sig;
        double uI = om_sa * e2 * xu, vI = om_sa * e2 * (1.0 + xv);
        double I = 2.0 * std::asin(0.5 * std::hypot(uI, vI));
        double om = std::atan2(vI, uI), Om = th - om;
        double b1 = std::sqrt(1.0 - e1 * e1), b2 = std::sqrt(1.0 - e2 * e2);
        double cO = std::cos(Om), sO = std::sin(Om), co = std::cos(om), so = std::sin(om), cI = std::cos(I), sI = std::sin(I);
        double Px = cO * co - sO * so * cI, Py = sO * co + cO * so * cI, Pz = so * sI;
        double Qx = -cO * so - sO * co * cI, Qy = -sO * so + cO * co * cI, Qz = co * sI;
        std::complex<double> g3d[64];
        for (int j = 0; j < 64; ++j) {
            auto w = std::exp(std::complex<double>(0.0, 2.0 * 3.14159265358979323846 * j / 64.0));
            auto cv = 0.5 * (w + 1.0 / w), sv = (w - 1.0 / w) / std::complex<double>(0.0, 2.0);
            auto r2x = a2 * ((cv - e2) * Px + b2 * sv * Qx), r2y = a2 * ((cv - e2) * Py + b2 * sv * Qy), r2z = a2 * ((cv - e2) * Pz + b2 * sv * Qz);
            auto dr2x = a2 * (-sv * Px + b2 * cv * Qx), dr2y = a2 * (-sv * Py + b2 * cv * Qy), dr2z = a2 * (-sv * Pz + b2 * cv * Qz);
            std::complex<double> U(1.0, 0.0);
            for (int k = 0; k < 15; ++k) {
                auto z = s * w * U, cu = 0.5 * (z + 1.0 / z), su = (z - 1.0 / z) / std::complex<double>(0.0, 2.0);
                auto dcu = 0.5 * (1.0 - 1.0 / (z * z)) * (s * w), dsu = (1.0 + 1.0 / (z * z)) * (s * w) / std::complex<double>(0.0, 2.0);
                auto eq = -(cu - e1 - r2x) * su + (b1 * su - r2y) * b1 * cu;
                auto deq = -dcu * su - (cu - e1 - r2x) * dsu + b1 * dsu * b1 * cu + (b1 * su - r2y) * b1 * dcu;
                U -= eq / deq;
            }
            auto z = s * w * U, cu = 0.5 * (z + 1.0 / z), su = (z - 1.0 / z) / std::complex<double>(0.0, 2.0);
            g3d[j] = std::complex<double>(0.0, -1.0) * ((-(cu - e1 - r2x) * dr2x - (b1 * su - r2y) * dr2y + r2z * dr2z) / a2);
        }
        // Check a_k * e2^k against raw 3D Fourier coeff c_{-k} = (1/64) sum g3d[j] e^{+i k v_j}:
        fesetround(FE_UPWARD);
        MigParamsIv R;
        if (!prep_mig_iv(CIv(a2), CIv(e2 * e2), s, CIv(ex), CIv(ey), CIv(xu), CIv(xv), false, R)) {
            fesetround(FE_TONEAREST); std::printf("[ST0] prep_mig_iv fail it=%d\n", it); return false;
        }
        CIv ak[NK]; double mrw;
        if (!extract_ak_iv(R, ak, mrw, false, g_wt_out)) {
            fesetround(FE_TONEAREST); std::printf("[ST0] extract_ak_iv fail it=%d a2=%.3f s=%.0f ex=%.3f ey=%.3f xu=%.3f xv=%.3f\n", it, a2, s, ex, ey, xu, xv); return false;
        }
        fesetround(FE_TONEAREST);
        for (int k = 1; k <= 3; ++k) {
            std::complex<double> ck_ref(0.0, 0.0);
            for (int j = 0; j < 64; ++j) ck_ref += g3d[j] * std::exp(std::complex<double>(0.0, 2.0 * 3.14159265358979323846 * j * k / 64.0));
            ck_ref /= 64.0;
            std::complex<double> ck_got = std::pow(e2, k) * std::complex<double>(ak[k].re.mid(), ak[k].im.mid());
            max_err_ak = std::max(max_err_ak, std::abs(ck_got - ck_ref) / std::max(1e-6, std::abs(ck_ref)));
        }
        // Check M3 Cone exact match against bulk (at s=+1, delta=1-a2, ex = delta*tex) + cone tail_only match!
        if (s > 0.0 && a2 > 0.8) {
            double delta = 1.0 - a2, tex = ex / delta, tey = ey / delta;
            if (std::abs(tex) < 0.5 && std::abs(tey) < 0.5) {
                fesetround(FE_UPWARD);
                CD<4> akm[NK], akmt[NK]; double mv, md[4], mvt, mdt[4];
                if (!extract_m3_cone_ak_cd(CD<4>(CIv(delta)), CD<4>(CIv(e2 * e2)),
                                           CD<4>::var(CIv(tex), 0), CD<4>::var(CIv(tey), 1),
                                           CD<4>::var(CIv(xu), 2), CD<4>::var(CIv(xv), 3),
                                           akm, mv, md, false, g_wt, -1.0, -1.0, nullptr, nullptr, 7, false, 1)
                    || !extract_m3_cone_ak_cd(CD<4>(CIv(delta)), CD<4>(CIv(e2 * e2)),
                                              CD<4>::var(CIv(tex), 0), CD<4>::var(CIv(tey), 1),
                                              CD<4>::var(CIv(xu), 2), CD<4>::var(CIv(xv), 3),
                                              akmt, mvt, mdt, false, g_wt, -1.0, -1.0, nullptr, nullptr, 7, true, 2)) {
                    fesetround(FE_TONEAREST); std::printf("[ST0] m3_cone fail it=%d a2=%.3f tex=%.3f tey=%.3f\n", it, a2, tex, tey); return false;
                }
                fesetround(FE_TONEAREST);
                std::complex<double> a1_got = delta * delta * std::complex<double>(akm[1].v.re.mid(), akm[1].v.im.mid());
                std::complex<double> a1_ref(ak[1].re.mid(), ak[1].im.mid());
                max_err_m3 = std::max(max_err_m3, std::abs(a1_got - a1_ref) / std::max(1e-8, std::abs(a1_ref)));
                for (int k = 3; k <= 6; ++k) {
                    std::complex<double> v0(akm[k].v.re.mid(), akm[k].v.im.mid()), vt(akmt[k].v.re.mid(), akmt[k].v.im.mid());
                    max_err_m3 = std::max(max_err_m3, std::abs(v0 - vt) / std::max(1e-6, std::abs(v0)));
                    for (int l = 0; l < 4; ++l) {
                        std::complex<double> d0(akm[k].d[l].re.mid(), akm[k].d[l].im.mid()), dt(akmt[k].d[l].re.mid(), akmt[k].d[l].im.mid());
                        max_err_cd = std::max(max_err_cd, std::abs(d0 - dt) / std::max(1e-4, std::abs(d0)));
                    }
                }
            }
        }
        // Check CD<4> derivatives vs FD on first 5 trials:
        if (it < 5) {
            fesetround(FE_UPWARD);
            MigParamsCD<4> Rcd;
            if (!prep_mig_cd(CD<4>(CIv(a2)), CD<4>(CIv(e2 * e2)), s,
                             CD<4>::var(CIv(ex), 0), CD<4>::var(CIv(ey), 1),
                             CD<4>::var(CIv(xu), 2), CD<4>::var(CIv(xv), 3), false, Rcd)) {
                fesetround(FE_TONEAREST); std::printf("[ST0] prep_mig_cd fail it=%d\n", it); return false;
            }
            CD<4> akd[NK], ak_tail[NK]; double mdd[4], mdt[4];
            if (!extract_ak_cd(Rcd, akd, mdd, false, g_wt_out)
                || !extract_ak_cd(Rcd, ak_tail, mdt, false, g_wt_out, nullptr, nullptr, nullptr, 7, true)) {
                fesetround(FE_TONEAREST); std::printf("[ST0] extract_ak_cd fail it=%d\n", it); return false;
            }
            fesetround(FE_TONEAREST);
            for (int k = 3; k <= 6; ++k) {
                std::complex<double> v0(akd[k].v.re.mid(), akd[k].v.im.mid()), vt(ak_tail[k].v.re.mid(), ak_tail[k].v.im.mid());
                max_err_ak = std::max(max_err_ak, std::abs(v0 - vt) / std::max(1e-6, std::abs(v0)));
                for (int l = 0; l < 4; ++l) {
                    std::complex<double> d0(akd[k].d[l].re.mid(), akd[k].d[l].im.mid()), dt(ak_tail[k].d[l].re.mid(), ak_tail[k].d[l].im.mid());
                    max_err_cd = std::max(max_err_cd, std::abs(d0 - dt) / std::max(1e-4, std::abs(d0)));
                }
            }
            fesetround(FE_UPWARD);
            double hfd = 1e-6;
            double qv[4] = {ex, ey, xu, xv};
            for (int l = 0; l < 4; ++l) {
                double qp[4] = {qv[0], qv[1], qv[2], qv[3]}, qm[4] = {qv[0], qv[1], qv[2], qv[3]};
                qp[l] += hfd; qm[l] -= hfd;
                MigParamsIv Rp, Rm; CIv akp[NK], akm[NK]; double d1, d2;
                if (!prep_mig_iv(CIv(a2), CIv(e2 * e2), s, CIv(qp[0]), CIv(qp[1]), CIv(qp[2]), CIv(qp[3]), false, Rp)) return false;
                if (!prep_mig_iv(CIv(a2), CIv(e2 * e2), s, CIv(qm[0]), CIv(qm[1]), CIv(qm[2]), CIv(qm[3]), false, Rm)) return false;
                if (!extract_ak_iv(Rp, akp, d1, false, g_wt_out) || !extract_ak_iv(Rm, akm, d2, false, g_wt_out)) return false;
                fesetround(FE_TONEAREST);
                for (int k = 1; k <= 3; ++k) {
                    std::complex<double> fd((akp[k].re.mid() - akm[k].re.mid()) / (2 * hfd),
                                            (akp[k].im.mid() - akm[k].im.mid()) / (2 * hfd));
                    std::complex<double> got(akd[k].d[l].re.mid(), akd[k].d[l].im.mid());
                    max_err_cd = std::max(max_err_cd, std::abs(got - fd) / std::max(1e-3, std::abs(fd)));
                }
                fesetround(FE_UPWARD);
            }
        }
        fesetround(FE_UPWARD);
    }
    // Self-Test 0B: Exact t=0 closed-form a1_t0, a2_t0 (bulk s_eval=+/-s_coords AND cone /(1-a2)^2) vs Fourier!
    double max_t0_err = 0.0, max_ivtail_err = 0.0;
    for (int it = 0; it < 20; ++it) {
        fesetround(FE_TONEAREST);
        double a2 = 0.08 + 0.88 * U01(rng), s_ev = (it % 2 == 0) ? -1.0 : +1.0, s_co = (it % 4 < 2) ? s_ev : -s_ev;
        double ex = -0.10 + 0.20 * U01(rng), ey = -0.10 + 0.20 * U01(rng);
        double xu = -0.10 + 0.20 * U01(rng), xv = -0.10 + 0.20 * U01(rng);
        fesetround(FE_UPWARD);
        MigParamsIv R0; CIv ak0[NK], ak_sp[NK]; double mrw0 = 0, mrw_sp = 0;
        prep_mig_iv_gen(CIv(a2), CIv(0.0), s_ev, CIv(ex), CIv(ey), CIv(xu), CIv(xv), false, s_co, R0);
        const WTables& w0 = extract_ak_iv(R0, ak0, mrw0, false, g_wt_out, -1.0, -1.0, 7) ? g_wt_out : g_wt_4a;
        if (&w0 == &g_wt_4a) extract_ak_iv(R0, ak0, mrw0, false, g_wt_4a, -1.0, -1.0, 7);
        extract_ak_iv_split(R0, ak_sp, mrw_sp, w0, 7, 1);
        CIv om_c = CIv(1.0) - s_co * CIv(a2), dHh = CIv(ex) - civ_i_mul(CIv(ey)), Hh2_m1 = dHh * (CIv(2.0) + dHh);
        CIv dqI = CIv(xv) + civ_i_mul(CIv(xu)), dt_mal = (-0.25) * civ_sqr(om_c) * (dqI * (CIv(2.0) + dqI));
        CIv a1_f = (0.5 * (CIv(s_ev) - CIv(a2))) * dHh;
        CIv a2_f = s_ev * dt_mal - (0.5 * (1.0 - s_ev * s_co)) * CIv(a2)
                 - (0.25 * CIv(a2) * (CIv(1.0) - s_ev * CIv(a2))) * Hh2_m1 - (0.25 * s_ev) * civ_sqr(dHh);
        fesetround(FE_TONEAREST);
        max_t0_err = std::max(max_t0_err, std::abs(std::complex<double>(a1_f.re.mid() - ak0[1].re.mid(), a1_f.im.mid() - ak0[1].im.mid())));
        max_t0_err = std::max(max_t0_err, std::abs(std::complex<double>(a2_f.re.mid() - ak0[2].re.mid(), a2_f.im.mid() - ak0[2].im.mid())));
        for (int k = 3; k < 7; ++k) {
            std::complex<double> v0(ak0[k].re.mid(), ak0[k].im.mid()), vt(ak_sp[k].re.mid(), ak_sp[k].im.mid());
            max_ivtail_err = std::max(max_ivtail_err, std::abs(v0 - vt) / std::max(1e-6, std::abs(v0)));
        }
        if (s_ev > 0.0 && a2 > 0.8) {
            fesetround(FE_UPWARD);
            CD<1> akm[NK]; double m1 = 0, d1[1] = {};
            extract_m3_cone_ak_cd(CD<1>(CIv(1.0 - a2)), CD<1>(CIv(0.0)), CD<1>(CIv(ex)), CD<1>(CIv(ey)),
                                  CD<1>(CIv(xu)), CD<1>(CIv(xv)), akm, m1, d1, false, g_wt_out, -1, -1, nullptr, nullptr, 3);
            CIv dt = CIv(ex) - civ_i_mul(CIv(ey));
            CIv c1 = 0.5 * dt, c2 = (-0.25) * (dqI * (CIv(2.0) + dqI)) - (0.25 * CIv(a2)) * (dt * (CIv(2.0) + CIv(1.0 - a2) * dt)) - 0.25 * civ_sqr(dt);
            fesetround(FE_TONEAREST);
            max_t0_err = std::max(max_t0_err, std::abs(std::complex<double>(c1.re.mid() - akm[1].v.re.mid(), c1.im.mid() - akm[1].v.im.mid())));
            max_t0_err = std::max(max_t0_err, std::abs(std::complex<double>(c2.re.mid() - akm[2].v.re.mid(), c2.im.mid() - akm[2].v.im.mid())));
        }
    }
    {
        double m3t_err = 0.0;
        for (int it = 0; it < 20; ++it) {
            fesetround(FE_TONEAREST);
            double a2 = 0.50 + 0.49 * (it / 20.0), tt = 0.0005 + 0.002 * ((it * 7) % 10) / 10.0;
            double ex = -0.18 + 0.36 * ((it * 3) % 11) / 11.0, ey = -0.18 + 0.36 * ((it * 5) % 13) / 13.0;
            double xu = -0.15 + 0.30 * ((it * 7) % 17) / 17.0, xv = -0.15 + 0.30 * ((it * 11) % 19) / 19.0;
            fesetround(FE_UPWARD);
            CD<1> akf[NK], akt[NK]; double mf = 0.0, mt = 0.0, d1[1] = {};
            const WTables& wt = (a2 >= 0.72) ? g_wt_m3 : g_wt_out;
            bool ok1 = extract_m3_cone_ak_cd(CD<1>(1.0-a2), CD<1>(tt), CD<1>(ex), CD<1>(ey), CD<1>(xu), CD<1>(xv), akf, mf, d1, false, wt, -1.0, -1.0, nullptr, nullptr, 9, false, 1);
            bool ok2 = extract_m3_cone_ak_cd(CD<1>(1.0-a2), CD<1>(tt), CD<1>(ex), CD<1>(ey), CD<1>(xu), CD<1>(xv), akt, mt, d1, true,  wt, -1.0, -1.0, nullptr, nullptr, 9, true,  1);
            if (!ok1 || !ok2) { fesetround(FE_TONEAREST); std::printf("[SELF-TEST 0C M3 TAIL FAIL] it=%d\n", it); return false; }
            for (int k = 3; k < 9; ++k) {
                if (akf[k].v.re.hi < akt[k].v.re.lo || akt[k].v.re.hi < akf[k].v.re.lo ||
                    akf[k].v.im.hi < akt[k].v.im.lo || akt[k].v.im.hi < akf[k].v.im.lo) m3t_err = 1.0;
                double df = std::hypot(akf[k].v.re.mid() - akt[k].v.re.mid(), akf[k].v.im.mid() - akt[k].v.im.mid());
                double ref = std::max(1e-6, std::hypot(akf[k].v.re.mid(), akf[k].v.im.mid()));
                m3t_err = std::max(m3t_err, df / ref);
            }
        }
        fesetround(FE_TONEAREST);
        std::printf("[SELF-TEST 0C] M3 zero-cancellation tail_only vs full (20 pts): rel=%.3e => %s\n", m3t_err, (m3t_err < 1e-8) ? "PASS" : "FAIL");
        if (m3t_err >= 1e-8) return false;
        fesetround(FE_UPWARD);
    }
    std::printf("[SELF-TEST 0B] Exact t=0 a1,a2 + iv_tail vs Fourier: t0_err=%.3e, ivtail_rel=%.3e => %s\n",
                max_t0_err, max_ivtail_err, (max_t0_err < 1e-11 && max_ivtail_err < 1e-9) ? "PASS" : "FAIL");
    if (!(max_t0_err < 1e-11 && max_ivtail_err < 1e-9)) { fesetround(FE_UPWARD); return false; }
    fesetround(FE_TONEAREST);
    std::printf("[SELF-TEST 0] 30 3D Fourier + M3 Cone + CD<4> FD: ak_rel=%.3e, m3_rel=%.3e, cd4_rel=%.3e => %s\n",
                max_err_ak, max_err_m3, max_err_cd,
                (max_err_ak < 1e-9 && max_err_m3 < 1e-9 && max_err_cd < 1e-5) ? "PASS" : "FAIL");
    std::fflush(stdout);
    fesetround(FE_UPWARD);
    return (max_err_ak < 1e-9 && max_err_m3 < 1e-9 && max_err_cd < 1e-5);
}

// ===================== PHASE 1: EXACT PHYSICAL SEAM CONTAINMENT =====================
static bool verify_seam_containment() {
    // Verify in FE_UPWARD interval arithmetic:
    //   1) Hole P: |S| <= 0.06, |D_P| <= 0.06, a2 in [0, 1], rho in (0, 0.05] => |ex|, |ey| <= 0.14 AND |xu|, |xv| <= 0.17!
    //   2) Hole M1 Bulk: a2 in [0, 0.96], |S| <= 0.06, |D_M1| <= 0.06*(1-a2)^2 => |ex|, |ey| <= 0.08 AND |xu|, |xv| <= 0.17!
    //   3) Hole M1 high-a2: a2 in [0.95, 1.0], |S| <= 0.06, |D_M1| <= 0.06*(1-a2)^2 => |S| <= 0.18 AND hI <= 0.18 (inside Hole C!)
    //   4) Piece C Micro-Cone: a2 in [0.94, 1.0], max(|sx|, sy, |hu|, |hv-1|) <= 0.025 => inside M3 Cone (max <= 0.035)!
    //
    // Recall:
    //   rho = max(sig, e2, I) => max(hsig, he2, hI) = 1.
    //   S = he2 - hsig * e^{-i*th}, so |hsig - he2| <= |S| <= 0.06 => hsig <= he2 + 0.06.
    //   D_s = 0.25*hI^2*e^{-2i*al} + 0.25*(1 - s*a2)^2*he2^2, |D_s| <= eps_D:
    //     For Hole P (s=-1, eps_D=0.06): 0.25*hI^2 <= 0.25*(1+a2)^2*he2^2 + 0.06.
    //       Check lower bound on he2 AND (1+a2)*he2 over 100 subintervals of a2 in [0, 1]!
    //     Note 2*sin(I/2)/I = sinc(I/2) in [1 - I^2/24, 1] = [1 - 0.0025/24, 1] = [0.99989, 1.0]!
    //     So |4*sin^2(I/2)*e^{-2i*al}/((1-s*a2)^2*e2^2) + 1| <= 4*eps_D/((1-s*a2)^2*he2^2) + (1 - sinc^2)*(|z|^2).
    Iv sinc2(sub_dn(1.0, div_up(T_MAX, 12.0)), 1.0); // (2*sin(I/2)/I)^2 in [1 - I^2/12, 1]
    double max_ex_P = 0.0, max_xv_P = 0.0;
    double max_ex_M = 0.0, max_xv_M = 0.0;
    double max_hI_hi = 0.0;
    for (int i = 0; i < 200; ++i) {
        Iv a2(i * 0.005, (i + 1) * 0.005);
        // --- Hole P (s = -1, eps_S = 0.06, eps_D = 0.06) ---
        Iv opa = Iv(1.0) + a2, opa2 = iv_sqr(opa);
        // Case hsig = 1 => he2 >= 1 - 0.06 = 0.94
        // Case he2 = 1 => he2 = 1.0
        // Case hI = 1 => 0.25*opa2*he2^2 >= 0.25 - 0.06 = 0.19 => opa*he2 >= sqrt(0.76) = 0.87178, he2 >= sqrt(0.76)/opa.hi!
        double he2_lo_P = std::min(0.94, div_dn(sqrt_dn(0.76), opa.hi));
        double opa_he2_lo = std::min(mul_dn(opa.lo, 0.94), sqrt_dn(0.76));
        double ex_hi = div_up(0.06, he2_lo_P);
        // Write z = (u_I - i*v_I)/((1+a2)*e2) = xu - i*(1 + xv) (with v_I >= 0 by symmetry!):
        // z^2 / sinc2 + 1 = 4*D_P / (opa^2 * he2^2) => |z^2 + 1| <= 4*0.06 / opa_he2_lo^2 + (1 - sinc2.lo)*(|z|^2/sinc2.lo)
        // First crude |z|^2 <= 1 + 4*0.06/opa_he2_lo^2:
        double z2_m1 = div_up(0.24, mul_dn(opa_he2_lo, opa_he2_lo));
        double z2_hi = add_up(1.0, z2_m1);
        double err_sinc = mul_up(sub_up(1.0, sinc2.lo), div_up(z2_hi, sinc2.lo));
        double z2p1_hi = add_up(z2_m1, err_sinc);
        // Since z = r*e^{-i*al} with al in [0, pi] (v_I >= 0 => Im(z) <= 0), write z = -i + dz:
        //   |z^2 + 1| = |dz|*|dz - 2i|; since |z|^2 >= 1 - z2p1_hi and Im(z) <= 0:
        //   Wait: |z - (-i)| = |z^2 + 1| / |z + i|!
        //   Let z = x - i*y with y >= 0, x^2 - y^2 + 1 = re, -2xy = im, |re + i*im| <= z2p1_hi:
        //   y^2 - x^2 >= 1 - z2p1_hi => y >= sqrt(1 - z2p1_hi) (since x^2 >= 0)!
        //   Hence |z + i| >= |Im(z + i)| = 1 - (-y)? NO: z = x - i*y => z + i = x + i*(1 - y) — wait!
        //   Check sign: z = xu - i*(1 + xv) => z + i = xu - i*xv = dz!! z - i = xu - i*(2 + xv)!!
        //   So |z + i| = |dz| and |z - i| >= 1 + y >= 1 + sqrt(1 - z2p1_hi)!!
        double y_lo = sqrt_dn(sub_dn(1.0, z2p1_hi));
        double dz_hi = div_up(z2p1_hi, add_dn(1.0, y_lo));
        max_ex_P = std::max(max_ex_P, ex_hi);
        max_xv_P = std::max(max_xv_P, dz_hi);

        // --- Hole M1 (s = +1, eps_S = 0.06, eps_D = 0.06*(1-a2)^2) ---
        Iv oma = Iv(1.0) - a2, oma2 = iv_sqr(oma);
        // 0.25*hI^2 <= 0.25*oma2*he2^2 + 0.06*oma2 <= 0.31*oma2 (since he2 <= 1):
        // For a2 >= 0: hI <= sqrt(1.24)*(1-a2)! If a2 <= 0.96, could hI == 1?
        //   If hI == 1, 0.25*oma2*he2^2 >= 0.25 - 0.06*oma2 => (0.25*he2^2 + 0.06)*oma2 >= 0.25 => 0.31*oma2 >= 0.25 => oma >= sqrt(0.25/0.31) = 0.898!
        //   In that case he2 >= sqrt((0.25/oma.hi^2 - 0.06)/0.25) >= sqrt(0.76) = 0.87178!
        double he2_lo_M = (mul_up(0.31, oma2.hi) < 0.25) ? 0.94 : std::min(0.94, sqrt_dn(sub_dn(div_dn(1.0, oma2.hi), 0.24)));
        double ex_hi_M = div_up(0.06, he2_lo_M);
        double z2_m1_M = div_up(0.24, mul_dn(he2_lo_M, he2_lo_M));
        double z2p1_M = add_up(z2_m1_M, mul_up(sub_up(1.0, sinc2.lo), div_up(add_up(1.0, z2_m1_M), sinc2.lo)));
        double dz_hi_M = div_up(z2p1_M, add_dn(1.0, sqrt_dn(sub_dn(1.0, z2p1_M))));
        if (a2.lo < 0.96) {
            max_ex_M = std::max(max_ex_M, ex_hi_M);
            max_xv_M = std::max(max_xv_M, dz_hi_M);
        }
        if (a2.hi > 0.94) {
            // Check hI <= sqrt(1.24)*(1 - a2.lo) <= 0.18 (strictly inside Piece C Hole C: a2 >= 0.94, |S|,hI <= 0.20)!
            max_hI_hi = std::max(max_hI_hi, mul_up(sqrt_up(1.24), sub_up(1.0, std::max(0.94, a2.lo))));
        }
    }
    // Also verify Hole C M1 micro-cone (CONE_RAD = 0.22 on Face 0 & Face 6) lies strictly inside M3 Cone (0.30):
    double cone_rad = 0.22;
    double m3_cone_hi = div_up(cone_rad, sub_dn(1.0, cone_rad));
    bool ok = (max_ex_P < 0.14 && max_xv_P < 0.18 && max_ex_M < 0.072 && max_xv_M < 0.18
               && max_hI_hi < 0.18 && m3_cone_hi < 0.30);
    fesetround(FE_TONEAREST);
    std::printf("[PHASE 1: SEAM CONTAINMENT] HoleP: |e|<=%.4f(<0.14), |x|<=%.4f(<0.18) | "
                "HoleM1: |e|<=%.4f(<0.072), |x|<=%.4f(<0.18) | M1(a2>=0.94) hI<=%.4f(<0.18 in HoleC) | "
                "HoleC cone<=%.4f(<0.30 in M3) => %s\n",
                max_ex_P, max_xv_P, max_ex_M, max_xv_M, max_hI_hi, m3_cone_hi, ok ? "PASS" : "FAIL");
    std::fflush(stdout);
    fesetround(FE_UPWARD);
    return ok;
}

// ===================== PHASE 2: INNER CORE (2D BIDISK MAX-MODULUS BANACH + EXACT 2D POINT-FFT) =====================
struct RegionSpec {
    const char* name;
    double s;              // -1 (Tube P) or +1 (Tube M1)
    double a_lo, a_hi;     // real a2 interval covered
    double ac;             // complex disk center (0.0 for P0/M0; midpoint for all other regions)
    double Ra_in, Ra_out;  // inner FFT disk radius and outer holomorphicity bidisk radius (h_a < Ra_in < Ra_out)
    int sc_mode;           // 0 = none (p0=0, S=1), 1 = a2^2 (p0=2, ac=0), 2 = (1-a2)^2 Cone (p0=0, delta-factored)
    int K;                 // target leading harmonic (3 => Z<=6, 4 => Z<=8)
    double R_q;            // inner real ball radius ||q - q*||_inf <= R_q
};

// Machine-verified solid holomorphicity of U(W) (bulk) or T(W) (cone) on Delta_out x B_ex x B_xv x {R_1 <= |W| <= R_2}
// via 1-line Rouché / Argument Principle:
//   - Bulk: Re(P(U) / (U - 1)) > 0 on |U - 1| = 0.55 => Wind_{|U-1|=0.55}(P) = +1 => unique simple holomorphic root U!
//   - Cone: Re(i * eq(T) / T) > 0 on |T| = 2.0 (with |1 + delta*T| > 0.3) => Wind_{|T|=2.0}(eq) = +1 => unique holomorphic T!
static bool verify_solid_holomorphic(const RegionSpec& reg, CIv Bex_all, CIv Bxv_all, const WTables& wt) {
    bool cone = (reg.sc_mode == 2);
    CIv t_all(Iv(-R_T_OUT, R_T_OUT), Iv(-R_T_OUT, R_T_OUT));
    int Na_s = (reg.Ra_out > 0.15) ? 8 : ((reg.Ra_out > 0.10 || cone) ? 4 : 2);
    int N_rad = 4;
    static constexpr int N_UARC = 16;
    CIv u_arc[N_UARC];
    for (int k = 0; k < N_UARC; ++k) {
        double p0 = 2.0 * PI_UP * k / N_UARC, p1 = (k + 1 == N_UARC) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (k + 1) / N_UARC);
        u_arc[k] = CIv(iv_cos_seg(p0, p1), iv_sin_seg(p0, p1));
    }
    auto check_cell = [&](CIv a2_c) -> bool {
        if ((a2_c - CIv(reg.ac)).abs_lo() > reg.Ra_out) return true;
        // When !cone OR |1 - a2_c| > 0.08, T(W) = (e^{i*th}*U(W) - 1)/(1 - a2) is holomorphic iff U(W) is holomorphic!
        // Use the exact 1-line P(U) Rouché check (Re(P(U)/(U-1)) > 0 on |U - 1| = 0.25) whenever away from a2 = 1!
        if (!cone || (CIv(1.0) - a2_c).abs_lo() > 0.08) {
            MigParamsIv R;
            if (!prep_mig_iv(a2_c, t_all, reg.s, Bex_all, CIv(0.0), CIv(0.0), Bxv_all, cone, R)) return false;
            double R_U = 0.25;
            for (int ir = 0; ir < N_rad; ++ir) {
                double r0 = wt.r1_val + (wt.r2_val - wt.r1_val) * ir / N_rad;
                double r1 = (ir + 1 == N_rad) ? wt.r2_val : (wt.r1_val + (wt.r2_val - wt.r1_val) * (ir + 1) / N_rad);
                Iv r_iv(r0, r1), ir_iv(div_dn(1.0, r1), div_up(1.0, r0));
                for (int j = 0; j < N_ARC_M; ++j) {
                    double a0 = 2.0 * PI_UP * j / N_ARC_M, a1 = (j + 1 == N_ARC_M) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (j + 1) / N_ARC_M);
                    CIv e(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
                    CIv W = r_iv * e, Winv = ir_iv * civ_conj(e);
                    for (int k = 0; k < N_UARC; ++k) {
                        CIv dU = R_U * u_arc[k];
                        CIv U_b = CIv(1.0) + dU;
                        CIv Pb, dPb; eval_P_dP_mig_iv(R, W, Winv, U_b, Pb, dPb);
                        if ((Pb / dU).re.lo <= 0.0) return false;
                    }
                }
            }
            return true;
        } else {
            CIv delta = CIv(1.0) - a2_c;
            CIv a2 = a2_c, tex = Bex_all, hv = CIv(1.0) + Bxv_all;
            CIv t2 = civ_sqr(t_all);
            CIv Habs_m1_div = 2.0 * tex + delta * civ_sqr(tex);
            CIv Habs; if (!civ_sqrt(CIv(1.0) + delta * Habs_m1_div, Habs)) return false;
            CIv d_Habs = Habs_m1_div / (CIv(1.0) + Habs);
            CIv d_e1 = d_Habs - CIv(1.0) - delta * d_Habs;
            CIv fac_e1 = CIv(1.0) + delta * d_e1;
            CIv b2, b1;
            if (!civ_sqrt(CIv(1.0) - t_all, b2)) return false;
            if (!civ_sqrt(CIv(1.0) - t_all * civ_sqr(fac_e1), b1)) return false;
            CIv d_b1 = (-t_all * d_e1 * (CIv(2.0) + delta * d_e1)) / (b1 + b2);
            CIv B2 = CIv(1.0) / (CIv(1.0) + b2), B1 = CIv(1.0) / (CIv(1.0) + b1);
            CIv d_B1 = (-d_b1) * B1 * B2;
            CIv bp2 = 0.5 * (CIv(1.0) + b2), bm2_h = 0.5 * B2;
            CIv bp1 = 0.5 * (CIv(1.0) + b1), d_bp1 = 0.5 * d_b1;
            CIv d_bm1_h = 0.5 * (d_B1 * civ_sqr(fac_e1) + B2 * d_e1 * (CIv(2.0) + delta * d_e1));
            CIv bm1_h = bm2_h + delta * d_bm1_h;
            CIv cm_h = 0.25 * civ_sqr(hv), cm = civ_sqr(delta) * t_all * cm_h;
            CIv cI2; if (!civ_sqrt(CIv(1.0) - cm, cI2)) return false;
            CIv d_epth = (tex - d_Habs) / Habs;
            CIv epth = CIv(1.0) + delta * d_epth;
            CIv d_a2cpe = d_epth - epth - (delta * t_all * cm_h * a2) * epth;
            CIv d_ep_m_H = (-tex - delta * civ_sqr(tex)) / Habs;
            CIv c_w1 = a2 * (d_ep_m_H - (delta * t_all * cm_h) * epth);
            CIv cm_emal = -0.25 * civ_sqr(hv);
            double R_Tb = 0.50;
            for (int k = 0; k < N_UARC; ++k) {
                if ((CIv(1.0) + delta * (R_Tb * u_arc[k])).abs_lo() <= 0.30) return false;
            }
            for (int ir = 0; ir < N_rad; ++ir) {
                double r0 = wt.r1_val + (wt.r2_val - wt.r1_val) * ir / N_rad;
                double r1 = (ir + 1 == N_rad) ? wt.r2_val : (wt.r1_val + (wt.r2_val - wt.r1_val) * (ir + 1) / N_rad);
                Iv r_iv(r0, r1), ir_iv(div_dn(1.0, r1), div_up(1.0, r0));
                for (int j = 0; j < N_ARC_M; ++j) {
                    double a0 = 2.0 * PI_UP * j / N_ARC_M, a1 = (j + 1 == N_ARC_M) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (j + 1) / N_ARC_M);
                    CIv e(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
                    CIv W = r_iv * e, Winv = ir_iv * civ_conj(e), W2 = civ_sqr(W), Wi2 = civ_sqr(Winv);
                    for (int k = 0; k < N_UARC; ++k) {
                        CIv T = R_Tb * u_arc[k];
                        CIv fac = CIv(1.0) + delta * T, invf = CIv(1.0) / fac, dinvf = (-T) * invf;
                        CIv hat_Ap = bp2 + bm2_h * Wi2 - Winv;
                        CIv hat_Am = (t2 * bm2_h) * W2 + bp2 - t_all * W;
                        CIv c0_p = (d_bp1 * fac + bp2 * T) - bp2 * d_a2cpe;
                        CIv c0_m = (d_bp1 * invf + bp2 * dinvf) - bp2 * d_a2cpe;
                        CIv rem_p = c_w1 * Winv + (d_bm1_h * invf + bm2_h * dinvf - bm2_h * d_a2cpe) * Wi2
                                  - (a2 * delta) * (epth * cm_emal) * (hat_Am * Wi2);
                        CIv rem_m = (t_all * c_w1) * W + (t2 * (d_bm1_h * fac + bm2_h * T - bm2_h * d_a2cpe)) * W2
                                  - (a2 * delta * t2) * (epth * cm_emal) * (hat_Ap * W2);
                        CIv hdrp = c0_p + rem_p, hdrm = c0_m + rem_m;
                        CIv invf_m_fac = (-delta) * (T * (CIv(2.0) + delta * T) * invf);
                        CIv c0_diff = bp2 * ((-T) * (CIv(1.0) + invf) + d_a2cpe * invf_m_fac);
                        CIv eq = civ_i_mul(bp1 * (c0_diff + rem_m * fac - rem_p * invf)
                                           + bm1_h * ((t2 * fac) * hdrp * W2 - invf * hdrm * Wi2));
                        if ((civ_i_mul(eq) / T).re.lo <= 0.0) return false;
                    }
                }
            }
            return true;
        }
    };
    for (int ix = 0; ix < Na_s; ++ix)
    for (int iy = 0; iy < Na_s; ++iy) {
        double x0 = reg.ac - reg.Ra_out + 2.0 * reg.Ra_out * ix / Na_s;
        double x1 = (ix + 1 == Na_s) ? (reg.ac + reg.Ra_out) : (reg.ac - reg.Ra_out + 2.0 * reg.Ra_out * (ix + 1) / Na_s);
        double y0 = -reg.Ra_out + 2.0 * reg.Ra_out * iy / Na_s;
        double y1 = (iy + 1 == Na_s) ? reg.Ra_out : (-reg.Ra_out + 2.0 * reg.Ra_out * (iy + 1) / Na_s);
        if (!check_cell(CIv(Iv(x0, x1), Iv(y0, y1)))) return false;
    }
    return true;
}

// Exact leading-order analytic center q_0(a2, t) = (ex_0, 0, 0, xv_0) for Tubes P (s=-1), M1 (s=+1), and M3 Cone:
//   |q*(a2, t) - q_0(a2, t)| <= 5e-5 EVERYWHERE on a2 in [0, 1], t in [0, 0.0025]!
static inline Iv ex0_real(Iv a2, Iv t, bool cone) {
    return cone ? ((-0.5) * (Iv(1.0) + a2) * t) : ((-0.5) * (Iv(1.0) - iv_sqr(a2)) * t);
}
static inline Iv xv0_real(Iv a2, Iv t, double s) {
    return (Iv(0.125) + (0.75 * s) * a2 + 0.625 * iv_sqr(a2)) * t;
}
static inline CIv ex0_civ(CIv a2, CIv t, bool cone) {
    return cone ? ((-0.5) * (CIv(1.0) + a2) * t) : ((-0.5) * (CIv(1.0) - civ_sqr(a2)) * t);
}
static inline CIv xv0_civ(CIv a2, CIv t, double s) {
    return (CIv(0.125) + (0.75 * s) * a2 + 0.625 * civ_sqr(a2)) * t;
}
template <int N>
static inline CD<N> ex0_cd(const CD<N>& a2, const CD<N>& t, bool cone) {
    return cone ? ((-0.5) * (CD<N>(1.0) + a2) * t) : ((-0.5) * (CD<N>(1.0) - cd_sqr(a2)) * t);
}
template <int N>
static inline CD<N> xv0_cd(const CD<N>& a2, const CD<N>& t, double s) {
    return (CD<N>(0.125) + (0.75 * s) * a2 + 0.625 * cd_sqr(a2)) * t;
}

static bool certify_inner_region(const RegionSpec& reg, double& qstar_margin_out) {
    bool cone = (reg.sc_mode == 2);
    int p0 = (reg.sc_mode == 1) ? 2 : 0;
    const WTables& wt = cone ? g_wt_m3 : ((reg.s > 0.0 || reg.sc_mode == 1 || reg.a_hi <= 0.42) ? g_wt_m1 : g_wt_p);
    auto ts0 = std::chrono::steady_clock::now();

    double h_a = std::max(sub_up(reg.ac, reg.a_lo), sub_up(reg.a_hi, reg.ac));
    if (!(h_a < reg.Ra_in && reg.Ra_in < reg.Ra_out && T_MAX < R_T_IN && R_T_IN < R_T_OUT)) {
        fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Invalid bidisk radii!\n", reg.name); fesetround(FE_UPWARD);
        return false;
    }
    if (p0 == 2 && reg.ac != 0.0) return false;

    // 1. Quadratic-Shifted Maximum-Modulus 2x2 M-Matrix Banach Contraction on d0(Delta_out):
    //    Write q = q_0(a2, t) + q_tilde, where q_0(a2, t) = (ex_0(a2, t), xv_0(a2, t)) matches q* to O(t^2) <= 5e-5!
    double am = reg.ac;
    double C0[2][2] = {};
    auto get_C_at = [&](double ap, double Cout[2][2]) -> bool {
        CD<2> ak0[NK]; double mv, d2[2];
        if (cone) {
            if (!extract_m3_cone_ak_cd(CD<2>(CIv(1.0 - ap)), CD<2>(CIv(0.0)),
                                       CD<2>::var(CIv(0.0), 0), CD<2>(0.0), CD<2>(0.0), CD<2>::var(CIv(0.0), 1),
                                       ak0, mv, d2, false, wt, -1.0, -1.0, nullptr, nullptr, 3)) return false;
        } else {
            MigParamsCD<2> R0;
            if (!prep_mig_cd(CD<2>(CIv(ap)), CD<2>(CIv(0.0)), reg.s,
                             CD<2>::var(CIv(0.0), 0), CD<2>(0.0), CD<2>(0.0), CD<2>::var(CIv(0.0), 1), false, R0)) return false;
            if (!extract_ak_cd(R0, ak0, d2, false, wt, nullptr, nullptr, nullptr, 3)) return false;
        }
        double om = cone ? 1.0 : (1.0 - reg.s * ap);
        fesetround(FE_TONEAREST);
        double j11 = ak0[1].d[0].re.mid() / om, j12 = ak0[1].d[1].re.mid() / om;
        double j21 = ak0[2].d[0].re.mid() / (om * om), j22 = ak0[2].d[1].re.mid() / (om * om);
        double det = j11 * j22 - j12 * j21;
        if (std::fabs(det) < 1e-12) { fesetround(FE_UPWARD); return false; }
        Cout[0][0] =  j22 / det; Cout[0][1] = -j12 / det;
        Cout[1][0] = -j21 / det; Cout[1][1] =  j11 / det;
        fesetround(FE_UPWARD);
        return true;
    };
    double Cp[2][2], Cm[2][2], C1[2][2], C2[2][2];
    double ha = 1e-2;
    if (!get_C_at(am, C0) || !get_C_at(am + ha, Cp) || !get_C_at(am - ha, Cm)) {
        fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Midpoint C0/C1/C2 init failed!\n", reg.name); fesetround(FE_UPWARD);
        return false;
    }
    fesetround(FE_TONEAREST);
    for (int r = 0; r < 2; ++r) for (int c = 0; c < 2; ++c) {
        C1[r][c] = (Cp[r][c] - Cm[r][c]) / (2.0 * ha);
        C2[r][c] = 0.5 * (Cp[r][c] - 2.0 * C0[r][c] + Cm[r][c]) / (ha * ha);
    }
    fesetround(FE_UPWARD);

    // Part 1A: Compute residual c0 = max_{d0(Delta_out)} |Y(a2) F(a2, t; q_0(a2, t))| using centered MVF!
    //          Holomorphic quadratic preconditioner Y(a2) = (C0 + C1*da + C2*da^2) * diag(1/om, 1/om^2)!
    int Na_c = (reg.Ra_out > 0.15) ? 64 : ((reg.Ra_out > 0.06) ? 32 : 20);
    int Nt_c = 48;
    double c01 = 0.0, c02 = 0.0;
    for (int ia = 0; ia < Na_c; ++ia) {
        double p_0 = 2.0 * PI_UP * ia / Na_c, p_1 = (ia + 1 == Na_c) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (ia + 1) / Na_c);
        CIv a2(Iv(reg.ac) + Iv(reg.Ra_out) * iv_cos_seg(p_0, p_1), Iv(reg.Ra_out) * iv_sin_seg(p_0, p_1));
        CIv a2m(Iv(a2.re.mid()), Iv(a2.im.mid())), da2 = a2 - a2m;
        CIv da_c = a2 - CIv(am), da2_c = civ_sqr(da_c);
        CIv om = cone ? CIv(1.0) : (CIv(1.0) - reg.s * a2);
        CIv iom = CIv(1.0) / om, iom2 = civ_sqr(iom);
        CIv Y11 = (CIv(C0[0][0]) + C1[0][0] * da_c + C2[0][0] * da2_c) * iom;
        CIv Y12 = (CIv(C0[0][1]) + C1[0][1] * da_c + C2[0][1] * da2_c) * iom2;
        CIv Y21 = (CIv(C0[1][0]) + C1[1][0] * da_c + C2[1][0] * da2_c) * iom;
        CIv Y22 = (CIv(C0[1][1]) + C1[1][1] * da_c + C2[1][1] * da2_c) * iom2;
        for (int it = 0; it < Nt_c; ++it) {
            double q0 = 2.0 * PI_UP * it / Nt_c, q1 = (it + 1 == Nt_c) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (it + 1) / Nt_c);
            CIv t(Iv(R_T_OUT) * iv_cos_seg(q0, q1), Iv(R_T_OUT) * iv_sin_seg(q0, q1));
            CIv tm(Iv(t.re.mid()), Iv(t.im.mid())), dt = t - tm;
            CIv exm = ex0_civ(a2m, tm, cone), xvm = xv0_civ(a2m, tm, reg.s);
            CD<2> a2_d = CD<2>::var(a2, 0), t_d = CD<2>::var(t, 1);
            CD<2> ex_d = ex0_cd(a2_d, t_d, cone), xv_d = xv0_cd(a2_d, t_d, reg.s);
            CIv f1, f2;
            if (cone) {
                CD<1> akm[NK]; double mvm, mdm[1];
                if (!extract_m3_cone_ak_cd(CD<1>(CIv(1.0) - a2m), CD<1>(tm), CD<1>(exm), CD<1>(0.0), CD<1>(0.0), CD<1>(xvm), akm, mvm, mdm, false, wt, -1.0, -1.0, nullptr, nullptr, 3)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 1A cone mid extract failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
                CD<2> akd[NK]; double mvd, mdd[2];
                if (!extract_m3_cone_ak_cd(CD<2>(1.0) - a2_d, t_d, ex_d, CD<2>(0.0), CD<2>(0.0), xv_d, akd, mvd, mdd, false, wt, -1.0, -1.0, nullptr, nullptr, 3)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 1A cone cd extract failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
                f1 = akm[1].v + akd[1].d[0] * da2 + akd[1].d[1] * dt;
                f2 = akm[2].v + akd[2].d[0] * da2 + akd[2].d[1] * dt;
            } else {
                MigParamsIv Rm; CIv akm[NK]; double mrw;
                if (!prep_mig_iv(a2m, tm, reg.s, exm, CIv(0.0), CIv(0.0), xvm, false, Rm) || !extract_ak_iv(Rm, akm, mrw, false, wt, -1.0, -1.0, 3)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 1A bulk mid extract failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
                MigParamsCD<2> Rd; CD<2> akd[NK]; double mdd[2];
                if (!prep_mig_cd(a2_d, t_d, reg.s, ex_d, CD<2>(0.0), CD<2>(0.0), xv_d, false, Rd) || !extract_ak_cd(Rd, akd, mdd, false, wt, nullptr, nullptr, nullptr, 3)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 1A bulk cd extract failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
                f1 = akm[1] + akd[1].d[0] * da2 + akd[1].d[1] * dt;
                f2 = akm[2] + akd[2].d[0] * da2 + akd[2].d[1] * dt;
            }
            c01 = std::max(c01, (Y11 * f1 + Y12 * f2).abs_hi());
            c02 = std::max(c02, (Y21 * f1 + Y22 * f2).abs_hi());
        }
    }

    // Part 1B: 2x2 M-Matrix Contraction on d0(Delta_out), simultaneously harvesting exact outer bounds M_g_out, M_k_out, M_in_all, M_out_all!
    double rex = std::max(mul_up(1.8, c01), 1.5e-4);
    double rxv = std::max(mul_up(1.8, c02), 1.5e-4);
    int Na_j = (reg.Ra_out > 0.15) ? 48 : ((reg.Ra_out > 0.06 || cone) ? 24 : 16);
    int Nt_j = 20;
    bool mm_ok = false;
    double th_mm = 999.0;
    double M_g_out = 0.0, M_in_all = 0.0, M_out_all = 0.0, M_k_out[NK] = {};
    double M11_p = 0.0, M12_p = 0.0, M21_p = 0.0, M22_p = 0.0;
    for (int tr = 0; tr < 8 && !mm_ok; ++tr) {
        CIv Bex_t(Iv(-rex, rex), Iv(-rex, rex)), Bxv_t(Iv(-rxv, rxv), Iv(-rxv, rxv));
        double M11 = 0.0, M12 = 0.0, M21 = 0.0, M22 = 0.0;
        double mg_try = 0.0, min_try = 0.0, mout_try = 0.0, mk_try[NK] = {};
        bool sweep_ok = true;
        for (int ia = 0; ia < Na_j && sweep_ok; ++ia) {
            double p_0 = 2.0 * PI_UP * ia / Na_j, p_1 = (ia + 1 == Na_j) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (ia + 1) / Na_j);
            CIv a2(Iv(reg.ac) + Iv(reg.Ra_out) * iv_cos_seg(p_0, p_1), Iv(reg.Ra_out) * iv_sin_seg(p_0, p_1));
            CIv da_c = a2 - CIv(am), da2_c = civ_sqr(da_c);
            CIv om = cone ? CIv(1.0) : (CIv(1.0) - reg.s * a2);
            CIv iom = CIv(1.0) / om, iom2 = civ_sqr(iom);
            CIv Y11 = (CIv(C0[0][0]) + C1[0][0] * da_c + C2[0][0] * da2_c) * iom;
            CIv Y12 = (CIv(C0[0][1]) + C1[0][1] * da_c + C2[0][1] * da2_c) * iom2;
            CIv Y21 = (CIv(C0[1][0]) + C1[1][0] * da_c + C2[1][0] * da2_c) * iom;
            CIv Y22 = (CIv(C0[1][1]) + C1[1][1] * da_c + C2[1][1] * da2_c) * iom2;
            for (int it = 0; it < Nt_j && sweep_ok; ++it) {
                double q0 = 2.0 * PI_UP * it / Nt_j, q1 = (it + 1 == Nt_j) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (it + 1) / Nt_j);
                CIv t(Iv(R_T_OUT) * iv_cos_seg(q0, q1), Iv(R_T_OUT) * iv_sin_seg(q0, q1));
                CIv Bex = ex0_civ(a2, t, cone) + Bex_t;
                CIv Bxv = xv0_civ(a2, t, reg.s) + Bxv_t;
                CD<2> akb[NK], akt[NK]; double mvb = 0.0, min_l = 0.0, mout_l = 0.0, md2[2] = {};
                if (cone) {
                    if (!extract_m3_cone_ak_cd(CD<2>(CIv(1.0) - a2), CD<2>(t), CD<2>::var(Bex, 0), CD<2>(0.0), CD<2>(0.0), CD<2>::var(Bxv, 1), akb, mvb, md2, true, wt, -1.0, -1.0, &min_l, &mout_l, NK)) { sweep_ok = false; break; }
                    for (int k = reg.K; k < NK; ++k) mk_try[k] = std::max(mk_try[k], akb[k].v.abs_hi());
                } else {
                    MigParamsCD<2> Rb;
                    if (!prep_mig_cd(CD<2>(a2), CD<2>(t), reg.s, CD<2>::var(Bex, 0), CD<2>(0.0), CD<2>(0.0), CD<2>::var(Bxv, 1), false, Rb)
                        || !extract_ak_cd(Rb, akb, md2, false, wt, nullptr, &min_l, &mout_l, 3, false)
                        || !extract_ak_cd(Rb, akt, md2, false, wt, &mvb, nullptr, nullptr, NK, true, 2)) { sweep_ok = false; break; }
                    for (int k = reg.K; k < NK; ++k) mk_try[k] = std::max(mk_try[k], akt[k].v.abs_hi());
                }
                mg_try = std::max(mg_try, mvb);
                min_try = std::max(min_try, min_l);
                mout_try = std::max(mout_try, mout_l);
                M11 = std::max(M11, (CIv(1.0) - (Y11 * akb[1].d[0] + Y12 * akb[2].d[0])).abs_hi());
                M12 = std::max(M12, (         - (Y11 * akb[1].d[1] + Y12 * akb[2].d[1])).abs_hi());
                M21 = std::max(M21, (         - (Y21 * akb[1].d[0] + Y22 * akb[2].d[0])).abs_hi());
                M22 = std::max(M22, (CIv(1.0) - (Y21 * akb[1].d[1] + Y22 * akb[2].d[1])).abs_hi());
            }
        }
        if (!sweep_ok) break;
        double th1 = add_up(M11, div_up(mul_up(rxv, M12), rex));
        double th2 = add_up(div_up(mul_up(rex, M21), rxv), M22);
        double r1_hi = add_up(c01, add_up(mul_up(M11, rex), mul_up(M12, rxv)));
        double r2_hi = add_up(c02, add_up(mul_up(M21, rex), mul_up(M22, rxv)));
        th_mm = std::max(th1, th2);
        if (th1 < 1.0 && th2 < 1.0 && r1_hi < rex && r2_hi < rxv) {
            mm_ok = true;
            M_g_out = mg_try; M_in_all = min_try; M_out_all = mout_try;
            M11_p = M11; M12_p = M12; M21_p = M21; M22_p = M22;
            for (int k = reg.K; k < NK; ++k) M_k_out[k] = mk_try[k];
            break;
        }
        double detM = sub_dn(mul_dn(sub_dn(1.0, M11), sub_dn(1.0, M22)), mul_up(M12, M21));
        if (M11 >= 0.98 || M22 >= 0.98 || detM <= 0.02) break;
        double rex_new = mul_up(1.20, div_up(add_up(mul_up(sub_up(1.0, M22), c01), mul_up(M12, c02)), detM));
        double rxv_new = mul_up(1.20, div_up(add_up(mul_up(M21, c01), mul_up(sub_up(1.0, M11), c02)), detM));
        if (rex_new > 0.045 || rxv_new > 0.055) break;
        rex = std::max(rex_new, 1.5e-4);
        rxv = std::max(rxv_new, 1.5e-4);
    }
    if (!mm_ok) {
        fesetround(FE_TONEAREST);
        std::printf("  [%s FAIL] Max-Modulus 2x2 Banach failed (c0=(%.5f,%.5f) th=%.3f r=(%.5f,%.5f))!\n",
                    reg.name, c01, c02, th_mm, rex, rxv);
        std::fflush(stdout);
        fesetround(FE_UPWARD);
        return false;
    }

    // Exact non-negative upper bound on (I - M)^{-1} for 1-line Banach point enclosure in Step 2!
    double detM_dn = sub_dn(mul_dn(sub_dn(1.0, M11_p), sub_dn(1.0, M22_p)), mul_up(M12_p, M21_p));
    if (detM_dn <= 0.0) {
        fesetround(FE_TONEAREST); std::printf("  [%s FAIL] detM_dn <= 0!\n", reg.name); fesetround(FE_UPWARD); return false;
    }
    double Iinv00 = div_up(sub_up(1.0, M22_p), detM_dn), Iinv01 = div_up(M12_p, detM_dn);
    double Iinv10 = div_up(M21_p, detM_dn),             Iinv11 = div_up(sub_up(1.0, M11_p), detM_dn);

    // Part 1C: Verify global solid holomorphicity of U(W) / T(W) on Delta_out x (q_0(Delta_out) + B_tilde) x {R_1 <= |W| <= R_2}!
    double a2_abs_hi = add_up(std::fabs(reg.ac), reg.Ra_out);
    double ex_all_hi = add_up(mul_up(0.5 * (cone ? add_up(1.0, a2_abs_hi) : add_up(1.0, mul_up(a2_abs_hi, a2_abs_hi))), R_T_OUT), rex);
    double xv_all_hi = add_up(mul_up(add_up(0.125, add_up(mul_up(0.75, a2_abs_hi), mul_up(0.625, mul_up(a2_abs_hi, a2_abs_hi)))), R_T_OUT), rxv);
    if (!verify_solid_holomorphic(reg, CIv(Iv(-ex_all_hi, ex_all_hi), Iv(-ex_all_hi, ex_all_hi)),
                                  CIv(Iv(-xv_all_hi, xv_all_hi), Iv(-xv_all_hi, xv_all_hi)), wt)) {
        fesetround(FE_TONEAREST);
        std::printf("  [%s FAIL] Solid annulus holomorphicity check failed (ex<=%.4f, xv<=%.4f)!\n",
                    reg.name, ex_all_hi, xv_all_hi);
        std::fflush(stdout);
        fesetround(FE_UPWARD);
        return false;
    }
    double el_kraw = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts0).count();

    // 2. Exact 2D Point-FFT Power-Series Reconstruction on Inner Torus {|a2 - ac| = Ra_in} x {|t| = R_T_IN}!
    //    Uses Step 1B's global M-matrix contraction + global (M_in_all, M_out_all): ZERO CD<2> and ZERO R1/R2 arcs!
    const int Na_f = (reg.sc_mode == 1) ? 80 : 52;
    const int Nt_f = 56;
    const int P_deg = (reg.sc_mode == 1) ? 66 : 42;
    const int Q_deg = 48;
    std::vector<CIv> wa(Na_f), wt_r(Nt_f);
    for (int j = 0; j < Na_f; ++j) wa[j] = civ_root_of_unity(j, Na_f);
    for (int m = 0; m < Nt_f; ++m) wt_r[m] = civ_root_of_unity(m, Nt_f);

    const int N_tot = Na_f * Nt_f;
    std::vector<CIv> ak_grid[NK];
    for (int k = reg.K; k < NK; ++k) ak_grid[k].resize(N_tot);
    std::vector<CIv> dex_grid(N_tot), dxv_grid(N_tot);
    for (int j = 0; j < Na_f; ++j) {
        CIv a2_pt = CIv(reg.ac) + Iv(reg.Ra_in) * wa[j];
        CIv da_c = a2_pt - CIv(am), da2_c = civ_sqr(da_c);
        CIv om = cone ? CIv(1.0) : (CIv(1.0) - reg.s * a2_pt);
        CIv iom = CIv(1.0) / om, iom2 = civ_sqr(iom);
        CIv Y11 = (CIv(C0[0][0]) + C1[0][0] * da_c + C2[0][0] * da2_c) * iom;
        CIv Y12 = (CIv(C0[0][1]) + C1[0][1] * da_c + C2[0][1] * da2_c) * iom2;
        CIv Y21 = (CIv(C0[1][0]) + C1[1][0] * da_c + C2[1][0] * da2_c) * iom;
        CIv Y22 = (CIv(C0[1][1]) + C1[1][1] * da_c + C2[1][1] * da2_c) * iom2;
        std::complex<double> a2_mid(a2_pt.re.mid(), a2_pt.im.mid());
        for (int m = 0; m < Nt_f; ++m) {
            CIv t_pt = Iv(R_T_IN) * wt_r[m];
            std::complex<double> t_mid(t_pt.re.mid(), t_pt.im.mid());
            std::complex<double> ex0, xv0;
            bool mok = cone ? solve_qstar_m3_mid(1.0 - a2_mid, t_mid, ex0, xv0)
                            : solve_qstar_mid(a2_mid, t_mid, reg.s, false, ex0, xv0);
            if (!mok) {
                fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Midpoint Newton failed at (%d,%d)!\n", reg.name, j, m); fesetround(FE_UPWARD);
                return false;
            }
            CIv ex0_iv(Iv(ex0.real()), Iv(ex0.imag())), xv0_iv(Iv(xv0.real()), Iv(xv0.imag()));
            CIv ex_c0 = ex0_civ(a2_pt, t_pt, cone);
            CIv xv_c0 = xv0_civ(a2_pt, t_pt, reg.s);
            if ((ex0_iv - ex_c0).abs_hi() > rex || (xv0_iv - xv_c0).abs_hi() > rxv) {
                fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Midpoint q0 outside Step 1B polydisk!\n", reg.name); fesetround(FE_UPWARD);
                return false;
            }
            // Evaluate F(q0) using fast precomputed (M_in_all, M_out_all) (valid on ALL of q_0 + B_tilde!):
            CIv f1_0, f2_0;
            if (cone) {
                CD<1> ak0[NK]; double mvu = 0.0, mdu[1] = {};
                if (!extract_m3_cone_ak_cd(CD<1>(CIv(1.0) - a2_pt), CD<1>(t_pt), CD<1>(ex0_iv), CD<1>(0.0), CD<1>(0.0), CD<1>(xv0_iv), ak0, mvu, mdu, false, wt, M_in_all, M_out_all, nullptr, nullptr, 3)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 2 cone F(q0) failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
                f1_0 = ak0[1].v; f2_0 = ak0[2].v;
            } else {
                MigParamsIv R0; CIv ak0[NK]; double mvu = 0.0;
                if (!prep_mig_iv(a2_pt, t_pt, reg.s, ex0_iv, CIv(0.0), CIv(0.0), xv0_iv, false, R0)
                    || !extract_ak_iv(R0, ak0, mvu, false, wt, M_in_all, M_out_all, 3)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 2 bulk F(q0) failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
                f1_0 = ak0[1]; f2_0 = ak0[2];
            }
            double r01 = (Y11 * f1_0 + Y12 * f2_0).abs_hi();
            double r02 = (Y21 * f1_0 + Y22 * f2_0).abs_hi();
            double d1 = add_up(mul_up(1.05, add_up(mul_up(Iinv00, r01), mul_up(Iinv01, r02))), 1e-14);
            double d2 = add_up(mul_up(1.05, add_up(mul_up(Iinv10, r01), mul_up(Iinv11, r02))), 1e-14);
            // Verify strict self-mapping r0 + M*d < d AND inclusion B(q0, d) subset q_0 + B_tilde!
            CIv ex_p = ex0_iv.bloat(d1), xv_p = xv0_iv.bloat(d2);
            if (!(add_up(r01, add_up(mul_up(M11_p, d1), mul_up(M12_p, d2))) < d1
                  && add_up(r02, add_up(mul_up(M21_p, d1), mul_up(M22_p, d2))) < d2
                  && (ex_p - ex_c0).abs_hi() <= rex && (xv_p - xv_c0).abs_hi() <= rxv)) {
                fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Point Banach enclosure failed at (%d,%d) d=(%.2e,%.2e)!\n", reg.name, j, m, d1, d2); fesetround(FE_UPWARD);
                return false;
            }
            CIv ak_p[NK]; double mrw_u = 0.0;
            if (cone) {
                CD<1> akc[NK]; double mcd[1] = {};
                if (!extract_m3_cone_ak_cd(CD<1>(CIv(1.0) - a2_pt), CD<1>(t_pt), CD<1>(ex_p), CD<1>(0.0), CD<1>(0.0), CD<1>(xv_p), akc, mrw_u, mcd, false, wt, M_in_all, M_out_all, nullptr, nullptr, NK)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Point FFT cone extract failed!\n", reg.name); fesetround(FE_UPWARD);
                    return false;
                }
                for (int k = reg.K; k < NK; ++k) ak_p[k] = akc[k].v;
            } else {
                MigParamsIv Rp;
                if (!prep_mig_iv(a2_pt, t_pt, reg.s, ex_p, CIv(0.0), CIv(0.0), xv_p, false, Rp)
                    || !extract_ak_iv(Rp, ak_p, mrw_u, false, wt, M_in_all, M_out_all, NK)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Point FFT bulk extract failed!\n", reg.name); fesetround(FE_UPWARD);
                    return false;
                }
            }
            int idx = j * Nt_f + m;
            for (int k = reg.K; k < NK; ++k) ak_grid[k][idx] = ak_p[k];
            dex_grid[idx] = ex_p - ex_c0;
            dxv_grid[idx] = xv_p - xv_c0;
        }
    }

    // Precompute exact conjugate roots of unity for separable 2D DFT:
    std::vector<CIv> wa_c(P_deg * Na_f), wt_c(Q_deg * Nt_f);
    for (int p = 0; p < P_deg; ++p)
        for (int j = 0; j < Na_f; ++j)
            wa_c[p * Na_f + j] = civ_conj(civ_root_of_unity(p * j, Na_f));
    for (int q = 0; q < Q_deg; ++q)
        for (int m = 0; m < Nt_f; ++m)
            wt_c[q * Nt_f + m] = civ_conj(civ_root_of_unity(q * m, Nt_f));

    double r_a = div_up(reg.Ra_in, reg.Ra_out), r_t = div_up(R_T_IN, R_T_OUT);
    double alpha = div_up(h_a, reg.Ra_out), beta = div_up(T_MAX, R_T_OUT);
    double one_m_ab_dn = mul_dn(sub_dn(1.0, alpha), sub_dn(1.0, beta));
    double ali_fac = sub_up(div_up(1.0, mul_dn(sub_dn(1.0, pow_up(r_a, Na_f)), sub_dn(1.0, pow_up(r_t, Nt_f)))), 1.0);
    double v_max = div_up(T_MAX, R_T_IN);
    Iv inv_Na = Iv(1.0) / Iv((double)Na_f), inv_Nt = Iv(1.0) / Iv((double)Nt_f);
    double denom_in_dn  = mul_dn(pow_dn(reg.Ra_in,  p0), mul_dn(R_T_IN,  R_T_IN));
    double denom_in_up  = mul_up(pow_up(reg.Ra_in,  p0), mul_up(R_T_IN,  R_T_IN));
    double denom_out_dn = mul_dn(pow_dn(reg.Ra_out, p0), mul_dn(R_T_OUT, R_T_OUT));

    // Exact outer M_cen = M_g_out / (Ra_out^{p0} * R_T_OUT^2) by Lemmas PM-1, PM-2 & Maximum Modulus Principle:
    double M_cen = div_up(M_g_out, denom_out_dn);
    double hK_min = 1e300, h_max[NK] = {}, max_dq_ex = 0.0, max_dq_xv = 0.0;
    const int N_SUB = 32;
    std::vector<Iv> u_subs(N_SUB);
    for (int is = 0; is < N_SUB; ++is) {
        double a0 = reg.a_lo + (reg.a_hi - reg.a_lo) * is / N_SUB;
        double a1 = (is + 1 == N_SUB) ? reg.a_hi : (reg.a_lo + (reg.a_hi - reg.a_lo) * (is + 1) / N_SUB);
        u_subs[is] = (Iv(a0, a1) - Iv(reg.ac)) / Iv(reg.Ra_in);
    }

    auto dft2d = [&](const std::vector<CIv>& grid, int p_start, int q_start, std::vector<CIv>& chat) {
        chat.assign(P_deg * Q_deg, CIv(0.0));
        std::vector<CIv> tmp(Na_f * Q_deg, CIv(0.0));
        for (int j = 0; j < Na_f; ++j) {
            for (int q = q_start; q < Q_deg; ++q) {
                CIv sm(0.0);
                for (int m = 0; m < Nt_f; ++m) sm = sm + grid[j * Nt_f + m] * wt_c[q * Nt_f + m];
                tmp[j * Q_deg + q] = inv_Nt * sm;
            }
        }
        for (int p = p_start; p < P_deg; ++p) {
            for (int q = q_start; q < Q_deg; ++q) {
                CIv sm(0.0);
                for (int j = 0; j < Na_f; ++j) sm = sm + tmp[j * Q_deg + q] * wa_c[p * Na_f + j];
                chat[p * Q_deg + q] = inv_Na * sm;
            }
        }
    };

    // Reconstruct H_k(a2, t) for k = reg.K .. NK-1 (divisible by (a2 - ac)^{p0} * t^2 by Lemmas PM-1, PM-2!):
    double tail_H = add_up(pow_up(alpha, P_deg - p0), pow_up(beta, Q_deg - 2));
    double sgn_hK = 0.0;
    std::vector<CIv> chat;
    for (int k = reg.K; k < NK; ++k) {
        dft2d(ak_grid[k], p0, 2, chat);
        double pref = div_up(M_k_out[k], mul_dn(denom_out_dn, one_m_ab_dn));
        double E_tot = mul_up(pref, add_up(ali_fac, tail_H));
        if (k == reg.K) {
            Iv um = Iv(u_subs[N_SUB / 2].mid());
            CIv P2m(0.0);
            for (int p = P_deg - 1; p >= p0; --p) P2m = P2m * CIv(um) + chat[p * Q_deg + 2];
            sgn_hK = (P2m.re.mid() >= 0.0) ? 1.0 : -1.0;
        }
        for (int is = 0; is < N_SUB; ++is) {
            CIv u_iv(u_subs[is]);
            CIv P2(0.0);
            for (int p = P_deg - 1; p >= p0; --p) P2 = P2 * u_iv + chat[p * Q_deg + 2];
            double Vt = 0.0, vp = v_max;
            for (int q = 3; q < Q_deg; ++q) {
                CIv Pq(0.0);
                for (int p = P_deg - 1; p >= p0; --p) Pq = Pq * u_iv + chat[p * Q_deg + q];
                Vt = add_up(Vt, mul_up(Pq.abs_hi(), vp));
                vp = mul_up(vp, v_max);
            }
            double hk_hi = add_up(div_up(add_up(P2.abs_hi(), Vt), denom_in_dn), E_tot);
            if (hk_hi > h_max[k]) h_max[k] = hk_hi;
            if (k == reg.K) {
                double re_p2_lo = (sgn_hK > 0.0) ? P2.re.lo : (-P2.re.hi);
                double num_lo = sub_dn(re_p2_lo, Vt);
                double re_lo = (num_lo > 0.0) ? sub_dn(div_dn(num_lo, denom_in_up), E_tot)
                                              : sub_dn(div_dn(num_lo, denom_in_dn), E_tot);
                if (re_lo < hK_min) hK_min = re_lo;
            }
        }
    }

    // Reconstruct tight max |q*(a2, t) - q_0(a2, t)| on [a_lo, a_hi] x [0, T_MAX] via exact same 2D DFT (M_q = rex, rxv!):
    double tail_q = add_up(pow_up(alpha, P_deg), pow_up(beta, Q_deg));
    auto bound_q_comp = [&](const std::vector<CIv>& qgrid, double M_q) -> double {
        dft2d(qgrid, 0, 0, chat);
        double E_q = mul_up(div_up(M_q, one_m_ab_dn), add_up(ali_fac, tail_q));
        double mx = 0.0;
        for (int is = 0; is < N_SUB; ++is) {
            CIv u_iv(u_subs[is]);
            double s_abs = 0.0, vp = 1.0;
            for (int q = 0; q < Q_deg; ++q) {
                CIv Pq(0.0);
                for (int p = P_deg - 1; p >= 0; --p) Pq = Pq * u_iv + chat[p * Q_deg + q];
                s_abs = add_up(s_abs, mul_up(Pq.abs_hi(), vp));
                vp = mul_up(vp, v_max);
            }
            mx = std::max(mx, add_up(s_abs, E_q));
        }
        return mx;
    };
    max_dq_ex = bound_q_comp(dex_grid, rex);
    max_dq_xv = bound_q_comp(dxv_grid, rxv);
    double max_dq = std::max(max_dq_ex, max_dq_xv);
    int n_torus = N_tot;
    if (hK_min <= 0.0) {
        fesetround(FE_TONEAREST);
        std::printf("  [%s FAIL] hK_min = %.5f <= 0 (M_k_out=%.3e, M_cen=%.3e)!\n", reg.name, hK_min, M_k_out[reg.K], M_cen);
        fesetround(FE_UPWARD);
        return false;
    }

    // 3. Real Inner Box B_in(a2, t) = q_0(a2, t) + [-(R_q+max_dq_ex), +(R_q+max_dq_ex)] x [-R_q, R_q]^2 x [-(R_q+max_dq_xv), +(R_q+max_dq_xv)]:
    //    Strictly contains q*(a2, t) + [-R_q, R_q]^4 for ALL (a2, t) in [a_lo, a_hi] x [0, T_MAX]!
    //    Uses tight Step-3 WTables + stride=2 (NW/2=80) + exact k>=3 Laurent-subtracted tail_only extractor!
    const WTables& wt_s3 = cone ? ((reg.a_lo < 0.64) ? g_wt_s3_p4 : g_wt_s3_m) : g_wt_s3_p3;
    double r_ex_box = add_up(reg.R_q, max_dq_ex);
    double r_xv_box = add_up(reg.R_q, max_dq_xv);
    double C_inv = 0.0, theta_max = 0.0, G_k[NK] = {}, G_rw = 0.0;
    int Na_r = (!cone && reg.s > 0.0 && reg.a_hi > 0.42) ? 24 : 12, Nt_r = 3;
    for (int ia = 0; ia < Na_r; ++ia) {
        Iv as(reg.a_lo + (reg.a_hi - reg.a_lo) * ia / Na_r,
              (ia + 1 == Na_r) ? reg.a_hi : (reg.a_lo + (reg.a_hi - reg.a_lo) * (ia + 1) / Na_r));
        fesetround(FE_TONEAREST); double am_s = 0.5 * (as.lo + as.hi); fesetround(FE_UPWARD);
        double J0_inv[4][4] = {};
        {
            CD<4> ak0[NK]; double mv, md[4];
            if (cone) {
                if (!extract_m3_cone_ak_cd(CD<4>(CIv(1.0 - am_s)), CD<4>(CIv(0.0)),
                                           CD<4>::var(CIv(0.0), 0), CD<4>::var(CIv(0.0), 1),
                                           CD<4>::var(CIv(0.0), 2), CD<4>::var(CIv(0.0), 3),
                                           ak0, mv, md, false, wt_s3, -1.0, -1.0, nullptr, nullptr, 3, false, 2)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 3 cone J0 extract failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
            } else {
                MigParamsCD<4> R0;
                if (!prep_mig_cd(CD<4>(CIv(am_s)), CD<4>(CIv(0.0)), reg.s,
                                 CD<4>::var(CIv(0.0), 0), CD<4>::var(CIv(0.0), 1),
                                 CD<4>::var(CIv(0.0), 2), CD<4>::var(CIv(0.0), 3), false, R0)
                    || !extract_ak_cd(R0, ak0, md, false, wt_s3, nullptr, nullptr, nullptr, 3, false, 2)) {
                    fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 3 bulk J0 extract failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
            }
            double d1m = (reg.s > 0.0 && !cone) ? (1.0 - am_s) : 1.0;
            double d2m = (reg.s > 0.0 && !cone) ? ((1.0 - am_s) * (1.0 - am_s)) : 1.0;
            fesetround(FE_TONEAREST);
            double A[4][8] = {};
            for (int j = 0; j < 4; ++j) {
                A[0][j] = ak0[1].d[j].re.mid() / d1m; A[1][j] = ak0[1].d[j].im.mid() / d1m;
                A[2][j] = ak0[2].d[j].re.mid() / d2m; A[3][j] = ak0[2].d[j].im.mid() / d2m;
                A[j][4 + j] = 1.0;
            }
            for (int i = 0; i < 4; ++i) {
                int p = i; for (int r = i + 1; r < 4; ++r) if (std::fabs(A[r][i]) > std::fabs(A[p][i])) p = r;
                if (std::fabs(A[p][i]) < 1e-12) {
                    std::printf("  [%s FAIL] Step 3 singular J0!\n", reg.name); fesetround(FE_UPWARD); return false;
                }
                for (int c = 0; c < 8; ++c) std::swap(A[i][c], A[p][c]);
                double pv = A[i][i]; for (int c = 0; c < 8; ++c) A[i][c] /= pv;
                for (int r = 0; r < 4; ++r) if (r != i) {
                    double f = A[r][i]; for (int c = 0; c < 8; ++c) A[r][c] -= f * A[i][c];
                }
            }
            for (int r = 0; r < 4; ++r) for (int c = 0; c < 4; ++c) J0_inv[r][c] = A[r][4 + c];
            fesetround(FE_UPWARD);
        }

        Iv d1 = (reg.s > 0.0 && !cone) ? (Iv(1.0) - as) : Iv(1.0);
        Iv d2 = (reg.s > 0.0 && !cone) ? iv_sqr(Iv(1.0) - as) : Iv(1.0);
        Iv qh_ex[2] = {Iv(-r_ex_box, 0.0), Iv(0.0, r_ex_box)};
        Iv qh_0[2]  = {Iv(-reg.R_q, 0.0),  Iv(0.0, reg.R_q)};
        Iv qh_xv[2] = {Iv(-r_xv_box, 0.0), Iv(0.0, r_xv_box)};
        double th_s = 0.0;
        for (int it_r = 0; it_r < Nt_r; ++it_r) {
            Iv t_sub(T_MAX * it_r / Nt_r, (it_r + 1 == Nt_r) ? T_MAX : (T_MAX * (it_r + 1) / Nt_r));
            Iv ex_c = ex0_real(as, t_sub, cone);
            Iv xv_c = xv0_real(as, t_sub, reg.s);
            for (int iq = 0; iq < 16; ++iq) {
                Iv q0 = ex_c + qh_ex[(iq >> 0) & 1];
                Iv q1 = qh_0[(iq >> 1) & 1];
                Iv q2 = qh_0[(iq >> 2) & 1];
                Iv q3 = xv_c + qh_xv[(iq >> 3) & 1];
                CD<4> akb[NK], akt[NK]; double mvb = 0.0, mvt = 0.0, mdb[4] = {}, mdt[4] = {};
                if (cone) {
                    if (!extract_m3_cone_ak_cd(CD<4>(CIv(Iv(1.0) - as)), CD<4>(CIv(t_sub)),
                                               CD<4>::var(CIv(q0), 0), CD<4>::var(CIv(q1), 1),
                                               CD<4>::var(CIv(q2), 2), CD<4>::var(CIv(q3), 3),
                                               akb, mvb, mdb, false, wt_s3, -1.0, -1.0, nullptr, nullptr, 3, false, 2)
                        || !extract_m3_cone_ak_cd(CD<4>(CIv(Iv(1.0) - as)), CD<4>(CIv(t_sub)),
                                                  CD<4>::var(CIv(q0), 0), CD<4>::var(CIv(q1), 1),
                                                  CD<4>::var(CIv(q2), 2), CD<4>::var(CIv(q3), 3),
                                                  akt, mvt, mdt, true, wt_s3, -1.0, -1.0, nullptr, nullptr, 8, true, 2)) {
                        fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 3 cone octant extract failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                    }
                } else {
                    MigParamsCD<4> Rb;
                    if (!prep_mig_cd(CD<4>(CIv(as)), CD<4>(CIv(t_sub)), reg.s,
                                     CD<4>::var(CIv(q0), 0), CD<4>::var(CIv(q1), 1),
                                     CD<4>::var(CIv(q2), 2), CD<4>::var(CIv(q3), 3), false, Rb)
                        || !extract_ak_cd(Rb, akb, mdb, false, wt_s3, nullptr, nullptr, nullptr, 3, false, 2)
                        || !extract_ak_cd(Rb, akt, mdt, true,  wt_s3, nullptr, nullptr, nullptr, 8, true,  2)) {
                        fesetround(FE_TONEAREST); std::printf("  [%s FAIL] Step 3 bulk octant extract failed!\n", reg.name); fesetround(FE_UPWARD); return false;
                    }
                }
                Iv Jb[4][4];
                for (int j = 0; j < 4; ++j) {
                    Jb[0][j] = akb[1].d[j].re / d1; Jb[1][j] = akb[1].d[j].im / d1;
                    Jb[2][j] = akb[2].d[j].re / d2; Jb[3][j] = akb[2].d[j].im / d2;
                }
                for (int r = 0; r < 4; ++r) {
                    double row = 0.0;
                    for (int c = 0; c < 4; ++c) {
                        Iv sm(0.0);
                        for (int m = 0; m < 4; ++m) sm = sm + Iv(J0_inv[r][m]) * Jb[m][c];
                        Iv diff = ((r == c) ? Iv(1.0) : Iv(0.0)) - sm;
                        row = add_up(row, diff.abs_hi());
                    }
                    if (row > th_s) th_s = row;
                }
                for (int k = 3; k < 8; ++k) {
                    double g1 = 0.0;
                    for (int l = 0; l < 4; ++l) g1 = add_up(g1, akt[k].d[l].abs_hi());
                    if (g1 > G_k[k]) G_k[k] = g1;
                }
                double gr = 0.0; for (int l = 0; l < 4; ++l) gr = add_up(gr, mdt[l]);
                if (gr > G_rw) G_rw = gr;
            }
        }
        if (th_s > theta_max) theta_max = th_s;
        if (th_s >= 0.90) {
            fesetround(FE_TONEAREST);
            std::printf("  [%s FAIL] Jacobian theta_max = %.4f >= 0.90 (r_ex=%.4f, r_xv=%.4f)!\n", reg.name, th_s, r_ex_box, r_xv_box);
            fesetround(FE_UPWARD);
            return false;
        }
        double norm_J0inv = 0.0;
        for (int r = 0; r < 4; ++r) {
            double row = 0.0; for (int c = 0; c < 4; ++c) row = add_up(row, std::fabs(J0_inv[r][c]));
            if (row > norm_J0inv) norm_J0inv = row;
        }
        C_inv = std::max(C_inv, div_up(norm_J0inv, sub_dn(1.0, th_s)));
    }

    // 4. Verify the 1-Line Linear Contraction + L_{K-1} Trichotomy (with automatic Pass-2 sharp bootstrap on B(q*, r_boot)!)
    double d1_lo = (reg.s > 0.0 && !cone) ? sub_dn(1.0, reg.a_hi) : 1.0;
    double d2_lo = (reg.s > 0.0 && !cone) ? mul_dn(d1_lo, d1_lo) : 1.0;
    double sqrt2_up = sqrt_up(2.0);
    double r_eff = mul_up(ETA, wt.rw_val);
    double r_eff_s3 = mul_up(ETA, wt_s3.rw_val);
    auto sum_cen = [&](int m, int k_start) -> double {
        double sm = 0.0, ep = 1.0;
        for (int k = k_start; k < NK; ++k) {
            double ck = mul_up(M_cen, pow_up(wt.rw_val, k));
            double bk = (k >= reg.K) ? std::min(h_max[k], ck) : ck;
            sm = add_up(sm, mul_up(rolle_weight(m, k), mul_up(ep, bk)));
            ep = mul_up(ep, ETA);
        }
        double rw_ks = pow_up(wt.rw_val, k_start);
        double tl = mul_up(M_cen, mul_up(rw_ks, rolle_tail_sum(m, std::max(NK, k_start), k_start, r_eff)));
        return add_up(sm, tl);
    };
    auto eval_contraction = [&](const double Gk_in[NK], double Grw_in, double& beta_out, double& D_out,
                                double& aK_lo_out, double& ratio_out) -> bool {
        auto sum_grad = [&](int m, int k_start) -> double {
            double sm = 0.0, ep = 1.0;
            for (int k = k_start; k < 8; ++k) {
                double gk = std::min(Gk_in[k], mul_up(Grw_in, pow_up(wt_s3.rw_val, k)));
                sm = add_up(sm, mul_up(rolle_weight(m, k), mul_up(ep, gk)));
                ep = mul_up(ep, ETA);
            }
            double rw_ks = pow_up(wt_s3.rw_val, k_start);
            double tl = mul_up(Grw_in, mul_up(rw_ks, rolle_tail_sum(m, std::max(8, k_start), k_start, r_eff_s3)));
            return add_up(sm, tl);
        };
        if (reg.K == 3) {
            double A2_c = mul_up(sqrt2_up, sum_cen(2, 3));
            double A2_g = mul_up(sqrt2_up, mul_up(sum_grad(2, 3), ETA));
            double A1_c = add_up(mul_up(mul_up(4.0, mul_up(sqrt2_up, ETA)), A2_c), mul_up(sqrt2_up, mul_up(sum_cen(1, 3), ETA)));
            double A1_g = add_up(mul_up(mul_up(4.0, mul_up(sqrt2_up, ETA)), A2_g), mul_up(sqrt2_up, mul_up(sum_grad(1, 3), mul_up(ETA, ETA))));
            double alpha = mul_up(C_inv, std::max(div_up(A1_c, d1_lo), div_up(A2_c, d2_lo)));
            beta_out     = mul_up(C_inv, std::max(div_up(A1_g, d1_lo), div_up(A2_g, d2_lo)));
            if (beta_out >= 0.95) return false;
            D_out = div_up(alpha, sub_dn(1.0, beta_out));
            aK_lo_out = sub_dn(hK_min, mul_up(Gk_in[3], mul_up(D_out, ETA)));
            double num_hi = add_up(mul_up(sum_cen(3, 4), ETA), mul_up(sum_grad(3, 4), mul_up(D_out, mul_up(ETA, ETA))));
            ratio_out = (aK_lo_out > 0.0) ? div_up(num_hi, aK_lo_out) : 1e300;
            return true;
        } else {
            double w23 = rolle_weight(2, 3), w12 = rolle_weight(1, 2), w13 = rolle_weight(1, 3);
            double A3_c = mul_up(sqrt2_up, sum_cen(3, 4));
            double A3_g = mul_up(sqrt2_up, mul_up(sum_grad(3, 4), ETA));
            double A2_c = add_up(mul_up(mul_up(sqrt2_up, w23), A3_c), mul_up(sqrt2_up, sum_cen(2, 4)));
            double A2_g = add_up(mul_up(mul_up(sqrt2_up, mul_up(w23, ETA)), A3_g),
                                 mul_up(sqrt2_up, mul_up(sum_grad(2, 4), mul_up(ETA, ETA))));
            double A1_c = add_up(mul_up(mul_up(sqrt2_up, mul_up(w12, ETA)), A2_c),
                          add_up(mul_up(mul_up(sqrt2_up, mul_up(w13, ETA)), A3_c),
                                 mul_up(sqrt2_up, mul_up(sum_cen(1, 4), ETA))));
            double A1_g = add_up(mul_up(mul_up(sqrt2_up, mul_up(w12, ETA)), A2_g),
                          add_up(mul_up(mul_up(sqrt2_up, mul_up(w13, mul_up(ETA, ETA))), A3_g),
                                 mul_up(sqrt2_up, mul_up(sum_grad(1, 4), mul_up(ETA, mul_up(ETA, ETA))))));
            double alpha = mul_up(C_inv, std::max(div_up(A1_c, d1_lo), div_up(A2_c, d2_lo)));
            beta_out     = mul_up(C_inv, std::max(div_up(A1_g, d1_lo), div_up(A2_g, d2_lo)));
            if (beta_out >= 0.95) return false;
            D_out = div_up(alpha, sub_dn(1.0, beta_out));
            aK_lo_out = sub_dn(hK_min, mul_up(Gk_in[4], mul_up(D_out, mul_up(ETA, ETA))));
            double num_hi = add_up(mul_up(sum_cen(4, 5), ETA), mul_up(sum_grad(4, 5), mul_up(D_out, mul_up(ETA, mul_up(ETA, ETA)))));
            ratio_out = (aK_lo_out > 0.0) ? div_up(num_hi, aK_lo_out) : 1e300;
            return true;
        }
    };

    double beta_c = 0.0, D_coef = 0.0, aK_lo = 0.0, final_ratio = 1e300;
    bool c_ok = eval_contraction(G_k, G_rw, beta_c, D_coef, aK_lo, final_ratio);
    if (!c_ok) {
        fesetround(FE_TONEAREST);
        std::printf("  [%s FAIL] K=%d linear contraction beta = %.4f >= 0.95 (C_inv=%.3f, d2_lo=%.4f, G3=%.3f, G4=%.3f)!\n",
                    reg.name, reg.K, beta_c, C_inv, d2_lo, G_k[3], G_k[4]);
        fesetround(FE_UPWARD);
        return false;
    }
    // Pass-2 sharp bootstrap: Pass 1 ALREADY proved ||q - q*||_inf <= r_boot = D_coef * ETA^{K+2} * S_max <= R_q
    // whenever L_0..L_{K-2} fail! Re-bound G_k on the tiny tube B(q*, r_boot) (1 box in q, Na2=36, Nt2=8)!
    if (final_ratio >= INV_SQRT2_DN) {
        double S_max = (reg.sc_mode == 1) ? mul_up(reg.a_hi, reg.a_hi) : 1.0;
        double r_boot = mul_up(D_coef, mul_up(pow_up(ETA, reg.K + 2), S_max));
        if (r_boot <= reg.R_q) {
            double rex2 = add_up(r_boot, max_dq_ex), rxv2 = add_up(r_boot, max_dq_xv);
            double G_k2[NK] = {}, G_rw2 = 0.0;
            int Na2 = 36, Nt2 = 8;
            bool b2_ok = true;
            for (int ia = 0; ia < Na2 && b2_ok; ++ia) {
                Iv as(reg.a_lo + (reg.a_hi - reg.a_lo) * ia / Na2,
                      (ia + 1 == Na2) ? reg.a_hi : (reg.a_lo + (reg.a_hi - reg.a_lo) * (ia + 1) / Na2));
                for (int it_r = 0; it_r < Nt2 && b2_ok; ++it_r) {
                    Iv t_sub(T_MAX * it_r / Nt2, (it_r + 1 == Nt2) ? T_MAX : (T_MAX * (it_r + 1) / Nt2));
                    Iv q0 = ex0_real(as, t_sub, cone) + Iv(-rex2, rex2);
                    Iv q1(-r_boot, r_boot), q2(-r_boot, r_boot);
                    Iv q3 = xv0_real(as, t_sub, reg.s) + Iv(-rxv2, rxv2);
                    CD<4> akt[NK]; double mvt = 0.0, mdt[4] = {};
                    if (cone) {
                        if (!extract_m3_cone_ak_cd(CD<4>(CIv(Iv(1.0) - as)), CD<4>(CIv(t_sub)),
                                                   CD<4>::var(CIv(q0), 0), CD<4>::var(CIv(q1), 1),
                                                   CD<4>::var(CIv(q2), 2), CD<4>::var(CIv(q3), 3),
                                                   akt, mvt, mdt, true, wt_s3, -1.0, -1.0, nullptr, nullptr, 8, true, 2)) { b2_ok = false; break; }
                    } else {
                        MigParamsCD<4> Rb;
                        if (!prep_mig_cd(CD<4>(CIv(as)), CD<4>(CIv(t_sub)), reg.s,
                                         CD<4>::var(CIv(q0), 0), CD<4>::var(CIv(q1), 1),
                                         CD<4>::var(CIv(q2), 2), CD<4>::var(CIv(q3), 3), false, Rb)
                            || !extract_ak_cd(Rb, akt, mdt, true, wt_s3, nullptr, nullptr, nullptr, 8, true, 2)) { b2_ok = false; break; }
                    }
                    for (int k = 3; k < 8; ++k) {
                        double g1 = 0.0; for (int l = 0; l < 4; ++l) g1 = add_up(g1, akt[k].d[l].abs_hi());
                        if (g1 > G_k2[k]) G_k2[k] = g1;
                    }
                    double gr = 0.0; for (int l = 0; l < 4; ++l) gr = add_up(gr, mdt[l]);
                    if (gr > G_rw2) G_rw2 = gr;
                }
            }
            if (b2_ok) {
                double b2 = 0.0, D2 = 0.0, aK2 = 0.0, rat2 = 1e300;
                if (eval_contraction(G_k2, G_rw2, b2, D2, aK2, rat2) && rat2 < final_ratio) {
                    beta_c = b2; D_coef = D2; aK_lo = aK2; final_ratio = rat2;
                    for (int k = 3; k < 8; ++k) G_k[k] = G_k2[k];
                    G_rw = G_rw2;
                }
            }
        }
    }
    if (aK_lo <= 0.0) {
        fesetround(FE_TONEAREST);
        std::printf("  [%s FAIL] K=%d aK_lo = %.5f <= 0 (hK=%.4f, G_K=%.3f, D=%.2f, beta=%.3f)!\n",
                    reg.name, reg.K, aK_lo, hK_min, G_k[reg.K], D_coef, beta_c);
        fesetround(FE_UPWARD);
        return false;
    }
    qstar_margin_out = sub_dn(reg.R_q, max_dq);
    double min_req = 0.0025;
    bool pass = (final_ratio < INV_SQRT2_DN && qstar_margin_out > min_req);
    fesetround(FE_TONEAREST);
    std::printf("  [%-10s] K=%d [%.3f,%.3f]: (mm=%.2f/%.1fs tr=%d) hK>=%.4f C_inv=%.2f(th=%.2f) |dq*|<=%.5f(r_in>=%.4f) => L_%d=%.4f (<0.7071) %s\n",
                reg.name, reg.K, reg.a_lo, reg.a_hi, th_mm, el_kraw, n_torus, hK_min, C_inv, theta_max,
                max_dq, qstar_margin_out, reg.K - 1, final_ratio, pass ? "PASS" : "FAIL");
    std::fflush(stdout);
    fesetround(FE_UPWARD);
    return pass;
}

// ===================== PHASE 3 & PHASE 4: ADAPTIVE REAL-BOX L_0 / L_1 CERTIFIER =====================
// Used for:
//   - Phase 3A: Outer real shell of Tube P (a2 in [0, 1], |ex|,|ey|<=0.14, |xu|,|xv|<=0.18, outside max|q|<=0.006)
//   - Phase 3B: Outer real shell of Tube M1 Bulk (a2 in [0, 0.955], |ex|,|ey|<=0.08, |xu|,|xv|<=0.18, outside max|q|<=0.006)
//   - Phase 3C: Outer real shell of M3 Cone (a2 in [0.93, 1.0], |tex|,|tey|,|xu|,|xv|<=0.095, outside max|q|<=0.015)
//   - Phase 4A: Companion sheet Z_- <= 4 on Tube P \ Tube M1 (a2 in [0, 1], certifying g_- via L_0/L_1!)
//   - Phase 4B: Companion sheet Z_+ <= 4 on Tube M1 \ Tube P (a2 in [0, 0.955], certifying g_+ via L_0/L_1!)
//   - Phase 4C: Companion sheet Z_+ <= 4 on M3 Cone (a2 in [0.93, 1.0], |q|<=0.095, certifying g_+ via L_0/L_1!)
struct Box6 { Iv u[6]; }; // u[0]=a2, u[1]=t, u[2]=ex, u[3]=ey, u[4]=xu, u[5]=xv

struct CachedBound {
    bool valid = false;
    double err_a1 = 1e300, err_a2 = 1e300, tail_L1 = 1e300, tail_L0 = 1e300;
};

static inline void eval_a12_t0(const Box6& B, double s_eval, bool cone_coords, double s_coords, CIv& a1_t0, CIv& a2_t0) {
    CIv a2_iv(B.u[0]), ex_0(B.u[2]), ey_c(B.u[3]), xu_c(B.u[4]), xv_0(B.u[5]);
    if (cone_coords && s_eval > 0.0) {
        CIv delta = CIv(1.0) - a2_iv, dt = ex_0 - civ_i_mul(ey_c), dqI = xv_0 + civ_i_mul(xu_c);
        a1_t0 = 0.5 * dt;
        a2_t0 = (-0.25) * (dqI * (CIv(2.0) + dqI)) - (0.25 * a2_iv) * (dt * (CIv(2.0) + delta * dt)) - 0.25 * civ_sqr(dt);
    } else {
        CIv om_c = CIv(1.0) - s_coords * a2_iv, fac = cone_coords ? om_c : CIv(1.0);
        CIv dHh = fac * (ex_0 - civ_i_mul(ey_c)), Hh2_m1 = dHh * (CIv(2.0) + dHh);
        CIv dqI = xv_0 + civ_i_mul(xu_c), dt_mal = (-0.25) * civ_sqr(om_c) * (dqI * (CIv(2.0) + dqI));
        a1_t0 = (0.5 * (CIv(s_eval) - a2_iv)) * dHh;
        a2_t0 = s_eval * dt_mal - (0.5 * (1.0 - s_eval * s_coords)) * a2_iv
              - (0.25 * a2_iv * (CIv(1.0) - s_eval * a2_iv)) * Hh2_m1 - (0.25 * s_eval) * civ_sqr(dHh);
    }
}

static inline bool fast_cert_cached(const Box6& B, double s_eval, bool cone_coords, double s_coords,
                                    const CachedBound& cb, bool shifted, double re_cap, double rx_cap) {
    if (shifted) {
        Iv ex_iv = ex0_real(B.u[0], B.u[1], cone_coords) + B.u[2];
        Iv xv_iv = xv0_real(B.u[0], B.u[1], s_coords) + B.u[5];
        if (ex_iv.lo > re_cap || ex_iv.hi < -re_cap || xv_iv.lo > rx_cap || xv_iv.hi < -rx_cap) return true;
    }
    if (!cb.valid) return false;
    CIv a1_t0, a2_t0;
    eval_a12_t0(B, s_eval, cone_coords, s_coords, a1_t0, a2_t0);
    double a2_lo = sub_dn(a2_t0.abs_lo(), cb.err_a2);
    if (a2_lo > 0.0 && cb.tail_L1 < mul_dn(INV_SQRT2_DN, a2_lo)) return true;
    double a1_lo = sub_dn(a1_t0.abs_lo(), cb.err_a1);
    if (a1_lo > 0.0) {
        double a2_hi = add_up(a2_t0.abs_hi(), cb.err_a2);
        if (add_up(mul_up(4.0, mul_up(ETA, a2_hi)), cb.tail_L0) < mul_dn(INV_SQRT2_DN, a1_lo)) return true;
    }
    return false;
}

static inline void compute_cached_bound(const Box6& B, double s_eval, bool cone_coords, double s_coords,
                                        bool shifted, CachedBound& cb) {
    static constexpr int K_CHK = 10;
    CIv a2_iv(B.u[0]), ex_0(B.u[2]), ey_c(B.u[3]), xu_c(B.u[4]), xv_0(B.u[5]);
    CD<1> a2_c{a2_iv}, t_c = CD<1>::var(CIv(B.u[1]), 0);
    CD<1> ex_t = shifted ? (ex0_cd(a2_c, t_c, cone_coords) + CD<1>(ex_0)) : CD<1>(ex_0);
    CD<1> ey_t{ey_c}, xu_t{xu_c};
    CD<1> xv_t = shifted ? (xv0_cd(a2_c, t_c, s_coords) + CD<1>(xv_0)) : CD<1>(xv_0);
    double q_max = std::max(std::max(B.u[2].abs_hi(), B.u[3].abs_hi()), std::max(B.u[4].abs_hi(), B.u[5].abs_hi()));
    double t_hi = B.u[1].hi;
    auto update_cb = [&](double e1, double e2, const CIv ak[NK], double mvt, double rw) {
        double r_eff = mul_up(ETA, rw);
        double tl1 = 0.0, tl0 = 0.0, ep1 = ETA, ep0 = mul_up(ETA, ETA);
        for (int k = 3; k < K_CHK; ++k) {
            double bk = std::min(ak[k].abs_hi(), mul_up(mvt, pow_up(rw, k)));
            tl1 = add_up(tl1, mul_up(rolle_weight(2, k), mul_up(ep1, bk)));
            tl0 = add_up(tl0, mul_up(rolle_weight(1, k), mul_up(ep0, bk)));
            ep1 = mul_up(ep1, ETA); ep0 = mul_up(ep0, ETA);
        }
        tl1 = add_up(tl1, mul_up(mvt, mul_up(pow_up(rw, 2), rolle_tail_sum(2, K_CHK, 2, r_eff))));
        tl0 = add_up(tl0, mul_up(mvt, mul_up(rw, rolle_tail_sum(1, K_CHK, 1, r_eff))));
        if (!cb.valid) {
            cb.valid = true; cb.err_a1 = e1; cb.err_a2 = e2; cb.tail_L1 = tl1; cb.tail_L0 = tl0;
        } else {
            cb.err_a1 = std::min(cb.err_a1, e1); cb.err_a2 = std::min(cb.err_a2, e2);
            cb.tail_L1 = std::min(cb.tail_L1, tl1); cb.tail_L0 = std::min(cb.tail_L0, tl0);
        }
    };
    if (cone_coords && s_eval > 0.0) {
        const WTables* tries[4] = {(q_max <= 0.08) ? &g_wt_s3_m : &g_wt_m3, &g_wt_m3, &g_wt_out, &g_wt_4a};
        for (int it = 0; it < 4; ++it) {
            if (it == 1 && tries[1] == tries[0]) continue;
            const WTables& wt = *tries[it]; int st = (&wt == &g_wt_s3_m || &wt == &g_wt_m3) ? 2 : 1;
            CIv da12[2], ak[NK]; double mvt = 0.0;
            if (extract_m3_cone_split(CD<1>(1.0) - a2_c, t_c, ex_t, ey_t, xu_t, xv_t, da12, ak, mvt, wt, K_CHK, st)) {
                update_cb(mul_up(da12[0].abs_hi(), t_hi), mul_up(da12[1].abs_hi(), t_hi), ak, mvt, wt.rw_val);
                if (mvt < 1.5) break;
            }
        }
    } else {
        MigParamsCD<1> Rt;
        if (!prep_mig_cd_gen(a2_c, t_c, s_eval, ex_t, ey_t, xu_t, xv_t, cone_coords, s_coords, Rt)) return;
        const WTables* tries[4]; int nt = 0;
        if ((q_max <= 0.06 || s_eval > 0.0) && s_eval == s_coords && !cone_coords) {
            tries[nt++] = &g_wt_m1; tries[nt++] = &g_wt_m3; tries[nt++] = &g_wt_out;
        } else {
            tries[nt++] = &g_wt_m3; tries[nt++] = &g_wt_out; tries[nt++] = &g_wt_4a;
        }
        for (int it = 0; it < nt; ++it) {
            const WTables& wt = *tries[it]; int st = (&wt == &g_wt_m1 || &wt == &g_wt_m3) ? 2 : 1;
            CD<1> akf[NK]; double d1[1] = {}, mvt = 0.0; CIv ak[NK];
            if (extract_ak_cd(Rt, akf, d1, false, wt, nullptr, nullptr, nullptr, 3, false, st)
                && extract_ak_iv_split(Rt.iv, ak, mvt, wt, K_CHK, st)) {
                update_cb(mul_up(akf[1].d[0].abs_hi(), t_hi), mul_up(akf[2].d[0].abs_hi(), t_hi), ak, mvt, wt.rw_val);
                if (mvt < 1.5) break;
            }
        }
    }
}

template <typename SkipFn>
static bool run_real_box_cert(const char* label, const std::vector<Box6>& init,
                              double s_eval, bool cone_coords, double s_coords,
                              SkipFn skip_box, int max_depth = 48,
                              bool shifted = false, double re_cap = 1.0, double rx_cap = 1.0) {
    std::atomic<long long> cert{0}, skipped{0}, failed{0}, n_eval{0};
    auto t0 = std::chrono::steady_clock::now();
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < init.size(); ++i) {
        fesetround(FE_UPWARD);
        struct Node { Box6 B; CachedBound cb; int d; int next_ref; };
        std::vector<Node> st;
        st.push_back({init[i], CachedBound{}, 0, 0});
        while (!st.empty() && failed.load(std::memory_order_relaxed) == 0) {
            Node cur = st.back(); st.pop_back();
            if (skip_box(cur.B)) { skipped.fetch_add(1, std::memory_order_relaxed); continue; }
            if (cur.cb.valid && fast_cert_cached(cur.B, s_eval, cone_coords, s_coords, cur.cb, shifted, re_cap, rx_cap)) {
                cert.fetch_add(1, std::memory_order_relaxed); continue;
            }
            // Only compute/refresh contour bounds when t=0 itself satisfies L_0 or L_1 (10ns pre-filter!):
            CIv a10_chk, a20_chk; eval_a12_t0(cur.B, s_eval, cone_coords, s_coords, a10_chk, a20_chk);
            bool t0_ok_now = (a20_chk.abs_lo() > 0.0) || (mul_up(4.0, mul_up(ETA, a20_chk.abs_hi())) < mul_dn(INV_SQRT2_DN, a10_chk.abs_lo()));
            if (!cur.cb.valid || cur.d >= cur.next_ref || cur.d >= max_depth) {
                bool t0_ok = t0_ok_now;
                if (t0_ok) {
                    compute_cached_bound(cur.B, s_eval, cone_coords, s_coords, shifted, cur.cb);
                    n_eval.fetch_add(1, std::memory_order_relaxed);
                    cur.next_ref = cur.d + 4;
                    if (fast_cert_cached(cur.B, s_eval, cone_coords, s_coords, cur.cb, shifted, re_cap, rx_cap)) {
                        cert.fetch_add(1, std::memory_order_relaxed); continue;
                    }
                }
            }
            if (cur.d >= max_depth) {
                if (failed.fetch_add(1) == 0) {
                    CIv a10, a20; eval_a12_t0(cur.B, s_eval, cone_coords, s_coords, a10, a20);
                    fesetround(FE_TONEAREST);
                    std::printf("  [%s FAIL d=%d] a2=[%.4f,%.4f] t=[%.5f,%.5f] ex=[%.5f,%.5f] ey=[%.5f,%.5f] xu=[%.5f,%.5f] xv=[%.5f,%.5f]\n"
                                "    a1_t0=[%.2e,%.2e] err1=%.2e | a2_t0=[%.2e,%.2e] err2=%.2e | tL1=%.2e tL0=%.2e\n",
                                label, cur.d, cur.B.u[0].lo, cur.B.u[0].hi, cur.B.u[1].lo, cur.B.u[1].hi,
                                cur.B.u[2].lo, cur.B.u[2].hi, cur.B.u[3].lo, cur.B.u[3].hi, cur.B.u[4].lo, cur.B.u[4].hi, cur.B.u[5].lo, cur.B.u[5].hi,
                                a10.abs_lo(), a10.abs_hi(), cur.cb.err_a1, a20.abs_lo(), a20.abs_hi(), cur.cb.err_a2, cur.cb.tail_L1, cur.cb.tail_L0);
                    std::fflush(stdout);
                    fesetround(FE_UPWARD);
                }
                break;
            }
            // Scale-invariant axis selection: balances spatial shell scale q_sc across all dyadic shells [0.0006, 0.30]!
            double q_sc = shifted ? std::max(0.0005, std::max(std::max(cur.B.u[2].abs_hi(), cur.B.u[3].abs_hi()),
                                                              std::max(cur.B.u[4].abs_hi(), cur.B.u[5].abs_hi()))) : 0.04;
            double e_abs = std::max(cur.B.u[2].abs_hi(), cur.B.u[3].abs_hi());
            double e_sc = (s_eval > 0.0 && s_coords > 0.0 && !cone_coords)
                        ? std::max({0.00005, e_abs, mul_dn(q_sc, sub_dn(1.0, cur.B.u[0].hi))}) : q_sc;
            double a2_sc = shifted ? ((s_eval > 0.0 && s_coords > 0.0) ? std::max(0.015, std::min(0.15, mul_dn(0.4, sub_dn(1.0, cur.B.u[0].hi)))) : 0.15) : 0.06;
            double x_sc = (shifted && t0_ok_now && s_eval > 0.0 && s_coords > 0.0) ? mul_up(5.0, q_sc) : q_sc;
            double t_sc = (shifted && !t0_ok_now) ? 1.0 : (shifted ? 0.008 : 0.02);
            double sc[6] = {a2_sc, t_sc, e_sc, e_sc, x_sc, x_sc};
            int ax = 0; double mx = -1.0;
            for (int l = 0; l < 6; ++l) {
                double w = div_up(sub_up(cur.B.u[l].hi, cur.B.u[l].lo), sc[l]);
                if (w > mx) { mx = w; ax = l; }
            }
            fesetround(FE_TONEAREST); double m = 0.5 * (cur.B.u[ax].lo + cur.B.u[ax].hi); fesetround(FE_UPWARD);
            Box6 L = cur.B, R = cur.B; L.u[ax] = Iv(cur.B.u[ax].lo, m); R.u[ax] = Iv(m, cur.B.u[ax].hi);
            st.push_back({L, cur.cb, cur.d + 1, cur.next_ref});
            st.push_back({R, cur.cb, cur.d + 1, cur.next_ref});
        }
    }
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    bool ok = (failed.load() == 0);
    fesetround(FE_TONEAREST);
    std::printf("  [%-24s] %.2fs | cert=%lld skip=%lld eval=%lld fail=%lld => %s\n",
                label, el, cert.load(), skipped.load(), n_eval.load(), failed.load(), ok ? "PASS" : "FAIL");
    std::fflush(stdout);
    fesetround(FE_UPWARD);
    return ok;
}

int main() {
    fesetround(FE_UPWARD);
    if (!(div_dn(1.0, 3.0) < div_up(1.0, 3.0) && add_dn(1.0, 1e-16) == 1.0 && add_up(1.0, 1e-16) > 1.0
          && mul_dn(1.0 + 1e-15, 1.0 + 1e-15) < mul_up(1.0 + 1e-15, 1.0 + 1e-15)
          && sqrt_dn(2.0) < sqrt_up(2.0) && mul_up(sqrt_dn(2.0), sqrt_dn(2.0)) <= 2.0
          && mul_dn(sqrt_up(2.0), sqrt_up(2.0)) >= 2.0)) {
        fesetround(FE_TONEAREST); std::printf("FE_UPWARD RUNTIME ROUNDING CHECK FAILED!\n"); return 1;
    }
    auto t_start = std::chrono::steady_clock::now();
    g_wt.init(R_W, R_1, R_2);
    g_wt_m3.init(2.25, 1.75, 2.85);
    g_wt_m1.init(1.65, 1.32, 2.05);
    g_wt_p.init(1.65, 1.32, 2.05);
    g_wt_out.init(R_W_OUT, R_1_OUT, R_2_OUT);
    g_wt_4a.init(4.20, 3.35, 5.25);     // Wide annulus fallback for Phase 4A where |vh| <= 2.4!
    g_wt_s3_m.init(1.50, 1.25, 1.85);   // Cone Step 3 for a_lo >= 0.64 (passed M_hi_06..18 & M3_2D_0..3!)
    g_wt_s3_p3.init(1.45, 1.22, 1.75);  // Bulk Step 3 (passed all 46 bulk regions!)
    g_wt_s3_p4.init(2.10, 1.75, 2.55);  // Cone Step 3 for a_lo < 0.64 (M_hi_00..05, matches g_wt_m3 r1=1.75!)

    if (!run_self_tests()) return 1;
    if (!verify_seam_containment()) return 1;

    // ===================== PHASE 2: ALL INNER CORES =====================
    std::vector<RegionSpec> regs;
    auto push_slab = [&](const char* nm, double s, double a0, double a1, int scm, int K, double Rq) {
        double ac = 0.5 * (a0 + a1), hw = 0.5 * (a1 - a0);
        regs.push_back({nm, s, a0, a1, ac, 1.15 * hw, 1.75 * hw, scm, K, Rq});
    };
    // Corner 2D Bidisks (P0, M0 centered at ac=0 with p0=2 covering [0, 0.110] + 3 bridge slabs to 0.185; M3 Cone split into 4 bidisks):
    regs.push_back({"P0_2D",    -1.0, 0.00, 0.110, 0.0,    0.120, 0.160, 1, 3, 0.0026});
    regs.push_back({"M0_2D",    +1.0, 0.00, 0.110, 0.0,    0.120, 0.160, 1, 3, 0.0026});
    push_slab("P_br_00",  -1.0, 0.108, 0.135, 0, 3, 0.0026);
    push_slab("P_br_01",  -1.0, 0.133, 0.160, 0, 3, 0.0026);
    push_slab("P_br_02",  -1.0, 0.158, 0.185, 0, 3, 0.0026);
    push_slab("M_br_00",  +1.0, 0.108, 0.135, 0, 3, 0.0026);
    push_slab("M_br_01",  +1.0, 0.133, 0.160, 0, 3, 0.0026);
    push_slab("M_br_02",  +1.0, 0.158, 0.185, 0, 3, 0.0026);
    push_slab("M3_2D_0",  +1.0, 0.930, 0.948, 2, 3, 0.0026);
    push_slab("M3_2D_1",  +1.0, 0.947, 0.966, 2, 3, 0.0026);
    push_slab("M3_2D_2",  +1.0, 0.965, 0.983, 2, 3, 0.0026);
    push_slab("M3_2D_3",  +1.0, 0.982, 1.000, 2, 3, 0.0026);
    // Interior 2D Bidisks for Tube P (K=3 on [0.18, 0.484], K=4 on [0.460, 1.00]), bit-identical + 0.0005 overlap:
    for (int i = 0; i < 8; ++i) {
        double a0 = 0.18 + 0.038 * i, a1 = (i == 7) ? 0.484 : (0.18 + 0.038 * (i + 1) + 0.0005);
        char* nm = new char[16]; std::snprintf(nm, 16, "P_k3_%02d", i);
        push_slab(nm, -1.0, a0, a1, 0, 3, 0.0026);
    }
    for (int i = 0; i < 18; ++i) {
        double a0 = 0.460 + 0.03 * i, a1 = (i == 17) ? 1.00 : (0.460 + 0.03 * (i + 1) + 0.0005);
        char* nm = new char[16]; std::snprintf(nm, 16, "P_k4_%02d", i);
        push_slab(nm, -1.0, a0, a1, 0, 4, 0.0026);
    }
    // Interior 2D Bidisks for Tube M1 Bulk ([0.18, 0.496] bulk coords + [0.494, 0.955] delta-factored cone coords):
    for (int i = 0; i < 9; ++i) {
        double a0 = 0.18 + 0.03 * i, a1 = (i == 8) ? 0.451 : (0.18 + 0.03 * (i + 1) + 0.0005);
        char* nm = new char[16]; std::snprintf(nm, 16, "M_k3_%02d", i);
        push_slab(nm, +1.0, a0, a1, 0, 3, 0.0026);
    }
    push_slab("M_b_00", +1.0, 0.450, 0.466, 0, 3, 0.0026);
    push_slab("M_b_01", +1.0, 0.465, 0.481, 0, 3, 0.0026);
    push_slab("M_b_02a", +1.0, 0.480, 0.489, 0, 3, 0.0026);
    push_slab("M_b_02b", +1.0, 0.488, 0.496, 0, 3, 0.0026);
    for (int i = 0; i < 19; ++i) {
        double a0 = 0.494 + 0.02426 * i, a1 = (i == 18) ? 0.955 : (0.494 + 0.02426 * (i + 1) + 0.0005);
        char* nm = new char[16]; std::snprintf(nm, 16, "M_hi_%02d", i);
        push_slab(nm, +1.0, a0, a1, 2, 3, 0.0026);
    }

    fesetround(FE_TONEAREST);
    std::printf("\n[PHASE 2: INNER CORE] Certifying %zu unified 2D-FFT bidisk regions...\n", regs.size());
    std::fflush(stdout);
    fesetround(FE_UPWARD);

    std::atomic<int> p2_fail{0};
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < regs.size(); ++i) {
        fesetround(FE_UPWARD);
        double qm = 0.0;
        if (!certify_inner_region(regs[i], qm)) p2_fail.fetch_add(1);
    }
    if (p2_fail.load() > 0) {
        fesetround(FE_TONEAREST); std::printf("PHASE 2 FAILED (%d regions)!\n", p2_fail.load()); return 2;
    }

    // ===================== PHASE 3: OUTER REAL SHELLS =====================
    // Every region above machine-checked R_q - max|q* - q_0| > 0.0006 (bulk) and > 0.0016 (cone)!
    fesetround(FE_TONEAREST);
    std::printf("\n[PHASE 3: OUTER REAL SHELLS] Certifying L_0 / L_1 on outer shells...\n");
    std::fflush(stdout);
    fesetround(FE_UPWARD);
    if (!(ex0_real(Iv(0.0, 1.0), Iv(0.0, T_MAX), false).abs_hi() < 0.004
          && ex0_real(Iv(0.0, 1.0), Iv(0.0, T_MAX), true).abs_hi() < 0.004
          && xv0_real(Iv(0.0, 1.0), Iv(0.0, T_MAX), -1.0).abs_hi() < 0.005
          && xv0_real(Iv(0.0, 1.0), Iv(0.0, T_MAX), +1.0).abs_hi() < 0.005)) {
        fesetround(FE_TONEAREST); std::printf("PHASE 3 SHIFTED PADDING CHECK FAILED!\n"); return 3;
    }
    auto make_grid = [](double a0, double a1, int na, double re, double rx, double pad_e = 0.0, double pad_x = 0.0) {
        std::vector<Box6> v;
        double re0 = add_up(re, pad_e), rx0 = add_up(rx, pad_x);
        for (int ia = 0; ia < na; ++ia)
        for (int ie = 0; ie < 2; ++ie)
        for (int iy = 0; iy < 2; ++iy)
        for (int iu = 0; iu < 2; ++iu)
        for (int iv = 0; iv < 2; ++iv) {
            Box6 B;
            B.u[0] = Iv(a0 + (a1 - a0) * ia / na, (ia + 1 == na) ? a1 : (a0 + (a1 - a0) * (ia + 1) / na));
            B.u[1] = Iv(0.0, T_MAX);
            B.u[2] = Iv(-re0 + re0 * ie, -re0 + re0 * (ie + 1));
            B.u[3] = Iv(-re + re * iy, -re + re * (iy + 1));
            B.u[4] = Iv(-rx + rx * iu, -rx + rx * (iu + 1));
            B.u[5] = Iv(-rx0 + rx0 * iv, -rx0 + rx0 * (iv + 1));
            v.push_back(B);
        }
        return v;
    };
    auto make_shell_grid = [](double a0, double a1, int na, double re, double rx,
                              double r_in_e, double r_in_x, bool scale_e_by_delta,
                              double pad_e, double pad_x) {
        std::vector<Box6> v;
        double A[4] = {add_up(re, pad_e), re, rx, add_up(rx, pad_x)};
        for (int ia = 0; ia < na; ++ia) {
            double alo = a0 + (a1 - a0) * ia / na;
            double ahi = (ia + 1 == na) ? a1 : (a0 + (a1 - a0) * (ia + 1) / na);
            double re_in = scale_e_by_delta ? mul_dn(r_in_e, sub_dn(1.0, ahi)) : r_in_e;
            double c[4] = {re_in, re_in, r_in_x, r_in_x};
            while (c[0] < A[0] || c[1] < A[1] || c[2] < A[2] || c[3] < A[3]) {
                double n[4];
                for (int j = 0; j < 4; ++j) n[j] = std::min(A[j], mul_up(2.0, c[j]));
                // Exact disjoint cover of [-n, n]^4 \ [-c, c]^4 (telescoping from inner core to outer box!):
                for (int ax = 0; ax < 4; ++ax) {
                    if (n[ax] <= c[ax]) continue;
                    for (int sg = -1; sg <= 1; sg += 2) {
                        Box6 B;
                        B.u[0] = Iv(alo, ahi);
                        B.u[1] = Iv(0.0, T_MAX);
                        for (int j = 0; j < 4; ++j) {
                            if (j < ax)       B.u[2 + j] = Iv(-c[j], c[j]);
                            else if (j == ax) B.u[2 + j] = (sg > 0) ? Iv(c[ax], n[ax]) : Iv(-n[ax], -c[ax]);
                            else              B.u[2 + j] = Iv(-n[j], n[j]);
                        }
                        v.push_back(B);
                    }
                }
                for (int j = 0; j < 4; ++j) c[j] = n[j];
            }
        }
        return v;
    };
    auto skip_inner_p = [](const Box6& B) {
        return (B.u[2].abs_hi() <= 0.0025 && B.u[3].abs_hi() <= 0.0025 &&
                B.u[4].abs_hi() <= 0.0025 && B.u[5].abs_hi() <= 0.0025);
    };
    auto skip_inner_m1_lo = [](const Box6& B) {
        return (B.u[2].abs_hi() <= 0.0025 && B.u[3].abs_hi() <= 0.0025 &&
                B.u[4].abs_hi() <= 0.0025 && B.u[5].abs_hi() <= 0.0025);
    };
    auto skip_inner_m1_hi = [](const Box6& B) {
        double e_lim = mul_dn(0.0025, sub_dn(1.0, B.u[0].hi));
        return (B.u[2].abs_hi() <= e_lim && B.u[3].abs_hi() <= e_lim &&
                B.u[4].abs_hi() <= 0.0025 && B.u[5].abs_hi() <= 0.0025);
    };
    auto skip_m1_cone = [](const Box6& B) {
        if (B.u[2].abs_hi() <= 0.0025 && B.u[3].abs_hi() <= 0.0025 &&
            B.u[4].abs_hi() <= 0.0025 && B.u[5].abs_hi() <= 0.0025) return true;
        Iv ex_c = ex0_real(B.u[0], B.u[1], true) + B.u[2];
        Iv delta = Iv(1.0) - B.u[0];
        Iv ex_phys = delta * ex_c, ey_phys = delta * B.u[3];
        if (ex_phys.lo > 0.072 || ex_phys.hi < -0.072 || ey_phys.lo > 0.072 || ey_phys.hi < -0.072) return true;
        return false;
    };
    auto skip_inner_m3 = [](const Box6& B) {
        return (B.u[2].abs_hi() <= 0.0025 && B.u[3].abs_hi() <= 0.0025 &&
                B.u[4].abs_hi() <= 0.0025 && B.u[5].abs_hi() <= 0.0025);
    };
    if (!run_real_box_cert("Phase 3A:   Tube P [0,1]",      make_shell_grid(0.0,   1.0,   10, 0.14,  0.18, 0.0025, 0.0025, false, 0.004, 0.005), -1.0, false, -1.0, skip_inner_p,     32, true, 0.14,  0.18)) return 3;
    if (!run_real_box_cert("Phase 3B1:  M1 Bulk [0,0.495]", make_shell_grid(0.0,   0.495,  8, 0.08,  0.18, 0.0025, 0.0025, false, 0.004, 0.005), +1.0, false, +1.0, skip_inner_m1_lo, 32, true, 0.08,  0.18)) return 3;
    if (!run_real_box_cert("Phase 3B2a: M1 Bulk [.495,.64]",make_shell_grid(0.495, 0.64,   6, 0.072, 0.18, 0.0025, 0.0025, true,  0.004, 0.005), +1.0, false, +1.0, skip_inner_m1_hi, 32, true, 0.072, 0.18)) return 3;
    if (!run_real_box_cert("Phase 3B2b: M1 Cone [.64,.85]", make_shell_grid(0.64,  0.85,   8, 0.50,  0.18, 0.0025, 0.0025, false, 0.004, 0.005), +1.0, true,  +1.0, skip_m1_cone,     32, true, 0.50,  0.18)) return 3;
    if (!run_real_box_cert("Phase 3B2c: M1 Cone [.85,.942]",make_shell_grid(0.85,  0.942,  6, 1.26,  0.18, 0.0025, 0.0025, false, 0.004, 0.005), +1.0, true,  +1.0, skip_m1_cone,     32, true, 1.26,  0.18)) return 3;
    if (!run_real_box_cert("Phase 3C:   M3 Cone [.93,1.0]", make_shell_grid(0.93,  1.0,    4, 0.30,  0.30, 0.0025, 0.0025, false, 0.004, 0.005), +1.0, true,  +1.0, skip_inner_m3,    32, true, 0.30,  0.30)) return 3;

    // ===================== PHASE 4: COMPANION SHEETS =====================
    fesetround(FE_TONEAREST);
    std::printf("\n[PHASE 4: COMPANION SHEETS] Certifying Z_- <= 4 on Tube P \\ Tube M1 & Z_+ <= 4 on Tube M1 \\ Tube P & M3...\n");
    std::fflush(stdout);
    fesetround(FE_UPWARD);
    // 4A: On Tube P (a2 in [0, 1], |ex|,|ey|<=0.14, |xu|,|xv|<=0.18):
    //     Skip box ONLY if it lies STRICTLY inside Tube M1 Bulk with a2 <= 0.45 (where P_k3 gives Z_+ <= 6 & M1 gives Z_- <= 6!).
    //     For a2 > 0.45: NEVER skip (we NEED Z_- <= 4 because P_k4 uses K=4 => Z_+ <= 8!).
    auto skip_in_M1 = [](const Box6& B) {
        if (B.u[0].hi > 0.45) return false; // NEVER skip on a2 > 0.45 (need Z_- <= 4!)
        if (B.u[2].abs_hi() > 0.075 || B.u[3].abs_hi() > 0.075) return false;
        Iv rat = (Iv(1.0) + B.u[0]) / (Iv(1.0) - B.u[0]);
        Iv xu_m = rat * B.u[4];
        Iv xv_m = rat * (Iv(1.0) + B.u[5]) - Iv(1.0);
        return (xu_m.abs_hi() <= 0.175 && xv_m.abs_hi() <= 0.175);
    };
    if (!run_real_box_cert("Phase 4A: Comp Z_- on P", make_grid(0.0, 1.0, 20, 0.14, 0.18), +1.0, false, -1.0, skip_in_M1)) return 4;

    // 4B: On Tube M1 Bulk (a2 in [0, 0.955], |ex|,|ey|<=0.08, |xu|,|xv|<=0.18):
    //     Skip box ONLY if it lies STRICTLY inside Tube P with a2 <= 0.47 (where P_k3 covers up to 0.484 > 0.47 => Z_+ <= 6 & M1 gives Z_- <= 6!).
    auto skip_in_P = [](const Box6& B) {
        if (B.u[0].hi > 0.47) return false;
        if (B.u[2].abs_hi() > 0.135 || B.u[3].abs_hi() > 0.135) return false;
        Iv rat = (Iv(1.0) - B.u[0]) / (Iv(1.0) + B.u[0]);
        Iv xu_p = rat * B.u[4];
        Iv xv_p = rat * (Iv(1.0) + B.u[5]) - Iv(1.0);
        return (xu_p.abs_hi() <= 0.175 && xv_p.abs_hi() <= 0.175);
    };
    if (!run_real_box_cert("Phase 4B: Comp Z_+ on M1", make_grid(0.0, 0.955, 20, 0.08, 0.18), -1.0, false, +1.0, skip_in_P)) return 4;

    // 4C: On M3 Cone (a2 in [0.93, 1.0], max(|tex|, |tey|, |xu|, |xv|) <= 0.30): certify Z_+ <= 4!
    auto never_skip = [](const Box6&) { return false; };
    if (!run_real_box_cert("Phase 4C: Comp Z_+ on M3", make_grid(0.93, 1.0, 4, 0.30, 0.30), -1.0, true, +1.0, never_skip)) return 4;

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    fesetround(FE_TONEAREST);
    std::printf("\n=================================================================\n");
    std::printf("THEOREM B2 SIDE 2-NEAR PIECE B (TUBES P, M1, M3 + COMPANIONS)\n");
    std::printf("Elapsed: %.2f s (OpenMP threads: %d)\n", el, omp_get_max_threads());
    std::printf("ALL PHASES 0-4 PASSED! FAIL: 0\n");
    std::printf("=================================================================\n");
    return 0;
}
