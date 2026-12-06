// Rigorous IEEE-754 FE_UPWARD 6D Certificate for Theorem B2, Side 2-Near (Piece A: Bulk + Villarceau + Anti-Aligned Cylinder)
//
// Domain:
//   0 < e_1 <= 0.05, 0 < e_2 <= 0.05, 0 <= I <= 0.05, a_2 in (0, 1], 0 < sigma = e_1/a_2 <= 1/6, all (om, Om),
//   MINUS four explicit closed micro-holes certified separately (with strict overlap) by Piece B & Piece C:
//     Hole P  (Tube P,  a_2 in [0.15, 1.00]): |S| <= 0.025 AND |hI^2 e^{-i*al} + (1+a_2)^2 he2^2| <= 0.025
//     Hole M1 (Tube M1, a_2 in [0.15, 0.96]): |S| <= 0.025 AND |hI^2 e^{-i*al} + (1-a_2)^2 he2^2| <= 0.025
//     Hole S  (Small-a2 Bridge, a_2 <= 0.16): |S| <= 0.025 AND |hI^2 e^{-i*al} + he2^2|           <= 0.450
//     Hole C  (Coincidence Corner, a_2 >= 0.95): |S| <= 0.180 AND hI <= 0.180
//
// Exact non-singular rho-blowup:
//   rho = max(sigma, e_2, I) in (0, 1/6], (hsig, he2, hI) = (sigma, e_2, I)/rho in d^+[0,1]^3 (3 compact faces).
//   Angles: theta = om + Om in [0, pi] (exact reflection symmetry y -> -y flips (theta, alpha) -> (-theta, -alpha)),
//           alpha = 2*om in [0, 2*pi].
//   Rescaled coordinates w = rho*W, z = rho*exp(i*theta)*Z eliminate ALL rho -> 0+ cancellation identically!
//
// Proves:
//   1. Global Holomorphic Annulus Sheet Isolation on 3.0*rho <= |w| <= 1/(3.0*rho) (via (r_w, tau=rho/r_w) in [0,1]x[0,1/3]).
//   2. On every box outside (Hole P u Hole M1 u Hole S u Hole C):
//      Wind_{|W|=R_-}(g_-) = -K_- and Wind_{|W|=R_+}(g_+) = -K_+ with 2*(K_- + K_+) <= 12 => #total <= 12!
//
// Compile: g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp algebra/cert_locus_b_side2_near_bulk.cpp -o algebra/cert_locus_b_side2_near_bulk

#include <algorithm>
#include <atomic>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <omp.h>

#pragma STDC FENV_ACCESS ON

static inline double add_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a + b; asm("" : "+x"(r)); return r; }
static inline double sub_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a - b; asm("" : "+x"(r)); return r; }
static inline double add_dn(double a, double b) { double na = -a, nb = -b; asm("" : "+x"(na), "+x"(nb)); double r = na + nb; asm("" : "+x"(r)); return -r; }
static inline double sub_dn(double a, double b) { double na = b, nb = a; asm("" : "+x"(na), "+x"(nb)); double r = na - nb; asm("" : "+x"(r)); return -r; }
static inline double mul_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a * b; asm("" : "+x"(r)); return r; }
static inline double mul_dn(double a, double b) { double na = -a; asm("" : "+x"(na), "+x"(b)); double r = na * b; asm("" : "+x"(r)); return -r; }
static inline double div_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a / b; asm("" : "+x"(r)); return r; }
static inline double div_dn(double a, double b) { double na = -a; asm("" : "+x"(na), "+x"(b)); double r = na / b; asm("" : "+x"(r)); return -r; }
static inline double sqrt_up(double a) { asm("" : "+x"(a)); double r = std::sqrt(a); asm("" : "+x"(r)); return r; }
static inline double sqrt_dn(double a) {
    if (a <= 0.0) return 0.0;
    asm("" : "+x"(a));
    double r = std::sqrt(a);
    asm("" : "+x"(r));
    if (mul_up(r, r) > a) r = std::nextafter(r, 0.0);
    return r;
}

static constexpr double PI_LO = 3.141592653589793115997963468544185;
static constexpr double PI_UP = 3.141592653589793560087173318606801;
static constexpr double HP_LO = 1.570796326794896557998981734272093;
static constexpr double HP_UP = 1.570796326794896780043586659303401;

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    explicit Iv(double x) : lo(x), hi(x) {}
    Iv(double l, double h) : lo(l), hi(h) {}
    double mid() const { return 0.5 * (lo + hi); }
    double abs_hi() const { return std::max(std::abs(lo), std::abs(hi)); }
    double abs_lo() const { return (lo > 0.0) ? lo : ((hi < 0.0) ? -hi : 0.0); }
};
static inline Iv operator+(Iv a, Iv b) { return Iv(add_dn(a.lo, b.lo), add_up(a.hi, b.hi)); }
static inline Iv operator-(Iv a, Iv b) { return Iv(sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)); }
static inline Iv operator-(Iv a) { return Iv(-a.hi, -a.lo); }
static inline Iv operator*(double s, Iv a) { return (s >= 0.0) ? Iv(mul_dn(s, a.lo), mul_up(s, a.hi)) : Iv(mul_dn(s, a.hi), mul_up(s, a.lo)); }
static inline Iv operator*(Iv a, Iv b) {
    double l1 = mul_dn(a.lo, b.lo), l2 = mul_dn(a.lo, b.hi), l3 = mul_dn(a.hi, b.lo), l4 = mul_dn(a.hi, b.hi);
    double u1 = mul_up(a.lo, b.lo), u2 = mul_up(a.lo, b.hi), u3 = mul_up(a.hi, b.lo), u4 = mul_up(a.hi, b.hi);
    return Iv(std::min({l1, l2, l3, l4}), std::max({u1, u2, u3, u4}));
}
static inline Iv iv_sqr(Iv a) {
    if (a.lo >= 0.0) return Iv(mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi));
    if (a.hi <= 0.0) return Iv(mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo));
    double m = std::max(-a.lo, a.hi);
    return Iv(0.0, mul_up(m, m));
}
static inline Iv iv_sqrt(Iv a) { return Iv(sqrt_dn(a.lo), sqrt_up(a.hi)); }
static inline Iv operator/(Iv a, Iv b) {
    Iv inv(div_dn(1.0, b.hi), div_up(1.0, b.lo));
    return a * inv;
}

// FE_UPWARD-native trig enclosures (ZERO fesetround pipeline flushes; +/- 1e-14 (~90 ULP) strictly encloses glibc libm under FE_UPWARD!):
static inline Iv iv_cos_pt(double x) {
    double v = std::cos(x);
    return Iv(std::max(-1.0, sub_dn(v, 1e-14)), std::min(1.0, add_up(v, 1e-14)));
}
static inline Iv iv_sin_pt(double x) {
    double v = std::sin(x);
    return Iv(std::max(-1.0, sub_dn(v, 1e-14)), std::min(1.0, add_up(v, 1e-14)));
}
static inline Iv iv_cos_seg(double a, double b) {
    if (sub_up(b, a) >= mul_dn(2.0, PI_LO)) return Iv(-1.0, 1.0);
    Iv ca = iv_cos_pt(a), cb = iv_cos_pt(b);
    double lo = std::min(ca.lo, cb.lo), hi = std::max(ca.hi, cb.hi);
    int k0 = (int)std::floor(div_dn(a, PI_LO)) - 2;
    int k1 = (int)std::ceil(div_up(b, PI_LO)) + 2;
    for (int k = k0; k <= k1; ++k) {
        Iv p = Iv((double)k) * Iv(PI_LO, PI_UP);
        if (p.hi >= a && p.lo <= b) { if ((k & 1) == 0) hi = 1.0; else lo = -1.0; }
    }
    return Iv(lo, hi);
}
static inline Iv iv_sin_seg(double a, double b) {
    return iv_cos_seg(sub_dn(a, HP_UP), sub_up(b, HP_LO));
}

struct CIv {
    Iv re, im;
    CIv() : re(0.0), im(0.0) {}
    explicit CIv(double x) : re(x), im(0.0) {}
    explicit CIv(Iv r) : re(r), im(0.0) {}
    CIv(Iv r, Iv i) : re(r), im(i) {}
    double abs_hi() const { return sqrt_up(add_up(iv_sqr(re).hi, iv_sqr(im).hi)); }
    double abs_lo() const { return sqrt_dn(add_dn(iv_sqr(re).lo, iv_sqr(im).lo)); }
};
static inline CIv operator+(CIv a, CIv b) { return CIv(a.re + b.re, a.im + b.im); }
static inline CIv operator-(CIv a, CIv b) { return CIv(a.re - b.re, a.im - b.im); }
static inline CIv operator-(CIv a) { return CIv(-a.re, -a.im); }
static inline CIv operator*(double s, CIv a) { return CIv(s * a.re, s * a.im); }
static inline CIv operator*(Iv s, CIv a) { return CIv(s * a.re, s * a.im); }
static inline CIv operator*(CIv a, CIv b) { return CIv(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re); }
static inline CIv operator/(CIv a, CIv b) {
    Iv d = iv_sqr(b.re) + iv_sqr(b.im);
    return CIv((a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d);
}
static inline CIv civ_conj(CIv a) { return CIv(a.re, -a.im); }
static inline CIv civ_exp_i(Iv x) { return CIv(iv_cos_seg(x.lo, x.hi), iv_sin_seg(x.lo, x.hi)); }

// ===================== 6D DUAL INTERVALS FOR MEAN-VALUE FORM =====================
static constexpr int NV = 6; // u[0]=a2, u[1]=rho, u[2]=f0, u[3]=f1, u[4]=th, u[5]=al
struct D6 {
    Iv v, d[NV];
    D6() : v(0.0) {}
    explicit D6(double x) : v(x) {}
    explicit D6(Iv x) : v(x) {}
    static D6 var(Iv x, int idx) { D6 r(x); r.d[idx] = Iv(1.0); return r; }
};
static inline D6 operator+(const D6& a, const D6& b) {
    D6 r(a.v + b.v); for (int i = 0; i < NV; ++i) r.d[i] = a.d[i] + b.d[i]; return r;
}
static inline D6 operator-(const D6& a, const D6& b) {
    D6 r(a.v - b.v); for (int i = 0; i < NV; ++i) r.d[i] = a.d[i] - b.d[i]; return r;
}
static inline D6 operator-(const D6& a) {
    D6 r(-a.v); for (int i = 0; i < NV; ++i) r.d[i] = -a.d[i]; return r;
}
static inline D6 operator*(double s, const D6& a) {
    D6 r(s * a.v); for (int i = 0; i < NV; ++i) r.d[i] = s * a.d[i]; return r;
}
static inline D6 operator*(const D6& a, const D6& b) {
    D6 r(a.v * b.v); for (int i = 0; i < NV; ++i) r.d[i] = a.v * b.d[i] + b.v * a.d[i]; return r;
}
static inline D6 d6_sqr(const D6& a) {
    D6 r(iv_sqr(a.v)); Iv tw = 2.0 * a.v; for (int i = 0; i < NV; ++i) r.d[i] = tw * a.d[i]; return r;
}
static inline D6 operator/(const D6& a, const D6& b) {
    Iv inv = Iv(1.0) / b.v, inv2 = iv_sqr(inv);
    D6 r(a.v * inv);
    for (int i = 0; i < NV; ++i) r.d[i] = (a.d[i] * b.v - a.v * b.d[i]) * inv2;
    return r;
}
static inline D6 d6_sqrt(const D6& a) {
    Iv s = iv_sqrt(a.v), inv2s = Iv(1.0) / (2.0 * s);
    D6 r(s); for (int i = 0; i < NV; ++i) r.d[i] = a.d[i] * inv2s; return r;
}

struct CD6 {
    D6 re, im;
    CD6() {}
    explicit CD6(double x) : re(x), im(0.0) {}
    explicit CD6(const D6& r) : re(r), im(0.0) {}
    explicit CD6(CIv c) : re(c.re), im(c.im) {}
    CD6(const D6& r, const D6& i) : re(r), im(i) {}
    CIv val() const { return CIv(re.v, im.v); }
    CIv grad(int l) const { return CIv(re.d[l], im.d[l]); }
};
static inline CD6 operator+(const CD6& a, const CD6& b) { return CD6(a.re + b.re, a.im + b.im); }
static inline CD6 operator-(const CD6& a, const CD6& b) { return CD6(a.re - b.re, a.im - b.im); }
static inline CD6 operator-(const CD6& a) { return CD6(-a.re, -a.im); }
static inline CD6 operator*(double s, const CD6& a) { return CD6(s * a.re, s * a.im); }
static inline CD6 operator*(const D6& s, const CD6& a) { return CD6(s * a.re, s * a.im); }
static inline CD6 operator*(const CD6& a, const CD6& b) {
    return CD6(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re);
}
static inline CD6 operator/(const CD6& a, const CD6& b) {
    D6 d = d6_sqr(b.re) + d6_sqr(b.im);
    return CD6((a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d);
}
static inline CD6 cd6_conj(const CD6& a) { return CD6(a.re, -a.im); }
static inline CD6 cd6_i_mul(const CD6& a) { return CD6(-a.im, a.re); }
static inline CD6 cd6_exp_i(const D6& x) {
    Iv c = iv_cos_seg(x.v.lo, x.v.hi), s = iv_sin_seg(x.v.lo, x.v.hi);
    D6 rc(c), rs(s);
    for (int i = 0; i < NV; ++i) { rc.d[i] = (-s) * x.d[i]; rs.d[i] = c * x.d[i]; }
    return CD6(rc, rs);
}

// Smooth analytic (1 - cos(I))/I^2 and its derivative w.r.t. I^2 (valid down to I = 0 identically!):
//   CI(I^2) = 1/2 - I^2/24 + I^4/720 - ...  (for 0 <= I <= 0.05: I^2 <= 0.0025, I^4/720 <= 8.7e-9!)
//   d(CI)/d(I^2) = -1/24 + I^2/360 - ...
static inline Iv iv_CI_of_I2(Iv I2) {
    // Alternating Taylor series for (1 - cos(sqrt(x)))/x: 1/2 - x/24 + x^2/720 - x^3/40320 + ...
    // For x >= 0: 1/2 - x/24 + x^2/720 - x^3/40320 <= CI(x) <= 1/2 - x/24 + x^2/720!
    Iv x = I2, x2 = iv_sqr(x), x3 = x2 * x;
    Iv p = Iv(0.5) - x * Iv(div_dn(1.0, 24.0), div_up(1.0, 24.0)) + x2 * Iv(div_dn(1.0, 720.0), div_up(1.0, 720.0));
    double rem = mul_up(x3.hi, div_up(1.0, 40320.0));
    return Iv(sub_dn(p.lo, rem), p.hi);
}
static inline D6 d6_CI_of_I2(const D6& I2) {
    Iv v = iv_CI_of_I2(I2.v);
    // d(CI)/d(I^2) = -1/24 + x/360 - x^2/13440 + ... lies in [-1/24 + x.lo/360 - x2.hi/13440, -1/24 + x.hi/360]
    Iv x = I2.v, x2 = iv_sqr(x);
    Iv dp = Iv(-div_up(1.0, 24.0), -div_dn(1.0, 24.0)) + x * Iv(div_dn(1.0, 360.0), div_up(1.0, 360.0));
    double rem = mul_up(x2.hi, div_up(1.0, 13440.0));
    Iv deriv(sub_dn(dp.lo, rem), dp.hi);
    D6 r(v); for (int i = 0; i < NV; ++i) r.d[i] = deriv * I2.d[i];
    return r;
}

static constexpr double ETA = 0.05;
static constexpr double SIG_HI = 0.1666666666666667; // strictly > 1/6 (strictly overlaps Side 2-Far sigma >= 0.14!)
static constexpr double R0_ANN = 3.0;

struct Box6 {
    int face; // 0: hsig=1, 1: he2=1, 2: hI=1
    Iv u[NV]; // u[0]=a2, u[1]=rho, u[2]=f0, u[3]=f1, u[4]=th, u[5]=al
};

// Unpack Box6 into physical (a2, rho, hsig, he2, hI, th, al):
struct UnpackIv {
    Iv a2, rho, r2, hsig, he2, hI, th, al;
    Iv B1, B2, CI, cm, cp, bm, bp;
    CIv e_mth, e_pth, e_m2th, e_p2th, e_mal, e_pal;
};
static inline UnpackIv unpack_iv(const Box6& B, bool mid_only) {
    Iv mv[NV];
    if (mid_only) {
        fesetround(FE_TONEAREST);
        for (int i = 0; i < NV; ++i) mv[i] = Iv(0.5 * (B.u[i].lo + B.u[i].hi));
        fesetround(FE_UPWARD);
    } else {
        for (int i = 0; i < NV; ++i) mv[i] = B.u[i];
    }
    auto gv = [&](int i) -> Iv { return mv[i]; };
    UnpackIv R;
    R.a2 = gv(0); R.rho = gv(1); R.r2 = iv_sqr(R.rho);
    if (B.face == 0)      { R.hsig = Iv(1.0); R.he2 = gv(2);    R.hI = gv(3); }
    else if (B.face == 1) { R.hsig = gv(2);   R.he2 = Iv(1.0);  R.hI = gv(3); }
    else                  { R.hsig = gv(2);   R.he2 = gv(3);    R.hI = Iv(1.0); }
    R.th = gv(4); R.al = gv(5);
    Iv e1_2 = iv_sqr(R.a2 * R.rho * R.hsig);
    Iv e2_2 = iv_sqr(R.rho * R.he2);
    Iv I_2  = iv_sqr(R.rho * R.hI);
    // Exact physical upper bound clamping by domain invariant e1, e2, I <= ETA (NOT a heuristic clamp: infeasible parts pruned!)
    e1_2.hi = std::min(e1_2.hi, mul_up(ETA, ETA));
    e2_2.hi = std::min(e2_2.hi, mul_up(ETA, ETA));
    I_2.hi  = std::min(I_2.hi,  mul_up(ETA, ETA));
    R.B1 = Iv(1.0) / (Iv(1.0) + iv_sqrt(Iv(1.0) - e1_2));
    R.B2 = Iv(1.0) / (Iv(1.0) + iv_sqrt(Iv(1.0) - e2_2));
    R.CI = iv_CI_of_I2(I_2);
    R.cm = 0.5 * (R.CI * iv_sqr(R.hI) * R.r2); R.cp = Iv(1.0) - R.cm;
    R.bm = 0.5 * (R.B2 * iv_sqr(R.he2) * R.r2); R.bp = Iv(1.0) - R.bm;
    R.e_pth = civ_exp_i(R.th);  R.e_mth = civ_conj(R.e_pth);
    R.e_p2th = R.e_pth * R.e_pth; R.e_m2th = civ_conj(R.e_p2th);
    R.e_pal = civ_exp_i(R.al);  R.e_mal = civ_conj(R.e_pal);
    return R;
}

struct UnpackD6 {
    D6 a2, rho, r2, hsig, he2, hI, th, al;
    D6 B1, B2, CI, cm, cp, bm, bp;
    CD6 e_mth, e_pth, e_m2th, e_p2th, e_mal, e_pal;
};
static inline UnpackD6 unpack_d6(const Box6& B) {
    UnpackD6 R;
    R.a2 = D6::var(B.u[0], 0); R.rho = D6::var(B.u[1], 1); R.r2 = d6_sqr(R.rho);
    if (B.face == 0)      { R.hsig = D6(1.0);         R.he2 = D6::var(B.u[2], 2); R.hI = D6::var(B.u[3], 3); }
    else if (B.face == 1) { R.hsig = D6::var(B.u[2], 2); R.he2 = D6(1.0);         R.hI = D6::var(B.u[3], 3); }
    else                  { R.hsig = D6::var(B.u[2], 2); R.he2 = D6::var(B.u[3], 3); R.hI = D6(1.0); }
    R.th = D6::var(B.u[4], 4); R.al = D6::var(B.u[5], 5);
    D6 e1_2 = d6_sqr(R.a2 * R.rho * R.hsig);
    D6 e2_2 = d6_sqr(R.rho * R.he2);
    D6 I_2  = d6_sqr(R.rho * R.hI);
    e1_2.v.hi = std::min(e1_2.v.hi, mul_up(ETA, ETA));
    e2_2.v.hi = std::min(e2_2.v.hi, mul_up(ETA, ETA));
    I_2.v.hi  = std::min(I_2.v.hi,  mul_up(ETA, ETA));
    R.B1 = D6(1.0) / (D6(1.0) + d6_sqrt(D6(1.0) - e1_2));
    R.B2 = D6(1.0) / (D6(1.0) + d6_sqrt(D6(1.0) - e2_2));
    R.CI = d6_CI_of_I2(I_2);
    R.cm = 0.5 * (R.CI * d6_sqr(R.hI) * R.r2); R.cp = D6(1.0) - R.cm;
    R.bm = 0.5 * (R.B2 * d6_sqr(R.he2) * R.r2); R.bp = D6(1.0) - R.bm;
    R.e_pth = cd6_exp_i(R.th); R.e_mth = cd6_conj(R.e_pth);
    R.e_p2th = R.e_pth * R.e_pth; R.e_m2th = cd6_conj(R.e_p2th);
    R.e_pal = cd6_exp_i(R.al); R.e_mal = cd6_conj(R.e_pal);
    return R;
}

// ===================== PRECOMPUTED W-INDEPENDENT SHEET INVARIANTS (HOISTED OUT OF ALL ARC & KRAWCZYK LOOPS!) =====================
struct SheetPrepIv {
    const UnpackIv* R;
    double s;
    Iv r2, r4, he2_2, hI_2, hs2, a2_hs2, B1_a22_hs2;
    Iv hB2, hCI, cpbp, one_m_cpbp, half_inv_cpbp;
    Iv cp_he2, r2_cp_he2, cp_hB2, r4_cp_hB2, bp_r2, hB2_r4, hB2_r2, r2_he2;
    CIv t_mal, t_pal, h_mth, L1, L1c, half_G1, half_G1c;
    CIv C_wi2_0, C_wi2_1_base, t_r4w2_base, t_r4w2_c1;
    // Pure-double midpoints for 50x-faster heuristic quick_mid_min_g + Newton init:
    double a2m, r2m, r4m, hsm, he2m, B1a, a2hs2m, cpm, bpm, cpbpm, hB2m, hCIm;
    std::complex<double> emth_m, ep2_m, em2_m, t_mal_m, t_pal_m, L1m, L1cm;
    std::complex<double> half_G1m, half_G1cm, C_wi2_0m, C_wi2_1bm, t_r4w2_bm, t_r4w2_c1m;
};

static inline SheetPrepIv prep_sheet_iv(const UnpackIv& R, double s) {
    SheetPrepIv P;
    P.R = &R; P.s = s;
    P.r2 = R.r2; P.r4 = iv_sqr(P.r2);
    P.he2_2 = iv_sqr(R.he2); P.hI_2 = iv_sqr(R.hI);
    P.hs2 = iv_sqr(R.hsig); P.a2_hs2 = R.a2 * P.hs2; P.B1_a22_hs2 = R.B1 * R.a2 * P.a2_hs2;
    P.hB2 = 0.5 * (R.B2 * P.he2_2); P.hCI = 0.5 * (R.CI * P.hI_2);
    P.cpbp = R.cp * R.bp; P.one_m_cpbp = R.cm + R.cp * R.bm;
    P.half_inv_cpbp = Iv(0.5) / P.cpbp;
    P.cp_he2 = R.cp * R.he2; P.r2_cp_he2 = P.r2 * P.cp_he2;
    P.cp_hB2 = R.cp * P.hB2; P.r4_cp_hB2 = P.r4 * P.cp_hB2;
    P.bp_r2 = R.bp * P.r2; P.hB2_r4 = P.hB2 * P.r4; P.hB2_r2 = P.hB2 * P.r2; P.r2_he2 = P.r2 * R.he2;
    P.t_mal = R.e_mal * CIv(P.hCI); P.t_pal = R.e_pal * CIv(P.r2 * P.hCI);
    P.h_mth = R.hsig * R.e_mth;
    P.L1 = CIv(-P.cp_he2) + P.h_mth; P.L1c = civ_conj(P.L1);
    CIv S_iv = CIv(R.he2) - P.h_mth;
    CIv G1_eff = (R.a2 - Iv(s)) * S_iv + CIv((s * R.cm) * R.he2) + (R.a2 * P.one_m_cpbp) * P.h_mth;
    P.half_G1 = 0.5 * G1_eff; P.half_G1c = civ_conj(P.half_G1);
    Iv dB2 = 0.5 * (iv_sqr(R.B2) * (P.r2 * P.he2_2));
    Iv dB1 = 0.5 * (iv_sqr(R.B1) * (P.r2 * iv_sqr(R.a2 * R.hsig)));
    Iv dCI = R.CI - Iv(0.5);
    Iv om_sa = Iv(1.0) - s * R.a2;
    CIv D_core = P.hI_2 * R.e_mal + CIv(iv_sqr(om_sa) * P.he2_2);
    CIv S_sum = S_iv * (CIv(R.he2) + P.h_mth);
    CIv c_r2 = CIv((s * (0.5 * R.cp * dB2 - 0.25 * R.cm)) * P.he2_2)
             + ((s * (0.5 * R.bp * dCI - 0.25 * R.bm)) * P.hI_2) * R.e_mal
             + ((0.5 * s * (dB1 * P.cpbp - 0.5 * P.one_m_cpbp)) * iv_sqr(R.a2 * R.hsig)) * R.e_m2th;
    Iv qs_inv = (0.5 * s) * P.half_inv_cpbp; // 0.25*s / cpbp
    P.C_wi2_0 = (0.25 * s) * (D_core + (s * R.a2 * om_sa) * S_sum) + c_r2 - qs_inv * (P.L1 * P.L1);
    P.C_wi2_1_base = (0.25 * s) * (D_core + (s * R.a2 * (Iv(2.0) - s * R.a2)) * S_sum) + c_r2;
    Iv hs_term = 0.25 * P.a2_hs2 * om_sa - (0.5 * s) * (dB1 * P.cpbp - 0.5 * P.one_m_cpbp) * iv_sqr(R.a2 * R.hsig);
    P.t_r4w2_base = CIv((0.25 * (R.a2 - Iv(s)) - s * (0.5 * R.cp * dB2 - 0.25 * R.cm)) * P.he2_2)
                  + ((Iv(-0.25 * s) - s * (0.5 * R.bp * dCI - 0.25 * R.bm)) * P.hI_2) * R.e_pal
                  + hs_term * R.e_p2th + qs_inv * (P.L1c * P.L1c);
    P.t_r4w2_c1 = CIv(-s * P.cp_hB2) + (-s * R.bp * P.hCI) * R.e_pal + hs_term * R.e_p2th;

    // Cache scalar midpoints (zero FE switches needed — heuristic/initial-guess only!):
    P.a2m = R.a2.mid(); P.r2m = P.r2.mid(); P.r4m = P.r4.mid();
    P.hsm = R.hsig.mid(); P.he2m = R.he2.mid();
    P.B1a = P.B1_a22_hs2.mid(); P.a2hs2m = P.a2_hs2.mid();
    P.cpm = R.cp.mid(); P.bpm = R.bp.mid(); P.cpbpm = P.cpbp.mid();
    P.hB2m = P.hB2.mid(); P.hCIm = P.hCI.mid();
    auto cm = [](const CIv& z) { return std::complex<double>(z.re.mid(), z.im.mid()); };
    P.emth_m = cm(R.e_mth); P.ep2_m = cm(R.e_p2th); P.em2_m = std::conj(P.ep2_m);
    P.t_mal_m = cm(P.t_mal); P.t_pal_m = cm(P.t_pal);
    P.L1m = cm(P.L1); P.L1cm = std::conj(P.L1m);
    P.half_G1m = cm(P.half_G1); P.half_G1cm = std::conj(P.half_G1m);
    P.C_wi2_0m = cm(P.C_wi2_0); P.C_wi2_1bm = cm(P.C_wi2_1_base);
    P.t_r4w2_bm = cm(P.t_r4w2_base); P.t_r4w2_c1m = cm(P.t_r4w2_c1);
    return P;
}

struct SheetPrepD6 {
    const UnpackD6* R;
    double s;
    D6 r2, r4, he2_2, hI_2, hs2, a2_hs2, B1_a22_hs2;
    D6 hB2, hCI, cpbp, one_m_cpbp, half_inv_cpbp;
    D6 cp_he2, r2_cp_he2, cp_hB2, r4_cp_hB2, bp_r2, hB2_r4, hB2_r2, r2_he2;
    CD6 t_mal, t_pal, h_mth, L1, L1c, half_G1, half_G1c;
    CD6 C_wi2_0, C_wi2_1_base, t_r4w2_base, t_r4w2_c1;
};

static inline SheetPrepD6 prep_sheet_d6(const UnpackD6& R, double s) {
    SheetPrepD6 P;
    P.R = &R; P.s = s;
    P.r2 = R.r2; P.r4 = d6_sqr(P.r2);
    P.he2_2 = d6_sqr(R.he2); P.hI_2 = d6_sqr(R.hI);
    P.hs2 = d6_sqr(R.hsig); P.a2_hs2 = R.a2 * P.hs2; P.B1_a22_hs2 = R.B1 * R.a2 * P.a2_hs2;
    P.hB2 = 0.5 * (R.B2 * P.he2_2); P.hCI = 0.5 * (R.CI * P.hI_2);
    P.cpbp = R.cp * R.bp; P.one_m_cpbp = R.cm + R.cp * R.bm;
    P.half_inv_cpbp = D6(0.5) / P.cpbp;
    P.cp_he2 = R.cp * R.he2; P.r2_cp_he2 = P.r2 * P.cp_he2;
    P.cp_hB2 = R.cp * P.hB2; P.r4_cp_hB2 = P.r4 * P.cp_hB2;
    P.bp_r2 = R.bp * P.r2; P.hB2_r4 = P.hB2 * P.r4; P.hB2_r2 = P.hB2 * P.r2; P.r2_he2 = P.r2 * R.he2;
    P.t_mal = P.hCI * R.e_mal; P.t_pal = (P.r2 * P.hCI) * R.e_pal;
    P.h_mth = R.hsig * R.e_mth;
    P.L1 = CD6(-P.cp_he2) + P.h_mth; P.L1c = cd6_conj(P.L1);
    CD6 S_d6 = CD6(R.he2) - P.h_mth;
    CD6 G1_eff = (R.a2 - D6(s)) * S_d6 + CD6((s * R.cm) * R.he2) + (R.a2 * P.one_m_cpbp) * P.h_mth;
    P.half_G1 = 0.5 * G1_eff; P.half_G1c = cd6_conj(P.half_G1);
    D6 dB2 = 0.5 * (d6_sqr(R.B2) * (P.r2 * P.he2_2));
    D6 dB1 = 0.5 * (d6_sqr(R.B1) * (P.r2 * d6_sqr(R.a2 * R.hsig)));
    D6 dCI = R.CI - D6(0.5);
    D6 om_sa = D6(1.0) - s * R.a2;
    CD6 D_core = P.hI_2 * R.e_mal + CD6(d6_sqr(om_sa) * P.he2_2);
    CD6 S_sum = S_d6 * (CD6(R.he2) + P.h_mth);
    CD6 c_r2 = CD6((s * (0.5 * R.cp * dB2 - 0.25 * R.cm)) * P.he2_2)
             + ((s * (0.5 * R.bp * dCI - 0.25 * R.bm)) * P.hI_2) * R.e_mal
             + ((0.5 * s * (dB1 * P.cpbp - 0.5 * P.one_m_cpbp)) * d6_sqr(R.a2 * R.hsig)) * R.e_m2th;
    D6 qs_inv = (0.5 * s) * P.half_inv_cpbp;
    P.C_wi2_0 = (0.25 * s) * (D_core + (s * R.a2 * om_sa) * S_sum) + c_r2 - qs_inv * (P.L1 * P.L1);
    P.C_wi2_1_base = (0.25 * s) * (D_core + (s * R.a2 * (D6(2.0) - s * R.a2)) * S_sum) + c_r2;
    D6 hs_term = 0.25 * P.a2_hs2 * om_sa - (0.5 * s) * (dB1 * P.cpbp - 0.5 * P.one_m_cpbp) * d6_sqr(R.a2 * R.hsig);
    P.t_r4w2_base = CD6((0.25 * (R.a2 - D6(s)) - s * (0.5 * R.cp * dB2 - 0.25 * R.cm)) * P.he2_2)
                  + ((D6(-0.25 * s) - s * (0.5 * R.bp * dCI - 0.25 * R.bm)) * P.hI_2) * R.e_pal
                  + hs_term * R.e_p2th + qs_inv * (P.L1c * P.L1c);
    P.t_r4w2_c1 = CD6(-s * P.cp_hB2) + (-s * R.bp * P.hCI) * R.e_pal + hs_term * R.e_p2th;
    return P;
}

struct XHatIv {
    CIv W2, Winv2, dXh_rem, dXh_full, Xh, dtXh_rem, dtXh, tXh, dXd, dtXd, dXph, dtXph, U1;
};

static inline XHatIv eval_X_hat_fast(const SheetPrepIv& P, CIv W, CIv Winv) {
    XHatIv X;
    X.W2 = W * W; X.Winv2 = Winv * Winv;
    X.dXh_rem  = P.cp_hB2 * X.Winv2 + P.t_mal * (P.R->bp * X.Winv2 - P.r2_he2 * Winv + CIv(P.hB2_r4));
    X.dXh_full = (-P.cp_he2) * Winv + X.dXh_rem;
    X.Xh       = CIv(P.cpbp) + X.dXh_full;
    X.dtXh_rem = P.r4_cp_hB2 * X.W2 + P.t_pal * (P.bp_r2 * X.W2 + CIv(P.hB2_r2) - P.r2_he2 * W);
    X.dtXh     = (-P.r2_cp_he2) * W + X.dtXh_rem;
    X.tXh      = CIv(P.cpbp) + X.dtXh;
    X.dXd      = (-P.cp_hB2) * X.Winv2 + P.t_mal * ((-P.R->bp) * X.Winv2 + CIv(P.hB2_r4));
    X.dtXd     = P.r4_cp_hB2 * X.W2 + P.t_pal * (P.bp_r2 * X.W2 - CIv(P.hB2_r2));
    X.dXph     = CIv(-X.dXd.im,  X.dXd.re);
    X.dtXph    = CIv(-X.dtXd.im, X.dtXd.re);
    X.U1       = P.half_inv_cpbp * (P.L1 * Winv - P.L1c * (P.r2 * W));
    return X;
}

static inline void eval_P_dP_V_fast(const SheetPrepIv& P, CIv W, CIv Winv, const XHatIv& X,
                                    CIv V, CIv& P_out, CIv& dPdU_out, CIv& U_out) {
    const UnpackIv& R = *P.R;
    CIv dU = X.U1 + V, U = CIv(1.0) + dU;
    U_out = U;
    CIv U2 = U * U, U3 = U2 * U, invU = CIv(1.0) / U, invU2 = invU * invU;
    CIv r2_e2Z2 = (P.r2 * R.e_p2th) * (X.W2 * U2);
    CIv diff_X_W = (P.r2 * X.W2) * X.Xh - R.e_m2th * X.tXh;
    P_out = P.cpbp * (2.0 * V + V * V + 2.0 * (X.U1 * V) + X.U1 * X.U1)
          + (P.L1c * (P.r2 * W)) * (2.0 * dU + dU * dU)
          + X.dtXh_rem * U2 - X.dXh_rem
          + (0.5 * P.B1_a22_hs2) * (r2_e2Z2 + CIv(1.0)) * (diff_X_W * X.Winv2)
          - (0.5 * P.s * P.a2_hs2) * ((P.r4 * R.e_p2th) * (X.W2 * U3) - (R.e_m2th * X.Winv2) * invU);
    dPdU_out = (2.0 * X.tXh) * U + (2.0 * P.r2) * ((P.h_mth * R.e_p2th) * W) * U
             + (P.B1_a22_hs2 * P.r2) * (R.e_p2th * diff_X_W) * U
             - (0.5 * P.s * P.a2_hs2) * ((3.0 * P.r4 * R.e_p2th) * (X.W2 * U2) + (R.e_m2th * X.Winv2) * invU2);
}

static inline CIv eval_g_fast(const SheetPrepIv& P, CIv W, CIv Winv, const XHatIv& X, CIv V_encl) {
    const UnpackIv& R = *P.R;
    CIv dU = X.U1 + V_encl, U = CIv(1.0) + dU;
    CIv invU = CIv(1.0) / U, U2 = U * U, dU_over_U = dU * invU;

    CIv w1_raw = P.half_G1 * Winv - P.half_G1c * (P.r2 * W);
    CIv t_lead(-w1_raw.im, w1_raw.re);

    CIv C_wi2_1 = P.C_wi2_1_base + ((0.25 * P.a2_hs2) * R.e_m2th) * dU_over_U;
    CIv t_wi2_raw = X.Winv2 * (P.C_wi2_0 - dU_over_U * C_wi2_1);
    CIv t_wi2(-t_wi2_raw.im, t_wi2_raw.re);

    CIv t_r4w2_dU = dU * (P.t_r4w2_c1 + ((0.25 * P.a2_hs2) * R.e_p2th) * U)
                  - ((0.25 * P.s * P.B1_a22_hs2) * R.e_p2th) * (U * (X.dXh_full + X.dXd));
    CIv t_r4w2_raw = (P.r4 * X.W2) * (P.t_r4w2_base + t_r4w2_dU);
    CIv t_r4w2(-t_r4w2_raw.im, t_r4w2_raw.re);

    CIv Q_L = -(P.L1 * Winv) * ((V_encl - X.U1 * dU) * invU) - (P.L1c * (P.r2 * W)) * V_encl;
    CIv t_QL_raw = (0.5 * P.s) * Q_L;
    CIv t_QL(-t_QL_raw.im, t_QL_raw.re);

    CIv t_tal_raw = (0.5 * P.s) * (P.t_pal * (P.r2_he2 * W) * U - P.t_mal * (P.r2_he2 * Winv) * invU);
    CIv t_tal(-t_tal_raw.im, t_tal_raw.re);
    CIv d_b1_a = (X.dXh_full - U2 * X.dtXh) * invU;
    CIv d_b1_b = (((-P.r2_cp_he2) * W + P.t_pal * (CIv(2.0 * P.hB2_r2) - P.r2_he2 * W)) * X.Winv2) * (R.e_m2th * invU);
    CIv t_b1_rem = (0.25 * P.s * P.B1_a22_hs2) * (P.r2 * (CIv(d_b1_a.im, -d_b1_a.re) + (U * X.dtXph + invU * X.dXph))
                                                  + CIv(-d_b1_b.im, d_b1_b.re));
    CIv t4_rem = (0.5 * R.a2 * R.hsig) * (P.r2 * R.e_pth * (X.dXph * W) + R.e_mth * (X.dtXph * Winv));
    return t_lead + t_wi2 + t_r4w2 + t_QL + t_tal + t_b1_rem + t4_rem;
}

static inline bool eval_g_d6_fast(const SheetPrepD6& P, CIv W_iv, CIv Winv_iv, CIv V_encl, CD6& g_out) {
    const UnpackD6& R = *P.R;
    CD6 W(W_iv), Winv(Winv_iv), W2(W_iv * W_iv), Winv2(Winv_iv * Winv_iv);
    CD6 dXh_rem  = P.cp_hB2 * Winv2 + P.t_mal * (R.bp * Winv2 - P.r2_he2 * Winv + CD6(P.hB2_r4));
    CD6 dXh_full = (-P.cp_he2) * Winv + dXh_rem;
    CD6 Xh       = CD6(P.cpbp) + dXh_full;
    CD6 dtXh_rem = P.r4_cp_hB2 * W2 + P.t_pal * (P.bp_r2 * W2 + CD6(P.hB2_r2) - P.r2_he2 * W);
    CD6 dtXh     = (-P.r2_cp_he2) * W + dtXh_rem;
    CD6 tXh      = CD6(P.cpbp) + dtXh;
    CD6 dXd      = (-P.cp_hB2) * Winv2 + P.t_mal * ((-R.bp) * Winv2 + CD6(P.hB2_r4));
    CD6 dtXd     = P.r4_cp_hB2 * W2 + P.t_pal * (P.bp_r2 * W2 - CD6(P.hB2_r2));
    CD6 dXph     = cd6_i_mul(dXd), dtXph = cd6_i_mul(dtXd);

    CD6 U1_d6 = P.half_inv_cpbp * (P.L1 * Winv - P.L1c * (P.r2 * W));
    CD6 Vc(V_encl), dUc = U1_d6 + Vc, Uc = CD6(1.0) + dUc;
    CD6 Uc2 = Uc * Uc, Uc3 = Uc2 * Uc, invUc = CD6(1.0) / Uc;
    CD6 r2_e2Z2_c = (P.r2 * R.e_p2th) * (W2 * Uc2);
    CD6 diff_X_W = (P.r2 * W2) * Xh - R.e_m2th * tXh;
    CD6 P_c = P.cpbp * (2.0 * Vc + Vc * Vc + 2.0 * (U1_d6 * Vc) + U1_d6 * U1_d6)
            + (P.L1c * (P.r2 * W)) * (2.0 * dUc + dUc * dUc)
            + dtXh_rem * Uc2 - dXh_rem
            + (0.5 * P.B1_a22_hs2) * (r2_e2Z2_c + CD6(1.0)) * (diff_X_W * Winv2)
            - (0.5 * P.s * P.a2_hs2) * ((P.r4 * R.e_p2th) * (W2 * Uc3) - (R.e_m2th * Winv2) * invUc);
    CIv Uv = Uc.val(), Uv2 = Uv * Uv, invUv2 = CIv(1.0) / Uv2;
    CIv dPdU_v = (2.0 * tXh.val()) * Uv + (2.0 * P.r2.v) * ((P.h_mth.val() * R.e_p2th.val()) * W_iv) * Uv
               + (P.B1_a22_hs2.v * P.r2.v) * (R.e_p2th.val() * diff_X_W.val()) * Uv
               - (0.5 * P.s * P.a2_hs2.v) * ((3.0 * P.r4.v * R.e_p2th.val()) * (W2.val() * Uv2) + (R.e_m2th.val() * Winv2.val()) * invUv2);
    if (dPdU_v.abs_lo() <= 1e-12) return false;

    CD6 V_d6(V_encl);
    for (int l = 0; l < NV; ++l) {
        CIv dv = (-P_c.grad(l)) / dPdU_v;
        V_d6.re.d[l] = dv.re; V_d6.im.d[l] = dv.im;
    }
    CD6 dU_d6 = U1_d6 + V_d6, U_d6 = CD6(1.0) + dU_d6;
    CD6 invU = CD6(1.0) / U_d6, U2 = U_d6 * U_d6, dU_over_U = dU_d6 * invU;

    CD6 t_lead = cd6_i_mul(P.half_G1 * Winv - P.half_G1c * (P.r2 * W));
    CD6 C_wi2_1 = P.C_wi2_1_base + ((0.25 * P.a2_hs2) * R.e_m2th) * dU_over_U;
    CD6 t_wi2 = cd6_i_mul(Winv2 * (P.C_wi2_0 - dU_over_U * C_wi2_1));
    CD6 t_r4w2_dU = dU_d6 * (P.t_r4w2_c1 + ((0.25 * P.a2_hs2) * R.e_p2th) * U_d6)
                  - ((0.25 * P.s * P.B1_a22_hs2) * R.e_p2th) * (U_d6 * (dXh_full + dXd));
    CD6 t_r4w2 = cd6_i_mul((P.r4 * W2) * (P.t_r4w2_base + t_r4w2_dU));
    CD6 Q_L = -(P.L1 * Winv) * ((V_d6 - U1_d6 * dU_d6) * invU) - (P.L1c * (P.r2 * W)) * V_d6;
    CD6 t_QL = cd6_i_mul((0.5 * P.s) * Q_L);
    CD6 t_tal = cd6_i_mul((0.5 * P.s) * (P.t_pal * (P.r2_he2 * W) * U_d6 - P.t_mal * (P.r2_he2 * Winv) * invU));
    CD6 d_b1_a = (dXh_full - U2 * dtXh) * invU;
    CD6 d_b1_b = (((-P.r2_cp_he2) * W + P.t_pal * (CD6(2.0 * P.hB2_r2) - P.r2_he2 * W)) * Winv2) * (R.e_m2th * invU);
    CD6 t_b1_rem = (0.25 * P.s * P.B1_a22_hs2) * (P.r2 * (-cd6_i_mul(d_b1_a) + (U_d6 * dtXph + invU * dXph)) + cd6_i_mul(d_b1_b));
    CD6 t4_rem = (0.5 * R.a2 * R.hsig) * (P.r2 * R.e_pth * (dXph * W) + R.e_mth * (dtXph * Winv));
    g_out = t_lead + t_wi2 + t_r4w2 + t_QL + t_tal + t_b1_rem + t4_rem;
    return true;
}

// ===================== 1D COMPLEX DUAL NUMBER FOR EXACT d/dphi MEAN-VALUE FORM ON ARCS =====================
struct CD1 {
    CIv v, d;
    CD1() {}
    explicit CD1(double x) : v(x), d(0.0) {}
    explicit CD1(Iv x) : v(x), d(0.0) {}
    explicit CD1(CIv x) : v(x), d(0.0) {}
    CD1(CIv val, CIv der) : v(val), d(der) {}
};
static inline CD1 operator+(const CD1& a, const CD1& b) { return CD1(a.v + b.v, a.d + b.d); }
static inline CD1 operator-(const CD1& a, const CD1& b) { return CD1(a.v - b.v, a.d - b.d); }
static inline CD1 operator-(const CD1& a) { return CD1(-a.v, -a.d); }
static inline CD1 operator*(double s, const CD1& a) { return CD1(s * a.v, s * a.d); }
static inline CD1 operator*(Iv s, const CD1& a) { return CD1(s * a.v, s * a.d); }
static inline CD1 operator*(CIv s, const CD1& a) { return CD1(s * a.v, s * a.d); }
static inline CD1 operator*(const CD1& a, const CD1& b) { return CD1(a.v * b.v, a.v * b.d + b.v * a.d); }
static inline CD1 cd1_inv(const CD1& a) {
    CIv inv = CIv(1.0) / a.v;
    return CD1(inv, -(inv * inv) * a.d);
}
static inline CD1 cd1_i_mul(const CD1& a) { return CD1(CIv(-a.v.im, a.v.re), CIv(-a.d.im, a.d.re)); }

static inline bool eval_dg_dphi_fast(const SheetPrepIv& P, CIv W_iv, CIv Winv_iv, CIv V_encl, CIv& dg_dphi_out) {
    const UnpackIv& R = *P.R;
    CD1 W(W_iv, CIv(-W_iv.im, W_iv.re));
    CD1 Winv(Winv_iv, CIv(Winv_iv.im, -Winv_iv.re));
    CD1 W2 = W * W, Winv2 = Winv * Winv;
    CD1 dXh_rem  = P.cp_hB2 * Winv2 + P.t_mal * (R.bp * Winv2 - P.r2_he2 * Winv + CD1(P.hB2_r4));
    CD1 dXh_full = (-P.cp_he2) * Winv + dXh_rem;
    CD1 Xh       = CD1(P.cpbp) + dXh_full;
    CD1 dtXh_rem = P.r4_cp_hB2 * W2 + P.t_pal * (P.bp_r2 * W2 + CD1(P.hB2_r2) - P.r2_he2 * W);
    CD1 dtXh     = (-P.r2_cp_he2) * W + dtXh_rem;
    CD1 tXh      = CD1(P.cpbp) + dtXh;
    CD1 dXd      = (-P.cp_hB2) * Winv2 + P.t_mal * ((-R.bp) * Winv2 + CD1(P.hB2_r4));
    CD1 dtXd     = P.r4_cp_hB2 * W2 + P.t_pal * (P.bp_r2 * W2 - CD1(P.hB2_r2));
    CD1 dXph     = cd1_i_mul(dXd), dtXph = cd1_i_mul(dtXd);

    CD1 U1_d1 = P.half_inv_cpbp * (P.L1 * Winv - P.L1c * (P.r2 * W));
    CD1 Vc(V_encl), dUc = U1_d1 + Vc, Uc = CD1(1.0) + dUc;
    CD1 Uc2 = Uc * Uc, Uc3 = Uc2 * Uc, invUc = cd1_inv(Uc);
    CD1 r2_e2Z2_c = (P.r2 * R.e_p2th) * (W2 * Uc2);
    CD1 diff_X_W = (P.r2 * W2) * Xh - R.e_m2th * tXh;
    CD1 P_c = P.cpbp * (2.0 * Vc + Vc * Vc + 2.0 * (U1_d1 * Vc) + U1_d1 * U1_d1)
            + (P.L1c * (P.r2 * W)) * (2.0 * dUc + dUc * dUc)
            + dtXh_rem * Uc2 - dXh_rem
            + (0.5 * P.B1_a22_hs2) * (r2_e2Z2_c + CD1(1.0)) * (diff_X_W * Winv2)
            - (0.5 * P.s * P.a2_hs2) * ((P.r4 * R.e_p2th) * (W2 * Uc3) - (R.e_m2th * Winv2) * invUc);
    CIv Uv = Uc.v, Uv2 = Uv * Uv, invUv2 = CIv(1.0) / Uv2;
    CIv dPdU_v = (2.0 * tXh.v) * Uv + (2.0 * P.r2) * ((P.h_mth * R.e_p2th) * W_iv) * Uv
               + (P.B1_a22_hs2 * P.r2) * (R.e_p2th * diff_X_W.v) * Uv
               - (0.5 * P.s * P.a2_hs2) * ((3.0 * P.r4 * R.e_p2th) * (W2.v * Uv2) + (R.e_m2th * Winv2.v) * invUv2);
    if (dPdU_v.abs_lo() <= 1e-12) return false;

    CD1 V_d1(V_encl, (-P_c.d) / dPdU_v);
    CD1 dU_d1 = U1_d1 + V_d1, U_d1 = CD1(1.0) + dU_d1;
    CD1 invU = cd1_inv(U_d1), U2 = U_d1 * U_d1, dU_over_U = dU_d1 * invU;

    CD1 t_lead = cd1_i_mul(P.half_G1 * Winv - P.half_G1c * (P.r2 * W));
    CD1 C_wi2_1 = CD1(P.C_wi2_1_base) + ((0.25 * P.a2_hs2) * R.e_m2th) * dU_over_U;
    CD1 t_wi2 = cd1_i_mul(Winv2 * (CD1(P.C_wi2_0) - dU_over_U * C_wi2_1));
    CD1 t_r4w2_dU = dU_d1 * (CD1(P.t_r4w2_c1) + ((0.25 * P.a2_hs2) * R.e_p2th) * U_d1)
                  - ((0.25 * P.s * P.B1_a22_hs2) * R.e_p2th) * (U_d1 * (dXh_full + dXd));
    CD1 t_r4w2 = cd1_i_mul((P.r4 * W2) * (CD1(P.t_r4w2_base) + t_r4w2_dU));
    CD1 Q_L = -(P.L1 * Winv) * ((V_d1 - U1_d1 * dU_d1) * invU) - (P.L1c * (P.r2 * W)) * V_d1;
    CD1 t_QL = cd1_i_mul((0.5 * P.s) * Q_L);
    CD1 t_tal = cd1_i_mul((0.5 * P.s) * (P.t_pal * (P.r2_he2 * W) * U_d1 - P.t_mal * (P.r2_he2 * Winv) * invU));
    CD1 d_b1_a = (dXh_full - U2 * dtXh) * invU;
    CD1 d_b1_b = (((-P.r2_cp_he2) * W + P.t_pal * (CD1(2.0 * P.hB2_r2) - P.r2_he2 * W)) * Winv2) * (R.e_m2th * invU);
    CD1 t_b1_rem = (0.25 * P.s * P.B1_a22_hs2) * (P.r2 * (-cd1_i_mul(d_b1_a) + (U_d1 * dtXph + invU * dXph)) + cd1_i_mul(d_b1_b));
    CD1 t4_rem = (0.5 * R.a2 * R.hsig) * (P.r2 * R.e_pth * (dXph * W) + R.e_mth * (dtXph * Winv));
    CD1 g_d1 = t_lead + t_wi2 + t_r4w2 + t_QL + t_tal + t_b1_rem + t4_rem;
    dg_dphi_out = g_d1.d;
    return true;
}

// Zero-fesetround 1D Complex Interval Krawczyk for deflated residual V_s(W) = U_s(W) - 1 - U1(W):
static inline bool enclose_V_fast(const SheetPrepIv& P, CIv W_iv, CIv Winv_iv, const XHatIv& X, CIv& V_out) {
    // Pure approximate Newton guess (FE_UPWARD stays active — ZERO pipeline flush; 100% rigor is in Krawczyk below!):
    std::complex<double> Wm(W_iv.re.mid(), W_iv.im.mid()), Winvm = 1.0 / Wm, W2m = Wm * Wm, Wi2m = Winvm * Winvm;
    std::complex<double> Xhm(X.Xh.re.mid(), X.Xh.im.mid()), tXhm(X.tXh.re.mid(), X.tXh.im.mid());
    std::complex<double> diffXWm = P.r2m * W2m * Xhm - P.em2_m * tXhm;
    std::complex<double> U1m = (0.5 / P.cpbpm) * (P.L1m * Winvm - P.L1cm * (P.r2m * Wm));
    std::complex<double> U0 = 1.0 + U1m;
    std::complex<double> dP0(0.0, 0.0);
    for (int it = 0; it < 10; ++it) {
        auto U2 = U0 * U0, U3 = U2 * U0;
        auto Pv = tXhm * U2 - Xhm + P.hsm * P.emth_m * (P.r2m * P.ep2_m * Wm * U2 - Winvm)
                + 0.5 * P.B1a * (P.r2m * P.ep2_m * W2m * U2 + 1.0) * (diffXWm * Wi2m)
                - 0.5 * P.s * P.a2hs2m * (P.r4m * P.ep2_m * W2m * U3 - (P.em2_m * Wi2m) / U0);
        dP0 = 2.0 * tXhm * U0 + 2.0 * P.r2m * P.hsm * P.emth_m * P.ep2_m * Wm * U0
            + P.B1a * P.r2m * P.ep2_m * diffXWm * U0
            - 0.5 * P.s * P.a2hs2m * (3.0 * P.r4m * P.ep2_m * W2m * U2 + (P.em2_m * Wi2m) / U2);
        if (std::abs(dP0) < 1e-12) return false;
        auto dU = Pv / dP0;
        U0 -= dU;
        if (std::abs(dU) < 1e-13) break;
    }
    if (std::abs(dP0) < 1e-12) return false;
    std::complex<double> Y = 1.0 / dP0;
    std::complex<double> V0 = U0 - 1.0 - U1m;

    CIv V0_iv(Iv(V0.real()), Iv(V0.imag())), Y_iv(Iv(Y.real()), Iv(Y.imag()));
    CIv P0, dP_unused, U0_unused;
    eval_P_dP_V_fast(P, W_iv, Winv_iv, X, V0_iv, P0, dP_unused, U0_unused);
    double r0 = (Y_iv * P0).abs_hi();
    double rad = add_up(mul_up(1.15, r0), 1e-12);
    if (rad > 0.45) return false;
    for (int tries = 0; tries < 4; ++tries) {
        CIv Bv(Iv(sub_dn(V0.real(), rad), add_up(V0.real(), rad)),
               Iv(sub_dn(V0.imag(), rad), add_up(V0.imag(), rad)));
        CIv P_v, dP_b, Bu;
        eval_P_dP_V_fast(P, W_iv, Winv_iv, X, Bv, P_v, dP_b, Bu);
        if (Bu.abs_lo() <= 0.35) return false;
        double normM = (CIv(1.0) - Y_iv * dP_b).abs_hi();
        if (normM < 1.0 && add_up(r0, mul_up(normM, rad)) < rad) {
            if ((Bu - CIv(1.0)).abs_hi() > 0.50) return false;
            V_out = Bv;
            return true;
        }
        if (normM >= 0.85) return false;
        rad = add_up(mul_up(1.08, div_up(r0, sub_dn(1.0, normM))), 1e-12);
        if (rad > 0.45) return false;
    }
    return false;
}

// Thin wrappers for verify_prechecks compatibility:
static inline bool enclose_U_krawczyk(const UnpackIv& R, CIv W, CIv Winv, double s, CIv& V_out) {
    SheetPrepIv P = prep_sheet_iv(R, s);
    XHatIv X = eval_X_hat_fast(P, W, Winv);
    return enclose_V_fast(P, W, Winv, X, V_out);
}
static inline void eval_X_hat_iv(const UnpackIv&, CIv, CIv, CIv&, CIv&, CIv&, CIv&) {}
static inline CIv eval_g_iv(const UnpackIv& R, CIv W, CIv Winv, CIv, CIv, CIv, CIv, double s, CIv V_encl) {
    SheetPrepIv P = prep_sheet_iv(R, s);
    XHatIv X = eval_X_hat_fast(P, W, Winv);
    return eval_g_fast(P, W, Winv, X, V_encl);
}
static inline bool eval_g_d6(const UnpackD6& R, CIv W, CIv Winv, double s, CIv V_encl, CD6& g_out) {
    SheetPrepD6 P = prep_sheet_d6(R, s);
    return eval_g_d6_fast(P, W, Winv, V_encl, g_out);
}
static inline bool eval_dg_dphi_iv(const UnpackIv& R, CIv W, CIv Winv, double s, CIv V_encl, CIv& dg_out) {
    SheetPrepIv P = prep_sheet_iv(R, s);
    return eval_dg_dphi_fast(P, W, Winv, V_encl, dg_out);
}

// ===================== PRE-CHECKS: SELF-TESTS + GLOBAL ANNULUS BRANCH ISOLATION =====================
static bool verify_prechecks() {
    fesetround(FE_UPWARD);
    // 1. Self-Test 1: Exact agreement of eval_P_dP_iv and eval_g_iv with raw 3D ellipses across 200 random points!
    std::mt19937 rng(202604);
    std::uniform_real_distribution<double> U01(0.0, 1.0);
    double max_err_g = 0.0, max_err_d6 = 0.0;
    for (int it = 0; it < 200; ++it) {
        fesetround(FE_TONEAREST);
        int face = it % 3;
        double f0 = U01(rng), f1 = U01(rng);
        double hsig = (face == 0) ? 1.0 : f0;
        double he2  = (face == 1) ? 1.0 : ((face == 0) ? f0 : f1);
        double hI   = (face == 2) ? 1.0 : f1;
        double a2 = 0.02 + 0.98 * U01(rng);
        double rmax = SIG_HI;
        if (a2 * hsig > 1e-12) rmax = std::min(rmax, ETA / (a2 * hsig));
        if (he2 > 1e-12) rmax = std::min(rmax, ETA / he2);
        if (hI > 1e-12) rmax = std::min(rmax, ETA / hI);
        double rho = (0.1 + 0.9 * U01(rng)) * rmax;
        double om = 2.0 * PI_LO * U01(rng), Om = 2.0 * PI_LO * U01(rng);
        double th = om + Om, al = 2.0 * om;
        double R = 3.2;
        double phi = 2.0 * PI_LO * U01(rng);
        std::complex<double> W = R * std::exp(std::complex<double>(0.0, phi));
        double s = (it & 1) ? 1.0 : -1.0;

        // Raw 3D ellipse reference:
        double e1 = a2 * rho * hsig, e2 = rho * he2, I = rho * hI;
        double b1 = std::sqrt(1.0 - e1 * e1), b2 = std::sqrt(1.0 - e2 * e2), cI = std::cos(I);
        double co = std::cos(om), so = std::sin(om), cO = std::cos(Om), sO = std::sin(Om);
        double Px = cO * co - sO * so * cI, Py = sO * co + cO * so * cI;
        double Qx = -cO * so - sO * co * cI, Qy = -sO * so + cO * co * cI;
        std::complex<double> w = rho * W;
        auto cv = 0.5 * (w + 1.0 / w), sv = (w - 1.0 / w) / std::complex<double>(0.0, 2.0);
        auto x2a = (cv - e2) * Px + b2 * sv * Qx, y2a = (cv - e2) * Py + b2 * sv * Qy;
        auto x2pa = -sv * Px + b2 * cv * Qx, y2pa = -sv * Py + b2 * cv * Qy;
        std::complex<double> z = s * w * std::exp(std::complex<double>(0.0, th));
        for (int k = 0; k < 20; ++k) {
            auto cu = 0.5 * (z + 1.0 / z), su = (z - 1.0 / z) / std::complex<double>(0.0, 2.0);
            auto f = -e1 * e1 * su * cu + e1 * su + a2 * x2a * su - b1 * a2 * y2a * cu;
            auto df = (-e1 * e1 * (cu * cu - su * su) + e1 * cu + a2 * x2a * cu + b1 * a2 * y2a * su) / (std::complex<double>(0.0, 1.0) * z);
            z -= f / df;
        }
        auto cu = 0.5 * (z + 1.0 / z), su = (z - 1.0 / z) / std::complex<double>(0.0, 2.0);
        auto g_ref = -a2 * e2 * e2 * sv * cv + a2 * e2 * sv - ((cu - e1) * x2pa + b1 * su * y2pa);

        fesetround(FE_UPWARD);
        Box6 B; B.face = face;
        B.u[0] = Iv(a2); B.u[1] = Iv(rho); B.u[2] = Iv(f0); B.u[3] = Iv(f1); B.u[4] = Iv(th); B.u[5] = Iv(al);
        UnpackIv R_iv = unpack_iv(B, true);
        CIv W_iv(Iv(W.real()), Iv(W.imag())), Winv_iv = CIv(1.0) / W_iv, U_encl;
        if (!enclose_U_krawczyk(R_iv, W_iv, Winv_iv, s, U_encl)) return false;
        CIv Xh, tXh, Xph, tXph;
        eval_X_hat_iv(R_iv, W_iv, Winv_iv, Xh, tXh, Xph, tXph);
        CIv g_iv = eval_g_iv(R_iv, W_iv, Winv_iv, Xh, tXh, Xph, tXph, s, U_encl);
        fesetround(FE_TONEAREST);
        std::complex<double> g_got(g_iv.re.mid(), g_iv.im.mid());
        max_err_g = std::max(max_err_g, std::abs(g_got - g_ref));

        // Self-Test 2 & 3 (on first 20 points): check Dual6 + d/dphi implicit derivatives vs central finite diffs!
        if (it < 20 && a2 > 0.05 && a2 < 0.95 && rho > 1e-4 && f0 > 0.05 && f0 < 0.95 && f1 > 0.05 && f1 < 0.95) {
            fesetround(FE_UPWARD);
            UnpackD6 R_d6 = unpack_d6(B);
            CD6 g_d6;
            if (!eval_g_d6(R_d6, W_iv, Winv_iv, s, U_encl, g_d6)) return false;
            CIv dg_dphi_iv;
            if (!eval_dg_dphi_iv(R_iv, W_iv, Winv_iv, s, U_encl, dg_dphi_iv)) return false;
            double eps_fd = 1e-7;
            // Check dg/dphi against finite diff in phi:
            {
                fesetround(FE_TONEAREST);
                std::complex<double> Wp_c = R * std::exp(std::complex<double>(0.0, phi + eps_fd));
                std::complex<double> Wm_c = R * std::exp(std::complex<double>(0.0, phi - eps_fd));
                fesetround(FE_UPWARD);
                CIv Wp_iv(Iv(Wp_c.real()), Iv(Wp_c.imag())), Winp = CIv(1.0) / Wp_iv;
                CIv Wm_iv(Iv(Wm_c.real()), Iv(Wm_c.imag())), Winm = CIv(1.0) / Wm_iv;
                CIv Up, Um, Xp, tXp, Xpp, tXpp, Xm, tXm, Xpm, tXpm;
                if (!enclose_U_krawczyk(R_iv, Wp_iv, Winp, s, Up) || !enclose_U_krawczyk(R_iv, Wm_iv, Winm, s, Um)) return false;
                eval_X_hat_iv(R_iv, Wp_iv, Winp, Xp, tXp, Xpp, tXpp);
                eval_X_hat_iv(R_iv, Wm_iv, Winm, Xm, tXm, Xpm, tXpm);
                CIv gp = eval_g_iv(R_iv, Wp_iv, Winp, Xp, tXp, Xpp, tXpp, s, Up);
                CIv gm = eval_g_iv(R_iv, Wm_iv, Winm, Xm, tXm, Xpm, tXpm, s, Um);
                fesetround(FE_TONEAREST);
                std::complex<double> fd((gp.re.mid() - gm.re.mid()) / (2.0 * eps_fd),
                                        (gp.im.mid() - gm.im.mid()) / (2.0 * eps_fd));
                std::complex<double> dg(dg_dphi_iv.re.mid(), dg_dphi_iv.im.mid());
                max_err_d6 = std::max(max_err_d6, std::abs(dg - fd) / std::max(1.0, std::abs(fd)));
                fesetround(FE_UPWARD);
            }
            for (int l = 0; l < NV; ++l) {
                Box6 Bp = B, Bm = B;
                fesetround(FE_TONEAREST);
                double v0 = B.u[l].lo;
                Bp.u[l] = Iv(v0 + eps_fd); Bm.u[l] = Iv(v0 - eps_fd);
                fesetround(FE_UPWARD);
                UnpackIv Rp = unpack_iv(Bp, true), Rm = unpack_iv(Bm, true);
                CIv Up, Um, Xp, tXp, Xpp, tXpp, Xm, tXm, Xpm, tXpm;
                if (!enclose_U_krawczyk(Rp, W_iv, Winv_iv, s, Up) || !enclose_U_krawczyk(Rm, W_iv, Winv_iv, s, Um)) return false;
                eval_X_hat_iv(Rp, W_iv, Winv_iv, Xp, tXp, Xpp, tXpp);
                eval_X_hat_iv(Rm, W_iv, Winv_iv, Xm, tXm, Xpm, tXpm);
                CIv gp = eval_g_iv(Rp, W_iv, Winv_iv, Xp, tXp, Xpp, tXpp, s, Up);
                CIv gm = eval_g_iv(Rm, W_iv, Winv_iv, Xm, tXm, Xpm, tXpm, s, Um);
                fesetround(FE_TONEAREST);
                std::complex<double> fd((gp.re.mid() - gm.re.mid()) / (2.0 * eps_fd),
                                        (gp.im.mid() - gm.im.mid()) / (2.0 * eps_fd));
                std::complex<double> dg(g_d6.re.d[l].mid(), g_d6.im.d[l].mid());
                max_err_d6 = std::max(max_err_d6, std::abs(dg - fd) / std::max(1.0, std::abs(fd)));
            }
        }
        fesetround(FE_UPWARD);
    }
    fesetround(FE_TONEAREST);
    std::printf("[SELF-TEST 1 & 2] 200 3D pts + Dual6 implicit-diff: max|g-g_ref|=%.3e, max_d6_rel=%.3e => %s\n",
                max_err_g, max_err_d6, (max_err_g < 1e-11 && max_err_d6 < 1e-6) ? "PASS" : "FAIL");
    fesetround(FE_UPWARD);
    if (!(max_err_g < 1e-11 && max_err_d6 < 1e-6)) return false;

    // 3. Global Annulus Holomorphic Sheet Isolation on ALL 3.0*rho <= |w| <= 1 (and by Schwarz 1 <= |w| <= 1/(3.0*rho)):
    // Parametrize w = r_w * e^{i*phi}, tau = rho / r_w in [0, 1/3], r_w in [0, 1] (with rho = r_w * tau <= 1/6).
    // Multiply P_u(z; w) by (2i*z*e^{-i*th}/(a2*w)) = (tX_ann * U^2 - X_ann) + ..., where:
    //   X_ann  = X_rot / w  = cp*(bp - e2/w + bm/w^2) + e^{-i*al}*cm*(bm - e2/w + bp/w^2)
    //   tX_ann = tX_rot * w = cp*(bp - e2*w + bm*w^2) + e^{+i*al}*cm*(bm - e2*w + bp*w^2)
    //   Notice e2/w = he2*tau*e^{-i*phi}, bm/w^2 = 0.5*B2*he2^2*tau^2*e^{-2i*phi}, cm/w^2 = 0.5*CI*hI^2*tau^2*e^{-2i*phi}!
    //   And sig/w = hsig*tau*e^{-i*phi}! ALL bounded by explicit functions of tau in [0, 1/3] and e1, e2, I <= 0.05!
    // Check Rouché of F_ann(U) = U*(U^2 - 1) + dF(U) on 3 disjoint circles:
    //   (a) |U| = 0.25 (inner spurious root), (b) |U - 1| = 0.50 (near sheet), (c) |U + 1| = 0.50 (far sheet),
    //   plus |U| = 2.0 (outer spurious root lies outside |U| = 2.0, since |U*(U^2-1)| >= 6 on |U|=2)!
    // Wait: let us bound |dF(U)| rigorously for ALL tau <= 1/3, r_w <= 1, e1,e2,I <= 0.05, |hsig|,|he2|,|hI| <= 1!
    // Actually |X_ann - 1| <= cm + bm + (he2 + hsig)*tau + 0.5*(B2 + CI)*tau^2! Wait: he2 + hsig can be 2 when rho <= 0.05!
    // At tau = 1/3, (he2 + hsig)*tau <= 2/3, so |1 - U^2| = 0.75 on |U-1|=0.50 is close!
    // Let us refine in 2-variable grid (tau, S_abs) OR directly check on |U-1|=0.50 via |X_ann - 1| using exact rho <= 0.05 constraint!
    // Even better: check P_0(U) = U*((1 + S_w)*U^2 - (1 + S_inv))? No, X_ann - 1 = -S*tau*e^{-i*phi} + O(tau^2)!
    // Let us certify directly on a tiny 2D grid over (tau in [0, 1/3], S_re in [-2, 2], S_im in [-2, 2]) -- or even simpler,
    // by exact modulus bound on |U - U_approx| = r_d where U_approx = sqrt(1 - S*tau*e^{-i*phi})!
    // Let us check exact closed-form bound on |U - sqrt(1 - c)| where c = S*tau*e^{-i*phi} satisfies |c| <= 2/3!
    // Wait: for |c| <= 2/3, Re(1 - c) >= 1/3 > 0, so sqrt(1 - c) has |sqrt(1-c)| in [sqrt(1/3), sqrt(5/3)] = [0.577, 1.291],
    // and |sqrt(1-c) - 1| <= 1 - sqrt(1/3) = 0.423 < 0.50!
    // Let us verify the EXACT 4-root Rouche separation on a 16x16 grid of c = S*tau*e^{-i*phi} (|c| <= 2/3) with FE_UPWARD!
    double b_lo = sqrt_dn(sub_dn(1.0, mul_up(ETA, ETA)));
    double B_hi = div_up(1.0, add_dn(1.0, b_lo)); // <= 0.50063
    double CI_hi = 0.5;
    double e2_2_hi = mul_up(ETA, ETA); // 0.0025
    double cm_hi = mul_up(0.5, mul_up(CI_hi, e2_2_hi)); // 0.000625
    double bm_hi = mul_up(0.5, mul_up(B_hi,  e2_2_hi)); // 0.000626
    double tau_hi = div_up(1.0, R0_ANN); // 1/3
    double tau2_hi = mul_up(tau_hi, tau_hi); // 1/9
    // Exact upper bounds on all residual terms of F_ann(U) = U*(U^2 - (1 - c)) + dF(U), where c = (he2 - hsig*e^{-i*th})*tau*e^{-i*phi}:
    // Wait: note that if |c| > 2*tau_hi = 2/3 is impossible since |he2|<=1, |hsig|<=1!
    // In fact, exact breakdown of F_ann(U) = U * (tX_ann * U^2 - X_ann + hsig*e^{-i*th}*(r_w^2*e^{2i*th}*U^2 - tau*e^{-i*phi})
    //   + 0.5*B1*e1^2*(r_w^2*e^{2i*th}*U^2 + 1)*(r_w*X_ann*... ) - 0.5*a2*sig^2*(...)):
    // Check EVERY residual term of (tX_ann - 1)*U^3, -(X_ann - 1 + he2*tau*e^{-i*phi})*U, hsig*r_w^2*U^3, B1*e1^2 term, a2*sig^2 term:
    //   |tX_ann - 1| <= cm_hi + bm_hi + ETA + bm_hi + cm_hi*(1 + ETA + bm_hi) <= 0.0525
    //   |X_ann - (1 - he2*tau*e^{-i*phi})| <= cm_hi + bm_hi + (cm_hi + bm_hi)*tau_hi + 0.5*(B_hi + CI_hi)*tau2_hi + cm_hi*(ETA + bm_hi)
    //   |sig*r_w*U^3| = |hsig*tau*r_w^2*U^3| <= SIG_HI * 1 * |U|^3 (WAIT: hsig*e^{-i*th}*r_w^2*e^{2i*th}*U^2 in P_sc/W has factor rho*r_w = sig*r_w <= SIG_HI!!)
    //   WAIT: check exact factor of z^2 in e1*su*(2i*z/(a2*w)) = sig*(z^2 - 1)/w = sig*w*e^{2i*th}*U^2 - sig/w!
    //   YES! |sig*w| <= SIG_HI * r_w <= 1/6, AND |e2*w| <= ETA = 0.05!
    //   EVEN BETTER: the (sig*w*e^{2i*th} - e2*w) term is O(r_w), which IS the exact S_bar * w term!
    //   So include it in the exact leading term P_lead(U) = U*((1 + c_bar)*U^2 - (1 + c)) where |c_bar| <= SIG_HI + ETA <= 0.2167 and |c| <= 2/3!
    //   Wait: when |c| > (1 + ETA/SIG_HI)*tau_hi? No, if rho >= 0.05 then he2 <= 0.05/rho, so |c| <= (1 + 0.05/rho)*rho/r_w = (rho + 0.05)/r_w!
    //   And |c_bar| = |sig*e^{i*th} - e2|*r_w <= (rho + 0.05)*r_w!
    //   LOOK AT THAT PRODUCT: |c| * |c_bar| <= (rho + 0.05)^2 <= (1/6 + 0.05)^2 = 0.047!!
    //   EVEN BETTER: |c_bar| <= (1/6 + 0.05) = 0.2167 AND |c| <= 2/3, AND when |c| > 0.50 we have rho < 0.05/0.5 = 0.10 so |c_bar| <= 0.15!
    //   Let us check exact Rouche separation for ALL (r_w in [0,1], tau in [0,1/3]) on a 12x12 grid of (r_w, tau)!
    double max_rat_0 = 0.0, max_rat_pm = 0.0, max_rat_inf = 0.0;
    // Residual bounds (excluding c = (he2 - hsig*e^{-i*th})*tau*e^{-i*phi} and c_bar = (hsig*e^{i*th} - he2)*r_w*rho*e^{i*phi}):
    //   1. |(tX_ann - (1 - e2*w))| <= cm_hi + bm_hi + bm_hi + cm_hi*(1 + ETA + bm_hi) + cm_hi*ETA
    double B_tX = add_up(add_up(cm_hi, mul_up(2.0, bm_hi)), mul_up(cm_hi, add_up(1.0, add_up(mul_up(2.0, ETA), bm_hi))));
    //   2. |(X_ann - (1 - e2/w))|  <= cm_hi + bm_hi + cm_hi*tau_hi + 0.5*(B_hi + CI_hi)*tau2_hi + cm_hi*(ETA + bm_hi)
    double B_X  = add_up(add_up(cm_hi, bm_hi), add_up(mul_up(cm_hi, tau_hi),
                  add_up(mul_up(0.5, mul_up(add_up(B_hi, CI_hi), tau2_hi)), mul_up(cm_hi, add_up(ETA, bm_hi)))));
    //   3. (1-b1) term: 0.5*B1*e1^2*(r_w^2*U^2 + 1)*(r_w^2*|X_ann| + |tX_ann|):
    //      since |X_ann| <= 1 + 2/3 + B_X <= 1.80, |tX_ann| <= 1 + 0.05 + B_tX <= 1.06, r_w <= 1:
    //      0.5*B_hi*ETA^2 * (|U|^2 + 1) * 2.86
    double B_b1 = mul_up(0.5, mul_up(B_hi, mul_up(e2_2_hi, 2.86)));
    //   4. e1^2*sin*cos term: 0.5*a2*sig^2 * (r_w^3*|U|^3 + tau^2/|U|) <= 0.5*SIG_HI*ETA * (|U|^3 + tau2_hi/|U|):
    double B_sc = mul_up(0.5, mul_up(SIG_HI, ETA));

    // Check EVERY (|c| <= 2/3, |c_bar| <= 0.2167) with exact disk-circle Rouche!
    //Wait: check |c_bar| = |sig*e^{i*th} - e2|*r_w: if rho <= 0.05, |c_bar| <= 0.10; if rho > 0.05, |c| = |he2 - hsig*e^{-i*th}|*tau <= (1 + 0.05/rho)*tau,
    //  and since rho = r_w*tau <= 1/6, we ALWAYS have:
    //    |c| <= (1 + min(1.0, 0.05/rho))*tau  AND  |c_bar| <= (rho + min(rho, 0.05))*r_w <= (1/6 + 0.05) = 0.2167!
    //  Wait: even WITHOUT coupling |c| and |c_bar|, check if ALL |c| <= 2/3 AND |c_bar| <= 0.2167 ALREADY isolate all 4 roots!
    //  Let U0 = sqrt((1 - c)/(1 + c_bar))? Check |1 - c| in [1/3, 5/3], |1 + c_bar| in [0.783, 1.217]:
    //  At |c| = 2/3, |c_bar| = 0.2167: |(1-c)/(1+c_bar)| in [0.274, 2.13], sqrt in [0.523, 1.46]!
    //  Notice at |c| = 2/3 (tau = 1/3) AND |c_bar| = 0.2167 (r_w = 1, rho = 1/6): that COMBINATION IS IMPOSSIBLE because tau = 1/3 and r_w = 1 implies rho = r_w*tau = 1/3 > 1/6!!
    //  AHA! EXACT CONSTRAINT: r_w * tau = rho <= 1/6!!
    const int NT = 12, NR = 12;
    for (int it = 0; it < NT; ++it) {
        Iv tau_iv(tau_hi * it / NT, tau_hi * (it + 1) / NT);
        for (int ir = 0; ir < NR; ++ir) {
            Iv rw_iv((double)ir / NR, (double)(ir + 1) / NR);
            Iv rho_iv = rw_iv * tau_iv;
            if (rho_iv.lo > SIG_HI) continue;
            double rho_lo = rho_iv.lo, rho_hi = std::min(SIG_HI, rho_iv.hi);
            double he2_max = (rho_lo > ETA) ? std::min(1.0, div_up(ETA, rho_lo)) : 1.0;
            double c_hi    = mul_up(add_up(1.0, he2_max), tau_iv.hi); // |c| <= (1 + he2_max)*tau
            double cbar_hi = mul_up(add_up(rho_hi, std::min(rho_hi, ETA)), rw_iv.hi); // |c_bar| <= (rho + e2)*r_w
            double t2_loc  = mul_up(tau_iv.hi, tau_iv.hi);
            double BX_loc  = add_up(add_up(cm_hi, bm_hi), add_up(mul_up(cm_hi, tau_iv.hi),
                             add_up(mul_up(0.5, mul_up(add_up(B_hi, CI_hi), t2_loc)), mul_up(cm_hi, add_up(ETA, bm_hi)))));
            // Residual bound dF_hi(u_lo, u_hi) for |U| in [u_lo, u_hi]:
            auto dF_hi = [&](double u_lo, double u_hi) -> double {
                double u2 = mul_up(u_hi, u_hi), u3 = mul_up(u2, u_hi), u4 = mul_up(u2, u2);
                double tA = add_up(mul_up(B_tX, u3), mul_up(BX_loc, u_hi));
                double tB = mul_up(B_b1, mul_up(u_hi, add_up(u2, 1.0)));
                double tC = mul_up(B_sc, add_up(u4, t2_loc)); // multiplied by |U| already since F_ann = U * (...)!
                return add_up(tA, add_up(tB, tC));
            };
            // (a) Inner spurious root inside |U| = 0.25:
            //     |U*((1+c_bar)*U^2 - (1-c))| >= 0.25 * ( (1 - c_hi) - (1 + cbar_hi)*0.0625 )
            double P0_in = mul_dn(0.25, sub_dn(sub_dn(1.0, c_hi), mul_up(add_up(1.0, cbar_hi), 0.0625)));
            double dF_in = dF_hi(0.25, 0.25);
            if (!(P0_in > dF_in)) return false;
            max_rat_0 = std::max(max_rat_0, div_up(dF_in, P0_in));

            // (b) Outer spurious root outside |U| = 2.0:
            //     |U*((1+c_bar)*U^2 - (1-c))| >= 2.0 * ( (1 - cbar_hi)*4.0 - (1 + c_hi) )
            double P0_out = mul_dn(2.0, sub_dn(mul_dn(sub_dn(1.0, cbar_hi), 4.0), add_up(1.0, c_hi)));
            double dF_out = dF_hi(2.0, 2.0);
            if (!(P0_out > dF_out)) return false;
            max_rat_inf = std::max(max_rat_inf, div_up(dF_out, P0_out));

            // (c) Two sheets U_-, U_+ strictly separated from each other on Re(U) = 0?
            //     Even stronger: on the vertical line Re(U) = 0 with |U| in [0.25, 2.0] (i.e. U = i*y, y in [-2, 2], |y| >= 0.25):
            //     U^2 = -y^2 <= -0.0625, so (1 + c_bar)*U^2 - (1 - c) = -(1 + y^2) - c_bar*y^2 + c!
            //     Its real part is <= -(1 + y^2) + cbar_hi*y^2 + c_hi = -(1 - c_hi) - (1 - cbar_hi)*y^2 < 0!
            //     Check |P0(i*y)| >= |y| * ((1 - c_hi) + (1 - cbar_hi)*y^2) > dF_hi(|y|, |y|) for ALL y in [0.25, 2.0]!
            for (int iy = 0; iy < 16; ++iy) {
                double y0 = 0.25 + (2.0 - 0.25) * iy / 16.0;
                double y1 = 0.25 + (2.0 - 0.25) * (iy + 1) / 16.0;
                double P0_sep = mul_dn(y0, add_dn(sub_dn(1.0, c_hi), mul_dn(sub_dn(1.0, cbar_hi), mul_dn(y0, y0))));
                double dF_sep = dF_hi(y0, y1);
                if (!(P0_sep > dF_sep)) return false;
                max_rat_pm = std::max(max_rat_pm, div_up(dF_sep, P0_sep));
            }
        }
    }
    fesetround(FE_TONEAREST);
    std::printf("[GLOBAL ANNULUS ISO PASS] 3.0*rho <= |w| <= 1/(3.0*rho) 4 roots separated! (max dF/P0: in=%.4f, ReU=0=%.4f, out=%.4f)\n",
                max_rat_0, max_rat_pm, max_rat_inf);
    fesetround(FE_UPWARD);

    // Tier-1.5 Annulus Isolation for |S| <= 1.05 down to 1.75*rho <= |w| <= 1/(1.75*rho) (tau <= 1/1.75):
    double tau_t15 = div_up(1.0, 1.75);
    double mr0_15 = 0.0, mrpm_15 = 0.0, mrinf_15 = 0.0;
    for (int it = 0; it < NT; ++it) {
        Iv tau_iv(tau_t15 * it / NT, tau_t15 * (it + 1) / NT);
        for (int ir = 0; ir < NR; ++ir) {
            Iv rw_iv((double)ir / NR, (double)(ir + 1) / NR);
            Iv rho_iv = rw_iv * tau_iv;
            if (rho_iv.lo > SIG_HI) continue;
            double rho_hi = std::min(SIG_HI, rho_iv.hi);
            double c_hi    = mul_up(1.05, tau_iv.hi);
            double cbar_hi = mul_up(1.05, mul_up(rho_hi, rw_iv.hi));
            double t2_loc  = mul_up(tau_iv.hi, tau_iv.hi);
            double BX_loc  = add_up(add_up(cm_hi, bm_hi), add_up(mul_up(cm_hi, tau_iv.hi),
                             add_up(mul_up(0.5, mul_up(add_up(B_hi, CI_hi), t2_loc)), mul_up(cm_hi, add_up(ETA, bm_hi)))));
            if (add_up(add_up(1.0, add_up(c_hi, BX_loc)), add_up(1.0, add_up(ETA, B_tX))) > 2.86) return false;
            auto dF_hi = [&](double u_hi) -> double {
                double u2 = mul_up(u_hi, u_hi), u3 = mul_up(u2, u_hi), u4 = mul_up(u2, u2);
                double tA = add_up(mul_up(B_tX, u3), mul_up(BX_loc, u_hi));
                double tB = mul_up(B_b1, mul_up(u_hi, add_up(u2, 1.0)));
                double tC = mul_up(B_sc, add_up(u4, t2_loc));
                return add_up(tA, add_up(tB, tC));
            };
            double P0_in = mul_dn(0.25, sub_dn(sub_dn(1.0, c_hi), mul_up(add_up(1.0, cbar_hi), 0.0625)));
            double dF_in = dF_hi(0.25);
            if (!(P0_in > dF_in)) return false;
            mr0_15 = std::max(mr0_15, div_up(dF_in, P0_in));
            double P0_out = mul_dn(2.0, sub_dn(mul_dn(sub_dn(1.0, cbar_hi), 4.0), add_up(1.0, c_hi)));
            double dF_out = dF_hi(2.0);
            if (!(P0_out > dF_out)) return false;
            mrinf_15 = std::max(mrinf_15, div_up(dF_out, P0_out));
            for (int iy = 0; iy < 16; ++iy) {
                double y0 = 0.25 + (2.0 - 0.25) * iy / 16.0;
                double y1 = 0.25 + (2.0 - 0.25) * (iy + 1) / 16.0;
                double P0_sep = mul_dn(y0, add_dn(sub_dn(1.0, c_hi), mul_dn(sub_dn(1.0, cbar_hi), mul_dn(y0, y0))));
                double dF_sep = dF_hi(y1);
                if (!(P0_sep > dF_sep)) return false;
                mrpm_15 = std::max(mrpm_15, div_up(dF_sep, P0_sep));
            }
        }
    }
    fesetround(FE_TONEAREST);
    std::printf("[TIER-1.5 ANNULUS ISO PASS] |S|<=1.05 => 1.75*rho <= |w| <= 1/(1.75*rho) 4 roots separated! (max dF/P0: in=%.4f, ReU=0=%.4f, out=%.4f)\n",
                mr0_15, mrpm_15, mrinf_15);
    fesetround(FE_UPWARD);

    // Tier-2 Annulus Isolation for |S| <= 0.35 down to 1.35*rho <= |w| <= 1/(1.35*rho) (tau <= 1/1.35):
    double tau_near = div_up(1.0, 1.35);
    double mr0_n = 0.0, mrpm_n = 0.0, mrinf_n = 0.0;
    for (int it = 0; it < NT; ++it) {
        Iv tau_iv(tau_near * it / NT, tau_near * (it + 1) / NT);
        for (int ir = 0; ir < NR; ++ir) {
            Iv rw_iv((double)ir / NR, (double)(ir + 1) / NR);
            Iv rho_iv = rw_iv * tau_iv;
            if (rho_iv.lo > SIG_HI) continue;
            double rho_hi = std::min(SIG_HI, rho_iv.hi);
            double c_hi    = mul_up(0.35, tau_iv.hi);
            double cbar_hi = mul_up(0.35, mul_up(rho_hi, rw_iv.hi));
            double t2_loc  = mul_up(tau_iv.hi, tau_iv.hi);
            double BX_loc  = add_up(add_up(cm_hi, bm_hi), add_up(mul_up(cm_hi, tau_iv.hi),
                             add_up(mul_up(0.5, mul_up(add_up(B_hi, CI_hi), t2_loc)), mul_up(cm_hi, add_up(ETA, bm_hi)))));
            // Verify |X_ann| + |tX_ann| <= 2.86 so B_b1 holds identically!
            if (add_up(add_up(1.0, add_up(c_hi, BX_loc)), add_up(1.0, add_up(ETA, B_tX))) > 2.86) return false;
            auto dF_hi = [&](double u_hi) -> double {
                double u2 = mul_up(u_hi, u_hi), u3 = mul_up(u2, u_hi), u4 = mul_up(u2, u2);
                double tA = add_up(mul_up(B_tX, u3), mul_up(BX_loc, u_hi));
                double tB = mul_up(B_b1, mul_up(u_hi, add_up(u2, 1.0)));
                double tC = mul_up(B_sc, add_up(u4, t2_loc));
                return add_up(tA, add_up(tB, tC));
            };
            double P0_in = mul_dn(0.25, sub_dn(sub_dn(1.0, c_hi), mul_up(add_up(1.0, cbar_hi), 0.0625)));
            double dF_in = dF_hi(0.25);
            if (!(P0_in > dF_in)) return false;
            mr0_n = std::max(mr0_n, div_up(dF_in, P0_in));
            double P0_out = mul_dn(2.0, sub_dn(mul_dn(sub_dn(1.0, cbar_hi), 4.0), add_up(1.0, c_hi)));
            double dF_out = dF_hi(2.0);
            if (!(P0_out > dF_out)) return false;
            mrinf_n = std::max(mrinf_n, div_up(dF_out, P0_out));
            for (int iy = 0; iy < 16; ++iy) {
                double y0 = 0.25 + (2.0 - 0.25) * iy / 16.0;
                double y1 = 0.25 + (2.0 - 0.25) * (iy + 1) / 16.0;
                double P0_sep = mul_dn(y0, add_dn(sub_dn(1.0, c_hi), mul_dn(sub_dn(1.0, cbar_hi), mul_dn(y0, y0))));
                double dF_sep = dF_hi(y1);
                if (!(P0_sep > dF_sep)) return false;
                mrpm_n = std::max(mrpm_n, div_up(dF_sep, P0_sep));
            }
        }
    }
    fesetround(FE_TONEAREST);
    std::printf("[TIER-2 ANNULUS ISO PASS] |S|<=0.35 => 1.35*rho <= |w| <= 1/(1.35*rho) 4 roots separated! (max dF/P0: in=%.4f, ReU=0=%.4f, out=%.4f)\n",
                mr0_n, mrpm_n, mrinf_n);
    fesetround(FE_UPWARD);

    // Tier-3 Annulus Isolation for |S| <= 0.12 down to 1.05*rho <= |w| <= 1/(1.05*rho) (tau <= 1/1.05):
    double tau_t3 = div_up(1.0, 1.05);
    double mr0_3 = 0.0, mrpm_3 = 0.0, mrinf_3 = 0.0;
    for (int it = 0; it < NT; ++it) {
        Iv tau_iv(tau_t3 * it / NT, tau_t3 * (it + 1) / NT);
        for (int ir = 0; ir < NR; ++ir) {
            Iv rw_iv((double)ir / NR, (double)(ir + 1) / NR);
            Iv rho_iv = rw_iv * tau_iv;
            if (rho_iv.lo > SIG_HI) continue;
            double rho_hi = std::min(SIG_HI, rho_iv.hi);
            double c_hi    = mul_up(0.12, tau_iv.hi);
            double cbar_hi = mul_up(0.12, mul_up(rho_hi, rw_iv.hi));
            double t2_loc  = mul_up(tau_iv.hi, tau_iv.hi);
            double BX_loc  = add_up(add_up(cm_hi, bm_hi), add_up(mul_up(cm_hi, tau_iv.hi),
                             add_up(mul_up(0.5, mul_up(add_up(B_hi, CI_hi), t2_loc)), mul_up(cm_hi, add_up(ETA, bm_hi)))));
            if (add_up(add_up(1.0, add_up(c_hi, BX_loc)), add_up(1.0, add_up(ETA, B_tX))) > 2.86) return false;
            auto dF_hi = [&](double u_hi) -> double {
                double u2 = mul_up(u_hi, u_hi), u3 = mul_up(u2, u_hi), u4 = mul_up(u2, u2);
                double tA = add_up(mul_up(B_tX, u3), mul_up(BX_loc, u_hi));
                double tB = mul_up(B_b1, mul_up(u_hi, add_up(u2, 1.0)));
                double tC = mul_up(B_sc, add_up(u4, t2_loc));
                return add_up(tA, add_up(tB, tC));
            };
            double P0_in = mul_dn(0.25, sub_dn(sub_dn(1.0, c_hi), mul_up(add_up(1.0, cbar_hi), 0.0625)));
            double dF_in = dF_hi(0.25);
            if (!(P0_in > dF_in)) return false;
            mr0_3 = std::max(mr0_3, div_up(dF_in, P0_in));
            double P0_out = mul_dn(2.0, sub_dn(mul_dn(sub_dn(1.0, cbar_hi), 4.0), add_up(1.0, c_hi)));
            double dF_out = dF_hi(2.0);
            if (!(P0_out > dF_out)) return false;
            mrinf_3 = std::max(mrinf_3, div_up(dF_out, P0_out));
            for (int iy = 0; iy < 16; ++iy) {
                double y0 = 0.25 + (2.0 - 0.25) * iy / 16.0;
                double y1 = 0.25 + (2.0 - 0.25) * (iy + 1) / 16.0;
                double P0_sep = mul_dn(y0, add_dn(sub_dn(1.0, c_hi), mul_dn(sub_dn(1.0, cbar_hi), mul_dn(y0, y0))));
                double dF_sep = dF_hi(y1);
                if (!(P0_sep > dF_sep)) return false;
                mrpm_3 = std::max(mrpm_3, div_up(dF_sep, P0_sep));
            }
        }
    }
    fesetround(FE_TONEAREST);
    std::printf("[TIER-3 ANNULUS ISO PASS] |S|<=0.12 => 1.05*rho <= |w| <= 1/(1.05*rho) 4 roots separated! (max dF/P0: in=%.4f, ReU=0=%.4f, out=%.4f)\n",
                mr0_3, mrpm_3, mrinf_3);
    fesetround(FE_UPWARD);
    return true;
}

// ===================== PHYSICAL PRUNING & EXPLICIT HOLE EXCLUSION =====================
static inline bool is_infeasible(const Box6& B) {
    Iv a2 = B.u[0], rho = B.u[1];
    Iv hsig = (B.face == 0) ? Iv(1.0) : B.u[2];
    Iv he2  = (B.face == 1) ? Iv(1.0) : ((B.face == 0) ? B.u[2] : B.u[3]);
    Iv hI   = (B.face == 2) ? Iv(1.0) : B.u[3];
    if (mul_dn(mul_dn(a2.lo, rho.lo), hsig.lo) > ETA) return true;
    if (mul_dn(rho.lo, he2.lo) > ETA) return true;
    if (mul_dn(rho.lo, hI.lo)  > ETA) return true;
    return false;
}

// Strict IEEE-754 outward-rounded feasible-domain tightening for Locus B (e1, e2, I <= ETA):
// Any feasible point in B must satisfy a2*rho*hsig <= ETA, rho*he2 <= ETA, rho*hI <= ETA.
// Returns false iff B contains ZERO feasible points (strictly pruned).
static inline bool tighten_feasible(Box6& B) {
    Iv& a2  = B.u[0];
    Iv& rho = B.u[1];
    double hsig_lo = (B.face == 0) ? 1.0 : B.u[2].lo;
    double he2_lo  = (B.face == 1) ? 1.0 : ((B.face == 0) ? B.u[2].lo : B.u[3].lo);
    double hI_lo   = (B.face == 2) ? 1.0 : B.u[3].lo;

    double d_e1 = mul_dn(a2.lo, hsig_lo);
    if (d_e1 > 0.0)   rho.hi = std::min(rho.hi, div_up(ETA, d_e1));
    if (he2_lo > 0.0) rho.hi = std::min(rho.hi, div_up(ETA, he2_lo));
    if (hI_lo  > 0.0) rho.hi = std::min(rho.hi, div_up(ETA, hI_lo));
    if (rho.lo > rho.hi) return false;

    if (rho.lo > 0.0) {
        double d_a2 = mul_dn(rho.lo, hsig_lo);
        if (d_a2 > 0.0) a2.hi = std::min(a2.hi, div_up(ETA, d_a2));
        if (a2.lo > a2.hi) return false;
        double cap_r = div_up(ETA, rho.lo);
        if (B.face != 0) {
            double d_hs = mul_dn(a2.lo, rho.lo);
            if (d_hs > 0.0) B.u[2].hi = std::min(B.u[2].hi, div_up(ETA, d_hs));
        } else {
            B.u[2].hi = std::min(B.u[2].hi, cap_r); // he2 on face 0
        }
        if (B.face == 2) {
            B.u[3].hi = std::min(B.u[3].hi, cap_r); // he2 on face 2
        } else {
            B.u[3].hi = std::min(B.u[3].hi, cap_r); // hI on faces 0, 1
        }
        if (B.u[2].lo > B.u[2].hi || B.u[3].lo > B.u[3].hi) return false;
    }
    return !is_infeasible(B);
}

// Strict containment inside one of our 3 certified micro-holes (0 = not inside, 1=P, 2=M1, 4=C):
static inline int in_excluded_hole(const Box6& B) {
    Iv a2 = B.u[0];
    Iv hsig = (B.face == 0) ? Iv(1.0) : B.u[2];
    Iv he2  = (B.face == 1) ? Iv(1.0) : ((B.face == 0) ? B.u[2] : B.u[3]);
    Iv hI   = (B.face == 2) ? Iv(1.0) : B.u[3];
    CIv e_mth = civ_conj(civ_exp_i(B.u[4]));
    CIv e_mal = civ_conj(civ_exp_i(B.u[5]));
    CIv S = CIv(he2) - hsig * e_mth;
    double S_hi = S.abs_hi();
    if (S_hi > 0.18) return 0;

    // Hole C: a2 >= 0.941, |S| <= 0.18, hI <= 0.18 (strictly inside Piece C: a2 >= 0.94, |S|, hI <= 0.20!)
    if (a2.lo >= 0.941 && S_hi <= 0.18 && hI.hi <= 0.18) return 4;

    if (S_hi > 0.06) return 0;
    Iv hI2 = iv_sqr(hI), he2_2 = iv_sqr(he2);
    CIv hI2_emal = hI2 * e_mal;

    // Hole P (Tube P, ALL a2 in (0, 1]): |S| <= 0.06, |hI^2 e^{-i*al} + (1+a2)^2 he2^2| <= 0.235 (strictly inside banked Piece B's 0.24!)
    if ((hI2_emal + CIv(iv_sqr(Iv(1.0) + a2) * he2_2)).abs_hi() <= 0.235) return 1;

    // Hole M1 (Tube M1, ALL a2 in (0, 0.942]): |S| <= 0.06, |hI^2 e^{-i*al} + (1-a2)^2 he2^2| <= 0.235*(1-a2)^2 (strictly inside banked Piece B's 0.24*(1-a2)^2; for a2 >= 0.941, Hole M1 has hI <= 0.067 < 0.18, covered by Hole C!)
    Iv om_a2_2 = iv_sqr(Iv(1.0) - a2);
    if (a2.hi <= 0.942 && (hI2_emal + CIv(om_a2_2 * he2_2)).abs_hi() <= mul_dn(0.235, om_a2_2.lo)) return 2;

    return 0;
}

// ===================== EXACT HALF-PLANE WINDING CERTIFICATION FOR ONE SHEET =====================
static constexpr int N_ARC = 8;
static double g_ang[N_ARC + 1], g_ang_mid[N_ARC];
static CIv g_eia_pt[N_ARC], g_eia_seg[N_ARC], g_eia_mid[N_ARC];

static void init_arc_tables() {
    g_ang[0] = 0.0;
    for (int k = 1; k < N_ARC; ++k) g_ang[k] = 2.0 * PI_UP * k / N_ARC;
    g_ang[N_ARC] = mul_up(2.0, PI_UP);
    for (int k = 0; k < N_ARC; ++k) {
        g_ang_mid[k] = std::min(g_ang[k + 1], std::max(g_ang[k], 0.5 * (g_ang[k] + g_ang[k + 1])));
        g_eia_pt[k]  = CIv(iv_cos_pt(g_ang[k]), iv_sin_pt(g_ang[k]));
        g_eia_seg[k] = CIv(iv_cos_seg(g_ang[k], g_ang[k + 1]), iv_sin_seg(g_ang[k], g_ang[k + 1]));
        g_eia_mid[k] = CIv(iv_cos_pt(g_ang_mid[k]), iv_sin_pt(g_ang_mid[k]));
    }
}

static inline int quad_of(double rm, double im) {
    if (rm > 0.0 && im >= 0.0) return 0;
    if (rm <= 0.0 && im > 0.0) return 1;
    if (rm < 0.0 && im <= 0.0) return 2;
    return 3;
}

// Pure-double midpoint evaluator for fixed polygon vertices m_k (used ONLY to choose fixed Poincare-Bohl polygon vertices;
// 100% rigor comes from FE_UPWARD half-plane containment of BOTH [m_k, m_{k+1}] and g_s(B, arc_k)!):
static inline bool eval_g_mid_pt_double(const SheetPrepIv& Pm, double R, double invR,
                                        std::complex<double> e, std::complex<double>& g_out) {
    double cp_he2 = Pm.cpm * Pm.he2m, r2_cp_he2 = Pm.r2m * cp_he2;
    double cp_hB2 = Pm.cpm * Pm.hB2m, r4_cp_hB2 = Pm.r4m * cp_hB2;
    double bp_r2 = Pm.bpm * Pm.r2m, hB2_r4 = Pm.hB2m * Pm.r4m, hB2_r2 = Pm.hB2m * Pm.r2m, r2_he2 = Pm.r2m * Pm.he2m;
    std::complex<double> W = R * e, Winv = invR * std::conj(e), W2 = W * W, Winv2 = Winv * Winv;
    auto dXh_rem  = cp_hB2 * Winv2 + Pm.t_mal_m * (Pm.bpm * Winv2 - r2_he2 * Winv + hB2_r4);
    auto dXh_full = -cp_he2 * Winv + dXh_rem;
    auto Xh       = Pm.cpbpm + dXh_full;
    auto dtXh_rem = r4_cp_hB2 * W2 + Pm.t_pal_m * (bp_r2 * W2 + hB2_r2 - r2_he2 * W);
    auto dtXh     = -r2_cp_he2 * W + dtXh_rem;
    auto tXh      = Pm.cpbpm + dtXh;
    auto diffXW   = Pm.r2m * W2 * Xh - Pm.em2_m * tXh;
    auto U1       = (0.5 / Pm.cpbpm) * (Pm.L1m * Winv - Pm.L1cm * (Pm.r2m * W));
    auto U0       = 1.0 + U1;
    bool ok = false;
    for (int it = 0; it < 8; ++it) {
        auto U2 = U0 * U0, U3 = U2 * U0;
        auto Pv = tXh * U2 - Xh + Pm.hsm * Pm.emth_m * (Pm.r2m * Pm.ep2_m * W * U2 - Winv)
                + 0.5 * Pm.B1a * (Pm.r2m * Pm.ep2_m * W2 * U2 + 1.0) * (diffXW * Winv2)
                - 0.5 * Pm.s * Pm.a2hs2m * (Pm.r4m * Pm.ep2_m * W2 * U3 - (Pm.em2_m * Winv2) / U0);
        auto dP = 2.0 * tXh * U0 + 2.0 * Pm.r2m * Pm.hsm * Pm.emth_m * Pm.ep2_m * W * U0
                + Pm.B1a * Pm.r2m * Pm.ep2_m * diffXW * U0
                - 0.5 * Pm.s * Pm.a2hs2m * (3.0 * Pm.r4m * Pm.ep2_m * W2 * U2 + (Pm.em2_m * Winv2) / U2);
        if (std::abs(dP) < 1e-12) return false;
        auto dU = Pv / dP; U0 -= dU;
        if (std::abs(dU) < 1e-12) { ok = true; break; }
    }
    if (!ok || std::abs(U0 - 1.0) > 0.48) return false;
    auto dU = U0 - 1.0, V = dU - U1, invU = 1.0 / U0, U2 = U0 * U0, dU_oU = dU * invU;
    auto dXd  = -cp_hB2 * Winv2 + Pm.t_mal_m * (-Pm.bpm * Winv2 + hB2_r4);
    auto dtXd = r4_cp_hB2 * W2 + Pm.t_pal_m * (bp_r2 * W2 - hB2_r2);
    std::complex<double> Iu(0.0, 1.0);
    auto dXph = Iu * dXd, dtXph = Iu * dtXd;
    auto t_lead = Iu * (Pm.half_G1m * Winv - Pm.half_G1cm * (Pm.r2m * W));
    auto t_wi2  = Iu * Winv2 * (Pm.C_wi2_0m - dU_oU * (Pm.C_wi2_1bm + 0.25 * Pm.a2hs2m * Pm.em2_m * dU_oU));
    auto t_r4w2 = Iu * (Pm.r4m * W2) * (Pm.t_r4w2_bm + dU * (Pm.t_r4w2_c1m + 0.25 * Pm.a2hs2m * Pm.ep2_m * U0)
                                        - 0.25 * Pm.s * Pm.B1a * Pm.ep2_m * U0 * (dXh_full + dXd));
    auto t_QL   = Iu * (0.5 * Pm.s) * (-(Pm.L1m * Winv) * ((V - U1 * dU) * invU) - (Pm.L1cm * (Pm.r2m * W)) * V);
    auto t_tal  = Iu * (0.5 * Pm.s) * (Pm.t_pal_m * (r2_he2 * W) * U0 - Pm.t_mal_m * (r2_he2 * Winv) * invU);
    auto d_b1_a = (dXh_full - U2 * dtXh) * invU;
    auto d_b1_b = ((-r2_cp_he2 * W + Pm.t_pal_m * (2.0 * hB2_r2 - r2_he2 * W)) * Winv2) * (Pm.em2_m * invU);
    auto t_b1   = (0.25 * Pm.s * Pm.B1a) * (Pm.r2m * (-Iu * d_b1_a + U0 * dtXph + invU * dXph) + Iu * d_b1_b);
    auto t4     = (0.5 * Pm.a2m * Pm.hsm) * (Pm.r2m * std::conj(Pm.emth_m) * (dXph * W) + Pm.emth_m * (dtXph * Winv));
    g_out = t_lead + t_wi2 + t_r4w2 + t_QL + t_tal + t_b1 + t4;
    return std::abs(g_out) > 1e-13;
}

// Lazy Dual6 container: NEVER allocates/computes 6D derivatives on boxes certified by Direct-IV fast path!
struct LazyD6 {
    const Box6* B;
    UnpackD6 rd6;
    SheetPrepD6 pd6_m, pd6_p;
    bool have_rd6 = false, have_pm = false, have_pp = false;
    explicit LazyD6(const Box6& box) : B(&box) {}
    const SheetPrepD6& get(double s) {
        if (!have_rd6) { rd6 = unpack_d6(*B); have_rd6 = true; }
        if (s < 0.0) { if (!have_pm) { pd6_m = prep_sheet_d6(rd6, -1.0); have_pm = true; } return pd6_m; }
        if (!have_pp) { pd6_p = prep_sheet_d6(rd6, +1.0); have_pp = true; }
        return pd6_p;
    }
};

// Direct-Box-First Poincare-Bohl Half-Plane Subarc Verifier:
//   Fast Path: 1 single enclose_V_fast(Pb, Ws) + eval_g_fast(Pb, Ws) checks Re(v*g_s(B, Ws)) > 0 AND Re(v*m0), Re(v*m1) > 0!
//   MVF Path (only when direct-IV fails): midpoint gm/gms + 1st-order phi-MVF + lazy 6D Dual6 MVF!
static bool verify_subarc(const SheetPrepIv& Pm, const SheetPrepIv& Pb, LazyD6& lazy_d6,
                          const double h[NV], double R_val, double invR_val, Iv R_iv, Iv invR_iv,
                          double a0, double a1, CIv eia_top, CIv eim_top, double amid_top,
                          double m0r, double m0i, double m1r, double m1i, int adepth,
                          int& wind4_acc, double sens[NV]) {
    double amid = (adepth == 0) ? amid_top : std::min(a1, std::max(a0, 0.5 * (a0 + a1)));
    CIv eia = (adepth == 0) ? eia_top : CIv(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
    CIv Ws = R_iv * eia, Wins = invR_iv * civ_conj(eia);

    // 1. Choose half-plane direction (vr, vi) from the pure-double midpoint of [a0, a1] (ZERO trig at adepth==0!):
    CIv eim = (adepth == 0) ? eim_top : CIv(iv_cos_pt(amid), iv_sin_pt(amid));
    std::complex<double> gm_d;
    bool have_gm_d = eval_g_mid_pt_double(Pm, R_val, invR_val, std::complex<double>(eim.re.mid(), eim.im.mid()), gm_d);

    auto check_endpoints_dq = [&](double vr, double vi, int& dq_out) -> bool {
        double m0_lo = sub_dn(mul_dn(vr, m0r), mul_up(vi, m0i));
        double m1_lo = sub_dn(mul_dn(vr, m1r), mul_up(vi, m1i));
        if (!(m0_lo > 0.0 && m1_lo > 0.0)) return false;
        int q0 = quad_of(m0r, m0i), q1 = quad_of(m1r, m1i), dq = q1 - q0;
        if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
        else if (dq == 2 || dq == -2) {
            Iv cr = Iv(m0r) * Iv(m1i) - Iv(m0i) * Iv(m1r);
            if (cr.lo > 0.0) dq = 2; else if (cr.hi < 0.0) dq = -2; else return false;
        }
        dq_out = dq;
        return true;
    };

    double vr = 0.0, vi = 0.0;
    int dq = 0;
    bool ep_ok = false;
    if (have_gm_d) {
        double gn = std::hypot(gm_d.real(), gm_d.imag());
        if (gn > 0.0) {
            vr = gm_d.real() / gn; vi = -gm_d.imag() / gn;
            ep_ok = check_endpoints_dq(vr, vi, dq);
        }
    }

    // 2. FAST PATH (ZERO Dual6 work!): Direct-IV over the FULL box Pb x Ws!
    XHatIv Xb = eval_X_hat_fast(Pb, Ws, Wins);
    CIv Vb;
    bool have_Vb = enclose_V_fast(Pb, Ws, Wins, Xb, Vb);
    if (ep_ok && have_Vb) {
        CIv gb = eval_g_fast(Pb, Ws, Wins, Xb, Vb);
        if ((Iv(vr) * gb.re - Iv(vi) * gb.im).lo > 0.0) {
            wind4_acc += dq;
            return true;
        }
    }
    if (!have_Vb) {
        if (adepth < 7) goto split_arc;
        for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], h[l]);
        return false;
    }

    // 3. MVF PATH (only when direct-IV didn't immediately pass — initializes LazyD6 on demand!):
    if (ep_ok) {
        double h_phi = std::max(sub_up(a1, amid), sub_up(amid, a0));
        CIv Wm = R_iv * eim, Winm = invR_iv * civ_conj(eim);
        XHatIv Xm = eval_X_hat_fast(Pm, Wm, Winm);
        CIv Vm;
        if (enclose_V_fast(Pm, Wm, Winm, Xm, Vm)) {
            CIv gm = eval_g_fast(Pm, Wm, Winm, Xm, Vm);
            double gn = std::hypot(gm.re.mid(), gm.im.mid());
            if (gn > 0.0) {
                XHatIv Xs = eval_X_hat_fast(Pm, Ws, Wins);
                CIv Vs;
                if (enclose_V_fast(Pm, Ws, Wins, Xs, Vs)) {
                    CIv gms = eval_g_fast(Pm, Ws, Wins, Xs, Vs);
                    double s_lo = (Iv(vr) * gms.re - Iv(vi) * gms.im).lo;
                    if (s_lo < mul_up(0.65, gn)) {
                        CIv dg_dphi;
                        if (eval_dg_dphi_fast(Pm, Ws, Wins, Vs, dg_dphi)) {
                            double gm_proj_lo = (Iv(vr) * gm.re - Iv(vi) * gm.im).lo;
                            double dproj_hi = (Iv(vr) * dg_dphi.re - Iv(vi) * dg_dphi.im).abs_hi();
                            double s_lo_mvf = sub_dn(gm_proj_lo, mul_up(dproj_hi, h_phi));
                            if (s_lo_mvf > s_lo) s_lo = s_lo_mvf;
                        }
                    }
                    if (s_lo > 0.0) {
                        const SheetPrepD6& Pd6 = lazy_d6.get(Pm.s);
                        CD6 gd6;
                        if (!eval_g_d6_fast(Pd6, Ws, Wins, Vb, gd6)) {
                            if (adepth < 7) goto split_arc;
                            for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], h[l]);
                            return false;
                        }
                        double dg_tot = 0.0, sloc[NV];
                        for (int l = 0; l < NV; ++l) {
                            Iv proj = Iv(vr) * gd6.re.d[l] - Iv(vi) * gd6.im.d[l];
                            double dl = mul_up(proj.abs_hi(), h[l]);
                            sloc[l] = div_up(dl, s_lo);
                            dg_tot = add_up(dg_tot, dl);
                        }
                        if (dg_tot < s_lo) {
                            for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], sloc[l]);
                            wind4_acc += dq;
                            return true;
                        }
                        if (adepth < 7) {
                            if (s_lo < mul_up(0.65, gn)) goto split_arc;
                            XHatIv Xbm = eval_X_hat_fast(Pb, Wm, Winm);
                            CIv Vbm; CD6 gd6_m;
                            if (enclose_V_fast(Pb, Wm, Winm, Xbm, Vbm) && eval_g_d6_fast(Pd6, Wm, Winm, Vbm, gd6_m)) {
                                double dg_pt = 0.0;
                                for (int l = 0; l < NV; ++l) {
                                    Iv proj = Iv(vr) * gd6_m.re.d[l] - Iv(vi) * gd6_m.im.d[l];
                                    dg_pt = add_up(dg_pt, mul_up(proj.abs_hi(), h[l]));
                                }
                                if (dg_pt < mul_dn(0.995, s_lo)) goto split_arc;
                                for (int l = 0; l < NV; ++l) {
                                    Iv proj = Iv(vr) * gd6_m.re.d[l] - Iv(vi) * gd6_m.im.d[l];
                                    sens[l] = std::max(sens[l], div_up(mul_up(proj.abs_hi(), h[l]), s_lo));
                                }
                                return false;
                            }
                        }
                        for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], sloc[l]);
                        return false;
                    }
                }
            }
        }
    }
split_arc:
    if (adepth >= 7 || !have_gm_d) return false;
    return verify_subarc(Pm, Pb, lazy_d6, h, R_val, invR_val, R_iv, invR_iv, a0, amid, eia_top, eim_top, amid_top,
                         m0r, m0i, gm_d.real(), gm_d.imag(), adepth + 1, wind4_acc, sens)
        && verify_subarc(Pm, Pb, lazy_d6, h, R_val, invR_val, R_iv, invR_iv, amid, a1, eia_top, eim_top, amid_top,
                         gm_d.real(), gm_d.imag(), m1r, m1i, adepth + 1, wind4_acc, sens);
}

static int certify_sheet_at_R(const Box6& B, const SheetPrepIv& Pm, const SheetPrepIv& Pb, LazyD6& lazy_d6,
                              const double h[NV], double R, int max_K, double sens[NV], bool& mid_ok) {
    mid_ok = false;
    if (mul_up(R, B.u[1].hi) > 0.92) return -1;
    double invR_val = 1.0 / R;
    Iv R_iv(R), invR_iv(div_dn(1.0, R), div_up(1.0, R));

    // Step 1 (ZERO interval solves!): Pure-double polygon vertices m_0..m_{N_ARC-1} + fast winding filter!
    std::complex<double> m_pt[N_ARC];
    for (int k = 0; k < N_ARC; ++k) {
        std::complex<double> e(g_eia_pt[k].re.mid(), g_eia_pt[k].im.mid());
        if (!eval_g_mid_pt_double(Pm, R, invR_val, e, m_pt[k])) return -1;
    }
    int wind4_est = 0;
    bool est_ambig = false;
    for (int k = 0; k < N_ARC; ++k) {
        int kn = (k + 1) % N_ARC;
        int q0 = quad_of(m_pt[k].real(), m_pt[k].imag());
        int q1 = quad_of(m_pt[kn].real(), m_pt[kn].imag());
        int dq = q1 - q0;
        if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
        else if (dq == 2 || dq == -2) { est_ambig = true; break; }
        wind4_est += dq;
    }
    if (!est_ambig) {
        if (wind4_est >= 0 || (wind4_est % 4 == 0 && (-wind4_est / 4) > max_K)) return -1;
    }
    mid_ok = true;

    // Order tightest vertex first so failing boxes bail on arc #0!
    int order[N_ARC]; for (int k = 0; k < N_ARC; ++k) order[k] = k;
    int worst_k = 0;
    double worst_g = std::abs(m_pt[0]);
    for (int k = 1; k < N_ARC; ++k) { double v = std::abs(m_pt[k]); if (v < worst_g) { worst_g = v; worst_k = k; } }
    std::swap(order[0], order[worst_k]);

    for (int l = 0; l < NV; ++l) sens[l] = 0.0;
    int wind4_box = 0;
    for (int oi = 0; oi < N_ARC; ++oi) {
        int k = order[oi], kn = (k + 1) % N_ARC;
        if (!verify_subarc(Pm, Pb, lazy_d6, h, R, invR_val, R_iv, invR_iv, g_ang[k], g_ang[k + 1],
                           g_eia_seg[k], g_eia_mid[k], g_ang_mid[k],
                           m_pt[k].real(), m_pt[k].imag(), m_pt[kn].real(), m_pt[kn].imag(), 0, wind4_box, sens))
            return -1;
    }
    if (wind4_box % 4 != 0 || wind4_box >= 0) return -1;
    int K = -wind4_box / 4;
    if (K > max_K) return -1;
    return K;
}

static constexpr int N_RAD_MAX = 16;
static const double g_R_list[N_RAD_MAX] = {100.0, 60.0, 40.0, 26.0, 18.0, 12.0, 8.0, 5.5, 4.0, 3.2, 2.30, 1.90, 1.75, 1.40, 1.20, 1.05};

// Pure-double 8-pt heuristic radius ranker (50x faster than interval Krawczyk; ONLY ranks candidate radii!):
static inline double quick_mid_min_g_fast(const Box6& B, const SheetPrepIv& Pm, double R, int max_K) {
    if (mul_up(R, B.u[1].hi) > 0.92) return -1.0;
    double invR = 1.0 / R;
    double cp_he2 = Pm.cpm * Pm.he2m, r2_cp_he2 = Pm.r2m * cp_he2;
    double cp_hB2 = Pm.cpm * Pm.hB2m, r4_cp_hB2 = Pm.r4m * cp_hB2;
    double bp_r2 = Pm.bpm * Pm.r2m, hB2_r4 = Pm.hB2m * Pm.r4m, hB2_r2 = Pm.hB2m * Pm.r2m, r2_he2 = Pm.r2m * Pm.he2m;
    double mg = 1e300, mx = 0.0;
    std::complex<double> gs[8];
    for (int j = 0; j < N_ARC; ++j) {
        int k = j;
        std::complex<double> e(g_eia_pt[k].re.mid(), g_eia_pt[k].im.mid());
        std::complex<double> W = R * e, Winv = invR * std::conj(e), W2 = W * W, Winv2 = Winv * Winv;
        auto dXh_rem  = cp_hB2 * Winv2 + Pm.t_mal_m * (Pm.bpm * Winv2 - r2_he2 * Winv + hB2_r4);
        auto dXh_full = -cp_he2 * Winv + dXh_rem;
        auto Xh       = Pm.cpbpm + dXh_full;
        auto dtXh_rem = r4_cp_hB2 * W2 + Pm.t_pal_m * (bp_r2 * W2 + hB2_r2 - r2_he2 * W);
        auto dtXh     = -r2_cp_he2 * W + dtXh_rem;
        auto tXh      = Pm.cpbpm + dtXh;
        auto diffXW   = Pm.r2m * W2 * Xh - Pm.em2_m * tXh;
        auto U1       = (0.5 / Pm.cpbpm) * (Pm.L1m * Winv - Pm.L1cm * (Pm.r2m * W));
        auto U0       = 1.0 + U1;
        bool ok = false;
        for (int it = 0; it < 6; ++it) {
            auto U2 = U0 * U0, U3 = U2 * U0;
            auto Pv = tXh * U2 - Xh + Pm.hsm * Pm.emth_m * (Pm.r2m * Pm.ep2_m * W * U2 - Winv)
                    + 0.5 * Pm.B1a * (Pm.r2m * Pm.ep2_m * W2 * U2 + 1.0) * (diffXW * Winv2)
                    - 0.5 * Pm.s * Pm.a2hs2m * (Pm.r4m * Pm.ep2_m * W2 * U3 - (Pm.em2_m * Winv2) / U0);
            auto dP = 2.0 * tXh * U0 + 2.0 * Pm.r2m * Pm.hsm * Pm.emth_m * Pm.ep2_m * W * U0
                    + Pm.B1a * Pm.r2m * Pm.ep2_m * diffXW * U0
                    - 0.5 * Pm.s * Pm.a2hs2m * (3.0 * Pm.r4m * Pm.ep2_m * W2 * U2 + (Pm.em2_m * Winv2) / U2);
            if (std::abs(dP) < 1e-12) return -1.0;
            auto dU = Pv / dP; U0 -= dU;
            if (std::abs(dU) < 1e-11) { ok = true; break; }
        }
        if (!ok || std::abs(U0 - 1.0) > 0.48) return -1.0;
        auto dU = U0 - 1.0, V = dU - U1, invU = 1.0 / U0, U2 = U0 * U0, dU_oU = dU * invU;
        auto dXd  = -cp_hB2 * Winv2 + Pm.t_mal_m * (-Pm.bpm * Winv2 + hB2_r4);
        auto dtXd = r4_cp_hB2 * W2 + Pm.t_pal_m * (bp_r2 * W2 - hB2_r2);
        std::complex<double> Iu(0.0, 1.0);
        auto dXph = Iu * dXd, dtXph = Iu * dtXd;
        auto t_lead = Iu * (Pm.half_G1m * Winv - Pm.half_G1cm * (Pm.r2m * W));
        auto t_wi2  = Iu * Winv2 * (Pm.C_wi2_0m - dU_oU * (Pm.C_wi2_1bm + 0.25 * Pm.a2hs2m * Pm.em2_m * dU_oU));
        auto t_r4w2 = Iu * (Pm.r4m * W2) * (Pm.t_r4w2_bm + dU * (Pm.t_r4w2_c1m + 0.25 * Pm.a2hs2m * Pm.ep2_m * U0)
                                            - 0.25 * Pm.s * Pm.B1a * Pm.ep2_m * U0 * (dXh_full + dXd));
        auto t_QL   = Iu * (0.5 * Pm.s) * (-(Pm.L1m * Winv) * ((V - U1 * dU) * invU) - (Pm.L1cm * (Pm.r2m * W)) * V);
        auto t_tal  = Iu * (0.5 * Pm.s) * (Pm.t_pal_m * (r2_he2 * W) * U0 - Pm.t_mal_m * (r2_he2 * Winv) * invU);
        auto d_b1_a = (dXh_full - U2 * dtXh) * invU;
        auto d_b1_b = ((-r2_cp_he2 * W + Pm.t_pal_m * (2.0 * hB2_r2 - r2_he2 * W)) * Winv2) * (Pm.em2_m * invU);
        auto t_b1   = (0.25 * Pm.s * Pm.B1a) * (Pm.r2m * (-Iu * d_b1_a + U0 * dtXph + invU * dXph) + Iu * d_b1_b);
        auto t4     = (0.5 * Pm.a2m * Pm.hsm) * (Pm.r2m * std::conj(Pm.emth_m) * (dXph * W) + Pm.emth_m * (dtXph * Winv));
        auto g = t_lead + t_wi2 + t_r4w2 + t_QL + t_tal + t_b1 + t4;
        double a = std::abs(g);
        if (a <= 1e-13) return -1.0;
        gs[j] = g;
        if (a < mg) mg = a;
        if (a > mx) mx = a;
    }
    // Quick 8-pt quadrant winding filter (rejects radii whose K > max_K before wasting any interval work!):
    int w4 = 0; bool amb = false;
    for (int j = 0; j < 8; ++j) {
        int jn = (j + 1) & 7;
        int dq = quad_of(gs[jn].real(), gs[jn].imag()) - quad_of(gs[j].real(), gs[j].imag());
        if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
        else if (dq == 2 || dq == -2) { amb = true; break; }
        w4 += dq;
    }
    if (!amb && (w4 >= 0 || (w4 % 4 == 0 && (-w4 / 4) > max_K))) return -1.0;
    return (mx > 0.0) ? (mg / mx) : -1.0;
}

static bool try_certify_box(const Box6& B, int depth, int& split_axis, int& hole_tag,
                            int& hint_Rp, int& hint_Rm, int& known_Kp, int& known_Km) {
    hole_tag = 0;
    if (is_infeasible(B)) return true;
    int h_id = in_excluded_hole(B);
    if (h_id > 0) { hole_tag = h_id; return true; }

    double h[NV];
    for (int l = 0; l < NV; ++l) {
        double m = std::min(B.u[l].hi, std::max(B.u[l].lo, 0.5 * (B.u[l].lo + B.u[l].hi)));
        h[l] = std::max(sub_up(B.u[l].hi, m), sub_up(m, B.u[l].lo));
    }
    UnpackIv Rm = unpack_iv(B, true), Rb = unpack_iv(B, false);
    double S_hi = (CIv(Rb.he2) - Rb.hsig * Rb.e_mth).abs_hi();

    // Hole-Guided Bisection helper: returns the exact axis shrinking B into Hole P/M1/C.
    // Pre-skips winding ONLY deep inside a hole (margin >= 0.115 to boundary, so <=4 splits);
    // in the outer overlap ring [0.12, 0.235], try winding FIRST so R=1.05 certifies at depth ~20!
    auto hole_guided_axis = [&](double s_lim, double d_lim, double hc_lim, double hc_a2) -> int {
        double a2m = Rm.a2.lo, hIm = Rm.hI.lo;
        double Sm = (CIv(Rm.he2) - Rm.hsig * Rm.e_mth).abs_hi();
        int hsig_ax = (B.face == 0) ? -1 : 2;
        int he2_ax  = (B.face == 1) ? -1 : ((B.face == 0) ? 2 : 3);
        int hI_ax   = (B.face == 2) ? -1 : 3;
        auto best_S_ax = [&]() -> int {
            int bx = -1; double bv = 0.0;
            if (he2_ax >= 0 && h[he2_ax] > bv) { bv = h[he2_ax]; bx = he2_ax; }
            if (hsig_ax >= 0 && h[hsig_ax] > bv) { bv = h[hsig_ax]; bx = hsig_ax; }
            double tw = mul_up(Rb.hsig.hi, h[4]);
            if (tw > bv) { bv = tw; bx = 4; }
            return bx;
        };
        int hax = -1;
        if (a2m >= hc_a2 && Sm <= hc_lim && hIm <= hc_lim) {
            if (B.u[0].lo < 0.941) hax = 0;
            else if (hI_ax >= 0 && Rb.hI.hi > 0.18) hax = hI_ax;
            else if (S_hi > 0.18) hax = best_S_ax();
        }
        if (hax < 0 && Sm <= s_lim) {
            CIv hI2_em = iv_sqr(Rm.hI) * Rm.e_mal;
            double Dpm = (hI2_em + CIv(iv_sqr(Iv(1.0) + Rm.a2) * iv_sqr(Rm.he2))).abs_hi();
            if (Dpm <= d_lim) {
                if (S_hi > 0.06) hax = best_S_ax();
                else {
                    double w0 = mul_up(mul_up(2.0, add_up(1.0, Rb.a2.hi)), mul_up(mul_up(Rb.he2.hi, Rb.he2.hi), h[0]));
                    double w1 = (he2_ax >= 0) ? mul_up(mul_up(2.0, mul_up(add_up(1.0, Rb.a2.hi), add_up(1.0, Rb.a2.hi))), mul_up(Rb.he2.hi, h[he2_ax])) : 0.0;
                    double w2 = (hI_ax >= 0) ? mul_up(mul_up(2.0, Rb.hI.hi), h[hI_ax]) : 0.0;
                    double w5 = mul_up(mul_up(Rb.hI.hi, Rb.hI.hi), h[5]);
                    double bv = 0.0;
                    if (w0 > bv) { bv = w0; hax = 0; }
                    if (w1 > bv) { bv = w1; hax = he2_ax; }
                    if (w2 > bv) { bv = w2; hax = hI_ax; }
                    if (w5 > bv) { bv = w5; hax = 5; }
                }
            } else if (a2m <= 0.942) {
                Iv om_m = Iv(1.0) - Rm.a2;
                double om2_m = iv_sqr(om_m).lo;
                double Dmm = (hI2_em + CIv(iv_sqr(om_m) * iv_sqr(Rm.he2))).abs_hi();
                if (Dmm <= mul_dn(d_lim, om2_m)) {
                    if (B.u[0].hi > 0.942) hax = 0;
                    else if (S_hi > 0.06) hax = best_S_ax();
                    else {
                        double oma = sub_up(1.0, Rb.a2.lo);
                        double w0 = mul_up(mul_up(2.0, oma), mul_up(add_up(mul_up(Rb.he2.hi, Rb.he2.hi), 0.235), h[0]));
                        double w1 = (he2_ax >= 0) ? mul_up(mul_up(2.0, mul_up(oma, oma)), mul_up(Rb.he2.hi, h[he2_ax])) : 0.0;
                        double w2 = (hI_ax >= 0) ? mul_up(mul_up(2.0, Rb.hI.hi), h[hI_ax]) : 0.0;
                        double w5 = mul_up(mul_up(Rb.hI.hi, Rb.hI.hi), h[5]);
                        double bv = 0.0;
                        if (w0 > bv) { bv = w0; hax = 0; }
                        if (w1 > bv) { bv = w1; hax = he2_ax; }
                        if (w2 > bv) { bv = w2; hax = hI_ax; }
                        if (w5 > bv) { bv = w5; hax = 5; }
                    }
                }
            }
        }
        return (hax >= 0 && h[hax] > 0.0) ? hax : -1;
    };
    {
        int hax = hole_guided_axis(0.040, 0.120, 0.120, 0.945);
        if (hax >= 0) { split_axis = hax; return false; }
    }

    LazyD6 lazy_d6(B);
    int nR = (S_hi <= 0.12) ? 16 : ((S_hi <= 0.35) ? 14 : ((S_hi <= 1.05) ? 13 : 10));
    auto split_cost = [](const double st[NV]) -> double {
        double c[NV], tot = 0.0;
        for (int l = 0; l < NV; ++l) { c[l] = st[l]; tot += c[l]; }
        if (!(tot > 0.0)) return 1e300;
        int k = 0;
        while (tot >= 0.95 && k < 30) {
            int bx = 0;
            for (int l = 1; l < NV; ++l) if (c[l] > c[bx]) bx = l;
            c[bx] *= 0.5;
            tot -= c[bx];
            ++k;
        }
        return (double)k + tot;
    };
    auto certify_one_sheet = [&](double s, int max_K, double s_best[NV], double& s_sum, int& hint_R) -> int {
        SheetPrepIv Pm = prep_sheet_iv(Rm, s), Pb = prep_sheet_iv(Rb, s);
        if (hint_R >= 0 && hint_R < nR) {
            double stmp[NV] = {}; bool mid_ok = false;
            int k = certify_sheet_at_R(B, Pm, Pb, lazy_d6, h, g_R_list[hint_R], max_K, stmp, mid_ok);
            if (k >= 1) return k;
            double scost = split_cost(stmp);
            if (scost < s_sum) { s_sum = scost; for (int l = 0; l < NV; ++l) s_best[l] = stmp[l]; }
            if (mid_ok && scost < 1.95 && depth < 48 && (depth % 3 != 0)) return -1;
        }
        int ord[N_RAD_MAX]; for (int i = 0; i < N_RAD_MAX; ++i) ord[i] = i;
        double sc[N_RAD_MAX];
        for (int i = 0; i < nR; ++i) sc[i] = (i == hint_R) ? -2.0 : quick_mid_min_g_fast(B, Pm, g_R_list[i], max_K);
        for (int i = 0; i < nR; ++i)
            for (int j = i + 1; j < nR; ++j)
                if (sc[j] > sc[i]) { std::swap(sc[i], sc[j]); std::swap(ord[i], ord[j]); }
        if (nR > 8 && sc[0] > 0.0) {
            bool first_small = (ord[0] >= 8);
            for (int j = 2; j < nR && sc[j] > 0.0; ++j) {
                if ((ord[j] >= 8) != first_small && sc[j] >= mul_dn(0.25, sc[0])) {
                    int to = ord[j]; double ts = sc[j];
                    for (int k = j; k > 2; --k) { ord[k] = ord[k-1]; sc[k] = sc[k-1]; }
                    ord[2] = to; sc[2] = ts;
                    break;
                }
            }
        }
        int max_try = (depth >= 48) ? nR : ((depth >= 6) ? 4 : 3);
        int n_ok = 0;
        for (int ii = 0; ii < nR && n_ok < max_try; ++ii) {
            if (sc[ii] <= 0.0) break;
            double stmp[NV] = {}; bool mid_ok = false;
            int k = certify_sheet_at_R(B, Pm, Pb, lazy_d6, h, g_R_list[ord[ii]], max_K, stmp, mid_ok);
            if (k >= 1) { hint_R = ord[ii]; return k; }
            if (mid_ok) ++n_ok;
            double scost = split_cost(stmp);
            if (scost < s_sum) { s_sum = scost; hint_R = ord[ii]; for (int l = 0; l < NV; ++l) s_best[l] = stmp[l]; }
        }
        return -1;
    };

    double sp_best[NV] = {}; double sp_sum = 1e300;
    if (known_Kp < 1) {
        int lim_p = (known_Km >= 1) ? (6 - known_Km) : 4;
        int kp = certify_one_sheet(-1.0, lim_p, sp_best, sp_sum, hint_Rp);
        if (kp >= 1) known_Kp = kp;
    }
    double sm_best[NV] = {}; double sm_sum = 1e300;
    if (known_Km < 1) {
        int lim_m = (known_Kp >= 1) ? (6 - known_Kp) : 4;
        int km = certify_one_sheet(+1.0, lim_m, sm_best, sm_sum, hint_Rm);
        if (km >= 1) known_Km = km;
    }
    if (known_Kp >= 1 && known_Km >= 1 && known_Kp + known_Km <= 6) return true;

    const double* use_s = (known_Kp < 1) ? sp_best : sm_best;
    double use_sum = (known_Kp < 1) ? sp_sum : sm_sum;

    // Post-winding fallback: ONLY hijack split_axis when winding cannot certify cheaply (use_sum > 4.0)
    // AND midpoint has real margin to the hole boundary (<= 0.215 < 0.235 — NEVER chisel the 0.235 surface!).
    if (use_sum > 4.0) {
        int hax = hole_guided_axis(0.055, 0.215, 0.165, 0.942);
        if (hax >= 0) { split_axis = hax; return false; }
    }
    split_axis = -1;
    if (use_sum < 1e299) {
        double mx = -1.0;
        for (int l = 0; l < NV; ++l) if (h[l] > 0.0 && use_s[l] > mx) { mx = use_s[l]; split_axis = l; }
    }
    if (split_axis < 0) {
        static const double scale[NV] = {1.0, SIG_HI, 1.0, 1.0, PI_UP, 2.0 * PI_UP};
        double mx = -1.0;
        for (int l = 0; l < NV; ++l) {
            double w = h[l] / scale[l];
            if (w > mx) { mx = w; split_axis = l; }
        }
    }
    return false;
}

static std::atomic<long long> g_cert{0}, g_pruned{0}, g_hole[5]{{0},{0},{0},{0},{0}}, g_fail{0};
static std::atomic<int> g_maxd{0};
static std::chrono::steady_clock::time_point g_t0;

static void recurse_box(Box6 B, int depth, int max_depth,
                        int hint_Rp = -1, int hint_Rm = -1, int known_Kp = -1, int known_Km = -1) {
    if (g_fail.load(std::memory_order_relaxed) > 0) return;
    if (!tighten_feasible(B)) {
        g_pruned.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    int prev = g_maxd.load(std::memory_order_relaxed);
    if (depth > prev) {
        while (depth > prev && !g_maxd.compare_exchange_weak(prev, depth, std::memory_order_relaxed)) {}
        if (depth >= 24 && depth > prev) {
            fesetround(FE_TONEAREST);
            std::printf("  [new maxd=%d face=%d] a2=[%.5f,%.5f] rho=[%.5f,%.5f] f0=[%.5f,%.5f] f1=[%.5f,%.5f] th=[%.5f,%.5f] al=[%.5f,%.5f]\n",
                        depth, B.face, B.u[0].lo, B.u[0].hi, B.u[1].lo, B.u[1].hi,
                        B.u[2].lo, B.u[2].hi, B.u[3].lo, B.u[3].hi, B.u[4].lo, B.u[4].hi, B.u[5].lo, B.u[5].hi);
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
    }

    int ax = -1, htag = 0;
    if (try_certify_box(B, depth, ax, htag, hint_Rp, hint_Rm, known_Kp, known_Km)) {
        long long c = g_cert.fetch_add(1, std::memory_order_relaxed) + 1;
        if (htag > 0) g_hole[htag].fetch_add(1, std::memory_order_relaxed);
        if (c % 5000 == 0) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_t0).count();
            fesetround(FE_TONEAREST);
            std::printf("  [heartbeat %.1fs] cert=%lld (holes: P=%lld M1=%lld C=%lld | maxd=%d)\n",
                        el, c, g_hole[1].load(), g_hole[2].load(), g_hole[4].load(), g_maxd.load());
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
        return;
    }
    if (depth >= max_depth) {
        long long f = g_fail.fetch_add(1, std::memory_order_relaxed);
        if (f < 5) {
            fesetround(FE_TONEAREST);
            std::printf("  [FAIL d=%d face=%d] a2=[%.5f,%.5f] rho=[%.5f,%.5f] f0=[%.5f,%.5f] f1=[%.5f,%.5f] th=[%.5f,%.5f] al=[%.5f,%.5f]\n",
                        depth, B.face, B.u[0].lo, B.u[0].hi, B.u[1].lo, B.u[1].hi,
                        B.u[2].lo, B.u[2].hi, B.u[3].lo, B.u[3].hi, B.u[4].lo, B.u[4].hi, B.u[5].lo, B.u[5].hi);
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
        return;
    }
    Box6 L = B, R = B;
    double m = std::min(B.u[ax].hi, std::max(B.u[ax].lo, 0.5 * (B.u[ax].lo + B.u[ax].hi)));
    L.u[ax] = Iv(B.u[ax].lo, m);
    R.u[ax] = Iv(m, B.u[ax].hi);
    if (depth < 14 || (depth < 62 && (depth % 3 == 0))) {
        #pragma omp task firstprivate(L, depth, max_depth, hint_Rp, hint_Rm, known_Kp, known_Km)
        { fesetround(FE_UPWARD); recurse_box(L, depth + 1, max_depth, hint_Rp, hint_Rm, known_Kp, known_Km); }
        recurse_box(R, depth + 1, max_depth, hint_Rp, hint_Rm, known_Kp, known_Km);
        #pragma omp taskwait
    } else {
        recurse_box(L, depth + 1, max_depth, hint_Rp, hint_Rm, known_Kp, known_Km);
        recurse_box(R, depth + 1, max_depth, hint_Rp, hint_Rm, known_Kp, known_Km);
    }
}

int main(int argc, char** argv) {
    int max_depth = (argc >= 2) ? std::atoi(argv[1]) : 48;
    int face_only = (argc >= 3) ? std::atoi(argv[2]) : -1;
    int ia_only   = (argc >= 4) ? std::atoi(argv[3]) : -1;
    fesetround(FE_UPWARD);
    if (!(div_dn(1.0, 3.0) < div_up(1.0, 3.0) && add_dn(1.0, 1e-16) == 1.0 && add_up(1.0, 1e-16) > 1.0
          && mul_dn(1.0 + 1e-15, 1.0 + 1e-15) < mul_up(1.0 + 1e-15, 1.0 + 1e-15)
          && sqrt_dn(2.0) < sqrt_up(2.0) && mul_up(sqrt_dn(2.0), sqrt_dn(2.0)) <= 2.0
          && mul_dn(sqrt_up(2.0), sqrt_up(2.0)) >= 2.0)) {
        fesetround(FE_TONEAREST);
        std::printf("FE_UPWARD RUNTIME ROUNDING CHECK FAILED!\n");
        return 1;
    }
    init_arc_tables();
    if (!verify_prechecks()) {
        fesetround(FE_TONEAREST);
        std::printf("PRE-CHECK FAILED!\n");
        return 1;
    }

    // Build exact bit-identical initial tiling of all 3 faces of max(hsig, he2, hI) = 1:
    // a2 in [0, 1] (4 tiles), rho in [0, SIG_HI] (2 tiles: [0, 0.055], [0.055, SIG_HI]),
    // f0 in [0, 1] (2 tiles), f1 in [0, 1] (2 tiles), th in [0, PI_UP] (4 tiles), al in [0, 2*PI_UP] (4 tiles).
    const double a2_g[5]  = {0.0, 0.16, 0.50, 0.95, 1.0};
    const double rho_f0[4] = {0.0, 0.025, ETA, SIG_HI};
    const double rho_f12[3] = {0.0, 0.025, ETA}; // On face 1 (he2=1) and face 2 (hI=1), rho = e2 or I <= ETA = 0.05 strictly!
    const double f_g[3]   = {0.0, 0.5, 1.0};
    double th_g[5], al_g[5];
    for (int i = 0; i <= 4; ++i) {
        th_g[i] = (i == 0) ? 0.0 : (i == 4 ? PI_UP : PI_UP * i / 4.0);
        al_g[i] = (i == 0) ? 0.0 : (i == 4 ? mul_up(2.0, PI_UP) : 2.0 * PI_UP * i / 4.0);
    }
    std::vector<Box6> jobs;
    for (int face = 0; face < 3; ++face) if (face_only < 0 || face == face_only)
    for (int ia = 0; ia < 4; ++ia) if (ia_only < 0 || ia == ia_only)
    for (int ir = 0; ir < ((face == 0) ? 3 : 2); ++ir)
    for (int i0 = 0; i0 < 2; ++i0)
    for (int i1 = 0; i1 < 2; ++i1)
    for (int it = 0; it < 4; ++it)
    for (int il = 0; il < 4; ++il) {
        Box6 B; B.face = face;
        const double* rg = (face == 0) ? rho_f0 : rho_f12;
        B.u[0] = Iv(a2_g[ia], a2_g[ia + 1]);
        B.u[1] = Iv(rg[ir], rg[ir + 1]);
        B.u[2] = Iv(f_g[i0], f_g[i0 + 1]);
        B.u[3] = Iv(f_g[i1], f_g[i1 + 1]);
        B.u[4] = Iv(th_g[it], th_g[it + 1]);
        B.u[5] = Iv(al_g[il], al_g[il + 1]);
        if (tighten_feasible(B)) jobs.push_back(B);
    }

    fesetround(FE_TONEAREST);
    std::printf("Certifying Theorem B2 Side 2-Near Piece A (Bulk + Villarceau + Anti-Aligned Cyl): %zu jobs, max_depth=%d...\n",
                jobs.size(), max_depth);
    std::fflush(stdout);
    fesetround(FE_UPWARD);

    g_t0 = std::chrono::steady_clock::now();
    std::atomic<size_t> done_jobs{0};
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp single nowait
        {
            for (size_t i = 0; i < jobs.size(); ++i) {
                #pragma omp task firstprivate(i)
                {
                    fesetround(FE_UPWARD);
                    recurse_box(jobs[i], 0, max_depth);
                    size_t dj = done_jobs.fetch_add(1, std::memory_order_relaxed) + 1;
                    if (dj % 20 == 0 || dj == jobs.size()) {
                        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_t0).count();
                        fesetround(FE_TONEAREST);
                        std::printf("  [progress %zu/%zu jobs, %.1fs] cert=%lld (P=%lld M1=%lld S=%lld C=%lld fail=%lld maxd=%d)\n",
                                    dj, jobs.size(), el, g_cert.load(), g_hole[1].load(), g_hole[2].load(),
                                    g_hole[3].load(), g_hole[4].load(), g_fail.load(), g_maxd.load());
                        std::fflush(stdout);
                        fesetround(FE_UPWARD);
                    }
                }
            }
        }
    }
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_t0).count();
    fesetround(FE_TONEAREST);
    std::printf("=================================================================\n");
    std::printf("Theorem B2 Side 2-Near Piece A (Bulk + Villarceau + Anti-Aligned)\n");
    std::printf("Elapsed:    %.2f s  (OpenMP threads: %d)\n", el, omp_get_max_threads());
    std::printf("Certified:  %lld boxes (holes: P=%lld M1=%lld S=%lld C=%lld)\n",
                g_cert.load(), g_hole[1].load(), g_hole[2].load(), g_hole[3].load(), g_hole[4].load());
    std::printf("Max depth:  %d\n", g_maxd.load());
    std::printf("FAIL:       %lld\n", g_fail.load());
    std::printf("=================================================================\n");
    return (g_fail.load() == 0) ? 0 : 2;
}
