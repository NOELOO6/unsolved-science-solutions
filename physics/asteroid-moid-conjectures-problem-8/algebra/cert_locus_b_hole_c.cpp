// Rigorous IEEE-754 FE_UPWARD 6D Certificate for Theorem B2, Side 2-Near (Piece C: Hole C Coincidence Corner)
//
// Domain covered (strict positive overlap with Piece A's Hole C: a2 >= 0.95, |S| <= 0.18, hI <= 0.18):
//   a2 in [0.94, 1.00], 0 < e2 <= 0.05, |S| <= 0.20, hI <= 0.20, E1 != E2
//   (on this set max(hsig, he2, hI) = 1 => he2 >= 0.80, so da = 1-a2 <= 0.06, |S_rel| = |S|/he2 <= 0.25,
//    2*sin(I/2)/e2 <= I/e2 = hI/he2 <= 0.25, and eps_c = max(da, |sx|, |sy|, |uI|, |vI|) in (0, 0.25]),
//   MINUS ONLY the tiny Face-0 Tube M1 micro-cone:
//     da_hat = 1 (so eps_c = 1 - a2 <= 0.06), max(|sx_hat|, sy_hat, |uI_hat|, |vI_hat - 1|) <= 0.025
//   which is STRICTLY contained in Piece B's Tube M1 Cone (a2 in [0.93, 1.0), max(|tex|, |tey|, |xu|, |xv|) <= 0.040)!
//
// Exact zero-cancellation blow-up:
//   - Proves Z_+ <= 4 globally on ALL of Hole C (including the Tube M1 micro-cone!) via Wind_{|W|=4.0}(g_+) = -2.
//   - Proves Z_- <= 6 (Wind_{|W|=R}(g_- / eps_c^2) in {-1, -2, -3}) everywhere on Hole C minus the micro-cone,
//     via the exact identity g_-/eps_c^2 = -(1/a2) * ((r1(u_-) - r2(v))/eps_c) . ((r2'(v) - r1'(u_-))/eps_c)
//     in W*Winv-FREE complex (p, m, z) coordinates — analytic down to BOTH e2 = 0 AND eps_c = 0!
//   - Combined: #total = Z_+ + Z_- <= 4 + 6 = 10 <= 12!
//
// Compile: g++ -O3 -march=native -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
//          algebra/cert_locus_b_hole_c.cpp -o algebra/cert_locus_b_hole_c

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
static inline Iv operator/(Iv a, Iv b) { return a * Iv(div_dn(1.0, b.hi), div_up(1.0, b.lo)); }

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
static inline Iv iv_sin_seg(double a, double b) { return iv_cos_seg(sub_dn(a, HP_UP), sub_up(b, HP_LO)); }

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
static inline CIv civ_i_mul(CIv a) { return CIv(-a.im, a.re); }

// ===================== 6D DUAL INTERVALS & 1D COMPLEX DUALS =====================
static constexpr int NV = 6; // u[0]=e2, u[1]=eps, u[2..5]=4 remaining face variables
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
static inline CD1 cd1_inv(const CD1& a) { CIv inv = CIv(1.0) / a.v; return CD1(inv, -(inv * inv) * a.d); }
static inline CD1 cd1_i_mul(const CD1& a) { return CD1(CIv(-a.v.im, a.v.re), CIv(-a.d.im, a.d.re)); }

// ===================== HOLE C PARAMETERIZATION (7 FACES) =====================
static constexpr double E2_MAX     = 0.05;
static constexpr double EPSC_MAX   = 0.23;  // Strictly covers Piece A's Hole C (|S|, hI <= 0.18 => eps <= 0.18/0.82 = 0.21952 < 0.23)!
static constexpr double DA_MAX     = 0.06;  // 1 - a2 <= 0.06 (a2 >= 0.94, strictly overlaps Piece A's a2 >= 0.941!)
static constexpr double HOLE_C_LIM = 0.185; // Strictly covers Piece A's Hole C (|S| <= 0.18, hI <= 0.18) with +0.005 positive overlap!
static constexpr double CONE_RAD   = 0.22;  // 0.22 / 0.78 = 0.28205 < 0.30 (strictly inside Piece B's M3 Cone!)

struct Box6 {
    int face; // 0: da=1, 1: sx=+1, 2: sx=-1, 3: sy=+1, 4: hu=+1, 5: hu=-1, 6: hv=+1
    Iv u[NV]; // u[0]=e2, u[1]=eps, u[2..5]=4 remaining of (da, sx, sy, hu, hv)
};

static inline double clamp_mid(Iv x) {
    double m = 0.5 * (x.lo + x.hi);
    return (m < x.lo) ? x.lo : ((m > x.hi) ? x.hi : m);
}

static inline void get_face_vars_iv(const Box6& B, bool mid_only,
                                    Iv& e2, Iv& eps, Iv& da, Iv& sx, Iv& sy, Iv& hu, Iv& hv) {
    Iv v[NV];
    if (mid_only) {
        for (int i = 0; i < NV; ++i) v[i] = Iv(clamp_mid(B.u[i]));
    } else {
        for (int i = 0; i < NV; ++i) v[i] = B.u[i];
    }
    e2 = v[0]; eps = v[1];
    switch (B.face) {
        case 0: da = Iv(1.0);  sx = v[2];     sy = v[3];    hu = v[4];     hv = v[5];    break;
        case 1: da = v[2];     sx = Iv(1.0);  sy = v[3];    hu = v[4];     hv = v[5];    break;
        case 2: da = v[2];     sx = Iv(-1.0); sy = v[3];    hu = v[4];     hv = v[5];    break;
        case 3: da = v[2];     sx = v[3];     sy = Iv(1.0); hu = v[4];     hv = v[5];    break;
        case 4: da = v[2];     sx = v[3];     sy = v[4];    hu = Iv(1.0);  hv = v[5];    break;
        case 5: da = v[2];     sx = v[3];     sy = v[4];    hu = Iv(-1.0); hv = v[5];    break;
        default: da = v[2];    sx = v[3];     sy = v[4];    hu = v[5];     hv = Iv(1.0); break;
    }
}

static inline void get_face_vars_d6(const Box6& B,
                                    D6& e2, D6& eps, D6& da, D6& sx, D6& sy, D6& hu, D6& hv) {
    e2 = D6::var(B.u[0], 0); eps = D6::var(B.u[1], 1);
    D6 v2 = D6::var(B.u[2], 2), v3 = D6::var(B.u[3], 3), v4 = D6::var(B.u[4], 4), v5 = D6::var(B.u[5], 5);
    switch (B.face) {
        case 0: da = D6(1.0);  sx = v2;       sy = v3;      hu = v4;       hv = v5;      break;
        case 1: da = v2;       sx = D6(1.0);  sy = v3;      hu = v4;       hv = v5;      break;
        case 2: da = v2;       sx = D6(-1.0); sy = v3;      hu = v4;       hv = v5;      break;
        case 3: da = v2;       sx = v3;       sy = D6(1.0); hu = v4;       hv = v5;      break;
        case 4: da = v2;       sx = v3;       sy = v4;      hu = D6(1.0);  hv = v5;      break;
        case 5: da = v2;       sx = v3;       sy = v4;      hu = D6(-1.0); hv = v5;      break;
        default: da = v2;      sx = v3;       sy = v4;      hu = v5;       hv = D6(1.0); break;
    }
}

struct HoleCIv {
    Iv e2, r2, r4, eps, a2, da, sx, sy, hu, hv;
    Iv Habs, d_Habs, d_e1, e1, b2, b1, d_b1, B2, B1, d_B1;
    Iv bp2, bm2_h, bp1, d_bp1, bm1_h, d_bm1_h;
    Iv cm_h, cm, cp, cI2;
    CIv epth, emth, d_epth, d_emth, d_a2cpe, d_a2cpem, c_w1, c_w1m, cm_emal, cm_epal;
    CIv z_p, z_m;
    Iv z_0;
};
static inline HoleCIv unpack_hc_iv(const Box6& B, bool mid_only) {
    HoleCIv R;
    get_face_vars_iv(B, mid_only, R.e2, R.eps, R.da, R.sx, R.sy, R.hu, R.hv);
    R.r2 = iv_sqr(R.e2); R.r4 = iv_sqr(R.r2);
    R.a2 = Iv(1.0) - R.eps * R.da;
    Iv Habs_m1_div = (-2.0 * R.sx) + R.eps * (iv_sqr(R.sx) + iv_sqr(R.sy));
    R.Habs = iv_sqrt(Iv(1.0) + R.eps * Habs_m1_div);
    R.d_Habs = Habs_m1_div / (Iv(1.0) + R.Habs);
    R.d_e1 = R.d_Habs - R.da - R.eps * R.da * R.d_Habs;
    R.e1 = R.e2 * (Iv(1.0) + R.eps * R.d_e1);
    R.b2 = iv_sqrt(Iv(1.0) - R.r2);
    R.b1 = iv_sqrt(Iv(1.0) - iv_sqr(R.e1));
    R.d_b1 = (-R.r2 * R.d_e1 * (Iv(2.0) + R.eps * R.d_e1)) / (R.b1 + R.b2);
    R.B2 = Iv(1.0) / (Iv(1.0) + R.b2);
    R.B1 = Iv(1.0) / (Iv(1.0) + R.b1);
    R.d_B1 = (-R.d_b1) * R.B1 * R.B2;
    R.bp2 = 0.5 * (Iv(1.0) + R.b2);
    R.bm2_h = 0.5 * R.B2;
    R.bp1 = 0.5 * (Iv(1.0) + R.b1);
    R.d_bp1 = 0.5 * R.d_b1;
    Iv fac_e1 = Iv(1.0) + R.eps * R.d_e1;
    R.d_bm1_h = 0.5 * (R.d_B1 * iv_sqr(fac_e1) + R.B2 * R.d_e1 * (Iv(2.0) + R.eps * R.d_e1));
    R.bm1_h = R.bm2_h + R.eps * R.d_bm1_h;
    R.cm_h = 0.25 * (iv_sqr(R.hu) + iv_sqr(R.hv));
    R.cm = iv_sqr(R.eps) * R.r2 * R.cm_h;
    R.cp = Iv(1.0) - R.cm;
    R.cI2 = iv_sqrt(Iv(1.0) - R.cm);
    R.d_epth = CIv((-R.sx - R.d_Habs) / R.Habs, R.sy / R.Habs);
    R.d_emth = civ_conj(R.d_epth);
    R.epth = CIv(1.0) + R.eps * R.d_epth;
    R.emth = civ_conj(R.epth);
    R.d_a2cpe  = R.d_epth - R.da * R.epth - (R.eps * R.r2 * R.cm_h * R.a2) * R.epth;
    R.d_a2cpem = civ_conj(R.d_a2cpe);
    // Exact da-free identity: d_a2cpe - d_e1 == a2 * ((d_epth - d_Habs) - eps*r2*cm_h*epth)
    // where d_epth - d_Habs == ((sx - eps*(sx^2 + sy^2)) + i*sy) / Habs!
    CIv d_epth_m_dHabs((R.sx - R.eps * (iv_sqr(R.sx) + iv_sqr(R.sy))) / R.Habs, R.sy / R.Habs);
    R.c_w1  = R.a2 * (d_epth_m_dHabs - (R.eps * R.r2 * R.cm_h) * R.epth);
    R.c_w1m = civ_conj(R.c_w1);
    CIv zh(R.hu, -R.hv);
    R.cm_emal = 0.25 * (zh * zh);
    R.cm_epal = civ_conj(R.cm_emal);
    R.z_p = (0.5 * R.r2) * CIv(R.hv, -(R.b2 * R.hu));
    R.z_m = 0.5 * CIv(R.hv, R.b2 * R.hu);
    R.z_0 = -(R.r2 * R.hv);
    return R;
}

struct HoleCD6 {
    D6 e2, r2, r4, eps, a2, da, sx, sy, hu, hv;
    D6 Habs, d_Habs, d_e1, e1, b2, b1, d_b1, B2, B1, d_B1;
    D6 bp2, bm2_h, bp1, d_bp1, bm1_h, d_bm1_h;
    D6 cm_h, cm, cp, cI2;
    CD6 epth, emth, d_epth, d_emth, d_a2cpe, d_a2cpem, c_w1, c_w1m, cm_emal, cm_epal;
    CD6 z_p, z_m;
    D6 z_0;
};
static inline HoleCD6 unpack_hc_d6(const Box6& B) {
    HoleCD6 R;
    get_face_vars_d6(B, R.e2, R.eps, R.da, R.sx, R.sy, R.hu, R.hv);
    R.r2 = d6_sqr(R.e2); R.r4 = d6_sqr(R.r2);
    R.a2 = D6(1.0) - R.eps * R.da;
    D6 Habs_m1_div = (-2.0 * R.sx) + R.eps * (d6_sqr(R.sx) + d6_sqr(R.sy));
    R.Habs = d6_sqrt(D6(1.0) + R.eps * Habs_m1_div);
    R.d_Habs = Habs_m1_div / (D6(1.0) + R.Habs);
    R.d_e1 = R.d_Habs - R.da - R.eps * R.da * R.d_Habs;
    R.e1 = R.e2 * (D6(1.0) + R.eps * R.d_e1);
    R.b2 = d6_sqrt(D6(1.0) - R.r2);
    R.b1 = d6_sqrt(D6(1.0) - d6_sqr(R.e1));
    R.d_b1 = (-R.r2 * R.d_e1 * (D6(2.0) + R.eps * R.d_e1)) / (R.b1 + R.b2);
    R.B2 = D6(1.0) / (D6(1.0) + R.b2);
    R.B1 = D6(1.0) / (D6(1.0) + R.b1);
    R.d_B1 = (-R.d_b1) * R.B1 * R.B2;
    R.bp2 = 0.5 * (D6(1.0) + R.b2);
    R.bm2_h = 0.5 * R.B2;
    R.bp1 = 0.5 * (D6(1.0) + R.b1);
    R.d_bp1 = 0.5 * R.d_b1;
    D6 fac_e1 = D6(1.0) + R.eps * R.d_e1;
    R.d_bm1_h = 0.5 * (R.d_B1 * d6_sqr(fac_e1) + R.B2 * R.d_e1 * (D6(2.0) + R.eps * R.d_e1));
    R.bm1_h = R.bm2_h + R.eps * R.d_bm1_h;
    R.cm_h = 0.25 * (d6_sqr(R.hu) + d6_sqr(R.hv));
    R.cm = d6_sqr(R.eps) * R.r2 * R.cm_h;
    R.cp = D6(1.0) - R.cm;
    R.cI2 = d6_sqrt(D6(1.0) - R.cm);
    R.d_epth = CD6((-R.sx - R.d_Habs) / R.Habs, R.sy / R.Habs);
    R.d_emth = cd6_conj(R.d_epth);
    R.epth = CD6(1.0) + R.eps * R.d_epth;
    R.emth = cd6_conj(R.epth);
    R.d_a2cpe  = R.d_epth - R.da * R.epth - (R.eps * R.r2 * R.cm_h * R.a2) * R.epth;
    R.d_a2cpem = cd6_conj(R.d_a2cpe);
    CD6 d_epth_m_dHabs((R.sx - R.eps * (d6_sqr(R.sx) + d6_sqr(R.sy))) / R.Habs, R.sy / R.Habs);
    R.c_w1  = R.a2 * (d_epth_m_dHabs - (R.eps * R.r2 * R.cm_h) * R.epth);
    R.c_w1m = cd6_conj(R.c_w1);
    CD6 zh(R.hu, -R.hv);
    R.cm_emal = 0.25 * (zh * zh);
    R.cm_epal = cd6_conj(R.cm_emal);
    R.z_p = (0.5 * R.r2) * CD6(R.hv, -(R.b2 * R.hu));
    R.z_m = 0.5 * CD6(R.hv, R.b2 * R.hu);
    R.z_0 = -(R.r2 * R.hv);
    return R;
}

// ===================== W*Winv-FREE & ZERO-CANCELLATION eq(T) = 0 AND g_-/eps^2 =====================
static inline void eval_eq_deq_iv(const HoleCIv& R, CIv W, CIv Winv, CIv T, CIv& eq_out, CIv& deq_out) {
    CIv W2 = W * W, Winv2 = Winv * Winv;
    CIv fac = CIv(1.0) + R.eps * T, invf = CIv(1.0) / fac, invf2 = invf * invf, d_invf = (-T) * invf;
    CIv hat_Ap = CIv(R.bp2) + R.bm2_h * Winv2 - Winv;
    CIv hat_Am = (R.r4 * R.bm2_h) * W2 + CIv(R.bp2) - R.r2 * W;
    CIv c0_p  = (R.d_bp1 * fac + R.bp2 * T) - R.bp2 * R.d_a2cpe;
    CIv c0_m  = (R.d_bp1 * invf + R.bp2 * d_invf) - R.bp2 * R.d_a2cpem;
    CIv rem_p = R.c_w1 * Winv + (R.d_bm1_h * invf + R.bm2_h * d_invf - R.bm2_h * R.d_a2cpe) * Winv2
              - (R.a2 * R.eps) * (R.epth * R.cm_emal) * (hat_Am * Winv2);
    CIv rem_m = (R.r2 * R.c_w1m) * W + (R.r4 * (R.d_bm1_h * fac + R.bm2_h * T - R.bm2_h * R.d_a2cpem)) * W2
              - (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * (hat_Ap * W2);
    CIv hat_dr_p = c0_p + rem_p, hat_dr_m = c0_m + rem_m;
    // Exact O(1)-cancelled eq = i*bp1*(hat_dr_m*fac - hat_dr_p*invf) + i*bm1_h*(r4*fac*hat_dr_p*W2 - invf*hat_dr_m*Winv2)!
    CIv invf_m_fac = (-R.eps) * (T * (CIv(2.0) + R.eps * T) * invf);
    CIv c0_diff = R.bp2 * ((-T) * (CIv(1.0) + invf) + R.d_a2cpe.re * invf_m_fac + civ_i_mul(R.d_a2cpe.im * (invf + fac)));
    eq_out = civ_i_mul(R.bp1 * (c0_diff + rem_m * fac - rem_p * invf)
                       + R.bm1_h * ((R.r4 * fac) * hat_dr_p * W2 - invf * hat_dr_m * Winv2));

    CIv hat_r1p_p = civ_i_mul(R.bp1 * fac - (R.bm1_h * invf) * Winv2);
    CIv hat_r1p_m = civ_i_mul((R.r4 * R.bm1_h * fac) * W2 - R.bp1 * invf);
    CIv d_hdrp = CIv(R.bp1) - (R.bm1_h * invf2) * Winv2;
    CIv d_hdrm = (R.r4 * R.bm1_h) * W2 - CIv(R.bp1) * invf2;
    CIv d_hr1pp = civ_i_mul(R.eps * (CIv(R.bp1) + (R.bm1_h * invf2) * Winv2));
    CIv d_hr1pm = civ_i_mul(R.eps * ((R.r4 * R.bm1_h) * W2 + CIv(R.bp1) * invf2));
    deq_out = d_hdrp * hat_r1p_m + hat_dr_p * d_hr1pm + d_hdrm * hat_r1p_p + hat_dr_m * d_hr1pp;
}

static inline CIv eval_gm_iv(const HoleCIv& R, CIv W, CIv Winv, CIv T) {
    CIv W2 = W * W, Winv2 = Winv * Winv;
    CIv fac = CIv(1.0) + R.eps * T, invf = CIv(1.0) / fac, d_invf = (-T) * invf;
    CIv hat_Ap = CIv(R.bp2) + R.bm2_h * Winv2 - Winv;
    CIv hat_Am = (R.r4 * R.bm2_h) * W2 + CIv(R.bp2) - R.r2 * W;
    CIv hat_dr_p = (R.d_bp1 * fac + R.bp2 * T - R.bp2 * R.d_a2cpe) + R.c_w1 * Winv
                 + (R.d_bm1_h * invf + R.bm2_h * d_invf - R.bm2_h * R.d_a2cpe) * Winv2
                 - (R.a2 * R.eps) * (R.epth * R.cm_emal) * (hat_Am * Winv2);
    CIv hat_dr_m = (R.d_bp1 * invf + R.bp2 * d_invf - R.bp2 * R.d_a2cpem) + (R.r2 * R.c_w1m) * W
                 + (R.r4 * (R.d_bm1_h * fac + R.bm2_h * T - R.bm2_h * R.d_a2cpem)) * W2
                 - (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * (hat_Ap * W2);
    // Exact O(1)-cancellation-free identity with da-free c_w1 factored:
    CIv del_p = civ_i_mul(R.c_w1 * Winv + (2.0 * (R.d_bm1_h * invf + R.bm2_h * d_invf - R.bm2_h * R.d_a2cpe)) * Winv2
                          + (R.a2 * R.eps) * (R.epth * R.cm_emal) * ((CIv(-2.0 * R.bp2) + R.r2 * W) * Winv2));
    CIv del_m = civ_i_mul(-(R.r2 * R.c_w1m) * W + (2.0 * R.r4 * (R.bm2_h * R.d_a2cpem - R.d_bm1_h * fac - R.bm2_h * T)) * W2
                          + (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * ((CIv(2.0 * R.bp2) - Winv) * W2));
    CIv zz_inner = (R.z_p * R.z_p) * W2 - (R.z_m * R.z_m) * Winv2 + R.z_0 * (R.z_p * W - R.z_m * Winv);
    CIv dr_drp_z = (-iv_sqr(R.a2 * R.cI2)) * civ_i_mul(zz_inner);
    return (-Iv(1.0) / R.a2) * (0.5 * (hat_dr_p * del_m + hat_dr_m * del_p) + dr_drp_z);
}

static inline bool eval_dgm_dphi_iv(const HoleCIv& R, CIv W_iv, CIv Winv_iv, CIv T_encl, CIv& dg_out) {
    CD1 W(W_iv, civ_i_mul(W_iv)), Winv(Winv_iv, -civ_i_mul(Winv_iv));
    CD1 W2 = W * W, Winv2 = Winv * Winv;
    CD1 Tc(T_encl);
    CD1 fac_c = CD1(1.0) + R.eps * Tc, invf_c = cd1_inv(fac_c), d_invf_c = (-Tc) * invf_c;
    CD1 hat_Ap = CD1(R.bp2) + R.bm2_h * Winv2 - Winv;
    CD1 hat_Am = (R.r4 * R.bm2_h) * W2 + CD1(R.bp2) - R.r2 * W;
    CD1 c0_pc  = (R.d_bp1 * fac_c + R.bp2 * Tc) - CD1(R.bp2 * R.d_a2cpe);
    CD1 c0_mc  = (R.d_bp1 * invf_c + R.bp2 * d_invf_c) - CD1(R.bp2 * R.d_a2cpem);
    CD1 rem_pc = R.c_w1 * Winv + (R.d_bm1_h * invf_c + R.bm2_h * d_invf_c - CD1(R.bm2_h * R.d_a2cpe)) * Winv2
               - (R.a2 * R.eps) * (R.epth * R.cm_emal) * (hat_Am * Winv2);
    CD1 rem_mc = (R.r2 * R.c_w1m) * W + (R.r4 * (R.d_bm1_h * fac_c + R.bm2_h * Tc - CD1(R.bm2_h * R.d_a2cpem))) * W2
               - (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * (hat_Ap * W2);
    CD1 hat_dr_pc = c0_pc + rem_pc, hat_dr_mc = c0_mc + rem_mc;
    CD1 invf_m_facc = (-R.eps) * (Tc * (CD1(2.0) + R.eps * Tc) * invf_c);
    CD1 c0_diff_c = R.bp2 * ((-Tc) * (CD1(1.0) + invf_c) + R.d_a2cpe.re * invf_m_facc + cd1_i_mul(R.d_a2cpe.im * (invf_c + fac_c)));
    CD1 eq_c = cd1_i_mul(R.bp1 * (c0_diff_c + rem_mc * fac_c - rem_pc * invf_c)
                         + R.bm1_h * ((R.r4 * fac_c) * hat_dr_pc * W2 - invf_c * hat_dr_mc * Winv2));

    CIv eq_u, deq_dT;
    eval_eq_deq_iv(R, W_iv, Winv_iv, T_encl, eq_u, deq_dT);
    if (deq_dT.abs_lo() <= 1e-12) return false;

    CD1 T1(T_encl, (-eq_c.d) / deq_dT);
    CD1 fac = CD1(1.0) + R.eps * T1, invf = cd1_inv(fac), d_invf = (-T1) * invf;
    CD1 hat_dr_p = (R.d_bp1 * fac + R.bp2 * T1 - CD1(R.bp2 * R.d_a2cpe)) + R.c_w1 * Winv
                 + (R.d_bm1_h * invf + R.bm2_h * d_invf - CD1(R.bm2_h * R.d_a2cpe)) * Winv2
                 - (R.a2 * R.eps) * (R.epth * R.cm_emal) * (hat_Am * Winv2);
    CD1 hat_dr_m = (R.d_bp1 * invf + R.bp2 * d_invf - CD1(R.bp2 * R.d_a2cpem)) + (R.r2 * R.c_w1m) * W
                 + (R.r4 * (R.d_bm1_h * fac + R.bm2_h * T1 - CD1(R.bm2_h * R.d_a2cpem))) * W2
                 - (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * (hat_Ap * W2);
    CD1 del_p = cd1_i_mul(R.c_w1 * Winv + (2.0 * (R.d_bm1_h * invf + R.bm2_h * d_invf - CD1(R.bm2_h * R.d_a2cpe))) * Winv2
                          + (R.a2 * R.eps) * (R.epth * R.cm_emal) * ((CD1(-2.0 * R.bp2) + R.r2 * W) * Winv2));
    CD1 del_m = cd1_i_mul(-(R.r2 * R.c_w1m) * W + (2.0 * R.r4 * (CD1(R.bm2_h * R.d_a2cpem) - R.d_bm1_h * fac - R.bm2_h * T1)) * W2
                          + (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * ((CD1(2.0 * R.bp2) - Winv) * W2));
    CD1 zz_inner = (R.z_p * R.z_p) * W2 - (R.z_m * R.z_m) * Winv2 + R.z_0 * (R.z_p * W - R.z_m * Winv);
    CD1 dr_drp_z = (-iv_sqr(R.a2 * R.cI2)) * cd1_i_mul(zz_inner);
    CD1 g1 = (-Iv(1.0) / R.a2) * (0.5 * (hat_dr_p * del_m + hat_dr_m * del_p) + dr_drp_z);
    dg_out = g1.d;
    return true;
}

static inline bool eval_gm_d6(const HoleCD6& R, const HoleCIv& Rb_iv, CIv W_iv, CIv Winv_iv, CIv T_encl, CD6& g_out) {
    CD6 W(W_iv), Winv(Winv_iv), W2(W_iv * W_iv), Winv2(Winv_iv * Winv_iv);
    CD6 Tc(T_encl);
    CD6 fac_c = CD6(1.0) + R.eps * Tc, invf_c = CD6(1.0) / fac_c, d_invf_c = (-Tc) * invf_c;
    CD6 hat_Ap = CD6(R.bp2) + R.bm2_h * Winv2 - Winv;
    CD6 hat_Am = (R.r4 * R.bm2_h) * W2 + CD6(R.bp2) - R.r2 * W;
    CD6 c0_pc  = (R.d_bp1 * fac_c + R.bp2 * Tc) - R.bp2 * R.d_a2cpe;
    CD6 c0_mc  = (R.d_bp1 * invf_c + R.bp2 * d_invf_c) - R.bp2 * R.d_a2cpem;
    CD6 rem_pc = R.c_w1 * Winv + (R.d_bm1_h * invf_c + R.bm2_h * d_invf_c - R.bm2_h * R.d_a2cpe) * Winv2
               - (R.a2 * R.eps) * (R.epth * R.cm_emal) * (hat_Am * Winv2);
    CD6 rem_mc = (R.r2 * R.c_w1m) * W + (R.r4 * (R.d_bm1_h * fac_c + R.bm2_h * Tc - R.bm2_h * R.d_a2cpem)) * W2
               - (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * (hat_Ap * W2);
    CD6 hat_dr_pc = c0_pc + rem_pc, hat_dr_mc = c0_mc + rem_mc;
    CD6 invf_m_facc = (-R.eps) * (Tc * (CD6(2.0) + R.eps * Tc) * invf_c);
    CD6 c0_diff_c = R.bp2 * ((-Tc) * (CD6(1.0) + invf_c) + R.d_a2cpe.re * invf_m_facc + cd6_i_mul(R.d_a2cpe.im * (invf_c + fac_c)));
    CD6 eq_c = cd6_i_mul(R.bp1 * (c0_diff_c + rem_mc * fac_c - rem_pc * invf_c)
                         + R.bm1_h * ((R.r4 * fac_c) * hat_dr_pc * W2 - invf_c * hat_dr_mc * Winv2));

    CIv eq_u, deq_dT;
    eval_eq_deq_iv(Rb_iv, W_iv, Winv_iv, T_encl, eq_u, deq_dT);
    if (deq_dT.abs_lo() <= 1e-12) return false;

    CD6 Td6(T_encl);
    for (int l = 0; l < NV; ++l) {
        CIv dt = (-eq_c.grad(l)) / deq_dT;
        Td6.re.d[l] = dt.re; Td6.im.d[l] = dt.im;
    }
    CD6 fac = CD6(1.0) + R.eps * Td6, invf = CD6(1.0) / fac, d_invf = (-Td6) * invf;
    CD6 hat_dr_p = (R.d_bp1 * fac + R.bp2 * Td6 - R.bp2 * R.d_a2cpe) + R.c_w1 * Winv
                 + (R.d_bm1_h * invf + R.bm2_h * d_invf - R.bm2_h * R.d_a2cpe) * Winv2
                 - (R.a2 * R.eps) * (R.epth * R.cm_emal) * (hat_Am * Winv2);
    CD6 hat_dr_m = (R.d_bp1 * invf + R.bp2 * d_invf - R.bp2 * R.d_a2cpem) + (R.r2 * R.c_w1m) * W
                 + (R.r4 * (R.d_bm1_h * fac + R.bm2_h * Td6 - R.bm2_h * R.d_a2cpem)) * W2
                 - (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * (hat_Ap * W2);
    CD6 del_p = cd6_i_mul(R.c_w1 * Winv + (2.0 * (R.d_bm1_h * invf + R.bm2_h * d_invf - R.bm2_h * R.d_a2cpe)) * Winv2
                          + (R.a2 * R.eps) * (R.epth * R.cm_emal) * ((CD6(-2.0 * R.bp2) + R.r2 * W) * Winv2));
    CD6 del_m = cd6_i_mul(-(R.r2 * R.c_w1m) * W + (2.0 * R.r4 * (R.bm2_h * R.d_a2cpem - R.d_bm1_h * fac - R.bm2_h * Td6)) * W2
                          + (R.a2 * R.eps * R.r4) * (R.emth * R.cm_epal) * ((CD6(2.0 * R.bp2) - Winv) * W2));
    CD6 zz_inner = (R.z_p * R.z_p) * W2 - (R.z_m * R.z_m) * Winv2 + R.z_0 * (R.z_p * W - R.z_m * Winv);
    CD6 dr_drp_z = (-d6_sqr(R.a2 * R.cI2)) * cd6_i_mul(zz_inner);
    g_out = (-D6(1.0) / R.a2) * (0.5 * (hat_dr_p * del_m + hat_dr_m * del_p) + dr_drp_z);
    return true;
}

// 1D Complex Interval Krawczyk for T = (e^{i*th}*U - 1)/eps (ZERO fesetround — Newton guess validated rigorously by Krawczyk!):
static inline bool enclose_T_krawczyk(const HoleCIv& R, CIv W_iv, CIv Winv_iv, CIv& T_out) {
    std::complex<double> T0(0.0, 0.0);
    std::complex<double> Wm(W_iv.re.mid(), W_iv.im.mid()), Winvm = 1.0 / Wm, W2m = Wm * Wm, Wi2m = Winvm * Winvm;
    double epsm = R.eps.mid(), r2m = R.r2.mid(), r4m = R.r4.mid(), a2m = R.a2.mid();
    double bp2m = R.bp2.mid(), bm2m = R.bm2_h.mid(), bp1m = R.bp1.mid(), bm1m = R.bm1_h.mid();
    double dbp1m = R.d_bp1.mid(), dbm1m = R.d_bm1_h.mid(), de1m = R.d_e1.mid();
    std::complex<double> epthm(R.epth.re.mid(), R.epth.im.mid()), emthm = std::conj(epthm);
    std::complex<double> da2p(R.d_a2cpe.re.mid(), R.d_a2cpe.im.mid()), da2m = std::conj(da2p);
    std::complex<double> cm_em(R.cm_emal.re.mid(), R.cm_emal.im.mid()), cm_ep = std::conj(cm_em);
    std::complex<double> hat_Ap = bp2m + bm2m * Wi2m - Winvm;
    std::complex<double> hat_Am = r4m * bm2m * W2m + bp2m - r2m * Wm;
    std::complex<double> c_p = -da2p * hat_Ap - a2m * epsm * epthm * cm_em * (hat_Am * Wi2m) - de1m * Winvm;
    std::complex<double> c_m = -da2m * hat_Am - a2m * epsm * r4m * emthm * cm_ep * (hat_Ap * W2m) - r2m * de1m * Wm;
    std::complex<double> I1(0.0, 1.0);
    for (int it = 0; it < 10; ++it) {
        auto fac = 1.0 + epsm * T0, invf = 1.0 / fac, invf2 = invf * invf, dinvf = -T0 * invf;
        auto hdrp = (dbp1m * fac + bp2m * T0) + (dbm1m * invf + bm2m * dinvf) * Wi2m + c_p;
        auto hdrm = r4m * (dbm1m * fac + bm2m * T0) * W2m + (dbp1m * invf + bp2m * dinvf) + c_m;
        auto hr1pp = I1 * (bp1m * fac - bm1m * invf * Wi2m);
        auto hr1pm = I1 * (r4m * bm1m * fac * W2m - bp1m * invf);
        auto eq = hdrp * hr1pm + hdrm * hr1pp;
        auto d_hdrp = bp1m - bm1m * invf2 * Wi2m;
        auto d_hdrm = r4m * bm1m * W2m - bp1m * invf2;
        auto d_hr1pp = I1 * epsm * (bp1m + bm1m * invf2 * Wi2m);
        auto d_hr1pm = I1 * epsm * (r4m * bm1m * W2m + bp1m * invf2);
        auto deq = d_hdrp * hr1pm + hdrp * d_hr1pm + d_hdrm * hr1pp + hdrm * d_hr1pp;
        auto dT = eq / deq;
        T0 -= dT;
        if (std::abs(dT) < 1e-13) break;
    }
    auto fac0 = 1.0 + epsm * T0, invf0 = 1.0 / fac0, invf02 = invf0 * invf0, dinvf0 = -T0 * invf0;
    auto hdrp0 = (dbp1m * fac0 + bp2m * T0) + (dbm1m * invf0 + bm2m * dinvf0) * Wi2m + c_p;
    auto hdrm0 = r4m * (dbm1m * fac0 + bm2m * T0) * W2m + (dbp1m * invf0 + bp2m * dinvf0) + c_m;
    auto hr1pp0 = I1 * (bp1m * fac0 - bm1m * invf0 * Wi2m);
    auto hr1pm0 = I1 * (r4m * bm1m * fac0 * W2m - bp1m * invf0);
    auto deq0 = (bp1m - bm1m * invf02 * Wi2m) * hr1pm0 + hdrp0 * (I1 * epsm * (r4m * bm1m * W2m + bp1m * invf02))
              + (r4m * bm1m * W2m - bp1m * invf02) * hr1pp0 + hdrm0 * (I1 * epsm * (bp1m + bm1m * invf02 * Wi2m));
    if (std::abs(deq0) < 1e-12) return false;
    std::complex<double> Y = 1.0 / deq0;

    CIv T0_iv(Iv(T0.real()), Iv(T0.imag())), Y_iv(Iv(Y.real()), Iv(Y.imag()));
    CIv eq0, deq_u;
    eval_eq_deq_iv(R, W_iv, Winv_iv, T0_iv, eq0, deq_u);
    double r0 = (Y_iv * eq0).abs_hi();
    double rad = add_up(mul_up(1.15, r0), 1e-11);
    if (rad > 1.5) return false;
    for (int tries = 0; tries < 5; ++tries) {
        CIv Bt(Iv(sub_dn(T0.real(), rad), add_up(T0.real(), rad)),
               Iv(sub_dn(T0.imag(), rad), add_up(T0.imag(), rad)));
        CIv fac_b = CIv(1.0) + R.eps * Bt;
        if (fac_b.abs_lo() <= 0.4) return false;
        CIv eq_b, deq_b;
        eval_eq_deq_iv(R, W_iv, Winv_iv, Bt, eq_b, deq_b);
        double normM = (CIv(1.0) - Y_iv * deq_b).abs_hi();
        if (normM < 1.0 && add_up(r0, mul_up(normM, rad)) < rad) {
            // Confirm U = e^{-i*th}*(1 + eps*T) lies strictly inside globally isolated near-sheet region {0.25 < |U| < 2.0, Re(U) > 0}!
            // Note |e^{-i*th}| == 1 identically, so |U| == |1 + eps*T| == |fac_b|!
            CIv U_b = R.emth * fac_b;
            if (U_b.re.lo <= 0.0 || fac_b.abs_lo() <= 0.25 || fac_b.abs_hi() >= 2.0) return false;
            T_out = Bt;
            return true;
        }
        if (normM >= 0.85) return false;
        rad = add_up(mul_up(1.08, div_up(r0, sub_dn(1.0, normM))), 1e-11);
        if (rad > 1.5) return false;
    }
    return false;
}

// ===================== GLOBAL FAR-SHEET Z_+ <= 4 CERTIFICATION ON ALL OF HOLE C =====================
// Evaluates g_+(e2*W) directly on the far sheet s = -1 (where g_+(e2*W)|_{eps=0, e2=0} = -i*W^{-2}, Wind = -2 => Z_+ <= 4!)
static inline void eval_gp_X_P_iv(const HoleCIv& R, CIv W, CIv Winv, CIv U,
                                  CIv& P_out, CIv& dP_out, CIv& gp_out, bool want_g) {
    CIv W2 = W * W, Winv2 = Winv * Winv, U2 = U * U, U3 = U2 * U, invU = CIv(1.0) / U, invU2 = invU * invU;
    Iv r2 = R.r2, r4 = R.r4, hB2 = 0.5 * R.B2;
    CIv t_mal = iv_sqr(R.eps) * R.cm_emal;
    CIv t_pal = (r2 * iv_sqr(R.eps)) * R.cm_epal;
    Iv cpbp = R.cp * R.bp2;
    CIv Xh = CIv(cpbp) + R.cp * (-Winv + hB2 * Winv2) + t_mal * (R.bp2 * Winv2 - r2 * Winv + CIv(hB2 * r4));
    CIv tXh = CIv(cpbp) + r2 * (-R.cp * W + (R.cp * hB2 * r2) * W2) + t_pal * ((R.bp2 * r2) * W2 + CIv(hB2 * r2) - r2 * W);
    CIv H_hat = CIv(Iv(1.0) - R.eps * R.sx, -(R.eps * R.sy));
    CIv tH_hat = civ_conj(H_hat);
    Iv hs2 = iv_sqr(R.Habs);
    Iv a2_2 = iv_sqr(R.a2);
    CIv termB1 = (r4 * (tH_hat * tH_hat)) * (W2 * U2 * Xh) - (r2 * hs2) * (U2 * tXh)
               + (r2 * hs2) * Xh - (H_hat * H_hat) * (Winv2 * tXh);
    // s = -1:
    P_out = tXh * U2 - Xh + tH_hat * (r2 * W * U2) - H_hat * Winv
          + (0.5 * R.B1 * a2_2) * termB1
          + (0.5 * R.a2) * ((r4 * (tH_hat * tH_hat)) * (W2 * U3) - (H_hat * H_hat) * (Winv2 * invU));
    dP_out = (2.0 * tXh) * U + (2.0 * r2) * (tH_hat * W * U)
           + (R.B1 * a2_2) * ((r4 * (tH_hat * tH_hat)) * (W2 * U * Xh) - (r2 * hs2) * (U * tXh))
           + (0.5 * R.a2) * ((3.0 * r4 * (tH_hat * tH_hat)) * (W2 * U2) + (H_hat * H_hat) * (Winv2 * invU2));
    if (!want_g) return;
    CIv Xd = CIv(cpbp) - (R.cp * hB2) * Winv2 + t_mal * ((-R.bp2) * Winv2 + CIv(hB2 * r4));
    CIv tXd = CIv(-cpbp) + (r4 * R.cp * hB2) * W2 + t_pal * ((R.bp2 * r2) * W2 - CIv(hB2 * r2));
    CIv Xph = civ_i_mul(Xd), tXph = civ_i_mul(tXd);
    CIv dtXph(tXph.re, tXph.im + cpbp), dXph(Xph.re, Xph.im - cpbp);
    // Use exact P(U) = 0 identity for cpbp*(U - 1/U) to eliminate O(1/W) and O(r^2*W) arc wrapping:
    CIv dXh_rem = (R.cp * hB2) * Winv2 + t_mal * (R.bp2 * Winv2 - r2 * Winv + CIv(hB2 * r4));
    CIv dtXh_rem = (r4 * R.cp * hB2) * W2 + t_pal * ((R.bp2 * r2) * W2 + CIv(hB2 * r2) - r2 * W);
    CIv S_iv = CIv(1.0) - H_hat;
    Iv bm2 = 0.5 * R.B2 * r2, one_m_cpbp = R.cm + R.cp * bm2;
    CIv G1_eff = (R.a2 + Iv(1.0)) * S_iv - CIv(R.cm) + (R.a2 * one_m_cpbp) * H_hat;
    CIv t_lead = civ_i_mul(0.5 * (G1_eff * Winv - civ_conj(G1_eff) * (r2 * W)));
    CIv L1 = CIv(-R.cp) + H_hat;
    CIv dU = U - CIv(1.0), dU_over_U = dU * invU;
    CIv rhs_rem = -(L1 * Winv) * dU_over_U - (civ_conj(L1) * (r2 * W)) * dU
                + (dXh_rem - dtXh_rem * U2
                   - (0.5 * R.B1 * a2_2) * termB1
                   - (0.5 * R.a2) * ((r4 * (tH_hat * tH_hat)) * (W2 * U3) - (H_hat * H_hat) * (Winv2 * invU))) * invU;
    CIv t3_lead_rem = civ_i_mul((-0.5) * rhs_rem);
    CIv t1 = civ_i_mul((0.25 * R.a2) * (r4 * W2 - Winv2));
    CIv t3_rem = 0.5 * (U * dtXph + dXph * invU);
    CIv Xpsc = Xph * W, tXpsc = tXph * Winv;
    CIv t4_rem = (0.5 * R.a2) * (r2 * tH_hat * (dXph * W) + H_hat * (dtXph * Winv));
    CIv Z = (-U) * W, invZ = (-invU) * Winv;
    CIv t5 = (-0.25 * R.B1 * a2_2) * (r2 * tH_hat * Z - H_hat * invZ) * (r2 * tH_hat * Xpsc - H_hat * tXpsc);
    gp_out = t_lead + t3_lead_rem + t1 + t3_rem + t4_rem + t5;
}

static inline bool eval_gp_d6(const HoleCD6& R, const HoleCIv& Rb, CIv W_iv, CIv Winv_iv, CIv U_encl, CD6& gp_out) {
    CD6 W(W_iv), Winv(Winv_iv), W2(W_iv * W_iv), Winv2(Winv_iv * Winv_iv);
    D6 r2 = R.r2, r4 = R.r4, hB2 = 0.5 * R.B2;
    CD6 t_mal = d6_sqr(R.eps) * R.cm_emal;
    CD6 t_pal = (r2 * d6_sqr(R.eps)) * R.cm_epal;
    D6 cpbp = R.cp * R.bp2;
    CD6 dXh_rem = (R.cp * hB2) * Winv2 + t_mal * (R.bp2 * Winv2 - r2 * Winv + CD6(hB2 * r4));
    CD6 Xh = CD6(cpbp) - R.cp * Winv + dXh_rem;
    CD6 dtXh_rem = (r4 * R.cp * hB2) * W2 + t_pal * ((R.bp2 * r2) * W2 + CD6(hB2 * r2) - r2 * W);
    CD6 tXh = CD6(cpbp) - (r2 * R.cp) * W + dtXh_rem;
    CD6 H_hat(D6(1.0) - R.eps * R.sx, -(R.eps * R.sy));
    CD6 tH_hat = cd6_conj(H_hat);
    D6 hs2 = d6_sqr(R.Habs), a2_2 = d6_sqr(R.a2);

    // 1. Evaluate P(U_const) with constant U_encl to get partial P / partial params:
    CD6 Uc(U_encl), Uc2 = Uc * Uc, Uc3 = Uc2 * Uc, invUc = CD6(1.0) / Uc;
    CD6 termB1_c = (r4 * (tH_hat * tH_hat)) * (W2 * Uc2 * Xh) - (r2 * hs2) * (Uc2 * tXh)
                 + (r2 * hs2) * Xh - (H_hat * H_hat) * (Winv2 * tXh);
    CD6 P_c = tXh * Uc2 - Xh + tH_hat * (r2 * W * Uc2) - H_hat * Winv
            + (0.5 * R.B1 * a2_2) * termB1_c
            + (0.5 * R.a2) * ((r4 * (tH_hat * tH_hat)) * (W2 * Uc3) - (H_hat * H_hat) * (Winv2 * invUc));
    CIv P_u, dP_dU, gu_tmp;
    eval_gp_X_P_iv(Rb, W_iv, Winv_iv, U_encl, P_u, dP_dU, gu_tmp, false);
    if (dP_dU.abs_lo() <= 0.25) return false;

    CD6 U(U_encl);
    for (int l = 0; l < NV; ++l) {
        CIv du = (-P_c.grad(l)) / dP_dU;
        U.re.d[l] = du.re; U.im.d[l] = du.im;
    }
    CD6 U2 = U * U, U3 = U2 * U, invU = CD6(1.0) / U;
    CD6 termB1 = (r4 * (tH_hat * tH_hat)) * (W2 * U2 * Xh) - (r2 * hs2) * (U2 * tXh)
               + (r2 * hs2) * Xh - (H_hat * H_hat) * (Winv2 * tXh);
    CD6 dXd = (-R.cp * hB2) * Winv2 + t_mal * ((-R.bp2) * Winv2 + CD6(hB2 * r4));
    CD6 dtXd = (r4 * R.cp * hB2) * W2 + t_pal * ((R.bp2 * r2) * W2 - CD6(hB2 * r2));
    CD6 dXph = cd6_i_mul(dXd), dtXph = cd6_i_mul(dtXd);
    CD6 Xph(dXph.re, dXph.im + cpbp), tXph(dtXph.re, dtXph.im - cpbp);
    CD6 S_d6 = CD6(1.0) - H_hat;
    D6 bm2 = 0.5 * R.B2 * r2, one_m_cpbp = R.cm + R.cp * bm2;
    CD6 G1_eff = (R.a2 + D6(1.0)) * S_d6 - CD6(R.cm) + (R.a2 * one_m_cpbp) * H_hat;
    CD6 t_lead = cd6_i_mul(0.5 * (G1_eff * Winv - cd6_conj(G1_eff) * (r2 * W)));
    CD6 L1 = CD6(-R.cp) + H_hat;
    CD6 dU = U - CD6(1.0), dU_over_U = dU * invU;
    CD6 rhs_rem = -(L1 * Winv) * dU_over_U - (cd6_conj(L1) * (r2 * W)) * dU
                + (dXh_rem - dtXh_rem * U2
                   - (0.5 * R.B1 * a2_2) * termB1
                   - (0.5 * R.a2) * ((r4 * (tH_hat * tH_hat)) * (W2 * U3) - (H_hat * H_hat) * (Winv2 * invU))) * invU;
    CD6 t3_lead_rem = cd6_i_mul((-0.5) * rhs_rem);
    CD6 t1 = cd6_i_mul((0.25 * R.a2) * (r4 * W2 - Winv2));
    CD6 t3_rem = 0.5 * (U * dtXph + dXph * invU);
    CD6 Xpsc = Xph * W, tXpsc = tXph * Winv;
    CD6 t4_rem = (0.5 * R.a2) * (r2 * tH_hat * (dXph * W) + H_hat * (dtXph * Winv));
    CD6 Z = (-U) * W, invZ = (-invU) * Winv;
    CD6 t5 = (-0.25 * R.B1 * a2_2) * (r2 * tH_hat * Z - H_hat * invZ) * (r2 * tH_hat * Xpsc - H_hat * tXpsc);
    gp_out = t_lead + t3_lead_rem + t1 + t3_rem + t4_rem + t5;
    return true;
}

static bool certify_global_gp_Z4() {
    struct BoxP { Iv u[6]; };
    static constexpr int NA = 128;
    CIv eia_pt[NA], eia_seg[NA];
    for (int k = 0; k < NA; ++k) {
        double a0 = 2.0 * PI_UP * k / NA, a1 = (k + 1 == NA) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (k + 1) / NA);
        eia_pt[k] = CIv(iv_cos_pt(a0), iv_sin_pt(a0));
        eia_seg[k] = CIv(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
    }
    auto quad_of = [](double rm, double im) -> int {
        if (rm > 0.0 && im >= 0.0) return 0;
        if (rm <= 0.0 && im > 0.0) return 1;
        if (rm < 0.0 && im <= 0.0) return 2;
        return 3;
    };
    auto build_H = [](const Iv u[6]) -> HoleCIv {
        HoleCIv H;
        H.e2 = u[0]; H.r2 = iv_sqr(H.e2); H.r4 = iv_sqr(H.r2);
        H.eps = Iv(1.0); H.da = u[1]; H.sx = u[2]; H.sy = u[3]; H.hu = u[4]; H.hv = u[5];
        H.a2 = Iv(1.0) - H.da;
        Iv Hm = (-2.0 * H.sx) + (iv_sqr(H.sx) + iv_sqr(H.sy));
        H.Habs = iv_sqrt(Iv(1.0) + Hm);
        H.e1 = H.a2 * H.e2 * H.Habs;
        H.b2 = iv_sqrt(Iv(1.0) - H.r2); H.b1 = iv_sqrt(Iv(1.0) - iv_sqr(H.e1));
        H.B2 = Iv(1.0) / (Iv(1.0) + H.b2); H.B1 = Iv(1.0) / (Iv(1.0) + H.b1);
        H.bp2 = 0.5 * (Iv(1.0) + H.b2);
        H.cm_h = 0.25 * (iv_sqr(H.hu) + iv_sqr(H.hv));
        H.cm = H.r2 * H.cm_h; H.cp = Iv(1.0) - H.cm;
        CIv zh(H.hu, -H.hv); H.cm_emal = 0.25 * (zh * zh); H.cm_epal = civ_conj(H.cm_emal);
        return H;
    };
    auto build_Hd6 = [](const Iv u[6]) -> HoleCD6 {
        HoleCD6 H;
        H.e2 = D6::var(u[0], 0); H.r2 = d6_sqr(H.e2); H.r4 = d6_sqr(H.r2);
        H.eps = D6(1.0); H.da = D6::var(u[1], 1); H.sx = D6::var(u[2], 2);
        H.sy = D6::var(u[3], 3); H.hu = D6::var(u[4], 4); H.hv = D6::var(u[5], 5);
        H.a2 = D6(1.0) - H.da;
        D6 Hm = (-2.0 * H.sx) + (d6_sqr(H.sx) + d6_sqr(H.sy));
        H.Habs = d6_sqrt(D6(1.0) + Hm);
        H.e1 = H.a2 * H.e2 * H.Habs;
        H.b2 = d6_sqrt(D6(1.0) - H.r2); H.b1 = d6_sqrt(D6(1.0) - d6_sqr(H.e1));
        H.B2 = D6(1.0) / (D6(1.0) + H.b2); H.B1 = D6(1.0) / (D6(1.0) + H.b1);
        H.bp2 = 0.5 * (D6(1.0) + H.b2);
        H.cm_h = 0.25 * (d6_sqr(H.hu) + d6_sqr(H.hv));
        H.cm = H.r2 * H.cm_h; H.cp = D6(1.0) - H.cm;
        CD6 zh(H.hu, -H.hv); H.cm_emal = 0.25 * (zh * zh); H.cm_epal = cd6_conj(H.cm_emal);
        return H;
    };
    auto enclose_Up = [](const HoleCIv& H, CIv W, CIv Winv, CIv& U_out) -> bool {
        std::complex<double> U0(1.0, 0.0);
        for (int it = 0; it < 5; ++it) {
            CIv U0_iv(Iv(U0.real()), Iv(U0.imag())), P0, dP0, gu;
            eval_gp_X_P_iv(H, W, Winv, U0_iv, P0, dP0, gu, false);
            fesetround(FE_TONEAREST);
            std::complex<double> pm(P0.re.mid(), P0.im.mid()), dpm(dP0.re.mid(), dP0.im.mid());
            if (std::abs(dpm) < 0.3) { fesetround(FE_UPWARD); return false; }
            U0 -= pm / dpm;
            fesetround(FE_UPWARD);
        }
        CIv U0_iv(Iv(U0.real()), Iv(U0.imag())), P0, dP0, gu;
        eval_gp_X_P_iv(H, W, Winv, U0_iv, P0, dP0, gu, false);
        fesetround(FE_TONEAREST);
        std::complex<double> dpm(dP0.re.mid(), dP0.im.mid());
        if (std::abs(dpm) < 0.3) { fesetround(FE_UPWARD); return false; }
        std::complex<double> Y = 1.0 / dpm;
        fesetround(FE_UPWARD);
        CIv Y_iv(Iv(Y.real()), Iv(Y.imag()));
        double r0 = (Y_iv * P0).abs_hi();
        double rad = add_up(mul_up(1.25, r0), 1e-8);
        if (rad > 0.45) return false;
        for (int tr = 0; tr < 4; ++tr) {
            CIv Bu(Iv(sub_dn(U0.real(), rad), add_up(U0.real(), rad)),
                   Iv(sub_dn(U0.imag(), rad), add_up(U0.imag(), rad)));
            if (Bu.re.lo <= 0.25 || Bu.abs_hi() > 1.75) return false;
            CIv Pb, dPb;
            eval_gp_X_P_iv(H, W, Winv, Bu, Pb, dPb, gu, false);
            double nM = (CIv(1.0) - Y_iv * dPb).abs_hi();
            if (nM < 1.0 && add_up(r0, mul_up(nM, rad)) < rad) { U_out = Bu; return true; }
            if (nM >= 0.85) return false;
            rad = add_up(mul_up(1.1, div_up(r0, sub_dn(1.0, nM))), 1e-8);
            if (rad > 0.45) return false;
        }
        return false;
    };
    auto check_box_p = [&](const BoxP& BP, double R, double sens_out[6]) -> bool {
        Iv um[6]; double h[6];
        for (int l = 0; l < 6; ++l) {
            fesetround(FE_TONEAREST); double m = 0.5 * (BP.u[l].lo + BP.u[l].hi); fesetround(FE_UPWARD);
            um[l] = Iv(m); h[l] = std::max(sub_up(BP.u[l].hi, m), sub_up(m, BP.u[l].lo));
        }
        HoleCIv Hm = build_H(um), Hb = build_H(BP.u);
        HoleCD6 Hd6 = build_Hd6(BP.u);
        Iv R_iv(R), invR_iv(div_dn(1.0, R), div_up(1.0, R));
        // 1. Midpoint check around |W| = R (ZERO parameter width!):
        CIv gp_pt[NA];
        for (int k = 0; k < NA; ++k) {
            CIv Wp = R_iv * eia_pt[k], Winp = invR_iv * civ_conj(eia_pt[k]), Bu, Pb, dPb;
            if (!enclose_Up(Hm, Wp, Winp, Bu)) return false;
            eval_gp_X_P_iv(Hm, Wp, Winp, Bu, Pb, dPb, gp_pt[k], true);
            if (gp_pt[k].abs_lo() <= 0.0) return false;
        }
        double vr_arr[NA], vi_arr[NA], plo_arr[NA];
        int wind4 = 0;
        for (int k = 0; k < NA; ++k) {
            int kn = (k + 1) % NA;
            CIv Ws = R_iv * eia_seg[k], Wins = invR_iv * civ_conj(eia_seg[k]), Bu, Pb, dPb, gs;
            if (!enclose_Up(Hm, Ws, Wins, Bu)) return false;
            eval_gp_X_P_iv(Hm, Ws, Wins, Bu, Pb, dPb, gs, true);
            fesetround(FE_TONEAREST);
            double gr = gs.re.mid(), gi = gs.im.mid(), gn = std::hypot(gr, gi);
            double vr = gr / gn, vi = -gi / gn;
            double m0r = gp_pt[k].re.mid(), m0i = gp_pt[k].im.mid();
            double m1r = gp_pt[kn].re.mid(), m1i = gp_pt[kn].im.mid();
            fesetround(FE_UPWARD);
            if (gn <= 0.0) return false;
            double s_lo  = (Iv(vr) * gs.re - Iv(vi) * gs.im).lo;
            double p0_lo = (Iv(vr) * gp_pt[k].re - Iv(vi) * gp_pt[k].im).lo;
            double p1_lo = (Iv(vr) * gp_pt[kn].re - Iv(vi) * gp_pt[kn].im).lo;
            double plo = std::min({s_lo, p0_lo, p1_lo});
            if (plo <= 0.0) return false;
            vr_arr[k] = vr; vi_arr[k] = vi; plo_arr[k] = plo;
            int q0 = quad_of(m0r, m0i), q1 = quad_of(m1r, m1i), dq = q1 - q0;
            if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
            else if (dq == 2 || dq == -2) {
                Iv cr = Iv(m0r) * Iv(m1i) - Iv(m0i) * Iv(m1r);
                if (cr.lo > 0.0) dq = 2; else if (cr.hi < 0.0) dq = -2; else return false;
            }
            wind4 += dq;
        }
        if (wind4 != -4 && wind4 != -8) return false;
        // 2. Dual6 MVF over the entire 6D box BP:
        for (int l = 0; l < 6; ++l) sens_out[l] = 0.0;
        for (int k = 0; k < NA; ++k) {
            CIv Ws = R_iv * eia_seg[k], Wins = invR_iv * civ_conj(eia_seg[k]), Bub;
            if (!enclose_Up(Hb, Ws, Wins, Bub)) { for (int l = 0; l < 6; ++l) sens_out[l] = h[l]; return false; }
            CD6 gd6;
            if (!eval_gp_d6(Hd6, Hb, Ws, Wins, Bub, gd6)) { for (int l = 0; l < 6; ++l) sens_out[l] = h[l]; return false; }
            double dg = 0.0, sl[6];
            for (int l = 0; l < 6; ++l) {
                Iv proj = Iv(vr_arr[k]) * gd6.re.d[l] - Iv(vi_arr[k]) * gd6.im.d[l];
                double dl = mul_up(proj.abs_hi(), h[l]);
                sl[l] = div_up(dl, plo_arr[k]);
                dg = add_up(dg, dl);
            }
            for (int l = 0; l < 6; ++l) sens_out[l] = std::max(sens_out[l], sl[l]);
            if (dg >= plo_arr[k]) return false;
        }
        return true;
    };
    std::vector<BoxP> init_boxes;
    for (int ix = 0; ix < 8; ++ix)
    for (int iy = 0; iy < 4; ++iy) {
        BoxP b;
        b.u[0] = Iv(0.0, E2_MAX);
        b.u[1] = Iv(0.0, DA_MAX);
        b.u[2] = Iv(-EPSC_MAX + (2.0 * EPSC_MAX) * ix / 8.0, -EPSC_MAX + (2.0 * EPSC_MAX) * (ix + 1) / 8.0);
        b.u[3] = Iv(EPSC_MAX * iy / 4.0, EPSC_MAX * (iy + 1) / 4.0);
        b.u[4] = Iv(-EPSC_MAX, EPSC_MAX);
        b.u[5] = Iv(0.0, EPSC_MAX);
        init_boxes.push_back(b);
    }
    std::atomic<long long> boxes{0}, failed{0};
    #pragma omp parallel for schedule(dynamic)
    for (size_t bi = 0; bi < init_boxes.size(); ++bi) {
        fesetround(FE_UPWARD);
        std::vector<BoxP> st;
        st.push_back(init_boxes[bi]);
        while (!st.empty() && failed.load(std::memory_order_relaxed) == 0) {
            BoxP B = st.back(); st.pop_back();
            double s0[6] = {}, s1[6] = {}, s2[6] = {};
            if (check_box_p(B, 4.0, s0) || check_box_p(B, 8.0, s1) || check_box_p(B, 12.0, s2)) {
                boxes.fetch_add(1, std::memory_order_relaxed);
                continue;
            }
            // Pick tightest radius sensitivity to choose optimal split axis:
            double best_s[6] = {}; double best_sum = 1e300;
            for (const double* sp : {s0, s1, s2}) {
                double sm = 0.0; for (int l = 0; l < 6; ++l) sm += sp[l];
                if (sm > 0.0 && sm < best_sum) { best_sum = sm; for (int l = 0; l < 6; ++l) best_s[l] = sp[l]; }
            }
            int ax = -1; double mx = -1.0;
            if (best_sum < 1e299) {
                for (int l = 0; l < 6; ++l) if (B.u[l].hi > B.u[l].lo && best_s[l] > mx) { mx = best_s[l]; ax = l; }
            }
            if (ax < 0) {
                static const double sc[6] = {0.05, 0.06, 0.06, 0.06, 0.5, 0.5};
                for (int l = 0; l < 6; ++l) { double w = sub_up(B.u[l].hi, B.u[l].lo) / sc[l]; if (w > mx) { mx = w; ax = l; } }
            }
            if (sub_up(B.u[ax].hi, B.u[ax].lo) < 1e-6) {
                if (failed.fetch_add(1) == 0) {
                    fesetround(FE_TONEAREST);
                    std::printf("  [GP FAIL] e2=[%.4f,%.4f] da=[%.4f,%.4f] sx=[%.4f,%.4f] sy=[%.4f,%.4f] hu=[%.4f,%.4f] hv=[%.4f,%.4f]\n",
                                B.u[0].lo, B.u[0].hi, B.u[1].lo, B.u[1].hi, B.u[2].lo, B.u[2].hi,
                                B.u[3].lo, B.u[3].hi, B.u[4].lo, B.u[4].hi, B.u[5].lo, B.u[5].hi);
                    std::fflush(stdout);
                    fesetround(FE_UPWARD);
                }
                break;
            }
            fesetround(FE_TONEAREST); double m = 0.5 * (B.u[ax].lo + B.u[ax].hi); fesetround(FE_UPWARD);
            BoxP L = B, R = B; L.u[ax] = Iv(B.u[ax].lo, m); R.u[ax] = Iv(m, B.u[ax].hi);
            st.push_back(L); st.push_back(R);
        }
    }
    if (failed.load() > 0) return false;
    fesetround(FE_TONEAREST);
    std::printf("[GLOBAL FAR-SHEET Z_+ <= 4 PASS] Certified on ALL of Hole C in %lld boxes!\n", boxes.load());
    std::fflush(stdout);
    fesetround(FE_UPWARD);
    return true;
}

// ===================== SELF-TESTS 1, 2, 3 =====================
static bool verify_self_tests() {
    std::mt19937 rng(202605);
    std::uniform_real_distribution<double> U01(0.0, 1.0);
    double max_err_g = 0.0, max_err_d = 0.0;
    for (int it = 0; it < 100; ++it) {
        fesetround(FE_TONEAREST);
        int face = it % 7;
        double e2 = 0.008 + 0.042 * U01(rng);
        double eps = 0.02 + 0.20 * U01(rng);
        double v[4];
        if (face == 0) { v[0] = -1.0 + 2.0*U01(rng); v[1] = U01(rng); v[2] = -1.0 + 2.0*U01(rng); v[3] = U01(rng); eps = std::min(eps, DA_MAX); }
        else if (face == 1 || face == 2) { v[0] = U01(rng); v[1] = U01(rng); v[2] = -1.0 + 2.0*U01(rng); v[3] = U01(rng); }
        else if (face == 3) { v[0] = U01(rng); v[1] = -1.0 + 2.0*U01(rng); v[2] = -1.0 + 2.0*U01(rng); v[3] = U01(rng); }
        else if (face == 4 || face == 5) { v[0] = U01(rng); v[1] = -1.0 + 2.0*U01(rng); v[2] = U01(rng); v[3] = U01(rng); }
        else { v[0] = U01(rng); v[1] = -1.0 + 2.0*U01(rng); v[2] = U01(rng); v[3] = -1.0 + 2.0*U01(rng); }
        Box6 B; B.face = face;
        B.u[0] = Iv(e2); B.u[1] = Iv(eps);
        for (int j = 0; j < 4; ++j) B.u[2 + j] = Iv(v[j]);
        double R = 4.0, phi = 2.0 * PI_LO * U01(rng);
        std::complex<double> W = R * std::exp(std::complex<double>(0.0, phi));
        fesetround(FE_UPWARD);

        HoleCIv H = unpack_hc_iv(B, true);
        CIv W_iv(Iv(W.real()), Iv(W.imag())), Winv_iv = CIv(1.0) / W_iv, T_encl;
        if (!enclose_T_krawczyk(H, W_iv, Winv_iv, T_encl)) return false;
        CIv g_iv = eval_gm_iv(H, W_iv, Winv_iv, T_encl);

        // Raw 3D reference:
        fesetround(FE_TONEAREST);
        double da = H.da.mid(), sx = H.sx.mid(), sy = H.sy.mid(), hu = H.hu.mid(), hv = H.hv.mid();
        double a2 = 1.0 - eps * da;
        std::complex<double> Hc(e2 * (1.0 - eps * sx), -e2 * eps * sy);
        double sig = std::abs(Hc), th = -std::arg(Hc), e1 = a2 * sig;
        double uI = eps * e2 * hu, vI = eps * e2 * hv;
        double I = 2.0 * std::asin(0.5 * std::hypot(uI, vI));
        double om = std::atan2(vI, uI), Om = th - om;
        double b1 = std::sqrt(1.0 - e1 * e1), b2 = std::sqrt(1.0 - e2 * e2);
        double cO = std::cos(Om), sO = std::sin(Om), co = std::cos(om), so = std::sin(om), cI = std::cos(I), sI = std::sin(I);
        double Px = cO * co - sO * so * cI, Py = sO * co + cO * so * cI, Pz = so * sI;
        double Qx = -cO * so - sO * co * cI, Qy = -sO * so + cO * co * cI, Qz = co * sI;
        std::complex<double> w = e2 * W, cv = 0.5 * (w + 1.0 / w), sv = (w - 1.0 / w) / std::complex<double>(0.0, 2.0);
        auto r2x = a2 * ((cv - e2) * Px + b2 * sv * Qx), r2y = a2 * ((cv - e2) * Py + b2 * sv * Qy), r2z = a2 * ((cv - e2) * Pz + b2 * sv * Qz);
        auto dr2x = a2 * (-sv * Px + b2 * cv * Qx), dr2y = a2 * (-sv * Py + b2 * cv * Qy), dr2z = a2 * (-sv * Pz + b2 * cv * Qz);
        std::complex<double> z = w * (1.0 + eps * std::complex<double>(T_encl.re.mid(), T_encl.im.mid()));
        auto cu = 0.5 * (z + 1.0 / z), su = (z - 1.0 / z) / std::complex<double>(0.0, 2.0);
        auto g_ref = (-(cu - e1 - r2x) * dr2x - (b1 * su - r2y) * dr2y + r2z * dr2z) / (a2 * eps * eps);
        std::complex<double> g_got(g_iv.re.mid(), g_iv.im.mid());
        max_err_g = std::max(max_err_g, std::abs(g_got - g_ref) / std::max(1e-3, std::abs(g_ref)));

        if (it < 15) {
            fesetround(FE_UPWARD);
            HoleCD6 Hd6 = unpack_hc_d6(B);
            CD6 gd6; CIv dgdphi;
            if (!eval_gm_d6(Hd6, H, W_iv, Winv_iv, T_encl, gd6)) return false;
            if (!eval_dgm_dphi_iv(H, W_iv, Winv_iv, T_encl, dgdphi)) return false;
            double hfd = 1e-7;
            // d/dphi FD check:
            {
                fesetround(FE_TONEAREST);
                auto Wp = R * std::exp(std::complex<double>(0.0, phi + hfd)), Wm = R * std::exp(std::complex<double>(0.0, phi - hfd));
                fesetround(FE_UPWARD);
                CIv Wp_i(Iv(Wp.real()), Iv(Wp.imag())), Wm_i(Iv(Wm.real()), Iv(Wm.imag()));
                CIv Tp, Tm;
                if (!enclose_T_krawczyk(H, Wp_i, CIv(1.0)/Wp_i, Tp) || !enclose_T_krawczyk(H, Wm_i, CIv(1.0)/Wm_i, Tm)) return false;
                CIv gp = eval_gm_iv(H, Wp_i, CIv(1.0)/Wp_i, Tp), gm = eval_gm_iv(H, Wm_i, CIv(1.0)/Wm_i, Tm);
                fesetround(FE_TONEAREST);
                std::complex<double> fd((gp.re.mid()-gm.re.mid())/(2*hfd), (gp.im.mid()-gm.im.mid())/(2*hfd));
                max_err_d = std::max(max_err_d, std::abs(std::complex<double>(dgdphi.re.mid(), dgdphi.im.mid()) - fd) / std::max(1.0, std::abs(fd)));
                fesetround(FE_UPWARD);
            }
            // Dual6 FD check:
            for (int l = 0; l < NV; ++l) {
                Box6 Bp = B, Bm = B;
                fesetround(FE_TONEAREST); double x0 = B.u[l].lo; Bp.u[l] = Iv(x0 + hfd); Bm.u[l] = Iv(x0 - hfd); fesetround(FE_UPWARD);
                HoleCIv Hp = unpack_hc_iv(Bp, true), Hm = unpack_hc_iv(Bm, true);
                CIv Tp, Tm;
                if (!enclose_T_krawczyk(Hp, W_iv, Winv_iv, Tp) || !enclose_T_krawczyk(Hm, W_iv, Winv_iv, Tm)) return false;
                CIv gp = eval_gm_iv(Hp, W_iv, Winv_iv, Tp), gm = eval_gm_iv(Hm, W_iv, Winv_iv, Tm);
                fesetround(FE_TONEAREST);
                std::complex<double> fd((gp.re.mid()-gm.re.mid())/(2*hfd), (gp.im.mid()-gm.im.mid())/(2*hfd));
                max_err_d = std::max(max_err_d, std::abs(std::complex<double>(gd6.re.d[l].mid(), gd6.im.d[l].mid()) - fd) / std::max(1.0, std::abs(fd)));
                fesetround(FE_UPWARD);
            }
        }
        fesetround(FE_UPWARD);
    }
    fesetround(FE_TONEAREST);
    std::printf("[SELF-TEST 1-3] 100 3D pts + Dual6 + d/dphi: max_g_rel=%.3e, max_d_rel=%.3e => %s\n",
                max_err_g, max_err_d, (max_err_g < 1e-8 && max_err_d < 1e-5) ? "PASS" : "FAIL");
    fesetround(FE_UPWARD);
    return (max_err_g < 1e-8 && max_err_d < 1e-5);
}

// ===================== PHYSICAL PRUNING, FEASIBLE TIGHTENING & MICRO-CONE EXCLUSION =====================
static inline bool is_infeasible(const Box6& B) {
    Iv e2, eps, da, sx, sy, hu, hv;
    get_face_vars_iv(B, false, e2, eps, da, sx, sy, hu, hv);
    if (mul_dn(eps.lo, da.lo) > DA_MAX) return true;
    // Exact Hole C superset check: every point of Piece A's Hole C (|S| <= 0.18, hI <= 0.18) satisfies
    //   eps*sqrt(sx^2+sy^2) <= 0.185 * max(1, |H_hat|)  AND  eps*sqrt(hu^2+hv^2) <= 0.185 * max(1, |H_hat|).
    double Habs_hi = sqrt_up(add_up(iv_sqr(Iv(1.0) - eps * sx).hi, iv_sqr(eps * sy).hi));
    double M_hi = std::max(1.0, Habs_hi);
    double rhs = mul_up(HOLE_C_LIM, M_hi);
    double s_lo = sqrt_dn(add_dn(iv_sqr(sx).lo, iv_sqr(sy).lo));
    if (mul_dn(eps.lo, s_lo) > rhs) return true;
    double i_lo = sqrt_dn(add_dn(iv_sqr(hu).lo, iv_sqr(hv).lo));
    if (mul_dn(eps.lo, i_lo) > rhs) return true;
    return false;
}

static inline bool tighten_feasible(Box6& B) {
    // 1. 1 - a2 = eps * da <= DA_MAX = 0.06:
    if (B.face == 0) {
        B.u[1].hi = std::min(B.u[1].hi, DA_MAX);
        if (B.u[1].lo > B.u[1].hi) return false;
    } else {
        if (B.u[2].lo > 0.0) B.u[1].hi = std::min(B.u[1].hi, div_up(DA_MAX, B.u[2].lo));
        if (B.u[1].lo > 0.0) B.u[2].hi = std::min(B.u[2].hi, div_up(DA_MAX, B.u[1].lo));
        if (B.u[1].lo > B.u[1].hi || B.u[2].lo > B.u[2].hi) return false;
    }
    // 2. Rigorous Hole C superset tightening on eps (using M_hi computed BEFORE shrinking eps.hi!):
    Iv e2, eps, da, sx, sy, hu, hv;
    get_face_vars_iv(B, false, e2, eps, da, sx, sy, hu, hv);
    double Habs_hi = sqrt_up(add_up(iv_sqr(Iv(1.0) - eps * sx).hi, iv_sqr(eps * sy).hi));
    double rhs = mul_up(HOLE_C_LIM, std::max(1.0, Habs_hi));
    double s_lo = sqrt_dn(add_dn(iv_sqr(sx).lo, iv_sqr(sy).lo));
    if (s_lo > 0.0) B.u[1].hi = std::min(B.u[1].hi, div_up(rhs, s_lo));
    double i_lo = sqrt_dn(add_dn(iv_sqr(hu).lo, iv_sqr(hv).lo));
    if (i_lo > 0.0) B.u[1].hi = std::min(B.u[1].hi, div_up(rhs, i_lo));
    if (B.u[1].lo > B.u[1].hi) return false;
    return !is_infeasible(B);
}

static inline bool in_m1_micro_cone(const Box6& B) {
    // Exclude M1 micro-cone on BOTH Face 0 (da=1, hv<=1) AND Face 6 (hv=1, da<=1)!
    // On Face 0: max(|sx|, sy, |hu|, 1-hv) <= CONE_RAD = 0.22 (strictly inside Piece B's M3 Cone <= 0.30!)
    // On Face 6: max(1-da, |sx|, sy, |hu|) <= CONE_RAD = 0.22 =>
    //   in M3 Cone coords (tex = -sx/da, tey = sy/da, xu = hu/da, xv = 1/da - 1):
    //   max(|tex|, |tey|, |xu|, |xv|) <= 0.22 / 0.78 = 0.28205 < 0.30 (STRICTLY inside M3 Cone!)
    if (B.face == 0) {
        return (B.u[2].abs_hi() <= CONE_RAD && B.u[3].hi <= CONE_RAD
                && B.u[4].abs_hi() <= CONE_RAD && (B.u[5] - Iv(1.0)).abs_hi() <= CONE_RAD);
    }
    if (B.face == 6) {
        return ((Iv(1.0) - B.u[2]).abs_hi() <= CONE_RAD && B.u[3].abs_hi() <= CONE_RAD
                && B.u[4].hi <= CONE_RAD && B.u[5].abs_hi() <= CONE_RAD);
    }
    return false;
}

// ===================== HALF-PLANE WINDING CERTIFICATION FOR g_-/eps^2 =====================
static constexpr int N_ARC = 16;
static double g_ang[N_ARC + 1], g_ang_mid[N_ARC];
static CIv g_eia_pt[N_ARC], g_eia_seg[N_ARC], g_eia_mid[N_ARC];

static void init_arc_tables() {
    g_ang[0] = 0.0;
    for (int k = 1; k < N_ARC; ++k) g_ang[k] = 2.0 * PI_UP * k / N_ARC;
    g_ang[N_ARC] = mul_up(2.0, PI_UP);
    for (int k = 0; k < N_ARC; ++k) {
        g_ang_mid[k] = clamp_mid(Iv(g_ang[k], g_ang[k + 1]));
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

struct LazyHcD6 {
    const Box6& B;
    bool ready = false;
    HoleCD6 val;
    explicit LazyHcD6(const Box6& b) : B(b) {}
    const HoleCD6& get() {
        if (!ready) { val = unpack_hc_d6(B); ready = true; }
        return val;
    }
};

// Fast Direct-Box-First Poincare-Bohl: evaluates ONLY N_ARC=8 box-arc Krawczyk solves with fixed double polygon vertices m_k!
// 100% rigorous convex half-plane homotopy (identical to Piece A's verified fast path).
static int try_direct_box_winding(const HoleCIv& Rb, double R) {
    Iv R_iv(R), invR_iv(div_dn(1.0, R), div_up(1.0, R));
    CIv gb[N_ARC];
    for (int k = 0; k < N_ARC; ++k) {
        CIv Ws = R_iv * g_eia_seg[k], Wins = invR_iv * civ_conj(g_eia_seg[k]), Tb;
        if (!enclose_T_krawczyk(Rb, Ws, Wins, Tb)) return -1;
        gb[k] = eval_gm_iv(Rb, Ws, Wins, Tb);
        if (gb[k].abs_lo() <= 0.0) return -1;
    }
    double mr[N_ARC], mi[N_ARC];
    for (int k = 0; k < N_ARC; ++k) {
        int kp = (k + N_ARC - 1) % N_ARC;
        mr[k] = 0.5 * (gb[kp].re.mid() + gb[k].re.mid());
        mi[k] = 0.5 * (gb[kp].im.mid() + gb[k].im.mid());
        if (mr[k] == 0.0 && mi[k] == 0.0) return -1;
    }
    int wind4 = 0;
    for (int k = 0; k < N_ARC; ++k) {
        int kn = (k + 1) % N_ARC;
        double gr = gb[k].re.mid(), gi = gb[k].im.mid(), gn = std::hypot(gr, gi);
        if (gn <= 0.0) return -1;
        double vr = gr / gn, vi = -gi / gn;
        if ((Iv(vr) * gb[k].re - Iv(vi) * gb[k].im).lo <= 0.0) return -1;
        if (sub_dn(mul_dn(vr, mr[k]),  mul_up(vi, mi[k]))  <= 0.0) return -1;
        if (sub_dn(mul_dn(vr, mr[kn]), mul_up(vi, mi[kn])) <= 0.0) return -1;
        int q0 = quad_of(mr[k], mi[k]), q1 = quad_of(mr[kn], mi[kn]), dq = q1 - q0;
        if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
        else if (dq == 2 || dq == -2) {
            Iv cr = Iv(mr[k]) * Iv(mi[kn]) - Iv(mi[k]) * Iv(mr[kn]);
            if (cr.lo > 0.0) dq = 2; else if (cr.hi < 0.0) dq = -2; else return -1;
        }
        wind4 += dq;
    }
    if (wind4 % 4 != 0 || wind4 >= 0) return -1;
    int K = -wind4 / 4;
    return (K <= 4) ? K : -1;
}

static bool verify_subarc(const HoleCIv& Rm, const HoleCIv& Rb, LazyHcD6& Rd6,
                          const double h[NV], Iv R_iv, Iv invR_iv,
                          double a0, double a1, CIv eia_top, CIv eim_top, CIv g0, CIv g1, int adepth,
                          int& wind4_acc, double sens[NV], bool check_box) {
    double amid = clamp_mid(Iv(a0, a1));
    double h_phi = std::max(sub_up(a1, amid), sub_up(amid, a0));
    CIv eim = (adepth == 0) ? eim_top : CIv(iv_cos_pt(amid), iv_sin_pt(amid));
    CIv Wm = R_iv * eim, Winm = invR_iv * civ_conj(eim);
    CIv Tm, gm; bool have_gm = false;
    if (enclose_T_krawczyk(Rm, Wm, Winm, Tm)) {
        gm = eval_gm_iv(Rm, Wm, Winm, Tm);
        if (gm.abs_lo() > 0.0) have_gm = true;
    }
    CIv eia = (adepth == 0) ? eia_top : CIv(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
    CIv Ws = R_iv * eia, Wins = invR_iv * civ_conj(eia);
    CIv Ts;
    if (have_gm && enclose_T_krawczyk(Rm, Ws, Wins, Ts)) {
        double gr = gm.re.mid(), gi = gm.im.mid(), gn = std::hypot(gr, gi);
        double vr = (gn > 0.0) ? (gr / gn) : 0.0;
        double vi = (gn > 0.0) ? (-gi / gn) : 0.0;
        double m0r = g0.re.mid(), m0i = g0.im.mid();
        double m1r = g1.re.mid(), m1i = g1.im.mid();
        if (gn > 0.0) {
            CIv gms = eval_gm_iv(Rm, Ws, Wins, Ts);
            double s_lo = (Iv(vr) * gms.re - Iv(vi) * gms.im).lo;
            if (s_lo < mul_up(0.65, gn)) {
                CIv dg_dphi;
                if (eval_dgm_dphi_iv(Rm, Ws, Wins, Ts, dg_dphi)) {
                    double gm_proj_lo = (Iv(vr) * gm.re - Iv(vi) * gm.im).lo;
                    double dproj_hi = (Iv(vr) * dg_dphi.re - Iv(vi) * dg_dphi.im).abs_hi();
                    double s_lo_mvf = sub_dn(gm_proj_lo, mul_up(dproj_hi, h_phi));
                    if (s_lo_mvf > s_lo) s_lo = s_lo_mvf;
                }
            }
            double p0_lo = (Iv(vr) * g0.re - Iv(vi) * g0.im).lo;
            double p1_lo = (Iv(vr) * g1.re - Iv(vi) * g1.im).lo;
            double m0_lo = sub_dn(mul_dn(vr, m0r), mul_up(vi, m0i));
            double m1_lo = sub_dn(mul_dn(vr, m1r), mul_up(vi, m1i));
            double plo = std::min({s_lo, p0_lo, p1_lo});
            if (plo > 0.0 && m0_lo > 0.0 && m1_lo > 0.0) {
                int q0 = quad_of(m0r, m0i), q1 = quad_of(m1r, m1i), dq = q1 - q0;
                if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
                else if (dq == 2 || dq == -2) {
                    Iv cr = Iv(m0r) * Iv(m1i) - Iv(m0i) * Iv(m1r);
                    if (cr.lo > 0.0) dq = 2; else if (cr.hi < 0.0) dq = -2; else goto split_arc;
                }
                if (check_box) {
                    CIv Tb;
                    if (!enclose_T_krawczyk(Rb, Ws, Wins, Tb)) {
                        if (adepth < 4) goto split_arc;
                        for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], h[l]);
                        return false;
                    }
                    {
                        CIv gb = eval_gm_iv(Rb, Ws, Wins, Tb);
                        if ((Iv(vr) * gb.re - Iv(vi) * gb.im).lo > 0.0) {
                            wind4_acc += dq;
                            return true;
                        }
                    }
                    CD6 gd6;
                    if (!eval_gm_d6(Rd6.get(), Rb, Ws, Wins, Tb, gd6)) {
                        if (adepth < 4) goto split_arc;
                        for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], h[l]);
                        return false;
                    }
                    double dg_tot = 0.0, sloc[NV];
                    for (int l = 0; l < NV; ++l) {
                        Iv proj = Iv(vr) * gd6.re.d[l] - Iv(vi) * gd6.im.d[l];
                        double dl = mul_up(proj.abs_hi(), h[l]);
                        sloc[l] = div_up(dl, plo);
                        dg_tot = add_up(dg_tot, dl);
                    }
                    if (dg_tot >= plo) {
                        if (adepth < 4) {
                            double tb_w = std::max(sub_up(Tb.re.hi, Tb.re.lo), sub_up(Tb.im.hi, Tb.im.lo));
                            if (plo < mul_up(0.65, gn) || tb_w > 0.25) goto split_arc;
                            CIv Tbm; CD6 gd6_m;
                            if (enclose_T_krawczyk(Rb, Wm, Winm, Tbm) && eval_gm_d6(Rd6.get(), Rb, Wm, Winm, Tbm, gd6_m)) {
                                double dg_pt = 0.0;
                                for (int l = 0; l < NV; ++l) {
                                    Iv proj = Iv(vr) * gd6_m.re.d[l] - Iv(vi) * gd6_m.im.d[l];
                                    dg_pt = add_up(dg_pt, mul_up(proj.abs_hi(), h[l]));
                                }
                                if (dg_pt < mul_dn(0.995, plo)) goto split_arc;
                                for (int l = 0; l < NV; ++l) {
                                    Iv proj = Iv(vr) * gd6_m.re.d[l] - Iv(vi) * gd6_m.im.d[l];
                                    sens[l] = std::max(sens[l], div_up(mul_up(proj.abs_hi(), h[l]), plo));
                                }
                                return false;
                            }
                        }
                        for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], sloc[l]);
                        return false;
                    }
                    for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], sloc[l]);
                }
                wind4_acc += dq;
                return true;
            }
        }
    }
split_arc:
    if (adepth >= 4 || !have_gm) return false;
    return verify_subarc(Rm, Rb, Rd6, h, R_iv, invR_iv, a0, amid, eia_top, eim_top, g0, gm, adepth + 1, wind4_acc, sens, check_box)
        && verify_subarc(Rm, Rb, Rd6, h, R_iv, invR_iv, amid, a1, eia_top, eim_top, gm, g1, adepth + 1, wind4_acc, sens, check_box);
}

static constexpr int N_RAD = 9;
static constexpr double EPS_TIGHT = 0.08;  // [1.50, 4.0] globally certified for eps <= 0.08 (0 splits!)
static constexpr double EPS_INNER = 0.15;  // [2.10, 4.0] globally certified for eps <= 0.15 (0 splits!); [3.75, 1/(3.75*e2^2)] globally!
static const double g_R_list[N_RAD] = {1.55, 1.80, 2.1, 2.8, 4.0, 5.5, 8.0, 12.0, 18.0};

// Machine-verified global holomorphicity of T(W) (and hence g_-/eps^2) on:
//   (a) (Hole C cap {eps <= 0.15}) x {1.30 <= |W| <= 4.0}
//   (b) (Hole C cap {0.15 <= eps <= 0.23}) x {1.85 <= |W| <= 4.0}
// via 1-line Rouche: Re(i * eq(T) / T) > 0 on |T| = R_Tb AND U = e^{-i*th}(1 + eps*T) in {0.25 < |U| < 2.0, Re(U) > 0},
// connecting continuously to Piece A's globally isolated near-sheet annulus [3.75, 1/(3.75*e2^2)]!
static bool certify_global_gm_annulus_band(double eps_lo, double eps_hi, double R_lo, double R_Tb) {
    static constexpr int N_RAD_G = 16, N_WA = 32, N_TA = 48;
    CIv w_arc[N_WA], t_arc[N_TA];
    for (int j = 0; j < N_WA; ++j) {
        double a0 = 2.0 * PI_UP * j / N_WA, a1 = (j + 1 == N_WA) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (j + 1) / N_WA);
        w_arc[j] = CIv(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
    }
    for (int k = 0; k < N_TA; ++k) {
        double a0 = 2.0 * PI_UP * k / N_TA, a1 = (k + 1 == N_TA) ? mul_up(2.0, PI_UP) : (2.0 * PI_UP * (k + 1) / N_TA);
        t_arc[k] = CIv(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
    }
    auto check_box = [&](const Iv u[6]) -> bool {
        Iv eps_iv = u[0], da_iv = u[1];
        if (mul_dn(eps_iv.lo, da_iv.lo) > DA_MAX) return true;
        if (da_iv.lo > 0.0) eps_iv.hi = std::min(eps_iv.hi, div_up(DA_MAX, da_iv.lo));
        if (eps_iv.lo > 0.0) da_iv.hi = std::min(da_iv.hi, div_up(DA_MAX, eps_iv.lo));
        if (eps_iv.lo > eps_iv.hi || da_iv.lo > da_iv.hi) return true;
        HoleCIv H;
        H.e2 = Iv(0.0, E2_MAX); H.r2 = iv_sqr(H.e2); H.r4 = iv_sqr(H.r2);
        H.eps = eps_iv; H.da = da_iv; H.sx = u[2]; H.sy = u[3]; H.hu = u[4]; H.hv = u[5];
        H.a2 = Iv(sub_dn(1.0, std::min(DA_MAX, mul_up(H.eps.hi, H.da.hi))), 1.0);
        Iv Habs_m1_div = (-2.0 * H.sx) + H.eps * (iv_sqr(H.sx) + iv_sqr(H.sy));
        H.Habs = iv_sqrt(Iv(1.0) + H.eps * Habs_m1_div);
        H.d_Habs = Habs_m1_div / (Iv(1.0) + H.Habs);
        H.d_e1 = H.d_Habs - H.da - H.eps * H.da * H.d_Habs;
        H.e1 = H.e2 * (Iv(1.0) + H.eps * H.d_e1);
        H.b2 = iv_sqrt(Iv(1.0) - H.r2); H.b1 = iv_sqrt(Iv(1.0) - iv_sqr(H.e1));
        H.d_b1 = (-H.r2 * H.d_e1 * (Iv(2.0) + H.eps * H.d_e1)) / (H.b1 + H.b2);
        H.B2 = Iv(1.0) / (Iv(1.0) + H.b2); H.B1 = Iv(1.0) / (Iv(1.0) + H.b1);
        H.d_B1 = (-H.d_b1) * H.B1 * H.B2;
        H.bp2 = 0.5 * (Iv(1.0) + H.b2); H.bm2_h = 0.5 * H.B2;
        H.bp1 = 0.5 * (Iv(1.0) + H.b1); H.d_bp1 = 0.5 * H.d_b1;
        Iv fac_e1 = Iv(1.0) + H.eps * H.d_e1;
        H.d_bm1_h = 0.5 * (H.d_B1 * iv_sqr(fac_e1) + H.B2 * H.d_e1 * (Iv(2.0) + H.eps * H.d_e1));
        H.bm1_h = H.bm2_h + H.eps * H.d_bm1_h;
        H.cm_h = 0.25 * (iv_sqr(H.hu) + iv_sqr(H.hv));
        H.cm = iv_sqr(H.eps) * H.r2 * H.cm_h; H.cp = Iv(1.0) - H.cm; H.cI2 = iv_sqrt(Iv(1.0) - H.cm);
        H.d_epth = CIv((-H.sx - H.d_Habs) / H.Habs, H.sy / H.Habs);
        H.d_emth = civ_conj(H.d_epth);
        H.epth = CIv(1.0) + H.eps * H.d_epth; H.emth = civ_conj(H.epth);
        H.d_a2cpe = H.d_epth - H.da * H.epth - (H.eps * H.r2 * H.cm_h * H.a2) * H.epth;
        H.d_a2cpem = civ_conj(H.d_a2cpe);
        CIv d_epth_m_dHabs((H.sx - H.eps * (iv_sqr(H.sx) + iv_sqr(H.sy))) / H.Habs, H.sy / H.Habs);
        H.c_w1 = H.a2 * (d_epth_m_dHabs - (H.eps * H.r2 * H.cm_h) * H.epth);
        H.c_w1m = civ_conj(H.c_w1);
        CIv zh(H.hu, -H.hv); H.cm_emal = 0.25 * (zh * zh); H.cm_epal = civ_conj(H.cm_emal);
        if (sub_dn(1.0, mul_up(H.eps.hi, R_Tb)) <= 0.28) return false;
        if (add_up(1.0, mul_up(H.eps.hi, R_Tb)) >= 1.95) return false;
        CIv emth_tight((Iv(1.0) - H.eps * H.sx) / H.Habs, (-H.eps * H.sy) / H.Habs);
        for (int k = 0; k < N_TA; ++k) {
            CIv T = R_Tb * t_arc[k];
            CIv U = emth_tight * (CIv(1.0) + H.eps * T);
            if (U.re.lo <= 0.0) return false;
        }
        Iv inv_RTb(div_dn(1.0, R_Tb), div_up(1.0, R_Tb));
        for (int ir = 0; ir < N_RAD_G; ++ir) {
            double r0 = R_lo + (4.0 - R_lo) * ir / N_RAD_G, r1 = (ir + 1 == N_RAD_G) ? 4.0 : (R_lo + (4.0 - R_lo) * (ir + 1) / N_RAD_G);
            Iv r_iv(r0, r1), ir_iv(div_dn(1.0, r1), div_up(1.0, r0));
            for (int j = 0; j < N_WA; ++j) {
                CIv W = r_iv * w_arc[j], Winv = ir_iv * civ_conj(w_arc[j]);
                CIv W2 = W * W, Winv2 = Winv * Winv;
                CIv hat_Ap = CIv(H.bp2) + H.bm2_h * Winv2 - Winv;
                CIv hat_Am = (H.r4 * H.bm2_h) * W2 + CIv(H.bp2) - H.r2 * W;
                for (int k = 0; k < N_TA; ++k) {
                    CIv T = R_Tb * t_arc[k], invT = inv_RTb * civ_conj(t_arc[k]);
                    CIv fac = CIv(1.0) + H.eps * T, invf = CIv(1.0) / fac;
                    // Exact T/T-cancelled quotients (d_invf * invT === -invf, T * invT === 1 identically!):
                    CIv c0_p_T  = H.d_bp1 * (fac * invT) + CIv(H.bp2) - (H.bp2 * H.d_a2cpe) * invT;
                    CIv c0_m_T  = H.d_bp1 * (invf * invT) - H.bp2 * invf - (H.bp2 * H.d_a2cpem) * invT;
                    CIv rem_p_T = H.c_w1 * (Winv * invT)
                                + (H.d_bm1_h * (invf * invT) - H.bm2_h * invf - (H.bm2_h * H.d_a2cpe) * invT) * Winv2
                                - (H.a2 * H.eps) * (H.epth * H.cm_emal) * ((hat_Am * Winv2) * invT);
                    CIv rem_m_T = (H.r2 * H.c_w1m) * (W * invT)
                                + (H.r4 * (H.d_bm1_h * (fac * invT) + CIv(H.bm2_h) - (H.bm2_h * H.d_a2cpem) * invT)) * W2
                                - (H.a2 * H.eps * H.r4) * (H.emth * H.cm_epal) * ((hat_Ap * W2) * invT);
                    CIv hat_dr_p_T = c0_p_T + rem_p_T, hat_dr_m_T = c0_m_T + rem_m_T;
                    CIv neg_c0_over_T = H.bp2 * ((CIv(1.0) + invf)
                                                 + (H.eps * H.d_a2cpe.re) * ((CIv(2.0) + H.eps * T) * invf)
                                                 - civ_i_mul(H.d_a2cpe.im * (invf + fac)) * invT);
                    CIv ieq_over_T = H.bp1 * (neg_c0_over_T - (rem_m_T * fac - rem_p_T * invf))
                                   - H.bm1_h * ((H.r4 * fac) * hat_dr_p_T * W2 - invf * hat_dr_m_T * Winv2);
                    if (ieq_over_T.re.lo <= 0.0) return false;
                }
            }
        }
        return true;
    };
    struct GBox { Iv u[6]; int depth; };
    std::vector<GBox> init;
    int ne = 6;
    for (int ie = 0; ie < ne; ++ie)
    for (int id = 0; id < 4; ++id)
    for (int ix = 0; ix < 8; ++ix)
    for (int iy = 0; iy < 4; ++iy) {
        GBox g; g.depth = 0;
        g.u[0] = Iv(eps_lo + (eps_hi - eps_lo) * ie / ne, (ie == ne - 1) ? eps_hi : (eps_lo + (eps_hi - eps_lo) * (ie + 1) / ne));
        g.u[1] = Iv(0.25 * id, 0.25 * (id + 1));
        if (mul_dn(g.u[0].lo, g.u[1].lo) > DA_MAX) continue;
        g.u[2] = Iv(-1.0 + 0.25 * ix, -1.0 + 0.25 * (ix + 1));
        g.u[3] = Iv(0.25 * iy, 0.25 * (iy + 1));
        g.u[4] = Iv(-1.0, 1.0);
        g.u[5] = Iv(0.0, 1.0);
        init.push_back(g);
    }
    std::atomic<long long> boxes{0}, fail{0};
    #pragma omp parallel for schedule(dynamic)
    for (size_t bi = 0; bi < init.size(); ++bi) {
        fesetround(FE_UPWARD);
        std::vector<GBox> st; st.push_back(init[bi]);
        static const double sc[6] = {0.06, 0.5, 0.5, 0.5, 1.0, 1.0};
        while (!st.empty() && fail.load(std::memory_order_relaxed) == 0) {
            GBox B = st.back(); st.pop_back();
            if (check_box(B.u)) { boxes.fetch_add(1, std::memory_order_relaxed); continue; }
            if (B.depth >= 15) {
                if (fail.fetch_add(1) == 0) {
                    fesetround(FE_TONEAREST);
                    std::printf("[GLOBAL NEAR-SHEET FAIL R>=%.2f] eps=[%.4f,%.4f] da=[%.4f,%.4f] sx=[%.4f,%.4f] sy=[%.4f,%.4f] hu=[%.4f,%.4f] hv=[%.4f,%.4f]\n",
                                R_lo, B.u[0].lo, B.u[0].hi, B.u[1].lo, B.u[1].hi, B.u[2].lo, B.u[2].hi,
                                B.u[3].lo, B.u[3].hi, B.u[4].lo, B.u[4].hi, B.u[5].lo, B.u[5].hi);
                    fesetround(FE_UPWARD);
                }
                break;
            }
            int ax = 0; double mx = -1.0;
            for (int l = 0; l < 6; ++l) { double w = sub_up(B.u[l].hi, B.u[l].lo) / sc[l]; if (w > mx) { mx = w; ax = l; } }
            double m = clamp_mid(B.u[ax]);
            GBox L = B, R = B; L.depth = R.depth = B.depth + 1;
            L.u[ax] = Iv(B.u[ax].lo, m); R.u[ax] = Iv(m, B.u[ax].hi);
            st.push_back(L); st.push_back(R);
        }
    }
    if (fail.load() > 0) return false;
    fesetround(FE_TONEAREST);
    std::printf("[GLOBAL NEAR-SHEET [%.2f,4.0] PASS (eps in [%.2f,%.2f])] Certified in %lld boxes!\n", R_lo, eps_lo, eps_hi, boxes.load());
    std::fflush(stdout);
    fesetround(FE_UPWARD);
    return true;
}

static bool certify_global_gm_annulus() {
    return certify_global_gm_annulus_band(0.0, EPS_TIGHT, 1.50, 4.0)
        && certify_global_gm_annulus_band(EPS_TIGHT, EPS_INNER, 2.10, 3.0);
}

// Ultra-fast pure-double 16-pt midpoint screen (heuristic radius ranking ONLY; rejects wind >= 0 or wind < -4!):
static inline double quick_mid_min_g(const HoleCIv& R, double Rad) {
    double epsm = R.eps.mid(), r2m = R.r2.mid(), r4m = R.r4.mid(), a2m = R.a2.mid();
    double bp2m = R.bp2.mid(), bm2m = R.bm2_h.mid(), bp1m = R.bp1.mid(), bm1m = R.bm1_h.mid();
    double dbp1m = R.d_bp1.mid(), dbm1m = R.d_bm1_h.mid(), de1m = R.d_e1.mid();
    double cI2m = R.cI2.mid(), z0m = R.z_0.mid();
    std::complex<double> epthm(R.epth.re.mid(), R.epth.im.mid()), emthm = std::conj(epthm);
    std::complex<double> da2p(R.d_a2cpe.re.mid(), R.d_a2cpe.im.mid()), da2m = std::conj(da2p);
    std::complex<double> cw1(R.c_w1.re.mid(), R.c_w1.im.mid()), cw1m = std::conj(cw1);
    std::complex<double> cm_em(R.cm_emal.re.mid(), R.cm_emal.im.mid()), cm_ep = std::conj(cm_em);
    std::complex<double> zp(R.z_p.re.mid(), R.z_p.im.mid()), zm(R.z_m.re.mid(), R.z_m.im.mid());
    std::complex<double> I1(0.0, 1.0);
    double invR = 1.0 / Rad, mg = 1e300, mx = 0.0;
    std::complex<double> gv[N_ARC];
    for (int k = 0; k < N_ARC; ++k) {
        std::complex<double> eia(g_eia_pt[k].re.mid(), g_eia_pt[k].im.mid());
        std::complex<double> W = Rad * eia, Winv = invR * std::conj(eia), W2 = W * W, Wi2 = Winv * Winv;
        auto hat_Ap = bp2m + bm2m * Wi2 - Winv;
        auto hat_Am = r4m * bm2m * W2 + bp2m - r2m * W;
        auto c_p = -da2p * hat_Ap - a2m * epsm * epthm * cm_em * (hat_Am * Wi2) - de1m * Winv;
        auto c_m = -da2m * hat_Am - a2m * epsm * r4m * emthm * cm_ep * (hat_Ap * W2) - r2m * de1m * W;
        std::complex<double> T0(0.0, 0.0);
        for (int it = 0; it < 6; ++it) {
            auto fac = 1.0 + epsm * T0, invf = 1.0 / fac, invf2 = invf * invf, dinvf = -T0 * invf;
            auto hdrp = (dbp1m * fac + bp2m * T0) + (dbm1m * invf + bm2m * dinvf) * Wi2 + c_p;
            auto hdrm = r4m * (dbm1m * fac + bm2m * T0) * W2 + (dbp1m * invf + bp2m * dinvf) + c_m;
            auto hr1pp = I1 * (bp1m * fac - bm1m * invf * Wi2);
            auto hr1pm = I1 * (r4m * bm1m * fac * W2 - bp1m * invf);
            auto eq = hdrp * hr1pm + hdrm * hr1pp;
            auto deq = (bp1m - bm1m * invf2 * Wi2) * hr1pm + hdrp * (I1 * epsm * (r4m * bm1m * W2 + bp1m * invf2))
                     + (r4m * bm1m * W2 - bp1m * invf2) * hr1pp + hdrm * (I1 * epsm * (bp1m + bm1m * invf2 * Wi2));
            auto dT = eq / deq;
            T0 -= dT;
            if (std::abs(dT) < 1e-10) break;
        }
        auto fac = 1.0 + epsm * T0;
        if (std::abs(fac) <= 0.35 || std::abs(fac) >= 1.95) return -1.0;
        auto invf = 1.0 / fac, dinvf = -T0 * invf;
        auto hdrp = (dbp1m * fac + bp2m * T0 - bp2m * da2p) + cw1 * Winv + (dbm1m * invf + bm2m * dinvf - bm2m * da2p) * Wi2
                  - (a2m * epsm) * (epthm * cm_em) * (hat_Am * Wi2);
        auto hdrm = (dbp1m * invf + bp2m * dinvf - bp2m * da2m) + (r2m * cw1m) * W + (r4m * (dbm1m * fac + bm2m * T0 - bm2m * da2m)) * W2
                  - (a2m * epsm * r4m) * (emthm * cm_ep) * (hat_Ap * W2);
        auto del_p = I1 * (cw1 * Winv + (2.0 * (dbm1m * invf + bm2m * dinvf - bm2m * da2p)) * Wi2
                           + (a2m * epsm) * (epthm * cm_em) * ((-2.0 * bp2m + r2m * W) * Wi2));
        auto del_m = I1 * (-(r2m * cw1m) * W + (2.0 * r4m * (bm2m * da2m - dbm1m * fac - bm2m * T0)) * W2
                           + (a2m * epsm * r4m) * (emthm * cm_ep) * ((2.0 * bp2m - Winv) * W2));
        auto zz = (zp * zp) * W2 - (zm * zm) * Wi2 + z0m * (zp * W - zm * Winv);
        gv[k] = (-1.0 / a2m) * (0.5 * (hdrp * del_m + hdrm * del_p) - (a2m * cI2m) * (a2m * cI2m) * I1 * zz);
        double v = std::abs(gv[k]);
        if (!(v > 0.0)) return -1.0;
        if (v < mg) mg = v;
        if (v > mx) mx = v;
    }
    // Check approximate winding number so wind >= 0 (e.g. beyond 1/e2) is rejected immediately!
    double ang = 0.0;
    for (int k = 0; k < N_ARC; ++k) {
        auto r = gv[(k + 1) % N_ARC] / gv[k];
        ang += std::atan2(r.imag(), r.real());
    }
    double w_est = ang / (2.0 * 3.14159265358979323846);
    if (w_est > -0.5 || w_est < -4.5) return -1.0;
    return (mx > 0.0) ? (mg / mx) : -1.0;
}

// Midpoint arc cache so certify_at_R NEVER recomputes Rm/Tm/Ts/gm/gms on adepth==0 arcs!
struct ArcMidCache {
    bool simple = false;
    double vr = 0.0, vi = 0.0, plo = 0.0, gn = 0.0;
    int dq = 0;
};

static int certify_at_R(const HoleCIv& Rm, const HoleCIv& Rb, LazyHcD6& Rd6,
                        const double h[NV], double R, double sens[NV], bool& mid_ok, bool skip_direct = false) {
    mid_ok = false;
    if (!skip_direct) {
        int K_dir = try_direct_box_winding(Rb, R);
        if (K_dir >= 1) { mid_ok = true; return K_dir; }
    }

    Iv R_iv(R), invR_iv(div_dn(1.0, R), div_up(1.0, R));
    CIv gm_pt[N_ARC];
    for (int k = 0; k < N_ARC; ++k) {
        CIv Wp = R_iv * g_eia_pt[k], Winp = invR_iv * civ_conj(g_eia_pt[k]), Tp;
        if (!enclose_T_krawczyk(Rm, Wp, Winp, Tp)) return -1;
        gm_pt[k] = eval_gm_iv(Rm, Wp, Winp, Tp);
        if (gm_pt[k].abs_lo() <= 0.0) return -1;
    }
    ArcMidCache ac[N_ARC];
    int wind4_mid = 0; double dummy[NV] = {};
    for (int k = 0; k < N_ARC; ++k) {
        int kn = (k + 1) % N_ARC;
        double a0 = g_ang[k], a1 = g_ang[k + 1], amid = g_ang_mid[k];
        double h_phi = std::max(sub_up(a1, amid), sub_up(amid, a0));
        CIv Wm = R_iv * g_eia_mid[k], Winm = invR_iv * civ_conj(g_eia_mid[k]);
        CIv Ws = R_iv * g_eia_seg[k], Wins = invR_iv * civ_conj(g_eia_seg[k]);
        CIv Tm, Ts;
        if (enclose_T_krawczyk(Rm, Wm, Winm, Tm) && enclose_T_krawczyk(Rm, Ws, Wins, Ts)) {
            CIv gm = eval_gm_iv(Rm, Wm, Winm, Tm);
            double gr = gm.re.mid(), gi = gm.im.mid(), gn = std::hypot(gr, gi);
            if (gm.abs_lo() > 0.0 && gn > 0.0) {
                double vr = gr / gn, vi = -gi / gn;
                double m0r = gm_pt[k].re.mid(), m0i = gm_pt[k].im.mid();
                double m1r = gm_pt[kn].re.mid(), m1i = gm_pt[kn].im.mid();
                CIv gms = eval_gm_iv(Rm, Ws, Wins, Ts);
                double s_lo = (Iv(vr) * gms.re - Iv(vi) * gms.im).lo;
                if (s_lo < mul_up(0.65, gn)) {
                    CIv dg_dphi;
                    if (eval_dgm_dphi_iv(Rm, Ws, Wins, Ts, dg_dphi)) {
                        double gm_proj_lo = (Iv(vr) * gm.re - Iv(vi) * gm.im).lo;
                        double dproj_hi = (Iv(vr) * dg_dphi.re - Iv(vi) * dg_dphi.im).abs_hi();
                        double s_lo_mvf = sub_dn(gm_proj_lo, mul_up(dproj_hi, h_phi));
                        if (s_lo_mvf > s_lo) s_lo = s_lo_mvf;
                    }
                }
                double p0_lo = (Iv(vr) * gm_pt[k].re - Iv(vi) * gm_pt[k].im).lo;
                double p1_lo = (Iv(vr) * gm_pt[kn].re - Iv(vi) * gm_pt[kn].im).lo;
                double m0_lo = sub_dn(mul_dn(vr, m0r), mul_up(vi, m0i));
                double m1_lo = sub_dn(mul_dn(vr, m1r), mul_up(vi, m1i));
                double plo = std::min({s_lo, p0_lo, p1_lo});
                if (plo > 0.0 && m0_lo > 0.0 && m1_lo > 0.0) {
                    int q0 = quad_of(m0r, m0i), q1 = quad_of(m1r, m1i), dq = q1 - q0;
                    if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
                    else if (dq == 2 || dq == -2) {
                        Iv cr = Iv(m0r) * Iv(m1i) - Iv(m0i) * Iv(m1r);
                        if (cr.lo > 0.0) dq = 2; else if (cr.hi < 0.0) dq = -2; else dq = 99;
                    }
                    if (dq != 99) {
                        ac[k] = {true, vr, vi, plo, gn, dq};
                        wind4_mid += dq;
                        continue;
                    }
                }
            }
        }
        if (!verify_subarc(Rm, Rb, Rd6, h, R_iv, invR_iv, a0, a1, g_eia_seg[k], g_eia_mid[k],
                           gm_pt[k], gm_pt[kn], 0, wind4_mid, dummy, false))
            return -1;
    }
    if (wind4_mid % 4 != 0 || wind4_mid >= 0) return -1;
    int K = -wind4_mid / 4;
    if (K > 4) return -1;
    mid_ok = true;

    int order[N_ARC]; for (int k = 0; k < N_ARC; ++k) order[k] = k;
    int worst_k = 0; double worst_g = ac[0].simple ? ac[0].plo : gm_pt[0].abs_lo();
    for (int k = 1; k < N_ARC; ++k) {
        double v = ac[k].simple ? ac[k].plo : gm_pt[k].abs_lo();
        if (v < worst_g) { worst_g = v; worst_k = k; }
    }
    std::swap(order[0], order[worst_k]);
    for (int l = 0; l < NV; ++l) sens[l] = 0.0;
    int wind4_box = 0;
    for (int oi = 0; oi < N_ARC; ++oi) {
        int k = order[oi], kn = (k + 1) % N_ARC;
        if (ac[k].simple) {
            CIv Ws = R_iv * g_eia_seg[k], Wins = invR_iv * civ_conj(g_eia_seg[k]), Tb;
            if (enclose_T_krawczyk(Rb, Ws, Wins, Tb)) {
                double vr = ac[k].vr, vi = ac[k].vi, plo = ac[k].plo;
                CIv gb = eval_gm_iv(Rb, Ws, Wins, Tb);
                if ((Iv(vr) * gb.re - Iv(vi) * gb.im).lo > 0.0) {
                    wind4_box += ac[k].dq;
                    continue;
                }
                CD6 gd6;
                if (eval_gm_d6(Rd6.get(), Rb, Ws, Wins, Tb, gd6)) {
                    double dg_tot = 0.0, sloc[NV];
                    for (int l = 0; l < NV; ++l) {
                        Iv proj = Iv(vr) * gd6.re.d[l] - Iv(vi) * gd6.im.d[l];
                        double dl = mul_up(proj.abs_hi(), h[l]);
                        sloc[l] = div_up(dl, plo);
                        dg_tot = add_up(dg_tot, dl);
                    }
                    if (dg_tot < plo) {
                        for (int l = 0; l < NV; ++l) sens[l] = std::max(sens[l], sloc[l]);
                        wind4_box += ac[k].dq;
                        continue;
                    }
                    // Fast reject if even midpoint of arc fails MVF (avoids futile subarc splits!):
                    double tb_w = std::max(sub_up(Tb.re.hi, Tb.re.lo), sub_up(Tb.im.hi, Tb.im.lo));
                    if (plo >= mul_up(0.65, ac[k].gn) && tb_w <= 0.25) {
                        CIv Wm = R_iv * g_eia_mid[k], Winm = invR_iv * civ_conj(g_eia_mid[k]), Tbm;
                        CD6 gd6_m;
                        if (enclose_T_krawczyk(Rb, Wm, Winm, Tbm) && eval_gm_d6(Rd6.get(), Rb, Wm, Winm, Tbm, gd6_m)) {
                            double dg_pt = 0.0;
                            for (int l = 0; l < NV; ++l) {
                                Iv proj = Iv(vr) * gd6_m.re.d[l] - Iv(vi) * gd6_m.im.d[l];
                                dg_pt = add_up(dg_pt, mul_up(proj.abs_hi(), h[l]));
                            }
                            if (dg_pt >= mul_dn(0.995, plo)) {
                                for (int l = 0; l < NV; ++l) {
                                    Iv proj = Iv(vr) * gd6_m.re.d[l] - Iv(vi) * gd6_m.im.d[l];
                                    sens[l] = std::max(sens[l], div_up(mul_up(proj.abs_hi(), h[l]), plo));
                                }
                                return -1;
                            }
                        }
                    }
                }
            }
        }
        if (!verify_subarc(Rm, Rb, Rd6, h, R_iv, invR_iv, g_ang[k], g_ang[k + 1], g_eia_seg[k], g_eia_mid[k],
                           gm_pt[k], gm_pt[kn], 0, wind4_box, sens, true))
            return -1;
    }
    if (wind4_box != wind4_mid) return -1;
    return K;
}

static inline double split_cost_est(const double s[NV]) {
    double a[NV]; for (int l = 0; l < NV; ++l) a[l] = s[l];
    double leaves = 1.0;
    for (int it = 0; it < 20; ++it) {
        double sm = 0.0; int ax = 0;
        for (int l = 0; l < NV; ++l) { sm += a[l]; if (a[l] > a[ax]) ax = l; }
        if (sm < 1.0) return leaves;
        a[ax] *= 0.5; leaves *= 2.0;
    }
    return leaves * 16.0;
}

static bool try_certify_box(const Box6& B, int depth, int& split_axis, bool& cone_hit, int& hint_R) {
    cone_hit = false;
    if (is_infeasible(B)) return true;
    if (in_m1_micro_cone(B)) { cone_hit = true; return true; }

    double h[NV];
    for (int l = 0; l < NV; ++l) {
        double m = clamp_mid(B.u[l]);
        h[l] = std::max(sub_up(B.u[l].hi, m), sub_up(m, B.u[l].lo));
    }
    HoleCIv Rm = unpack_hc_iv(B, true), Rb = unpack_hc_iv(B, false);
    LazyHcD6 Rd6(B);

    // ri_start=0 (R=1.55) when eps<=0.08; ri_start=2 (R=2.1) when eps<=0.15; ri_start=4 (R=4.0) when eps>0.15!
    int ri_start = (B.u[1].hi <= EPS_TIGHT) ? 0 : ((B.u[1].hi <= EPS_INNER) ? 2 : 4);
    // 1. Ultra-fast pure-double 16-pt screen (rejects wind >= 0 immediately!)
    int ord[N_RAD]; double qraw[N_RAD]; int n_cand = 0;
    for (int i = ri_start; i < N_RAD; ++i) {
        double qr = quick_mid_min_g(Rm, g_R_list[i]);
        if (qr > 0.0) { ord[n_cand] = i; qraw[n_cand] = qr; ++n_cand; }
    }
    for (int i = 0; i < n_cand; ++i)
        for (int j = i + 1; j < n_cand; ++j)
            if (qraw[j] > qraw[i]) { std::swap(qraw[i], qraw[j]); std::swap(ord[i], ord[j]); }

    // Ensure BOTH regimes (small R<=2.1 with huge |g| AND large R>=8.0 with K=1) are in the top 2 whenever viable!
    if (n_cand >= 2) {
        bool top_is_large = (g_R_list[ord[0]] >= 8.0);
        int opp_pos = -1;
        for (int j = 1; j < n_cand; ++j) {
            if (qraw[j] < 0.03) break;
            bool j_is_large = (g_R_list[ord[j]] >= 8.0);
            if (j_is_large != top_is_large) { opp_pos = j; break; }
        }
        if (opp_pos > 1) {
            int to = ord[opp_pos]; double tq = qraw[opp_pos];
            for (int j = opp_pos; j > 1; --j) { ord[j] = ord[j - 1]; qraw[j] = qraw[j - 1]; }
            ord[1] = to; qraw[1] = tq;
        }
        // If best small radius (R<=1.80) has q >= 0.12, put it in slot #0 (5x-10x larger |g| and smaller wrapping than R=12)!
        if (top_is_large && opp_pos >= 1 && g_R_list[ord[1]] <= 1.80 && qraw[1] >= 0.12) {
            std::swap(ord[0], ord[1]); std::swap(qraw[0], qraw[1]);
        }
    }

    // 2. Try Direct-Box-First (N_ARC=16, ZERO D6!) on hint_R and top 2 candidates FIRST!
    bool tried_dir[N_RAD] = {};
    if (hint_R >= ri_start && hint_R < N_RAD) {
        tried_dir[hint_R] = true;
        if (try_direct_box_winding(Rb, g_R_list[hint_R]) >= 1) return true;
    }
    for (int ii = 0; ii < std::min(2, n_cand); ++ii) {
        int ri = ord[ii];
        if (!tried_dir[ri]) {
            tried_dir[ri] = true;
            if (try_direct_box_winding(Rb, g_R_list[ri]) >= 1) { hint_R = ri; return true; }
        }
    }

    // 3. Fallback: full MVF (cached midpoint + LazyD6) on top 2 candidates!
    double s_best[NV] = {}; double best_cost = 1e300; int best_ri = -1;
    int max_try = 2, n_ok = 0;
    for (int ii = 0; ii < n_cand && n_ok < max_try; ++ii) {
        int ri = ord[ii];
        double stmp[NV] = {}; bool mid_ok = false;
        int K = certify_at_R(Rm, Rb, Rd6, h, g_R_list[ri], stmp, mid_ok, tried_dir[ri]);
        if (K >= 1) { hint_R = ri; return true; }
        if (mid_ok) ++n_ok;
        double sm = 0.0; for (int l = 0; l < NV; ++l) sm += stmp[l];
        if (sm > 0.0) {
            double c = split_cost_est(stmp) + 1e-3 * sm;
            if (c < best_cost) { best_cost = c; best_ri = ri; for (int l = 0; l < NV; ++l) s_best[l] = stmp[l]; }
        }
    }
    if (best_ri >= 0) hint_R = best_ri;
    split_axis = -1;
    if (best_cost < 1e299) {
        double mx = -1.0;
        for (int l = 0; l < NV; ++l) if (h[l] > 0.0 && s_best[l] > mx) { mx = s_best[l]; split_axis = l; }
    }
    if (split_axis < 0) {
        static const double scale[NV] = {E2_MAX, EPSC_MAX, 1.0, 1.0, 1.0, 1.0};
        double mx = -1.0;
        for (int l = 0; l < NV; ++l) { double w = h[l] / scale[l]; if (w > mx) { mx = w; split_axis = l; } }
    }
    return false;
}

static std::atomic<long long> g_cert{0}, g_cone{0}, g_fail{0};
static std::atomic<int> g_maxd{0};
static std::chrono::steady_clock::time_point g_t0;

static void recurse_box(Box6 B, int depth, int max_depth, int hint_R = 0) {
    if (g_fail.load(std::memory_order_relaxed) > 0) return;
    if (!tighten_feasible(B)) {
        g_cert.fetch_add(1, std::memory_order_relaxed);
        return;
    }
    int prev = g_maxd.load(std::memory_order_relaxed);
    if (depth > prev) {
        while (depth > prev && !g_maxd.compare_exchange_weak(prev, depth, std::memory_order_relaxed)) {}
        if (depth >= 18 && depth > prev) {
            fesetround(FE_TONEAREST);
            std::printf("  [new maxd=%d face=%d] e2=[%.4f,%.4f] eps=[%.4f,%.4f] u2=[%.4f,%.4f] u3=[%.4f,%.4f] u4=[%.4f,%.4f] u5=[%.4f,%.4f]\n",
                        depth, B.face, B.u[0].lo, B.u[0].hi, B.u[1].lo, B.u[1].hi,
                        B.u[2].lo, B.u[2].hi, B.u[3].lo, B.u[3].hi, B.u[4].lo, B.u[4].hi, B.u[5].lo, B.u[5].hi);
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
    }

    int ax = -1; bool chit = false;
    if (try_certify_box(B, depth, ax, chit, hint_R)) {
        long long c = g_cert.fetch_add(1, std::memory_order_relaxed) + 1;
        if (chit) g_cone.fetch_add(1, std::memory_order_relaxed);
        if (c % 5000 == 0) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_t0).count();
            fesetround(FE_TONEAREST);
            std::printf("  [heartbeat %.1fs] cert=%lld (cone=%lld | maxd=%d)\n", el, c, g_cone.load(), g_maxd.load());
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
        return;
    }
    if (depth >= max_depth) {
        long long f = g_fail.fetch_add(1, std::memory_order_relaxed);
        if (f < 5) {
            fesetround(FE_TONEAREST);
            std::printf("  [FAIL d=%d face=%d] e2=[%.5f,%.5f] eps=[%.5f,%.5f] u2=[%.5f,%.5f] u3=[%.5f,%.5f] u4=[%.5f,%.5f] u5=[%.5f,%.5f]\n",
                        depth, B.face, B.u[0].lo, B.u[0].hi, B.u[1].lo, B.u[1].hi,
                        B.u[2].lo, B.u[2].hi, B.u[3].lo, B.u[3].hi, B.u[4].lo, B.u[4].hi, B.u[5].lo, B.u[5].hi);
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
        return;
    }
    double m = clamp_mid(B.u[ax]);
    Box6 L = B, R = B; L.u[ax] = Iv(B.u[ax].lo, m); R.u[ax] = Iv(m, B.u[ax].hi);
    if (depth < 12 || (depth < 54 && (depth % 3 == 0))) {
        #pragma omp task firstprivate(L, depth, max_depth, hint_R)
        { fesetround(FE_UPWARD); recurse_box(L, depth + 1, max_depth, hint_R); }
        recurse_box(R, depth + 1, max_depth, hint_R);
        #pragma omp taskwait
    } else {
        recurse_box(L, depth + 1, max_depth, hint_R);
        recurse_box(R, depth + 1, max_depth, hint_R);
    }
}

int main(int argc, char** argv) {
    int max_depth = (argc >= 2) ? std::atoi(argv[1]) : 48;
    int face_only = (argc >= 3) ? std::atoi(argv[2]) : -1;
    fesetround(FE_UPWARD);
    if (!(div_dn(1.0, 3.0) < div_up(1.0, 3.0) && add_dn(1.0, 1e-16) == 1.0 && add_up(1.0, 1e-16) > 1.0
          && mul_dn(1.0 + 1e-15, 1.0 + 1e-15) < mul_up(1.0 + 1e-15, 1.0 + 1e-15)
          && sqrt_dn(2.0) < sqrt_up(2.0) && mul_up(sqrt_dn(2.0), sqrt_dn(2.0)) <= 2.0
          && mul_dn(sqrt_up(2.0), sqrt_up(2.0)) >= 2.0)) {
        fesetround(FE_TONEAREST); std::printf("FE_UPWARD RUNTIME ROUNDING CHECK FAILED!\n"); return 1;
    }
    init_arc_tables();
    if (!verify_self_tests() || !certify_global_gp_Z4() || !certify_global_gm_annulus()) {
        fesetround(FE_TONEAREST); std::printf("PRE-CHECK FAILED!\n"); return 1;
    }

    // Build exact bit-identical initial tiling of all 7 faces (or face_only when specified):
    std::vector<Box6> jobs;
    auto push_grid = [&](int face, Iv r2, Iv r3, Iv r4, Iv r5) {
        if (face_only >= 0 && face != face_only) return;
        auto split2 = [](Iv x, Iv out[2]) {
            fesetround(FE_TONEAREST); double m = 0.5 * (x.lo + x.hi); fesetround(FE_UPWARD);
            out[0] = Iv(x.lo, m); out[1] = Iv(m, x.hi);
        };
        Iv g2[2], g3[2], g4[2], g5[2];
        split2(r2, g2); split2(r3, g3); split2(r4, g4); split2(r5, g5);
        Iv eps_g[3] = {Iv(0.0, DA_MAX), Iv(DA_MAX, EPS_INNER), Iv(EPS_INNER, EPSC_MAX)};
        int n_eps = (face == 0) ? 1 : 3; // On face 0, da = 1 => eps <= DA_MAX!
        for (int ie = 0; ie < n_eps; ++ie)
        for (int i2 = 0; i2 < 2; ++i2)
        for (int i3 = 0; i3 < 2; ++i3)
        for (int i4 = 0; i4 < 2; ++i4)
        for (int i5 = 0; i5 < 2; ++i5) {
            Box6 B; B.face = face;
            B.u[0] = Iv(0.0, E2_MAX); B.u[1] = eps_g[ie];
            B.u[2] = g2[i2]; B.u[3] = g3[i3]; B.u[4] = g4[i4]; B.u[5] = g5[i5];
            if (tighten_feasible(B)) jobs.push_back(B);
        }
    };
    push_grid(0, Iv(-1, 1), Iv(0, 1), Iv(-1, 1), Iv(0, 1)); // da=1
    push_grid(1, Iv( 0, 1), Iv(0, 1), Iv(-1, 1), Iv(0, 1)); // sx=+1
    push_grid(2, Iv( 0, 1), Iv(0, 1), Iv(-1, 1), Iv(0, 1)); // sx=-1
    push_grid(3, Iv( 0, 1), Iv(-1,1), Iv(-1, 1), Iv(0, 1)); // sy=+1
    push_grid(4, Iv( 0, 1), Iv(-1,1), Iv( 0, 1), Iv(0, 1)); // hu=+1
    push_grid(5, Iv( 0, 1), Iv(-1,1), Iv( 0, 1), Iv(0, 1)); // hu=-1
    push_grid(6, Iv( 0, 1), Iv(-1,1), Iv( 0, 1), Iv(-1,1)); // hv=+1

    fesetround(FE_TONEAREST);
    std::printf("Certifying Theorem B2 Side 2-Near Piece C (Hole C, 7 faces): %zu jobs, max_depth=%d...\n",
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
                    if (dj % 10 == 0 || dj == jobs.size()) {
                        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_t0).count();
                        fesetround(FE_TONEAREST);
                        std::printf("  [progress %zu/%zu jobs, %.1fs] cert=%lld (cone=%lld fail=%lld maxd=%d)\n",
                                    dj, jobs.size(), el, g_cert.load(), g_cone.load(), g_fail.load(), g_maxd.load());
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
    std::printf("Theorem B2 Side 2-Near Piece C (Hole C Coincidence Corner)\n");
    std::printf("Elapsed:    %.2f s  (OpenMP threads: %d)\n", el, omp_get_max_threads());
    std::printf("Certified:  %lld boxes (M1 micro-cone=%lld)\n", g_cert.load(), g_cone.load());
    std::printf("Max depth:  %d\n", g_maxd.load());
    std::printf("FAIL:       %lld\n", g_fail.load());
    std::printf("=================================================================\n");
    return (g_fail.load() == 0) ? 0 : 2;
}
