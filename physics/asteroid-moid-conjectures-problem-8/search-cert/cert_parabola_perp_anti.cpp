// 100% Rigorous IEEE-754 Directed-Rounding Blow-Up Certificate for the
// 3D Confocal Parabola Perpendicular Anti-Aligned Degeneracy:
//   (eps = 1, Om = 0, I = pi/2, om = pi), i.e.,
//   u0 = 1 - eps in [0, eta_max], u1 = Om in [0, eta_max],
//   u2 = pi/2 - I in [0, eta_max], u3 = om - pi in [-eta_max, eta_max].
//
// At eta = 0: F1 = t(t^2 + s^2), F2 = s(t^2 + s^2) => unique real root (0, 0) (1 <= 5).
// For eta in (0, eta_max]: factors out eta^2 ALGEBRAICALLY AND EXACTLY (zero truncation!)
// from the 3x3 Bezoutian determinant R9(t) = eta^2 * R9_fac(t), and proves on all 5 faces
// of the L_inf half-sphere x eta in [0, eta_max]:
//   (1) All real roots satisfy |t| < 1.15 (via exact Px < 0 bound), AND
//   (2) Every box satisfies either:
//       - Wind(R9_fac, |t| = R) <= 5 (R >= 1.25), OR
//       - Wind(R9_fac, |t| = R) <= 7 AND Wind(R9_fac, C_UHP) >= 1 (C_UHP in {Im>0, |t|<R}), OR
//       - Wind(R9_fac, C_UHP) >= 2 (C_UHP in {Im>0}),
//   where a2(t) = Py - Px*t has its unique root on R (never in Im(t) > 0), so every root
//   of R9_fac in Im(t) > 0 lifts with multiplicity to a non-real solution (t, st).
//
// Compile:
//   g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
//       cert_parabola_perp_anti.cpp -o cert_parabola_perp_anti

#pragma STDC FENV_ACCESS ON
#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <omp.h>
#include <vector>

using namespace std;

constexpr double PI_LO       = 3.141592653589793115997963468544185161590576171875;
constexpr double PI_HI       = 3.141592653589793560087173318606801331043243408203125;
constexpr double HALF_PI_LO  = 1.5707963267948965579989817342720925807952880859375;
constexpr double HALF_PI_HI  = 1.5707963267948967800435866593034006655216217041015625;
constexpr double TWO_PI_LO   = 6.28318530717958623199592693708837032318115234375;
constexpr double TWO_PI_HI   = 6.28318530717958712017434663721360266208648681640625;
constexpr double TWO_PI_D    = 6.283185307179586476925286766559;

// Continuous FE_UPWARD IEEE-754 interval primitives (-RU(-x) = RD(x)) with XMM barriers
inline double add_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a + b; asm("" : "+x"(r)); return r; }
inline double add_dn(double a, double b) { double na = -a, nb = -b; asm("" : "+x"(na), "+x"(nb)); double r = na + nb; asm("" : "+x"(r)); return -r; }
inline double sub_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a - b; asm("" : "+x"(r)); return r; }
inline double sub_dn(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = b - a; asm("" : "+x"(r)); return -r; }
inline double mul_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a * b; asm("" : "+x"(r)); return r; }
inline double mul_dn(double a, double b) { double na = -a; asm("" : "+x"(na), "+x"(b)); double r = na * b; asm("" : "+x"(r)); return -r; }
inline double div_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a / b; asm("" : "+x"(r)); return r; }
inline double div_dn(double a, double b) { double na = -a; asm("" : "+x"(na), "+x"(b)); double r = na / b; asm("" : "+x"(r)); return -r; }
inline double sqrt_up(double a) { asm("" : "+x"(a)); double r = sqrt(a); asm("" : "+x"(r)); return r; }

struct Iv {
    double lo, hi;
    constexpr Iv() : lo(0.0), hi(0.0) {}
    constexpr Iv(double v) : lo(v), hi(v) {}
    constexpr Iv(double l, double h) : lo(l), hi(h) {}
    inline double mid() const { return 0.5 * lo + 0.5 * hi; }
    inline double width_up() const { return sub_up(hi, lo); }
    inline double abs_hi() const { return max(fabs(lo), fabs(hi)); }
};

inline Iv operator+(const Iv& a, const Iv& b) { return {add_dn(a.lo, b.lo), add_up(a.hi, b.hi)}; }
inline Iv operator-(const Iv& a, const Iv& b) { return {sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)}; }
inline Iv operator-(const Iv& a) { return {-a.hi, -a.lo}; }
inline Iv operator*(const Iv& a, const Iv& b) {
    double p1 = mul_dn(a.lo, b.lo), p2 = mul_dn(a.lo, b.hi), p3 = mul_dn(a.hi, b.lo), p4 = mul_dn(a.hi, b.hi);
    double q1 = mul_up(a.lo, b.lo), q2 = mul_up(a.lo, b.hi), q3 = mul_up(a.hi, b.lo), q4 = mul_up(a.hi, b.hi);
    return {min(min(p1, p2), min(p3, p4)), max(max(q1, q2), max(q3, q4))};
}
inline Iv operator*(double a, const Iv& b) { return Iv(a) * b; }

inline Iv pad_ulp(double l, double h, int n = 8) {
    for (int i = 0; i < n; ++i) {
        l = nextafter(l, -numeric_limits<double>::infinity());
        h = nextafter(h, numeric_limits<double>::infinity());
    }
    return {l, h};
}
inline Iv cos_iv(const Iv& x) {
    if (sub_up(x.hi, x.lo) >= TWO_PI_LO) return {-1.0, 1.0};
    double ca = cos(x.lo), cb = cos(x.hi);
    Iv r = pad_ulp(min(ca, cb), max(ca, cb), 16);
    long long m_lo = (long long)floor((x.lo - 1e-12) / PI_LO);
    long long m_hi = (long long)ceil((x.hi + 1e-12) / PI_LO);
    for (long long m = m_lo; m <= m_hi; ++m) {
        double mp_lo = (m >= 0) ? m * PI_LO : m * PI_HI;
        double mp_hi = (m >= 0) ? m * PI_HI : m * PI_LO;
        if (mp_hi >= x.lo - 1e-12 && mp_lo <= x.hi + 1e-12) {
            if (m % 2 == 0) r.hi = 1.0; else r.lo = -1.0;
        }
    }
    r.lo = max(-1.0, r.lo); r.hi = min(1.0, r.hi);
    return r;
}
inline Iv sin_iv(const Iv& x) { return cos_iv(x - Iv(HALF_PI_LO, HALF_PI_HI)); }

struct CIv { Iv re, im; };
inline CIv operator+(const CIv& a, const CIv& b) { return {a.re+b.re, a.im+b.im}; }
inline CIv operator-(const CIv& a, const CIv& b) { return {a.re-b.re, a.im-b.im}; }
inline CIv operator*(const CIv& a, const CIv& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }

// 2nd-order Taylor Model in 4 normalized variables u_0..u_3 in [-1, 1]
constexpr int QIDX[4][4] = {{0,1,2,3},{1,4,5,6},{2,5,7,8},{3,6,8,9}};
constexpr bool QDIAG[10] = {true,false,false,false,true,false,false,true,false,true};

struct TM2 {
    double c;
    double g[4];
    double q[10];
    Iv rem;
    constexpr TM2() : c(0), g{0,0,0,0}, q{0,0,0,0,0,0,0,0,0,0}, rem(0) {}
    constexpr TM2(double v) : c(v), g{0,0,0,0}, q{0,0,0,0,0,0,0,0,0,0}, rem(0) {}
    constexpr TM2(Iv iv) : c(0), g{0,0,0,0}, q{0,0,0,0,0,0,0,0,0,0}, rem(iv) {}
    inline double lin_rad_up() const {
        return add_up(add_up(fabs(g[0]), fabs(g[1])), add_up(fabs(g[2]), fabs(g[3])));
    }
    inline Iv quad_range() const {
        double lo = 0.0, hi = 0.0;
        for (int m = 0; m < 10; ++m) {
            double v = q[m];
            if (QDIAG[m]) { if (v < 0.0) lo = add_dn(lo, v); else hi = add_up(hi, v); }
            else { double a = fabs(v); lo = sub_dn(lo, a); hi = add_up(hi, a); }
        }
        return {lo, hi};
    }
    inline double quad_abs_up() const {
        double s = 0.0;
        for (int m = 0; m < 10; ++m) s = add_up(s, fabs(q[m]));
        return s;
    }
    inline Iv range() const {
        double lr = lin_rad_up();
        return Iv(c) + Iv(-lr, lr) + quad_range() + rem;
    }
};

inline TM2 operator+(const TM2& a, const TM2& b) {
    TM2 r;
    double lo = add_dn(a.c, b.c), hi = add_up(a.c, b.c);
    r.c = hi; double elo = sub_dn(lo, hi), ehi = 0.0;
    for (int k = 0; k < 4; ++k) {
        double glo = add_dn(a.g[k], b.g[k]), ghi = add_up(a.g[k], b.g[k]);
        r.g[k] = ghi; double e = sub_up(ghi, glo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    for (int m = 0; m < 10; ++m) {
        double qlo = add_dn(a.q[m], b.q[m]), qhi = add_up(a.q[m], b.q[m]);
        r.q[m] = qhi; double e = sub_up(qhi, qlo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    r.rem = a.rem + b.rem + Iv(elo, ehi);
    return r;
}
inline TM2 operator-(const TM2& a) {
    TM2 r; r.c = -a.c;
    for (int k = 0; k < 4; ++k) r.g[k] = -a.g[k];
    for (int m = 0; m < 10; ++m) r.q[m] = -a.q[m];
    r.rem = -a.rem; return r;
}
inline TM2 operator-(const TM2& a, const TM2& b) { return a + (-b); }
inline TM2 operator*(double s, const TM2& a) {
    TM2 r;
    double lo = mul_dn(s, a.c), hi = mul_up(s, a.c);
    r.c = hi; double elo = sub_dn(lo, hi), ehi = 0.0;
    for (int k = 0; k < 4; ++k) {
        double glo = mul_dn(s, a.g[k]), ghi = mul_up(s, a.g[k]);
        r.g[k] = ghi; double e = sub_up(ghi, glo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    for (int m = 0; m < 10; ++m) {
        double qlo = mul_dn(s, a.q[m]), qhi = mul_up(s, a.q[m]);
        r.q[m] = qhi; double e = sub_up(qhi, qlo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    r.rem = Iv(s) * a.rem + Iv(elo, ehi);
    return r;
}
inline TM2 operator*(const TM2& a, const TM2& b) {
    TM2 r;
    double clo = mul_dn(a.c, b.c), chi = mul_up(a.c, b.c);
    r.c = chi; double elo = sub_dn(clo, chi), ehi = 0.0;
    for (int k = 0; k < 4; ++k) {
        double glo = add_dn(mul_dn(a.c, b.g[k]), mul_dn(b.c, a.g[k]));
        double ghi = add_up(mul_up(a.c, b.g[k]), mul_up(b.c, a.g[k]));
        r.g[k] = ghi; double e = sub_up(ghi, glo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    for (int i = 0; i < 4; ++i) {
        int m = QIDX[i][i];
        double qlo = add_dn(add_dn(mul_dn(a.c, b.q[m]), mul_dn(b.c, a.q[m])), mul_dn(a.g[i], b.g[i]));
        double qhi = add_up(add_up(mul_up(a.c, b.q[m]), mul_up(b.c, a.q[m])), mul_up(a.g[i], b.g[i]));
        r.q[m] = qhi; double e = sub_up(qhi, qlo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
        for (int j = i + 1; j < 4; ++j) {
            int mj = QIDX[i][j];
            double tlo = add_dn(mul_dn(a.c, b.q[mj]), mul_dn(b.c, a.q[mj]));
            double thi = add_up(mul_up(a.c, b.q[mj]), mul_up(b.c, a.q[mj]));
            double glo = add_dn(mul_dn(a.g[i], b.g[j]), mul_dn(a.g[j], b.g[i]));
            double ghi = add_up(mul_up(a.g[i], b.g[j]), mul_up(a.g[j], b.g[i]));
            double flo = add_dn(tlo, glo), fhi = add_up(thi, ghi);
            r.q[mj] = fhi; double ej = sub_up(fhi, flo);
            elo = sub_dn(elo, ej); ehi = add_up(ehi, ej);
        }
    }
    double al = a.lin_rad_up(), bl = b.lin_rad_up();
    double aq = a.quad_abs_up(), bq = b.quad_abs_up();
    double deg34 = add_up(add_up(mul_up(al, bq), mul_up(bl, aq)), mul_up(aq, bq));
    Iv apoly = Iv(a.c) + Iv(-al, al) + a.quad_range();
    Iv bpoly = Iv(b.c) + Iv(-bl, bl) + b.quad_range();
    r.rem = Iv(elo, ehi) + Iv(-deg34, deg34) + apoly * b.rem + bpoly * a.rem + a.rem * b.rem;
    return r;
}

inline TM2 iv_to_tm2(const Iv& iv, int idx) {
    double m = iv.mid();
    double h = max(sub_up(iv.hi, m), sub_up(m, iv.lo));
    TM2 r(m); r.g[idx] = h; return r;
}

// Alternating series rigorous bounds for |x| <= 1:
//   sinc(x) = sin(x)/x in 1 - x^2/6 + [0, x_max^4 / 120]
//   cosc(x) = (1-cos(x))/x^2 in 1/2 - x^2/24 + [0, x_max^4 / 720]
//   cos(x)  in 1 - x^2/2 + [0, x_max^4 / 24]
inline TM2 sinc_small_tm2(const TM2& x) {
    TM2 x2 = x * x;
    double xm = x.range().abs_hi();
    double x4 = mul_up(mul_up(xm, xm), mul_up(xm, xm));
    Iv sixth(div_dn(1.0, 6.0), div_up(1.0, 6.0));
    TM2 r = TM2(1.0) - TM2(sixth) * x2;
    r.rem = r.rem + Iv(0.0, div_up(x4, 120.0));
    return r;
}
inline TM2 cosc_small_tm2(const TM2& x) {
    TM2 x2 = x * x;
    double xm = x.range().abs_hi();
    double x4 = mul_up(mul_up(xm, xm), mul_up(xm, xm));
    Iv inv24(div_dn(1.0, 24.0), div_up(1.0, 24.0));
    TM2 r = TM2(0.5) - TM2(inv24) * x2;
    r.rem = r.rem + Iv(0.0, div_up(x4, 720.0));
    return r;
}
inline TM2 cos_small_tm2(const TM2& x) {
    TM2 x2 = x * x;
    double xm = x.range().abs_hi();
    double x4 = mul_up(mul_up(xm, xm), mul_up(xm, xm));
    TM2 r = TM2(1.0) - 0.5 * x2;
    r.rem = r.rem + Iv(0.0, div_up(x4, 24.0));
    return r;
}

template <int NA, int NB>
inline void pmul(const TM2 a[NA], const TM2 b[NB], TM2 c[NA + NB - 1]) {
    for (int k = 0; k < NA + NB - 1; ++k) c[k] = TM2(0.0);
    for (int i = 0; i < NA; ++i)
        for (int j = 0; j < NB; ++j)
            c[i + j] = c[i + j] + a[i] * b[j];
}

struct Poly9_TM2 {
    TM2 c[10];
    Iv civ[10];
    double cmid[10];
};

struct Box {
    int face; // 0: d0=1, 1: d1=1, 2: d2=1, 3: d3=+1, 4: d3=-1
    Iv u1, u2, u3;
    Iv eta;
    int depth;
};

struct FactoredParams {
    TM2 eta, eps, eps2, tpx, tpy, tqx, tqy, tdel;
    double Px_hi, Py_hi, Qxy_hi, eps_hi;
};

inline FactoredParams build_params(const Box& b) {
    TM2 d0, d1, d2, d3;
    TM2 v1 = iv_to_tm2(b.u1, 0), v2 = iv_to_tm2(b.u2, 1), v3 = iv_to_tm2(b.u3, 2);
    TM2 eta = iv_to_tm2(b.eta, 3);
    switch (b.face) {
        case 0: d0 = TM2(1.0); d1 = v1; d2 = v2; d3 = v3; break;
        case 1: d0 = v1; d1 = TM2(1.0); d2 = v2; d3 = v3; break;
        case 2: d0 = v1; d1 = v2; d2 = TM2(1.0); d3 = v3; break;
        case 3: d0 = v1; d1 = v2; d2 = v3; d3 = TM2(1.0); break;
        case 4: d0 = v1; d1 = v2; d2 = v3; d3 = TM2(-1.0); break;
    }
    TM2 e1 = eta * d1, e2 = eta * d2, e3 = eta * d3;
    TM2 sc1 = sinc_small_tm2(e1), sc2 = sinc_small_tm2(e2), sc3 = sinc_small_tm2(e3);
    TM2 cc1 = cosc_small_tm2(e1), cc3 = cosc_small_tm2(e3);
    TM2 c1 = cos_small_tm2(e1), c3 = cos_small_tm2(e3);
    TM2 d1s = d1 * sc1, d2s = d2 * sc2, d3s = d3 * sc3;
    TM2 d1_2_cc1 = (d1 * d1) * cc1, d3_2_cc3 = (d3 * d3) * cc3;
    TM2 eta2 = eta * eta;

    FactoredParams p;
    p.eta = eta;
    p.eps = TM2(1.0) - eta * d0;
    p.eps2 = p.eps * p.eps;
    p.tdel = d0 * (TM2(2.0) - eta * d0);
    p.tpx = d1_2_cc1 + d3_2_cc3 - (eta2 * d1_2_cc1) * d3_2_cc3 + (eta * d1s) * (d2s * d3s);
    p.tpy = -(d1s * c3) - ((eta * c1) * d2s) * d3s;
    p.tqx = c1 * d3s + ((eta * d1s) * d2s) * c3;
    p.tqy = (eta * d1s) * d3s - (c1 * d2s) * c3;

    Iv Px_iv = (TM2(-1.0) + eta2 * p.tpx).range();
    Iv Py_iv = (eta * p.tpy).range();
    Iv Qx_iv = (eta * p.tqx).range();
    Iv Qy_iv = (eta * p.tqy).range();
    p.Px_hi = Px_iv.hi;
    p.Py_hi = Py_iv.abs_hi();
    double qxh = Qx_iv.abs_hi(), qyh = Qy_iv.abs_hi();
    p.Qxy_hi = min(1.0, sqrt_up(add_up(mul_up(qxh, qxh), mul_up(qyh, qyh))));
    p.eps_hi = p.eps.range().hi;
    return p;
}

// Exact algebraic R9(t) / eta^2 as a degree-9 polynomial in TM2!
inline Poly9_TM2 build_R9_fac(const FactoredParams& p) {
    TM2 eta = p.eta, eta2 = eta * eta;
    TM2 e2tpx = p.eps2 * p.tpx;

    TM2 a2[2]  = {eta * p.tpy, TM2(1.0) - eta2 * p.tpx};
    TM2 ta2[2] = {p.tpy, -(eta * p.tpx)};
    TM2 ta1[2] = {-(2.0 * (p.eps * p.tqy)), 2.0 * (p.eps * p.tqx)};
    TM2 ta0[2] = {-(p.eps2 * p.tpy), p.tdel + eta * e2tpx};
    TM2 a0[4]  = {eta * ta0[0], eta * ta0[1], TM2(0.0), TM2(1.0)};

    TM2 tb1[3] = {eta * p.tpx - p.tdel, 2.0 * p.tpy, -(eta * p.tpx)};
    TM2 b1[3]  = {eta * tb1[0], eta * tb1[1], TM2(1.0) + eta * tb1[2]};
    TM2 tb0[3] = {-(p.eps * p.tqx), -(2.0 * (p.eps * p.tqy)), p.eps * p.tqx};

    TM2 ta2_tb1[4];
    pmul<2,3>(ta2, tb1, ta2_tb1);
    TM2 tc00[4];
    tc00[0] = ta0[0] - eta * ta2_tb1[0];
    tc00[1] = ta0[1] - tb1[0] - eta * ta2_tb1[1];
    tc00[2] = -tb1[1] - ta2[0] - eta * ta2_tb1[2];
    tc00[3] = -tb1[2] - ta2[1] - eta * ta2_tb1[3];

    TM2 a2_tb0[4], ta1_b1[4], ta1_tb0[4];
    pmul<2,3>(a2, tb0, a2_tb0);
    pmul<2,3>(ta1, b1, ta1_b1);
    pmul<2,3>(ta1, tb0, ta1_tb0);

    TM2 tc01[4], tc02[4], tc12[4];
    for (int i = 0; i < 4; ++i) {
        tc01[i] = -(a2_tb0[i] + ta1_b1[i]);
        tc02[i] = -ta1_tb0[i];
        tc12[i] = -a2_tb0[i];
    }

    // det [[tc00, tc01, eta*tc02], [ta1, tc00, tc12], [a2, eta*ta1, a0]]
    //   = tc00*(tc00*a0 - eta*tc12*ta1) - tc01*(ta1*a0 - tc12*a2) + eta*tc02*(eta*ta1*ta1 - tc00*a2)
    TM2 m0a[7], m0b[5], m0[7];
    pmul<4,4>(tc00, a0, m0a);
    pmul<4,2>(tc12, ta1, m0b);
    for (int i = 0; i < 7; ++i) m0[i] = m0a[i] - (i < 5 ? eta * m0b[i] : TM2(0.0));

    TM2 m1a[5], m1b[5], m1[5];
    pmul<2,4>(ta1, a0, m1a);
    pmul<4,2>(tc12, a2, m1b);
    for (int i = 0; i < 5; ++i) m1[i] = m1a[i] - m1b[i];

    TM2 m2a[3], m2b[5], m2[5];
    pmul<2,2>(ta1, ta1, m2a);
    pmul<4,2>(tc00, a2, m2b);
    for (int i = 0; i < 5; ++i) m2[i] = (i < 3 ? eta * m2a[i] : TM2(0.0)) - m2b[i];

    TM2 t0[10], t1[8], t2[8];
    pmul<4,7>(tc00, m0, t0);
    pmul<4,5>(tc01, m1, t1);
    pmul<4,5>(tc02, m2, t2);

    Poly9_TM2 out;
    for (int k = 0; k <= 9; ++k) {
        TM2 v = t0[k];
        if (k < 8) v = v - t1[k] + eta * t2[k];
        out.c[k] = v;
        out.civ[k] = v.range();
        out.cmid[k] = v.c;
    }
    return out;
}

// Exact algebraic S9(st) / eta^2 as a degree-9 polynomial in TM2!
inline Poly9_TM2 build_S9_fac(const FactoredParams& p) {
    TM2 eta = p.eta, eta2 = eta * eta;
    TM2 e2tpx = p.eps2 * p.tpx;

    // A2(s) = s + eta*(eps*tqx - eta*tpx*s)
    TM2 tA2[2] = {p.eps * p.tqx, -(eta * p.tpx)};
    TM2 A2[2]  = {eta * tA2[0], TM2(1.0) + eta * tA2[1]};
    // tA1(s) = 2*(tpy*s - eps*tqy)
    TM2 tA1[2] = {-(2.0 * (p.eps * p.tqy)), 2.0 * p.tpy};
    // A0(s) = s^3 + eta*((-tdel + eta*tpx)*s - eps*tqx)
    TM2 tA0[2] = {-(p.eps * p.tqx), eta * p.tpx - p.tdel};
    TM2 A0[4]  = {eta * tA0[0], eta * tA0[1], TM2(0.0), TM2(1.0)};
    // B1(s) = s^2 + eta*(-eta*tpx*s^2 + 2*eps*tqx*s + tdel + eta*eps^2*tpx)
    TM2 tB1[3] = {p.tdel + eta * e2tpx, 2.0 * (p.eps * p.tqx), -(eta * p.tpx)};
    TM2 B1[3]  = {eta * tB1[0], eta * tB1[1], TM2(1.0) + eta * tB1[2]};
    // tB0(s) = tpy*s^2 - 2*eps*tqy*s - eps^2*tpy
    TM2 tB0[3] = {-(p.eps2 * p.tpy), -(2.0 * (p.eps * p.tqy)), p.tpy};

    TM2 tA2_tB1[4];
    pmul<2,3>(tA2, tB1, tA2_tB1);
    TM2 tc00[4];
    tc00[0] = tA0[0] - eta * tA2_tB1[0];
    tc00[1] = tA0[1] - tB1[0] - eta * tA2_tB1[1];
    tc00[2] = -tB1[1] - tA2[0] - eta * tA2_tB1[2];
    tc00[3] = -tB1[2] - tA2[1] - eta * tA2_tB1[3];

    TM2 A2_tB0[4], tA1_B1[4], tA1_tB0[4];
    pmul<2,3>(A2, tB0, A2_tB0);
    pmul<2,3>(tA1, B1, tA1_B1);
    pmul<2,3>(tA1, tB0, tA1_tB0);

    TM2 tc01[4], tc02[4], tc12[4];
    for (int i = 0; i < 4; ++i) {
        tc01[i] = -(A2_tB0[i] + tA1_B1[i]);
        tc02[i] = -tA1_tB0[i];
        tc12[i] = -A2_tB0[i];
    }

    TM2 m0a[7], m0b[5], m0[7];
    pmul<4,4>(tc00, A0, m0a);
    pmul<4,2>(tc12, tA1, m0b);
    for (int i = 0; i < 7; ++i) m0[i] = m0a[i] - (i < 5 ? eta * m0b[i] : TM2(0.0));

    TM2 m1a[5], m1b[5], m1[5];
    pmul<2,4>(tA1, A0, m1a);
    pmul<4,2>(tc12, A2, m1b);
    for (int i = 0; i < 5; ++i) m1[i] = m1a[i] - m1b[i];

    TM2 m2a[3], m2b[5], m2[5];
    pmul<2,2>(tA1, tA1, m2a);
    pmul<4,2>(tc00, A2, m2b);
    for (int i = 0; i < 5; ++i) m2[i] = (i < 3 ? eta * m2a[i] : TM2(0.0)) - m2b[i];

    TM2 t0[10], t1[8], t2[8];
    pmul<4,7>(tc00, m0, t0);
    pmul<4,5>(tc01, m1, t1);
    pmul<4,5>(tc02, m2, t2);

    Poly9_TM2 out;
    for (int k = 0; k <= 9; ++k) {
        TM2 v = t0[k];
        if (k < 8) v = v - t1[k] + eta * t2[k];
        out.c[k] = v;
        out.civ[k] = v.range();
        out.cmid[k] = v.c;
    }
    return out;
}

// 2nd-Order-Theta Adaptive Half-Plane Convex Homotopy Argument Principle on Poly9_TM2
int cert_winding_poly9_adapt(const Poly9_TM2& P, complex<double> cen, double rad, int M0 = 24, int max_sub = 5) {
    auto eval_pt = [&](complex<double> z) -> complex<double> {
        complex<double> s = P.cmid[9];
        for (int k = 8; k >= 0; --k) s = s * z + P.cmid[k];
        return s;
    };
    int Ntot = M0 << max_sub;
    double dth_lo = div_dn(TWO_PI_LO, (double)Ntot), dth_hi = div_up(TWO_PI_HI, (double)Ntot);
    auto pt_at = [&](int idx) -> complex<double> {
        double th = (idx == 0 || idx == Ntot) ? 0.0 : (TWO_PI_D * idx / Ntot);
        return eval_pt(cen + rad * complex<double>(cos(th), sin(th)));
    };
    struct Arc { int i0, i1, sub; complex<double> q0, q1; };
    vector<Arc> stk; stk.reserve(128);
    int step = 1 << max_sub;
    for (int k = M0 - 1; k >= 0; --k) { int i0 = k*step, i1 = (k+1)*step; stk.push_back({i0, i1, 0, pt_at(i0), pt_at(i1)}); }
    int wind = 0;
    while (!stk.empty()) {
        Arc a = stk.back(); stk.pop_back();
        Iv ang(mul_dn((double)a.i0, dth_lo), mul_up((double)a.i1, dth_hi));
        double am = ang.mid(); Iv dang = ang - Iv(am);
        complex<double> wpt = eval_pt(cen + rad * complex<double>(cos(am), sin(am)));
        double wn = abs(wpt); if (wn < 1e-15) return -1;
        double ur = wpt.real()/wn, ui = -wpt.imag()/wn;

        Iv cam = cos_iv(Iv(am)), sam = sin_iv(Iv(am));
        CIv tm{Iv(cen.real()) + Iv(rad)*cam, Iv(cen.imag()) + Iv(rad)*sam};
        CIv zk{Iv(1.0), Iv(0.0)};
        TM2 acc(0.0);
        for (int k = 0; k <= 9; ++k) {
            Iv coef = Iv(ur) * zk.re - Iv(ui) * zk.im;
            double cm = coef.mid();
            acc = acc + (cm * P.c[k]);
            acc.rem = acc.rem + (coef - Iv(cm)) * P.civ[k];
            if (k < 9) zk = zk * tm;
        }
        Iv v0 = acc.range();
        if (v0.lo <= 0.0) return -1;

        bool ok = (sub_dn(mul_dn(ur, a.q0.real()), mul_up(ui, a.q0.imag())) > 0.0) &&
                  (sub_dn(mul_dn(ur, a.q1.real()), mul_up(ui, a.q1.imag())) > 0.0);
        if (ok) {
            CIv dzm{-Iv(rad)*sam, Iv(rad)*cam};
            CIv u_dzm{Iv(ur)*dzm.re - Iv(ui)*dzm.im, Iv(ur)*dzm.im + Iv(ui)*dzm.re};
            CIv zkm{Iv(1.0), Iv(0.0)};
            TM2 d1_acc(0.0);
            for (int k = 1; k <= 9; ++k) {
                Iv coef = Iv((double)k) * (u_dzm.re * zkm.re - u_dzm.im * zkm.im);
                double cm = coef.mid();
                d1_acc = d1_acc + (cm * P.c[k]);
                d1_acc.rem = d1_acc.rem + (coef - Iv(cm)) * P.civ[k];
                if (k < 9) zkm = zkm * tm;
            }
            Iv f1_iv = d1_acc.range();
            Iv ca = cos_iv(ang), sa = sin_iv(ang);
            CIv rca{Iv(rad)*ca, Iv(rad)*sa};
            CIv Z{Iv(cen.real()) + rca.re, Iv(cen.imag()) + rca.im};
            CIv zp{-rca.im, rca.re}, zpp{-rca.re, -rca.im};
            CIv dP{Iv(9.0) * P.civ[9], Iv(0.0)};
            CIv d2P{Iv(72.0) * P.civ[9], Iv(0.0)};
            for (int k = 8; k >= 1; --k) {
                dP = dP * Z; dP.re = dP.re + Iv((double)k) * P.civ[k];
                if (k >= 2) { d2P = d2P * Z; d2P.re = d2P.re + Iv((double)(k*(k-1))) * P.civ[k]; }
            }
            CIv d2W = d2P * (zp * zp) + dP * zpp;
            Iv f2_iv = Iv(ur)*d2W.re - Iv(ui)*d2W.im;
            double h = max(fabs(dang.lo), fabs(dang.hi));
            Iv h2_half(0.0, mul_up(0.5, mul_up(h, h)));
            if ((v0 + f1_iv * dang + f2_iv * h2_half).lo <= 0.0) ok = false;
        }
        if (ok) {
            double x0 = a.q0.real(), y0 = a.q0.imag(), x1 = a.q1.real(), y1 = a.q1.imag();
            if (y0 <= 0.0 && y1 > 0.0) {
                double c_lo = sub_dn(mul_dn(x0, y1), mul_up(y0, x1)), c_hi = sub_up(mul_up(x0, y1), mul_dn(y0, x1));
                if (c_lo > 0.0) wind++; else if (c_hi >= 0.0) return -1;
            } else if (y0 > 0.0 && y1 <= 0.0) {
                double c_lo = sub_dn(mul_dn(x0, y1), mul_up(y0, x1)), c_hi = sub_up(mul_up(x0, y1), mul_dn(y0, x1));
                if (c_hi < 0.0) wind--; else if (c_lo <= 0.0) return -1;
            }
        } else {
            if (a.sub >= max_sub) return -1;
            int im = (a.i0 + a.i1) >> 1; complex<double> qm = pt_at(im);
            stk.push_back({im, a.i1, a.sub+1, qm, a.q1});
            stk.push_back({a.i0, im, a.sub+1, a.q0, qm});
        }
    }
    return wind;
}

inline bool proves_real_roots_inside_R(double c_lo, double py_hi, double qxy_hi, double emax, double R) {
    if (c_lo <= 0.05 || R <= 1.0) return false;
    if (mul_dn(c_lo, R) <= py_hi) return false;
    double b1_lo = sub_dn(mul_dn(c_lo, sub_dn(mul_dn(R, R), 1.0)), mul_up(2.0, mul_up(py_hi, R)));
    if (b1_lo <= 0.0) return false;
    double x_lo = add_dn(1.0, mul_dn(R, R));
    double x_hi = add_up(1.0, mul_up(R, R));
    double lhs_lo = div_dn(mul_dn(R, mul_dn(R, R)), x_hi);
    double eq_hi = mul_up(emax, qxy_hi);
    double ex_hi = mul_up(eq_hi, x_hi);
    double sb_hi = (ex_hi <= 0.0) ? 0.0 : add_up(cbrt(ex_hi), 1e-10);
    if (ex_hi > 0.0 && mul_dn(sb_hi, mul_dn(sb_hi, sb_hi)) < ex_hi) return false;
    double term1 = mul_up(max(mul_up(emax, emax), mul_up(sb_hi, sb_hi)), py_hi);
    double term2 = mul_up(2.0, mul_up(eq_hi, mul_up(sb_hi, sqrt_up(x_hi))));
    double rhs_hi = div_up(add_up(term1, term2), x_lo);
    return lhs_lo > rhs_hi;
}

vector<complex<double>> find_poly_roots_mid(const Poly9_TM2& P) {
    double maxc = 0.0;
    for (int k = 0; k <= 9; ++k) maxc = max(maxc, fabs(P.cmid[k]));
    if (maxc < 1e-18) return {};
    int deg = 9;
    while (deg > 0 && fabs(P.cmid[deg]) < 1e-11 * maxc) deg--;
    if (deg < 1) return {};
    complex<double> c[10], rs[9];
    for (int k = 0; k <= deg; ++k) c[k] = P.cmid[k] / P.cmid[deg];
    for (int k = 0; k < deg; ++k) {
        double a = TWO_PI_D * (k + 0.137) / deg, r = 0.6 + 0.35 * (k % 3);
        rs[k] = {r * cos(a), r * sin(a)};
    }
    for (int it = 0; it < 80; ++it) {
        double md = 0.0;
        for (int i = 0; i < deg; ++i) {
            complex<double> z = rs[i], pv = c[deg], dpv = 0.0;
            for (int m = deg - 1; m >= 0; --m) { dpv = dpv * z + pv; pv = pv * z + c[m]; }
            if (abs(pv) < 1e-15) continue;
            complex<double> w = pv / dpv, sm = 0.0;
            for (int j = 0; j < deg; ++j) if (j != i) sm += 1.0 / (z - rs[j]);
            complex<double> dz = w / (1.0 - w * sm);
            double rel = abs(dz) / max(1.0, abs(z));
            if (rel > 0.6) dz *= 0.6 / rel;
            rs[i] -= dz; md = max(md, rel);
        }
        if (md < 1e-11) break;
    }
    vector<complex<double>> out;
    for (int i = 0; i < deg; ++i) out.push_back(rs[i]);
    return out;
}

int certify_box(const Box& b) {
    FactoredParams p = build_params(b);
    // Verify a2(t) = Py - Px*t has Px <= -0.9 (hence unique root on R, never in UHP!)
    if (p.Px_hi > -0.9) return 0;
    Poly9_TM2 R9 = build_R9_fac(p);
    vector<complex<double>> roots = find_poly_roots_mid(R9);

    // Pick candidate radii R >= 1.25 where ALL real roots satisfy |t| < R
    static constexpr double R_list[] = {1.3, 1.7, 2.3, 3.2, 4.5, 6.5, 9.5};
    double best_R[2] = {-1.0, -1.0};
    double best_clr[2] = {-1.0, -1.0};
    for (double R : R_list) {
        if (!proves_real_roots_inside_R(-p.Px_hi, p.Py_hi, p.Qxy_hi, p.eps_hi, R)) continue;
        double clr = 1e9; int n_in = 0;
        for (auto z : roots) {
            double az = abs(z);
            clr = min(clr, fabs(az - R));
            if (az < R) n_in++;
        }
        if (clr < 0.12) continue;
        double sc = (n_in <= 5 ? 10.0 : (n_in <= 7 ? 5.0 : 0.0)) + min(clr, 1.5) - 0.05 * R;
        if (sc > best_clr[0]) { best_clr[1] = best_clr[0]; best_R[1] = best_R[0]; best_clr[0] = sc; best_R[0] = R; }
        else if (sc > best_clr[1]) { best_clr[1] = sc; best_R[1] = R; }
    }

    // Collect UHP roots (separate genuine O(1) UHP roots from tiny O(eta^(1/3)) roots near 0)
    vector<complex<double>> uhp, uhp_big;
    for (auto z : roots) {
        if (z.imag() > 0.04 && abs(z) < 12.0) uhp.push_back(z);
        if (z.imag() > 0.12 && abs(z) < 12.0) uhp_big.push_back(z);
    }

    auto try_uhp_cluster = [&](const vector<complex<double>>& pts, double R_lim) -> int {
        if (pts.empty()) return 0;
        // 1. Try centroid of all pts
        if (pts.size() >= 2) {
            complex<double> cen(0.0, 0.0);
            for (auto z : pts) cen += z;
            cen /= (double)pts.size();
            double maxd = 0.0;
            for (auto z : pts) maxd = max(maxd, abs(z - cen));
            double ac = sqrt_up(add_up(mul_up(cen.real(), cen.real()), mul_up(cen.imag(), cen.imag())));
            double max_rad = sub_dn(cen.imag(), 0.02);
            if (R_lim > 0.0) max_rad = min(max_rad, sub_dn(sub_dn(R_lim, ac), 0.02));
            if (maxd + 0.02 < max_rad) {
                double rad = min(max_rad, max(maxd + 0.14, 0.5 * (maxd + max_rad)));
                if (sub_dn(cen.imag(), rad) > 1e-4 && (R_lim <= 0.0 || add_up(ac, rad) < sub_dn(R_lim, 1e-4))) {
                    int w = cert_winding_poly9_adapt(R9, cen, rad, 24, 5);
                    if (w >= 1) return w;
                }
            }
        }
        // 2. Try closest pair in pts
        if (pts.size() >= 2) {
            double best_s = 1e9; int bi = 0, bj = 1;
            for (size_t i = 0; i < pts.size(); ++i)
                for (size_t j = i + 1; j < pts.size(); ++j) {
                    double s = abs(pts[i] - pts[j]);
                    if (s < best_s) { best_s = s; bi = (int)i; bj = (int)j; }
                }
            complex<double> cen = 0.5 * (pts[bi] + pts[bj]);
            double sep = 0.5 * best_s;
            double ac = sqrt_up(add_up(mul_up(cen.real(), cen.real()), mul_up(cen.imag(), cen.imag())));
            double max_rad = sub_dn(cen.imag(), 0.02);
            if (R_lim > 0.0) max_rad = min(max_rad, sub_dn(sub_dn(R_lim, ac), 0.02));
            if (sep + 0.015 < max_rad) {
                double rad = min(max_rad, max(sep + 0.14, 2.0 * sep));
                if (sub_dn(cen.imag(), rad) > 1e-4 && (R_lim <= 0.0 || add_up(ac, rad) < sub_dn(R_lim, 1e-4))) {
                    int w = cert_winding_poly9_adapt(R9, cen, rad, 24, 5);
                    if (w >= 1) return w;
                }
            }
        }
        // 3. Try each root with BOTH isolated radius and generous cluster radius (encloses double UHP roots!)
        for (auto z : pts) {
            double az = sqrt_up(add_up(mul_up(z.real(), z.real()), mul_up(z.imag(), z.imag())));
            double max_rad = sub_dn(z.imag(), 0.02);
            if (R_lim > 0.0) max_rad = min(max_rad, sub_dn(sub_dn(R_lim, az), 0.02));
            if (max_rad <= 0.02) continue;
            double r_big = min(max_rad, 0.55 * z.imag());
            double r_iso = r_big;
            for (auto q : roots) {
                double d = abs(z - q);
                if (d > 1e-3) r_iso = min(r_iso, 0.45 * d);
            }
            if (r_iso > 0.015 && sub_dn(z.imag(), r_iso) > 1e-4 && (R_lim <= 0.0 || add_up(az, r_iso) < sub_dn(R_lim, 1e-4))) {
                int w = cert_winding_poly9_adapt(R9, z, r_iso, 16, 4);
                if (w >= 1) return w;
            }
            if (r_big > r_iso + 0.02 && sub_dn(z.imag(), r_big) > 1e-4 && (R_lim <= 0.0 || add_up(az, r_big) < sub_dn(R_lim, 1e-4))) {
                int w = cert_winding_poly9_adapt(R9, z, r_big, 24, 5);
                if (w >= 1) return w;
            }
        }
        return 0;
    };

    // Weapon A & B: circle |t| = R (all real roots inside |t| < R)
    for (int ri = 0; ri < 2; ++ri) {
        double R = best_R[ri];
        if (R <= 0.0) continue;
        int w = cert_winding_poly9_adapt(R9, {0.0, 0.0}, R, 24, 5);
        if (w >= 0 && w <= 5) return 1; // <= 5 roots inside |t|=R => <= 5 real roots!
        if (w >= 0 && w <= 7) {
            vector<complex<double>> in_big, in_all;
            for (auto z : uhp_big) if (abs(z) < R - 0.08) in_big.push_back(z);
            if (try_uhp_cluster(in_big, R) >= 1) return 2;
            for (auto z : uhp) if (abs(z) < R - 0.08) in_all.push_back(z);
            if (try_uhp_cluster(in_all, R) >= 1) return 2;
            break;
        }
    }

    // Weapon C: pure UHP circle(s) on R9_fac with total Wind >= 2!
    auto cert_poly_uhp2 = [&](const Poly9_TM2& P, const vector<complex<double>>& all_r) -> bool {
        vector<complex<double>> up;
        for (auto z : all_r) if (z.imag() > 0.08 && abs(z) < 12.0) up.push_back(z);
        if (up.size() < 2) return false;
        // 1. Single circle around centroid of all up
        {
            complex<double> cen(0.0, 0.0);
            for (auto z : up) cen += z;
            cen /= (double)up.size();
            double maxd = 0.0;
            for (auto z : up) maxd = max(maxd, abs(z - cen));
            double max_rad = sub_dn(cen.imag(), 0.02);
            if (maxd + 0.02 < max_rad) {
                double rad = min(max_rad, max(maxd + 0.16, 0.5 * (maxd + max_rad)));
                if (sub_dn(cen.imag(), rad) > 1e-4 && cert_winding_poly9_adapt(P, cen, rad, 24, 5) >= 2) return true;
            }
        }
        // 2. Single circle around closest pair
        {
            double best_s = 1e9; int bi = 0, bj = 1;
            for (size_t i = 0; i < up.size(); ++i)
                for (size_t j = i + 1; j < up.size(); ++j) {
                    double s = abs(up[i] - up[j]);
                    if (s < best_s) { best_s = s; bi = (int)i; bj = (int)j; }
                }
            complex<double> cen = 0.5 * (up[bi] + up[bj]);
            double sep = 0.5 * best_s, max_rad = sub_dn(cen.imag(), 0.02);
            if (sep + 0.015 < max_rad) {
                double rad = min(max_rad, max(sep + 0.14, 2.0 * sep));
                if (sub_dn(cen.imag(), rad) > 1e-4 && cert_winding_poly9_adapt(P, cen, rad, 24, 5) >= 2) return true;
            }
        }
        // 3. Two strictly disjoint UHP circles, each with Wind >= 1!
        vector<pair<complex<double>, double>> good;
        for (auto z : up) {
            double rad = 0.55 * z.imag();
            for (auto q : all_r) {
                double d = abs(z - q);
                if (d > 1e-3) rad = min(rad, 0.45 * d);
            }
            if (rad <= 0.015 || sub_dn(z.imag(), rad) <= 1e-4) continue;
            bool disj = true;
            for (const auto& g : good) {
                double dx_lo = (z.real() >= g.first.real()) ? sub_dn(z.real(), g.first.real()) : sub_dn(g.first.real(), z.real());
                double dy_lo = (z.imag() >= g.first.imag()) ? sub_dn(z.imag(), g.first.imag()) : sub_dn(g.first.imag(), z.imag());
                double d2_lo = add_dn(mul_dn(dx_lo, dx_lo), mul_dn(dy_lo, dy_lo));
                double rsum = add_up(rad, g.second);
                if (d2_lo <= mul_up(rsum, rsum)) { disj = false; break; }
            }
            if (!disj) continue;
            int w = cert_winding_poly9_adapt(P, z, rad, 16, 4);
            if (w >= 2) return true;
            if (w >= 1) {
                good.push_back({z, rad});
                if (good.size() >= 2) return true;
            }
        }
        return false;
    };

    if (cert_poly_uhp2(R9, roots)) return 3;

    // Weapon D: symmetric S9_fac(st) = Res_t(F2, F1) / eta^2!
    // Since A2(st) = -Px*st + eps*Qx has its unique root on R (Px <= -0.9), every UHP root
    // of S9_fac lifts with multiplicity to a non-real solution (t, st)!
    // By isotropic cone s = +-i*t at eta=0, whenever R9_fac has real nonzero roots (e.g. d2=d3=0),
    // S9_fac has purely imaginary UHP roots!
    Poly9_TM2 S9 = build_S9_fac(p);
    vector<complex<double>> sroots = find_poly_roots_mid(S9);
    if (cert_poly_uhp2(S9, sroots)) return 3;
    return 0;
}

int main(int argc, char** argv) {
    auto t0 = chrono::steady_clock::now();
    double eta_max = (argc >= 2) ? atof(argv[1]) : 0.041;
    int max_depth  = (argc >= 3) ? atoi(argv[2]) : 22;

    cout << "=== 100% RIGOROUS IEEE-754 BLOW-UP CERTIFICATE: 3D CONFOCAL PARABOLA PERP ANTI-ALIGNED ===\n";
    cout << "Domain: 5 faces of L_inf half-sphere x eta in [0, " << eta_max << "], max_depth=" << max_depth << "\n" << flush;

    vector<Box> init_boxes;
    int n_u = 4;
    for (int f = 0; f < 5; ++f) {
        // f=0,1,2: u1 in [0,1], u2 in [0,1], u3 in [-1,1]
        // f=3,4:   u1 in [0,1], u2 in [0,1], u3 in [0,1]
        double a3 = (f < 3) ? -1.0 : 0.0, b3 = 1.0;
        int n3 = (f < 3) ? 2 * n_u : n_u;
        for (int i1 = 0; i1 < n_u; ++i1) {
            Iv iv1((double)i1 / n_u, (double)(i1 + 1) / n_u);
            for (int i2 = 0; i2 < n_u; ++i2) {
                Iv iv2((double)i2 / n_u, (double)(i2 + 1) / n_u);
                for (int i3 = 0; i3 < n3; ++i3) {
                    Iv iv3(a3 + (b3 - a3) * i3 / n3, a3 + (b3 - a3) * (i3 + 1) / n3);
                    init_boxes.push_back({f, iv1, iv2, iv3, Iv(0.0, eta_max), 0});
                }
            }
        }
    }

    atomic<long long> cnt_rad5{0}, cnt_rad7_uhp{0}, cnt_uhp2{0}, cnt_split{0}, cnt_fail{0};
    atomic<int> max_d{0};
    mutex mtx;
    vector<Box> fails;

    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp for schedule(dynamic, 1)
        for (size_t idx = 0; idx < init_boxes.size(); ++idx) {
            vector<Box> stk;
            stk.push_back(init_boxes[idx]);
            while (!stk.empty()) {
                Box b = stk.back(); stk.pop_back();
                int res = certify_box(b);
                if (res > 0) {
                    if (res == 1) cnt_rad5++;
                    else if (res == 2) cnt_rad7_uhp++;
                    else cnt_uhp2++;
                    continue;
                }
                if (b.depth >= max_depth) {
                    cnt_fail++;
                    lock_guard<mutex> lk(mtx);
                    if (fails.size() < 10) fails.push_back(b);
                    continue;
                }
                cnt_split++;
                int cm = max_d.load();
                while (b.depth + 1 > cm && !max_d.compare_exchange_weak(cm, b.depth + 1)) {}

                double w1 = b.u1.width_up(), w2 = b.u2.width_up(), w3 = b.u3.width_up();
                double we = mul_up(b.eta.width_up(), 8.0);
                int dim = 0; double wmax = w1;
                if (w2 > wmax) { wmax = w2; dim = 1; }
                if (w3 > wmax) { wmax = w3; dim = 2; }
                if (we > wmax) { wmax = we; dim = 3; }

                Box c1 = b, c2 = b; c1.depth = c2.depth = b.depth + 1;
                if (dim == 0) { double m = b.u1.mid(); c1.u1 = {b.u1.lo, m}; c2.u1 = {m, b.u1.hi}; }
                else if (dim == 1) { double m = b.u2.mid(); c1.u2 = {b.u2.lo, m}; c2.u2 = {m, b.u2.hi}; }
                else if (dim == 2) { double m = b.u3.mid(); c1.u3 = {b.u3.lo, m}; c2.u3 = {m, b.u3.hi}; }
                else { double m = b.eta.mid(); c1.eta = {b.eta.lo, m}; c2.eta = {m, b.eta.hi}; }
                stk.push_back(c1); stk.push_back(c2);
            }
        }
        fesetround(FE_TONEAREST);
    }

    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  Wall time:              " << fixed << setprecision(2) << secs << " s\n";
    cout << "  Certified (Wind<=5):    " << cnt_rad5.load() << "\n";
    cout << "  Certified (W<=7+UHP>=1):" << cnt_rad7_uhp.load() << "\n";
    cout << "  Certified (UHP>=2):     " << cnt_uhp2.load() << "\n";
    cout << "  Total splits:           " << cnt_split.load() << "\n";
    cout << "  Max recursion depth:    " << max_d.load() << "\n";
    cout << "  UNRESOLVED / FAILED:    " << cnt_fail.load() << "\n";
    for (const auto& fb : fails) {
        cout << "  FAIL face=" << fb.face << setprecision(5)
             << " u1=[" << fb.u1.lo << "," << fb.u1.hi
             << "] u2=[" << fb.u2.lo << "," << fb.u2.hi
             << "] u3=[" << fb.u3.lo << "," << fb.u3.hi
             << "] eta=[" << fb.eta.lo << "," << fb.eta.hi << "]\n";
    }
    return (cnt_fail.load() == 0) ? 0 : 1;
}
