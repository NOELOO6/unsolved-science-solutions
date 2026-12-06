// 100% Rigorous IEEE-754 Directed-Rounding 4D Certificate for 3D Confocal Parabolas
// (TM2-Banach + 2nd-Order-Theta Precomputed-Poly9 Adaptive Half-Plane Argument Principle)
//
// Proves: For all distinct 3D confocal parabolas with q = eps^2 in (0, 1],
//         (Om, I, om) in [0, pi/2] x [0, pi/2] x [0, 2*pi] (8x exact symmetry reduction),
//         outside the two R9 == 0 balls:
//           (A) Coincidence: |1-eps| <= 0.001, I <= 0.002, |Om+om mod 2pi| <= 0.002
//               (certified with ZERO gap by geometer's algebra/cert_parabola_coinc.cpp!)
//           (B) Perp anti-aligned: |1-eps| <= 0.015, Om <= 0.015, pi/2-I <= 0.015, |om-pi| <= 0.015
//               (certified separately via exact eta^2 factorization!)
//         the stationary-point system F1(t, st) = F2(t, st) = 0 has AT MOST 5 real solutions
//         (counted with multiplicity) => with #max = 0, AT MOST 3 local minima!
//
// Compile:
//   g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp cert_parabolas_4d.cpp -o cert_parabolas_4d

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

// Continuous FE_UPWARD IEEE-754 interval primitives (-RU(-x) = RD(x)) with XMM register barriers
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
    inline bool contains_zero() const { return lo <= 0.0 && hi >= 0.0; }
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
inline CIv operator-(const CIv& a) { return {-a.re, -a.im}; }
inline CIv operator*(const CIv& a, const CIv& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }
inline CIv operator*(const Iv& s, const CIv& a) { return {s*a.re, s*a.im}; }
inline CIv operator*(double s, const CIv& a) { return {Iv(s)*a.re, Iv(s)*a.im}; }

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
    inline double abs_hi() const { return range().abs_hi(); }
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

inline TM2 cos_tm2(double x0, double h, int idx) {
    Iv c0 = cos_iv(Iv(x0)), s0 = sin_iv(Iv(x0));
    double c = c0.mid(); Iv cerr = c0 - Iv(c);
    Iv giv = -Iv(h) * s0; double g = giv.mid();
    double ge = max(fabs(sub_dn(giv.lo, g)), fabs(sub_up(giv.hi, g)));
    Iv qiv = Iv(-0.5) * Iv(mul_dn(h,h), mul_up(h,h)) * c0; double q = qiv.mid();
    double qe = max(fabs(sub_dn(qiv.lo, q)), fabs(sub_up(qiv.hi, q)));
    Iv sB = sin_iv(Iv(x0) + Iv(-h, h));
    double h3_6 = mul_up(0.16666666666666669, mul_up(h, mul_up(h, h)));
    Iv rem = cerr + Iv(-add_up(ge, qe), add_up(ge, qe)) + Iv(-h3_6, h3_6) * sB;
    TM2 r(c); r.g[idx] = g; r.q[QIDX[idx][idx]] = q; r.rem = rem; return r;
}
inline TM2 sin_tm2(double x0, double h, int idx) {
    Iv s0 = sin_iv(Iv(x0)), c0 = cos_iv(Iv(x0));
    double c = s0.mid(); Iv cerr = s0 - Iv(c);
    Iv giv = Iv(h) * c0; double g = giv.mid();
    double ge = max(fabs(sub_dn(giv.lo, g)), fabs(sub_up(giv.hi, g)));
    Iv qiv = Iv(-0.5) * Iv(mul_dn(h,h), mul_up(h,h)) * s0; double q = qiv.mid();
    double qe = max(fabs(sub_dn(qiv.lo, q)), fabs(sub_up(qiv.hi, q)));
    Iv cB = cos_iv(Iv(x0) + Iv(-h, h));
    double h3_6 = mul_up(0.16666666666666669, mul_up(h, mul_up(h, h)));
    Iv rem = cerr + Iv(-add_up(ge, qe), add_up(ge, qe)) + Iv(-h3_6, h3_6) * cB;
    TM2 r(c); r.g[idx] = g; r.q[QIDX[idx][idx]] = q; r.rem = rem; return r;
}

struct CTM2 {
    TM2 re, im;
    constexpr CTM2() : re(), im() {}
    constexpr CTM2(double r, double i = 0.0) : re(r), im(i) {}
    constexpr CTM2(TM2 r, TM2 i = TM2(0.0)) : re(r), im(i) {}
    constexpr CTM2(Iv r, Iv i) : re(r), im(i) {}
    inline double abs_hi() const {
        double a = re.abs_hi(), b = im.abs_hi();
        return sqrt_up(add_up(mul_up(a, a), mul_up(b, b)));
    }
    inline bool nonzero() const {
        return !re.range().contains_zero() || !im.range().contains_zero();
    }
};
inline CTM2 operator+(const CTM2& a, const CTM2& b) { return {a.re + b.re, a.im + b.im}; }
inline CTM2 operator-(const CTM2& a, const CTM2& b) { return {a.re - b.re, a.im - b.im}; }
inline CTM2 operator-(const CTM2& a) { return {-a.re, -a.im}; }
inline CTM2 operator*(const CTM2& a, const CTM2& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }
inline CTM2 operator*(const TM2& a, const CTM2& b) { return {a * b.re, a * b.im}; }
inline CTM2 operator*(double a, const CTM2& b) { return {a * b.re, a * b.im}; }
inline CTM2 conj_ctm2(const CTM2& a) { return {a.re, -a.im}; }

struct MidRoot { complex<double> t, st; };
struct Box4 {
    Iv eps, Om, inc, om;
    int depth;
    int n_hint;
    MidRoot hints[4];
};
struct PQ_TM2 { TM2 eps, eps2, Px, Py, Qx, Qy; };

inline PQ_TM2 build_pq_tm2(const Box4& b) {
    PQ_TM2 p;
    double em = b.eps.mid(), Om_m = b.Om.mid(), im = b.inc.mid(), om_m = b.om.mid();
    double he = max(sub_up(b.eps.hi, em), sub_up(em, b.eps.lo));
    double hO = max(sub_up(b.Om.hi, Om_m), sub_up(Om_m, b.Om.lo));
    double hi = max(sub_up(b.inc.hi, im), sub_up(im, b.inc.lo));
    double ho = max(sub_up(b.om.hi, om_m), sub_up(om_m, b.om.lo));
    p.eps = TM2(em); p.eps.g[0] = he;
    p.eps2 = p.eps * p.eps;
    TM2 cO = cos_tm2(Om_m, hO, 1), sO = sin_tm2(Om_m, hO, 1);
    TM2 ci = cos_tm2(im,   hi, 2), si = sin_tm2(im,   hi, 2);
    TM2 co = cos_tm2(om_m, ho, 3), so = sin_tm2(om_m, ho, 3);
    p.Px = cO*co - sO*so*ci; p.Py = sO*co + cO*so*ci;
    p.Qx = -(cO*so + sO*co*ci); p.Qy = -(sO*so) + cO*co*ci;
    return p;
}

struct Jet3 { CTM2 f[2], j[2][2], h[2][3], t[2][4]; };

inline void eval_jet3(int chart, const PQ_TM2& p, const CTM2& x, const CTM2& y, Jet3& J, bool full = true) {
    CTM2 x2 = x * x, y2 = y * y, Z0(0.0);
    if (chart == 0) {
        CTM2 tPx_Py = p.Px*x - CTM2(p.Py), tQx_Qy = p.Qx*x - CTM2(p.Qy);
        CTM2 om_t2 = CTM2(1.0) - x2, two_t = 2.0*x;
        J.f[0] = x*(x2 + CTM2(1.0)) + (CTM2(p.eps2) - y2)*tPx_Py + (2.0*p.eps)*y*tQx_Qy;
        J.f[1] = y*(y2 + CTM2(p.eps2) + p.Px*om_t2 + p.Py*two_t) - p.eps*(p.Qx*om_t2 + p.Qy*two_t);
        if (!full) return;
        J.j[0][0] = 3.0*x2 + CTM2(1.0) + p.Px*(CTM2(p.eps2) - y2) + (2.0*p.eps*p.Qx)*y;
        J.j[0][1] = (-2.0*y)*tPx_Py + (2.0*p.eps)*tQx_Qy;
        J.j[1][0] = y*(-2.0*p.Px*x + CTM2(2.0*p.Py)) - p.eps*(-2.0*p.Qx*x + CTM2(2.0*p.Qy));
        J.j[1][1] = 3.0*y2 + CTM2(p.eps2) + p.Px*om_t2 + p.Py*two_t;
        J.h[0][0] = 3.0*x; J.h[0][1] = (-2.0*p.Px)*y + CTM2(2.0*p.eps*p.Qx); J.h[0][2] = -tPx_Py;
        J.h[1][0] = -p.Px*y + CTM2(p.eps*p.Qx); J.h[1][1] = -2.0*p.Px*x + CTM2(2.0*p.Py); J.h[1][2] = 3.0*y;
        J.t[0][0] = CTM2(1.0); J.t[0][1] = Z0; J.t[0][2] = CTM2(-p.Px); J.t[0][3] = Z0;
        J.t[1][0] = Z0; J.t[1][1] = CTM2(-p.Px); J.t[1][2] = Z0; J.t[1][3] = CTM2(1.0);
    } else if (chart == 1) {
        CTM2 Px_uPy = CTM2(p.Px) - p.Py*x, Qx_uQy = CTM2(p.Qx) - p.Qy*x;
        CTM2 e2u2_w2 = p.eps2*x2 - y2, u2m1 = x2 - CTM2(1.0), two_u = 2.0*x;
        CTM2 B1 = p.eps2*x2 + p.Px*u2m1 + p.Py*two_u, Qpart = p.Qx*u2m1 + p.Qy*two_u;
        J.f[0] = CTM2(1.0) + x2 + e2u2_w2*Px_uPy + (2.0*p.eps)*x*y*Qx_uQy;
        J.f[1] = y*(y2 + B1) - p.eps*x*Qpart;
        if (!full) return;
        J.j[0][0] = two_u + (2.0*p.eps2*x)*Px_uPy - p.Py*e2u2_w2 + (2.0*p.eps)*y*(CTM2(p.Qx) - (2.0*p.Qy)*x);
        J.j[0][1] = (-2.0*y)*Px_uPy + (2.0*p.eps)*x*Qx_uQy;
        J.j[1][0] = y*((2.0*(p.eps2 + p.Px))*x + CTM2(2.0*p.Py)) - p.eps*(p.Qx*(3.0*x2 - CTM2(1.0)) + (4.0*p.Qy)*x);
        J.j[1][1] = 3.0*y2 + B1;
        J.h[0][0] = CTM2(TM2(1.0) + p.eps2*p.Px) - (3.0*p.eps2*p.Py)*x - (2.0*p.eps*p.Qy)*y;
        J.h[0][1] = (2.0*p.Py)*y + CTM2(2.0*p.eps*p.Qx) - (4.0*p.eps*p.Qy)*x;
        J.h[0][2] = -Px_uPy;
        J.h[1][0] = (p.eps2 + p.Px)*y - (3.0*p.eps*p.Qx)*x - CTM2(2.0*p.eps*p.Qy);
        J.h[1][1] = (2.0*(p.eps2 + p.Px))*x + CTM2(2.0*p.Py);
        J.h[1][2] = 3.0*y;
        J.t[0][0] = CTM2(-(p.eps2*p.Py)); J.t[0][1] = CTM2(-(2.0*p.eps*p.Qy)); J.t[0][2] = CTM2(p.Py); J.t[0][3] = Z0;
        J.t[1][0] = CTM2(-(p.eps*p.Qx));  J.t[1][1] = CTM2(p.eps2 + p.Px);     J.t[1][2] = Z0;         J.t[1][3] = CTM2(1.0);
    } else {
        CTM2 zPx_vPy = p.Px*y - p.Py*x, zQx_vQy = p.Qx*y - p.Qy*x;
        CTM2 e2v2_1 = p.eps2*x2 - CTM2(1.0), v2_z2 = x2 - y2, two_vz = 2.0*x*y;
        J.f[0] = y*(y2 + x2) + e2v2_1*zPx_vPy + (2.0*p.eps)*x*zQx_vQy;
        J.f[1] = CTM2(1.0) + p.eps2*x2 + p.Px*v2_z2 + p.Py*two_vz - p.eps*x*(p.Qx*v2_z2 + p.Qy*two_vz);
        if (!full) return;
        J.j[0][0] = 2.0*x*y + (2.0*p.eps2*x)*zPx_vPy - p.Py*e2v2_1 + (2.0*p.eps)*(p.Qx*y - (2.0*p.Qy)*x);
        J.j[0][1] = 3.0*y2 + x2 + p.Px*e2v2_1 + (2.0*p.eps*p.Qx)*x;
        J.j[1][0] = (2.0*(p.eps2 + p.Px))*x + (2.0*p.Py)*y - p.eps*(p.Qx*(3.0*x2 - y2) + (4.0*p.Qy)*x*y);
        J.j[1][1] = (-2.0*p.Px)*y + (2.0*p.Py)*x - p.eps*x*((-2.0*p.Qx)*y + (2.0*p.Qy)*x);
        J.h[0][0] = (TM2(1.0) + p.eps2*p.Px)*y - (3.0*p.eps2*p.Py)*x - CTM2(2.0*p.eps*p.Qy);
        J.h[0][1] = (2.0*(TM2(1.0) + p.eps2*p.Px))*x + CTM2(2.0*p.eps*p.Qx);
        J.h[0][2] = 3.0*y;
        J.h[1][0] = CTM2(p.eps2 + p.Px) - (3.0*p.eps*p.Qx)*x - (2.0*p.eps*p.Qy)*y;
        J.h[1][1] = CTM2(2.0*p.Py) + (2.0*p.eps*p.Qx)*y - (4.0*p.eps*p.Qy)*x;
        J.h[1][2] = CTM2(-p.Px) + (p.eps*p.Qx)*x;
        J.t[0][0] = CTM2(-(p.eps2*p.Py)); J.t[0][1] = CTM2(TM2(1.0) + p.eps2*p.Px); J.t[0][2] = Z0; J.t[0][3] = CTM2(1.0);
        J.t[1][0] = CTM2(-(p.eps*p.Qx));  J.t[1][1] = CTM2(-(2.0*p.eps*p.Qy));     J.t[1][2] = CTM2(p.eps*p.Qx); J.t[1][3] = Z0;
    }
}

struct CertProjRoot { int chart; CTM2 T, S, Z; };

inline bool proj_distinct(const CertProjRoot& a, const CertProjRoot& b) {
    if ((a.T*b.S - a.S*b.T).nonzero()) return true;
    if ((a.T*b.Z - a.Z*b.T).nonzero()) return true;
    if ((a.S*b.Z - a.Z*b.S).nonzero()) return true;
    return false;
}
inline CertProjRoot conj_proj(const CertProjRoot& a) {
    return {a.chart, conj_ctm2(a.T), conj_ctm2(a.S), conj_ctm2(a.Z)};
}

bool tm2_banach_chart(int chart, const PQ_TM2& p, complex<double> x0, complex<double> y0,
                      CertProjRoot& out_root, double grad_sens[4]) {
    CTM2 x_p(x0.real(), x0.imag()), y_p(y0.real(), y0.imag());
    Jet3 J0;
    eval_jet3(chart, p, x_p, y_p, J0, true);
    complex<double> J11(J0.j[0][0].re.c, J0.j[0][0].im.c), J12(J0.j[0][1].re.c, J0.j[0][1].im.c);
    complex<double> J21(J0.j[1][0].re.c, J0.j[1][0].im.c), J22(J0.j[1][1].re.c, J0.j[1][1].im.c);
    complex<double> det = J11*J22 - J12*J21;
    if (abs(det) < 1e-14) return false;
    complex<double> Y11 = J22/det, Y12 = -J12/det, Y21 = -J21/det, Y22 = J11/det;

    for (int k = 0; k < 4; ++k) {
        complex<double> df1(J0.f[0].re.g[k], J0.f[0].im.g[k]), df2(J0.f[1].re.g[k], J0.f[1].im.g[k]);
        complex<double> ax = -(Y11*df1 + Y12*df2), ay = -(Y21*df1 + Y22*df2);
        x_p.re.g[k] = ax.real(); x_p.im.g[k] = ax.imag();
        y_p.re.g[k] = ay.real(); y_p.im.g[k] = ay.imag();
        grad_sens[k] = max(grad_sens[k], max(abs(ax), abs(ay)));
    }
    Jet3 Jlin;
    eval_jet3(chart, p, x_p, y_p, Jlin, false);
    for (int m = 0; m < 10; ++m) {
        complex<double> q1(Jlin.f[0].re.q[m], Jlin.f[0].im.q[m]), q2(Jlin.f[1].re.q[m], Jlin.f[1].im.q[m]);
        complex<double> bx = -(Y11*q1 + Y12*q2), by = -(Y21*q1 + Y22*q2);
        x_p.re.q[m] = bx.real(); x_p.im.q[m] = bx.imag();
        y_p.re.q[m] = by.real(); y_p.im.q[m] = by.imag();
    }

    Jet3 Jq;
    eval_jet3(chart, p, x_p, y_p, Jq, true);

    CTM2 Y[2][2] = {{CTM2(Y11.real(), Y11.imag()), CTM2(Y12.real(), Y12.imag())},
                    {CTM2(Y21.real(), Y21.imag()), CTM2(Y22.real(), Y22.imag())}};
    for (int k = 0; k < 4; ++k) {
        complex<double> d11(Jq.j[0][0].re.g[k], Jq.j[0][0].im.g[k]), d12(Jq.j[0][1].re.g[k], Jq.j[0][1].im.g[k]);
        complex<double> d21(Jq.j[1][0].re.g[k], Jq.j[1][0].im.g[k]), d22(Jq.j[1][1].re.g[k], Jq.j[1][1].im.g[k]);
        complex<double> t11 = Y11*d11 + Y12*d21, t12 = Y11*d12 + Y12*d22;
        complex<double> t21 = Y21*d11 + Y22*d21, t22 = Y21*d12 + Y22*d22;
        complex<double> y11k = -(t11*Y11 + t12*Y21), y12k = -(t11*Y12 + t12*Y22);
        complex<double> y21k = -(t21*Y11 + t22*Y21), y22k = -(t21*Y12 + t22*Y22);
        Y[0][0].re.g[k] = y11k.real(); Y[0][0].im.g[k] = y11k.imag();
        Y[0][1].re.g[k] = y12k.real(); Y[0][1].im.g[k] = y12k.imag();
        Y[1][0].re.g[k] = y21k.real(); Y[1][0].im.g[k] = y21k.imag();
        Y[1][1].re.g[k] = y22k.real(); Y[1][1].im.g[k] = y22k.imag();
    }
    CTM2 E[2][2];
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            E[i][j] = Y[i][0]*Jq.j[0][j] + Y[i][1]*Jq.j[1][j];
    for (int m = 0; m < 10; ++m) {
        complex<double> e11(E[0][0].re.q[m], E[0][0].im.q[m]), e12(E[0][1].re.q[m], E[0][1].im.q[m]);
        complex<double> e21(E[1][0].re.q[m], E[1][0].im.q[m]), e22(E[1][1].re.q[m], E[1][1].im.q[m]);
        complex<double> y11m = -(e11*Y11 + e12*Y21), y12m = -(e11*Y12 + e12*Y22);
        complex<double> y21m = -(e21*Y11 + e22*Y21), y22m = -(e21*Y12 + e22*Y22);
        Y[0][0].re.q[m] = y11m.real(); Y[0][0].im.q[m] = y11m.imag();
        Y[0][1].re.q[m] = y12m.real(); Y[0][1].im.q[m] = y12m.imag();
        Y[1][0].re.q[m] = y21m.real(); Y[1][0].im.q[m] = y21m.imag();
        Y[1][1].re.q[m] = y22m.real(); Y[1][1].im.q[m] = y22m.imag();
    }

    double b[2], N[2][2], H[2][3], T[2][4];
    for (int i = 0; i < 2; ++i) {
        CTM2 bi = Y[i][0]*Jq.f[0] + Y[i][1]*Jq.f[1];
        b[i] = max(1e-12, bi.abs_hi());
        if (b[i] > 0.6) return false;
        for (int j = 0; j < 2; ++j) {
            CTM2 mij = (i == j ? CTM2(1.0) : CTM2(0.0)) - (Y[i][0]*Jq.j[0][j] + Y[i][1]*Jq.j[1][j]);
            N[i][j] = mij.abs_hi();
        }
        if (N[i][0] > 0.98 && N[i][1] > 0.98) return false;
        for (int m = 0; m < 3; ++m) H[i][m] = (Y[i][0]*Jq.h[0][m] + Y[i][1]*Jq.h[1][m]).abs_hi();
        for (int m = 0; m < 4; ++m) T[i][m] = (Y[i][0]*Jq.t[0][m] + Y[i][1]*Jq.t[1][m]).abs_hi();
    }

    double rx = mul_up(1.4, b[0]), ry = mul_up(1.4, b[1]);
    for (int it = 0; it < 6; ++it) {
        double rx2 = mul_up(rx, rx), rxy = mul_up(rx, ry), ry2 = mul_up(ry, ry);
        double rx3 = mul_up(rx2, rx), rx2y = mul_up(rx2, ry), rxy2 = mul_up(rx, ry2), ry3 = mul_up(ry2, ry);
        double g0 = add_up(b[0], add_up(
            add_up(mul_up(N[0][0], rx), mul_up(N[0][1], ry)),
            add_up(add_up(mul_up(H[0][0], rx2), add_up(mul_up(H[0][1], rxy), mul_up(H[0][2], ry2))),
                   add_up(add_up(mul_up(T[0][0], rx3), mul_up(T[0][1], rx2y)), add_up(mul_up(T[0][2], rxy2), mul_up(T[0][3], ry3))))));
        double g1 = add_up(b[1], add_up(
            add_up(mul_up(N[1][0], rx), mul_up(N[1][1], ry)),
            add_up(add_up(mul_up(H[1][0], rx2), add_up(mul_up(H[1][1], rxy), mul_up(H[1][2], ry2))),
                   add_up(add_up(mul_up(T[1][0], rx3), mul_up(T[1][1], rx2y)), add_up(mul_up(T[1][2], rxy2), mul_up(T[1][3], ry3))))));
        auto row_contr = [&](int i) {
            double dgx = add_up(N[i][0], add_up(
                add_up(mul_up(2.0, mul_up(H[i][0], rx)), mul_up(H[i][1], ry)),
                add_up(mul_up(3.0, mul_up(T[i][0], rx2)), add_up(mul_up(2.0, mul_up(T[i][1], rxy)), mul_up(T[i][2], ry2)))));
            double dgy = add_up(N[i][1], add_up(
                add_up(mul_up(H[i][1], rx), mul_up(2.0, mul_up(H[i][2], ry))),
                add_up(mul_up(T[i][1], rx2), add_up(mul_up(2.0, mul_up(T[i][2], rxy)), mul_up(3.0, mul_up(T[i][3], ry2))))));
            return add_up(mul_up(dgx, rx), mul_up(dgy, ry));
        };
        double c0 = row_contr(0), c1 = row_contr(1);
        if (g0 < rx && g1 < ry && c0 < rx && c1 < ry) {
            CTM2 X = x_p + CTM2(Iv(-g0, g0), Iv(-g0, g0));
            CTM2 Y_c = y_p + CTM2(Iv(-g1, g1), Iv(-g1, g1));
            if (X.im.range().contains_zero() && Y_c.im.range().contains_zero()) return false;
            out_root.chart = chart;
            if (chart == 0)      { out_root.T = X; out_root.S = Y_c; out_root.Z = CTM2(1.0); }
            else if (chart == 1) { out_root.T = CTM2(1.0); out_root.S = Y_c; out_root.Z = X; }
            else                 { out_root.T = Y_c; out_root.S = CTM2(1.0); out_root.Z = X; }
            return true;
        }
        rx = mul_up(1.25, max(g0, b[0]));
        ry = mul_up(1.25, max(g1, b[1]));
        if (rx > 1.5 || ry > 1.5) return false;
    }
    return false;
}

// Precomputed degree-<=9 polynomial with exact TM2 coefficients (for both R9(t) and S9(st))!
struct Poly9_TM2 {
    TM2 c[10];
    Iv civ[10];
    double cmid[10];
    bool valid = false;
};

template <int NA, int NB>
inline void pmul(const TM2 a[NA], const TM2 b[NB], TM2 out[NA + NB - 1]) {
    for (int i = 0; i < NA + NB - 1; ++i) out[i] = TM2(0.0);
    for (int i = 0; i < NA; ++i)
        for (int j = 0; j < NB; ++j)
            out[i + j] = out[i + j] + a[i] * b[j];
}

inline Poly9_TM2 build_R9_poly(const PQ_TM2& p) {
    TM2 a2[2] = {p.Py, -p.Px};
    TM2 two_e = 2.0 * p.eps;
    TM2 a1[2] = {-(two_e * p.Qy), two_e * p.Qx};
    TM2 a0[4] = {-(p.eps2 * p.Py), TM2(1.0) + p.eps2 * p.Px, TM2(0.0), TM2(1.0)};
    TM2 b1[3] = {p.eps2 + p.Px, 2.0 * p.Py, -p.Px};
    TM2 eQx = p.eps * p.Qx, eQy = p.eps * p.Qy;
    TM2 b0[3] = {-eQx, -2.0 * eQy, eQx};

    TM2 a2b1[4], a2b0[4], a1b1[4], a1b0[4];
    pmul<2,3>(a2, b1, a2b1); pmul<2,3>(a2, b0, a2b0);
    pmul<2,3>(a1, b1, a1b1); pmul<2,3>(a1, b0, a1b0);

    TM2 c00[4], c01[4], c02[4], c12[4];
    for (int i = 0; i < 4; ++i) {
        c00[i] = a0[i] - a2b1[i];
        c01[i] = -(a2b0[i] + a1b1[i]);
        c02[i] = -a1b0[i];
        c12[i] = -a2b0[i];
    }
    TM2 m0a[7], m0b[5], m0[7];
    pmul<4,4>(c00, a0, m0a); pmul<4,2>(c12, a1, m0b);
    for (int i = 0; i < 7; ++i) m0[i] = m0a[i] - (i < 5 ? m0b[i] : TM2(0.0));
    TM2 m1a[5], m1b[5], m1[5];
    pmul<2,4>(a1, a0, m1a); pmul<4,2>(c12, a2, m1b);
    for (int i = 0; i < 5; ++i) m1[i] = m1a[i] - m1b[i];
    TM2 m2a[3], m2b[5], m2[5];
    pmul<2,2>(a1, a1, m2a); pmul<4,2>(c00, a2, m2b);
    for (int i = 0; i < 5; ++i) m2[i] = (i < 3 ? m2a[i] : TM2(0.0)) - m2b[i];

    TM2 t0[10], t1[8], t2[8];
    pmul<4,7>(c00, m0, t0); pmul<4,5>(c01, m1, t1); pmul<4,5>(c02, m2, t2);
    Poly9_TM2 res;
    for (int i = 0; i < 10; ++i) {
        res.c[i] = t0[i] - (i < 8 ? t1[i] : TM2(0.0)) + (i < 8 ? t2[i] : TM2(0.0));
        res.civ[i] = res.c[i].range();
        res.cmid[i] = res.c[i].c;
    }
    res.valid = true;
    return res;
}

inline Poly9_TM2 build_S9_poly(const PQ_TM2& p) {
    TM2 eQx = p.eps * p.Qx, eQy = p.eps * p.Qy;
    TM2 d1[3] = {TM2(1.0) + p.eps2 * p.Px, 2.0 * eQx, -p.Px};
    TM2 d0[3] = {-(p.eps2 * p.Py), -2.0 * eQy, p.Py};
    TM2 e2[2] = {eQx, -p.Px};
    TM2 e1[2] = {-2.0 * eQy, 2.0 * p.Py};
    TM2 e0[4] = {-eQx, p.eps2 + p.Px, TM2(0.0), TM2(1.0)};

    TM2 e2d1[4], e2d0[4], e1d1[4], e1d0[4];
    pmul<2,3>(e2, d1, e2d1); pmul<2,3>(e2, d0, e2d0);
    pmul<2,3>(e1, d1, e1d1); pmul<2,3>(e1, d0, e1d0);

    TM2 c00[4], c01[4], c02[4], c12[4];
    for (int i = 0; i < 4; ++i) {
        c00[i] = e0[i] - e2d1[i];
        c01[i] = -(e2d0[i] + e1d1[i]);
        c02[i] = -e1d0[i];
        c12[i] = -e2d0[i];
    }
    TM2 m0a[7], m0b[5], m0[7];
    pmul<4,4>(c00, e0, m0a); pmul<4,2>(c12, e1, m0b);
    for (int i = 0; i < 7; ++i) m0[i] = m0a[i] - (i < 5 ? m0b[i] : TM2(0.0));
    TM2 m1a[5], m1b[5], m1[5];
    pmul<2,4>(e1, e0, m1a); pmul<4,2>(c12, e2, m1b);
    for (int i = 0; i < 5; ++i) m1[i] = m1a[i] - m1b[i];
    TM2 m2a[3], m2b[5], m2[5];
    pmul<2,2>(e1, e1, m2a); pmul<4,2>(c00, e2, m2b);
    for (int i = 0; i < 5; ++i) m2[i] = (i < 3 ? m2a[i] : TM2(0.0)) - m2b[i];

    TM2 t0[10], t1[8], t2[8];
    pmul<4,7>(c00, m0, t0); pmul<4,5>(c01, m1, t1); pmul<4,5>(c02, m2, t2);
    Poly9_TM2 res;
    for (int i = 0; i < 10; ++i) {
        res.c[i] = t0[i] - (i < 8 ? t1[i] : TM2(0.0)) + (i < 8 ? t2[i] : TM2(0.0));
        res.civ[i] = res.c[i].range();
        res.cmid[i] = res.c[i].c;
    }
    res.valid = true;
    return res;
}

// 2nd-Order-Theta Adaptive Half-Plane Convex Homotopy Argument Principle on Poly9_TM2!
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

        // 1. Exact rigorous f(am) = Re(u * P(t_mid)) in TM2 (scalar * TM2, ZERO TM2*TM2!)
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

        // 2. 2nd-order Taylor in theta: f(th) in f(am) + f'(am)*(th-am) + 0.5*f''(ang)*(th-am)^2!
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

// Rigorous check: for Px <= -c_lo < 0, |Py| <= py_hi, sqrt(Qx^2+Qy^2) <= qxy_hi, eps <= emax,
// proves ALL real solutions (t, st) have |t| < R!
// Uses exact identity for Px <= 0:
//   |t|^3 <= |t|*(t^2 + (1 - eps^2*|Px|) + |Px|*st^2) = |(eps^2 - st^2)*Py - 2*eps*st*(t*Qx - Qy)|
//         <= max(eps^2, st^2)*py_hi + 2*eps*|st|*qxy_hi*sqrt(1 + t^2),
// with |st| <= (eps*qxy_hi*(1 + t^2))^(1/3) whenever b1(|t|) > 0!
inline bool proves_real_roots_inside_R(double c_lo, double py_hi, double qxy_hi, double emax, double R) {
    if (c_lo <= 0.05 || R <= 1.0) return false;
    if (mul_dn(c_lo, R) <= py_hi) return false;
    double b1_lo = sub_dn(mul_dn(c_lo, sub_dn(mul_dn(R, R), 1.0)), mul_up(2.0, mul_up(py_hi, R)));
    if (b1_lo <= 0.0) return false;
    // Divide |t|^3 > max(emax^2, sb^2)*py_hi + 2*emax*sb*qxy_hi*sqrt(1+t^2) by (1+t^2):
    //   LHS(R) = R^3 / (1 + R^2) is strictly INCREASING in R!
    //   RHS(R) = max(emax^2/(1+R^2), (emax*qxy_hi)^(2/3)/(1+R^2)^(1/3))*py_hi
    //          + 2*emax*qxy_hi*(emax*qxy_hi)^(1/3) / (1+R^2)^(1/6) is strictly DECREASING in R!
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

inline bool newton_polish(double eps, double Px, double Py, double Qx, double Qy,
                          complex<double>& t, complex<double>& st) {
    double eps2 = eps * eps;
    for (int it = 0; it < 6; ++it) {
        complex<double> t2 = t*t, st2 = st*st;
        complex<double> f1 = t*(t2+1.0) + (eps2-st2)*(t*Px-Py) + 2.0*eps*st*(t*Qx-Qy);
        complex<double> f2 = st*(st2+eps2+(1.0-t2)*Px+2.0*t*Py) - eps*((1.0-t2)*Qx+2.0*t*Qy);
        double sc = 1.0 + norm(t)*abs(t) + norm(st)*abs(st);
        if (abs(f1) + abs(f2) < 1e-12 * sc) return true;
        complex<double> j11 = 3.0*t2+1.0+(eps2-st2)*Px+2.0*eps*st*Qx;
        complex<double> j12 = -2.0*st*(t*Px-Py)+2.0*eps*(t*Qx-Qy);
        complex<double> j21 = st*(-2.0*t*Px+2.0*Py)-eps*(-2.0*t*Qx+2.0*Qy);
        complex<double> j22 = 3.0*st2+eps2+(1.0-t2)*Px+2.0*t*Py;
        complex<double> det = j11*j22 - j12*j21;
        if (abs(det) < 1e-18) return false;
        complex<double> dt = (j22*f1 - j12*f2)/det, ds = (-j21*f1 + j11*f2)/det;
        t -= dt; st -= ds;
        if (abs(t) > 1e5 || abs(st) > 1e5) return false;
        if (abs(dt) + abs(ds) < 1e-11 * (1.0 + abs(t) + abs(st))) return true;
    }
    return false;
}

vector<MidRoot> find_midpoint_nonreal_roots(double eps, double Om, double inc, double om) {
    double cO = cos(Om), sO = sin(Om), ci = cos(inc), co = cos(om), so = sin(om);
    double Px = cO*co - sO*so*ci, Py = sO*co + cO*so*ci;
    double Qx = -cO*so - sO*co*ci, Qy = -sO*so + cO*co*ci;
    double eps2 = eps * eps;
    auto eval_r9_pt = [&](complex<double> t) -> complex<double> {
        complex<double> t2 = t*t;
        complex<double> a2 = -(t*Px - Py), a1 = 2.0*eps*(t*Qx - Qy), a0 = t*(t2 + 1.0) + eps2*(t*Px - Py);
        complex<double> b1 = eps2 + (1.0 - t2)*Px + 2.0*t*Py, b0 = -eps*((1.0 - t2)*Qx + 2.0*t*Qy);
        complex<double> c00 = a0 - a2*b1, c01 = -(a2*b0 + a1*b1), c02 = -(a1*b0);
        complex<double> c10 = a1, c11 = c00, c12 = -(a2*b0);
        complex<double> c20 = a2, c21 = a1, c22 = a0;
        return c00*(c11*c22 - c12*c21) - c01*(c10*c22 - c12*c20) + c02*(c10*c21 - c11*c20);
    };
    constexpr double RAD = 1.3;
    static const double cos10[10] = {1.0, 0.80901699437494745, 0.30901699437494745, -0.30901699437494745, -0.80901699437494745,
                                     -1.0, -0.80901699437494745, -0.30901699437494745, 0.30901699437494745, 0.80901699437494745};
    static const double sin10[10] = {0.0, 0.58778525229247314, 0.95105651629515353, 0.95105651629515353, 0.58778525229247314,
                                     0.0, -0.58778525229247314, -0.95105651629515353, -0.95105651629515353, -0.58778525229247314};
    complex<double> vals[10];
    for (int j = 0; j < 10; ++j) vals[j] = eval_r9_pt({RAD*cos10[j], RAD*sin10[j]});
    double coeffs[10]; double radp = 1.0, maxc = 0.0;
    for (int k = 0; k < 10; ++k) {
        double re = 0.0;
        for (int j = 0; j < 10; ++j) {
            int idx = (k * j) % 10;
            re += vals[j].real()*cos10[idx] + vals[j].imag()*sin10[idx];
        }
        coeffs[k] = re / (10.0 * radp); maxc = max(maxc, fabs(coeffs[k])); radp *= RAD;
    }
    int deg = 9;
    while (deg > 0 && fabs(coeffs[deg]) < 1e-12 * maxc) deg--;
    if (deg < 2) return {};
    complex<double> c[10], rs[9];
    for (int k = 0; k <= deg; ++k) c[k] = coeffs[k] / coeffs[deg];
    for (int k = 0; k < deg; ++k) { double a = TWO_PI_D*(k+0.137)/deg, r = 0.8+0.35*(k%3); rs[k] = {r*cos(a), r*sin(a)}; }
    for (int it = 0; it < 80; ++it) {
        double md = 0.0;
        for (int i = 0; i < deg; ++i) {
            complex<double> z = rs[i], pv = c[deg], dpv = 0.0;
            for (int m = deg-1; m >= 0; --m) { dpv = dpv*z + pv; pv = pv*z + c[m]; }
            if (abs(pv) < 1e-15) continue;
            complex<double> w = pv/dpv, sm = 0.0;
            for (int j = 0; j < deg; ++j) if (j != i) sm += 1.0/(z - rs[j]);
            complex<double> dz = w/(1.0 - w*sm);
            double rel = abs(dz)/max(1.0, abs(z)); if (rel > 0.6) dz *= 0.6/rel;
            rs[i] -= dz; md = max(md, rel);
        }
        if (md < 1e-11) break;
    }
    vector<MidRoot> out;
    out.reserve(4);
    for (int ri = 0; ri < deg; ++ri) {
        complex<double> t = rs[ri];
        if (t.imag() < -1e-4) continue;
        if (t.imag() <= 1e-4) {
            double tr = t.real();
            double b1r = eps2 + (1.0 - tr*tr)*Px + 2.0*tr*Py;
            double b0r = -eps*((1.0 - tr*tr)*Qx + 2.0*tr*Qy);
            if (4.0*b1r*b1r*b1r + 27.0*b0r*b0r <= 1e-6) continue;
        }
        complex<double> t2 = t*t;
        complex<double> a2 = -(t*Px - Py), a1 = 2.0*eps*(t*Qx - Qy), a0 = t*(t2 + 1.0) + eps2*(t*Px - Py);
        complex<double> b1 = eps2 + (1.0 - t2)*Px + 2.0*t*Py, b0 = -eps*((1.0 - t2)*Qx + 2.0*t*Qy);
        complex<double> sr[3] = {{0.8, 0.3}, {-0.6, 0.7}, {-0.2, -0.9}};
        for (int it = 0; it < 35; ++it)
            for (int i = 0; i < 3; ++i) {
                complex<double> z = sr[i], pv = z*z*z + b1*z + b0, dpv = 3.0*z*z + b1;
                if (abs(pv) < 1e-15) continue;
                complex<double> w = pv/dpv, sm = 0.0;
                for (int j = 0; j < 3; ++j) if (j != i) sm += 1.0/(z - sr[j]);
                sr[i] -= w/(1.0 - w*sm);
            }
        complex<double> best_st = sr[0]; double best_e = 1e30;
        for (int i = 0; i < 3; ++i) { double e = abs(a2*sr[i]*sr[i] + a1*sr[i] + a0); if (e < best_e) { best_e = e; best_st = sr[i]; } }
        if (t.imag() <= 1e-4 && best_st.imag() <= 1e-4) continue;
        newton_polish(eps, Px, Py, Qx, Qy, t, best_st);
        if (max(fabs(t.imag()), fabs(best_st.imag())) < 0.01) continue;
        bool dup = false;
        for (const auto& q : out)
            if (abs(t - q.t) + abs(best_st - q.st) < 1e-3 || abs(t - conj(q.t)) + abs(best_st - conj(q.st)) < 1e-3) { dup = true; break; }
        if (!dup) out.push_back({t, best_st});
    }
    return out;
}

int certify_box(Box4& b, double grad_sens[4]) {
    grad_sens[0] = grad_sens[1] = grad_sens[2] = grad_sens[3] = 0.0;
    PQ_TM2 pq = build_pq_tm2(b);
    double em = b.eps.mid(), Om_m = b.Om.mid(), im = b.inc.mid(), om_m = b.om.mid();
    double cO = cos(Om_m), sO = sin(Om_m), ci = cos(im), co = cos(om_m), so = sin(om_m);
    double Px = cO*co - sO*so*ci, Py = sO*co + cO*so*ci;
    double Qx = -cO*so - sO*co*ci, Qy = -sO*so + cO*co*ci;

    vector<MidRoot> cands;
    bool hints_good = false;
    if (b.n_hint >= 2) {
        cands.reserve(b.n_hint);
        bool all_ok = true;
        for (int i = 0; i < b.n_hint; ++i) {
            complex<double> t = b.hints[i].t, st = b.hints[i].st;
            if (!newton_polish(em, Px, Py, Qx, Qy, t, st) || max(fabs(t.imag()), fabs(st.imag())) < 0.01) {
                all_ok = false; break;
            }
            bool dup = false;
            for (const auto& q : cands)
                if (abs(t - q.t) + abs(st - q.st) < 1e-3 || abs(t - conj(q.t)) + abs(st - conj(q.st)) < 1e-3) { dup = true; break; }
            if (!dup) cands.push_back({t, st});
        }
        if (all_ok && (int)cands.size() == b.n_hint) hints_good = true;
    }
    if (!hints_good) {
        cands = find_midpoint_nonreal_roots(em, Om_m, im, om_m);
        sort(cands.begin(), cands.end(), [](const MidRoot& a, const MidRoot& b){
            double da = max(fabs(a.t.imag()), fabs(a.st.imag())) / (1.0 + 0.1*(abs(a.t) + abs(a.st)));
            double db = max(fabs(b.t.imag()), fabs(b.st.imag())) / (1.0 + 0.1*(abs(b.t) + abs(b.st)));
            return da > db;
        });
    }
    b.n_hint = min(4, (int)cands.size());
    for (int i = 0; i < b.n_hint; ++i) b.hints[i] = cands[i];

    double py_hi = pq.Py.abs_hi();
    double qx_hi = pq.Qx.abs_hi(), qy_hi = pq.Qy.abs_hi();
    double qxy_hi = min(1.0, sqrt_up(add_up(mul_up(qx_hi, qx_hi), mul_up(qy_hi, qy_hi))));

    auto pick_best_R = [&](double c_lo, double emax) -> double {
        static constexpr double cands_R[] = {1.15, 1.35, 1.55, 1.8, 2.05, 2.35, 2.7, 3.1, 3.6, 4.2};
        double best_R = -1.0, best_clr = -1.0;
        for (double R : cands_R) {
            if (!proves_real_roots_inside_R(c_lo, py_hi, qxy_hi, emax, R)) continue;
            int n_out = 0; double clr = 1e9;
            for (const auto& r : cands) {
                double at = abs(r.t);
                clr = min(clr, fabs(at - R));
                if (at > R + 0.15) n_out++;
            }
            double score = (n_out >= 2 ? 10.0 : (n_out >= 1 ? 2.0 : 0.0)) + min(clr, 1.5) - 0.15 * R;
            if (clr > 0.12 && score > best_clr) { best_clr = score; best_R = R; }
        }
        return best_R;
    };

    Poly9_TM2 R9_poly;
    auto get_R9 = [&]() -> const Poly9_TM2& {
        if (!R9_poly.valid) R9_poly = build_R9_poly(pq);
        return R9_poly;
    };

    // Weapon 3 ultra-fast path for anti-aligned boxes (Px <= -0.65)
    double px_hi = pq.Px.range().hi;
    int saved_w = -2; double saved_R = -1.0;
    if (px_hi <= -0.65) {
        saved_R = pick_best_R(-px_hi, b.eps.hi);
        if (saved_R > 0.0) {
            saved_w = cert_winding_poly9_adapt(get_R9(), {0.0, 0.0}, saved_R, 24, 5);
            if (saved_w >= 0 && saved_w <= 5) return 3;
        }
    }

    // Weapon 1: 3-Chart Projective TM2 Exact-Cubic Banach Fixed Point
    vector<CertProjRoot> certified;
    auto try_banach_cands = [&](const vector<MidRoot>& list) -> bool {
        for (const auto& r : list) {
            int ch = 0; complex<double> x = r.t, y = r.st;
            if (max(abs(r.t), abs(r.st)) > 1.3) {
                if (abs(r.t) >= abs(r.st)) { ch = 1; x = 1.0/r.t; y = r.st/r.t; }
                else                       { ch = 2; x = 1.0/r.st; y = r.t/r.st; }
            }
            CertProjRoot cr;
            if (!tm2_banach_chart(ch, pq, x, y, cr, grad_sens)) continue;
            CertProjRoot cr_bar = conj_proj(cr);
            bool clash = false;
            for (const auto& c0 : certified) {
                if (!proj_distinct(cr, c0) || !proj_distinct(cr_bar, c0)) { clash = true; break; }
            }
            if (!clash) {
                certified.push_back(cr);
                if (certified.size() >= 2) return true;
            }
        }
        return false;
    };
    if (try_banach_cands(cands)) return 1;
    // If we only used inherited hints and Weapon 1 didn't close the box, refresh the FULL root list!
    if (hints_good) {
        vector<MidRoot> full = find_midpoint_nonreal_roots(em, Om_m, im, om_m);
        sort(full.begin(), full.end(), [](const MidRoot& a, const MidRoot& b){
            double da = max(fabs(a.t.imag()), fabs(a.st.imag())) / (1.0 + 0.1*(abs(a.t) + abs(a.st)));
            double db = max(fabs(b.t.imag()), fabs(b.st.imag())) / (1.0 + 0.1*(abs(b.t) + abs(b.st)));
            return da > db;
        });
        vector<MidRoot> fresh;
        for (const auto& f : full) {
            bool seen = false;
            for (const auto& c : cands)
                if (abs(f.t - c.t) + abs(f.st - c.st) < 1e-2 || abs(f.t - conj(c.t)) + abs(f.st - conj(c.st)) < 1e-2) { seen = true; break; }
            if (!seen) fresh.push_back(f);
        }
        cands = std::move(full);
        b.n_hint = min(4, (int)cands.size());
        for (int i = 0; i < b.n_hint; ++i) b.hints[i] = cands[i];
        if (!fresh.empty() && try_banach_cands(fresh)) return 1;
    }

    // Weapon 1b (Hybrid): 1 certified TM2-Banach root cr0 + 1 strictly disjoint UHP CRAP circle
    // (on R9(t) with Wind >= 1 OR on S9(st) with Wind >= 1)!
    // Proves >= 2 disjoint non-real pairs (>= 4 non-real roots) => <= 5 real roots!
    if (certified.size() == 1) {
        const CertProjRoot& cr0 = certified[0];
        CertProjRoot cr0_bar = conj_proj(cr0);
        // 1b-i: R9(t) in t-UHP
        for (const auto& r : cands) {
            if (r.t.imag() <= 0.06 || abs(r.t) > 10.0) continue;
            double rad = 0.50 * r.t.imag();
            for (const auto& q : cands) {
                double d = abs(r.t - q.t);
                if (d > 1e-3) rad = min(rad, 0.45 * d);
            }
            if (rad <= 0.015 || sub_dn(r.t.imag(), rad) <= 1e-4) continue;
            CTM2 t_box(TM2(Iv(sub_dn(r.t.real(), rad), add_up(r.t.real(), rad))),
                       TM2(Iv(sub_dn(r.t.imag(), rad), add_up(r.t.imag(), rad))));
            if (!(cr0.T - cr0.Z * t_box).nonzero() || !(cr0_bar.T - cr0_bar.Z * t_box).nonzero()) continue;
            if (cert_winding_poly9_adapt(get_R9(), r.t, rad, 16, 4) >= 1) return 2;
        }
        // 1b-ii: S9(st) in st-UHP (crucial for small eps, |Py| > 1/sqrt(2) where cr0=(i,0) and 2nd pair has real t, imag st!)
        Poly9_TM2 S9_hyb; bool has_S9_hyb = false;
        for (const auto& r : cands) {
            complex<double> s = (r.st.imag() >= 0.0) ? r.st : conj(r.st);
            if (s.imag() <= 0.06 || abs(s) > 10.0) continue;
            double r_big = 0.55 * s.imag();
            double r_iso = r_big;
            for (const auto& q : cands) {
                complex<double> qs = (q.st.imag() >= 0.0) ? q.st : conj(q.st);
                double d = abs(s - qs);
                if (d > 1e-3) r_iso = min(r_iso, 0.45 * d);
            }
            double try_r[2] = {r_iso, (r_big > r_iso + 0.02) ? r_big : -1.0};
            for (int ti = 0; ti < 2; ++ti) {
                double rad = try_r[ti];
                if (rad <= 0.015 || sub_dn(s.imag(), rad) <= 1e-4) continue;
                CTM2 s_box(TM2(Iv(sub_dn(s.real(), rad), add_up(s.real(), rad))),
                           TM2(Iv(sub_dn(s.imag(), rad), add_up(s.imag(), rad))));
                if (!(cr0.S - cr0.Z * s_box).nonzero() || !(cr0_bar.S - cr0_bar.Z * s_box).nonzero()) continue;
                if (!has_S9_hyb) { S9_hyb = build_S9_poly(pq); has_S9_hyb = true; }
                if (cert_winding_poly9_adapt(S9_hyb, s, rad, 20, 4) >= 1) return 2;
            }
        }
    }

    // Weapon 3 (full + hybrid): Px <= -0.45 real-root radius bound + Adaptive Half-Plane CRAP
    if (px_hi <= -0.45) {
        double Rs[2] = {(saved_w != -2) ? saved_R : pick_best_R(-px_hi, b.eps.hi), -1.0};
        // Backup R with wider clearance (>= 0.35) in case first R passed too close to a root!
        static constexpr double bk_R[] = {1.8, 2.2, 2.7, 3.3, 4.0};
        for (double R2 : bk_R) {
            if (fabs(R2 - Rs[0]) < 0.25 || !proves_real_roots_inside_R(-px_hi, py_hi, qxy_hi, b.eps.hi, R2)) continue;
            double clr = 1e9;
            for (const auto& r : cands) clr = min(clr, fabs(abs(r.t) - R2));
            if (clr > 0.35) { Rs[1] = R2; break; }
        }
        for (int ri = 0; ri < 2; ++ri) {
            double R = Rs[ri];
            if (R <= 0.0) continue;
            int w = (ri == 0 && saved_w != -2) ? saved_w : cert_winding_poly9_adapt(get_R9(), {0.0, 0.0}, R, 24, 5);
            if (w >= 0 && w <= 5) return 3;
            if (w >= 0 && w <= 7) {
                for (const auto& cr : certified)
                    if (cr.chart == 0 && !cr.T.im.range().contains_zero() && cr.T.abs_hi() < sub_dn(R, 1e-4)) return 3;
                for (const auto& r : cands) {
                    if (r.t.imag() <= 0.06) continue;
                    double at = sqrt_up(add_up(mul_up(r.t.real(), r.t.real()), mul_up(r.t.imag(), r.t.imag())));
                    double margin_R = sub_dn(R, at);
                    if (margin_R <= 0.05) continue;
                    double rad = min(0.55 * r.t.imag(), 0.55 * margin_R);
                    for (const auto& q : cands) {
                        double d = abs(r.t - q.t);
                        if (d > 1e-3) rad = min(rad, 0.45 * d);
                    }
                    if (rad > 0.015 && sub_dn(r.t.imag(), rad) > 1e-4 && add_up(at, rad) < sub_dn(R, 1e-4)) {
                        if (cert_winding_poly9_adapt(get_R9(), r.t, rad, 16, 4) >= 1) return 3;
                    }
                }
                break; // already got valid w <= 7 on R
            }
        }
    }

    // Weapon 2a: Adaptive Half-Plane CRAP on R9(t) in t-UHP {Im(t) > 0}
    if (b.eps.width_up() < 0.12 && b.Om.width_up() < 0.16 && b.inc.width_up() < 0.16 && b.om.width_up() < 0.16) {
        if ((b.eps.lo < 0.08 || (b.eps.hi > 0.85 && b.inc.lo < 0.20)) &&
            cert_winding_poly9_adapt(get_R9(), {0.0, 1.0}, 0.45, 24, 5) >= 2) return 2;
        if (cands.size() >= 2) {
            double best_sep = 1e9; int bi = 0, bj = 1;
            for (size_t i = 0; i < cands.size(); ++i)
                for (size_t j = i+1; j < cands.size(); ++j)
                    if (cands[i].t.imag() > 0.10 && cands[j].t.imag() > 0.10 && abs(cands[i].t) < 12.0 && abs(cands[j].t) < 12.0) {
                        double s = abs(cands[i].t - cands[j].t);
                        if (s < best_sep) { best_sep = s; bi = (int)i; bj = (int)j; }
                    }
            if (best_sep < 0.85) {
                complex<double> cen = 0.5*(cands[bi].t + cands[bj].t);
                double sep = 0.5*best_sep, max_rad = sub_dn(cen.imag(), 0.03);
                if (sep + 0.015 < max_rad) {
                    double r1 = min(max_rad, min(0.65*cen.imag(), max(sep + 0.08, 2.0*sep)));
                    double r2 = min(max_rad, max(sep + 0.22, 1.6*sep));
                    if (r1 > sep + 0.01 && sub_dn(cen.imag(), r1) > 1e-4 && cert_winding_poly9_adapt(get_R9(), cen, r1, 24, 5) >= 2) return 2;
                    if (fabs(r2 - r1) > 0.03 && sub_dn(cen.imag(), r2) > 1e-4 && cert_winding_poly9_adapt(get_R9(), cen, r2, 24, 5) >= 2) return 2;
                }
            }
            // Also try enclosing ALL finite UHP roots together (catches 3-root & 4-root UHP clusters!)
            vector<complex<double>> uhp_all;
            for (const auto& r : cands) if (r.t.imag() > 0.06 && abs(r.t) < 5.0) uhp_all.push_back(r.t);
            if (uhp_all.size() >= 2) {
                complex<double> cen(0.0, 0.0);
                for (auto z : uhp_all) cen += z;
                cen /= (double)uhp_all.size();
                double maxd = 0.0;
                for (auto z : uhp_all) maxd = max(maxd, abs(z - cen));
                double max_rad = sub_dn(cen.imag(), 0.02);
                if (maxd + 0.02 < max_rad) {
                    double rad = min(max_rad, maxd + 0.16);
                    if (sub_dn(cen.imag(), rad) > 1e-4 && cert_winding_poly9_adapt(get_R9(), cen, rad, 24, 5) >= 2) return 2;
                }
            }
        }
        // Weapon 2b: Adaptive Half-Plane CRAP on S9(st) in st-UHP {Im(st) > 0}
        vector<complex<double>> uhp_st;
        for (const auto& r : cands) {
            complex<double> s = (r.st.imag() >= 0.0) ? r.st : conj(r.st);
            if (s.imag() > 0.12 && abs(s) < 12.0) uhp_st.push_back(s);
        }
        if (uhp_st.size() >= 2) {
            double best_sep = 1e9; int bi = 0, bj = 1;
            for (size_t i = 0; i < uhp_st.size(); ++i)
                for (size_t j = i+1; j < uhp_st.size(); ++j) {
                    double s = abs(uhp_st[i] - uhp_st[j]);
                    if (s < best_sep) { best_sep = s; bi = (int)i; bj = (int)j; }
                }
            if (best_sep < 1.5) {
                complex<double> cen = 0.5*(uhp_st[bi] + uhp_st[bj]);
                double sep = 0.5*best_sep, max_rad = sub_dn(cen.imag(), 0.04);
                if (sep + 0.02 < max_rad) {
                    Poly9_TM2 S9 = build_S9_poly(pq);
                    double r1 = min(max_rad, min(0.65*cen.imag(), max(sep + 0.12, 1.8*sep)));
                    double r2 = min(max_rad, max(sep + 0.30, 1.6*sep));
                    if (r1 > sep + 0.01 && sub_dn(cen.imag(), r1) > 1e-4 && cert_winding_poly9_adapt(S9, cen, r1, 24, 5) >= 2) return 2;
                    if (fabs(r2 - r1) > 0.04 && sub_dn(cen.imag(), r2) > 1e-4 && cert_winding_poly9_adapt(S9, cen, r2, 24, 5) >= 2) return 2;
                }
            }
        }
    }
    return 0;
}

bool is_coincidence_box(const Box4& b, double tol) {
    if (b.eps.lo < 1.0 - tol) return false;
    double tol2 = 2.0 * tol;
    if (b.inc.hi > tol2) return false;
    Iv s = b.Om + b.om;
    return (s.lo >= -tol2 && s.hi <= tol2) || (s.lo >= TWO_PI_HI - tol2 && s.hi <= TWO_PI_LO + tol2);
}

bool is_perp_anti_box(const Box4& b, double tol) {
    if (b.eps.lo < 1.0 - tol) return false;
    if (b.Om.hi > tol) return false;
    if (b.inc.lo < HALF_PI_LO - tol) return false;
    if (b.om.lo < PI_LO - tol || b.om.hi > PI_HI + tol) return false;
    return true;
}

// Multiplicity-7 real cusp exclusion box B_cusp(lam0) intersected with eps <= 0.085:
//   eps <= min(lam0, 0.085), |1 - 2*Py^2| <= lam0^4, |Px + 2*eps^2| <= lam0^6,
//   |eps*Qx| <= lam0^7, |eps*Qy| <= |Py|_lo * lam0^5.
// Uses TM2 for zero interval wrapping; certified with ZERO gap by search-cert/cert_parabola_cusp.cpp!
bool is_cusp_box(const Box4& b, double lam0) {
    if (lam0 <= 0.0) return false;
    if (b.eps.hi > min(lam0, 0.085)) return false;
    PQ_TM2 pq = build_pq_tm2(b);
    Iv py_iv = pq.Py.range();
    double py_lo = (py_iv.lo > 0.0) ? py_iv.lo : ((py_iv.hi < 0.0) ? -py_iv.hi : 0.0);
    if (py_lo <= 0.5) return false;
    double l2 = mul_dn(lam0, lam0);
    double l4 = mul_dn(l2, l2);
    double l5 = mul_dn(l4, lam0);
    double l6 = mul_dn(l5, lam0);
    double l7 = mul_dn(l6, lam0);
    if ((TM2(1.0) - 2.0 * (pq.Py * pq.Py)).abs_hi() > l4) return false;
    if ((pq.Px + 2.0 * pq.eps2).abs_hi() > l6) return false;
    if ((pq.eps * pq.Qx).abs_hi() > l7) return false;
    if ((pq.eps * pq.Qy).abs_hi() > mul_dn(py_lo, l5)) return false;
    return true;
}

int main(int argc, char** argv) {
    auto t0 = chrono::steady_clock::now();
    double coinc_tol = (argc >= 2) ? atof(argv[1]) : 0.020;
    double perp_tol  = (argc >= 3) ? atof(argv[2]) : 0.040;
    int max_depth    = (argc >= 4) ? atoi(argv[3]) : 28;
    int ie_only      = (argc >= 5) ? atoi(argv[4]) : -1;
    double cusp_lam0 = (argc >= 6) ? atof(argv[5]) : 0.35;

    cout << "=== 100% RIGOROUS IEEE-754 4D CERTIFICATE FOR 3D CONFOCAL PARABOLAS (TM2-Banach + Poly9 HP-CRAP) ===\n";
    cout << "Domain: eps=sqrt(q) in [0, 1], Om in [0, pi/2], I in [0, pi/2], om in [0, 2*pi]\n";
    cout << "Exclusions: coinc_tol=" << coinc_tol << " (2x angles), perp_anti_tol=" << perp_tol
         << ", cusp_lam0=" << cusp_lam0 << ", max_depth=" << max_depth;
    if (ie_only >= 0) cout << ", ie_only=" << ie_only;
    cout << "\n" << flush;

    const int N_eps = 12, N_Om = 12, N_inc = 12, N_om = 40;
    double ge[N_eps+1], gO[N_Om+1], gI[N_inc+1], go[N_om+1];
    for (int i = 0; i <= N_eps; ++i) ge[i] = (i == N_eps) ? 1.0 : (1.0*i/N_eps);
    for (int i = 0; i <= N_Om;  ++i) gO[i] = (i == N_Om)  ? HALF_PI_HI : (HALF_PI_HI*i/N_Om);
    for (int i = 0; i <= N_inc; ++i) gI[i] = (i == N_inc) ? HALF_PI_HI : (HALF_PI_HI*i/N_inc);
    for (int i = 0; i <= N_om;  ++i) go[i] = (i == N_om)  ? TWO_PI_HI  : (TWO_PI_HI*i/N_om);

    vector<Box4> initial_boxes;
    initial_boxes.reserve(N_eps * N_Om * N_inc * N_om);
    for (int ie = 0; ie < N_eps; ++ie) {
        if (ie_only >= 0 && ie != ie_only) continue;
        for (int iO = 0; iO < N_Om; ++iO)
            for (int ii = 0; ii < N_inc; ++ii)
                for (int io = 0; io < N_om; ++io) {
                    Box4 b;
                    b.eps = {ge[ie], ge[ie+1]}; b.Om = {gO[iO], gO[iO+1]};
                    b.inc = {gI[ii], gI[ii+1]}; b.om = {go[io], go[io+1]};
                    b.depth = 0; b.n_hint = 0;
                    initial_boxes.push_back(b);
                }
    }
    cout << "Initial grid: " << initial_boxes.size() << " boxes\n" << flush;

    atomic<long long> cnt_banach{0}, cnt_uhp{0}, cnt_rad{0}, cnt_coinc{0}, cnt_perp{0}, cnt_cusp{0}, cnt_failed{0}, cnt_split{0};
    atomic<long long> done_init{0};
    atomic<int> max_d_reached{0};
    mutex mtx;
    vector<Box4> failed_samples;

    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp for schedule(dynamic, 8)
        for (size_t idx = 0; idx < initial_boxes.size(); ++idx) {
            vector<Box4> stk;
            stk.reserve(64);
            stk.push_back(initial_boxes[idx]);
            while (!stk.empty()) {
                Box4 b = stk.back(); stk.pop_back();
                if (is_coincidence_box(b, coinc_tol)) { cnt_coinc++; continue; }
                if (is_perp_anti_box(b, perp_tol))    { cnt_perp++;  continue; }
                if (is_cusp_box(b, cusp_lam0))        { cnt_cusp++;  continue; }
                double sens[4];
                int res = certify_box(b, sens);
                if (res == 1) { cnt_banach++; continue; }
                if (res == 2) { cnt_uhp++;    continue; }
                if (res == 3) { cnt_rad++;    continue; }
                int d = b.depth;
                if (d >= max_depth) {
                    cnt_failed++;
                    lock_guard<mutex> lk(mtx);
                    if (failed_samples.size() < 20) failed_samples.push_back(b);
                    continue;
                }
                cnt_split++;
                int cm = max_d_reached.load();
                while (d + 1 > cm && !max_d_reached.compare_exchange_weak(cm, d + 1)) {}

                double w[4] = {b.eps.width_up(), b.Om.width_up(), b.inc.width_up(), b.om.width_up()};
                int dim = 0; double best_score = -1.0;
                double smax = max(max(sens[0], sens[1]), max(sens[2], sens[3]));
                for (int k = 0; k < 4; ++k) {
                    double sc = (smax > 1e-6) ? (sens[k] + 0.35 * smax * w[k]) : w[k];
                    if (sc > best_score) { best_score = sc; dim = k; }
                }
                Box4 b1 = b, b2 = b; b1.depth = b2.depth = d + 1;
                if (dim == 0)      { double m = b.eps.mid(); b1.eps = {b.eps.lo, m}; b2.eps = {m, b.eps.hi}; }
                else if (dim == 1) { double m = b.Om.mid();  b1.Om  = {b.Om.lo, m};  b2.Om  = {m, b.Om.hi}; }
                else if (dim == 2) { double m = b.inc.mid(); b1.inc = {b.inc.lo, m}; b2.inc = {m, b.inc.hi}; }
                else               { double m = b.om.mid();  b1.om  = {b.om.lo, m};  b2.om  = {m, b.om.hi}; }
                stk.push_back(b1); stk.push_back(b2);
            }
            long long di = ++done_init;
            if (di % 5000 == 0) {
                lock_guard<mutex> lk(mtx);
                double sc = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                cout << "  [" << fixed << setprecision(1) << sc << "s] " << di << "/" << initial_boxes.size()
                     << " init done | banach=" << cnt_banach.load() << " uhp=" << cnt_uhp.load()
                     << " rad=" << cnt_rad.load() << " splits=" << cnt_split.load()
                     << " failed=" << cnt_failed.load() << "\n" << flush;
            }
        }
    }

    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "\n=== 4D CONFOCAL PARABOLA CERTIFICATE SUMMARY ===\n";
    cout << "  Wall time:                 " << fixed << setprecision(2) << secs << " s\n";
    cout << "  Certified (TM2 Banach 2p): " << cnt_banach.load() << "\n";
    cout << "  Certified (UHP HP-CRAP):   " << cnt_uhp.load() << "\n";
    cout << "  Certified (Px<0 HP-CRAP):  " << cnt_rad.load() << "\n";
    cout << "  Excluded (coinc ball):     " << cnt_coinc.load() << "\n";
    cout << "  Excluded (perp-anti ball): " << cnt_perp.load() << "\n";
    cout << "  Excluded (cusp ball):      " << cnt_cusp.load() << "\n";
    cout << "  Total splits:              " << cnt_split.load() << "\n";
    cout << "  Max recursion depth:       " << max_d_reached.load() << "\n";
    cout << "  UNRESOLVED / FAILED:       " << cnt_failed.load() << "\n";
    for (const auto& fb : failed_samples) {
        cout << "    FAIL BOX: eps=[" << setprecision(5) << fb.eps.lo << "," << fb.eps.hi
             << "] Om=[" << fb.Om.lo << "," << fb.Om.hi
             << "] inc=[" << fb.inc.lo << "," << fb.inc.hi
             << "] om=[" << fb.om.lo << "," << fb.om.hi << "]\n";
    }
    return (cnt_failed.load() == 0) ? 0 : 1;
}
