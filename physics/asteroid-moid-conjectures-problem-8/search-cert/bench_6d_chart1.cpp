// Benchmark & X-Ray Probe of 6D TM2-Banach Engine on Chart I (mu in [0, 1])
// for Albouy-Cabral-Santos Problem 8 (Conjectures 8A + 8B, 3D Confocal Ellipses).
//
// Uses geometer's exact global singularity-free system (I_tilde, II_tilde) (#458)
// in all 4 charts of CP^1 x CP^1 via bivariate polynomial arrays F1[5][3], F2[3][5].
// Measures:
//   - Single-box 6D TM2-Banach latency (us/box)
//   - Max certifiable half-width distribution across 6D Chart I for:
//       (a) 8A only (2 disjoint non-real pairs with q1!=0, q2t!=0)
//       (b) 8A + 8B (3 non-real pairs OR (2 non-real pairs + 2 strict real maxima))
//   - Identifies all narrow-hw regions (coincidence, Locus B, Case (iii) fold, caustics).
//
// Compile:
//   g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
//       bench_6d_chart1.cpp -o bench_6d_chart1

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
#include <omp.h>
#include <random>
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
inline double sub_dn(double a, double b) { double na = b, nb = a; asm("" : "+x"(na), "+x"(nb)); double r = na - nb; asm("" : "+x"(r)); return -r; }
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

// 6D 2nd-Order Taylor Model: 1 + 6 + 21 = 28 doubles + Iv rem
static constexpr int D6 = 6;
static constexpr int Q6 = 21;
static constexpr int QIDX6[6][6] = {
    { 0,  1,  2,  3,  4,  5},
    { 1,  6,  7,  8,  9, 10},
    { 2,  7, 11, 12, 13, 14},
    { 3,  8, 12, 15, 16, 17},
    { 4,  9, 13, 16, 18, 19},
    { 5, 10, 14, 17, 19, 20}
};
static constexpr bool QDIAG6[21] = {
    true, false,false,false,false,false,
    true, false,false,false,false,
    true, false,false,false,
    true, false,false,
    true, false,
    true
};

struct TM2_6 {
    double c;
    double g[6];
    double q[21];
    Iv rem;
    constexpr TM2_6() : c(0), g{0,0,0,0,0,0}, q{0}, rem(0) {}
    constexpr TM2_6(double v) : c(v), g{0,0,0,0,0,0}, q{0}, rem(0) {}
    constexpr TM2_6(Iv iv) : c(0), g{0,0,0,0,0,0}, q{0}, rem(iv) {}
    inline double lin_rad_up() const {
        double s = 0.0;
        for (int k = 0; k < 6; ++k) s = add_up(s, fabs(g[k]));
        return s;
    }
    inline Iv quad_range() const {
        double lo = 0.0, hi = 0.0;
        for (int m = 0; m < 21; ++m) {
            double v = q[m];
            if (QDIAG6[m]) { if (v < 0.0) lo = add_dn(lo, v); else hi = add_up(hi, v); }
            else { double a = fabs(v); lo = sub_dn(lo, a); hi = add_up(hi, a); }
        }
        return {lo, hi};
    }
    inline double quad_abs_up() const {
        double s = 0.0;
        for (int m = 0; m < 21; ++m) s = add_up(s, fabs(q[m]));
        return s;
    }
    inline Iv range() const {
        double lr = lin_rad_up();
        return Iv(c) + Iv(-lr, lr) + quad_range() + rem;
    }
    inline double abs_hi() const { return range().abs_hi(); }
};

inline TM2_6 operator+(const TM2_6& a, const TM2_6& b) {
    TM2_6 r;
    double lo = add_dn(a.c, b.c), hi = add_up(a.c, b.c);
    r.c = hi; double elo = sub_dn(lo, hi), ehi = 0.0;
    for (int k = 0; k < 6; ++k) {
        double glo = add_dn(a.g[k], b.g[k]), ghi = add_up(a.g[k], b.g[k]);
        r.g[k] = ghi; double e = sub_up(ghi, glo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    for (int m = 0; m < 21; ++m) {
        double qlo = add_dn(a.q[m], b.q[m]), qhi = add_up(a.q[m], b.q[m]);
        r.q[m] = qhi; double e = sub_up(qhi, qlo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    r.rem = a.rem + b.rem + Iv(elo, ehi);
    return r;
}
inline TM2_6 operator-(const TM2_6& a) {
    TM2_6 r; r.c = -a.c;
    for (int k = 0; k < 6; ++k) r.g[k] = -a.g[k];
    for (int m = 0; m < 21; ++m) r.q[m] = -a.q[m];
    r.rem = -a.rem; return r;
}
inline TM2_6 operator-(const TM2_6& a, const TM2_6& b) { return a + (-b); }
inline TM2_6 operator*(double s, const TM2_6& a) {
    if (s == 0.0) return TM2_6(0.0);
    TM2_6 r;
    double lo = mul_dn(s, a.c), hi = mul_up(s, a.c);
    r.c = hi; double elo = sub_dn(lo, hi), ehi = 0.0;
    for (int k = 0; k < 6; ++k) {
        double glo = mul_dn(s, a.g[k]), ghi = mul_up(s, a.g[k]);
        r.g[k] = ghi; double e = sub_up(ghi, glo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    for (int m = 0; m < 21; ++m) {
        double qlo = mul_dn(s, a.q[m]), qhi = mul_up(s, a.q[m]);
        r.q[m] = qhi; double e = sub_up(qhi, qlo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    r.rem = Iv(s) * a.rem + Iv(elo, ehi);
    return r;
}
inline TM2_6 operator*(const TM2_6& a, const TM2_6& b) {
    TM2_6 r;
    double clo = mul_dn(a.c, b.c), chi = mul_up(a.c, b.c);
    r.c = chi; double elo = sub_dn(clo, chi), ehi = 0.0;
    for (int k = 0; k < 6; ++k) {
        double glo = add_dn(mul_dn(a.c, b.g[k]), mul_dn(b.c, a.g[k]));
        double ghi = add_up(mul_up(a.c, b.g[k]), mul_up(b.c, a.g[k]));
        r.g[k] = ghi; double e = sub_up(ghi, glo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
    }
    for (int i = 0; i < 6; ++i) {
        int m = QIDX6[i][i];
        double qlo = add_dn(add_dn(mul_dn(a.c, b.q[m]), mul_dn(b.c, a.q[m])), mul_dn(a.g[i], b.g[i]));
        double qhi = add_up(add_up(mul_up(a.c, b.q[m]), mul_up(b.c, a.q[m])), mul_up(a.g[i], b.g[i]));
        r.q[m] = qhi; double e = sub_up(qhi, qlo);
        elo = sub_dn(elo, e); ehi = add_up(ehi, e);
        for (int j = i + 1; j < 6; ++j) {
            int mj = QIDX6[i][j];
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
inline TM2_6 iv_to_tm2(const Iv& iv, int idx) {
    double m = iv.mid(), h = max(sub_up(iv.hi, m), sub_up(m, iv.lo));
    TM2_6 r(m); r.g[idx] = h; return r;
}
inline TM2_6 cos_tm2(double x0, double h, int idx) {
    Iv c0 = cos_iv(Iv(x0)), s0 = sin_iv(Iv(x0));
    double c = c0.mid(); Iv cerr = c0 - Iv(c);
    Iv giv = -Iv(h) * s0; double g = giv.mid();
    double ge = max(fabs(sub_dn(giv.lo, g)), fabs(sub_up(giv.hi, g)));
    Iv qiv = Iv(-0.5) * Iv(mul_dn(h,h), mul_up(h,h)) * c0; double q = qiv.mid();
    double qe = max(fabs(sub_dn(qiv.lo, q)), fabs(sub_up(qiv.hi, q)));
    Iv sB = sin_iv(Iv(x0) + Iv(-h, h));
    double h3_6 = mul_up(0.16666666666666669, mul_up(h, mul_up(h, h)));
    Iv rem = cerr + Iv(-add_up(ge, qe), add_up(ge, qe)) + Iv(-h3_6, h3_6) * sB;
    TM2_6 r(c); r.g[idx] = g; r.q[QIDX6[idx][idx]] = q; r.rem = rem; return r;
}
inline TM2_6 sin_tm2(double x0, double h, int idx) {
    Iv s0 = sin_iv(Iv(x0)), c0 = cos_iv(Iv(x0));
    double c = s0.mid(); Iv cerr = s0 - Iv(c);
    Iv giv = Iv(h) * c0; double g = giv.mid();
    double ge = max(fabs(sub_dn(giv.lo, g)), fabs(sub_up(giv.hi, g)));
    Iv qiv = Iv(-0.5) * Iv(mul_dn(h,h), mul_up(h,h)) * s0; double q = qiv.mid();
    double qe = max(fabs(sub_dn(qiv.lo, q)), fabs(sub_up(qiv.hi, q)));
    Iv cB = cos_iv(Iv(x0) + Iv(-h, h));
    double h3_6 = mul_up(0.16666666666666669, mul_up(h, mul_up(h, h)));
    Iv rem = cerr + Iv(-add_up(ge, qe), add_up(ge, qe)) + Iv(-h3_6, h3_6) * cB;
    TM2_6 r(c); r.g[idx] = g; r.q[QIDX6[idx][idx]] = q; r.rem = rem; return r;
}

struct CTM2 {
    TM2_6 re, im;
    constexpr CTM2() : re(), im() {}
    constexpr CTM2(double r, double i = 0.0) : re(r), im(i) {}
    constexpr CTM2(TM2_6 r, TM2_6 i = TM2_6(0.0)) : re(r), im(i) {}
    inline double abs_hi() const {
        double a = re.abs_hi(), b = im.abs_hi();
        return sqrt_up(add_up(mul_up(a, a), mul_up(b, b)));
    }
    inline bool nonzero() const {
        return !re.range().contains_zero() || !im.range().contains_zero();
    }
};
inline CTM2 operator+(const CTM2& a, const CTM2& b) { return {a.re + b.re, a.im + b.im}; }
inline CTM2 operator-(const CTM2& a) { return {-a.re, -a.im}; }
inline CTM2 operator-(const CTM2& a, const CTM2& b) { return {a.re - b.re, a.im - b.im}; }
inline CTM2 operator*(const CTM2& a, const CTM2& b) {
    return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re};
}
inline CTM2 operator*(const TM2_6& s, const CTM2& a) { return {s * a.re, s * a.im}; }
inline CTM2 operator*(double s, const CTM2& a) { return {s * a.re, s * a.im}; }
inline CTM2 conj_ctm2(const CTM2& a) { return {a.re, -a.im}; }
inline CTM2 scale_c(complex<double> z, const TM2_6& t) { return {z.real() * t, z.imag() * t}; }
inline CTM2 scale_c(complex<double> z, const CTM2& a) {
    return {z.real() * a.re - z.imag() * a.im, z.real() * a.im + z.imag() * a.re};
}

// Precomputed bivariate polynomial system (I_tilde, II_tilde) on a 6D Chart I box!
// I_tilde(t, s)  = sum_{i=0..4, j=0..2} F1[i][j] * t^i * s^j
// II_tilde(t, s) = sum_{i=0..2, j=0..4} F2[i][j] * t^i * s^j
struct Sys6D {
    TM2_6 d, mu, e1, e2, c2m, op_e1, om_e1;
    TM2_6 F1[5][3];
    TM2_6 F2[3][5];
};

Sys6D build_sys6d(const Iv box[6]) {
    // box: 0=delta, 1=mu, 2=e1, 3=Om, 4=cI, 5=om
    Sys6D S;
    S.d  = iv_to_tm2(box[0], 0);
    S.mu = iv_to_tm2(box[1], 1);
    S.e1 = iv_to_tm2(box[2], 2);
    double Om_m = box[3].mid(), Om_h = max(sub_up(box[3].hi, Om_m), sub_up(Om_m, box[3].lo));
    TM2_6 cO = cos_tm2(Om_m, Om_h, 3), sO = sin_tm2(Om_m, Om_h, 3);
    TM2_6 cI = iv_to_tm2(box[4], 4);
    double om_m = box[5].mid(), om_h = max(sub_up(box[5].hi, om_m), sub_up(om_m, box[5].lo));
    TM2_6 co = cos_tm2(om_m, om_h, 5), so = sin_tm2(om_m, om_h, 5);

    TM2_6 sO_cI = sO * cI, cO_cI = cO * cI;
    TM2_6 Px = cO * co - sO_cI * so;
    TM2_6 Py = sO * co + cO_cI * so;
    TM2_6 Qx = -(cO * so + sO_cI * co);
    TM2_6 Qy = -(sO * so) + cO_cI * co;

    TM2_6 d2 = S.d * S.d;
    TM2_6 mud2 = S.mu * d2;
    S.e2 = TM2_6(1.0) - mud2;
    S.c2m = TM2_6(2.0) - mud2;
    S.op_e1 = TM2_6(1.0) + S.e1;
    S.om_e1 = TM2_6(1.0) - S.e1;

    // q1(t) = op_e1 + om_e1*t^2
    // T1(t) = (-2*t, op_e1 - om_e1*t^2)
    // q1 * T1x = -2*op_e1*t - 2*om_e1*t^3
    // q1 * T1y = op_e1^2 - om_e1^2*t^4   <-- EXACT! (a+b)(a-b) = a^2 - b^2!!
    TM2_6 op2 = S.op_e1 * S.op_e1, om2 = S.om_e1 * S.om_e1;
    // q1*(P.T1) = op2*Py - 2*op_e1*Px*t - 2*om_e1*Px*t^3 - om2*Py*t^4
    TM2_6 q1PT[5] = {op2 * Py, (-2.0) * (S.op_e1 * Px), TM2_6(0.0), (-2.0) * (S.om_e1 * Px), -(om2 * Py)};
    TM2_6 q1QT[5] = {op2 * Qy, (-2.0) * (S.op_e1 * Qx), TM2_6(0.0), (-2.0) * (S.om_e1 * Qx), -(om2 * Qy)};
    TM2_6 two_e1_c2m = 2.0 * (S.e1 * S.c2m);
    TM2_6 two_e1_mu  = 2.0 * (S.e1 * S.mu);
    TM2_6 two_d = 2.0 * S.d;

    for (int i = 0; i < 5; ++i) {
        S.F1[i][0] = d2 * q1PT[i];
        S.F1[i][1] = two_d * q1QT[i];
        S.F1[i][2] = -q1PT[i];
    }
    S.F1[1][0] = S.F1[1][0] - two_e1_c2m;
    S.F1[3][0] = S.F1[3][0] - two_e1_c2m;
    S.F1[1][2] = S.F1[1][2] - two_e1_mu;
    S.F1[3][2] = S.F1[3][2] - two_e1_mu;

    // II_tilde = q2t*(U1.T2t) - 2*e2*s*(d^2 + s^2)*q1
    // q2t = c2m + mu*s^2
    // T2t = -2*s*P + d*(c2m - mu*s^2)*Q
    // q2t * T2t_P = -2*c2m*s - 2*mu*s^3
    // q2t * T2t_Q = d*(c2m^2 - mu^2*s^4)  <-- EXACT! (c2m+mu*s^2)(c2m-mu*s^2) = c2m^2 - mu^2*s^4!!
    TM2_6 c2m2 = S.c2m * S.c2m, mu2 = S.mu * S.mu;
    TM2_6 d_c2m2 = S.d * c2m2, d_mu2 = S.d * mu2;
    TM2_6 two_c2m = 2.0 * S.c2m, two_mu = 2.0 * S.mu;
    // U1 = (1 - t^2, 2*t):
    // U1.P = Px + 2*Py*t - Px*t^2; U1.Q = Qx + 2*Qy*t - Qx*t^2
    TM2_6 U1P[3] = {Px, 2.0 * Py, -Px};
    TM2_6 U1Q[3] = {Qx, 2.0 * Qy, -Qx};
    TM2_6 two_e2_op = 2.0 * (S.e2 * S.op_e1), two_e2_om = 2.0 * (S.e2 * S.om_e1);
    TM2_6 two_e2_d2_op = d2 * two_e2_op, two_e2_d2_om = d2 * two_e2_om;

    for (int i = 0; i < 3; ++i) {
        S.F2[i][0] = d_c2m2 * U1Q[i];
        S.F2[i][1] = -(two_c2m * U1P[i]);
        S.F2[i][2] = TM2_6(0.0);
        S.F2[i][3] = -(two_mu * U1P[i]);
        S.F2[i][4] = -(d_mu2 * U1Q[i]);
    }
    S.F2[0][1] = S.F2[0][1] - two_e2_d2_op;
    S.F2[2][1] = S.F2[2][1] - two_e2_d2_om;
    S.F2[0][3] = S.F2[0][3] - two_e2_op;
    S.F2[2][3] = S.F2[2][3] - two_e2_om;
    return S;
}

// Evaluate F1, F2 and their exact Taylor jet (up to order 2 + higher-order bounds) at CTM2 (x, y)!
struct Jet6 {
    CTM2 f0;
    CTM2 fx, fy;
    CTM2 fxx, fxy, fyy; // Taylor coeffs: fxx = (1/2)*d2f/dx2, fxy = d2f/dxdy, fyy = (1/2)*d2f/dy2
    double rem3[4];     // upper bounds on sum_{a+b=k} |c_{a,b}| for k=3,4,5,6
};

inline void eval_jet_F1(const Sys6D& S, int c1, int c2, const CTM2& x, const CTM2& y, Jet6& J, bool full) {
    // Evaluate c_j(x) = sum_{i=0..4} F1[i][j] * x^i and its derivatives using Horner!
    // Precompute x powers: 1, x, x2, x3, x4 and y powers: 1, y, y2
    CTM2 xp[5]; xp[0] = CTM2(1.0); xp[1] = x; xp[2] = x * x;
    xp[3] = xp[2] * x; xp[4] = xp[2] * xp[2];
    CTM2 y2 = y * y;

    // P[j] = sum_i a[i][j] x^i, Px[j] = sum_i i*a[i][j] x^{i-1}, Pxx[j] = sum_i C(i,2)*a[i][j] x^{i-2}, ...
    CTM2 P[3], Px[3], Pxx[3], P3[3], P4[3];
    for (int j = 0; j < 3; ++j) {
        const TM2_6& a0 = S.F1[c1 ? 4 : 0][c2 ? (2-j) : j];
        const TM2_6& a1 = S.F1[c1 ? 3 : 1][c2 ? (2-j) : j];
        const TM2_6& a2 = S.F1[c1 ? 2 : 2][c2 ? (2-j) : j];
        const TM2_6& a3 = S.F1[c1 ? 1 : 3][c2 ? (2-j) : j];
        const TM2_6& a4 = S.F1[c1 ? 0 : 4][c2 ? (2-j) : j];
        P[j] = CTM2(a0) + a1*xp[1] + a2*xp[2] + a3*xp[3] + a4*xp[4];
        if (full) {
            Px[j]  = CTM2(a1) + (2.0*a2)*xp[1] + (3.0*a3)*xp[2] + (4.0*a4)*xp[3];
            Pxx[j] = CTM2(a2) + (3.0*a3)*xp[1] + (6.0*a4)*xp[2];
            P3[j]  = CTM2(a3) + (4.0*a4)*xp[1];
            P4[j]  = CTM2(a4);
        }
    }
    J.f0 = P[0] + P[1]*y + P[2]*y2;
    if (!full) return;
    J.fx  = Px[0]  + Px[1]*y  + Px[2]*y2;
    J.fy  = P[1]   + 2.0*(P[2]*y);
    J.fxx = Pxx[0] + Pxx[1]*y + Pxx[2]*y2;
    J.fxy = Px[1]  + 2.0*(Px[2]*y);
    J.fyy = P[2];
    // Order 3: (3,0) P3(y), (2,1) Pxx_y, (1,2) Px[2]
    CTM2 c30 = P3[0] + P3[1]*y + P3[2]*y2;
    CTM2 c21 = Pxx[1] + 2.0*(Pxx[2]*y);
    J.rem3[0] = add_up(add_up(c30.abs_hi(), c21.abs_hi()), Px[2].abs_hi());
    // Order 4: (4,0) P4(y), (3,1) P3_y, (2,2) Pxx[2]
    CTM2 c40 = P4[0] + P4[1]*y + P4[2]*y2;
    CTM2 c31 = P3[1] + 2.0*(P3[2]*y);
    J.rem3[1] = add_up(add_up(c40.abs_hi(), c31.abs_hi()), Pxx[2].abs_hi());
    // Order 5: (4,1) P4_y, (3,2) P3[2]
    CTM2 c41 = P4[1] + 2.0*(P4[2]*y);
    J.rem3[2] = add_up(c41.abs_hi(), P3[2].abs_hi());
    // Order 6: (4,2) P4[2]
    J.rem3[3] = P4[2].abs_hi();
}

inline void eval_jet_F2(const Sys6D& S, int c1, int c2, const CTM2& x, const CTM2& y, Jet6& J, bool full) {
    CTM2 yp[5]; yp[0] = CTM2(1.0); yp[1] = y; yp[2] = y * y;
    yp[3] = yp[2] * y; yp[4] = yp[2] * yp[2];
    CTM2 x2 = x * x;

    CTM2 Q[3], Qy[3], Qyy[3], Q3[3], Q4[3];
    for (int i = 0; i < 3; ++i) {
        const TM2_6& b0 = S.F2[c1 ? (2-i) : i][c2 ? 4 : 0];
        const TM2_6& b1 = S.F2[c1 ? (2-i) : i][c2 ? 3 : 1];
        const TM2_6& b2 = S.F2[c1 ? (2-i) : i][c2 ? 2 : 2];
        const TM2_6& b3 = S.F2[c1 ? (2-i) : i][c2 ? 1 : 3];
        const TM2_6& b4 = S.F2[c1 ? (2-i) : i][c2 ? 0 : 4];
        Q[i] = CTM2(b0) + b1*yp[1] + b2*yp[2] + b3*yp[3] + b4*yp[4];
        if (full) {
            Qy[i]  = CTM2(b1) + (2.0*b2)*yp[1] + (3.0*b3)*yp[2] + (4.0*b4)*yp[3];
            Qyy[i] = CTM2(b2) + (3.0*b3)*yp[1] + (6.0*b4)*yp[2];
            Q3[i]  = CTM2(b3) + (4.0*b4)*yp[1];
            Q4[i]  = CTM2(b4);
        }
    }
    J.f0 = Q[0] + Q[1]*x + Q[2]*x2;
    if (!full) return;
    J.fx  = Q[1]   + 2.0*(Q[2]*x);
    J.fy  = Qy[0]  + Qy[1]*x  + Qy[2]*x2;
    J.fxx = Q[2];
    J.fxy = Qy[1]  + 2.0*(Qy[2]*x);
    J.fyy = Qyy[0] + Qyy[1]*x + Qyy[2]*x2;
    CTM2 c03 = Q3[0] + Q3[1]*x + Q3[2]*x2;
    CTM2 c12 = Qyy[1] + 2.0*(Qyy[2]*x);
    J.rem3[0] = add_up(add_up(c03.abs_hi(), c12.abs_hi()), Qy[2].abs_hi());
    CTM2 c04 = Q4[0] + Q4[1]*x + Q4[2]*x2;
    CTM2 c13 = Q3[1] + 2.0*(Q3[2]*x);
    J.rem3[1] = add_up(add_up(c04.abs_hi(), c13.abs_hi()), Qyy[2].abs_hi());
    CTM2 c14 = Q4[1] + 2.0*(Q4[2]*x);
    J.rem3[2] = add_up(c14.abs_hi(), Q3[2].abs_hi());
    J.rem3[3] = Q4[2].abs_hi();
}

struct CertRoot {
    int c1, c2;
    CTM2 X, Y; // certified TM2-tracked root enclosure (with rho absorbed into rem!)
    bool is_real_max;
};

// Full 6D TM2-Tracked Banach Fixed Point with TM2-Tracked Inverse Jacobian Y(u)!
bool tm2_banach_6d(const Sys6D& S, int c1, int c2, complex<double> x0, complex<double> y0,
                   bool check_nonreal, bool check_max, CertRoot& out) {
    CTM2 xp(x0.real(), x0.imag()), yp(y0.real(), y0.imag());
    Jet6 J1_0, J2_0;
    eval_jet_F1(S, c1, c2, xp, yp, J1_0, true);
    eval_jet_F2(S, c1, c2, xp, yp, J2_0, true);

    complex<double> j11(J1_0.fx.re.c, J1_0.fx.im.c), j12(J1_0.fy.re.c, J1_0.fy.im.c);
    complex<double> j21(J2_0.fx.re.c, J2_0.fx.im.c), j22(J2_0.fy.re.c, J2_0.fy.im.c);
    complex<double> det = j11 * j22 - j12 * j21;
    if (abs(det) < 1e-13) return false;
    complex<double> Y11 = j22/det, Y12 = -j12/det, Y21 = -j21/det, Y22 = j11/det;

    // 1st-order root tracking in u_0..u_5
    for (int k = 0; k < 6; ++k) {
        complex<double> df1(J1_0.f0.re.g[k], J1_0.f0.im.g[k]), df2(J2_0.f0.re.g[k], J2_0.f0.im.g[k]);
        complex<double> ax = -(Y11*df1 + Y12*df2), ay = -(Y21*df1 + Y22*df2);
        xp.re.g[k] = ax.real(); xp.im.g[k] = ax.imag();
        yp.re.g[k] = ay.real(); yp.im.g[k] = ay.imag();
    }
    // 2nd-order root tracking in u_0..u_5
    Jet6 J1_l, J2_l;
    eval_jet_F1(S, c1, c2, xp, yp, J1_l, false);
    eval_jet_F2(S, c1, c2, xp, yp, J2_l, false);
    for (int m = 0; m < 21; ++m) {
        complex<double> q1(J1_l.f0.re.q[m], J1_l.f0.im.q[m]), q2(J2_l.f0.re.q[m], J2_l.f0.im.q[m]);
        complex<double> bx = -(Y11*q1 + Y12*q2), by = -(Y21*q1 + Y22*q2);
        xp.re.q[m] = bx.real(); xp.im.q[m] = bx.imag();
        yp.re.q[m] = by.real(); yp.im.q[m] = by.imag();
    }

    // Full jet at 2nd-order tracked (xp(u), yp(u))!
    Jet6 J1, J2;
    eval_jet_F1(S, c1, c2, xp, yp, J1, true);
    eval_jet_F2(S, c1, c2, xp, yp, J2, true);

    // 1st-order tracked inverse Jacobian Y(u) (makes L = I - Y(u)*DF = O(h^2)!)
    CTM2 Y[2][2] = {{CTM2(Y11.real(), Y11.imag()), CTM2(Y12.real(), Y12.imag())},
                    {CTM2(Y21.real(), Y21.imag()), CTM2(Y22.real(), Y22.imag())}};
    for (int k = 0; k < 6; ++k) {
        complex<double> d11(J1.fx.re.g[k], J1.fx.im.g[k]), d12(J1.fy.re.g[k], J1.fy.im.g[k]);
        complex<double> d21(J2.fx.re.g[k], J2.fx.im.g[k]), d22(J2.fy.re.g[k], J2.fy.im.g[k]);
        complex<double> t11 = Y11*d11 + Y12*d21, t12 = Y11*d12 + Y12*d22;
        complex<double> t21 = Y21*d11 + Y22*d21, t22 = Y21*d12 + Y22*d22;
        complex<double> y11k = -(t11*Y11 + t12*Y21), y12k = -(t11*Y12 + t12*Y22);
        complex<double> y21k = -(t21*Y11 + t22*Y21), y22k = -(t21*Y12 + t22*Y22);
        Y[0][0].re.g[k] = y11k.real(); Y[0][0].im.g[k] = y11k.imag();
        Y[0][1].re.g[k] = y12k.real(); Y[0][1].im.g[k] = y12k.imag();
        Y[1][0].re.g[k] = y21k.real(); Y[1][0].im.g[k] = y21k.imag();
        Y[1][1].re.g[k] = y22k.real(); Y[1][1].im.g[k] = y22k.imag();
    }
    // Also 2nd-order inverse Jacobian tracking (makes L = O(h^3)!)
    CTM2 E[2][2] = {
        {Y[0][0]*J1.fx + Y[0][1]*J2.fx, Y[0][0]*J1.fy + Y[0][1]*J2.fy},
        {Y[1][0]*J1.fx + Y[1][1]*J2.fx, Y[1][0]*J1.fy + Y[1][1]*J2.fy}
    };
    for (int m = 0; m < 21; ++m) {
        complex<double> e11(E[0][0].re.q[m], E[0][0].im.q[m]), e12(E[0][1].re.q[m], E[0][1].im.q[m]);
        complex<double> e21(E[1][0].re.q[m], E[1][0].im.q[m]), e22(E[1][1].re.q[m], E[1][1].im.q[m]);
        complex<double> y11m = -(e11*Y11 + e12*Y21), y12m = -(e11*Y12 + e12*Y22);
        complex<double> y21m = -(e21*Y11 + e22*Y21), y22m = -(e21*Y12 + e22*Y22);
        Y[0][0].re.q[m] = y11m.real(); Y[0][0].im.q[m] = y11m.imag();
        Y[0][1].re.q[m] = y12m.real(); Y[0][1].im.q[m] = y12m.imag();
        Y[1][0].re.q[m] = y21m.real(); Y[1][0].im.q[m] = y21m.imag();
        Y[1][1].re.q[m] = y22m.real(); Y[1][1].im.q[m] = y22m.imag();
    }

    double eps0 = max((Y[0][0]*J1.f0 + Y[0][1]*J2.f0).abs_hi(),
                      (Y[1][0]*J1.f0 + Y[1][1]*J2.f0).abs_hi());
    if (eps0 > 0.6) return false;

    double L11 = (CTM2(1.0) - (Y[0][0]*J1.fx + Y[0][1]*J2.fx)).abs_hi();
    double L12 = (Y[0][0]*J1.fy + Y[0][1]*J2.fy).abs_hi();
    double L21 = (Y[1][0]*J1.fx + Y[1][1]*J2.fx).abs_hi();
    double L22 = (CTM2(1.0) - (Y[1][0]*J1.fy + Y[1][1]*J2.fy)).abs_hi();
    double alpha = max(add_up(L11, L12), add_up(L21, L22));
    if (alpha >= 0.94) return false;

    double q1_xx = (Y[0][0]*J1.fxx + Y[0][1]*J2.fxx).abs_hi();
    double q1_xy = (Y[0][0]*J1.fxy + Y[0][1]*J2.fxy).abs_hi();
    double q1_yy = (Y[0][0]*J1.fyy + Y[0][1]*J2.fyy).abs_hi();
    double q2_xx = (Y[1][0]*J1.fxx + Y[1][1]*J2.fxx).abs_hi();
    double q2_xy = (Y[1][0]*J1.fxy + Y[1][1]*J2.fxy).abs_hi();
    double q2_yy = (Y[1][0]*J1.fyy + Y[1][1]*J2.fyy).abs_hi();
    double B2_map = max(add_up(add_up(q1_xx, q1_xy), q1_yy), add_up(add_up(q2_xx, q2_xy), q2_yy));
    double B2_lip = max(add_up(add_up(mul_up(2.0, q1_xx), q1_xy), add_up(q1_xy, mul_up(2.0, q1_yy))),
                        add_up(add_up(mul_up(2.0, q2_xx), q2_xy), add_up(q2_xy, mul_up(2.0, q2_yy))));

    double y11a = Y[0][0].abs_hi(), y12a = Y[0][1].abs_hi(), y21a = Y[1][0].abs_hi(), y22a = Y[1][1].abs_hi();
    double B3p[4];
    for (int k = 0; k < 4; ++k) {
        B3p[k] = max(add_up(mul_up(y11a, J1.rem3[k]), mul_up(y12a, J2.rem3[k])),
                     add_up(mul_up(y21a, J1.rem3[k]), mul_up(y22a, J2.rem3[k])));
    }

    double one_m_a = sub_dn(1.0, alpha);
    double disc = sub_dn(mul_dn(one_m_a, one_m_a), mul_up(4.0, mul_up(eps0, B2_map)));
    if (disc <= 0.0) return false;
    double rho = div_up(mul_up(2.0, eps0), add_dn(one_m_a, sqrt(disc)));
    rho = max(1e-12, mul_up(rho, 1.35));

    auto check_rho = [&](double r) -> bool {
        double r2 = mul_up(r, r), r3 = mul_up(r2, r), r4 = mul_up(r3, r), r5 = mul_up(r4, r), r6 = mul_up(r5, r);
        double rem_map = add_up(add_up(mul_up(B3p[0], r3), mul_up(B3p[1], r4)), add_up(mul_up(B3p[2], r5), mul_up(B3p[3], r6)));
        double rem_lip = add_up(add_up(mul_up(3.0, mul_up(B3p[0], r2)), mul_up(4.0, mul_up(B3p[1], r3))),
                                add_up(mul_up(5.0, mul_up(B3p[2], r4)), mul_up(6.0, mul_up(B3p[3], r5))));
        double map_hi = add_up(add_up(eps0, mul_up(alpha, r)), add_up(mul_up(B2_map, r2), rem_map));
        double lip_hi = add_up(add_up(alpha, mul_up(B2_lip, r)), rem_lip);
        return (map_hi < r) && (lip_hi < 1.0);
    };
    if (!check_rho(rho)) {
        rho = mul_up(rho, 0.78);
        if (!check_rho(rho)) return false;
    }

    CTM2 X_cert = xp, Y_cert = yp;
    X_cert.re.rem = X_cert.re.rem + Iv(-rho, rho); X_cert.im.rem = X_cert.im.rem + Iv(-rho, rho);
    Y_cert.re.rem = Y_cert.re.rem + Iv(-rho, rho); Y_cert.im.rem = Y_cert.im.rem + Iv(-rho, rho);

    if (check_nonreal) {
        if (X_cert.im.range().contains_zero() && Y_cert.im.range().contains_zero()) return false;
    }

    // Verify q1(X) != 0 and q2t(Y) != 0 (excludes 4 extraneous base points!)
    CTM2 q1_v = (c1 == 0) ? (CTM2(S.op_e1) + S.om_e1 * (X_cert * X_cert))
                          : (CTM2(S.om_e1) + S.op_e1 * (X_cert * X_cert));
    CTM2 q2_v = (c2 == 0) ? (CTM2(S.c2m) + S.mu * (Y_cert * Y_cert))
                          : (CTM2(S.mu)  + S.c2m * (Y_cert * Y_cert));
    if (!q1_v.nonzero() || !q2_v.nonzero()) return false;

    bool is_max = false;
    if (check_max) {
        auto deriv_err = [&](const Jet6& J, double r) -> double {
            double r2 = mul_up(r, r), r3 = mul_up(r2, r), r4 = mul_up(r3, r), r5 = mul_up(r4, r);
            double e2 = mul_up(add_up(mul_up(2.0, J.fxx.abs_hi()), add_up(J.fxy.abs_hi(), mul_up(2.0, J.fyy.abs_hi()))), r);
            double e3 = add_up(add_up(mul_up(3.0, mul_up(J.rem3[0], r2)), mul_up(4.0, mul_up(J.rem3[1], r3))),
                               add_up(mul_up(5.0, mul_up(J.rem3[2], r4)), mul_up(6.0, mul_up(J.rem3[3], r5))));
            return add_up(e2, e3);
        };
        double e1d = deriv_err(J1, rho), e2d = deriv_err(J2, rho);
        Iv a11 = J1.fx.re.range() + Iv(-e1d, e1d);
        Iv a12 = J1.fy.re.range() + Iv(-e1d, e1d);
        Iv a21 = J2.fx.re.range() + Iv(-e2d, e2d);
        Iv a22 = J2.fy.re.range() + Iv(-e2d, e2d);
        if (c1) { a11 = -a11; a12 = -a12; }
        if (c2) { a21 = -a21; a22 = -a22; }
        Iv det_iv = a11 * a22 - a12 * a21;
        if (a11.lo > 0.0 && a22.lo > 0.0 && det_iv.lo > 0.0) is_max = true;
    }
    out = {c1, c2, X_cert, Y_cert, is_max};
    return true;
}

inline bool coord_disjoint_tm2(int ch1, const CTM2& z1, int ch2, const CTM2& z2) {
    if (ch1 == ch2) return (z1 - z2).nonzero();
    return (z1 * z2 - CTM2(1.0)).nonzero();
}
inline bool roots_disjoint(const CertRoot& a, const CertRoot& b) {
    return coord_disjoint_tm2(a.c1, a.X, b.c1, b.X) || coord_disjoint_tm2(a.c2, a.Y, b.c2, b.Y);
}
inline CertRoot conj_root(const CertRoot& a) {
    return {a.c1, a.c2, conj_ctm2(a.X), conj_ctm2(a.Y), a.is_real_max};
}

// Fast midpoint root finder for P16(t) via 32-pt DFT + Aberth + 2D Newton polish
struct MidPair { complex<double> t, s; bool is_real; };
vector<MidPair> find_midpoint_roots(double d, double mu, double e1, double Om, double cI, double om) {
    double cO = cos(Om), sO = sin(Om), co = cos(om), so = sin(om);
    double Px = cO*co - sO*cI*so, Py = sO*co + cO*cI*so;
    double Qx = -cO*so - sO*cI*co, Qy = -sO*so + cO*cI*co;
    double d2 = d*d, e2 = 1.0 - mu*d2, c2m = 2.0 - mu*d2;

    auto eval_P16 = [&](complex<double> t) -> complex<double> {
        complex<double> t2 = t*t;
        complex<double> q1 = (1.0+e1) + (1.0-e1)*t2;
        complex<double> T1x = -2.0*t, T1y = (1.0+e1) - (1.0-e1)*t2;
        complex<double> U1x = 1.0 - t2, U1y = 2.0*t;
        complex<double> PT1 = Px*T1x + Py*T1y, QT1 = Qx*T1x + Qy*T1y;
        complex<double> PU1 = Px*U1x + Py*U1y, QU1 = Qx*U1x + Qy*U1y;
        complex<double> a2 = -q1*PT1 - 2.0*e1*t*(1.0+t2)*mu;
        complex<double> a1 = 2.0*d*q1*QT1;
        complex<double> a0 = d2*q1*PT1 - 2.0*e1*t*(1.0+t2)*c2m;
        complex<double> b4 = -mu*mu*d*QU1;
        complex<double> b3 = -2.0*mu*PU1 - 2.0*e2*q1;
        complex<double> b1 = -2.0*c2m*PU1 - 2.0*e2*d2*q1;
        complex<double> b0 = c2m*c2m*d*QU1;
        // 6x6 Sylvester det
        complex<double> M[6][6] = {
            {a2, a1, a0, 0, 0, 0},
            {0, a2, a1, a0, 0, 0},
            {0, 0, a2, a1, a0, 0},
            {0, 0, 0, a2, a1, a0},
            {b4, b3, 0, b1, b0, 0},
            {0, b4, b3, 0, b1, b0}
        };
        complex<double> det = 1.0;
        for (int i = 0; i < 6; ++i) {
            int piv = i; double mv = abs(M[i][i]);
            for (int r = i+1; r < 6; ++r) if (abs(M[r][i]) > mv) { mv = abs(M[r][i]); piv = r; }
            if (mv < 1e-30) return 0.0;
            if (piv != i) { for (int c = i; c < 6; ++c) swap(M[i][c], M[piv][c]); det = -det; }
            det *= M[i][i];
            for (int r = i+1; r < 6; ++r) {
                complex<double> f = M[r][i] / M[i][i];
                for (int c = i+1; c < 6; ++c) M[r][c] -= f * M[i][c];
            }
        }
        return det / (q1 * q1);
    };

    constexpr int N = 32; constexpr double R = 1.13;
    complex<double> vals[N];
    for (int k = 0; k < N; ++k) {
        double th = TWO_PI_D * k / N;
        vals[k] = eval_P16({R*cos(th), R*sin(th)});
    }
    double cs[17], maxc = 0.0, rp = 1.0;
    for (int j = 0; j <= 16; ++j) {
        double re = 0.0;
        for (int k = 0; k < N; ++k) {
            double th = -TWO_PI_D * ((j * k) % N) / N;
            re += vals[k].real()*cos(th) - vals[k].imag()*sin(th);
        }
        cs[j] = re / (N * rp); maxc = max(maxc, fabs(cs[j])); rp *= R;
    }
    int deg = 16;
    while (deg > 0 && fabs(cs[deg]) < 1e-11 * maxc) deg--;
    if (deg < 2) return {};
    complex<double> c[17], rs[16];
    for (int j = 0; j <= deg; ++j) c[j] = cs[j] / cs[deg];
    for (int k = 0; k < deg; ++k) {
        double a = TWO_PI_D * (k + 0.137) / deg, r = 0.7 + 0.4 * (k % 3);
        rs[k] = {r*cos(a), r*sin(a)};
    }
    for (int it = 0; it < 90; ++it) {
        double md = 0.0;
        for (int i = 0; i < deg; ++i) {
            complex<double> z = rs[i], pv = c[deg], dpv = 0.0;
            for (int m = deg-1; m >= 0; --m) { dpv = dpv*z + pv; pv = pv*z + c[m]; }
            if (abs(pv) < 1e-15) continue;
            complex<double> w = pv/dpv, sm = 0.0;
            for (int j = 0; j < deg; ++j) if (j != i) sm += 1.0/(z - rs[j]);
            complex<double> dz = w/(1.0 - w*sm);
            double rel = abs(dz)/max(1.0, abs(z));
            if (rel > 0.6) dz *= 0.6/rel;
            rs[i] -= dz; md = max(md, rel);
        }
        if (md < 1e-11) break;
    }
    // Recover s for each t (keep UHP complex roots + real roots)
    vector<MidPair> out;
    for (int ri = 0; ri < deg; ++ri) {
        complex<double> t = rs[ri];
        if (t.imag() < -1e-4) continue;
        complex<double> t2 = t*t;
        complex<double> q1 = (1.0+e1) + (1.0-e1)*t2;
        complex<double> T1x = -2.0*t, T1y = (1.0+e1) - (1.0-e1)*t2;
        complex<double> U1x = 1.0 - t2, U1y = 2.0*t;
        complex<double> PT1 = Px*T1x + Py*T1y, QT1 = Qx*T1x + Qy*T1y;
        complex<double> PU1 = Px*U1x + Py*U1y, QU1 = Qx*U1x + Qy*U1y;
        complex<double> a2 = -q1*PT1 - 2.0*e1*t*(1.0+t2)*mu;
        complex<double> a1 = 2.0*d*q1*QT1;
        complex<double> a0 = d2*q1*PT1 - 2.0*e1*t*(1.0+t2)*c2m;
        complex<double> b4 = -mu*mu*d*QU1;
        complex<double> b3 = -2.0*mu*PU1 - 2.0*e2*q1;
        complex<double> b1 = -2.0*c2m*PU1 - 2.0*e2*d2*q1;
        complex<double> b0 = c2m*c2m*d*QU1;
        // Solve quadratic a2*s^2 + a1*s + a0 = 0
        complex<double> s_cand[2];
        int ns = 0;
        if (abs(a2) > 1e-12 * (abs(a1) + abs(a0) + 1e-30)) {
            complex<double> disc = sqrt(a1*a1 - 4.0*a2*a0);
            s_cand[0] = (-a1 + disc) / (2.0 * a2);
            s_cand[1] = (-a1 - disc) / (2.0 * a2);
            ns = 2;
        } else if (abs(a1) > 1e-12) {
            s_cand[0] = -a0 / a1; ns = 1;
        }
        complex<double> best_s = 0.0; double best_e = 1e30;
        for (int k = 0; k < ns; ++k) {
            complex<double> s = s_cand[k], s2 = s*s;
            double e = abs(((b4*s + b3)*s2 + b1)*s + b0) / (1.0 + pow(abs(s), 4));
            if (e < best_e) { best_e = e; best_s = s; }
        }
        if (ns == 0 || best_e > 1e-3) continue;
        bool is_r = (fabs(t.imag()) < 1e-3 && fabs(best_s.imag()) < 1e-3);
        if (is_r) { t = complex<double>(t.real(), 0.0); best_s = complex<double>(best_s.real(), 0.0); }
        bool dup = false;
        for (const auto& q : out)
            if (abs(t - q.t) + abs(best_s - q.s) < 1e-3 || abs(t - conj(q.t)) + abs(best_s - conj(q.s)) < 1e-3) { dup = true; break; }
        if (!dup) out.push_back({t, best_s, is_r});
    }
    return out;
}

// Returns: 0 = fail, 1 = 8A only (2 cplx), 2 = 8A+8B via 3 cplx, 3 = 8A+8B via 2 cplx + 2 max
int try_cert_box(const Iv box[6], const vector<MidPair>& cands) {
    Sys6D S = build_sys6d(box);
    vector<CertRoot> cplx, maxs;
    for (const auto& r : cands) {
        if (r.is_real) continue;
        int c1 = (abs(r.t) > 1.25) ? 1 : 0;
        int c2 = (abs(r.s) > 1.25) ? 1 : 0;
        complex<double> x0 = c1 ? (1.0 / r.t) : r.t;
        complex<double> y0 = c2 ? (1.0 / r.s) : r.s;
        CertRoot cr;
        if (!tm2_banach_6d(S, c1, c2, x0, y0, true, false, cr)) continue;
        CertRoot cr_bar = conj_root(cr);
        bool clash = false;
        for (const auto& c0 : cplx)
            if (!roots_disjoint(cr, c0) || !roots_disjoint(cr_bar, c0)) { clash = true; break; }
        if (!clash) {
            cplx.push_back(cr);
            if (cplx.size() >= 3) return 2;
        }
    }
    if (cplx.size() < 2) return 0;
    // Try certifying 2 distinct strict real maxima!
    for (const auto& r : cands) {
        if (!r.is_real) continue;
        int c1 = (abs(r.t) > 1.25) ? 1 : 0;
        int c2 = (abs(r.s) > 1.25) ? 1 : 0;
        complex<double> x0 = c1 ? (1.0 / r.t) : r.t;
        complex<double> y0 = c2 ? (1.0 / r.s) : r.s;
        CertRoot cr;
        if (!tm2_banach_6d(S, c1, c2, x0, y0, false, true, cr)) continue;
        if (!cr.is_real_max) continue;
        bool clash = false;
        for (const auto& m0 : maxs)
            if (!roots_disjoint(cr, m0)) { clash = true; break; }
        if (!clash) {
            maxs.push_back(cr);
            if (maxs.size() >= 2) return 3;
        }
    }
    return 1; // 8A certified, 8B needs Case (iii) fold or deeper split
}

int main() {
    auto t0 = chrono::steady_clock::now();
    constexpr int NSAMP = 2000;
    vector<array<double, 6>> pts(NSAMP);
    mt19937_64 rng(42);
    uniform_real_distribution<double> u01(0.0, 1.0);
    for (int i = 0; i < NSAMP; ++i) {
        pts[i] = {u01(rng), u01(rng), 0.05 + 0.95*u01(rng), HALF_PI_LO*u01(rng), u01(rng), TWO_PI_LO*u01(rng)};
    }

    // Measure max certifiable hw in {0.20, 0.14, 0.10, 0.07, 0.05, 0.035, 0.025, 0.015, 0.008, 0.004}
    static constexpr double HWS[] = {0.20, 0.14, 0.10, 0.07, 0.05, 0.035, 0.025, 0.015, 0.008, 0.004, 0.002};
    static constexpr int NHW = 11;
    vector<double> hw_8a(NSAMP, 0.0), hw_8b(NSAMP, 0.0);
    vector<int> mode_8b(NSAMP, 0);
    atomic<long long> total_calls{0};

    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp for schedule(dynamic, 16)
        for (int i = 0; i < NSAMP; ++i) {
            auto p = pts[i];
            fesetround(FE_TONEAREST);
            auto cands = find_midpoint_roots(p[0], p[1], p[2], p[3], p[4], p[5]);
            fesetround(FE_UPWARD);
            for (int hi = 0; hi < NHW; ++hi) {
                double h = HWS[hi];
                Iv box[6];
                for (int k = 0; k < 6; ++k) box[k] = Iv(p[k] - h, p[k] + h);
                int r = try_cert_box(box, cands);
                total_calls++;
                if (r >= 1 && hw_8a[i] == 0.0) hw_8a[i] = h;
                if (r >= 2) { hw_8b[i] = h; mode_8b[i] = r; break; }
            }
        }
        fesetround(FE_TONEAREST);
    }

    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "=== 6D CHART I TM2-BANACH X-RAY BENCHMARK (" << NSAMP << " random pts) ===\n";
    cout << "  Wall time: " << fixed << setprecision(2) << secs << " s ("
         << total_calls.load() << " 6D TM2-Banach calls => "
         << setprecision(1) << (secs * 1e6 * 18.0 / total_calls.load()) << " us/box/core)\n";

    auto summarize = [&](const char* label, vector<double> v) {
        sort(v.begin(), v.end());
        int n0 = 0; for (double x : v) if (x == 0.0) n0++;
        cout << "  " << label << fixed << setprecision(4) << ": failed(<0.002)=" << n0 << "/" << NSAMP
             << " | p01=" << v[NSAMP/100] << " p05=" << v[NSAMP/20] << " p10=" << v[NSAMP/10]
             << " p25=" << v[NSAMP/4] << " MEDIAN=" << v[NSAMP/2] << " p75=" << v[3*NSAMP/4] << "\n";
    };
    summarize("8A (2cplx)             ", hw_8a);
    summarize("8A+8B (3cplx OR 2max)  ", hw_8b);
    int c3 = 0, c2m = 0, c1 = 0, c0 = 0;
    for (int i = 0; i < NSAMP; ++i) {
        if (mode_8b[i] == 2) c3++;
        else if (mode_8b[i] == 3) c2m++;
        else if (hw_8a[i] > 0.0) c1++;
        else c0++;
    }
    cout << "  8B breakdown: 3cplx=" << c3 << ", 2cplx+2max=" << c2m << ", 8A-only(Case iii)=" << c1 << ", 8A-fail=" << c0 << "\n";
    // Print sample 8A-only and 8A-fail points!
    int printed = 0;
    for (int i = 0; i < NSAMP && printed < 8; ++i) {
        if (mode_8b[i] == 0) {
            auto p = pts[i];
            cout << "  HARD PT (8A_hw=" << hw_8a[i] << "): d=" << setprecision(3) << p[0]
                 << " mu=" << p[1] << " e1=" << p[2] << " Om=" << p[3] << " cI=" << p[4] << " om=" << p[5] << "\n";
            printed++;
        }
    }
    return 0;
}
