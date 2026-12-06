// 100% Rigorous IEEE-754 Directed-Rounding Quasi-Homogeneous Blow-Up Certificate for the
// 3D Confocal Parabola Multiplicity-7 Real Cusp:
//   B_cusp(lam0) cap {eps <= eps_max}:
//     eps in (0, min(lam0, eps_max)], |1 - 2*Py^2| <= lam0^4, |Px + 2*eps^2| <= lam0^6,
//     |eps*Qx| <= lam0^7, |eps*Qy| <= |Py|*lam0^5.
//   By exact symmetry (t, s, Py, Qy) -> (-t, s, -Py, -Qy), WLOG Py > 0.
//
// Proof structure (100% rigorous, zero truncation error):
//   Lemma 1 (Startup FE_UPWARD 2D Banach contraction):
//     On D = {|t - i| <= r_t, |s|/lam <= r_u} (r_t = 0.05, r_u = 0.14), the system
//     F1 = F2 = 0 has a unique solution (t*, s*) with Im(t*) >= 0.95 > 0 and |s*|/lam <= 0.14.
//     Hence 2 non-real solutions (t*, s*) and conj(t*, s*), both with |s|/lam <= 0.14.
//   Lemma 2 (9-Face Quasi-Homogeneous Blow-Up on S9(lam*u) / lam^9):
//     Setting lam = max(eps, |1-2Py^2|^(1/4), |eps*Qy/Py|^(1/5), |Px+2eps^2|^(1/6), |eps*Qx|^(1/7)),
//     eh = eps/lam in [0,1], d0..d3 in [-1,1] with max(eh, |d0|,|d1|,|d2|,|d3|) = 1, and mu = lam^4:
//     S9(lam*u) / lam^9 is an EXACT polynomial in (u, mu, eh, d0, d1, d2, d3) with zero square roots
//     (10 exact mu^0 terms + 25 exact mu^1 terms + 200 exact-dyadic tail groups for m >= 8).
//     On EVERY box of all 9 faces x mu in [0, lam0^4] (intersected with lam*eh <= eps_max),
//     we certify Wind(S9(lam*u)/lam^9, C_UHP) >= 1 on a circle C_UHP strictly inside Im(u) > 0.16 > 0.14.
//     Since A2(s) = -Px*s + q0 and A1(s) = 2(Py*s - q1) vanish only on R (and F1 is monic in t),
//     every root in C_UHP lifts with multiplicity to a non-real solution (t, s) with |s|/lam > 0.16 > 0.14,
//     strictly disjoint from (t*, s*) and conj(t*, s*).
//     Total: >= 4 non-real solutions => <= 5 real solutions (counted with multiplicity)!
//
// Compile:
//   g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
//       cert_parabola_cusp.cpp -o cert_parabola_cusp

#pragma STDC FENV_ACCESS ON
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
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
inline double sub_dn(double a, double b) { double na = b, nb = a; asm("" : "+x"(na), "+x"(nb)); double r = na - nb; asm("" : "+x"(r)); return -r; }
inline double mul_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a * b; asm("" : "+x"(r)); return r; }
inline double mul_dn(double a, double b) { double na = -a; asm("" : "+x"(na), "+x"(b)); double r = na * b; asm("" : "+x"(r)); return -r; }
inline double div_up(double a, double b) { asm("" : "+x"(a), "+x"(b)); double r = a / b; asm("" : "+x"(r)); return r; }
inline double div_dn(double a, double b) { double na = -a; asm("" : "+x"(na), "+x"(b)); double r = na / b; asm("" : "+x"(r)); return -r; }
inline double sqrt_up(double a) { asm("" : "+x"(a)); double r = sqrt(a); asm("" : "+x"(r)); return r; }
inline double sqrt_dn(double a) {
    if (a <= 0.0) return 0.0;
    double r = sqrt(a);
    for (int i = 0; i < 4; ++i) r = nextafter(r, 0.0);
    while (mul_up(r, r) > a) r = nextafter(r, 0.0);
    return r;
}

inline double pow_up(double a, int p) {
    double r = 1.0;
    for (int i = 0; i < p; ++i) r = mul_up(r, a);
    return r;
}
inline double pow_dn(double a, int p) {
    double r = 1.0;
    for (int i = 0; i < p; ++i) r = mul_dn(r, a);
    return r;
}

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

// 2nd-order Taylor Model in 4 normalized face variables u_0..u_3 in [-1, 1]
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
inline TM2 iv_scale_tm2(const Iv& s, const TM2& a) {
    double sm = s.mid();
    TM2 r = sm * a;
    r.rem = r.rem + (s - Iv(sm)) * a.range();
    return r;
}
inline TM2 iv_to_tm2(const Iv& iv, int idx) {
    double m = iv.mid();
    double h = max(sub_up(iv.hi, m), sub_up(m, iv.lo));
    TM2 r(m); r.g[idx] = h; return r;
}

// Exact dyadic rational m >= 8 tail groups of S9(lam*u) / lam^9: {uk, m, eh_pow, L1_coeff}
// Generated & verified over exact Q (all 200 coefficients are exact half-integers -> exact in double!)
struct TailGroup { int uk, m, eh; double c; };
static constexpr TailGroup TAIL_GROUPS[] = {
  {0, 8, 0, 2}, {0, 8, 2, 2}, {0, 12, 0, 6}, {0, 12, 2, 8}, {0, 12, 4, 4},
  {0, 16, 2, 8}, {0, 16, 4, 12.5}, {0, 16, 6, 2}, {0, 20, 2, 6}, {0, 20, 4, 1.5},
  {0, 20, 6, 2}, {0, 20, 8, 4}, {0, 24, 4, 1}, {0, 24, 6, 4}, {0, 28, 4, 1},
  {1, 8, 0, 6}, {1, 8, 2, 22}, {1, 8, 4, 21}, {1, 8, 6, 4}, {1, 12, 0, 18},
  {1, 12, 2, 22}, {1, 12, 4, 27}, {1, 12, 6, 41}, {1, 12, 8, 8}, {1, 16, 0, 20},
  {1, 16, 2, 14}, {1, 16, 4, 48.5}, {1, 16, 6, 9}, {1, 16, 8, 8}, {1, 16, 10, 20},
  {1, 20, 0, 24}, {1, 20, 2, 14}, {1, 20, 4, 6.5}, {1, 20, 6, 8}, {1, 20, 8, 32},
  {1, 24, 2, 2}, {1, 24, 4, 14}, {1, 24, 6, 17}, {1, 28, 2, 6}, {1, 28, 4, 3},
  {2, 8, 0, 18}, {2, 8, 2, 28}, {2, 8, 4, 42}, {2, 8, 6, 18}, {2, 8, 8, 50},
  {2, 8, 10, 8}, {2, 12, 0, 60}, {2, 12, 2, 52}, {2, 12, 4, 25}, {2, 12, 6, 96},
  {2, 12, 8, 14}, {2, 12, 10, 8}, {2, 12, 12, 32}, {2, 16, 0, 56}, {2, 16, 2, 85},
  {2, 16, 4, 63.5}, {2, 16, 6, 24}, {2, 16, 8, 12}, {2, 16, 10, 72}, {2, 20, 0, 50},
  {2, 20, 2, 15}, {2, 20, 4, 21.5}, {2, 20, 6, 70}, {2, 20, 8, 60}, {2, 24, 0, 2},
  {2, 24, 2, 6}, {2, 24, 4, 69}, {2, 24, 6, 22}, {2, 28, 0, 6}, {2, 28, 2, 18},
  {2, 28, 4, 3}, {3, 8, 0, 34}, {3, 8, 2, 68}, {3, 8, 4, 47}, {3, 8, 8, 58},
  {3, 8, 10, 4}, {3, 8, 14, 16}, {3, 12, 0, 66}, {3, 12, 2, 98}, {3, 12, 4, 122},
  {3, 12, 6, 75}, {3, 12, 8, 22}, {3, 12, 12, 48}, {3, 16, 0, 46}, {3, 16, 2, 151},
  {3, 16, 4, 47.5}, {3, 16, 6, 43}, {3, 16, 8, 124}, {3, 16, 10, 56}, {3, 20, 0, 50},
  {3, 20, 2, 19}, {3, 20, 4, 28.5}, {3, 20, 6, 204}, {3, 20, 8, 32}, {3, 24, 0, 8},
  {3, 24, 2, 42}, {3, 24, 4, 111}, {3, 24, 6, 9}, {3, 28, 0, 20}, {3, 28, 2, 20},
  {3, 28, 4, 1}, {4, 8, 0, 12}, {4, 8, 2, 82}, {4, 8, 4, 52}, {4, 8, 6, 104},
  {4, 8, 8, 16}, {4, 12, 0, 40}, {4, 12, 2, 58}, {4, 12, 4, 182}, {4, 12, 6, 36},
  {4, 12, 8, 16}, {4, 12, 10, 112}, {4, 16, 0, 36.5}, {4, 16, 2, 123}, {4, 16, 4, 32},
  {4, 16, 6, 24}, {4, 16, 8, 248}, {4, 20, 0, 30.5}, {4, 20, 2, 31}, {4, 20, 4, 104},
  {4, 20, 6, 204}, {4, 24, 0, 11}, {4, 24, 2, 102}, {4, 24, 4, 74}, {4, 28, 0, 27},
  {4, 28, 2, 10}, {5, 8, 0, 19}, {5, 8, 2, 40}, {5, 8, 6, 108}, {5, 8, 8, 8},
  {5, 8, 12, 48}, {5, 12, 0, 31}, {5, 12, 2, 61}, {5, 12, 4, 112}, {5, 12, 6, 12},
  {5, 12, 10, 128}, {5, 16, 0, 34.5}, {5, 16, 2, 62}, {5, 16, 4, 30}, {5, 16, 6, 140},
  {5, 16, 8, 136}, {5, 20, 0, 13.5}, {5, 20, 2, 25}, {5, 20, 4, 216}, {5, 20, 6, 72},
  {5, 24, 0, 10}, {5, 24, 2, 111}, {5, 24, 4, 19}, {5, 28, 0, 19}, {5, 28, 2, 2},
  {6, 8, 0, 20}, {6, 8, 2, 26}, {6, 8, 4, 66}, {6, 8, 6, 8}, {6, 12, 0, 13},
  {6, 12, 2, 76}, {6, 12, 4, 22}, {6, 12, 6, 8}, {6, 12, 8, 128}, {6, 16, 0, 21.5},
  {6, 16, 2, 16}, {6, 16, 4, 12}, {6, 16, 6, 248}, {6, 20, 0, 3.5}, {6, 20, 2, 30},
  {6, 20, 4, 180}, {6, 24, 0, 13}, {6, 24, 2, 58}, {6, 28, 0, 7}, {7, 8, 0, 5},
  {7, 8, 4, 58}, {7, 8, 6, 4}, {7, 8, 10, 48}, {7, 12, 0, 4}, {7, 12, 2, 31},
  {7, 12, 4, 6}, {7, 12, 8, 112}, {7, 16, 0, 5.5}, {7, 16, 2, 3}, {7, 16, 4, 52},
  {7, 16, 6, 104}, {7, 20, 0, 0.5}, {7, 20, 2, 52}, {7, 20, 4, 48}, {7, 24, 0, 13},
  {7, 24, 2, 11}, {7, 28, 0, 1}, {8, 8, 2, 12}, {8, 12, 0, 6}, {8, 12, 6, 48},
  {8, 16, 4, 72}, {8, 20, 2, 36}, {8, 24, 0, 6}, {9, 8, 2, 8}, {9, 8, 8, 16},
  {9, 12, 0, 2}, {9, 12, 6, 32}, {9, 16, 4, 24}, {9, 20, 2, 8}, {9, 24, 0, 1}
};

struct Poly9_TM2 {
    TM2 c[10];
    Iv civ[10];
    double cmid[10];
};

struct Box {
    int face; // 0: eh=1; 1,2: d0=+-1; 3,4: d1=+-1; 5,6: d2=+-1; 7,8: d3=+-1
    Iv v[4];
    Iv lam;   // lambda in [lam.lo, lam.hi]
    int depth;
};

// Lemma 1: 100% rigorous FE_UPWARD verification that (t*, s*) exists near (i, 0) with |s*|/lam <= r_u!
bool verify_lemma1_contraction(double lam0, double eps_max, double r_t, double r_u) {
    fesetround(FE_UPWARD);
    double l4 = pow_up(lam0, 4), l5 = pow_up(lam0, 5), l6 = pow_up(lam0, 6), l7 = pow_up(lam0, 7);
    double l2 = mul_up(lam0, lam0);
    double e2 = mul_up(eps_max, eps_max);
    double py_lo = sqrt_dn(div_dn(sub_dn(1.0, l4), 2.0));
    double py_hi = sqrt_up(div_up(add_up(1.0, l4), 2.0));
    double px_hi = add_up(mul_up(2.0, e2), l6);
    double q0_div_l = l6;
    double q1_div_l = mul_up(py_hi, l4);
    double q0_hi = l7;
    double q1_hi = mul_up(py_hi, l5);

    double op_rt = add_up(1.0, r_t);
    double one_plus_t2 = add_up(1.0, mul_up(op_rt, op_rt));
    double e2_lu2 = add_up(e2, mul_up(l2, mul_up(r_u, r_u)));
    double q_term = add_up(mul_up(op_rt, q0_hi), q1_hi);
    double p_term = add_up(mul_up(op_rt, px_hi), py_hi);

    // Self-map bounds: |Phi1| < r_t and |Phi2| < r_u
    double phi1_hi = mul_up(0.5, add_up(add_up(mul_up(3.0, mul_up(r_t, r_t)), pow_up(r_t, 3)),
                     add_up(mul_up(e2_lu2, p_term), mul_up(2.0, mul_up(lam0, mul_up(r_u, q_term))))));
    double num2_hi = add_up(add_up(mul_up(one_plus_t2, q0_div_l), mul_up(2.0, mul_up(op_rt, q1_div_l))),
                     mul_up(r_u, add_up(add_up(mul_up(l2, mul_up(r_u, r_u)), e2),
                     add_up(mul_up(one_plus_t2, px_hi), mul_up(2.0, mul_up(r_t, py_hi))))));
    double phi2_hi = div_up(num2_hi, mul_dn(2.0, py_lo));

    // Contraction bounds in weighted L_inf norm max(|delta|/r_t, |u|/r_u)
    double d1_dt = mul_up(0.5, add_up(add_up(mul_up(6.0, r_t), mul_up(3.0, mul_up(r_t, r_t))),
                   add_up(mul_up(e2_lu2, px_hi), mul_up(2.0, mul_up(lam0, mul_up(r_u, q0_hi))))));
    double d1_du = mul_up(0.5, add_up(mul_up(2.0, mul_up(l2, mul_up(r_u, p_term))),
                   mul_up(2.0, mul_up(lam0, q_term))));
    double d2_dt = div_up(add_up(add_up(mul_up(2.0, mul_up(op_rt, q0_div_l)), mul_up(2.0, q1_div_l)),
                   mul_up(r_u, add_up(mul_up(2.0, mul_up(op_rt, px_hi)), mul_up(2.0, py_hi)))),
                   mul_dn(2.0, py_lo));
    double d2_du = div_up(add_up(add_up(mul_up(3.0, mul_up(l2, mul_up(r_u, r_u))), e2),
                   add_up(mul_up(one_plus_t2, px_hi), mul_up(2.0, mul_up(r_t, py_hi)))),
                   mul_dn(2.0, py_lo));

    double L1 = add_up(d1_dt, mul_up(div_up(r_u, r_t), d1_du));
    double L2 = add_up(mul_up(div_up(r_t, r_u), d2_dt), d2_du);
    bool ok = (phi1_hi < r_t) && (phi2_hi < r_u) && (L1 < 1.0) && (L2 < 1.0);
    fesetround(FE_TONEAREST);
    cout << "  Lemma 1 (2D Banach at (i,0), r_t=" << r_t << ", r_u=" << r_u << "): "
         << "|Phi1|<=" << fixed << setprecision(5) << phi1_hi << " (<" << r_t << "), "
         << "|Phi2|<=" << phi2_hi << " (<" << r_u << "), "
         << "L1<=" << L1 << ", L2<=" << L2 << " -> " << (ok ? "PROVED!" : "FAILED!") << "\n";
    return ok;
}

inline Poly9_TM2 build_S9_cusp(const Box& b, double eps_max) {
    TM2 eh, d0, d1, d2, d3;
    TM2 t[4];
    for (int i = 0; i < 4; ++i) t[i] = iv_to_tm2(b.v[i], i);
    switch (b.face) {
        case 0: eh = TM2(1.0);  d0 = t[0]; d1 = t[1]; d2 = t[2]; d3 = t[3]; break;
        case 1: eh = t[0]; d0 = TM2(1.0);  d1 = t[1]; d2 = t[2]; d3 = t[3]; break;
        case 2: eh = t[0]; d0 = TM2(-1.0); d1 = t[1]; d2 = t[2]; d3 = t[3]; break;
        case 3: eh = t[0]; d0 = t[1]; d1 = TM2(1.0);  d2 = t[2]; d3 = t[3]; break;
        case 4: eh = t[0]; d0 = t[1]; d1 = TM2(-1.0); d2 = t[2]; d3 = t[3]; break;
        case 5: eh = t[0]; d0 = t[1]; d1 = t[2]; d2 = TM2(1.0);  d3 = t[3]; break;
        case 6: eh = t[0]; d0 = t[1]; d1 = t[2]; d2 = TM2(-1.0); d3 = t[3]; break;
        case 7: eh = t[0]; d0 = t[1]; d1 = t[2]; d2 = t[3]; d3 = TM2(1.0);  break;
        case 8: eh = t[0]; d0 = t[1]; d1 = t[2]; d2 = t[3]; d3 = TM2(-1.0); break;
    }

    TM2 eh2 = eh * eh, eh4 = eh2 * eh2, eh6 = eh4 * eh2, eh8 = eh4 * eh4, eh10 = eh8 * eh2;
    TM2 d2_2 = d2 * d2, d3_2 = d3 * d3;

    // Exact mu^0 (leading lam^9) coefficients (10 terms total!)
    TM2 c0[10];
    c0[0] = TM2(0.0);
    c0[1] = TM2(0.0);
    c0[2] = (-2.0) * d0 - 2.0 * (eh2 * d2);
    c0[3] = 2.0 * d1 - 2.0 * (eh2 * d3) + 5.0 * eh6;
    c0[4] = 6.0 * d2;
    c0[5] = 2.0 * d3 - 9.0 * eh4;
    c0[6] = TM2(0.0);
    c0[7] = 3.0 * eh2;
    c0[8] = TM2(0.0);
    c0[9] = TM2(1.0);

    // Exact mu^1 (lam^13) coefficients (25 terms total!)
    TM2 c1[10];
    c1[0] = TM2(0.0);
    c1[1] = 4.0 * (d0 * d2) + 4.0 * (eh2 * d2_2);
    c1[2] = (-4.0) * (d1 * d2) + 2.0 * (d0 * d3) + 8.0 * ((eh2 * d2) * d3) - 4.0 * (eh4 * d0) - 18.0 * (eh6 * d2);
    c1[3] = (-16.0) * d2_2 - 2.0 * (d1 * d3) + 2.0 * (eh2 * d3_2) + 2.0 * (eh4 * d1) - 14.0 * (eh6 * d3) + 20.0 * eh10;
    c1[4] = (-16.0) * (d2 * d3) - 2.0 * (eh2 * d0) + 52.0 * (eh4 * d2);
    c1[5] = (-2.0) * d3_2 + 2.0 * (eh2 * d1) + 24.0 * (eh4 * d3) - 48.0 * eh8;
    c1[6] = 2.0 * d0 - 26.0 * (eh2 * d2);
    c1[7] = (-10.0) * (eh2 * d3) + 36.0 * eh6;
    c1[8] = TM2(0.0);
    c1[9] = (-8.0) * eh4;

    Iv mu(pow_dn(b.lam.lo, 4), pow_up(b.lam.hi, 4));

    // Exact box-specific FE_UPWARD tail bound for all m >= 8 terms!
    double eh_hi = (b.face == 0) ? 1.0 : b.v[0].hi;
    double lam_hi = b.lam.hi;
    double eps_hi = min(eps_max, mul_up(lam_hi, eh_hi));
    double tail[10] = {0,0,0,0,0,0,0,0,0,0};
    for (const auto& tg : TAIL_GROUPS) {
        int a = min(tg.m, tg.eh);
        double term = mul_up(tg.c, mul_up(pow_up(eps_hi, a), mul_up(pow_up(lam_hi, tg.m - a), pow_up(eh_hi, tg.eh - a))));
        tail[tg.uk] = add_up(tail[tg.uk], term);
    }

    Poly9_TM2 out;
    for (int k = 0; k <= 9; ++k) {
        TM2 v = c0[k] + iv_scale_tm2(mu, c1[k]);
        v.rem = v.rem + Iv(-tail[k], tail[k]);
        out.c[k] = v;
        out.civ[k] = v.range();
        out.cmid[k] = v.c;
    }
    return out;
}

// Startup sanity check: compare exact Poly9_TM2 enclosure against direct 3x3 Bezoutian S9(lam*u)/lam^9!
void verify_formula_self_test(double eps_max) {
    fesetround(FE_UPWARD);
    double tests[4][6] = {
        {0.08, 1.0,  0.7, -0.5,  0.6, -0.8},
        {0.35, 0.2, -0.9,  1.0, -0.4,  0.5},
        {0.44, 0.15, 0.4,  0.3,  1.0, -0.7},
        {0.45, 0.12,-0.6,  0.8, -0.5,  1.0}
    };
    for (int ti = 0; ti < 4; ++ti) {
        double lam = tests[ti][0], eh = tests[ti][1], d0 = tests[ti][2], d1 = tests[ti][3], d2 = tests[ti][4], d3 = tests[ti][5];
        Box b; b.face = 0; b.lam = Iv(lam);
        if (eh == 1.0) { b.face = 0; b.v[0]=Iv(d0); b.v[1]=Iv(d1); b.v[2]=Iv(d2); b.v[3]=Iv(d3); }
        else if (d1 == 1.0) { b.face = 3; b.v[0]=Iv(eh); b.v[1]=Iv(d0); b.v[2]=Iv(d2); b.v[3]=Iv(d3); }
        else if (d2 == 1.0) { b.face = 5; b.v[0]=Iv(eh); b.v[1]=Iv(d0); b.v[2]=Iv(d1); b.v[3]=Iv(d3); }
        else { b.face = 7; b.v[0]=Iv(eh); b.v[1]=Iv(d0); b.v[2]=Iv(d1); b.v[3]=Iv(d2); }
        Poly9_TM2 P = build_S9_cusp(b, eps_max);
        // Evaluate at u = 0.7 + 0.9i directly via Sylvester det
        fesetround(FE_TONEAREST);
        complex<double> u(0.7, 0.9), s = lam * u;
        double eps = lam * eh, Px = -2*eps*eps + pow(lam,6)*d1, Py = sqrt((1.0 - pow(lam,4)*d3)/2.0);
        double q0 = pow(lam,7)*d0, q1 = Py*pow(lam,5)*d2;
        complex<double> A2 = -Px*s + q0, A1 = 2.0*(Py*s - q1), A0 = s*s*s + (eps*eps + Px)*s - q0;
        complex<double> B1 = -Px*s*s + 2.0*q0*s + (1.0 + eps*eps*Px), B0 = Py*s*s - 2.0*q1*s - eps*eps*Py;
        complex<double> c00 = A0 - A2*B1, c01 = -(A2*B0 + A1*B1), c02 = -A1*B0, c12 = -A2*B0;
        complex<double> exact = (c00*(c00*A0 - c12*A1) - c01*(A1*A0 - c12*A2) + c02*(A1*A1 - c00*A2)) / pow(lam, 9);
        complex<double> approx = 0.0, uk = 1.0;
        double err_rad = 0.0;
        for (int k = 0; k <= 9; ++k) {
            approx += P.cmid[k] * uk;
            err_rad += 0.5 * (P.civ[k].hi - P.civ[k].lo) * abs(uk);
            uk *= u;
        }
        assert(abs(exact - approx) <= err_rad + 1e-12);
        fesetround(FE_UPWARD);
    }
    fesetround(FE_TONEAREST);
    cout << "  Formula self-test vs exact Sylvester det: PASSED (4/4 points inside enclosure!)\n";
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

vector<complex<double>> find_roots_mid(const Poly9_TM2& P) {
    double c9 = P.cmid[9];
    if (fabs(c9) < 0.1) return {};
    complex<double> c[10], rs[9];
    for (int k = 0; k <= 9; ++k) c[k] = P.cmid[k] / c9;
    for (int k = 0; k < 9; ++k) {
        double a = TWO_PI_D * (k + 0.137) / 9.0, r = 0.7 + 0.4 * (k % 3);
        rs[k] = {r * cos(a), r * sin(a)};
    }
    for (int it = 0; it < 70; ++it) {
        double md = 0.0;
        for (int i = 0; i < 9; ++i) {
            complex<double> z = rs[i], pv = c[9], dpv = 0.0;
            for (int m = 8; m >= 0; --m) { dpv = dpv * z + pv; pv = pv * z + c[m]; }
            if (abs(pv) < 1e-15) continue;
            complex<double> w = pv / dpv, sm = 0.0;
            for (int j = 0; j < 9; ++j) if (j != i) sm += 1.0 / (z - rs[j]);
            complex<double> dz = w / (1.0 - w * sm);
            double rel = abs(dz) / max(1.0, abs(z));
            if (rel > 0.6) dz *= 0.6 / rel;
            rs[i] -= dz; md = max(md, rel);
        }
        if (md < 1e-10) break;
    }
    return vector<complex<double>>(rs, rs + 9);
}

bool certify_box(const Box& b, double eps_max, double im_floor) {
    // Prune boxes completely outside {lam * eh <= eps_max}
    double eh_lo = (b.face == 0) ? 1.0 : b.v[0].lo;
    if (mul_dn(b.lam.lo, eh_lo) > eps_max) return true;

    Poly9_TM2 S9 = build_S9_cusp(b, eps_max);
    vector<complex<double>> roots = find_roots_mid(S9);
    vector<complex<double>> up;
    for (auto z : roots) if (z.imag() > im_floor + 0.15) up.push_back(z);
    if (up.empty()) return false;
    // Sort by highest Im(u) first!
    sort(up.begin(), up.end(), [](complex<double> a, complex<double> b){ return a.imag() > b.imag(); });

    // Try enclosing highest UHP root(s) strictly inside {Im(u) > im_floor}!
    for (size_t i = 0; i < min<size_t>(3, up.size()); ++i) {
        complex<double> z = up[i];
        double max_rad = sub_dn(z.imag(), im_floor);
        if (max_rad <= 0.04) continue;
        double r_big = min(max_rad, 0.55 * z.imag());
        double r_iso = r_big;
        for (auto q : roots) {
            double d = abs(z - q);
            if (d > 1e-3) r_iso = min(r_iso, 0.45 * d);
        }
        if (r_big > 0.04 && sub_dn(z.imag(), r_big) > im_floor) {
            if (cert_winding_poly9_adapt(S9, z, r_big, 20, 4) >= 1) return true;
        }
        double r_mid = min(max_rad, 0.33 * z.imag());
        if (r_mid > 0.04 && sub_dn(z.imag(), r_mid) > im_floor) {
            if (cert_winding_poly9_adapt(S9, z, r_mid, 20, 4) >= 1) return true;
        }
        if (r_iso > 0.04 && r_iso < r_big - 0.02 && sub_dn(z.imag(), r_iso) > im_floor) {
            if (cert_winding_poly9_adapt(S9, z, r_iso, 16, 4) >= 1) return true;
        }
        // Upward-shifted circle keeps bottom far from origin/real axis where |P| is larger!
        complex<double> z_up(z.real(), z.imag() + 0.25);
        double r_up = 0.40;
        if (sub_dn(z_up.imag(), r_up) > im_floor) {
            if (cert_winding_poly9_adapt(S9, z_up, r_up, 20, 4) >= 1) return true;
        }
    }
    // Upward-shifted twin-root cluster circles (kills double UHP roots cleanly!)
    if (cert_winding_poly9_adapt(S9, {0.0, 1.30}, 0.72, 24, 5) >= 1) return true;
    if (cert_winding_poly9_adapt(S9, {0.0, 1.45}, 0.95, 24, 5) >= 1) return true;
    // Also try enclosing ALL UHP roots above im_floor together!
    if (up.size() >= 2) {
        complex<double> cen(0.0, 0.0);
        for (auto z : up) cen += z;
        cen /= (double)up.size();
        double maxd = 0.0;
        for (auto z : up) maxd = max(maxd, abs(z - cen));
        double max_rad = sub_dn(cen.imag(), im_floor);
        if (maxd + 0.04 < max_rad) {
            double rad = min(max_rad, maxd + 0.20);
            if (sub_dn(cen.imag(), rad) > im_floor && cert_winding_poly9_adapt(S9, cen, rad, 24, 5) >= 1) return true;
        }
    }
    return false;
}

int main(int argc, char** argv) {
    auto t0 = chrono::steady_clock::now();
    double lam0_max = (argc >= 2) ? atof(argv[1]) : 0.46;
    double eps_max  = (argc >= 3) ? atof(argv[2]) : 0.086;
    int max_depth   = (argc >= 4) ? atoi(argv[3]) : 18;
    constexpr double r_t = 0.05, r_u = 0.14, im_floor = 0.16;

    cout << "=== 100% RIGOROUS IEEE-754 BLOW-UP CERTIFICATE: 3D CONFOCAL PARABOLA MULT-7 CUSP ===\n";
    cout << "Domain: 9 faces of 5D L_inf half-sphere x lam in [0, " << lam0_max
         << "] cap {eps <= " << eps_max << "}, max_depth=" << max_depth << "\n";

    if (!verify_lemma1_contraction(lam0_max, eps_max, r_t, r_u)) return 1;
    verify_formula_self_test(eps_max);
    cout << flush;

    vector<Box> init_boxes;
    int n_u = 2; // 2^4 = 16 boxes/face for Face 0; 2*4^3 or 2^4 = 16 -> 144 initial boxes
    for (int f = 0; f < 9; ++f) {
        double a0 = (f == 0) ? -1.0 : 0.0;
        double lmax = (f == 0) ? min(lam0_max, eps_max) : lam0_max;
        for (int i0 = 0; i0 < n_u; ++i0) {
            Iv iv0(a0 + (1.0 - a0) * i0 / n_u, a0 + (1.0 - a0) * (i0 + 1) / n_u);
            for (int i1 = 0; i1 < n_u; ++i1) {
                Iv iv1(-1.0 + 2.0 * i1 / n_u, -1.0 + 2.0 * (i1 + 1) / n_u);
                for (int i2 = 0; i2 < n_u; ++i2) {
                    Iv iv2(-1.0 + 2.0 * i2 / n_u, -1.0 + 2.0 * (i2 + 1) / n_u);
                    for (int i3 = 0; i3 < n_u; ++i3) {
                        Iv iv3(-1.0 + 2.0 * i3 / n_u, -1.0 + 2.0 * (i3 + 1) / n_u);
                        init_boxes.push_back({f, {iv0, iv1, iv2, iv3}, Iv(0.0, lmax), 0});
                    }
                }
            }
        }
    }

    atomic<long long> cnt_cert{0}, cnt_split{0}, cnt_fail{0};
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
                if (certify_box(b, eps_max, im_floor)) { cnt_cert++; continue; }
                if (b.depth >= max_depth) {
                    cnt_fail++;
                    lock_guard<mutex> lk(mtx);
                    if (fails.size() < 10) fails.push_back(b);
                    continue;
                }
                cnt_split++;
                int cm = max_d.load();
                while (b.depth + 1 > cm && !max_d.compare_exchange_weak(cm, b.depth + 1)) {}

                // Pick widest dimension (weight lam very lightly since error is O(lam^4))
                int dim = 0; double wmax = b.v[0].width_up();
                for (int k = 1; k < 4; ++k) {
                    double wk = b.v[k].width_up();
                    if (wk > wmax) { wmax = wk; dim = k; }
                }
                double wl = mul_up(b.lam.width_up(), 0.12);
                if (wl > wmax) { wmax = wl; dim = 4; }

                Box c1 = b, c2 = b; c1.depth = c2.depth = b.depth + 1;
                if (dim < 4) {
                    double m = b.v[dim].mid();
                    c1.v[dim] = {b.v[dim].lo, m}; c2.v[dim] = {m, b.v[dim].hi};
                } else {
                    double m = b.lam.mid();
                    c1.lam = {b.lam.lo, m}; c2.lam = {m, b.lam.hi};
                }
                stk.push_back(c1); stk.push_back(c2);
            }
        }
        fesetround(FE_TONEAREST);
    }

    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  Wall time:           " << fixed << setprecision(2) << secs << " s\n";
    cout << "  Certified boxes:     " << cnt_cert.load() << "\n";
    cout << "  Total splits:        " << cnt_split.load() << "\n";
    cout << "  Max recursion depth: " << max_d.load() << "\n";
    cout << "  UNRESOLVED / FAILED: " << cnt_fail.load() << "\n";
    for (const auto& fb : fails) {
        cout << "  FAIL face=" << fb.face << setprecision(4)
             << " v0=[" << fb.v[0].lo << "," << fb.v[0].hi
             << "] v1=[" << fb.v[1].lo << "," << fb.v[1].hi
             << "] v2=[" << fb.v[2].lo << "," << fb.v[2].hi
             << "] v3=[" << fb.v[3].lo << "," << fb.v[3].hi
             << "] lam=[" << fb.lam.lo << "," << fb.lam.hi << "]\n";
    }
    return (cnt_fail.load() == 0) ? 0 : 1;
}
