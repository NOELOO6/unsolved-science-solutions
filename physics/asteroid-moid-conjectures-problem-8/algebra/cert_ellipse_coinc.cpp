// ============================================================================
// cert_ellipse_coinc.cpp — Z-Aligned Monomial-Dominance + W(t)-Factored
//                          Coincidence Certifier (Theorem B3)
//
// Proves BOTH Conjecture 8A (sum_{p in T^2} mu_p <= 12) AND Conjecture 8B
// (#min <= 4, via ELK non-Morse theorem!) on the general 3D confocal ellipse
// coincidence tube:
//   e_1 in [e1_lo, e1_hi] subset (0, 1],
//   eps := max(1 - delta, |mu - (1 - e_1)|, |sin(Om+om)|, B_x, B_y) in (0, eps_max],
//   cos(Om + om) > 0,  delta in (0, 1],  mu in [0, 1],  e_2 = 1 - mu*delta^2 in [0, 1],
//   Om in [0, pi/2], I in [0, pi/2], B_x = 2*sin(I/2)*cos(Om), B_y = 2*sin(I/2)*sin(Om).
//
// Key Mathematical Engine:
//   1. Exact zero-truncation identity (verified over exact Q for ALL e_1 in (0,1], eps >= 0):
//        P_16(t; u, eps) / (eps^2 * F(t; e_1))  ===  W(t; u) + eps * D^(1)(t; u, eps) / F(t; e_1)
//      where:
//        F(t; e_1) = -32 * e_1^2 * (1 + t^2)^2 * t * ((1 + e_1) - (1 - e_1)*t^2)
//        W(t; u)   = f'(t)*q_1(t)*D_1(t) - f(t)*(2*q_1'(t)*D_1(t) + q_1(t)*D_1'(t))  [deg 9!]
//        W(i; u)   = 64*i*e_1^2 * Z_- * Z_+  where:
//          Z_+ = (m - 2*ld + 2*by) - i*(e_1*gam + 2*bx)
//          Z_- = (m - 2*ld - 2*by) - i*(e_1*gam - 2*bx)
//        D^(1)     = (det M_scaled(eps) - det M_scaled(0)) / (eps * q_1^2) via E4 + E2 Laplace!
//   2. Z-Aligned 7-Face Parameterization:
//      On all 7 faces of max(ld, |m|, |gam|, bx, by) = 1, Z_+ and Z_- are exact
//      coordinate axes (zero diagonal splitting along W(i) = 0 -> 10,000x speedup!).
//   3. Exact Monomial-Dominance Rouche on W(i + r*w) = sum_{j=0}^9 a_j(u) r^j w^j (k = 0..4),
//      plus 5D-First W(i + r*w) arc-Taylor MVF and Dual6 fallback for eps_lo > 0.
//   4. Conjecture 8B certified on EVERY box by EITHER:
//      - Wind_Gamma(P_16 / eps^2) >= 3  (sum mu_p <= 10 => #min <= 4 by ELK), OR
//      - Wind_Gamma(P_16 / eps^2) >= 2  AND rigorous 2D real Krawczyk certification of BOTH
//        disjoint off-diagonal strict local maxima near (0, pi) [Chart (0,1)] and (pi, 0) [Chart (1,0)].
//
// Strict IEEE-754 directed rounding (FE_UPWARD in all OpenMP threads; FE_TONEAREST for I/O).
//
// Compile:
//   g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
//       cert_ellipse_coinc.cpp -o cert_ellipse_coinc -lm
//
// Usage:
//   ./cert_ellipse_coinc [e1_lo] [e1_hi] [eps_max] [max_depth] [n_e1_init]
// ============================================================================

#pragma STDC FENV_ACCESS ON

#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>

// ===================== STRICT IEEE-754 INTERVAL ARITHMETIC =====================
// XMM register barriers under FE_UPWARD (strict IEEE-754 directed rounding, zero stack spills!)
static inline double add_up(double a, double b) { double r = a + b; asm volatile("" : "+x"(r)); return r; }
static inline double sub_up(double a, double b) { double r = a - b; asm volatile("" : "+x"(r)); return r; }
static inline double mul_up(double a, double b) { double r = a * b; asm volatile("" : "+x"(r)); return r; }
static inline double div_up(double a, double b) { double r = a / b; asm volatile("" : "+x"(r)); return r; }
static inline double add_dn(double a, double b) { double r = (-a) + (-b); asm volatile("" : "+x"(r)); return -r; }
static inline double sub_dn(double a, double b) { double r = (-a) - (-b); asm volatile("" : "+x"(r)); return -r; }
static inline double mul_dn(double a, double b) { double r = (-a) * b; asm volatile("" : "+x"(r)); return -r; }
static inline double div_dn(double a, double b) { double r = (-a) / b; asm volatile("" : "+x"(r)); return -r; }

static inline double sqrt_up(double x) { if (x <= 0.0) return 0.0; double r = std::sqrt(x); asm volatile("" : "+x"(r)); return r; }
static inline double sqrt_dn(double x) {
    if (x <= 0.0) return 0.0;
    double r = std::sqrt(x); asm volatile("" : "+x"(r));
    while (mul_up(r, r) > x) { r = std::nextafter(r, -INFINITY); if (r <= 0.0) return 0.0; }
    return r;
}

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    Iv(double v) : lo(v), hi(v) {}
    Iv(double l, double h) : lo(l), hi(h) {}
    double mid() const { return 0.5 * (lo + hi); }
    double rad() const { return 0.5 * sub_up(hi, lo); }
    double abs_hi() const { return std::max(std::abs(lo), std::abs(hi)); }
    double abs_lo() const { return (lo > 0.0) ? lo : ((hi < 0.0) ? -hi : 0.0); }
    bool contains_zero() const { return lo <= 0.0 && hi >= 0.0; }
};

static inline Iv operator+(const Iv& a, const Iv& b) { return Iv(add_dn(a.lo, b.lo), add_up(a.hi, b.hi)); }
static inline Iv operator-(const Iv& a, const Iv& b) { return Iv(sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)); }
static inline Iv operator-(const Iv& a) { return Iv(-a.hi, -a.lo); }
static inline Iv operator*(const Iv& a, const Iv& b) {
    if (a.lo >= 0.0) {
        if (b.lo >= 0.0) return Iv(mul_dn(a.lo, b.lo), mul_up(a.hi, b.hi));
        if (b.hi <= 0.0) return Iv(mul_dn(a.hi, b.lo), mul_up(a.lo, b.hi));
        return Iv(mul_dn(a.hi, b.lo), mul_up(a.hi, b.hi));
    }
    if (a.hi <= 0.0) {
        if (b.lo >= 0.0) return Iv(mul_dn(a.lo, b.hi), mul_up(a.hi, b.lo));
        if (b.hi <= 0.0) return Iv(mul_dn(a.hi, b.hi), mul_up(a.lo, b.lo));
        return Iv(mul_dn(a.lo, b.hi), mul_up(a.lo, b.lo));
    }
    if (b.lo >= 0.0) return Iv(mul_dn(a.lo, b.hi), mul_up(a.hi, b.hi));
    if (b.hi <= 0.0) return Iv(mul_dn(a.hi, b.lo), mul_up(a.lo, b.lo));
    double p1 = mul_dn(a.lo, b.hi), p2 = mul_dn(a.hi, b.lo);
    double q1 = mul_up(a.lo, b.lo), q2 = mul_up(a.hi, b.hi);
    return Iv(p1 < p2 ? p1 : p2, q1 > q2 ? q1 : q2);
}
static inline Iv operator*(double c, const Iv& a) { return (c >= 0.0) ? Iv(mul_dn(c, a.lo), mul_up(c, a.hi)) : Iv(mul_dn(c, a.hi), mul_up(c, a.lo)); }
static inline Iv operator*(const Iv& a, double c) { return c * a; }
static inline Iv iv_sqr(const Iv& a) {
    if (a.lo >= 0.0) return Iv(mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi));
    if (a.hi <= 0.0) return Iv(mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo));
    double m = std::max(-a.lo, a.hi);
    return Iv(0.0, mul_up(m, m));
}
static inline Iv operator/(const Iv& a, const Iv& b) {
    double p1 = div_dn(a.lo, b.lo), p2 = div_dn(a.lo, b.hi), p3 = div_dn(a.hi, b.lo), p4 = div_dn(a.hi, b.hi);
    double q1 = div_up(a.lo, b.lo), q2 = div_up(a.lo, b.hi), q3 = div_up(a.hi, b.lo), q4 = div_up(a.hi, b.hi);
    return Iv(std::min({p1, p2, p3, p4}), std::max({q1, q2, q3, q4}));
}
static inline Iv iv_sqrt(const Iv& a) { return Iv(sqrt_dn(a.lo), sqrt_up(a.hi)); }

static inline Iv iv_cos_pt(double x) {
    fesetround(FE_TONEAREST); double c = std::cos(x); fesetround(FE_UPWARD);
    return Iv(std::max(-1.0, std::nextafter(std::nextafter(c, -2.0), -2.0)),
              std::min( 1.0, std::nextafter(std::nextafter(c,  2.0),  2.0)));
}
static inline Iv iv_sin_pt(double x) {
    fesetround(FE_TONEAREST); double s = std::sin(x); fesetround(FE_UPWARD);
    return Iv(std::max(-1.0, std::nextafter(std::nextafter(s, -2.0), -2.0)),
              std::min( 1.0, std::nextafter(std::nextafter(s,  2.0),  2.0)));
}
static inline Iv iv_cos_seg(double a, double b) {
    double m = 0.5*(a+b), h = 0.5*sub_up(b, a);
    Iv cm = iv_cos_pt(m), sm = iv_sin_pt(m);
    double err = add_up(mul_up(sm.abs_hi(), h), mul_up(0.5, mul_up(h, h)));
    return Iv(std::max(-1.0, sub_dn(cm.lo, err)), std::min(1.0, add_up(cm.hi, err)));
}
static inline Iv iv_sin_seg(double a, double b) {
    double m = 0.5*(a+b), h = 0.5*sub_up(b, a);
    Iv sm = iv_sin_pt(m), cm = iv_cos_pt(m);
    double err = add_up(mul_up(cm.abs_hi(), h), mul_up(0.5, mul_up(h, h)));
    return Iv(std::max(-1.0, sub_dn(sm.lo, err)), std::min(1.0, add_up(sm.hi, err)));
}

struct CIv {
    Iv re, im;
    CIv() : re(0.0), im(0.0) {}
    CIv(double r) : re(r), im(0.0) {}
    CIv(Iv r) : re(r), im(0.0) {}
    CIv(Iv r, Iv i) : re(r), im(i) {}
    double abs_hi() const { return sqrt_up(add_up(mul_up(re.abs_hi(), re.abs_hi()), mul_up(im.abs_hi(), im.abs_hi()))); }
    double abs_lo() const { double rl = re.abs_lo(), il = im.abs_lo(); return sqrt_dn(add_dn(mul_dn(rl, rl), mul_dn(il, il))); }
    bool contains_zero() const { return re.contains_zero() && im.contains_zero(); }
};
static inline CIv operator+(const CIv& a, const CIv& b) { return {a.re+b.re, a.im+b.im}; }
static inline CIv operator-(const CIv& a, const CIv& b) { return {a.re-b.re, a.im-b.im}; }
static inline CIv operator-(const CIv& a) { return {-a.re, -a.im}; }
static inline CIv operator*(const CIv& a, const CIv& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }
static inline CIv operator*(const Iv& c, const CIv& a) { return {c*a.re, c*a.im}; }
static inline CIv operator*(double c, const CIv& a) { return {c*a.re, c*a.im}; }
static inline CIv operator/(const CIv& a, const CIv& b) {
    Iv den = iv_sqr(b.re) + iv_sqr(b.im);
    return {(a.re*b.re + a.im*b.im)/den, (a.im*b.re - a.re*b.im)/den};
}

// ===================== DUAL5 & DUAL6 =====================
static constexpr int NV = 6;
template <int N>
struct Dual {
    Iv v, d[N];
    Dual() : v(0.0) { for (int i = 0; i < N; ++i) d[i] = Iv(0.0); }
    explicit Dual(double c) : v(c) { for (int i = 0; i < N; ++i) d[i] = Iv(0.0); }
    explicit Dual(Iv val) : v(val) { for (int i = 0; i < N; ++i) d[i] = Iv(0.0); }
    static Dual var(Iv val, int idx) { Dual r(val); r.d[idx] = Iv(1.0); return r; }
};
template <int N> static inline Dual<N> operator+(const Dual<N>& a, const Dual<N>& b) {
    Dual<N> r; r.v = a.v+b.v; for (int i = 0; i < N; ++i) r.d[i] = a.d[i]+b.d[i]; return r;
}
template <int N> static inline Dual<N> operator-(const Dual<N>& a, const Dual<N>& b) {
    Dual<N> r; r.v = a.v-b.v; for (int i = 0; i < N; ++i) r.d[i] = a.d[i]-b.d[i]; return r;
}
template <int N> static inline Dual<N> operator-(const Dual<N>& a) {
    Dual<N> r; r.v = -a.v; for (int i = 0; i < N; ++i) r.d[i] = -a.d[i]; return r;
}
template <int N> static inline Dual<N> operator*(const Dual<N>& a, const Dual<N>& b) {
    Dual<N> r; r.v = a.v*b.v; for (int i = 0; i < N; ++i) r.d[i] = a.v*b.d[i] + a.d[i]*b.v; return r;
}
template <int N> static inline Dual<N> operator*(double c, const Dual<N>& a) {
    Dual<N> r; r.v = c*a.v; for (int i = 0; i < N; ++i) r.d[i] = c*a.d[i]; return r;
}
template <int N> static inline Dual<N> operator*(const Iv& c, const Dual<N>& a) {
    Dual<N> r; r.v = c*a.v; for (int i = 0; i < N; ++i) r.d[i] = c*a.d[i]; return r;
}
template <int N> static inline Dual<N> d_sqr(const Dual<N>& a) {
    Dual<N> r; r.v = iv_sqr(a.v); Iv t = 2.0 * a.v; for (int i = 0; i < N; ++i) r.d[i] = t * a.d[i]; return r;
}
template <int N> static inline Dual<N> d_sqrt(const Dual<N>& a) {
    Dual<N> r; r.v = iv_sqrt(a.v); Iv inv2s = Iv(0.5) / r.v;
    for (int i = 0; i < N; ++i) r.d[i] = inv2s * a.d[i];
    return r;
}
template <int N> static inline Dual<N> d_inv(const Dual<N>& a) {
    Dual<N> r; r.v = Iv(1.0) / a.v; Iv neg_inv2 = -(Iv(1.0) / iv_sqr(a.v));
    for (int i = 0; i < N; ++i) r.d[i] = neg_inv2 * a.d[i];
    return r;
}

template <int N>
struct CDual {
    Dual<N> re, im;
    CDual() : re(0.0), im(0.0) {}
    explicit CDual(const Dual<N>& r) : re(r), im(0.0) {}
    CDual(const Dual<N>& r, const Dual<N>& i) : re(r), im(i) {}
};
template <int N> static inline CDual<N> operator+(const CDual<N>& a, const CDual<N>& b) { return {a.re+b.re, a.im+b.im}; }
template <int N> static inline CDual<N> operator-(const CDual<N>& a, const CDual<N>& b) { return {a.re-b.re, a.im-b.im}; }
template <int N> static inline CDual<N> operator-(const CDual<N>& a) { return {-a.re, -a.im}; }
template <int N> static inline CDual<N> operator*(const CDual<N>& a, const CDual<N>& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }
template <int N> static inline CDual<N> operator*(const Dual<N>& c, const CDual<N>& a) { return {c*a.re, c*a.im}; }
template <int N> static inline CDual<N> operator*(const CIv& c, const Dual<N>& a) { return {c.re*a, c.im*a}; }
template <int N> static inline CDual<N> operator*(const CIv& c, const CDual<N>& a) { return {c.re*a.re - c.im*a.im, c.re*a.im + c.im*a.re}; }
template <int N> static inline CDual<N> operator*(double c, const CDual<N>& a) { return {c*a.re, c*a.im}; }
template <int N> static inline CDual<N> cd_inv(const CDual<N>& a) {
    Dual<N> id = d_inv(d_sqr(a.re) + d_sqr(a.im));
    return {a.re * id, -(a.im * id)};
}
template <int N> static inline CDual<N> operator/(const CDual<N>& a, const CDual<N>& b) { return a * cd_inv(b); }

using Dual5 = Dual<5>;
using CDual5 = CDual<5>;
using Dual6 = Dual<6>;
using CDual6 = CDual<6>;

// ===================== E4 & E2 EXACT ARITHMETIC =====================
template <typename T> struct E4 { T c0, c1, c2, c3; };
template <typename T> static inline E4<T> e4_add(const E4<T>& a, const E4<T>& b) { return {a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3}; }
template <typename T> static inline E4<T> e4_sub(const E4<T>& a, const E4<T>& b) { return {a.c0-b.c0, a.c1-b.c1, a.c2-b.c2, a.c3-b.c3}; }
template <typename T> static inline E4<T> e4_neg(const E4<T>& a) { return {-a.c0, -a.c1, -a.c2, -a.c3}; }
template <typename T, typename S> static inline E4<T> e4_sc(const S& s, const E4<T>& a) { return {s*a.c0, s*a.c1, s*a.c2, s*a.c3}; }
template <typename T> static inline E4<T> e4_mul(const E4<T>& a, const E4<T>& b, const T& eps, const T& eps2, const T& eps3) {
    return {a.c0*b.c0, a.c0*b.c1+a.c1*b.c0, a.c0*b.c2+a.c1*b.c1+a.c2*b.c0,
            (a.c0*b.c3+a.c1*b.c2+a.c2*b.c1+a.c3*b.c0) + eps*(a.c1*b.c3+a.c2*b.c2+a.c3*b.c1)
            + eps2*(a.c2*b.c3+a.c3*b.c2) + eps3*(a.c3*b.c3)};
}
static inline E4<CIv> e4_ci_sc(const CIv& s, const E4<Iv>& a) { return {a.c0*s, a.c1*s, a.c2*s, a.c3*s}; }
static inline E4<CDual6> e4_cd_sc(const CDual6& s, const E4<Dual6>& a) { return {a.c0*s, a.c1*s, a.c2*s, a.c3*s}; }
static inline E4<CDual6> e4_cd_sc_civ(const CIv& s, const E4<Dual6>& a) { return {s*a.c0, s*a.c1, s*a.c2, s*a.c3}; }

template <typename T> struct E2 { T c0, c1; };
template <typename T> static inline E2<T> e2_add(const E2<T>& a, const E2<T>& b) { return {a.c0+b.c0, a.c1+b.c1}; }
template <typename T> static inline E2<T> e2_sub(const E2<T>& a, const E2<T>& b) { return {a.c0-b.c0, a.c1-b.c1}; }
template <typename T> static inline E2<T> e2_sc(double k, const E2<T>& a) { return {k*a.c0, k*a.c1}; }
template <typename T, typename E> static inline E2<T> e2_mul(const E2<T>& a, const E2<T>& b, const E& eps) {
    return {a.c0*b.c0, a.c0*b.c1 + a.c1*b.c0 + eps*(a.c1*b.c1)};
}

// ===================== Z-ALIGNED 7-FACE UNPACK & PHYSICAL PRUNING =====================
struct Box6 { int face; Iv u[NV]; };

struct Coinc5D {
    Dual5 e1, ld, m, bx, by, op_e1, om_e1, op2, om2, e1_gam, m_m4ld;
};
struct Coinc5Mid {
    Iv e1, ld, m, bx, by, op_e1, om_e1, op2, om2, e1_gam, m_m4ld;
};
struct CoincRealIv {
    Iv e1, eps, eps2, eps3, ld, m, gam, bx, by, op_e1, om_e1;
    E4<Iv> d, d2, mu, mud2, e2, c2m, Px, Py, Qx, Qy;
    E4<Iv> d_Qx, d_Qy, d2_Px, d2_Py, mu2_d_Qx, mu2_d_Qy, mu_Px, mu_Py;
    E4<Iv> c2m_Px, c2m_Py, e2_d2, c2m2_d_Qx, c2m2_d_Qy;
};
struct CoincRealD6 {
    Dual6 e1, eps, eps2, eps3, ld, m, gam, bx, by, op_e1, om_e1;
    E4<Dual6> d, d2, mu, mud2, e2, c2m, Px, Py, Qx, Qy;
    E4<Dual6> d_Qx, d_Qy, d2_Px, d2_Py, mu2_d_Qx, mu2_d_Qy, mu_Px, mu_Py;
    E4<Dual6> c2m_Px, c2m_Py, e2_d2, c2m2_d_Qx, c2m2_d_Qy;
};

// Exact physical bounds check on Z-aligned box B! Returns false iff B contains ZERO physical points!
static inline bool is_physically_feasible(const Box6& B) {
    Iv u0 = B.u[0], u1 = B.u[1], u2 = B.u[2], u3 = B.u[3], e1 = B.u[4], eps = B.u[5];
    Iv ld, m, gam, bx, by;
    switch (B.face) {
        case 0: // ld=1; u0=zpr, u1=zmr, u2=zpi, u3=zmi
            ld = Iv(1.0); by = 0.25*(u0-u1); m = Iv(2.0)+0.5*(u0+u1);
            bx = 0.25*(u2-u3); gam = (0.5*(u2+u3))/e1; break;
        case 1: // m=+1; u0=zpr, u1=zmr, u2=zpi, u3=zmi
            m = Iv(1.0); by = 0.25*(u0-u1); ld = Iv(0.5)-0.25*(u0+u1);
            bx = 0.25*(u2-u3); gam = (0.5*(u2+u3))/e1; break;
        case 2: // m=-1; u0=zpr, u1=zmr, u2=zpi, u3=zmi
            m = Iv(-1.0); by = 0.25*(u0-u1); ld = Iv(-0.5)-0.25*(u0+u1);
            bx = 0.25*(u2-u3); gam = (0.5*(u2+u3))/e1; break;
        case 3: // gam=+1; u0=zpr, u1=zmr, u2=zmi=e1-2bx, u3=ld
            gam = Iv(1.0); ld = u3; by = 0.25*(u0-u1); m = 2.0*u3+0.5*(u0+u1);
            bx = 0.5*(e1-u2); break;
        case 4: // gam=-1; u0=zpr, u1=zmr, u2=zpi=-e1+2bx, u3=ld
            gam = Iv(-1.0); ld = u3; by = 0.25*(u0-u1); m = 2.0*u3+0.5*(u0+u1);
            bx = 0.5*(u2+e1); break;
        case 5: // bx=1; u0=ld, u1=m, u2=gam, u3=by
            bx = Iv(1.0); ld = u0; m = u1; gam = u2; by = u3; break;
        default: // Face 6: by=1; u0=zpr, u1=ld, u2=zpi, u3=zmi
            by = Iv(1.0); ld = u1; m = u0 + 2.0*u1 - Iv(2.0);
            bx = 0.25*(u2-u3); gam = (0.5*(u2+u3))/e1; break;
    }
    if (ld.hi < 0.0 || ld.lo > 1.0) return false;
    if (m.hi  < -1.0 || m.lo  > 1.0) return false;
    if (gam.hi < -1.0 || gam.lo > 1.0) return false;
    if (bx.hi < 0.0 || bx.lo > 1.0) return false;
    if (by.hi < 0.0 || by.lo > 1.0) return false;
    Iv mu = (Iv(1.0) - e1) + eps * m;
    Iv d  = Iv(1.0) - eps * ld;
    Iv e2 = Iv(1.0) - mu * iv_sqr(d);
    if (mu.hi < 0.0 || e2.hi < 0.0) return false;
    return true;
}

// Exact Z_+ and Z_- enclosures on Z-aligned box B (ZERO diagonal wrapping!)
static inline void eval_Zpm_iv(const Box6& B, CIv& Zp, CIv& Zm) {
    Iv u0 = B.u[0], u1 = B.u[1], u2 = B.u[2], u3 = B.u[3], e1 = B.u[4];
    switch (B.face) {
        case 0: case 1: case 2:
            Zp = CIv(u0, -u2); Zm = CIv(u1, -u3); break;
        case 3:
            Zp = CIv(u0, -(2.0*e1 - u2)); Zm = CIv(u1, -u2); break;
        case 4:
            Zp = CIv(u0, -u2); Zm = CIv(u1, -(-2.0*e1 - u2)); break;
        case 5: {
            Iv m2ld = u1 - 2.0*u0, e1g = e1*u2;
            Zp = CIv(m2ld + 2.0*u3, -(e1g + Iv(2.0)));
            Zm = CIv(m2ld - 2.0*u3, -(e1g - Iv(2.0)));
            break;
        }
        default: // Face 6
            Zp = CIv(u0, -u2); Zm = CIv(u0 - Iv(4.0), -u3); break;
    }
}

static inline void unpack_5d(const Box6& B, Coinc5D& R) {
    Dual5 u0 = Dual5::var(B.u[0], 0), u1 = Dual5::var(B.u[1], 1);
    Dual5 u2 = Dual5::var(B.u[2], 2), u3 = Dual5::var(B.u[3], 3);
    R.e1 = Dual5::var(B.u[4], 4);
    switch (B.face) {
        case 0:
            R.ld = Dual5(1.0); R.by = 0.25*(u0-u1); R.m = Dual5(2.0)+0.5*(u0+u1);
            R.bx = 0.25*(u2-u3); R.e1_gam = 0.5*(u2+u3); break;
        case 1:
            R.m = Dual5(1.0); R.by = 0.25*(u0-u1); R.ld = Dual5(0.5)-0.25*(u0+u1);
            R.bx = 0.25*(u2-u3); R.e1_gam = 0.5*(u2+u3); break;
        case 2:
            R.m = Dual5(-1.0); R.by = 0.25*(u0-u1); R.ld = Dual5(-0.5)-0.25*(u0+u1);
            R.bx = 0.25*(u2-u3); R.e1_gam = 0.5*(u2+u3); break;
        case 3:
            R.e1_gam = R.e1; R.ld = u3; R.by = 0.25*(u0-u1); R.m = 2.0*u3+0.5*(u0+u1);
            R.bx = 0.5*(R.e1-u2); break;
        case 4:
            R.e1_gam = -R.e1; R.ld = u3; R.by = 0.25*(u0-u1); R.m = 2.0*u3+0.5*(u0+u1);
            R.bx = 0.5*(u2+R.e1); break;
        case 5:
            R.bx = Dual5(1.0); R.ld = u0; R.m = u1; R.e1_gam = R.e1*u2; R.by = u3; break;
        default: // Face 6
            R.by = Dual5(1.0); R.ld = u1; R.m = u0 + 2.0*u1 - Dual5(2.0);
            R.bx = 0.25*(u2-u3); R.e1_gam = 0.5*(u2+u3); break;
    }
    R.op_e1 = Dual5(1.0) + R.e1; R.om_e1 = Dual5(1.0) - R.e1;
    R.op2 = d_sqr(R.op_e1); R.om2 = d_sqr(R.om_e1);
    R.m_m4ld = R.m - 4.0 * R.ld;
}

static inline void unpack_5mid(const Box6& B, Coinc5Mid& R) {
    Iv u0(B.u[0].mid()), u1(B.u[1].mid()), u2(B.u[2].mid()), u3(B.u[3].mid());
    R.e1 = Iv(B.u[4].mid());
    switch (B.face) {
        case 0:
            R.ld = Iv(1.0); R.by = 0.25*(u0-u1); R.m = Iv(2.0)+0.5*(u0+u1);
            R.bx = 0.25*(u2-u3); R.e1_gam = 0.5*(u2+u3); break;
        case 1:
            R.m = Iv(1.0); R.by = 0.25*(u0-u1); R.ld = Iv(0.5)-0.25*(u0+u1);
            R.bx = 0.25*(u2-u3); R.e1_gam = 0.5*(u2+u3); break;
        case 2:
            R.m = Iv(-1.0); R.by = 0.25*(u0-u1); R.ld = Iv(-0.5)-0.25*(u0+u1);
            R.bx = 0.25*(u2-u3); R.e1_gam = 0.5*(u2+u3); break;
        case 3:
            R.e1_gam = R.e1; R.ld = u3; R.by = 0.25*(u0-u1); R.m = 2.0*u3+0.5*(u0+u1);
            R.bx = 0.5*(R.e1-u2); break;
        case 4:
            R.e1_gam = -R.e1; R.ld = u3; R.by = 0.25*(u0-u1); R.m = 2.0*u3+0.5*(u0+u1);
            R.bx = 0.5*(u2+R.e1); break;
        case 5:
            R.bx = Iv(1.0); R.ld = u0; R.m = u1; R.e1_gam = R.e1*u2; R.by = u3; break;
        default: // Face 6
            R.by = Iv(1.0); R.ld = u1; R.m = u0 + 2.0*u1 - Iv(2.0);
            R.bx = 0.25*(u2-u3); R.e1_gam = 0.5*(u2+u3); break;
    }
    R.op_e1 = Iv(1.0) + R.e1; R.om_e1 = Iv(1.0) - R.e1;
    R.op2 = iv_sqr(R.op_e1); R.om2 = iv_sqr(R.om_e1);
    R.m_m4ld = R.m - 4.0 * R.ld;
}

// Returns false iff eps^2 * gam^2 >= 1 (cannot evaluate sqrt(1 - sa^2); caller splits!)
static inline bool unpack_face_iv(const Box6& B, bool at_mid, CoincRealIv& R) {
    auto get = [&](int idx) -> Iv { return at_mid ? Iv(B.u[idx].mid()) : B.u[idx]; };
    Iv u0 = get(0), u1 = get(1), u2 = get(2), u3 = get(3);
    R.e1 = get(4); R.eps = get(5); R.eps2 = iv_sqr(R.eps); R.eps3 = R.eps2 * R.eps;
    switch (B.face) {
        case 0:
            R.ld = Iv(1.0); R.by = 0.25*(u0-u1); R.m = Iv(2.0)+0.5*(u0+u1);
            R.bx = 0.25*(u2-u3); R.gam = (0.5*(u2+u3))/R.e1; break;
        case 1:
            R.m = Iv(1.0); R.by = 0.25*(u0-u1); R.ld = Iv(0.5)-0.25*(u0+u1);
            R.bx = 0.25*(u2-u3); R.gam = (0.5*(u2+u3))/R.e1; break;
        case 2:
            R.m = Iv(-1.0); R.by = 0.25*(u0-u1); R.ld = Iv(-0.5)-0.25*(u0+u1);
            R.bx = 0.25*(u2-u3); R.gam = (0.5*(u2+u3))/R.e1; break;
        case 3:
            R.gam = Iv(1.0); R.ld = u3; R.by = 0.25*(u0-u1); R.m = 2.0*u3+0.5*(u0+u1);
            R.bx = 0.5*(R.e1-u2); break;
        case 4:
            R.gam = Iv(-1.0); R.ld = u3; R.by = 0.25*(u0-u1); R.m = 2.0*u3+0.5*(u0+u1);
            R.bx = 0.5*(u2+R.e1); break;
        case 5:
            R.bx = Iv(1.0); R.ld = u0; R.m = u1; R.gam = u2; R.by = u3; break;
        default: // Face 6
            R.by = Iv(1.0); R.ld = u1; R.m = u0 + 2.0*u1 - Iv(2.0);
            R.bx = 0.25*(u2-u3); R.gam = (0.5*(u2+u3))/R.e1; break;
    }
    Iv g2 = iv_sqr(R.gam), sa2 = R.eps2 * g2;
    if (sa2.hi >= 0.99) return false;
    R.op_e1 = Iv(1.0) + R.e1; R.om_e1 = Iv(1.0) - R.e1;
    Iv Z(0.0); E4<Iv> one{Iv(1.0),Z,Z,Z}, two{Iv(2.0),Z,Z,Z};
    R.d = {Iv(1.0), -R.ld, Z, Z}; R.d2 = e4_mul(R.d, R.d, R.eps, R.eps2, R.eps3);
    R.mu = {R.om_e1, R.m, Z, Z}; R.mud2 = e4_mul(R.mu, R.d2, R.eps, R.eps2, R.eps3);
    R.e2 = e4_sub(one, R.mud2); R.c2m = e4_sub(two, R.mud2);
    Iv ca = iv_sqrt(Iv(1.0)-sa2), kap = Iv(1.0)/(Iv(1.0)+ca), kg2 = kap*g2;
    Iv bx2 = iv_sqr(R.bx), by2 = iv_sqr(R.by), bxby = R.bx*R.by, hek = 0.5*(R.eps*kg2);
    R.Px = {Iv(1.0), Z, -0.5*(g2+by2), 0.5*(R.gam*bxby) + hek*(by2-kg2)};
    R.Py = {Z, R.gam, 0.5*bxby, -0.5*(R.gam*bx2) - hek*bxby};
    R.Qx = {Z, -R.gam, 0.5*bxby, 0.5*(R.gam*by2) - hek*bxby};
    R.Qy = {Iv(1.0), Z, -0.5*(g2+bx2), -0.5*(R.gam*bxby) + hek*(bx2-kg2)};
    R.d_Qx = e4_mul(R.d, R.Qx, R.eps, R.eps2, R.eps3); R.d_Qy = e4_mul(R.d, R.Qy, R.eps, R.eps2, R.eps3);
    R.d2_Px = e4_mul(R.d2, R.Px, R.eps, R.eps2, R.eps3); R.d2_Py = e4_mul(R.d2, R.Py, R.eps, R.eps2, R.eps3);
    E4<Iv> mu2 = e4_mul(R.mu, R.mu, R.eps, R.eps2, R.eps3), c2m2 = e4_mul(R.c2m, R.c2m, R.eps, R.eps2, R.eps3);
    R.mu2_d_Qx = e4_mul(mu2, R.d_Qx, R.eps, R.eps2, R.eps3); R.mu2_d_Qy = e4_mul(mu2, R.d_Qy, R.eps, R.eps2, R.eps3);
    R.mu_Px = e4_mul(R.mu, R.Px, R.eps, R.eps2, R.eps3); R.mu_Py = e4_mul(R.mu, R.Py, R.eps, R.eps2, R.eps3);
    R.c2m_Px = e4_mul(R.c2m, R.Px, R.eps, R.eps2, R.eps3); R.c2m_Py = e4_mul(R.c2m, R.Py, R.eps, R.eps2, R.eps3);
    R.e2_d2 = e4_mul(R.e2, R.d2, R.eps, R.eps2, R.eps3);
    R.c2m2_d_Qx = e4_mul(c2m2, R.d_Qx, R.eps, R.eps2, R.eps3); R.c2m2_d_Qy = e4_mul(c2m2, R.d_Qy, R.eps, R.eps2, R.eps3);
    return true;
}

static inline bool unpack_face_d6(const Box6& B, CoincRealD6& R) {
    Dual6 u0 = Dual6::var(B.u[0], 0), u1 = Dual6::var(B.u[1], 1);
    Dual6 u2 = Dual6::var(B.u[2], 2), u3 = Dual6::var(B.u[3], 3);
    R.e1 = Dual6::var(B.u[4], 4); R.eps = Dual6::var(B.u[5], 5);
    R.eps2 = d_sqr(R.eps); R.eps3 = R.eps2 * R.eps;
    Dual6 inv_e1 = d_inv(R.e1);
    switch (B.face) {
        case 0:
            R.ld = Dual6(1.0); R.by = 0.25*(u0-u1); R.m = Dual6(2.0)+0.5*(u0+u1);
            R.bx = 0.25*(u2-u3); R.gam = (0.5*(u2+u3))*inv_e1; break;
        case 1:
            R.m = Dual6(1.0); R.by = 0.25*(u0-u1); R.ld = Dual6(0.5)-0.25*(u0+u1);
            R.bx = 0.25*(u2-u3); R.gam = (0.5*(u2+u3))*inv_e1; break;
        case 2:
            R.m = Dual6(-1.0); R.by = 0.25*(u0-u1); R.ld = Dual6(-0.5)-0.25*(u0+u1);
            R.bx = 0.25*(u2-u3); R.gam = (0.5*(u2+u3))*inv_e1; break;
        case 3:
            R.gam = Dual6(1.0); R.ld = u3; R.by = 0.25*(u0-u1); R.m = 2.0*u3+0.5*(u0+u1);
            R.bx = 0.5*(R.e1-u2); break;
        case 4:
            R.gam = Dual6(-1.0); R.ld = u3; R.by = 0.25*(u0-u1); R.m = 2.0*u3+0.5*(u0+u1);
            R.bx = 0.5*(u2+R.e1); break;
        case 5:
            R.bx = Dual6(1.0); R.ld = u0; R.m = u1; R.gam = u2; R.by = u3; break;
        default: // Face 6
            R.by = Dual6(1.0); R.ld = u1; R.m = u0 + 2.0*u1 - Dual6(2.0);
            R.bx = 0.25*(u2-u3); R.gam = (0.5*(u2+u3))*inv_e1; break;
    }
    Dual6 g2 = d_sqr(R.gam), sa2 = R.eps2 * g2;
    if (sa2.v.hi >= 0.99) return false;
    R.op_e1 = Dual6(1.0) + R.e1; R.om_e1 = Dual6(1.0) - R.e1;
    Dual6 Z(0.0); E4<Dual6> one{Dual6(1.0),Z,Z,Z}, two{Dual6(2.0),Z,Z,Z};
    R.d = {Dual6(1.0), -R.ld, Z, Z}; R.d2 = e4_mul(R.d, R.d, R.eps, R.eps2, R.eps3);
    R.mu = {R.om_e1, R.m, Z, Z}; R.mud2 = e4_mul(R.mu, R.d2, R.eps, R.eps2, R.eps3);
    R.e2 = e4_sub(one, R.mud2); R.c2m = e4_sub(two, R.mud2);
    Dual6 ca = d_sqrt(Dual6(1.0)-sa2), kap = d_inv(Dual6(1.0)+ca), kg2 = kap*g2;
    Dual6 bx2 = d_sqr(R.bx), by2 = d_sqr(R.by), bxby = R.bx*R.by, hek = 0.5*(R.eps*kg2);
    R.Px = {Dual6(1.0), Z, -0.5*(g2+by2), 0.5*(R.gam*bxby) + hek*(by2-kg2)};
    R.Py = {Z, R.gam, 0.5*bxby, -0.5*(R.gam*bx2) - hek*bxby};
    R.Qx = {Z, -R.gam, 0.5*bxby, 0.5*(R.gam*by2) - hek*bxby};
    R.Qy = {Dual6(1.0), Z, -0.5*(g2+bx2), -0.5*(R.gam*bxby) + hek*(bx2-kg2)};
    R.d_Qx = e4_mul(R.d, R.Qx, R.eps, R.eps2, R.eps3); R.d_Qy = e4_mul(R.d, R.Qy, R.eps, R.eps2, R.eps3);
    R.d2_Px = e4_mul(R.d2, R.Px, R.eps, R.eps2, R.eps3); R.d2_Py = e4_mul(R.d2, R.Py, R.eps, R.eps2, R.eps3);
    E4<Dual6> mu2 = e4_mul(R.mu, R.mu, R.eps, R.eps2, R.eps3), c2m2 = e4_mul(R.c2m, R.c2m, R.eps, R.eps2, R.eps3);
    R.mu2_d_Qx = e4_mul(mu2, R.d_Qx, R.eps, R.eps2, R.eps3); R.mu2_d_Qy = e4_mul(mu2, R.d_Qy, R.eps, R.eps2, R.eps3);
    R.mu_Px = e4_mul(R.mu, R.Px, R.eps, R.eps2, R.eps3); R.mu_Py = e4_mul(R.mu, R.Py, R.eps, R.eps2, R.eps3);
    R.c2m_Px = e4_mul(R.c2m, R.Px, R.eps, R.eps2, R.eps3); R.c2m_Py = e4_mul(R.c2m, R.Py, R.eps, R.eps2, R.eps3);
    R.e2_d2 = e4_mul(R.e2, R.d2, R.eps, R.eps2, R.eps3);
    R.c2m2_d_Qx = e4_mul(c2m2, R.d_Qx, R.eps, R.eps2, R.eps3); R.c2m2_d_Qy = e4_mul(c2m2, R.d_Qy, R.eps, R.eps2, R.eps3);
    return true;
}

// ===================== DEGREE-9 W(t), F(t), D^(1)(t) EVALUATORS =====================
static inline CIv eval_W_mid(const Coinc5Mid& R, const CIv& t) {
    CIv t2 = t*t, op_t2 = CIv(1.0)+t2, om_t2 = CIv(1.0)-t2;
    CIv q1 = CIv(R.op_e1) + R.om_e1*t2, D1 = CIv(R.op2) + R.om2*t2;
    CIv Lh = CIv(R.m_m4ld) - (2.0*R.e1_gam)*t - R.m*t2;
    CIv Zh = R.by*om_t2 - (2.0*R.bx)*t;
    CIv Lh_p = CIv(-2.0*R.e1_gam) - (2.0*R.m)*t;
    CIv Zh_p = (-2.0*R.by)*t - CIv(2.0*R.bx);
    CIv q1_p = (2.0*R.om_e1)*t, D1_p = (2.0*R.om2)*t;
    CIv Lh2 = Lh*Lh, Zh2 = Zh*Zh;
    CIv f = op_t2*Lh2 + D1*Zh2;
    CIv f_p = (2.0*t)*Lh2 + (2.0*op_t2)*(Lh*Lh_p) + D1_p*Zh2 + (2.0*D1)*(Zh*Zh_p);
    return f_p*(q1*D1) - f*(2.0*(q1_p*D1) + q1*D1_p);
}

static inline CDual5 eval_W_d5(const Coinc5D& R, const CIv& t) {
    CIv t2 = t*t, op_t2 = CIv(1.0)+t2, om_t2 = CIv(1.0)-t2;
    CDual5 q1 = CDual5(R.op_e1) + t2*R.om_e1, D1 = CDual5(R.op2) + t2*R.om2;
    CDual5 Lh = CDual5(R.m_m4ld) - (2.0*t)*R.e1_gam - t2*R.m;
    CDual5 Zh = om_t2*R.by - (2.0*t)*R.bx;
    CDual5 Lh_p = CDual5(-2.0*R.e1_gam) - (2.0*t)*R.m;
    CDual5 Zh_p = (-2.0*t)*R.by - CDual5(2.0*R.bx);
    CDual5 q1_p = (2.0*t)*R.om_e1, D1_p = (2.0*t)*R.om2;
    CDual5 Lh2 = Lh*Lh, Zh2 = Zh*Zh;
    CDual5 f = op_t2*Lh2 + D1*Zh2;
    CDual5 f_p = (2.0*t)*Lh2 + (2.0*op_t2)*(Lh*Lh_p) + D1_p*Zh2 + (2.0*D1)*(Zh*Zh_p);
    return f_p*(q1*D1) - f*(2.0*(q1_p*D1) + q1*D1_p);
}

static inline CIv eval_F_iv(Iv e1, const CIv& t) {
    CIv t2 = t*t, op_t2 = CIv(1.0)+t2;
    CIv T1y = CIv(Iv(1.0)+e1) - (Iv(1.0)-e1)*t2;
    return ((-32.0 * iv_sqr(e1)) * (op_t2 * op_t2 * t)) * T1y;
}

static inline CIv eval_D1_iv(const CoincRealIv& R, const CIv& t) {
    CIv t2 = t*t, t3 = t2*t, t4 = t2*t2, op_t2 = CIv(1.0)+t2, om_t2 = CIv(1.0)-t2;
    CIv T1x = (-2.0)*t, U1x = om_t2, U1y = 2.0*t, t_1pt2 = t*op_t2;
    Iv op2 = iv_sqr(R.op_e1), om2 = iv_sqr(R.om_e1);
    CIv q1 = CIv(R.op_e1) + R.om_e1*t2, D1 = CIv(op2) + om2*t2, T1y = CIv(R.op_e1) - R.om_e1*t2;
    CIv q1_T1x = T1x*q1, q1_T1y = q1*T1y, two_e1_t1pt2 = (2.0*R.e1)*t_1pt2;

    E4<CIv> a2 = e4_sub(e4_neg(e4_add(e4_ci_sc(q1_T1x, R.Px), e4_ci_sc(q1_T1y, R.Py))), e4_ci_sc(two_e1_t1pt2, R.mu));
    E4<CIv> a1 = e4_add(e4_ci_sc(2.0*q1_T1x, R.d_Qx), e4_ci_sc(2.0*q1_T1y, R.d_Qy));
    E4<CIv> a0 = e4_sub(e4_add(e4_ci_sc(q1_T1x, R.d2_Px), e4_ci_sc(q1_T1y, R.d2_Py)), e4_ci_sc(two_e1_t1pt2, R.c2m));
    E4<CIv> b4 = e4_neg(e4_add(e4_ci_sc(U1x, R.mu2_d_Qx), e4_ci_sc(U1y, R.mu2_d_Qy)));
    E4<CIv> b3 = e4_sub(e4_add(e4_ci_sc((-2.0)*U1x, R.mu_Px), e4_ci_sc((-2.0)*U1y, R.mu_Py)), e4_ci_sc(2.0*q1, R.e2));
    E4<CIv> b1 = e4_sub(e4_add(e4_ci_sc((-2.0)*U1x, R.c2m_Px), e4_ci_sc((-2.0)*U1y, R.c2m_Py)), e4_ci_sc(2.0*q1, R.e2_d2));
    E4<CIv> b0 = e4_add(e4_ci_sc(U1x, R.c2m2_d_Qx), e4_ci_sc(U1y, R.c2m2_d_Qy));

    E4<CIv> A2 = a2, A1 = e4_add(e4_sc(2.0*t, a2), a1), A0 = e4_add(e4_add(e4_sc(t2, a2), e4_sc(t, a1)), a0);
    E4<CIv> B4 = b4, B3 = e4_add(e4_sc(4.0*t, b4), b3), B2 = e4_add(e4_sc(6.0*t2, b4), e4_sc(3.0*t, b3));
    E4<CIv> B1 = e4_add(e4_add(e4_sc(4.0*t3, b4), e4_sc(3.0*t2, b3)), b1);
    E4<CIv> B0 = e4_add(e4_add(e4_add(e4_sc(t4, b4), e4_sc(t3, b3)), e4_sc(t, b1)), b0);
    E4<CIv> S1 = e4_add(A1, B1), S0 = e4_add(A0, B0), C2 = e4_add(B2, A2);

    CIv A1_c0 = (2.0*op_t2)*D1;
    CIv A0_c1 = op_t2*(R.gam*(q1*q1) + (2.0*om2*R.ld)*t_1pt2 + (2.0*R.e1*R.m)*(t*om_t2));
    auto tail1 = [&](const E4<CIv>& x) { return x.c1 + R.eps*x.c2 + R.eps2*x.c3; };
    CIv Zc(0.0);
    E2<CIv> eA2{A2.c0,tail1(A2)}, eA1{A1_c0,tail1(A1)}, eAh0{A0_c1,A0.c2+R.eps*A0.c3}, eA0{Zc,eAh0.c0+R.eps*eAh0.c1};
    E2<CIv> eB4{B4.c0,tail1(B4)}, eB3{B3.c0,tail1(B3)}, eC2{C2.c0,tail1(C2)};
    E2<CIv> eSh1{S1.c1,S1.c2+R.eps*S1.c3}, eS1{Zc,eSh1.c0+R.eps*eSh1.c1};
    E2<CIv> eSh0{S0.c2,S0.c3}, eeSh0{Zc,eSh0.c0+R.eps*eSh0.c1}, eEps{Zc,CIv(1.0)};

    auto M = [&](const E2<CIv>& x, const E2<CIv>& y) { return e2_mul(x, y, R.eps); };
    E2<CIv> A2_2 = M(eA2,eA2), A2_3 = M(A2_2,eA2), A2_4 = M(A2_2,A2_2);
    E2<CIv> A1_2 = M(eA1,eA1), A1_4 = M(A1_2,A1_2), A0_2 = M(eA0,eA0), Ah0_2 = M(eAh0,eAh0), A0A2 = M(eA0,eA2);
    E2<CIv> det = M(M(eB4,eB4), M(A0_2,Ah0_2));
    det = e2_sub(det, M(M(eB4,eB3), M(M(eA0,eA1),Ah0_2)));
    det = e2_add(det, M(M(eB4,eC2), M(e2_sub(A1_2,A0A2),Ah0_2)));
    det = e2_sub(det, M(M(eB4,eSh1), M(M(eA1,e2_sub(A1_2,e2_sc(2.0,A0A2))),eAh0)));
    det = e2_add(det, M(M(eB4,eSh0), e2_add(e2_sub(A1_4,e2_sc(3.0,M(A1_2,A0A2))),M(A0A2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eB3,eB3),M(eC2,eB4)), M(A0A2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eB3,eC2),M(eS1,eB4)), M(M(eA1,eA2),Ah0_2)));
    det = e2_add(det, M(e2_sub(M(eB3,eSh1),M(eeSh0,eB4)), M(M(eA2,e2_sub(A1_2,A0A2)),eAh0)));
    det = e2_sub(det, M(M(eB3,eSh0), M(M(eA1,eA2),e2_sub(A1_2,e2_sc(2.0,A0A2)))));
    det = e2_add(det, M(e2_sub(M(eC2,eC2),M(eS1,eB3)), M(A2_2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eC2,eSh1),M(eeSh0,eB3)), M(M(eA1,A2_2),eAh0)));
    det = e2_add(det, M(M(eC2,eSh0), M(A2_2,e2_sub(A1_2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eS1,eSh1),M(eeSh0,eC2)), M(A2_3,eAh0)));
    det = e2_sub(det, M(M(eS1,eSh0), M(eA1,A2_3)));
    det = e2_add(det, M(M(eeSh0,eSh0), M(eEps,A2_4)));
    return det.c1 / (q1 * q1);
}

static inline CDual6 eval_P16_div_eps2_d6(const CoincRealD6& R, const CIv& t) {
    CIv t2 = t*t, t3 = t2*t, t4 = t2*t2, op_t2 = CIv(1.0)+t2, om_t2 = CIv(1.0)-t2;
    CIv T1x = (-2.0)*t, U1x = om_t2, U1y = 2.0*t, t_1pt2 = t*op_t2;
    Dual6 op2 = d_sqr(R.op_e1), om2 = d_sqr(R.om_e1);
    CDual6 q1 = CDual6(R.op_e1)+t2*R.om_e1, D1 = CDual6(op2)+t2*om2, T1y = CDual6(R.op_e1)-t2*R.om_e1;
    CDual6 Lh = CDual6(R.m-4.0*R.ld)-(2.0*t)*(R.e1*R.gam)-t2*R.m, Zh = om_t2*R.by-(2.0*t)*R.bx;
    CDual6 Lh_p = CDual6(-2.0*(R.e1*R.gam))-(2.0*t)*R.m, Zh_p = (-2.0*t)*R.by-CDual6(2.0*R.bx);
    CDual6 q1_p = (2.0*t)*R.om_e1, D1_p = (2.0*t)*om2, Lh2 = Lh*Lh, Zh2 = Zh*Zh;
    CDual6 f = op_t2*Lh2+D1*Zh2, f_p = (2.0*t)*Lh2+(2.0*op_t2)*(Lh*Lh_p)+D1_p*Zh2+(2.0*D1)*(Zh*Zh_p);
    CDual6 W = f_p*(q1*D1)-f*(2.0*(q1_p*D1)+q1*D1_p);
    CDual6 P16_2 = ((-32.0*(op_t2*op_t2*t))*d_sqr(R.e1))*(T1y*W);

    CDual6 q1_T1x = T1x*q1, q1_T1y = q1*T1y, two_e1_t1pt2 = (2.0*t_1pt2)*R.e1;
    E4<CDual6> a2 = e4_sub(e4_neg(e4_add(e4_cd_sc(q1_T1x,R.Px),e4_cd_sc(q1_T1y,R.Py))),e4_cd_sc(two_e1_t1pt2,R.mu));
    E4<CDual6> a1 = e4_add(e4_cd_sc(2.0*q1_T1x,R.d_Qx),e4_cd_sc(2.0*q1_T1y,R.d_Qy));
    E4<CDual6> a0 = e4_sub(e4_add(e4_cd_sc(q1_T1x,R.d2_Px),e4_cd_sc(q1_T1y,R.d2_Py)),e4_cd_sc(two_e1_t1pt2,R.c2m));
    E4<CDual6> b4 = e4_neg(e4_add(e4_cd_sc_civ(U1x,R.mu2_d_Qx),e4_cd_sc_civ(U1y,R.mu2_d_Qy)));
    E4<CDual6> b3 = e4_sub(e4_add(e4_cd_sc_civ((-2.0)*U1x,R.mu_Px),e4_cd_sc_civ((-2.0)*U1y,R.mu_Py)),e4_cd_sc(2.0*q1,R.e2));
    E4<CDual6> b1 = e4_sub(e4_add(e4_cd_sc_civ((-2.0)*U1x,R.c2m_Px),e4_cd_sc_civ((-2.0)*U1y,R.c2m_Py)),e4_cd_sc(2.0*q1,R.e2_d2));
    E4<CDual6> b0 = e4_add(e4_cd_sc_civ(U1x,R.c2m2_d_Qx),e4_cd_sc_civ(U1y,R.c2m2_d_Qy));

    E4<CDual6> A2=a2, A1=e4_add(e4_sc(2.0*t,a2),a1), A0=e4_add(e4_add(e4_sc(t2,a2),e4_sc(t,a1)),a0);
    E4<CDual6> B4=b4, B3=e4_add(e4_sc(4.0*t,b4),b3), B2=e4_add(e4_sc(6.0*t2,b4),e4_sc(3.0*t,b3));
    E4<CDual6> B1=e4_add(e4_add(e4_sc(4.0*t3,b4),e4_sc(3.0*t2,b3)),b1);
    E4<CDual6> B0=e4_add(e4_add(e4_add(e4_sc(t4,b4),e4_sc(t3,b3)),e4_sc(t,b1)),b0);
    E4<CDual6> S1=e4_add(A1,B1), S0=e4_add(A0,B0), C2=e4_add(B2,A2);
    CDual6 A1_c0=(2.0*op_t2)*D1, A0_c1=op_t2*(R.gam*(q1*q1)+(2.0*t_1pt2)*(om2*R.ld)+(2.0*(t*om_t2))*(R.e1*R.m));
    auto tail1 = [&](const E4<CDual6>& x) -> CDual6 { return x.c1+R.eps*x.c2+R.eps2*x.c3; };
    CDual6 Zc(Dual6(0.0));
    E2<CDual6> eA2{A2.c0,tail1(A2)}, eA1{A1_c0,tail1(A1)}, eAh0{A0_c1,A0.c2+R.eps*A0.c3}, eA0{Zc,eAh0.c0+R.eps*eAh0.c1};
    E2<CDual6> eB4{B4.c0,tail1(B4)}, eB3{B3.c0,tail1(B3)}, eC2{C2.c0,tail1(C2)};
    E2<CDual6> eSh1{S1.c1,S1.c2+R.eps*S1.c3}, eS1{Zc,eSh1.c0+R.eps*eSh1.c1};
    E2<CDual6> eSh0{S0.c2,S0.c3}, eeSh0{Zc,eSh0.c0+R.eps*eSh0.c1}, eEps{Zc,CDual6(Dual6(1.0))};
    auto M = [&](const E2<CDual6>& x, const E2<CDual6>& y) { return e2_mul(x, y, R.eps); };
    E2<CDual6> A2_2=M(eA2,eA2), A2_3=M(A2_2,eA2), A2_4=M(A2_2,A2_2), A1_2=M(eA1,eA1), A1_4=M(A1_2,A1_2);
    E2<CDual6> A0_2=M(eA0,eA0), Ah0_2=M(eAh0,eAh0), A0A2=M(eA0,eA2);
    E2<CDual6> det = M(M(eB4,eB4),M(A0_2,Ah0_2));
    det = e2_sub(det, M(M(eB4,eB3),M(M(eA0,eA1),Ah0_2)));
    det = e2_add(det, M(M(eB4,eC2),M(e2_sub(A1_2,A0A2),Ah0_2)));
    det = e2_sub(det, M(M(eB4,eSh1),M(M(eA1,e2_sub(A1_2,e2_sc(2.0,A0A2))),eAh0)));
    det = e2_add(det, M(M(eB4,eSh0),e2_add(e2_sub(A1_4,e2_sc(3.0,M(A1_2,A0A2))),M(A0A2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eB3,eB3),M(eC2,eB4)),M(A0A2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eB3,eC2),M(eS1,eB4)),M(M(eA1,eA2),Ah0_2)));
    det = e2_add(det, M(e2_sub(M(eB3,eSh1),M(eeSh0,eB4)),M(M(eA2,e2_sub(A1_2,A0A2)),eAh0)));
    det = e2_sub(det, M(M(eB3,eSh0),M(M(eA1,eA2),e2_sub(A1_2,e2_sc(2.0,A0A2)))));
    det = e2_add(det, M(e2_sub(M(eC2,eC2),M(eS1,eB3)),M(A2_2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eC2,eSh1),M(eeSh0,eB3)),M(M(eA1,A2_2),eAh0)));
    det = e2_add(det, M(M(eC2,eSh0),M(A2_2,e2_sub(A1_2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eS1,eSh1),M(eeSh0,eC2)),M(A2_3,eAh0)));
    det = e2_sub(det, M(M(eS1,eSh0),M(eA1,A2_3)));
    det = e2_add(det, M(M(eeSh0,eSh0),M(eEps,A2_4)));
    return P16_2 + R.eps * (det.c1 / (q1 * q1));
}

static inline CDual6 eval_D1_d6(const CoincRealD6& R, const CIv& t) {
    CIv t2 = t*t, t3 = t2*t, t4 = t2*t2, op_t2 = CIv(1.0)+t2, om_t2 = CIv(1.0)-t2;
    CIv T1x = (-2.0)*t, U1x = om_t2, U1y = 2.0*t, t_1pt2 = t*op_t2;
    Dual6 op2 = d_sqr(R.op_e1), om2 = d_sqr(R.om_e1);
    CDual6 q1 = CDual6(R.op_e1)+t2*R.om_e1, D1 = CDual6(op2)+t2*om2, T1y = CDual6(R.op_e1)-t2*R.om_e1;
    CDual6 q1_T1x = T1x*q1, q1_T1y = q1*T1y, two_e1_t1pt2 = (2.0*t_1pt2)*R.e1;
    E4<CDual6> a2 = e4_sub(e4_neg(e4_add(e4_cd_sc(q1_T1x,R.Px),e4_cd_sc(q1_T1y,R.Py))),e4_cd_sc(two_e1_t1pt2,R.mu));
    E4<CDual6> a1 = e4_add(e4_cd_sc(2.0*q1_T1x,R.d_Qx),e4_cd_sc(2.0*q1_T1y,R.d_Qy));
    E4<CDual6> a0 = e4_sub(e4_add(e4_cd_sc(q1_T1x,R.d2_Px),e4_cd_sc(q1_T1y,R.d2_Py)),e4_cd_sc(two_e1_t1pt2,R.c2m));
    E4<CDual6> b4 = e4_neg(e4_add(e4_cd_sc_civ(U1x,R.mu2_d_Qx),e4_cd_sc_civ(U1y,R.mu2_d_Qy)));
    E4<CDual6> b3 = e4_sub(e4_add(e4_cd_sc_civ((-2.0)*U1x,R.mu_Px),e4_cd_sc_civ((-2.0)*U1y,R.mu_Py)),e4_cd_sc(2.0*q1,R.e2));
    E4<CDual6> b1 = e4_sub(e4_add(e4_cd_sc_civ((-2.0)*U1x,R.c2m_Px),e4_cd_sc_civ((-2.0)*U1y,R.c2m_Py)),e4_cd_sc(2.0*q1,R.e2_d2));
    E4<CDual6> b0 = e4_add(e4_cd_sc_civ(U1x,R.c2m2_d_Qx),e4_cd_sc_civ(U1y,R.c2m2_d_Qy));
    E4<CDual6> A2=a2, A1=e4_add(e4_sc(2.0*t,a2),a1), A0=e4_add(e4_add(e4_sc(t2,a2),e4_sc(t,a1)),a0);
    E4<CDual6> B4=b4, B3=e4_add(e4_sc(4.0*t,b4),b3), B2=e4_add(e4_sc(6.0*t2,b4),e4_sc(3.0*t,b3));
    E4<CDual6> B1=e4_add(e4_add(e4_sc(4.0*t3,b4),e4_sc(3.0*t2,b3)),b1);
    E4<CDual6> B0=e4_add(e4_add(e4_add(e4_sc(t4,b4),e4_sc(t3,b3)),e4_sc(t,b1)),b0);
    E4<CDual6> S1=e4_add(A1,B1), S0=e4_add(A0,B0), C2=e4_add(B2,A2);
    CDual6 A1_c0=(2.0*op_t2)*D1, A0_c1=op_t2*(R.gam*(q1*q1)+(2.0*t_1pt2)*(om2*R.ld)+(2.0*(t*om_t2))*(R.e1*R.m));
    auto tail1 = [&](const E4<CDual6>& x) -> CDual6 { return x.c1+R.eps*x.c2+R.eps2*x.c3; };
    CDual6 Zc(Dual6(0.0));
    E2<CDual6> eA2{A2.c0,tail1(A2)}, eA1{A1_c0,tail1(A1)}, eAh0{A0_c1,A0.c2+R.eps*A0.c3}, eA0{Zc,eAh0.c0+R.eps*eAh0.c1};
    E2<CDual6> eB4{B4.c0,tail1(B4)}, eB3{B3.c0,tail1(B3)}, eC2{C2.c0,tail1(C2)};
    E2<CDual6> eSh1{S1.c1,S1.c2+R.eps*S1.c3}, eS1{Zc,eSh1.c0+R.eps*eSh1.c1};
    E2<CDual6> eSh0{S0.c2,S0.c3}, eeSh0{Zc,eSh0.c0+R.eps*eSh0.c1}, eEps{Zc,CDual6(Dual6(1.0))};
    auto M = [&](const E2<CDual6>& x, const E2<CDual6>& y) { return e2_mul(x, y, R.eps); };
    E2<CDual6> A2_2=M(eA2,eA2), A2_3=M(A2_2,eA2), A2_4=M(A2_2,A2_2), A1_2=M(eA1,eA1), A1_4=M(A1_2,A1_2);
    E2<CDual6> A0_2=M(eA0,eA0), Ah0_2=M(eAh0,eAh0), A0A2=M(eA0,eA2);
    E2<CDual6> det = M(M(eB4,eB4),M(A0_2,Ah0_2));
    det = e2_sub(det, M(M(eB4,eB3),M(M(eA0,eA1),Ah0_2)));
    det = e2_add(det, M(M(eB4,eC2),M(e2_sub(A1_2,A0A2),Ah0_2)));
    det = e2_sub(det, M(M(eB4,eSh1),M(M(eA1,e2_sub(A1_2,e2_sc(2.0,A0A2))),eAh0)));
    det = e2_add(det, M(M(eB4,eSh0),e2_add(e2_sub(A1_4,e2_sc(3.0,M(A1_2,A0A2))),M(A0A2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eB3,eB3),M(eC2,eB4)),M(A0A2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eB3,eC2),M(eS1,eB4)),M(M(eA1,eA2),Ah0_2)));
    det = e2_add(det, M(e2_sub(M(eB3,eSh1),M(eeSh0,eB4)),M(M(eA2,e2_sub(A1_2,A0A2)),eAh0)));
    det = e2_sub(det, M(M(eB3,eSh0),M(M(eA1,eA2),e2_sub(A1_2,e2_sc(2.0,A0A2)))));
    det = e2_add(det, M(e2_sub(M(eC2,eC2),M(eS1,eB3)),M(A2_2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eC2,eSh1),M(eeSh0,eB3)),M(M(eA1,A2_2),eAh0)));
    det = e2_add(det, M(M(eC2,eSh0),M(A2_2,e2_sub(A1_2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eS1,eSh1),M(eeSh0,eC2)),M(A2_3,eAh0)));
    det = e2_sub(det, M(M(eS1,eSh0),M(eA1,A2_3)));
    det = e2_add(det, M(M(eeSh0,eSh0),M(eEps,A2_4)));
    return det.c1 / (q1 * q1);
}

// ===================== DEGREE-9 W(i + r*w) EXACT POLYNOMIAL & TABLES =====================
static constexpr int DEG_W = 9;
static constexpr int N_W = 12;
static constexpr int M_SEG = 192;
static constexpr int M_FAST = 48;
static constexpr int K_ARC = 24;

struct WTables {
    CIv w_dir[N_W], w_inv[DEG_W + 1][N_W], w_pt[M_SEG], w_mid_pow[M_SEG][DEG_W + 1];
    CIv w_pt48[M_FAST], w_mid48_pow[M_FAST][DEG_W + 1];
    CIv w_seg96[4 * K_ARC];
    double half_arc_up, half_h2_up, half_arc48_up, half_h2_48_up;
};
static WTables g_wtab;

static void init_tables() {
    const double PI = 3.141592653589793238462643383279502884;
    const double PI_UP = 3.1415926535897936;
    g_wtab.half_arc_up   = div_up(PI_UP, (double)M_SEG);
    g_wtab.half_h2_up    = mul_up(0.5, mul_up(g_wtab.half_arc_up, g_wtab.half_arc_up));
    g_wtab.half_arc48_up = div_up(PI_UP, (double)M_FAST);
    g_wtab.half_h2_48_up = mul_up(0.5, mul_up(g_wtab.half_arc48_up, g_wtab.half_arc48_up));
    for (int k = 0; k < N_W; ++k) {
        double ang = (2 * k + 1) * PI / (double)N_W;
        g_wtab.w_dir[k] = CIv(iv_cos_pt(ang), iv_sin_pt(ang));
        for (int j = 0; j <= DEG_W; ++j) g_wtab.w_inv[j][k] = CIv(iv_cos_pt(-(double)j * ang), iv_sin_pt(-(double)j * ang));
    }
    for (int k = 0; k < M_SEG; ++k) {
        double a = 2.0 * PI * k / M_SEG, mid = (2.0 * k + 1.0) * PI / M_SEG;
        g_wtab.w_pt[k] = CIv(iv_cos_pt(a), iv_sin_pt(a));
        g_wtab.w_mid_pow[k][0] = CIv(1.0);
        for (int j = 1; j <= DEG_W; ++j) g_wtab.w_mid_pow[k][j] = CIv(iv_cos_pt((double)j * mid), iv_sin_pt((double)j * mid));
    }
    for (int k = 0; k < M_FAST; ++k) {
        double a = 2.0 * PI * k / M_FAST, mid = (2.0 * k + 1.0) * PI / M_FAST;
        g_wtab.w_pt48[k] = CIv(iv_cos_pt(a), iv_sin_pt(a));
        g_wtab.w_mid48_pow[k][0] = CIv(1.0);
        for (int j = 1; j <= DEG_W; ++j) g_wtab.w_mid48_pow[k][j] = CIv(iv_cos_pt((double)j * mid), iv_sin_pt((double)j * mid));
    }
    for (int i = 0; i < 4 * K_ARC; ++i) {
        double s0 = 2.0 * PI * i / (4 * K_ARC), s1 = 2.0 * PI * (i + 1) / (4 * K_ARC);
        g_wtab.w_seg96[i] = CIv(iv_cos_seg(s0, s1), iv_sin_seg(s0, s1));
    }
}

static constexpr int DEG16 = 16, N16 = 18, M_D3 = 24;
struct P16Tab {
    CIv w_dir[N16], w_inv[DEG16+1][N16], w_mid_pow[M_SEG][DEG16+1], w_mid48_pow[M_D3][DEG16+1];
    double half_arc48_up, half_h2_48_up;
    double h192_up, h192_2_up, h192_3_up, h192_4_up; // h, h^2/2, h^3/6, h^4/24 for M_SEG=192!
};
static P16Tab g_p16;
static void init_p16_tab() {
    const double PI = 3.141592653589793238462643383279502884;
    const double PI_UP = 3.1415926535897936;
    g_p16.half_arc48_up = div_up(PI_UP, (double)M_D3);
    g_p16.half_h2_48_up = mul_up(0.5, mul_up(g_p16.half_arc48_up, g_p16.half_arc48_up));
    g_p16.h192_up   = div_up(PI_UP, (double)M_SEG);
    g_p16.h192_2_up = mul_up(0.5, mul_up(g_p16.h192_up, g_p16.h192_up));
    g_p16.h192_3_up = div_up(mul_up(g_p16.h192_up, mul_up(g_p16.h192_up, g_p16.h192_up)), 6.0);
    g_p16.h192_4_up = div_up(mul_up(mul_up(g_p16.h192_up, g_p16.h192_up), mul_up(g_p16.h192_up, g_p16.h192_up)), 24.0);
    for (int k = 0; k < N16; ++k) {
        double ang = (2*k+1)*PI/N16;
        g_p16.w_dir[k] = CIv(iv_cos_pt(ang), iv_sin_pt(ang));
        for (int j = 0; j <= DEG16; ++j) g_p16.w_inv[j][k] = CIv(iv_cos_pt(-j*ang), iv_sin_pt(-j*ang));
    }
    for (int k = 0; k < M_SEG; ++k) {
        double mid = (2*k+1)*PI/M_SEG; g_p16.w_mid_pow[k][0] = CIv(1.0);
        for (int j = 1; j <= DEG16; ++j) g_p16.w_mid_pow[k][j] = CIv(iv_cos_pt(j*mid), iv_sin_pt(j*mid));
    }
    for (int k = 0; k < M_D3; ++k) {
        double mid = (2*k+1)*PI/M_D3; g_p16.w_mid48_pow[k][0] = CIv(1.0);
        for (int j = 1; j <= DEG16; ++j) g_p16.w_mid48_pow[k][j] = CIv(iv_cos_pt(j*mid), iv_sin_pt(j*mid));
    }
}

// ===================== PRECOMPUTED EXACT CUBIC35 + D4 GLOBAL/LOCAL TABLE =====================
static constexpr int N_TAB_R = 12;
static const double g_tab_r[N_TAB_R] = {0.03, 0.06, 0.10, 0.15, 0.22, 0.30, 0.40, 0.50, 0.60, 0.70, 0.78, 0.85};

static inline int find_tab_r(double r) {
    for (int i = 0; i < N_TAB_R; ++i) if (std::abs(g_tab_r[i] - r) < 1e-12) return i;
    return -1;
}

static inline CIv eval_D1_raw_iv(Iv ld, Iv m, Iv gam, Iv bx, Iv by, Iv e1, Iv eps, const CIv& t) {
    CoincRealIv R;
    R.e1 = e1; R.eps = eps; R.eps2 = iv_sqr(eps); R.eps3 = R.eps2 * eps;
    R.ld = ld; R.m = m; R.gam = gam; R.bx = bx; R.by = by;
    R.op_e1 = Iv(1.0) + e1; R.om_e1 = Iv(1.0) - e1;
    Iv Z(0.0);
    R.d = {Iv(1.0), -ld, Z, Z}; R.d2 = {Iv(1.0), -2.0*ld, iv_sqr(ld), Z};
    R.mu = {R.om_e1, m, Z, Z}; R.mud2 = e4_mul(R.mu, R.d2, eps, R.eps2, R.eps3);
    R.e2 = {e1, -R.mud2.c1, -R.mud2.c2, -R.mud2.c3}; R.c2m = {R.op_e1, -R.mud2.c1, -R.mud2.c2, -R.mud2.c3};
    Iv sg2 = iv_sqr(gam), sa2 = R.eps2 * sg2;
    Iv ca = iv_sqrt(Iv(1.0) - sa2), kap = Iv(1.0) / (Iv(1.0) + ca), kg2 = kap * sg2;
    Iv bx2 = iv_sqr(bx), by2 = iv_sqr(by), bxby = bx * by, hek = 0.5 * (eps * kg2);
    R.Px = {Iv(1.0), Z, -0.5*(sg2+by2), 0.5*(gam*bxby) + hek*(by2-kg2)};
    R.Py = {Z, gam, 0.5*bxby, -0.5*(gam*bx2) - hek*bxby};
    R.Qx = {Z, -gam, 0.5*bxby, 0.5*(gam*by2) - hek*bxby};
    R.Qy = {Iv(1.0), Z, -0.5*(sg2+bx2), -0.5*(gam*bxby) + hek*(bx2-kg2)};
    auto M4 = [&](const E4<Iv>& a, const E4<Iv>& b) { return e4_mul(a, b, eps, R.eps2, R.eps3); };
    R.d_Qx = M4(R.d, R.Qx); R.d_Qy = M4(R.d, R.Qy); R.d2_Px = M4(R.d2, R.Px); R.d2_Py = M4(R.d2, R.Py);
    E4<Iv> mu2 = M4(R.mu, R.mu), c2m2 = M4(R.c2m, R.c2m);
    R.mu2_d_Qx = M4(mu2, R.d_Qx); R.mu2_d_Qy = M4(mu2, R.d_Qy);
    R.mu_Px = M4(R.mu, R.Px); R.mu_Py = M4(R.mu, R.Py);
    R.c2m_Px = M4(R.c2m, R.Px); R.c2m_Py = M4(R.c2m, R.Py);
    R.e2_d2 = M4(R.e2, R.d2); R.c2m2_d_Qx = M4(c2m2, R.d_Qx); R.c2m2_d_Qy = M4(c2m2, R.d_Qy);
    return eval_D1_iv(R, t);
}

// Fast 1-variable Dual<1> derivative d(D^(1))/deps for exact global D_4 bound!
using Dual1 = Dual<1>;
using CDual1 = CDual<1>;
static inline E4<CDual1> e4_cd1_sc(const CDual1& s, const E4<Dual1>& a) { return {a.c0*s, a.c1*s, a.c2*s, a.c3*s}; }
static inline E4<CDual1> e4_cd1_sc_civ(const CIv& s, const E4<Dual1>& a) { return {s*a.c0, s*a.c1, s*a.c2, s*a.c3}; }

static inline CDual1 eval_D1_d1_core(Iv ld, Iv m, Iv gam, Iv bx, Iv by, Dual1 e1d, Dual1 eps, const CIv& t) {
    Dual1 eps2 = d_sqr(eps), eps3 = eps2 * eps;
    Dual1 ldd(ld), md(m), gamd(gam), bxd(bx), byd(by);
    Dual1 op_e1 = Dual1(1.0) + e1d, om_e1 = Dual1(1.0) - e1d, Z(0.0);
    E4<Dual1> d = {Dual1(1.0), -ldd, Z, Z}, d2 = {Dual1(1.0), -2.0*ldd, d_sqr(ldd), Z};
    E4<Dual1> mu = {om_e1, md, Z, Z}, mud2 = e4_mul(mu, d2, eps, eps2, eps3);
    E4<Dual1> e2 = {e1d, -mud2.c1, -mud2.c2, -mud2.c3}, c2m = {op_e1, -mud2.c1, -mud2.c2, -mud2.c3};
    Dual1 sg2 = d_sqr(gamd), sa2 = eps2 * sg2;
    Dual1 ca = d_sqrt(Dual1(1.0) - sa2), kap = d_inv(Dual1(1.0) + ca), kg2 = kap * sg2;
    Dual1 bx2 = d_sqr(bxd), by2 = d_sqr(byd), bxby = bxd * byd, hek = 0.5 * (eps * kg2);
    auto M4 = [&](const E4<Dual1>& a, const E4<Dual1>& b) { return e4_mul(a, b, eps, eps2, eps3); };
    E4<Dual1> Px = {Dual1(1.0), Z, -0.5*(sg2+by2), 0.5*(gamd*bxby) + hek*(by2-kg2)};
    E4<Dual1> Py = {Z, gamd, 0.5*bxby, -0.5*(gamd*bx2) - hek*bxby};
    E4<Dual1> Qx = {Z, -gamd, 0.5*bxby, 0.5*(gamd*by2) - hek*bxby};
    E4<Dual1> Qy = {Dual1(1.0), Z, -0.5*(sg2+bx2), -0.5*(gamd*bxby) + hek*(bx2-kg2)};
    E4<Dual1> d_Qx = M4(d, Qx), d_Qy = M4(d, Qy), d2_Px = M4(d2, Px), d2_Py = M4(d2, Py);
    E4<Dual1> mu2 = M4(mu, mu), c2m2 = M4(c2m, c2m);
    E4<Dual1> mu2_d_Qx = M4(mu2, d_Qx), mu2_d_Qy = M4(mu2, d_Qy);
    E4<Dual1> mu_Px = M4(mu, Px), mu_Py = M4(mu, Py), c2m_Px = M4(c2m, Px), c2m_Py = M4(c2m, Py);
    E4<Dual1> e2_d2 = M4(e2, d2), c2m2_d_Qx = M4(c2m2, d_Qx), c2m2_d_Qy = M4(c2m2, d_Qy);
    CIv t2 = t*t, t3 = t2*t, t4 = t2*t2, op_t2 = CIv(1.0)+t2, om_t2 = CIv(1.0)-t2;
    CIv T1x = (-2.0)*t, U1x = om_t2, U1y = 2.0*t, t_1pt2 = t*op_t2;
    Dual1 op2 = d_sqr(op_e1), om2 = d_sqr(om_e1);
    CDual1 q1 = CDual1(op_e1)+t2*om_e1, D1 = CDual1(op2)+t2*om2, T1y = CDual1(op_e1)-t2*om_e1;
    CDual1 q1_T1x = T1x*q1, q1_T1y = q1*T1y, two_e1_t1pt2 = (2.0*t_1pt2)*e1d;
    E4<CDual1> a2 = e4_sub(e4_neg(e4_add(e4_cd1_sc(q1_T1x,Px),e4_cd1_sc(q1_T1y,Py))),e4_cd1_sc(two_e1_t1pt2,mu));
    E4<CDual1> a1 = e4_add(e4_cd1_sc(2.0*q1_T1x,d_Qx),e4_cd1_sc(2.0*q1_T1y,d_Qy));
    E4<CDual1> a0 = e4_sub(e4_add(e4_cd1_sc(q1_T1x,d2_Px),e4_cd1_sc(q1_T1y,d2_Py)),e4_cd1_sc(two_e1_t1pt2,c2m));
    E4<CDual1> b4 = e4_neg(e4_add(e4_cd1_sc_civ(U1x,mu2_d_Qx),e4_cd1_sc_civ(U1y,mu2_d_Qy)));
    E4<CDual1> b3 = e4_sub(e4_add(e4_cd1_sc_civ((-2.0)*U1x,mu_Px),e4_cd1_sc_civ((-2.0)*U1y,mu_Py)),e4_cd1_sc(2.0*q1,e2));
    E4<CDual1> b1 = e4_sub(e4_add(e4_cd1_sc_civ((-2.0)*U1x,c2m_Px),e4_cd1_sc_civ((-2.0)*U1y,c2m_Py)),e4_cd1_sc(2.0*q1,e2_d2));
    E4<CDual1> b0 = e4_add(e4_cd1_sc_civ(U1x,c2m2_d_Qx),e4_cd1_sc_civ(U1y,c2m2_d_Qy));
    E4<CDual1> A2=a2, A1=e4_add(e4_sc(2.0*t,a2),a1), A0=e4_add(e4_add(e4_sc(t2,a2),e4_sc(t,a1)),a0);
    E4<CDual1> B4=b4, B3=e4_add(e4_sc(4.0*t,b4),b3), B2=e4_add(e4_sc(6.0*t2,b4),e4_sc(3.0*t,b3));
    E4<CDual1> B1=e4_add(e4_add(e4_sc(4.0*t3,b4),e4_sc(3.0*t2,b3)),b1);
    E4<CDual1> B0=e4_add(e4_add(e4_add(e4_sc(t4,b4),e4_sc(t3,b3)),e4_sc(t,b1)),b0);
    E4<CDual1> S1=e4_add(A1,B1), S0=e4_add(A0,B0), C2=e4_add(B2,A2);
    CDual1 A1_c0=(2.0*op_t2)*D1, A0_c1=op_t2*(gamd*(q1*q1)+(2.0*t_1pt2)*(om2*ldd)+(2.0*(t*om_t2))*(e1d*md));
    auto tail1 = [&](const E4<CDual1>& x) -> CDual1 { return x.c1+eps*x.c2+eps2*x.c3; };
    CDual1 Zc(Dual1(0.0));
    E2<CDual1> eA2{A2.c0,tail1(A2)}, eA1{A1_c0,tail1(A1)}, eAh0{A0_c1,A0.c2+eps*A0.c3}, eA0{Zc,eAh0.c0+eps*eAh0.c1};
    E2<CDual1> eB4{B4.c0,tail1(B4)}, eB3{B3.c0,tail1(B3)}, eC2{C2.c0,tail1(C2)};
    E2<CDual1> eSh1{S1.c1,S1.c2+eps*S1.c3}, eS1{Zc,eSh1.c0+eps*eSh1.c1};
    E2<CDual1> eSh0{S0.c2,S0.c3}, eeSh0{Zc,eSh0.c0+eps*eSh0.c1}, eEps{Zc,CDual1(Dual1(1.0))};
    auto M = [&](const E2<CDual1>& x, const E2<CDual1>& y) { return e2_mul(x, y, eps); };
    E2<CDual1> A2_2=M(eA2,eA2), A2_3=M(A2_2,eA2), A2_4=M(A2_2,A2_2), A1_2=M(eA1,eA1), A1_4=M(A1_2,A1_2);
    E2<CDual1> A0_2=M(eA0,eA0), Ah0_2=M(eAh0,eAh0), A0A2=M(eA0,eA2);
    E2<CDual1> det = M(M(eB4,eB4),M(A0_2,Ah0_2));
    det = e2_sub(det, M(M(eB4,eB3),M(M(eA0,eA1),Ah0_2)));
    det = e2_add(det, M(M(eB4,eC2),M(e2_sub(A1_2,A0A2),Ah0_2)));
    det = e2_sub(det, M(M(eB4,eSh1),M(M(eA1,e2_sub(A1_2,e2_sc(2.0,A0A2))),eAh0)));
    det = e2_add(det, M(M(eB4,eSh0),e2_add(e2_sub(A1_4,e2_sc(3.0,M(A1_2,A0A2))),M(A0A2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eB3,eB3),M(eC2,eB4)),M(A0A2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eB3,eC2),M(eS1,eB4)),M(M(eA1,eA2),Ah0_2)));
    det = e2_add(det, M(e2_sub(M(eB3,eSh1),M(eeSh0,eB4)),M(M(eA2,e2_sub(A1_2,A0A2)),eAh0)));
    det = e2_sub(det, M(M(eB3,eSh0),M(M(eA1,eA2),e2_sub(A1_2,e2_sc(2.0,A0A2)))));
    det = e2_add(det, M(e2_sub(M(eC2,eC2),M(eS1,eB3)),M(A2_2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eC2,eSh1),M(eeSh0,eB3)),M(M(eA1,A2_2),eAh0)));
    det = e2_add(det, M(M(eC2,eSh0),M(A2_2,e2_sub(A1_2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eS1,eSh1),M(eeSh0,eC2)),M(A2_3,eAh0)));
    det = e2_sub(det, M(M(eS1,eSh0),M(eA1,A2_3)));
    det = e2_add(det, M(M(eeSh0,eSh0),M(eEps,A2_4)));
    return det.c1 / (q1 * q1);
}

static inline double eval_D4_eps_deriv_hi(Iv ld, Iv m, Iv gam, Iv bx, Iv by, Iv e1, Iv eps_iv, const CIv& t) {
    CDual1 d1 = eval_D1_d1_core(ld, m, gam, bx, by, Dual1(e1), Dual1::var(eps_iv, 0), t);
    return CIv(d1.re.d[0], d1.im.d[0]).abs_hi();
}

// Exact truncated polynomial ring C[delta]/(delta^11) for zero-wrapping D_3(u, e1_mid + delta, t)!
// Algebraically: deg_{e1}(det.c1) <= 12 and q1^2 | det.c1 in Z[u, e1, t] with deg_{e1}(q1^2) = 2 => deg_{e1}(D_3) <= 10!
static constexpr int PDEG = 10;
struct CPoly11 {
    CIv c[PDEG + 1];
    CPoly11() { for (int i = 0; i <= PDEG; ++i) c[i] = CIv(0.0); }
    explicit CPoly11(const CIv& v) { c[0] = v; for (int i = 1; i <= PDEG; ++i) c[i] = CIv(0.0); }
    explicit CPoly11(double v) : CPoly11(CIv(v)) {}
};
static inline CPoly11 operator+(const CPoly11& a, const CPoly11& b) {
    CPoly11 r; for (int i = 0; i <= PDEG; ++i) r.c[i] = a.c[i] + b.c[i]; return r;
}
static inline CPoly11 operator-(const CPoly11& a, const CPoly11& b) {
    CPoly11 r; for (int i = 0; i <= PDEG; ++i) r.c[i] = a.c[i] - b.c[i]; return r;
}
static inline CPoly11 operator-(const CPoly11& a) {
    CPoly11 r; for (int i = 0; i <= PDEG; ++i) r.c[i] = -a.c[i]; return r;
}
static inline CPoly11 operator*(double s, const CPoly11& a) {
    CPoly11 r; for (int i = 0; i <= PDEG; ++i) r.c[i] = s * a.c[i]; return r;
}
static inline CPoly11 operator*(const CIv& s, const CPoly11& a) {
    CPoly11 r; for (int i = 0; i <= PDEG; ++i) r.c[i] = s * a.c[i]; return r;
}
static inline CPoly11 operator*(const CPoly11& a, const CPoly11& b) {
    CPoly11 r;
    for (int i = 0; i <= PDEG; ++i) {
        if (a.c[i].re.lo == 0.0 && a.c[i].re.hi == 0.0 && a.c[i].im.lo == 0.0 && a.c[i].im.hi == 0.0) continue;
        for (int j = 0; i + j <= PDEG; ++j) r.c[i + j] = r.c[i + j] + a.c[i] * b.c[j];
    }
    return r;
}
static inline CPoly11 cp11_div_lin(const CPoly11& a, const CIv& q0, const CIv& q1) {
    CPoly11 r;
    CIv inv_q0 = CIv(1.0) / q0;
    r.c[0] = a.c[0] * inv_q0;
    for (int i = 1; i <= PDEG; ++i) r.c[i] = (a.c[i] - q1 * r.c[i - 1]) * inv_q0;
    return r;
}
static inline CPoly11 eval_D3_poly11(double ld, double m, double gam, double bx, double by, double em, const CIv& t) {
    auto e4_m0 = [](const E4<CPoly11>& a, const E4<CPoly11>& b) -> E4<CPoly11> {
        return { a.c0*b.c0, a.c0*b.c1 + a.c1*b.c0,
                 a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0,
                 a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0 };
    };
    auto e4_a0 = [](const E4<CPoly11>& a, const E4<CPoly11>& b) -> E4<CPoly11> {
        return { a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3 };
    };
    auto e4_s0 = [](const E4<CPoly11>& a, const E4<CPoly11>& b) -> E4<CPoly11> {
        return { a.c0-b.c0, a.c1-b.c1, a.c2-b.c2, a.c3-b.c3 };
    };
    auto e4_n0 = [](const E4<CPoly11>& a) -> E4<CPoly11> { return {-a.c0, -a.c1, -a.c2, -a.c3}; };
    auto e4_sc_p = [](const CPoly11& s, const E4<CPoly11>& a) -> E4<CPoly11> {
        return { s*a.c0, s*a.c1, s*a.c2, s*a.c3 };
    };
    auto e4_sc_c = [](const CIv& s, const E4<CPoly11>& a) -> E4<CPoly11> {
        return { s*a.c0, s*a.c1, s*a.c2, s*a.c3 };
    };
    CPoly11 e1; e1.c[0] = CIv(em); e1.c[1] = CIv(1.0);
    CPoly11 op_e1 = CPoly11(1.0) + e1, om_e1 = CPoly11(1.0) - e1, Z(0.0);
    CPoly11 Pld(ld), Pm(m), Pgam(gam), Pbx(bx), Pby(by);
    E4<CPoly11> d = {CPoly11(1.0), -Pld, Z, Z}, d2 = {CPoly11(1.0), (-2.0)*Pld, CPoly11(ld*ld), Z};
    E4<CPoly11> mu = {om_e1, Pm, Z, Z}, mud2 = e4_m0(mu, d2);
    E4<CPoly11> e2 = {e1, -mud2.c1, -mud2.c2, -mud2.c3}, c2m = {op_e1, -mud2.c1, -mud2.c2, -mud2.c3};
    double g2 = gam*gam, bx2 = bx*bx, by2 = by*by, bxby = bx*by;
    E4<CPoly11> Px = {CPoly11(1.0), Z, CPoly11(-0.5*(g2+by2)), CPoly11(0.5*gam*bxby)};
    E4<CPoly11> Py = {Z, Pgam, CPoly11(0.5*bxby), CPoly11(-0.5*gam*bx2)};
    E4<CPoly11> Qx = {Z, -Pgam, CPoly11(0.5*bxby), CPoly11(0.5*gam*by2)};
    E4<CPoly11> Qy = {CPoly11(1.0), Z, CPoly11(-0.5*(g2+bx2)), CPoly11(-0.5*gam*bxby)};
    E4<CPoly11> d_Qx = e4_m0(d, Qx), d_Qy = e4_m0(d, Qy), d2_Px = e4_m0(d2, Px), d2_Py = e4_m0(d2, Py);
    E4<CPoly11> mu2 = e4_m0(mu, mu), c2m2 = e4_m0(c2m, c2m);
    E4<CPoly11> mu2_d_Qx = e4_m0(mu2, d_Qx), mu2_d_Qy = e4_m0(mu2, d_Qy);
    E4<CPoly11> mu_Px = e4_m0(mu, Px), mu_Py = e4_m0(mu, Py), c2m_Px = e4_m0(c2m, Px), c2m_Py = e4_m0(c2m, Py);
    E4<CPoly11> e2_d2 = e4_m0(e2, d2), c2m2_d_Qx = e4_m0(c2m2, d_Qx), c2m2_d_Qy = e4_m0(c2m2, d_Qy);
    CIv t2 = t*t, t3 = t2*t, t4 = t2*t2, op_t2 = CIv(1.0)+t2, om_t2 = CIv(1.0)-t2;
    CIv T1x = (-2.0)*t, U1x = om_t2, U1y = 2.0*t, t_1pt2 = t*op_t2;
    CPoly11 op2 = op_e1*op_e1, om2 = om_e1*om_e1;
    CPoly11 q1 = op_e1 + t2*om_e1, D1 = op2 + t2*om2, T1y = op_e1 - t2*om_e1;
    CPoly11 q1_T1x = T1x*q1, q1_T1y = q1*T1y, te = (2.0*t_1pt2)*e1;
    E4<CPoly11> a2 = e4_s0(e4_n0(e4_a0(e4_sc_p(q1_T1x,Px),e4_sc_p(q1_T1y,Py))),e4_sc_p(te,mu));
    E4<CPoly11> a1 = e4_a0(e4_sc_p(2.0*q1_T1x,d_Qx),e4_sc_p(2.0*q1_T1y,d_Qy));
    E4<CPoly11> a0 = e4_s0(e4_a0(e4_sc_p(q1_T1x,d2_Px),e4_sc_p(q1_T1y,d2_Py)),e4_sc_p(te,c2m));
    E4<CPoly11> b4 = e4_n0(e4_a0(e4_sc_c(U1x,mu2_d_Qx),e4_sc_c(U1y,mu2_d_Qy)));
    E4<CPoly11> b3 = e4_s0(e4_a0(e4_sc_c((-2.0)*U1x,mu_Px),e4_sc_c((-2.0)*U1y,mu_Py)),e4_sc_p(2.0*q1,e2));
    E4<CPoly11> b1 = e4_s0(e4_a0(e4_sc_c((-2.0)*U1x,c2m_Px),e4_sc_c((-2.0)*U1y,c2m_Py)),e4_sc_p(2.0*q1,e2_d2));
    E4<CPoly11> b0 = e4_a0(e4_sc_c(U1x,c2m2_d_Qx),e4_sc_c(U1y,c2m2_d_Qy));
    E4<CPoly11> A2=a2, A1=e4_a0(e4_sc_c(2.0*t,a2),a1), A0=e4_a0(e4_a0(e4_sc_c(t2,a2),e4_sc_c(t,a1)),a0);
    E4<CPoly11> B4=b4, B3=e4_a0(e4_sc_c(4.0*t,b4),b3), B2=e4_a0(e4_sc_c(6.0*t2,b4),e4_sc_c(3.0*t,b3));
    E4<CPoly11> B1=e4_a0(e4_a0(e4_sc_c(4.0*t3,b4),e4_sc_c(3.0*t2,b3)),b1);
    E4<CPoly11> B0=e4_a0(e4_a0(e4_a0(e4_sc_c(t4,b4),e4_sc_c(t3,b3)),e4_sc_c(t,b1)),b0);
    E4<CPoly11> S1=e4_a0(A1,B1), S0=e4_a0(A0,B0), C2=e4_a0(B2,A2);
    CPoly11 A1_c0 = (2.0*op_t2)*D1;
    CPoly11 A0_c1 = op_t2*(Pgam*(q1*q1) + (2.0*t_1pt2)*(ld*om2) + (2.0*(t*om_t2))*(m*e1));
    auto M = [](const E2<CPoly11>& x, const E2<CPoly11>& y) -> E2<CPoly11> { return {x.c0*y.c0, x.c0*y.c1 + x.c1*y.c0}; };
    auto A = [](const E2<CPoly11>& x, const E2<CPoly11>& y) -> E2<CPoly11> { return {x.c0+y.c0, x.c1+y.c1}; };
    auto S = [](const E2<CPoly11>& x, const E2<CPoly11>& y) -> E2<CPoly11> { return {x.c0-y.c0, x.c1-y.c1}; };
    auto SC = [](double s, const E2<CPoly11>& x) -> E2<CPoly11> { return {s*x.c0, s*x.c1}; };
    E2<CPoly11> eA2{A2.c0,A2.c1}, eA1{A1_c0,A1.c1}, eAh0{A0_c1,A0.c2}, eA0{Z,A0_c1};
    E2<CPoly11> eB4{B4.c0,B4.c1}, eB3{B3.c0,B3.c1}, eC2{C2.c0,C2.c1};
    E2<CPoly11> eSh1{S1.c1,S1.c2}, eS1{Z,S1.c1}, eSh0{S0.c2,S0.c3}, eeSh0{Z,S0.c2}, eEps{Z,CPoly11(1.0)};
    E2<CPoly11> A2_2=M(eA2,eA2), A2_3=M(A2_2,eA2), A2_4=M(A2_2,A2_2), A1_2=M(eA1,eA1), A1_4=M(A1_2,A1_2);
    E2<CPoly11> A0_2=M(eA0,eA0), Ah0_2=M(eAh0,eAh0), A0A2=M(eA0,eA2);
    E2<CPoly11> det = M(M(eB4,eB4),M(A0_2,Ah0_2));
    det = S(det, M(M(eB4,eB3),M(M(eA0,eA1),Ah0_2)));
    det = A(det, M(M(eB4,eC2),M(S(A1_2,A0A2),Ah0_2)));
    det = S(det, M(M(eB4,eSh1),M(M(eA1,S(A1_2,SC(2.0,A0A2))),eAh0)));
    det = A(det, M(M(eB4,eSh0),A(S(A1_4,SC(3.0,M(A1_2,A0A2))),M(A0A2,A0A2))));
    det = A(det, M(S(M(eB3,eB3),M(eC2,eB4)),M(A0A2,Ah0_2)));
    det = S(det, M(S(M(eB3,eC2),M(eS1,eB4)),M(M(eA1,eA2),Ah0_2)));
    det = A(det, M(S(M(eB3,eSh1),M(eeSh0,eB4)),M(M(eA2,S(A1_2,A0A2)),eAh0)));
    det = S(det, M(M(eB3,eSh0),M(M(eA1,eA2),S(A1_2,SC(2.0,A0A2)))));
    det = A(det, M(S(M(eC2,eC2),M(eS1,eB3)),M(A2_2,Ah0_2)));
    det = S(det, M(S(M(eC2,eSh1),M(eeSh0,eB3)),M(M(eA1,A2_2),eAh0)));
    det = A(det, M(M(eC2,eSh0),M(A2_2,S(A1_2,A0A2))));
    det = A(det, M(S(M(eS1,eSh1),M(eeSh0,eC2)),M(A2_3,eAh0)));
    det = S(det, M(M(eS1,eSh0),M(eA1,A2_3)));
    det = A(det, M(M(eeSh0,eSh0),M(eEps,A2_4)));
    CPoly11 q = cp11_div_lin(det.c1, q1.c[0], q1.c[1]);
    return cp11_div_lin(q, q1.c[0], q1.c[1]);
}

// Exact degree-10 e1-polynomial of D_4(u, em + delta, 0, t) = d(D^(1))/deps|_{eps=0}!
// Algebraically: deg_{e1}(det.c2) <= 12 and q1^2 | det.c2 in Z[u, e1, t] => deg_{e1}(D_4) <= 10!
template<typename T> struct E5 { T c0, c1, c2, c3, c4; };
template<typename T> struct E3 { T c0, c1, c2; };
static inline CPoly11 eval_D4_poly11(double ld, double m, double gam, double bx, double by, double em, const CIv& t) {
    auto m5 = [](const E5<CPoly11>& a, const E5<CPoly11>& b) -> E5<CPoly11> {
        return { a.c0*b.c0,
                 a.c0*b.c1 + a.c1*b.c0,
                 a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0,
                 a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0,
                 a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0 };
    };
    auto a5 = [](const E5<CPoly11>& a, const E5<CPoly11>& b) -> E5<CPoly11> {
        return { a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3, a.c4+b.c4 };
    };
    auto s5 = [](const E5<CPoly11>& a, const E5<CPoly11>& b) -> E5<CPoly11> {
        return { a.c0-b.c0, a.c1-b.c1, a.c2-b.c2, a.c3-b.c3, a.c4-b.c4 };
    };
    auto n5 = [](const E5<CPoly11>& a) -> E5<CPoly11> { return {-a.c0,-a.c1,-a.c2,-a.c3,-a.c4}; };
    auto scp = [](const CPoly11& s, const E5<CPoly11>& a) -> E5<CPoly11> {
        return { s*a.c0, s*a.c1, s*a.c2, s*a.c3, s*a.c4 };
    };
    auto scc = [](const CIv& s, const E5<CPoly11>& a) -> E5<CPoly11> {
        return { s*a.c0, s*a.c1, s*a.c2, s*a.c3, s*a.c4 };
    };
    CPoly11 e1; e1.c[0] = CIv(em); e1.c[1] = CIv(1.0);
    CPoly11 op_e1 = CPoly11(1.0) + e1, om_e1 = CPoly11(1.0) - e1, Z(0.0);
    CPoly11 Pld(ld), Pm(m), Pgam(gam);
    E5<CPoly11> d = {CPoly11(1.0), -Pld, Z, Z, Z}, d2 = {CPoly11(1.0), (-2.0)*Pld, CPoly11(ld*ld), Z, Z};
    E5<CPoly11> mu = {om_e1, Pm, Z, Z, Z}, mud2 = m5(mu, d2);
    E5<CPoly11> e2 = {e1, -mud2.c1, -mud2.c2, -mud2.c3, -mud2.c4};
    E5<CPoly11> c2m = {op_e1, -mud2.c1, -mud2.c2, -mud2.c3, -mud2.c4};
    double g2 = gam*gam, bx2 = bx*bx, by2 = by*by, bxby = bx*by;
    // Exact eps^4 terms: sqrt(1 - eps^2 g2) = 1 - 0.5 g2 eps^2 - 0.125 g2^2 eps^4 + O(eps^6)
    // => Px.c4 = 0.25*g2*by2 - 0.125*g2*g2, Py.c4 = -0.25*g2*bxby, Qx.c4 = -0.25*g2*bxby, Qy.c4 = 0.25*g2*bx2 - 0.125*g2*g2
    E5<CPoly11> Px = {CPoly11(1.0), Z, CPoly11(-0.5*(g2+by2)), CPoly11(0.5*gam*bxby), CPoly11(0.25*g2*by2 - 0.125*g2*g2)};
    E5<CPoly11> Py = {Z, Pgam, CPoly11(0.5*bxby), CPoly11(-0.5*gam*bx2), CPoly11(-0.25*g2*bxby)};
    E5<CPoly11> Qx = {Z, -Pgam, CPoly11(0.5*bxby), CPoly11(0.5*gam*by2), CPoly11(-0.25*g2*bxby)};
    E5<CPoly11> Qy = {CPoly11(1.0), Z, CPoly11(-0.5*(g2+bx2)), CPoly11(-0.5*gam*bxby), CPoly11(0.25*g2*bx2 - 0.125*g2*g2)};
    E5<CPoly11> d_Qx = m5(d, Qx), d_Qy = m5(d, Qy), d2_Px = m5(d2, Px), d2_Py = m5(d2, Py);
    E5<CPoly11> mu2 = m5(mu, mu), c2m2 = m5(c2m, c2m);
    E5<CPoly11> mu2_d_Qx = m5(mu2, d_Qx), mu2_d_Qy = m5(mu2, d_Qy);
    E5<CPoly11> mu_Px = m5(mu, Px), mu_Py = m5(mu, Py), c2m_Px = m5(c2m, Px), c2m_Py = m5(c2m, Py);
    E5<CPoly11> e2_d2 = m5(e2, d2), c2m2_d_Qx = m5(c2m2, d_Qx), c2m2_d_Qy = m5(c2m2, d_Qy);
    CIv t2 = t*t, t3 = t2*t, t4 = t2*t2, op_t2 = CIv(1.0)+t2, om_t2 = CIv(1.0)-t2;
    CIv T1x = (-2.0)*t, U1x = om_t2, U1y = 2.0*t, t_1pt2 = t*op_t2;
    CPoly11 op2 = op_e1*op_e1, om2 = om_e1*om_e1;
    CPoly11 q1 = op_e1 + t2*om_e1, D1 = op2 + t2*om2, T1y = op_e1 - t2*om_e1;
    CPoly11 q1_T1x = T1x*q1, q1_T1y = q1*T1y, te = (2.0*t_1pt2)*e1;
    E5<CPoly11> a2 = s5(n5(a5(scp(q1_T1x,Px),scp(q1_T1y,Py))),scp(te,mu));
    E5<CPoly11> a1 = a5(scp(2.0*q1_T1x,d_Qx),scp(2.0*q1_T1y,d_Qy));
    E5<CPoly11> a0 = s5(a5(scp(q1_T1x,d2_Px),scp(q1_T1y,d2_Py)),scp(te,c2m));
    E5<CPoly11> b4 = n5(a5(scc(U1x,mu2_d_Qx),scc(U1y,mu2_d_Qy)));
    E5<CPoly11> b3 = s5(a5(scc((-2.0)*U1x,mu_Px),scc((-2.0)*U1y,mu_Py)),scp(2.0*q1,e2));
    E5<CPoly11> b1 = s5(a5(scc((-2.0)*U1x,c2m_Px),scc((-2.0)*U1y,c2m_Py)),scp(2.0*q1,e2_d2));
    E5<CPoly11> b0 = a5(scc(U1x,c2m2_d_Qx),scc(U1y,c2m2_d_Qy));
    E5<CPoly11> A2=a2, A1=a5(scc(2.0*t,a2),a1), A0=a5(a5(scc(t2,a2),scc(t,a1)),a0);
    E5<CPoly11> B4=b4, B3=a5(scc(4.0*t,b4),b3), B2=a5(scc(6.0*t2,b4),scc(3.0*t,b3));
    E5<CPoly11> B1=a5(a5(scc(4.0*t3,b4),scc(3.0*t2,b3)),b1);
    E5<CPoly11> B0=a5(a5(a5(scc(t4,b4),scc(t3,b3)),scc(t,b1)),b0);
    E5<CPoly11> S1=a5(A1,B1), S0=a5(A0,B0), C2=a5(B2,A2);
    CPoly11 A1_c0 = (2.0*op_t2)*D1;
    CPoly11 A0_c1 = op_t2*(Pgam*(q1*q1) + (2.0*t_1pt2)*(ld*om2) + (2.0*(t*om_t2))*(m*e1));
    auto M = [](const E3<CPoly11>& x, const E3<CPoly11>& y) -> E3<CPoly11> {
        return {x.c0*y.c0, x.c0*y.c1 + x.c1*y.c0, x.c0*y.c2 + x.c1*y.c1 + x.c2*y.c0};
    };
    auto A = [](const E3<CPoly11>& x, const E3<CPoly11>& y) -> E3<CPoly11> { return {x.c0+y.c0, x.c1+y.c1, x.c2+y.c2}; };
    auto S = [](const E3<CPoly11>& x, const E3<CPoly11>& y) -> E3<CPoly11> { return {x.c0-y.c0, x.c1-y.c1, x.c2-y.c2}; };
    auto SC = [](double s, const E3<CPoly11>& x) -> E3<CPoly11> { return {s*x.c0, s*x.c1, s*x.c2}; };
    E3<CPoly11> eA2{A2.c0,A2.c1,A2.c2}, eA1{A1_c0,A1.c1,A1.c2}, eAh0{A0_c1,A0.c2,A0.c3}, eA0{Z,A0_c1,A0.c2};
    E3<CPoly11> eB4{B4.c0,B4.c1,B4.c2}, eB3{B3.c0,B3.c1,B3.c2}, eC2{C2.c0,C2.c1,C2.c2};
    E3<CPoly11> eSh1{S1.c1,S1.c2,S1.c3}, eS1{Z,S1.c1,S1.c2}, eSh0{S0.c2,S0.c3,S0.c4}, eeSh0{Z,S0.c2,S0.c3}, eEps{Z,CPoly11(1.0),Z};
    E3<CPoly11> A2_2=M(eA2,eA2), A2_3=M(A2_2,eA2), A2_4=M(A2_2,A2_2), A1_2=M(eA1,eA1), A1_4=M(A1_2,A1_2);
    E3<CPoly11> A0_2=M(eA0,eA0), Ah0_2=M(eAh0,eAh0), A0A2=M(eA0,eA2);
    E3<CPoly11> det = M(M(eB4,eB4),M(A0_2,Ah0_2));
    det = S(det, M(M(eB4,eB3),M(M(eA0,eA1),Ah0_2)));
    det = A(det, M(M(eB4,eC2),M(S(A1_2,A0A2),Ah0_2)));
    det = S(det, M(M(eB4,eSh1),M(M(eA1,S(A1_2,SC(2.0,A0A2))),eAh0)));
    det = A(det, M(M(eB4,eSh0),A(S(A1_4,SC(3.0,M(A1_2,A0A2))),M(A0A2,A0A2))));
    det = A(det, M(S(M(eB3,eB3),M(eC2,eB4)),M(A0A2,Ah0_2)));
    det = S(det, M(S(M(eB3,eC2),M(eS1,eB4)),M(M(eA1,eA2),Ah0_2)));
    det = A(det, M(S(M(eB3,eSh1),M(eeSh0,eB4)),M(M(eA2,S(A1_2,A0A2)),eAh0)));
    det = S(det, M(M(eB3,eSh0),M(M(eA1,eA2),S(A1_2,SC(2.0,A0A2)))));
    det = A(det, M(S(M(eC2,eC2),M(eS1,eB3)),M(A2_2,Ah0_2)));
    det = S(det, M(S(M(eC2,eSh1),M(eeSh0,eB3)),M(M(eA1,A2_2),eAh0)));
    det = A(det, M(M(eC2,eSh0),M(A2_2,S(A1_2,A0A2))));
    det = A(det, M(S(M(eS1,eSh1),M(eeSh0,eC2)),M(A2_3,eAh0)));
    det = S(det, M(M(eS1,eSh0),M(eA1,A2_3)));
    det = A(det, M(M(eeSh0,eSh0),M(eEps,A2_4)));
    CPoly11 q = cp11_div_lin(det.c2, q1.c[0], q1.c[1]);
    return cp11_div_lin(q, q1.c[0], q1.c[1]);
}

// Rigorous L1-norm upper bound on homogeneous degree-4 D_4(u, e1, 0, t) over ALL u in C_5 and |e1 - em| <= he!
static inline double quart70_l1_hi(double em, double he, const CIv& t) {
    auto ev = [&](const double a[5]) { return eval_D4_poly11(a[0], a[1], a[2], a[3], a[4], em, t); };
    auto poly_hi = [&](const CPoly11& P) -> double {
        double s = P.c[0].abs_hi(), hp = he;
        for (int d = 1; d <= PDEG; ++d) { s = add_up(s, mul_up(P.c[d].abs_hi(), hp)); hp = mul_up(hp, he); }
        return s;
    };
    double l1 = 0.0;
    CPoly11 c4[5];
    for (int i = 0; i < 5; ++i) { double a[5] = {}; a[i] = 1.0; c4[i] = ev(a); l1 = add_up(l1, poly_hi(c4[i])); }
    CPoly11 c31[5][5];
    Iv inv3 = Iv(1.0) / Iv(3.0);
    auto sc_iv = [](Iv s, const CPoly11& P) -> CPoly11 {
        CPoly11 r; for (int d = 0; d <= PDEG; ++d) r.c[d] = s * P.c[d]; return r;
    };
    for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) {
        double a[5] = {}; a[i] = 1.0; a[j] = 1.0; CPoly11 p11 = ev(a);
        a[j] = -1.0; CPoly11 p1m = ev(a);
        a[i] = 2.0; a[j] = 1.0; CPoly11 p21 = ev(a);
        a[j] = -1.0; CPoly11 p2m = ev(a);
        CPoly11 v22 = 0.5 * (p11 + p1m) - c4[i] - c4[j];
        CPoly11 s1 = 0.5 * (p11 - p1m), s2 = 0.25 * (p21 - p2m);
        CPoly11 v31 = sc_iv(inv3, s2 - s1), v13 = s1 - v31;
        c31[i][j] = v31; c31[j][i] = v13;
        l1 = add_up(l1, add_up(poly_hi(v22), add_up(poly_hi(v31), poly_hi(v13))));
    }
    for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) for (int k = j + 1; k < 5; ++k) {
        double a[5] = {}; a[i] = 1.0; a[j] = 1.0; a[k] = 1.0; CPoly11 ppp = ev(a);
        a[k] = -1.0; CPoly11 ppm = ev(a);
        a[k] = 1.0; a[j] = -1.0; CPoly11 pmp = ev(a);
        a[j] = 1.0; a[i] = -1.0; CPoly11 mpp = ev(a);
        CPoly11 v_ijk = 0.25 * (ppp - ppm - pmp + mpp) - (c31[j][k] + c31[k][j]);
        CPoly11 v_jik = 0.25 * (ppp - ppm - mpp + pmp) - (c31[i][k] + c31[k][i]);
        CPoly11 v_kij = 0.25 * (ppp - pmp - mpp + ppm) - (c31[i][j] + c31[j][i]);
        l1 = add_up(l1, add_up(poly_hi(v_ijk), add_up(poly_hi(v_jik), poly_hi(v_kij))));
    }
    for (int omit = 0; omit < 5; ++omit) {
        int q[4], nq = 0; for (int i = 0; i < 5; ++i) if (i != omit) q[nq++] = i;
        CPoly11 acc;
        for (int s1 = -1; s1 <= 1; s1 += 2)
        for (int s2 = -1; s2 <= 1; s2 += 2)
        for (int s3 = -1; s3 <= 1; s3 += 2) {
            double a[5] = {}; a[q[0]] = 1.0; a[q[1]] = (double)s1; a[q[2]] = (double)s2; a[q[3]] = (double)s3;
            if (s1 * s2 * s3 > 0) acc = acc + ev(a); else acc = acc - ev(a);
        }
        l1 = add_up(l1, poly_hi(0.125 * acc));
    }
    return l1;
}

// Exact 2nd-order eps-jet for rigorous Taylor remainder |d^2(D^(1))/deps^2| on [0, eps_max]!
struct Jet2 {
    Iv v, d1, d2;
    Jet2() : v(0.0), d1(0.0), d2(0.0) {}
    explicit Jet2(double x) : v(x), d1(0.0), d2(0.0) {}
    explicit Jet2(Iv x) : v(x), d1(0.0), d2(0.0) {}
    Jet2(Iv vv, Iv dd1, Iv dd2) : v(vv), d1(dd1), d2(dd2) {}
    static Jet2 var(Iv x) { return Jet2(x, Iv(1.0), Iv(0.0)); }
};
static inline Jet2 operator+(const Jet2& a, const Jet2& b) { return {a.v+b.v, a.d1+b.d1, a.d2+b.d2}; }
static inline Jet2 operator-(const Jet2& a, const Jet2& b) { return {a.v-b.v, a.d1-b.d1, a.d2-b.d2}; }
static inline Jet2 operator-(const Jet2& a) { return {-a.v, -a.d1, -a.d2}; }
static inline Jet2 operator*(double s, const Jet2& a) { return {s*a.v, s*a.d1, s*a.d2}; }
static inline Jet2 operator*(const Jet2& a, const Jet2& b) {
    return {a.v*b.v, a.v*b.d1 + a.d1*b.v, a.v*b.d2 + 2.0*(a.d1*b.d1) + a.d2*b.v};
}
static inline Jet2 j2_sqr(const Jet2& a) { return {iv_sqr(a.v), (2.0*a.v)*a.d1, (2.0*a.v)*a.d2 + 2.0*iv_sqr(a.d1)}; }
static inline Jet2 j2_sqrt(const Jet2& a) {
    Iv s = iv_sqrt(a.v), inv2s = Iv(0.5) / s, d1 = a.d1 * inv2s;
    return {s, d1, (a.d2 - 2.0*iv_sqr(d1)) * inv2s};
}
static inline Jet2 j2_inv(const Jet2& a) {
    Iv inv = Iv(1.0) / a.v, inv2 = iv_sqr(inv), d1 = -(a.d1 * inv2);
    return {inv, d1, -(a.d2 * inv2) - (2.0 * inv) * (a.d1 * d1)};
}
struct CJet2 {
    Jet2 re, im;
    CJet2() : re(), im() {}
    explicit CJet2(const Jet2& r) : re(r), im() {}
    explicit CJet2(const CIv& c) : re(c.re), im(c.im) {}
    CJet2(const Jet2& r, const Jet2& i) : re(r), im(i) {}
};
static inline CJet2 operator+(const CJet2& a, const CJet2& b) { return {a.re+b.re, a.im+b.im}; }
static inline CJet2 operator-(const CJet2& a, const CJet2& b) { return {a.re-b.re, a.im-b.im}; }
static inline CJet2 operator-(const CJet2& a) { return {-a.re, -a.im}; }
static inline CJet2 operator*(double s, const CJet2& a) { return {s*a.re, s*a.im}; }
static inline CJet2 operator*(const CIv& c, const CJet2& a) { return {Jet2(c.re)*a.re - Jet2(c.im)*a.im, Jet2(c.re)*a.im + Jet2(c.im)*a.re}; }
static inline CJet2 operator*(const Jet2& s, const CJet2& a) { return {s*a.re, s*a.im}; }
static inline CJet2 operator*(const CIv& c, const Jet2& s) { return {Jet2(c.re)*s, Jet2(c.im)*s}; }
static inline CJet2 operator*(const CJet2& a, const CJet2& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }
static inline E4<CJet2> e4_cj_sc(const CIv& s, const E4<Jet2>& a) { return {s*a.c0, s*a.c1, s*a.c2, s*a.c3}; }

static inline double eval_D5_eps_d2_hi(Iv ld, Iv m, Iv gam, Iv bx, Iv by, Iv e1, Iv eps_iv, const CIv& t) {
    Jet2 eps = Jet2::var(eps_iv), eps2 = j2_sqr(eps), eps3 = eps2*eps;
    Jet2 ldd(ld), md(m), gamd(gam), bxd(bx), byd(by), e1d(e1);
    Jet2 op_e1(Iv(1.0)+e1), om_e1(Iv(1.0)-e1), Z(0.0);
    E4<Jet2> d = {Jet2(1.0), -ldd, Z, Z}, d2 = {Jet2(1.0), -2.0*ldd, Jet2(iv_sqr(ld)), Z};
    E4<Jet2> mu = {om_e1, md, Z, Z}, mud2 = e4_mul(mu, d2, eps, eps2, eps3);
    E4<Jet2> e2 = {e1d, -mud2.c1, -mud2.c2, -mud2.c3}, c2m = {op_e1, -mud2.c1, -mud2.c2, -mud2.c3};
    Jet2 sg2(iv_sqr(gam)), sa2 = eps2 * sg2;
    Jet2 ca = j2_sqrt(Jet2(1.0) - sa2), kap = j2_inv(Jet2(1.0) + ca), kg2 = kap * sg2;
    Jet2 bx2(iv_sqr(bx)), by2(iv_sqr(by)), bxby(bx * by), hek = 0.5 * (eps * kg2);
    auto M4 = [&](const E4<Jet2>& a, const E4<Jet2>& b) { return e4_mul(a, b, eps, eps2, eps3); };
    E4<Jet2> Px = {Jet2(1.0), Z, -0.5*(sg2+by2), 0.5*(gamd*bxby) + hek*(by2-kg2)};
    E4<Jet2> Py = {Z, gamd, 0.5*bxby, -0.5*(gamd*bx2) - hek*bxby};
    E4<Jet2> Qx = {Z, -gamd, 0.5*bxby, 0.5*(gamd*by2) - hek*bxby};
    E4<Jet2> Qy = {Jet2(1.0), Z, -0.5*(sg2+bx2), -0.5*(gamd*bxby) + hek*(bx2-kg2)};
    E4<Jet2> d_Qx = M4(d,Qx), d_Qy = M4(d,Qy), d2_Px = M4(d2,Px), d2_Py = M4(d2,Py);
    E4<Jet2> mu2 = M4(mu,mu), c2m2 = M4(c2m,c2m);
    E4<Jet2> mu2_d_Qx = M4(mu2,d_Qx), mu2_d_Qy = M4(mu2,d_Qy);
    E4<Jet2> mu_Px = M4(mu,Px), mu_Py = M4(mu,Py), c2m_Px = M4(c2m,Px), c2m_Py = M4(c2m,Py);
    E4<Jet2> e2_d2 = M4(e2,d2), c2m2_d_Qx = M4(c2m2,d_Qx), c2m2_d_Qy = M4(c2m2,d_Qy);
    CIv t2=t*t, t3=t2*t, t4=t2*t2, op_t2=CIv(1.0)+t2, om_t2=CIv(1.0)-t2;
    CIv T1x=(-2.0)*t, U1x=om_t2, U1y=2.0*t, t_1pt2=t*op_t2;
    Iv op2 = iv_sqr(Iv(1.0)+e1), om2 = iv_sqr(Iv(1.0)-e1);
    CIv q1 = CIv(Iv(1.0)+e1)+t2*(Iv(1.0)-e1), D1 = CIv(op2)+t2*om2, T1y = CIv(Iv(1.0)+e1)-t2*(Iv(1.0)-e1);
    CIv q1_T1x=T1x*q1, q1_T1y=q1*T1y, te=(2.0*e1)*t_1pt2;
    E4<CJet2> a2=e4_sub(e4_neg(e4_add(e4_cj_sc(q1_T1x,Px),e4_cj_sc(q1_T1y,Py))),e4_cj_sc(te,mu));
    E4<CJet2> a1=e4_add(e4_cj_sc(2.0*q1_T1x,d_Qx),e4_cj_sc(2.0*q1_T1y,d_Qy));
    E4<CJet2> a0=e4_sub(e4_add(e4_cj_sc(q1_T1x,d2_Px),e4_cj_sc(q1_T1y,d2_Py)),e4_cj_sc(te,c2m));
    E4<CJet2> b4=e4_neg(e4_add(e4_cj_sc(U1x,mu2_d_Qx),e4_cj_sc(U1y,mu2_d_Qy)));
    E4<CJet2> b3=e4_sub(e4_add(e4_cj_sc((-2.0)*U1x,mu_Px),e4_cj_sc((-2.0)*U1y,mu_Py)),e4_cj_sc(2.0*q1,e2));
    E4<CJet2> b1=e4_sub(e4_add(e4_cj_sc((-2.0)*U1x,c2m_Px),e4_cj_sc((-2.0)*U1y,c2m_Py)),e4_cj_sc(2.0*q1,e2_d2));
    E4<CJet2> b0=e4_add(e4_cj_sc(U1x,c2m2_d_Qx),e4_cj_sc(U1y,c2m2_d_Qy));
    E4<CJet2> A2=a2, A1=e4_add(e4_sc(2.0*t,a2),a1), A0=e4_add(e4_add(e4_sc(t2,a2),e4_sc(t,a1)),a0);
    E4<CJet2> B4=b4, B3=e4_add(e4_sc(4.0*t,b4),b3), B2=e4_add(e4_sc(6.0*t2,b4),e4_sc(3.0*t,b3));
    E4<CJet2> B1=e4_add(e4_add(e4_sc(4.0*t3,b4),e4_sc(3.0*t2,b3)),b1);
    E4<CJet2> B0=e4_add(e4_add(e4_add(e4_sc(t4,b4),e4_sc(t3,b3)),e4_sc(t,b1)),b0);
    E4<CJet2> S1=e4_add(A1,B1), S0=e4_add(A0,B0), C2=e4_add(B2,A2);
    CJet2 A1_c0((2.0*op_t2)*D1), A0_c1(op_t2*(gam*(q1*q1)+(2.0*om2*ld)*t_1pt2+(2.0*e1*m)*(t*om_t2)));
    auto tail1 = [&](const E4<CJet2>& x) { return x.c1 + eps*x.c2 + eps2*x.c3; };
    CJet2 Zc(Jet2(0.0));
    E2<CJet2> eA2{A2.c0,tail1(A2)}, eA1{A1_c0,tail1(A1)}, eAh0{A0_c1,A0.c2+eps*A0.c3}, eA0{Zc,eAh0.c0+eps*eAh0.c1};
    E2<CJet2> eB4{B4.c0,tail1(B4)}, eB3{B3.c0,tail1(B3)}, eC2{C2.c0,tail1(C2)};
    E2<CJet2> eSh1{S1.c1,S1.c2+eps*S1.c3}, eS1{Zc,eSh1.c0+eps*eSh1.c1};
    E2<CJet2> eSh0{S0.c2,S0.c3}, eeSh0{Zc,eSh0.c0+eps*eSh0.c1}, eEps{Zc,CJet2(Jet2(1.0))};
    auto M = [&](const E2<CJet2>& x, const E2<CJet2>& y) { return e2_mul(x, y, eps); };
    E2<CJet2> A2_2=M(eA2,eA2), A2_3=M(A2_2,eA2), A2_4=M(A2_2,A2_2), A1_2=M(eA1,eA1), A1_4=M(A1_2,A1_2);
    E2<CJet2> A0_2=M(eA0,eA0), Ah0_2=M(eAh0,eAh0), A0A2=M(eA0,eA2);
    E2<CJet2> det = M(M(eB4,eB4),M(A0_2,Ah0_2));
    det = e2_sub(det, M(M(eB4,eB3),M(M(eA0,eA1),Ah0_2)));
    det = e2_add(det, M(M(eB4,eC2),M(e2_sub(A1_2,A0A2),Ah0_2)));
    det = e2_sub(det, M(M(eB4,eSh1),M(M(eA1,e2_sub(A1_2,e2_sc(2.0,A0A2))),eAh0)));
    det = e2_add(det, M(M(eB4,eSh0),e2_add(e2_sub(A1_4,e2_sc(3.0,M(A1_2,A0A2))),M(A0A2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eB3,eB3),M(eC2,eB4)),M(A0A2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eB3,eC2),M(eS1,eB4)),M(M(eA1,eA2),Ah0_2)));
    det = e2_add(det, M(e2_sub(M(eB3,eSh1),M(eeSh0,eB4)),M(M(eA2,e2_sub(A1_2,A0A2)),eAh0)));
    det = e2_sub(det, M(M(eB3,eSh0),M(M(eA1,eA2),e2_sub(A1_2,e2_sc(2.0,A0A2)))));
    det = e2_add(det, M(e2_sub(M(eC2,eC2),M(eS1,eB3)),M(A2_2,Ah0_2)));
    det = e2_sub(det, M(e2_sub(M(eC2,eSh1),M(eeSh0,eB3)),M(M(eA1,A2_2),eAh0)));
    det = e2_add(det, M(M(eC2,eSh0),M(A2_2,e2_sub(A1_2,A0A2))));
    det = e2_add(det, M(e2_sub(M(eS1,eSh1),M(eeSh0,eC2)),M(A2_3,eAh0)));
    det = e2_sub(det, M(M(eS1,eSh0),M(eA1,A2_3)));
    det = e2_add(det, M(M(eeSh0,eSh0),M(eEps,A2_4)));
    return (CIv(det.c1.re.d2, det.c1.im.d2) / (q1 * q1)).abs_hi();
}

struct Cub35 {
    CIv cm[35], cd1[35], cd2[35]; // exact value, d/de1, (1/2)d^2/de1^2 at slab midpoint em!
    double er3[35];               // exact sum_{d=3}^{10} |c_p^{(d)}(em)| * he^d (O(he^3) ~ 1e-6!)
    double build(Iv e1, double em, double he, const CIv& t) {
        auto ev = [&](double a0, double a1, double a2, double a3, double a4) {
            return eval_D3_poly11(a0, a1, a2, a3, a4, em, t);
        };
        CPoly11 cp[35], Pp[5][5], Pm[5][5];
        for (int i = 0; i < 5; ++i) { double a[5] = {}; a[i] = 1.0; cp[i] = ev(a[0],a[1],a[2],a[3],a[4]); }
        int idx = 5;
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) {
            double a[5] = {}; a[i] = 1.0; a[j] = 1.0; Pp[i][j] = ev(a[0],a[1],a[2],a[3],a[4]);
            a[j] = -1.0; Pm[i][j] = ev(a[0],a[1],a[2],a[3],a[4]);
            cp[idx]     = 0.5*(Pp[i][j] - Pm[i][j]) - cp[j];
            cp[idx + 1] = 0.5*(Pp[i][j] + Pm[i][j]) - cp[i];
            idx += 2;
        }
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) for (int k = j + 1; k < 5; ++k) {
            double a[5] = {}; a[i] = a[j] = a[k] = 1.0;
            cp[idx++] = ev(a[0],a[1],a[2],a[3],a[4]) - Pp[i][j] - Pp[i][k] - Pp[j][k] + cp[i] + cp[j] + cp[k];
        }
        double l1 = 0.0, he2 = mul_up(he, he);
        for (int p = 0; p < 35; ++p) {
            cm[p] = cp[p].c[0];
            cd1[p] = cp[p].c[1];
            cd2[p] = cp[p].c[2];
            double r3 = 0.0, hp = mul_up(he2, he);
            for (int d = 3; d <= PDEG; ++d) { r3 = add_up(r3, mul_up(cp[p].c[d].abs_hi(), hp)); hp = mul_up(hp, he); }
            er3[p] = r3;
            double tot_p = add_up(cm[p].abs_hi(), add_up(mul_up(he, cd1[p].abs_hi()), add_up(mul_up(he2, cd2[p].abs_hi()), r3)));
            l1 = add_up(l1, tot_p);
        }
        (void)e1;
        return l1;
    }
    static inline CIv eval_arr(const CIv c[35], const Iv u[5]) {
        Iv u2[5], u3[5];
        for (int i = 0; i < 5; ++i) { u2[i] = iv_sqr(u[i]); u3[i] = u2[i] * u[i]; }
        CIv s(0.0);
        for (int i = 0; i < 5; ++i) s = s + u3[i] * c[i];
        int idx = 5;
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) {
            s = s + (u2[i] * u[j]) * c[idx] + (u[i] * u2[j]) * c[idx + 1];
            idx += 2;
        }
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) for (int k = j + 1; k < 5; ++k) {
            s = s + (u[i] * u[j] * u[k]) * c[idx++];
        }
        return s;
    }
    static inline void eval_grad_vec(const CIv c[35], const Iv u[5], CIv g[5]) {
        Iv u2[5];
        for (int i = 0; i < 5; ++i) { u2[i] = iv_sqr(u[i]); g[i] = (3.0 * u2[i]) * c[i]; }
        int idx = 5;
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) {
            Iv two_ui_uj = (2.0 * u[i]) * u[j];
            g[i] = g[i] + two_ui_uj * c[idx] + u2[j] * c[idx + 1];
            g[j] = g[j] + u2[i] * c[idx] + two_ui_uj * c[idx + 1];
            idx += 2;
        }
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) for (int k = j + 1; k < 5; ++k) {
            g[i] = g[i] + (u[j] * u[k]) * c[idx];
            g[j] = g[j] + (u[i] * u[k]) * c[idx];
            g[k] = g[k] + (u[i] * u[j]) * c[idx];
            ++idx;
        }
    }
    static inline double eval_grad_mvf(const CIv c[35], const Iv u[5], const double hu[5]) {
        CIv g[5]; eval_grad_vec(c, u, g);
        double du = 0.0;
        for (int i = 0; i < 5; ++i) du = add_up(du, mul_up(g[i].abs_hi(), hu[i]));
        return du;
    }
    inline double eval_er3_hi(const double ua[5]) const {
        double s = 0.0, ua2[5];
        for (int i = 0; i < 5; ++i) { ua2[i] = mul_up(ua[i], ua[i]); s = add_up(s, mul_up(er3[i], mul_up(ua2[i], ua[i]))); }
        int idx = 5;
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) {
            s = add_up(s, mul_up(er3[idx], mul_up(ua2[i], ua[j])));
            s = add_up(s, mul_up(er3[idx + 1], mul_up(ua[i], ua2[j])));
            idx += 2;
        }
        for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) for (int k = j + 1; k < 5; ++k) {
            s = add_up(s, mul_up(er3[idx++], mul_up(ua[i], mul_up(ua[j], ua[k]))));
        }
        return s;
    }
};

struct PrecompD1Table {
    bool ready = false;
    double e1_lo = 0.0, e1_hi = 0.0, eps_max = 0.0, de = 1.0;
    int n_e1 = 0, n_e1_d4 = 0;
    std::vector<Iv> e1_sub, e1_d4;
    std::vector<double> e1_mid, e1_he;
    std::vector<int> e1_to_d4;
    // Indexed by [ie * N_TAB_R + ri]
    std::vector<uint8_t> valid;
    std::vector<double> F_min, UD1_global;
    // Indexed by [(ie * N_TAB_R + ri) * K_ARC + a]
    std::vector<double> F_lo_arc;
    // Indexed by [ie_d4 * N_TAB_R + ri]
    std::vector<double> D4_pars;
    // Indexed by [(ie * N_TAB_R + ri) * N16 + k]
    std::vector<Cub35> cub;
};
static PrecompD1Table g_d1tab;

static void init_d1_table(double e1_lo, double e1_hi, double eps_max, int n_e1_req = 0) {
    if (eps_max <= 0.0) { g_d1tab.ready = false; return; }
    fesetround(FE_TONEAREST);
    auto t0 = std::chrono::steady_clock::now();
    int n_d4 = std::max(1, (int)std::ceil((e1_hi - e1_lo) / 0.05));
    int n_e1 = std::max(std::max(1, n_e1_req), (int)std::ceil((e1_hi - e1_lo) / 0.025));
    // Ensure n_e1 is a multiple of n_d4 or map cleanly
    g_d1tab.e1_lo = e1_lo; g_d1tab.e1_hi = e1_hi; g_d1tab.eps_max = eps_max;
    g_d1tab.n_e1 = n_e1; g_d1tab.n_e1_d4 = n_d4; g_d1tab.de = (e1_hi - e1_lo) / n_e1;
    g_d1tab.e1_sub.resize(n_e1); g_d1tab.e1_mid.resize(n_e1); g_d1tab.e1_he.resize(n_e1);
    g_d1tab.e1_d4.resize(n_d4); g_d1tab.e1_to_d4.resize(n_e1);
    fesetround(FE_UPWARD);
    for (int i = 0; i < n_e1; ++i) {
        fesetround(FE_TONEAREST);
        double a = (i == 0) ? e1_lo : (e1_lo + (e1_hi - e1_lo) * i / n_e1);
        double b = (i + 1 == n_e1) ? e1_hi : (e1_lo + (e1_hi - e1_lo) * (i + 1) / n_e1);
        double em = std::min(b, std::max(a, 0.5 * (a + b)));
        fesetround(FE_UPWARD);
        g_d1tab.e1_sub[i] = Iv(a, b);
        g_d1tab.e1_mid[i] = em;
        g_d1tab.e1_he[i] = std::max(sub_up(b, em), sub_up(em, a));
        int id = std::min(n_d4 - 1, (int)((long long)i * n_d4 / n_e1));
        g_d1tab.e1_to_d4[i] = id;
    }
    for (int id = 0; id < n_d4; ++id) g_d1tab.e1_d4[id] = Iv(1e300, -1e300);
    for (int i = 0; i < n_e1; ++i) {
        int id = g_d1tab.e1_to_d4[i];
        g_d1tab.e1_d4[id].lo = std::min(g_d1tab.e1_d4[id].lo, g_d1tab.e1_sub[i].lo);
        g_d1tab.e1_d4[id].hi = std::max(g_d1tab.e1_d4[id].hi, g_d1tab.e1_sub[i].hi);
    }
    g_d1tab.valid.assign(n_e1 * N_TAB_R, 0);
    g_d1tab.F_min.assign(n_e1 * N_TAB_R, 0.0);
    g_d1tab.UD1_global.assign(n_e1 * N_TAB_R, 1e300);
    g_d1tab.F_lo_arc.assign((size_t)n_e1 * N_TAB_R * K_ARC, 0.0);
    g_d1tab.D4_pars.assign(n_d4 * N_TAB_R, 1e300);
    g_d1tab.cub.resize((size_t)n_e1 * N_TAB_R * N16);
    static constexpr double PFAC = 0.9444444444444446;

    // Step 1: Zero-wrap Quart70(D_4) + 0.5*eps_max*D5_pars per (id, ri) — 10x-180x tighter than raw D4!
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < n_d4 * N_TAB_R; ++idx) {
            int id = idx / N_TAB_R, ri = idx % N_TAB_R;
            Iv e1 = g_d1tab.e1_d4[id];
            double em_d4 = std::min(e1.hi, std::max(e1.lo, e1.mid()));
            double he_d4 = std::max(sub_up(e1.hi, em_d4), sub_up(em_d4, e1.lo));
            double r = g_tab_r[ri];
            CIv t_pt[N16]; bool ok = true;
            Iv op = Iv(1.0) + e1, om = Iv(1.0) - e1;
            for (int k = 0; k < N16; ++k) {
                t_pt[k] = CIv(r * g_p16.w_dir[k].re, Iv(1.0) + r * g_p16.w_dir[k].im);
                if ((CIv(op) + om * (t_pt[k] * t_pt[k])).contains_zero()) { ok = false; break; }
            }
            if (!ok) continue;
            double sum_sq4 = 0.0, sum_sq5 = 0.0;
            for (int k = 0; k < N16; ++k) {
                double l1_4 = quart70_l1_hi(em_d4, he_d4, t_pt[k]);
                sum_sq4 = add_up(sum_sq4, mul_up(l1_4, l1_4));
                double m5 = 0.0;
                for (int i0 = 0; i0 < 2; ++i0) for (int i1 = 0; i1 < 4; ++i1) for (int i2 = 0; i2 < 4; ++i2)
                for (int i3 = 0; i3 < 2; ++i3) for (int i4 = 0; i4 < 2; ++i4) {
                    Iv ld(0.5*i0, 0.5*(i0+1)), mv(-1.0+0.5*i1, -0.5+0.5*i1), gv(-1.0+0.5*i2, -0.5+0.5*i2);
                    Iv bx(0.5*i3, 0.5*(i3+1)), by(0.5*i4, 0.5*(i4+1));
                    double v = eval_D5_eps_d2_hi(ld, mv, gv, bx, by, e1, Iv(0.0, eps_max), t_pt[k]);
                    if (v > m5) m5 = v;
                }
                sum_sq5 = add_up(sum_sq5, mul_up(m5, m5));
            }
            double d4_q70 = sqrt_up(mul_up(PFAC, sum_sq4));
            double d5_p   = sqrt_up(mul_up(PFAC, sum_sq5));
            g_d1tab.D4_pars[idx] = add_up(d4_q70, mul_up(mul_up(0.5, eps_max), d5_p));
        }

        // Step 2: Exact zero-wrap Poly11 Cubic35 polarization per (ie, ri, k=0..17) + F_lo_arc + UD1_global!
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < n_e1 * N_TAB_R; ++idx) {
            int ie = idx / N_TAB_R, ri = idx % N_TAB_R;
            int id = g_d1tab.e1_to_d4[ie];
            double d4p = g_d1tab.D4_pars[id * N_TAB_R + ri];
            if (d4p >= 1e299) continue;
            Iv e1 = g_d1tab.e1_sub[ie];
            double em = g_d1tab.e1_mid[ie], he = g_d1tab.e1_he[ie], r = g_tab_r[ri];
            double fmin = 1e300;
            size_t fbase = (size_t)idx * K_ARC;
            for (int a = 0; a < K_ARC; ++a) {
                double flo_a = 1e300;
                for (int s = 0; s < 4; ++s) {
                    const CIv& w_seg = g_wtab.w_seg96[4 * a + s];
                    CIv t_seg(r * w_seg.re, Iv(1.0) + r * w_seg.im);
                    double fl = eval_F_iv(e1, t_seg).abs_lo();
                    if (fl < flo_a) flo_a = fl;
                }
                g_d1tab.F_lo_arc[fbase + a] = flo_a;
                if (flo_a < fmin) fmin = flo_a;
            }
            if (fmin <= 0.0) continue;
            CIv t_pt[N16]; bool ok = true;
            Iv op = Iv(1.0) + e1, om = Iv(1.0) - e1;
            for (int k = 0; k < N16; ++k) {
                t_pt[k] = CIv(r * g_p16.w_dir[k].re, Iv(1.0) + r * g_p16.w_dir[k].im);
                if ((CIv(op) + om * (t_pt[k] * t_pt[k])).contains_zero()) { ok = false; break; }
            }
            if (!ok) continue;
            double sum_sq3 = 0.0;
            size_t base = (size_t)idx * N16;
            for (int k = 0; k < N16; ++k) {
                double l1 = g_d1tab.cub[base + k].build(e1, em, he, t_pt[k]);
                sum_sq3 = add_up(sum_sq3, mul_up(l1, l1));
            }
            double d3_glob = sqrt_up(mul_up(PFAC, sum_sq3));
            double d1_glob = add_up(d3_glob, mul_up(eps_max, d4p));
            g_d1tab.F_min[idx] = fmin;
            g_d1tab.UD1_global[idx] = div_up(d1_glob, fmin);
            g_d1tab.valid[idx] = 1;
        }
    }
    g_d1tab.ready = true;
    fesetround(FE_TONEAREST);
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[PRECOMP D1 TABLE] n_e1=%d, n_d4=%d, %d radii built in %.2f s (%.1f MB)\n",
                n_e1, n_d4, N_TAB_R, sec, (double)g_d1tab.cub.size() * sizeof(Cub35) / (1024.0 * 1024.0));
    int ie_mid = n_e1 / 2;
    std::printf("  [UD1_global at e1~%.4f]:", g_d1tab.e1_mid[ie_mid]);
    for (int ri = 0; ri < N_TAB_R; ++ri) {
        int idx = ie_mid * N_TAB_R + ri;
        if (g_d1tab.valid[idx]) std::printf(" r=%.2f:%.1f(F=%.2f)", g_tab_r[ri], g_d1tab.UD1_global[idx], g_d1tab.F_min[idx]);
    }
    std::printf("\n");
    fesetround(FE_UPWARD);
    // SELF-TEST 2: verify Poly11 Cub35 + Quart70(D4) + 0.5*eps*D5 encloses exact D^(1) & D4_poly11 == dD1/deps|_0!
    double max_rat = 0.0, max_raw_err = 0.0, max_d4_err = 0.0;
    {
        CIv tk_t(Iv(0.11), Iv(1.13));
        double em_t = g_d1tab.e1_mid[ie_mid];
        CPoly11 d4p_t = eval_D4_poly11(0.73, -0.41, 0.59, 0.37, 0.61, em_t, tk_t);
        CDual1 d1_0 = eval_D1_d1_core(Iv(0.73), Iv(-0.41), Iv(0.59), Iv(0.37), Iv(0.61), Dual1(em_t), Dual1::var(Iv(0.0), 0), tk_t);
        max_d4_err = std::hypot(d4p_t.c[0].re.mid() - d1_0.re.d[0].mid(), d4p_t.c[0].im.mid() - d1_0.im.d[0].mid())
                   / std::max(1.0, std::hypot(d1_0.re.d[0].mid(), d1_0.im.d[0].mid()));
        if (max_d4_err > 1e-11) {
            fesetround(FE_TONEAREST);
            std::printf("[SELF-TEST 2 FAILED!] D4_poly11 vs dD1/deps|_0 err=%.3e\n", max_d4_err);
            std::exit(1);
        }
    }
    for (int ri = 0; ri < N_TAB_R; ++ri) {
        int idx = ie_mid * N_TAB_R + ri;
        if (!g_d1tab.valid[idx]) continue;
        double r = g_tab_r[ri], d4p = g_d1tab.D4_pars[g_d1tab.e1_to_d4[ie_mid] * N_TAB_R + ri];
        double em = g_d1tab.e1_mid[ie_mid], he = g_d1tab.e1_he[ie_mid];
        Iv u5[5] = {Iv(0.73), Iv(-0.41), Iv(0.59), Iv(0.37), Iv(0.61)};
        double ua[5]; for (int i = 0; i < 5; ++i) ua[i] = u5[i].abs_hi();
        double sum_sq3 = 0.0, he2 = mul_up(he, he); size_t base = (size_t)idx * N16;
        for (int k = 0; k < N16; ++k) {
            const Cub35& C = g_d1tab.cub[base + k];
            double ah = add_up(Cub35::eval_arr(C.cm, u5).abs_hi(),
                               add_up(mul_up(he, Cub35::eval_arr(C.cd1, u5).abs_hi()),
                                      add_up(mul_up(he2, Cub35::eval_arr(C.cd2, u5).abs_hi()), C.eval_er3_hi(ua))));
            sum_sq3 = add_up(sum_sq3, mul_up(ah, ah));
        }
        double ub = add_up(sqrt_up(mul_up(PFAC, sum_sq3)), mul_up(eps_max, d4p));
        double test_e1s[3] = {g_d1tab.e1_sub[ie_mid].lo, em, g_d1tab.e1_sub[ie_mid].hi};
        double max_true = 0.0;
        for (int ei = 0; ei < 3; ++ei) {
            Iv e1_t(test_e1s[ei]);
            for (int k = 0; k < 24; ++k) {
                double th = 2.0 * 3.14159265358979323846 * (k + 0.37) / 24.0;
                CIv tk(Iv(r * std::cos(th)), Iv(1.0 + r * std::sin(th)));
                CIv d1_raw = eval_D1_raw_iv(u5[0], u5[1], u5[2], u5[3], u5[4], e1_t, Iv(eps_max), tk);
                double v = d1_raw.abs_hi();
                if (v > max_true) max_true = v;
                CDual1 d1_c = eval_D1_d1_core(u5[0], u5[1], u5[2], u5[3], u5[4], Dual1(e1_t), Dual1(eps_max), tk);
                double de = std::hypot(d1_raw.re.mid() - d1_c.re.v.mid(), d1_raw.im.mid() - d1_c.im.v.mid()) / std::max(1.0, v);
                if (de > max_raw_err) max_raw_err = de;
            }
        }
        if (max_true >= ub) {
            fesetround(FE_TONEAREST);
            std::printf("[SELF-TEST 2 FAILED!] r=%.2f max_true=%.6e >= ub=%.6e\n", r, max_true, ub);
            std::exit(1);
        }
        double rat = max_true / ub;
        if (rat > max_rat) max_rat = rat;
    }
    fesetround(FE_TONEAREST);
    std::printf("[SELF-TEST 2] Poly11 Cub35 + Quart70(D4) + 0.5*eps*D5 encloses exact D^(1) (max true/ub=%.4f, raw-d1=%.2e, d4-exact=%.2e)\n",
                max_rat, max_raw_err, max_d4_err);
    std::fflush(stdout);
    fesetround(FE_UPWARD);
}

static inline bool unpack_u5_phys(const Box6& B, Iv u5[5]) {
    Iv u0 = B.u[0], u1 = B.u[1], u2 = B.u[2], u3 = B.u[3], e1 = B.u[4];
    Iv ld, m, gam, bx, by;
    switch (B.face) {
        case 0: ld=Iv(1.0); by=0.25*(u0-u1); m=Iv(2.0)+0.5*(u0+u1); bx=0.25*(u2-u3); gam=(0.5*(u2+u3))/e1; break;
        case 1: m=Iv(1.0); by=0.25*(u0-u1); ld=Iv(0.5)-0.25*(u0+u1); bx=0.25*(u2-u3); gam=(0.5*(u2+u3))/e1; break;
        case 2: m=Iv(-1.0); by=0.25*(u0-u1); ld=Iv(-0.5)-0.25*(u0+u1); bx=0.25*(u2-u3); gam=(0.5*(u2+u3))/e1; break;
        case 3: gam=Iv(1.0); ld=u3; by=0.25*(u0-u1); m=2.0*u3+0.5*(u0+u1); bx=0.5*(e1-u2); break;
        case 4: gam=Iv(-1.0); ld=u3; by=0.25*(u0-u1); m=2.0*u3+0.5*(u0+u1); bx=0.5*(u2+e1); break;
        case 5: bx=Iv(1.0); ld=u0; m=u1; gam=u2; by=u3; break;
        default: by=Iv(1.0); ld=u1; m=u0+2.0*u1-Iv(2.0); bx=0.25*(u2-u3); gam=(0.5*(u2+u3))/e1; break;
    }
    // Exact domain intersection with C_5 = [0,1]x[-1,1]x[-1,1]x[0,1]x[0,1] (every physical point lies in C_5!)
    auto inter = [](Iv a, double lo, double hi, Iv& out) -> bool {
        double l = std::max(a.lo, lo), h = std::min(a.hi, hi);
        if (l > h) return false;
        out = Iv(l, h); return true;
    };
    return inter(ld, 0.0, 1.0, u5[0]) && inter(m, -1.0, 1.0, u5[1]) && inter(gam, -1.0, 1.0, u5[2])
        && inter(bx, 0.0, 1.0, u5[3]) && inter(by, 0.0, 1.0, u5[4]);
}

// Zero-wrapping Phase-2 eps-remainder check on |t - i| = r using exact 18-pt Parseval + Dual6 MVF!
// Proves vn_arc[a] * eps_hi * |D^(1)(u, eps, t) / F(e_1, t)| < margin_arc[a] for ALL t on arc a (a=0..K_ARC-1).
static inline bool check_D1_circle(const Box6& B, const double h[NV], double r,
                                   const double margin_arc[K_ARC], const double vn_arc[K_ARC],
                                   double sens_out[NV], bool tier0_only = false,
                                   const double* plo_raw_arc = nullptr) {
    double eps_hi = B.u[5].hi;
    if (eps_hi == 0.0) return true;
    static constexpr double PFAC = 0.9444444444444446; // strictly > 17/18 = 0.9444444444444444...

    // TIER 0 (1 ns) & TIER 0.5 (5 us): Precomputed exact Cubic35 + D4 table (ZERO 15-term Laplace wrapping!)
    int ri = g_d1tab.ready ? find_tab_r(r) : -1;
    if (ri >= 0 && B.u[4].lo >= g_d1tab.e1_lo && B.u[4].hi <= g_d1tab.e1_hi && eps_hi <= g_d1tab.eps_max) {
        int ie0 = std::max(0, (int)std::floor((B.u[4].lo - g_d1tab.e1_lo) / g_d1tab.de) - 1);
        while (ie0 > 0 && g_d1tab.e1_sub[ie0].lo > B.u[4].lo) --ie0;
        while (ie0 + 1 < g_d1tab.n_e1 && g_d1tab.e1_sub[ie0].hi < B.u[4].lo) ++ie0;
        int ie1 = std::min(g_d1tab.n_e1 - 1, (int)std::ceil((B.u[4].hi - g_d1tab.e1_lo) / g_d1tab.de) + 1);
        while (ie1 + 1 < g_d1tab.n_e1 && g_d1tab.e1_sub[ie1].hi < B.u[4].hi) ++ie1;
        while (ie1 > 0 && g_d1tab.e1_sub[ie1].lo > B.u[4].hi) --ie1;
        if (ie0 <= ie1 && g_d1tab.e1_sub[ie0].lo <= B.u[4].lo && g_d1tab.e1_sub[ie1].hi >= B.u[4].hi) {
            double min_m_vn = 1e300;
            for (int a = 0; a < K_ARC; ++a) {
                double mv = div_dn(margin_arc[a], vn_arc[a]);
                if (mv < min_m_vn) min_m_vn = mv;
            }
            // TIER 0: 1-nanosecond global check across overlapping e1_sub slabs!
            bool all_valid = true, t0_ok = true;
            for (int ie = ie0; ie <= ie1; ++ie) {
                int idx = ie * N_TAB_R + ri;
                if (!g_d1tab.valid[idx]) { all_valid = false; t0_ok = false; break; }
                if (mul_up(eps_hi, g_d1tab.UD1_global[idx]) >= min_m_vn) t0_ok = false;
            }
            if (t0_ok) return true;
            if (tier0_only) return false;

            // TIER 0.5: Zero-wrap Midpoint DFT + Cubic MVF + Poly11 e1-error + Arc-by-Arc F_lo_arc!
            if (all_valid) {
                double max_h5_c = std::max({h[0], h[1], h[2], h[3], h[4]});
                if (ie1 - ie0 > 6 && max_h5_c > 0.015) {
                    sens_out[4] = std::max(sens_out[4], 50.0);
                    for (int l = 0; l < 4; ++l) sens_out[l] = std::max(sens_out[l], 5.0 * h[l] / max_h5_c);
                    return false;
                }
                double mv_arc[K_ARC];
                for (int a = 0; a < K_ARC; ++a) mv_arc[a] = div_dn(margin_arc[a], vn_arc[a]);
                double eps2_hi = mul_up(eps_hi, eps_hi);
                Iv u5[5];
                if (!unpack_u5_phys(B, u5)) return true; // empty intersection with C_5!
                Iv u5m[5]; double hu5[5], ua[5];
                for (int i = 0; i < 5; ++i) {
                    double um = std::min(u5[i].hi, std::max(u5[i].lo, u5[i].mid()));
                    u5m[i] = Iv(um);
                    hu5[i] = std::max(sub_up(u5[i].hi, um), sub_up(um, u5[i].lo));
                    ua[i]  = u5[i].abs_hi();
                }
                Iv invN = Iv(1.0) / Iv((double)N16);
                static constexpr int PER48 = M_D3 / K_ARC;
                static constexpr int PER192 = M_SEG / K_ARC;
                // Arc-by-Arc Midpoint DFT: fast 24-seg 2nd-order, auto-refining any tight arc to 192-seg 4th-order Taylor!
                auto arc_hi_from_nodes = [&](const CIv nodes[N16], double out_arc[K_ARC],
                                             const double* thresh_arc = nullptr) {
                    CIv dj[DEG16 + 1]; double M2 = 0.0, M4 = 0.0;
                    for (int j = 0; j <= DEG16; ++j) {
                        CIv sm(0.0);
                        for (int k = 0; k < N16; ++k) sm = sm + nodes[k] * g_p16.w_inv[j][k];
                        dj[j] = invN * sm;
                        if (j >= 1) {
                            double dj_a = dj[j].abs_hi();
                            double j2 = (double)(j * j);
                            M2 = add_up(M2, mul_up(j2, dj_a));
                            M4 = add_up(M4, mul_up(j2 * j2, dj_a));
                        }
                    }
                    double rem2 = mul_up(M2, g_p16.half_h2_48_up);
                    double rem4 = mul_up(M4, g_p16.h192_4_up);
                    for (int a = 0; a < K_ARC; ++a) {
                        double m_hi_a = 0.0;
                        for (int b = 0; b < PER48; ++b) {
                            int k = a * PER48 + b;
                            CIv qm(0.0), g1(0.0);
                            for (int j = 0; j <= DEG16; ++j) {
                                CIv term = dj[j] * g_p16.w_mid48_pow[k][j];
                                qm = qm + term; if (j >= 1) g1 = g1 + (double)j * term;
                            }
                            double mh = add_up(qm.abs_hi(), add_up(mul_up(g1.abs_hi(), g_p16.half_arc48_up), rem2));
                            if (mh > m_hi_a) m_hi_a = mh;
                        }
                        if ((thresh_arc && m_hi_a >= thresh_arc[a]) || rem2 > 0.25 * m_hi_a) {
                            double m192 = 0.0;
                            for (int b = 0; b < PER192; ++b) {
                                int k = a * PER192 + b;
                                CIv qm(0.0), g1(0.0), g2(0.0), g3(0.0);
                                for (int j = 0; j <= DEG16; ++j) {
                                    CIv term = dj[j] * g_p16.w_mid_pow[k][j];
                                    qm = qm + term;
                                    if (j >= 1) {
                                        double jf = (double)j;
                                        CIv t1 = jf * term; g1 = g1 + t1;
                                        CIv t2 = jf * t1;   g2 = g2 + t2;
                                        g3 = g3 + jf * t2;
                                    }
                                }
                                double mh = add_up(qm.abs_hi(),
                                            add_up(mul_up(g1.abs_hi(), g_p16.h192_up),
                                            add_up(mul_up(g2.abs_hi(), g_p16.h192_2_up),
                                            add_up(mul_up(g3.abs_hi(), g_p16.h192_3_up), rem4))));
                                if (mh > m192) m192 = mh;
                            }
                            if (m192 < m_hi_a) m_hi_a = m192;
                        }
                        out_arc[a] = m_hi_a;
                    }
                };

                bool t05_ok = true, d3_only_ok = true, mid_hopeless = false;
                double worst_mid_rat = 0.0, worst_t05_rat = 1.0;
                double max_d3_term_arc[K_ARC], worst_flo_arc[K_ARC];
                for (int a = 0; a < K_ARC; ++a) { max_d3_term_arc[a] = 0.0; worst_flo_arc[a] = 1e300; }

                for (int ie = ie0; ie <= ie1; ++ie) {
                    int idx = ie * N_TAB_R + ri;
                    double d4p = g_d1tab.D4_pars[g_d1tab.e1_to_d4[ie] * N_TAB_R + ri];
                    double em = g_d1tab.e1_mid[ie];
                    Iv e1_c(std::max(B.u[4].lo, g_d1tab.e1_sub[ie].lo), std::min(B.u[4].hi, g_d1tab.e1_sub[ie].hi));
                    if (e1_c.lo > e1_c.hi) continue;
                    double eb = std::min(e1_c.hi, std::max(e1_c.lo, e1_c.mid()));
                    double h4_loc = std::max(sub_up(e1_c.hi, eb), sub_up(eb, e1_c.lo));
                    Iv de_shift = Iv(eb) - Iv(em);
                    Iv de2_shift = iv_sqr(de_shift);
                    double de_abs = de_shift.abs_hi(), de2_abs = de2_shift.abs_hi();
                    double h4_sq = mul_up(h4_loc, h4_loc);

                    CIv v_mid[N16]; double d_sum_sq = 0.0, tot_sum_sq = 0.0;
                    size_t base = (size_t)idx * N16;
                    for (int k = 0; k < N16; ++k) {
                        const Cub35& C = g_d1tab.cub[base + k];
                        CIv vm = Cub35::eval_arr(C.cm, u5m);
                        if (de_abs > 0.0) {
                            vm = vm + de_shift * Cub35::eval_arr(C.cd1, u5m)
                                    + de2_shift * Cub35::eval_arr(C.cd2, u5m);
                        }
                        v_mid[k] = vm;
                        double dk = Cub35::eval_grad_mvf(C.cm, u5, hu5);
                        if (de_abs > 0.0) {
                            dk = add_up(dk, mul_up(de_abs, Cub35::eval_grad_mvf(C.cd1, u5, hu5)));
                            dk = add_up(dk, mul_up(de2_abs, Cub35::eval_grad_mvf(C.cd2, u5, hu5)));
                        }
                        if (h4_loc > 0.0) {
                            CIv e1_der = Cub35::eval_arr(C.cd1, u5);
                            if (de_abs > 0.0) e1_der = e1_der + (2.0 * de_shift) * Cub35::eval_arr(C.cd2, u5);
                            dk = add_up(dk, mul_up(h4_loc, e1_der.abs_hi()));
                            dk = add_up(dk, mul_up(h4_sq, Cub35::eval_arr(C.cd2, u5).abs_hi()));
                        }
                        dk = add_up(dk, C.eval_er3_hi(ua));
                        d_sum_sq = add_up(d_sum_sq, mul_up(dk, dk));
                        double tk_tot = add_up(vm.abs_hi(), dk);
                        tot_sum_sq = add_up(tot_sum_sq, mul_up(tk_tot, tk_tot));
                    }
                    double Delta3 = sqrt_up(mul_up(PFAC, d_sum_sq));
                    double d3_fast = sqrt_up(mul_up(PFAC, tot_sum_sq));
                    size_t fbase = (size_t)idx * K_ARC;
                    // 2-microsecond Fast-Parseval short-circuit (skips DFT + 48-seg loop completely!)
                    bool fast_ok = true, delta_hopeless = false;
                    for (int a = 0; a < K_ARC; ++a) {
                        double flo = g_d1tab.F_lo_arc[fbase + a];
                        if (flo < worst_flo_arc[a]) worst_flo_arc[a] = flo;
                        double td = mul_up(eps_hi, div_up(Delta3, flo));
                        if (td >= mv_arc[a]) { delta_hopeless = true; fast_ok = false; break; }
                        double t_fast = add_up(mul_up(eps_hi, div_up(d3_fast, flo)), mul_up(eps2_hi, div_up(d4p, flo)));
                        if (t_fast >= mv_arc[a]) fast_ok = false;
                    }
                    if (fast_ok) {
                        for (int a = 0; a < K_ARC; ++a) {
                            double t3f = mul_up(eps_hi, div_up(d3_fast, g_d1tab.F_lo_arc[fbase + a]));
                            if (t3f > max_d3_term_arc[a]) max_d3_term_arc[a] = t3f;
                        }
                        continue;
                    }

                    double m_hi_arc[K_ARC], m_thresh[K_ARC];
                    for (int a = 0; a < K_ARC; ++a) m_thresh[a] = div_dn(mul_dn(mv_arc[a], g_d1tab.F_lo_arc[fbase + a]), eps_hi);
                    arc_hi_from_nodes(v_mid, m_hi_arc, m_thresh);
                    // Check midpoint alone FIRST (zero cost!) and try global Delta3 first:
                    bool need_arc_delta = delta_hopeless;
                    for (int a = 0; a < K_ARC; ++a) {
                        double flo = g_d1tab.F_lo_arc[fbase + a];
                        double mid_term = mul_up(eps_hi, div_up(m_hi_arc[a], flo));
                        double raw_mv = plo_raw_arc ? div_dn(plo_raw_arc[a], vn_arc[a]) : mv_arc[a];
                        if (mid_term >= 1.05 * raw_mv) {
                            mid_hopeless = true;
                            worst_mid_rat = std::max(worst_mid_rat, div_up(mid_term, raw_mv));
                        }
                        if (mid_term >= mv_arc[a]) {
                            worst_t05_rat = std::max(worst_t05_rat, div_up(mid_term, mv_arc[a]));
                            d3_only_ok = false; t05_ok = false;
                        }
                        if (!need_arc_delta && mul_up(eps_hi, div_up(add_up(m_hi_arc[a], Delta3), flo)) >= mv_arc[a]) {
                            need_arc_delta = true;
                        }
                    }
                    if (!d3_only_ok) break; // midpoint alone already exceeded mv_arc!

                    double delta_arc[K_ARC];
                    if (!need_arc_delta) {
                        for (int a = 0; a < K_ARC; ++a) delta_arc[a] = Delta3;
                    } else {
                        // Zero-wrap Arc-by-Arc Linearized Gradient DFT + O(h^2 + he^3) Parseval Remainder!
                        // Eliminates 50x-500x top-vs-bottom circle overestimation on large radii (r=0.50..0.85)!
                        CIv L_nodes[6][N16];
                        double q_sum_sq = 0.0;
                        for (int k = 0; k < N16; ++k) {
                            const Cub35& C = g_d1tab.cub[base + k];
                            CIv gm[5], gi[5], g1m[5], g1i[5], g2m[5], g2i[5];
                            Cub35::eval_grad_vec(C.cm, u5m, gm);
                            Cub35::eval_grad_vec(C.cm, u5,  gi);
                            if (de_abs > 0.0) {
                                Cub35::eval_grad_vec(C.cd1, u5m, g1m); Cub35::eval_grad_vec(C.cd1, u5, g1i);
                                Cub35::eval_grad_vec(C.cd2, u5m, g2m); Cub35::eval_grad_vec(C.cd2, u5, g2i);
                                for (int l = 0; l < 5; ++l) {
                                    gm[l] = gm[l] + de_shift * g1m[l] + de2_shift * g2m[l];
                                    gi[l] = gi[l] + de_shift * g1i[l] + de2_shift * g2i[l];
                                }
                            }
                            double rk = C.eval_er3_hi(ua);
                            for (int l = 0; l < 5; ++l) {
                                L_nodes[l][k] = gm[l];
                                if (hu5[l] > 0.0) rk = add_up(rk, mul_up((gi[l] - gm[l]).abs_hi(), hu5[l]));
                            }
                            if (h4_loc > 0.0) {
                                CIv d1m = Cub35::eval_arr(C.cd1, u5m);
                                CIv d1i = Cub35::eval_arr(C.cd1, u5);
                                CIv d2m(0.0), d2i = Cub35::eval_arr(C.cd2, u5);
                                if (de_abs > 0.0) {
                                    d2m = Cub35::eval_arr(C.cd2, u5m);
                                    d1m = d1m + (2.0 * de_shift) * d2m;
                                    d1i = d1i + (2.0 * de_shift) * d2i;
                                }
                                L_nodes[5][k] = d1m;
                                rk = add_up(rk, mul_up(h4_loc, (d1i - d1m).abs_hi()));
                                rk = add_up(rk, mul_up(h4_sq, d2i.abs_hi()));
                            } else {
                                L_nodes[5][k] = CIv(0.0);
                            }
                            q_sum_sq = add_up(q_sum_sq, mul_up(rk, rk));
                        }
                        double d3_quad = sqrt_up(mul_up(PFAC, q_sum_sq));
                        for (int a = 0; a < K_ARC; ++a) delta_arc[a] = d3_quad;
                        double L_arc[K_ARC];
                        for (int l = 0; l < 5; ++l) {
                            if (hu5[l] <= 0.0) continue;
                            arc_hi_from_nodes(L_nodes[l], L_arc);
                            for (int a = 0; a < K_ARC; ++a) delta_arc[a] = add_up(delta_arc[a], mul_up(L_arc[a], hu5[l]));
                        }
                        if (h4_loc > 0.0) {
                            arc_hi_from_nodes(L_nodes[5], L_arc);
                            for (int a = 0; a < K_ARC; ++a) delta_arc[a] = add_up(delta_arc[a], mul_up(L_arc[a], h4_loc));
                        }
                    }
                    for (int a = 0; a < K_ARC; ++a) {
                        double flo = g_d1tab.F_lo_arc[fbase + a];
                        double d3_hi = add_up(m_hi_arc[a], delta_arc[a]);
                        double term3 = mul_up(eps_hi, div_up(d3_hi, flo));
                        if (term3 > max_d3_term_arc[a]) max_d3_term_arc[a] = term3;
                        if (term3 >= mv_arc[a]) {
                            worst_t05_rat = std::max(worst_t05_rat, div_up(term3, mv_arc[a]));
                            d3_only_ok = false; t05_ok = false; break;
                        }
                        double term_all = add_up(term3, mul_up(eps2_hi, div_up(d4p, flo)));
                        if (term_all >= mv_arc[a]) {
                            worst_t05_rat = std::max(worst_t05_rat, div_up(term_all, mv_arc[a]));
                            t05_ok = false;
                        }
                    }
                    if (!d3_only_ok) break;
                }
                if (t05_ok) return true;
                // TIER 0.75: Zero-wrap D3 PASSED on ALL 24 arcs, ONLY global Quart70+D5 was too big -> Pointwise Sub-Arc Dual1 D4!
                // Evaluates ONLY the 1-4 failing arcs on their 4 precomputed w_seg96 sub-arcs -> ZERO top-of-circle bleed-through!
                if (d3_only_ok) {
                    Iv op_b = Iv(1.0) + B.u[4], om_b = Iv(1.0) - B.u[4];
                    Iv eps_iv(0.0, eps_hi);
                    bool all_a = true;
                    for (int a = 0; a < K_ARC; ++a) {
                        // First check if global D4_pars already suffices on arc a!
                        double d4p_max_a = 0.0;
                        for (int ie = ie0; ie <= ie1; ++ie) {
                            double dp = g_d1tab.D4_pars[g_d1tab.e1_to_d4[ie] * N_TAB_R + ri];
                            if (dp > d4p_max_a) d4p_max_a = dp;
                        }
                        if (add_up(max_d3_term_arc[a], mul_up(eps2_hi, div_up(d4p_max_a, worst_flo_arc[a]))) < mv_arc[a]) continue;
                        double rem_m = sub_dn(mv_arc[a], max_d3_term_arc[a]);
                        double lim_a = div_dn(mul_dn(rem_m, worst_flo_arc[a]), eps2_hi);
                        if (lim_a <= 0.0) { all_a = false; break; }
                        for (int s = 0; s < 4; ++s) {
                            const CIv& ws = g_wtab.w_seg96[4 * a + s];
                            CIv t_seg(r * ws.re, Iv(1.0) + r * ws.im);
                            if ((CIv(op_b) + om_b * (t_seg * t_seg)).contains_zero()) { all_a = false; break; }
                            double v = eval_D4_eps_deriv_hi(u5[0], u5[1], u5[2], u5[3], u5[4], B.u[4], eps_iv, t_seg);
                            if (v >= lim_a) { all_a = false; break; }
                        }
                        if (!all_a) break;
                    }
                    if (all_a) return true;
                }
                // Skip slow Dual6 Tier 2 whenever midpoint |D3| alone exceeds 1.05*raw_plo OR box is not yet small!
                if (mid_hopeless) {
                    sens_out[5] = std::max(sens_out[5], worst_mid_rat);
                    for (int l = 0; l < 5; ++l) sens_out[l] = std::max(sens_out[l], 0.01 * h[l] / std::max(1e-12, max_h5_c));
                    return false;
                }
                if (max_h5_c > 0.0025) {
                    double sum_h = std::max(1e-15, h[0] + h[1] + h[2] + h[3] + h[4]);
                    for (int l = 0; l < 5; ++l) sens_out[l] = std::max(sens_out[l], worst_t05_rat * h[l] / sum_h);
                    return false;
                }
            }
        }
    }

    if (tier0_only) return false;
    CoincRealIv Rb;
    if (!unpack_face_iv(B, false, Rb)) { sens_out[4] = 1e3; sens_out[5] = 1e3; return false; }

    // 1. Rigorous lower bound F_lo[a] > 0 on each of K_ARC arcs (4 precomputed sub-arcs -> ZERO fesetround!)
    double F_lo[K_ARC], min_D1_lim = 1e300;
    for (int a = 0; a < K_ARC; ++a) {
        double flo = 1e300;
        for (int s = 0; s < 4; ++s) {
            const CIv& w_seg = g_wtab.w_seg96[4 * a + s];
            CIv t_seg(r * w_seg.re, Iv(1.0) + r * w_seg.im);
            CIv F_b = eval_F_iv(Rb.e1, t_seg);
            double fl = F_b.abs_lo();
            if (fl <= 0.0) { sens_out[4] = std::max(sens_out[4], 1e3); return false; }
            if (fl < flo) flo = fl;
        }
        F_lo[a] = flo;
        double lim = div_dn(mul_dn(margin_arc[a], flo), mul_up(vn_arc[a], eps_hi));
        if (lim < min_D1_lim) min_D1_lim = lim;
    }

    // 2. Verify q1(t_k) != 0 at all 18 DFT nodes (exact points -> zero t_seg wrapping!)
    CIv t_pt[N16];
    for (int k = 0; k < N16; ++k) {
        t_pt[k] = CIv(r * g_p16.w_dir[k].re, Iv(1.0) + r * g_p16.w_dir[k].im);
        CIv q1_k = CIv(Rb.op_e1) + Rb.om_e1 * (t_pt[k] * t_pt[k]);
        if (q1_k.contains_zero()) { sens_out[4] = std::max(sens_out[4], 1e3); return false; }
    }

    // 3. TIER 1 (fast): 18-pt Parseval bound on eval_D1_iv(Rb, t_k) -> |D1(w)| <= sqrt((17/18)*sum |v_k|^2)!
    double max_h5 = std::max({h[0], h[1], h[2], h[3], h[4]});
    double early_cut = mul_up((max_h5 > 0.01) ? 8.0 : 20.0, min_D1_lim);
    double early_sq  = mul_up(early_cut, early_cut);
    double sum_sq = 0.0;
    for (int k = 0; k < N16; ++k) {
        double ah = eval_D1_iv(Rb, t_pt[k]).abs_hi();
        sum_sq = add_up(sum_sq, mul_up(ah, ah));
        if (max_h5 > 0.015 && mul_up(PFAC, sum_sq) > early_sq) {
            for (int l = 0; l < 5; ++l) sens_out[l] = std::max(sens_out[l], 20.0 * h[l] / max_h5);
            return false;
        }
    }
    double D1_t1 = sqrt_up(mul_up(PFAC, sum_sq));
    bool t1_ok = true;
    for (int a = 0; a < K_ARC; ++a) {
        if (mul_up(mul_up(vn_arc[a], eps_hi), div_up(D1_t1, F_lo[a])) >= margin_arc[a]) { t1_ok = false; break; }
    }
    if (t1_ok) return true;

    // 4. TIER 2 (zero wrapping): exact midpoint degree-16 DFT P_mid(w) + Dual6 MVF Parseval remainder Delta_hi!
    CoincRealIv Rm; CoincRealD6 Rd;
    if (!unpack_face_iv(B, true, Rm) || !unpack_face_d6(B, Rd)) { sens_out[4] = 1e3; sens_out[5] = 1e3; return false; }
    CIv vm[N16];
    double d_sum_sq = 0.0, axis_sq[NV] = {};
    for (int k = 0; k < N16; ++k) {
        vm[k] = eval_D1_iv(Rm, t_pt[k]);
        CDual6 dd = eval_D1_d6(Rd, t_pt[k]);
        double dk = 0.0;
        for (int l = 0; l < NV; ++l) {
            double dl = mul_up(CIv(dd.re.d[l], dd.im.d[l]).abs_hi(), h[l]);
            dk = add_up(dk, dl);
            axis_sq[l] = add_up(axis_sq[l], mul_up(dl, dl));
        }
        d_sum_sq = add_up(d_sum_sq, mul_up(dk, dk));
    }
    double Delta_hi = sqrt_up(mul_up(PFAC, d_sum_sq));
    Iv invN = Iv(1.0) / Iv((double)N16);
    CIv dm[DEG16 + 1]; double M2_mid = 0.0;
    for (int j = 0; j <= DEG16; ++j) {
        CIv sm(0.0); for (int k = 0; k < N16; ++k) sm = sm + vm[k] * g_p16.w_inv[j][k];
        dm[j] = invN * sm;
        if (j >= 1) M2_mid = add_up(M2_mid, mul_up((double)(j * j), dm[j].abs_hi()));
    }
    double rem2_mid = mul_up(M2_mid, g_wtab.half_h2_up);
    static constexpr int PER = M_SEG / K_ARC;
    bool ok = true; double worst_a_fac = 0.0;
    for (int k = 0; k < M_SEG; ++k) {
        int a = k / PER;
        CIv qm(0.0), g1(0.0);
        for (int j = 0; j <= DEG16; ++j) {
            CIv term = dm[j] * g_p16.w_mid_pow[k][j];
            qm = qm + term; if (j >= 1) g1 = g1 + (double)j * term;
        }
        double pmid_hi = add_up(qm.abs_hi(), add_up(mul_up(g1.abs_hi(), g_wtab.half_arc_up), rem2_mid));
        double d1_hi = add_up(pmid_hi, Delta_hi);
        double term_eps = mul_up(mul_up(vn_arc[a], eps_hi), div_up(d1_hi, F_lo[a]));
        if (term_eps >= margin_arc[a]) {
            ok = false;
            double fac = div_up(mul_up(vn_arc[a], eps_hi), mul_dn(F_lo[a], margin_arc[a]));
            if (fac > worst_a_fac) worst_a_fac = fac;
            sens_out[5] = std::max(sens_out[5], mul_up(fac, pmid_hi));
        }
    }
    if (!ok) {
        for (int l = 0; l < NV; ++l) {
            double dl_hi = sqrt_up(mul_up(PFAC, axis_sq[l]));
            sens_out[l] = std::max(sens_out[l], mul_up(worst_a_fac, dl_hi));
        }
    }
    return ok;
}

static inline void build_W_poly_w_d5(const Coinc5D& R, double r, CDual5 Wc[10]) {
    auto pmul = [](const CDual5* a, int da, const CDual5* b, int db, CDual5* out) {
        for (int i = 0; i <= da + db; ++i) out[i] = CDual5(Dual5(0.0));
        for (int i = 0; i <= da; ++i)
            for (int j = 0; j <= db; ++j) out[i + j] = out[i + j] + a[i] * b[j];
    };
    Iv r_iv(r), r2_iv = iv_sqr(r_iv);
    Dual5 Z(0.0);
    CDual5 q1[3] = { CDual5(2.0*R.e1, Z), CDual5(Z, (2.0*r_iv)*R.om_e1), CDual5(r2_iv*R.om_e1, Z) };
    CDual5 D1[3] = { CDual5(4.0*R.e1, Z), CDual5(Z, (2.0*r_iv)*R.om2),   CDual5(r2_iv*R.om2, Z) };
    CDual5 op[3] = { CDual5(Z, Z),        CDual5(Z, Dual5(2.0*r_iv)),    CDual5(Dual5(r2_iv), Z) };
    CDual5 Lh[3] = { CDual5(2.0*(R.m - 2.0*R.ld), -2.0*R.e1_gam), CDual5((-2.0*r_iv)*R.e1_gam, (-2.0*r_iv)*R.m), CDual5((-r2_iv)*R.m, Z) };
    CDual5 Zh[3] = { CDual5(2.0*R.by, -2.0*R.bx),                 CDual5((-2.0*r_iv)*R.bx, (-2.0*r_iv)*R.by),    CDual5((-r2_iv)*R.by, Z) };
    CDual5 Lh2[5], Zh2[5], t1[7], t2[7], f[7];
    pmul(Lh, 2, Lh, 2, Lh2); pmul(Zh, 2, Zh, 2, Zh2);
    pmul(op, 2, Lh2, 4, t1); pmul(D1, 2, Zh2, 4, t2);
    for (int i = 0; i <= 6; ++i) f[i] = t1[i] + t2[i];
    CDual5 fp_w[6], q1p_w[2] = {q1[1], 2.0*q1[2]}, D1p_w[2] = {D1[1], 2.0*D1[2]};
    for (int i = 0; i < 6; ++i) fp_w[i] = (double)(i + 1) * f[i + 1];
    CDual5 qD[5], gA[4], gB[4], G_w[4], tA[10], tB[10];
    pmul(q1, 2, D1, 2, qD); pmul(q1p_w, 1, D1, 2, gA); pmul(q1, 2, D1p_w, 1, gB);
    for (int i = 0; i <= 3; ++i) G_w[i] = 2.0*gA[i] + gB[i];
    pmul(fp_w, 5, qD, 4, tA); pmul(f, 6, G_w, 3, tB);
    Iv inv_r = Iv(1.0) / r_iv;
    for (int i = 0; i <= 9; ++i) Wc[i] = CIv(inv_r, Iv(0.0)) * (tA[i] - tB[i]);
}

static inline void build_W_poly_w1_mid(const Coinc5Mid& R, CIv am[10]) {
    auto pmul = [](const CIv* a, int da, const CIv* b, int db, CIv* out) {
        for (int i = 0; i <= da + db; ++i) out[i] = CIv(0.0);
        for (int i = 0; i <= da; ++i)
            for (int j = 0; j <= db; ++j) out[i + j] = out[i + j] + a[i] * b[j];
    };
    Iv Z(0.0);
    CIv q1[3] = { CIv(2.0*R.e1, Z), CIv(Z, 2.0*R.om_e1), CIv(R.om_e1, Z) };
    CIv D1[3] = { CIv(4.0*R.e1, Z), CIv(Z, 2.0*R.om2),   CIv(R.om2, Z) };
    CIv op[3] = { CIv(Z, Z),        CIv(Z, Iv(2.0)),     CIv(Iv(1.0), Z) };
    CIv Lh[3] = { CIv(2.0*(R.m - 2.0*R.ld), -2.0*R.e1_gam), CIv(-2.0*R.e1_gam, -2.0*R.m), CIv(-R.m, Z) };
    CIv Zh[3] = { CIv(2.0*R.by, -2.0*R.bx),                 CIv(-2.0*R.bx, -2.0*R.by),    CIv(-R.by, Z) };
    CIv Lh2[5], Zh2[5], t1[7], t2[7], f[7];
    pmul(Lh, 2, Lh, 2, Lh2); pmul(Zh, 2, Zh, 2, Zh2);
    pmul(op, 2, Lh2, 4, t1); pmul(D1, 2, Zh2, 4, t2);
    for (int i = 0; i <= 6; ++i) f[i] = t1[i] + t2[i];
    CIv fp[6], q1p[2] = {q1[1], 2.0*q1[2]}, D1p[2] = {D1[1], 2.0*D1[2]};
    for (int i = 0; i < 6; ++i) fp[i] = (double)(i + 1) * f[i + 1];
    CIv qD[5], gA[4], gB[4], G[4], tA[10], tB[10];
    pmul(q1, 2, D1, 2, qD); pmul(q1p, 1, D1, 2, gA); pmul(q1, 2, D1p, 1, gB);
    for (int i = 0; i <= 3; ++i) G[i] = 2.0*gA[i] + gB[i];
    pmul(fp, 5, qD, 4, tA); pmul(f, 6, G, 3, tB);
    for (int i = 0; i <= 9; ++i) am[i] = tA[i] - tB[i];
}

// Fast Path 0: Exact Monomial-Dominance Rouche on W(i + r*w) = sum_{j=0}^9 a_j(u) r^j w^j!
static inline int certify_monomial_dom(const Box6& B, const Coinc5Mid& R5m, const Coinc5D& R5,
                                       const double h[NV], double ystar_lo, double ystar_hi,
                                       bool allow_k0, double sens_out[NV], bool& had_cand_out) {
    had_cand_out = false;
    CIv am[10]; build_W_poly_w1_mid(R5m, am);
    CDual5 Wc[10]; build_W_poly_w_d5(R5, 1.0, Wc);
    double alo[10], ahi[10], gj[10][5];
    for (int j = 0; j <= 9; ++j) {
        double rad = 0.0;
        for (int l = 0; l < 5; ++l) {
            double dl = mul_up(CIv(Wc[j].re.d[l], Wc[j].im.d[l]).abs_hi(), h[l]);
            gj[j][l] = dl;
            rad = add_up(rad, dl);
        }
        alo[j] = std::max(0.0, sub_dn(am[j].abs_lo(), rad));
        ahi[j] = add_up(am[j].abs_hi(), rad);
    }
    CIv Zp, Zm; eval_Zpm_iv(B, Zp, Zm);
    Iv pref = 64.0 * iv_sqr(B.u[4]);
    double a0_fac_lo = mul_dn(pref.lo, mul_dn(Zm.abs_lo(), Zp.abs_lo()));
    double a0_fac_hi = mul_up(pref.hi, mul_up(Zm.abs_hi(), Zp.abs_hi()));
    if (a0_fac_lo > alo[0]) alo[0] = a0_fac_lo;
    if (a0_fac_hi < ahi[0]) ahi[0] = a0_fac_hi;

    bool has_eps = (B.u[5].hi > 0.0);
    static constexpr int NR = 16;
    static const double rs[NR] = {0.0005, 0.002, 0.006, 0.015, 0.03, 0.06, 0.10, 0.15, 0.22, 0.30, 0.40, 0.50, 0.60, 0.70, 0.78, 0.85};

    int best_k[2] = {-1, -1}; double best_r[2] = {0.0, 0.0}, best_margin[2] = {0.0, 0.0}, best_score[2] = {-1.0, -1.0};
    int ie_ref = (g_d1tab.ready && B.u[4].lo >= g_d1tab.e1_lo && B.u[4].hi <= g_d1tab.e1_hi)
               ? std::min(g_d1tab.n_e1 - 1, std::max(0, (int)std::floor((B.u[4].mid() - g_d1tab.e1_lo) / g_d1tab.de)))
               : -1;
    int ri_start = has_eps ? 4 : 0; // for eps > 0, use r >= 0.03 (100% Cubic35 table hit rate!)
    for (int ri = ri_start; ri < NR; ++ri) {
        double r = rs[ri];
        if (has_eps && (1.0 + r >= ystar_lo - 0.012 && 1.0 + r <= ystar_hi + 0.012)) continue;
        double rdn[10], rup[10]; rdn[0] = rup[0] = 1.0;
        for (int j = 1; j <= 9; ++j) { rdn[j] = mul_dn(rdn[j-1], r); rup[j] = mul_up(rup[j-1], r); }
        for (int k = (allow_k0 ? 0 : 1); k <= 4; ++k) {
            if (alo[k] <= 0.0) continue;
            double dom = mul_dn(alo[k], rdn[k]);
            double pert = 0.0;
            for (int j = 0; j <= 9; ++j) if (j != k) pert = add_up(pert, mul_up(ahi[j], rup[j]));
            if (dom > pert) {
                double margin = sub_dn(dom, pert);
                if (!has_eps) return k;
                double sc = 0.0;
                int tri = ri - 4;
                if (ie_ref >= 0 && tri >= 0 && tri < N_TAB_R && g_d1tab.valid[ie_ref * N_TAB_R + tri]) {
                    sc = margin / g_d1tab.UD1_global[ie_ref * N_TAB_R + tri];
                } else {
                    double opr = 1.0 + r, opr2 = opr * opr, opr4 = opr2 * opr2;
                    sc = (margin * r) / (opr4 * opr4);
                }
                if (sc > best_score[0]) {
                    best_score[1] = best_score[0]; best_k[1] = best_k[0]; best_r[1] = best_r[0]; best_margin[1] = best_margin[0];
                    best_score[0] = sc; best_k[0] = k; best_r[0] = r; best_margin[0] = margin;
                } else if (sc > best_score[1]) {
                    best_score[1] = sc; best_k[1] = k; best_r[1] = r; best_margin[1] = margin;
                }
            }
        }
    }
    for (int l = 0; l < NV; ++l) sens_out[l] = 0.0;
    if (best_k[0] < 0) {
        if (alo[0] <= 0.0 && alo[1] > 0.0) {
            for (int l = 0; l < 5; ++l) sens_out[l] = gj[0][l] + 0.15 * gj[1][l];
        } else if (alo[0] <= 0.0 && alo[1] <= 0.0) {
            for (int l = 0; l < 5; ++l) sens_out[l] = gj[0][l] + 0.25 * gj[1][l] + 0.06 * gj[2][l];
        } else {
            for (int l = 0; l < 5; ++l) sens_out[l] = gj[0][l] + 0.05 * gj[1][l];
        }
        return -1;
    }
    had_cand_out = true;
    // Phase 2 for eps > 0: try up to top 2 monomial-dominance radii!
    double m_arc[K_ARC], vn_arc[K_ARC];
    for (int s = 0; s < 2; ++s) {
        if (best_k[s] < 0) break;
        for (int a = 0; a < K_ARC; ++a) { m_arc[a] = best_margin[s]; vn_arc[a] = 1.0; }
        double stmp[NV] = {};
        if (check_D1_circle(B, h, best_r[s], m_arc, vn_arc, stmp)) return best_k[s];
        if (s == 0) {
            for (int l = 0; l < NV; ++l) sens_out[l] = stmp[l];
            for (int l = 0; l < 5; ++l) sens_out[l] = std::max(sens_out[l], div_up(gj[best_k[0]][l], best_margin[0]));
        }
    }
    return -1;
}

// Fast Path 1 (for eps > 0 & AM-GM ties): screen W_mid on |t-i|=r + Half-Plane Poincare-Bohl MVF!
struct CircleScreen {
    int m_seg = M_FAST;
    double plo[M_SEG], vr[M_SEG], vi[M_SEG], vnorm[M_SEG];
    double plo_arc[K_ARC];
};

static inline int screen_W_circle_n(const CIv am[DEG_W + 1], double M2, double M4, int m_seg,
                                    const CIv* w_pt, const CIv (*w_mid_pow)[DEG_W + 1],
                                    double half_arc_up, double half_h2_up,
                                    double r, bool use_r_weight, CircleScreen& cs, double& score_out) {
    double rem2 = mul_up(M2, half_h2_up);
    double rem4 = mul_up(M4, g_p16.h192_4_up);
    bool use_t4 = (m_seg == M_SEG);
    CIv q_pt[M_SEG];
    for (int k = 0; k < m_seg; ++k) {
        CIv vp = am[DEG_W]; for (int j = DEG_W - 1; j >= 0; --j) vp = vp * w_pt[k] + am[j];
        q_pt[k] = vp;
    }
    auto get_quad = [](const CIv& z) -> int {
        double rm = z.re.mid(), im = z.im.mid();
        if (rm > 0.0 && im >= 0.0) return 0; if (rm <= 0.0 && im > 0.0) return 1;
        if (rm < 0.0 && im <= 0.0) return 2; return 3;
    };
    int per = m_seg / K_ARC;
    for (int a = 0; a < K_ARC; ++a) cs.plo_arc[a] = 1e300;
    double min_w = 1e300; int wind4 = 0;
    for (int k = 0; k < m_seg; ++k) {
        CIv qm(0.0), g1(0.0), g2(0.0), g3(0.0);
        for (int j = 0; j <= DEG_W; ++j) {
            CIv term = am[j] * w_mid_pow[k][j];
            qm = qm + term;
            if (j >= 1) {
                double jf = (double)j;
                CIv t1 = jf * term; g1 = g1 + t1;
                if (use_t4) { CIv t2 = jf * t1; g2 = g2 + t2; g3 = g3 + jf * t2; }
            }
        }
        double wr = qm.re.mid(), wi = qm.im.mid(), wn = std::hypot(wr, wi);
        if (wn <= 0.0) return -1;
        double vr = wr / wn, vi = -wi / wn;
        double vn_up = sqrt_up(add_up(mul_up(vr, vr), mul_up(vi, vi)));
        Iv p0 = Iv(vr) * qm.re - Iv(vi) * qm.im;
        Iv p1 = -(Iv(vr) * g1.im + Iv(vi) * g1.re);
        double arc_err;
        if (use_t4) {
            Iv p2 = -(Iv(vr) * g2.re - Iv(vi) * g2.im);
            Iv p3 = Iv(vr) * g3.im + Iv(vi) * g3.re;
            arc_err = add_up(mul_up(p1.abs_hi(), g_p16.h192_up),
                      add_up(mul_up(p2.abs_hi(), g_p16.h192_2_up),
                      add_up(mul_up(p3.abs_hi(), g_p16.h192_3_up), mul_up(vn_up, rem4))));
        } else {
            arc_err = add_up(mul_up(p1.abs_hi(), half_arc_up), mul_up(vn_up, rem2));
        }
        double plo = sub_dn(p0.lo, arc_err);
        if (plo <= 0.0 || (m_seg == M_FAST && plo < 0.70 * p0.lo)) return -1;
        const CIv& v0 = q_pt[k]; const CIv& v1 = q_pt[(k + 1) % m_seg];
        Iv pv0 = Iv(vr) * v0.re - Iv(vi) * v0.im;
        Iv pv1 = Iv(vr) * v1.re - Iv(vi) * v1.im;
        if (pv0.lo <= 0.0 || pv1.lo <= 0.0) return -1;
        cs.vr[k] = vr; cs.vi[k] = vi; cs.vnorm[k] = vn_up; cs.plo[k] = plo;
        if (plo < min_w) min_w = plo;
        int a = k / per; if (plo < cs.plo_arc[a]) cs.plo_arc[a] = plo;
        int q0 = get_quad(v0), q1 = get_quad(v1), dq = q1 - q0;
        if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
        else if (dq == 2 || dq == -2) {
            Iv cross = v0.re * v1.im - v0.im * v1.re;
            if (cross.lo > 0.0) dq = 2; else if (cross.hi < 0.0) dq = -2; else return -1;
        }
        wind4 += dq;
    }
    if (wind4 % 4 != 0 || wind4 < 0) return -1;
    cs.m_seg = m_seg;
    if (use_r_weight) {
        double opr = 1.0 + r; double opr2 = opr * opr, opr4 = opr2 * opr2, opr8 = opr4 * opr4;
        score_out = (min_w * r) / opr8;
    } else {
        score_out = min_w;
    }
    return wind4 / 4;
}

static inline int screen_W_circle(const Coinc5Mid& Rm, double r, bool use_r_weight,
                                  CircleScreen& cs, double& score_out, bool allow_fine = true) {
    CIv vm[N_W];
    for (int k = 0; k < N_W; ++k) {
        CIv tk(r * g_wtab.w_dir[k].re, Iv(1.0) + r * g_wtab.w_dir[k].im);
        vm[k] = eval_W_mid(Rm, tk);
    }
    Iv invN = Iv(1.0) / Iv((double)N_W);
    CIv am[DEG_W + 1]; double M2 = 0.0, M4 = 0.0;
    for (int j = 0; j <= DEG_W; ++j) {
        CIv sm(0.0); for (int k = 0; k < N_W; ++k) sm = sm + vm[k] * g_wtab.w_inv[j][k];
        am[j] = invN * sm;
        if (j >= 1) {
            double j2 = (double)(j * j), aj = am[j].abs_hi();
            M2 = add_up(M2, mul_up(j2, aj));
            M4 = add_up(M4, mul_up(j2 * j2, aj));
        }
    }
    // Try 48-segment fast screen first (4x faster!); fall back to 192-segment 4th-order Taylor ONLY if needed!
    int w48 = screen_W_circle_n(am, M2, M4, M_FAST, g_wtab.w_pt48, g_wtab.w_mid48_pow,
                                g_wtab.half_arc48_up, g_wtab.half_h2_48_up, r, use_r_weight, cs, score_out);
    if (w48 >= 0 || !allow_fine) return w48;
    return screen_W_circle_n(am, M2, M4, M_SEG, g_wtab.w_pt, g_wtab.w_mid_pow,
                             g_wtab.half_arc_up, g_wtab.half_h2_up, r, use_r_weight, cs, score_out);
}

static inline bool certify_W_5d_first(const Box6& B, const Coinc5D& R5,
                                      const double h[NV], double r,
                                      const CircleScreen& cs, double sens_rel[NV]) {
    for (int l = 0; l < NV; ++l) sens_rel[l] = 0.0;
    CDual5 Wc[10]; build_W_poly_w_d5(R5, r, Wc);
    bool use48 = (cs.m_seg == M_FAST);
    double half_arc_up = use48 ? g_wtab.half_arc48_up : g_wtab.half_arc_up;
    double half_h2_up  = use48 ? g_wtab.half_h2_48_up : g_wtab.half_h2_up;
    const CIv (*w_mid_pow)[DEG_W + 1] = use48 ? g_wtab.w_mid48_pow : g_wtab.w_mid_pow;
    int per = cs.m_seg / K_ARC;
    CIv da[5][10]; double rem2_d[5], dW_l1 = 0.0;
    for (int l = 0; l < 5; ++l) {
        double M2 = 0.0, l1 = 0.0;
        for (int j = 0; j <= 9; ++j) {
            da[l][j] = CIv(Wc[j].re.d[l], Wc[j].im.d[l]);
            double ah = da[l][j].abs_hi();
            l1 = add_up(l1, ah);
            if (j >= 1) M2 = add_up(M2, mul_up((double)(j * j), ah));
        }
        rem2_d[l] = mul_up(M2, half_h2_up);
        dW_l1 = add_up(dW_l1, mul_up(l1, h[l]));
    }
    // 2-microsecond L1-norm short-circuit: NEVER calls check_D1_circle twice!
    {
        double rem_fast[K_ARC], vn_fast[K_ARC];
        bool l1_ok = true, l1_tiny = true;
        for (int a = 0; a < K_ARC; ++a) {
            double mvn = 0.0;
            for (int b = 0; b < per; ++b) if (cs.vnorm[a * per + b] > mvn) mvn = cs.vnorm[a * per + b];
            vn_fast[a] = mvn;
            double dw = mul_up(mvn, dW_l1);
            if (dw >= cs.plo_arc[a]) { l1_ok = false; break; }
            if (dw > 0.05 * cs.plo_arc[a]) l1_tiny = false;
            rem_fast[a] = sub_dn(cs.plo_arc[a], dw);
        }
        if (l1_ok) {
            if (B.u[5].hi == 0.0) return true;
            double stmp[NV] = {};
            if (l1_tiny) {
                if (check_D1_circle(B, h, r, rem_fast, vn_fast, stmp, false, cs.plo_arc)) return true;
                for (int l = 0; l < NV; ++l) sens_rel[l] = stmp[l];
                return false;
            }
            if (check_D1_circle(B, h, r, rem_fast, vn_fast, stmp, true, cs.plo_arc)) return true;
        }
    }
    int order[K_ARC]; for (int a = 0; a < K_ARC; ++a) order[a] = a;
    int worst_a = 0; for (int a = 1; a < K_ARC; ++a) if (cs.plo_arc[a] < cs.plo_arc[worst_a]) worst_a = a;
    std::swap(order[0], order[worst_a]);
    double rem_margin_arc[K_ARC], max_vn_arc[K_ARC], max_ls[5] = {};
    for (int idx = 0; idx < K_ARC; ++idx) {
        int a = order[idx];
        double min_margin = 1e300, max_vn = 0.0;
        for (int b = 0; b < per; ++b) {
            int k = a * per + b;
            double plo = cs.plo[k], vr = cs.vr[k], vi = cs.vi[k], vn = cs.vnorm[k];
            if (vn > max_vn) max_vn = vn;
            double dW = 0.0, ls[5];
            for (int l = 0; l < 5; ++l) {
                CIv qm(0.0), g1(0.0);
                for (int j = 0; j <= 9; ++j) {
                    CIv term = da[l][j] * w_mid_pow[k][j];
                    qm = qm + term; if (j >= 1) g1 = g1 + (double)j * term;
                }
                Iv p0 = Iv(vr) * qm.re - Iv(vi) * qm.im;
                Iv p1 = -(Iv(vr) * g1.im + Iv(vi) * g1.re);
                double dq_hi = add_up(p0.abs_hi(), add_up(mul_up(p1.abs_hi(), half_arc_up), mul_up(vn, rem2_d[l])));
                double dl = mul_up(dq_hi, h[l]);
                ls[l] = div_up(dl, plo); dW = add_up(dW, dl);
                if (ls[l] > max_ls[l]) max_ls[l] = ls[l];
            }
            if (dW >= plo) { for (int l = 0; l < 5; ++l) sens_rel[l] = std::max(sens_rel[l], ls[l]); return false; }
            double mg = sub_dn(plo, dW);
            if (mg < min_margin) min_margin = mg;
        }
        rem_margin_arc[a] = min_margin;
        max_vn_arc[a] = max_vn;
    }
    if (B.u[5].hi == 0.0) return true;
    if (check_D1_circle(B, h, r, rem_margin_arc, max_vn_arc, sens_rel, false, cs.plo_arc)) return true;
    if (sens_rel[5] == 0.0) {
        double sum_ls = max_ls[0] + max_ls[1] + max_ls[2] + max_ls[3] + max_ls[4];
        double rem_frac = std::max(0.05, 1.0 - sum_ls);
        for (int l = 0; l < 5; ++l) sens_rel[l] = max_ls[l] + rem_frac * sens_rel[l];
    }
    return false;
}

// Rare fallback for boxes with eps_lo > 0: Pure Half-Plane Poincare-Bohl + Exact 18-pt Parseval Dual6 on P16/eps^2!
static inline int certify_P16_d6_eps_pos(const Box6& B, const double h[NV], double r, double sens_rel[NV]) {
    CoincRealIv Rm; if (!unpack_face_iv(B, true, Rm)) return -1;
    Coinc5Mid R5m; unpack_5mid(B, R5m);
    CIv vm[N16];
    for (int k = 0; k < N16; ++k) {
        CIv tk(r * g_p16.w_dir[k].re, Iv(1.0) + r * g_p16.w_dir[k].im);
        CIv q1 = CIv(Rm.op_e1) + Rm.om_e1 * (tk * tk);
        if (q1.contains_zero()) return -1;
        vm[k] = eval_F_iv(Rm.e1, tk) * eval_W_mid(R5m, tk) + Rm.eps * eval_D1_iv(Rm, tk);
    }
    Iv invN = Iv(1.0)/Iv((double)N16); CIv am[DEG16+1]; double M4 = 0.0;
    for (int j = 0; j <= DEG16; ++j) {
        CIv sm(0.0); for (int k = 0; k < N16; ++k) sm = sm + vm[k]*g_p16.w_inv[j][k];
        am[j] = invN*sm;
        if (j >= 1) {
            double j2 = (double)(j * j);
            M4 = add_up(M4, mul_up(j2 * j2, am[j].abs_hi()));
        }
    }
    double rem4 = mul_up(M4, g_p16.h192_4_up);
    CIv q_pt[M_SEG];
    for (int k = 0; k < M_SEG; ++k) {
        CIv vp = am[DEG16]; for (int j = DEG16-1; j >= 0; --j) vp = vp*g_wtab.w_pt[k] + am[j]; q_pt[k] = vp;
    }
    auto get_quad = [](const CIv& z) -> int {
        double rm = z.re.mid(), im = z.im.mid();
        if (rm > 0.0 && im >= 0.0) return 0; if (rm <= 0.0 && im > 0.0) return 1;
        if (rm < 0.0 && im <= 0.0) return 2; return 3;
    };
    static constexpr int PER = M_SEG / K_ARC;
    double mv_arc[K_ARC]; for (int a = 0; a < K_ARC; ++a) mv_arc[a] = 1e300;
    double vr_s[M_SEG], vi_s[M_SEG], vn_s[M_SEG], plo_s[M_SEG];
    int worst_k_arc[K_ARC]; for (int a = 0; a < K_ARC; ++a) worst_k_arc[a] = a * PER;
    int wind4 = 0;
    for (int k = 0; k < M_SEG; ++k) {
        CIv qm(0.0), g1(0.0), g2(0.0), g3(0.0);
        for (int j = 0; j <= DEG16; ++j) {
            CIv term = am[j] * g_p16.w_mid_pow[k][j];
            qm = qm + term;
            if (j >= 1) {
                double jd = (double)j, j2 = jd * jd;
                g1 = g1 + jd * term; g2 = g2 + j2 * term; g3 = g3 + (j2 * jd) * term;
            }
        }
        double wr = qm.re.mid(), wi = qm.im.mid(), wn = std::hypot(wr, wi);
        if (wn <= 0.0) return -1;
        double vr = wr / wn, vi = -wi / wn;
        double vn_up = sqrt_up(add_up(mul_up(vr, vr), mul_up(vi, vi)));
        Iv p0 = Iv(vr) * qm.re - Iv(vi) * qm.im;
        Iv p1 = -(Iv(vr) * g1.im + Iv(vi) * g1.re);
        Iv p2 = -(Iv(vr) * g2.re - Iv(vi) * g2.im);
        Iv p3 =   Iv(vr) * g3.im + Iv(vi) * g3.re;
        double arc_err = add_up(add_up(mul_up(p1.abs_hi(), g_p16.h192_up), mul_up(p2.abs_hi(), g_p16.h192_2_up)),
                                add_up(mul_up(p3.abs_hi(), g_p16.h192_3_up), mul_up(vn_up, rem4)));
        double plo = sub_dn(p0.lo, arc_err);
        if (plo <= 0.0) return -1;
        const CIv& v0 = q_pt[k]; const CIv& v1 = q_pt[(k + 1) % M_SEG];
        Iv pv0 = Iv(vr) * v0.re - Iv(vi) * v0.im;
        Iv pv1 = Iv(vr) * v1.re - Iv(vi) * v1.im;
        if (pv0.lo <= 0.0 || pv1.lo <= 0.0) return -1;
        double plo_min = std::min({plo, pv0.lo, pv1.lo});
        vr_s[k] = vr; vi_s[k] = vi; vn_s[k] = vn_up; plo_s[k] = plo_min;
        double mv = div_dn(plo_min, vn_up);
        int a = k / PER; if (mv < mv_arc[a]) { mv_arc[a] = mv; worst_k_arc[a] = k; }
        int q0 = get_quad(v0), q1 = get_quad(v1), dq = q1 - q0;
        if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
        else if (dq == 2 || dq == -2) {
            Iv cr = v0.re*v1.im - v0.im*v1.re;
            if (cr.lo > 0.0) dq = 2; else if (cr.hi < 0.0) dq = -2; else return -1;
        }
        wind4 += dq;
    }
    if (wind4 % 4 != 0 || wind4 < 8) return -1;

    CoincRealD6 Rb; if (!unpack_face_d6(B, Rb)) return -1;
    static constexpr double PFAC = 0.9444444444444446; // strictly > 17/18
    CIv dm_node[NV][N16];
    double rad_sq[NV] = {};
    for (int k = 0; k < N16; ++k) {
        CIv tk(r * g_p16.w_dir[k].re, Iv(1.0) + r * g_p16.w_dir[k].im);
        CIv q1_b = CIv(Rb.op_e1.v) + Rb.om_e1.v * (tk * tk);
        if (q1_b.contains_zero()) { sens_rel[4] = 1e3; return -1; }
        CDual6 vd = eval_P16_div_eps2_d6(Rb, tk);
        for (int l = 0; l < NV; ++l) {
            double mr = vd.re.d[l].mid(), mi = vd.im.d[l].mid();
            double rr = std::max(sub_up(vd.re.d[l].hi, mr), sub_up(mr, vd.re.d[l].lo));
            double ri = std::max(sub_up(vd.im.d[l].hi, mi), sub_up(mi, vd.im.d[l].lo));
            dm_node[l][k] = CIv(Iv(mr), Iv(mi));
            rad_sq[l] = add_up(rad_sq[l], add_up(mul_up(rr, rr), mul_up(ri, ri)));
        }
    }
    // Precompute DFT coeffs dj[l][j] + rem_rad[l] + rem4l[l] ONCE, then check tightest segment/arc FIRST with directional projection + early exit!
    CIv dj[NV][DEG16 + 1];
    double rem_tot[NV];
    for (int l = 0; l < NV; ++l) {
        double rem_rad = sqrt_up(mul_up(PFAC, rad_sq[l]));
        double M4l = 0.0;
        for (int j = 0; j <= DEG16; ++j) {
            CIv sm(0.0); for (int k = 0; k < N16; ++k) sm = sm + dm_node[l][k] * g_p16.w_inv[j][k];
            dj[l][j] = invN * sm;
            if (j >= 1) {
                double j2 = (double)(j * j);
                M4l = add_up(M4l, mul_up(j2 * j2, dj[l][j].abs_hi()));
            }
        }
        rem_tot[l] = add_up(mul_up(M4l, g_p16.h192_4_up), rem_rad);
    }
    auto check_seg_dir = [&](int k, double ls_out[NV]) -> bool {
        double vr = vr_s[k], vi = vi_s[k], vn = vn_s[k], plo = plo_s[k];
        double delta = 0.0;
        for (int l = 0; l < NV; ++l) {
            CIv qm(0.0), g1(0.0), g2(0.0), g3(0.0);
            for (int j = 0; j <= DEG16; ++j) {
                CIv term = dj[l][j] * g_p16.w_mid_pow[k][j];
                qm = qm + term;
                if (j >= 1) {
                    double jd = (double)j, j2 = jd * jd;
                    g1 = g1 + jd * term; g2 = g2 + j2 * term; g3 = g3 + (j2 * jd) * term;
                }
            }
            Iv p0 = Iv(vr) * qm.re - Iv(vi) * qm.im;
            Iv p1 = -(Iv(vr) * g1.im + Iv(vi) * g1.re);
            Iv p2 = -(Iv(vr) * g2.re - Iv(vi) * g2.im);
            Iv p3 =   Iv(vr) * g3.im + Iv(vi) * g3.re;
            double dq_hi = add_up(add_up(p0.abs_hi(), mul_up(p1.abs_hi(), g_p16.h192_up)),
                                  add_up(add_up(mul_up(p2.abs_hi(), g_p16.h192_2_up), mul_up(p3.abs_hi(), g_p16.h192_3_up)),
                                         mul_up(vn, rem_tot[l])));
            double dl = mul_up(dq_hi, h[l]);
            ls_out[l] = div_up(dl, plo);
            delta = add_up(delta, dl);
        }
        return (delta < plo);
    };

    for (int l = 0; l < NV; ++l) sens_rel[l] = 0.0;
    // Order arcs by tightest mv_arc first; test worst segment of worst arc IMMEDIATELY (192x faster early exit on failing radii!):
    int order[K_ARC]; for (int a = 0; a < K_ARC; ++a) order[a] = a;
    int worst_a = 0; for (int a = 1; a < K_ARC; ++a) if (mv_arc[a] < mv_arc[worst_a]) worst_a = a;
    std::swap(order[0], order[worst_a]);
    double ls[NV];
    if (!check_seg_dir(worst_k_arc[order[0]], ls)) {
        for (int l = 0; l < NV; ++l) sens_rel[l] = ls[l];
        return -1;
    }
    for (int oi = 0; oi < K_ARC; ++oi) {
        int a = order[oi];
        for (int b = 0; b < PER; ++b) {
            int k = a * PER + b;
            if (oi == 0 && k == worst_k_arc[a]) continue;
            if (!check_seg_dir(k, ls)) {
                for (int l = 0; l < NV; ++l) sens_rel[l] = std::max(sens_rel[l], ls[l]);
                return -1;
            }
        }
    }
    return (wind4 / 4);
}

// ===================== 2D REAL KRAWCZYK FOR OFF-DIAGONAL STRICT MAXIMA =====================
struct ChartParamsIv { Iv e1, d, d2, mu, mu2, e2, c2m, c2m2, Px, Py, Qx, Qy; };
static inline ChartParamsIv extract_chart_params_iv(const CoincRealIv& R) {
    auto ev = [&](const E4<Iv>& a) -> Iv { return a.c0 + R.eps*a.c1 + R.eps2*a.c2 + R.eps3*a.c3; };
    Iv mu = ev(R.mu), c2m = ev(R.c2m);
    return {R.e1, ev(R.d), ev(R.d2), mu, iv_sqr(mu), ev(R.e2), c2m, iv_sqr(c2m),
            ev(R.Px), ev(R.Py), ev(R.Qx), ev(R.Qy)};
}
static inline void eval_G_and_J_iv(const ChartParamsIv& P, int chart, Iv x, Iv y,
                                   Iv& G1, Iv& G2, Iv& J11, Iv& J12, Iv& J21, Iv& J22) {
    Iv x2 = iv_sqr(x), x3 = x2*x, op = Iv(1.0)+P.e1, om = Iv(1.0)-P.e1;
    Iv q1, dq1, T1x = (-2.0)*x, dT1x(-2.0), T1y, dT1y, U1x, dU1x, U1y = 2.0*x, dU1y(2.0);
    if (chart == 0) { q1 = op+om*x2; dq1 = (2.0*om)*x; T1y = op-om*x2; dT1y = (-2.0*om)*x; U1x = Iv(1.0)-x2; dU1x = (-2.0)*x; }
    else            { q1 = om+op*x2; dq1 = (2.0*op)*x; T1y = op*x2-om; dT1y = (2.0*op)*x;  U1x = x2-Iv(1.0); dU1x = 2.0*x; }
    Iv PT1=P.Px*T1x+P.Py*T1y, dPT1=P.Px*dT1x+P.Py*dT1y, QT1=P.Qx*T1x+P.Qy*T1y, dQT1=P.Qx*dT1x+P.Qy*dT1y;
    Iv PU1=P.Px*U1x+P.Py*U1y, dPU1=P.Px*dU1x+P.Py*dU1y, QU1=P.Qx*U1x+P.Qy*U1y, dQU1=P.Qx*dU1x+P.Qy*dU1y;
    Iv q1PT=q1*PT1, dq1PT=dq1*PT1+q1*dPT1, q1QT=q1*QT1, dq1QT=dq1*QT1+q1*dQT1;
    Iv p_e1=(2.0*P.e1)*(x+x3), dp_e1=(2.0*P.e1)*(Iv(1.0)+3.0*x2);
    Iv a2=-q1PT-p_e1*P.mu, da2=-dq1PT-dp_e1*P.mu, a1=(2.0*P.d)*q1QT, da1=(2.0*P.d)*dq1QT;
    Iv a0=P.d2*q1PT-p_e1*P.c2m, da0=P.d2*dq1PT-dp_e1*P.c2m;
    Iv b4=-(P.mu2*P.d)*QU1, db4=-(P.mu2*P.d)*dQU1;
    Iv b3=(-2.0*P.mu)*PU1-(2.0*P.e2)*q1, db3=(-2.0*P.mu)*dPU1-(2.0*P.e2)*dq1;
    Iv b1=(-2.0*P.c2m)*PU1-(2.0*P.e2*P.d2)*q1, db1=(-2.0*P.c2m)*dPU1-(2.0*P.e2*P.d2)*dq1;
    Iv b0=(P.c2m2*P.d)*QU1, db0=(P.c2m2*P.d)*dQU1;
    Iv y2 = iv_sqr(y);
    if (chart == 0) {
        G1=a2+y*(a1+y*a0); J11=da2+y*(da1+y*da0); J12=a1+(2.0*y)*a0;
        G2=b4+y*(b3+y2*(b1+y*b0)); J21=db4+y*(db3+y2*(db1+y*db0)); J22=b3+y2*(3.0*b1+(4.0*y)*b0);
    } else {
        G1=a0+y*(a1+y*a2); J11=da0+y*(da1+y*da2); J12=a1+(2.0*y)*a2;
        G2=b0+y*(b1+y2*(b3+y*b4)); J21=db0+y*(db1+y2*(db3+y*db4)); J22=b1+y2*(3.0*b3+(4.0*y)*b4);
    }
}
static inline bool certify_offdiag_max_fast(const Box6& B, int chart) {
    CoincRealIv Rm, Rb;
    if (!unpack_face_iv(B, true, Rm) || !unpack_face_iv(B, false, Rb)) return false;
    ChartParamsIv Pm = extract_chart_params_iv(Rm), Pb = extract_chart_params_iv(Rb);
    double x0 = 0, y0 = 0, Y11 = 0, Y12 = 0, Y21 = 0, Y22 = 0;
    for (int it = 0; it < 10; ++it) {
        Iv g1, g2, j11, j12, j21, j22; eval_G_and_J_iv(Pm, chart, Iv(x0), Iv(y0), g1, g2, j11, j12, j21, j22);
        double f1=g1.mid(), f2=g2.mid(), a=j11.mid(), b=j12.mid(), c=j21.mid(), d=j22.mid(), det=a*d-b*c;
        if (std::abs(det) < 1e-18) return false;
        Y11=d/det; Y12=-b/det; Y21=-c/det; Y22=a/det;
        double dx=Y11*f1+Y12*f2, dy=Y21*f1+Y22*f2; x0-=dx; y0-=dy;
        if (std::abs(x0)>0.45 || std::abs(y0)>0.45) return false;
        if (std::abs(dx)+std::abs(dy) < 1e-13) break;
    }
    Iv G1b, G2b, d11, d12, d21, d22; eval_G_and_J_iv(Pb, chart, Iv(x0), Iv(y0), G1b, G2b, d11, d12, d21, d22);
    Iv YG1 = Iv(Y11)*G1b + Iv(Y12)*G2b, YG2 = Iv(Y21)*G1b + Iv(Y22)*G2b;
    double r0 = std::max(YG1.abs_hi(), YG2.abs_hi()), rad = add_up(mul_up(2.0, r0), 1e-11);
    if (rad > 0.25 || add_up(std::abs(x0), rad) >= 0.48 || add_up(std::abs(y0), rad) >= 0.48) return false;
    Iv X(sub_dn(x0, rad), add_up(x0, rad)), Y_iv(sub_dn(y0, rad), add_up(y0, rad)), u1, u2, J11, J12, J21, J22;
    eval_G_and_J_iv(Pb, chart, X, Y_iv, u1, u2, J11, J12, J21, J22);
    Iv M11=Iv(1.0)-(Iv(Y11)*J11+Iv(Y12)*J21), M12=-(Iv(Y11)*J12+Iv(Y12)*J22);
    Iv M21=-(Iv(Y21)*J11+Iv(Y22)*J21), M22=Iv(1.0)-(Iv(Y21)*J12+Iv(Y22)*J22);
    double normM = std::max(add_up(M11.abs_hi(), M12.abs_hi()), add_up(M21.abs_hi(), M22.abs_hi()));
    if (normM >= 1.0 || add_up(r0, mul_up(normM, rad)) >= rad) return false;
    Iv detJ = J11*J22 - J12*J21;
    return (chart == 0) ? (J11.lo > 0.0 && J22.hi < 0.0 && detJ.hi < 0.0)
                        : (J11.hi < 0.0 && J22.lo > 0.0 && detJ.hi < 0.0);
}

// ===================== SELF-TESTS ACROSS ALL 7 Z-ALIGNED FACES =====================
static bool run_self_tests() {
    fesetround(FE_UPWARD);
    // Test 1: Verify Z-aligned unpack + F*W + eps*D1 vs unfactored 6x6 Sylvester on ALL 7 FACES!
    double pts[7][7] = {
        // e1, ld, m, gam, bx, by, eps
        {0.57, 1.0, -0.23,  0.53, 0.61, 0.29, 0.02}, // Face 0: ld=1
        {0.63, 0.4,  1.0,  -0.31, 0.22, 0.71, 0.02}, // Face 1: m=+1
        {0.47, 0.7, -1.0,   0.41, 0.33, 0.55, 0.02}, // Face 2: m=-1
        {0.71, 0.3,  0.2,   1.0,  0.42, 0.66, 0.02}, // Face 3: gam=+1
        {0.53, 0.8, -0.4,  -1.0,  0.19, 0.81, 0.02}, // Face 4: gam=-1
        {0.61, 0.5,  0.1,  -0.6,  1.0,  0.35, 0.02}, // Face 5: bx=1
        {0.77, 0.6, -0.2,   0.35, 0.45, 1.0,  0.02}  // Face 6: by=1
    };
    double max_err = 0.0;
    for (int f = 0; f < 7; ++f) {
        double e1=pts[f][0], ld=pts[f][1], m=pts[f][2], gam=pts[f][3], bx=pts[f][4], by=pts[f][5], eps=pts[f][6];
        double zpr = m-2*ld+2*by, zmr = m-2*ld-2*by, zpi = e1*gam+2*bx, zmi = e1*gam-2*bx;
        Box6 B; B.face = f; B.u[4] = Iv(e1); B.u[5] = Iv(eps);
        switch (f) {
            case 0: case 1: case 2: B.u[0]=Iv(zpr); B.u[1]=Iv(zmr); B.u[2]=Iv(zpi); B.u[3]=Iv(zmi); break;
            case 3: B.u[0]=Iv(zpr); B.u[1]=Iv(zmr); B.u[2]=Iv(zmi); B.u[3]=Iv(ld); break;
            case 4: B.u[0]=Iv(zpr); B.u[1]=Iv(zmr); B.u[2]=Iv(zpi); B.u[3]=Iv(ld); break;
            case 5: B.u[0]=Iv(ld);  B.u[1]=Iv(m);   B.u[2]=Iv(gam); B.u[3]=Iv(by); break;
            case 6: B.u[0]=Iv(zpr); B.u[1]=Iv(ld);  B.u[2]=Iv(zpi); B.u[3]=Iv(zmi); break;
        }
        fesetround(FE_UPWARD);
        if (!is_physically_feasible(B)) return false;
        Coinc5Mid R5m; unpack_5mid(B, R5m);
        CoincRealIv Rm; if (!unpack_face_iv(B, true, Rm)) return false;
        std::complex<double> tc(0.35, 1.15); CIv t_iv(Iv(tc.real()), Iv(tc.imag()));
        CIv got = eval_F_iv(Rm.e1, t_iv) * eval_W_mid(R5m, t_iv) + Rm.eps * eval_D1_iv(Rm, t_iv);
        // Also check Z_+, Z_- exact W(i) formula!
        CIv Zp, Zm; eval_Zpm_iv(B, Zp, Zm);
        CIv w_i_ref = eval_W_mid(R5m, CIv(Iv(0.0), Iv(1.0)));
        CIv w_i_fac = CIv(Iv(0.0), 64.0*iv_sqr(Iv(e1))) * (Zm * Zp);
        fesetround(FE_TONEAREST);
        double e_wi = std::hypot(w_i_ref.re.mid()-w_i_fac.re.mid(), w_i_ref.im.mid()-w_i_fac.im.mid())
                    / std::max(1.0, std::hypot(w_i_ref.re.mid(), w_i_ref.im.mid()));
        double d=1-eps*ld, d2=d*d, mu=(1-e1)+eps*m, mud2=mu*d2, e2=1-mud2, c2m=2-mud2;
        double sa=eps*gam, ca=std::sqrt(1-sa*sa), Bx=eps*bx, By=eps*by;
        double Px=ca*(1-0.5*By*By)+sa*(0.5*Bx*By), Py=sa*(1-0.5*Bx*Bx)+ca*(0.5*Bx*By);
        double Qx=-sa*(1-0.5*By*By)+ca*(0.5*Bx*By), Qy=ca*(1-0.5*Bx*Bx)-sa*(0.5*Bx*By);
        auto t2=tc*tc, q1=(1+e1)+(1-e1)*t2, T1x=-2.0*tc, T1y=(1+e1)-(1-e1)*t2, U1x=1.0-t2, U1y=2.0*tc;
        auto PT1=Px*T1x+Py*T1y, QT1=Qx*T1x+Qy*T1y, PU1=Px*U1x+Py*U1y, QU1=Qx*U1x+Qy*U1y;
        auto a2=-q1*PT1-2.0*e1*tc*(1.0+t2)*mu, a1=2.0*d*q1*QT1, a0=d2*q1*PT1-2.0*e1*tc*(1.0+t2)*c2m;
        auto b4=-mu*mu*d*QU1, b3=-2.0*mu*PU1-2.0*e2*q1, b1=-2.0*c2m*PU1-2.0*e2*d2*q1, b0=c2m*c2m*d*QU1;
        std::complex<double> M[6][6]={{a2,a1,a0,0,0,0},{0,a2,a1,a0,0,0},{0,0,a2,a1,a0,0},{0,0,0,a2,a1,a0},{b4,b3,0,b1,b0,0},{0,b4,b3,0,b1,b0}};
        std::complex<double> det=1.0;
        for (int i=0;i<6;++i){int piv=i; for(int r=i+1;r<6;++r) if(std::abs(M[r][i])>std::abs(M[piv][i])) piv=r;
            if(piv!=i){for(int c=0;c<6;++c) std::swap(M[i][c],M[piv][c]); det=-det;} det*=M[i][i];
            for(int r=i+1;r<6;++r){auto fac=M[r][i]/M[i][i]; for(int c=i+1;c<6;++c) M[r][c]-=fac*M[i][c];}}
        std::complex<double> ref = det / (eps*eps*q1*q1);
        double err = std::abs(std::complex<double>(got.re.mid(), got.im.mid()) - ref) / std::abs(ref);
        max_err = std::max(max_err, std::max(err, e_wi));
    }
    std::printf("[SELF-TEST 1] All 7 Z-aligned faces (F*W+eps*D1 vs 6x6 Sylv + W(i)=64i*e1^2*Z_*Z+): max_rel_err=%.3e\n", max_err);
    fesetround(FE_UPWARD);
    return (max_err < 1e-11);
}

// ===================== CERTIFY SINGLE BOX =====================
struct Stats {
    std::atomic<long long> pruned{0}, cert_md_w3{0}, cert_md_w2m{0}, cert_w3{0}, cert_w2_max{0}, cert_d6{0}, failed{0};
    std::atomic<int> max_depth_seen{0};
};

static constexpr int N_RAD = N_TAB_R;
static const double g_rad[N_RAD] = {0.22, 0.15, 0.30, 0.40, 0.50, 0.10, 0.60, 0.70, 0.06, 0.03, 0.78, 0.85};

static bool g_mode_8a = true; // true = Conjecture 8A (w(P16) >= 2 => <= 12 stationary points); false = 8A+8B

static bool try_certify_box(const Box6& B, int depth, Stats& st, int& split_axis) {
    if (!is_physically_feasible(B)) {
        st.pruned.fetch_add(1, std::memory_order_relaxed);
        return true;
    }

    Iv e1 = B.u[4], eps = B.u[5];
    double h[NV];
    for (int l = 0; l < NV; ++l) {
        double m = B.u[l].mid();
        h[l] = std::max(sub_up(B.u[l].hi, m), sub_up(m, B.u[l].lo));
    }
    double max_h5 = std::max({h[0], h[1], h[2], h[3], h[4]});
    double ystar_lo = (e1.lo < 0.9999) ? std::sqrt((1.0 + e1.lo) / (1.0 - e1.lo)) : 100.0;
    double ystar_hi = (e1.hi < 0.9999) ? std::sqrt((1.0 + e1.hi) / (1.0 - e1.hi)) : 100.0;

    bool has_eps = (eps.hi > 0.0);
    int both_max_state = -1;
    auto get_both_max = [&]() -> bool {
        if (g_mode_8a) return true;
        if (both_max_state < 0)
            both_max_state = (certify_offdiag_max_fast(B, 0) && certify_offdiag_max_fast(B, 1)) ? 1 : 0;
        return both_max_state == 1;
    };

    Coinc5Mid R5m; unpack_5mid(B, R5m);
    Coinc5D R5; unpack_5d(B, R5);

    // FAST PATH 0: Z-aligned Monomial-Dominance Rouche! (100% valid for BOTH eps.lo == 0 and eps.lo > 0!)
    double sens_md[NV] = {}; bool md_had_cand = false;
    int k_md = certify_monomial_dom(B, R5m, R5, h, ystar_lo, ystar_hi, get_both_max(), sens_md, md_had_cand);
    if (k_md >= 0) {
        if (k_md >= 1) st.cert_md_w3.fetch_add(1, std::memory_order_relaxed);
        else           st.cert_md_w2m.fetch_add(1, std::memory_order_relaxed);
        return true;
    }
    if (eps.lo == 0.0 && sens_md[5] == 0.0 && !md_had_cand && depth < (has_eps ? 14 : 22)) {
        split_axis = -1; double mx = -1.0;
        for (int l = 0; l < 5; ++l) if (h[l] > 0.0 && sens_md[l] > mx) { mx = sens_md[l]; split_axis = l; }
        if (mx <= 0.0 || split_axis < 0) {
            split_axis = 0; for (int l = 1; l < 5; ++l) if (h[l] > h[split_axis]) split_axis = l;
        }
        int ax_max = 0;
        for (int l = 1; l < 4; ++l) if (h[l] > h[ax_max]) ax_max = l;
        if (h[ax_max] > 0.005 && h[ax_max] > 16.0 * h[split_axis]) split_axis = ax_max;
        return false;
    }

    // FAST PATH 1: 5D-first W(i+r*w) Half-Plane Poincare-Bohl MVF! (100% valid for BOTH eps.lo == 0 and eps.lo > 0!)
    // Fast 12-pt float pre-screen ranked by actual precomputed UD1_global; screen+try lazily so winning boxes skip extra screens!
    int pre_ci[N_RAD]; double pre_sc[N_RAD]; int n_pre = 0;
    int ie_ref = (g_d1tab.ready && e1.lo >= g_d1tab.e1_lo && e1.hi <= g_d1tab.e1_hi)
               ? std::min(g_d1tab.n_e1 - 1, std::max(0, (int)std::floor((e1.mid() - g_d1tab.e1_lo) / g_d1tab.de)))
               : -1;
    {
        double op_e1 = R5m.op_e1.mid(), om_e1 = R5m.om_e1.mid(), op2 = R5m.op2.mid(), om2 = R5m.om2.mid();
        double m4 = R5m.m_m4ld.mid(), eg = R5m.e1_gam.mid(), mv = R5m.m.mid(), byv = R5m.by.mid(), bxv = R5m.bx.mid();
        for (int ci = 0; ci < N_RAD; ++ci) {
            double r = g_rad[ci], top = 1.0 + r;
            if (has_eps && top >= ystar_lo - 0.012 && top <= ystar_hi + 0.012) continue;
            double min_aw = 1e300;
            for (int k = 0; k < N_W; ++k) {
                std::complex<double> t(r * g_wtab.w_dir[k].re.mid(), 1.0 + r * g_wtab.w_dir[k].im.mid());
                auto t2 = t*t, opt = 1.0+t2, omt = 1.0-t2;
                auto q1 = op_e1 + om_e1*t2, D1 = op2 + om2*t2;
                auto Lh = m4 - (2.0*eg)*t - mv*t2, Zh = byv*omt - (2.0*bxv)*t;
                auto Lhp = -2.0*eg - (2.0*mv)*t, Zhp = (-2.0*byv)*t - 2.0*bxv;
                auto q1p = (2.0*om_e1)*t, D1p = (2.0*om2)*t;
                auto Lh2 = Lh*Lh, Zh2 = Zh*Zh;
                auto f = opt*Lh2 + D1*Zh2;
                auto fp = (2.0*t)*Lh2 + (2.0*opt)*(Lh*Lhp) + D1p*Zh2 + (2.0*D1)*(Zh*Zhp);
                double aw = std::abs(fp*(q1*D1) - f*(2.0*(q1p*D1) + q1*D1p));
                if (aw < min_aw) min_aw = aw;
            }
            double sc = min_aw;
            if (has_eps) {
                int tri = find_tab_r(r);
                if (ie_ref >= 0 && tri >= 0 && g_d1tab.valid[ie_ref * N_TAB_R + tri]) {
                    sc = min_aw / g_d1tab.UD1_global[ie_ref * N_TAB_R + tri];
                } else {
                    double o = 1.0+r, o2=o*o, o4=o2*o2; sc = (min_aw * r) / (o4 * o4);
                }
            }
            pre_ci[n_pre] = ci; pre_sc[n_pre] = sc; ++n_pre;
        }
        for (int i = 0; i < n_pre; ++i)
            for (int j = i + 1; j < n_pre; ++j)
                if (pre_sc[j] > pre_sc[i]) { std::swap(pre_sc[i], pre_sc[j]); std::swap(pre_ci[i], pre_ci[j]); }
        // Promote top 2 large radii (r >= 0.50, ranked by raw min|W|) into slots 1 & 2 so r=0.60/0.70 certify double-root curve!
        if (n_pre >= 4) {
            int lg1 = -1, lg2 = -1; double sc1 = -1.0, sc2 = -1.0;
            for (int i = 0; i < n_pre; ++i) {
                if (g_rad[pre_ci[i]] >= 0.50) {
                    // Undo UD1_global top-of-circle bias by multiplying back UD1_global (Arc-by-Arc handles large r tightly!)
                    double lsc = pre_sc[i];
                    int tri = find_tab_r(g_rad[pre_ci[i]]);
                    if (has_eps && ie_ref >= 0 && tri >= 0 && g_d1tab.valid[ie_ref * N_TAB_R + tri])
                        lsc *= g_d1tab.UD1_global[ie_ref * N_TAB_R + tri];
                    if (lsc > sc1) { sc2 = sc1; lg2 = lg1; sc1 = lsc; lg1 = i; }
                    else if (lsc > sc2) { sc2 = lsc; lg2 = i; }
                }
            }
            auto move_to = [&](int from, int to) {
                if (from <= to || from < 0) return;
                int ct = pre_ci[from]; double stt = pre_sc[from];
                for (int i = from; i > to; --i) { pre_ci[i] = pre_ci[i - 1]; pre_sc[i] = pre_sc[i - 1]; }
                pre_ci[to] = ct; pre_sc[to] = stt;
            };
            if (lg1 > 1) { move_to(lg1, 1); if (lg2 >= 1 && lg2 < lg1) ++lg2; }
            if (lg2 > 2) { move_to(lg2, 2); }
        }
    }
    double sens_rel[NV] = {}; double best_sum = 1e300;
    double sens_eps_dom[NV] = {}; double best_eps_dom = 1e300;
    bool have_clean_spatial = false;
    int n_try_max = (eps.lo > 0.0) ? 0 : ((depth < 12) ? 3 : ((depth < 24) ? 4 : ((depth < 32) ? 6 : N_RAD)));
    int n_tried = 0;
    CircleScreen tmp_cs;
    for (int pi = 0; pi < n_pre && n_tried < n_try_max; ++pi) {
        int ci = pre_ci[pi];
        double r = g_rad[ci], sc = 0.0;
        int ww = screen_W_circle(R5m, r, has_eps, tmp_cs, sc);
        if (ww < 0 || (ww == 0 && !get_both_max())) continue;
        ++n_tried;
        double s2[NV] = {};
        if (certify_W_5d_first(B, R5, h, r, tmp_cs, s2)) {
            if (ww >= 1) st.cert_w3.fetch_add(1, std::memory_order_relaxed);
            else         st.cert_w2_max.fetch_add(1, std::memory_order_relaxed);
            return true;
        }
        double sp_sm = s2[0] + s2[1] + s2[2] + s2[3] + s2[4];
        double sm = sp_sm + s2[5];
        if (eps.lo == 0.0 && sp_sm < 0.35 && s2[5] >= 0.85) {
            if (s2[5] < best_eps_dom) { best_eps_dom = s2[5]; for (int l = 0; l < NV; ++l) sens_eps_dom[l] = s2[l]; }
        } else if (eps.lo == 0.0 && s2[5] > 0.0 && s2[5] < 0.85) {
            have_clean_spatial = true;
        }
        double score_sm = (eps.lo == 0.0 && s2[5] >= 0.75) ? (sm + 50.0 * s2[5]) : ((ww >= 2) ? (0.70 * sm) : sm);
        if (sm > 0.0 && score_sm < best_sum) { best_sum = score_sm; for (int l = 0; l < NV; ++l) sens_rel[l] = s2[l]; }
    }

    // FAST PATH 2 (only for eps.lo > 0): Pure Half-Plane + 18-pt Parseval Directional Dual6 on P16/eps^2!
    if (eps.lo > 0.0) {
        // Put BOTH small radii (0.03, 0.22, 0.15) AND large Face-6 radii (0.60, 0.70, 0.50) up front,
        // and ONLY count d6_tried when the fast midpoint screen actually entered Dual6 (sm > 0)!
        static const double d6_rad_order[N_RAD] = {0.03, 0.60, 0.22, 0.70, 0.15, 0.50, 0.06, 0.30, 0.40, 0.10, 0.78, 0.85};
        sens_rel[5] = 0.0;
        bool bmax = get_both_max();
        double d6_sens[NV] = {}; double d6_best = 1e300;
        int d6_max_try = (depth < 40) ? 4 : N_RAD;
        int d6_tried = 0;
        for (int di = 0; di < N_RAD && d6_tried < d6_max_try; ++di) {
            double r = d6_rad_order[di], top = 1.0 + r;
            if (top >= ystar_lo - 0.012 && top <= ystar_hi + 0.012) continue;
            double s2[NV] = {};
            int w = certify_P16_d6_eps_pos(B, h, r, s2);
            if (w >= 3 || (w >= 2 && bmax)) { st.cert_d6.fetch_add(1, std::memory_order_relaxed); return true; }
            double sm = 0.0; for (int l = 0; l < NV; ++l) sm += s2[l];
            if (sm > 0.0) {
                ++d6_tried;
                if (sm < d6_best) { d6_best = sm; for (int l = 0; l < NV; ++l) d6_sens[l] = s2[l]; }
            }
        }
        if (d6_best < 1e299) { best_sum = d6_best; for (int l = 0; l < NV; ++l) sens_rel[l] = d6_sens[l]; }
    }

    // Choose split axis: if NO radius can certify without shrinking eps, use the tightest eps-dominated radius (never wipe with sens_md)!
    if (eps.lo == 0.0 && !have_clean_spatial && best_eps_dom < 1e299) {
        for (int l = 0; l < NV; ++l) sens_rel[l] = sens_eps_dom[l];
        if (sens_md[5] > 0.0 && sens_md[5] < best_eps_dom) for (int l = 0; l < NV; ++l) sens_rel[l] = sens_md[l];
    } else if (eps.lo == 0.0) {
        if (best_sum >= ((has_eps && sens_md[5] > 0.0) ? 1e299 : 2.5)) for (int l = 0; l < NV; ++l) sens_rel[l] = sens_md[l];
        else if (sens_md[5] > 0.0 && sens_rel[5] > sens_md[5]) for (int l = 0; l < NV; ++l) sens_rel[l] = sens_md[l];
    }
    // Never prematurely split eps while eps.lo == 0: ONLY split eps when midpoint eps*D1 itself >= 0.85*margin AND spatial error < 0.35!
    if (eps.lo == 0.0) {
        double sum_sp = 0.0;
        for (int l = 0; l < 5; ++l) sum_sp += sens_rel[l];
        if (sens_rel[5] < 0.85 || (max_h5 > 0.0005 && sum_sp >= 0.35)) sens_rel[5] = 0.0;
    }
    split_axis = -1; double mx = -1.0;
    for (int l = 0; l < NV; ++l) if (h[l] > 0.0 && sens_rel[l] > mx) { mx = sens_rel[l]; split_axis = l; }
    if (mx <= 0.0 || split_axis < 0) {
        split_axis = 0; for (int l = 1; l < (eps.lo > 0.0 ? NV : 5); ++l) if (h[l] > h[split_axis]) split_axis = l;
    }
    // Anti-starvation guard: never let any spatial axis u0..u3 stay >16x wider than the chosen axis!
    if (split_axis != 5) {
        int ax_max = 0;
        for (int l = 1; l < 4; ++l) if (h[l] > h[ax_max]) ax_max = l;
        if (h[ax_max] > 1e-5 && h[ax_max] > 16.0 * h[split_axis]) split_axis = ax_max;
    }
    return false;
}

static std::chrono::steady_clock::time_point g_t0;
static void recurse_box(const Box6& B, int depth, int max_depth, Stats& st) {
    if (st.failed.load(std::memory_order_relaxed) > 0) return; // fail-fast!
    int prev = st.max_depth_seen.load(std::memory_order_relaxed);
    if (depth > prev) {
        while (depth > prev && !st.max_depth_seen.compare_exchange_weak(prev, depth, std::memory_order_relaxed)) {}
        if (depth >= 42 && depth > prev) {
            fesetround(FE_TONEAREST);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_t0).count();
            long long tot = st.pruned.load() + st.cert_md_w3.load() + st.cert_md_w2m.load()
                          + st.cert_w3.load() + st.cert_w2_max.load() + st.cert_d6.load();
            std::printf("  [new maxd=%d at %.1fs cert=%lld face=%d] u0=[%.5f,%.5f] u1=[%.5f,%.5f] u2=[%.5f,%.5f] u3=[%.5f,%.5f] e1=[%.5f,%.5f] eps=[%.8g,%.8g]\n",
                        depth, el, tot, B.face, B.u[0].lo, B.u[0].hi, B.u[1].lo, B.u[1].hi,
                        B.u[2].lo, B.u[2].hi, B.u[3].lo, B.u[3].hi, B.u[4].lo, B.u[4].hi, B.u[5].lo, B.u[5].hi);
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
    }
    int ax = 0;
    if (try_certify_box(B, depth, st, ax)) {
        long long tot = st.pruned.load(std::memory_order_relaxed) + st.cert_md_w3.load(std::memory_order_relaxed)
                      + st.cert_md_w2m.load(std::memory_order_relaxed) + st.cert_w3.load(std::memory_order_relaxed)
                      + st.cert_w2_max.load(std::memory_order_relaxed) + st.cert_d6.load(std::memory_order_relaxed);
        if (tot > 0 && (tot % 20000 == 0)) {
            fesetround(FE_TONEAREST);
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - g_t0).count();
            std::printf("  [heartbeat %.1fs] cert=%lld (MD=%lld W=%lld d6=%lld maxd=%d)\n",
                        el, tot, st.cert_md_w3.load() + st.cert_md_w2m.load(),
                        st.cert_w3.load() + st.cert_w2_max.load(), st.cert_d6.load(), st.max_depth_seen.load());
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
        return;
    }
    if (depth >= max_depth) {
        long long f = st.failed.fetch_add(1, std::memory_order_relaxed);
        if (f < 10) {
            fesetround(FE_TONEAREST);
            std::printf("  [FAIL d=%d face=%d] u0=[%.4f,%.4f] u1=[%.4f,%.4f] u2=[%.4f,%.4f] u3=[%.4f,%.4f] e1=[%.4f,%.4f] eps=[%.8g,%.8g]\n",
                        depth, B.face, B.u[0].lo, B.u[0].hi, B.u[1].lo, B.u[1].hi,
                        B.u[2].lo, B.u[2].hi, B.u[3].lo, B.u[3].hi, B.u[4].lo, B.u[4].hi, B.u[5].lo, B.u[5].hi);
            std::fflush(stdout);
            fesetround(FE_UPWARD);
        }
        return;
    }
    Box6 L = B, R = B;
    double mid = B.u[ax].mid();
    L.u[ax] = Iv(B.u[ax].lo, mid);
    R.u[ax] = Iv(mid, B.u[ax].hi);
    if (depth < 14 || (depth < 72 && (depth % 4 == 0))) {
        #pragma omp task firstprivate(L, depth, max_depth) shared(st)
        {
            fesetround(FE_UPWARD);
            recurse_box(L, depth + 1, max_depth, st);
        }
        recurse_box(R, depth + 1, max_depth, st);
        #pragma omp taskwait
        fesetround(FE_UPWARD);
    } else {
        recurse_box(L, depth + 1, max_depth, st);
        recurse_box(R, depth + 1, max_depth, st);
    }
}

int main(int argc, char** argv) {
    double e1_lo   = (argc > 1) ? std::atof(argv[1]) : 0.50;
    double e1_hi   = (argc > 2) ? std::atof(argv[2]) : 1.00;
    double eps_max = (argc > 3) ? std::atof(argv[3]) : 0.010;
    int max_depth  = (argc > 4) ? std::atoi(argv[4]) : 42;
    int n_e1_init  = (argc > 5) ? std::atoi(argv[5]) : 4;
    g_mode_8a      = (argc > 6) ? (std::atoi(argv[6]) != 0) : true;
    int face_only  = (argc > 7) ? std::atoi(argv[7]) : -1;

    fesetround(FE_UPWARD);
    // Strict runtime FE_UPWARD directed-rounding self-test (verifies -O3 -march=native preserves IEEE-754 rounding!):
    if (!(div_dn(1.0, 3.0) < div_up(1.0, 3.0) && add_dn(1.0, 1e-16) == 1.0 && add_up(1.0, 1e-16) > 1.0
          && mul_dn(1.0 + 1e-15, 1.0 + 1e-15) < mul_up(1.0 + 1e-15, 1.0 + 1e-15)
          && sqrt_dn(2.0) < sqrt_up(2.0) && mul_up(sqrt_dn(2.0), sqrt_dn(2.0)) <= 2.0
          && mul_dn(sqrt_up(2.0), sqrt_up(2.0)) >= 2.0)) {
        fesetround(FE_TONEAREST);
        std::printf("FE_UPWARD RUNTIME ROUNDING CHECK FAILED!\n");
        return 1;
    }
    init_tables();
    init_p16_tab();

    if (!run_self_tests()) {
        fesetround(FE_TONEAREST);
        std::printf("SELF-TEST FAILED! Aborting.\n");
        return 1;
    }
    init_d1_table(e1_lo, e1_hi, eps_max, n_e1_init);

    std::vector<Box6> jobs;
    for (int face = 0; face < 7; ++face) {
        if (face_only >= 0 && face != face_only) continue;
        Iv base[4];
        switch (face) {
            case 0: base[0]=Iv(-3,1); base[1]=Iv(-5,-1); base[2]=Iv(-1,3); base[3]=Iv(-3,1); break;
            case 1: base[0]=Iv(-1,3); base[1]=Iv(-3, 1); base[2]=Iv(-1,3); base[3]=Iv(-3,1); break;
            case 2: base[0]=Iv(-3,1); base[1]=Iv(-5,-1); base[2]=Iv(-1,3); base[3]=Iv(-3,1); break;
            case 3: base[0]=Iv(-3,3); base[1]=Iv(-5, 1); base[2]=Iv(-2,1); base[3]=Iv( 0,1); break;
            case 4: base[0]=Iv(-3,3); base[1]=Iv(-5, 1); base[2]=Iv(-1,2); base[3]=Iv( 0,1); break;
            case 5: base[0]=Iv( 0,1); base[1]=Iv(-1, 1); base[2]=Iv(-1,1); base[3]=Iv( 0,1); break;
            case 6: base[0]=Iv(-1,3); base[1]=Iv( 0, 1); base[2]=Iv(-1,3); base[3]=Iv(-3,1); break;
        }
        for (int ie = 0; ie < n_e1_init; ++ie) {
            fesetround(FE_TONEAREST);
            double ea = (ie == 0) ? e1_lo : (e1_lo + (e1_hi - e1_lo) * ie / n_e1_init);
            double eb = (ie + 1 == n_e1_init) ? e1_hi : (e1_lo + (e1_hi - e1_lo) * (ie + 1) / n_e1_init);
            fesetround(FE_UPWARD);
            // Split 4x2x4x2 = 64 balanced jobs per (face, ie) to prevent 1-thread tail stragglers!
            for (int m0 = 0; m0 < 4; ++m0)
            for (int m1 = 0; m1 < 2; ++m1)
            for (int m2 = 0; m2 < 4; ++m2)
            for (int m3 = 0; m3 < 2; ++m3) {
                Box6 B; B.face = face;
                auto sub4 = [](Iv iv, int q) -> Iv {
                    double m = iv.mid();
                    Iv h = (q < 2) ? Iv(iv.lo, m) : Iv(m, iv.hi);
                    double m2 = h.mid();
                    return (q & 1) ? Iv(m2, h.hi) : Iv(h.lo, m2);
                };
                auto sub2 = [](Iv iv, int q) -> Iv {
                    double m = iv.mid(); return q ? Iv(m, iv.hi) : Iv(iv.lo, m);
                };
                B.u[0] = sub4(base[0], m0); B.u[1] = sub2(base[1], m1);
                B.u[2] = sub4(base[2], m2); B.u[3] = sub2(base[3], m3);
                B.u[4] = Iv(ea, eb);
                B.u[5] = Iv(0.0, eps_max);
                jobs.push_back(B);
            }
        }
    }

    fesetround(FE_TONEAREST);
    std::printf("Certifying Theorem B3 [%s] (Z-Aligned 7-Face Monomial-Dom + 5D-First): e1 in [%.4f, %.4f], eps in (0, %.8g], max_depth=%d, %zu jobs...\n",
                g_mode_8a ? "8A: w>=2" : "8A+8B", e1_lo, e1_hi, eps_max, max_depth, jobs.size());
    std::fflush(stdout);

    auto t0 = std::chrono::steady_clock::now();
    g_t0 = t0;
    Stats st;
    std::atomic<size_t> done_jobs{0};
    size_t step_log = std::max((size_t)1, jobs.size() / 8);
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp single nowait
        {
            for (size_t i = 0; i < jobs.size(); ++i) {
                #pragma omp task firstprivate(i) shared(jobs, st, done_jobs, step_log, t0)
                {
                    fesetround(FE_UPWARD);
                    recurse_box(jobs[i], 0, max_depth, st);
                    #pragma omp taskwait
                    size_t dj = done_jobs.fetch_add(1, std::memory_order_relaxed) + 1;
                    if (dj % step_log == 0 || dj == jobs.size()) {
                        fesetround(FE_TONEAREST);
                        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        long long tot = st.pruned.load() + st.cert_md_w3.load() + st.cert_md_w2m.load()
                                      + st.cert_w3.load() + st.cert_w2_max.load() + st.cert_d6.load();
                        std::printf("  [progress %zu/%zu jobs, %.1fs] cert=%lld (MD=%lld W=%lld d6=%lld fail=%lld maxd=%d)\n",
                                    dj, jobs.size(), el, tot, st.cert_md_w3.load() + st.cert_md_w2m.load(),
                                    st.cert_w3.load() + st.cert_w2_max.load(), st.cert_d6.load(), st.failed.load(), st.max_depth_seen.load());
                        std::fflush(stdout);
                        fesetround(FE_UPWARD);
                    }
                }
            }
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    fesetround(FE_TONEAREST);
    long long total = st.pruned.load() + st.cert_md_w3.load() + st.cert_md_w2m.load()
                    + st.cert_w3.load() + st.cert_w2_max.load() + st.cert_d6.load();
    std::printf("=================================================================\n");
    std::printf("Elapsed:      %.2f s  (OpenMP threads: %d)\n", elapsed, omp_get_max_threads());
    std::printf("Certified:    %lld boxes  (pruned=%lld, MD_w3=%lld, MD_w2m=%lld, W_w3=%lld, W_w2m=%lld, d6=%lld)\n",
                total, st.pruned.load(), st.cert_md_w3.load(), st.cert_md_w2m.load(),
                st.cert_w3.load(), st.cert_w2_max.load(), st.cert_d6.load());
    std::printf("Max depth:    %d\n", st.max_depth_seen.load());
    std::printf("UNRESOLVED:   %lld\n", st.failed.load());
    std::printf("=================================================================\n");
    return (st.failed.load() == 0) ? 0 : 2;
}
