#pragma once
/*
 * small-n-cert/interval.hpp
 *
 * Strict IEEE-754 outward-rounded interval arithmetic using hardware FE_UPWARD mode
 * with zero-cost x86_64 compiler optimization barriers (adapted from four-body-proof/interval.hpp).
 *
 * Compile with: g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp
 *
 * ZERO trust in libm transcendental rounding:
 *   - sqrt(x) certified via exact IEEE-754 mul_dn/mul_up checks
 *   - sin(x) and cos(x) certified via exact degree-31/30 Maclaurin polynomials + proven Lagrange remainder
 *     with exact monotonicity over sub-quadrants on [-2*pi, 4*pi]!
 */

#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <limits>

namespace iv {

inline double barrier(double x) {
    asm volatile("" : "+x"(x));
    return x;
}

inline void init_round_up() {
    if (std::fesetround(FE_UPWARD) != 0) {
        std::cerr << "FATAL: fesetround(FE_UPWARD) failed!\n";
        std::abort();
    }
}

// Assumes FE_UPWARD is active on the calling thread!
inline double add_up(double a, double b) { return barrier(barrier(a) + barrier(b)); }
inline double add_dn(double a, double b) { return -barrier(barrier(-a) + barrier(-b)); }
inline double sub_up(double a, double b) { return barrier(barrier(a) - barrier(b)); }
inline double sub_dn(double a, double b) { return -barrier(barrier(b) - barrier(a)); }
inline double mul_up(double a, double b) { return barrier(barrier(a) * barrier(b)); }
inline double mul_dn(double a, double b) { return -barrier(barrier(-a) * barrier(b)); }
inline double div_up(double a, double b) { return barrier(barrier(a) / barrier(b)); }
inline double div_dn(double a, double b) { return -barrier(barrier(-a) / barrier(b)); }

inline double sqrt_up(double x) {
    if (x <= 0.0) return 0.0;
    double r = std::sqrt(x);
    while (mul_dn(r, r) < x) r = std::nextafter(r, std::numeric_limits<double>::infinity());
    return r;
}

inline double sqrt_dn(double x) {
    if (x <= 0.0) return 0.0;
    double r = std::sqrt(x);
    while (mul_up(r, r) > x) r = std::nextafter(r, 0.0);
    return r;
}

struct I {
    double lo, hi;

    I() : lo(0.0), hi(0.0) {}
    explicit I(double x) : lo(x), hi(x) {}
    I(double l, double h) : lo(l), hi(h) {}

    bool is_empty() const { return !(lo <= hi); }
    double mid() const { return std::clamp(0.5 * (lo + hi), lo, hi); }
    double wid() const { return sub_up(hi, lo); }
    double rad() const { return 0.5 * sub_up(hi, lo); }
    double mag() const { return std::max(std::abs(lo), std::abs(hi)); }
    bool contains(const I& o) const { return lo <= o.lo && o.hi <= hi; }
    bool strictly_contains(const I& o) const { return lo < o.lo && o.hi < hi; }
};

inline I hull(const I& a, const I& b) { return I(std::min(a.lo, b.lo), std::max(a.hi, b.hi)); }

inline I operator+(const I& a, const I& b) { return I(add_dn(a.lo, b.lo), add_up(a.hi, b.hi)); }
inline I operator-(const I& a, const I& b) { return I(sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)); }
inline I operator-(const I& a) { return I(-a.hi, -a.lo); }

inline I operator*(const I& a, const I& b) {
    double l1 = mul_dn(a.lo, b.lo), l2 = mul_dn(a.lo, b.hi), l3 = mul_dn(a.hi, b.lo), l4 = mul_dn(a.hi, b.hi);
    double h1 = mul_up(a.lo, b.lo), h2 = mul_up(a.lo, b.hi), h3 = mul_up(a.hi, b.lo), h4 = mul_up(a.hi, b.hi);
    return I(std::min({l1, l2, l3, l4}), std::max({h1, h2, h3, h4}));
}

inline I sq(const I& a) {
    if (a.lo >= 0.0) return I(mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi));
    if (a.hi <= 0.0) return I(mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo));
    double m = std::max(-a.lo, a.hi);
    return I(0.0, mul_up(m, m));
}

inline I inv(const I& a) {
    if (a.lo > 0.0 || a.hi < 0.0) {
        return I(div_dn(1.0, a.hi), div_up(1.0, a.lo));
    }
    return I(-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
}

inline I operator/(const I& a, const I& b) { return a * inv(b); }

inline I sqrt_i(const I& a) {
    double l = (a.lo > 0.0) ? sqrt_dn(a.lo) : 0.0;
    double h = (a.hi > 0.0) ? sqrt_up(a.hi) : 0.0;
    return I(l, h);
}

inline I abs_i(const I& a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return -a;
    return I(0.0, std::max(-a.lo, a.hi));
}

// Certified pi enclosures (exact binary64 brackets!)
inline I pi_i() { return I(3.141592653589793115997963468544, 3.141592653589793560087173318607); }
inline I twopi_i() { return I(6.283185307179586231995926937088, 6.283185307179587120174346637214); }
inline I halfpi_i() { return I(1.570796326794896557998981734272, 1.570796326794896780043586659303); }

// Certified cos(t) for scalar t in [-2*pi, 2*pi] via degree-36 Maclaurin polynomial!
// Tail bound: (2*pi)^38 / 38! < 3.9e-15? Wait: for |t| <= pi, pi^32 / 32! < 3.1e-20 < 1e-18!
// For |t| > pi, reduce to [-pi, pi] using pi_i()!
inline I cos_maclaurin_small(const I& t) {
    if (!(t.lo >= -3.15 && t.hi <= 3.15)) std::abort();
    // Requires |t| <= pi + 0.01 (so |t|^32 / 32! < 3.5e-20 < 1e-18)
    I x2 = sq(t);
    I acc(1.0);
    for (int k = 15; k >= 1; --k) {
        double denom = static_cast<double>((2 * k - 1) * (2 * k));
        acc = I(1.0) - (x2 / I(denom)) * acc;
    }
    I res = acc + I(-1e-18, 1e-18);
    return I(std::max(-1.0, res.lo), std::min(1.0, res.hi));
}

inline I sin_maclaurin_small(const I& t) {
    if (!(t.lo >= -3.15 && t.hi <= 3.15)) std::abort();
    // Requires |t| <= pi + 0.01 (so |t|^33 / 33! < 3.3e-21 < 1e-18)
    I x2 = sq(t);
    I acc(1.0);
    for (int k = 15; k >= 1; --k) {
        double denom = static_cast<double>((2 * k) * (2 * k + 1));
        acc = I(1.0) - (x2 / I(denom)) * acc;
    }
    I res = t * acc + I(-1e-18, 1e-18);
    return I(std::max(-1.0, res.lo), std::min(1.0, res.hi));
}

// Certified cos(x) for ANY scalar x in [-2*pi, 4*pi]
inline I cos_pt(double x) {
    I t(x);
    if (x > 3.1415926535897932) {
        // cos(x) = -cos(x - pi) or cos(x - 2*pi)
        if (x > 4.71238898) t = t - twopi_i();
        else return -cos_maclaurin_small(t - pi_i());
    } else if (x < -3.1415926535897932) {
        if (x < -4.71238898) t = t + twopi_i();
        else return -cos_maclaurin_small(t + pi_i());
    }
    return cos_maclaurin_small(t);
}

// Certified sin(x) for ANY scalar x in [-2*pi, 4*pi]
inline I sin_pt(double x) {
    I t(x);
    if (x > 3.1415926535897932) {
        if (x > 4.71238898) t = t - twopi_i();
        else return -sin_maclaurin_small(t - pi_i());
    } else if (x < -3.1415926535897932) {
        if (x < -4.71238898) t = t + twopi_i();
        else return -sin_maclaurin_small(t + pi_i());
    }
    return sin_maclaurin_small(t);
}

// Certified cos(I) for interval a in [-pi, 2*pi] using exact critical points 0, pi, 2*pi!
inline I cos_i(const I& a) {
    I c_lo = cos_pt(a.lo);
    I c_hi = cos_pt(a.hi);
    double lo = std::min(c_lo.lo, c_hi.lo);
    double hi = std::max(c_lo.hi, c_hi.hi);
    // Check if any multiple of pi lies inside (or could overlap with) [a.lo, a.hi]
    // Even multiples of pi -> cos = +1; odd multiples -> cos = -1
    I p = pi_i(), tp = twopi_i();
    if (a.lo <= 0.0 && a.hi >= 0.0) hi = 1.0;
    if (a.lo <= tp.hi && a.hi >= tp.lo) hi = 1.0;
    if (a.lo <= -tp.lo && a.hi >= -tp.hi) hi = 1.0;
    if (a.lo <= p.hi && a.hi >= p.lo) lo = -1.0;
    if (a.lo <= -p.lo && a.hi >= -p.hi) lo = -1.0;
    return I(std::max(-1.0, lo), std::min(1.0, hi));
}

// Certified sin(I) for interval a in [-pi, 2*pi] using exact critical points +-pi/2, 3*pi/2!
inline I sin_i(const I& a) {
    I s_lo = sin_pt(a.lo);
    I s_hi = sin_pt(a.hi);
    double lo = std::min(s_lo.lo, s_hi.lo);
    double hi = std::max(s_lo.hi, s_hi.hi);
    I hp = halfpi_i();
    I thp = I(3.0) * hp;
    if (a.lo <= hp.hi && a.hi >= hp.lo) hi = 1.0;
    if (a.lo <= -thp.lo && a.hi >= -thp.hi) hi = 1.0;
    if (a.lo <= -hp.lo && a.hi >= -hp.hi) lo = -1.0;
    if (a.lo <= thp.hi && a.hi >= thp.lo) lo = -1.0;
    return I(std::max(-1.0, lo), std::min(1.0, hi));
}

// Certified g(phi) = cos(phi/2) / (4 sin^2(phi/2)) for phi in (0, 2*pi)!
// CRITICAL MONOTONICITY: g'(phi) < 0 STRICTLY on (0, 2*pi)!
// So g([lo, hi]) = [g_pt(hi).lo, g_pt(lo).hi] — ZERO WRAPPING EFFECT!!
inline I g_pt(double phi) {
    I h = I(0.5) * I(phi);
    I s = sin_i(h);
    I c = cos_i(h);
    return c / (I(4.0) * sq(s));
}

inline I g_i(const I& phi) {
    // Requires 0 < phi.lo <= phi.hi < 2*pi
    return I(g_pt(phi.hi).lo, g_pt(phi.lo).hi);
}

// Certified V0''(phi) = -g'(phi) = (1 + cos^2(phi/2)) / (8 sin^3(phi/2)) for phi in (0, 2*pi)!
// CRITICAL: V0''(phi) is symmetric around pi, strictly decreasing on (0, pi], strictly increasing on [pi, 2*pi)!
inline I vpp_pt(double phi) {
    I h = I(0.5) * I(phi);
    I s = sin_i(h);
    I c = cos_i(h);
    I s3 = sq(s) * s;
    return (I(1.0) + sq(c)) / (I(8.0) * s3);
}

inline I vpp_i(const I& phi) {
    I a = vpp_pt(phi.lo);
    I b = vpp_pt(phi.hi);
    double lo = std::min(a.lo, b.lo);
    double hi = std::max(a.hi, b.hi);
    I p = pi_i();
    if (phi.lo <= p.hi && phi.hi >= p.lo) {
        lo = std::min(lo, 0.125); // exact minimum V0''(pi) = 1/8!
    }
    return I(lo, hi);
}

// Fast certified sin/cos for scalar x in [0, pi/2 + 0.01] via degree-22/23 Maclaurin!
// Tail bound: (pi/2 + 0.01)^24 / 24! < 9.6e-20 < 1e-18, (pi/2 + 0.01)^25 / 25! < 6.1e-21 < 1e-18.
inline void sincos_q1(const I& t, I& s_out, I& c_out) {
    if (!(t.lo >= -0.01 && t.hi <= 1.58)) std::abort();
    I x2 = sq(t);
    I sc(1.0), cc(1.0);
    for (int k = 11; k >= 1; --k) {
        sc = I(1.0) - (x2 / I(static_cast<double>((2 * k) * (2 * k + 1)))) * sc;
        cc = I(1.0) - (x2 / I(static_cast<double>((2 * k - 1) * (2 * k)))) * cc;
    }
    I sr = t * sc + I(-1e-18, 1e-18);
    I cr = cc + I(-1e-18, 1e-18);
    s_out = I(std::max(-1.0, sr.lo), std::min(1.0, sr.hi));
    c_out = I(std::max(-1.0, cr.lo), std::min(1.0, cr.hi));
}

// Certified sin(h), cos(h) for scalar h in (0, pi) by folding into [0, pi/2]
inline void sincos_half_pt(double h, I& s_out, I& c_out) {
    if (!(h > 0.0 && h < pi_i().lo)) std::abort();
    if (h <= 1.5707963267948966) {
        sincos_q1(I(h), s_out, c_out);
    } else {
        I t = pi_i() - I(h);
        if (!(t.lo > 0.0)) std::abort();
        I s1, c1;
        sincos_q1(t, s1, c1);
        s_out = s1;
        c_out = -c1;
    }
}

// FUSED certified evaluation of f(phi) = g(phi) - sin(phi) and optionally f'(phi) = -vpp(phi) - cos(phi)
// for interval phi in (0, 2*pi)! Computes sin/cos(phi/2) ONLY ONCE at the two endpoints!
inline void eval_f_fp_iv(const I& phi, I& f_out, I* fp_out) {
    I s_lo, c_lo, s_hi, c_hi;
    sincos_half_pt(0.5 * phi.lo, s_lo, c_lo);
    sincos_half_pt(0.5 * phi.hi, s_hi, c_hi);

    // g(phi) = c / (4 s^2), strictly DECREASING on (0, 2*pi):
    I g_at_lo = c_lo / (I(4.0) * sq(s_lo));
    I g_at_hi = c_hi / (I(4.0) * sq(s_hi));
    I g_iv(g_at_hi.lo, g_at_lo.hi);

    // sin(phi) = 2 * s * c, critical points at phi = pi/2 (+1) and 3*pi/2 (-1)
    I sin_at_lo = I(2.0) * s_lo * c_lo;
    I sin_at_hi = I(2.0) * s_hi * c_hi;
    double sin_lo = std::min(sin_at_lo.lo, sin_at_hi.lo);
    double sin_hi = std::max(sin_at_lo.hi, sin_at_hi.hi);
    I hp = halfpi_i();
    I thp = I(3.0) * hp;
    if (phi.lo <= hp.hi && phi.hi >= hp.lo) sin_hi = 1.0;
    if (phi.lo <= thp.hi && phi.hi >= thp.lo) sin_lo = -1.0;
    I sin_iv(std::max(-1.0, sin_lo), std::min(1.0, sin_hi));

    f_out = g_iv - sin_iv;

    if (fp_out) {
        // vpp(phi) = (1 + c^2) / (8 s^3), min = 1/8 at pi
        I v_at_lo = (I(1.0) + sq(c_lo)) / (I(8.0) * sq(s_lo) * s_lo);
        I v_at_hi = (I(1.0) + sq(c_hi)) / (I(8.0) * sq(s_hi) * s_hi);
        double v_lo = std::min(v_at_lo.lo, v_at_hi.lo);
        double v_hi = std::max(v_at_lo.hi, v_at_hi.hi);
        I p = pi_i();
        if (phi.lo <= p.hi && phi.hi >= p.lo) v_lo = std::min(v_lo, 0.125);
        I vpp_iv(v_lo, v_hi);

        // cos(phi) = 1 - 2*s^2, min = -1 at pi (max at 0, 2*pi which are outside (0, 2*pi))
        I cos_at_lo = I(1.0) - I(2.0) * sq(s_lo);
        I cos_at_hi = I(1.0) - I(2.0) * sq(s_hi);
        double cos_lo = std::min(cos_at_lo.lo, cos_at_hi.lo);
        double cos_hi = std::max(cos_at_lo.hi, cos_at_hi.hi);
        if (phi.lo <= p.hi && phi.hi >= p.lo) cos_lo = -1.0;
        I cos_iv(std::max(-1.0, cos_lo), std::min(1.0, cos_hi));

        *fp_out = -vpp_iv - cos_iv;
    }
}

// FUSED certified evaluation of g(phi) and optionally vpp(phi) = -g'(phi) for phi in (0, 2*pi)!
inline void eval_g_vpp_iv(const I& phi, I& g_out, I* vpp_out) {
    I s_lo, c_lo, s_hi, c_hi;
    sincos_half_pt(0.5 * phi.lo, s_lo, c_lo);
    sincos_half_pt(0.5 * phi.hi, s_hi, c_hi);

    I g_at_lo = c_lo / (I(4.0) * sq(s_lo));
    I g_at_hi = c_hi / (I(4.0) * sq(s_hi));
    g_out = I(g_at_hi.lo, g_at_lo.hi);

    if (vpp_out) {
        I v_at_lo = (I(1.0) + sq(c_lo)) / (I(8.0) * sq(s_lo) * s_lo);
        I v_at_hi = (I(1.0) + sq(c_hi)) / (I(8.0) * sq(s_hi) * s_hi);
        double v_lo = std::min(v_at_lo.lo, v_at_hi.lo);
        double v_hi = std::max(v_at_lo.hi, v_at_hi.hi);
        I p = pi_i();
        if (phi.lo <= p.hi && phi.hi >= p.lo) v_lo = std::min(v_lo, 0.125);
        *vpp_out = I(v_lo, v_hi);
    }
}

inline bool self_test() {
    init_round_up();
    double eps = 1e-17;
    if (!(add_dn(1.0, eps) == 1.0 && add_up(1.0, eps) > 1.0)) return false;
    if (!(sub_dn(1.0, eps) < 1.0 && sub_up(1.0, eps) == 1.0)) return false;
    I s = sin_pt(3.14159265358979323846 / 6.0); // 0.5
    if (!(s.lo <= 0.5 && s.hi >= 0.5 && s.wid() < 1e-14)) return false;
    I c = cos_pt(3.14159265358979323846 / 3.0); // 0.5
    if (!(c.lo <= 0.5 && c.hi >= 0.5 && c.wid() < 1e-14)) return false;
    // Check g(pi/3) = sqrt(3)/2 = 0.8660254037844386...
    I g60 = g_i(pi_i() / I(3.0));
    double sq3_2 = 0.86602540378443864676;
    if (!(g60.lo <= sq3_2 && g60.hi >= sq3_2 && g60.wid() < 1e-13)) return false;
    // Check vpp(pi/3) = (1 + 3/4) / (8 * 1/8) = 7/4 = 1.75
    I v60 = vpp_i(pi_i() / I(3.0));
    if (!(v60.lo <= 1.75 && v60.hi >= 1.75 && v60.wid() < 1e-13)) return false;
    return true;
}

} // namespace iv
