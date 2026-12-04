#pragma once
/*
 * shared/interval.hpp
 *
 * Strict IEEE-754 outward-rounded interval arithmetic using hardware FE_UPWARD mode
 * with zero-cost x86_64 compiler optimization barriers (extended from four-body-proof/interval.hpp).
 *
 * Compile with: g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp
 *
 * ZERO trust in libm transcendental rounding:
 *   - sqrt(x) certified via IEEE-754 mul_up/mul_dn in FE_UPWARD mode
 *   - sin(t), cos(t) certified via exact degree-31/30 Maclaurin polynomials on [0, pi]
 *     with proven tail remainder < 1e-18 and exact range reduction + critical point checks!
 */

#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <limits>

namespace iv {

// Zero-instruction compiler barrier on x86_64 SSE register: prevents GCC from folding -(-x) or reassociating
inline double barrier(double x) {
    asm volatile("" : "+x"(x));
    return x;
}

inline void init_round_up() {
    if (std::fesetround(FE_UPWARD) != 0 || std::fegetround() != FE_UPWARD) {
        std::cerr << "FATAL: fesetround(FE_UPWARD) failed!\n";
        std::abort();
    }
    double eps = 1e-17;
    double dn = -barrier(barrier(-1.0) + barrier(-eps));
    double up = barrier(barrier(1.0) + barrier(eps));
    if (!(dn == 1.0 && up > 1.0)) {
        std::cerr << "FATAL: hardware FE_UPWARD verification failed on thread!\n";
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

// Certified sqrt bounds using only IEEE-754 mul_up/mul_dn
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
};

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
    if (!(a.hi >= 0.0) || std::isnan(a.lo) || std::isnan(a.hi)) {
        std::cerr << "FATAL: sqrt_i called on negative/NaN interval!\n";
        std::abort();
    }
    double l = (a.lo > 0.0) ? sqrt_dn(a.lo) : 0.0;
    double h = (a.hi > 0.0) ? sqrt_up(a.hi) : 0.0;
    return I(l, h);
}

inline I abs_i(const I& a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return -a;
    return I(0.0, std::max(-a.lo, a.hi));
}

inline I hull(const I& a, const I& b) { return I(std::min(a.lo, b.lo), std::max(a.hi, b.hi)); }

// Certified pi enclosures (exact adjacent IEEE-754 binary64 hex floats bracketing pi, 2*pi, pi/2)
inline I pi_i()     { return I(0x1.921fb54442d18p+1, 0x1.921fb54442d19p+1); }
inline I twopi_i()  { return I(0x1.921fb54442d18p+2, 0x1.921fb54442d19p+2); }
inline I halfpi_i() { return I(0x1.921fb54442d18p+0, 0x1.921fb54442d19p+0); }

// Certified cos(t) for |t| <= pi via degree-30 Maclaurin polynomial!
// Tail bound: pi^32 / 32! < 3.1e-20 < 1e-18.
inline I cos_maclaurin_pi(const I& t) {
    I x2 = sq(t);
    I acc(1.0);
    for (int k = 15; k >= 1; --k) {
        double denom = static_cast<double>((2 * k - 1) * (2 * k));
        acc = I(1.0) - (x2 / I(denom)) * acc;
    }
    I res = acc + I(-1e-18, 1e-18);
    return I(std::max(-1.0, res.lo), std::min(1.0, res.hi));
}

// Certified sin(t) for |t| <= pi via degree-31 Maclaurin polynomial!
// Tail bound: pi^33 / 33! < 3.0e-21 < 1e-18.
inline I sin_maclaurin_pi(const I& t) {
    I x2 = sq(t);
    I acc(1.0);
    for (int k = 15; k >= 1; --k) {
        double denom = static_cast<double>((2 * k) * (2 * k + 1));
        acc = I(1.0) - (x2 / I(denom)) * acc;
    }
    I res = t * acc + I(-1e-18, 1e-18);
    return I(std::max(-1.0, res.lo), std::min(1.0, res.hi));
}

// Certified point cos(x) for ANY real double x (reduces modulo 2*pi into [-pi, pi])
inline I cos_pt(double x) {
    if (!std::isfinite(x)) return I(-1.0, 1.0);
    const I tp = twopi_i();
    double k = std::round(x / 6.283185307179586476925);
    I r = I(x) - I(k) * tp; // strictly contains x - 2*pi*k, |r| <= pi + 1e-12
    if (!(std::max(-r.lo, r.hi) <= 3.15)) return I(-1.0, 1.0);
    return cos_maclaurin_pi(r);
}

// Certified point sin(x) for ANY real double x (reduces modulo 2*pi into [-pi, pi])
inline I sin_pt(double x) {
    if (!std::isfinite(x)) return I(-1.0, 1.0);
    const I tp = twopi_i();
    double k = std::round(x / 6.283185307179586476925);
    I r = I(x) - I(k) * tp;
    if (!(std::max(-r.lo, r.hi) <= 3.15)) return I(-1.0, 1.0);
    return sin_maclaurin_pi(r);
}

// Certified interval cos(a) for ANY interval a = [a.lo, a.hi]
inline I cos_i(const I& a) {
    if (!std::isfinite(a.lo) || !std::isfinite(a.hi) || !(a.lo <= a.hi)) return I(-1.0, 1.0);
    const I tp = twopi_i();
    if (a.wid() >= tp.lo) return I(-1.0, 1.0);
    // Reduce by integer multiple of 2*pi so r.lo is near [0, 2*pi), width < 2*pi
    double k0 = std::floor(a.lo / 6.283185307179586476925);
    I r = a - I(k0) * tp;
    const I pi = pi_i();
    // Guarantee all critical points m*pi overlapping r lie inside m in [-2, 4]
    if (!(r.lo >= -2.0 * pi.lo && r.hi <= 4.0 * pi.lo)) return I(-1.0, 1.0);
    I c1 = cos_pt(a.lo);
    I c2 = cos_pt(a.hi);
    double lo = std::min(c1.lo, c2.lo);
    double hi = std::max(c1.hi, c2.hi);
    // Check if r overlaps any critical point m*pi (m in -2..4)
    for (int m = -2; m <= 4; ++m) {
        I crit = I(static_cast<double>(m)) * pi;
        if (r.lo <= crit.hi && r.hi >= crit.lo) {
            if (m % 2 == 0) hi = 1.0;
            else lo = -1.0;
        }
    }
    return I(std::max(-1.0, lo), std::min(1.0, hi));
}

// Certified interval sin(a) for ANY interval a = [a.lo, a.hi]
inline I sin_i(const I& a) {
    return cos_i(a - halfpi_i());
}

// Self-test strict hardware directed rounding and trig enclosures!
inline bool self_test_rounding() {
    init_round_up();
    double eps = 1e-17;
    if (!(add_dn(1.0, eps) == 1.0 && add_up(1.0, eps) > 1.0)) return false;
    if (!(sub_dn(1.0, eps) < 1.0 && sub_up(1.0, eps) == 1.0)) return false;
    double dlo = div_dn(1.0, 3.0), dhi = div_up(1.0, 3.0);
    if (!(dlo < dhi && mul_up(dlo, 3.0) <= 1.0 && mul_dn(dhi, 3.0) >= 1.0)) return false;
    double s2_lo = sqrt_dn(2.0), s2_hi = sqrt_up(2.0);
    if (!(s2_lo < s2_hi && mul_up(s2_lo, s2_lo) <= 2.0 && mul_dn(s2_hi, s2_hi) >= 2.0)) return false;
    // Verify sin(pi/6) = 0.5, cos(pi/3) = 0.5, sin(pi/2) = 1.0, cos(pi) = -1.0
    I sp6 = sin_i(pi_i() / I(6.0));
    I cp3 = cos_i(pi_i() / I(3.0));
    I sp2 = sin_i(halfpi_i());
    I cp  = cos_i(pi_i());
    if (!(sp6.lo <= 0.5 && sp6.hi >= 0.5 && sp6.wid() < 1e-14)) return false;
    if (!(cp3.lo <= 0.5 && cp3.hi >= 0.5 && cp3.wid() < 1e-14)) return false;
    if (!(sp2.lo <= 1.0 && sp2.hi >= 1.0 && sp2.lo > 0.99999999999999)) return false;
    if (!(cp.lo <= -1.0 && cp.hi >= -1.0 && cp.hi < -0.99999999999999)) return false;
    return true;
}

} // namespace iv
