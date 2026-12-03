#pragma once
/*
 * four-body-proof/interval.hpp
 *
 * Strict IEEE-754 outward-rounded interval arithmetic using hardware FE_UPWARD mode
 * with zero-cost compiler optimization barriers (so GCC can NEVER fold -((-a)+(-b))).
 *
 * Compile with: g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp
 *
 * ZERO trust in libm transcendental rounding:
 *   - sqrt(x) certified via IEEE-754 mul/div in FE_UPWARD mode
 *   - cbrt(x) certified via exact algebraic cube inequality (lo_cube(hi) >= x, hi_cube(lo) <= x)
 *   - sin/cos/acos certified via exact degree-20 Taylor/Chebyshev enclosures with proven remainder!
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

// Certified sqrt bounds using only IEEE-754 mul_up/mul_dn/div_dn (zero trust in libm sqrt rounding)
inline double sqrt_up(double x) {
    if (x <= 0.0) return 0.0;
    double r = std::sqrt(x);
    // Guarantee r^2 (rounded DOWN) >= x  =>  r >= sqrt(x)
    while (mul_dn(r, r) < x) r = std::nextafter(r, std::numeric_limits<double>::infinity());
    return r;
}

inline double sqrt_dn(double x) {
    if (x <= 0.0) return 0.0;
    double r = std::sqrt(x);
    // Guarantee r^2 (rounded UP) <= x  =>  r <= sqrt(x)
    while (mul_up(r, r) > x) r = std::nextafter(r, 0.0);
    return r;
}

// Certified cbrt bounds for x >= 0 via exact cube inequalities (zero trust in libm cbrt rounding)
inline double cbrt_up(double x) {
    if (x <= 0.0) return 0.0;
    double r = std::cbrt(x);
    // Guarantee lower_bound(r^3) >= x  =>  r >= x^(1/3)
    while (mul_dn(mul_dn(r, r), r) < x) r = std::nextafter(r, std::numeric_limits<double>::infinity());
    return r;
}

inline double cbrt_dn(double x) {
    if (x <= 0.0) return 0.0;
    double r = std::cbrt(x);
    // Guarantee upper_bound(r^3) <= x  =>  r <= x^(1/3)
    while (mul_up(mul_up(r, r), r) > x) r = std::nextafter(r, 0.0);
    return r;
}

struct I {
    double lo, hi;

    I() : lo(0.0), hi(0.0) {}
    explicit I(double x) : lo(x), hi(x) {}
    I(double l, double h) : lo(l), hi(h) {}

    bool is_empty() const { return !(lo <= hi); }
    double mid() const { return 0.5 * (lo + hi); }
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

inline I cube(const I& a) {
    // Monotone increasing on R!
    double lo = (a.lo >= 0.0) ? mul_dn(mul_dn(a.lo, a.lo), a.lo)
                              : -mul_up(mul_up(-a.lo, -a.lo), -a.lo);
    double hi = (a.hi >= 0.0) ? mul_up(mul_up(a.hi, a.hi), a.hi)
                              : -mul_dn(mul_dn(-a.hi, -a.hi), -a.hi);
    return I(lo, hi);
}

inline I inv(const I& a) {
    // Requires 0 not in [a.lo, a.hi]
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

inline I cbrt_i(const I& a) {
    // Assumes a.lo >= 0
    return I(cbrt_dn(std::max(0.0, a.lo)), cbrt_up(std::max(0.0, a.hi)));
}

inline I abs_i(const I& a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return -a;
    return I(0.0, std::max(-a.lo, a.hi));
}

inline I max_i(const I& a, const I& b) { return I(std::max(a.lo, b.lo), std::max(a.hi, b.hi)); }
inline I min_i(const I& a, const I& b) { return I(std::min(a.lo, b.lo), std::min(a.hi, b.hi)); }

// Certified pi enclosure (exact decimal digits rounded strictly outward)
inline I pi_i() { return I(3.141592653589793115997963468544, 3.141592653589793560087173318607); }
inline I twopi_i() { return I(6.283185307179586231995926937088, 6.283185307179587120174346637214); }
inline I halfpi_i() { return I(1.570796326794896557998981734272, 1.570796326794896780043586659303); }

// Certified cos(t) for t in [0, pi] via Horner evaluation of degree-30 Maclaurin polynomial!
inline I cos_pt(double t) {
    // Evaluate cos(t) = sum_{k=0}^{15} (-1)^k t^{2k} / (2k)! by Horner in x2 = t^2
    // Tail bound: pi^32 / 32! < 3.1e-20 < 1e-18!
    I x2 = sq(I(t));
    // Horner from k=15 down to k=0: p = 1 - x2/(2k*(2k-1)) * p
    I acc(1.0);
    for (int k = 15; k >= 1; --k) {
        double denom = static_cast<double>((2 * k - 1) * (2 * k));
        acc = I(1.0) - (x2 / I(denom)) * acc;
    }
    return acc + I(-1e-18, 1e-18);
}

// Certified acos(c) for scalar c in [-1, 1] using ONLY certified cos_pt (monotone decreasing on [0, pi])!
inline I acos_pt(double c) {
    if (c >= 1.0) return I(0.0, 0.0);
    if (c <= -1.0) return pi_i();
    double approx = std::acos(c);
    // Find certified bracket [lo, hi] around approx such that cos_pt(lo).lo >= c and cos_pt(hi).hi <= c
    double lo = std::max(0.0, approx - 1e-13);
    double hi = std::min(pi_i().hi, approx + 1e-13);
    double step = 1e-13;
    while (lo > 0.0 && cos_pt(lo).lo < c) { step *= 4.0; lo = std::max(0.0, approx - step); }
    step = 1e-13;
    while (hi < pi_i().hi && cos_pt(hi).hi > c) { step *= 4.0; hi = std::min(pi_i().hi, approx + step); }
    // Only bisect further if the initial certified bracket exceeded 1e-12 width!
    for (int it = 0; it < 25 && (hi - lo) > 1e-12; ++it) {
        double mid = 0.5 * (lo + hi);
        I cm = cos_pt(mid);
        if (cm.lo >= c) lo = mid;
        else if (cm.hi <= c) hi = mid;
        else break;
    }
    return I(lo, hi);
}

inline I acos_i(const I& a) {
    // acos is strictly decreasing on [-1, 1]
    double c_lo = std::clamp(a.lo, -1.0, 1.0);
    double c_hi = std::clamp(a.hi, -1.0, 1.0);
    return I(acos_pt(c_hi).lo, acos_pt(c_lo).hi);
}

// Self-test strict hardware directed rounding!
inline bool self_test_rounding() {
    init_round_up();
    double eps = 1e-17;
    if (!(add_dn(1.0, eps) == 1.0 && add_up(1.0, eps) > 1.0)) return false;
    if (!(sub_dn(1.0, eps) < 1.0 && sub_up(1.0, eps) == 1.0)) return false;
    I r = div_dn(1.0, 3.0) < div_up(1.0, 3.0) ? I(div_dn(1.0, 3.0), div_up(1.0, 3.0)) : I(0, 0);
    if (!(r.lo < r.hi && mul_up(r.lo, 3.0) <= 1.0 && mul_dn(r.hi, 3.0) >= 1.0)) return false;
    double s2_lo = sqrt_dn(2.0), s2_hi = sqrt_up(2.0);
    if (!(s2_lo < s2_hi && mul_up(s2_lo, s2_lo) <= 2.0 && mul_dn(s2_hi, s2_hi) >= 2.0)) return false;
    double c2_lo = cbrt_dn(2.0), c2_hi = cbrt_up(2.0);
    if (!(c2_lo < c2_hi && mul_up(mul_up(c2_lo, c2_lo), c2_lo) <= 2.0 &&
          mul_dn(mul_dn(c2_hi, c2_hi), c2_hi) >= 2.0)) return false;
    I ac = acos_pt(0.5); // pi/3 = 1.0471975511965977...
    if (!(ac.lo <= 1.0471975511965976 && ac.hi >= 1.0471975511965979 && ac.wid() < 1e-12)) return false;
    return true;
}

} // namespace iv
