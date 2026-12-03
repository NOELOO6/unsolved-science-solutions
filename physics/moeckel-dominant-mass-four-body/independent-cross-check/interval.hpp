#pragma once
// Strict IEEE-754 outward-rounded interval arithmetic using FE_UPWARD globally
// with negated lower bound: [lo, hi] is stored as (nl = -lo, hi = hi).
// MUST be compiled with: -O2 -frounding-math -fno-fast-math -fno-fma
// and each thread MUST call iv::init_rounding() before any interval operations!

#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <limits>

#pragma STDC FENV_ACCESS ON

namespace iv {

inline void init_rounding() {
    int rc = std::fesetround(FE_UPWARD);
    assert(rc == 0);
    assert(std::fegetround() == FE_UPWARD);
}

// Runtime self-test proving hardware FE_UPWARD directed rounding is genuinely active
// (catches miscompilation without -frounding-math or broken fenv on any thread!)
inline void self_test_rounding() {
    init_rounding();
    volatile double one = 1.0, three = 3.0, neg_one = -1.0;
    double hi = one / three;
    double nl = neg_one / three; // >= -1/3, so lo = -nl <= 1/3
    assert(hi > -nl);            // MUST differ by 1 ULP under true FE_UPWARD!
    assert(hi + nl > 0.0);
    volatile double big = 1.0, tiny = 1e-30;
    assert(big + tiny > big);    // upward rounding MUST bump 1 + 1e-30 strictly above 1!
    assert((-big) + tiny == -big + 0.0 || (-big) + tiny > -big);
}

// Zero-instruction SSE register barrier: prevents GCC from folding -(-x) or reassociating across FE_UPWARD
inline double barrier(double x) {
    asm volatile("" : "+x"(x));
    return x;
}
inline double up_add(double a, double b) { return barrier(barrier(a) + barrier(b)); }
inline double up_mul(double a, double b) { return barrier(barrier(a) * barrier(b)); }
inline double up_div(double a, double b) { return barrier(barrier(a) / barrier(b)); }

struct Iv {
    double nl; // -lo  (so true lo = -nl)
    double up; //  hi

    Iv() : nl(0.0), up(0.0) {}
    explicit Iv(double v) : nl(-v), up(v) {}
    Iv(double lo_val, double hi_val) : nl(-lo_val), up(hi_val) {}

    inline double lo() const { return -nl; }
    inline double hi() const { return up; }
    inline double width() const { return up_add(up, nl); }
    inline double mid() const { return 0.5 * (up - nl); } // approximate midpoint only for splitting
    inline bool empty() const { return (-nl) > up || std::isnan(nl) || std::isnan(up); }
    inline bool contains_zero() const { return nl >= 0.0 && up >= 0.0; }
    inline bool is_finite() const { return std::isfinite(nl) && std::isfinite(up); }
};

inline Iv make_raw(double nl, double up) {
    Iv r; r.nl = nl; r.up = up; return r;
}

inline Iv operator-(const Iv& a) {
    return make_raw(a.up, a.nl);
}

inline Iv operator+(const Iv& a, const Iv& b) {
    return make_raw(up_add(a.nl, b.nl), up_add(a.up, b.up));
}

inline Iv operator-(const Iv& a, const Iv& b) {
    return make_raw(up_add(a.nl, b.up), up_add(a.up, b.nl));
}

inline Iv operator*(const Iv& a, const Iv& b) {
    double a_lo = -a.nl, a_hi = a.up;
    double b_lo = -b.nl, b_hi = b.up;
    // Upper bound of a*b: max of the 4 upward-rounded products
    double h1 = up_mul(a_lo, b_lo);
    double h2 = up_mul(a_lo, b_hi);
    double h3 = up_mul(a_hi, b_lo);
    double h4 = up_mul(a_hi, b_hi);
    double hi = std::max(std::max(h1, h2), std::max(h3, h4));
    // Upper bound of -(a*b) = (-a)*b: max of the 4 upward-rounded products of (-a) and b
    double n1 = up_mul(a.nl, b_lo);
    double n2 = up_mul(a.nl, b_hi);
    double n3 = up_mul(-a_hi, b_lo);
    double n4 = up_mul(-a_hi, b_hi);
    double nl = std::max(std::max(n1, n2), std::max(n3, n4));
    return make_raw(nl, hi);
}

inline Iv sqr(const Iv& a) {
    if (a.nl >= 0.0 && a.up >= 0.0) {
        // contains 0
        double m = std::max(a.nl, a.up);
        return make_raw(0.0, up_mul(m, m));
    } else if (a.nl <= 0.0) {
        // a >= 0: lo = -a.nl >= 0, hi = a.up >= 0
        double lo = -a.nl;
        return make_raw(up_mul(a.nl, lo), up_mul(a.up, a.up));
    } else {
        // a <= 0: up <= 0, -a.up >= 0, a.nl >= -a.up
        return make_raw(up_mul(a.up, -a.up), up_mul(a.nl, a.nl));
    }
}

inline Iv cube_pos(const Iv& a) {
    // Requires a.lo() >= 0
    double lo = -a.nl, hi = a.up;
    // For lo^3 lower bound: (-lo)*lo is >= -lo^2, times lo is >= -lo^3 -> nl!
    double nl = up_mul(up_mul(a.nl, lo), lo);
    double h = up_mul(up_mul(hi, hi), hi);
    return make_raw(nl, h);
}

// Reciprocal of a strictly positive interval (a.lo() > 0)
inline Iv inv_pos(const Iv& a) {
    double lo = -a.nl;
    assert(lo > 0.0);
    // hi >= 1 / lo; nl >= -1 / hi = (-1.0) / a.up
    return make_raw(up_div(-1.0, a.up), up_div(1.0, lo));
}

inline Iv div_pos(const Iv& a, const Iv& b) {
    return a * inv_pos(b);
}

// Self-certifying sqrt for non-negative interval (clamped at 0 if lo < 0)
inline Iv sqrt_nonneg(const Iv& a) {
    double lo_in = std::max(0.0, -a.nl);
    double hi_in = std::max(0.0, a.up);
    double lo = std::sqrt(lo_in);
    while (lo > 0.0 && up_mul(lo, lo) > lo_in) {
        lo = std::nextafter(lo, 0.0);
    }
    double hi = std::sqrt(hi_in);
    while (up_mul(-hi, hi) > -hi_in) {
        hi = std::nextafter(hi, std::numeric_limits<double>::infinity());
    }
    return Iv(lo, hi);
}

// Self-certifying cbrt for strictly positive interval (a.lo() > 0)
inline Iv cbrt_pos(const Iv& a) {
    double lo_in = -a.nl, hi_in = a.up;
    assert(lo_in > 0.0);
    double lo = std::cbrt(lo_in);
    while (lo > 0.0 && up_mul(up_mul(lo, lo), lo) > lo_in) {
        lo = std::nextafter(lo, 0.0);
    }
    double hi = std::cbrt(hi_in);
    while (up_mul(up_mul(-hi, hi), hi) > -hi_in) {
        hi = std::nextafter(hi, std::numeric_limits<double>::infinity());
    }
    return Iv(lo, hi);
}

inline Iv intersect(const Iv& a, const Iv& b) {
    return make_raw(std::min(a.nl, b.nl), std::min(a.up, b.up));
}

inline Iv max_iv(const Iv& a, const Iv& b) {
    return make_raw(std::min(a.nl, b.nl), std::max(a.up, b.up));
}

} // namespace iv
