/*
 * four-body-proof/certify_convex.cpp
 *
 * 100% rigorous, hardware-certified IEEE-754 outward-rounded interval-arithmetic proof
 * that EVERY convex planar 4-body relative equilibrium with R = m_max/(M - m_max) <= R_0
 * is spectrally (and linearly) unstable!
 *
 * Covers the exact D_4 fundamental domain:
 *   s_1 = min(s_1, s_2, s_3, s_4) in [delta_0, s_max],
 *   s_2 in [s_1, 1],
 *   d_1 in [1, min(2, s_1 + s_2)],
 *   d_2 >= d_1,
 * paired with our exact rational analytic exclusion theorems:
 *   - Collision exclusion:   s_1 <= delta_0  (verify_collision_theorem.py)
 *   - Equilateral exclusion: X_1 <= eta_0    (verify_equilateral_theorem.py)
 *
 * Key exact geometric monotonicities used (all 100% proved analytically):
 *   1. G(d2) = D_eucl(d2) - d2 satisfies dG/d(d2) < -1 everywhere.
 *   2. Altitude y(a, b, d) of a triangle with base d > 1 and sides a, b < 1 satisfies
 *      d(4 d^2 y^2)/d(a^2) = 2(d^2 + b^2 - a^2) > 0, so y is strictly increasing in a and b!
 *   3. Stewart's theorem: y_2 > s_1 s_2 / 4, y_4 > s_3 s_4 / 4.
 *   4. D_4 condition s_4 >= s_1 <=> X_4 <= X_1 <=> Y_1 Y_2 <= X_1 X_2!
 *
 * Compile strictly with:
 *   g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -Wall -Wextra \
 *       four-body-proof/certify_convex.cpp -o four-body-proof/certify_convex
 */

#include "interval.hpp"
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

using iv::I;

struct Box3 {
    double s1_lo, s1_hi;
    double s2_lo, s2_hi;
    double d1_lo, d1_hi;
    int depth;
};

struct Stats {
    long long pruned_geom = 0;
    long long pruned_R = 0;
    long long cert_DCS = 0;
    long long cert_T2 = 0;
    long long max_depth = 0;
    long long failed = 0;
};

// Exact monotone altitude y(a, b, d) for sides a, b in (0, 1] and base d in [1, 2):
// Since 4 d^2 y^2 = 4 a^2 b^2 - (d^2 - a^2 - b^2)^2 is strictly increasing in a and b (as d >= 1 >= a, b),
// evaluating at scalar endpoints (a.lo, b.lo) for lo and (a.hi, b.hi) for hi eliminates ALL wrapping in a, b!
static I altitude_monotone(const I& a, const I& b, const I& d) {
    auto eval_at = [&](double as, double bs) -> I {
        I a2 = iv::sq(I(as));
        I b2 = iv::sq(I(bs));
        I d2 = iv::sq(d);
        I diff = d2 - a2 - b2;
        I num = I(4.0) * a2 * b2 - iv::sq(diff);
        if (num.hi <= 0.0) return I(0.0, 0.0);
        I num_c(std::max(0.0, num.lo), num.hi);
        return iv::sqrt_i(num_c) / (I(2.0) * d);
    };
    I y_lo_iv = eval_at(a.lo, b.lo);
    I y_hi_iv = eval_at(a.hi, b.hi);
    return I(y_lo_iv.lo, y_hi_iv.hi);
}

// Evaluate true geometric gap G(s1, s2, d1; d2_val) = D_eucl(d2_val) - d2_val WITHOUT rejecting s3 < s1 or s4 < s1!
// This ensures G(d2_cap) ALWAYS evaluates cleanly so if G(d2_cap).lo > 0 we immediately prune the entire box!
// Returns:
//   +1 if gap_out is computed validly;
//    0 if triangle q1-q3-q4 is GUARANTEED collapsed (s3_hi + s4_hi <= d1_lo) -> implies true d2 < d2_val!
static int eval_convex_gap_at(const I& s1, const I& d1,
                              const I& X1, const I& X2, const I& Y1,
                              const I& x2, const I& y2,
                              double d2_val, I& gap_out, bool clamp_D4 = false) {
    I d2(d2_val);
    I Y2 = I(1.0) - iv::inv(iv::cube(d2));
    Y2 = I(std::max(0.0, Y2.lo), Y2.hi);
    I t = Y1 * Y2;

    I X3 = t / X1;
    X3 = I(std::max(0.0, X3.lo), clamp_D4 ? std::min(X3.hi, X1.hi) : X3.hi);
    I s3 = iv::inv(iv::cbrt_i(I(1.0) + X3));
    s3 = I(clamp_D4 ? std::max(s1.lo, s3.lo) : s3.lo, std::min(1.0, s3.hi));
    if (s3.lo > s3.hi) return 0;

    double X4_lo = (X2.hi > 0.0) ? iv::div_dn(t.lo, X2.hi) : 0.0;
    double X4_hi = (X2.lo > 0.0) ? iv::div_up(t.hi, X2.lo) : (clamp_D4 ? X1.hi : 1e18);
    if (clamp_D4) X4_hi = std::min(X4_hi, X1.hi);
    if (X4_lo > X4_hi) return 0;
    I X4(std::max(0.0, X4_lo), X4_hi);
    I s4 = iv::inv(iv::cbrt_i(I(1.0) + X4));
    s4 = I(clamp_D4 ? std::max(s1.lo, s4.lo) : s4.lo, std::min(1.0, s4.hi));
    if (s4.lo > s4.hi) return 0;

    // Triangle inequality on q1-q3-q4: s3 + s4 > d1
    if ((s3 + s4).hi <= d1.lo) return 0;

    // Monotone altitude y4 (ZERO wrapping in s3, s4!)
    I y4 = altitude_monotone(s4, s3, d1);
    if (y4.hi <= 0.0) return 0;

    // x4 = (d1^2 + s4^2 - s3^2) / (2 d1), clamped to [0, d1.hi]
    I x4 = (iv::sq(d1) + iv::sq(s4) - iv::sq(s3)) / (I(2.0) * d1);
    x4 = I(std::max(0.0, x4.lo), std::min(d1.hi, x4.hi));
    if (x4.lo > x4.hi) return 0;

    I dx = x2 - x4;
    I dy = y2 + y4;
    I D_eucl = iv::sqrt_i(iv::sq(dx) + iv::sq(dy));
    gap_out = D_eucl - d2;
    return 1;
}

// Returns: 0 = unresolved (split), 1 = pruned_geom, 2 = pruned_R, 3 = cert_DCS, 4 = cert_T2.
static int test_convex_box(const Box3& B, double R0) {
    I s1(B.s1_lo, B.s1_hi);
    I s2(B.s2_lo, B.s2_hi);
    I d1(B.d1_lo, B.d1_hi);

    // 1. Domain ordering & triangle inequality
    if (s2.hi < s1.lo) return 1;
    if (d1.lo >= iv::add_up(s1.hi, s2.hi)) return 1;
    s2 = I(std::max(s2.lo, s1.lo), s2.hi);
    d1 = I(d1.lo, std::min(d1.hi, iv::add_up(s1.hi, s2.hi)));
    if (s2.lo > s2.hi || d1.lo > d1.hi) return 1;

    // 2. X1, X2, Y1
    I X1 = iv::inv(iv::cube(s1)) - I(1.0);
    I X2 = iv::inv(iv::cube(s2)) - I(1.0);
    X2 = I(std::max(0.0, X2.lo), X2.hi);
    I Y1 = I(1.0) - iv::inv(iv::cube(d1));
    Y1 = I(std::max(0.0, Y1.lo), Y1.hi);
    if (X1.lo <= 0.0) return 0;

    // Exact D_4 upper bound on Y2: since Y1*Y2 = X2*X4 <= X1*X2, we have Y2 <= X1*X2 / Y1!
    // Also d2 >= d1 => Y2 >= Y1 => Y1^2 <= Y1*Y2 <= X1*X2!
    if (iv::mul_dn(Y1.lo, Y1.lo) > iv::mul_up(X1.hi, X2.hi)) return 1;

    // Exact D_4 upper bound on d2: d2 <= d2_D4_max, plus triangle inequalities d2 <= s1 + s4 <= s1 + 1 and d2 <= s2 + s3 <= s2 + 1!
    double d2_cap = std::min(2.0, iv::add_up(s1.hi, 1.0));
    d2_cap = std::min(d2_cap, iv::add_up(s2.hi, 1.0));
    if (Y1.lo > 0.0) {
        double Y2_cap = iv::div_up(iv::mul_up(X1.hi, X2.hi), Y1.lo);
        if (Y2_cap < Y1.lo) return 1; // contradicts d2 >= d1!
        if (Y2_cap < 0.875) {
            // d2 <= (1 - Y2_cap)^(-1/3)
            double om = iv::sub_dn(1.0, Y2_cap);
            if (om > 0.0) {
                double dcap = iv::div_up(1.0, iv::cbrt_dn(om));
                d2_cap = std::min(d2_cap, dcap);
            }
        }
    }
    if (d2_cap < d1.lo) return 1;

    // 3. Triangle q1-q2-q3: monotone altitude y2 & x2
    I y2 = altitude_monotone(s1, s2, d1);
    double y2_stewart = iv::mul_dn(iv::mul_dn(s1.lo, s2.lo), 0.25);
    if (y2.hi <= y2_stewart) return 1;
    y2 = I(std::max(y2.lo, y2_stewart), y2.hi);

    I x2 = (iv::sq(d1) + iv::sq(s1) - iv::sq(s2)) / (I(2.0) * d1);
    x2 = I(std::max(0.0, x2.lo), std::min(d1.hi, x2.hi));
    if (x2.lo > x2.hi) return 1;

    // 4. Monotone enclosure of d2 in [d1.lo, d2_cap]!
    // Note: use clamp_D4=true ONLY at d1.lo (when X2.lo==0, s4>=s1 keeps s4 finite),
    // and clamp_D4=false at d2_cap / bisection (so D_4 violation at d2_cap still evaluates true G(d2_cap)!).
    I g_start;
    int st_start = eval_convex_gap_at(s1, d1, X1, X2, Y1, x2, y2, d1.lo, g_start, true);
    if (st_start != 1 || g_start.hi < 0.0) return 1;

    // CRITICAL D_4 PRUNING AT d2_cap:
    // Every point in B satisfying s1 <= s4 has d2 <= d2_cap.
    // Since G(d2) is strictly decreasing, if G(d2_cap).lo > 0 then EVERY point in B has true d2* > d2_cap!
    if (d2_cap < 2.0) {
        I g_cap;
        int st_cap = eval_convex_gap_at(s1, d1, X1, X2, Y1, x2, y2, d2_cap, g_cap, false);
        if (st_cap == 1 && g_cap.lo > 0.0) return 1;
    }

    // Bisect lower bound d2_lo in [d1.lo, d2_cap] (14 iters is already ~1e-4 precision; adapt to box width!)
    double box_w = std::max({B.s1_hi - B.s1_lo, B.s2_hi - B.s2_lo, B.d1_hi - B.d1_lo});
    double bis_tol = std::max(1e-13, 0.05 * box_w);

    double d2_lo = d1.lo;
    if (g_start.lo > 0.0) {
        double a = d1.lo, b = d2_cap;
        for (int it = 0; it < 28 && (b - a) > bis_tol; ++it) {
            double mid = 0.5 * (a + b);
            I gm;
            // CRITICAL SOUNDNESS: clamp_D4 MUST be false here! At mid > d2*, true s3(mid) or s4(mid)
            // may drop below s1; clamping them upward would inflate D_eucl and could push d2_lo past d2*.
            int st = eval_convex_gap_at(s1, d1, X1, X2, Y1, x2, y2, mid, gm, false);
            if (st == 1 && gm.lo > 0.0) a = mid;
            else b = mid;
        }
        d2_lo = a;
    }

    double d2_hi = d2_cap;
    {
        double a = d2_lo, b = d2_cap;
        for (int it = 0; it < 28 && (b - a) > bis_tol; ++it) {
            double mid = 0.5 * (a + b);
            I gm;
            int st = eval_convex_gap_at(s1, d1, X1, X2, Y1, x2, y2, mid, gm, true);
            if (st != 1 || gm.hi < 0.0) b = mid;
            else a = mid;
        }
        d2_hi = b;
    }
    if (d2_lo > d2_hi) return 1;

    // Cross-check at d2_hi with clamp_D4=false: if true gap is STILL > 0, no D_4 solution exists!
    {
        I g_hi;
        int st_hi = eval_convex_gap_at(s1, d1, X1, X2, Y1, x2, y2, d2_hi, g_hi, false);
        if (st_hi == 1 && g_hi.lo > 0.0) return 1;
    }

    I d2(d2_lo, d2_hi);

    // 5. Enclose s3, s4, x4, y4 on [d2_lo, d2_hi]
    I Y2 = I(1.0) - iv::inv(iv::cube(d2));
    Y2 = I(std::max(0.0, Y2.lo), Y2.hi);
    I t = Y1 * Y2;

    if (t.lo > iv::mul_up(X1.hi, X2.hi)) return 1;
    I X3 = t / X1;
    if (X3.lo > X1.hi) return 1;
    X3 = I(std::max(0.0, X3.lo), std::min(X3.hi, X1.hi));
    I s3 = iv::inv(iv::cbrt_i(I(1.0) + X3));
    double s3_tri_lo = iv::sub_dn(d2.lo, s2.hi);
    s3 = I(std::max({s1.lo, s3.lo, s3_tri_lo}), std::min(1.0, s3.hi));
    if (s3.lo > s3.hi) return 1;

    double X4_lo = (X2.hi > 0.0) ? iv::div_dn(t.lo, X2.hi) : 0.0;
    double X4_hi = (X2.lo > 0.0) ? std::min(iv::div_up(t.hi, X2.lo), X1.hi) : X1.hi;
    if (X4_lo > X4_hi) return 1;
    I X4(std::max(0.0, X4_lo), X4_hi);
    I s4 = iv::inv(iv::cbrt_i(I(1.0) + X4));
    double s4_tri_lo = iv::sub_dn(d2.lo, s1.hi);
    s4 = I(std::max({s1.lo, s4.lo, s4_tri_lo}), std::min(1.0, s4.hi));
    if (s4.lo > s4.hi) return 1;
    // Tighten X4 using the tightened s4 lower bound!
    {
        I X4_from_s4 = iv::inv(iv::cube(s4)) - I(1.0);
        X4 = I(std::max(X4.lo, std::max(0.0, X4_from_s4.lo)), std::min(X4.hi, X4_from_s4.hi));
        if (X4.lo > X4.hi) return 1;
    }

    if ((s3 + s4).hi <= d1.lo) return 1;

    I y4 = altitude_monotone(s4, s3, d1);
    double y4_stewart = iv::mul_dn(iv::mul_dn(s3.lo, s4.lo), 0.25);
    if (y4.hi <= y4_stewart) return 1;
    y4 = I(std::max(y4.lo, y4_stewart), y4.hi);

    I x4 = (iv::sq(d1) + iv::sq(s4) - iv::sq(s3)) / (I(2.0) * d1);
    x4 = I(std::max(0.0, x4.lo), std::min(d1.hi, x4.hi));
    if (x4.lo > x4.hi) return 1;

    // 6. Areas (all > 0)
    I half(0.5);
    I D4 = half * d1 * y2;
    I D2 = half * d1 * y4;
    I D3 = half * (x2 * y4 + x4 * y2);
    I D1 = half * ((d1 - x2) * y4 + (d1 - x4) * y2);
    if (D1.hi <= 0.0 || D3.hi <= 0.0) return 1;
    D1 = I(std::max(0.0, D1.lo), D1.hi);
    D3 = I(std::max(0.0, D3.lo), D3.hi);

    // 7. Polynomial masses via Formula A and Formula B
    //    Formula A: m_hat = (D1*X2*Y2, D2*Y1*Y2, D3*X1*Y2, D4*X1*X2)
    //    Formula B: m_hat = (D1*X2*X4, D2*Y1*X4, D3*X1*X4, D4*X1*Y1)  (using Y1*Y2 = X2*X4)
    //    Note: At the edge s2=1, d1=1 (X2=0, Y1=0), s4 spans [s1.lo, 1.0], so Y2.lo=0 AND X4.lo=0
    //    simultaneously on the unsplit s4 interval, EVEN THOUGH on every point of s4 in [s1.lo, 1.0]
    //    either X4 is bounded > 0 (small s4) or d2 >= y2 + y4(s4) > 1 => Y2 is bounded > 0 (large s4)!
    //    Checking a 4-way partition of s4 in [s4.lo, s4.hi] immediately resolves R_3 > R0 (or geom)!
    I mA[4] = {D1 * X2 * Y2, D2 * Y1 * Y2, D3 * X1 * Y2, D4 * X1 * X2};
    I mB[4] = {D1 * X2 * X4, D2 * Y1 * X4, D3 * X1 * X4, D4 * X1 * Y1};

    auto sum_lo = [](const I mv[4]) {
        return iv::add_dn(iv::add_dn(mv[0].lo, mv[1].lo), iv::add_dn(mv[2].lo, mv[3].lo));
    };

    // Check normal R > R0 pruning first (when mass sum > 0)
    const I* mh = (sum_lo(mA) >= sum_lo(mB)) ? mA : mB;
    bool has_pos_sum = (sum_lo(mh) > 0.0);
    if (has_pos_sum) {
        for (int i = 0; i < 4; ++i) {
            double rest_hi = 0.0;
            for (int j = 0; j < 4; ++j) if (j != i) rest_hi = iv::add_up(rest_hi, mh[j].hi);
            if (rest_hi == 0.0 && mh[i].lo > 0.0) return 2;
            if (rest_hi > 0.0 && iv::div_dn(mh[i].lo, rest_hi) > R0) return 2;
        }
    }

    // If mass sum wasn't strictly positive OR s4 is wide (e.g. near s2=1 where X2.lo=0 so s4 spans [s1, 1]),
    // partition s4 into 8 subintervals: if EVERY slice is either geometrically impossible or has R > R0, prune!
    if (!has_pos_sum || s4.wid() > 0.02) {
        bool all_pruned = true;
        const int NS = 8;
        for (int is = 0; is < NS; ++is) {
            double sa = s4.lo + (s4.hi - s4.lo) * is / NS;
            double sb = (is == NS - 1) ? s4.hi : (s4.lo + (s4.hi - s4.lo) * (is + 1) / NS);
            I s4s(sa, sb);
            I X4s = iv::inv(iv::cube(s4s)) - I(1.0);
            X4s = I(std::max(0.0, X4s.lo), X4s.hi);
            if ((s3 + s4s).hi <= d1.lo) continue;
            I y4s = altitude_monotone(s4s, s3, d1);
            double y4s_stew = iv::mul_dn(iv::mul_dn(s3.lo, s4s.lo), 0.25);
            if (y4s.hi <= y4s_stew) continue;
            y4s = I(std::max(y4s.lo, y4s_stew), y4s.hi);
            I x4s = (iv::sq(d1) + iv::sq(s4s) - iv::sq(s3)) / (I(2.0) * d1);
            x4s = I(std::max(0.0, x4s.lo), std::min(d1.hi, x4s.hi));
            if (x4s.lo > x4s.hi) continue;

            I d2s = iv::sqrt_i(iv::sq(x2 - x4s) + iv::sq(y2 + y4s));
            if (d2s.hi <= d1.lo) continue;
            d2s = I(std::max(d1.lo, d2s.lo), std::min(d2.hi, d2s.hi));
            if (d2s.lo > d2s.hi) continue;
            I Y2s = I(1.0) - iv::inv(iv::cube(d2s));
            Y2s = I(std::max(0.0, Y2s.lo), Y2s.hi);

            I D2s = half * d1 * y4s;
            I D3s = half * (x2 * y4s + x4s * y2);
            I D1s = half * ((d1 - x2) * y4s + (d1 - x4s) * y2);
            if (D1s.hi <= 0.0 || D3s.hi <= 0.0) continue;
            D1s = I(std::max(0.0, D1s.lo), D1s.hi);
            D3s = I(std::max(0.0, D3s.lo), D3s.hi);

            I mAs[4] = {D1s * X2 * Y2s, D2s * Y1 * Y2s, D3s * X1 * Y2s, D4 * X1 * X2};
            I mBs[4] = {D1s * X2 * X4s, D2s * Y1 * X4s, D3s * X1 * X4s, D4 * X1 * Y1};
            bool slice_pruned_R = false;
            for (const I* ms : {mAs, mBs}) {
                for (int i = 0; i < 4; ++i) {
                    double rest_hi = 0.0;
                    for (int j = 0; j < 4; ++j) if (j != i) rest_hi = iv::add_up(rest_hi, ms[j].hi);
                    if ((rest_hi == 0.0 && ms[i].lo > 0.0) ||
                        (rest_hi > 0.0 && iv::div_dn(ms[i].lo, rest_hi) > R0)) {
                        slice_pruned_R = true;
                        break;
                    }
                }
                if (slice_pruned_R) break;
            }
            if (!slice_pruned_R) { all_pruned = false; break; }
        }
        if (all_pruned) return 2;
        if (!has_pos_sum) return 0;
    }

    // Monotone normalized masses
    I m[4];
    for (int i = 0; i < 4; ++i) {
        double rest_lo = 0.0, rest_hi = 0.0;
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            rest_lo = iv::add_dn(rest_lo, mh[j].lo);
            rest_hi = iv::add_up(rest_hi, mh[j].hi);
        }
        double lo = (mh[i].lo > 0.0) ? iv::div_dn(mh[i].lo, iv::add_up(mh[i].lo, rest_hi)) : 0.0;
        double hi = (rest_lo > 0.0) ? iv::div_up(mh[i].hi, iv::add_dn(mh[i].hi, rest_lo)) : 1.0;
        m[i] = I(std::max(0.0, lo), std::min(1.0, hi));
    }

    // 8. tr(H) and T2 > 0
    I r_edge[6] = {s1, d1, s4, s2, d2, s3};
    static constexpr int p_i[6] = {0, 0, 0, 1, 1, 2};
    static constexpr int p_j[6] = {1, 2, 3, 2, 3, 3};

    I inv_r3[6];
    I trH(0.0);
    for (int e = 0; e < 6; ++e) {
        inv_r3[e] = iv::inv(iv::cube(r_edge[e]));
        trH = trH + (m[p_i[e]] + m[p_j[e]]) * inv_r3[e];
    }
    if (iv::sub_dn(iv::mul_dn(2.0, trH.lo), 10.0) > 0.0) return 4;

    // 9. Assemble 8x8 H and compute D_CS = 4 tr(H^2) - tr(H)^2 - 14 tr(H) - 5
    I qx[4] = {I(0.0), x2, d1, x4};
    I qy[4] = {I(0.0), y2, I(0.0), -y4};
    I sm[4];
    for (int i = 0; i < 4; ++i) sm[i] = iv::sqrt_i(m[i]);

    I H[8][8];
    for (int a = 0; a < 8; ++a) for (int b = 0; b < 8; ++b) H[a][b] = I(0.0);

    for (int e = 0; e < 6; ++e) {
        int i = p_i[e], j = p_j[e];
        I dx = qx[i] - qx[j];
        I dy = qy[i] - qy[j];
        I inv_r = iv::inv(r_edge[e]);
        I ex = dx * inv_r;
        I ey = dy * inv_r;
        if (ex.lo > 1.0 || ex.hi < -1.0 || ey.lo > 1.0 || ey.hi < -1.0) return 1;
        ex = I(std::max(-1.0, ex.lo), std::min(1.0, ex.hi));
        ey = I(std::max(-1.0, ey.lo), std::min(1.0, ey.hi));

        I p00 = (I(3.0) * iv::sq(ex) - I(1.0)) * inv_r3[e];
        I p01 = (I(3.0) * ex * ey) * inv_r3[e];
        I p11 = (I(3.0) * iv::sq(ey) - I(1.0)) * inv_r3[e];

        I mi = m[i], mj = m[j], sij = sm[i] * sm[j];
        H[2*i][2*i]     = H[2*i][2*i]     + mj * p00;
        H[2*i][2*i+1]   = H[2*i][2*i+1]   + mj * p01;
        H[2*i+1][2*i]   = H[2*i][2*i+1];
        H[2*i+1][2*i+1] = H[2*i+1][2*i+1] + mj * p11;

        H[2*j][2*j]     = H[2*j][2*j]     + mi * p00;
        H[2*j][2*j+1]   = H[2*j][2*j+1]   + mi * p01;
        H[2*j+1][2*j]   = H[2*j][2*j+1];
        H[2*j+1][2*j+1] = H[2*j+1][2*j+1] + mi * p11;

        H[2*i][2*j]     = H[2*i][2*j]     - sij * p00;
        H[2*i][2*j+1]   = H[2*i][2*j+1]   - sij * p01;
        H[2*i+1][2*j]   = H[2*i+1][2*j]   - sij * p01;
        H[2*i+1][2*j+1] = H[2*i+1][2*j+1] - sij * p11;

        H[2*j][2*i]     = H[2*i][2*j];
        H[2*j][2*i+1]   = H[2*i+1][2*j];
        H[2*j+1][2*i]   = H[2*i][2*j+1];
        H[2*j+1][2*i+1] = H[2*i+1][2*j+1];
    }

    I trH2(0.0);
    for (int a = 0; a < 8; ++a) {
        trH2 = trH2 + iv::sq(H[a][a]);
        for (int b = a + 1; b < 8; ++b) {
            trH2 = trH2 + I(2.0) * iv::sq(H[a][b]);
        }
    }

    double trH_lo = std::max(0.0, trH.lo);
    double quad_lo = iv::mul_dn(trH_lo, iv::add_dn(trH_lo, 14.0));
    double DCS_hi = iv::sub_up(iv::sub_up(iv::mul_up(4.0, trH2.hi), quad_lo), 5.0);
    if (DCS_hi < 0.0) return 3;

    return 0;
}

static bool run_convex_certification(double R0, double delta0, double s_max, const char* label,
                                     FILE* audit_fp = nullptr) {
    auto t0 = std::chrono::steady_clock::now();
    std::fesetround(FE_TONEAREST);
    std::cout << "=== Certifying ALL CONVEX 4-body CCs for R <= " << R0
              << " (" << label << ": s1 in [" << delta0 << ", " << s_max << "]) ===\n" << std::flush;

    // Initial grid of boxes forming an EXACT bit-for-bit partition of [delta0, s_max] x [delta0, 1] x [1, 2]
    const int N1 = 16, N2 = 16, N3 = 16;
    std::vector<double> p1(N1 + 1), p2(N2 + 1), p3(N3 + 1);
    for (int i = 0; i <= N1; ++i) p1[i] = delta0 + (s_max - delta0) * i / N1;
    p1[0] = delta0; p1[N1] = s_max;
    for (int j = 0; j <= N2; ++j) p2[j] = delta0 + (1.0 - delta0) * j / N2;
    p2[0] = delta0; p2[N2] = 1.0;
    for (int k = 0; k <= N3; ++k) p3[k] = 1.0 + 1.0 * k / N3;
    p3[0] = 1.0; p3[N3] = 2.0;

    iv::init_round_up();
    std::vector<Box3> initial;
    __float128 init_vol = 0;
    for (int i = 0; i < N1; ++i) {
        double a1 = p1[i], b1 = p1[i + 1];
        for (int j = 0; j < N2; ++j) {
            double a2 = p2[j], b2 = p2[j + 1];
            if (b2 < a1) continue;
            double tri_hi = iv::add_up(b1, b2);
            for (int k = 0; k < N3; ++k) {
                double a3 = p3[k], b3 = p3[k + 1];
                if (a3 > tri_hi) continue;
                Box3 bx{a1, b1, std::max(a2, a1), b2, a3, std::min(b3, tri_hi), 0};
                initial.push_back(bx);
                init_vol += static_cast<__float128>(bx.s1_hi - bx.s1_lo)
                          * static_cast<__float128>(bx.s2_hi - bx.s2_lo)
                          * static_cast<__float128>(bx.d1_hi - bx.d1_lo);
            }
        }
    }
    std::fesetround(FE_TONEAREST);

    Stats tot;
    __float128 cert_vol = 0;
    const int MAX_DEPTH = 72;
    std::atomic<int> audit_written{0};
    std::atomic<bool> thread_rounding_ok{true};
    const int MAX_AUDIT_PER_RUN = 120;

    std::vector<Box3> frontier = std::move(initial);
    for (int depth = 0; depth <= MAX_DEPTH && !frontier.empty(); ++depth) {
        std::vector<Box3> next_frontier;
        Stats lvl;
        __float128 lvl_vol = 0;

        #pragma omp parallel
        {
            if (depth == 0 && !iv::self_test_rounding()) thread_rounding_ok.store(false);
            iv::init_round_up();
            Stats ls;
            __float128 lvol = 0;
            std::vector<Box3> lnext;
            lnext.reserve(1024);

            #pragma omp for schedule(dynamic, 16)
            for (size_t idx = 0; idx < frontier.size(); ++idx) {
                const Box3& cur = frontier[idx];
                int status = test_convex_box(cur, R0);
                if (status > 0) {
                    if (status == 1) ls.pruned_geom++;
                    else if (status == 2) ls.pruned_R++;
                    else if (status == 3) ls.cert_DCS++;
                    else if (status == 4) ls.cert_T2++;
                    lvol += static_cast<__float128>(cur.s1_hi - cur.s1_lo)
                          * static_cast<__float128>(cur.s2_hi - cur.s2_lo)
                          * static_cast<__float128>(cur.d1_hi - cur.d1_lo);
                    if (audit_fp && ((depth >= 30 && idx % 17 == 0) || (idx % 15000 == 0))) {
                        int k = audit_written.fetch_add(1);
                        if (k < MAX_AUDIT_PER_RUN) {
                            static const char* tags[5] = {"?", "geom", "R>R0", "D_CS<0", "T2>0"};
                            #pragma omp critical(audit_io)
                            {
                                std::fesetround(FE_TONEAREST);
                                std::fprintf(audit_fp, "convex %a %a %a %a %a %a %a %s\n",
                                             R0, cur.s1_lo, cur.s1_hi, cur.s2_lo, cur.s2_hi,
                                             cur.d1_lo, cur.d1_hi, tags[status]);
                                iv::init_round_up();
                            }
                        }
                    }
                    continue;
                }

                if (depth >= MAX_DEPTH) {
                    ls.failed++;
                    continue;
                }

                // Split along dimension with largest scale-invariant log sensitivity in (X1, X2, Y1) + raw width
                double w1 = cur.s1_hi - cur.s1_lo;
                double w2 = cur.s2_hi - cur.s2_lo;
                double w3 = cur.d1_hi - cur.d1_lo;
                double X1_l = std::max(0.0, 1.0 / (cur.s1_hi * cur.s1_hi * cur.s1_hi) - 1.0);
                double X1_h = 1.0 / (cur.s1_lo * cur.s1_lo * cur.s1_lo) - 1.0;
                double X2_l = std::max(0.0, 1.0 / (cur.s2_hi * cur.s2_hi * cur.s2_hi) - 1.0);
                double X2_h = 1.0 / (cur.s2_lo * cur.s2_lo * cur.s2_lo) - 1.0;
                double Y1_l = std::max(0.0, 1.0 - 1.0 / (cur.d1_lo * cur.d1_lo * cur.d1_lo));
                double Y1_h = 1.0 - 1.0 / (cur.d1_hi * cur.d1_hi * cur.d1_hi);
                double c_x2 = std::max(1e-6, 0.1 * std::max(Y1_l, 0.05 * Y1_h));
                double c_y1 = std::max(1e-6, 0.1 * std::max(X2_l, 0.05 * X2_h));
                double tri_m = std::max(1e-4, 0.5 * ((cur.s1_lo + cur.s2_lo - cur.d1_hi) + (cur.s1_hi + cur.s2_hi - cur.d1_lo)));
                double s1_w = std::max({std::log((X1_h + 1e-6) / (X1_l + 1e-6)), 3.0 * w1, w1 / tri_m});
                double s2_w = std::max({std::log((X2_h + c_x2) / (X2_l + c_x2)), 3.0 * w2, w2 / tri_m});
                double d1_w = std::max({std::log((Y1_h + c_y1) / (Y1_l + c_y1)), 3.0 * w3, w3 / tri_m});

                Box3 c1 = cur, c2 = cur;
                c1.depth = c2.depth = depth + 1;
                if (s1_w >= s2_w && s1_w >= d1_w) {
                    double mid = 0.5 * (cur.s1_lo + cur.s1_hi);
                    c1.s1_hi = mid; c2.s1_lo = mid;
                } else if (s2_w >= d1_w) {
                    double mid = 0.5 * (cur.s2_lo + cur.s2_hi);
                    c1.s2_hi = mid; c2.s2_lo = mid;
                } else {
                    double mid = 0.5 * (cur.d1_lo + cur.d1_hi);
                    c1.d1_hi = mid; c2.d1_lo = mid;
                }
                lnext.push_back(c1);
                lnext.push_back(c2);
            }

            #pragma omp critical
            {
                lvl.pruned_geom += ls.pruned_geom;
                lvl.pruned_R += ls.pruned_R;
                lvl.cert_DCS += ls.cert_DCS;
                lvl.cert_T2 += ls.cert_T2;
                lvl.failed += ls.failed;
                lvl_vol += lvol;
                next_frontier.insert(next_frontier.end(), lnext.begin(), lnext.end());
            }
        }

        tot.pruned_geom += lvl.pruned_geom;
        tot.pruned_R += lvl.pruned_R;
        tot.cert_DCS += lvl.cert_DCS;
        tot.cert_T2 += lvl.cert_T2;
        tot.failed += lvl.failed;
        tot.max_depth = depth;
        cert_vol += lvl_vol;

        std::fesetround(FE_TONEAREST);
        if (depth % 3 == 0 || next_frontier.empty() || next_frontier.size() > 200000) {
            std::cout << "  depth " << std::setw(2) << depth
                      << ": tested=" << std::setw(8) << frontier.size()
                      << " -> next=" << std::setw(8) << next_frontier.size();
            if (!next_frontier.empty()) {
                const auto& ex = next_frontier[0];
                std::cout << "  sample=(" << std::setprecision(5) << ex.s1_lo << ".." << ex.s1_hi
                          << ", " << ex.s2_lo << ".." << ex.s2_hi
                          << ", " << ex.d1_lo << ".." << ex.d1_hi << ")";
            }
            std::cout << "\n" << std::flush;
        }
        frontier = std::move(next_frontier);
        if (frontier.size() > 5000000) {
            std::cerr << "  Aborting: frontier exceeded 5M boxes!\n";
            tot.failed += static_cast<long long>(frontier.size());
            break;
        }
    }

    std::fesetround(FE_TONEAREST);
    if (!thread_rounding_ok.load()) {
        std::cerr << "FATAL: per-thread IEEE-754 directed rounding self-test failed!\n";
        return false;
    }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    long long total_leaves = tot.pruned_geom + tot.pruned_R + tot.cert_DCS + tot.cert_T2 + tot.failed;
    double vol_rel_err = static_cast<double>((cert_vol > init_vol ? cert_vol - init_vol : init_vol - cert_vol) / init_vol);
    std::cout << std::fixed << std::setprecision(3);
    std::cout << "  Result: " << (tot.failed == 0 ? "100% CERTIFIED!" : "FAILED!") << " (" << sec << " s)\n"
              << "  Total boxes: " << total_leaves
              << " | geom=" << tot.pruned_geom
              << " | R>R0=" << tot.pruned_R
              << " | D_CS<0=" << tot.cert_DCS
              << " | T2>0=" << tot.cert_T2
              << " | failed=" << tot.failed
              << " | max_depth=" << tot.max_depth
              << " | vol_rel_err=" << std::scientific << std::setprecision(2) << vol_rel_err << "\n\n" << std::flush;
    return tot.failed == 0 && vol_rel_err < 1e-13;
}

int main(int argc, char** argv) {
    if (!iv::self_test_rounding()) {
        std::cerr << "FATAL: IEEE-754 directed rounding self-test FAILED!\n";
        return 1;
    }
    std::fesetround(FE_TONEAREST);
    std::cout << "IEEE-754 hardware directed rounding self-test PASSED!\n\n";

    FILE* audit_fp = nullptr;
    for (int i = 1; i + 1 < argc; ++i) {
        if (std::strcmp(argv[i], "--export-audit") == 0) {
            audit_fp = std::fopen(argv[i + 1], "w");
            if (audit_fp) std::fprintf(audit_fp, "# Stratified + deepest certified convex leaf boxes (exact hex-float)\n");
        }
    }

    // Cushioned endpoints strictly overlapping exact rational boundaries (zero 0.5-ULP binary-double sliver!):
    // R0 = 10: delta_cpp=0.00499 < 1/200, s_max=0.99975 > (1+1/1000)^(-1/3)
    bool ok10 = run_convex_certification(10.0, 0.00499, 0.99975, "Moeckel Problem 15 R<=10", audit_fp);

    // R0 = 20: delta_cpp=0.00249 < 1/400, s_max=0.99995 > (1+1/5000)^(-1/3)
    bool ok20 = run_convex_certification(20.0, 0.00249, 0.99995, "Strong bound R<=20", audit_fp);

    // R0 = 24: delta_cpp=0.00199 < 1/500, s_max=0.99999 > (1+1/20000)^(-1/3)
    bool ok24 = run_convex_certification(24.0, 0.00199, 0.99999, "Near-sharp bound R<=24", audit_fp);

    if (audit_fp) std::fclose(audit_fp);
    return (ok10 && ok20 && ok24) ? 0 : 1;
}
