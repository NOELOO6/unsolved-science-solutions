// Independent strict IEEE-754 outward-rounded interval certifier for CONVEX n=4!
// Uses:
//   1. Independent interval.hpp (negated-lo FE_UPWARD + self-certifying sqrt/cbrt)
//   2. Sound D_4 fundamental domain (s1 = min(s1,s2,s3,s4), d1 <= d2) with
//      clamp_D4 = FALSE during d2_lo bisection (100% sound!).
//   3. Exact ANGLE-FREE Law-of-Cosines formula for tr(H^2) (zero coordinate-frame wrapping!).
//   4. OpenMP parallel DFS (zero memory overhead) + per-slice progress.
//
// Compile strictly with:
//   g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -std=c++20 \
//       independent_convex_cert.cpp -o independent_convex_cert -lm

#include "interval.hpp"
#include <omp.h>
#include <atomic>
#include <chrono>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <vector>

using namespace iv;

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
    long long failed = 0;
    int max_depth = 0;
};

// Monotone altitude y(a, b, d) for sides a, b in (0, 1] and base d in [1, 2):
// Strictly increasing in a and b because d(4 d^2 y^2)/d(a^2) = 2(d^2 + b^2 - a^2) > 0!
static inline Iv altitude_monotone(const Iv& a, const Iv& b, const Iv& d) {
    auto eval_at = [&](double as, double bs) -> Iv {
        Iv a2 = sqr(Iv(as)), b2 = sqr(Iv(bs)), d2 = sqr(d);
        Iv diff = d2 - a2 - b2;
        Iv num = Iv(4.0) * a2 * b2 - sqr(diff);
        if (num.hi() <= 0.0) return Iv(0.0);
        return div_pos(sqrt_nonneg(num), Iv(2.0) * d);
    };
    return Iv(eval_at(a.lo(), b.lo()).lo(), eval_at(a.hi(), b.hi()).hi());
}

// Gap G(d2) = D_eucl(d2) - d2 (strictly decreasing: dG/d(d2) < -1).
// clamp_D4=true is ONLY sound when evaluating at d2 <= d2* (d1.lo or d2_hi bisection)!
// For d2_lo bisection and d2_cap checks, ALWAYS pass clamp_D4=false!
static inline int eval_gap(const Iv& s1, const Iv& d1,
                           const Iv& X1, const Iv& X2, const Iv& Y1,
                           const Iv& x2, const Iv& y2,
                           double d2_val, Iv& gap_out, bool clamp_D4) {
    Iv one(1.0), d2(d2_val);
    Iv Y2 = intersect(one - inv_pos(cube_pos(d2)), Iv(0.0, 1.0));
    if (Y2.empty()) return 0;
    Iv t = Y1 * Y2;

    Iv X3 = div_pos(t, X1);
    double X3_hi = clamp_D4 ? std::min(X3.hi(), X1.hi()) : X3.hi();
    if (X3.lo() > X3_hi) return 0;
    X3 = Iv(std::max(0.0, X3.lo()), X3_hi);
    Iv s3 = inv_pos(cbrt_pos(one + X3));
    double s3_lo = clamp_D4 ? std::max(s1.lo(), s3.lo()) : s3.lo();
    double s3_hi = std::min(1.0, s3.hi());
    if (s3_lo > s3_hi) return 0;
    s3 = Iv(s3_lo, s3_hi);

    double X4_lo = (X2.hi() > 0.0) ? (-up_div(-t.lo(), X2.hi())) : 0.0;
    double X4_hi = (X2.lo() > 0.0) ? up_div(t.hi(), X2.lo()) : (clamp_D4 ? X1.hi() : 1e18);
    if (clamp_D4) X4_hi = std::min(X4_hi, X1.hi());
    if (X4_lo > X4_hi) return 0;
    Iv X4(std::max(0.0, X4_lo), X4_hi);
    Iv s4 = inv_pos(cbrt_pos(one + X4));
    double s4_lo = clamp_D4 ? std::max(s1.lo(), s4.lo()) : s4.lo();
    double s4_hi = std::min(1.0, s4.hi());
    if (s4_lo > s4_hi) return 0;
    s4 = Iv(s4_lo, s4_hi);

    if ((s3 + s4).hi() <= d1.lo()) return 0;
    Iv y4 = altitude_monotone(s4, s3, d1);
    if (y4.hi() <= 0.0) return 0;

    Iv inv_2d1 = inv_pos(Iv(2.0) * d1);
    Iv x4 = intersect(Iv(0.5) * d1 + (s4 - s3) * (s4 + s3) * inv_2d1, Iv(0.0, d1.hi()));
    if (x4.empty()) return 0;

    Iv D_eucl = sqrt_nonneg(sqr(x2 - x4) + sqr(y2 + y4));
    gap_out = D_eucl - d2;
    return 1;
}

static int test_convex_box(const Box3& B, double R0) {
    Iv one(1.0);
    Iv s1(B.s1_lo, B.s1_hi), s2(B.s2_lo, B.s2_hi), d1(B.d1_lo, B.d1_hi);

    if (s2.hi() < s1.lo()) return 1;
    if (d1.lo() >= up_add(s1.hi(), s2.hi())) return 1;
    s2 = Iv(std::max(s2.lo(), s1.lo()), s2.hi());
    d1 = Iv(d1.lo(), std::min(d1.hi(), up_add(s1.hi(), s2.hi())));
    if (s2.empty() || d1.empty()) return 1;

    // Euler quadrilateral theorem: d1 <= d2 and d1^2 + d2^2 <= s1^2+s2^2+s3^2+s4^2 < s1^2+s2^2+2 => 2 d1^2 < s1^2+s2^2+2
    if ((Iv(2.0) * sqr(d1)).lo() >= (sqr(s1) + sqr(s2) + Iv(2.0)).hi()) return 1;

    Iv X1 = inv_pos(cube_pos(s1)) - one;
    Iv X2 = intersect(inv_pos(cube_pos(s2)) - one, Iv(0.0, 1e300));
    Iv Y1 = intersect(one - inv_pos(cube_pos(d1)), Iv(0.0, 1.0));
    if (X1.lo() <= 0.0) return 0;
    if (sqr(Y1).lo() > (X1 * X2).hi()) return 1;

    // Upper cap on d2 from triangle inequalities, Euler, and D_4 (Y1*Y2 <= X1*X2)
    double d2_cap = std::min({1.732051, up_add(s1.hi(), 1.0), up_add(s2.hi(), 1.0)});
    {
        Iv eul2 = sqr(s1) + sqr(s2) + Iv(2.0) - sqr(d1);
        if (eul2.hi() <= sqr(d1).lo()) return 1;
        d2_cap = std::min(d2_cap, sqrt_nonneg(eul2).hi());
    }
    if (Y1.lo() > 0.0) {
        double Y2_cap = up_div(up_mul(X1.hi(), X2.hi()), Y1.lo());
        if (Y2_cap < Y1.lo()) return 1;
        if (Y2_cap < 0.808) {
            double om_lo = -up_add(Y2_cap, -1.0); // 1 - Y2_cap rounded down
            if (om_lo > 0.0) d2_cap = std::min(d2_cap, inv_pos(cbrt_pos(Iv(om_lo, om_lo))).hi());
        }
    }
    if (d2_cap < d1.lo()) return 1;

    // Monotone y2 + Stewart bound y2 > (3/8)*s1*s2 > s1*s2/4
    Iv y2 = altitude_monotone(s1, s2, d1);
    double y2_stew = (Iv(0.25) * s1 * s2).lo();
    if (y2.hi() <= y2_stew) return 1;
    y2 = Iv(std::max(y2.lo(), y2_stew), y2.hi());

    Iv inv_2d1 = inv_pos(Iv(2.0) * d1);
    Iv x2 = intersect(Iv(0.5) * d1 + (s1 - s2) * (s1 + s2) * inv_2d1, Iv(0.0, d1.hi()));
    if (x2.empty()) return 1;

    // 1. Check feasibility at d1.lo (clamp_D4 = true is 100% sound here since d1 <= d2*)
    Iv g_start;
    if (eval_gap(s1, d1, X1, X2, Y1, x2, y2, d1.lo(), g_start, true) != 1 || g_start.hi() < 0.0) return 1;

    // 2. Check D_4 cap at d2_cap (clamp_D4 = FALSE!)
    if (d2_cap < 2.0) {
        Iv g_cap;
        if (eval_gap(s1, d1, X1, X2, Y1, x2, y2, d2_cap, g_cap, false) == 1 && g_cap.lo() > 0.0) return 1;
    }

    double box_w = std::max({B.s1_hi - B.s1_lo, B.s2_hi - B.s2_lo, B.d1_hi - B.d1_lo});
    double bis_tol = std::max(1e-13, 0.04 * box_w);

    // 3. Bisect d2_lo with clamp_D4 = FALSE (100% SOUND!)
    double d2_lo = d1.lo();
    if (g_start.lo() > 0.0) {
        // Re-check with clamp_D4=false at d1.lo? No: if we want d2_lo, evaluate ONLY with clamp_D4=false!
        double a = d1.lo(), b = d2_cap;
        for (int it = 0; it < 26 && (b - a) > bis_tol; ++it) {
            double mid = 0.5 * (a + b);
            Iv gm;
            if (eval_gap(s1, d1, X1, X2, Y1, x2, y2, mid, gm, false) == 1 && gm.lo() > 0.0) a = mid;
            else b = mid;
        }
        d2_lo = a;
    }

    // 4. Bisect d2_hi with clamp_D4 = TRUE (100% SOUND since mid < d2* => s3(mid) > s3(d2*) >= s1!)
    double d2_hi = d2_cap;
    {
        double a = d2_lo, b = d2_cap;
        for (int it = 0; it < 26 && (b - a) > bis_tol; ++it) {
            double mid = 0.5 * (a + b);
            Iv gm;
            int st = eval_gap(s1, d1, X1, X2, Y1, x2, y2, mid, gm, true);
            if (st != 1 || gm.hi() < 0.0) b = mid;
            else a = mid;
        }
        d2_hi = b;
    }
    if (d2_lo > d2_hi) return 1;

    // Cross-check at d2_hi with clamp_D4 = false
    {
        Iv g_hi;
        if (eval_gap(s1, d1, X1, X2, Y1, x2, y2, d2_hi, g_hi, false) == 1 && g_hi.lo() > 0.0) return 1;
    }

    Iv d2(d2_lo, d2_hi);
    Iv Y2 = intersect(one - inv_pos(cube_pos(d2)), Iv(0.0, 1.0));
    Iv t = Y1 * Y2;
    if (t.lo() > (X1 * X2).hi()) return 1;

    Iv X3 = div_pos(t, X1);
    if (X3.lo() > X1.hi()) return 1;
    X3 = Iv(std::max(0.0, X3.lo()), std::min(X3.hi(), X1.hi()));
    Iv s3 = inv_pos(cbrt_pos(one + X3));
    double s3_tri_lo = -up_add(s2.hi(), -d2.lo()); // d2.lo - s2.hi rounded down
    s3 = Iv(std::max({s1.lo(), s3.lo(), s3_tri_lo}), std::min(1.0, s3.hi()));
    if (s3.empty()) return 1;

    double X4_lo = (X2.hi() > 0.0) ? (-up_div(-t.lo(), X2.hi())) : 0.0;
    double X4_hi = (X2.lo() > 0.0) ? std::min(up_div(t.hi(), X2.lo()), X1.hi()) : X1.hi();
    if (X4_lo > X4_hi) return 1;
    Iv X4(std::max(0.0, X4_lo), X4_hi);
    Iv s4 = inv_pos(cbrt_pos(one + X4));
    double s4_tri_lo = -up_add(s1.hi(), -d2.lo());
    s4 = Iv(std::max({s1.lo(), s4.lo(), s4_tri_lo}), std::min(1.0, s4.hi()));
    if (s4.empty()) return 1;
    {
        Iv X4_f = inv_pos(cube_pos(s4)) - one;
        X4 = intersect(X4, Iv(std::max(0.0, X4_f.lo()), X4_f.hi()));
        if (X4.empty()) return 1;
    }

    if ((s3 + s4).hi() <= d1.lo()) return 1;
    Iv y4 = altitude_monotone(s4, s3, d1);
    double y4_stew = (Iv(0.25) * s3 * s4).lo();
    if (y4.hi() <= y4_stew) return 1;
    y4 = Iv(std::max(y4.lo(), y4_stew), y4.hi());

    Iv x4 = intersect(Iv(0.5) * d1 + (s4 - s3) * (s4 + s3) * inv_2d1, Iv(0.0, d1.hi()));
    if (x4.empty()) return 1;

    Iv half(0.5);
    Iv D4 = half * d1 * y2, D2 = half * d1 * y4;
    Iv D3 = half * (x2 * y4 + x4 * y2);
    Iv D1 = half * ((d1 - x2) * y4 + (d1 - x4) * y2);
    if (D1.hi() <= 0.0 || D3.hi() <= 0.0) return 1;
    D1 = Iv(std::max(0.0, D1.lo()), D1.hi());
    D3 = Iv(std::max(0.0, D3.lo()), D3.hi());

    // Polynomial masses via Formula A and B (divided by X1 to cancel X1 blowup at small s1!)
    Iv inv_X1 = inv_pos(X1);
    Iv mA[4] = {D1 * X2 * inv_X1 * Y2, D2 * Y1 * inv_X1 * Y2, D3 * Y2, D4 * X2};
    Iv mB[4] = {D1 * X2 * inv_X1 * X4, D2 * Y1 * inv_X1 * X4, D3 * X4, D4 * Y1};

    auto sum_lo = [](const Iv mv[4]) { return (mv[0] + mv[1] + mv[2] + mv[3]).lo(); };
    const Iv* mh = (sum_lo(mA) >= sum_lo(mB)) ? mA : mB;
    bool has_pos = (sum_lo(mh) > 0.0);
    if (has_pos) {
        for (int i = 0; i < 4; ++i) {
            Iv rest(0.0);
            for (int j = 0; j < 4; ++j) if (j != i) rest = rest + mh[j];
            if (rest.hi() == 0.0 && mh[i].lo() > 0.0) return 2;
            if (rest.hi() > 0.0 && div_pos(Iv(mh[i].lo()), Iv(rest.hi())).lo() > R0) return 2;
        }
    }

    // 8-slice s4 check near s2=1, d1=1 where X2.lo=0, Y1.lo=0
    if (!has_pos || s4.width() > 0.02) {
        bool all_p = true;
        const int NS = 8;
        double s4_pts[NS + 1];
        for (int is = 0; is <= NS; ++is)
            s4_pts[is] = (is == 0) ? s4.lo() : ((is == NS) ? s4.hi() : (s4.lo() + (s4.hi() - s4.lo()) * is / NS));
        for (int is = 0; is < NS; ++is) {
            double sa = s4_pts[is], sb = s4_pts[is + 1];
            if (sa > sb) continue;
            Iv s4s(sa, sb);
            Iv X4s = intersect(inv_pos(cube_pos(s4s)) - one, Iv(0.0, 1e300));
            if ((s3 + s4s).hi() <= d1.lo()) continue;
            Iv y4s = altitude_monotone(s4s, s3, d1);
            double y4s_st = (Iv(0.25) * s3 * s4s).lo();
            if (y4s.hi() <= y4s_st) continue;
            y4s = Iv(std::max(y4s.lo(), y4s_st), y4s.hi());
            Iv x4s = intersect(Iv(0.5) * d1 + (s4s - s3) * (s4s + s3) * inv_2d1, Iv(0.0, d1.hi()));
            if (x4s.empty()) continue;
            Iv d2s = intersect(sqrt_nonneg(sqr(x2 - x4s) + sqr(y2 + y4s)), Iv(d1.lo(), d2.hi()));
            if (d2s.empty()) continue;
            Iv Y2s = intersect(one - inv_pos(cube_pos(d2s)), Iv(0.0, 1.0));
            Iv D2s = half * d1 * y4s, D3s = half * (x2 * y4s + x4s * y2), D1s = half * ((d1 - x2) * y4s + (d1 - x4s) * y2);
            if (D1s.hi() <= 0.0 || D3s.hi() <= 0.0) continue;
            D1s = Iv(std::max(0.0, D1s.lo()), D1s.hi());
            D3s = Iv(std::max(0.0, D3s.lo()), D3s.hi());
            Iv mAs[4] = {D1s * X2 * inv_X1 * Y2s, D2s * Y1 * inv_X1 * Y2s, D3s * Y2s, D4 * X2};
            Iv mBs[4] = {D1s * X2 * inv_X1 * X4s, D2s * Y1 * inv_X1 * X4s, D3s * X4s, D4 * Y1};
            bool ok_s = false;
            for (const Iv* ms : {mAs, mBs}) {
                for (int i = 0; i < 4; ++i) {
                    Iv rest(0.0);
                    for (int j = 0; j < 4; ++j) if (j != i) rest = rest + ms[j];
                    if ((rest.hi() == 0.0 && ms[i].lo() > 0.0) ||
                        (rest.hi() > 0.0 && div_pos(Iv(ms[i].lo()), Iv(rest.hi())).lo() > R0)) {
                        ok_s = true; break;
                    }
                }
                if (ok_s) break;
            }
            if (!ok_s) { all_p = false; break; }
        }
        if (all_p) return 2;
        if (!has_pos) return 0;
    }

    Iv Msum = mh[0] + mh[1] + mh[2] + mh[3];
    Iv m[4];
    for (int i = 0; i < 4; ++i) {
        Iv rest(0.0);
        for (int j = 0; j < 4; ++j) if (j != i) rest = rest + mh[j];
        m[i] = (mh[i].lo() > 0.0)
             ? intersect(inv_pos(one + div_pos(rest, mh[i])), Iv(0.0, 1.0))
             : intersect(div_pos(mh[i], Msum), Iv(0.0, 1.0));
    }

    // Cancellation-free m0*u01 and m1*u01 (since u01 = s1^-3 = 1 + X1)!
    Iv u_mat[4][4] = {
        {Iv(0.0), one + X1, inv_pos(cube_pos(d1)), inv_pos(cube_pos(s4))},
        {one + X1, Iv(0.0), inv_pos(cube_pos(s2)), inv_pos(cube_pos(d2))},
        {inv_pos(cube_pos(d1)), inv_pos(cube_pos(s2)), Iv(0.0), inv_pos(cube_pos(s3))},
        {inv_pos(cube_pos(s4)), inv_pos(cube_pos(d2)), inv_pos(cube_pos(s3)), Iv(0.0)}
    };
    Iv r_mat[4][4] = {
        {Iv(0.0), s1, d1, s4},
        {s1, Iv(0.0), s2, d2},
        {d1, s2, Iv(0.0), s3},
        {s4, d2, s3, Iv(0.0)}
    };
    Iv r2_mat[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            r2_mat[i][j] = (i == j) ? Iv(0.0) : sqr(r_mat[i][j]);

    // Use cancellation-free (1 + 1/X1) for m0*u01, m1*u01!
    Iv factor_A_or_B = (mh == mA) ? Y2 : X4;
    Iv one_p_invX1 = one + inv_X1;
    Iv m0_u01 = intersect(div_pos(D1 * X2 * factor_A_or_B * one_p_invX1, Msum), m[0] * u_mat[0][1]);
    Iv m1_u01 = intersect(div_pos(D2 * Y1 * factor_A_or_B * one_p_invX1, Msum), m[1] * u_mat[0][1]);

    Iv w[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            if (i == j) w[i][j] = Iv(0.0);
            else if (i == 0 && j == 1) w[i][j] = m1_u01;
            else if (i == 1 && j == 0) w[i][j] = m0_u01;
            else w[i][j] = m[j] * u_mat[i][j];
        }

    Iv trH(0.0);
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (i != j) trH = trH + w[i][j];
    if ((Iv(2.0) * trH - Iv(10.0)).lo() > 0.0) return 4;

    // ANGLE-FREE LAW-OF-COSINES FORMULA FOR tr(H^2) (ZERO COORDINATE-FRAME WRAPPING!)
    Iv trH2(0.0);
    for (int i = 0; i < 4; ++i) {
        int nb[3], nc = 0;
        for (int j = 0; j < 4; ++j) if (j != i) nb[nc++] = j;
        for (int a = 0; a < 3; ++a) trH2 = trH2 + Iv(5.0) * sqr(w[i][nb[a]]);
        for (int a = 0; a < 3; ++a) {
            for (int b_idx = a + 1; b_idx < 3; ++b_idx) {
                int j = nb[a], k = nb[b_idx];
                Iv cos_a = intersect(
                    div_pos(r2_mat[i][j] + r2_mat[i][k] - r2_mat[j][k],
                            Iv(2.0) * r_mat[i][j] * r_mat[i][k]),
                    Iv(-1.0, 1.0));
                Iv cos2a = intersect(Iv(2.0) * sqr(cos_a) - one, Iv(-1.0, 1.0));
                trH2 = trH2 + w[i][j] * w[i][k] * (one + Iv(9.0) * cos2a);
            }
        }
    }
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j)
            trH2 = trH2 + Iv(10.0) * w[j][i] * w[i][j];

    Iv D_CS = Iv(4.0) * trH2 - sqr(trH + Iv(7.0)) + Iv(44.0);
    if (D_CS.hi() < 0.0) return 3;

    return 0;
}

static bool run_convex_dfs(double R0, double delta0, double s_max, const char* label) {
    auto t0 = std::chrono::steady_clock::now();
    std::fesetround(FE_TONEAREST);
    std::cout << "=== INDEPENDENT ANGLE-FREE DFS CONVEX CERTIFIER R <= " << R0
              << " (" << label << ": s1 in [" << delta0 << ", " << s_max << "]) ===\n" << std::flush;

    const int N1 = 16, N2 = 16, N3 = 16;
    double p1[N1 + 1], p2[N2 + 1], p3[N3 + 1];
    for (int i = 0; i <= N1; ++i) p1[i] = (i == 0) ? delta0 : ((i == N1) ? s_max : (delta0 + (s_max - delta0) * i / N1));
    for (int j = 0; j <= N2; ++j) p2[j] = (j == 0) ? delta0 : ((j == N2) ? 1.0   : (delta0 + (1.0 - delta0) * j / N2));
    for (int k = 0; k <= N3; ++k) p3[k] = (k == 0) ? 1.0    : ((k == N3) ? 2.0   : (1.0 + 1.0 * k / N3));

    std::vector<Box3> seeds;
    for (int i = 0; i < N1; ++i) {
        double a1 = p1[i], b1 = p1[i + 1];
        for (int j = 0; j < N2; ++j) {
            double a2 = p2[j], b2 = p2[j + 1];
            if (b2 < a1) continue;
            for (int k = 0; k < N3; ++k) {
                double a3 = p3[k], b3 = p3[k + 1];
                if (a3 > b1 + b2 + 1e-12) continue;
                seeds.push_back({a1, b1, std::max(a2, a1), b2, a3, b3, 0});
            }
        }
    }

    Stats tot;
    __float128 tot_vol = 0, expected_vol = 0;
    for (const auto& s : seeds)
        expected_vol += (__float128)(s.s1_hi - s.s1_lo) * (__float128)(s.s2_hi - s.s2_lo) * (__float128)(s.d1_hi - s.d1_lo);
    const int MAX_DEPTH = 75;

    #pragma omp parallel
    {
        iv::self_test_rounding();
        Stats ls;
        __float128 lvol = 0;
        std::vector<Box3> stack;
        stack.reserve(128);

        #pragma omp for schedule(dynamic, 1)
        for (size_t s = 0; s < seeds.size(); ++s) {
            stack.push_back(seeds[s]);
            while (!stack.empty()) {
                Box3 cur = stack.back();
                stack.pop_back();
                if (cur.depth > ls.max_depth) ls.max_depth = cur.depth;
                int st = test_convex_box(cur, R0);
                if (st != 0) {
                    lvol += (__float128)(cur.s1_hi - cur.s1_lo) * (__float128)(cur.s2_hi - cur.s2_lo) * (__float128)(cur.d1_hi - cur.d1_lo);
                    if (st == 1) ls.pruned_geom++;
                    else if (st == 2) ls.pruned_R++;
                    else if (st == 3) ls.cert_DCS++;
                    else if (st == 4) ls.cert_T2++;
                    continue;
                }
                if (cur.depth >= MAX_DEPTH) { ls.failed++; continue; }

                double w1 = cur.s1_hi - cur.s1_lo, w2 = cur.s2_hi - cur.s2_lo, w3 = cur.d1_hi - cur.d1_lo;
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
                c1.depth = c2.depth = cur.depth + 1;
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
                stack.push_back(c1);
                stack.push_back(c2);
            }
        }
        #pragma omp critical
        {
            tot.pruned_geom += ls.pruned_geom;
            tot.pruned_R += ls.pruned_R;
            tot.cert_DCS += ls.cert_DCS;
            tot.cert_T2 += ls.cert_T2;
            tot.failed += ls.failed;
            tot_vol += lvol;
            if (ls.max_depth > tot.max_depth) tot.max_depth = ls.max_depth;
        }
    }

    std::fesetround(FE_TONEAREST);
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    long long leaves = tot.pruned_geom + tot.pruned_R + tot.cert_DCS + tot.cert_T2 + tot.failed;
    double vol_err = static_cast<double>((tot_vol > expected_vol ? (tot_vol - expected_vol) : (expected_vol - tot_vol)) / expected_vol);
    std::cout << std::fixed << std::setprecision(3)
              << "  RESULT: " << (tot.failed == 0 ? "100% CERTIFIED!" : "FAILED!") << " (" << sec << " s)\n"
              << "  Leaves=" << leaves << " | geom=" << tot.pruned_geom << " | R>R0=" << tot.pruned_R
              << " | D_CS<0=" << tot.cert_DCS << " | T2>0=" << tot.cert_T2
              << " | failed=" << tot.failed << " | max_depth=" << tot.max_depth
              << " | vol_rel_err=" << std::scientific << std::setprecision(2) << vol_err << "\n\n" << std::flush;
    return tot.failed == 0;
}

int main() {
    bool ok10 = run_convex_dfs(10.0, 0.004999, 0.99975, "Moeckel Problem 15 R<=10");
    bool ok20 = run_convex_dfs(20.0, 0.002499, 0.99995, "Strong bound R<=20");
    bool ok24 = run_convex_dfs(24.0, 0.001999, 0.99999, "Near-Routh bound R<=24");
    return (ok10 && ok20 && ok24) ? 0 : 1;
}
