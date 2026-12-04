/*
 * analytic-bound/certify_partA_interval.cpp
 *
 * ============================================================================
 * STRICT IEEE-754 FE_UPWARD INTERVAL PROOF CERTIFIER: PART A, N = 13 .. 79
 * Albouy-Cabral-Santos Problem 14 (Zero Symmetry Assumption)
 * ============================================================================
 * Compile strictly with:
 *   g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
 *       analytic-bound/certify_partA_interval.cpp -o analytic-bound/certify_partA_interval
 *
 * For EVERY integer N in [N_start, N_end] (default 13..79), rigorously proves
 * that NO non-regular limiting central configuration exists on S^1 by covering
 * the ENTIRE continuous parameter space (t, M) in (0, 1] x (0, pi] with ZERO
 * gaps and ZERO 0/0 singularities:
 *   - Region A: 0 < M <= M0(N), ALL t in (0, 1] -> certified by exact per-lag
 *               Parseval Hessian bound (A_N / (N||u||_2^2) > B_N / (N||u||_2^2)).
 *   - Region B: 0 < t <= T0(N), M in [M0(N), pi] -> certified by zero-division
 *               lag-1 Cauchy-Schwarz bound A_N/N^2 >= 2*M0^2/pi^3 > T0*pi >= B_N/N^2.
 *   - Region C: Compact 2D box [T0(N), t_pack(c_eq(1, N), N)] x [M0(N), pi_hi] ->
 *               certified by adaptive 2D quadtree using ONLY strict FE_UPWARD
 *               interval enclosures (shared/interval.hpp, zero libm trust!).
 *
 * Note on Adam optimizer vs strict verification:
 *   Dual multipliers (for S_abel and Q-harmonic spectral A_spec) are searched
 *   heuristically as untrusted witnesses, then cast to exact dyadic rationals
 *   (with non-negativity explicitly enforced) and verified strictly in FE_UPWARD
 *   outward-rounded interval arithmetic over every continuous subinterval in
 *   (t, M, phi, theta, alpha_0, u).
 */

#include "../shared/interval.hpp"
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <omp.h>
#include <string>
#include <vector>

using iv::I;
using iv::add_dn; using iv::add_up;
using iv::sub_dn; using iv::sub_up;
using iv::mul_dn; using iv::mul_up;
using iv::div_dn; using iv::div_up;

static constexpr double PI_D = 3.1415926535897932384626433832795;
static constexpr double TWO_PI_D = 2.0 * PI_D;

// ============================================================================
// 1. STRICT FE_UPWARD INTERVAL PRIMITIVES (ZERO LIBM TRUST)
// ============================================================================

inline I g_pt_iv(double phi) {
    // g(phi) = cos(phi/2) / (4 * sin^2(phi/2)) for phi in (0, 2*pi)
    I half = I(phi) * I(0.5);
    I s = iv::sin_i(half);
    I c = iv::cos_i(half);
    return c / (I(4.0) * iv::sq(s));
}

inline I V0pp_pt_iv(double phi) {
    // V0''(phi) = (1 + cos^2(phi/2)) / (8 * sin^3(phi/2))
    I half = I(phi) * I(0.5);
    I s = iv::sin_i(half);
    I c = iv::cos_i(half);
    I s3 = iv::sq(s) * s;
    return (I(1.0) + iv::sq(c)) / (I(8.0) * s3);
}

// Exact lower bound on V0''(xi) for xi in [a, b] subset (0, 2*pi):
// V0'' is strictly decreasing on (0, pi], symmetric about pi, min 1/8 at pi!
inline double V0pp_min_iv(double a, double b) {
    const I pi = iv::pi_i();
    if (a <= pi.hi && b >= pi.lo) return 0.125;
    if (b < pi.lo) return V0pp_pt_iv(b).lo;
    return V0pp_pt_iv(a).lo;
}

// Exact lower bound on F_alpha(phi) = (g(alpha) - g(phi))*(phi - alpha)
// for ALL alpha in al_iv and ALL phi in [p_lo, p_hi] (ZERO wrapping!).
inline double F_al_lb_iv(const I& al, double p_lo, double p_hi) {
    if (p_hi <= al.lo) {
        // phi <= p_hi <= al.lo <= alpha:
        // g(phi) - g(alpha) >= g(p_hi) - g(al.lo) >= 0, and alpha - phi >= al.lo - p_hi >= 0
        double dg = sub_dn(g_pt_iv(p_hi).lo, g_pt_iv(al.lo).hi);
        double dp = sub_dn(al.lo, p_hi);
        if (dg <= 0.0 || dp <= 0.0) return 0.0;
        return mul_dn(dg, dp);
    }
    if (p_lo >= al.hi) {
        // alpha <= al.hi <= p_lo <= phi:
        // g(alpha) - g(phi) >= g(al.hi) - g(p_lo) >= 0, and phi - alpha >= p_lo - al.hi >= 0
        double dg = sub_dn(g_pt_iv(al.hi).lo, g_pt_iv(p_lo).hi);
        double dp = sub_dn(p_lo, al.hi);
        if (dg <= 0.0 || dp <= 0.0) return 0.0;
        return mul_dn(dg, dp);
    }
    return 0.0;
}

// Certified lower bound c_lo <= min(c(t_hi), 2*pi*n/(n+1))!
// Lemma 1: g(c/2) <= t * (c/2), where g(phi) = cos(phi/2) / (4*sin^2(phi/2)),
// so g(c/2) = cos(c/4) / (4 * sin^2(c/4))!
double c_eq_lo_iv(double t_hi, int n) {
    I cap_iv = (iv::twopi_i() * I(static_cast<double>(n))) / I(static_cast<double>(n + 1));
    double cap = std::min(cap_iv.lo, mul_dn(2.0, sub_dn(iv::pi_i().lo, 1e-12)));
    double lo = 1e-6, hi = cap;
    for (int it = 0; it < 55; ++it) {
        double mid = 0.5 * (lo + hi);
        if (mid <= lo || mid >= hi) break;
        I half_m = I(mid) * I(0.5);
        if (half_m.hi >= iv::pi_i().lo) { hi = mid; continue; }
        I qtr_m = I(mid) * I(0.25);
        I gv = iv::cos_i(qtr_m) / (I(4.0) * iv::sq(iv::sin_i(qtr_m)));
        I rhs = I(t_hi) * half_m;
        if (gv.lo >= rhs.hi) lo = mid;
        else hi = mid;
    }
    // Explicit strict verification!
    I half_lo = I(lo) * I(0.5);
    I qtr_lo  = I(lo) * I(0.25);
    I gv = iv::cos_i(qtr_lo) / (I(4.0) * iv::sq(iv::sin_i(qtr_lo)));
    I rhs = I(t_hi) * half_lo;
    if (!(lo <= cap_iv.lo && half_lo.hi < iv::pi_i().lo && gv.lo >= rhs.hi)) {
        std::fprintf(stderr, "FATAL: c_eq_lo_iv verification failed for t_hi=%.12g n=%d\n", t_hi, n);
        std::abort();
    }
    return lo;
}

// Certified upper bound t_pack(N, c) <= sin(c_lo/2) / (N * sin(c_lo/(2N)))
double t_pack_ub_iv(double c_lo, int n) {
    I num = iv::sin_i(I(c_lo) * I(0.5));
    I den = I(static_cast<double>(n)) * iv::sin_i(I(c_lo) / I(static_cast<double>(2 * n)));
    if (!(den.lo > 0.0)) { std::abort(); }
    return (num / den).hi;
}

// Certified upper bound on t <= t_max(M, c, N) via:
//   (1) t_pack(c_lo, n),
//   (2) continuum packing + 2/n,
//   (3) exact discrete q=0 bound: max_{al_0} (1/n) sum_j max_{|u|<=M_hi} cos(al_j + u)  (ZERO +2/n error!!),
//   (4) optional exact discrete Abel-summation dual (q_j >= 0) enforcing u_{j+1}-u_j >= -(2pi-c_lo)/n!
double t_max_fast_iv(double M_hi, double c_lo, int n) {
    double tp = t_pack_ub_iv(c_lo, n);
    double ub = tp;
    I beta = I(c_lo) / iv::twopi_i();
    double beta_lo = beta.lo;
    if (beta_lo > 0.0 && beta_lo < 1.0 && M_hi < mul_dn(iv::pi_i().lo, sub_dn(1.0, beta_lo))) {
        I u_iv = (I(beta_lo) * I(M_hi)) / I(sub_dn(1.0, beta_lo), sub_up(1.0, beta_lo));
        if (u_iv.hi < iv::pi_i().lo) {
            I inv_b_m1 = (I(1.0) - I(beta_lo)) / I(beta_lo);
            I expr = (iv::sin_i(I(M_hi)) + inv_b_m1 * iv::sin_i(u_iv)) / iv::pi_i()
                     + I(2.0) / I(static_cast<double>(n));
            if (expr.hi < ub) ub = expr.hi;
        }
    }
    // Exact discrete q=0 bound using sum_j cos(al_j) = 0 difference form:
    //   cos(al_j + u) - cos(al_j) = -2 * sin(al_j + u/2) * sin(u/2)  (cuts alpha_0 wrapping by 20x!)
    const int NS = 32;
    const int GU0 = 24;
    I step_al = iv::twopi_i() / I(static_cast<double>(n));
    std::vector<I> u_ivs0(GU0);
    for (int r = 0; r < GU0; ++r) {
        double ua = (r == 0) ? -M_hi : add_dn(-M_hi, div_dn(mul_dn(mul_dn(2.0, M_hi), static_cast<double>(r)), static_cast<double>(GU0)));
        double ub_u = (r + 1 == GU0) ? M_hi : add_up(-M_hi, div_up(mul_up(mul_up(2.0, M_hi), static_cast<double>(r + 1)), static_cast<double>(GU0)));
        u_ivs0[r] = I(ua, ub_u);
    }
    double worst_q0 = 0.0;
    for (int sh = 0; sh < NS; ++sh) {
        double a0_lo = div_dn(mul_dn(step_al.hi, static_cast<double>(sh)), static_cast<double>(NS));
        double a0_hi = (sh + 1 == NS) ? step_al.hi : div_up(mul_up(step_al.hi, static_cast<double>(sh + 1)), static_cast<double>(NS));
        I A0(a0_lo, a0_hi);
        double s_hi = 0.0;
        for (int j = 0; j < n; ++j) {
            I al_j = A0 + step_al * I(static_cast<double>(j));
            double mj = -1e30;
            for (int r = 0; r < GU0; ++r) {
                I uh = u_ivs0[r] * I(0.5);
                I val = I(-2.0) * iv::sin_i(al_j + uh) * iv::sin_i(uh);
                if (val.hi > mj) mj = val.hi;
            }
            s_hi = add_up(s_hi, mj);
        }
        double val = div_up(s_hi, static_cast<double>(n));
        if (val > worst_q0) worst_q0 = val;
    }
    return std::min(ub, worst_q0);
}

// Sharpest exact discrete Abel-summation upper bound on t <= t_max_abel(M_hi, c_lo, n)
// using sum_j cos(al_j) = 0 difference form: cos(al_j+u) - cos(al_j) = -2*sin(al_j+u/2)*sin(u/2)!
double t_max_abel_iv(double M_hi, double c_lo, int n) {
    double ub = t_max_fast_iv(M_hi, c_lo, n);
    double d_minus_d = (TWO_PI_D - c_lo) / n;
    const int NS = 24;
    const int GU = 48;
    I step_al = iv::twopi_i() / I(static_cast<double>(n));
    I d_minus_iv = (iv::twopi_i() - I(c_lo)) / I(static_cast<double>(n));

    std::vector<double> us(GU + 1);
    for (int u = 0; u <= GU; ++u) us[u] = -M_hi + 2.0 * M_hi * u / GU;
    std::vector<I> u_ivs(GU);
    for (int r = 0; r < GU; ++r) {
        double ua = (r == 0) ? -M_hi : add_dn(-M_hi, div_dn(mul_dn(mul_dn(2.0, M_hi), static_cast<double>(r)), static_cast<double>(GU)));
        double ub_u = (r + 1 == GU) ? M_hi : add_up(-M_hi, div_up(mul_up(mul_up(2.0, M_hi), static_cast<double>(r + 1)), static_cast<double>(GU)));
        u_ivs[r] = I(ua, ub_u);
    }

    double worst_sh = 0.0;
    for (int sh = 0; sh < NS; ++sh) {
        double a0_lo = div_dn(mul_dn(step_al.hi, static_cast<double>(sh)), static_cast<double>(NS));
        double a0_hi = (sh + 1 == NS) ? step_al.hi : div_up(mul_up(step_al.hi, static_cast<double>(sh + 1)), static_cast<double>(NS));
        I A0(a0_lo, a0_hi);
        double al0_mid = 0.5 * (a0_lo + a0_hi);

        std::vector<double> q(n, 0.0), m_q(n, 0.0), v_q(n, 0.0), best_q(n, 0.0), u_star(n, 0.0);
        double best_v = 1e9;
        for (int step = 1; step <= 250; ++step) {
            double tot = 0.0;
            for (int j = 0; j < n; ++j) {
                double alj = al0_mid + TWO_PI_D * j / n;
                double qdiff = q[(j + n - 1) % n] - q[j];
                tot += d_minus_d * q[j] / n;
                double bv = -1e30, bu = 0.0;
                for (int ui = 0; ui <= GU; ++ui) {
                    double u = us[ui];
                    double v = std::cos(alj + u) - std::cos(alj) + qdiff * u;
                    if (v > bv) { bv = v; bu = u; }
                }
                tot += bv / n;
                u_star[j] = bu;
            }
            if (tot < best_v) { best_v = tot; best_q = q; }
            double lr = 0.12 / (1.0 + 0.01 * step);
            for (int j = 0; j < n; ++j) {
                double gj = (d_minus_d + u_star[(j + 1) % n] - u_star[j]) / n;
                m_q[j] = 0.8 * m_q[j] + 0.2 * gj; v_q[j] = 0.98 * v_q[j] + 0.02 * gj * gj;
                q[j] -= lr * m_q[j] / (std::sqrt(std::max(0.0, v_q[j])) + 1e-12);
                if (q[j] < 0.0) q[j] = 0.0;
            }
        }
        for (int j = 0; j < n; ++j)
            if (!(best_q[j] >= 0.0) || !std::isfinite(best_q[j])) best_q[j] = 0.0;

        double q_sum_hi = 0.0;
        for (int j = 0; j < n; ++j) q_sum_hi = add_up(q_sum_hi, best_q[j]);
        double q_pen_hi = (d_minus_iv * I(q_sum_hi) / I(static_cast<double>(n))).hi;
        double sum_max_hi = 0.0;
        for (int j = 0; j < n; ++j) {
            I al_j = A0 + step_al * I(static_cast<double>(j));
            I qdiff = I(best_q[(j + n - 1) % n]) - I(best_q[j]);
            double max_j_hi = -1e30;
            for (int r = 0; r < GU; ++r) {
                I uh = u_ivs[r] * I(0.5);
                I val = I(-2.0) * iv::sin_i(al_j + uh) * iv::sin_i(uh) + qdiff * u_ivs[r];
                if (val.hi > max_j_hi) max_j_hi = val.hi;
            }
            sum_max_hi = add_up(sum_max_hi, max_j_hi);
        }
        double tot_sh = add_up(q_pen_hi, div_up(sum_max_hi, static_cast<double>(n)));
        if (tot_sh > worst_sh) worst_sh = tot_sh;
    }
    return std::min(ub, worst_sh);
}

// Certified upper bound on Q_k / (N * alpha_k) for phi_{j,k} <= phi_hi
double q_frac_ub_iv(double phi_hi) {
    double ub = 1.0;
    const I pi = iv::pi_i();
    if (phi_hi > 1e-12 && phi_hi < sub_dn(pi.lo, 1e-6)) {
        I s = iv::sin_i(I(phi_hi));
        if (s.lo > 0.0) {
            I b = I(0.5) + (I(phi_hi) / s - I(1.0)) / iv::twopi_i();
            if (b.hi < ub) ub = b.hi;
            I a = I(0.5) + I(0.5) * (I(1.0) - s / I(phi_hi));
            if (a.hi < ub) ub = a.hi;
        }
    }
    return ub;
}

// Strict interval lower bounds (ca_lo, cb_lo) on:
//   ca <= F_alpha(phi)*alpha^2*phi / (4*sin^2((phi-alpha)/2))
//   cb <= F_alpha(phi)*alpha^2*phi / (phi - alpha)^2
// over ALL alpha in al_iv and ALL phi in [phi_lo, phi_hi], with ZERO 0/0 singularity and ZERO wrapping!
void c_ab_strict_iv(const I& al, double phi_lo, double phi_hi, double &ca_lo, double &cb_lo) {
    // Exact MVT integral lower bound on a subinterval [a, b]:
    //   F_al(phi)/(phi - al)^2 = int_0^1 V0''((1-s)*al + s*phi) ds!
    // Works everywhere including right across al (ZERO 0/0 singularity, ZERO wrapping!).
    auto mvt_cb_sub = [&](double a, double b) -> double {
        const int R = 12;
        double sum_v = 0.0;
        for (int r = 0; r < R; ++r) {
            I s_iv(div_dn(static_cast<double>(r), static_cast<double>(R)),
                   div_up(static_cast<double>(r + 1), static_cast<double>(R)));
            I xi = (I(1.0) - s_iv) * al + s_iv * I(a, b);
            if (!(xi.lo > 0.0 && xi.hi < iv::twopi_i().lo)) {
                std::fprintf(stderr, "FATAL: c_ab_strict_iv xi out of (0, 2pi): [%.12g, %.12g]\n", xi.lo, xi.hi);
                std::abort();
            }
            sum_v = add_dn(sum_v, V0pp_min_iv(xi.lo, xi.hi));
        }
        double avg_vpp = div_dn(sum_v, static_cast<double>(R));
        return mul_dn(mul_dn(mul_dn(al.lo, al.lo), a), avg_vpp);
    };

    double cb = 1e30, ca = 1e30;
    auto check_sub = [&](double a, double b) {
        if (b <= a) return;
        double cb_sub = mvt_cb_sub(a, b);
        double ca_sub = cb_sub; // always ca >= cb since 4*sin^2(d/2) <= d^2!
        // Also take max with direct formula when strictly separated from al
        if (b < al.lo - 1e-5 || a > al.hi + 1e-5) {
            double f_lo = F_al_lb_iv(al, a, b);
            double num_lo = mul_dn(mul_dn(f_lo, mul_dn(al.lo, al.lo)), a);
            I d_iv = I(a, b) - al;
            double d2_hi = iv::sq(d_iv).hi;
            double sin2_hi = (I(4.0) * iv::sq(iv::sin_i(d_iv * I(0.5)))).hi;
            if (d2_hi > 0.0) cb_sub = std::max(cb_sub, div_dn(num_lo, d2_hi));
            if (sin2_hi > 0.0) ca_sub = std::max(ca_sub, div_dn(num_lo, sin2_hi));
        }
        cb = std::min(cb, cb_sub);
        ca = std::min(ca, ca_sub);
    };

    const int G = 32;
    double lo_end = std::min(phi_hi, al.lo);
    double hi_beg = std::max(phi_lo, al.hi);
    if (lo_end > phi_lo) {
        double prev = phi_lo;
        for (int i = 1; i <= G; ++i) {
            double nxt = (i == G) ? lo_end : (phi_lo + (lo_end - phi_lo) * i / G);
            if (nxt > prev) { check_sub(prev, nxt); prev = nxt; }
        }
    }
    if (hi_beg > lo_end) check_sub(lo_end, hi_beg);
    if (phi_hi > hi_beg) {
        double prev = hi_beg;
        for (int i = 1; i <= G; ++i) {
            double nxt = (i == G) ? phi_hi : (hi_beg + (phi_hi - hi_beg) * i / G);
            if (nxt > prev) { check_sub(prev, nxt); prev = nxt; }
        }
    }
    cb_lo = std::max(1.0, cb);
    ca_lo = std::max(cb_lo, ca);
}

// Strict FE_UPWARD lower bound on B1 <= A_N / B_N for all M <= M_hi, c >= c_lo!
double B1_strict_iv(int n, double M_hi, double c_lo) {
    int K = n / 2;
    double tot = 0.0;
    for (int k = 1; k <= K; ++k) {
        I al = (iv::twopi_i() * I(static_cast<double>(k))) / I(static_cast<double>(n));
        double w = (n % 2 == 0 && k == K) ? 0.5 : 1.0;
        double phi_lo = std::max(div_dn(mul_dn(static_cast<double>(k), c_lo), static_cast<double>(n)),
                                 sub_dn(al.lo, mul_up(2.0, M_hi)));
        double phi_hi = std::min(sub_up(iv::twopi_i().hi, div_dn(mul_dn(static_cast<double>(n - k), c_lo), static_cast<double>(n))),
                                 add_up(al.hi, mul_up(2.0, M_hi)));
        if (!(phi_lo > 0.0 && phi_hi < iv::twopi_i().lo && phi_lo <= al.lo && phi_hi >= al.hi)) {
            std::fprintf(stderr, "FATAL: B1_strict_iv phi bounds invalid: [%.12g, %.12g] vs al=[%.12g, %.12g]\n",
                         phi_lo, phi_hi, al.lo, al.hi);
            std::abort();
        }

        double ca_lo, cb_lo;
        c_ab_strict_iv(al, phi_lo, phi_hi, ca_lo, cb_lo);
        double qf_hi = q_frac_ub_iv(phi_hi);

        // Rigorous upper bound on max_{x in [0, qf_hi]} [ (M_hi/ca_lo)*sqrt(x*(1-x)) + x/sqrt(ca_lo*cb_lo) ]
        // Notice: A*sqrt(x*(1-x)) + B*x is strictly CONCAVE on [0, 1], with unique global max at:
        //   x* = (1 + B / sqrt(A^2 + B^2)) / 2,  max value = (B + sqrt(A^2 + B^2)) / 2!
        I A_iv = I(M_hi) / I(ca_lo);
        I B_iv = I(1.0) / iv::sqrt_i(I(ca_lo) * I(cb_lo));
        I hyp = iv::sqrt_i(iv::sq(A_iv) + iv::sq(B_iv));
        double x_star_lo = ((I(1.0) + B_iv / hyp) * I(0.5)).lo;
        double f_ub;
        if (qf_hi <= x_star_lo) {
            // Strictly increasing on [0, qf_hi], so max is at x = qf_hi!
            I x_iv(qf_hi);
            I val = A_iv * iv::sqrt_i(x_iv * (I(1.0) - x_iv)) + B_iv * x_iv;
            f_ub = val.hi;
        } else {
            f_ub = ((B_iv + hyp) * I(0.5)).hi;
        }

        I s_half = iv::sin_i(al * I(0.5));
        I al3 = iv::sq(al) * al;
        I term = (I(w) * I(4.0) * iv::sq(s_half)) / (I(static_cast<double>(n)) * al3 * I(f_ub));
        tot = add_dn(tot, term.lo);
    }
    return tot;
}

// ============================================================================
// 1b. EXACT MODE-1 / MODE-2 CUBIC PARSEVAL HESSIAN REGION A (0 < M <= M0)
// ============================================================================
// Proves A_N(theta) > B_N(theta) for ALL N >= 5 and ALL ordered theta on S^1 with 0 < M <= M0 < pi/2:
//   1. Shift alpha_0 so sum_j u_j = 0; then max u - min u = 2*M <= 2*M0, |u_j| <= 2*M0,
//      ||u||_2 <= M0 * sqrt(N) (Popoviciu), and sum |u_j|^3 <= 2*M0 * ||u||_2^2 <= 2*M0^2 * sqrt(N) * ||u||_2.
//   2. Decompose u = u^(1) + w into Fourier mode m=1 (||u^(1)||_2 = c*||u||_2) and modes m in {2..N-2}
//      (||w||_2 = s*||u||_2, c^2 + s^2 = 1, c,s in [0, 1]).
//   3. For every lag k = 1..K (alpha_k = 2*pi*k/N in (0, pi]) we have TWO exact lower bounds on
//      sum_j F_{al_k}(al_k + Delta_{j,k}) (writing Delta_{j,k} = a_j + b_j, a = mode-1, b = modes>=2):
//      (A) Effective-curvature bound (k <= k_cut):
//            sum_j F_{al_k}(al_k + Delta_{j,k}) >= v_eff_lo[k] * (||a||_2^2 + ||b||_2^2),
//          where v_eff_lo[k] = max(1/8, (g(al_k.hi) - g(b)) / (b - al_k.hi)) if b = add_up(al_k.hi, 2*M0) <= pi.lo.
//      (B) Exact global cubic-remainder bound (k > k_cut):
//          Since V0^(4)(xi) = (24*csc^5 - 20*csc^3 + csc)/32 >= 5/32 > 0 everywhere on (0, 2*pi),
//          Taylor's theorem with integral remainder gives globally for ALL al, al+Delta in (0, 2*pi):
//            F_al(al + Delta) >= V0''(al)*Delta^2 + (1/2)*V0'''(al)*Delta^3,
//          with |V0'''(al)| = cos(al/2)*(6 - sin^2(al/2)) / (16 * sin^4(al/2)).
//          Since sum a_j^3 = 0 (all N >= 4), sum b_j = 0, a_j^2 - mean(a^2) is pure mode 2 (all N >= 5),
//          and |3*a_j + b_j| = |2*a_j + Delta_{j,k}| <= 4*sqrt(2)*sin(pi*k/N)*c*M0 + 2*M0:
//            |sum (a_j + b_j)^3| <= 12*sqrt(2)*sin^2(pi*k/N)*|sin(2*pi*k/N)|*c^2*s*M0*||u||_2^2
//                                   + (4*sqrt(2)*sin(pi*k/N)*c*M0 + 2*M0) * ||b||_2^2.
//      Applying exact DFT Parseval gives, for EVERY choice k_cut in {0, 1, 2, 3, K}:
//        A_N / (N * ||u||_2^2) >= Lam1(k_cut) + (Lam2(k_cut, c) - Lam1(k_cut))*s^2 - Pen(k_cut)*c^2*s.
//   4. Meanwhile, by exact mode-1 orthogonality (sum (u^(1)_j)^2 cos(al_j) = 0 for N >= 4,
//      ||u^(1)*cos(al)||_2^2 <= (3/4)*||u^(1)||_2^2 for N >= 5) and 3rd/2nd-order Taylor remainders:
//        r / (sqrt(N)*||u||_2) <= c/sqrt(2) + (M0/2)*(sqrt(3)*c*s + s^2) + M0^2/3,
//        S / (sqrt(N)*||u||_2) <= c/sqrt(2) + M0*(sqrt(3)*c*s + s^2)     + M0^2.
//   5. Certify max_{k_cut} LHS_lo(s) > r_ub(s)*S_ub(s) strictly over ALL s in [0, 1] via 64 intervals!
bool certify_regionA_hessian(int n, double M0, double &lhs_out, double &rhs_out) {
    const I tp = iv::twopi_i();
    const I pi = iv::pi_i();
    if (!(n >= 5 && M0 > 0.0 && mul_up(2.0, M0) < pi.lo)) return false;

    int K = n / 2;
    std::vector<double> v_eff_lo(K), v0_lo(K), v3_hi(K), s1_hi(K), s1sq_hi(K), s2abs_hi(K);
    std::vector<I> s1sq_iv(K);
    for (int ki = 0; ki < K; ++ki) {
        int k = ki + 1;
        I al = (tp * I(static_cast<double>(k))) / I(static_cast<double>(n));
        double b = add_up(al.hi, mul_up(2.0, M0));
        if (b <= pi.lo) {
            double dg_lo = sub_dn(g_pt_iv(al.hi).lo, g_pt_iv(b).hi);
            double span_hi = sub_up(b, al.hi);
            if (!(span_hi > 0.0)) return false;
            v_eff_lo[ki] = std::max(0.125, div_dn(dg_lo, span_hi));
        } else {
            v_eff_lo[ki] = 0.125;
        }
        I half_al = al * I(0.5);
        I sh = iv::sin_i(half_al);
        I ch = iv::cos_i(half_al);
        I sh2 = iv::sq(sh);
        I sh3 = sh2 * sh;
        I sh4 = iv::sq(sh2);
        I vpp_iv = (I(1.0) + iv::sq(ch)) / (I(8.0) * sh3);
        I vppp_abs_iv = (iv::abs_i(ch) * (I(6.0) - sh2)) / (I(16.0) * sh4);
        v0_lo[ki] = vpp_iv.lo;
        v3_hi[ki] = vppp_abs_iv.hi;

        I ang1 = (pi * I(static_cast<double>(k))) / I(static_cast<double>(n));
        I s1 = iv::abs_i(iv::sin_i(ang1));
        s1_hi[ki] = s1.hi;
        s1sq_iv[ki] = iv::sq(s1);
        s1sq_hi[ki] = s1sq_iv[ki].hi;
        I ang2 = (tp * I(static_cast<double>(k))) / I(static_cast<double>(n));
        s2abs_hi[ki] = iv::abs_i(iv::sin_i(ang2)).hi;
    }

    // Precompute 4*sin^2(pi*m*k/n) interval table for m = 1..K, k = 1..K
    std::vector<std::vector<I>> s2mk(K + 1, std::vector<I>(K));
    for (int m = 1; m <= K; ++m) {
        for (int ki = 0; ki < K; ++ki) {
            int k = ki + 1;
            I ang = (pi * I(static_cast<double>(m * k))) / I(static_cast<double>(n));
            s2mk[m][ki] = I(4.0) * iv::sq(iv::sin_i(ang));
        }
    }

    // Candidate cutoffs k_cut in {0, 1, 2, 3, K} (unique)
    std::vector<int> k_cuts;
    for (int kc : {0, 1, 2, 3, K}) {
        if (kc <= K && (k_cuts.empty() || k_cuts.back() != kc)) k_cuts.push_back(kc);
    }

    I inv_sq2 = I(1.0) / iv::sqrt_i(I(2.0));
    I sq2 = iv::sqrt_i(I(2.0));
    I sq3 = iv::sqrt_i(I(3.0));
    I M0_iv(M0);
    I M0_sq = iv::sq(M0_iv);
    I r_cub = M0_sq / I(3.0);
    I S_cub = M0_sq;

    // Precompute Lam1_lo(kc) and Pen_hi(kc) for each k_cut
    std::vector<double> lam1_kc(k_cuts.size(), 0.0), pen_kc(k_cuts.size(), 0.0);
    for (size_t ci = 0; ci < k_cuts.size(); ++ci) {
        int kc = k_cuts[ci];
        double l1 = 0.0, pen = 0.0;
        for (int ki = 0; ki < K; ++ki) {
            int k = ki + 1;
            double w = (n % 2 == 0 && k == K) ? 0.5 : 1.0;
            double v1 = (k <= kc) ? v_eff_lo[ki] : v0_lo[ki];
            I term = (I(w) * I(v1) * s2mk[1][ki]) / I(static_cast<double>(n));
            l1 = add_dn(l1, term.lo);
            if (k > kc) {
                // (0.5 * v3 * w / n) * 12*sqrt(2)*sin^2(pi*k/n)*|sin(2*pi*k/n)|*M0
                I pterm = (I(6.0) * sq2 * I(v3_hi[ki]) * I(w) * I(s1sq_hi[ki]) * I(s2abs_hi[ki]) * M0_iv)
                          / I(static_cast<double>(n));
                pen = add_up(pen, pterm.hi);
            }
        }
        lam1_kc[ci] = l1;
        pen_kc[ci] = pen;
    }

    const int NS_S = 64;
    double worst_ratio = 1e30;
    double worst_lhs = 0.0, worst_rhs = 1.0;
    std::vector<double> vw_lo(K);

    for (int j = 0; j < NS_S; ++j) {
        double s_lo = div_dn(static_cast<double>(j), static_cast<double>(NS_S));
        double s_hi = (j + 1 == NS_S) ? 1.0 : div_up(static_cast<double>(j + 1), static_cast<double>(NS_S));
        I s_iv(s_lo, s_hi);
        double c2_lo = std::max(0.0, sub_dn(1.0, mul_up(s_hi, s_hi)));
        double c2_hi = std::min(1.0, sub_up(1.0, mul_dn(s_lo, s_lo)));
        I c_iv(iv::sqrt_dn(c2_lo), iv::sqrt_up(c2_hi));

        I q_iv = sq3 * c_iv * s_iv + iv::sq(s_iv);
        I r_ub = c_iv * inv_sq2 + (M0_iv * I(0.5)) * q_iv + r_cub;
        I S_ub = c_iv * inv_sq2 + M0_iv * q_iv + S_cub;
        double rhs_hi = (r_ub * S_ub).hi;

        double best_lhs_lo = -1e30;
        for (size_t ci = 0; ci < k_cuts.size(); ++ci) {
            int kc = k_cuts[ci];
            for (int ki = 0; ki < K; ++ki) {
                int k = ki + 1;
                if (k <= kc) {
                    vw_lo[ki] = v_eff_lo[ki];
                } else {
                    // v0_lo - 0.5 * v3_hi * (4*sqrt(2)*s1_hi*c_hi*M0 + 2*M0)
                    I sub_term = (I(0.5) * I(v3_hi[ki])) * (I(4.0) * sq2 * I(s1_hi[ki]) * I(c_iv.hi) * M0_iv + I(2.0) * M0_iv);
                    vw_lo[ki] = sub_dn(v0_lo[ki], sub_term.hi);
                }
            }
            double l2_lo = 1e30;
            for (int m = 2; m <= K; ++m) {
                double lm = 0.0;
                for (int ki = 0; ki < K; ++ki) {
                    int k = ki + 1;
                    double w = (n % 2 == 0 && k == K) ? 0.5 : 1.0;
                    I term = (I(w) * I(vw_lo[ki]) * s2mk[m][ki]) / I(static_cast<double>(n));
                    lm = add_dn(lm, term.lo);
                }
                if (lm < l2_lo) l2_lo = lm;
            }
            // Exact affine-in-s^2 lower bound on Lam1 + (Lam2 - Lam1)*s^2 - Pen*c^2*s
            double dlam_lo = sub_dn(l2_lo, lam1_kc[ci]);
            double quad_lo = (dlam_lo >= 0.0)
                             ? add_dn(lam1_kc[ci], mul_dn(dlam_lo, mul_dn(s_lo, s_lo)))
                             : add_dn(lam1_kc[ci], mul_dn(dlam_lo, mul_up(s_hi, s_hi)));
            double pen_hi = mul_up(pen_kc[ci], mul_up(c2_hi, s_hi));
            double cand_lo = sub_dn(quad_lo, pen_hi);
            if (cand_lo > best_lhs_lo) best_lhs_lo = cand_lo;
        }

        if (!(best_lhs_lo > rhs_hi)) {
            lhs_out = best_lhs_lo;
            rhs_out = rhs_hi;
            return false;
        }
        double rat = div_dn(best_lhs_lo, rhs_hi);
        if (rat < worst_ratio) {
            worst_ratio = rat;
            worst_lhs = best_lhs_lo;
            worst_rhs = rhs_hi;
        }
    }
    lhs_out = worst_lhs;
    rhs_out = worst_rhs;
    return true;
}

// ============================================================================
// 2. PRECOMPUTED STRICT INTERVAL THETA TABLE FOR Q-HARMONIC SPECTRAL DUAL
// ============================================================================
struct StrictThetaTable {
    int N;
    std::vector<double> c1_hi, c1sq_lo;
    std::vector<I> c2, c4, c6, c8;
    // Fast midpoint tables for untrusted Adam witness search
    std::vector<double> f_c1, f_c1sq, f_c2, f_c4, f_c6, f_c8;

    void init(int n_bins) {
        N = n_bins;
        c1_hi.resize(N); c1sq_lo.resize(N);
        c2.resize(N); c4.resize(N); c6.resize(N); c8.resize(N);
        f_c1.resize(N); f_c1sq.resize(N);
        f_c2.resize(N); f_c4.resize(N); f_c6.resize(N); f_c8.resize(N);
        double hp_hi = iv::halfpi_i().hi;
        for (int j = 0; j < N; ++j) {
            double a = div_dn(mul_dn(hp_hi, static_cast<double>(j)), static_cast<double>(N));
            double b = (j + 1 == N) ? hp_hi : div_up(mul_up(hp_hi, static_cast<double>(j + 1)), static_cast<double>(N));
            I th(a, b);
            I cc1 = iv::cos_i(th);
            c1_hi[j] = std::max(0.0, cc1.hi);
            c1sq_lo[j] = iv::sq(cc1).lo;
            c2[j] = iv::cos_i(th * I(2.0));
            c4[j] = iv::cos_i(th * I(4.0));
            c6[j] = iv::cos_i(th * I(6.0));
            c8[j] = iv::cos_i(th * I(8.0));

            double tm = 0.5 * (a + b);
            f_c1[j] = std::cos(tm);
            f_c1sq[j] = f_c1[j] * f_c1[j];
            f_c2[j] = std::cos(2.0 * tm);
            f_c4[j] = std::cos(4.0 * tm);
            f_c6[j] = std::cos(6.0 * tm);
            f_c8[j] = std::cos(8.0 * tm);
        }
    }
};

static StrictThetaTable TT_ADAM;   // 32 bins (untrusted fast search)
static StrictThetaTable TT_MED;    // 256 bins (strict verification for Q <= 2)
static StrictThetaTable TT_FINE;   // 1024 bins (strict verification for Q = 4)

// ============================================================================
// 3. STRICT FE_UPWARD ABEL-SUMMATION DUAL FOR S / N OVER ENTIRE BOX B
// ============================================================================
double S_abel_strict_iv(int n, double t_lo, double t_hi, double M_hi, double c_lo, bool fine) {
    // Also compute simple M_hi * sqrt(1 - t_lo^2) bound!
    double ub_simple = (I(M_hi) * iv::sqrt_i(I(1.0) - iv::sq(I(t_lo)))).hi;

    // Step 1: Untrusted witness search at t_mid = 0.5*(t_lo + t_hi), al0 = 0
    double t_mid = 0.5 * (t_lo + t_hi);
    double d_minus_d = (TWO_PI_D - c_lo) / n;
    const int GU_OPT = 48;
    std::vector<double> us(GU_OPT + 1);
    for (int u = 0; u <= GU_OPT; ++u) us[u] = -M_hi + 2.0 * M_hi * u / GU_OPT;

    // Helper to optimize witness (lam, q) at a given shift center al0_mid!
    auto fit_witness = [&](double al0_mid, double &out_lam, std::vector<double> &out_q, int opt_steps) {
        double lam = 1.0;
        std::vector<double> q(n, 0.0), m_q(n, 0.0), v_q(n, 0.0), u_star(n, 0.0);
        double m_lam = 0.0, v_lam = 0.0, best_val = 1e9;
        out_lam = 1.0; out_q.assign(n, 0.0);
        std::vector<double> als(n);
        for (int j = 0; j < n; ++j) als[j] = al0_mid + TWO_PI_D * j / n;
        for (int step = 1; step <= opt_steps; ++step) {
            double tot = lam * t_mid, g_lam = t_mid;
            for (int j = 0; j < n; ++j) {
                double qdiff = q[(j + n - 1) % n] - q[j];
                tot += d_minus_d * q[j] / n;
                double bv = -1e30, bu = 0.0;
                for (int ui = 0; ui <= GU_OPT; ++ui) {
                    double u = us[ui], th = als[j] + u;
                    double v = -lam * std::cos(th) - u * std::sin(th) + qdiff * u;
                    if (v > bv) { bv = v; bu = u; }
                }
                tot += bv / n;
                u_star[j] = bu;
                g_lam -= std::cos(als[j] + bu) / n;
            }
            if (tot < best_val) { best_val = tot; out_lam = lam; out_q = q; }
            double lr = 0.10 / (1.0 + 0.006 * step);
            m_lam = 0.8 * m_lam + 0.2 * g_lam; v_lam = 0.98 * v_lam + 0.02 * g_lam * g_lam;
            lam -= lr * m_lam / (std::sqrt(std::max(0.0, v_lam)) + 1e-12);
            for (int j = 0; j < n; ++j) {
                double gj = (d_minus_d + u_star[(j + 1) % n] - u_star[j]) / n;
                m_q[j] = 0.8 * m_q[j] + 0.2 * gj; v_q[j] = 0.98 * v_q[j] + 0.02 * gj * gj;
                q[j] -= lr * m_q[j] / (std::sqrt(std::max(0.0, v_q[j])) + 1e-12);
                if (q[j] < 0.0) q[j] = 0.0;
            }
        }
        for (int j = 0; j < n; ++j)
            if (!(out_q[j] >= 0.0) || !std::isfinite(out_q[j])) out_q[j] = 0.0;
        if (!std::isfinite(out_lam)) out_lam = 1.0;
    };

    double shared_lam = 1.0;
    std::vector<double> shared_q;
    fit_witness(PI_D / n, shared_lam, shared_q, fine ? 650 : 400);

    // Step 2: STRICT FE_UPWARD VERIFICATION over ALL alpha_0 in [0, 2*pi/n] and ALL u in [-M_hi, M_hi]
    // using the exact zero-wrapping difference identity sum_j cos(al_j) = 0:
    //   -lam*cos(al_j + u) - u*sin(al_j + u)  <==>  2*lam*sin(al_j + u/2)*sin(u/2) - u*sin(al_j + u)!
    const int NS = fine ? 24 : 12;
    const int GU = fine ? 96 : 48;
    I step_al = iv::twopi_i() / I(static_cast<double>(n));
    I d_minus_iv = (iv::twopi_i() - I(c_lo)) / I(static_cast<double>(n));

    std::vector<I> u_ivs(GU);
    for (int r = 0; r < GU; ++r) {
        double ua = (r == 0) ? -M_hi : add_dn(-M_hi, div_dn(mul_dn(mul_dn(2.0, M_hi), static_cast<double>(r)), static_cast<double>(GU)));
        double ub = (r + 1 == GU) ? M_hi : add_up(-M_hi, div_up(mul_up(mul_up(2.0, M_hi), static_cast<double>(r + 1)), static_cast<double>(GU)));
        u_ivs[r] = I(ua, ub);
    }

    // In fine mode, fit 4 witnesses across the 4 quarters of [0, 2*pi/n] instead of 24!
    double q_lams[4];
    std::vector<double> q_vecs[4];
    if (fine) {
        for (int g = 0; g < 4; ++g) {
            double al_c = (TWO_PI_D / n) * (g + 0.5) / 4.0;
            fit_witness(al_c, q_lams[g], q_vecs[g], 450);
        }
    }

    double worst_shift_hi = 0.0;
    for (int sh = 0; sh < NS; ++sh) {
        double a0_lo = div_dn(mul_dn(step_al.hi, static_cast<double>(sh)), static_cast<double>(NS));
        double a0_hi = (sh + 1 == NS) ? step_al.hi : div_up(mul_up(step_al.hi, static_cast<double>(sh + 1)), static_cast<double>(NS));
        I A0(a0_lo, a0_hi);

        double cur_lam = fine ? q_lams[(sh * 4) / NS] : shared_lam;
        const std::vector<double> &cur_q = fine ? q_vecs[(sh * 4) / NS] : shared_q;

        double lam_t_hi = std::max(mul_up(cur_lam, t_lo), mul_up(cur_lam, t_hi));
        double q_sum_hi = 0.0;
        for (int j = 0; j < n; ++j) q_sum_hi = add_up(q_sum_hi, cur_q[j]);
        double q_pen_hi = (d_minus_iv * I(q_sum_hi) / I(static_cast<double>(n))).hi;

        double sum_max_hi = 0.0;
        for (int j = 0; j < n; ++j) {
            I al_j = A0 + step_al * I(static_cast<double>(j));
            I qdiff = I(cur_q[(j + n - 1) % n]) - I(cur_q[j]);
            double max_j_hi = -1e30;
            for (int r = 0; r < GU; ++r) {
                I uh = u_ivs[r] * I(0.5);
                I val = I(2.0) * I(cur_lam) * iv::sin_i(al_j + uh) * iv::sin_i(uh)
                        - u_ivs[r] * iv::sin_i(al_j + u_ivs[r]) + qdiff * u_ivs[r];
                if (val.hi > max_j_hi) max_j_hi = val.hi;
            }
            sum_max_hi = add_up(sum_max_hi, max_j_hi);
        }
        double tot_sh = add_up(add_up(lam_t_hi, q_pen_hi), div_up(sum_max_hi, static_cast<double>(n)));
        if (tot_sh > worst_shift_hi) worst_shift_hi = tot_sh;
    }
    return std::min(ub_simple, worst_shift_hi);
}

// ============================================================================
// 4. STRICT FE_UPWARD Q-HARMONIC SPECTRAL DUAL FOR A_N / N^2 OVER ENTIRE BOX B
// ============================================================================
static constexpr int MAX_Q = 4;
static constexpr int NV = 5 + 2 * MAX_Q; // 13 vars/lag

double A_spec_strict_iv(int n, double t_lo, double t_hi, double M_lo, double M_hi,
                        double c_lo, double B_ub_hint, int Q_active, int adam_steps, bool fine) {
    int K = n / 2;

    // Precompute strict box-wide lag metadata
    struct StrictLag {
        int k;
        double w;
        I al;
        double phi_lo, phi_hi;
        double qf_hi, dm_lo;
        // Fast arrays for Adam witness search
        std::vector<double> phis, Fv, c_half, s_half, dv, adv;
        std::vector<double> cq[MAX_Q];
    };
    std::vector<StrictLag> lags(K);
    const I tp = iv::twopi_i();
    I step_drop_iv = tp - I(c_lo);

    for (int ki = 0; ki < K; ++ki) {
        int k = ki + 1;
        auto &L = lags[ki];
        L.k = k;
        L.w = (n % 2 == 0 && k == K) ? 0.5 : 1.0;
        L.al = (tp * I(static_cast<double>(k))) / I(static_cast<double>(n));
        L.phi_lo = std::max(div_dn(mul_dn(static_cast<double>(k), c_lo), static_cast<double>(n)),
                            sub_dn(L.al.lo, mul_up(2.0, M_hi)));
        L.phi_hi = std::min(sub_up(tp.hi, div_dn(mul_dn(static_cast<double>(n - k), c_lo), static_cast<double>(n))),
                            add_up(L.al.hi, mul_up(2.0, M_hi)));
        if (!(L.phi_lo > 0.0 && L.phi_hi < tp.lo && L.phi_lo <= L.al.lo && L.phi_hi >= L.al.hi)) {
            std::fprintf(stderr, "FATAL: A_spec_strict_iv phi bounds invalid: [%.12g, %.12g]\n", L.phi_lo, L.phi_hi);
            std::abort();
        }
        L.qf_hi = q_frac_ub_iv(L.phi_hi);

        // Lemma 3: dm >= (2*k/n) * (2*M_lo - (k-1)*(2*pi - c_lo)/n)_+  (exact for ALL k!)
        I dm_rem = I(2.0) * I(M_lo) - (I(static_cast<double>(k - 1)) * step_drop_iv) / I(static_cast<double>(n));
        if (dm_rem.lo > 0.0) {
            L.dm_lo = ((I(static_cast<double>(2 * k)) / I(static_cast<double>(n))) * dm_rem).lo;
        } else {
            L.dm_lo = 0.0;
        }

        // Fast untrusted point grid for Adam
        double al_d = TWO_PI_D * k / n;
        auto g_d = [](double p) { double s = std::sin(0.5*p); return std::cos(0.5*p)/(4.0*s*s); };
        const int G = 28;
        L.phis.push_back(al_d);
        if (L.phi_hi > al_d + 1e-12)
            for (int m = 1; m <= G; ++m)
                L.phis.push_back(al_d + (L.phi_hi - al_d) * std::pow((double)m / G, 1.35));
        if (L.phi_lo < al_d - 1e-12)
            for (int m = 1; m <= G; ++m)
                L.phis.push_back(al_d - (al_d - L.phi_lo) * std::pow((double)m / G, 1.35));
        int np = (int)L.phis.size();
        L.Fv.resize(np); L.c_half.resize(np); L.s_half.resize(np);
        L.dv.resize(np); L.adv.resize(np);
        for (int q = 0; q < MAX_Q; ++q) L.cq[q].resize(np);
        for (int i = 0; i < np; ++i) {
            double p = L.phis[i], d = p - al_d;
            L.Fv[i] = (std::fabs(d) < 1e-12) ? 0.0 : (g_d(al_d) - g_d(p)) * d;
            L.c_half[i] = std::cos(0.5 * p);
            L.s_half[i] = std::sin(0.5 * p);
            L.dv[i] = d;
            L.adv[i] = std::fabs(d);
            for (int q = 0; q < MAX_Q; ++q) L.cq[q][i] = std::cos((q + 1) * p);
        }
    }

    // Strict interval cosine transform matrix Cmat_iv[m][ki] = (w_k/n) * cos_i(2*pi*m*k/n)
    std::vector<std::vector<I>> Cmat_iv(K + 1, std::vector<I>(K));
    std::vector<std::vector<double>> Cmat_d(K + 1, std::vector<double>(K));
    for (int m = 0; m <= K; ++m) {
        for (int ki = 0; ki < K; ++ki) {
            I ang = (tp * I(static_cast<double>(m * (ki + 1)))) / I(static_cast<double>(n));
            Cmat_iv[m][ki] = (I(lags[ki].w) / I(static_cast<double>(n))) * iv::cos_i(ang);
            Cmat_d[m][ki] = (lags[ki].w / n) * std::cos(TWO_PI_D * m * (ki + 1) / n);
        }
    }

    // Step 1: Untrusted Adam search at t_mid = 0.5*(t_lo + t_hi)
    double t_opt = t_lo; // optimize conservatively at t_lo!
    std::vector<double> x(NV * K, 0.0), scales(NV * K, 0.0);
    double t_sc = std::max(0.01, t_opt);
    for (int ki = 0; ki < K; ++ki) {
        double al = TWO_PI_D * (ki + 1) / n;
        double s_eta = t_sc / al;
        double s_lam = t_sc / (al * al);
        double s_kap = (t_sc * t_sc) / al;
        scales[NV*ki + 0] = s_eta;
        scales[NV*ki + 1] = s_lam;
        scales[NV*ki + 2] = s_lam;
        scales[NV*ki + 3] = s_lam;
        scales[NV*ki + 4] = s_kap / al;
        for (int q = 0; q < MAX_Q; ++q) {
            double scq = (q < Q_active) ? (s_kap / (1.0 + 0.5 * q)) : 0.0;
            scales[NV*ki + 5 + 2*q]     = scq;
            scales[NV*ki + 5 + 2*q + 1] = scq;
        }
        x[NV*ki + 0] = 1.0 * s_eta;
        x[NV*ki + 1] = -x[NV*ki + 0] / std::max(0.08, std::tan(0.5 * al));
        x[NV*ki + 3] = (lags[ki].dm_lo > 1e-12) ? 0.1 * s_lam : 0.0;
        x[NV*ki + 4] = 0.5 * s_kap / al;
        if (Q_active >= 1) x[NV*ki + 5] = 0.2 * s_kap;
    }

    std::vector<double> m_acc(NV * K, 0.0), v_acc(NV * K, 0.0), best_x = x, grad(NV * K, 0.0);
    double best_val = -1e30;

    for (int step = 1; step <= adam_steps; ++step) {
        std::fill(grad.begin(), grad.end(), 0.0);
        double val = 0.0;
        for (int ki = 0; ki < K; ++ki) {
            const auto &L = lags[ki];
            double wn = L.w / n;
            double eta = x[NV*ki+0], lam = x[NV*ki+1], mu = x[NV*ki+2], rho = x[NV*ki+3], nu = x[NV*ki+4];
            double k1 = x[NV*ki+5],  s1 = x[NV*ki+6];
            double k2 = x[NV*ki+7],  s2 = x[NV*ki+8];
            double k3 = x[NV*ki+9],  s3 = x[NV*ki+10];
            double k4 = x[NV*ki+11], s4 = x[NV*ki+12];

            double best_h = -1e30; int bi = 0, bj = 0; double bc = 0.0;
            int np = (int)L.phis.size();
            for (int i = 0; i < np; ++i) {
                double A = eta * L.c_half[i] + lam * L.s_half[i];
                double absA = std::fabs(A), sgnA = (A >= 0.0) ? 1.0 : -1.0;
                double nup = nu * L.phis[i];
                double cv = -1e30; int cj = 0;
                for (int j = 0; j < TT_ADAM.N; ++j) {
                    double v = absA * TT_ADAM.f_c1[j] - nup * TT_ADAM.f_c1sq[j]
                               - k1 * TT_ADAM.f_c2[j] - k2 * TT_ADAM.f_c4[j]
                               - k3 * TT_ADAM.f_c6[j] - k4 * TT_ADAM.f_c8[j];
                    if (v > cv) { cv = v; cj = j; }
                }
                double h = cv - s1 * L.cq[0][i] - s2 * L.cq[1][i] - s3 * L.cq[2][i] - s4 * L.cq[3][i]
                           + mu * L.dv[i] + rho * L.adv[i] - L.Fv[i];
                if (h > best_h) { best_h = h; bi = i; bj = cj; bc = sgnA * TT_ADAM.f_c1[cj]; }
            }
            val += wn * (eta * t_opt + rho * L.dm_lo - nu * L.qf_hi * L.al.hi - best_h);
            grad[NV*ki+0]  = wn * (t_opt - bc * L.c_half[bi]);
            grad[NV*ki+1]  = wn * (-bc * L.s_half[bi]);
            grad[NV*ki+2]  = wn * (-L.dv[bi]);
            grad[NV*ki+3]  = wn * (L.dm_lo - L.adv[bi]);
            grad[NV*ki+4]  = wn * (-L.qf_hi * L.al.hi + TT_ADAM.f_c1sq[bj] * L.phis[bi]);
            grad[NV*ki+5]  = wn * TT_ADAM.f_c2[bj];
            grad[NV*ki+6]  = wn * L.cq[0][bi];
            grad[NV*ki+7]  = wn * TT_ADAM.f_c4[bj];
            grad[NV*ki+8]  = wn * L.cq[1][bi];
            grad[NV*ki+9]  = wn * TT_ADAM.f_c6[bj];
            grad[NV*ki+10] = wn * L.cq[2][bi];
            grad[NV*ki+11] = wn * TT_ADAM.f_c8[bj];
            grad[NV*ki+12] = wn * L.cq[3][bi];
        }
        for (int q = 0; q < Q_active; ++q) {
            int ok = 5 + 2 * q, os = 6 + 2 * q;
            if (q == 0) {
                double kh0 = 0, sh0 = 0;
                for (int ki = 0; ki < K; ++ki) { kh0 += Cmat_d[0][ki] * x[NV*ki+ok]; sh0 += Cmat_d[0][ki] * x[NV*ki+os]; }
                int bm = 1; double bsp = -1e30, bkm = 0;
                for (int m = 1; m <= K; ++m) {
                    double kh = 0, sh = 0;
                    for (int ki = 0; ki < K; ++ki) { kh += Cmat_d[m][ki] * x[NV*ki+ok]; sh += Cmat_d[m][ki] * x[NV*ki+os]; }
                    double v = sh + std::fabs(kh);
                    if (v > bsp) { bsp = v; bm = m; bkm = kh; }
                }
                val -= t_opt * t_opt * (kh0 + sh0) + (1.0 - t_opt * t_opt) * bsp;
                double sgn = (bkm >= 0.0) ? 1.0 : -1.0;
                for (int ki = 0; ki < K; ++ki) {
                    grad[NV*ki+ok] -= t_opt * t_opt * Cmat_d[0][ki] + (1.0 - t_opt * t_opt) * sgn * Cmat_d[bm][ki];
                    grad[NV*ki+os] -= t_opt * t_opt * Cmat_d[0][ki] + (1.0 - t_opt * t_opt) * Cmat_d[bm][ki];
                }
            } else {
                int bm = 0; double bsp = -1e30, bkm = 0;
                for (int m = 0; m <= K; ++m) {
                    double kh = 0, sh = 0;
                    for (int ki = 0; ki < K; ++ki) { kh += Cmat_d[m][ki] * x[NV*ki+ok]; sh += Cmat_d[m][ki] * x[NV*ki+os]; }
                    double v = sh + std::fabs(kh);
                    if (v > bsp) { bsp = v; bm = m; bkm = kh; }
                }
                val -= bsp;
                double sgn = (bkm >= 0.0) ? 1.0 : -1.0;
                for (int ki = 0; ki < K; ++ki) {
                    grad[NV*ki+ok] -= sgn * Cmat_d[bm][ki];
                    grad[NV*ki+os] -= Cmat_d[bm][ki];
                }
            }
        }
        if (val > best_val) { best_val = val; best_x = x; }
        double lr = 0.13 / (1.0 + 0.0025 * step);
        for (int j = 0; j < NV * K; ++j) {
            if (scales[j] == 0.0) continue;
            double gj = grad[j] * n * scales[j];
            m_acc[j] = 0.8 * m_acc[j] + 0.2 * gj;
            v_acc[j] = 0.98 * v_acc[j] + 0.02 * gj * gj;
            x[j] += lr * scales[j] * m_acc[j] / (std::sqrt(std::max(0.0, v_acc[j])) + 1e-12);
        }
        for (int ki = 0; ki < K; ++ki) {
            if (x[NV*ki+3] < 0.0) x[NV*ki+3] = 0.0;
            if (x[NV*ki+4] < 0.0) x[NV*ki+4] = 0.0;
        }
    }

    // Sanitize witnesses into exact finite dyadic rationals with rho >= 0, nu >= 0, inactive harmonics = 0!
    for (int ki = 0; ki < K; ++ki) {
        for (int j = 0; j < NV; ++j)
            if (!std::isfinite(best_x[NV*ki+j])) best_x[NV*ki+j] = 0.0;
        if (best_x[NV*ki+3] < 0.0) best_x[NV*ki+3] = 0.0;
        if (best_x[NV*ki+4] < 0.0) best_x[NV*ki+4] = 0.0;
        for (int q = Q_active; q < MAX_Q; ++q) {
            best_x[NV*ki + 5 + 2*q] = 0.0;
            best_x[NV*ki + 6 + 2*q] = 0.0;
        }
    }

    // =========================================================================
    // Step 2: 100% STRICT FE_UPWARD INTERVAL VERIFICATION OVER THE ENTIRE BOX!
    // =========================================================================
    const StrictThetaTable &TT = (fine && Q_active >= 3) ? TT_FINE : TT_MED;
    std::vector<double> const_th(Q_active >= 2 ? TT.N : 0);

    double total_lo = 0.0;

    for (int ki = 0; ki < K; ++ki) {
        const auto &L = lags[ki];
        double eta = best_x[NV*ki+0], lam = best_x[NV*ki+1], mu = best_x[NV*ki+2];
        double rho = best_x[NV*ki+3], nu  = best_x[NV*ki+4];
        double k1 = best_x[NV*ki+5],  s1 = best_x[NV*ki+6];
        double k2 = best_x[NV*ki+7],  s2 = best_x[NV*ki+8];
        double k3 = best_x[NV*ki+9],  s3 = best_x[NV*ki+10];
        double k4 = best_x[NV*ki+11], s4 = best_x[NV*ki+12];

        // Precompute strict upper bound on -sum_{q=1}^Q k_q * cos(2q * Theta_j) ONCE per lag (only needed for Q >= 2!)
        if (Q_active >= 2) {
            for (int j = 0; j < TT.N; ++j) {
                I csum = -I(k1) * TT.c2[j] - I(k2) * TT.c4[j];
                if (Q_active >= 3) csum = csum - I(k3) * TT.c6[j];
                if (Q_active >= 4) csum = csum - I(k4) * TT.c8[j];
                const_th[j] = csum.hi;
            }
        }

        // Adaptive 1D interval branch-and-bound on phi in [L.phi_lo, L.phi_hi] to eliminate ALL phi-wrapping!
        auto eval_h_hi = [&](double pa, double pb) -> double {
            I P(pa, pb);
            I half_P = P * I(0.5);
            I A_iv = I(eta) * iv::cos_i(half_P) + I(lam) * iv::sin_i(half_P);
            double absA_hi = std::max(-A_iv.lo, A_iv.hi);
            double nu_pa = mul_dn(nu, pa);
            double cv_hi;
            if (Q_active <= 1) {
                // EXACT O(1) CLOSED-FORM QUADRATIC MAX over c = cos(theta) in [0, 1]!
                // |A|*c - nu*phi*c^2 - k1*cos(2*theta) = k1 + |A|*c - (nu*phi + 2*k1)*c^2
                // Since c >= 0, c^2 >= 0, upper-bounded pointwise by k1 + absA_hi*c - b_lo*c^2!
                double k1_eff = (Q_active == 1) ? k1 : 0.0;
                double b_lo = add_dn(nu_pa, mul_dn(2.0, k1_eff));
                double q_max_hi;
                if (b_lo <= 0.0 || absA_hi >= mul_up(2.0, b_lo)) {
                    q_max_hi = sub_up(absA_hi, b_lo);
                } else {
                    q_max_hi = div_up(mul_up(absA_hi, absA_hi), mul_dn(4.0, b_lo));
                }
                cv_hi = add_up(k1_eff, q_max_hi);
            } else {
                cv_hi = -1e30;
                for (int j = 0; j < TT.N; ++j) {
                    double v = add_up(sub_up(mul_up(absA_hi, TT.c1_hi[j]), mul_dn(nu_pa, TT.c1sq_lo[j])), const_th[j]);
                    if (v > cv_hi) cv_hi = v;
                }
            }
            I s_pen(0.0);
            if (Q_active >= 1) s_pen = s_pen - I(s1) * iv::cos_i(P);
            if (Q_active >= 2) s_pen = s_pen - I(s2) * iv::cos_i(P * I(2.0));
            if (Q_active >= 3) s_pen = s_pen - I(s3) * iv::cos_i(P * I(3.0));
            if (Q_active >= 4) s_pen = s_pen - I(s4) * iv::cos_i(P * I(4.0));
            I d_iv = P - L.al;
            I lin = I(mu) * d_iv + I(rho) * iv::abs_i(d_iv);
            double F_lo = F_al_lb_iv(L.al, pa, pb);
            return sub_up(add_up(add_up(cv_hi, s_pen.hi), lin.hi), F_lo);
        };

        // Track best POINT evaluation h_best_pt using the EXACT SAME eval_h_hi(p, p)!
        // That way 1D phi-B&B stops as soon as PHI-WRAPPING drops below tol (never fights theta-bin width!).
        double h_best_pt = -1e30;
        for (int i = 0; i <= 32; ++i) {
            double p = L.phi_lo + (L.phi_hi - L.phi_lo) * i / 32.0;
            double vp = eval_h_hi(p, p);
            if (vp > h_best_pt) h_best_pt = vp;
        }
        double scale_ref = std::max(1e-12, B_ub_hint);
        double tol = fine ? std::min(1e-4, 0.002 * scale_ref) : std::min(1e-3, 0.01 * scale_ref);
        tol = std::max(1e-10, tol);
        struct PSeg { double a, b; int dep; };
        std::vector<PSeg> pstack;
        pstack.reserve(64);
        // Seed with exact contiguous partition split around L.al
        double lo_end = std::min(L.phi_hi, L.al.lo);
        double hi_beg = std::max(L.phi_lo, L.al.hi);
        const int NS0 = 16;
        if (lo_end > L.phi_lo) {
            double prev = L.phi_lo;
            for (int i = 1; i <= NS0; ++i) {
                double nxt = (i == NS0) ? lo_end : (L.phi_lo + (lo_end - L.phi_lo) * i / NS0);
                if (nxt > prev) { pstack.push_back({prev, nxt, 0}); prev = nxt; }
            }
        }
        if (hi_beg > lo_end) pstack.push_back({lo_end, hi_beg, 0});
        if (L.phi_hi > hi_beg) {
            double prev = hi_beg;
            for (int i = 1; i <= NS0; ++i) {
                double nxt = (i == NS0) ? L.phi_hi : (hi_beg + (L.phi_hi - hi_beg) * i / NS0);
                if (nxt > prev) { pstack.push_back({prev, nxt, 0}); prev = nxt; }
            }
        }
        double max_h_hi = -1e30;
        const int MAX_PDEP = fine ? 10 : 8;
        while (!pstack.empty()) {
            PSeg s = pstack.back(); pstack.pop_back();
            double hi_v = eval_h_hi(s.a, s.b);
            if (hi_v <= h_best_pt + tol || s.dep >= MAX_PDEP || sub_up(s.b, s.a) <= 1e-8) {
                if (hi_v > max_h_hi) max_h_hi = hi_v;
            } else {
                double mid = 0.5 * (s.a + s.b);
                if (mid > s.a && mid < s.b) {
                    double vm = eval_h_hi(mid, mid);
                    if (vm > h_best_pt) h_best_pt = vm;
                    if (hi_v <= h_best_pt + tol) {
                        if (hi_v > max_h_hi) max_h_hi = hi_v;
                    } else {
                        pstack.push_back({s.a, mid, s.dep + 1});
                        pstack.push_back({mid, s.b, s.dep + 1});
                    }
                } else {
                    if (hi_v > max_h_hi) max_h_hi = hi_v;
                }
            }
        }

        // Lag-k contribution (strictly rounded DOWN!):
        //   (w / n) * (min(eta*t_lo, eta*t_hi) + rho*dm_lo - nu*qf_hi*al.hi - max_h_hi)
        double eta_t_lo = std::min(mul_dn(eta, t_lo), mul_dn(eta, t_hi));
        double rho_dm_lo = mul_dn(rho, L.dm_lo);
        double nu_qf_hi = mul_up(nu, mul_up(L.qf_hi, L.al.hi));
        double lag_inner_lo = sub_dn(sub_dn(add_dn(eta_t_lo, rho_dm_lo), nu_qf_hi), max_h_hi);
        double wn_lo = (I(L.w) / I(static_cast<double>(n))).lo;
        double wn_hi = (I(L.w) / I(static_cast<double>(n))).hi;
        double lag_contrib_lo = (lag_inner_lo >= 0.0) ? mul_dn(wn_lo, lag_inner_lo) : mul_dn(wn_hi, lag_inner_lo);
        total_lo = add_dn(total_lo, lag_contrib_lo);
    }

    // Strict upper bound on ALL spectral penalties (q = 1 .. Q_active) subtracted from total_lo!
    for (int q = 0; q < Q_active; ++q) {
        int ok = 5 + 2 * q, os = 6 + 2 * q;
        if (q == 0) {
            I kh0(0.0), sh0(0.0);
            for (int ki = 0; ki < K; ++ki) {
                kh0 = kh0 + Cmat_iv[0][ki] * I(best_x[NV*ki+ok]);
                sh0 = sh0 + Cmat_iv[0][ki] * I(best_x[NV*ki+os]);
            }
            double bsp_hi = -1e30;
            for (int m = 1; m <= K; ++m) {
                I kh(0.0), sh(0.0);
                for (int ki = 0; ki < K; ++ki) {
                    kh = kh + Cmat_iv[m][ki] * I(best_x[NV*ki+ok]);
                    sh = sh + Cmat_iv[m][ki] * I(best_x[NV*ki+os]);
                }
                double v_hi = (sh + iv::abs_i(kh)).hi;
                if (v_hi > bsp_hi) bsp_hi = v_hi;
            }
            // Exact upper bound on t^2*(kh0 + sh0) + (1 - t^2)*bsp over t in [t_lo, t_hi]:
            // Affine in s = t^2 in [s_lo, s_hi] subset [0, 1], so max is at s = s_lo or s = s_hi!
            double s_lo = mul_dn(t_lo, t_lo);
            double s_hi = std::min(1.0, mul_up(t_hi, t_hi));
            double c0_hi = (kh0 + sh0).hi;
            I pen1 = I(s_lo) * I(c0_hi) + (I(1.0) - I(s_lo)) * I(bsp_hi);
            I pen2 = I(s_hi) * I(c0_hi) + (I(1.0) - I(s_hi)) * I(bsp_hi);
            double pen_hi = std::max(pen1.hi, pen2.hi);
            total_lo = sub_dn(total_lo, pen_hi);
        } else {
            double bsp_hi = -1e30;
            for (int m = 0; m <= K; ++m) {
                I kh(0.0), sh(0.0);
                for (int ki = 0; ki < K; ++ki) {
                    kh = kh + Cmat_iv[m][ki] * I(best_x[NV*ki+ok]);
                    sh = sh + Cmat_iv[m][ki] * I(best_x[NV*ki+os]);
                }
                double v_hi = (sh + iv::abs_i(kh)).hi;
                if (v_hi > bsp_hi) bsp_hi = v_hi;
            }
            total_lo = sub_dn(total_lo, bsp_hi);
        }
    }
    return total_lo;
}

// ============================================================================
// 5. ADAPTIVE 2D QUADTREE CERTIFIER FOR ONE INTEGER N
// ============================================================================
struct Box { double t_lo, t_hi, M_lo, M_hi; int depth; };

bool certify_one_N(int n, bool verbose_fail = true) {
    double t0_wall = omp_get_wtime();

    // REGION A: 0 < M <= M0(n), ALL t in (0, 1] via EXACT PER-LAG PARSEVAL HESSIAN BOUND!
    // Bisect dynamically for a large strictly passing M0 in [0.005, 0.45]:
    double mL = 0.005, mR = 0.45;
    double regA_lhs = 0.0, regA_rhs = 0.0;
    if (!certify_regionA_hessian(n, mL, regA_lhs, regA_rhs)) {
        std::printf("N=%2d: FAIL Region A Hessian (even at M0=%.5f: lhs=%.5f <= rhs=%.5f)\n", n, mL, regA_lhs, regA_rhs);
        return false;
    }
    for (int it = 0; it < 20; ++it) {
        double mm = 0.5 * (mL + mR);
        double l_tmp, r_tmp;
        if (certify_regionA_hessian(n, mm, l_tmp, r_tmp)) mL = mm;
        else mR = mm;
    }
    // Back off slightly (99%) for clean numerical margin, and strictly re-verify!
    double M0 = mul_dn(0.99, mL);
    if (!certify_regionA_hessian(n, M0, regA_lhs, regA_rhs)) {
        std::printf("N=%2d: FAIL Region A Hessian re-verify (M0=%.5f: lhs=%.5f <= rhs=%.5f)\n", n, M0, regA_lhs, regA_rhs);
        return false;
    }

    // REGION B: 0 < t <= T0(n), M in [M0, pi] via ZERO-DIVISION k=1 CAUCHY-SCHWARZ BOUND!
    //   sum |phi_{j,1} - al_1| >= 4*M0  and  sum phi_{j,1} = 2*pi
    //   => A_N / N^2 >= (1/N^2) * (1/al_1^2) * (4*M0)^2 / (2*pi) = 2 * M0^2 / pi^3
    //   => B_N / N^2 = t * (S/N) <= T0 * pi   (since |u_j| <= pi => S = -sum u_j sin(th_j) <= pi*N!)
    I pi = iv::pi_i();
    I A_regB_iv = (I(2.0) * iv::sq(I(M0))) / (iv::sq(pi) * pi);
    double T0 = div_dn(A_regB_iv.lo, mul_up(2.0, pi.hi)); // 2x strict safety factor!
    if (!(A_regB_iv.lo > mul_up(T0, pi.hi))) {
        std::printf("N=%2d: FAIL Region B zero-div!\n", n);
        return false;
    }

    // REGION C: Exact 2D quadtree over [T0, t_pack(c_t1, n)] x [M0, pi_hi]
    double c_t1 = c_eq_lo_iv(1.0, n);
    double t_top = t_pack_ub_iv(c_t1, n);
    double pi_hi = pi.hi;

    std::vector<double> te;
    te.push_back(T0);
    // Geometric t-grid from T0 up to 0.08 (step factor ~1.6x so boxes start tight!)
    {
        double tv = T0;
        while (tv * 1.6 < std::min(0.08, t_top)) {
            tv = std::min(0.08, tv * 1.6);
            te.push_back(tv);
        }
        if (0.08 > te.back() && 0.08 < t_top) te.push_back(0.08);
    }
    double t_lin_start = te.back();
    const int NT_LIN = (n <= 14) ? 24 : 12;
    for (int i = 1; i <= NT_LIN; ++i)
        te.push_back((i == NT_LIN) ? t_top : (t_lin_start + (t_top - t_lin_start) * i / NT_LIN));

    std::vector<double> Me;
    Me.push_back(M0);
    for (double m_step : {0.13, 0.22, 0.35}) {
        if (m_step > Me.back() && m_step < pi_hi) Me.push_back(m_step);
    }
    double m_lin_start = Me.back();
    const int NM_LIN = (n <= 14) ? 14 : 8;
    for (int j = 1; j <= NM_LIN; ++j)
        Me.push_back((j == NM_LIN) ? pi_hi : (m_lin_start + (pi_hi - m_lin_start) * j / NM_LIN));

    std::vector<Box> init_boxes;
    for (size_t i = 0; i + 1 < te.size(); ++i)
        for (size_t j = 0; j + 1 < Me.size(); ++j)
            init_boxes.push_back({te[i], te[i + 1], Me[j], Me[j + 1], 0});

    if (n <= 14 && verbose_fail) {
        std::printf("  [N=%d start] M0=%.5f (%.4f>%.4f) T0=%.3e init_boxes=%zu\n",
                    n, M0, regA_lhs, regA_rhs, T0, init_boxes.size());
        std::fflush(stdout);
    }

    std::atomic<int> cnt_infeas{0}, cnt_B1{0}, cnt_spec{0}, cnt_splits{0}, cnt_fail{0};
    double global_min_ratio = 1e9;

    std::vector<Box> wave = std::move(init_boxes);
    const int MAX_DEPTH = 13;

    while (!wave.empty() && cnt_fail.load() <= 5) {
        std::vector<Box> next_wave;
        double wave_t0 = omp_get_wtime();
        int cur_dep = wave[0].depth;

        #pragma omp parallel
        {
            iv::init_round_up();
            double local_min = 1e9;
            std::vector<Box> local_next;

            #pragma omp for schedule(dynamic, 1)
            for (int bi = 0; bi < (int)wave.size(); ++bi) {
                if (cnt_fail.load() > 5) continue;
                Box B = wave[bi];
                double c_lo = c_eq_lo_iv(B.t_hi, n);
                double M_max_b = sub_up(pi_hi, mul_dn(0.5, c_lo));
                if (B.M_lo > M_max_b) { cnt_infeas++; continue; }
                double M_hi_eff = std::min(B.M_hi, M_max_b);
                if (B.t_lo > t_max_fast_iv(M_hi_eff, c_lo, n)) { cnt_infeas++; continue; }
                if (B.t_lo > 0.52 * M_hi_eff && B.t_lo > t_max_abel_iv(M_hi_eff, c_lo, n)) {
                    cnt_infeas++;
                    continue;
                }

                // Exact boundary tightening: raise M_lo if t_max_fast(M_lo, c_lo) < t_lo!
                double M_lo_eff = B.M_lo;
                if (t_max_fast_iv(M_lo_eff, c_lo, n) < B.t_lo) {
                    double m_lo_b = M_lo_eff, m_hi_b = M_hi_eff;
                    for (int it = 0; it < 14; ++it) {
                        double mm = 0.5 * (m_lo_b + m_hi_b);
                        if (t_max_fast_iv(mm, c_lo, n) < B.t_lo) m_lo_b = mm;
                        else m_hi_b = mm;
                    }
                    if (m_lo_b > B.M_lo && t_max_fast_iv(m_lo_b, c_lo, n) < B.t_lo)
                        M_lo_eff = m_lo_b;
                }

                // Tier 1: Fast B1_strict_iv > 1
                double b1 = B1_strict_iv(n, M_hi_eff, c_lo);
                if (b1 > 1.0) {
                    cnt_B1++;
                    if (b1 < local_min) local_min = b1;
                    continue;
                }

                // Tier 2: Strict Abel S_ub + Q-harmonic Spectral A_lb!
                bool certified = false;
                double best_r = 0.0;
                double A_lb = 0.0, B_ub = 1.0;
                bool skip_to_split = (n <= 18 && B.depth < 6 && B.t_hi > 1.30 * B.t_lo);
                if (!skip_to_split) {
                    double S_ub = S_abel_strict_iv(n, B.t_lo, B.t_hi, M_hi_eff, c_lo, false);
                    B_ub = mul_up(B.t_hi, S_ub);

                    // Fast pass: Q = 1 (exact O(1) quadratic in cos(theta)!) or Q = 0 for n >= 40
                    int q_fast = (n >= 40) ? 0 : 1;
                    A_lb = A_spec_strict_iv(n, B.t_lo, B.t_hi, M_lo_eff, M_hi_eff, c_lo, B_ub, q_fast, 1200, false);
                    if (A_lb > B_ub) {
                        certified = true;
                        best_r = div_dn(A_lb, B_ub);
                    } else if (n <= 25 && B.t_hi <= 1.10 * B.t_lo && (A_lb > 0.78 * B_ub || B.depth >= 6)) {
                        if (B.t_lo > 0.45 * M_hi_eff && B.t_lo > t_max_abel_iv(M_hi_eff, c_lo, n)) {
                            cnt_infeas++;
                            continue;
                        }
                        // Mid pass: Q = 2 with TT_MED (6x faster than Q=4 + TT_FINE!)
                        S_ub = S_abel_strict_iv(n, B.t_lo, B.t_hi, M_hi_eff, c_lo, true);
                        B_ub = mul_up(B.t_hi, S_ub);
                        A_lb = A_spec_strict_iv(n, B.t_lo, B.t_hi, M_lo_eff, M_hi_eff, c_lo, B_ub, 2, 1800, false);
                        if (A_lb > B_ub) {
                            certified = true;
                            best_r = div_dn(A_lb, B_ub);
                        } else if (n <= 14 && (A_lb > 0.90 * B_ub || B.depth >= 8)) {
                            // Full Q = 4 + TT_FINE only on the toughest boxes!
                            A_lb = A_spec_strict_iv(n, B.t_lo, B.t_hi, M_lo_eff, M_hi_eff, c_lo, B_ub, 4, 3500, true);
                            if (A_lb > B_ub) {
                                certified = true;
                                best_r = div_dn(A_lb, B_ub);
                            }
                        }
                    }
                }

                if (certified) {
                    cnt_spec++;
                    if (best_r < local_min) local_min = best_r;
                    continue;
                }

                if (B.depth >= MAX_DEPTH) {
                    cnt_fail++;
                    if (verbose_fail) {
                        #pragma omp critical
                        std::printf("  [FAIL] N=%d dep=%d box [%.5f,%.5f]x[%.5f,%.5f]: A_lb=%.6f <= B_ub=%.6f (ratio=%.5f)\n",
                                    n, B.depth, B.t_lo, B.t_hi, M_lo_eff, M_hi_eff, A_lb, B_ub, A_lb / B_ub);
                        std::fflush(stdout);
                    }
                    continue;
                }
                cnt_splits++;
                double rel_t = div_up(mul_up(2.0, sub_up(B.t_hi, B.t_lo)), std::max(1e-9, B.t_lo));
                double rel_M = div_up(sub_up(M_hi_eff, M_lo_eff), std::max(1e-9, M_lo_eff));
                if (rel_t >= rel_M) {
                    double tm = 0.5 * (B.t_lo + B.t_hi);
                    local_next.push_back({B.t_lo, tm, M_lo_eff, M_hi_eff, B.depth + 1});
                    local_next.push_back({tm, B.t_hi, M_lo_eff, M_hi_eff, B.depth + 1});
                } else {
                    double Mm = 0.5 * (M_lo_eff + M_hi_eff);
                    local_next.push_back({B.t_lo, B.t_hi, M_lo_eff, Mm, B.depth + 1});
                    local_next.push_back({B.t_lo, B.t_hi, Mm, M_hi_eff, B.depth + 1});
                }
            }
            #pragma omp critical
            {
                if (local_min < global_min_ratio) global_min_ratio = local_min;
                next_wave.insert(next_wave.end(), local_next.begin(), local_next.end());
            }
        }
        if (n <= 14 && verbose_fail) {
            std::printf("    [N=%d dep=%2d] in=%zu -> next=%zu (%.2fs)\n",
                        n, cur_dep, wave.size(), next_wave.size(), omp_get_wtime() - wave_t0);
            std::fflush(stdout);
        }
        wave = std::move(next_wave);
    }

    double dt = omp_get_wtime() - t0_wall;
    bool ok = (cnt_fail.load() == 0);
    std::printf("N=%2d: %s | RegA(M0=%.4f): %.4f>%.4f RegB(T0=%.2e) | infeas=%d B1=%d spec=%d splits=%d fail=%d | min_r=%.5f | %.2fs\n",
                n, ok ? "CERTIFIED" : "FAILED   ", M0, regA_lhs, regA_rhs, T0,
                cnt_infeas.load(), cnt_B1.load(), cnt_spec.load(), cnt_splits.load(), cnt_fail.load(),
                global_min_ratio, dt);
    std::fflush(stdout);
    return ok;
}

// ============================================================================
// 6. SANITY & NEGATIVE-CONTROL TESTS (SOUNDNESS + NON-TRIVIALITY VERIFICATION)
// ============================================================================
bool run_sanity_tests() {
    std::printf("Running soundness sanity checks on 24 random asymmetric configurations (N=13, 14, 20)...\n");
    auto g_d = [](double p) { double s = std::sin(0.5*p); return std::cos(0.5*p)/(4.0*s*s); };
    unsigned int seed = 1234567u;
    auto rand01 = [&]() { seed = seed * 1664525u + 1013904223u; return (seed >> 8) * (1.0 / 16777216.0); };
    int checked = 0;
    for (int n : {13, 14, 20}) {
        for (int trial = 0; trial < 8; ++trial) {
            // Generate random strictly increasing angles on [0, 2pi), rotate so Z = r > 0!
            std::vector<double> gaps(n);
            double sumg = 0.0;
            for (int j = 0; j < n; ++j) {
                gaps[j] = 0.25 + rand01() * (1.0 + 3.0 * (j < n / 2 ? 1.0 : 0.2));
                sumg += gaps[j];
            }
            std::vector<double> th(n);
            th[0] = 0.0;
            for (int j = 1; j < n; ++j) th[j] = th[j - 1] + TWO_PI_D * gaps[j - 1] / sumg;
            double sx = 0.0, sy = 0.0;
            for (double a : th) { sx += std::cos(a); sy += std::sin(a); }
            double r = std::hypot(sx, sy);
            if (r < 1e-4) continue;
            double psi = std::atan2(sy, sx);
            for (double &a : th) a -= psi;
            // Re-sort modulo 2*pi to [0, 2pi)
            for (double &a : th) { a = std::fmod(a, TWO_PI_D); if (a < 0.0) a += TWO_PI_D; }
            std::sort(th.begin(), th.end());

            double t_true = r / n;
            double dmin = TWO_PI_D;
            for (int j = 0; j < n; ++j) {
                double d = (j + 1 < n) ? (th[j + 1] - th[j]) : (th[0] + TWO_PI_D - th[j]);
                if (d < dmin) dmin = d;
            }
            double c_true = n * dmin;
            // Shift alpha_0 so max u + min u = 0
            std::vector<double> u(n);
            double umin = 1e9, umax = -1e9;
            for (int j = 0; j < n; ++j) {
                u[j] = th[j] - TWO_PI_D * j / n;
                if (u[j] < umin) umin = u[j];
                if (u[j] > umax) umax = u[j];
            }
            double shift = 0.5 * (umin + umax);
            for (double &uj : u) uj -= shift;
            double M_true = 0.5 * (umax - umin);
            double S_true = 0.0;
            for (int j = 0; j < n; ++j) S_true -= u[j] * std::sin(th[j]);
            double A_true = 0.0;
            int K = n / 2;
            for (int k = 1; k <= K; ++k) {
                double w = (n % 2 == 0 && k == K) ? 0.5 : 1.0;
                double al = TWO_PI_D * k / n;
                for (int j = 0; j < n; ++j) {
                    double phi = (j + k < n) ? (th[j + k] - th[j]) : (th[j + k - n] + TWO_PI_D - th[j]);
                    double d = phi - al;
                    if (std::fabs(d) > 1e-12) A_true += w * (g_d(al) - g_d(phi)) * d;
                }
            }
            double A_norm = A_true / (n * n);
            double S_norm = S_true / n;

            // Test strict bounds on a tiny enclosing box around (t_true, M_true) using c_lo = 0.999 * c_true!
            double c_lo = mul_dn(0.999, c_true);
            double t_lo = mul_dn(0.999, t_true), t_hi = std::min(1.0, mul_up(1.001, t_true));
            double M_lo = mul_dn(0.999, M_true), M_hi = std::min(iv::pi_i().hi, mul_up(1.001, M_true));
            double tmax_f = t_max_fast_iv(M_hi, c_lo, n);
            double tmax_a = t_max_abel_iv(M_hi, c_lo, n);
            double S_ub = S_abel_strict_iv(n, t_lo, t_hi, M_hi, c_lo, true);
            double A_lb = A_spec_strict_iv(n, t_lo, t_hi, M_lo, M_hi, c_lo, std::max(1e-6, t_hi * S_ub), 4, 1500, true);
            if (!(t_true <= tmax_f + 1e-12 && t_true <= tmax_a + 1e-12 &&
                  S_norm <= S_ub + 1e-12 && A_lb <= A_norm + 1e-12)) {
                std::fprintf(stderr, "SANITY VIOLATION! N=%d trial=%d: t=%.6f<=%.6f,%.6f S=%.6f<=%.6f A=%.6f>=%.6f\n",
                             n, trial, t_true, tmax_f, tmax_a, S_norm, S_ub, A_norm, A_lb);
                return false;
            }
            checked++;
        }
    }
    std::printf("  [PASS] All %d / %d random asymmetric configs satisfied t<=t_max_abel, S/N<=S_ub, A_lb<=A/N^2!\n", checked, checked);

    // Negative control: evaluate exact Salo-Yoder non-regular equilibria N8_nr1 and N8_nr2!
    // Every single bound MUST enclose them faithfully (c_eq_lo <= c_true, t_true <= t_max_abel,
    // S_norm <= S_ub, A_lb <= A_norm = B_norm <= B_ub, and A_lb <= B_ub so NEITHER can be falsely pruned!).
    std::printf("Running negative control on actual Salo-Yoder equilibria N8_nr1 and N8_nr2...\n");
    std::vector<std::pair<std::string, std::vector<double>>> sy8 = {
        {"N8_nr1", {0.270304743886, 0.832053241521, 1.472316335674, 2.336105869361, 3.947079437818, 4.810868971506, 5.451132065659, 6.012880563294}},
        {"N8_nr2", {0.213454208670, 0.654117256286, 1.144794571732, 1.771410922385, 4.511774384795, 5.138390735448, 5.629068050894, 6.069731098509}}
    };
    for (const auto &kv : sy8) {
        const auto &th = kv.second;
        int n = (int)th.size();
        double sx = 0.0, sy = 0.0;
        for (double a : th) { sx += std::cos(a); sy += std::sin(a); }
        double t_true = std::hypot(sx, sy) / n;
        double dmin = TWO_PI_D;
        for (int j = 0; j < n; ++j) {
            double d = (j + 1 < n) ? (th[j + 1] - th[j]) : (th[0] + TWO_PI_D - th[j]);
            if (d < dmin) dmin = d;
        }
        double c_true = n * dmin;
        std::vector<double> u(n);
        double umin = 1e9, umax = -1e9;
        for (int j = 0; j < n; ++j) {
            u[j] = th[j] - TWO_PI_D * j / n;
            if (u[j] < umin) umin = u[j];
            if (u[j] > umax) umax = u[j];
        }
        double shift = 0.5 * (umin + umax);
        for (double &uj : u) uj -= shift;
        double M_true = 0.5 * (umax - umin);
        double S_true = 0.0;
        for (int j = 0; j < n; ++j) S_true -= u[j] * std::sin(th[j]);
        double A_true = 0.0;
        for (int k = 1; k <= n / 2; ++k) {
            double w = (n % 2 == 0 && k == n / 2) ? 0.5 : 1.0;
            double al = TWO_PI_D * k / n;
            for (int j = 0; j < n; ++j) {
                double phi = (j + k < n) ? (th[j + k] - th[j]) : (th[j + k - n] + TWO_PI_D - th[j]);
                double d = phi - al;
                if (std::fabs(d) > 1e-12) A_true += w * (g_d(al) - g_d(phi)) * d;
            }
        }
        double A_norm = A_true / (n * n), B_norm = t_true * (S_true / n);
        double t_lo = mul_dn(0.999, t_true), t_hi = mul_up(1.001, t_true);
        double M_lo = mul_dn(0.999, M_true), M_hi = mul_up(1.001, M_true);
        double c_lo = c_eq_lo_iv(t_hi, n);
        double tmax = t_max_abel_iv(M_hi, c_lo, n);
        double b1 = B1_strict_iv(n, M_hi, c_lo);
        double S_ub = S_abel_strict_iv(n, t_lo, t_hi, M_hi, c_lo, true);
        double B_ub = mul_up(t_hi, S_ub);
        double A_lb = A_spec_strict_iv(n, t_lo, t_hi, M_lo, M_hi, c_lo, B_ub, 4, 3000, true);
        std::printf("  %s: t=%.5f<=%.5f c_lo=%.4f<=%.4f B1=%.4f | A_lb=%.5f <= A_eq=%.5f ~= B_eq=%.5f <= B_ub=%.5f\n",
                    kv.first.c_str(), t_true, tmax, c_lo, c_true, b1, A_lb, A_norm, B_norm, B_ub);
        if (!(c_lo <= c_true && t_true <= tmax && b1 <= 1.0 && A_lb <= A_norm + 1e-12 &&
              B_norm <= B_ub + 1e-12 && A_lb <= B_ub)) {
            std::fprintf(stderr, "FATAL NEGATIVE CONTROL FAILURE on %s!\n", kv.first.c_str());
            return false;
        }
    }
    std::printf("  [PASS] Negative controls N8_nr1 & N8_nr2 properly enclosed and NOT falsely pruned!\n");
    return true;
}

int main(int argc, char **argv) {
    if (!iv::self_test_rounding()) {
        std::fprintf(stderr, "FATAL: FE_UPWARD rounding self-test failed!\n");
        return 1;
    }
    TT_ADAM.init(32);
    TT_MED.init(256);
    TT_FINE.init(1024);

    if (argc >= 2 && std::string(argv[1]) == "--sanity") {
        return run_sanity_tests() ? 0 : 1;
    }

    int n_start = (argc >= 2) ? std::atoi(argv[1]) : 13;
    int n_end   = (argc >= 3) ? std::atoi(argv[2]) : 79;

    std::printf("==================================================================================\n");
    std::printf("STRICT FE_UPWARD IEEE-754 INTERVAL CERTIFIER FOR PART A: N = %d .. %d\n", n_start, n_end);
    std::printf("OpenMP threads: %d | Zero libm trust | Zero symmetry assumptions\n", omp_get_max_threads());
    std::printf("==================================================================================\n");
    std::fflush(stdout);

    double t_all = omp_get_wtime();
    int total_ok = 0, total_n = 0;
    for (int n = n_start; n <= n_end; ++n) {
        total_n++;
        if (certify_one_N(n)) total_ok++;
    }
    std::printf("==================================================================================\n");
    std::printf("SUMMARY: %d / %d INTEGERS STRICTLY CERTIFIED in %.2fs!\n", total_ok, total_n, omp_get_wtime() - t_all);
    std::printf("==================================================================================\n");
    return (total_ok == total_n) ? 0 : 1;
}
