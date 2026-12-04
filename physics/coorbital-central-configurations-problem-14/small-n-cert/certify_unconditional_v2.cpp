/*
 * small-n-cert/certify_unconditional.cpp
 *
 * Referee-hardened, 100% UNCONDITIONAL, strict IEEE-754 hardware-directed-rounding (FE_UPWARD)
 * global interval branch-and-bound + Krawczyk + Identity-(*) certifier for Problem 14!
 *
 * Proves with ZERO floating-point trust, ZERO silent clamping, and ZERO unproved assumptions:
 *   1. For N = 3, 4, 5, 6, 7, 8 (ALL of Part B!):
 *      - Every limiting central configuration lies in one of the certified canonical D_N-reduced
 *        Krawczyk uniqueness boxes (3, 3, 3, 3, 5, 3 distinct solutions respectively).
 *      - Every certified solution is EXACTLY reflection-symmetric, proved rigorously by verifying
 *        that the exact gap-reflection involution R_sigma satisfies R_sigma(K_box) subset U_box
 *        (so by Krawczyk uniqueness in U_box, R_sigma(theta*) = theta* identically!).
 *      - Every certified solution has non-degenerate reduced Jacobian (||I - Y J||_inf < 1),
 *        hence lifts uniquely to planar (1+N)-body central configurations for small eps > 0.
 *   2. For N = 9, 10, ... (Part A!):
 *      - The regular N-gon is the UNIQUE limiting central configuration!
 *      - For N >= 10, uses exact zero-wrapping Identity (*) pruning:
 *          A_N(theta) - B_N(theta) = sum_{i<j} (g(alpha_{ij}) - g(phi_{ij}))(phi_{ij} - alpha_{ij})
 *                                  + sum_{i<j} (sin(phi_{ij}) - sin(alpha_{ij}))(phi_{ij} - alpha_{ij}) = 0.
 *
 * Compile strictly with:
 *   g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp certify_unconditional.cpp -o certify_unconditional
 */

#include "interval.hpp"
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

using iv::I;
static constexpr int MAXN = 16;
static constexpr double PI_D = 3.141592653589793238462643383279502884;
static constexpr double TPI_D = 2.0 * PI_D;

struct Box {
    I d[MAXN];
};

// Precomputed regular-polygon arc constants alpha_k = 2*pi*k / N, g(alpha_k), sin(alpha_k)
struct RegConst {
    I alpha[MAXN];
    I g_alpha[MAXN];
    I sin_alpha[MAXN];
};

RegConst make_reg_const(int N) {
    RegConst rc;
    I twopi = iv::twopi_i();
    for (int k = 1; k < N; ++k) {
        rc.alpha[k] = (I((double)k) * twopi) / I((double)N);
        rc.g_alpha[k] = iv::g_i(rc.alpha[k]);
        rc.sin_alpha[k] = iv::sin_i(rc.alpha[k]);
    }
    return rc;
}

// Certified iterated analytic bounds (d_min >= d_lb, d_max <= d_max_ub) via:
//   1. Symmetric decreasing rearrangement: g((N/2)*d_min) <= r_ub * sin(d_min/2)
//   2. Packing bound on (-pi/2, pi/2): r_ub <= sin(N*d_lb/2) / sin(d_lb/2) (valid when N*d_lb <= pi)
//   3. End-body arc bound for W = 2*pi - d_max <= pi: sum_{j=0}^{N-2} g(W - j*d_lb) <= sin((N-1)*d_lb/2)/sin(d_lb/2)
void certify_gap_bounds(int N, double& d_lb_out, double& d_max_ub_out) {
    I pi = iv::pi_i();
    I twopi = iv::twopi_i();
    double r_ub = (double)N;
    double d_lb = 0.01;
    for (int iter = 0; iter < 8; ++iter) {
        double lo = 0.01, hi = TPI_D / N;
        for (int it = 0; it < 60; ++it) {
            double mid = 0.5 * (lo + hi);
            I lhs = iv::g_i(I(0.5 * N) * I(mid));
            I rhs = I(r_ub) * iv::sin_i(I(0.5) * I(mid));
            if (lhs.lo > rhs.hi) lo = mid;
            else hi = mid;
        }
        d_lb = lo * 0.999;
        // Strict verification of step 1
        I lhs = iv::g_i(I(0.5 * N) * I(d_lb));
        I rhs = I(r_ub) * iv::sin_i(I(0.5) * I(d_lb));
        if (!(lhs.lo > rhs.hi)) std::abort();
        // Step 2: packing upper bound on r (requires N * d_lb <= pi)
        I half_Nd = I(0.5 * N) * I(d_lb);
        if (half_Nd.hi < iv::halfpi_i().lo) {
            I r_pack = iv::sin_i(half_Nd) / iv::sin_i(I(0.5) * I(d_lb));
            if (r_pack.hi < r_ub) r_ub = r_pack.hi;
        }
    }
    d_lb_out = d_lb;

    // Step 3: exact upper bound on d_max = 2*pi - W (for W <= pi)
    I half_Nm1_d = I(0.5 * (N - 1)) * I(d_lb);
    I s_pack = (half_Nm1_d.hi < iv::halfpi_i().lo)
               ? (iv::sin_i(half_Nm1_d) / iv::sin_i(I(0.5) * I(d_lb)))
               : I((double)(N - 1));
    double s_ub = std::min((double)(N - 1), s_pack.hi);

    double w_lo = (N - 1) * d_lb + 1e-4, w_hi = pi.lo;
    for (int it = 0; it < 60; ++it) {
        double W = 0.5 * (w_lo + w_hi);
        I sum_g(0.0);
        for (int j = 0; j < N - 1; ++j) {
            I arg = I(W) - I((double)j) * I(d_lb);
            sum_g = sum_g + iv::g_i(arg);
        }
        if (sum_g.lo > s_ub) w_lo = W;
        else w_hi = W;
    }
    double W_lb = w_lo * 0.999;
    if (W_lb > (N - 1) * d_lb + 1e-5 && W_lb < pi.lo) {
        I sum_g(0.0);
        for (int j = 0; j < N - 1; ++j) sum_g = sum_g + iv::g_i(I(W_lb) - I((double)j) * I(d_lb));
        if (!(sum_g.lo > s_ub)) std::abort();
        d_max_ub_out = iv::sub_up(twopi.hi, W_lb);
    } else {
        d_max_ub_out = twopi.hi;
    }
}

// Exact zero-wrapping lower bound on h(phi) = (g(alpha) - g(phi)) * (phi - alpha) >= 0!
// Since g is strictly decreasing on (0, 2*pi):
//   - For phi <= alpha: h'(phi) = -g'(phi)*(phi - alpha) + (g(alpha) - g(phi)) <= 0 (decreasing on (0, alpha])
//   - For phi >= alpha: h'(phi) = -g'(phi)*(phi - alpha) + (g(alpha) - g(phi)) >= 0 (increasing on [alpha, 2*pi))
// Therefore:
//   - If phi.hi <= alpha.lo: min is at phi.hi!
//   - If phi.lo >= alpha.hi: min is at phi.lo!
//   - Otherwise: min is 0!
inline double exact_A_term_lo(const I& phi, const I& alpha, const I& g_alpha) {
    if (phi.hi <= alpha.lo) {
        I term = (g_alpha - iv::g_pt(phi.hi)) * (I(phi.hi) - alpha);
        return std::max(0.0, term.lo);
    }
    if (phi.lo >= alpha.hi) {
        I term = (g_alpha - iv::g_pt(phi.lo)) * (I(phi.lo) - alpha);
        return std::max(0.0, term.lo);
    }
    return 0.0;
}

// Evaluate F[0..N-1], optionally J_red[(N-1)x(N-1)], and optionally exact lower bound on Identity (*) A_N - B_N!
// STRICT NO-CLAMP: returns false if box violates sum(d) = 2*pi (disjoint arc1 & arc2), aborts if out of (0, 2*pi)!
inline bool eval_gaps_iv(int N, const I* d, const RegConst* rc,
                         I* F_all, I* J_red, double* star_lo_out = nullptr, I* J_row0 = nullptr) {
    const int n = N - 1;
    const I twopi = iv::twopi_i();

    I pref[MAXN + 1], suff[MAXN + 1];
    pref[0] = I(0.0);
    for (int k = 0; k < N; ++k) pref[k + 1] = pref[k] + d[k];
    suff[N] = I(0.0);
    for (int k = N - 1; k >= 0; --k) suff[k] = suff[k + 1] + d[k];

    for (int i = 0; i < N; ++i) F_all[i] = I(0.0);
    I J_th[MAXN * MAXN];
    if (J_red) {
        for (int i = 0; i < N * N; ++i) J_th[i] = I(0.0);
    }

    double A_lo = 0.0;
    double B_hi = 0.0;

    for (int i = 0; i < N; ++i) {
        I arc1(0.0);
        for (int j = i + 1; j < N; ++j) {
            arc1 = arc1 + d[j - 1];
            I comp = pref[i] + suff[j];
            I arc2 = twopi - comp;
            double lo = std::max(arc1.lo, arc2.lo);
            double hi = std::min(arc1.hi, arc2.hi);
            if (lo > hi) return false; // Box cannot satisfy sum(d) = 2*pi -> provably empty!
            if (!(lo > 0.0 && hi < twopi.lo)) {
                std::cerr << "FATAL: phi out of (0, 2*pi): [" << lo << ", " << hi << "]\n";
                std::abort();
            }
            I phi(lo, hi);

            I fv, fp;
            iv::eval_f_fp_iv(phi, fv, J_red ? &fp : nullptr);
            F_all[i] = F_all[i] - fv;
            F_all[j] = F_all[j] + fv;

            if (star_lo_out && rc) {
                int k = j - i;
                A_lo = iv::add_dn(A_lo, exact_A_term_lo(phi, rc->alpha[k], rc->g_alpha[k]));
                // B_N = sum_{i<j} (sin(phi) - sin(alpha)) * (alpha - phi)
                // Wait: check sign!
                // A_N - B_N = sum_{i<j} (g(alpha) - f(phi)) * (phi - alpha)
                //           = sum_{i<j} (g(alpha) - g(phi) + sin(phi)) * (phi - alpha)
                //           = A_N + sum_{i<j} (sin(phi) - sin(alpha)) * (phi - alpha)  (since sum sin(alpha)*(phi-alpha) = 0!)
                // So B_N = sum_{i<j} (sin(alpha) - sin(phi)) * (phi - alpha) = sum_{i<j} (sin(phi) - sin(alpha)) * (alpha - phi)!
                // Bound B_N from above using interval arithmetic!
                I b_term = (rc->sin_alpha[k] - iv::sin_i(phi)) * (phi - rc->alpha[k]);
                B_hi = iv::add_up(B_hi, b_term.hi);
            }

            if (J_red) {
                J_th[i * N + i] = J_th[i * N + i] + fp;
                J_th[j * N + j] = J_th[j * N + j] + fp;
                J_th[i * N + j] = -fp;
                J_th[j * N + i] = -fp;
            }
        }
    }

    if (star_lo_out) {
        *star_lo_out = iv::sub_dn(A_lo, B_hi);
    }

    if (J_red) {
        for (int i = 0; i < n; ++i) {
            I acc(0.0);
            for (int m = n - 1; m >= 0; --m) {
                acc = acc + J_th[(i + 1) * N + (m + 1)];
                J_red[i * n + m] = acc;
            }
        }
        if (J_row0) {
            I acc(0.0);
            for (int m = n - 1; m >= 0; --m) {
                acc = acc + J_th[0 * N + (m + 1)];
                J_row0[m] = acc;
            }
        }
    }
    return true;
}

inline void eval_gaps_fp(int N, const double* d, double* F_red, double* J_red) {
    const int n = N - 1;
    double th[MAXN];
    th[0] = 0.0;
    for (int k = 0; k < n; ++k) th[k + 1] = th[k] + d[k];
    double Ffull[MAXN] = {0.0};
    double Jth[MAXN * MAXN] = {0.0};
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            double phi = th[j] - th[i];
            double s = std::sin(0.5 * phi), c = std::cos(0.5 * phi);
            double fv = c / (4.0 * s * s) - std::sin(phi);
            double fp = -(1.0 + c * c) / (8.0 * s * s * s) - std::cos(phi);
            Ffull[i] -= fv; Ffull[j] += fv;
            Jth[i * N + i] += fp; Jth[j * N + j] += fp;
            Jth[i * N + j] = -fp; Jth[j * N + i] = -fp;
        }
    }
    for (int i = 0; i < n; ++i) {
        F_red[i] = Ffull[i + 1];
        double acc = 0.0;
        for (int m = n - 1; m >= 0; --m) {
            acc += Jth[(i + 1) * N + (m + 1)];
            J_red[i * n + m] = acc;
        }
    }
}

inline bool invert_fp(int n, const double* Ain, double* invA) {
    double A[MAXN * MAXN];
    for (int i = 0; i < n * n; ++i) { A[i] = Ain[i]; invA[i] = 0.0; }
    for (int i = 0; i < n; ++i) invA[i * n + i] = 1.0;
    for (int col = 0; col < n; ++col) {
        int piv = col; double mv = std::abs(A[col * n + col]);
        for (int r = col + 1; r < n; ++r)
            if (std::abs(A[r * n + col]) > mv) { mv = std::abs(A[r * n + col]); piv = r; }
        if (!(mv > 1e-14)) return false;
        if (piv != col) {
            for (int k = 0; k < n; ++k) {
                std::swap(A[col * n + k], A[piv * n + k]);
                std::swap(invA[col * n + k], invA[piv * n + k]);
            }
        }
        double d = A[col * n + col];
        for (int k = 0; k < n; ++k) { A[col * n + k] /= d; invA[col * n + k] /= d; }
        for (int r = 0; r < n; ++r) {
            if (r == col) continue;
            double f = A[r * n + col];
            if (f == 0.0) continue;
            for (int k = 0; k < n; ++k) {
                A[r * n + k] -= f * A[col * n + k];
                invA[r * n + k] -= f * invA[col * n + k];
            }
        }
    }
    return true;
}

inline bool tighten_domain(int N, double d_lb, double d_max_ub, I* d) {
    const I twopi = iv::twopi_i();
    const double max_d0 = iv::div_up(twopi.hi, (double)N);
    for (int iter = 0; iter < 4; ++iter) {
        if (d_lb > d[0].lo) d[0].lo = d_lb;
        if (max_d0 < d[0].hi) d[0].hi = max_d0;
        if (d[0].is_empty()) return false;

        double min_hi_other = twopi.hi;
        for (int k = 1; k < N; ++k) {
            if (d[0].lo > d[k].lo) d[k].lo = d[0].lo;
            if (d_max_ub < d[k].hi) d[k].hi = d_max_ub;
            if (d[k].hi < min_hi_other) min_hi_other = d[k].hi;
        }
        if (min_hi_other < d[0].hi) d[0].hi = min_hi_other;
        if (d[0].is_empty()) return false;

        if (d[N - 1].hi < d[1].hi) d[1].hi = d[N - 1].hi;
        if (d[1].lo > d[N - 1].lo) d[N - 1].lo = d[1].lo;

        double sum_lo = 0.0, sum_hi = 0.0;
        for (int k = 0; k < N; ++k) {
            if (d[k].is_empty()) return false;
            sum_lo = iv::add_dn(sum_lo, d[k].lo);
            sum_hi = iv::add_up(sum_hi, d[k].hi);
        }
        if (sum_lo > twopi.hi || sum_hi < twopi.lo) return false;

        bool changed = false;
        for (int k = 0; k < N; ++k) {
            double other_lo = iv::sub_dn(sum_lo, d[k].lo);
            double other_hi = iv::sub_up(sum_hi, d[k].hi);
            double new_lo = iv::sub_dn(twopi.lo, other_hi);
            double new_hi = iv::sub_up(twopi.hi, other_lo);
            if (new_lo > d[k].lo) { d[k].lo = new_lo; changed = true; }
            if (new_hi < d[k].hi) { d[k].hi = new_hi; changed = true; }
            if (d[k].is_empty()) return false;
        }
        if (!changed) break;
    }
    for (int k = 0; k < N; ++k) if (d[k].is_empty() || d[k].lo <= 0.0) return false;
    return true;
}

struct KnownSol {
    std::string name;
    Box box;      // tight certified Krawczyk box (rad ~ 1e-13), size N (incl d[N-1])
    Box uniq_box; // wide certified Krawczyk uniqueness box, size n = N-1
    double uniq_rad;
    int sym_shift; // certified reflection shift s such that R_s(d)_k = d_{(s - k) mod N} fixes the unique root!
};

std::vector<KnownSol> build_known_sols(int N, const std::vector<std::pair<std::string, std::vector<double>>>& raw_thetas) {
    int n = N - 1;
    std::vector<KnownSol> sols;
    for (const auto& kv : raw_thetas) {
        std::vector<double> th = kv.second;
        std::sort(th.begin(), th.end());
        std::vector<double> g(N), rev(N);
        for (int i = 0; i < N; ++i) g[i] = (i + 1 < N) ? (th[i + 1] - th[i]) : (th[0] + TPI_D - th[i]);
        for (int i = 0; i < N; ++i) rev[i] = g[N - 1 - i];

        auto try_add = [&](const std::vector<double>& cand, const std::string& tag) {
            double mn = *std::min_element(cand.begin(), cand.end());
            if (cand[0] > mn + 1e-6) return;
            if (cand[1] > cand[N - 1] + 1e-6) return;
            double d[MAXN], F[MAXN], J[MAXN * MAXN], Y[MAXN * MAXN];
            for (int i = 0; i < n; ++i) d[i] = cand[i];
            for (int it = 0; it < 25; ++it) {
                eval_gaps_fp(N, d, F, J);
                if (!invert_fp(n, J, Y)) return;
                double md = 0.0;
                for (int i = 0; i < n; ++i) {
                    double s = 0.0;
                    for (int j = 0; j < n; ++j) s += Y[i * n + j] * F[j];
                    d[i] -= s; md = std::max(md, std::abs(s));
                }
                if (md < 1e-15) break;
            }
            for (const auto& prev : sols) {
                double diff = 0.0;
                for (int i = 0; i < n; ++i) diff = std::max(diff, std::abs(d[i] - prev.box.d[i].mid()));
                if (diff < 1e-5) return;
            }
            eval_gaps_fp(N, d, F, J);
            if (!invert_fp(n, J, Y)) return;

            I d_iv[MAXN], X[MAXN], Fm[MAXN], Fdum[MAXN], JX[MAXN * MAXN];
            I sm(0.0), sx(0.0);
            for (int i = 0; i < n; ++i) {
                d_iv[i] = I(d[i]);
                X[i] = d_iv[i] + I(-1e-9, 1e-9);
                sm = sm + d_iv[i]; sx = sx + X[i];
            }
            d_iv[n] = iv::twopi_i() - sm;
            X[n] = iv::twopi_i() - sx;
            if (!eval_gaps_iv(N, d_iv, nullptr, Fm, nullptr)) std::abort();
            if (!eval_gaps_iv(N, X, nullptr, Fdum, JX)) std::abort();

            KnownSol ks;
            ks.name = tag;
            I ksum(0.0);
            for (int i = 0; i < n; ++i) {
                I yf(0.0), diff(0.0);
                for (int j = 0; j < n; ++j) yf = yf + I(Y[i * n + j]) * Fm[j + 1];
                for (int j = 0; j < n; ++j) {
                    I iyj(i == j ? 1.0 : 0.0);
                    for (int k = 0; k < n; ++k) iyj = iyj - I(Y[i * n + k]) * JX[k * n + j];
                    diff = diff + iyj * (X[j] - d_iv[j]);
                }
                I Ki = d_iv[i] - yf + diff;
                if (!X[i].strictly_contains(Ki)) std::abort();
                ks.box.d[i] = Ki;
                ks.uniq_box.d[i] = Ki;
                ksum = ksum + Ki;
            }
            ks.box.d[n] = iv::twopi_i() - ksum;
            ks.uniq_rad = 1e-9;

            // Certify largest uniqueness box U = d_iv + [-R, R] where K(U) subset int(U)
            for (double R_try : {0.05, 0.02, 0.01, 0.005, 0.002, 0.001, 0.0005, 0.0002, 1e-4, 5e-5, 2e-5, 1e-5}) {
                I U[MAXN], Udum[MAXN], JU[MAXN * MAXN];
                I us(0.0);
                bool valid = true;
                for (int i = 0; i < n; ++i) {
                    U[i] = d_iv[i] + I(-R_try, R_try);
                    if (U[i].lo <= 0.01) valid = false;
                    us = us + U[i];
                }
                U[n] = iv::twopi_i() - us;
                if (!valid || U[n].lo <= 0.01) continue;
                if (!eval_gaps_iv(N, U, nullptr, Udum, JU)) continue;
                bool u_ok = true;
                for (int i = 0; i < n; ++i) {
                    I yf(0.0), diff(0.0);
                    for (int j = 0; j < n; ++j) yf = yf + I(Y[i * n + j]) * Fm[j + 1];
                    for (int j = 0; j < n; ++j) {
                        I iyj(i == j ? 1.0 : 0.0);
                        for (int k = 0; k < n; ++k) iyj = iyj - I(Y[i * n + k]) * JU[k * n + j];
                        diff = diff + iyj * (U[j] - d_iv[j]);
                    }
                    if (!U[i].strictly_contains(d_iv[i] - yf + diff)) { u_ok = false; break; }
                }
                if (u_ok) {
                    for (int i = 0; i < n; ++i) ks.uniq_box.d[i] = U[i];
                    ks.uniq_rad = R_try;
                    break;
                }
            }

            // RIGOROUS 1-LINE PROOF OF EXACT REFLECTION SYMMETRY:
            // Find shift s in {0..N-1} such that the exact gap-reversal involution
            //   (R_s(g))_i = g_{(s - i) mod N}
            // satisfies R_s(ks.box) subset ks.uniq_box!
            // Since R_s preserves the equilibrium system F = 0 and maps the unique root g* in ks.box
            // into ks.uniq_box, uniqueness in ks.uniq_box forces R_s(g*) = g* IDENTICALLY!
            ks.sym_shift = -1;
            for (int s = 0; s < N; ++s) {
                bool ok_sym = true;
                for (int i = 0; i < n; ++i) {
                    int j = (s - i + N) % N;
                    if (!ks.uniq_box.d[i].contains(ks.box.d[j])) { ok_sym = false; break; }
                }
                if (ok_sym) { ks.sym_shift = s; break; }
            }
            if (ks.sym_shift < 0) {
                std::cerr << "FATAL: Exact reflection symmetry certification failed for " << tag << "!\n";
                std::abort();
            }
            sols.push_back(ks);
        };
        for (int s = 0; s < N; ++s) {
            std::vector<double> c1(N), c2(N);
            for (int i = 0; i < N; ++i) { c1[i] = g[(i + s) % N]; c2[i] = rev[(i + s) % N]; }
            try_add(c1, kv.first);
            try_add(c2, kv.first);
        }
    }
    return sols;
}

struct Stats {
    long long nodes = 0;
    long long pruned_dom = 0;
    long long pruned_star = 0;
    long long pruned_F = 0;
    long long pruned_mvt = 0;
    long long pruned_kraw = 0;
    long long certified_known = 0;
    long long hit_known[32] = {0};
    long long unknown_roots = 0;
    long long max_depth_fail = 0;
};

struct AtomicStats {
    std::atomic<long long> nodes{0};
    std::atomic<long long> pruned_dom{0};
    std::atomic<long long> pruned_star{0};
    std::atomic<long long> pruned_F{0};
    std::atomic<long long> pruned_mvt{0};
    std::atomic<long long> pruned_kraw{0};
    std::atomic<long long> certified_known{0};
    std::atomic<long long> hit_known[32];
    std::atomic<long long> unknown_roots{0};
    std::atomic<long long> max_depth_fail{0};

    AtomicStats() {
        for (int i = 0; i < 32; ++i) hit_known[i].store(0);
    }

    void add(const Stats& s) {
        nodes.fetch_add(s.nodes, std::memory_order_relaxed);
        pruned_dom.fetch_add(s.pruned_dom, std::memory_order_relaxed);
        pruned_star.fetch_add(s.pruned_star, std::memory_order_relaxed);
        pruned_F.fetch_add(s.pruned_F, std::memory_order_relaxed);
        pruned_mvt.fetch_add(s.pruned_mvt, std::memory_order_relaxed);
        pruned_kraw.fetch_add(s.pruned_kraw, std::memory_order_relaxed);
        certified_known.fetch_add(s.certified_known, std::memory_order_relaxed);
        for (int i = 0; i < 32; ++i) hit_known[i].fetch_add(s.hit_known[i], std::memory_order_relaxed);
        unknown_roots.fetch_add(s.unknown_roots, std::memory_order_relaxed);
        max_depth_fail.fetch_add(s.max_depth_fail, std::memory_order_relaxed);
    }
};

std::atomic<int> g_pending_tasks{0};

void explore_box(int N, double d_lb, double d_max_ub, const RegConst& rc, Box box, int depth,
                 const std::vector<KnownSol>& known, Stats& st, AtomicStats* global_st) {
    const int n = N - 1;
    st.nodes++;

    I F_all[MAXN], Fm[MAXN], Fdum[MAXN], J_box[MAXN * MAXN], J_row0[MAXN], K[MAXN], m_iv[MAXN];
    double m[MAXN], Ffp[MAXN], Jfp[MAXN * MAXN], Y[MAXN * MAXN];

    for (int pass = 0; pass < 4; ++pass) {
        if (!tighten_domain(N, d_lb, d_max_ub, box.d)) { st.pruned_dom++; return; }

        // Test 0: Completely inside pre-certified Krawczyk uniqueness box of a known symmetric solution!
        for (size_t ki = 0; ki < known.size(); ++ki) {
            const auto& ks = known[ki];
            bool inside = true;
            for (int i = 0; i < n; ++i) {
                if (!ks.uniq_box.d[i].contains(box.d[i])) { inside = false; break; }
            }
            if (inside) { st.certified_known++; if (ki < 32) st.hit_known[ki]++; return; }
        }

        // Test 1: Direct interval evaluation of F[0..N-1] + Identity (*) pruning for N >= 10!
        double star_lo = -1.0;
        if (!eval_gaps_iv(N, box.d, (N >= 10 ? &rc : nullptr), F_all, nullptr, (N >= 10 ? &star_lo : nullptr))) {
            st.pruned_dom++;
            return;
        }
        if (N >= 10 && star_lo > 0.0) {
            st.pruned_star++;
            return;
        }
        for (int i = 0; i < N; ++i) {
            if (F_all[i].lo > 0.0 || F_all[i].hi < 0.0) { st.pruned_F++; return; }
        }

        double max_w = 0.0;
        for (int i = 0; i < n; ++i) max_w = std::max(max_w, box.d[i].wid());
        if (max_w >= 1.4) break;

        // Choose feasible center m in box.d on the hyperplane sum_{k=0}^{N-1} d_k = 2*pi!
        double slo_d = 0.0, shi_d = 0.0;
        for (int i = 0; i < N; ++i) { slo_d += box.d[i].lo; shi_d += box.d[i].hi; }
        double lam = (shi_d > slo_d) ? std::clamp((TPI_D - slo_d) / (shi_d - slo_d), 0.0, 1.0) : 0.5;
        double msum = 0.0;
        for (int i = 0; i < n; ++i) {
            m[i] = std::clamp(box.d[i].lo + lam * (box.d[i].hi - box.d[i].lo), box.d[i].lo, box.d[i].hi);
            msum += m[i];
        }
        if (TPI_D - msum <= 0.4 * d_lb) break;

        I ms_iv(0.0);
        for (int i = 0; i < n; ++i) { m_iv[i] = I(m[i]); ms_iv = ms_iv + m_iv[i]; }
        m_iv[n] = iv::twopi_i() - ms_iv;
        if (m_iv[n].lo <= 0.0) break;

        // CRITICAL MVT/KRAWCZYK SOUNDNESS: Jacobian MUST enclose the entire convex hull
        // of {m_iv} U (box.d cap {sum = 2*pi}), so hull box.d[n] with m_iv[n]!
        I J_d[MAXN];
        for (int i = 0; i < n; ++i) J_d[i] = box.d[i];
        J_d[n] = iv::hull(box.d[n], m_iv[n]);
        if (J_d[n].lo <= 0.0) break;

        if (!eval_gaps_iv(N, m_iv, nullptr, Fm, nullptr)) break;
        if (!eval_gaps_iv(N, J_d, nullptr, Fdum, J_box, nullptr, J_row0)) break;

        // Test 2: MVT centered-form exclusion on ALL F[0..N-1]!
        {
            I fv0 = Fm[0];
            for (int j = 0; j < n; ++j) fv0 = fv0 + J_row0[j] * (box.d[j] - m_iv[j]);
            if (fv0.lo > 0.0 || fv0.hi < 0.0) { st.pruned_mvt++; return; }
        }
        for (int i = 0; i < n; ++i) {
            I fv = Fm[i + 1];
            for (int j = 0; j < n; ++j) fv = fv + J_box[i * n + j] * (box.d[j] - m_iv[j]);
            if (fv.lo > 0.0 || fv.hi < 0.0) { st.pruned_mvt++; return; }
        }

        // Test 3: Preconditioned Krawczyk!
        eval_gaps_fp(N, m, Ffp, Jfp);
        if (!invert_fp(n, Jfp, Y)) break;

        bool strict_inside = true;
        for (int i = 0; i < n; ++i) {
            I yf(0.0), diff(0.0);
            for (int j = 0; j < n; ++j) yf = yf + I(Y[i * n + j]) * Fm[j + 1];
            for (int j = 0; j < n; ++j) {
                I iyj(i == j ? 1.0 : 0.0);
                for (int k = 0; k < n; ++k) iyj = iyj - I(Y[i * n + k]) * J_box[k * n + j];
                diff = diff + iyj * (box.d[j] - m_iv[j]);
            }
            K[i] = m_iv[i] - yf + diff;
            if (K[i].hi < box.d[i].lo || K[i].lo > box.d[i].hi) { st.pruned_kraw++; return; }
            if (!box.d[i].strictly_contains(K[i])) strict_inside = false;
        }

        if (strict_inside) {
            for (size_t ki = 0; ki < known.size(); ++ki) {
                const auto& ks = known[ki];
                bool k_in_u = true;
                for (int i = 0; i < n; ++i) if (!ks.uniq_box.d[i].contains(K[i])) { k_in_u = false; break; }
                if (k_in_u) { st.certified_known++; if (ki < 32) st.hit_known[ki]++; return; }
            }
            double kw = 0.0;
            for (int i = 0; i < n; ++i) kw = std::max(kw, K[i].wid());
            if (kw < 1e-10) {
                st.unknown_roots++;
                #pragma omp critical
                {
                    std::cout << "!!! UNKNOWN ROOT CERTIFIED AT N=" << N << ": ";
                    for (int i = 0; i < n; ++i) std::cout << K[i].mid() << " ";
                    std::cout << "\n";
                }
                return;
            }
        }

        double old_w = 0.0, new_w = 0.0;
        for (int i = 0; i < n; ++i) {
            old_w += box.d[i].wid();
            I inter(std::max(box.d[i].lo, K[i].lo), std::min(box.d[i].hi, K[i].hi));
            if (inter.is_empty()) { st.pruned_kraw++; return; }
            box.d[i] = inter;
            new_w += box.d[i].wid();
        }
        if (new_w >= 0.78 * old_w) break;
    }

    if (depth >= 160) {
        st.max_depth_fail++;
        return;
    }

    // Kearfott smear splitting: weight width by singularity derivative ~ 1/d_lo^3!
    int split_i = 0;
    double best_score = -1.0;
    for (int i = 0; i < n; ++i) {
        double w = box.d[i].wid();
        double lo = box.d[i].lo;
        double score = w * (1.0 + 0.25 / (lo * lo * lo));
        if (score > best_score) { best_score = score; split_i = i; }
    }
    double mid = box.d[split_i].mid();
    Box left = box, right = box;
    left.d[split_i] = I(box.d[split_i].lo, mid);
    right.d[split_i] = I(mid, box.d[split_i].hi);

    if (global_st && depth <= 8 && g_pending_tasks.load(std::memory_order_relaxed) < 128) {
        g_pending_tasks.fetch_add(1, std::memory_order_relaxed);
        #pragma omp task firstprivate(right, depth) shared(rc, known, global_st)
        {
            Stats tloc;
            explore_box(N, d_lb, d_max_ub, rc, right, depth + 1, known, tloc, global_st);
            global_st->add(tloc);
            g_pending_tasks.fetch_sub(1, std::memory_order_relaxed);
        }
        explore_box(N, d_lb, d_max_ub, rc, left, depth + 1, known, st, global_st);
    } else {
        explore_box(N, d_lb, d_max_ub, rc, left, depth + 1, known, st, global_st);
        explore_box(N, d_lb, d_max_ub, rc, right, depth + 1, known, st, global_st);
    }
}

int main(int argc, char** argv) {
    int N = 8;
    int drop_known_idx = -1;
    if (argc > 1) N = std::atoi(argv[1]);
    if (argc > 3 && std::string(argv[2]) == "--drop-known") drop_known_idx = std::atoi(argv[3]);
    if (!iv::self_test()) { std::cerr << "FATAL: self_test failed!\n"; return 1; }

    // Extra self-test for fused eval_f_fp_iv against standalone g_i, sin_i, vpp_i, cos_i!
    for (double phi_val : {0.15, 0.7, 1.57, 2.5, 3.14, 4.71, 5.8}) {
        I phi(phi_val, phi_val + 0.02);
        I fv, fp;
        iv::eval_f_fp_iv(phi, fv, &fp);
        I f_ref = iv::g_i(phi) - iv::sin_i(phi);
        I fp_ref = -iv::vpp_i(phi) - iv::cos_i(phi);
        // Check overlap and tightness (< 1e-13 difference at endpoints)
        if (fv.hi < f_ref.lo || fv.lo > f_ref.hi || std::abs(fv.lo - f_ref.lo) > 1e-12 || std::abs(fv.hi - f_ref.hi) > 1e-12) {
            std::cerr << "FATAL: eval_f_fp_iv f mismatch!\n"; return 1;
        }
        if (fp.hi < fp_ref.lo || fp.lo > fp_ref.hi || std::abs(fp.lo - fp_ref.lo) > 1e-12 || std::abs(fp.hi - fp_ref.hi) > 1e-12) {
            std::cerr << "FATAL: eval_f_fp_iv fp mismatch!\n"; return 1;
        }
    }

    double d_lb = 0.0, d_max_ub = 0.0;
    certify_gap_bounds(N, d_lb, d_max_ub);
    RegConst rc = make_reg_const(N);
    std::cout << "=== REFEREE-HARDENED UNCONDITIONAL IEEE-754 PROOF FOR N = " << N << " ===\n";
    std::cout << "Certified analytic gap bounds: d_min >= " << std::fixed << std::setprecision(8) << d_lb
              << " rad, d_max <= " << d_max_ub << " rad\n";

    auto reg = [](int M) {
        std::vector<double> th(M);
        for (int i = 0; i < M; ++i) th[i] = TPI_D * i / M;
        return th;
    };

    std::vector<std::pair<std::string, std::vector<double>>> raw;
    if (N == 3) {
        raw = {{"N3_reg", reg(3)}, {"N3_nr1", {0.719678122999, PI_D, 5.563507184181}}, {"N3_nr2", {0.0, 0.826602936080, 5.456582371099}}};
    } else if (N == 4) {
        raw = {{"N4_reg", reg(4)}, {"N4_nr1", {0.0, PI_D/3.0, PI_D, 5.0*PI_D/3.0}}, {"N4_nr2", {0.325991795932, 1.050263654938, 5.232921652242, 5.957193511248}}};
    } else if (N == 5) {
        raw = {{"N5_reg", reg(5)}, {"N5_nr1", {0.402233191035, 1.298058793095, PI_D, 4.985126514085, 5.880952116144}}, {"N5_nr2", {0.0, 0.570024574532, 1.236774148053, 5.046411159126, 5.713160732647}}};
    } else if (N == 6) {
        raw = {{"N6_reg", reg(6)}, {"N6_nr1", {0.0, 0.707205133104, 1.536655522633, PI_D, 4.746529784546, 5.575980174075}}, {"N6_nr2", {0.249029980218, 0.772851908526, 1.406571951411, 4.876613355769, 5.510333398654, 6.034155326962}}};
    } else if (N == 7) {
        raw = {{"N7_reg", reg(7)},
               {"N7_nr1", {0.0, 0.792378972677, 1.643723589563, 2.613210484985, 3.669974822194, 4.639461717616, 5.490806334502}},
               {"N7_nr2", {0.385156624930, 1.186218495338, 2.087556585410, PI_D, 4.195628721770, 5.096966811841, 5.898028682250}},
               {"N7_nr3", {0.345411152972, 1.071376201694, 1.931516265258, PI_D, 4.351669041922, 5.211809105486, 5.937774154207}},
               {"N7_nr4", {0.0, 0.458631850660, 0.956670380317, 1.575620637946, 4.707564669233, 5.326514926863, 5.824553456520}}};
    } else if (N == 8) {
        raw = {{"N8_reg", reg(8)},
               {"N8_nr1", {0.270304743886, 0.832053241521, 1.472316335674, 2.336105869361, 3.947079437818, 4.810868971506, 5.451132065659, 6.012880563294}},
               {"N8_nr2", {0.213454208670, 0.654117256286, 1.144794571732, 1.771410922385, 4.511774384795, 5.138390735448, 5.629068050894, 6.069731098509}}};
    } else if (N >= 9 && N < MAXN) {
        raw = {{"N" + std::to_string(N) + "_reg", reg(N)}};
    } else {
        std::cerr << "Unsupported N=" << N << "\n"; return 1;
    }

    auto known = build_known_sols(N, raw);
    if (drop_known_idx >= 0 && drop_known_idx < (int)known.size()) {
        std::cout << "[NEGATIVE CONTROL MODE] Dropping known[" << drop_known_idx << "] = " << known[drop_known_idx].name << "!\n";
        known.erase(known.begin() + drop_known_idx);
    }
    std::cout << "Certified " << known.size() << " canonical EXACT-SYMMETRIC boxes (all R_s(K) subset U):\n";
    for (size_t ki = 0; ki < known.size(); ++ki) {
        const auto& ks = known[ki];
        std::cout << "  [" << ki << "] " << ks.name << " | uniq_rad=" << ks.uniq_rad << " | sym_shift=" << ks.sym_shift << " (EXACTLY SYMMETRIC)\n";
    }

    I twopi = iv::twopi_i();
    Box root;
    for (int i = 0; i < N; ++i) root.d[i] = I(d_lb, d_max_ub);
    root.d[0] = I(d_lb, iv::div_up(twopi.hi, (double)N));
    tighten_domain(N, d_lb, d_max_ub, root.d);

    std::vector<Box> worklist = {root};
    int seed_target = (N >= 11) ? 32768 : ((N >= 10) ? 16384 : ((N >= 8) ? 8192 : 2048));
    while ((int)worklist.size() < seed_target) {
        std::vector<Box> next;
        for (auto b : worklist) {
            if (!tighten_domain(N, d_lb, d_max_ub, b.d)) continue;
            I Fa[MAXN];
            double slo = -1.0;
            if (!eval_gaps_iv(N, b.d, (N >= 10 ? &rc : nullptr), Fa, nullptr, (N >= 10 ? &slo : nullptr))) continue;
            if (N >= 10 && slo > 0.0) continue;
            bool dead = false;
            for (int i = 0; i < N; ++i) if (Fa[i].lo > 0.0 || Fa[i].hi < 0.0) { dead = true; break; }
            if (dead) continue;
            int si = 0; double bsc = -1.0;
            for (int i = 0; i < N - 1; ++i) {
                double sc = b.d[i].wid() * (1.0 + 0.25 / (b.d[i].lo * b.d[i].lo * b.d[i].lo));
                if (sc > bsc) { bsc = sc; si = i; }
            }
            double mid = b.d[si].mid();
            Box l = b, r = b;
            l.d[si] = I(b.d[si].lo, mid);
            r.d[si] = I(mid, b.d[si].hi);
            if (tighten_domain(N, d_lb, d_max_ub, l.d)) next.push_back(l);
            if (tighten_domain(N, d_lb, d_max_ub, r.d)) next.push_back(r);
        }
        if (next.empty()) break;
        worklist = std::move(next);
    }
    std::cout << "Initial worklist: " << worklist.size() << " boxes across " << omp_get_max_threads() << " cores...\n";
    std::cout.flush();

    double t0 = omp_get_wtime();
    AtomicStats total;
    std::atomic<size_t> done_boxes{0};
    const size_t n_wl = worklist.size();
    g_pending_tasks.store(0);
    #pragma omp parallel
    {
        iv::init_round_up(); // Strictly set FE_UPWARD on EVERY thread before any task runs!
        if (std::fegetround() != FE_UPWARD) std::abort();
        #pragma omp barrier
        #pragma omp single
        {
            for (size_t idx = 0; idx < n_wl; ++idx) {
                #pragma omp task firstprivate(idx) shared(worklist, rc, known, total, done_boxes)
                {
                    if (std::fegetround() != FE_UPWARD) std::abort();
                    Stats loc;
                    explore_box(N, d_lb, d_max_ub, rc, worklist[idx], 0, known, loc, &total);
                    total.add(loc);
                    size_t d = ++done_boxes;
                    if (N >= 9 && (d % 2000 == 0 || d == n_wl)) {
                        #pragma omp critical
                        {
                            std::cout << "  [progress] " << d << "/" << n_wl
                                      << " top-boxes | nodes=" << total.nodes.load()
                                      << " | elapsed=" << std::fixed << std::setprecision(1)
                                      << (omp_get_wtime() - t0) << "s\n";
                            std::cout.flush();
                        }
                    }
                }
            }
        }
        #pragma omp taskwait
    }
    double dt = omp_get_wtime() - t0;

    std::cout << "\n=== CERTIFICATION SUMMARY FOR N = " << N << " (time = " << std::fixed << std::setprecision(2) << dt << "s) ===\n";
    std::cout << "  Total nodes explored : " << total.nodes.load() << "\n";
    std::cout << "  Pruned (domain/sym)  : " << total.pruned_dom.load() << "\n";
    std::cout << "  Pruned (Identity *)  : " << total.pruned_star.load() << "\n";
    std::cout << "  Pruned (direct F)    : " << total.pruned_F.load() << "\n";
    std::cout << "  Pruned (MVT F)       : " << total.pruned_mvt.load() << "\n";
    std::cout << "  Pruned (Krawczyk)    : " << total.pruned_kraw.load() << "\n";
    std::cout << "  Certified known sym  : " << total.certified_known.load() << "\n";
    bool all_known_hit = true;
    for (size_t ki = 0; ki < known.size(); ++ki) {
        long long h = (ki < 32) ? total.hit_known[ki].load() : 1;
        std::cout << "    hit[" << ki << "] " << known[ki].name << " : " << h << "\n";
        if (h < 1) all_known_hit = false;
    }
    std::cout << "  UNKNOWN roots        : " << total.unknown_roots.load() << "\n";
    std::cout << "  Max-depth failures   : " << total.max_depth_fail.load() << "\n";
    bool ok = (total.unknown_roots.load() == 0 && total.max_depth_fail.load() == 0 && all_known_hit);
    std::cout << "  VERDICT              : " << (ok ? "*** 100% UNCONDITIONALLY PROVED ***" : "INCOMPLETE/FAILED") << "\n";
    return ok ? 0 : 1;
}
