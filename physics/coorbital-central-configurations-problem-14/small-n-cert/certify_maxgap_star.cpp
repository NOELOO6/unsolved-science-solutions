/*
 * small-n-cert/certify_maxgap_star.cpp
 *
 * Unconditional strict IEEE-754 (FE_UPWARD) global B&B + Krawczyk + factored Identity-(*)
 * certifier for Part A (N >= 10), using MAX-GAP CENTERED coordinates:
 *   d_{N-1} = max_k d_k (pinned across pi!), d_0 <= d_{N-2} (exact D_N reduction!)
 *   theta_k = 0.5 * (sum_{m=0}^{k-1} d_m - sum_{m=k}^{N-2} d_m)  (zero-overlap centered angles!)
 *   Factored B_N = -sum_k u_k * (C * sin(theta_k) - S * cos(theta_k))
 *   Zero-wrapping unimodal A_N lower bound + exact B_cs = r * ||u||_2 * sqrt(N)!
 *
 * Compile:
 *   g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp certify_maxgap_star.cpp -o certify_maxgap_star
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
static constexpr int MAXN = 18;
static constexpr double PI_D = 3.141592653589793238462643383279502884;
static constexpr double TPI_D = 2.0 * PI_D;

struct Box {
    I d[MAXN]; // d[0..N-1], with d[N-1] = max gap!
};

struct RegConst {
    I alpha[MAXN];     // alpha[k] = 2*pi*k / N for k = 1..N-1 (arc diffs)
    I g_alpha[MAXN];   // g(alpha[k])
    I alpha_pos[MAXN]; // centered regular angles: -pi + 2*pi*(k + 0.5)/N for k = 0..N-1
};

RegConst make_reg_const(int N) {
    RegConst rc;
    I pi = iv::pi_i();
    I twopi = iv::twopi_i();
    for (int k = 1; k < N; ++k) {
        rc.alpha[k] = (I((double)k) * twopi) / I((double)N);
        rc.g_alpha[k] = iv::g_i(rc.alpha[k]);
    }
    for (int k = 0; k < N; ++k) {
        rc.alpha_pos[k] = -pi + (I((double)k + 0.5) * twopi) / I((double)N);
    }
    return rc;
}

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
        I lhs = iv::g_i(I(0.5 * N) * I(d_lb));
        I rhs = I(r_ub) * iv::sin_i(I(0.5) * I(d_lb));
        if (!(lhs.lo > rhs.hi)) std::abort();
        I half_Nd = I(0.5 * N) * I(d_lb);
        if (half_Nd.hi < iv::halfpi_i().lo) {
            I r_pack = iv::sin_i(half_Nd) / iv::sin_i(I(0.5) * I(d_lb));
            if (r_pack.hi < r_ub) r_ub = r_pack.hi;
        }
    }
    d_lb_out = d_lb;

    I half_Nm1_d = I(0.5 * (N - 1)) * I(d_lb);
    I s_pack = (half_Nm1_d.hi < iv::halfpi_i().lo)
               ? (iv::sin_i(half_Nm1_d) / iv::sin_i(I(0.5) * I(d_lb)))
               : I((double)(N - 1));
    double s_ub = std::min((double)(N - 1), s_pack.hi);

    double w_lo = (N - 1) * d_lb + 1e-4, w_hi = pi.lo;
    for (int it = 0; it < 60; ++it) {
        double W = 0.5 * (w_lo + w_hi);
        I sum_g(0.0);
        for (int j = 0; j < N - 1; ++j) sum_g = sum_g + iv::g_i(I(W) - I((double)j) * I(d_lb));
        if (sum_g.lo > s_ub) w_lo = W;
        else w_hi = W;
    }
    double W_lb = w_lo * 0.999;
    I sum_g(0.0);
    for (int j = 0; j < N - 1; ++j) sum_g = sum_g + iv::g_i(I(W_lb) - I((double)j) * I(d_lb));
    if (!(sum_g.lo > s_ub)) std::abort();
    d_max_ub_out = iv::sub_up(twopi.hi, W_lb);
}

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

// Tighten max-gap domain:
//   d_lb <= d[k] <= d[N-1] <= d_max_ub (k = 0..N-2)
//   d[N-1] >= 2*pi/N
//   d[0] <= d[N-2]  (exact D_N reflection across bisector of max gap d[N-1]!)
//   sum_{k=0}^{N-1} d[k] = 2*pi
inline bool tighten_maxgap(int N, double d_lb, double d_max_ub, I* d) {
    const I twopi = iv::twopi_i();
    const double min_dmax = iv::div_dn(twopi.lo, (double)N);
    for (int iter = 0; iter < 5; ++iter) {
        if (min_dmax > d[N - 1].lo) d[N - 1].lo = min_dmax;
        if (d_max_ub < d[N - 1].hi) d[N - 1].hi = d_max_ub;
        if (d[N - 1].is_empty()) return false;

        double max_lo_other = d_lb;
        for (int k = 0; k < N - 1; ++k) {
            if (d_lb > d[k].lo) d[k].lo = d_lb;
            if (d[N - 1].hi < d[k].hi) d[k].hi = d[N - 1].hi;
            if (d[k].is_empty()) return false;
            if (d[k].lo > max_lo_other) max_lo_other = d[k].lo;
        }
        if (max_lo_other > d[N - 1].lo) d[N - 1].lo = max_lo_other;
        if (d[N - 1].is_empty()) return false;

        // Reflection symmetry: d[0] <= d[N-2]
        if (d[N - 2].hi < d[0].hi) d[0].hi = d[N - 2].hi;
        if (d[0].lo > d[N - 2].lo) d[N - 2].lo = d[0].lo;
        if (d[0].is_empty() || d[N - 2].is_empty()) return false;

        // Sum = 2*pi
        double sum_lo = 0.0, sum_hi = 0.0;
        for (int k = 0; k < N; ++k) {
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

// Evaluate F[0..N-1], optionally J_red + J_row0, AND factored Identity (*) lower bound!
inline bool eval_all_iv(int N, const I* d, const RegConst* rc,
                        I* F_all, I* J_red, I* J_row0, double* star_lo_out) {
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

    for (int i = 0; i < N; ++i) {
        I arc1(0.0);
        for (int j = i + 1; j < N; ++j) {
            arc1 = arc1 + d[j - 1];
            I comp = pref[i] + suff[j];
            I arc2 = twopi - comp;
            double lo = std::max(arc1.lo, arc2.lo);
            double hi = std::min(arc1.hi, arc2.hi);
            if (lo > hi) return false;
            if (!(lo > 0.0 && hi < twopi.lo)) std::abort();
            I phi(lo, hi);

            I fv, fp;
            iv::eval_f_fp_iv(phi, fv, J_red ? &fp : nullptr);
            F_all[i] = F_all[i] - fv;
            F_all[j] = F_all[j] + fv;

            if (star_lo_out && rc) {
                A_lo = iv::add_dn(A_lo, exact_A_term_lo(phi, rc->alpha[j - i], rc->g_alpha[j - i]));
            }
            if (J_red) {
                J_th[i * N + i] = J_th[i * N + i] + fp;
                J_th[j * N + j] = J_th[j * N + j] + fp;
                J_th[i * N + j] = -fp;
                J_th[j * N + i] = -fp;
            }
        }
    }

    if (star_lo_out && rc) {
        // Compute centered angles theta_k = 0.5 * (sum_{m=0}^{k-1} d[m] - sum_{m=k}^{N-2} d[m])!
        // Note suff_int[k] = sum_{m=k}^{N-2} d[m] (disjoint from pref[k] -> ZERO wrapping!)
        I suff_int[MAXN];
        suff_int[N - 1] = I(0.0);
        for (int k = N - 2; k >= 0; --k) suff_int[k] = suff_int[k + 1] + d[k];

        I th[MAXN], u[MAXN], C(0.0), S_sin(0.0);
        I s_th[MAXN], c_th[MAXN];
        double th_bound = iv::sub_up(iv::pi_i().hi, 0.5 * d[N - 1].lo);
        double u_mean_mid = 0.0;
        for (int k = 0; k < N; ++k) {
            I raw_th = I(0.5) * (pref[k] - suff_int[k]);
            double tlo = std::max(raw_th.lo, -th_bound);
            double thi = std::min(raw_th.hi, th_bound);
            if (tlo > thi) return false;
            th[k] = I(tlo, thi); // strictly in (-pi, pi) since theta_0 = -pi + d[N-1]/2 <= theta_k <= pi - d[N-1]/2!
            s_th[k] = iv::sin_i(th[k]);
            c_th[k] = iv::cos_i(th[k]);
            C = C + c_th[k];
            S_sin = S_sin + s_th[k];
            u_mean_mid += th[k].mid() - rc->alpha_pos[k].mid();
        }
        u_mean_mid /= (double)N;
        I c_shift(u_mean_mid);

        // Factored B_N = -sum_k u_k * (C * sin(th_k) - S_sin * cos(th_k))
        // AND Cauchy-Schwarz B_cs = r * ||u||_2 * sqrt(N)!
        I B_fac(0.0);
        I u2_sum(0.0);
        for (int k = 0; k < N; ++k) {
            u[k] = th[k] - rc->alpha_pos[k] - c_shift;
            u2_sum = u2_sum + iv::sq(u[k]);
            B_fac = B_fac - u[k] * (C * s_th[k] - S_sin * c_th[k]);
        }
        I r_iv = iv::sqrt_i(iv::sq(C) + iv::sq(S_sin));
        I B_cs = r_iv * iv::sqrt_i(u2_sum * I((double)N));
        double B_hi = std::min(B_fac.hi, B_cs.hi);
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

struct Stats {
    long long nodes = 0, p_dom = 0, p_star = 0, p_F = 0, p_mvt = 0, p_kraw = 0, cert_reg = 0, unk = 0, fail = 0;
};

struct AtomicStats {
    std::atomic<long long> nodes{0}, p_dom{0}, p_star{0}, p_F{0}, p_mvt{0}, p_kraw{0}, cert_reg{0}, unk{0}, fail{0};
    void add(const Stats& s) {
        nodes += s.nodes; p_dom += s.p_dom; p_star += s.p_star; p_F += s.p_F;
        p_mvt += s.p_mvt; p_kraw += s.p_kraw; cert_reg += s.cert_reg; unk += s.unk; fail += s.fail;
    }
};

std::atomic<int> g_pending{0};

void explore_box(int N, double d_lb, double d_max_ub, const RegConst& rc, const Box& reg_uniq,
                 Box box, int depth, Stats& st, AtomicStats* gst) {
    const int n = N - 1;
    st.nodes++;

    I F_all[MAXN], Fm[MAXN], Fdum[MAXN], J_box[MAXN * MAXN], J_row0[MAXN], K[MAXN], m_iv[MAXN];
    double m[MAXN], Ffp[MAXN], Jfp[MAXN * MAXN], Y[MAXN * MAXN];

    for (int pass = 0; pass < 4; ++pass) {
        if (!tighten_maxgap(N, d_lb, d_max_ub, box.d)) { st.p_dom++; return; }

        // Test 0: Inside pre-certified regular N-gon uniqueness box!
        bool in_reg = true;
        for (int i = 0; i < n; ++i) if (!reg_uniq.d[i].contains(box.d[i])) { in_reg = false; break; }
        if (in_reg) { st.cert_reg++; return; }

        // Test 1: Direct F + factored Identity (*) pruning!
        double star_lo = -1.0;
        if (!eval_all_iv(N, box.d, &rc, F_all, nullptr, nullptr, &star_lo)) { st.p_dom++; return; }
        if (star_lo > 0.0) { st.p_star++; return; }
        for (int i = 0; i < N; ++i) {
            if (F_all[i].lo > 0.0 || F_all[i].hi < 0.0) { st.p_F++; return; }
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

        if (!eval_all_iv(N, m_iv, nullptr, Fm, nullptr, nullptr, nullptr)) break;
        if (!eval_all_iv(N, J_d, nullptr, Fdum, J_box, J_row0, nullptr)) break;

        // Test 2: MVT F[0..N-1]
        {
            I fv0 = Fm[0];
            for (int j = 0; j < n; ++j) fv0 = fv0 + J_row0[j] * (box.d[j] - m_iv[j]);
            if (fv0.lo > 0.0 || fv0.hi < 0.0) { st.p_mvt++; return; }
        }
        for (int i = 0; i < n; ++i) {
            I fv = Fm[i + 1];
            for (int j = 0; j < n; ++j) fv = fv + J_box[i * n + j] * (box.d[j] - m_iv[j]);
            if (fv.lo > 0.0 || fv.hi < 0.0) { st.p_mvt++; return; }
        }

        // Test 3: Krawczyk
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
            if (K[i].hi < box.d[i].lo || K[i].lo > box.d[i].hi) { st.p_kraw++; return; }
            if (!box.d[i].strictly_contains(K[i])) strict_inside = false;
        }
        if (strict_inside) {
            bool k_in_r = true;
            for (int i = 0; i < n; ++i) if (!reg_uniq.d[i].contains(K[i])) { k_in_r = false; break; }
            if (k_in_r) { st.cert_reg++; return; }
            double kw = 0.0;
            for (int i = 0; i < n; ++i) kw = std::max(kw, K[i].wid());
            if (kw < 1e-10) {
                st.unk++;
                #pragma omp critical
                {
                    std::cout << "!!! UNKNOWN ROOT CERTIFIED AT N=" << N << ": ";
                    for (int i = 0; i < n; ++i) std::cout << std::fixed << std::setprecision(8) << K[i].mid() << " ";
                    std::cout << "\n";
                }
                return;
            }
        }

        double old_w = 0.0, new_w = 0.0;
        for (int i = 0; i < n; ++i) {
            old_w += box.d[i].wid();
            I inter(std::max(box.d[i].lo, K[i].lo), std::min(box.d[i].hi, K[i].hi));
            if (inter.is_empty()) { st.p_kraw++; return; }
            box.d[i] = inter;
            new_w += box.d[i].wid();
        }
        if (new_w >= 0.78 * old_w) break;
    }

    if (depth >= 160) { st.fail++; return; }

    int split_i = 0;
    double best_sc = -1.0;
    for (int i = 0; i < n; ++i) {
        double lo = box.d[i].lo;
        double sc = box.d[i].wid() * (1.0 + 0.25 / (lo * lo * lo));
        if (sc > best_sc) { best_sc = sc; split_i = i; }
    }
    double mid = box.d[split_i].mid();
    Box left = box, right = box;
    left.d[split_i] = I(box.d[split_i].lo, mid);
    right.d[split_i] = I(mid, box.d[split_i].hi);

    if (gst && depth <= 28 && g_pending.load(std::memory_order_relaxed) < 128) {
        g_pending++;
        #pragma omp task firstprivate(right, depth) shared(rc, reg_uniq, gst)
        {
            Stats tloc;
            explore_box(N, d_lb, d_max_ub, rc, reg_uniq, right, depth + 1, tloc, gst);
            gst->add(tloc);
            g_pending--;
        }
        explore_box(N, d_lb, d_max_ub, rc, reg_uniq, left, depth + 1, st, gst);
    } else {
        explore_box(N, d_lb, d_max_ub, rc, reg_uniq, left, depth + 1, st, gst);
        explore_box(N, d_lb, d_max_ub, rc, reg_uniq, right, depth + 1, st, gst);
    }
}

int main(int argc, char** argv) {
    int N = 10;
    if (argc > 1) N = std::atoi(argv[1]);
    if (!iv::self_test()) return 1;

    double d_lb = 0.0, d_max_ub = 0.0;
    certify_gap_bounds(N, d_lb, d_max_ub);
    RegConst rc = make_reg_const(N);

    // Certify largest uniqueness box around regular N-gon
    int n = N - 1;
    double d_reg[MAXN], Ffp[MAXN], Jfp[MAXN * MAXN], Y[MAXN * MAXN];
    for (int i = 0; i < n; ++i) d_reg[i] = TPI_D / N;
    eval_gaps_fp(N, d_reg, Ffp, Jfp);
    if (!invert_fp(n, Jfp, Y)) return 1;
    I d_iv[MAXN], Fm[MAXN];
    I sm(0.0);
    for (int i = 0; i < n; ++i) { d_iv[i] = iv::twopi_i() / I((double)N); sm = sm + d_iv[i]; }
    d_iv[n] = iv::twopi_i() - sm;
    eval_all_iv(N, d_iv, nullptr, Fm, nullptr, nullptr, nullptr);

    Box reg_uniq;
    double reg_rad = 0.0;
    for (double R_try : {0.02, 0.01, 0.005, 0.002, 0.001, 0.0005, 0.0002}) {
        I U[MAXN], Udum[MAXN], JU[MAXN * MAXN];
        I us(0.0);
        for (int i = 0; i < n; ++i) { U[i] = d_iv[i] + I(-R_try, R_try); us = us + U[i]; }
        U[n] = iv::twopi_i() - us;
        if (U[0].lo <= 0.01 || U[n].lo <= 0.01) continue;
        if (!eval_all_iv(N, U, nullptr, Udum, JU, nullptr, nullptr)) continue;
        bool ok = true;
        for (int i = 0; i < n; ++i) {
            I yf(0.0), diff(0.0);
            for (int j = 0; j < n; ++j) yf = yf + I(Y[i * n + j]) * Fm[j + 1];
            for (int j = 0; j < n; ++j) {
                I iyj(i == j ? 1.0 : 0.0);
                for (int k = 0; k < n; ++k) iyj = iyj - I(Y[i * n + k]) * JU[k * n + j];
                diff = diff + iyj * (U[j] - d_iv[j]);
            }
            if (!U[i].strictly_contains(d_iv[i] - yf + diff)) { ok = false; break; }
        }
        if (ok) { for (int i = 0; i < n; ++i) reg_uniq.d[i] = U[i]; reg_rad = R_try; break; }
    }
    std::cout << "=== MAX-GAP CENTERED IDENTITY-(*) PROOF FOR N = " << N << " ===\n";
    std::cout << "Bounds: d_min >= " << std::fixed << std::setprecision(6) << d_lb
              << ", d_max <= " << d_max_ub << ", reg uniq_rad = " << reg_rad << "\n";

    Box root;
    for (int i = 0; i < N; ++i) root.d[i] = I(d_lb, d_max_ub);
    tighten_maxgap(N, d_lb, d_max_ub, root.d);

    std::vector<Box> wl = {root};
    int target = (N >= 11) ? 16384 : 8192;
    while ((int)wl.size() < target) {
        std::vector<Box> nxt;
        for (auto b : wl) {
            if (!tighten_maxgap(N, d_lb, d_max_ub, b.d)) continue;
            I Fa[MAXN];
            double slo = -1.0;
            if (!eval_all_iv(N, b.d, &rc, Fa, nullptr, nullptr, &slo)) continue;
            if (slo > 0.0) continue;
            bool dead = false;
            for (int i = 0; i < N; ++i) if (Fa[i].lo > 0.0 || Fa[i].hi < 0.0) { dead = true; break; }
            if (dead) continue;
            int si = 0; double bsc = -1.0;
            for (int i = 0; i < n; ++i) {
                double sc = b.d[i].wid() * (1.0 + 0.25 / (b.d[i].lo * b.d[i].lo * b.d[i].lo));
                if (sc > bsc) { bsc = sc; si = i; }
            }
            double mid = b.d[si].mid();
            Box l = b, r = b;
            l.d[si] = I(b.d[si].lo, mid);
            r.d[si] = I(mid, b.d[si].hi);
            if (tighten_maxgap(N, d_lb, d_max_ub, l.d)) nxt.push_back(l);
            if (tighten_maxgap(N, d_lb, d_max_ub, r.d)) nxt.push_back(r);
        }
        if (nxt.empty()) break;
        wl = std::move(nxt);
    }
    std::cout << "Worklist: " << wl.size() << " boxes...\n";
    std::cout.flush();

    double t0 = omp_get_wtime();
    AtomicStats tot;
    std::atomic<size_t> done{0};
    g_pending.store(0);
    #pragma omp parallel
    {
        iv::init_round_up();
        if (std::fegetround() != FE_UPWARD) std::abort();
        #pragma omp barrier
        #pragma omp single
        {
            for (size_t idx = 0; idx < wl.size(); ++idx) {
                #pragma omp task firstprivate(idx) shared(wl, rc, reg_uniq, tot, done)
                {
                    if (std::fegetround() != FE_UPWARD) std::abort();
                    Stats loc;
                    explore_box(N, d_lb, d_max_ub, rc, reg_uniq, wl[idx], 0, loc, &tot);
                    tot.add(loc);
                    size_t d = ++done;
                    if (d % 2000 == 0 || d == wl.size()) {
                        #pragma omp critical
                        {
                            std::cout << "  [" << d << "/" << wl.size() << "] nodes=" << tot.nodes.load()
                                      << " p_star=" << tot.p_star.load()
                                      << " t=" << std::fixed << std::setprecision(1) << (omp_get_wtime() - t0) << "s\n";
                            std::cout.flush();
                        }
                    }
                }
            }
        }
        #pragma omp taskwait
    }
    double dt = omp_get_wtime() - t0;
    std::cout << "\nSUMMARY N=" << N << " (time=" << std::setprecision(2) << dt << "s): nodes=" << tot.nodes.load()
              << " | p_dom=" << tot.p_dom.load() << " p_star=" << tot.p_star.load()
              << " p_F=" << tot.p_F.load() << " p_mvt=" << tot.p_mvt.load()
              << " p_kraw=" << tot.p_kraw.load() << " cert_reg=" << tot.cert_reg.load()
              << " unk=" << tot.unk.load() << " fail=" << tot.fail.load() << "\n";
    bool ok = (tot.unk.load() == 0 && tot.fail.load() == 0 && tot.cert_reg.load() >= 1);
    std::cout << "  VERDICT: " << (ok ? "*** 100% UNCONDITIONALLY PROVED (UNIQUE REGULAR N-GON) ***" : "INCOMPLETE/FAILED") << "\n";
    return ok ? 0 : 1;
}
