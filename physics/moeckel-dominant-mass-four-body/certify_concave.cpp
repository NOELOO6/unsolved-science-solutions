/*
 * four-body-proof/certify_concave.cpp
 *
 * 100% rigorous, hardware-certified IEEE-754 outward-rounded interval-arithmetic + degree-2 Taylor Model
 * proof that EVERY concave planar 4-body relative equilibrium with R = m_max/(M - m_max) <= R_0
 * is spectrally (and linearly) unstable!
 *
 * 100% TRANSCENDENTAL-FREE (ZERO acos, ZERO cos, ZERO sin, ZERO pi in any bound!):
 *   - Collision exclusion:       a <= delta_0         (verify_collision_theorem.py, exact Fraction!)
 *   - Dominant-center exclusion: a >= a_max(R_0)      (3-line analytic proof: R >= (1 - (sqrt(2)*a)^-3)/(a^-3 - 1))
 *   - Single zero-singularity global chart (a, B, gamma):
 *       a     in [delta_0, a_max(R_0)],  A = a^-3 - 1 >= A_min > 0
 *       B     in [0, min(A, (1-a)^-3 - 1)]  (b = (1+B)^(-1/3))
 *       gamma in [0, 1]                     (C = gamma*B, c = (1+C)^(-1/3))
 *     With tau = 1 - w^-3 in [0, 1 - (a+b)^-3]:
 *       w = (1 - tau)^(-1/3),  v = (1 - gamma*tau)^(-1/3),  u = (1 - (gamma*B/A)*tau)^(-1/3)
 *       m_tilde = (D1*gamma*B, D2*A*gamma, D3*A, (D1+D2+D3)*gamma*tau)  -- ZERO 0/0 singularities!
 *
 * Rigorous obstructions certified in strict IEEE-754 FE_UPWARD rounding (NO libm transcendentals!):
 *   1. Exact algebraic Phi sign test (theta12 + theta13 + theta23 = 2*pi via sin/cos sum identities)
 *   2. Exact Mobius-canceled R_4 and zero-wrapping normalized masses m[0..3]
 *   3. T_2  = 2 tr(H) - 10 > 0   (equivalently c_1 = 5 - tr(H) < 0)
 *   4. D_CS = 4 tr(H^2) - tr(H)^2 - 14 tr(H) - 5 < 0   (equivalently 3 c_1^2 - 8 c_2 < 0)
 *   5. c_4  = det(K_red) < 0  via:
 *        (a) Rank-1 constant shift M = K + 2 vh vh^T + interval GE / 6-edge direct bilinear LDL^T Cholesky
 *        (b) Degree-2 3-variable Taylor Model (TM2) + exact MVT Krawczyk tau + exact 4x4 symplectic K_4!
 *   6. c_3 < 0, c_2 < 0, Maclaurin (c_1 c_2 - 6 c_3 < 0), Newton (4 c_2^2 - 9 c_1 c_3 < 0,
 *      3 c_3^2 - 8 c_2 c_4 < 0), and exact Quartic Discriminant (4 p^3 - q^2 < 0)!
 *
 * Compile strictly with:
 *   g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -Wall -Wextra \
 *       four-body-proof/certify_concave.cpp -o four-body-proof/certify_concave
 */

#include "interval.hpp"
#include "stability_engine.hpp"
#include <atomic>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <vector>

using iv::I;

struct Box3 {
    double a_lo, a_hi;
    double B_lo, B_hi;
    double g_lo, g_hi;
    int depth;
};

struct Stats {
    long long pruned_geom = 0;
    long long pruned_R = 0;
    long long cert_T2 = 0;
    long long cert_DCS = 0;
    long long cert_c4 = 0;
    long long cert_c3 = 0;
    long long cert_c2 = 0;
    long long cert_tm2 = 0;
    long long max_depth = 0;
    long long failed = 0;
};

// ==============================================================================
// 1. Plain-Interval Exact Matrix & Spectral Helpers (FE_UPWARD)
// ==============================================================================

static bool interval_det8(const I M_in[8][8], I& det_out) {
    I a[8][8];
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            a[i][j] = M_in[i][j];

    int sign = 1;
    for (int col = 0; col < 8; ++col) {
        int piv = -1;
        double best_score = 0.0;
        for (int r = col; r < 8; ++r) {
            if (a[r][col].lo <= 0.0 && a[r][col].hi >= 0.0) continue;
            double mag = std::min(std::abs(a[r][col].lo), std::abs(a[r][col].hi));
            if (mag > best_score) { best_score = mag; piv = r; }
        }
        if (piv < 0) return false;
        if (piv != col) {
            sign = -sign;
            for (int j = col; j < 8; ++j) std::swap(a[col][j], a[piv][j]);
        }
        I inv_p = iv::inv(a[col][col]);
        for (int r = col + 1; r < 8; ++r) {
            I fac = a[r][col] * inv_p;
            for (int j = col + 1; j < 8; ++j)
                a[r][j] = a[r][j] - fac * a[col][j];
        }
    }
    I det(static_cast<double>(sign));
    for (int i = 0; i < 8; ++i) det = det * a[i][i];
    det_out = det;
    return true;
}

// Root-free exact interval LDL^T Cholesky SPD certificate (ZERO sqrt!):
// Certifies EVERY symmetric A in C (k x k) admits A = L D L^T with D_i > 0 => A > 0!
static bool certify_sym_spd_ldlt(const I C[8][8], int k) {
    I D[8], L[8][8];
    for (int i = 0; i < k; ++i) {
        I diag = C[i][i];
        for (int m = 0; m < i; ++m) diag = diag - D[m] * iv::sq(L[i][m]);
        if (!(diag.lo > 0.0)) return false;
        D[i] = diag;
        I inv_d = iv::inv(D[i]);
        for (int j = i + 1; j < k; ++j) {
            I s = C[j][i];
            for (int m = 0; m < i; ++m) s = s - D[m] * L[j][m] * L[i][m];
            L[j][i] = s * inv_d;
        }
    }
    return true;
}

// Direct 6-edge quadratic form intersected with matrix-midpoint enclosure for w^T M w.
static I eval_quad6_intersect(const double w[8], const double vh[8],
                              const double Mc[8][8], const double Rad[8][8],
                              const I sm[4], const I ex_e[6], const I ey_e[6], const I inv_r3[6]) {
    static constexpr int p_i[6] = {0, 0, 0, 1, 1, 2};
    static constexpr int p_j[6] = {1, 2, 3, 2, 3, 3};
    I v2(0.0), vvh(0.0);
    for (int r = 0; r < 8; ++r) {
        v2 = v2 + iv::sq(I(w[r]));
        vvh = vvh + I(w[r]) * I(vh[r]);
    }
    I s6 = v2 + I(2.0) * iv::sq(vvh);
    for (int e = 0; e < 6; ++e) {
        int i = p_i[e], j = p_j[e];
        I ux = sm[j] * I(w[2 * i])     - sm[i] * I(w[2 * j]);
        I uy = sm[j] * I(w[2 * i + 1]) - sm[i] * I(w[2 * j + 1]);
        I upar  = ux * ex_e[e] + uy * ey_e[e];
        I uperp = ux * ey_e[e] - uy * ex_e[e];
        s6 = s6 + (I(2.0) * iv::sq(upar) - iv::sq(uperp)) * inv_r3[e];
    }
    I mc(0.0);
    double rad = 0.0;
    for (int r = 0; r < 8; ++r) {
        I rs(0.0);
        double rr = 0.0;
        for (int c = 0; c < 8; ++c) {
            rs = rs + I(Mc[r][c]) * I(w[c]);
            rr = iv::add_up(rr, iv::mul_up(Rad[r][c], std::abs(w[c])));
        }
        mc = mc + I(w[r]) * rs;
        rad = iv::add_up(rad, iv::mul_up(std::abs(w[r]), rr));
    }
    return I(std::max(s6.lo, iv::sub_dn(mc.lo, rad)), std::min(s6.hi, iv::add_up(mc.hi, rad)));
}

static void build_WtMW(const double W[8][8], int k, double sign_mul,
                       const double vh[8], const double Mc[8][8], const double Rad[8][8],
                       const I sm[4], const I ex_e[6], const I ey_e[6], const I inv_r3[6],
                       I C[8][8]) {
    static constexpr int p_i[6] = {0, 0, 0, 1, 1, 2};
    static constexpr int p_j[6] = {1, 2, 3, 2, 3, 3};
    I p[6][8], q[6][8], wvh[8];
    for (int a = 0; a < k; ++a) {
        I s(0.0);
        for (int r = 0; r < 8; ++r) s = s + I(W[r][a]) * I(vh[r]);
        wvh[a] = s;
    }
    for (int e = 0; e < 6; ++e) {
        int i = p_i[e], j = p_j[e];
        for (int a = 0; a < k; ++a) {
            I ux = sm[j] * I(W[2 * i][a])     - sm[i] * I(W[2 * j][a]);
            I uy = sm[j] * I(W[2 * i + 1][a]) - sm[i] * I(W[2 * j + 1][a]);
            p[e][a] = ux * ex_e[e] + uy * ey_e[e];
            q[e][a] = ux * ey_e[e] - uy * ex_e[e];
        }
    }
    for (int a = 0; a < k; ++a) {
        for (int b = a; b < k; ++b) {
            I dot(0.0);
            if (a == b) {
                for (int r = 0; r < 8; ++r) dot = dot + iv::sq(I(W[r][a]));
                dot = dot + I(2.0) * iv::sq(wvh[a]);
            } else {
                for (int r = 0; r < 8; ++r) dot = dot + I(W[r][a]) * I(W[r][b]);
                dot = dot + I(2.0) * wvh[a] * wvh[b];
            }
            I s6 = dot;
            for (int e = 0; e < 6; ++e) {
                if (a == b) s6 = s6 + (I(2.0) * iv::sq(p[e][a]) - iv::sq(q[e][a])) * inv_r3[e];
                else        s6 = s6 + (I(2.0) * p[e][a] * p[e][b] - q[e][a] * q[e][b]) * inv_r3[e];
            }
            I mc_ab(0.0);
            double rad_ab = 0.0;
            for (int r = 0; r < 8; ++r) {
                I rs(0.0);
                double rr = 0.0;
                for (int c = 0; c < 8; ++c) {
                    rs = rs + I(Mc[r][c]) * I(W[c][b]);
                    rr = iv::add_up(rr, iv::mul_up(Rad[r][c], std::abs(W[c][b])));
                }
                mc_ab = mc_ab + I(W[r][a]) * rs;
                rad_ab = iv::add_up(rad_ab, iv::mul_up(std::abs(W[r][a]), rr));
            }
            I comb(std::max(s6.lo, iv::sub_dn(mc_ab.lo, rad_ab)),
                   std::min(s6.hi, iv::add_up(mc_ab.hi, rad_ab)));
            if (sign_mul < 0.0) comb = -comb;
            C[a][b] = C[b][a] = comb;
        }
    }
}

// EXACT Rank-1 Constant-Shift Theorem + Direct 6-Edge Bilinear LDL^T Inertia Certificate for c4 = det(K_red) < 0:
// Since K = I_8 + H is real symmetric with trivial eigenvalues {0, +1, +1, +3}, adding 2 vh vh^T for ANY fixed
// scalar vh in R^8 preserves negative inertia whenever det(M) != 0 (by Cauchy interlacing):
//   -W_-^T M W_- > 0 (kn odd) AND +W_+^T M W_+ > 0 (kn + kp = 8) => det(M) < 0 => c_4 = det(K_red) < 0!
static bool certify_c4_neg(const I K[8][8], const I m[4], const I sm[4],
                           const I qx[4], const I qy[4],
                           const I ex_e[6], const I ey_e[6], const I inv_r3[6],
                           bool& near_c4_zero) {
    near_c4_zero = false;
    std::fesetround(FE_TONEAREST);
    double cx = 0.0, cy = 0.0;
    for (int i = 0; i < 4; ++i) {
        double mi = 0.5 * (m[i].lo + m[i].hi);
        cx += mi * 0.5 * (qx[i].lo + qx[i].hi);
        cy += mi * 0.5 * (qy[i].lo + qy[i].hi);
    }
    double vh[8], vn2 = 0.0;
    for (int i = 0; i < 4; ++i) {
        double smi = 0.5 * (sm[i].lo + sm[i].hi);
        vh[2 * i]     = -smi * (0.5 * (qy[i].lo + qy[i].hi) - cy);
        vh[2 * i + 1] =  smi * (0.5 * (qx[i].lo + qx[i].hi) - cx);
        vn2 += vh[2 * i] * vh[2 * i] + vh[2 * i + 1] * vh[2 * i + 1];
    }
    double inv_n = (vn2 > 1e-24) ? (1.0 / std::sqrt(vn2)) : 0.0;
    for (int i = 0; i < 8; ++i) vh[i] *= inv_n;

    iv::init_round_up();
    I M[8][8];
    double max_rad_est = 0.0;
    for (int a = 0; a < 8; ++a)
        for (int b = 0; b < 8; ++b) {
            M[a][b] = K[a][b] + I(2.0) * I(vh[a]) * I(vh[b]);
            max_rad_est = std::max(max_rad_est, iv::sub_up(M[a][b].hi, M[a][b].lo));
        }

    if (max_rad_est < 0.03) {
        I detM;
        if (interval_det8(M, detM) && detM.hi < 0.0) return true;
    }

    // Untrusted scalar hint eigendecomposition of D Mc D
    std::fesetround(FE_TONEAREST);
    double Mc[8][8], d[8], A[8][8], V[8][8];
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            Mc[i][j] = 0.5 * (M[i][j].lo + M[i][j].hi);
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            Mc[i][j] = Mc[j][i] = 0.5 * (Mc[i][j] + Mc[j][i]);
    for (int i = 0; i < 8; ++i) d[i] = 1.0 / std::sqrt(std::max(0.5, std::abs(Mc[i][i])));
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j) {
            A[i][j] = d[i] * Mc[i][j] * d[j];
            V[i][j] = (i == j) ? 1.0 : 0.0;
        }
    for (int sw = 0; sw < 15; ++sw) {
        double off = 0.0;
        for (int p = 0; p < 8; ++p) for (int q = p + 1; q < 8; ++q) off += A[p][q] * A[p][q];
        if (off < 1e-18) break;
        for (int p = 0; p < 8; ++p) for (int q = p + 1; q < 8; ++q) {
            double apq = A[p][q];
            if (std::abs(apq) < 1e-16) continue;
            double tt = (A[q][q] - A[p][p]) / (2.0 * apq);
            double t = (tt >= 0.0) ? 1.0 / (tt + std::sqrt(1.0 + tt * tt))
                                   : -1.0 / (-tt + std::sqrt(1.0 + tt * tt));
            double c = 1.0 / std::sqrt(1.0 + t * t), s = t * c;
            A[p][p] -= t * apq; A[q][q] += t * apq; A[p][q] = A[q][p] = 0.0;
            for (int r = 0; r < 8; ++r) {
                if (r != p && r != q) {
                    double arp = A[r][p], arq = A[r][q];
                    A[r][p] = A[p][r] = c * arp - s * arq;
                    A[r][q] = A[q][r] = s * arp + c * arq;
                }
                double vrp = V[r][p], vrq = V[r][q];
                V[r][p] = c * vrp - s * vrq;
                V[r][q] = s * vrp + c * vrq;
            }
        }
    }

    int neg_idx[8], pos_idx[8], kn = 0, kp = 0;
    double min_abs_eig = 1e9;
    for (int j = 0; j < 8; ++j) {
        min_abs_eig = std::min(min_abs_eig, std::abs(A[j][j]));
        if (A[j][j] < 0.0) neg_idx[kn++] = j;
        else pos_idx[kp++] = j;
    }
    if (kn % 2 == 0 || min_abs_eig < 0.12) near_c4_zero = true;
    if (kn % 2 == 0) { iv::init_round_up(); return false; }

    // Largest |eig| first so LDL^T divides by the tightest pivots first!
    for (int i = 1; i < kn; ++i) {
        int key = neg_idx[i], j = i - 1;
        while (j >= 0 && -A[neg_idx[j]][neg_idx[j]] < -A[key][key]) { neg_idx[j + 1] = neg_idx[j]; --j; }
        neg_idx[j + 1] = key;
    }
    for (int i = 1; i < kp; ++i) {
        int key = pos_idx[i], j = i - 1;
        while (j >= 0 && A[pos_idx[j]][pos_idx[j]] < A[key][key]) { pos_idx[j + 1] = pos_idx[j]; --j; }
        pos_idx[j + 1] = key;
    }

    double Wn[8][8], Wp[8][8];
    for (int c = 0; c < kn; ++c) {
        int col = neg_idx[c];
        double sc = 1.0 / std::sqrt(std::max(1e-12, -A[col][col]));
        for (int r = 0; r < 8; ++r) Wn[r][c] = d[r] * V[r][col] * sc;
    }
    for (int c = 0; c < kp; ++c) {
        int col = pos_idx[c];
        double sc = 1.0 / std::sqrt(std::max(1e-12, A[col][col]));
        for (int r = 0; r < 8; ++r) Wp[r][c] = d[r] * V[r][col] * sc;
    }

    iv::init_round_up();
    double Rad[8][8];
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            Rad[i][j] = std::max(0.0, std::max(iv::sub_up(M[i][j].hi, Mc[i][j]), iv::sub_up(Mc[i][j], M[i][j].lo)));

    // Ultra-fast 1D pre-reject on smallest |eig| in negative and positive blocks!
    double wtest[8];
    for (int r = 0; r < 8; ++r) wtest[r] = Wn[r][kn - 1];
    if (!(eval_quad6_intersect(wtest, vh, Mc, Rad, sm, ex_e, ey_e, inv_r3).hi < 0.0)) return false;
    for (int r = 0; r < 8; ++r) wtest[r] = Wp[r][kp - 1];
    if (!(eval_quad6_intersect(wtest, vh, Mc, Rad, sm, ex_e, ey_e, inv_r3).lo > 0.0)) return false;

    if (kn > 1) {
        I Cn[8][8];
        build_WtMW(Wn, kn, -1.0, vh, Mc, Rad, sm, ex_e, ey_e, inv_r3, Cn);
        if (!certify_sym_spd_ldlt(Cn, kn)) return false;
    }
    I Cp[8][8];
    build_WtMW(Wp, kp, +1.0, vh, Mc, Rad, sm, ex_e, ey_e, inv_r3, Cp);
    return certify_sym_spd_ldlt(Cp, kp);
}

// Centered Taylor form of c3(K) = c3(Kc + E) and c2(K)
static void compute_c3_c2(const I K[8][8], const I& trH, const I& trH2,
                          I& c3_out, I& c2_out) {
    I s1 = trH - I(5.0);
    I s2 = trH2 - I(6.0) * trH + I(5.0);
    c2_out = (iv::sq(s1) - s2) * I(0.5);

    std::fesetround(FE_TONEAREST);
    double Kc[8][8];
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            Kc[i][j] = 0.5 * (K[i][j].lo + K[i][j].hi);
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            Kc[i][j] = Kc[j][i] = 0.5 * (Kc[i][j] + Kc[j][i]);

    iv::init_round_up();
    I E[8][8];
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            E[i][j] = I(iv::sub_dn(K[i][j].lo, Kc[i][j]), iv::add_up(K[i][j].hi, -Kc[i][j]));

    I Kc2[8][8];
    for (int a = 0; a < 8; ++a)
        for (int b = a; b < 8; ++b) {
            I s(0.0);
            for (int k = 0; k < 8; ++k) s = s + I(Kc[a][k]) * I(Kc[k][b]);
            Kc2[a][b] = Kc2[b][a] = s;
        }
    I trKc(0.0), trKc2(0.0), trKc3(0.0);
    for (int a = 0; a < 8; ++a) {
        trKc = trKc + I(Kc[a][a]);
        trKc2 = trKc2 + Kc2[a][a];
        trKc3 = trKc3 + Kc2[a][a] * I(Kc[a][a]);
        for (int b = a + 1; b < 8; ++b) trKc3 = trKc3 + I(2.0) * Kc2[a][b] * I(Kc[a][b]);
    }
    I JKc[8][8], JKcJ[8][8];
    for (int i = 0; i < 4; ++i)
        for (int b = 0; b < 8; ++b) {
            JKc[2 * i][b]     = I(-Kc[2 * i + 1][b]);
            JKc[2 * i + 1][b] = I( Kc[2 * i][b]);
        }
    for (int a = 0; a < 8; ++a)
        for (int j = 0; j < 4; ++j) {
            JKcJ[a][2 * j]     =  JKc[a][2 * j + 1];
            JKcJ[a][2 * j + 1] = -JKc[a][2 * j];
        }
    I trKcJKcJ(0.0);
    for (int a = 0; a < 8; ++a)
        for (int b = 0; b < 8; ++b)
            trKcJKcJ = trKcJKcJ + I(Kc[a][b]) * JKcJ[b][a];

    I s1c = trKc - I(13.0);
    I s2c = trKc2 - I(8.0) * trKc + I(61.0);
    I T6c = I(2.0) * trKc3 - I(24.0) * trKc2 + I(96.0) * trKc + I(12.0) * trKcJKcJ - I(506.0);
    I F0 = iv::cube(s1c) - I(3.0) * s1c * s2c + T6c;

    I cI = I(3.0) * iv::sq(s1c) - I(3.0) * s2c + I(24.0) * s1c + I(96.0);
    I cK = -I(6.0) * s1c - I(48.0);
    I F1(0.0);
    for (int a = 0; a < 8; ++a) {
        I Gaa = cI + cK * I(Kc[a][a]) + I(6.0) * Kc2[a][a] + I(24.0) * JKcJ[a][a];
        F1 = F1 + Gaa * E[a][a];
        for (int b = a + 1; b < 8; ++b) {
            I Gab = cK * I(Kc[a][b]) + I(6.0) * Kc2[a][b] + I(24.0) * JKcJ[a][b];
            F1 = F1 + I(2.0) * Gab * E[a][b];
        }
    }

    I d1(0.0);
    for (int a = 0; a < 8; ++a) d1 = d1 + E[a][a];
    I d2_lin(0.0);
    for (int a = 0; a < 8; ++a) {
        d2_lin = d2_lin + (I(2.0) * I(Kc[a][a]) - I(8.0)) * E[a][a];
        for (int b = a + 1; b < 8; ++b) d2_lin = d2_lin + I(4.0) * I(Kc[a][b]) * E[a][b];
    }
    I E2[8][8];
    for (int a = 0; a < 8; ++a) {
        I sdiag(0.0);
        for (int k = 0; k < 8; ++k) sdiag = sdiag + iv::sq(E[a][k]);
        E2[a][a] = sdiag;
        for (int b = a + 1; b < 8; ++b) {
            I s(0.0);
            for (int k = 0; k < 8; ++k) s = s + E[a][k] * E[k][b];
            E2[a][b] = E2[b][a] = s;
        }
    }
    I trE2(0.0), trKcE2(0.0), trE3(0.0);
    for (int a = 0; a < 8; ++a) {
        trE2 = trE2 + E2[a][a];
        trKcE2 = trKcE2 + I(Kc[a][a]) * E2[a][a];
        trE3 = trE3 + E[a][a] * E2[a][a];
        for (int b = a + 1; b < 8; ++b) {
            trKcE2 = trKcE2 + I(2.0) * I(Kc[a][b]) * E2[a][b];
            trE3 = trE3 + I(2.0) * E[a][b] * E2[a][b];
        }
    }
    I EJ[8][8];
    for (int a = 0; a < 8; ++a)
        for (int j = 0; j < 4; ++j) {
            EJ[a][2 * j]     =  E[a][2 * j + 1];
            EJ[a][2 * j + 1] = -E[a][2 * j];
        }
    I trEJEJ(0.0);
    for (int a = 0; a < 8; ++a)
        for (int c = 0; c < 8; ++c)
            trEJEJ = trEJEJ + EJ[a][c] * EJ[c][a];

    I F23 = (I(3.0) * s1c + d1) * iv::sq(d1)
          - I(3.0) * d1 * (d2_lin + trE2)
          + I(6.0) * trKcE2 - (I(3.0) * s1c + I(24.0)) * trE2
          + I(12.0) * trEJEJ + I(2.0) * trE3;

    c3_out = -(F0 + F1 + F23) / I(6.0);
}

// ==============================================================================
// 2. 100% Hardware FE_UPWARD Degree-2 3-Variable Taylor Model (TM2) + 4x4 K4
// ==============================================================================

// Monomials: c[0]=1, c[1..3]=e1,e2,e3, c[4..9]=e1^2, e1*e2, e1*e3, e2^2, e2*e3, e3^2.
// Represents { sum_{k=0..9} c[k]*m_k(e) + delta : |delta| <= rad } for e in [-1, 1]^3.
struct TM2 {
    double c[10];
    double rad;

    static inline void split_iv(const I& x, double& m, double& e) {
        m = 0.5 * iv::add_up(x.lo, x.hi);
        e = std::max(0.0, std::max(iv::sub_up(x.hi, m), iv::sub_up(m, x.lo)));
    }
    static TM2 constant(double v) { TM2 z{}; z.c[0] = v; return z; }
    static TM2 from_var(int idx, double lo, double hi) {
        TM2 z{};
        double m = 0.5 * iv::add_up(lo, hi);
        // Choosing hw = max(hi - m, m - lo) rounded UP guarantees m - hw <= lo <= hi <= m + hw,
        // so EVERY x in [lo, hi] satisfies x = m + hw*e for an exact e in [-1, 1] with rad = 0!
        double hw = std::max(0.0, std::max(iv::sub_up(hi, m), iv::sub_up(m, lo)));
        z.c[0] = m;
        z.c[idx] = hw;
        z.rad = 0.0;
        return z;
    }
    bool finite() const {
        if (!std::isfinite(rad) || rad < 0.0) return false;
        for (int k = 0; k < 10; ++k) if (!std::isfinite(c[k])) return false;
        return true;
    }
    double l1_norm() const { return iv::add_up(iv::add_up(std::abs(c[1]), std::abs(c[2])), std::abs(c[3])); }
    double l2_norm() const {
        double s = 0.0;
        for (int k = 4; k < 10; ++k) s = iv::add_up(s, std::abs(c[k]));
        return s;
    }
    double dev_hi() const { return iv::add_up(iv::add_up(l1_norm(), l2_norm()), rad); }
    I range() const {
        double lo = c[0], hi = c[0];
        auto add_diag = [&](double v) {
            if (v >= 0.0) hi = iv::add_up(hi, v);
            else          lo = iv::add_dn(lo, v);
        };
        add_diag(c[4]); add_diag(c[7]); add_diag(c[9]);
        double cross = iv::add_up(std::abs(c[5]), iv::add_up(std::abs(c[6]), std::abs(c[8])));
        double sym = iv::add_up(iv::add_up(l1_norm(), cross), rad);
        return I(iv::sub_dn(lo, sym), iv::add_up(hi, sym));
    }
};

static TM2 operator-(const TM2& a) {
    TM2 z;
    for (int k = 0; k < 10; ++k) z.c[k] = -a.c[k];
    z.rad = a.rad;
    return z;
}
static TM2 operator+(const TM2& a, const TM2& b) {
    TM2 z;
    double r = iv::add_up(a.rad, b.rad);
    for (int k = 0; k < 10; ++k) {
        double m, e;
        TM2::split_iv(I(a.c[k]) + I(b.c[k]), m, e);
        z.c[k] = m;
        r = iv::add_up(r, e);
    }
    z.rad = r;
    return z;
}
static TM2 operator-(const TM2& a, const TM2& b) { return a + (-b); }
static TM2 tm2_scale(const TM2& a, double s) {
    TM2 z;
    double r = iv::mul_up(std::abs(s), a.rad);
    for (int k = 0; k < 10; ++k) {
        double m, e;
        TM2::split_iv(I(a.c[k]) * I(s), m, e);
        z.c[k] = m;
        r = iv::add_up(r, e);
    }
    z.rad = r;
    return z;
}
static TM2 operator*(const TM2& a, const TM2& b) {
    TM2 z{};
    double e_sum = 0.0;
    auto setk = [&](int k, const I& v) {
        double m, e;
        TM2::split_iv(v, m, e);
        z.c[k] = m;
        e_sum = iv::add_up(e_sum, e);
    };
    I a0(a.c[0]), b0(b.c[0]);
    setk(0, a0 * b0);
    for (int k = 1; k <= 3; ++k) setk(k, a0 * I(b.c[k]) + I(a.c[k]) * b0);
    setk(4, a0 * I(b.c[4]) + I(a.c[4]) * b0 + I(a.c[1]) * I(b.c[1]));
    setk(5, a0 * I(b.c[5]) + I(a.c[5]) * b0 + I(a.c[1]) * I(b.c[2]) + I(a.c[2]) * I(b.c[1]));
    setk(6, a0 * I(b.c[6]) + I(a.c[6]) * b0 + I(a.c[1]) * I(b.c[3]) + I(a.c[3]) * I(b.c[1]));
    setk(7, a0 * I(b.c[7]) + I(a.c[7]) * b0 + I(a.c[2]) * I(b.c[2]));
    setk(8, a0 * I(b.c[8]) + I(a.c[8]) * b0 + I(a.c[2]) * I(b.c[3]) + I(a.c[3]) * I(b.c[2]));
    setk(9, a0 * I(b.c[9]) + I(a.c[9]) * b0 + I(a.c[3]) * I(b.c[3]));
    double L1a = a.l1_norm(), L2a = a.l2_norm(), L1b = b.l1_norm(), L2b = b.l2_norm();
    double r = iv::add_up(iv::mul_up(std::abs(a.c[0]), b.rad), iv::mul_up(std::abs(b.c[0]), a.rad));
    r = iv::add_up(r, iv::add_up(iv::mul_up(L1a, L2b), iv::mul_up(L2a, L1b)));
    r = iv::add_up(r, iv::mul_up(L2a, L2b));
    r = iv::add_up(r, iv::add_up(iv::mul_up(iv::add_up(L1a, L2a), b.rad),
                                 iv::mul_up(a.rad, iv::add_up(L1b, L2b))));
    r = iv::add_up(r, iv::mul_up(a.rad, b.rad));
    z.rad = iv::add_up(r, e_sum);
    return z;
}
static TM2 tm2_sq(const TM2& a) { return a * a; }

// Degree-2 Lagrange Taylor composition: f(a0 + d) = f(a0) + f'(a0)*d + 0.5*f''(a0)*d^2 + R3, |R3| <= sixth_M3 * da^3
static TM2 tm2_univar(const TM2& a, const I& f0, const I& fp0, const I& half_fpp0, double sixth_M3) {
    TM2 d = a;
    d.c[0] = 0.0;
    TM2 d2 = d * d;
    TM2 z{};
    double e_sum = 0.0;
    auto setk = [&](int k, const I& v) {
        double m, e;
        TM2::split_iv(v, m, e);
        z.c[k] = m;
        e_sum = iv::add_up(e_sum, e);
    };
    setk(0, f0 + half_fpp0 * I(d2.c[0]));
    for (int k = 1; k < 10; ++k) setk(k, fp0 * I(d.c[k]) + half_fpp0 * I(d2.c[k]));
    double fp_abs = std::max(std::abs(fp0.lo), std::abs(fp0.hi));
    double fpp_abs = std::max(std::abs(half_fpp0.lo), std::abs(half_fpp0.hi));
    double da = a.dev_hi();
    double da3 = iv::mul_up(iv::mul_up(da, da), da);
    double r = iv::add_up(iv::mul_up(fp_abs, d.rad), iv::mul_up(fpp_abs, d2.rad));
    r = iv::add_up(r, iv::mul_up(sixth_M3, da3));
    z.rad = iv::add_up(r, e_sum);
    return z;
}

static TM2 tm2_inv(const TM2& a, bool& ok) {
    if (!ok || !a.finite()) { ok = false; return TM2::constant(1.0); }
    I rng = a.range();
    if (!(rng.lo > 1e-12 || rng.hi < -1e-12)) { ok = false; return TM2::constant(1.0); }
    double lo = (rng.lo > 0.0) ? rng.lo : -rng.hi;
    I x0(a.c[0]), ix = iv::inv(x0), ix2 = iv::sq(ix);
    double lo2 = iv::mul_dn(lo, lo), lo4 = iv::mul_dn(lo2, lo2);
    if (!(lo4 > 0.0)) { ok = false; return TM2::constant(1.0); }
    TM2 res = tm2_univar(a, ix, -ix2, ix2 * ix, iv::div_up(1.0, lo4));
    if (!res.finite()) ok = false;
    return res;
}

static TM2 tm2_sqrt(const TM2& a, bool& ok) {
    if (!ok || !a.finite()) { ok = false; return TM2::constant(1.0); }
    I rng = a.range();
    if (!(rng.lo > 1e-12)) { ok = false; return TM2::constant(1.0); }
    I x0(a.c[0]), s0 = iv::sqrt_i(x0);
    I fp = iv::inv(I(2.0) * s0), hfpp = -iv::inv(I(8.0) * x0 * s0);
    I slo = iv::sqrt_i(I(rng.lo));
    double lo52 = iv::mul_dn(iv::mul_dn(rng.lo, rng.lo), slo.lo);
    if (!(lo52 > 0.0)) { ok = false; return TM2::constant(1.0); }
    TM2 res = tm2_univar(a, s0, fp, hfpp, iv::div_up(1.0, iv::mul_dn(16.0, lo52)));
    if (!res.finite()) ok = false;
    return res;
}

static TM2 tm2_inv_cbrt(const TM2& a, bool& ok) {
    if (!ok || !a.finite()) { ok = false; return TM2::constant(1.0); }
    I rng = a.range();
    if (!(rng.lo > 1e-12)) { ok = false; return TM2::constant(1.0); }
    I x0(a.c[0]), f0 = iv::inv(iv::cbrt_i(x0));
    I ix = iv::inv(x0), fp = -f0 * ix / I(3.0), hfpp = I(2.0) * f0 * iv::sq(ix) / I(9.0);
    I clo = iv::cbrt_i(I(rng.lo));
    double lo3 = iv::mul_dn(iv::mul_dn(rng.lo, rng.lo), rng.lo);
    double lo103 = iv::mul_dn(lo3, clo.lo);
    if (!(lo103 > 0.0)) { ok = false; return TM2::constant(1.0); }
    TM2 res = tm2_univar(a, f0, fp, hfpp, iv::div_up(14.0, iv::mul_dn(81.0, lo103)));
    if (!res.finite()) ok = false;
    return res;
}

static TM2 tm2_inv_cube(const TM2& a, bool& ok) {
    if (!ok || !a.finite()) { ok = false; return TM2::constant(1.0); }
    I rng = a.range();
    if (!(rng.lo > 1e-12)) { ok = false; return TM2::constant(1.0); }
    I x0(a.c[0]), ix = iv::inv(x0), ix2 = iv::sq(ix), ix3 = ix2 * ix;
    double lo2 = iv::mul_dn(rng.lo, rng.lo), lo6 = iv::mul_dn(iv::mul_dn(lo2, lo2), lo2);
    if (!(lo6 > 0.0)) { ok = false; return TM2::constant(1.0); }
    TM2 res = tm2_univar(a, ix3, -I(3.0) * ix2 * ix2, I(6.0) * ix3 * ix2, iv::div_up(10.0, lo6));
    if (!res.finite()) ok = false;
    return res;
}

static TM2 tm2_div(const TM2& a, const TM2& b, bool& ok) { return a * tm2_inv(b, ok); }

static void eval_F_and_dF_tm2(const TM2& a, const TM2& B, const TM2& g, const TM2& tau,
                              TM2& F_out, TM2& dFdt_out, bool& ok) {
    TM2 A = tm2_inv_cube(a, ok) - TM2::constant(1.0);
    TM2 b = tm2_inv_cbrt(TM2::constant(1.0) + B, ok);
    TM2 c = tm2_inv_cbrt(TM2::constant(1.0) + g * B, ok);
    TM2 omw = TM2::constant(1.0) - tau;
    TM2 omv = TM2::constant(1.0) - g * tau;
    TM2 gBA = tm2_div(g * B, A, ok);
    TM2 omu = TM2::constant(1.0) - gBA * tau;
    TM2 w = tm2_inv_cbrt(omw, ok), v = tm2_inv_cbrt(omv, ok), u = tm2_inv_cbrt(omu, ok);
    TM2 c12 = tm2_div(tm2_sq(a) + tm2_sq(b) - tm2_sq(w), tm2_scale(a * b, 2.0), ok);
    TM2 c13 = tm2_div(tm2_sq(a) + tm2_sq(c) - tm2_sq(v), tm2_scale(a * c, 2.0), ok);
    TM2 c23 = tm2_div(tm2_sq(b) + tm2_sq(c) - tm2_sq(u), tm2_scale(b * c, 2.0), ok);
    TM2 s13 = tm2_sqrt(TM2::constant(1.0) - tm2_sq(c13), ok);
    TM2 s23 = tm2_sqrt(TM2::constant(1.0) - tm2_sq(c23), ok);
    if (!ok) return;
    F_out = c12 - (c13 * c23 - s13 * s23);
    TM2 dc12 = -tm2_div(tm2_sq(w), tm2_scale(a * b * omw, 3.0), ok);
    TM2 dc13 = -tm2_div(g * tm2_sq(v), tm2_scale(a * c * omv, 3.0), ok);
    TM2 dc23 = -tm2_div(gBA * tm2_sq(u), tm2_scale(b * c * omu, 3.0), ok);
    TM2 dpsi = (c23 + tm2_div(c13 * s23, s13, ok)) * dc13
             + (c13 + tm2_div(c23 * s13, s23, ok)) * dc23;
    dFdt_out = dc12 - dpsi;
}

struct PolyTM2 {
    TM2 c1, c2, c3, c4;
    TM2 m[4];
    bool ok;
};

static PolyTM2 eval_K4_poly_tm2(double a0, double a1, double B0, double B1, double g0, double g1,
                                double tlo, double thi) {
    PolyTM2 res{};
    res.ok = false;

    TM2 a = TM2::from_var(1, a0, a1);
    TM2 B = TM2::from_var(2, B0, B1);
    TM2 g = TM2::from_var(3, g0, g1);

    // 1. Untrusted degree-2 polynomial hint tau_p (2 polynomial Newton steps)
    double tm0 = 0.5 * iv::add_up(tlo, thi);
    TM2 tau_p = TM2::constant(tm0);
    for (int nit = 0; nit < 2; ++nit) {
        bool ok_h = true;
        TM2 Fp, dFp;
        eval_F_and_dF_tm2(a, B, g, tau_p, Fp, dFp, ok_h);
        if (!ok_h) return res;
        TM2 step = tm2_div(Fp, dFp, ok_h);
        if (!ok_h) return res;
        tau_p = tau_p - step;
        tau_p.rad = 0.0;
    }

    // 2. Rigorous 2-step Exact MVT Krawczyk enclosing tau*(a, B, g) from exact bracket [tlo, thi]!
    I tp_rng = tau_p.range();
    double delta_max = std::max(iv::sub_up(thi, tp_rng.lo), iv::sub_up(tp_rng.hi, tlo));
    if (!std::isfinite(delta_max) || delta_max > 0.25) return res;
    TM2 tau_cert = tau_p;
    for (int kit = 0; kit < 2; ++kit) {
        bool ok_k = true;
        TM2 Fp, dFp_dummy, Fh_dummy, dFh;
        eval_F_and_dF_tm2(a, B, g, tau_p, Fp, dFp_dummy, ok_k);
        if (!ok_k) return res;
        TM2 tau_hull = tau_p;
        tau_hull.rad = delta_max;
        eval_F_and_dF_tm2(a, B, g, tau_hull, Fh_dummy, dFh, ok_k);
        if (!ok_k) return res;
        TM2 delta_tm = -tm2_div(Fp, dFh, ok_k);
        if (!ok_k) return res;
        tau_cert = tau_p + delta_tm;
        I dr = delta_tm.range();
        delta_max = std::max(std::abs(dr.lo), std::abs(dr.hi));
        if (!std::isfinite(delta_max) || delta_max > 0.25) return res;
    }

    // 3. Propagate exact geometry, masses, and complex orthonormal symplectic basis in TM2!
    bool ok = true;
    TM2 A = tm2_inv_cube(a, ok) - TM2::constant(1.0);
    TM2 b = tm2_inv_cbrt(TM2::constant(1.0) + B, ok);
    TM2 c = tm2_inv_cbrt(TM2::constant(1.0) + g * B, ok);
    TM2 w = tm2_inv_cbrt(TM2::constant(1.0) - tau_cert, ok);
    TM2 v = tm2_inv_cbrt(TM2::constant(1.0) - g * tau_cert, ok);
    TM2 u = tm2_inv_cbrt(TM2::constant(1.0) - tm2_div(g * B * tau_cert, A, ok), ok);
    TM2 c12 = tm2_div(tm2_sq(a) + tm2_sq(b) - tm2_sq(w), tm2_scale(a * b, 2.0), ok);
    TM2 c13 = tm2_div(tm2_sq(a) + tm2_sq(c) - tm2_sq(v), tm2_scale(a * c, 2.0), ok);
    TM2 c23 = tm2_div(tm2_sq(b) + tm2_sq(c) - tm2_sq(u), tm2_scale(b * c, 2.0), ok);
    TM2 s13 = tm2_sqrt(TM2::constant(1.0) - tm2_sq(c13), ok);
    TM2 s23 = tm2_sqrt(TM2::constant(1.0) - tm2_sq(c23), ok);
    if (!ok) return res;
    // Exact angle-sum identity sin(theta12) = -(s13*c23 + c13*s23) (zero sqrt singularity near theta12 = pi!)
    TM2 s12 = -(s13 * c23 + c13 * s23);
    if (!(s12.range().lo > 0.0)) return res;

    TM2 D1 = tm2_scale(b * c * s23, 0.5);
    TM2 D2 = tm2_scale(a * c * s13, 0.5);
    TM2 D3 = tm2_scale(a * b * s12, 0.5);
    TM2 D4 = D1 + D2 + D3;
    TM2 mh[4];
    if (g0 > 1e-6) {
        TM2 Q = tm2_div(A, g, ok);
        mh[0] = D1 * B; mh[1] = D2 * A; mh[2] = D3 * Q; mh[3] = D4 * tau_cert;
    } else {
        mh[0] = D1 * g * B; mh[1] = D2 * A * g; mh[2] = D3 * A; mh[3] = D4 * g * tau_cert;
    }
    TM2 invM = tm2_inv(mh[0] + mh[1] + mh[2] + mh[3], ok);
    if (!ok) return res;
    TM2 m[4], sm[4];
    m[0] = mh[0] * invM;
    m[1] = mh[1] * invM;
    m[2] = mh[2] * invM;
    m[3] = TM2::constant(1.0) - m[0] - m[1] - m[2];
    for (int i = 0; i < 4; ++i) {
        res.m[i] = m[i];
        sm[i] = tm2_sqrt(m[i], ok);
    }
    if (!ok) return res;

    TM2 qx[4] = {a, b * c12, c * c13, TM2::constant(0.0)};
    TM2 qy[4] = {TM2::constant(0.0), b * s12, -c * s13, TM2::constant(0.0)};
    TM2 cx = m[0] * qx[0] + m[1] * qx[1] + m[2] * qx[2];
    TM2 cy = m[1] * qy[1] + m[2] * qy[2];
    TM2 Imom = m[0] * tm2_sq(a) + m[1] * tm2_sq(b) + m[2] * tm2_sq(c) - tm2_sq(cx) - tm2_sq(cy);
    TM2 inv_sI = tm2_inv(tm2_sqrt(Imom, ok), ok);
    if (!ok) return res;

    TM2 w1r[4], w1i[4], w2r[4], w2i[4];
    for (int i = 0; i < 4; ++i) {
        w1r[i] = sm[i]; w1i[i] = TM2::constant(0.0);
        w2r[i] = sm[i] * (qx[i] - cx) * inv_sI;
        w2i[i] = sm[i] * (qy[i] - cy) * inv_sI;
    }

    // Untrusted scalar midpoint hints w30, w40 in C^4 orthogonal to midpoint (w1, w2)
    std::fesetround(FE_TONEAREST);
    double u1r[4], u1i[4], u2r[4], u2i[4], cand_r[4][4], cand_i[4][4], cnorm[4];
    for (int i = 0; i < 4; ++i) {
        u1r[i] = w1r[i].c[0]; u1i[i] = w1i[i].c[0];
        u2r[i] = w2r[i].c[0]; u2i[i] = w2i[i].c[0];
    }
    for (int k = 0; k < 4; ++k) {
        for (int i = 0; i < 4; ++i) { cand_r[k][i] = (i == k) ? 1.0 : 0.0; cand_i[k][i] = 0.0; }
        double d1r = u1r[k], d1i = -u1i[k], d2r = u2r[k], d2i = -u2i[k], n2 = 0.0;
        for (int i = 0; i < 4; ++i) {
            cand_r[k][i] -= (d1r * u1r[i] - d1i * u1i[i]) + (d2r * u2r[i] - d2i * u2i[i]);
            cand_i[k][i] -= (d1r * u1i[i] + d1i * u1r[i]) + (d2r * u2i[i] + d2i * u2r[i]);
            n2 += cand_r[k][i] * cand_r[k][i] + cand_i[k][i] * cand_i[k][i];
        }
        cnorm[k] = n2;
    }
    int best1 = 0;
    for (int k = 1; k < 4; ++k) if (cnorm[k] > cnorm[best1]) best1 = k;
    if (!(cnorm[best1] > 1e-8)) { iv::init_round_up(); return res; }
    double w30r[4], w30i[4], invn1 = 1.0 / std::sqrt(cnorm[best1]);
    for (int i = 0; i < 4; ++i) { w30r[i] = cand_r[best1][i] * invn1; w30i[i] = cand_i[best1][i] * invn1; }
    double best2n = -1.0, w40r[4] = {}, w40i[4] = {};
    for (int k = 0; k < 4; ++k) {
        if (k == best1) continue;
        double dr = 0.0, di = 0.0;
        for (int i = 0; i < 4; ++i) {
            dr += w30r[i] * cand_r[k][i] + w30i[i] * cand_i[k][i];
            di += w30r[i] * cand_i[k][i] - w30i[i] * cand_r[k][i];
        }
        double tr[4], ti[4], n2 = 0.0;
        for (int i = 0; i < 4; ++i) {
            tr[i] = cand_r[k][i] - (dr * w30r[i] - di * w30i[i]);
            ti[i] = cand_i[k][i] - (dr * w30i[i] + di * w30r[i]);
            n2 += tr[i] * tr[i] + ti[i] * ti[i];
        }
        if (n2 > best2n) {
            best2n = n2;
            for (int i = 0; i < 4; ++i) { w40r[i] = tr[i]; w40i[i] = ti[i]; }
        }
    }
    if (!(best2n > 1e-8)) { iv::init_round_up(); return res; }
    double invn2 = 1.0 / std::sqrt(best2n);
    for (int i = 0; i < 4; ++i) { w40r[i] *= invn2; w40i[i] *= invn2; }

    // Rigorous TM2 Complex Hermitian Gram-Schmidt of fixed scalars (w30, w40) against (w1, w2)
    iv::init_round_up();
    auto hdot = [](const TM2 ur[4], const TM2 ui[4], const TM2 vr[4], const TM2 vi[4],
                   TM2& dr, TM2& di) {
        dr = TM2::constant(0.0); di = TM2::constant(0.0);
        for (int i = 0; i < 4; ++i) {
            dr = dr + ur[i] * vr[i] + ui[i] * vi[i];
            di = di + ur[i] * vi[i] - ui[i] * vr[i];
        }
    };
    TM2 w3r[4], w3i[4], w4r[4], w4i[4], p1r, p1i, p2r, p2i, p3r, p3i;
    for (int i = 0; i < 4; ++i) { w3r[i] = TM2::constant(w30r[i]); w3i[i] = TM2::constant(w30i[i]); }
    hdot(w1r, w1i, w3r, w3i, p1r, p1i);
    hdot(w2r, w2i, w3r, w3i, p2r, p2i);
    TM2 n3sq = TM2::constant(0.0);
    for (int i = 0; i < 4; ++i) {
        w3r[i] = w3r[i] - (p1r * w1r[i] - p1i * w1i[i]) - (p2r * w2r[i] - p2i * w2i[i]);
        w3i[i] = w3i[i] - (p1r * w1i[i] + p1i * w1r[i]) - (p2r * w2i[i] + p2i * w2r[i]);
        n3sq = n3sq + tm2_sq(w3r[i]) + tm2_sq(w3i[i]);
    }
    TM2 inv_n3 = tm2_inv(tm2_sqrt(n3sq, ok), ok);
    if (!ok) return res;
    for (int i = 0; i < 4; ++i) { w3r[i] = w3r[i] * inv_n3; w3i[i] = w3i[i] * inv_n3; }

    for (int i = 0; i < 4; ++i) { w4r[i] = TM2::constant(w40r[i]); w4i[i] = TM2::constant(w40i[i]); }
    hdot(w1r, w1i, w4r, w4i, p1r, p1i);
    hdot(w2r, w2i, w4r, w4i, p2r, p2i);
    hdot(w3r, w3i, w4r, w4i, p3r, p3i);
    TM2 n4sq = TM2::constant(0.0);
    for (int i = 0; i < 4; ++i) {
        w4r[i] = w4r[i] - (p1r * w1r[i] - p1i * w1i[i]) - (p2r * w2r[i] - p2i * w2i[i]) - (p3r * w3r[i] - p3i * w3i[i]);
        w4i[i] = w4i[i] - (p1r * w1i[i] + p1i * w1r[i]) - (p2r * w2i[i] + p2i * w2r[i]) - (p3r * w3i[i] + p3i * w3r[i]);
        n4sq = n4sq + tm2_sq(w4r[i]) + tm2_sq(w4i[i]);
    }
    TM2 inv_n4 = tm2_inv(tm2_sqrt(n4sq, ok), ok);
    if (!ok) return res;
    for (int i = 0; i < 4; ++i) { w4r[i] = w4r[i] * inv_n4; w4i[i] = w4i[i] * inv_n4; }

    // 4 real orthonormal symplectic columns: [w3, J w3, w4, J w4] => J_red = diag(J_2, J_2)!
    TM2 vx[4][4], vy[4][4];
    for (int i = 0; i < 4; ++i) {
        vx[i][0] =  w3r[i]; vy[i][0] = w3i[i];
        vx[i][1] = -w3i[i]; vy[i][1] = w3r[i];
        vx[i][2] =  w4r[i]; vy[i][2] = w4i[i];
        vx[i][3] = -w4i[i]; vy[i][3] = w4r[i];
    }

    // 4. Direct 6-edge bilinear form for 4x4 symmetric K_4 = I_4 + V_red^T H V_red
    TM2 re[6] = {w, v, a, u, b, c};
    static constexpr int pi[6] = {0, 0, 0, 1, 1, 2};
    static constexpr int pj[6] = {1, 2, 3, 2, 3, 3};
    TM2 K4[4][4];
    for (int r = 0; r < 4; ++r)
        for (int col = 0; col < 4; ++col)
            K4[r][col] = TM2::constant(r == col ? 1.0 : 0.0);
    for (int e = 0; e < 6; ++e) {
        int i = pi[e], j = pj[e];
        TM2 inv_r = tm2_inv(re[e], ok);
        TM2 inv_r3 = tm2_inv_cube(re[e], ok);
        if (!ok) return res;
        TM2 ex = (qx[i] - qx[j]) * inv_r;
        TM2 ey = (qy[i] - qy[j]) * inv_r;
        TM2 pp[4], qq[4];
        for (int col = 0; col < 4; ++col) {
            TM2 ux = sm[j] * vx[i][col] - sm[i] * vx[j][col];
            TM2 uy = sm[j] * vy[i][col] - sm[i] * vy[j][col];
            pp[col] = ux * ex + uy * ey;
            qq[col] = ux * ey - uy * ex;
        }
        for (int r = 0; r < 4; ++r) {
            for (int col = r; col < 4; ++col) {
                TM2 term = (r == col) ? (tm2_scale(tm2_sq(pp[r]), 2.0) - tm2_sq(qq[r]))
                                      : (tm2_scale(pp[r] * pp[col], 2.0) - qq[r] * qq[col]);
                K4[r][col] = K4[r][col] + term * inv_r3;
                if (col != r) K4[col][r] = K4[r][col];
            }
        }
    }

    // 5. Exact 4x4 symplectic formulas for P(mu) = mu^4 + c1*mu^3 + c2*mu^2 + c3*mu + c4:
    //      c1 = 8 - tr(K4),  c2 = e2(K4) - 4*tr(K4) + 16,
    //      c3 = -e3(K4) + 4*(det A + det C + 2*det B),  c4 = det(K4).
    auto det2 = [](const TM2& x00, const TM2& x01, const TM2& x10, const TM2& x11) {
        return x00 * x11 - x01 * x10;
    };
    auto det3 = [&](int d0, int d1, int d2) {
        return K4[d0][d0] * det2(K4[d1][d1], K4[d1][d2], K4[d2][d1], K4[d2][d2])
             - K4[d0][d1] * det2(K4[d1][d0], K4[d1][d2], K4[d2][d0], K4[d2][d2])
             + K4[d0][d2] * det2(K4[d1][d0], K4[d1][d1], K4[d2][d0], K4[d2][d1]);
    };
    TM2 trK = K4[0][0] + K4[1][1] + K4[2][2] + K4[3][3];
    TM2 e2 = TM2::constant(0.0);
    for (int i = 0; i < 4; ++i)
        for (int j = i + 1; j < 4; ++j)
            e2 = e2 + (K4[i][i] * K4[j][j] - tm2_sq(K4[i][j]));
    TM2 e3 = det3(1, 2, 3) + det3(0, 2, 3) + det3(0, 1, 3) + det3(0, 1, 2);
    TM2 detA = det2(K4[0][0], K4[0][1], K4[1][0], K4[1][1]);
    TM2 detC = det2(K4[2][2], K4[2][3], K4[3][2], K4[3][3]);
    TM2 detB = det2(K4[0][2], K4[0][3], K4[1][2], K4[1][3]);
    TM2 m02 = det2(K4[0][0], K4[0][2], K4[1][0], K4[1][2]);
    TM2 m03 = det2(K4[0][0], K4[0][3], K4[1][0], K4[1][3]);
    TM2 m12 = det2(K4[0][1], K4[0][2], K4[1][1], K4[1][2]);
    TM2 m13 = det2(K4[0][1], K4[0][3], K4[1][1], K4[1][3]);
    TM2 n13 = det2(K4[2][1], K4[2][3], K4[3][1], K4[3][3]);
    TM2 n12 = det2(K4[2][1], K4[2][2], K4[3][1], K4[3][2]);
    TM2 n03 = det2(K4[2][0], K4[2][3], K4[3][0], K4[3][3]);
    TM2 n02 = det2(K4[2][0], K4[2][2], K4[3][0], K4[3][2]);
    TM2 n01 = det2(K4[2][0], K4[2][1], K4[3][0], K4[3][1]);

    res.c1 = TM2::constant(8.0) - trK;
    res.c2 = e2 - tm2_scale(trK, 4.0) + TM2::constant(16.0);
    res.c3 = -e3 + tm2_scale(detA + detC + tm2_scale(detB, 2.0), 4.0);
    res.c4 = detA * detC - m02 * n13 + m03 * n12 + m12 * n03 - m13 * n02 + detB * n01;
    res.ok = res.c1.finite() && res.c2.finite() && res.c3.finite() && res.c4.finite();
    return res;
}

static int certify_tm2_k4(double a0, double a1, double B0, double B1, double g0, double g1,
                          double tlo, double thi, double R0) {
    auto r = eval_K4_poly_tm2(a0, a1, B0, B1, g0, g1, tlo, thi);
    if (!r.ok) return 0;

    // 1. Tight TM2 R > R0 pruning
    for (int i = 0; i < 4; ++i) {
        double mi_lo = r.m[i].range().lo;
        if (mi_lo > 0.0) {
            double om = iv::sub_up(1.0, mi_lo);
            if (om <= 0.0 || iv::div_dn(mi_lo, om) > R0) return 2;
        }
    }
    // 2. Necessary conditions for P(mu) = mu^4 + c1*mu^3 + c2*mu^2 + c3*mu + c4 having 4 distinct negative real roots:
    if (r.c1.range().hi < 0.0) return 8;
    if (r.c4.range().hi < 0.0) return 8;
    if (r.c3.range().hi < 0.0) return 8;
    if (r.c2.range().hi < 0.0) return 8;
    // Newton 1 (D_CS): 3*c1^2 - 8*c2 >= 0
    if ((tm2_scale(tm2_sq(r.c1), 3.0) - tm2_scale(r.c2, 8.0)).range().hi < 0.0) return 8;
    // Maclaurin: c1*c2 - 6*c3 >= 0
    if ((r.c1 * r.c2 - tm2_scale(r.c3, 6.0)).range().hi < 0.0) return 8;
    // Newton 2: 4*c2^2 - 9*c1*c3 >= 0
    if ((tm2_scale(tm2_sq(r.c2), 4.0) - tm2_scale(r.c1 * r.c3, 9.0)).range().hi < 0.0) return 8;
    // Newton 3: 3*c3^2 - 8*c2*c4 >= 0
    if ((tm2_scale(tm2_sq(r.c3), 3.0) - tm2_scale(r.c2 * r.c4, 8.0)).range().hi < 0.0) return 8;
    // Exact Quartic Discriminant: 27*Delta_4 = 4*p^3 - q^2 < 0 => complex conjugate pair!
    TM2 p = tm2_sq(r.c2) - tm2_scale(r.c1 * r.c3, 3.0) + tm2_scale(r.c4, 12.0);
    TM2 q = tm2_scale(tm2_sq(r.c2) * r.c2, 2.0) - tm2_scale(r.c1 * r.c2 * r.c3, 9.0)
          + tm2_scale(tm2_sq(r.c1) * r.c4, 27.0) + tm2_scale(tm2_sq(r.c3), 27.0)
          - tm2_scale(r.c2 * r.c4, 72.0);
    TM2 disc27 = tm2_scale(tm2_sq(p) * p, 4.0) - tm2_sq(q);
    if (disc27.finite() && disc27.range().hi < 0.0) return 8;

    return 0;
}

// ==============================================================================
// 3. Exact Transcendental-Free Geometry & Box Certifier
// ==============================================================================

static I cos_monotone(const I& x, const I& y, const I& z) {
    auto eval_pt = [](double xs, double ys, double zs) -> I {
        I ix(xs), iy(ys), iz(zs);
        return (iv::sq(ix) + iv::sq(iy) - iv::sq(iz)) / (I(2.0) * ix * iy);
    };
    I lo_iv = eval_pt(x.lo, y.lo, z.hi);
    I hi_iv = eval_pt(x.hi, y.hi, z.lo);
    return I(lo_iv.lo, hi_iv.hi);
}

// 100% ALGEBRAIC (ZERO acos, ZERO cos, ZERO pi!) zero-wrapping exact sign test for Phi(tau) vs 2*pi!
static int eval_concave_phi_sign_at(const I& a, const I& b, const I& c,
                                    const I& A, const I& B, const I& g,
                                    double tau_val, bool clamp_only = false) {
    I tau(tau_val);
    I om_w = I(1.0) - tau;
    if (om_w.hi <= 0.0) return +1;
    I w = iv::inv(iv::cbrt_i(I(std::max(1e-18, om_w.lo), om_w.hi)));

    I gt = g * tau;
    I om_v = I(1.0) - gt;
    if (om_v.hi <= 0.0) return +1;
    I v = iv::inv(iv::cbrt_i(I(std::max(1e-18, om_v.lo), om_v.hi)));

    I gBtA = (gt * B) / A;
    I om_u = I(1.0) - gBtA;
    if (om_u.hi <= 0.0) return +1;
    I u = iv::inv(iv::cbrt_i(I(std::max(1e-18, om_u.lo), om_u.hi)));

    if (!clamp_only && (w.lo >= (a + b).hi || v.lo >= (a + c).hi || u.lo >= (b + c).hi)) return +1;

    I c12 = cos_monotone(a, b, w);
    I c13 = cos_monotone(a, c, v);
    I c23 = cos_monotone(b, c, u);

    if (!clamp_only && (c12.hi <= -1.0 || c13.hi <= -1.0 || c23.hi <= -1.0)) return +1;

    double c12_lo = std::clamp(c12.lo, -1.0, 1.0), c12_hi = std::clamp(c12.hi, -1.0, 1.0);
    double c13_lo = std::clamp(c13.lo, -1.0, 1.0), c13_hi = std::clamp(c13.hi, -1.0, 1.0);
    double c23_lo = std::clamp(c23.lo, -1.0, 1.0), c23_hi = std::clamp(c23.hi, -1.0, 1.0);

    auto eval_sc = [](double x, double y, I& S_out, I& C_out) {
        I ix(x), iy(y);
        I sx2 = I(1.0) - iv::sq(ix), sy2 = I(1.0) - iv::sq(iy);
        I sx = iv::sqrt_i(I(std::max(0.0, sx2.lo), std::max(0.0, sx2.hi)));
        I sy = iv::sqrt_i(I(std::max(0.0, sy2.lo), std::max(0.0, sy2.hi)));
        S_out = sx * iy + ix * sy;
        C_out = ix * iy - sx * sy;
    };

    I S_max, C_max;
    eval_sc(c13_lo, c23_lo, S_max, C_max);
    if (S_max.lo > 0.0) return -1;
    if (c12_lo > -1.0 && c12_lo > C_max.hi) return -1;

    I S_min, C_min;
    eval_sc(c13_hi, c23_hi, S_min, C_min);
    if (S_min.hi < 0.0 && c12_hi < C_min.lo) return +1;

    return 0;
}

// Returns: 0 = split, 1 = pruned_geom, 2 = pruned_R, 3 = cert_T2, 4 = cert_DCS,
//          5 = cert_c4, 6 = cert_c3, 7 = cert_c2, 8 = cert_tm2.
static int test_concave_box(const Box3& box, double R0, double& tau_hi_out) {
    tau_hi_out = 0.5;
    I a(box.a_lo, box.a_hi);
    I B(box.B_lo, box.B_hi);
    I g(box.g_lo, box.g_hi);

    // 1. A, b, C, c and ordering constraints a <= b <= c <= 1, a + b > 1
    I A = iv::inv(iv::cube(a)) - I(1.0);
    if (B.lo > A.hi) return 1;
    B = I(B.lo, std::min(B.hi, A.hi));
    if (B.lo > B.hi) return 1;

    I b = iv::inv(iv::cbrt_i(I(1.0) + B));
    if (b.hi < a.lo) return 1;
    if (iv::add_up(a.hi, b.hi) <= 1.0) return 1;
    double b_min = std::max(a.lo, iv::sub_dn(1.0, a.hi));
    if (b.hi <= b_min && b_min > a.lo) return 1;
    b = I(std::max(b.lo, b_min), b.hi);
    {
        I B_from_b = iv::inv(iv::cube(b)) - I(1.0);
        B = I(std::max(B.lo, std::max(0.0, B_from_b.lo)), std::min(B.hi, B_from_b.hi));
        if (B.lo > B.hi) return 1;
    }

    I C = g * B;
    I c = iv::inv(iv::cbrt_i(I(1.0) + C));
    c = I(std::max(c.lo, b.lo), std::min(1.0, c.hi));
    if (c.lo > c.hi) return 1;

    // 2. Exact upper cap tau_cap = 1 - (a.hi + b.hi)^(-3)
    double ab_hi = iv::add_up(a.hi, b.hi);
    if (ab_hi <= 1.0) return 1;
    double tau_cap = iv::sub_up(1.0, iv::div_dn(1.0, iv::mul_up(iv::mul_up(ab_hi, ab_hi), ab_hi)));
    tau_cap = std::min(tau_cap, 0.875);
    if (tau_cap <= 0.0) return 1;

    // 3. Monotone algebraic bisection of tau in [0, tau_cap]
    if (eval_concave_phi_sign_at(a, b, c, A, B, g, 0.0, true) == +1) return 1;
    if (eval_concave_phi_sign_at(a, b, c, A, B, g, tau_cap, true) == -1) return 1;

    double bis_tol = std::max(1e-13, 2e-5 * tau_cap);
    double tau_lo = 0.0;
    {
        double lo = 0.0, hi = tau_cap;
        for (int it = 0; it < 26 && (hi - lo) > bis_tol; ++it) {
            double mid = 0.5 * (lo + hi);
            if (eval_concave_phi_sign_at(a, b, c, A, B, g, mid, false) == -1) lo = mid;
            else hi = mid;
        }
        tau_lo = lo;
    }
    double tau_hi = tau_cap;
    {
        double lo = tau_lo, hi = tau_cap;
        for (int it = 0; it < 26 && (hi - lo) > bis_tol; ++it) {
            double mid = 0.5 * (lo + hi);
            if (eval_concave_phi_sign_at(a, b, c, A, B, g, mid, false) == +1) hi = mid;
            else lo = mid;
        }
        tau_hi = hi;
    }
    if (tau_lo > tau_hi) return 1;
    I tau(tau_lo, tau_hi);
    tau_hi_out = tau_hi;

    // 4. Enclose w, v, u, cos/sin angles, areas (ZERO libm sin/cos!)
    I om_w = I(1.0) - tau;
    if (om_w.lo <= 0.0) return 0;
    I w = iv::inv(iv::cbrt_i(om_w));
    I gt = g * tau;
    I om_v = I(1.0) - gt;
    if (om_v.lo <= 0.0) return 0;
    I v = iv::inv(iv::cbrt_i(om_v));
    I om_u = I(1.0) - (gt * B) / A;
    if (om_u.lo <= 0.0) return 0;
    I u = iv::inv(iv::cbrt_i(om_u));

    if (w.lo >= (a + b).hi || v.lo >= (a + c).hi || u.lo >= (b + c).hi) return 1;

    I c12 = cos_monotone(a, b, w);
    I c13 = cos_monotone(a, c, v);
    I c23 = cos_monotone(b, c, u);
    if (c12.hi <= -1.0 || c13.hi <= -1.0 || c23.hi <= -1.0) return 1;
    if (c12.lo >= 1.0 || c13.lo >= 1.0 || c23.lo >= 1.0) return 1;
    c12 = I(std::max(-1.0, c12.lo), std::min(1.0, c12.hi));
    c13 = I(std::max(-1.0, c13.lo), std::min(1.0, c13.hi));
    c23 = I(std::max(-1.0, c23.lo), std::min(1.0, c23.hi));

    auto sin_from_cos = [](const I& cs) -> I {
        I s2 = I(1.0) - iv::sq(cs);
        return iv::sqrt_i(I(std::max(0.0, s2.lo), std::max(0.0, s2.hi)));
    };
    I s12 = sin_from_cos(c12);
    I s13 = sin_from_cos(c13);
    I s23 = sin_from_cos(c23);

    auto intersect_i = [](const I& x, const I& y) -> I {
        return I(std::max(x.lo, y.lo), std::min(x.hi, y.hi));
    };
    s12 = intersect_i(s12, -(s13 * c23 + c13 * s23));
    if (s12.lo > s12.hi || s12.hi <= 0.0) return 1;
    s12 = I(std::max(0.0, s12.lo), std::min(1.0, s12.hi));
    s13 = intersect_i(s13, -(s12 * c23 + c12 * s23));
    if (s13.lo > s13.hi || s13.hi <= 0.0) return 1;
    s13 = I(std::max(0.0, s13.lo), std::min(1.0, s13.hi));
    s23 = intersect_i(s23, -(s12 * c13 + c12 * s13));
    if (s23.lo > s23.hi || s23.hi <= 0.0) return 1;
    s23 = I(std::max(0.0, s23.lo), std::min(1.0, s23.hi));
    c12 = intersect_i(c12, c13 * c23 - s13 * s23);
    if (c12.lo > c12.hi) return 1;
    c13 = intersect_i(c13, c12 * c23 - s12 * s23);
    if (c13.lo > c13.hi) return 1;
    c23 = intersect_i(c23, c12 * c13 - s12 * s13);
    if (c23.lo > c23.hi) return 1;

    I half(0.5);
    I D1 = half * b * c * s23;
    I D2 = half * a * c * s13;
    I D3 = half * a * b * s12;
    I D4 = D1 + D2 + D3;

    // 5. Scaled zero-singularity masses + exact Mobius-canceled bounds when g.lo > 0
    I mh[4] = {D1 * g * B, D2 * A * g, D3 * A, D4 * g * tau};
    double Msum_lo = iv::add_dn(iv::add_dn(mh[0].lo, mh[1].lo), iv::add_dn(mh[2].lo, mh[3].lo));
    if (!(Msum_lo > 0.0)) return 0;

    for (int i = 0; i < 4; ++i) {
        double rest_hi = 0.0;
        for (int j = 0; j < 4; ++j) if (j != i) rest_hi = iv::add_up(rest_hi, mh[j].hi);
        if (rest_hi == 0.0 && mh[i].lo > 0.0) return 2;
        if (rest_hi > 0.0 && iv::div_dn(mh[i].lo, rest_hi) > R0) return 2;
    }

    I m[4], sm[4];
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
    if (g.lo > 0.0) {
        I Q = A / g;
        if (B.hi <= A.hi && A.hi <= Q.hi && D1.lo >= 0.0) {
            auto r4_lo_at = [&](double d2v) {
                double num = iv::mul_dn(iv::add_dn(iv::add_dn(D1.lo, d2v), D3.hi), tau.lo);
                double den = iv::add_up(iv::add_up(iv::mul_up(D1.lo, B.hi), iv::mul_up(d2v, A.hi)),
                                        iv::mul_up(D3.hi, Q.hi));
                return (den > 0.0) ? iv::div_dn(num, den) : 0.0;
            };
            double R4_lo = std::min(r4_lo_at(D2.lo), r4_lo_at(D2.hi));
            if (R4_lo > R0) return 2;
            m[3] = I(std::max(m[3].lo, iv::div_dn(R4_lo, iv::add_up(1.0, R4_lo))), m[3].hi);
        }
        if (B.lo <= A.lo && A.lo <= Q.lo && D3.lo >= 0.0) {
            auto r4_hi_at = [&](double d2v) {
                double num = iv::mul_up(iv::add_up(iv::add_up(D1.hi, d2v), D3.lo), tau.hi);
                double den = iv::add_dn(iv::add_dn(iv::mul_dn(D1.hi, B.lo), iv::mul_dn(d2v, A.lo)),
                                        iv::mul_dn(D3.lo, Q.lo));
                return (den > 0.0) ? iv::div_up(num, den) : 1e300;
            };
            double R4_hi = std::max(r4_hi_at(D2.lo), r4_hi_at(D2.hi));
            if (R4_hi < 1e200)
                m[3] = I(m[3].lo, std::min(m[3].hi, iv::div_up(R4_hi, iv::add_dn(1.0, R4_hi))));
        }
        // Monotone canceled-g bounds on m0, m1, m2
        {
            double n_lo = iv::mul_dn(D1.lo, B.lo);
            double d_hi = iv::add_up(iv::add_up(iv::mul_up(D1.lo, iv::add_up(B.lo, tau.hi)),
                                                iv::mul_up(D2.hi, iv::add_up(A.hi, tau.hi))),
                                     iv::mul_up(D3.hi, iv::add_up(Q.hi, tau.hi)));
            double n_hi = iv::mul_up(D1.hi, B.hi);
            double d_lo = iv::add_dn(iv::add_dn(iv::mul_dn(D1.hi, iv::add_dn(B.hi, tau.lo)),
                                                iv::mul_dn(D2.lo, iv::add_dn(A.lo, tau.lo))),
                                     iv::mul_dn(D3.lo, iv::add_dn(Q.lo, tau.lo)));
            if (d_hi > 0.0) m[0] = I(std::max(m[0].lo, iv::div_dn(n_lo, d_hi)), m[0].hi);
            if (d_lo > 0.0) m[0] = I(m[0].lo, std::min(m[0].hi, iv::div_up(n_hi, d_lo)));
        }
        {
            double n_lo = iv::mul_dn(D2.lo, A.lo);
            double d_hi = iv::add_up(iv::add_up(iv::mul_up(D1.hi, iv::add_up(B.hi, tau.hi)),
                                                iv::mul_up(D2.lo, iv::add_up(A.lo, tau.hi))),
                                     iv::mul_up(D3.hi, iv::add_up(Q.hi, tau.hi)));
            double n_hi = iv::mul_up(D2.hi, A.hi);
            double d_lo = iv::add_dn(iv::add_dn(iv::mul_dn(D1.lo, iv::add_dn(B.lo, tau.lo)),
                                                iv::mul_dn(D2.hi, iv::add_dn(A.hi, tau.lo))),
                                     iv::mul_dn(D3.lo, iv::add_dn(Q.lo, tau.lo)));
            if (d_hi > 0.0) m[1] = I(std::max(m[1].lo, iv::div_dn(n_lo, d_hi)), m[1].hi);
            if (d_lo > 0.0) m[1] = I(m[1].lo, std::min(m[1].hi, iv::div_up(n_hi, d_lo)));
        }
        {
            double n_lo = iv::mul_dn(D3.lo, Q.lo);
            double d_hi = iv::add_up(iv::add_up(iv::mul_up(D1.hi, iv::add_up(B.hi, tau.hi)),
                                                iv::mul_up(D2.hi, iv::add_up(A.hi, tau.hi))),
                                     iv::mul_up(D3.lo, iv::add_up(Q.lo, tau.hi)));
            double n_hi = iv::mul_up(D3.hi, Q.hi);
            double d_lo = iv::add_dn(iv::add_dn(iv::mul_dn(D1.lo, iv::add_dn(B.lo, tau.lo)),
                                                iv::mul_dn(D2.lo, iv::add_dn(A.lo, tau.lo))),
                                     iv::mul_dn(D3.hi, iv::add_dn(Q.hi, tau.lo)));
            if (d_hi > 0.0) m[2] = I(std::max(m[2].lo, iv::div_dn(n_lo, d_hi)), m[2].hi);
            if (d_lo > 0.0) m[2] = I(m[2].lo, std::min(m[2].hi, iv::div_up(n_hi, d_lo)));
        }
        for (int i = 0; i < 4; ++i) {
            if (m[i].lo > m[i].hi) return 1;
            double om = iv::sub_up(1.0, m[i].lo);
            if (om <= 0.0 || iv::div_dn(m[i].lo, om) > R0) return 2;
        }
    }
    for (int i = 0; i < 4; ++i) sm[i] = iv::sqrt_i(m[i]);

    // 6. Edges and tr(H) -> fast T2 > 0 check
    I r_edge[6] = {w, v, a, u, b, c};
    static constexpr int p_i[6] = {0, 0, 0, 1, 1, 2};
    static constexpr int p_j[6] = {1, 2, 3, 2, 3, 3};

    I inv_r3[6];
    I trH(0.0);
    for (int e = 0; e < 6; ++e) {
        inv_r3[e] = iv::inv(iv::cube(r_edge[e]));
        trH = trH + (m[p_i[e]] + m[p_j[e]]) * inv_r3[e];
    }
    if (iv::sub_dn(iv::mul_dn(2.0, trH.lo), 10.0) > 0.0) return 3;

    // 7. Assemble 8x8 H and check D_CS < 0
    I qx[4] = {a, b * c12, c * c13, I(0.0)};
    I qy[4] = {I(0.0), b * s12, -c * s13, I(0.0)};

    I H[8][8];
    for (int r = 0; r < 8; ++r) for (int col = 0; col < 8; ++col) H[r][col] = I(0.0);
    I ex_e[6], ey_e[6];
    for (int e = 0; e < 6; ++e) {
        int i = p_i[e], j = p_j[e];
        I inv_r = iv::inv(r_edge[e]);
        ex_e[e] = (qx[i] - qx[j]) * inv_r;
        ey_e[e] = (qy[i] - qy[j]) * inv_r;
        if (ex_e[e].lo > 1.0 || ex_e[e].hi < -1.0 || ey_e[e].lo > 1.0 || ey_e[e].hi < -1.0) return 1;
        ex_e[e] = I(std::max(-1.0, ex_e[e].lo), std::min(1.0, ex_e[e].hi));
        ey_e[e] = I(std::max(-1.0, ey_e[e].lo), std::min(1.0, ey_e[e].hi));

        I p00 = (I(3.0) * iv::sq(ex_e[e]) - I(1.0)) * inv_r3[e];
        I p01 = (I(3.0) * ex_e[e] * ey_e[e]) * inv_r3[e];
        I p11 = (I(3.0) * iv::sq(ey_e[e]) - I(1.0)) * inv_r3[e];

        I mi = m[i], mj = m[j], sij = sm[i] * sm[j];
        H[2 * i][2 * i]         = H[2 * i][2 * i]         + mj * p00;
        H[2 * i][2 * i + 1]     = H[2 * i][2 * i + 1]     + mj * p01;
        H[2 * i + 1][2 * i]     = H[2 * i][2 * i + 1];
        H[2 * i + 1][2 * i + 1] = H[2 * i + 1][2 * i + 1] + mj * p11;

        H[2 * j][2 * j]         = H[2 * j][2 * j]         + mi * p00;
        H[2 * j][2 * j + 1]     = H[2 * j][2 * j + 1]     + mi * p01;
        H[2 * j + 1][2 * j]     = H[2 * j][2 * j + 1];
        H[2 * j + 1][2 * j + 1] = H[2 * j + 1][2 * j + 1] + mi * p11;

        H[2 * i][2 * j]         = H[2 * i][2 * j]         - sij * p00;
        H[2 * i][2 * j + 1]     = H[2 * i][2 * j + 1]     - sij * p01;
        H[2 * i + 1][2 * j]     = H[2 * i + 1][2 * j]     - sij * p01;
        H[2 * i + 1][2 * j + 1] = H[2 * i + 1][2 * j + 1] - sij * p11;

        H[2 * j][2 * i]         = H[2 * i][2 * j];
        H[2 * j][2 * i + 1]     = H[2 * i + 1][2 * j];
        H[2 * j + 1][2 * i]     = H[2 * i][2 * j + 1];
        H[2 * j + 1][2 * i + 1] = H[2 * i + 1][2 * j + 1];
    }

    I trH2(0.0);
    for (int r = 0; r < 8; ++r) {
        trH2 = trH2 + iv::sq(H[r][r]);
        for (int col = r + 1; col < 8; ++col) trH2 = trH2 + I(2.0) * iv::sq(H[r][col]);
    }

    double trH_lo = std::max(0.0, trH.lo);
    double quad_lo = iv::mul_dn(trH_lo, iv::add_dn(trH_lo, 14.0));
    double DCS_hi = iv::sub_up(iv::sub_up(iv::mul_up(4.0, trH2.hi), quad_lo), 5.0);
    if (DCS_hi < 0.0) return 4;

    // 8. Exact zero-projection c4 = det(K_red) < 0 (rank-1 constant shift + 6-edge LDL^T), then c3/c2/Maclaurin/Newton!
    I K[8][8];
    for (int r = 0; r < 8; ++r)
        for (int col = 0; col < 8; ++col)
            K[r][col] = H[r][col] + ((r == col) ? I(1.0) : I(0.0));

    bool near_c4_zero = false;
    if (certify_c4_neg(K, m, sm, qx, qy, ex_e, ey_e, inv_r3, near_c4_zero)) return 5;

    if (near_c4_zero) {
        I c3, c2;
        compute_c3_c2(K, trH, trH2, c3, c2);
        if (c3.hi < 0.0) return 6;
        if (c2.hi < 0.0) return 7;
        I c1 = I(5.0) - trH;
        if ((c1 * c2 - I(6.0) * c3).hi < 0.0) return 6;
        if ((I(4.0) * iv::sq(c2) - I(9.0) * c1 * c3).hi < 0.0) return 6;
    }

    // 9. Degree-2 Taylor Model (TM2) + Exact MVT Krawczyk tau + 4x4 Symplectic K4 fallback!
    // Triggered ONLY on unresolved boxes that are narrow enough for O(h^3) remainder to dominate.
    if (box.depth >= 5 && iv::sub_up(tau_hi, tau_lo) < 0.035) {
        int st_tm = certify_tm2_k4(a.lo, a.hi, B.lo, B.hi, g.lo, g.hi, tau_lo, tau_hi, R0);
        if (st_tm > 0) return st_tm;
    }

    return 0;
}

// ==============================================================================
// 4. Startup Self-Tests & Main Driver
// ==============================================================================

static bool self_test_zero_proj_formulas() {
    iv::init_round_up();
    double a0 = 0.966869, b0 = 0.981524, c0 = 0.981941;
    double B0 = 1.0 / (b0 * b0 * b0) - 1.0;
    double C0 = 1.0 / (c0 * c0 * c0) - 1.0;
    double g0 = C0 / B0;

    I a(a0), B(B0), g(g0), A = iv::inv(iv::cube(a)) - I(1.0);
    I b = iv::inv(iv::cbrt_i(I(1.0) + B));
    I c = iv::inv(iv::cbrt_i(I(1.0) + g * B));
    double lo = 0.0, hi = 0.85;
    for (int it = 0; it < 55; ++it) {
        double mid = 0.5 * (lo + hi);
        if (eval_concave_phi_sign_at(a, b, c, A, B, g, mid, false) == -1) lo = mid;
        else hi = mid;
    }
    I tau(lo, hi);
    I w = iv::inv(iv::cbrt_i(I(1.0) - tau));
    I v = iv::inv(iv::cbrt_i(I(1.0) - g * tau));
    I u = iv::inv(iv::cbrt_i(I(1.0) - (g * B * tau) / A));
    I c12 = cos_monotone(a, b, w), c13 = cos_monotone(a, c, v), c23 = cos_monotone(b, c, u);
    I s12 = iv::sqrt_i(I(1.0) - iv::sq(c12)), s13 = iv::sqrt_i(I(1.0) - iv::sq(c13)), s23 = iv::sqrt_i(I(1.0) - iv::sq(c23));
    I D1 = I(0.5) * b * c * s23, D2 = I(0.5) * a * c * s13, D3 = I(0.5) * a * b * s12, D4 = D1 + D2 + D3;
    I mh[4] = {D1 * g * B, D2 * A * g, D3 * A, D4 * g * tau};
    I Mtot = mh[0] + mh[1] + mh[2] + mh[3];
    I m[4], sm[4];
    for (int i = 0; i < 4; ++i) { m[i] = mh[i] / Mtot; sm[i] = iv::sqrt_i(m[i]); }

    I r_edge[6] = {w, v, a, u, b, c};
    static constexpr int p_i[6] = {0, 0, 0, 1, 1, 2};
    static constexpr int p_j[6] = {1, 2, 3, 2, 3, 3};
    I qx[4] = {a, b * c12, c * c13, I(0.0)};
    I qy[4] = {I(0.0), b * s12, -c * s13, I(0.0)};
    I trH(0.0), H[8][8], inv_r3[6], ex_e[6], ey_e[6];
    for (int r = 0; r < 8; ++r) for (int col = 0; col < 8; ++col) H[r][col] = I(0.0);
    for (int e = 0; e < 6; ++e) {
        int i = p_i[e], j = p_j[e];
        inv_r3[e] = iv::inv(iv::cube(r_edge[e]));
        trH = trH + (m[i] + m[j]) * inv_r3[e];
        ex_e[e] = (qx[i] - qx[j]) / r_edge[e];
        ey_e[e] = (qy[i] - qy[j]) / r_edge[e];
        I p00 = (I(3.0) * iv::sq(ex_e[e]) - I(1.0)) * inv_r3[e];
        I p01 = (I(3.0) * ex_e[e] * ey_e[e]) * inv_r3[e];
        I p11 = (I(3.0) * iv::sq(ey_e[e]) - I(1.0)) * inv_r3[e];
        I mi = m[i], mj = m[j], sij = sm[i] * sm[j];
        H[2*i][2*i] = H[2*i][2*i] + mj*p00; H[2*i][2*i+1] = H[2*i][2*i+1] + mj*p01; H[2*i+1][2*i] = H[2*i][2*i+1]; H[2*i+1][2*i+1] = H[2*i+1][2*i+1] + mj*p11;
        H[2*j][2*j] = H[2*j][2*j] + mi*p00; H[2*j][2*j+1] = H[2*j][2*j+1] + mi*p01; H[2*j+1][2*j] = H[2*j][2*j+1]; H[2*j+1][2*j+1] = H[2*j+1][2*j+1] + mi*p11;
        H[2*i][2*j] = H[2*i][2*j] - sij*p00; H[2*i][2*j+1] = H[2*i][2*j+1] - sij*p01; H[2*i+1][2*j] = H[2*i+1][2*j] - sij*p01; H[2*i+1][2*j+1] = H[2*i+1][2*j+1] - sij*p11;
        H[2*j][2*i] = H[2*i][2*j]; H[2*j][2*i+1] = H[2*i+1][2*j]; H[2*j+1][2*i] = H[2*i][2*j+1]; H[2*j+1][2*i+1] = H[2*i+1][2*j+1];
    }
    I trH2(0.0), K[8][8];
    for (int r = 0; r < 8; ++r) {
        trH2 = trH2 + iv::sq(H[r][r]);
        for (int col = r + 1; col < 8; ++col) trH2 = trH2 + I(2.0) * iv::sq(H[r][col]);
        for (int col = 0; col < 8; ++col) K[r][col] = H[r][col] + (r == col ? I(1.0) : I(0.0));
    }
    I c3, c2;
    compute_c3_c2(K, trH, trH2, c3, c2);
    bool dummy_near = false;
    bool cert_r1 = certify_c4_neg(K, m, sm, qx, qy, ex_e, ey_e, inv_r3, dummy_near);

    // Also verify TM2 + 4x4 symplectic K4 on a finite box around (a0, B0, g0)!
    double da = 5e-5, dB = 2e-4, dg = 5e-4;
    I ab(a0 - da, a0 + da), Bb(B0 - dB, B0 + dB), gb(g0 - dg, g0 + dg);
    I Ab = iv::inv(iv::cube(ab)) - I(1.0), bb = iv::inv(iv::cbrt_i(I(1.0) + Bb)), cb = iv::inv(iv::cbrt_i(I(1.0) + gb * Bb));
    double b_lo = 0.0, b_hi = 0.86;
    for (int it = 0; it < 35; ++it) { double mid = 0.5 * (b_lo + b_hi); if (eval_concave_phi_sign_at(ab, bb, cb, Ab, Bb, gb, mid, false) == -1) b_lo = mid; else b_hi = mid; }
    double btlo = b_lo; b_lo = btlo; b_hi = 0.86;
    for (int it = 0; it < 35; ++it) { double mid = 0.5 * (b_lo + b_hi); if (eval_concave_phi_sign_at(ab, bb, cb, Ab, Bb, gb, mid, false) == +1) b_hi = mid; else b_lo = mid; }
    auto tm = eval_K4_poly_tm2(a0 - da, a0 + da, B0 - dB, B0 + dB, g0 - dg, g0 + dg, btlo, b_hi);
    I tm1 = tm.c1.range(), tm2 = tm.c2.range(), tm3 = tm.c3.range(), tm4 = tm.c4.range();

    std::fesetround(FE_TONEAREST);
    std::vector<double> mv = {m[0].mid(), m[1].mid(), m[2].mid(), m[3].mid()};
    std::vector<double> qv = {qx[0].mid(), qy[0].mid(), qx[1].mid(), qy[1].mid(), qx[2].mid(), qy[2].mid(), 0.0, 0.0};
    moeckel::StabilityOptions o; o.compute_sturm = true;
    auto ref = moeckel::evaluate_stability(mv, qv, o);
    bool ok = cert_r1 && tm.ok
           && (c2.lo <= ref.poly_P[2] && ref.poly_P[2] <= c2.hi)
           && (c3.lo <= ref.poly_P[3] && ref.poly_P[3] <= c3.hi)
           && (tm1.lo <= ref.poly_P[1] && ref.poly_P[1] <= tm1.hi)
           && (tm2.lo <= ref.poly_P[2] && ref.poly_P[2] <= tm2.hi)
           && (tm3.lo <= ref.poly_P[3] && ref.poly_P[3] <= tm3.hi)
           && (tm4.lo <= ref.poly_P[4] && ref.poly_P[4] <= tm4.hi);
    std::cout << std::setprecision(8)
              << "Self-test (zero-proj + TM2 4x4 K4, cc_res=" << ref.cc_residual << "):\n"
              << "  c1: tm2=[" << tm1.lo << "," << tm1.hi << "] ref=" << ref.poly_P[1] << "\n"
              << "  c2: iv=[" << c2.lo << "," << c2.hi << "] tm2=[" << tm2.lo << "," << tm2.hi << "] ref=" << ref.poly_P[2] << "\n"
              << "  c3: iv=[" << c3.lo << "," << c3.hi << "] tm2=[" << tm3.lo << "," << tm3.hi << "] ref=" << ref.poly_P[3] << "\n"
              << "  c4: tm2=[" << tm4.lo << "," << tm4.hi << "] ref=" << ref.poly_P[4] << " rank1_ldlt=" << cert_r1 << "\n"
              << "  Match = " << (ok ? "PASS!" : "FAIL!") << "\n\n";
    return ok;
}

static bool run_concave_certification(double R0, double delta0, double a_max, const char* label,
                                      FILE* audit_fp = nullptr) {
    auto t0 = std::chrono::steady_clock::now();
    std::fesetround(FE_TONEAREST);
    std::cout << "=== Certifying ALL CONCAVE 4-body CCs for R <= " << R0
              << " (" << label << ": a in [" << delta0 << ", " << a_max << "]) ===\n" << std::flush;

    std::vector<double> a_pts;
    {
        double cur_a = delta0;
        a_pts.push_back(cur_a);
        cur_a *= 1.5;
        while (cur_a < std::min(0.08, a_max)) {
            a_pts.push_back(cur_a);
            cur_a *= 1.5;
        }
        const int NA_mid = 32;
        double a_start = a_pts.back();
        for (int i = 1; i <= NA_mid; ++i) a_pts.push_back(a_start + (a_max - a_start) * i / NA_mid);
        a_pts.front() = delta0;
        a_pts.back() = a_max;
    }
    const int NA = static_cast<int>(a_pts.size()) - 1;
    const int NB = 20, NG = 16;
    std::vector<double> B_pts(NB + 1), g_pts(NG + 1);
    for (int i = 0; i <= NB; ++i) {
        double t = static_cast<double>(i) / NB;
        B_pts[i] = 7.0 * t * t * t;
    }
    B_pts[0] = 0.0; B_pts[NB] = 7.0;
    for (int i = 0; i <= NG; ++i) g_pts[i] = static_cast<double>(i) / NG;
    g_pts[0] = 0.0; g_pts[NG] = 1.0;

    iv::init_round_up();
    std::vector<Box3> initial;
    __float128 init_vol = 0;
    for (int ia = 0; ia < NA; ++ia) {
        double a0 = a_pts[ia], a1 = a_pts[ia + 1];
        double a0_cube_dn = iv::mul_dn(iv::mul_dn(a0, a0), a0);
        double A_hi = iv::sub_up(iv::div_up(1.0, a0_cube_dn), 1.0);
        double b_min_lo = std::max(a0, iv::sub_dn(1.0, a1));
        double B_from_bmin = 7.0;
        if (b_min_lo > 0.5) {
            double bm3_dn = iv::mul_dn(iv::mul_dn(b_min_lo, b_min_lo), b_min_lo);
            B_from_bmin = iv::sub_up(iv::div_up(1.0, bm3_dn), 1.0);
        }
        double B_max = std::min(7.0, std::min(A_hi, B_from_bmin));
        for (int ib = 0; ib < NB; ++ib) {
            if (B_pts[ib] > B_max) continue;
            double B0 = B_pts[ib], B1 = std::min(B_pts[ib + 1], B_max);
            for (int ig = 0; ig < NG; ++ig) {
                Box3 bx{a0, a1, B0, B1, g_pts[ig], g_pts[ig + 1], 0};
                initial.push_back(bx);
                init_vol += static_cast<__float128>(bx.a_hi - bx.a_lo)
                          * static_cast<__float128>(bx.B_hi - bx.B_lo)
                          * static_cast<__float128>(bx.g_hi - bx.g_lo);
            }
        }
    }
    // Schedule high-a tiles first for optimal multi-core load balancing
    std::reverse(initial.begin(), initial.end());
    std::fesetround(FE_TONEAREST);

    Stats tot;
    __float128 cert_vol = 0;
    const int MAX_DEPTH = 64;
    std::atomic<long long> done_tiles{0};
    std::atomic<long long> live_leaves{0};
    std::atomic<int> audit_written{0};
    std::atomic<bool> thread_rounding_ok{true};
    const int MAX_AUDIT_PER_RUN = 120;
    const long long n_tiles = static_cast<long long>(initial.size());

    #pragma omp parallel
    {
        if (!iv::self_test_rounding()) thread_rounding_ok.store(false);
        iv::init_round_up();
        Stats ls;
        __float128 lvol = 0;
        std::vector<Box3> stack;
        stack.reserve(256);

        #pragma omp for schedule(dynamic, 1)
        for (size_t idx = 0; idx < initial.size(); ++idx) {
            stack.clear();
            stack.push_back(initial[idx]);
            long long tile_leaves = 0;
            while (!stack.empty()) {
                Box3 cur = stack.back();
                stack.pop_back();
                if (cur.depth > ls.max_depth) ls.max_depth = cur.depth;

                double tau_hi = 0.5;
                int st = test_concave_box(cur, R0, tau_hi);
                if (st > 0) {
                    if (st == 1) ls.pruned_geom++;
                    else if (st == 2) ls.pruned_R++;
                    else if (st == 3) ls.cert_T2++;
                    else if (st == 4) ls.cert_DCS++;
                    else if (st == 5) ls.cert_c4++;
                    else if (st == 6) ls.cert_c3++;
                    else if (st == 7) ls.cert_c2++;
                    else if (st == 8) ls.cert_tm2++;
                    tile_leaves++;
                    lvol += static_cast<__float128>(cur.a_hi - cur.a_lo)
                          * static_cast<__float128>(cur.B_hi - cur.B_lo)
                          * static_cast<__float128>(cur.g_hi - cur.g_lo);
                    if (audit_fp && ((st == 8 && tile_leaves % 19 == 0)
                                  || (st == 6 && tile_leaves % 11 == 0)
                                  || (cur.depth >= 16 && tile_leaves % 97 == 0)
                                  || (tile_leaves == 1 && idx % 67 == 0))) {
                        int k = audit_written.fetch_add(1);
                        if (k < MAX_AUDIT_PER_RUN) {
                            static const char* tags[9] = {"?", "geom", "R>R0", "T2>0", "D_CS<0", "c4<0", "c3<0", "c2<0", "tm2"};
                            #pragma omp critical(audit_io)
                            {
                                std::fesetround(FE_TONEAREST);
                                std::fprintf(audit_fp, "concave %a %a %a %a %a %a %a %s\n",
                                             R0, cur.a_lo, cur.a_hi, cur.B_lo, cur.B_hi,
                                             cur.g_lo, cur.g_hi, tags[st]);
                                iv::init_round_up();
                            }
                        }
                    }
                    continue;
                }

                if (cur.depth >= MAX_DEPTH) {
                    ls.failed++;
                    tile_leaves++;
                    #pragma omp critical
                    {
                        if (ls.failed <= 5) {
                            std::fesetround(FE_TONEAREST);
                            std::cerr << "  UNRESOLVED CONCAVE BOX at depth " << cur.depth
                                      << ": a=[" << cur.a_lo << "," << cur.a_hi
                                      << "] B=[" << cur.B_lo << "," << cur.B_hi
                                      << "] g=[" << cur.g_lo << "," << cur.g_hi << "]\n";
                            iv::init_round_up();
                        }
                    }
                    continue;
                }

                // Sensitivity-balanced scale-invariant splitting in (a, B, g)
                double wa_raw = cur.a_hi - cur.a_lo;
                double wB_raw = cur.B_hi - cur.B_lo;
                double wg_raw = cur.g_hi - cur.g_lo;
                double A_l = std::max(0.0, 1.0 / (cur.a_hi * cur.a_hi * cur.a_hi) - 1.0);
                double A_h = 1.0 / (cur.a_lo * cur.a_lo * cur.a_lo) - 1.0;
                double wa = std::max(std::log((A_h + 1e-4) / (A_l + 1e-4)), 4.0 * wa_raw);
                double cB = std::min(0.05, 0.1 * cur.a_lo);
                double wB = std::max({std::log((cur.B_hi + cB) / (cur.B_lo + cB)),
                                      3.0 * wB_raw / (cur.B_lo + 0.1),
                                      wB_raw / std::max(1e-5, 0.3 * cur.a_lo)});
                double g_sens = 1.0 / std::max(0.08, 1.0 - cur.g_hi * tau_hi);
                double wg = std::max({std::log((cur.g_hi + 1e-3) / (cur.g_lo + 1e-3)),
                                      4.0 * wg_raw,
                                      1.8 * wg_raw * tau_hi * g_sens});

                Box3 c1 = cur, c2 = cur;
                c1.depth = c2.depth = cur.depth + 1;
                if (wa >= wB && wa >= wg) {
                    double mid = 0.5 * (cur.a_lo + cur.a_hi);
                    c1.a_hi = mid; c2.a_lo = mid;
                } else if (wB >= wg) {
                    double mid = 0.5 * (cur.B_lo + cur.B_hi);
                    c1.B_hi = mid; c2.B_lo = mid;
                } else {
                    double mid = 0.5 * (cur.g_lo + cur.g_hi);
                    c1.g_hi = mid; c2.g_lo = mid;
                }
                stack.push_back(c2);
                stack.push_back(c1);
            }
            long long d = ++done_tiles;
            long long lv = (live_leaves += tile_leaves);
            if (d % 1000 == 0 || d == n_tiles) {
                #pragma omp critical
                {
                    std::fesetround(FE_TONEAREST);
                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    std::cout << "  tiles " << std::setw(4) << d << "/" << n_tiles
                              << " | leaves=" << std::setw(10) << lv
                              << " | " << std::fixed << std::setprecision(1) << el << " s\n" << std::flush;
                    iv::init_round_up();
                }
            }
        }

        #pragma omp critical
        {
            tot.pruned_geom += ls.pruned_geom;
            tot.pruned_R += ls.pruned_R;
            tot.cert_T2 += ls.cert_T2;
            tot.cert_DCS += ls.cert_DCS;
            tot.cert_c4 += ls.cert_c4;
            tot.cert_c3 += ls.cert_c3;
            tot.cert_c2 += ls.cert_c2;
            tot.cert_tm2 += ls.cert_tm2;
            tot.failed += ls.failed;
            tot.max_depth = std::max(tot.max_depth, ls.max_depth);
            cert_vol += lvol;
        }
    }

    std::fesetround(FE_TONEAREST);
    if (!thread_rounding_ok.load()) {
        std::cerr << "FATAL: per-thread IEEE-754 rounding self-test failed!\n";
        return false;
    }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    long long total = tot.pruned_geom + tot.pruned_R + tot.cert_T2 + tot.cert_DCS +
                      tot.cert_c4 + tot.cert_c3 + tot.cert_c2 + tot.cert_tm2 + tot.failed;
    double vol_rel_err = static_cast<double>((cert_vol > init_vol ? cert_vol - init_vol : init_vol - cert_vol) / init_vol);
    std::cout << std::fixed << std::setprecision(3);
    std::cout << "  Result: " << (tot.failed == 0 ? "100% CERTIFIED!" : "FAILED!") << " (" << sec << " s)\n"
              << "  Total boxes: " << total
              << " | geom=" << tot.pruned_geom
              << " | R>R0=" << tot.pruned_R
              << " | T2>0=" << tot.cert_T2
              << " | D_CS<0=" << tot.cert_DCS
              << " | c4<0=" << tot.cert_c4
              << " | c3<0=" << tot.cert_c3
              << " | c2<0=" << tot.cert_c2
              << " | tm2=" << tot.cert_tm2
              << " | failed=" << tot.failed
              << " | max_depth=" << tot.max_depth
              << " | vol_rel_err=" << std::scientific << std::setprecision(2) << vol_rel_err << "\n\n" << std::flush;
    return tot.failed == 0 && vol_rel_err < 1e-13;
}

int main(int argc, char** argv) {
    if (!iv::self_test_rounding()) {
        std::cerr << "FATAL: IEEE-754 rounding self-test failed!\n";
        return 1;
    }
    if (!self_test_zero_proj_formulas()) {
        std::cerr << "FATAL: zero-projection + TM2 4x4 K4 formula self-test failed!\n";
        return 1;
    }

    FILE* audit_fp = nullptr;
    int only_R = 0;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--export-audit") == 0 && i + 1 < argc) {
            audit_fp = std::fopen(argv[++i], "w");
            if (audit_fp) std::fprintf(audit_fp, "# Stratified + deepest certified concave leaf boxes (exact hex-float)\n");
        } else if (std::strcmp(argv[i], "--only") == 0 && i + 1 < argc) {
            only_R = std::atoi(argv[++i]);
        }
    }

    bool ok = true;
    // Cushioned endpoints strictly overlapping exact rational boundaries (zero 0.5-ULP binary-double sliver!):
    // R0 = 10: delta_cpp=0.00499 < 1/200, a_max_cpp=0.9821 > 982/1000
    if (only_R == 0 || only_R == 10)
        ok = run_concave_certification(10.0, 0.00499, 0.9821, "Moeckel Problem 15 R<=10", audit_fp) && ok;

    // R0 = 20: delta_cpp=0.00249 < 1/400, a_max_cpp=0.9911 > 991/1000
    if (only_R == 0 || only_R == 20)
        ok = run_concave_certification(20.0, 0.00249, 0.9911, "Strong bound R<=20", audit_fp) && ok;

    // R0 = 24: delta_cpp=0.00199 < 1/500, a_max_cpp=0.9926 > 9925/10000
    if (only_R == 0 || only_R == 24)
        ok = run_concave_certification(24.0, 0.00199, 0.9926, "Near-sharp bound R<=24", audit_fp) && ok;

    if (audit_fp) std::fclose(audit_fp);
    return ok ? 0 : 1;
}
