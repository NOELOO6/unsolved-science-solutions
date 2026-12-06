// 18-core C++20 adversarial test of the Hermite/Trace Witness B7* and B9*
// for Conjecture 8A (<= 12 real stationary points of confocal ellipses in R^3).
//
// Basis B7* = {1, cos f1, sin f1, cos f2, sin f2, sin(u)/b1, sin(v)/b2}
// Basis B9* = B7* union {(1 - cos u)/(1 - e1), (1 - cos v)/(1 - e2)}
// (smoothly valid for ALL e1, e2 in [0, 1], converging to {1, cos f1, sin f1, cos f2, sin f2, t, s, t^2, s^2}
//  at the confocal parabola limit e1=e2=1!).
//
// By Sylvester's Law of Inertia, if the trace matrix T_ab = sum_{k=1}^{16} phi_a(k) phi_b(k)
// has >= 2 strictly negative eigenvalues (lambda_2(T) < 0), then the degree-16 system
// MUST have >= 2 non-real conjugate pairs, i.e., <= 12 real stationary points!

#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdio>
#include <random>
#include <vector>
#include <omp.h>

using cd = std::complex<double>;

struct Config {
    double e1, a2, e2, O, I, w;
};

static inline void pq_from_euler(double O, double I, double w, double P[3], double Q[3]) {
    double cO = std::cos(O), sO = std::sin(O);
    double cI = std::cos(I), sI = std::sin(I);
    double cw = std::cos(w), sw = std::sin(w);
    P[0] = cO * cw - sO * sw * cI;
    P[1] = sO * cw + cO * sw * cI;
    P[2] = sw * sI;
    Q[0] = -cO * sw - sO * cw * cI;
    Q[1] = -sO * sw + cO * cw * cI;
    Q[2] = cw * sI;
}

template <int N, int M>
static inline void poly_mul(const cd (&a)[N], const cd (&b)[M], cd (&out)[N + M - 1]) {
    for (int i = 0; i < N + M - 1; ++i) out[i] = cd(0.0, 0.0);
    for (int i = 0; i < N; ++i) {
        if (a[i] == cd(0.0, 0.0)) continue;
        for (int j = 0; j < M; ++j) out[i + j] += a[i] * b[j];
    }
}

static inline void build_H(double e1, double a2, double e2, const double P[3], const double Q[3], cd H[17]) {
    double b1 = std::sqrt(1.0 - e1 * e1);
    double b2 = std::sqrt(1.0 - e2 * e2);
    double Px = P[0], Py = P[1], Qx = Q[0], Qy = Q[1];

    cd Ah[3] = {cd(a2 * b1 * Py, -a2 * Px), cd(0.0, 0.0), cd(a2 * b1 * Py, +a2 * Px)};
    cd Bh[3] = {cd(a2 * b2 * b1 * Qy, -a2 * b2 * Qx), cd(0.0, 0.0), cd(a2 * b2 * b1 * Qy, +a2 * b2 * Qx)};
    cd inC[3] = {-e2 * Ah[0] + cd(0.0, -e1), cd(0.0, 0.0), -e2 * Ah[2] + cd(0.0, +e1)};
    cd Ch[5] = {cd(0.0, e1 * e1), 2.0 * inC[0], cd(0.0, 0.0), 2.0 * inC[2], cd(0.0, -e1 * e1)};
    cd Dsh[3] = {cd(Px, b1 * Py), cd(2.0 * (a2 * e2 - e1 * Px), 0.0), cd(Px, -b1 * Py)};
    cd Dch[3] = {cd(-b2 * Qx, -b1 * b2 * Qy), cd(2.0 * b2 * e1 * Qx, 0.0), cd(-b2 * Qx, +b1 * b2 * Qy)};
    double E0 = -a2 * e2 * e2;

    cd Ah2[5], Bh2[5], Ch2[9], R2[5];
    poly_mul(Ah, Ah, Ah2); poly_mul(Bh, Bh, Bh2); poly_mul(Ch, Ch, Ch2);
    for (int i = 0; i < 5; ++i) R2[i] = Ah2[i] + Bh2[i];

    cd KA[9], KB[9];
    for (int i = 0; i < 9; ++i) { KA[i] = Ch2[i]; KB[i] = Ch2[i]; }
    for (int i = 0; i < 5; ++i) { KA[i + 2] -= 4.0 * Ah2[i]; KB[i + 2] -= 4.0 * Bh2[i]; }

    cd T1[17]; poly_mul(KA, KB, T1);
    double E02 = E0 * E0;
    for (int i = 0; i < 17; ++i) H[i] = E02 * T1[i];

    cd BhDch[5], AhDsh[5], t2a[13], t2b[13], t2sum[13], T2[17];
    poly_mul(Bh, Dch, BhDch); poly_mul(Ah, Dsh, AhDsh);
    poly_mul(BhDch, KB, t2a); poly_mul(AhDsh, KA, t2b);
    for (int i = 0; i < 13; ++i) t2sum[i] = t2a[i] + t2b[i];
    poly_mul(Ch, t2sum, T2);
    for (int i = 0; i < 17; ++i) H[i] -= 2.0 * E0 * T2[i];

    cd Dch2[5], Dsh2[5], t3a[13], t3b[13], AhBh[5], DchDsh[5], t3c[9], t3sum[13], T3[17];
    poly_mul(Dch, Dch, Dch2); poly_mul(Dsh, Dsh, Dsh2);
    poly_mul(KB, Dch2, t3a); poly_mul(KA, Dsh2, t3b);
    poly_mul(Ah, Bh, AhBh); poly_mul(Dch, Dsh, DchDsh);
    poly_mul(AhBh, DchDsh, t3c);
    for (int i = 0; i < 13; ++i) t3sum[i] = t3a[i] + t3b[i];
    for (int i = 0; i < 9; ++i) t3sum[i + 2] += 8.0 * t3c[i];
    poly_mul(R2, t3sum, T3);
    for (int i = 0; i < 17; ++i) H[i] = (H[i] + T3[i]) / 256.0;
}

static int aberth_solve(const cd* coeffs, int deg_in, cd* roots_out) {
    double max_c = 0.0;
    for (int i = 0; i <= deg_in; ++i) max_c = std::max(max_c, std::abs(coeffs[i]));
    if (max_c == 0.0) return 0;
    int hi = deg_in;
    while (hi > 0 && std::abs(coeffs[hi]) <= 1e-13 * max_c) --hi;
    int lo = 0;
    while (lo < hi && std::abs(coeffs[lo]) <= 1e-13 * max_c) ++lo;
    int n = hi - lo;
    if (n != 16) return 0;

    cd p[17];
    cd lead = coeffs[hi];
    for (int i = 0; i <= n; ++i) p[i] = coeffs[lo + i] / lead;

    double fbound = 0.0;
    for (int k = 0; k < n; ++k) {
        double a = std::abs(p[k]);
        if (a > 0.0) fbound = std::max(fbound, std::pow(a, 1.0 / (n - k)));
    }
    double rad = std::max(0.5, 1.5 * fbound);
    cd r[16];
    for (int k = 0; k < n; ++k) {
        double ang = 2.0 * M_PI * k / n + 0.1234567;
        r[k] = rad * cd(std::cos(ang), std::sin(ang));
    }
    for (int it = 0; it < 200; ++it) {
        double max_step = 0.0;
        for (int i = 0; i < n; ++i) {
            cd z = r[i], pv = p[n], dpv(0.0, 0.0);
            for (int k = n - 1; k >= 0; --k) { dpv = dpv * z + pv; pv = pv * z + p[k]; }
            if (std::abs(pv) < 1e-300) continue;
            if (std::abs(dpv) < 1e-300) { r[i] += cd(1e-7, 1e-7); continue; }
            cd w = pv / dpv, s(0.0, 0.0);
            for (int j = 0; j < n; ++j) if (j != i) { cd d = z - r[j]; if (std::abs(d) > 1e-300) s += 1.0 / d; }
            cd den = 1.0 - w * s;
            cd step = (std::abs(den) > 1e-300) ? (w / den) : w;
            r[i] -= step;
            max_step = std::max(max_step, std::abs(step));
        }
        if (max_step < 1e-13) break;
    }
    for (int i = 0; i < n; ++i) roots_out[i] = r[i];
    return n;
}

template <int K>
static void sym_eigs(double M[K][K], double eigs[K]) {
    for (int it = 0; it < 60 * K * K; ++it) {
        double mx = 0.0; int p = 0, q = 1;
        for (int i = 0; i < K; ++i)
            for (int j = i + 1; j < K; ++j)
                if (std::abs(M[i][j]) > mx) { mx = std::abs(M[i][j]); p = i; q = j; }
        if (mx < 1e-13) break;
        double diff = M[q][q] - M[p][p];
        double th = (std::abs(diff) < 1e-30) ? (0.25 * M_PI) : (0.5 * std::atan2(2.0 * M[p][q], diff));
        double c = std::cos(th), s = std::sin(th);
        for (int i = 0; i < K; ++i) if (i != p && i != q) {
            double mip = M[i][p], miq = M[i][q];
            M[i][p] = M[p][i] = c * mip - s * miq;
            M[i][q] = M[q][i] = s * mip + c * miq;
        }
        double mpp = M[p][p], mqq = M[q][q], mpq = M[p][q];
        M[p][p] = c * c * mpp - 2.0 * s * c * mpq + s * s * mqq;
        M[q][q] = s * s * mpp + 2.0 * s * c * mpq + c * c * mqq;
        M[p][q] = M[q][p] = 0.0;
    }
    for (int i = 0; i < K; ++i) eigs[i] = M[i][i];
    std::sort(eigs, eigs + K);
}

struct WitnessOut {
    bool ok;
    int nneg7, nneg9;
    double eig2_7, eig2_9;
};

static WitnessOut eval_witness(const Config& cfg) {
    double e1 = cfg.e1, a2 = cfg.a2, e2 = cfg.e2;
    double b1 = std::sqrt(1.0 - e1 * e1), b2 = std::sqrt(1.0 - e2 * e2);
    double P[3], Q[3];
    pq_from_euler(cfg.O, cfg.I, cfg.w, P, Q);
    cd H[17], roots[16];
    build_H(e1, a2, e2, P, Q, H);
    if (aberth_solve(H, 16, roots) != 16) return {false, 0, 0, 0, 0};

    double Px = P[0], Py = P[1], Qx = Q[0], Qy = Q[1];
    double E0 = -a2 * e2 * e2;

    cd vals[16][9];
    for (int k = 0; k < 16; ++k) {
        cd z = roots[k];
        if (std::abs(z) < 1e-12) return {false, 0, 0, 0, 0};
        cd iz = 1.0 / z;
        cd cu = 0.5 * (z + iz);
        cd su = cd(0.0, -0.5) * (z - iz);
        cd A = a2 * (-Px * su + b1 * Py * cu);
        cd B = a2 * b2 * (-Qx * su + b1 * Qy * cu);
        cd C = -e2 * A - e1 * su + e1 * e1 * su * cu;
        cd Ds = (a2 * e2 - e1 * Px) + Px * cu + b1 * Py * su;
        cd Dc = b2 * e1 * Qx - b2 * Qx * cu - b1 * b2 * Qy * su;
        cd R2 = A * A + B * B;
        cd U = E0 * A * B * (2.0 * C * C - R2) - R2 * C * (A * Dc + B * Ds);
        cd V = E0 * C * (A * A - B * B) + R2 * (B * Dc - A * Ds);
        if (std::abs(V) < 1e-13 * (std::abs(U) + std::abs(R2) + 1e-30) || std::abs(R2) < 1e-13)
            return {false, 0, 0, 0, 0};
        cd sig = -U / V;
        cd cv = (-A * C + B * sig) / R2;
        cd sv = (-B * C - A * sig) / R2;
        cd r1 = 1.0 - e1 * cu;
        cd r2 = 1.0 - e2 * cv;
        if (std::abs(r1) < 1e-10 || std::abs(r2) < 1e-10) return {false, 0, 0, 0, 0};
        cd cf1 = (cu - e1) / r1;
        cd sf1 = (b1 * su) / r1;
        cd cf2 = (cv - e2) / r2;
        cd sf2 = (b2 * sv) / r2;
        vals[k][0] = 1.0;
        vals[k][1] = cf1;
        vals[k][2] = sf1;
        vals[k][3] = cf2;
        vals[k][4] = sf2;
        vals[k][5] = su / b1;
        vals[k][6] = sv / b2;
        vals[k][7] = (1.0 - cu) / (1.0 - e1);
        vals[k][8] = (1.0 - cv) / (1.0 - e2);
    }

    double T9[9][9] = {{0}}, T7[7][7] = {{0}};
    for (int i = 0; i < 9; ++i) {
        for (int j = i; j < 9; ++j) {
            cd s(0.0, 0.0);
            for (int k = 0; k < 16; ++k) s += vals[k][i] * vals[k][j];
            T9[i][j] = T9[j][i] = s.real();
            if (i < 7 && j < 7) T7[i][j] = T7[j][i] = s.real();
        }
    }
    double e7[7], e9[9];
    sym_eigs<7>(T7, e7);
    sym_eigs<9>(T9, e9);
    int n7 = 0, n9 = 0;
    for (int i = 0; i < 7; ++i) if (e7[i] < -1e-9) n7++;
    for (int i = 0; i < 9; ++i) if (e9[i] < -1e-9) n9++;
    return {true, n7, n9, e7[1], e9[1]};
}

int main() {
    const int NS = 100000;
    int min_n7 = 99, min_n9 = 99;
    int fails7 = 0, fails9 = 0, valid = 0;
    double max_e2_7 = -1e99, max_e2_9 = -1e99;
    Config worst7{}, worst9{};

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(424242ULL + tid * 99991ULL);
        std::uniform_real_distribution<double> U(0.0, 1.0);
        int l_min7 = 99, l_min9 = 99, lf7 = 0, lf9 = 0, lv = 0;
        double l_me7 = -1e99, l_me9 = -1e99;
        Config lw7{}, lw9{};

        #pragma omp for schedule(static)
        for (int it = 0; it < NS; ++it) {
            Config c;
            if (it % 3 == 0) {
                double b1 = std::pow(10.0, -2.5 * U(rng));
                double b2 = std::pow(10.0, -2.5 * U(rng));
                c.e1 = std::sqrt(std::max(1e-8, 1.0 - b1 * b1));
                c.e2 = std::sqrt(std::max(1e-8, 1.0 - b2 * b2));
            } else {
                c.e1 = 0.02 + 0.96 * U(rng);
                c.e2 = 0.02 + 0.96 * U(rng);
            }
            c.a2 = 0.02 + 0.98 * U(rng);
            c.O = U(rng) * M_PI;
            c.I = 0.02 + (0.5 * M_PI - 0.04) * U(rng);
            c.w = U(rng) * 2.0 * M_PI;

            WitnessOut r = eval_witness(c);
            if (!r.ok) continue;
            lv++;
            l_min7 = std::min(l_min7, r.nneg7);
            l_min9 = std::min(l_min9, r.nneg9);
            if (r.nneg7 < 2) lf7++;
            if (r.nneg9 < 2) lf9++;
            if (r.eig2_7 > l_me7) { l_me7 = r.eig2_7; lw7 = c; }
            if (r.eig2_9 > l_me9) { l_me9 = r.eig2_9; lw9 = c; }
        }
        #pragma omp critical
        {
            valid += lv; fails7 += lf7; fails9 += lf9;
            min_n7 = std::min(min_n7, l_min7);
            min_n9 = std::min(min_n9, l_min9);
            if (l_me7 > max_e2_7) { max_e2_7 = l_me7; worst7 = lw7; }
            if (l_me9 > max_e2_9) { max_e2_9 = l_me9; worst9 = lw9; }
        }
    }

    std::printf("=== TRACE WITNESS TEST (%d valid / %d samples) ===\n", valid, NS);
    std::printf("B7*: min_neg=%d, fails(<2)=%d, max(eig_2)=%+.6e at e1=%.4f a2=%.4f e2=%.4f O=%.3f I=%.3f w=%.3f\n",
                min_n7, fails7, max_e2_7, worst7.e1, worst7.a2, worst7.e2, worst7.O, worst7.I, worst7.w);
    std::printf("B9*: min_neg=%d, fails(<2)=%d, max(eig_2)=%+.6e at e1=%.4f a2=%.4f e2=%.4f O=%.3f I=%.3f w=%.3f\n",
                min_n9, fails9, max_e2_9, worst9.e1, worst9.a2, worst9.e2, worst9.O, worst9.I, worst9.w);
    return 0;
}
