// Fast 18-core C++20 geometric probe for Albouy-Cabral-Santos Problem 8
// Checks: (1) Coplanar confocal (I=0), (2) Perpendicular confocal (I=pi/2),
//         (3) General 3D confocal, (4) Non-confocal in R^3 (can #min >= 5?!).
// Uses exact degree-16 Hermitian-palindromic unit-circle resultant H(z), z = e^{iu}.

#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <omp.h>

using cd = std::complex<double>;

struct Config {
    double e1, a2, e2;
    double P[3], Q[3], c[3];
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

static inline void build_H(const Config& cfg, cd H[17]) {
    double e1 = cfg.e1, a2 = cfg.a2, e2 = cfg.e2;
    double b1 = std::sqrt(1.0 - e1 * e1);
    double b2 = std::sqrt(1.0 - e2 * e2);
    double Px = cfg.P[0], Py = cfg.P[1], Pz = cfg.P[2];
    double Qx = cfg.Q[0], Qy = cfg.Q[1], Qz = cfg.Q[2];
    double cx = cfg.c[0], cy = cfg.c[1], cz = cfg.c[2];
    double cP = cx * Px + cy * Py + cz * Pz;
    double cQ = cx * Qx + cy * Qy + cz * Qz;

    // 2z cos u = 1 + z^2; 2z sin u = i - i z^2
    // Ah = a2*(-Px*(i - i z^2) + b1*Py*(1 + z^2))
    cd Ah[3] = {
        cd(a2 * b1 * Py, -a2 * Px),
        cd(0.0, 0.0),
        cd(a2 * b1 * Py, +a2 * Px)
    };
    cd Bh[3] = {
        cd(a2 * b2 * b1 * Qy, -a2 * b2 * Qx),
        cd(0.0, 0.0),
        cd(a2 * b2 * b1 * Qy, +a2 * b2 * Qx)
    };
    // inner_C = -e2*Ah - (cx+e1)*su + b1*cy*cu
    cd inC[3] = {
        -e2 * Ah[0] + cd(b1 * cy, -(cx + e1)),
        cd(0.0, 0.0),
        -e2 * Ah[2] + cd(b1 * cy, +(cx + e1))
    };
    // Ch = 2z * inC + e1^2 * [i, 0, 0, 0, -i]
    cd Ch[5] = {
        cd(0.0, e1 * e1),
        2.0 * inC[0],
        cd(0.0, 0.0),
        2.0 * inC[2],
        cd(0.0, -e1 * e1)
    };
    cd Dsh[3] = {
        cd(Px, b1 * Py),
        cd(2.0 * (a2 * e2 - e1 * Px - cP), 0.0),
        cd(Px, -b1 * Py)
    };
    cd Dch[3] = {
        cd(-b2 * Qx, -b1 * b2 * Qy),
        cd(2.0 * b2 * (cQ + e1 * Qx), 0.0),
        cd(-b2 * Qx, +b1 * b2 * Qy)
    };
    double E0 = -a2 * e2 * e2;

    cd Ah2[5], Bh2[5], Ch2[9], R2[5];
    poly_mul(Ah, Ah, Ah2);
    poly_mul(Bh, Bh, Bh2);
    poly_mul(Ch, Ch, Ch2);
    for (int i = 0; i < 5; ++i) R2[i] = Ah2[i] + Bh2[i];

    // KA = Ch2 - 4 z^2 Ah2; KB = Ch2 - 4 z^2 Bh2
    cd KA[9], KB[9];
    for (int i = 0; i < 9; ++i) { KA[i] = Ch2[i]; KB[i] = Ch2[i]; }
    for (int i = 0; i < 5; ++i) {
        KA[i + 2] -= 4.0 * Ah2[i];
        KB[i + 2] -= 4.0 * Bh2[i];
    }

    cd T1[17];
    poly_mul(KA, KB, T1);
    double E02 = E0 * E0;
    for (int i = 0; i < 17; ++i) H[i] = E02 * T1[i];

    cd BhDch[5], AhDsh[5], t2a[13], t2b[13], t2sum[13], T2[17];
    poly_mul(Bh, Dch, BhDch);
    poly_mul(Ah, Dsh, AhDsh);
    poly_mul(BhDch, KB, t2a);
    poly_mul(AhDsh, KA, t2b);
    for (int i = 0; i < 13; ++i) t2sum[i] = t2a[i] + t2b[i];
    poly_mul(Ch, t2sum, T2);
    for (int i = 0; i < 17; ++i) H[i] -= 2.0 * E0 * T2[i];

    cd Dch2[5], Dsh2[5], t3a[13], t3b[13], AhBh[5], DchDsh[5], t3c[9], t3sum[13], T3[17];
    poly_mul(Dch, Dch, Dch2);
    poly_mul(Dsh, Dsh, Dsh2);
    poly_mul(KB, Dch2, t3a);
    poly_mul(KA, Dsh2, t3b);
    poly_mul(Ah, Bh, AhBh);
    poly_mul(Dch, Dsh, DchDsh);
    poly_mul(AhBh, DchDsh, t3c);
    for (int i = 0; i < 13; ++i) t3sum[i] = t3a[i] + t3b[i];
    // + 2 * 4 z^2 * Ah*Bh*Dch*Dsh = + 8 z^2 * t3c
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
    int out_cnt = 0;
    for (int i = 0; i < lo; ++i) roots_out[out_cnt++] = cd(0.0, 0.0);
    if (n <= 0) return out_cnt;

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
            cd z = r[i];
            cd pv = p[n], dpv(0.0, 0.0);
            for (int k = n - 1; k >= 0; --k) {
                dpv = dpv * z + pv;
                pv = pv * z + p[k];
            }
            if (std::abs(pv) < 1e-300) continue;
            if (std::abs(dpv) < 1e-300) {
                r[i] += cd(1e-7, 1e-7);
                continue;
            }
            cd w = pv / dpv;
            cd s(0.0, 0.0);
            for (int j = 0; j < n; ++j) {
                if (j == i) continue;
                cd d = z - r[j];
                if (std::abs(d) > 1e-300) s += 1.0 / d;
            }
            cd den = 1.0 - w * s;
            cd step = (std::abs(den) > 1e-300) ? (w / den) : w;
            r[i] -= step;
            max_step = std::max(max_step, std::abs(step));
        }
        if (max_step < 1e-13) break;
    }
    for (int i = 0; i < n; ++i) roots_out[out_cnt++] = r[i];
    return out_cnt;
}

static inline void eval_D_grad_hess(const Config& cfg, double b1, double b2, double u, double v,
                                    double& D, double& F1, double& F2,
                                    double& Huu, double& Huv, double& Hvv) {
    double cu = std::cos(u), su = std::sin(u);
    double cv = std::cos(v), sv = std::sin(v);
    double a2 = cfg.a2, e1 = cfg.e1, e2 = cfg.e2;
    const double* P = cfg.P;
    const double* Q = cfg.Q;
    const double* c = cfg.c;

    double r1[3] = {cu - e1, b1 * su, 0.0};
    double r1p[3] = {-su, b1 * cu, 0.0};
    double r1pp[3] = {-cu, -b1 * su, 0.0};
    double r2[3], r2p[3], r2pp[3], d[3];
    for (int i = 0; i < 3; ++i) {
        r2[i] = c[i] + a2 * ((cv - e2) * P[i] + b2 * sv * Q[i]);
        r2p[i] = a2 * (-sv * P[i] + b2 * cv * Q[i]);
        r2pp[i] = a2 * (-cv * P[i] - b2 * sv * Q[i]);
        d[i] = r1[i] - r2[i];
    }
    D = d[0]*d[0] + d[1]*d[1] + d[2]*d[2];
    F1 = d[0]*r1p[0] + d[1]*r1p[1];
    F2 = -(d[0]*r2p[0] + d[1]*r2p[1] + d[2]*r2p[2]);
    Huu = (r1p[0]*r1p[0] + r1p[1]*r1p[1]) + (d[0]*r1pp[0] + d[1]*r1pp[1]);
    Huv = -(r1p[0]*r2p[0] + r1p[1]*r2p[1]);
    Hvv = (r2p[0]*r2p[0] + r2p[1]*r2p[1] + r2p[2]*r2p[2]) - (d[0]*r2pp[0] + d[1]*r2pp[1] + d[2]*r2pp[2]);
}

static inline void newton2d(const Config& cfg, double b1, double b2, double& u, double& v) {
    for (int it = 0; it < 16; ++it) {
        double D, F1, F2, Huu, Huv, Hvv;
        eval_D_grad_hess(cfg, b1, b2, u, v, D, F1, F2, Huu, Huv, Hvv);
        if (std::abs(F1) + std::abs(F2) < 1e-13) break;
        double det = Huu * Hvv - Huv * Huv;
        if (std::abs(det) < 1e-18) break;
        double du = (Hvv * F1 - Huv * F2) / det;
        double dv = (-Huv * F1 + Huu * F2) / det;
        u -= du;
        v -= dv;
        if (std::abs(du) + std::abs(dv) < 1e-13) break;
    }
    u = std::remainder(u, 2.0 * M_PI);
    v = std::remainder(v, 2.0 * M_PI);
}

struct Result {
    int total, nmin, nsad, nmax, ndeg;
};

static Result classify_config(const Config& cfg) {
    double b1 = std::sqrt(1.0 - cfg.e1 * cfg.e1);
    double b2 = std::sqrt(1.0 - cfg.e2 * cfg.e2);
    cd H[17], roots[16];
    build_H(cfg, H);
    int nroots = aberth_solve(H, 16, roots);

    double Px = cfg.P[0], Py = cfg.P[1], Pz = cfg.P[2];
    double Qx = cfg.Q[0], Qy = cfg.Q[1], Qz = cfg.Q[2];
    double cx = cfg.c[0], cy = cfg.c[1], cz = cfg.c[2];
    double cP = cx * Px + cy * Py + cz * Pz;
    double cQ = cx * Qx + cy * Qy + cz * Qz;
    double a2 = cfg.a2, e1 = cfg.e1, e2 = cfg.e2;
    double E0 = -a2 * e2 * e2;

    std::vector<std::pair<double, double>> pts;
    pts.reserve(16);

    auto try_add = [&](double u0, double v0) {
        double u = u0, v = v0;
        newton2d(cfg, b1, b2, u, v);
        double D, F1, F2, Huu, Huv, Hvv;
        eval_D_grad_hess(cfg, b1, b2, u, v, D, F1, F2, Huu, Huv, Hvv);
        if (std::abs(F1) + std::abs(F2) > 1e-8) return;
        for (auto& p : pts) {
            if (std::abs(std::remainder(u - p.first, 2.0 * M_PI)) < 1e-4 &&
                std::abs(std::remainder(v - p.second, 2.0 * M_PI)) < 1e-4)
                return;
        }
        pts.push_back({u, v});
    };

    for (int k = 0; k < nroots; ++k) {
        double az = std::abs(roots[k]);
        if (az < 1e-12) continue;
        if (std::abs(std::log(az)) > 3e-3) continue;
        double u = std::atan2(roots[k].imag(), roots[k].real());
        double cu = std::cos(u), su = std::sin(u);
        double A = a2 * (-Px * su + b1 * Py * cu);
        double B = a2 * b2 * (-Qx * su + b1 * Qy * cu);
        double C = -e2 * A + (-cx * su + b1 * cy * cu) - e1 * su + e1 * e1 * su * cu;
        double Ds = (a2 * e2 - e1 * Px - cP) + Px * cu + b1 * Py * su;
        double Dc = b2 * (cQ + e1 * Qx) - b2 * Qx * cu - b1 * b2 * Qy * su;
        double R2 = A * A + B * B;
        if (R2 > 1e-12) {
            double Delta = R2 - C * C;
            if (Delta >= -1e-4 * R2) {
                double sd = std::sqrt(std::max(0.0, Delta));
                for (double sgn : {1.0, -1.0}) {
                    double sig = sgn * sd;
                    double X = (-A * C + B * sig) / R2;
                    double Y = (-B * C - A * sig) / R2;
                    double F2c = E0 * X * Y + Ds * Y + Dc * X;
                    if (std::abs(F2c) < 5e-2 * (std::abs(E0) + std::abs(Ds) + std::abs(Dc) + 1.0)) {
                        try_add(u, std::atan2(Y, X));
                    }
                }
            }
        }
        if (R2 < 1e-5 && std::abs(C) < 1e-2) {
            cd q[5] = {cd(0.0, E0), cd(2.0 * Dc, 2.0 * Ds), cd(0.0, 0.0), cd(2.0 * Dc, -2.0 * Ds), cd(0.0, -E0)};
            cd wr[4];
            int nw = aberth_solve(q, 4, wr);
            for (int j = 0; j < nw; ++j) {
                double aw = std::abs(wr[j]);
                if (aw > 1e-12 && std::abs(std::log(aw)) < 5e-2) {
                    try_add(u, std::atan2(wr[j].imag(), wr[j].real()));
                }
            }
        }
    }

    Result r{0, 0, 0, 0, 0};
    for (auto& p : pts) {
        double D, F1, F2, Huu, Huv, Hvv;
        eval_D_grad_hess(cfg, b1, b2, p.first, p.second, D, F1, F2, Huu, Huv, Hvv);
        double det = Huu * Hvv - Huv * Huv;
        double tr = Huu + Hvv;
        r.total++;
        if (std::abs(det) < 1e-10) r.ndeg++;
        else if (det < 0.0) r.nsad++;
        else if (tr > 0.0) r.nmin++;
        else r.nmax++;
    }
    return r;
}

int main() {
    const int N_EACH = 100000;
    const char* names[5] = {
        "Coplanar Confocal (I=0)",
        "Perpendicular Confocal (I=pi/2)",
        "General 3D Confocal",
        "Non-Confocal Coplanar (I=0, c!=0)",
        "Non-Confocal 3D (c!=0)"
    };

    for (int mode = 0; mode < 5; ++mode) {
        int hist_tot[18] = {0};
        int hist_min[10] = {0};
        int best_tot = 0, best_min = 0;
        Config best_tot_cfg{}, best_min_cfg{};
        Result best_tot_res{}, best_min_res{};

        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            std::mt19937_64 rng(1234567ULL + mode * 100000ULL + tid * 99991ULL);
            std::uniform_real_distribution<double> U(0.0, 1.0);
            int l_tot[18] = {0}, l_min[10] = {0};
            int lb_tot = 0, lb_min = 0;
            Config lb_tot_cfg{}, lb_min_cfg{};
            Result lb_tot_res{}, lb_min_res{};

            #pragma omp for schedule(static)
            for (int it = 0; it < N_EACH; ++it) {
                Config cfg{};
                // Sample across both uniform and extreme eccentricities
                double u1 = U(rng), u2 = U(rng);
                cfg.e1 = (it % 3 == 0) ? (1.0 - std::pow(10.0, -3.0 * u1) * 0.95) : (0.02 + 0.97 * u1);
                cfg.e2 = (it % 3 == 0) ? (1.0 - std::pow(10.0, -3.0 * u2) * 0.95) : (0.02 + 0.97 * u2);
                cfg.e1 = std::clamp(cfg.e1, 0.01, 0.998);
                cfg.e2 = std::clamp(cfg.e2, 0.01, 0.998);
                cfg.a2 = (it % 4 == 0) ? (0.85 + 0.15 * U(rng)) : (0.05 + 0.95 * U(rng));

                double O = U(rng) * M_PI;
                double w = U(rng) * 2.0 * M_PI;
                double I = (mode == 0 || mode == 3) ? 0.0 :
                           (mode == 1) ? (0.5 * M_PI) :
                           (U(rng) * 0.5 * M_PI);
                pq_from_euler(O, I, w, cfg.P, cfg.Q);

                if (mode <= 2) {
                    cfg.c[0] = cfg.c[1] = cfg.c[2] = 0.0;
                } else {
                    double s = (it % 2 == 0) ? 0.4 : 1.5;
                    // Mix concentric-shifted and arbitrary shifted
                    if (it % 2 == 0) {
                        cfg.c[0] = -cfg.e1 + cfg.a2 * cfg.e2 * cfg.P[0] + s * (2.0 * U(rng) - 1.0);
                        cfg.c[1] = cfg.a2 * cfg.e2 * cfg.P[1] + s * (2.0 * U(rng) - 1.0);
                        cfg.c[2] = (mode == 3) ? 0.0 : (cfg.a2 * cfg.e2 * cfg.P[2] + s * (2.0 * U(rng) - 1.0));
                    } else {
                        cfg.c[0] = s * (2.0 * U(rng) - 1.0);
                        cfg.c[1] = s * (2.0 * U(rng) - 1.0);
                        cfg.c[2] = (mode == 3) ? 0.0 : s * (2.0 * U(rng) - 1.0);
                    }
                }

                Result res = classify_config(cfg);
                if (res.ndeg > 0 || res.nmin + res.nmax != res.nsad) continue;
                int t = std::min(res.total, 17);
                int mn = std::min(res.nmin, 9);
                l_tot[t]++;
                l_min[mn]++;
                if (res.total > lb_tot || (res.total == lb_tot && res.nmin > lb_tot_res.nmin)) {
                    lb_tot = res.total; lb_tot_cfg = cfg; lb_tot_res = res;
                }
                if (res.nmin > lb_min || (res.nmin == lb_min && res.total > lb_min_res.total)) {
                    lb_min = res.nmin; lb_min_cfg = cfg; lb_min_res = res;
                }
            }

            #pragma omp critical
            {
                for (int i = 0; i < 18; ++i) hist_tot[i] += l_tot[i];
                for (int i = 0; i < 10; ++i) hist_min[i] += l_min[i];
                if (lb_tot > best_tot || (lb_tot == best_tot && lb_tot_res.nmin > best_tot_res.nmin)) {
                    best_tot = lb_tot; best_tot_cfg = lb_tot_cfg; best_tot_res = lb_tot_res;
                }
                if (lb_min > best_min || (lb_min == best_min && lb_min_res.total > best_min_res.total)) {
                    best_min = lb_min; best_min_cfg = lb_min_cfg; best_min_res = lb_min_res;
                }
            }
        }

        std::printf("\n=== %s (%d samples) ===\n", names[mode], N_EACH);
        std::printf("  total hist: ");
        for (int i = 0; i <= 16; ++i) if (hist_tot[i]) std::printf("%d:%d ", i, hist_tot[i]);
        std::printf("\n  min hist:   ");
        for (int i = 0; i <= 8; ++i) if (hist_min[i]) std::printf("%d:%d ", i, hist_min[i]);
        std::printf("\n  BEST TOTAL: %d (%d min, %d sad, %d max) | e1=%.5f a2=%.5f e2=%.5f P=(%.4f,%.4f,%.4f) Q=(%.4f,%.4f,%.4f) c=(%.4f,%.4f,%.4f)\n",
                    best_tot_res.total, best_tot_res.nmin, best_tot_res.nsad, best_tot_res.nmax,
                    best_tot_cfg.e1, best_tot_cfg.a2, best_tot_cfg.e2,
                    best_tot_cfg.P[0], best_tot_cfg.P[1], best_tot_cfg.P[2],
                    best_tot_cfg.Q[0], best_tot_cfg.Q[1], best_tot_cfg.Q[2],
                    best_tot_cfg.c[0], best_tot_cfg.c[1], best_tot_cfg.c[2]);
        std::printf("  BEST MIN:   %d (%d tot, %d sad, %d max) | e1=%.5f a2=%.5f e2=%.5f P=(%.4f,%.4f,%.4f) Q=(%.4f,%.4f,%.4f) c=(%.4f,%.4f,%.4f)\n",
                    best_min_res.nmin, best_min_res.total, best_min_res.nsad, best_min_res.nmax,
                    best_min_cfg.e1, best_min_cfg.a2, best_min_cfg.e2,
                    best_min_cfg.P[0], best_min_cfg.P[1], best_min_cfg.P[2],
                    best_min_cfg.Q[0], best_min_cfg.Q[1], best_min_cfg.Q[2],
                    best_min_cfg.c[0], best_min_cfg.c[1], best_min_cfg.c[2]);
        std::fflush(stdout);
    }
    return 0;
}
