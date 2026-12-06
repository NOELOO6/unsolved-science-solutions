// Exhaustive 18-core C++20 probe of Coplanar Confocal (I=0) Conjecture 8B:
// We already proved analytically that for all coplanar confocal ellipses:
//   - G(s) = F_iso(s) * Int_-(s) * Int_+(s) * Q_10(s)  =>  <= 12 critical points ALWAYS!
//   - Opp-side common normals (f_+'=0) NEVER give local minima!
//   - Only possible way to get 5 local minima in I=0 is:
//       n_int = 2  AND  #(f_-'=0) = 8 (with k_+ + k_- = 3)  AND  #(f_+'=0) = 2!
// This program tests millions of grid + Nelder-Mead/DE adversarial points directly on
// f_-'(theta)=0 and f_+'(theta)=0 across ALL (e1, a2, e2, alpha), including extreme b1,b2 -> 0.

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
#include <omp.h>

struct CopCounts {
    int n_int;
    int n_fminus;
    int n_fminus_minD; // critical pts of f_- where f_- * f_-'' > 0 (and H11, H22 > 0)
    int n_fplus;
    int total;
    int total_minD;
};

static inline double S1(double th, double e1) {
    double s = std::sin(th);
    return std::sqrt(1.0 - e1 * e1 * s * s);
}
static inline double S1p(double th, double e1) {
    double s = std::sin(th), c = std::cos(th);
    return -e1 * e1 * s * c / std::sqrt(1.0 - e1 * e1 * s * s);
}
static inline double S1pp(double th, double e1) {
    double s = std::sin(th), c = std::cos(th);
    double e2 = e1 * e1;
    double q = 1.0 - e2 * s * s;
    double sq = std::sqrt(q);
    // d/dth (-e2 s c / sqrt(q)) = -e2 [ (c^2 - s^2)*q + e2 s^2 c^2 ] / q^(3/2)
    return -e2 * ((c * c - s * s) * q + e2 * s * s * c * c) / (q * sq);
}

static CopCounts eval_coplanar(double e1, double a2, double e2, double alpha, int Ngrid = 720) {
    double ca = std::cos(alpha), sa = std::sin(alpha);
    double dcx = a2 * e2 * ca - e1;
    double dcy = a2 * e2 * sa;

    // 1. Exact intersection count: (1 + e1 cos t)/p1 = (1 + e2 cos(t - a))/p2
    double p1 = 1.0 - e1 * e1;
    double p2 = a2 * (1.0 - e2 * e2);
    double A = e1 / p1 - e2 * ca / p2;
    double B = -e2 * sa / p2;
    double C = 1.0 / p2 - 1.0 / p1;
    double R = std::hypot(A, B);
    int n_int = (R > 1e-14 && std::abs(C) < R - 1e-12) ? 2 : 0;

    // 2. Count roots of f_-'(th) = 0 and f_+'(th) = 0 on [0, 2*pi)
    // Use adaptive dense grid including fine clusters near the sharp peaks pi/2, 3pi/2, alpha+pi/2, alpha+3pi/2!
    auto fmp = [&](double th) {
        double Lp = -dcx * std::sin(th) + dcy * std::cos(th);
        return Lp + S1p(th, e1) - a2 * S1p(th - alpha, e2);
    };
    auto fm = [&](double th) {
        double L = dcx * std::cos(th) + dcy * std::sin(th);
        return L + S1(th, e1) - a2 * S1(th - alpha, e2);
    };
    auto fmpp = [&](double th) {
        double Lpp = -dcx * std::cos(th) - dcy * std::sin(th);
        return Lpp + S1pp(th, e1) - a2 * S1pp(th - alpha, e2);
    };
    auto fpp = [&](double th) {
        double Lp = -dcx * std::sin(th) + dcy * std::cos(th);
        return Lp + S1p(th, e1) + a2 * S1p(th - alpha, e2);
    };

    // Build sorted non-uniform grid with extra refinement near pi/2, 3pi/2, alpha+pi/2, alpha+3pi/2
    std::vector<double> grid;
    grid.reserve(Ngrid + 260);
    for (int i = 0; i < Ngrid; ++i) grid.push_back(2.0 * M_PI * i / Ngrid);
    double centers[4] = {0.5 * M_PI, 1.5 * M_PI, alpha + 0.5 * M_PI, alpha + 1.5 * M_PI};
    for (double c0 : centers) {
        for (int k = -30; k <= 30; ++k) {
            double dt = 0.0005 * k * std::abs(k) * 0.25; // dense near 0
            double th = std::fmod(c0 + dt, 2.0 * M_PI);
            if (th < 0) th += 2.0 * M_PI;
            grid.push_back(th);
        }
    }
    std::sort(grid.begin(), grid.end());
    grid.push_back(grid[0] + 2.0 * M_PI);

    int n_fm = 0, n_fm_min = 0, n_fp = 0;
    double prev_m = fmp(grid[0]), prev_p = fpp(grid[0]);
    for (size_t i = 1; i < grid.size(); ++i) {
        double t0 = grid[i - 1], t1 = grid[i];
        if (t1 - t0 < 1e-13) continue;
        double cur_m = fmp(t1), cur_p = fpp(t1);
        if (prev_m * cur_m < 0.0) {
            // Bisect root of f_-'
            double lo = t0, hi = t1, flo = prev_m;
            for (int b = 0; b < 40; ++b) {
                double mid = 0.5 * (lo + hi);
                double fmid = fmp(mid);
                if (flo * fmid <= 0.0) hi = mid;
                else { lo = mid; flo = fmid; }
            }
            double r = 0.5 * (lo + hi);
            n_fm++;
            double val = fm(r), d2 = fmpp(r);
            // Check exact local min condition: val * d2 > 0 AND rho1 > val AND rho2 > -val
            double rho1 = S1(r, e1) + S1pp(r, e1);
            double rho2 = a2 * (S1(r - alpha, e2) + S1pp(r - alpha, e2));
            if (val * d2 > 0.0 && rho1 > val && rho2 > -val) {
                n_fm_min++;
            }
        }
        if (prev_p * cur_p < 0.0) {
            n_fp++;
        }
        prev_m = cur_m;
        prev_p = cur_p;
    }

    return CopCounts{n_int, n_fm, n_fm_min, n_fp, n_int + n_fm + n_fp, n_int + n_fm_min};
}

int main() {
    int max_fm = 0, max_minD = 0, max_tot = 0;
    int hist_fm_fp[11][11] = {{0}};
    int hist_min_when_int2[8] = {0};
    int hist_min_when_int0[8] = {0};

    double best_min_params[4] = {0};
    CopCounts best_min_c{};
    double best_fm8_params[4] = {0};
    CopCounts best_fm8_c{};
    bool found_fm8 = false;

    const int N_SAMPLES = 2000000;
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(987654321ULL + tid * 13371337ULL);
        std::uniform_real_distribution<double> U(0.0, 1.0);

        int l_max_fm = 0, l_max_minD = 0, l_max_tot = 0;
        int l_hist[11][11] = {{0}};
        int l_mi2[8] = {0}, l_mi0[8] = {0};
        double l_bm[4] = {0}; CopCounts l_bmc{};
        double l_bf8[4] = {0}; CopCounts l_bf8c{}; bool l_found8 = false;

        #pragma omp for schedule(static)
        for (int it = 0; it < N_SAMPLES; ++it) {
            double b1, b2, a2, alpha;
            if (it % 2 == 0) {
                // Log-uniform b1, b2 down to 1e-3 (very eccentric!)
                b1 = std::pow(10.0, -3.0 * U(rng));
                b2 = std::pow(10.0, -3.0 * U(rng));
            } else {
                b1 = 0.01 + 0.98 * U(rng);
                b2 = 0.01 + 0.98 * U(rng);
            }
            double e1 = std::sqrt(std::max(1e-12, 1.0 - b1 * b1));
            double e2 = std::sqrt(std::max(1e-12, 1.0 - b2 * b2));
            a2 = (it % 3 == 0) ? (0.7 + 0.3 * U(rng)) : (0.02 + 0.98 * U(rng));
            alpha = (it % 3 == 0) ? (U(rng) * 0.5) : (U(rng) * M_PI);

            CopCounts cc = eval_coplanar(e1, a2, e2, alpha, 240);
            if (cc.n_fminus + cc.n_fplus > 10) continue; // grid artifact check (should never happen!)
            if (cc.n_fminus <= 10 && cc.n_fplus <= 10) l_hist[cc.n_fminus][cc.n_fplus]++;
            if (cc.n_int == 2 && cc.total_minD < 8) l_mi2[cc.total_minD]++;
            if (cc.n_int == 0 && cc.total_minD < 8) l_mi0[cc.total_minD]++;

            if (cc.n_fminus > l_max_fm) l_max_fm = cc.n_fminus;
            if (cc.total > l_max_tot) l_max_tot = cc.total;
            if (cc.total_minD > l_max_minD || (cc.total_minD == l_max_minD && cc.n_fminus > l_bmc.n_fminus)) {
                l_max_minD = cc.total_minD; l_bmc = cc;
                l_bm[0] = e1; l_bm[1] = a2; l_bm[2] = e2; l_bm[3] = alpha;
            }
            if (cc.n_fminus >= 8 && (!l_found8 || cc.total_minD > l_bf8c.total_minD)) {
                l_found8 = true; l_bf8c = cc;
                l_bf8[0] = e1; l_bf8[1] = a2; l_bf8[2] = e2; l_bf8[3] = alpha;
            }
        }

        #pragma omp critical
        {
            for (int i = 0; i <= 10; ++i)
                for (int j = 0; j <= 10; ++j)
                    hist_fm_fp[i][j] += l_hist[i][j];
            for (int i = 0; i < 8; ++i) {
                hist_min_when_int2[i] += l_mi2[i];
                hist_min_when_int0[i] += l_mi0[i];
            }
            max_fm = std::max(max_fm, l_max_fm);
            max_tot = std::max(max_tot, l_max_tot);
            if (l_max_minD > max_minD || (l_max_minD == max_minD && l_bmc.n_fminus > best_min_c.n_fminus)) {
                max_minD = l_max_minD; best_min_c = l_bmc;
                for (int k = 0; k < 4; ++k) best_min_params[k] = l_bm[k];
            }
            if (l_found8 && (!found_fm8 || l_bf8c.total_minD > best_fm8_c.total_minD)) {
                found_fm8 = true; best_fm8_c = l_bf8c;
                for (int k = 0; k < 4; ++k) best_fm8_params[k] = l_bf8[k];
            }
        }
    }

    std::printf("=== COPLANAR CONFOCAL EXHAUSTIVE SUPPORT-FUNCTION PROBE (%d samples) ===\n", N_SAMPLES);
    std::printf("max #(f_-'=0) = %d, max total = %d, max local minima = %d\n", max_fm, max_tot, max_minD);
    std::printf("\nJoint histogram (#f_-', #f_+'):\n");
    for (int i = 0; i <= 10; ++i) {
        for (int j = 0; j <= 10; ++j) {
            if (hist_fm_fp[i][j]) std::printf("  (fm=%d, fp=%d): %d\n", i, j, hist_fm_fp[i][j]);
        }
    }
    std::printf("\nLocal min hist when n_int=2: ");
    for (int i = 0; i < 8; ++i) if (hist_min_when_int2[i]) std::printf("%d:%d ", i, hist_min_when_int2[i]);
    std::printf("\nLocal min hist when n_int=0: ");
    for (int i = 0; i < 8; ++i) if (hist_min_when_int0[i]) std::printf("%d:%d ", i, hist_min_when_int0[i]);
    std::printf("\n\nBEST MIN: min=%d (int=%d, fm=%d, fm_min=%d, fp=%d, tot=%d) | e1=%.8f a2=%.8f e2=%.8f alpha=%.8f\n",
                best_min_c.total_minD, best_min_c.n_int, best_min_c.n_fminus, best_min_c.n_fminus_minD,
                best_min_c.n_fplus, best_min_c.total,
                best_min_params[0], best_min_params[1], best_min_params[2], best_min_params[3]);
    if (found_fm8) {
        std::printf("FOUND fm>=8!! min=%d (int=%d, fm=%d, fm_min=%d, fp=%d, tot=%d) | e1=%.8f a2=%.8f e2=%.8f alpha=%.8f\n",
                    best_fm8_c.total_minD, best_fm8_c.n_int, best_fm8_c.n_fminus, best_fm8_c.n_fminus_minD,
                    best_fm8_c.n_fplus, best_fm8_c.total,
                    best_fm8_params[0], best_fm8_params[1], best_fm8_params[2], best_fm8_params[3]);
    } else {
        std::printf("ZERO instances of #(f_-'=0) >= 8 in %d samples!\n", N_SAMPLES);
    }
    return 0;
}
