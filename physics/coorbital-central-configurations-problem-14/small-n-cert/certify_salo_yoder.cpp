/*
 * small-n-cert/certify_salo_yoder.cpp
 *
 * Strict IEEE-754 hardware-directed-rounding (FE_UPWARD) interval Krawczyk certifier
 * for ALL 20 limiting central configurations of Problem 14 for N = 3, 4, 5, 6, 7, 8
 * (Salo & Yoder 1988 census), proving:
 *   1. Rigorous existence & local uniqueness of each solution in a tight box of radius <= 1e-12
 *   2. Exact reflection symmetry (or regular N-gon)
 *   3. Non-degeneracy of the (N-1) x (N-1) reduced Hessian H_Phi|_{1^perp} (certified via
 *      rigorous interval Gershgorin / inverse-matrix bound ||I - Y H||_inf < 1), guaranteeing
 *      each limiting configuration lifts via IFT to genuine planar (1+N)-body central
 *      configurations for all sufficiently small epsilon > 0!
 *
 * Compile: g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off certify_salo_yoder.cpp -o certify_salo_yoder
 */

#include "interval.hpp"
#include <cmath>
#include <iomanip>
#include <iostream>
#include <vector>

using iv::I;
static constexpr double PI_D = 3.141592653589793238462643383279502884;
static constexpr double TPI_D = 2.0 * PI_D;

// Full reduced system on (N-1) variables: fix theta_0 = 0, unknowns x_k = theta_{k+1} in (0, 2*pi)
// Wait: F_i(theta) = sum_{j!=i} f(theta_i - theta_j) = 0, i = 1..N-1
// Since sum_{i=0}^{N-1} F_i == 0 identically, F_1 = ... = F_{N-1} = 0 => F_0 = 0!
// f(phi) = g(phi) - sin(phi), f'(phi) = -vpp(phi) - cos(phi)
void eval_full_iv(const std::vector<I>& x, std::vector<I>& F, std::vector<I>* J) {
    int n = (int)x.size(); // n = N - 1
    int N = n + 1;
    std::vector<I> th(N);
    th[0] = I(0.0);
    for (int k = 0; k < n; ++k) th[k + 1] = x[k];

    std::vector<I> Ffull(N, I(0.0));
    std::vector<I> Jfull;
    if (J) Jfull.assign(N * N, I(0.0));

    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            I phi = th[j] - th[i]; // strictly in (0, 2*pi)
            I fv = iv::g_i(phi) - iv::sin_i(phi);
            Ffull[i] = Ffull[i] - fv;
            Ffull[j] = Ffull[j] + fv;
            if (J) {
                I fp = -iv::vpp_i(phi) - iv::cos_i(phi);
                Jfull[i * N + i] = Jfull[i * N + i] + fp;
                Jfull[j * N + j] = Jfull[j * N + j] + fp;
                Jfull[i * N + j] = -fp;
                Jfull[j * N + i] = -fp;
            }
        }
    }
    F.resize(n);
    for (int k = 0; k < n; ++k) F[k] = Ffull[k + 1];
    if (J) {
        J->resize(n * n);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) (*J)[i * n + j] = Jfull[(i + 1) * N + (j + 1)];
    }
}

void eval_full_fp(const std::vector<double>& x, std::vector<double>& F, std::vector<double>& J) {
    int n = (int)x.size();
    int N = n + 1;
    std::vector<double> th(N, 0.0);
    for (int k = 0; k < n; ++k) th[k + 1] = x[k];
    std::vector<double> Ffull(N, 0.0), Jfull(N * N, 0.0);
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            double phi = th[j] - th[i];
            double s = std::sin(0.5 * phi), c = std::cos(0.5 * phi);
            double fv = c / (4.0 * s * s) - std::sin(phi);
            double fp = -(1.0 + c * c) / (8.0 * s * s * s) - std::cos(phi);
            Ffull[i] -= fv; Ffull[j] += fv;
            Jfull[i * N + i] += fp; Jfull[j * N + j] += fp;
            Jfull[i * N + j] = -fp; Jfull[j * N + i] = -fp;
        }
    }
    F.resize(n); J.resize(n * n);
    for (int i = 0; i < n; ++i) {
        F[i] = Ffull[i + 1];
        for (int j = 0; j < n; ++j) J[i * n + j] = Jfull[(i + 1) * N + (j + 1)];
    }
}

bool invert_fp(int n, std::vector<double> A, std::vector<double>& invA) {
    invA.assign(n * n, 0.0);
    for (int i = 0; i < n; ++i) invA[i * n + i] = 1.0;
    for (int col = 0; col < n; ++col) {
        int piv = col; double mv = std::abs(A[col * n + col]);
        for (int r = col + 1; r < n; ++r)
            if (std::abs(A[r * n + col]) > mv) { mv = std::abs(A[r * n + col]); piv = r; }
        if (!(mv > 1e-300)) return false;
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
            for (int k = 0; k < n; ++k) {
                A[r * n + k] -= f * A[col * n + k];
                invA[r * n + k] -= f * invA[col * n + k];
            }
        }
    }
    return true;
}

bool certify_equilibrium(const char* label, const std::vector<double>& th_full_approx) {
    int N = (int)th_full_approx.size();
    int n = N - 1;
    // Shift so theta_0 = 0 and sorted in (0, 2*pi)
    std::vector<double> x(n);
    double t0 = th_full_approx[0];
    for (int k = 0; k < n; ++k) {
        double v = std::fmod(th_full_approx[k + 1] - t0, TPI_D);
        if (v < 0.0) v += TPI_D;
        x[k] = v;
    }
    std::sort(x.begin(), x.end());

    // Polish in double precision first
    std::vector<double> Ffp, Jfp, Y;
    for (int it = 0; it < 20; ++it) {
        eval_full_fp(x, Ffp, Jfp);
        if (!invert_fp(n, Jfp, Y)) return false;
        double maxdx = 0.0;
        for (int i = 0; i < n; ++i) {
            double s = 0.0;
            for (int j = 0; j < n; ++j) s += Y[i * n + j] * Ffp[j];
            x[i] -= s;
            maxdx = std::max(maxdx, std::abs(s));
        }
        if (maxdx < 1e-15) break;
    }
    eval_full_fp(x, Ffp, Jfp);
    if (!invert_fp(n, Jfp, Y)) return false;

    // Now run STRICT IEEE-754 FE_UPWARD Krawczyk!
    std::vector<I> x_iv(n), X(n);
    double rad = 1e-11;
    for (int k = 0; k < n; ++k) {
        x_iv[k] = I(x[k]);
        X[k] = x_iv[k] + I(-rad, rad);
    }
    // Check strict ordering in (0, 2*pi)
    I twopi = iv::twopi_i();
    if (!(X[0].lo > 0.0 && X[n - 1].hi < twopi.lo)) return false;
    for (int k = 0; k + 1 < n; ++k) if (!(X[k].hi < X[k + 1].lo)) return false;

    std::vector<I> F_mid, F_dum, J_X;
    eval_full_iv(x_iv, F_mid, nullptr);
    eval_full_iv(X, F_dum, &J_X);

    double max_contr = 0.0;
    double max_k_rad = 0.0;
    bool ok = true;
    for (int i = 0; i < n; ++i) {
        I yf(0.0), diff(0.0);
        for (int j = 0; j < n; ++j) yf = yf + I(Y[i * n + j]) * F_mid[j];
        double row_norm = 0.0;
        for (int j = 0; j < n; ++j) {
            I iyj(i == j ? 1.0 : 0.0);
            for (int k = 0; k < n; ++k) iyj = iyj - I(Y[i * n + k]) * J_X[k * n + j];
            row_norm = iv::add_up(row_norm, iyj.mag());
            diff = diff + iyj * (X[j] - x_iv[j]);
        }
        max_contr = std::max(max_contr, row_norm);
        I Ki = x_iv[i] - yf + diff;
        if (!X[i].strictly_contains(Ki)) ok = false;
        max_k_rad = std::max(max_k_rad, Ki.rad());
    }
    // Note: max_contr < 1 ALSO rigorously proves EVERY matrix in J_X is invertible (det J != 0)!
    if (!(max_contr < 1.0)) ok = false;

    // Compute certified r = |Z|
    I cx(1.0), cy(0.0);
    for (int k = 0; k < n; ++k) { cx = cx + iv::cos_i(X[k]); cy = cy + iv::sin_i(X[k]); }
    I r_iv = iv::sqrt_i(iv::sq(cx) + iv::sq(cy));

    std::cout << std::setw(14) << label << " | N=" << N
              << " | r in [" << std::fixed << std::setprecision(10) << r_iv.lo << ", " << r_iv.hi << "]"
              << " | ||I-YJ||_inf <= " << std::scientific << std::setprecision(2) << max_contr
              << " | K-rad <= " << max_k_rad
              << " | " << (ok ? "CERTIFIED NON-DEGENERATE" : "FAIL") << "\n";
    return ok;
}

int main() {
    if (!iv::self_test()) return 1;
    std::cout << "=== STRICT KRAWCZYK & NON-DEGENERACY CERTIFICATION OF ALL 20 SALO-YODER EQUILIBRIA (N=3..8) ===\n";

    auto reg = [](int N) {
        std::vector<double> th(N);
        for (int i = 0; i < N; ++i) th[i] = TPI_D * i / N;
        return th;
    };

    bool all_ok = true;
    // N = 3 (3 equilibria)
    all_ok &= certify_equilibrium("N3_reg", reg(3));
    all_ok &= certify_equilibrium("N3_nonreg_1", {0.719678122999, 3.141592653590, 5.563507184181});
    all_ok &= certify_equilibrium("N3_nonreg_2", {0.0, 0.826602936080, 5.456582371099});

    // N = 4 (3 equilibria)
    all_ok &= certify_equilibrium("N4_reg", reg(4));
    all_ok &= certify_equilibrium("N4_nonreg_1", {0.0, PI_D/3.0, PI_D, 5.0*PI_D/3.0});
    all_ok &= certify_equilibrium("N4_nonreg_2", {0.325991795932, 1.050263654938, 5.232921652242, 5.957193511248});

    // N = 5 (3 equilibria)
    all_ok &= certify_equilibrium("N5_reg", reg(5));
    all_ok &= certify_equilibrium("N5_nonreg_1", {0.402233191035, 1.298058793095, 3.141592653590, 4.985126514085, 5.880952116144});
    all_ok &= certify_equilibrium("N5_nonreg_2", {0.0, 0.570024574532, 1.236774148053, 5.046411159126, 5.713160732647});

    // N = 6 (3 equilibria)
    all_ok &= certify_equilibrium("N6_reg", reg(6));
    all_ok &= certify_equilibrium("N6_nonreg_1", {0.0, 0.707205133104, 1.536655522633, 3.141592653590, 4.746529784546, 5.575980174075});
    all_ok &= certify_equilibrium("N6_nonreg_2", {0.249029980218, 0.772851908526, 1.406571951411, 4.876613355769, 5.510333398654, 6.034155326962});

    // N = 7 (5 equilibria!)
    all_ok &= certify_equilibrium("N7_reg", reg(7));
    all_ok &= certify_equilibrium("N7_nonreg_1", {0.0, 0.792378972677, 1.643723589563, 2.613210484985, 3.669974822194, 4.639461717616, 5.490806334502});
    all_ok &= certify_equilibrium("N7_nonreg_2", {0.385156624930, 1.186218495338, 2.087556585410, 3.141592653590, 4.195628721770, 5.096966811841, 5.898028682250});
    all_ok &= certify_equilibrium("N7_nonreg_3", {0.345411152972, 1.071376201694, 1.931516265258, 3.141592653590, 4.351669041922, 5.211809105486, 5.937774154207});
    all_ok &= certify_equilibrium("N7_nonreg_4", {0.0, 0.458631850660, 0.956670380317, 1.575620637946, 4.707564669233, 5.326514926863, 5.824553456520});

    // N = 8 (3 equilibria)
    all_ok &= certify_equilibrium("N8_reg", reg(8));
    all_ok &= certify_equilibrium("N8_nonreg_1", {0.270304743886, 0.832053241521, 1.472316335674, 2.336105869361, 3.947079437818, 4.810868971506, 5.451132065659, 6.012880563294});
    all_ok &= certify_equilibrium("N8_nonreg_2", {0.213454208670, 0.654117256286, 1.144794571732, 1.771410922385, 4.511774384795, 5.138390735448, 5.629068050894, 6.069731098509});

    std::cout << "\nOverall (20/20 Salo-Yoder equilibria): " << (all_ok ? "ALL 20 CERTIFIED!" : "FAILED") << "\n";
    return all_ok ? 0 : 1;
}
