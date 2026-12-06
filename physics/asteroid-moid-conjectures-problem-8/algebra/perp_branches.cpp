// Ultra-fast 18-core C++20 analyzer for Perpendicular Confocal (I = pi/2):
// Measures exact max (total, min, max, saddle) on each of the 4 branch pairs
// (A1, A2), (A1, B2), (B1, A2), (B1, B2) across 200,000 random & adversarial configs.

#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <random>
#include <vector>
#include <omp.h>

using cd = std::complex<double>;

// Direct 1D solver for I = pi/2: find all intersections of Gamma_1 and Gamma_2!
// Even better: solve exact degree-16 H(z) from probe_geometry for I = pi/2!
// Wait: for I = pi/2, we can use exact 1D equation directly!
//   X1(u) = (cos u - e1) cos O + b1 sin u sin O
//   Y1(u) = e1 sin u (1 - e1 cos u) / X1'(u)
//   Y2(v) = a2 ((cos v - e2) cos w - b2 sin v sin w)
//   X2(v) = a2^2 e2 sin v (1 - e2 cos v) / Y2'(v)
// Wait: plugging Y2(v) = Y1(u) and X2(v) = X1(u):
// For fixed u: X = X1(u), Y = Y1(u).
// Does (X, Y) lie on Gamma_2?
//   Y2(v) = Y => a2((cos v - e2) cos w - b2 sin v sin w) = Y  [at most 2 values of v on S^1!]
//   Check residual R(u) = X2(v(u)) - X1(u) = 0!
// THAT'S A 1D ROOT-FINDING PROBLEM ON u in [0, 2*pi) WITH ZERO COMPLEX ALGEBRA!

static void solve_perp_1d(double e1, double a2, double e2, double O, double w,
                          int ptot[4], int pmin[4], int pmax[4], int psad[4]) {
    double b1 = std::sqrt(1.0 - e1 * e1);
    double b2 = std::sqrt(1.0 - e2 * e2);
    double cO = std::cos(O), sO = std::sin(O);
    double cw = std::cos(w), sw = std::sin(w);

    double rho1 = std::hypot(cO, b1 * sO);
    double phi1 = std::atan2(b1 * sO, cO); // X1'(u) = -rho1 sin(u - phi1)
    double rho2 = a2 * std::hypot(cw, b2 * sw);
    double phi2 = std::atan2(-b2 * sw, cw); // Y2(v) = -a2 e2 cw + rho2 cos(v - phi2)
    // True monotone-increasing arc M1 has sin(phi1) * sin(th1) < 0; S1 has sin(phi1) * sin(th1) > 0.
    // True monotone-increasing arc M2 has sin(phi2) * sin(th2) < 0; S2 has sin(phi2) * sin(th2) > 0.
    bool flip1 = (std::sin(phi1) < 0.0);
    bool flip2 = (std::sin(phi2) < 0.0);
    // Check: rho2 cos(v - phi2) = a2 (cw cos v - b2 sw sin v). EXACT!
    // Y2'(v) = -rho2 sin(v - phi2).
    // Note: Arc A1 is sin(u - phi1) < 0 (X1' > 0); Arc B1 is sin(u - phi1) > 0 (X1' < 0).
    //       Arc A2 is sin(v - phi2) < 0 (Y2' > 0); Arc B2 is sin(v - phi2) > 0 (Y2' < 0).

    for (int i = 0; i < 4; ++i) ptot[i] = pmin[i] = pmax[i] = psad[i] = 0;

    // For each of the 4 branch pairs (b1_idx in {0=A1, 1=B1}, b2_idx in {0=A2, 1=B2}):
    // Parameterize Arc 1 by theta = u - phi1 in (pi, 2*pi) for A1, (0, pi) for B1.
    // Given Y = Y1(u): cos(v - phi2) = (Y + a2 e2 cw) / rho2 =: c2.
    // If |c2| <= 1:
    //   for A2 (sin(v - phi2) < 0): th2 = -acos(c2) in (-pi, 0), v = phi2 + th2
    //   for B2 (sin(v - phi2) > 0): th2 = +acos(c2) in (0, pi), v = phi2 + th2
    // Then residual = X2(v) - X1(u) = 0 (or better, multiply by Y2'(v) to avoid pole at c2 = +-1!):
    //   F(u) = a2^2 e2 sin v (1 - e2 cos v) - X1(u) * (-rho2 sin th2) = 0!
    auto eval_pair = [&](int b1i, int b2i, double th1, double& val, bool& valid, double& u_out, double& v_out) {
        double u = phi1 + th1;
        double cu = std::cos(u), su = std::sin(u);
        double X1 = -e1 * cO + rho1 * std::cos(th1);
        double X1p = -rho1 * std::sin(th1);
        if (std::abs(X1p) < 1e-13) { valid = false; return; }
        double Y1 = e1 * su * (1.0 - e1 * cu) / X1p;
        double c2 = (Y1 + a2 * e2 * cw) / rho2;
        if (c2 <= -1.0 || c2 >= 1.0) { valid = false; return; }
        double s2_abs = std::sqrt(1.0 - c2 * c2);
        double th2 = (b2i == 0) ? -std::acos(c2) : std::acos(c2);
        double s2 = (b2i == 0) ? -s2_abs : s2_abs;
        double v = phi2 + th2;
        double cv = std::cos(v), sv = std::sin(v);
        double Y2p = -rho2 * s2;
        // F = a2^2 e2 sin v (1 - e2 cos v) - X1 * Y2p
        val = a2 * a2 * e2 * sv * (1.0 - e2 * cv) - X1 * Y2p;
        valid = true;
        u_out = u; v_out = v;
    };

    const int N = 400;
    for (int b1i = 0; b1i < 2; ++b1i) {
        double lo0 = (b1i == 0) ? M_PI : 0.0;
        for (int b2i = 0; b2i < 2; ++b2i) {
            int pidx = b1i * 2 + b2i;
            double prev_val = 0.0, prev_th = 0.0;
            bool prev_valid = false;
            for (int k = 1; k < N; ++k) {
                double th = lo0 + M_PI * k / N;
                double val = 0.0, uo = 0.0, vo = 0.0;
                bool valid = false;
                eval_pair(b1i, b2i, th, val, valid, uo, vo);
                if (prev_valid && valid && prev_val * val < 0.0) {
                    // Bisect
                    double a = prev_th, b = th, fa = prev_val;
                    for (int it = 0; it < 40; ++it) {
                        double mid = 0.5 * (a + b), fm = 0.0, um = 0.0, vm = 0.0;
                        bool vm_ok = false;
                        eval_pair(b1i, b2i, mid, fm, vm_ok, um, vm);
                        if (!vm_ok) break;
                        if (fa * fm <= 0.0) b = mid;
                        else { a = mid; fa = fm; }
                    }
                    double th_r = 0.5 * (a + b), fr = 0.0, ur = 0.0, vr = 0.0;
                    bool ok = false;
                    eval_pair(b1i, b2i, th_r, fr, ok, ur, vr);
                    if (ok && std::abs(fr) < 1e-6) {
                        // Exact Hessian at (ur, vr)
                        double cu = std::cos(ur), su = std::sin(ur);
                        double cv = std::cos(vr), sv = std::sin(vr);
                        double X1 = (cu - e1) * cO + b1 * su * sO;
                        double X1p = -su * cO + b1 * cu * sO;
                        double X1pp = -cu * cO - b1 * su * sO;
                        double Y2 = a2 * ((cv - e2) * cw - b2 * sv * sw);
                        double Y2p = a2 * (-sv * cw - b2 * cv * sw);
                        double Y2pp = a2 * (-cv * cw + b2 * sv * sw);
                        double Huu = (e1 * cu - e1 * e1 * std::cos(2.0 * ur)) - X1pp * Y2;
                        double Huv = -X1p * Y2p;
                        double Hvv = a2 * a2 * (e2 * cv - e2 * e2 * std::cos(2.0 * vr)) - X1 * Y2pp;
                        double det = Huu * Hvv - Huv * Huv;
                        int m1 = flip1 ? (1 - b1i) : b1i; // 0 = M1 (strictly increasing), 1 = S1 (S-bend)
                        int m2 = flip2 ? (1 - b2i) : b2i; // 0 = M2 (strictly increasing), 1 = S2 (S-bend)
                        int gidx = m1 * 2 + m2;
                        ptot[gidx]++;
                        if (det < 0.0) psad[gidx]++;
                        else if (Huu + Hvv > 0.0) pmin[gidx]++;
                        else pmax[gidx]++;
                    }
                }
                prev_val = val; prev_th = th; prev_valid = valid;
            }
        }
    }
}

int main() {
    const int NS = 200000;
    const char* pnames[4] = {"A1A2", "A1B2", "B1A2", "B1B2"};
    int max_tot[4] = {0}, max_min[4] = {0}, max_max[4] = {0};
    int g_max_tot = 0, g_max_min = 0, g_max_max = 0;
    int best12_tot[4] = {0}, best12_min[4] = {0}, best12_max[4] = {0};
    bool has12 = false;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(777777ULL + tid * 10007ULL);
        std::uniform_real_distribution<double> U(0.0, 1.0);
        int lt[4] = {0}, lmn[4] = {0}, lmx[4] = {0};
        int lg_t = 0, lg_mn = 0, lg_mx = 0;
        int lb12t[4] = {0}, lb12mn[4] = {0}, lb12mx[4] = {0};
        bool lh12 = false;

        #pragma omp for schedule(static)
        for (int it = 0; it < NS; ++it) {
            double e1 = 0.02 + 0.97 * U(rng);
            double e2 = 0.02 + 0.97 * U(rng);
            double a2 = (it % 3 == 0) ? (0.7 + 0.3 * U(rng)) : (0.05 + 0.95 * U(rng));
            double O, w;
            if (it % 4 == 0) {
                O = M_PI - 0.3 * U(rng);
                w = (2.0 * U(rng) - 1.0) * 0.3;
                if (w < 0) w += 2.0 * M_PI;
            } else {
                O = 0.005 + (M_PI - 0.01) * U(rng);
                w = 0.005 + (2.0 * M_PI - 0.01) * U(rng);
            }
            int pt[4], pmn[4], pmx[4], psd[4];
            solve_perp_1d(e1, a2, e2, O, w, pt, pmn, pmx, psd);
            int T = pt[0]+pt[1]+pt[2]+pt[3];
            int MN = pmn[0]+pmn[1]+pmn[2]+pmn[3];
            int MX = pmx[0]+pmx[1]+pmx[2]+pmx[3];
            int SD = psd[0]+psd[1]+psd[2]+psd[3];
            if (MN < 1 || MX < 1 || MN + MX != SD) continue;
            for (int i = 0; i < 4; ++i) {
                lt[i] = std::max(lt[i], pt[i]);
                lmn[i] = std::max(lmn[i], pmn[i]);
                lmx[i] = std::max(lmx[i], pmx[i]);
            }
            lg_t = std::max(lg_t, T);
            lg_mn = std::max(lg_mn, MN);
            lg_mx = std::max(lg_mx, MX);
            if (T == 12 && (!lh12 || MN > lb12mn[0]+lb12mn[1]+lb12mn[2]+lb12mn[3])) {
                lh12 = true;
                for (int i = 0; i < 4; ++i) { lb12t[i] = pt[i]; lb12mn[i] = pmn[i]; lb12mx[i] = pmx[i]; }
            }
        }
        #pragma omp critical
        {
            for (int i = 0; i < 4; ++i) {
                max_tot[i] = std::max(max_tot[i], lt[i]);
                max_min[i] = std::max(max_min[i], lmn[i]);
                max_max[i] = std::max(max_max[i], lmx[i]);
            }
            g_max_tot = std::max(g_max_tot, lg_t);
            g_max_min = std::max(g_max_min, lg_mn);
            g_max_max = std::max(g_max_max, lg_mx);
            if (lh12 && (!has12 || lb12mn[0]+lb12mn[1]+lb12mn[2]+lb12mn[3] > best12_min[0]+best12_min[1]+best12_min[2]+best12_min[3])) {
                has12 = true;
                for (int i = 0; i < 4; ++i) { best12_tot[i] = lb12t[i]; best12_min[i] = lb12mn[i]; best12_max[i] = lb12mx[i]; }
            }
        }
    }

    std::printf("=== PERPENDICULAR CONFOCAL (I = pi/2) BRANCH-PAIR MAXIMA (%d samples) ===\n", NS);
    std::printf("Global max: total=%d, min=%d, max=%d\n", g_max_tot, g_max_min, g_max_max);
    for (int i = 0; i < 4; ++i) {
        std::printf("  %s: max_tot=%d, max_min=%d, max_max=%d\n", pnames[i], max_tot[i], max_min[i], max_max[i]);
    }
    std::printf("SUM OF PER-BRANCH MAXIMA: sum(max_tot)=%d, sum(max_min)=%d, sum(max_max)=%d\n",
                max_tot[0]+max_tot[1]+max_tot[2]+max_tot[3],
                max_min[0]+max_min[1]+max_min[2]+max_min[3],
                max_max[0]+max_max[1]+max_max[2]+max_max[3]);
    if (has12) {
        std::printf("Sample 12-pt (4-min) breakdown:\n");
        for (int i = 0; i < 4; ++i)
            std::printf("  %s: tot=%d, min=%d, max=%d\n", pnames[i], best12_tot[i], best12_min[i], best12_max[i]);
    }
    return 0;
}
