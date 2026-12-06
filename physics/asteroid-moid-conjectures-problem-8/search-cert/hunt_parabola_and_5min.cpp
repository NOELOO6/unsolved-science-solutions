#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <omp.h>
#include <random>
#include <vector>

using namespace std;

constexpr double PI = 3.141592653589793238462643383279502884;
constexpr double TWO_PI = 2.0 * PI;

// =========================================================================
// PART 1: EXACT CONFOCAL & NON-CONFOCAL PARABOLA STATIONARY-POINT SOLVER
// r1(t) = (1 - t^2, 2t, 0)
// r2(s) = d + q * ((1 - s^2) P + 2s Q)
// Exact degree-9 polynomial in t via 5x5 Sylvester resultant of f1(deg 2 in s) & f2(deg 3 in s)
// =========================================================================
struct ParabolaResult {
    int deg = 0;
    int n_real = 0;
    int n_min = 0, n_sad = 0, n_max = 0;
    double min_im_t = 1e9;
    double min_dist_r2 = 1e9; // min_{non-real} max(|Im t|, |Im s|)
    bool converged = false;
};

inline complex<double> det5_c(complex<double> A[5][5]) {
    complex<double> det = 1.0;
    for (int i = 0; i < 5; ++i) {
        int piv = i;
        double best = abs(A[i][i]);
        for (int r = i + 1; r < 5; ++r) {
            double v = abs(A[r][i]);
            if (v > best) { best = v; piv = r; }
        }
        if (best < 1e-30) return 0.0;
        if (piv != i) {
            for (int c = i; c < 5; ++c) swap(A[i][c], A[piv][c]);
            det = -det;
        }
        det *= A[i][i];
        complex<double> inv = 1.0 / A[i][i];
        for (int r = i + 1; r < 5; ++r) {
            complex<double> f = A[r][i] * inv;
            for (int c = i + 1; c < 5; ++c) A[r][c] -= f * A[i][c];
        }
    }
    return det;
}

struct DFT10 {
    complex<double> w[10];
    complex<double> invw[10][10];
    DFT10() {
        for (int j = 0; j < 10; ++j) {
            double ang = TWO_PI * j / 10.0;
            w[j] = {cos(ang), sin(ang)};
            for (int k = 0; k < 10; ++k) {
                double a2 = -TWO_PI * k * j / 10.0;
                invw[k][j] = {cos(a2) / 10.0, sin(a2) / 10.0};
            }
        }
    }
};
static const DFT10 G_DFT10;

ParabolaResult solve_parabolas(double q, double Om, double inc, double om,
                               double dx = 0.0, double dy = 0.0, double dz = 0.0) {
    ParabolaResult pr;
    double cO = cos(Om), sO = sin(Om), ci = cos(inc), si = sin(inc), co = cos(om), so = sin(om);
    double Px = cO*co - sO*so*ci, Py = sO*co + cO*so*ci, Pz = so*si;
    double Qx = -cO*so - sO*co*ci, Qy = -sO*so + cO*co*ci, Qz = co*si;

    auto eval_det = [&](complex<double> t) -> complex<double> {
        complex<double> r1x = 1.0 - t*t, r1y = 2.0*t;
        complex<double> px = -t, py = 1.0;
        complex<double> Pr = Px*px + Py*py;
        complex<double> Qr = Qx*px + Qy*py;
        complex<double> a2 = q * Pr;
        complex<double> a1 = -2.0 * q * Qr;
        complex<double> a0 = (r1x - dx - q*Px)*px + (r1y - dy - q*Py)*py;
        complex<double> vx = r1x - dx, vy = r1y - dy, vz = -dz;
        complex<double> vP = vx*Px + vy*Py + vz*Pz;
        complex<double> vQ = vx*Qx + vy*Qy + vz*Qz;
        complex<double> b3 = -q, b2 = 0.0, b1 = -q - vP, b0 = vQ;
        complex<double> A[5][5] = {
            {a2, a1, a0, 0.0, 0.0},
            {0.0, a2, a1, a0, 0.0},
            {0.0, 0.0, a2, a1, a0},
            {b3, b2, b1, b0, 0.0},
            {0.0, b3, b2, b1, b0}
        };
        return det5_c(A);
    };

    // 10-point DFT on circle of radius 1.3 to get exact coeffs of degree <= 9 polynomial
    constexpr double RAD = 1.3;
    complex<double> vals[10];
    for (int j = 0; j < 10; ++j) vals[j] = eval_det(RAD * G_DFT10.w[j]);
    double coeffs[10];
    double radp = 1.0;
    double maxc = 0.0;
    for (int k = 0; k < 10; ++k) {
        complex<double> s = 0.0;
        for (int j = 0; j < 10; ++j) s += vals[j] * G_DFT10.invw[k][j];
        coeffs[k] = s.real() / radp;
        maxc = max(maxc, fabs(coeffs[k]));
        radp *= RAD;
    }
    if (maxc == 0.0) return pr;
    int deg = 9;
    while (deg > 0 && fabs(coeffs[deg]) < 1e-11 * maxc) deg--;
    pr.deg = deg;
    if (deg < 1) return pr;

    vector<complex<double>> c(deg + 1);
    for (int k = 0; k <= deg; ++k) c[k] = coeffs[k] / coeffs[deg];
    vector<complex<double>> z(deg);
    for (int k = 0; k < deg; ++k) {
        double ang = TWO_PI * (k + 0.137) / deg;
        double r = 0.8 + 0.4 * (k % 3);
        z[k] = {r * cos(ang), r * sin(ang)};
    }
    bool ok = false;
    for (int it = 0; it < 150; ++it) {
        double md = 0.0;
        for (int i = 0; i < deg; ++i) {
            complex<double> zi = z[i], pv = c[deg], dpv = 0.0;
            for (int m = deg - 1; m >= 0; --m) { dpv = dpv*zi + pv; pv = pv*zi + c[m]; }
            if (abs(pv) < 1e-15) continue;
            complex<double> w = pv / dpv, s = 0.0;
            for (int j = 0; j < deg; ++j) if (j != i) s += 1.0 / (zi - z[j]);
            complex<double> dz_ = w / (1.0 - w*s);
            double rel = abs(dz_) / max(1.0, abs(zi));
            if (rel > 0.6) dz_ *= 0.6 / rel;
            z[i] -= dz_;
            md = max(md, rel);
        }
        if (md < 1e-13) { ok = true; break; }
    }
    pr.converged = ok;
    if (!ok) return pr;

    // For each root t, recover complex s (common root of f1(s)=0 and f2(s)=0)
    for (int i = 0; i < deg; ++i) {
        complex<double> t = z[i];
        complex<double> r1x = 1.0 - t*t, r1y = 2.0*t;
        complex<double> px = -t, py = 1.0;
        complex<double> a2 = q*(Px*px + Py*py), a1 = -2.0*q*(Qx*px + Qy*py);
        complex<double> a0 = (r1x - dx - q*Px)*px + (r1y - dy - q*Py)*py;
        complex<double> vx = r1x - dx, vy = r1y - dy, vz = -dz;
        complex<double> vP = vx*Px + vy*Py + vz*Pz, vQ = vx*Qx + vy*Qy + vz*Qz;
        complex<double> b3 = -q, b1 = -q - vP, b0 = vQ;
        // Solve a2 s^2 + a1 s + a0 = 0 and pick root minimizing |b3 s^3 + b1 s + b0|
        complex<double> s_root = 0.0;
        if (abs(a2) > 1e-12) {
            complex<double> disc = sqrt(a1*a1 - 4.0*a2*a0);
            complex<double> s1 = (-a1 + disc)/(2.0*a2), s2 = (-a1 - disc)/(2.0*a2);
            double e1 = abs(b3*s1*s1*s1 + b1*s1 + b0);
            double e2 = abs(b3*s2*s2*s2 + b1*s2 + b0);
            s_root = (e1 <= e2) ? s1 : s2;
        } else if (abs(a1) > 1e-12) {
            s_root = -a0 / a1;
        } else {
            s_root = complex<double>(0.0, 100.0);
        }
        double dist_r2 = max(fabs(t.imag()), fabs(s_root.imag()));
        if (dist_r2 < 1e-5) {
            pr.n_real++;
            // Classify Hessian of 0.5*||r1(t) - r2(s)||^2
            double tr = t.real(), sr = s_root.real();
            double dX = (1-tr*tr) - (dx + q*((1-sr*sr)*Px + 2*sr*Qx));
            double dY = (2*tr)    - (dy + q*((1-sr*sr)*Py + 2*sr*Qy));
            double dZ =           - (dz + q*((1-sr*sr)*Pz + 2*sr*Qz));
            // r1' = (-2t, 2, 0), r1'' = (-2, 0, 0)
            // r2' = 2q(-s P + Q), r2'' = -2q P
            double htt = (4*tr*tr + 4) + (-2*dX);
            double hss = 4*q*q*(sr*sr + 1) - (dX*(-2*q*Px) + dY*(-2*q*Py) + dZ*(-2*q*Pz));
            double hts = -( (-2*tr)*(2*q*(-sr*Px + Qx)) + 2*(2*q*(-sr*Py + Qy)) );
            double trH = htt + hss;
            double detH = htt*hss - hts*hts;
            if (detH > 1e-12 && trH > 0) pr.n_min++;
            else if (detH > 1e-12 && trH < 0) pr.n_max++;
            else if (detH < -1e-12) pr.n_sad++;
        } else {
            pr.min_im_t = min(pr.min_im_t, fabs(t.imag()));
            pr.min_dist_r2 = min(pr.min_dist_r2, dist_r2);
        }
    }
    return pr;
}

template <typename ObjFn>
pair<double, vector<double>> nelder_mead(vector<double> x0, const vector<double>& step, ObjFn obj, int max_iter = 400) {
    int n = (int)x0.size();
    vector<vector<double>> sim(n + 1, x0);
    vector<double> f(n + 1);
    f[0] = obj(sim[0]);
    for (int i = 0; i < n; ++i) { sim[i+1][i] += step[i]; f[i+1] = obj(sim[i+1]); }
    vector<int> idx(n + 1);
    iota(idx.begin(), idx.end(), 0);
    for (int it = 0; it < max_iter; ++it) {
        sort(idx.begin(), idx.end(), [&](int a, int b) { return f[a] < f[b]; });
        int best = idx[0], worst = idx[n], sec = idx[n-1];
        if (f[best] < -1e8 || fabs(f[worst] - f[best]) < 1e-13) break;
        vector<double> cen(n, 0.0);
        for (int k = 0; k < n; ++k) for (int d = 0; d < n; ++d) cen[d] += sim[idx[k]][d];
        for (int d = 0; d < n; ++d) cen[d] /= n;
        vector<double> xr(n);
        for (int d = 0; d < n; ++d) xr[d] = cen[d] + (cen[d] - sim[worst][d]);
        double fr = obj(xr);
        if (fr < f[sec] && fr >= f[best]) { sim[worst] = xr; f[worst] = fr; }
        else if (fr < f[best]) {
            vector<double> xe(n);
            for (int d = 0; d < n; ++d) xe[d] = cen[d] + 2.0*(xr[d] - cen[d]);
            double fe = obj(xe);
            if (fe < fr) { sim[worst] = xe; f[worst] = fe; } else { sim[worst] = xr; f[worst] = fr; }
        } else {
            vector<double> xc(n);
            for (int d = 0; d < n; ++d) xc[d] = cen[d] + 0.5*((fr < f[worst] ? xr[d] : sim[worst][d]) - cen[d]);
            double fc = obj(xc);
            if (fc < min(fr, f[worst])) { sim[worst] = xc; f[worst] = fc; }
            else {
                for (int k = 1; k <= n; ++k) {
                    int id = idx[k];
                    for (int d = 0; d < n; ++d) sim[id][d] = sim[best][d] + 0.5*(sim[id][d] - sim[best][d]);
                    f[id] = obj(sim[id]);
                }
            }
        }
    }
    sort(idx.begin(), idx.end(), [&](int a, int b) { return f[a] < f[b]; });
    return {f[idx[0]], sim[idx[0]]};
}

int main() {
    cout << "=== CONFOCAL & NON-CONFOCAL PARABOLA ADVERSARIAL HUNT (18 cores) ===\n" << flush;
    mutex mtx;
    // 1. Random sampling of 500,000 confocal parabolas + 300,000 non-confocal parabolas
    int c_hist[10] = {0}, nc_hist[10] = {0};
    int c_max_min = 0, nc_max_min = 0;
    vector<array<double, 4>> c_5_seeds;
    double c_best_dist = 1e9;
    array<double, 4> c_best_p{};
    array<double, 7> nc_best_p{};
    int nc_max_real = 0;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xCAFEBABE12345678ULL ^ (uint64_t)(tid * 1000003 + 17));
        uniform_real_distribution<double> U(0.0, 1.0);
        int lch[10] = {0}, lnch[10] = {0};
        int lcmin = 0, lncmin = 0, lncmaxr = 0;
        double lbd = 1e9; array<double,4> lbp{};
        array<double,7> lncbp{};
        vector<array<double,4>> lseeds;

        #pragma omp for schedule(dynamic, 1024)
        for (int i = 0; i < 500000; ++i) {
            double q = (i % 4 == 0) ? pow(10.0, -2.0 + 4.0*U(rng)) : (0.05 + 3.0*U(rng));
            double Om = TWO_PI * U(rng);
            double inc = (i % 5 == 0) ? 0.0 : ((i % 5 == 1) ? PI*0.5 : PI*U(rng));
            double om = TWO_PI * U(rng);
            ParabolaResult pr = solve_parabolas(q, Om, inc, om);
            if (!pr.converged) continue;
            if (pr.n_real >= 0 && pr.n_real <= 9) lch[pr.n_real]++;
            lcmin = max(lcmin, pr.n_min);
            if (pr.n_real >= 7) {
                lock_guard<mutex> lk(mtx);
                cout << "!!! SHOCK CONFOCAL PARABOLA " << pr.n_real << " REAL ROOTS: q=" << q
                     << " Om=" << Om << " inc=" << inc << " om=" << om
                     << " (min=" << pr.n_min << ", sad=" << pr.n_sad << ", max=" << pr.n_max << ")\n" << flush;
            }
            if (pr.n_real >= 5) {
                if (pr.min_dist_r2 < lbd) { lbd = pr.min_dist_r2; lbp = {q, Om, inc, om}; }
                if (lseeds.size() < 30) lseeds.push_back({q, Om, inc, om});
            }
            if (i < 300000) {
                double dx = (2*U(rng)-1)*3.0, dy = (2*U(rng)-1)*3.0, dz = (i%5==0) ? 0.0 : (2*U(rng)-1)*3.0;
                ParabolaResult p2 = solve_parabolas(q, Om, inc, om, dx, dy, dz);
                if (p2.converged && p2.n_real >= 0 && p2.n_real <= 9) {
                    lnch[p2.n_real]++;
                    lncmin = max(lncmin, p2.n_min);
                    if (p2.n_real > lncmaxr) { lncmaxr = p2.n_real; lncbp = {q, Om, inc, om, dx, dy, dz}; }
                }
            }
        }
        lock_guard<mutex> lk(mtx);
        for (int k = 0; k < 10; ++k) { c_hist[k] += lch[k]; nc_hist[k] += lnch[k]; }
        c_max_min = max(c_max_min, lcmin); nc_max_min = max(nc_max_min, lncmin);
        if (lbd < c_best_dist) { c_best_dist = lbd; c_best_p = lbp; }
        if (lncmaxr > nc_max_real) { nc_max_real = lncmaxr; nc_best_p = lncbp; }
        c_5_seeds.insert(c_5_seeds.end(), lseeds.begin(), lseeds.end());
    }

    cout << "Confocal parabola 500k hist: ";
    for (int k = 0; k < 10; ++k) if (c_hist[k]) cout << k << ":" << c_hist[k] << " ";
    cout << " | max_min=" << c_max_min << " best_minDistR2@5=" << c_best_dist << "\n";
    cout << "Non-confocal parabola 300k hist: ";
    for (int k = 0; k < 10; ++k) if (nc_hist[k]) cout << k << ":" << nc_hist[k] << " ";
    cout << " | max_min=" << nc_max_min << " max_real=" << nc_max_real << "\n" << flush;

    // 2. Adversarial NM on CONFOCAL PARABOLAS trying to push 5 -> 7 real roots!
    cout << "\nAdversarial NM (1200 starts) dragging confocal parabola 6th & 7th roots to R^2...\n" << flush;
    double adv_best_d = 1e9;
    array<double, 4> adv_best_p{};
    int adv_max_real = 0, adv_max_min = 0;
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0x1122334455667788ULL ^ (uint64_t)(tid * 999983 + 3));
        uniform_real_distribution<double> U(0.0, 1.0);
        double lbd = 1e9; array<double,4> lbp{}; int lmr = 0, lmm = 0;

        #pragma omp for schedule(dynamic, 4)
        for (int run = 0; run < 1200; ++run) {
            bool copl = (run % 4 == 0);
            vector<double> x0(4);
            if (!c_5_seeds.empty() && run < (int)c_5_seeds.size()) {
                auto s = c_5_seeds[run];
                x0 = {s[0], s[1], copl ? 0.0 : s[2], s[3]};
            } else {
                x0 = {0.1 + 2.5*U(rng), TWO_PI*U(rng), copl ? 0.0 : PI*U(rng), TWO_PI*U(rng)};
            }
            auto obj = [&](const vector<double>& x) -> double {
                double q = max(1e-3, min(100.0, x[0]));
                double Om = x[1], inc = copl ? 0.0 : max(0.0, min(PI, x[2])), om = x[3];
                // Avoid coincidence q~1, inc~0, Om+om~0
                if (fabs(q - 1.0) + fabs(sin(inc)) + fabs(sin(0.5*(Om + om))) < 1e-3) return 100.0;
                ParabolaResult pr = solve_parabolas(q, Om, inc, om);
                if (!pr.converged || pr.deg < 9) return 50.0;
                if (pr.n_real >= 7) return -1e9 - pr.n_real;
                return pr.min_dist_r2 + 4.0 * max(0, 5 - pr.n_real);
            };
            vector<double> step = {0.15, 0.25, copl ? 1e-9 : 0.25, 0.25};
            auto [v1, xb1] = nelder_mead(x0, step, obj, 400);
            vector<double> step2 = {0.02, 0.04, copl ? 1e-9 : 0.04, 0.04};
            auto [v2, xb2] = nelder_mead(xb1, step2, obj, 300);
            double q = max(1e-3, min(100.0, xb2[0]));
            double Om = xb2[1], inc = copl ? 0.0 : max(0.0, min(PI, xb2[2])), om = xb2[3];
            if (fabs(q - 1.0) + fabs(sin(inc)) + fabs(sin(0.5*(Om + om))) < 1e-3) continue;
            ParabolaResult pr = solve_parabolas(q, Om, inc, om);
            if (!pr.converged) continue;
            lmr = max(lmr, pr.n_real); lmm = max(lmm, pr.n_min);
            if (pr.n_real >= 7) {
                lock_guard<mutex> lk(mtx);
                cout << "!!! SHOCK ADVERSARIAL CONFOCAL PARABOLA " << pr.n_real << " REAL ROOTS: q=" << setprecision(10) << q
                     << " Om=" << Om << " inc=" << inc << " om=" << om
                     << " (min=" << pr.n_min << ", sad=" << pr.n_sad << ", max=" << pr.n_max << ")\n" << flush;
            }
            if (pr.n_real >= 5 && pr.min_dist_r2 < lbd) { lbd = pr.min_dist_r2; lbp = {q, Om, inc, om}; }
        }
        lock_guard<mutex> lk(mtx);
        adv_max_real = max(adv_max_real, lmr); adv_max_min = max(adv_max_min, lmm);
        if (lbd < adv_best_d) { adv_best_d = lbd; adv_best_p = lbp; }
    }

    cout << "Adversarial Confocal Parabola Summary: max_real=" << adv_max_real
         << " max_min=" << adv_max_min << " best_minDistR2@5=" << setprecision(8) << adv_best_d << "\n";
    cout << "  Closest confocal parabola 5->7: q=" << adv_best_p[0] << " Om=" << adv_best_p[1]
         << " inc=" << adv_best_p[2] << " om=" << adv_best_p[3] << "\n";
    return 0;
}
