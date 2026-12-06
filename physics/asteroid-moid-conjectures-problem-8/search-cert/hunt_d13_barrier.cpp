#include <algorithm>
#include <array>
#include <chrono>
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
constexpr long double TWO_PI_L = 2.0L * 3.141592653589793238462643383279502884L;

struct Vec3 { double x, y, z; };
inline double dot(const Vec3& a, const Vec3& b) { return a.x*b.x + a.y*b.y + a.z*b.z; }

struct Params { double a2, e1, e2, Om, inc, om; };

struct EllipseGeom {
    Vec3 a1, b1, a2, b2, w;
    double e1, a2s, e2, K;
    bool swapped;
};

inline EllipseGeom build_geom(const Params& p) {
    double b1s = sqrt(max(1e-18, 1.0 - p.e1*p.e1));
    double b2s = p.a2 * sqrt(max(1e-18, 1.0 - p.e2*p.e2));
    double cO = cos(p.Om), sO = sin(p.Om), ci = cos(p.inc), si = sin(p.inc), co = cos(p.om), so = sin(p.om);
    Vec3 P{cO*co - sO*so*ci, sO*co + cO*so*ci, so*si};
    Vec3 Q{-cO*so - sO*co*ci, -sO*so + cO*co*ci, co*si};
    Vec3 a1v{1.0, 0.0, 0.0}, b1v{0.0, b1s, 0.0}, c1v{-p.e1, 0.0, 0.0};
    Vec3 a2v{p.a2*P.x, p.a2*P.y, p.a2*P.z}, b2v{b2s*Q.x, b2s*Q.y, b2s*Q.z};
    Vec3 c2v{-p.a2*p.e2*P.x, -p.a2*p.e2*P.y, -p.a2*p.e2*P.z};
    EllipseGeom g;
    if (p.e2 > p.e1) {
        g.swapped = true; double inv = 1.0 / p.a2;
        g.a1 = {a2v.x*inv, a2v.y*inv, a2v.z*inv}; g.b1 = {b2v.x*inv, b2v.y*inv, b2v.z*inv};
        g.a2 = {a1v.x*inv, a1v.y*inv, a1v.z*inv}; g.b2 = {b1v.x*inv, b1v.y*inv, b1v.z*inv};
        g.w  = {(c2v.x - c1v.x)*inv, (c2v.y - c1v.y)*inv, (c2v.z - c1v.z)*inv};
        g.e1 = p.e2; g.a2s = inv; g.e2 = p.e1; g.K = inv * inv * p.e1 * p.e1;
    } else {
        g.swapped = false;
        g.a1 = a1v; g.b1 = b1v; g.a2 = a2v; g.b2 = b2v;
        g.w  = {c1v.x - c2v.x, c1v.y - c2v.y, c1v.z - c2v.z};
        g.e1 = p.e1; g.a2s = p.a2; g.e2 = p.e2; g.K = p.a2 * p.a2 * p.e2 * p.e2;
    }
    return g;
}

struct DFT17 {
    double cu[17], su[17], cr[9][17], ci[9][17];
    DFT17() {
        for (int j = 0; j < 17; ++j) {
            long double th = TWO_PI_L * j / 17.0L;
            cu[j] = (double)cosl(th); su[j] = (double)sinl(th);
            for (int k = 0; k <= 8; ++k) {
                long double ang = TWO_PI_L * k * j / 17.0L;
                cr[k][j] = (double)(cosl(ang) / 17.0L);
                ci[k][j] = (double)(-sinl(ang) / 17.0L);
            }
        }
    }
};
static const DFT17 G_DFT;

inline double phi_at(const EllipseGeom& g, double cu, double su) {
    Vec3 r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
    Vec3 r1m{g.w.x + g.a1.x*cu + g.b1.x*su, g.w.y + g.a1.y*cu + g.b1.y*su, g.w.z + g.a1.z*cu + g.b1.z*su};
    double A = -dot(g.a2, r1p), B = -dot(g.b2, r1p), C = dot(r1m, r1p);
    double D = dot(r1m, g.b2), E = -dot(r1m, g.a2), K = g.K;
    double R = A*A + B*B, V = A*E - B*D, C2 = C*C;
    return R*(C2*(D*D + E*E) - V*V) + 2.0*K*C*(A*A*A*E + B*B*B*D - C2*(A*E + B*D)) + K*K*(C2*C2 - R*C2 + A*A*B*B);
}

struct Root16 {
    double dist_t2, im_u, im_v;
    complex<double> r1n, r2n;
};

struct D13Result {
    bool ok = false;
    double d12 = 1e9, d13 = 1e9, d15 = 1e9;
    array<Root16, 16> r;
};

D13Result eval_d13(const Params& p) {
    D13Result res;
    EllipseGeom g = build_geom(p);
    double vals[17];
    for (int j = 0; j < 17; ++j) vals[j] = phi_at(g, G_DFT.cu[j], G_DFT.su[j]);
    complex<double> c[17]; double maxc = 0.0;
    for (int k = 0; k <= 8; ++k) {
        double re = 0.0, im = 0.0;
        for (int j = 0; j < 17; ++j) { re += vals[j]*G_DFT.cr[k][j]; im += vals[j]*G_DFT.ci[k][j]; }
        c[8+k] = {re, im}; c[8-k] = {re, -im}; maxc = max(maxc, hypot(re, im));
    }
    if (maxc == 0.0 || abs(c[16]) < 1e-11 * maxc) return res;
    complex<double> inv = 1.0 / c[16];
    for (int m = 0; m <= 16; ++m) c[m] *= inv;

    complex<double> z[16];
    for (int i = 0; i < 16; ++i) {
        double rad = (i % 2 == 0) ? 0.93 : 1.07, ang = TWO_PI * (i + 0.137) / 16.0;
        z[i] = {rad * cos(ang), rad * sin(ang)};
    }
    bool conv = false;
    for (int it = 0; it < 100; ++it) {
        double md = 0.0;
        for (int i = 0; i < 16; ++i) {
            complex<double> zi = z[i];
            if (norm(zi) <= 1.0) {
                complex<double> pv = c[16], dpv = 0.0;
                for (int m = 15; m >= 0; --m) { dpv = dpv*zi + pv; pv = pv*zi + c[m]; }
                if (abs(pv) < 1e-15) continue;
                complex<double> w = pv / dpv, s = 0.0;
                for (int j = 0; j < 16; ++j) if (j != i) s += 1.0 / (zi - z[j]);
                complex<double> dz = w / (1.0 - w*s);
                if (abs(dz) > 0.8) dz *= 0.8 / abs(dz);
                z[i] -= dz; md = max(md, abs(dz));
            } else {
                complex<double> u = 1.0 / zi, q = c[0], dq = 0.0;
                for (int m = 1; m <= 16; ++m) { dq = dq*u + q; q = q*u + c[m]; }
                if (abs(q) < 1e-15) continue;
                complex<double> w = zi / (16.0 - u*(dq/q)), s = 0.0;
                for (int j = 0; j < 16; ++j) if (j != i) s += 1.0 / (zi - z[j]);
                complex<double> dz = w / (1.0 - w*s);
                double rel = abs(dz) / max(1.0, abs(zi));
                if (rel > 0.5) dz *= 0.5 / rel;
                z[i] -= dz; md = max(md, rel);
            }
        }
        if (md < 1e-12) { conv = true; break; }
    }
    if (!conv) return res;

    for (int i = 0; i < 16; ++i) {
        complex<double> zi = z[i];
        double az = abs(zi);
        double im_u = (az > 1e-15 && az < 1e15) ? fabs(log(az)) : 50.0;
        complex<double> invz = 1.0 / zi;
        complex<double> cu = 0.5*(zi + invz), su = complex<double>(0.0, -0.5)*(zi - invz);
        complex<double> r1px = -g.a1.x*su + g.b1.x*cu, r1py = -g.a1.y*su + g.b1.y*cu, r1pz = -g.a1.z*su + g.b1.z*cu;
        complex<double> r1mx = g.w.x + g.a1.x*cu + g.b1.x*su, r1my = g.w.y + g.a1.y*cu + g.b1.y*su, r1mz = g.w.z + g.a1.z*cu + g.b1.z*su;
        complex<double> A = -(g.a2.x*r1px + g.a2.y*r1py + g.a2.z*r1pz);
        complex<double> B = -(g.b2.x*r1px + g.b2.y*r1py + g.b2.z*r1pz);
        complex<double> C = r1mx*r1px + r1my*r1py + r1mz*r1pz;
        complex<double> D = r1mx*g.b2.x + r1my*g.b2.y + r1mz*g.b2.z;
        complex<double> E = -(r1mx*g.a2.x + r1my*g.a2.y + r1mz*g.a2.z);
        complex<double> R = A*A + B*B;
        double im_v = 50.0;
        complex<double> r2n = -100.0;
        if (abs(R) > 1e-14) {
            complex<double> U = A*D + B*E, V = A*E - B*D;
            complex<double> M = -R*C*U + g.K*A*B*(2.0*C*C - R);
            complex<double> N = R*V + g.K*C*(B*B - A*A);
            complex<double> s;
            if (abs(N) > 1e-14*(abs(M)+abs(R)+1e-14)) s = -M / N;
            else {
                complex<double> sd = sqrt(R - C*C);
                complex<double> X1 = (-A*C - B*sd)/R, Y1 = (-B*C + A*sd)/R;
                complex<double> X2 = (-A*C + B*sd)/R, Y2 = (-B*C - A*sd)/R;
                s = (abs(D*X1 + E*Y1 + g.K*X1*Y1) <= abs(D*X2 + E*Y2 + g.K*X2*Y2)) ? sd : -sd;
            }
            complex<double> X = (-A*C - B*s)/R, Y = (-B*C + A*s)/R;
            complex<double> w = X + complex<double>(0.0, 1.0)*Y;
            double aw = abs(w);
            im_v = (aw > 1e-15 && aw < 1e15) ? fabs(log(aw)) : 50.0;
            r2n = 1.0 - g.e2 * X;
        }
        res.r[i] = {max(im_u, im_v), im_u, im_v, 1.0 - g.e1 * cu, r2n};
    }
    sort(res.r.begin(), res.r.end(), [](const Root16& a, const Root16& b){ return a.dist_t2 < b.dist_t2; });
    res.ok = true;
    res.d12 = res.r[11].dist_t2;
    res.d13 = res.r[12].dist_t2;
    res.d15 = res.r[14].dist_t2;
    return res;
}

template <typename ObjFn>
pair<double, vector<double>> nelder_mead(vector<double> x0, const vector<double>& step, ObjFn obj, int max_iter = 350) {
    int n = (int)x0.size();
    vector<vector<double>> sim(n + 1, x0);
    vector<double> f(n + 1);
    f[0] = obj(sim[0]);
    for (int i = 0; i < n; ++i) { sim[i+1][i] += step[i]; f[i+1] = obj(sim[i+1]); }
    vector<int> idx(n + 1); iota(idx.begin(), idx.end(), 0);
    for (int it = 0; it < max_iter; ++it) {
        sort(idx.begin(), idx.end(), [&](int a, int b) { return f[a] < f[b]; });
        int best = idx[0], worst = idx[n], sec = idx[n-1];
        if (fabs(f[worst] - f[best]) < 1e-12) break;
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
    cout << "=== GLOBAL LOWER BOUND ON d_13(e1, e2) = 13th SORTED T^2 ROOT DISTANCE (DE + NM) ===\n" << flush;
    vector<pair<double, double>> slices = {
        {0.3, 0.3},
        {0.5, 0.5},
        {0.7, 0.7},
        {0.8, 0.8},
        {0.9, 0.9},
        {0.95, 0.95},
        {0.5, 0.9},
        {0.3, 0.8},
        {0.6, 0.85}
    };

    for (auto [e1, e2] : slices) {
        const int POP = 108, GENS = 180;
        vector<vector<double>> pop(POP);
        vector<double> fit(POP);
        mt19937_64 rng0(0x12345678ULL + (uint64_t)(e1*10000 + e2*100));
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = 0; i < POP; ++i) {
            pop[i] = {0.02 + 0.98*U(rng0), TWO_PI*U(rng0), PI*U(rng0), TWO_PI*U(rng0)};
        }
        auto eval_slice = [&](const vector<double>& x) -> double {
            double a2 = max(1e-3, min(1.0, x[0]));
            double Om = x[1], inc = max(0.0, min(PI, x[2])), om = x[3];
            // Avoid ellipse coincidence when e1==e2
            double dc = fabs(a2 - 1.0) + fabs(e1 - e2) + fabs(sin(inc)) + fabs(sin(0.5*(Om + om)));
            if (dc < 5e-3) return 100.0;
            D13Result r = eval_d13({a2, e1, e2, Om, inc, om});
            if (!r.ok) return 50.0;
            return r.d13;
        };
        #pragma omp parallel for schedule(dynamic, 2)
        for (int i = 0; i < POP; ++i) fit[i] = eval_slice(pop[i]);

        for (int gen = 0; gen < GENS; ++gen) {
            vector<vector<double>> np = pop;
            vector<double> nf = fit;
            int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
            #pragma omp parallel for schedule(dynamic, 2)
            for (int i = 0; i < POP; ++i) {
                mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ ((uint64_t)gen*9973 + i*3571 + (uint64_t)(e1*1e5)));
                uniform_int_distribution<int> Ri(0, POP-1);
                uniform_real_distribution<double> U2(0.0, 1.0);
                int a, b, c;
                do { a = Ri(rng); } while (a == i);
                do { b = Ri(rng); } while (b == i || b == a);
                do { c = Ri(rng); } while (c == i || c == a || c == b);
                double F = 0.4 + 0.5*U2(rng);
                vector<double> cand = pop[i];
                int jr = Ri(rng) % 4;
                for (int d = 0; d < 4; ++d) {
                    if (d == jr || U2(rng) < 0.8) {
                        if (gen % 2 == 0) cand[d] = pop[bi][d] + F*(pop[a][d] - pop[b][d]);
                        else cand[d] = pop[a][d] + F*(pop[b][d] - pop[c][d]);
                    }
                }
                double fc = eval_slice(cand);
                if (fc < fit[i]) { np[i] = cand; nf[i] = fc; }
            }
            pop = np; fit = nf;
        }
        // Polish top 18 with NM
        vector<int> ord(POP); iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b){ return fit[a] < fit[b]; });
        double best_d13 = 1e9; vector<double> best_x;
        mutex mtx;
        #pragma omp parallel for schedule(dynamic, 1)
        for (int k = 0; k < 18; ++k) {
            auto [v, xb] = nelder_mead(pop[ord[k]], {0.03, 0.08, 0.08, 0.08}, eval_slice, 350);
            lock_guard<mutex> lk(mtx);
            if (v < best_d13) { best_d13 = v; best_x = xb; }
        }
        Params pb{max(1e-3, min(1.0, best_x[0])), e1, e2, best_x[1], max(0.0, min(PI, best_x[2])), best_x[3]};
        D13Result dr = eval_d13(pb);
        double ac1 = acosh(1.0/e1), ac2 = acosh(1.0/e2);
        cout << fixed << setprecision(5)
             << "e=(" << e1 << "," << e2 << ") acosh(1/e)=(" << ac1 << "," << ac2 << ") | "
             << "inf d13 = " << best_d13 << " (d12=" << dr.d12 << ", d15=" << dr.d15 << ") | "
             << "at a2=" << pb.a2 << " inc=" << pb.inc << " Om=" << fmod(pb.Om+100*TWO_PI, TWO_PI)
             << " om=" << fmod(pb.om+100*TWO_PI, TWO_PI) << "\n";
        cout << "    r[12]: dist=" << dr.r[12].dist_t2 << " (im_u=" << dr.r[12].im_u << ", im_v=" << dr.r[12].im_v << ")"
             << " r1n=(" << dr.r[12].r1n.real() << "," << dr.r[12].r1n.imag() << ")"
             << " r2n=(" << dr.r[12].r2n.real() << "," << dr.r[12].r2n.imag() << ")\n" << flush;
    }
    return 0;
}
