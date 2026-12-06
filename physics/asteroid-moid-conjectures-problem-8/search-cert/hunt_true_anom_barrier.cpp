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
constexpr long double PI_L = 3.141592653589793238462643383279502884L;
constexpr long double TWO_PI_L = 2.0L * PI_L;

struct Vec3L { long double x, y, z; };
inline long double dot(const Vec3L& a, const Vec3L& b) { return a.x*b.x + a.y*b.y + a.z*b.z; }

struct Params { double a2, e1, e2, Om, inc, om; };

struct GeomL {
    Vec3L a1, b1, a2, b2, w;
    long double e1, a2s, e2, K, beta1, beta2;
};

inline GeomL build_geom_L(const Params& p) {
    long double a2 = p.a2, e1 = p.e1, e2 = p.e2, Om = p.Om, inc = p.inc, om = p.om;
    long double b1s = sqrtl(max(1e-30L, 1.0L - e1*e1));
    long double b2s = a2 * sqrtl(max(1e-30L, 1.0L - e2*e2));
    long double cO = cosl(Om), sO = sinl(Om), ci = cosl(inc), si = sinl(inc), co = cosl(om), so = sinl(om);
    Vec3L P{cO*co - sO*so*ci, sO*co + cO*so*ci, so*si};
    Vec3L Q{-cO*so - sO*co*ci, -sO*so + cO*co*ci, co*si};
    Vec3L a1v{1.0L, 0.0L, 0.0L}, b1v{0.0L, b1s, 0.0L}, c1v{-e1, 0.0L, 0.0L};
    Vec3L a2v{a2*P.x, a2*P.y, a2*P.z}, b2v{b2s*Q.x, b2s*Q.y, b2s*Q.z}, c2v{-a2*e2*P.x, -a2*e2*P.y, -a2*e2*P.z};
    GeomL g;
    if (e2 > e1) {
        long double inv = 1.0L / a2;
        g.a1 = {a2v.x*inv, a2v.y*inv, a2v.z*inv}; g.b1 = {b2v.x*inv, b2v.y*inv, b2v.z*inv};
        g.a2 = {a1v.x*inv, a1v.y*inv, a1v.z*inv}; g.b2 = {b1v.x*inv, b1v.y*inv, b1v.z*inv};
        g.w  = {(c2v.x - c1v.x)*inv, (c2v.y - c1v.y)*inv, (c2v.z - c1v.z)*inv};
        g.e1 = e2; g.a2s = inv; g.e2 = e1; g.K = inv * inv * e1 * e1;
    } else {
        g.a1 = a1v; g.b1 = b1v; g.a2 = a2v; g.b2 = b2v;
        g.w  = {c1v.x - c2v.x, c1v.y - c2v.y, c1v.z - c2v.z};
        g.e1 = e1; g.a2s = a2; g.e2 = e2; g.K = a2 * a2 * e2 * e2;
    }
    g.beta1 = g.e1 / (1.0L + sqrtl(max(1e-30L, 1.0L - g.e1*g.e1)));
    g.beta2 = g.e2 / (1.0L + sqrtl(max(1e-30L, 1.0L - g.e2*g.e2)));
    return g;
}

struct DFT17L {
    long double cu[17], su[17], cr[9][17], ci[9][17];
    DFT17L() {
        for (int j = 0; j < 17; ++j) {
            long double th = TWO_PI_L * j / 17.0L;
            cu[j] = cosl(th); su[j] = sinl(th);
            for (int k = 0; k <= 8; ++k) {
                long double ang = TWO_PI_L * k * j / 17.0L;
                cr[k][j] = cosl(ang) / 17.0L; ci[k][j] = -sinl(ang) / 17.0L;
            }
        }
    }
};
static const DFT17L G_DFT;

inline long double phi_L(const GeomL& g, long double cu, long double su) {
    Vec3L r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
    Vec3L r1m{g.w.x + g.a1.x*cu + g.b1.x*su, g.w.y + g.a1.y*cu + g.b1.y*su, g.w.z + g.a1.z*cu + g.b1.z*su};
    long double A = -dot(g.a2, r1p), B = -dot(g.b2, r1p), C = dot(r1m, r1p);
    long double D = dot(r1m, g.b2), E = -dot(r1m, g.a2), K = g.K;
    long double R = A*A + B*B, V = A*E - B*D, C2 = C*C;
    return R*(C2*(D*D + E*E) - V*V) + 2.0L*K*C*(A*A*A*E + B*B*B*D - C2*(A*E + B*D)) + K*K*(C2*C2 - R*C2 + A*A*B*B);
}

struct TrueAnomRes {
    bool ok = false;
    double d12_f = 1e9, d13_f = 1e9, d15_f = 1e9;
    double d13_u = 1e9;
    double d13_tau_im = 1e9; // max(|Im tau1|, |Im tau2|)
    int n_real = 0;
};

TrueAnomRes eval_true_anom(const Params& p) {
    TrueAnomRes res;
    GeomL g = build_geom_L(p);
    long double vals[17];
    for (int j = 0; j < 17; ++j) vals[j] = phi_L(g, G_DFT.cu[j], G_DFT.su[j]);
    complex<long double> c[17]; long double maxc = 0.0L;
    for (int k = 0; k <= 8; ++k) {
        long double re = 0.0L, im = 0.0L;
        for (int j = 0; j < 17; ++j) { re += vals[j]*G_DFT.cr[k][j]; im += vals[j]*G_DFT.ci[k][j]; }
        c[8+k] = {re, im}; c[8-k] = {re, -im}; maxc = max(maxc, hypotl(re, im));
    }
    if (maxc == 0.0L || abs(c[16]) < 1e-24L * maxc) return res;
    complex<long double> inv = 1.0L / c[16];
    for (int m = 0; m <= 16; ++m) c[m] *= inv;
    complex<long double> z[16];
    for (int i = 0; i < 16; ++i) {
        long double rad = (i % 2 == 0) ? 0.93L : 1.07L, ang = TWO_PI_L * (i + 0.137L) / 16.0L;
        z[i] = {rad * cosl(ang), rad * sinl(ang)};
    }
    bool conv = false;
    for (int it = 0; it < 140; ++it) {
        long double md = 0.0L;
        for (int i = 0; i < 16; ++i) {
            complex<long double> zi = z[i];
            if (norm(zi) <= 1.0L) {
                complex<long double> pv = c[16], dpv = 0.0L;
                for (int m = 15; m >= 0; --m) { dpv = dpv*zi + pv; pv = pv*zi + c[m]; }
                if (abs(pv) < 1e-18L) continue;
                complex<long double> w = pv / dpv, s = 0.0L;
                for (int j = 0; j < 16; ++j) if (j != i) s += 1.0L / (zi - z[j]);
                complex<long double> dz = w / (1.0L - w*s);
                if (abs(dz) > 0.8L) dz *= 0.8L / abs(dz);
                z[i] -= dz; md = max(md, abs(dz));
            } else {
                complex<long double> u = 1.0L / zi, q = c[0], dq = 0.0L;
                for (int m = 1; m <= 16; ++m) { dq = dq*u + q; q = q*u + c[m]; }
                if (abs(q) < 1e-18L) continue;
                complex<long double> w = zi / (16.0L - u*(dq/q)), s = 0.0L;
                for (int j = 0; j < 16; ++j) if (j != i) s += 1.0L / (zi - z[j]);
                complex<long double> dz = w / (1.0L - w*s);
                long double rel = abs(dz) / max(1.0L, abs(zi));
                if (rel > 0.5L) dz *= 0.5L / rel;
                z[i] -= dz; md = max(md, rel);
            }
        }
        if (md < 1e-15L) { conv = true; break; }
    }
    if (!conv) return res;

    array<double, 16> df, du, dtau;
    for (int i = 0; i < 16; ++i) {
        complex<long double> zi = z[i];
        long double az = abs(zi);
        long double im_u = (az > 1e-18L && az < 1e18L) ? fabsl(logl(az)) : 50.0L;

        // Blaschke map to true anomaly zeta1 = (z1 - beta1) / (1 - beta1 z1)
        complex<long double> num1 = zi - g.beta1, den1 = 1.0L - g.beta1 * zi;
        long double im_f1 = 50.0L;
        long double im_tau1 = 50.0L;
        if (abs(den1) > 1e-18L && abs(num1) > 1e-18L) {
            complex<long double> zf1 = num1 / den1;
            long double azf1 = abs(zf1);
            im_f1 = (azf1 > 1e-18L && azf1 < 1e18L) ? fabsl(logl(azf1)) : 50.0L;
            if (abs(zf1 + 1.0L) > 1e-15L) {
                complex<long double> tau1 = complex<long double>(0.0L, -1.0L) * (zf1 - 1.0L) / (zf1 + 1.0L);
                im_tau1 = fabsl(tau1.imag());
            }
        }

        // Recover w = e^{iv} and Blaschke map to zeta2 = e^{if2}
        complex<long double> invz = 1.0L / zi;
        complex<long double> cu = 0.5L*(zi + invz), su = complex<long double>(0.0L, -0.5L)*(zi - invz);
        complex<long double> r1px = -g.a1.x*su+g.b1.x*cu, r1py = -g.a1.y*su+g.b1.y*cu, r1pz = -g.a1.z*su+g.b1.z*cu;
        complex<long double> r1mx = g.w.x+g.a1.x*cu+g.b1.x*su, r1my = g.w.y+g.a1.y*cu+g.b1.y*su, r1mz = g.w.z+g.a1.z*cu+g.b1.z*su;
        complex<long double> A = -(g.a2.x*r1px+g.a2.y*r1py+g.a2.z*r1pz);
        complex<long double> B = -(g.b2.x*r1px+g.b2.y*r1py+g.b2.z*r1pz);
        complex<long double> C = r1mx*r1px+r1my*r1py+r1mz*r1pz;
        complex<long double> D = r1mx*g.b2.x+r1my*g.b2.y+r1mz*g.b2.z;
        complex<long double> E = -(r1mx*g.a2.x+r1my*g.a2.y+r1mz*g.a2.z);
        complex<long double> R = A*A + B*B;
        long double im_v = 50.0L, im_f2 = 50.0L, im_tau2 = 50.0L;
        if (abs(R) > 1e-18L) {
            complex<long double> U = A*D+B*E, V = A*E-B*D;
            complex<long double> M = -R*C*U + g.K*A*B*(2.0L*C*C - R);
            complex<long double> N = R*V + g.K*C*(B*B - A*A);
            complex<long double> s;
            if (abs(N) > 1e-18L*(abs(M)+abs(R)+1e-18L)) s = -M / N;
            else {
                complex<long double> sd = sqrt(R - C*C);
                complex<long double> X1 = (-A*C-B*sd)/R, Y1 = (-B*C+A*sd)/R;
                complex<long double> X2 = (-A*C+B*sd)/R, Y2 = (-B*C-A*sd)/R;
                s = (abs(D*X1+E*Y1+g.K*X1*Y1) <= abs(D*X2+E*Y2+g.K*X2*Y2)) ? sd : -sd;
            }
            complex<long double> X = (-A*C-B*s)/R, Y = (-B*C+A*s)/R;
            complex<long double> wi = X + complex<long double>(0.0L, 1.0L)*Y;
            long double aw = abs(wi);
            im_v = (aw > 1e-18L && aw < 1e18L) ? fabsl(logl(aw)) : 50.0L;
            complex<long double> num2 = wi - g.beta2, den2 = 1.0L - g.beta2 * wi;
            if (abs(den2) > 1e-18L && abs(num2) > 1e-18L) {
                complex<long double> zf2 = num2 / den2;
                long double azf2 = abs(zf2);
                im_f2 = (azf2 > 1e-18L && azf2 < 1e18L) ? fabsl(logl(azf2)) : 50.0L;
                if (abs(zf2 + 1.0L) > 1e-15L) {
                    complex<long double> tau2 = complex<long double>(0.0L, -1.0L) * (zf2 - 1.0L) / (zf2 + 1.0L);
                    im_tau2 = fabsl(tau2.imag());
                }
            }
        }
        du[i] = (double)max(im_u, im_v);
        df[i] = (double)max(im_f1, im_f2);
        dtau[i] = (double)max(im_tau1, im_tau2);
        if (df[i] < 1e-5) res.n_real++;
    }
    sort(du.begin(), du.end()); sort(df.begin(), df.end()); sort(dtau.begin(), dtau.end());
    res.ok = true;
    res.d12_f = df[11]; res.d13_f = df[12]; res.d15_f = df[14];
    res.d13_u = du[12]; res.d13_tau_im = dtau[12];
    return res;
}

int main() {
    cout << "=== GLOBAL 6D TRUE-ANOMALY BARRIER: inf d_13^(f) = inf max(|Im f1|, |Im f2|) ===\n" << flush;

    // 1. Slice scan across e from 0.1 to 0.9999
    vector<pair<double,double>> slices = {
        {0.1, 0.1}, {0.3, 0.3}, {0.5, 0.5}, {0.7, 0.7}, {0.8, 0.8},
        {0.9, 0.9}, {0.95, 0.95}, {0.99, 0.99}, {0.999, 0.999}, {0.9999, 0.9999},
        {0.3, 0.95}, {0.5, 0.99}
    };
    for (auto [e1, e2] : slices) {
        const int POP = 90, GENS = 130;
        vector<vector<double>> pop(POP); vector<double> fit(POP);
        mt19937_64 rng0(0x20261204ULL + (uint64_t)(e1*1e5 + e2*1e3));
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = 0; i < POP; ++i)
            pop[i] = {0.01 + 0.99*U(rng0), TWO_PI*U(rng0), PI*U(rng0), TWO_PI*U(rng0)};
        auto ev = [&](const vector<double>& x) -> double {
            double a2 = max(1e-3, min(1.0, x[0])), Om = x[1], inc = max(0.0, min(PI, x[2])), om = x[3];
            if (fabs(a2-1.0)+fabs(e1-e2)+fabs(sin(inc))+fabs(sin(0.5*(Om+om))) < 5e-3) return 100.0;
            auto r = eval_true_anom({a2, e1, e2, Om, inc, om});
            return r.ok ? r.d13_f : 50.0;
        };
        #pragma omp parallel for schedule(dynamic, 2)
        for (int i = 0; i < POP; ++i) fit[i] = ev(pop[i]);
        for (int gen = 0; gen < GENS; ++gen) {
            auto np = pop; auto nf = fit;
            int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
            #pragma omp parallel for schedule(dynamic, 2)
            for (int i = 0; i < POP; ++i) {
                mt19937_64 rng(0x77771111ULL ^ ((uint64_t)gen*7919 + i*1009));
                uniform_int_distribution<int> Ri(0, POP-1); uniform_real_distribution<double> U2(0.0, 1.0);
                int a,b,c; do{a=Ri(rng);}while(a==i); do{b=Ri(rng);}while(b==i||b==a); do{c=Ri(rng);}while(c==i||c==a||c==b);
                double F = 0.4 + 0.5*U2(rng); auto cand = pop[i]; int jr = Ri(rng)%4;
                for (int d=0;d<4;++d) if (d==jr || U2(rng)<0.8) cand[d] = (gen%2==0) ? pop[bi][d]+F*(pop[a][d]-pop[b][d]) : pop[a][d]+F*(pop[b][d]-pop[c][d]);
                double fc = ev(cand); if (fc < fit[i]) { np[i]=cand; nf[i]=fc; }
            }
            pop = np; fit = nf;
        }
        int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
        Params pb{max(1e-3,min(1.0,pop[bi][0])), e1, e2, pop[bi][1], max(0.0,min(PI,pop[bi][2])), pop[bi][3]};
        auto rb = eval_true_anom(pb);
        cout << fixed << setprecision(5)
             << "  e=(" << e1 << "," << e2 << ") | inf d13^(f)=" << rb.d13_f
             << " (tanh=" << tanh(rb.d13_f) << ", d12_f=" << rb.d12_f << ", d15_f=" << rb.d15_f
             << ", d13_tauIm=" << rb.d13_tau_im << ") | a2=" << pb.a2 << " inc=" << pb.inc << "\n" << flush;
    }

    // 2. Full UNCONSTRAINED 6D DE over ALL (a2, e1, e2, Om, inc, om)!
    cout << "\n=== FULL 6D GLOBAL DE MINIMIZING d_13^(f) (AND SEPARATELY CONSTRAINED TO 12 REAL ROOTS) ===\n" << flush;
    for (int constrained : {0, 1}) {
        const int POP = 144, GENS = 220;
        vector<vector<double>> pop(POP); vector<double> fit(POP);
        mt19937_64 rng0(0xAAAABBBBCCCCULL + constrained * 777);
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = 0; i < POP; ++i) {
            double e1 = (i%3==0) ? (1.0 - pow(10.0, -1.0-3.0*U(rng0))) : (0.05 + 0.94*U(rng0));
            double e2 = (i%3==0) ? (1.0 - pow(10.0, -1.0-3.0*U(rng0))) : (0.05 + 0.94*U(rng0));
            pop[i] = {0.02 + 0.98*U(rng0), e1, e2, TWO_PI*U(rng0), PI*U(rng0), TWO_PI*U(rng0)};
        }
        auto ev6 = [&](const vector<double>& x) -> double {
            Params p{max(1e-3,min(1.0,x[0])), max(1e-3,min(0.9999,x[1])), max(1e-3,min(0.9999,x[2])), x[3], max(0.0,min(PI,x[4])), x[5]};
            if (fabs(p.a2-1.0)+fabs(p.e1-p.e2)+fabs(sin(p.inc))+fabs(sin(0.5*(p.Om+p.om))) < 5e-3) return 100.0;
            auto r = eval_true_anom(p);
            if (!r.ok) return 50.0;
            if (constrained) return r.d13_f + 3.0 * max(0, 12 - r.n_real);
            return r.d13_f;
        };
        #pragma omp parallel for schedule(dynamic, 2)
        for (int i = 0; i < POP; ++i) fit[i] = ev6(pop[i]);
        for (int gen = 0; gen < GENS; ++gen) {
            auto np = pop; auto nf = fit;
            int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
            #pragma omp parallel for schedule(dynamic, 2)
            for (int i = 0; i < POP; ++i) {
                mt19937_64 rng(0x99887766ULL ^ ((uint64_t)gen*7919 + i*3571 + constrained));
                uniform_int_distribution<int> Ri(0, POP-1); uniform_real_distribution<double> U2(0.0, 1.0);
                int a,b,c; do{a=Ri(rng);}while(a==i); do{b=Ri(rng);}while(b==i||b==a); do{c=Ri(rng);}while(c==i||c==a||c==b);
                double F = 0.4 + 0.5*U2(rng); auto cand = pop[i]; int jr = Ri(rng)%6;
                for (int d=0;d<6;++d) if (d==jr || U2(rng)<0.8) cand[d] = (gen%2==0) ? pop[bi][d]+F*(pop[a][d]-pop[b][d]) : pop[a][d]+F*(pop[b][d]-pop[c][d]);
                double fc = ev6(cand); if (fc < fit[i]) { np[i]=cand; nf[i]=fc; }
            }
            pop = np; fit = nf;
        }
        int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
        Params pb{max(1e-3,min(1.0,pop[bi][0])), max(1e-3,min(0.9999,pop[bi][1])), max(1e-3,min(0.9999,pop[bi][2])), pop[bi][3], max(0.0,min(PI,pop[bi][4])), pop[bi][5]};
        auto rb = eval_true_anom(pb);
        cout << (constrained ? "  CONSTRAINED (12 real): " : "  UNCONSTRAINED 6D:      ")
             << "inf d13^(f)=" << fixed << setprecision(6) << rb.d13_f
             << " (tanh=" << tanh(rb.d13_f) << ", d13_tauIm=" << rb.d13_tau_im
             << ", n_real=" << rb.n_real << ", d12_f=" << rb.d12_f << ", d15_f=" << rb.d15_f << ")\n";
        cout << "    at a2=" << pb.a2 << " e1=" << pb.e1 << " e2=" << pb.e2
             << " Om=" << fmod(pb.Om+100*TWO_PI,TWO_PI) << " inc=" << pb.inc << " om=" << fmod(pb.om+100*TWO_PI,TWO_PI) << "\n" << flush;
    }
    return 0;
}
