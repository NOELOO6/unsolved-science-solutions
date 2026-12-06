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
    long double e1, a2s, e2, K;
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

struct StatPt { double u, v, lam1, lam2; int idx; };

inline bool refine_L(const GeomL& g, long double u, long double v, StatPt& out) {
    for (int it = 0; it < 26; ++it) {
        long double cu = cosl(u), su = sinl(u), cv = cosl(v), sv = sinl(v);
        Vec3L r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
        Vec3L r1pp{-g.a1.x*cu - g.b1.x*su, -g.a1.y*cu - g.b1.y*su, -g.a1.z*cu - g.b1.z*su};
        Vec3L r2p{-g.a2.x*sv + g.b2.x*cv, -g.a2.y*sv + g.b2.y*cv, -g.a2.z*sv + g.b2.z*cv};
        Vec3L r2pp{-g.a2.x*cv - g.b2.x*sv, -g.a2.y*cv - g.b2.y*sv, -g.a2.z*cv - g.b2.z*sv};
        Vec3L diff{g.w.x+g.a1.x*cu+g.b1.x*su-g.a2.x*cv-g.b2.x*sv, g.w.y+g.a1.y*cu+g.b1.y*su-g.a2.y*cv-g.b2.y*sv, g.w.z+g.a1.z*cu+g.b1.z*su-g.a2.z*cv-g.b2.z*sv};
        long double f1 = dot(diff, r1p), f2 = -dot(diff, r2p);
        long double n1 = sqrtl(dot(r1p,r1p)), n2 = sqrtl(dot(r2p,r2p)), nd = sqrtl(dot(diff,diff));
        long double rn = fabsl(f1)/max(1e-14L, n1*max(1e-7L, nd)) + fabsl(f2)/max(1e-14L, n2*max(1e-7L, nd));
        long double huu = dot(r1p,r1p)+dot(diff,r1pp), hvv = dot(r2p,r2p)-dot(diff,r2pp), huv = -dot(r1p,r2p);
        long double det = huu*hvv - huv*huv;
        if (rn < 1e-13L && it >= 1) {
            long double tr = huu+hvv, disc = sqrtl(max(0.0L, (huu-hvv)*(huu-hvv)+4.0L*huv*huv));
            long double l1 = 0.5L*(tr-disc), l2 = 0.5L*(tr+disc), sc = max(1e-14L, max(fabsl(l1), fabsl(l2)));
            out.u = (double)atan2l(sinl(u), cosl(u)); out.v = (double)atan2l(sinl(v), cosl(v));
            out.lam1 = (double)l1; out.lam2 = (double)l2;
            if (l1 > 1e-10L*sc) out.idx = 0; else if (l2 < -1e-10L*sc) out.idx = 2;
            else if (l1 < -1e-10L*sc && l2 > 1e-10L*sc) out.idx = 1; else out.idx = -1;
            return true;
        }
        if (fabsl(det) < 1e-28L) break;
        long double du = -(hvv*f1 - huv*f2)/det, dv = -(-huv*f1 + huu*f2)/det;
        long double st = hypotl(du, dv); if (st > 0.3L) { du *= 0.3L/st; dv *= 0.3L/st; }
        u += du; v += dv;
    }
    return false;
}

struct FullRes {
    bool ok = false, morse = false;
    int n_stat = 0, n_min = 0, n_sad = 0, n_max = 0;
    double d12 = 1e9, d13 = 1e9, min_sad_lam2 = 1e9; // closest-to-zero positive eigenvalue of a saddle (push to 0+ -> 4th max!)
};

FullRes solve_L(const Params& p, bool classify = true) {
    FullRes res;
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
    res.ok = true;

    array<double, 16> dists;
    vector<long double> real_u;
    for (int i = 0; i < 16; ++i) {
        complex<long double> zi = z[i];
        long double az = abs(zi);
        long double iu = (az > 1e-18L && az < 1e18L) ? fabsl(logl(az)) : 50.0L;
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
        long double iv = 50.0L;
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
            long double aw = abs(X + complex<long double>(0.0L, 1.0L)*Y);
            iv = (aw > 1e-18L && aw < 1e18L) ? fabsl(logl(aw)) : 50.0L;
        }
        dists[i] = (double)max(iu, iv);
        if (dists[i] < 1e-6) real_u.push_back(arg(zi));
    }
    sort(dists.begin(), dists.end());
    res.d12 = dists[11]; res.d13 = dists[12];
    if (!classify) return res;

    vector<StatPt> pts;
    for (long double u0 : real_u) {
        long double cu = cosl(u0), su = sinl(u0);
        Vec3L r1p{-g.a1.x*su+g.b1.x*cu, -g.a1.y*su+g.b1.y*cu, -g.a1.z*su+g.b1.z*cu};
        Vec3L r1m{g.w.x+g.a1.x*cu+g.b1.x*su, g.w.y+g.a1.y*cu+g.b1.y*su, g.w.z+g.a1.z*cu+g.b1.z*su};
        long double A = -dot(g.a2, r1p), B = -dot(g.b2, r1p), C = dot(r1m, r1p), R = A*A+B*B;
        vector<long double> vc;
        if (R > 1e-16L) {
            long double disc = R - C*C;
            if (disc >= -1e-6L*R) {
                long double sd = sqrtl(max(0.0L, disc));
                vc.push_back(atan2l((-B*C+A*sd)/R, (-A*C-B*sd)/R));
                vc.push_back(atan2l((-B*C-A*sd)/R, (-A*C+B*sd)/R));
            }
        } else for (int k = 0; k < 8; ++k) vc.push_back(TWO_PI_L*k/8.0L);
        for (long double v0 : vc) {
            StatPt sp;
            if (refine_L(g, u0, v0, sp)) {
                bool dup = false;
                for (const auto& q : pts) {
                    if (hypot(atan2(sin(q.u-sp.u),cos(q.u-sp.u)), atan2(sin(q.v-sp.v),cos(q.v-sp.v))) < 1e-5) { dup = true; break; }
                }
                if (!dup) pts.push_back(sp);
            }
        }
    }
    res.n_stat = (int)pts.size();
    int ndeg = 0;
    for (const auto& sp : pts) {
        if (sp.idx == 0) res.n_min++;
        else if (sp.idx == 1) { res.n_sad++; res.min_sad_lam2 = min(res.min_sad_lam2, sp.lam2); }
        else if (sp.idx == 2) res.n_max++;
        else ndeg++;
    }
    res.morse = (ndeg == 0 && (res.n_min - res.n_sad + res.n_max == 0));
    return res;
}

int main() {
    mutex mtx;
    cout << "=== 1. EXTREME (e1, e2, a2) SLICES FOR inf d_13 (80-bit long double DE) ===\n" << flush;
    struct Slice { double e1, e2, a2_lo, a2_hi; const char* name; };
    vector<Slice> slices = {
        {0.05, 0.05, 0.01, 1.0,  "near-circle e=0.05"},
        {0.10, 0.95, 0.01, 1.0,  "asymmetric e=(0.1,0.95)"},
        {0.99, 0.99, 0.01, 1.0,  "high-e e=0.99"},
        {0.999,0.999,0.01, 1.0,  "extreme-e e=0.999"},
        {0.80, 0.80, 1e-5, 1e-2, "tiny-a2 e=0.8"}
    };
    for (auto sl : slices) {
        const int POP = 90, GENS = 130;
        vector<vector<double>> pop(POP); vector<double> fit(POP);
        mt19937_64 rng0(0x55AA55AAULL + (uint64_t)(sl.e1*1e5 + sl.a2_hi*1e3));
        uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = 0; i < POP; ++i)
            pop[i] = {sl.a2_lo + (sl.a2_hi - sl.a2_lo)*U(rng0), TWO_PI*U(rng0), PI*U(rng0), TWO_PI*U(rng0)};
        auto ev = [&](const vector<double>& x) -> double {
            double a2 = max(sl.a2_lo, min(sl.a2_hi, x[0]));
            double Om = x[1], inc = max(0.0, min(PI, x[2])), om = x[3];
            if (fabs(a2-1.0)+fabs(sl.e1-sl.e2)+fabs(sin(inc))+fabs(sin(0.5*(Om+om))) < 5e-3) return 100.0;
            auto r = solve_L({a2, sl.e1, sl.e2, Om, inc, om}, false);
            return r.ok ? r.d13 : 50.0;
        };
        #pragma omp parallel for schedule(dynamic, 2)
        for (int i = 0; i < POP; ++i) fit[i] = ev(pop[i]);
        for (int gen = 0; gen < GENS; ++gen) {
            auto np = pop; auto nf = fit;
            int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
            #pragma omp parallel for schedule(dynamic, 2)
            for (int i = 0; i < POP; ++i) {
                mt19937_64 rng(0x123456789ULL ^ ((uint64_t)gen*7919 + i*1009));
                uniform_int_distribution<int> Ri(0, POP-1); uniform_real_distribution<double> U2(0.0, 1.0);
                int a,b,c; do{a=Ri(rng);}while(a==i); do{b=Ri(rng);}while(b==i||b==a); do{c=Ri(rng);}while(c==i||c==a||c==b);
                double F = 0.4 + 0.5*U2(rng); auto cand = pop[i]; int jr = Ri(rng)%4;
                for (int d=0;d<4;++d) if (d==jr || U2(rng)<0.8) cand[d] = (gen%2==0) ? pop[bi][d]+F*(pop[a][d]-pop[b][d]) : pop[a][d]+F*(pop[b][d]-pop[c][d]);
                double fc = ev(cand); if (fc < fit[i]) { np[i]=cand; nf[i]=fc; }
            }
            pop = np; fit = nf;
        }
        int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
        double acm = 0.5*(acosh(1.0/sl.e1) + acosh(1.0/sl.e2));
        cout << "  " << setw(24) << left << sl.name << " | mean_acosh=" << fixed << setprecision(5) << acm
             << " | inf d13=" << fit[bi] << " (ratio=" << (fit[bi]/acm) << ") at a2=" << pop[bi][0]
             << " inc=" << pop[bi][2] << "\n" << flush;
    }

    cout << "\n=== 2. PERPENDICULAR (I = pi/2) 200k SCAN + CONFOCAL 4-MAXIMA HUNT ===\n" << flush;
    long long perp_morse[10][16][10] = {{{0}}};
    int perp_max_stat = 0, perp_max_min = 0, perp_max_max = 0;
    int max4_found = 0;
    Params ex_max4{};

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xDEADBEEFCAFE1234ULL ^ (uint64_t)(tid*999983 + 13));
        uniform_real_distribution<double> U(0.0, 1.0);
        long long lm[10][16][10] = {{{0}}};
        int ls = 0, lmin = 0, lmax = 0;
        #pragma omp for schedule(dynamic, 512)
        for (int i = 0; i < 200000; ++i) {
            Params p;
            p.a2 = (i%4==0) ? pow(10.0, -3.0+3.0*U(rng)) : (0.05 + 0.95*U(rng));
            p.e1 = 0.02 + 0.97*U(rng); p.e2 = 0.02 + 0.97*U(rng);
            p.Om = TWO_PI*U(rng); p.om = TWO_PI*U(rng);
            p.inc = (i < 120000) ? PI*0.5 : PI*U(rng);
            auto r = solve_L(p, true);
            if (!r.ok || !r.morse) continue;
            if (i < 120000 && r.n_min < 10 && r.n_sad < 16 && r.n_max < 10) {
                lm[r.n_min][r.n_sad][r.n_max]++;
                ls = max(ls, r.n_stat); lmin = max(lmin, r.n_min); lmax = max(lmax, r.n_max);
            }
            if (r.n_max >= 4) {
                lock_guard<mutex> lk(mtx);
                max4_found++; ex_max4 = p;
                cout << "  !!! FOUND CONFOCAL 4-MAXIMA: (" << r.n_min << "," << r.n_sad << "," << r.n_max << ") at a2="
                     << p.a2 << " e1=" << p.e1 << " e2=" << p.e2 << " Om=" << p.Om << " inc=" << p.inc << " om=" << p.om << "\n" << flush;
            }
        }
        lock_guard<mutex> lk(mtx);
        for (int a=0;a<10;++a) for (int b=0;b<16;++b) for (int c=0;c<10;++c) perp_morse[a][b][c] += lm[a][b][c];
        perp_max_stat = max(perp_max_stat, ls); perp_max_min = max(perp_max_min, lmin); perp_max_max = max(perp_max_max, lmax);
    }
    cout << "  I=pi/2 (120k) max_stat=" << perp_max_stat << " max_min=" << perp_max_min << " max_max=" << perp_max_max << "\n";
    for (int m=0;m<10;++m) for (int s=0;s<16;++s) for (int M=0;M<10;++M)
        if (perp_morse[m][s][M] > 0)
            cout << "    I=pi/2 (" << m << "," << s << "," << M << ") [tot=" << (m+s+M) << "]: " << perp_morse[m][s][M] << "\n";
    cout << "  Confocal 4-maxima count (200k): " << max4_found << "\n";

    // Dedicated DE maximizing #max (pushing min_sad_lam2 -> 0+ at #max==3!)
    {
        const int POP = 108, GENS = 120;
        vector<vector<double>> pop(POP); vector<double> fit(POP);
        mt19937_64 rng0(0x9876543210ULL); uniform_real_distribution<double> U(0.0, 1.0);
        for (int i = 0; i < POP; ++i)
            pop[i] = {0.05+0.95*U(rng0), 0.1+0.88*U(rng0), 0.1+0.88*U(rng0), TWO_PI*U(rng0), PI*U(rng0), TWO_PI*U(rng0)};
        auto evm = [&](const vector<double>& x) -> double {
            Params p{max(1e-3,min(1.0,x[0])), max(1e-3,min(0.99,x[1])), max(1e-3,min(0.99,x[2])), x[3], max(0.0,min(PI,x[4])), x[5]};
            if (fabs(p.a2-1.0)+fabs(p.e1-p.e2)+fabs(sin(p.inc))+fabs(sin(0.5*(p.Om+p.om))) < 5e-3) return 100.0;
            auto r = solve_L(p, true);
            if (!r.ok || !r.morse) return 50.0;
            if (r.n_max >= 4) return -100.0 - r.n_max;
            return -(double)r.n_max + 0.2 * min(1.0, r.min_sad_lam2);
        };
        #pragma omp parallel for schedule(dynamic, 2)
        for (int i = 0; i < POP; ++i) fit[i] = evm(pop[i]);
        for (int gen = 0; gen < GENS; ++gen) {
            auto np = pop; auto nf = fit;
            int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
            if (fit[bi] < -50.0) break;
            #pragma omp parallel for schedule(dynamic, 2)
            for (int i = 0; i < POP; ++i) {
                mt19937_64 rng(0x55667788ULL ^ ((uint64_t)gen*9973 + i*3571));
                uniform_int_distribution<int> Ri(0, POP-1); uniform_real_distribution<double> U2(0.0, 1.0);
                int a,b,c; do{a=Ri(rng);}while(a==i); do{b=Ri(rng);}while(b==i||b==a); do{c=Ri(rng);}while(c==i||c==a||c==b);
                double F = 0.5; auto cand = pop[i]; int jr = Ri(rng)%6;
                for (int d=0;d<6;++d) if (d==jr || U2(rng)<0.8) cand[d] = (gen%2==0) ? pop[bi][d]+F*(pop[a][d]-pop[b][d]) : pop[a][d]+F*(pop[b][d]-pop[c][d]);
                double fc = evm(cand); if (fc < fit[i]) { np[i]=cand; nf[i]=fc; }
            }
            pop = np; fit = nf;
        }
        int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
        Params pb{max(1e-3,min(1.0,pop[bi][0])), max(1e-3,min(0.99,pop[bi][1])), max(1e-3,min(0.99,pop[bi][2])), pop[bi][3], max(0.0,min(PI,pop[bi][4])), pop[bi][5]};
        auto rb = solve_L(pb, true);
        cout << "  DE 4-maxima hunt best: stat=" << rb.n_stat << " (" << rb.n_min << "," << rb.n_sad << "," << rb.n_max << ")"
             << " min_sad_lam2=" << setprecision(6) << rb.min_sad_lam2
             << " at a2=" << pb.a2 << " e1=" << pb.e1 << " e2=" << pb.e2 << " inc=" << pb.inc << " Om=" << pb.Om << " om=" << pb.om << "\n" << flush;
    }
    return 0;
}
