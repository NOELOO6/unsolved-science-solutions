// Standalone rigorous interval verifier for the Theorem D0-7 Universal 3-Sphere Rouche Lemma:
//   For EVERY (a0, a1, a2, a3) in R^4 with max(|a0|^{1/7}, |a1|^{1/6}, |a2|^{1/5}, |a3|^{1/4}) = 1,
//   there exists a disk D(w0, r) strictly inside Im(w) > 0 (r < Im(w0)) with |w0| + r <= R_* = 2.0
//   such that P(w) = a0 + a1*w + a2*w^2 + a3*w^3 - w^7 has >= 1 root inside D(w0, r) AND
//     inf_{|w - w0| = r} |P(w)| >= eta_* = 0.035.
// Build: g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp cert_d0_crit7_lemma.cpp -o cert_d0_crit7_lemma
#pragma STDC FENV_ACCESS ON
#include <cfenv>
#include <cmath>
#include <complex>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <omp.h>
using namespace std;

static inline double add_up(double a, double b) { double r = a + b; asm volatile("" : "+x"(r)); return r; }
static inline double sub_up(double a, double b) { double r = a - b; asm volatile("" : "+x"(r)); return r; }
static inline double mul_up(double a, double b) { double r = a * b; asm volatile("" : "+x"(r)); return r; }
static inline double div_up(double a, double b) { double r = a / b; asm volatile("" : "+x"(r)); return r; }
static inline double add_dn(double a, double b) { return -add_up(-a, -b); }
static inline double sub_dn(double a, double b) { return -sub_up(b, a); }
static inline double mul_dn(double a, double b) { return -mul_up(-a, b); }
static inline double sqrt_up(double a) { double r = (a <= 0.0) ? 0.0 : sqrt(a); asm volatile("" : "+x"(r)); return r; }
static inline double sqrt_dn(double a) { if (a <= 0.0) return 0.0; double sh = sqrt_up(a); return (sh > 0.0) ? (-div_up(-a, sh)) : 0.0; }

struct Iv {
    double lo, hi;
    constexpr Iv(double v = 0.0) : lo(v), hi(v) {}
    constexpr Iv(double l, double h) : lo(l), hi(h) {}
    double mid() const { return 0.5 * (lo + hi); }
    double abs_hi() const { return max(fabs(lo), fabs(hi)); }
    double abs_lo() const { return (lo <= 0.0 && hi >= 0.0) ? 0.0 : min(fabs(lo), fabs(hi)); }
    bool contains_zero() const { return lo <= 0.0 && hi >= 0.0; }
};
inline Iv operator+(const Iv& a, const Iv& b) { return {add_dn(a.lo, b.lo), add_up(a.hi, b.hi)}; }
inline Iv operator-(const Iv& a, const Iv& b) { return {sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)}; }
inline Iv operator*(const Iv& a, const Iv& b) {
    double p1 = mul_dn(a.lo, b.lo), p2 = mul_dn(a.lo, b.hi), p3 = mul_dn(a.hi, b.lo), p4 = mul_dn(a.hi, b.hi);
    double q1 = mul_up(a.lo, b.lo), q2 = mul_up(a.lo, b.hi), q3 = mul_up(a.hi, b.lo), q4 = mul_up(a.hi, b.hi);
    return {min({p1, p2, p3, p4}), max({q1, q2, q3, q4})};
}
struct CIv {
    Iv re, im;
    constexpr CIv(Iv r = Iv(0.0), Iv i = Iv(0.0)) : re(r), im(i) {}
    double abs_lo() const { double ar = re.abs_lo(), ai = im.abs_lo(); return sqrt_dn(add_dn(mul_dn(ar, ar), mul_dn(ai, ai))); }
    double abs_hi() const { double ar = re.abs_hi(), ai = im.abs_hi(); return sqrt_up(add_up(mul_up(ar, ar), mul_up(ai, ai))); }
};
inline CIv operator+(const CIv& a, const CIv& b) { return {a.re + b.re, a.im + b.im}; }
inline CIv operator-(const CIv& a, const CIv& b) { return {a.re - b.re, a.im - b.im}; }
inline CIv operator*(const CIv& a, const CIv& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }

// Outward-verified signed power sgn(v)*|v|^p for monotone odd/signed map on [lo, hi]
Iv signed_pow_iv(const Iv& v, int p) {
    auto sp_lo = [&](double x) {
        if (x == 0.0) return 0.0;
        double ax = fabs(x), r = 1.0;
        if (x > 0.0) { for (int i = 0; i < p; ++i) r = mul_dn(r, ax); return r; }
        else         { for (int i = 0; i < p; ++i) r = mul_up(r, ax); return -r; }
    };
    auto sp_hi = [&](double x) {
        if (x == 0.0) return 0.0;
        double ax = fabs(x), r = 1.0;
        if (x > 0.0) { for (int i = 0; i < p; ++i) r = mul_up(r, ax); return r; }
        else         { for (int i = 0; i < p; ++i) r = mul_dn(r, ax); return -r; }
    };
    return {sp_lo(v.lo), sp_hi(v.hi)};
}

// Compute rigorous winding number of P(w) around 0 on circle D(w0, r) AND lower bound on |P(w)|!
// Uses M=64 chord-interval arcs covering the full circle [0, 2*pi] strictly (via exact cos/sin enclosures).
// If on every arc k=0..M-1: |P(arc_k)|_lo >= eta_req AND consecutive arc values stay in an open half-plane
// (Im(conj(P_k_mid) * P(arc_k)) or Re(conj(P_k_mid) * P(arc_k)) > 0), then the argument change across each arc
// is strictly in (-pi/2, +pi/2), so the total winding number is EXACTLY equal to the midpoint sum of arg(P_{k+1}/P_k)/(2*pi)!
static constexpr double TWO_PI_D = 6.283185307179586476925286766559;

bool verify_disk(const Iv a[4], complex<double> w0, double r, double eta_req, double R_max) {
    if (!(r > 1e-4 && r < w0.imag())) return false;
    double w0_abs_hi = sqrt_up(add_up(mul_up(w0.real(), w0.real()), mul_up(w0.imag(), w0.imag())));
    if (!(add_up(w0_abs_hi, r) <= R_max)) return false;

    constexpr int M = 192;
    double dth = div_up(TWO_PI_D, (double)M);
    double hth = mul_up(0.5, dth);
    double hth2 = mul_up(hth, hth);
    double quad_pad = add_up(mul_up(0.5, hth2), 1e-12); // exact |cos(t) - (cm - u*sm)| <= hth^2/2 + libm pad
    double r_hth = mul_up(r, add_up(hth, 1e-12));
    double r_qpad = mul_up(r, quad_pad);
    double r_hth2 = mul_up(r_hth, r_hth);

    CIv ca0(a[0]), ca1(a[1]), ca2(a[2]), ca3(a[3]);
    complex<double> pmid[M];
    double am[4] = {a[0].mid(), a[1].mid(), a[2].mid(), a[3].mid()};

    for (int k = 0; k < M; ++k) {
        double tm = TWO_PI_D * (k + 0.5) / M;
        fesetround(FE_TONEAREST);
        double cm = cos(tm), sm = sin(tm);
        complex<double> wm(w0.real() + r * cm, w0.imag() + r * sm);
        complex<double> wm2 = wm * wm, wm3 = wm2 * wm, wm7 = wm3 * wm3 * wm;
        pmid[k] = am[0] + am[1]*wm + am[2]*wm2 + am[3]*wm3 - wm7;
        fesetround(FE_UPWARD);

        // Exact enclosure of wm (point at midpoint of arc k) and w_box (entire arc k):
        Iv cmi(sub_dn(cm, 1e-13), add_up(cm, 1e-13)), smi(sub_dn(sm, 1e-13), add_up(sm, 1e-13));
        CIv w_pt(Iv(w0.real()) + Iv(r)*cmi, Iv(w0.imag()) + Iv(r)*smi);
        // Entire arc k lies inside w_pt + [-r_hth, r_hth] + i[-r_hth, r_hth]:
        CIv w_box(w_pt.re + Iv(-r_hth, r_hth), w_pt.im + Iv(-r_hth, r_hth));
        // Tangent segment: w - w_pt = r * ((-sm + i*cm)*u + [-quad_pad, quad_pad]*(1+i)), u in [-hth, hth]
        // Evaluate P(a, w_pt), P'(a, w_pt), and 0.5 * P''(a, w_box):
        CIv w2 = w_pt*w_pt, w3 = w2*w_pt, w4 = w2*w2, w6 = w4*w2, w7 = w6*w_pt;
        CIv pv0 = ca0 + ca1*w_pt + ca2*w2 + ca3*w3 - w7;
        CIv dp0 = ca1 + CIv(Iv(2.0))*ca2*w_pt + CIv(Iv(3.0))*ca3*w2 - CIv(Iv(7.0))*w6;
        // 0.5 * P''(w) = a2 + 3*a3*w - 21*w^5 on w_box:
        CIv wb2 = w_box*w_box, wb5 = wb2*wb2*w_box;
        CIv hp2 = ca2 + CIv(Iv(3.0))*ca3*w_box - CIv(Iv(21.0))*wb5;
        double rem2 = mul_up(hp2.abs_hi(), r_hth2); // |0.5*P''(z)*(w-w_pt)^2| <= |0.5*P''|_hi * (r*hth)^2

        // Linear term dp0 * (r*(-sm + i*cm)*u + err_q):
        CIv tang(Iv(-1.0)*smi, cmi); // i*e^{i*tm}
        CIv d_lin = dp0 * tang;
        Iv u_iv(-r_hth, r_hth);
        double q_err = mul_up(dp0.abs_hi(), mul_up(sqrt_up(2.0), r_qpad));
        double tot_rad = add_up(rem2, q_err);
        CIv pv(pv0.re + d_lin.re * u_iv + Iv(-tot_rad, tot_rad),
               pv0.im + d_lin.im * u_iv + Iv(-tot_rad, tot_rad));

        if (!(pv.abs_lo() >= eta_req)) return false;
        Iv dot = Iv(pmid[k].real()) * pv.re + Iv(pmid[k].imag()) * pv.im;
        if (!(dot.lo > 0.0)) return false;
    }

    fesetround(FE_TONEAREST);
    double tot_ang = 0.0;
    for (int k = 0; k < M; ++k) {
        complex<double> z1 = pmid[k], z2 = pmid[(k + 1) % M];
        complex<double> q = z2 * conj(z1);
        if (q.real() <= 0.0) { fesetround(FE_UPWARD); return false; }
        tot_ang += atan2(q.imag(), q.real());
    }
    fesetround(FE_UPWARD);
    int wind = (int)llround(tot_ang / TWO_PI_D);
    return wind >= 1;
}

vector<complex<double>> solve7_mid(double a0, double a1, double a2, double a3) {
    complex<double> cp[8] = {-a0, -a1, -a2, -a3, 0, 0, 0, 1.0};
    vector<complex<double>> rs(7);
    for (int k = 0; k < 7; ++k) {
        double ang = TWO_PI_D * (k + 0.137) / 7.0;
        rs[k] = {1.1 * cos(ang), 1.1 * sin(ang)};
    }
    for (int it = 0; it < 100; ++it) {
        double md = 0.0;
        for (int i = 0; i < 7; ++i) {
            complex<double> z = rs[i], pv = cp[7], dpv = 0;
            for (int m = 6; m >= 0; --m) { dpv = dpv*z + pv; pv = pv*z + cp[m]; }
            if (abs(pv) < 1e-14) continue;
            complex<double> sm = 0;
            for (int j = 0; j < 7; ++j) if (j != i && abs(z - rs[j]) > 1e-14) sm += 1.0 / (z - rs[j]);
            complex<double> dz = pv / (dpv - pv * sm);
            rs[i] -= dz; md = max(md, abs(dz) / max(1.0, abs(z)));
        }
        if (md < 1e-12) break;
    }
    return rs;
}

int main(int argc, char** argv) {
    fesetround(FE_UPWARD);
    double u1 = add_up(1.0, 1e-17), d1 = add_dn(1.0, 1e-17);
    if (!(u1 > 1.0 && d1 == 1.0)) { cerr << "FATAL: FE_UPWARD self-test failed!\n"; return 99; }

    double ETA_REQ = (argc > 1) ? atof(argv[1]) : 0.06;
    double R_MAX   = (argc > 2) ? atof(argv[2]) : 1.50;
    constexpr int MAX_D = 24;

    struct Box3 { int face; double sgn; Iv v[3]; int depth; };
    vector<Box3> init;
    constexpr int G = 4;
    for (int face = 0; face < 4; ++face) {
        for (double sgn : {-1.0, 1.0}) {
            for (int i = 0; i < G; ++i) for (int j = 0; j < G; ++j) for (int k = 0; k < G; ++k) {
                auto seg = [&](int idx) -> Iv { return {-1.0 + 2.0*idx/G, -1.0 + 2.0*(idx+1)/G}; };
                init.push_back({face, sgn, {seg(i), seg(j), seg(k)}, 0});
            }
        }
    }

    atomic<long long> cert{0}, visit{0}, fail{0};
    atomic<int> maxd{0};
    auto t0 = chrono::steady_clock::now();

    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        vector<Box3> stk;
        #pragma omp for schedule(dynamic, 4)
        for (int idx = 0; idx < (int)init.size(); ++idx) {
            stk.clear(); stk.push_back(init[idx]);
            while (!stk.empty()) {
                Box3 b = stk.back(); stk.pop_back();
                visit.fetch_add(1, memory_order_relaxed);
                Iv vf[4]; int p = 0;
                for (int d = 0; d < 4; ++d) vf[d] = (d == b.face) ? Iv(b.sgn) : b.v[p++];
                Iv a[4] = { signed_pow_iv(vf[0], 7), signed_pow_iv(vf[1], 6), signed_pow_iv(vf[2], 5), signed_pow_iv(vf[3], 4) };

                fesetround(FE_TONEAREST);
                auto rs = solve7_mid(a[0].mid(), a[1].mid(), a[2].mid(), a[3].mid());
                vector<complex<double>> up;
                for (auto& w : rs) if (w.imag() > 1e-4) up.push_back(w);
                vector<pair<complex<double>, double>> cands;
                for (auto& w : up) {
                    for (double frac : {0.50, 0.72, 0.86, 0.35}) cands.push_back({w, frac * w.imag()});
                    // Also slightly shifted upward for close pairs along imaginary axis:
                    cands.push_back({{w.real(), w.imag() + 0.12}, 0.45 * w.imag()});
                }
                for (size_t i = 0; i < up.size(); ++i) {
                    for (size_t j = i + 1; j < up.size(); ++j) {
                        complex<double> mid = 0.5 * (up[i] + up[j]);
                        double d2 = 0.5 * abs(up[i] - up[j]);
                        if (d2 < 0.85 * mid.imag()) {
                            cands.push_back({mid, d2 + 0.55 * (mid.imag() - d2)});
                            cands.push_back({mid, d2 + 0.80 * (mid.imag() - d2)});
                        }
                    }
                }
                if (up.size() >= 3) {
                    complex<double> mid = 0; for (auto& w : up) mid += w; mid /= (double)up.size();
                    double d3 = 0; for (auto& w : up) d3 = max(d3, abs(w - mid));
                    if (d3 < 0.85 * mid.imag()) cands.push_back({mid, d3 + 0.65 * (mid.imag() - d3)});
                }
                fesetround(FE_UPWARD);

                bool ok = false;
                for (auto& [w0, r] : cands) {
                    if (verify_disk(a, w0, r, ETA_REQ, R_MAX)) { ok = true; break; }
                }
                if (ok) {
                    cert.fetch_add(1, memory_order_relaxed);
                    int cur = maxd.load(); while (b.depth > cur && !maxd.compare_exchange_weak(cur, b.depth)) {}
                    continue;
                }
                if (b.depth >= MAX_D) {
                    fail.fetch_add(1, memory_order_relaxed);
                    continue;
                }
                int dim = 0; double mw = -1.0;
                for (int d = 0; d < 3; ++d) { double w = b.v[d].hi - b.v[d].lo; if (w > mw) { mw = w; dim = d; } }
                double md = b.v[dim].mid();
                Box3 L = b, R = b;
                L.v[dim] = {b.v[dim].lo, md}; L.depth = b.depth + 1;
                R.v[dim] = {md, b.v[dim].hi}; R.depth = b.depth + 1;
                stk.push_back(R); stk.push_back(L);
            }
        }
        fesetround(FE_TONEAREST);
    }
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[D0_CRIT7_LEMMA] eta*=" << ETA_REQ << " R*=" << R_MAX
         << " CERT=" << cert.load() << " VISIT=" << visit.load() << " FAIL=" << fail.load()
         << " MAXD=" << maxd.load() << " TIME=" << secs << "s\n";
    return (fail.load() == 0) ? 0 : 1;
}
