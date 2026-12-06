#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

constexpr double PI = 3.141592653589793238462643383279502884;
constexpr double TWO_PI = 2.0 * PI;
constexpr long double PI_L = 3.141592653589793238462643383279502884L;
constexpr long double TWO_PI_L = 2.0L * PI_L;

struct Vec3 { double x, y, z; };
struct Vec3L { long double x, y, z; };
inline double dot(const Vec3& a, const Vec3& b) { return a.x*b.x + a.y*b.y + a.z*b.z; }
inline long double dot(const Vec3L& a, const Vec3L& b) { return a.x*b.x + a.y*b.y + a.z*b.z; }

struct Params {
    double a2, e1, e2, Om, inc, om;
    double dx, dy, dz; // focus-2 offset from focus-1 (0 for confocal)
};

struct EllipseGeom {
    Vec3 a1, b1, a2, b2, w;
    double e1, a2s, e2, K;
    bool swapped;
};

struct EllipseGeomL {
    Vec3L a1, b1, a2, b2, w;
    long double e1, a2s, e2, K;
    bool swapped;
};

inline EllipseGeom build_geom(const Params& p, bool allow_swap = true) {
    double b1s = sqrt(max(1e-18, 1.0 - p.e1*p.e1));
    double b2s = p.a2 * sqrt(max(1e-18, 1.0 - p.e2*p.e2));
    double cO = cos(p.Om), sO = sin(p.Om);
    double ci = cos(p.inc), si = sin(p.inc);
    double co = cos(p.om), so = sin(p.om);
    Vec3 P{cO*co - sO*so*ci, sO*co + cO*so*ci, so*si};
    Vec3 Q{-cO*so - sO*co*ci, -sO*so + cO*co*ci, co*si};

    Vec3 a1v{1.0, 0.0, 0.0};
    Vec3 b1v{0.0, b1s, 0.0};
    Vec3 c1v{-p.e1, 0.0, 0.0};
    Vec3 a2v{p.a2*P.x, p.a2*P.y, p.a2*P.z};
    Vec3 b2v{b2s*Q.x, b2s*Q.y, b2s*Q.z};
    Vec3 c2v{-p.a2*p.e2*P.x + p.dx, -p.a2*p.e2*P.y + p.dy, -p.a2*p.e2*P.z + p.dz};

    EllipseGeom g;
    if (allow_swap && p.e2 > p.e1) {
        g.swapped = true;
        double inv = 1.0 / p.a2;
        g.a1 = {a2v.x*inv, a2v.y*inv, a2v.z*inv};
        g.b1 = {b2v.x*inv, b2v.y*inv, b2v.z*inv};
        g.a2 = {a1v.x*inv, a1v.y*inv, a1v.z*inv};
        g.b2 = {b1v.x*inv, b1v.y*inv, b1v.z*inv};
        g.w  = {(c2v.x - c1v.x)*inv, (c2v.y - c1v.y)*inv, (c2v.z - c1v.z)*inv};
        g.e1 = p.e2; g.a2s = inv; g.e2 = p.e1;
        g.K = inv * inv * p.e1 * p.e1;
    } else {
        g.swapped = false;
        g.a1 = a1v; g.b1 = b1v; g.a2 = a2v; g.b2 = b2v;
        g.w  = {c1v.x - c2v.x, c1v.y - c2v.y, c1v.z - c2v.z};
        g.e1 = p.e1; g.a2s = p.a2; g.e2 = p.e2;
        g.K = p.a2 * p.a2 * p.e2 * p.e2;
    }
    return g;
}

inline EllipseGeomL build_geom_L(const Params& p, bool allow_swap = true) {
    long double a2 = p.a2, e1 = p.e1, e2 = p.e2, Om = p.Om, inc = p.inc, om = p.om;
    long double dx = p.dx, dy = p.dy, dz = p.dz;
    long double b1s = sqrtl(max(1e-30L, 1.0L - e1*e1));
    long double b2s = a2 * sqrtl(max(1e-30L, 1.0L - e2*e2));
    long double cO = cosl(Om), sO = sinl(Om);
    long double ci = cosl(inc), si = sinl(inc);
    long double co = cosl(om), so = sinl(om);
    Vec3L P{cO*co - sO*so*ci, sO*co + cO*so*ci, so*si};
    Vec3L Q{-cO*so - sO*co*ci, -sO*so + cO*co*ci, co*si};

    Vec3L a1v{1.0L, 0.0L, 0.0L};
    Vec3L b1v{0.0L, b1s, 0.0L};
    Vec3L c1v{-e1, 0.0L, 0.0L};
    Vec3L a2v{a2*P.x, a2*P.y, a2*P.z};
    Vec3L b2v{b2s*Q.x, b2s*Q.y, b2s*Q.z};
    Vec3L c2v{-a2*e2*P.x + dx, -a2*e2*P.y + dy, -a2*e2*P.z + dz};

    EllipseGeomL g;
    if (allow_swap && e2 > e1) {
        g.swapped = true;
        long double inv = 1.0L / a2;
        g.a1 = {a2v.x*inv, a2v.y*inv, a2v.z*inv};
        g.b1 = {b2v.x*inv, b2v.y*inv, b2v.z*inv};
        g.a2 = {a1v.x*inv, a1v.y*inv, a1v.z*inv};
        g.b2 = {b1v.x*inv, b1v.y*inv, b1v.z*inv};
        g.w  = {(c2v.x - c1v.x)*inv, (c2v.y - c1v.y)*inv, (c2v.z - c1v.z)*inv};
        g.e1 = e2; g.a2s = inv; g.e2 = e1;
        g.K = inv * inv * e1 * e1;
    } else {
        g.swapped = false;
        g.a1 = a1v; g.b1 = b1v; g.a2 = a2v; g.b2 = b2v;
        g.w  = {c1v.x - c2v.x, c1v.y - c2v.y, c1v.z - c2v.z};
        g.e1 = e1; g.a2s = a2; g.e2 = e2;
        g.K = a2 * a2 * e2 * e2;
    }
    return g;
}

struct DFT17 {
    double cu[17], su[17], cr[9][17], ci[9][17];
    long double cuL[17], suL[17], crL[9][17], ciL[9][17];
    DFT17() {
        for (int j = 0; j < 17; ++j) {
            long double th = TWO_PI_L * j / 17.0L;
            cuL[j] = cosl(th); suL[j] = sinl(th);
            cu[j] = (double)cuL[j]; su[j] = (double)suL[j];
            for (int k = 0; k <= 8; ++k) {
                long double ang = TWO_PI_L * k * j / 17.0L;
                crL[k][j] = cosl(ang) / 17.0L;
                ciL[k][j] = -sinl(ang) / 17.0L;
                cr[k][j] = (double)crL[k][j];
                ci[k][j] = (double)ciL[k][j];
            }
        }
    }
};
static const DFT17 G_DFT;

inline double phi_at(const EllipseGeom& g, double cu, double su) {
    Vec3 r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
    Vec3 r1m{g.w.x + g.a1.x*cu + g.b1.x*su, g.w.y + g.a1.y*cu + g.b1.y*su, g.w.z + g.a1.z*cu + g.b1.z*su};
    double A = -dot(g.a2, r1p);
    double B = -dot(g.b2, r1p);
    double C = dot(r1m, r1p);
    double D = dot(r1m, g.b2);
    double E = -dot(r1m, g.a2);
    double K = g.K;
    double R = A*A + B*B;
    double V = A*E - B*D;
    double C2 = C*C;
    return R*(C2*(D*D + E*E) - V*V)
         + 2.0*K*C*(A*A*A*E + B*B*B*D - C2*(A*E + B*D))
         + K*K*(C2*C2 - R*C2 + A*A*B*B);
}

inline long double phi_at_L(const EllipseGeomL& g, long double cu, long double su) {
    Vec3L r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
    Vec3L r1m{g.w.x + g.a1.x*cu + g.b1.x*su, g.w.y + g.a1.y*cu + g.b1.y*su, g.w.z + g.a1.z*cu + g.b1.z*su};
    long double A = -dot(g.a2, r1p);
    long double B = -dot(g.b2, r1p);
    long double C = dot(r1m, r1p);
    long double D = dot(r1m, g.b2);
    long double E = -dot(g.a2, r1m);
    long double K = g.K;
    long double R = A*A + B*B;
    long double V = A*E - B*D;
    long double C2 = C*C;
    return R*(C2*(D*D + E*E) - V*V)
         + 2.0L*K*C*(A*A*A*E + B*B*B*D - C2*(A*E + B*D))
         + K*K*(C2*C2 - R*C2 + A*A*B*B);
}

// Compute exact complex partner |ln|w|| = |Im(v)| for any complex root z = e^{iu} of H(z)=0!
// From our derivation: R*X = -A*C - B*s, R*Y = -B*C + A*s where s = -M/N (matching f2=0).
// Then w = X + i*Y = e^{iv}, and |ln|w|| = |Im(v)|!
inline double complex_im_v(const EllipseGeom& g, complex<double> z) {
    if (abs(z) < 1e-12 || abs(z) > 1e12) return 100.0;
    complex<double> invz = 1.0 / z;
    complex<double> cu = 0.5 * (z + invz);
    complex<double> su = complex<double>(0.0, -0.5) * (z - invz);
    complex<double> r1px = -g.a1.x*su + g.b1.x*cu;
    complex<double> r1py = -g.a1.y*su + g.b1.y*cu;
    complex<double> r1pz = -g.a1.z*su + g.b1.z*cu;
    complex<double> r1mx = g.w.x + g.a1.x*cu + g.b1.x*su;
    complex<double> r1my = g.w.y + g.a1.y*cu + g.b1.y*su;
    complex<double> r1mz = g.w.z + g.a1.z*cu + g.b1.z*su;

    complex<double> A = -(g.a2.x*r1px + g.a2.y*r1py + g.a2.z*r1pz);
    complex<double> B = -(g.b2.x*r1px + g.b2.y*r1py + g.b2.z*r1pz);
    complex<double> C = r1mx*r1px + r1my*r1py + r1mz*r1pz;
    complex<double> D = r1mx*g.b2.x + r1my*g.b2.y + r1mz*g.b2.z;
    complex<double> E = -(r1mx*g.a2.x + r1my*g.a2.y + r1mz*g.a2.z);
    double K = g.K;
    complex<double> R = A*A + B*B;
    if (abs(R) < 1e-14) {
        // R ~ 0 means A ~ +-i B or A=B=0. Check sqrt(Delta) fallback:
        complex<double> sd = sqrt(R - C*C);
        // If A=B=0 and C!=0, cos v, sin v -> infinity => |Im(v)| = inf
        if (abs(C) > 1e-8) return 50.0;
        return 10.0;
    }
    complex<double> U = A*D + B*E;
    complex<double> V = A*E - B*D;
    complex<double> M = -R*C*U + K*A*B*(2.0*C*C - R);
    complex<double> N = R*V + K*C*(B*B - A*A);
    complex<double> s;
    if (abs(N) > 1e-14 * (abs(M) + abs(R) + 1e-14)) {
        s = -M / N;
    } else {
        // Pick sign of sqrt(R - C^2) that minimizes |D*X + E*Y + K*X*Y|
        complex<double> sd = sqrt(R - C*C);
        complex<double> X1 = (-A*C - B*sd)/R, Y1 = (-B*C + A*sd)/R;
        complex<double> X2 = (-A*C + B*sd)/R, Y2 = (-B*C - A*sd)/R;
        double e1 = abs(D*X1 + E*Y1 + K*X1*Y1);
        double e2 = abs(D*X2 + E*Y2 + K*X2*Y2);
        s = (e1 <= e2) ? sd : -sd;
    }
    complex<double> X = (-A*C - B*s) / R;
    complex<double> Y = (-B*C + A*s) / R;
    complex<double> w = X + complex<double>(0.0, 1.0) * Y;
    double aw = abs(w);
    if (aw < 1e-15 || aw > 1e15) return 35.0;
    return fabs(log(aw));
}

struct StatPoint {
    double u, v, D, lam1, lam2, res_norm;
    int index; // 0=min, 1=sad, 2=max, -1=deg
};

struct SolveResult {
    int n_real_t2 = 0;       // roots with max(|ln|z||, |ln|w||) < tol
    int n_stat = 0;
    int n_min = 0, n_sad = 0, n_max = 0, n_deg = 0;
    bool morse_ok = false;
    bool converged = false;
    double min_dist_t2 = 1e9;     // min_{non-real} max(|ln|z||, |ln|w||)
    double second_dist_t2 = 1e9;  // 2nd conjugate pair's dist_t2
    double max_saddle_lam1 = -1e9;
    double cond_c8 = 0.0;
    vector<StatPoint> pts;
};

// Fast double 2D Newton with normalized residual (for inner search loops)
inline bool refine_uv_fast(const EllipseGeom& g, double u, double v, StatPoint& out) {
    for (int it = 0; it < 16; ++it) {
        double cu = cos(u), su = sin(u), cv = cos(v), sv = sin(v);
        Vec3 r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
        Vec3 r1pp{-g.a1.x*cu - g.b1.x*su, -g.a1.y*cu - g.b1.y*su, -g.a1.z*cu - g.b1.z*su};
        Vec3 r2p{-g.a2.x*sv + g.b2.x*cv, -g.a2.y*sv + g.b2.y*cv, -g.a2.z*sv + g.b2.z*cv};
        Vec3 r2pp{-g.a2.x*cv - g.b2.x*sv, -g.a2.y*cv - g.b2.y*sv, -g.a2.z*cv - g.b2.z*sv};
        Vec3 diff{
            g.w.x + g.a1.x*cu + g.b1.x*su - g.a2.x*cv - g.b2.x*sv,
            g.w.y + g.a1.y*cu + g.b1.y*su - g.a2.y*cv - g.b2.y*sv,
            g.w.z + g.a1.z*cu + g.b1.z*su - g.a2.z*cv - g.b2.z*sv
        };
        double f1 = dot(diff, r1p), f2 = -dot(diff, r2p);
        double n1 = sqrt(dot(r1p, r1p)), n2 = sqrt(dot(r2p, r2p)), nd = sqrt(dot(diff, diff));
        double res_norm = fabs(f1)/max(1e-12, n1*max(1e-6, nd)) + fabs(f2)/max(1e-12, n2*max(1e-6, nd));
        double huu = dot(r1p, r1p) + dot(diff, r1pp);
        double hvv = dot(r2p, r2p) - dot(diff, r2pp);
        double huv = -dot(r1p, r2p);
        double det = huu*hvv - huv*huv;
        if (res_norm < 1e-12 && it >= 1) {
            double tr = huu + hvv;
            double disc = sqrt(max(0.0, (huu - hvv)*(huu - hvv) + 4.0*huv*huv));
            double l1 = 0.5*(tr - disc), l2 = 0.5*(tr + disc);
            out.u = atan2(sin(u), cos(u)); out.v = atan2(sin(v), cos(v));
            out.D = dot(diff, diff); out.lam1 = l1; out.lam2 = l2; out.res_norm = res_norm;
            double sc = max(1e-12, max(fabs(l1), fabs(l2)));
            if (l1 > 1e-10*sc) out.index = 0;
            else if (l2 < -1e-10*sc) out.index = 2;
            else if (l1 < -1e-10*sc && l2 > 1e-10*sc) out.index = 1;
            else out.index = -1;
            return true;
        }
        if (fabs(det) < 1e-22) break;
        double du = -(hvv*f1 - huv*f2)/det, dv = -(-huv*f1 + huu*f2)/det;
        double st = hypot(du, dv);
        if (st > 0.35) { du *= 0.35/st; dv *= 0.35/st; }
        u += du; v += dv;
    }
    return false;
}

inline bool refine_uv_L(const EllipseGeomL& g, long double u, long double v, StatPoint& out) {
    for (int it = 0; it < 28; ++it) {
        long double cu = cosl(u), su = sinl(u), cv = cosl(v), sv = sinl(v);
        Vec3L r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
        Vec3L r1pp{-g.a1.x*cu - g.b1.x*su, -g.a1.y*cu - g.b1.y*su, -g.a1.z*cu - g.b1.z*su};
        Vec3L r2p{-g.a2.x*sv + g.b2.x*cv, -g.a2.y*sv + g.b2.y*cv, -g.a2.z*sv + g.b2.z*cv};
        Vec3L r2pp{-g.a2.x*cv - g.b2.x*sv, -g.a2.y*cv - g.b2.y*sv, -g.a2.z*cv - g.b2.z*sv};
        Vec3L diff{
            g.w.x + g.a1.x*cu + g.b1.x*su - g.a2.x*cv - g.b2.x*sv,
            g.w.y + g.a1.y*cu + g.b1.y*su - g.a2.y*cv - g.b2.y*sv,
            g.w.z + g.a1.z*cu + g.b1.z*su - g.a2.z*cv - g.b2.z*sv
        };
        long double f1 = dot(diff, r1p), f2 = -dot(diff, r2p);
        long double n1 = sqrtl(dot(r1p, r1p)), n2 = sqrtl(dot(r2p, r2p)), nd = sqrtl(dot(diff, diff));
        long double res_norm = fabsl(f1)/max(1e-14L, n1*max(1e-7L, nd)) + fabsl(f2)/max(1e-14L, n2*max(1e-7L, nd));
        long double huu = dot(r1p, r1p) + dot(diff, r1pp);
        long double hvv = dot(r2p, r2p) - dot(diff, r2pp);
        long double huv = -dot(r1p, r2p);
        long double det = huu*hvv - huv*huv;
        if (res_norm < 1e-14L && it >= 1) {
            long double tr = huu + hvv;
            long double disc = sqrtl(max(0.0L, (huu - hvv)*(huu - hvv) + 4.0L*huv*huv));
            long double l1 = 0.5L*(tr - disc), l2 = 0.5L*(tr + disc);
            out.u = (double)atan2l(sinl(u), cosl(u)); out.v = (double)atan2l(sinl(v), cosl(v));
            out.D = (double)dot(diff, diff); out.lam1 = (double)l1; out.lam2 = (double)l2; out.res_norm = (double)res_norm;
            long double sc = max(1e-14L, max(fabsl(l1), fabsl(l2)));
            if (l1 > 1e-11L*sc) out.index = 0;
            else if (l2 < -1e-11L*sc) out.index = 2;
            else if (l1 < -1e-11L*sc && l2 > 1e-11L*sc) out.index = 1;
            else out.index = -1;
            return true;
        }
        if (fabsl(det) < 1e-28L) break;
        long double du = -(hvv*f1 - huv*f2)/det, dv = -(-huv*f1 + huu*f2)/det;
        long double st = hypotl(du, dv);
        if (st > 0.3L) { du *= 0.3L/st; dv *= 0.3L/st; }
        u += du; v += dv;
    }
    return false;
}

inline double torus_dist(double u1, double v1, double u2, double v2) {
    return hypot(atan2(sin(u1 - u2), cos(u1 - u2)), atan2(sin(v1 - v2), cos(v1 - v2)));
}

SolveResult solve_poly(const Params& p, bool use_long_double = false, bool classify = true) {
    SolveResult sr;
    EllipseGeom g = build_geom(p, true);

    complex<double> roots[16];
    if (!use_long_double) {
        double vals[17];
        for (int j = 0; j < 17; ++j) vals[j] = phi_at(g, G_DFT.cu[j], G_DFT.su[j]);
        complex<double> c[17];
        double maxc = 0.0;
        for (int k = 0; k <= 8; ++k) {
            double re = 0.0, im = 0.0;
            for (int j = 0; j < 17; ++j) { re += vals[j]*G_DFT.cr[k][j]; im += vals[j]*G_DFT.ci[k][j]; }
            c[8 + k] = {re, im}; c[8 - k] = {re, -im};
            maxc = max(maxc, hypot(re, im));
        }
        if (maxc == 0.0) return sr;
        for (int m = 0; m <= 16; ++m) c[m] /= maxc;
        double lc = abs(c[16]);
        sr.cond_c8 = lc;
        if (lc < 1e-9) return solve_poly(p, true, classify);
        complex<double> inv_lc = 1.0 / c[16];
        for (int m = 0; m <= 16; ++m) c[m] *= inv_lc;

        for (int i = 0; i < 16; ++i) {
            double rad = (i % 2 == 0) ? 0.93 : 1.07;
            double ang = TWO_PI * (i + 0.137) / 16.0;
            roots[i] = {rad * cos(ang), rad * sin(ang)};
        }
        bool ok = false;
        for (int it = 0; it < 80; ++it) {
            double maxd = 0.0;
            for (int i = 0; i < 16; ++i) {
                complex<double> zi = roots[i];
                if (norm(zi) <= 1.0) {
                    complex<double> pv = c[16], dpv = 0.0;
                    for (int m = 15; m >= 0; --m) { dpv = dpv*zi + pv; pv = pv*zi + c[m]; }
                    if (abs(pv) < 1e-15) continue;
                    complex<double> w = pv / dpv, s = 0.0;
                    for (int j = 0; j < 16; ++j) if (j != i) s += 1.0 / (zi - roots[j]);
                    complex<double> dz = w / (1.0 - w*s);
                    if (abs(dz) > 0.8) dz *= 0.8 / abs(dz);
                    roots[i] -= dz;
                    maxd = max(maxd, abs(dz));
                } else {
                    complex<double> u = 1.0 / zi;
                    complex<double> q = c[0], dq = 0.0;
                    for (int m = 1; m <= 16; ++m) { dq = dq*u + q; q = q*u + c[m]; }
                    if (abs(q) < 1e-15) continue;
                    complex<double> w = zi / (16.0 - u*(dq/q)), s = 0.0;
                    for (int j = 0; j < 16; ++j) if (j != i) s += 1.0 / (zi - roots[j]);
                    complex<double> dz = w / (1.0 - w*s);
                    double rel = abs(dz) / max(1.0, abs(zi));
                    if (rel > 0.5) dz *= 0.5 / rel;
                    roots[i] -= dz;
                    maxd = max(maxd, rel);
                }
            }
            if (maxd < 1e-12) { ok = true; break; }
        }
        if (!ok) return solve_poly(p, true, classify);
        sr.converged = true;
    } else {
        EllipseGeomL gL = build_geom_L(p, true);
        long double vals[17];
        for (int j = 0; j < 17; ++j) vals[j] = phi_at_L(gL, G_DFT.cuL[j], G_DFT.suL[j]);
        complex<long double> c[17];
        long double maxc = 0.0L;
        for (int k = 0; k <= 8; ++k) {
            long double re = 0.0L, im = 0.0L;
            for (int j = 0; j < 17; ++j) { re += vals[j]*G_DFT.crL[k][j]; im += vals[j]*G_DFT.ciL[k][j]; }
            c[8 + k] = {re, im}; c[8 - k] = {re, -im};
            maxc = max(maxc, hypotl(re, im));
        }
        if (maxc == 0.0L) return sr;
        for (int m = 0; m <= 16; ++m) c[m] /= maxc;
        long double lc = abs(c[16]);
        sr.cond_c8 = (double)lc;
        if (lc < 1e-24L) return sr;
        complex<long double> inv_lc = 1.0L / c[16];
        for (int m = 0; m <= 16; ++m) c[m] *= inv_lc;

        complex<long double> zL[16];
        for (int i = 0; i < 16; ++i) {
            long double rad = (i % 2 == 0) ? 0.93L : 1.07L;
            long double ang = TWO_PI_L * (i + 0.137L) / 16.0L;
            zL[i] = {rad * cosl(ang), rad * sinl(ang)};
        }
        bool ok = false;
        for (int it = 0; it < 120; ++it) {
            long double maxd = 0.0L;
            for (int i = 0; i < 16; ++i) {
                complex<long double> zi = zL[i];
                if (norm(zi) <= 1.0L) {
                    complex<long double> pv = c[16], dpv = 0.0L;
                    for (int m = 15; m >= 0; --m) { dpv = dpv*zi + pv; pv = pv*zi + c[m]; }
                    if (abs(pv) < 1e-18L) continue;
                    complex<long double> w = pv / dpv, s = 0.0L;
                    for (int j = 0; j < 16; ++j) if (j != i) s += 1.0L / (zi - zL[j]);
                    complex<long double> dz = w / (1.0L - w*s);
                    if (abs(dz) > 0.8L) dz *= 0.8L / abs(dz);
                    zL[i] -= dz;
                    maxd = max(maxd, abs(dz));
                } else {
                    complex<long double> u = 1.0L / zi;
                    complex<long double> q = c[0], dq = 0.0L;
                    for (int m = 1; m <= 16; ++m) { dq = dq*u + q; q = q*u + c[m]; }
                    if (abs(q) < 1e-18L) continue;
                    complex<long double> w = zi / (16.0L - u*(dq/q)), s = 0.0L;
                    for (int j = 0; j < 16; ++j) if (j != i) s += 1.0L / (zi - zL[j]);
                    complex<long double> dz = w / (1.0L - w*s);
                    long double rel = abs(dz) / max(1.0L, abs(zi));
                    if (rel > 0.5L) dz *= 0.5L / rel;
                    zL[i] -= dz;
                    maxd = max(maxd, rel);
                }
            }
            if (maxd < 1e-15L) { ok = true; break; }
        }
        sr.converged = ok;
        for (int i = 0; i < 16; ++i) roots[i] = {(double)zL[i].real(), (double)zL[i].imag()};
    }

    // Compute exact T^2 distance max(|ln|z_k||, |ln|w_k||) for all 16 roots!
    double t2_tol = use_long_double ? 1e-7 : 1e-5;
    vector<double> nonreal_d;
    vector<double> real_u;
    for (int i = 0; i < 16; ++i) {
        double r = abs(roots[i]);
        double im_u = (r > 1e-300) ? fabs(log(r)) : 100.0;
        double im_v = complex_im_v(g, roots[i]);
        double d_t2 = max(im_u, im_v);
        if (d_t2 < t2_tol) {
            sr.n_real_t2++;
            real_u.push_back(arg(roots[i]));
        } else {
            nonreal_d.push_back(d_t2);
        }
    }
    sort(nonreal_d.begin(), nonreal_d.end());
    if (!nonreal_d.empty()) sr.min_dist_t2 = nonreal_d[0];
    if (nonreal_d.size() >= 3) sr.second_dist_t2 = nonreal_d[2];

    if (!classify) return sr;

    EllipseGeomL gL = use_long_double ? build_geom_L(p, true) : EllipseGeomL{};
    for (double u0 : real_u) {
        double cu = cos(u0), su = sin(u0);
        Vec3 r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
        Vec3 r1m{g.w.x + g.a1.x*cu + g.b1.x*su, g.w.y + g.a1.y*cu + g.b1.y*su, g.w.z + g.a1.z*cu + g.b1.z*su};
        double A = -dot(g.a2, r1p), B = -dot(g.b2, r1p), C = dot(r1m, r1p);
        double R = A*A + B*B;
        vector<double> vc;
        if (R > 1e-12) {
            double disc = R - C*C;
            if (disc >= -1e-5 * R) {
                double sd = sqrt(max(0.0, disc));
                vc.push_back(atan2((-B*C + A*sd)/R, (-A*C - B*sd)/R));
                vc.push_back(atan2((-B*C - A*sd)/R, (-A*C + B*sd)/R));
            }
        } else {
            for (int k = 0; k < 8; ++k) vc.push_back(TWO_PI * k / 8.0);
        }
        for (double v0 : vc) {
            StatPoint sp;
            bool ok = use_long_double ? refine_uv_L(gL, u0, v0, sp) : refine_uv_fast(g, u0, v0, sp);
            if (ok) {
                bool dup = false;
                for (const auto& q : sr.pts) if (torus_dist(q.u, q.v, sp.u, sp.v) < 1e-5) { dup = true; break; }
                if (!dup) sr.pts.push_back(sp);
            }
        }
    }

    sr.n_stat = (int)sr.pts.size();
    for (const auto& sp : sr.pts) {
        if (sp.index == 0) sr.n_min++;
        else if (sp.index == 1) { sr.n_sad++; if (sp.lam1 > sr.max_saddle_lam1) sr.max_saddle_lam1 = sp.lam1; }
        else if (sp.index == 2) sr.n_max++;
        else sr.n_deg++;
    }
    sr.morse_ok = (sr.n_deg == 0 && (sr.n_min - sr.n_sad + sr.n_max == 0));
    return sr;
}

SolveResult solve_2d_grid(const Params& p, int gridN = 64) {
    SolveResult sr;
    EllipseGeomL gL = build_geom_L(p, false);
    for (int i = 0; i < gridN; ++i) {
        for (int j = 0; j < gridN; ++j) {
            StatPoint sp;
            if (refine_uv_L(gL, TWO_PI_L*(i+0.37L)/gridN, TWO_PI_L*(j+0.61L)/gridN, sp)) {
                bool dup = false;
                for (const auto& q : sr.pts) if (torus_dist(q.u, q.v, sp.u, sp.v) < 1e-5) { dup = true; break; }
                if (!dup) sr.pts.push_back(sp);
            }
        }
    }
    sr.n_stat = (int)sr.pts.size();
    for (const auto& sp : sr.pts) {
        if (sp.index == 0) sr.n_min++;
        else if (sp.index == 1) sr.n_sad++;
        else if (sp.index == 2) sr.n_max++;
        else sr.n_deg++;
    }
    sr.morse_ok = (sr.n_deg == 0 && (sr.n_min - sr.n_sad + sr.n_max == 0));
    sr.converged = true;
    return sr;
}

int sturm_real_roots_L(const Params& p, long double phase_shift = 0.234567L) {
    EllipseGeomL gL = build_geom_L(p, true);
    long double vals[17];
    for (int j = 0; j < 17; ++j) {
        long double th = TWO_PI_L * j / 17.0L + phase_shift;
        vals[j] = phi_at_L(gL, cosl(th), sinl(th));
    }
    long double a[9] = {0}, b[9] = {0};
    for (int j = 0; j < 17; ++j) a[0] += vals[j] / 17.0L;
    for (int k = 1; k <= 8; ++k) {
        for (int j = 0; j < 17; ++j) {
            long double ang = TWO_PI_L * k * j / 17.0L;
            a[k] += 2.0L * vals[j] * cosl(ang) / 17.0L;
            b[k] += 2.0L * vals[j] * sinl(ang) / 17.0L;
        }
    }
    auto mul_poly = [](const vector<long double>& A, const vector<long double>& B) {
        vector<long double> C(A.size() + B.size() - 1, 0.0L);
        for (size_t i = 0; i < A.size(); ++i)
            for (size_t j = 0; j < B.size(); ++j)
                C[i+j] += A[i]*B[j];
        return C;
    };
    vector<long double> G(17, 0.0L);
    vector<vector<long double>> pow1t2(9);
    pow1t2[0] = {1.0L};
    for (int k = 1; k <= 8; ++k) pow1t2[k] = mul_poly(pow1t2[k-1], {1.0L, 0.0L, 1.0L});
    vector<long double> rk = {1.0L}, ik = {0.0L};
    for (int k = 0; k <= 8; ++k) {
        auto rk_full = mul_poly(rk, pow1t2[8 - k]);
        auto ik_full = mul_poly(ik, pow1t2[8 - k]);
        for (size_t d = 0; d < rk_full.size(); ++d) G[d] += a[k] * rk_full[d];
        if (k > 0) for (size_t d = 0; d < ik_full.size(); ++d) G[d] += b[k] * ik_full[d];
        auto r1 = mul_poly(rk, {1.0L, 0.0L, -1.0L}), i1 = mul_poly(ik, {0.0L, 2.0L});
        auto r2 = mul_poly(rk, {0.0L, 2.0L}), i2 = mul_poly(ik, {1.0L, 0.0L, -1.0L});
        size_t sz = max(r1.size(), i1.size());
        vector<long double> nr(sz, 0.0L), ni(sz, 0.0L);
        for (size_t d = 0; d < r1.size(); ++d) nr[d] += r1[d];
        for (size_t d = 0; d < i1.size(); ++d) nr[d] -= i1[d];
        for (size_t d = 0; d < r2.size(); ++d) ni[d] += r2[d];
        for (size_t d = 0; d < i2.size(); ++d) ni[d] += i2[d];
        rk = nr; ik = ni;
    }
    long double gmax = 0.0L;
    for (auto x : G) gmax = max(gmax, fabsl(x));
    if (gmax == 0.0L) return -1;
    for (auto& x : G) x /= gmax;
    while (G.size() > 1 && fabsl(G.back()) < 1e-15L) G.pop_back();
    vector<vector<long double>> chain;
    chain.push_back(G);
    vector<long double> dG(G.size() - 1);
    for (size_t i = 1; i < G.size(); ++i) dG[i-1] = G[i] * (long double)i;
    chain.push_back(dG);
    while (chain.back().size() > 1) {
        const auto& A = chain[chain.size() - 2];
        const auto& B = chain[chain.size() - 1];
        vector<long double> R = A;
        int degB = (int)B.size() - 1;
        long double leadB = B.back();
        if (fabsl(leadB) < 1e-18L) break;
        for (int i = (int)R.size() - 1; i >= degB; --i) {
            long double q = R[i] / leadB;
            for (int j = 0; j <= degB; ++j) R[i - degB + j] -= q * B[j];
        }
        R.resize(degB);
        for (auto& x : R) x = -x;
        long double rmax = 0.0L;
        for (auto x : R) rmax = max(rmax, fabsl(x));
        if (rmax < 1e-14L) break;
        for (auto& x : R) x /= rmax;
        while (R.size() > 1 && fabsl(R.back()) < 1e-13L) R.pop_back();
        chain.push_back(R);
    }
    auto sc = [&](bool pos_inf) {
        int prev = 0, ch = 0;
        for (const auto& P : chain) {
            int deg = (int)P.size() - 1;
            long double v = P.back();
            if (!pos_inf && (deg % 2 == 1)) v = -v;
            int s = (v > 0.0L) ? 1 : ((v < 0.0L) ? -1 : 0);
            if (s != 0) { if (prev != 0 && s != prev) ch++; prev = s; }
        }
        return ch;
    };
    return sc(false) - sc(true);
}

string fmt_params(const Params& p) {
    ostringstream oss;
    oss << fixed << setprecision(10)
        << "a2=" << p.a2 << " e1=" << p.e1 << " e2=" << p.e2
        << " Om=" << p.Om << " inc=" << p.inc << " om=" << p.om;
    if (p.dx != 0.0 || p.dy != 0.0 || p.dz != 0.0)
        oss << " d=(" << p.dx << "," << p.dy << "," << p.dz << ")";
    return oss.str();
}

void verify_and_report(const string& tag, const Params& p) {
    SolveResult srL = solve_poly(p, true, true);
    int st1 = sturm_real_roots_L(p, 0.314159L);
    int st2 = sturm_real_roots_L(p, 1.234567L);
    SolveResult sr2d = solve_2d_grid(p, 64);
    cout << "==========================================================\n";
    cout << "[" << tag << "] " << fmt_params(p) << "\n";
    cout << "  LongD: realT2=" << srL.n_real_t2 << " stat=" << srL.n_stat
         << " (min=" << srL.n_min << ", sad=" << srL.n_sad << ", max=" << srL.n_max << ", deg=" << srL.n_deg << ")"
         << " morse=" << (srL.morse_ok ? "OK" : "FAIL")
         << " minDistT2=" << setprecision(6) << srL.min_dist_t2
         << " 2ndDistT2=" << srL.second_dist_t2 << "\n";
    cout << "  Sturm: s1=" << st1 << " s2=" << st2
         << " | 2DGrid: stat=" << sr2d.n_stat
         << " (min=" << sr2d.n_min << ", sad=" << sr2d.n_sad << ", max=" << sr2d.n_max << ")\n";
    cout << "==========================================================\n" << flush;
}

Params clamp_params(const vector<double>& x, bool confocal, bool coplanar = false, double max_e = 0.995) {
    auto cl = [](double v, double lo, double hi) { return max(lo, min(hi, v)); };
    Params p{};
    p.a2 = cl(x[0], 1e-4, 1.0);
    p.e1 = cl(x[1], 1e-4, max_e);
    p.e2 = cl(x[2], 1e-4, max_e);
    p.Om = x[3];
    p.inc = coplanar ? 0.0 : cl(x[4], 0.0, PI);
    p.om = x[5];
    if (!confocal) {
        p.dx = cl(x[6], -3.0, 3.0);
        p.dy = cl(x[7], -3.0, 3.0);
        p.dz = coplanar ? 0.0 : cl(x[8], -3.0, 3.0);
    }
    return p;
}

vector<double> to_vec(const Params& p, bool confocal) {
    if (confocal) return {p.a2, p.e1, p.e2, p.Om, p.inc, p.om};
    return {p.a2, p.e1, p.e2, p.Om, p.inc, p.om, p.dx, p.dy, p.dz};
}

template <typename ObjFn>
pair<double, vector<double>> nelder_mead(vector<double> x0, const vector<double>& step, ObjFn obj, int max_iter = 350) {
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
        if (f[best] < -1e8 || fabs(f[worst] - f[best]) < 1e-12) break;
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

Params random_params(mt19937_64& rng, int regime, bool confocal) {
    uniform_real_distribution<double> U(0.0, 1.0);
    Params p{};
    p.Om = TWO_PI * U(rng); p.om = TWO_PI * U(rng); p.inc = PI * U(rng);
    p.a2 = 0.05 + 0.95 * U(rng); p.e1 = 0.05 + 0.94 * U(rng); p.e2 = 0.05 + 0.94 * U(rng);
    switch (regime) {
        case 0: break;
        case 1: p.inc = 0.0; break;
        case 2: p.inc = 0.05 * U(rng); break;
        case 3: p.inc = PI*0.5 + (U(rng)-0.5)*0.15; break;
        case 4: p.e1 = 1.0 - pow(10.0, -1.0 - 2.0*U(rng)); p.e2 = 1.0 - pow(10.0, -1.0 - 2.0*U(rng)); break;
        case 5: p.a2 = 0.85 + 0.15*U(rng); p.e1 = 0.5 + 0.49*U(rng); p.e2 = 0.5 + 0.49*U(rng); break;
        case 6: p.a2 = pow(10.0, -3.0 + 2.0*U(rng)); p.e1 = 0.5 + 0.49*U(rng); p.e2 = 0.5 + 0.49*U(rng); break;
        case 7: // Near Gronchi 12-pt benchmark (inc~pi/2, Om~pi, om~0)
            p.inc = PI*0.5 + (U(rng)-0.5)*0.4;
            p.Om = PI + (U(rng)-0.5)*0.6;
            p.om = (U(rng)-0.5)*0.6;
            p.a2 = 0.6 + 0.4*U(rng); p.e1 = 0.4 + 0.58*U(rng); p.e2 = 0.4 + 0.58*U(rng);
            break;
    }
    if (!confocal) {
        double sc = (U(rng) < 0.5) ? 0.4 : 1.4;
        p.dx = (2.0*U(rng)-1.0)*sc; p.dy = (2.0*U(rng)-1.0)*sc;
        p.dz = (regime == 1) ? 0.0 : (2.0*U(rng)-1.0)*sc;
    }
    return p;
}

struct Cand { double score; Params p; };

int main() {
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    cout << "Albouy-Cabral-Santos Problem 8 Hunter v3 (Exact T^2 Complex Distance + DE + Homotopy)\n";
    cout << "OpenMP threads: " << omp_get_max_threads() << "\n" << flush;

    mutex mtx;
    // ------------------------------------------------------------
    // CAMPAIGN A: Confocal Stratified Sampling (500,000 configs)
    // ------------------------------------------------------------
    const int N_CONF = 500000;
    long long c_morse[10][16][10] = {{{0}}};
    long long c_coplanar_morse[10][16][10] = {{{0}}};
    vector<Cand> seeds_12, seeds_4min;
    int c_max_stat = 0, c_max_min = 0, c_max_max = 0, c_copl_max_stat = 0, c_copl_max_min = 0;
    double best_t2_at12 = 1e9; Params best_t2_at12_p{};

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ (uint64_t)(tid * 1000003 + 11));
        long long lm[10][16][10] = {{{0}}}, lcm[10][16][10] = {{{0}}};
        vector<Cand> ls12, ls4m;
        int ls = 0, lmin = 0, lmax = 0, lcs = 0, lcmin = 0;
        double lbest = 1e9; Params lbestp{};

        #pragma omp for schedule(dynamic, 1024)
        for (int i = 0; i < N_CONF; ++i) {
            int reg = i % 8;
            Params p = random_params(rng, reg, true);
            SolveResult sr = solve_poly(p, false, true);
            if (!sr.converged || !sr.morse_ok) continue;
            if (sr.n_min < 10 && sr.n_sad < 16 && sr.n_max < 10) {
                lm[sr.n_min][sr.n_sad][sr.n_max]++;
                if (reg == 1) lcm[sr.n_min][sr.n_sad][sr.n_max]++;
            }
            ls = max(ls, sr.n_stat); lmin = max(lmin, sr.n_min); lmax = max(lmax, sr.n_max);
            if (reg == 1) { lcs = max(lcs, sr.n_stat); lcmin = max(lcmin, sr.n_min); }

            if (sr.n_stat >= 14 || sr.n_min >= 5) {
                SolveResult full = solve_poly(p, true, true);
                if (full.morse_ok && (full.n_stat >= 14 || full.n_min >= 5)) {
                    lock_guard<mutex> lk(mtx);
                    verify_and_report("SHOCK CONFOCAL SAMPLE", p);
                }
            }
            if (sr.n_stat >= 12) {
                if (sr.min_dist_t2 < lbest) { lbest = sr.min_dist_t2; lbestp = p; }
                if ((int)ls12.size() < 40 || sr.min_dist_t2 < ls12.back().score) {
                    ls12.push_back({sr.min_dist_t2, p});
                    sort(ls12.begin(), ls12.end(), [](const Cand& a, const Cand& b){ return a.score < b.score; });
                    if (ls12.size() > 40) ls12.pop_back();
                }
            }
            if (sr.n_min >= 4) {
                if ((int)ls4m.size() < 40 || -sr.max_saddle_lam1 < ls4m.back().score) {
                    ls4m.push_back({-sr.max_saddle_lam1, p});
                    sort(ls4m.begin(), ls4m.end(), [](const Cand& a, const Cand& b){ return a.score < b.score; });
                    if (ls4m.size() > 40) ls4m.pop_back();
                }
            }
        }
        lock_guard<mutex> lk(mtx);
        for (int a=0;a<10;++a) for (int b=0;b<16;++b) for (int c=0;c<10;++c) {
            c_morse[a][b][c] += lm[a][b][c]; c_coplanar_morse[a][b][c] += lcm[a][b][c];
        }
        c_max_stat = max(c_max_stat, ls); c_max_min = max(c_max_min, lmin); c_max_max = max(c_max_max, lmax);
        c_copl_max_stat = max(c_copl_max_stat, lcs); c_copl_max_min = max(c_copl_max_min, lcmin);
        if (lbest < best_t2_at12) { best_t2_at12 = lbest; best_t2_at12_p = lbestp; }
        seeds_12.insert(seeds_12.end(), ls12.begin(), ls12.end());
        seeds_4min.insert(seeds_4min.end(), ls4m.begin(), ls4m.end());
    }
    sort(seeds_12.begin(), seeds_12.end(), [](const Cand& a, const Cand& b){ return a.score < b.score; });
    sort(seeds_4min.begin(), seeds_4min.end(), [](const Cand& a, const Cand& b){ return a.score < b.score; });

    cout << "\n[t=" << fixed << setprecision(1) << elapsed() << "s] CAMPAIGN A (500k Confocal) DONE:\n";
    cout << "  ALL confocal:      max_stat=" << c_max_stat << " max_min=" << c_max_min << " max_max=" << c_max_max
         << " | 12-pt seeds=" << seeds_12.size() << " 4-min seeds=" << seeds_4min.size()
         << " best_minDistT2@12=" << setprecision(6) << best_t2_at12 << "\n";
    cout << "  COPLANAR confocal: max_stat=" << c_copl_max_stat << " max_min=" << c_copl_max_min << "\n";
    cout << "  Confocal Morse table (all / coplanar):\n";
    for (int m=0;m<10;++m) for (int s=0;s<16;++s) for (int M=0;M<10;++M)
        if (c_morse[m][s][M] > 0)
            cout << "    (" << m << "," << s << "," << M << ") [tot=" << (m+s+M) << "]: "
                 << c_morse[m][s][M] << "  (coplanar: " << c_coplanar_morse[m][s][M] << ")\n";
    cout << flush;

    // ------------------------------------------------------------
    // CAMPAIGN B: Confocal Adversarial Root-Dragging (Exact T^2 Distance!)
    // Differential Evolution (pop=144, 250 gens) + 400 Nelder-Mead Polish
    // ------------------------------------------------------------
    cout << "\n[t=" << setprecision(1) << elapsed() << "s] CAMPAIGN B: Confocal DE + NM minimizing minDistT2...\n" << flush;
    auto eval_conf_stat_obj = [&](const vector<double>& x, bool copl, double max_e) -> double {
        Params p = clamp_params(x, true, copl, max_e);
        double d_coinc = fabs(p.a2 - 1.0) + fabs(p.e1 - p.e2) + fabs(sin(p.inc)) + fabs(sin(0.5*(p.Om + p.om)));
        if (d_coinc < 1e-3) return 100.0;
        SolveResult sr = solve_poly(p, false, false);
        if (!sr.converged || sr.cond_c8 < 1e-11) return 50.0;
        if (sr.n_real_t2 >= 14) {
            SolveResult full = solve_poly(p, true, true);
            if (full.morse_ok && full.n_stat >= 14) return -1e9 - full.n_stat;
            return 20.0 + full.min_dist_t2;
        }
        return sr.min_dist_t2 + 3.0 * max(0, 12 - sr.n_real_t2);
    };

    // Differential Evolution (2 islands: 3D confocal and Coplanar confocal)
    double best_de_t2 = best_t2_at12; Params best_de_p = best_t2_at12_p;
    for (int island = 0; island < 2; ++island) {
        bool copl = (island == 1);
        const int POP = 144, GENS = 220;
        vector<vector<double>> pop(POP);
        vector<double> fit(POP);
        mt19937_64 rng0(0xABCDEF1234567890ULL + island * 999);
        for (int i = 0; i < POP; ++i) {
            Params p0 = (!copl && i < (int)seeds_12.size()) ? seeds_12[i].p : random_params(rng0, copl ? 1 : (i % 8), true);
            pop[i] = to_vec(p0, true);
        }
        #pragma omp parallel for schedule(dynamic, 2)
        for (int i = 0; i < POP; ++i) fit[i] = eval_conf_stat_obj(pop[i], copl, 0.995);

        for (int gen = 0; gen < GENS; ++gen) {
            vector<vector<double>> next_pop = pop;
            vector<double> next_fit = fit;
            int best_i = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
            #pragma omp parallel for schedule(dynamic, 2)
            for (int i = 0; i < POP; ++i) {
                mt19937_64 rng(0x5555555555555555ULL ^ ((uint64_t)gen * 10007 + i * 7919 + island * 31));
                uniform_int_distribution<int> Ri(0, POP - 1);
                uniform_real_distribution<double> U(0.0, 1.0);
                int a, b, c;
                do { a = Ri(rng); } while (a == i);
                do { b = Ri(rng); } while (b == i || b == a);
                do { c = Ri(rng); } while (c == i || c == a || c == b);
                double F = 0.4 + 0.5 * U(rng);
                vector<double> cand = pop[i];
                int jrand = Ri(rng) % 6;
                for (int d = 0; d < 6; ++d) {
                    if (d == jrand || U(rng) < 0.8) {
                        if (gen % 2 == 0) cand[d] = pop[best_i][d] + F * (pop[a][d] - pop[b][d]);
                        else cand[d] = pop[a][d] + F * (pop[b][d] - pop[c][d]);
                    }
                }
                double fc = eval_conf_stat_obj(cand, copl, 0.995);
                if (fc < fit[i]) { next_pop[i] = cand; next_fit[i] = fc; }
            }
            pop = next_pop; fit = next_fit;
        }
        int bi = (int)(min_element(fit.begin(), fit.end()) - fit.begin());
        Params pb = clamp_params(pop[bi], true, copl, 0.995);
        // Polish top 18 DE individuals with Nelder-Mead
        vector<int> ord(POP); iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b){ return fit[a] < fit[b]; });
        double island_best = 1e9; Params island_p{};
        #pragma omp parallel for schedule(dynamic, 1)
        for (int k = 0; k < 36; ++k) {
            vector<double> step = {0.03, 0.03, 0.03, 0.06, copl ? 1e-9 : 0.06, 0.06};
            auto [v, xb] = nelder_mead(pop[ord[k]], step, [&](const vector<double>& x){ return eval_conf_stat_obj(x, copl, 0.995); }, 350);
            Params pf = clamp_params(xb, true, copl, 0.995);
            SolveResult sr = solve_poly(pf, true, true);
            if (sr.converged && sr.morse_ok) {
                lock_guard<mutex> lk(mtx);
                if (sr.n_stat >= 14 || sr.n_min >= 5) verify_and_report("SHOCK CONFOCAL DE+NM", pf);
                if (sr.n_stat >= 12 && sr.min_dist_t2 < island_best) { island_best = sr.min_dist_t2; island_p = pf; }
            }
        }
        cout << "  Island " << (copl ? "COPLANAR" : "3D-FULL ") << ": best fit=" << setprecision(6) << fit[bi]
             << " | best verified minDistT2@12=" << island_best << "\n";
        if (island_best < 1e8) verify_and_report(copl ? "BEST COPLANAR 12-PT" : "BEST 3D CONFOCAL 12-PT", island_p);
        else verify_and_report(copl ? "BEST COPLANAR DE" : "BEST 3D DE", pb);
        if (island_best < best_de_t2) { best_de_t2 = island_best; best_de_p = island_p; }
    }

    // ------------------------------------------------------------
    // CAMPAIGN C: Confocal Adversarial 5-Minima & 4-Maxima Hunt (DE + NM)
    // ------------------------------------------------------------
    cout << "\n[t=" << setprecision(1) << elapsed() << "s] CAMPAIGN C: Confocal 5-Minima & 4-Maxima Hunt...\n" << flush;
    {
        double best_sad_l1 = -1e9; Params best_sad_p{};
        int max_min_C = c_max_min, max_max_C = c_max_max;
        const int N_RUNS = 240;
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            mt19937_64 rng(0x94D049BB133111EBULL ^ (uint64_t)(tid * 1234567 + 19));
            double l_sad = -1e9; Params l_p{};
            int lmin = 0, lmax = 0;

            #pragma omp for schedule(dynamic, 2)
            for (int run = 0; run < N_RUNS; ++run) {
                bool copl = (run % 4 == 0);
                Params p0 = (!seeds_4min.empty() && run < (int)seeds_4min.size()*2)
                            ? seeds_4min[run % seeds_4min.size()].p
                            : (!seeds_12.empty() && run % 2 == 0 ? seeds_12[run % seeds_12.size()].p : random_params(rng, copl ? 1 : 7, true));
                if (copl) p0.inc = 0.0;
                int mode = run % 3; // 0: push saddle lam1->0 at 4-min, 1: pull complex pair at 4-min, 2: maximize n_max
                auto obj = [&](const vector<double>& x) -> double {
                    Params p = clamp_params(x, true, copl, 0.99);
                    double d_coinc = fabs(p.a2 - 1.0) + fabs(p.e1 - p.e2) + fabs(sin(p.inc)) + fabs(sin(0.5*(p.Om + p.om)));
                    if (d_coinc < 1e-3) return 100.0;
                    SolveResult sr = solve_poly(p, false, true);
                    if (!sr.converged || !sr.morse_ok) return 50.0;
                    if (sr.n_min >= 5) {
                        SolveResult full = solve_poly(p, true, true);
                        if (full.morse_ok && full.n_min >= 5) return -1e9 - full.n_min;
                        return 50.0;
                    }
                    if (mode == 0) return -sr.max_saddle_lam1 + 2.0 * max(0, 4 - sr.n_min);
                    if (mode == 1) return sr.min_dist_t2 + 2.0 * max(0, 4 - sr.n_min);
                    return -(double)sr.n_max + 0.1 * sr.min_dist_t2;
                };
                vector<double> step = {0.06, 0.06, 0.06, 0.12, copl ? 1e-9 : 0.12, 0.12};
                auto [v1, xb1] = nelder_mead(to_vec(p0, true), step, obj, 300);
                Params pf = clamp_params(xb1, true, copl, 0.99);
                SolveResult sr = solve_poly(pf, true, true);
                if (sr.converged && sr.morse_ok) {
                    lmin = max(lmin, sr.n_min); lmax = max(lmax, sr.n_max);
                    if (sr.n_min >= 5) { lock_guard<mutex> lk(mtx); verify_and_report("SHOCK CONFOCAL 5+ MIN", pf); }
                    if (sr.n_min >= 4 && sr.max_saddle_lam1 > l_sad) { l_sad = sr.max_saddle_lam1; l_p = pf; }
                }
            }
            lock_guard<mutex> lk(mtx);
            max_min_C = max(max_min_C, lmin); max_max_C = max(max_max_C, lmax);
            if (l_sad > best_sad_l1) { best_sad_l1 = l_sad; best_sad_p = l_p; }
        }
        cout << "  Campaign C DONE: max_min=" << max_min_C << " max_max=" << max_max_C
             << " best_sad_lam1@4min=" << setprecision(6) << best_sad_l1 << "\n";
        if (best_sad_l1 > -1e8) verify_and_report("CLOSEST 4-MIN SADDLE (CONFOCAL)", best_sad_p);
    }

    // ------------------------------------------------------------
    // CAMPAIGN D: NON-CONFOCAL Exploration + Adversarial 5-Minima Hunt!
    // ------------------------------------------------------------
    cout << "\n[t=" << setprecision(1) << elapsed() << "s] CAMPAIGN D: Non-Confocal 300k + Adversarial 5-Minima & 16-Pt Hunt...\n" << flush;
    long long nc_morse[10][16][10] = {{{0}}};
    int nc_max_stat = 0, nc_max_min = 0, nc_max_max = 0;
    vector<Params> nc_14_seeds, nc_16_seeds, nc_4min_seeds;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xBF58476D1CE4E5B9ULL ^ (uint64_t)(tid * 999983 + 123));
        long long lm[10][16][10] = {{{0}}};
        int ls = 0, lmin = 0, lmax = 0;
        vector<Params> l14, l16, l4m;
        #pragma omp for schedule(dynamic, 1024)
        for (int i = 0; i < 300000; ++i) {
            Params p = random_params(rng, i % 8, false);
            SolveResult sr = solve_poly(p, false, true);
            if (!sr.converged || !sr.morse_ok) continue;
            if (sr.n_min < 10 && sr.n_sad < 16 && sr.n_max < 10) lm[sr.n_min][sr.n_sad][sr.n_max]++;
            ls = max(ls, sr.n_stat); lmin = max(lmin, sr.n_min); lmax = max(lmax, sr.n_max);
            if (sr.n_min >= 5) {
                SolveResult full = solve_poly(p, true, true);
                if (full.morse_ok && full.n_min >= 5) {
                    lock_guard<mutex> lk(mtx);
                    verify_and_report("NON-CONFOCAL 5+ MIN SAMPLE!", p);
                }
            }
            if (sr.n_stat == 16 && l16.size() < 15) l16.push_back(p);
            if (sr.n_stat >= 14 && l14.size() < 25) l14.push_back(p);
            if (sr.n_min >= 4 && l4m.size() < 25) l4m.push_back(p);
        }
        lock_guard<mutex> lk(mtx);
        for (int a=0;a<10;++a) for (int b=0;b<16;++b) for (int c=0;c<10;++c) nc_morse[a][b][c] += lm[a][b][c];
        nc_max_stat = max(nc_max_stat, ls); nc_max_min = max(nc_max_min, lmin); nc_max_max = max(nc_max_max, lmax);
        nc_14_seeds.insert(nc_14_seeds.end(), l14.begin(), l14.end());
        nc_16_seeds.insert(nc_16_seeds.end(), l16.begin(), l16.end());
        nc_4min_seeds.insert(nc_4min_seeds.end(), l4m.begin(), l4m.end());
    }
    cout << "  Non-confocal 300k: max_stat=" << nc_max_stat << " max_min=" << nc_max_min << " max_max=" << nc_max_max
         << " | 14+ seeds=" << nc_14_seeds.size() << " 16-pt seeds=" << nc_16_seeds.size() << "\n";
    cout << "  Non-confocal Morse table:\n";
    for (int m=0;m<10;++m) for (int s=0;s<16;++s) for (int M=0;M<10;++M)
        if (nc_morse[m][s][M] > 0)
            cout << "    (" << m << "," << s << "," << M << ") [tot=" << (m+s+M) << "]: " << nc_morse[m][s][M] << "\n";

    // Adversarial hunt for 5+ local minima in NON-CONFOCAL ellipses!
    {
        int nc_adv_min = nc_max_min;
        double nc_best_sad = -1e9; Params nc_best_sad_p{};
        int n_runs = 200;
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            mt19937_64 rng(0x7777777777777777ULL ^ (uint64_t)(tid * 333333 + 5));
            int lmin = 0; double lsad = -1e9; Params lp{};
            #pragma omp for schedule(dynamic, 2)
            for (int run = 0; run < n_runs; ++run) {
                bool copl = (run % 4 == 0);
                Params p0 = (!nc_4min_seeds.empty() && run < (int)nc_4min_seeds.size())
                            ? nc_4min_seeds[run] : random_params(rng, copl ? 1 : (run % 8), false);
                if (copl) { p0.inc = 0.0; p0.dz = 0.0; }
                auto obj = [&](const vector<double>& x) -> double {
                    Params p = clamp_params(x, false, copl, 0.99);
                    SolveResult sr = solve_poly(p, false, true);
                    if (!sr.converged || !sr.morse_ok) return 50.0;
                    if (sr.n_min >= 5) {
                        SolveResult full = solve_poly(p, true, true);
                        if (full.morse_ok && full.n_min >= 5) return -1e9 - full.n_min;
                        return 50.0;
                    }
                    return -sr.max_saddle_lam1 + 2.0 * max(0, 4 - sr.n_min);
                };
                vector<double> step = {0.06, 0.06, 0.06, 0.12, copl ? 1e-9 : 0.12, 0.12, 0.08, 0.08, copl ? 1e-9 : 0.08};
                auto [v, xb] = nelder_mead(to_vec(p0, false), step, obj, 320);
                Params pf = clamp_params(xb, false, copl, 0.99);
                SolveResult sr = solve_poly(pf, true, true);
                if (sr.converged && sr.morse_ok) {
                    lmin = max(lmin, sr.n_min);
                    if (sr.n_min >= 5) { lock_guard<mutex> lk(mtx); verify_and_report("NON-CONFOCAL 5+ MIN FOUND!", pf); }
                    if (sr.n_min >= 4 && sr.max_saddle_lam1 > lsad) { lsad = sr.max_saddle_lam1; lp = pf; }
                }
            }
            lock_guard<mutex> lk(mtx);
            nc_adv_min = max(nc_adv_min, lmin);
            if (lsad > nc_best_sad) { nc_best_sad = lsad; nc_best_sad_p = lp; }
        }
        cout << "  Non-confocal adversarial 5-min hunt: max_min=" << nc_adv_min
             << " best_sad_lam1@4min=" << setprecision(6) << nc_best_sad << "\n";
        if (nc_best_sad > -1e8) verify_and_report("CLOSEST 4-MIN SADDLE (NON-CONFOCAL)", nc_best_sad_p);
    }

    // ------------------------------------------------------------
    // CAMPAIGN E: HOMOTOPY ||d|| -> 0 KEEPING >=14 STAT (AND ==16 STAT)!
    // ------------------------------------------------------------
    cout << "\n[t=" << setprecision(1) << elapsed() << "s] CAMPAIGN E: Homotopy ||d|| -> 0 keeping >=14 stat and ==16 stat...\n" << flush;
    for (int target_stat : {14, 16}) {
        const auto& pool = (target_stat == 16) ? nc_16_seeds : nc_14_seeds;
        if (pool.empty()) continue;
        int n_try = min((int)pool.size(), 90);
        double best_d = 1e9; Params best_p{};
        double best_d_reg = 1e9; Params best_p_reg{}; // with regularity a2>=0.1, e1,e2<=0.95

        #pragma omp parallel for schedule(dynamic, 1)
        for (int k = 0; k < n_try; ++k) {
            bool reg_constraint = (k % 2 == 1);
            double max_e = reg_constraint ? 0.95 : 0.995;
            double min_a2 = reg_constraint ? 0.1 : 0.005;
            Params p0 = pool[k];
            auto obj = [&](const vector<double>& x) -> double {
                Params p = clamp_params(x, false, false, max_e);
                if (p.a2 < min_a2) return 100.0;
                SolveResult sr = solve_poly(p, false, true);
                if (!sr.converged || !sr.morse_ok) return 100.0;
                double dn = sqrt(p.dx*p.dx + p.dy*p.dy + p.dz*p.dz);
                if (sr.n_stat >= target_stat) return dn;
                return 5.0 + dn + 2.0 * (target_stat - sr.n_stat) + sr.min_dist_t2;
            };
            vector<double> x = to_vec(p0, false);
            for (double sc : {0.12, 0.04, 0.012, 0.003}) {
                vector<double> step = {sc, sc, sc, 2*sc, 2*sc, 2*sc, sc, sc, sc};
                auto [v, xb] = nelder_mead(x, step, obj, 300);
                x = xb;
            }
            Params pf = clamp_params(x, false, false, max_e);
            if (pf.a2 < min_a2) continue;
            SolveResult sr = solve_poly(pf, true, true);
            if (sr.converged && sr.morse_ok && sr.n_stat >= target_stat) {
                double dn = sqrt(pf.dx*pf.dx + pf.dy*pf.dy + pf.dz*pf.dz);
                lock_guard<mutex> lk(mtx);
                if (dn < best_d) { best_d = dn; best_p = pf; }
                if (reg_constraint && dn < best_d_reg) { best_d_reg = dn; best_p_reg = pf; }
            }
        }
        cout << "  Target >=" << target_stat << " stat: min ||d|| (all)=" << setprecision(8) << best_d
             << " | min ||d|| (regular a2>=0.1, e<=0.95)=" << best_d_reg << "\n";
        if (best_d < 1e8) verify_and_report("MIN ||d|| FOR " + to_string(target_stat) + "+ STAT (ALL)", best_p);
        if (best_d_reg < 1e8) verify_and_report("MIN ||d|| FOR " + to_string(target_stat) + "+ STAT (REGULAR)", best_p_reg);
    }

    cout << "\n[t=" << setprecision(1) << elapsed() << "s] ALL CAMPAIGNS COMPLETE.\n" << flush;
    return 0;
}
