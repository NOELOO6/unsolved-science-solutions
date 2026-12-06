#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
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
    double a2;
    double e1;
    double e2;
    double Om;
    double inc;
    double om;
    double dx, dy, dz; // offset of focus 2 from focus 1 (0,0,0 for confocal)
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
    double cu[17], su[17];
    double cr[9][17], ci[9][17];
    long double cuL[17], suL[17];
    long double crL[9][17], ciL[9][17];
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

// Evaluate (R, Delta) at real u to check if a near-unit root can lift to real v
inline pair<double, double> R_delta_at(const EllipseGeom& g, double u) {
    double cu = cos(u), su = sin(u);
    Vec3 r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
    Vec3 r1m{g.w.x + g.a1.x*cu + g.b1.x*su, g.w.y + g.a1.y*cu + g.b1.y*su, g.w.z + g.a1.z*cu + g.b1.z*su};
    double A = -dot(g.a2, r1p);
    double B = -dot(g.b2, r1p);
    double C = dot(r1m, r1p);
    double R = A*A + B*B;
    return {R, R - C*C};
}

struct StatPoint {
    double u, v;
    double D;
    double lam1, lam2;
    int index; // 0=min, 1=saddle, 2=max, -1=degenerate
    double res_norm;
};

struct SolveResult {
    int n_unit_roots = 0;
    int n_stat = 0;
    int n_min = 0, n_sad = 0, n_max = 0, n_deg = 0;
    bool morse_ok = false;
    bool converged = false;
    double min_complex_logr = 1e9;       // smallest |log|z|| among ALL non-unit roots
    double min_liftable_logr = 1e9;      // smallest |log|z|| among non-unit roots with Delta(arg z) >= -0.05*R
    double second_complex_logr = 1e9;
    double max_saddle_lam1 = -1e9;
    double cond_c8 = 0.0;
    array<complex<double>, 16> roots;
    vector<StatPoint> pts;
};

// Strict 2D Newton in long double (normalized residuals!)
inline bool refine_uv_L(const EllipseGeomL& g, long double u, long double v, StatPoint& out) {
    for (int it = 0; it < 25; ++it) {
        long double cu = cosl(u), su = sinl(u);
        long double cv = cosl(v), sv = sinl(v);
        Vec3L r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
        Vec3L r1pp{-g.a1.x*cu - g.b1.x*su, -g.a1.y*cu - g.b1.y*su, -g.a1.z*cu - g.b1.z*su};
        Vec3L r2p{-g.a2.x*sv + g.b2.x*cv, -g.a2.y*sv + g.b2.y*cv, -g.a2.z*sv + g.b2.z*cv};
        Vec3L r2pp{-g.a2.x*cv - g.b2.x*sv, -g.a2.y*cv - g.b2.y*sv, -g.a2.z*cv - g.b2.z*sv};
        Vec3L diff{
            g.w.x + g.a1.x*cu + g.b1.x*su - g.a2.x*cv - g.b2.x*sv,
            g.w.y + g.a1.y*cu + g.b1.y*su - g.a2.y*cv - g.b2.y*sv,
            g.w.z + g.a1.z*cu + g.b1.z*su - g.a2.z*cv - g.b2.z*sv
        };
        long double f1 = dot(diff, r1p);
        long double f2 = -dot(diff, r2p);
        long double n1 = sqrtl(dot(r1p, r1p)), n2 = sqrtl(dot(r2p, r2p));
        long double nd = sqrtl(dot(diff, diff));
        long double s1 = max(1e-12L, n1 * max(1e-6L, nd));
        long double s2 = max(1e-12L, n2 * max(1e-6L, nd));
        long double res_norm = fabsl(f1)/s1 + fabsl(f2)/s2;

        long double huu = dot(r1p, r1p) + dot(diff, r1pp);
        long double hvv = dot(r2p, r2p) - dot(diff, r2pp);
        long double huv = -dot(r1p, r2p);
        long double det = huu*hvv - huv*huv;

        if (res_norm < 1e-14L && it >= 1) {
            long double tr = huu + hvv;
            long double disc = sqrtl(max(0.0L, (huu - hvv)*(huu - hvv) + 4.0L*huv*huv));
            long double l1 = 0.5L*(tr - disc), l2 = 0.5L*(tr + disc);
            out.u = (double)atan2l(sinl(u), cosl(u));
            out.v = (double)atan2l(sinl(v), cosl(v));
            out.D = (double)dot(diff, diff);
            out.lam1 = (double)l1; out.lam2 = (double)l2;
            out.res_norm = (double)res_norm;
            long double scale = max(1e-12L, max(fabsl(l1), fabsl(l2)));
            if (l1 > 1e-11L * scale) out.index = 0;
            else if (l2 < -1e-11L * scale) out.index = 2;
            else if (l1 < -1e-11L * scale && l2 > 1e-11L * scale) out.index = 1;
            else out.index = -1;
            return true;
        }
        if (fabsl(det) < 1e-26L) break;
        long double du = -(hvv*f1 - huv*f2) / det;
        long double dv = -(-huv*f1 + huu*f2) / det;
        long double step = hypotl(du, dv);
        if (step > 0.3L) { du *= 0.3L/step; dv *= 0.3L/step; }
        u += du; v += dv;
    }
    // Final strict check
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
    long double f1 = dot(diff, r1p);
    long double f2 = -dot(diff, r2p);
    long double n1 = sqrtl(dot(r1p, r1p)), n2 = sqrtl(dot(r2p, r2p));
    long double nd = sqrtl(dot(diff, diff));
    long double s1 = max(1e-12L, n1 * max(1e-6L, nd));
    long double s2 = max(1e-12L, n2 * max(1e-6L, nd));
    long double res_norm = fabsl(f1)/s1 + fabsl(f2)/s2;
    if (res_norm > 1e-11L) return false;

    long double huu = dot(r1p, r1p) + dot(diff, r1pp);
    long double hvv = dot(r2p, r2p) - dot(diff, r2pp);
    long double huv = -dot(r1p, r2p);
    long double tr = huu + hvv;
    long double disc = sqrtl(max(0.0L, (huu - hvv)*(huu - hvv) + 4.0L*huv*huv));
    long double l1 = 0.5L*(tr - disc), l2 = 0.5L*(tr + disc);
    out.u = (double)atan2l(sinl(u), cosl(u));
    out.v = (double)atan2l(sinl(v), cosl(v));
    out.D = (double)dot(diff, diff);
    out.lam1 = (double)l1; out.lam2 = (double)l2;
    out.res_norm = (double)res_norm;
    long double scale = max(1e-12L, max(fabsl(l1), fabsl(l2)));
    if (l1 > 1e-11L * scale) out.index = 0;
    else if (l2 < -1e-11L * scale) out.index = 2;
    else if (l1 < -1e-11L * scale && l2 > 1e-11L * scale) out.index = 1;
    else out.index = -1;
    return true;
}

inline double torus_dist(double u1, double v1, double u2, double v2) {
    double du = atan2(sin(u1 - u2), cos(u1 - u2));
    double dv = atan2(sin(v1 - v2), cos(v1 - v2));
    return hypot(du, dv);
}

SolveResult solve_fast(const Params& p, bool use_long_double = false, bool full_classify = true) {
    SolveResult sr;
    EllipseGeom g = build_geom(p, true);

    complex<long double> cL[17];
    long double maxc = 0.0L;
    if (use_long_double) {
        EllipseGeomL gL = build_geom_L(p, true);
        long double vals[17];
        for (int j = 0; j < 17; ++j) vals[j] = phi_at_L(gL, G_DFT.cuL[j], G_DFT.suL[j]);
        for (int k = 0; k <= 8; ++k) {
            long double re = 0.0L, im = 0.0L;
            for (int j = 0; j < 17; ++j) {
                re += vals[j] * G_DFT.crL[k][j];
                im += vals[j] * G_DFT.ciL[k][j];
            }
            cL[8 + k] = {re, im};
            cL[8 - k] = {re, -im};
            maxc = max(maxc, hypotl(re, im));
        }
    } else {
        double vals[17];
        for (int j = 0; j < 17; ++j) vals[j] = phi_at(g, G_DFT.cu[j], G_DFT.su[j]);
        for (int k = 0; k <= 8; ++k) {
            double re = 0.0, im = 0.0;
            for (int j = 0; j < 17; ++j) {
                re += vals[j] * G_DFT.cr[k][j];
                im += vals[j] * G_DFT.ci[k][j];
            }
            cL[8 + k] = {(long double)re, (long double)im};
            cL[8 - k] = {(long double)re, -(long double)im};
            maxc = max(maxc, (long double)hypot(re, im));
        }
    }

    if (maxc == 0.0L) return sr;
    for (int m = 0; m <= 16; ++m) cL[m] /= maxc;
    long double lc = abs(cL[16]);
    sr.cond_c8 = (double)lc;

    if (!use_long_double && lc < 1e-8L) {
        return solve_fast(p, true, full_classify);
    }
    if (lc < 1e-25L) return sr;

    complex<long double> inv_lc = 1.0L / cL[16];
    for (int m = 0; m <= 16; ++m) cL[m] *= inv_lc;

    if (!use_long_double) {
        complex<double> c[17];
        for (int m = 0; m <= 16; ++m) c[m] = {(double)cL[m].real(), (double)cL[m].imag()};
        complex<double> z[16];
        for (int i = 0; i < 16; ++i) {
            double rad = (i % 2 == 0) ? 0.93 : 1.07;
            double ang = TWO_PI * (i + 0.137) / 16.0;
            z[i] = {rad * cos(ang), rad * sin(ang)};
        }
        bool ok = false;
        for (int it = 0; it < 120; ++it) {
            double maxd = 0.0;
            for (int i = 0; i < 16; ++i) {
                complex<double> zi = z[i];
                if (norm(zi) <= 1.0) {
                    complex<double> pval = c[16], dpval = 0.0;
                    for (int m = 15; m >= 0; --m) {
                        dpval = dpval * zi + pval;
                        pval = pval * zi + c[m];
                    }
                    if (abs(pval) < 1e-15) continue;
                    complex<double> w = pval / dpval;
                    complex<double> sum = 0.0;
                    for (int j = 0; j < 16; ++j) if (j != i) sum += 1.0 / (zi - z[j]);
                    complex<double> dz = w / (1.0 - w * sum);
                    if (abs(dz) > 1.0) dz /= abs(dz);
                    z[i] -= dz;
                    maxd = max(maxd, abs(dz));
                } else {
                    complex<double> u = 1.0 / zi;
                    complex<double> q = c[0], dq = 0.0;
                    for (int m = 1; m <= 16; ++m) {
                        dq = dq * u + q;
                        q = q * u + c[m];
                    }
                    if (abs(q) < 1e-15) continue;
                    complex<double> w = zi / (16.0 - u * (dq / q));
                    complex<double> sum = 0.0;
                    for (int j = 0; j < 16; ++j) if (j != i) sum += 1.0 / (zi - z[j]);
                    complex<double> dz = w / (1.0 - w * sum);
                    double rel = abs(dz) / max(1.0, abs(zi));
                    if (rel > 0.5) dz *= 0.5 / rel;
                    z[i] -= dz;
                    maxd = max(maxd, rel);
                }
            }
            if (maxd < 1e-13) { ok = true; break; }
        }
        if (!ok) return solve_fast(p, true, full_classify);
        sr.converged = true;
        for (int i = 0; i < 16; ++i) sr.roots[i] = z[i];
    } else {
        complex<long double> z[16];
        for (int i = 0; i < 16; ++i) {
            long double rad = (i % 2 == 0) ? 0.93L : 1.07L;
            long double ang = TWO_PI_L * (i + 0.137L) / 16.0L;
            z[i] = {rad * cosl(ang), rad * sinl(ang)};
        }
        bool ok = false;
        for (int it = 0; it < 200; ++it) {
            long double maxd = 0.0L;
            for (int i = 0; i < 16; ++i) {
                complex<long double> zi = z[i];
                if (norm(zi) <= 1.0L) {
                    complex<long double> pval = cL[16], dpval = 0.0L;
                    for (int m = 15; m >= 0; --m) {
                        dpval = dpval * zi + pval;
                        pval = pval * zi + cL[m];
                    }
                    if (abs(pval) < 1e-18L) continue;
                    complex<long double> w = pval / dpval;
                    complex<long double> sum = 0.0L;
                    for (int j = 0; j < 16; ++j) if (j != i) sum += 1.0L / (zi - z[j]);
                    complex<long double> dz = w / (1.0L - w * sum);
                    if (abs(dz) > 1.0L) dz /= abs(dz);
                    z[i] -= dz;
                    maxd = max(maxd, abs(dz));
                } else {
                    complex<long double> u = 1.0L / zi;
                    complex<long double> q = cL[0], dq = 0.0L;
                    for (int m = 1; m <= 16; ++m) {
                        dq = dq * u + q;
                        q = q * u + cL[m];
                    }
                    if (abs(q) < 1e-18L) continue;
                    complex<long double> w = zi / (16.0L - u * (dq / q));
                    complex<long double> sum = 0.0L;
                    for (int j = 0; j < 16; ++j) if (j != i) sum += 1.0L / (zi - z[j]);
                    complex<long double> dz = w / (1.0L - w * sum);
                    long double rel = abs(dz) / max(1.0L, abs(zi));
                    if (rel > 0.5L) dz *= 0.5L / rel;
                    z[i] -= dz;
                    maxd = max(maxd, rel);
                }
            }
            if (maxd < 1e-16L) { ok = true; break; }
        }
        sr.converged = ok;
        for (int i = 0; i < 16; ++i) sr.roots[i] = {(double)z[i].real(), (double)z[i].imag()};
    }

    // Strict unit-circle threshold: 1e-7 in double, 1e-10 in long double
    double unit_tol = use_long_double ? 1e-10 : 1e-7;
    vector<double> logr_nonunit;
    vector<double> unit_u;
    for (int i = 0; i < 16; ++i) {
        double r = abs(sr.roots[i]);
        double lr = (r > 1e-300) ? fabs(log(r)) : 100.0;
        double u = arg(sr.roots[i]);
        if (lr < unit_tol) {
            sr.n_unit_roots++;
            unit_u.push_back(u);
        } else {
            logr_nonunit.push_back(lr);
            auto [R, Delta] = R_delta_at(g, u);
            if (R > 1e-6 && Delta > -0.05 * R) {
                sr.min_liftable_logr = min(sr.min_liftable_logr, lr);
            }
        }
    }
    sort(logr_nonunit.begin(), logr_nonunit.end());
    if (!logr_nonunit.empty()) sr.min_complex_logr = logr_nonunit[0];
    if (logr_nonunit.size() >= 3) sr.second_complex_logr = logr_nonunit[2];

    if (!full_classify) return sr;

    EllipseGeomL gL = build_geom_L(p, true);
    for (double u0 : unit_u) {
        long double cu = cosl(u0), su = sinl(u0);
        Vec3L r1p{-gL.a1.x*su + gL.b1.x*cu, -gL.a1.y*su + gL.b1.y*cu, -gL.a1.z*su + gL.b1.z*cu};
        Vec3L r1m{gL.w.x + gL.a1.x*cu + gL.b1.x*su, gL.w.y + gL.a1.y*cu + gL.b1.y*su, gL.w.z + gL.a1.z*cu + gL.b1.z*su};
        long double A = -dot(gL.a2, r1p);
        long double B = -dot(gL.b2, r1p);
        long double C = dot(r1m, r1p);
        long double R = A*A + B*B;
        vector<long double> v_cands;
        if (R > 1e-14L) {
            long double disc = R - C*C;
            if (disc >= -1e-6L * R) {
                long double sd = sqrtl(max(0.0L, disc));
                long double X1 = (-A*C - B*sd)/R, Y1 = (-B*C + A*sd)/R;
                long double X2 = (-A*C + B*sd)/R, Y2 = (-B*C - A*sd)/R;
                v_cands.push_back(atan2l(Y1, X1));
                v_cands.push_back(atan2l(Y2, X2));
            }
        } else {
            for (int k = 0; k < 8; ++k) v_cands.push_back(TWO_PI_L * k / 8.0L);
        }
        for (long double v0 : v_cands) {
            StatPoint sp;
            if (refine_uv_L(gL, (long double)u0, v0, sp)) {
                bool dup = false;
                for (const auto& q : sr.pts) {
                    if (torus_dist(q.u, q.v, sp.u, sp.v) < 1e-5) { dup = true; break; }
                }
                if (!dup) sr.pts.push_back(sp);
            }
        }
    }

    sr.n_stat = (int)sr.pts.size();
    for (const auto& sp : sr.pts) {
        if (sp.index == 0) sr.n_min++;
        else if (sp.index == 1) {
            sr.n_sad++;
            if (sp.lam1 > sr.max_saddle_lam1) sr.max_saddle_lam1 = sp.lam1;
        }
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
            long double u = TWO_PI_L * (i + 0.37L) / gridN;
            long double v = TWO_PI_L * (j + 0.61L) / gridN;
            StatPoint sp;
            if (refine_uv_L(gL, u, v, sp)) {
                bool dup = false;
                for (const auto& q : sr.pts) {
                    if (torus_dist(q.u, q.v, sp.u, sp.v) < 1e-5) { dup = true; break; }
                }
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
        auto r1 = mul_poly(rk, {1.0L, 0.0L, -1.0L});
        auto i1 = mul_poly(ik, {0.0L, 2.0L});
        auto r2 = mul_poly(rk, {0.0L, 2.0L});
        auto i2 = mul_poly(ik, {1.0L, 0.0L, -1.0L});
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

    auto sign_changes = [&](bool pos_inf) {
        int prev = 0, ch = 0;
        for (const auto& P : chain) {
            int deg = (int)P.size() - 1;
            long double v = P.back();
            if (!pos_inf && (deg % 2 == 1)) v = -v;
            int s = (v > 0.0L) ? 1 : ((v < 0.0L) ? -1 : 0);
            if (s != 0) {
                if (prev != 0 && s != prev) ch++;
                prev = s;
            }
        }
        return ch;
    };
    return sign_changes(false) - sign_changes(true);
}

string fmt_params(const Params& p) {
    ostringstream oss;
    oss << fixed << setprecision(12)
        << "a2=" << p.a2 << " e1=" << p.e1 << " e2=" << p.e2
        << " Om=" << p.Om << " inc=" << p.inc << " om=" << p.om;
    if (p.dx != 0.0 || p.dy != 0.0 || p.dz != 0.0) {
        oss << " d=(" << p.dx << "," << p.dy << "," << p.dz << ")";
    }
    return oss.str();
}

Params clamp_params(const vector<double>& x, bool confocal, bool coplanar_lock = false, double max_e = 0.999) {
    Params p;
    auto clampd = [](double v, double lo, double hi) { return max(lo, min(hi, v)); };
    p.a2  = clampd(x[0], 1e-4, 1.0);
    p.e1  = clampd(x[1], 1e-4, max_e);
    p.e2  = clampd(x[2], 1e-4, max_e);
    p.Om  = x[3];
    p.inc = coplanar_lock ? 0.0 : clampd(x[4], 0.0, PI);
    p.om  = x[5];
    if (confocal) {
        p.dx = p.dy = p.dz = 0.0;
    } else {
        p.dx = clampd(x[6], -3.0, 3.0);
        p.dy = clampd(x[7], -3.0, 3.0);
        p.dz = clampd(x[8], -3.0, 3.0);
    }
    return p;
}

vector<double> to_vec(const Params& p, bool confocal) {
    if (confocal) return {p.a2, p.e1, p.e2, p.Om, p.inc, p.om};
    return {p.a2, p.e1, p.e2, p.Om, p.inc, p.om, p.dx, p.dy, p.dz};
}

template <typename ObjFn>
pair<double, vector<double>> nelder_mead(vector<double> x0, const vector<double>& step, ObjFn obj, int max_iter = 450) {
    int n = (int)x0.size();
    vector<vector<double>> sim(n + 1, x0);
    vector<double> f(n + 1);
    f[0] = obj(sim[0]);
    for (int i = 0; i < n; ++i) {
        sim[i + 1][i] += step[i];
        f[i + 1] = obj(sim[i + 1]);
    }
    vector<int> idx(n + 1);
    iota(idx.begin(), idx.end(), 0);

    for (int it = 0; it < max_iter; ++it) {
        sort(idx.begin(), idx.end(), [&](int a, int b) { return f[a] < f[b]; });
        int best = idx[0], worst = idx[n], sec_worst = idx[n - 1];
        if (f[best] < -1e8) break;
        if (fabs(f[worst] - f[best]) < 1e-13) break;

        vector<double> cen(n, 0.0);
        for (int k = 0; k < n; ++k)
            for (int d = 0; d < n; ++d) cen[d] += sim[idx[k]][d];
        for (int d = 0; d < n; ++d) cen[d] /= n;

        vector<double> xr(n);
        for (int d = 0; d < n; ++d) xr[d] = cen[d] + 1.0 * (cen[d] - sim[worst][d]);
        double fr = obj(xr);

        if (fr < f[sec_worst] && fr >= f[best]) {
            sim[worst] = xr; f[worst] = fr;
        } else if (fr < f[best]) {
            vector<double> xe(n);
            for (int d = 0; d < n; ++d) xe[d] = cen[d] + 2.0 * (xr[d] - cen[d]);
            double fe = obj(xe);
            if (fe < fr) { sim[worst] = xe; f[worst] = fe; }
            else { sim[worst] = xr; f[worst] = fr; }
        } else {
            vector<double> xc(n);
            if (fr < f[worst]) {
                for (int d = 0; d < n; ++d) xc[d] = cen[d] + 0.5 * (xr[d] - cen[d]);
            } else {
                for (int d = 0; d < n; ++d) xc[d] = cen[d] + 0.5 * (sim[worst][d] - cen[d]);
            }
            double fc = obj(xc);
            if (fc < min(fr, f[worst])) {
                sim[worst] = xc; f[worst] = fc;
            } else {
                for (int k = 1; k <= n; ++k) {
                    int id = idx[k];
                    for (int d = 0; d < n; ++d) sim[id][d] = sim[best][d] + 0.5 * (sim[id][d] - sim[best][d]);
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
    p.Om = TWO_PI * U(rng);
    p.om = TWO_PI * U(rng);
    p.inc = PI * U(rng);
    p.a2 = 0.05 + 0.95 * U(rng);
    p.e1 = 0.05 + 0.94 * U(rng);
    p.e2 = 0.05 + 0.94 * U(rng);

    switch (regime) {
        case 0: break;
        case 1: p.inc = 0.0; break;
        case 2: p.inc = 0.05 * U(rng); break;
        case 3: p.inc = PI * 0.5 + (U(rng) - 0.5) * 0.1; break;
        case 4:
            p.e1 = 1.0 - pow(10.0, -1.0 - 2.5 * U(rng));
            p.e2 = 1.0 - pow(10.0, -1.0 - 2.5 * U(rng));
            break;
        case 5:
            p.a2 = 0.9 + 0.1 * U(rng);
            p.e1 = 0.6 + 0.39 * U(rng);
            p.e2 = 0.6 + 0.39 * U(rng);
            break;
        case 6:
            p.a2 = pow(10.0, -3.0 + 2.0 * U(rng));
            p.e1 = 0.5 + 0.49 * U(rng);
            p.e2 = 0.5 + 0.49 * U(rng);
            break;
        case 7:
            p.inc = 0.15 * U(rng);
            p.om = -p.Om + (U(rng) < 0.5 ? 0.0 : PI) + (U(rng) - 0.5) * 0.3;
            p.e1 = 0.4 + 0.58 * U(rng);
            p.e2 = 0.4 + 0.58 * U(rng);
            p.a2 = 0.4 + 0.6 * U(rng);
            break;
    }
    if (!confocal) {
        double scale = (U(rng) < 0.5) ? 0.5 : 1.5;
        p.dx = (2.0 * U(rng) - 1.0) * scale;
        p.dy = (2.0 * U(rng) - 1.0) * scale;
        p.dz = (regime == 1) ? 0.0 : (2.0 * U(rng) - 1.0) * scale;
    }
    return p;
}

void verify_and_report(const string& tag, const Params& p, const SolveResult& sr_fast) {
    SolveResult srL = solve_fast(p, true, true);
    int sturm = sturm_real_roots_L(p, 0.314159L);
    int sturm2 = sturm_real_roots_L(p, 1.234567L);
    SolveResult sr2d = solve_2d_grid(p, 56);
    cout << "==========================================================\n";
    cout << "[" << tag << "] " << fmt_params(p) << "\n";
    cout << "  Fast:  unit=" << sr_fast.n_unit_roots << " stat=" << sr_fast.n_stat
         << " (min=" << sr_fast.n_min << ", sad=" << sr_fast.n_sad << ", max=" << sr_fast.n_max << ", deg=" << sr_fast.n_deg << ")"
         << " min_logr=" << setprecision(6) << sr_fast.min_complex_logr
         << " lift_logr=" << sr_fast.min_liftable_logr << "\n";
    cout << "  LongD: unit=" << srL.n_unit_roots << " stat=" << srL.n_stat
         << " (min=" << srL.n_min << ", sad=" << srL.n_sad << ", max=" << srL.n_max << ", deg=" << srL.n_deg << ")"
         << " morse=" << (srL.morse_ok ? "OK" : "FAIL")
         << " min_logr=" << srL.min_complex_logr << " lift_logr=" << srL.min_liftable_logr << "\n";
    cout << "  Sturm: shift1=" << sturm << " shift2=" << sturm2 << "\n";
    cout << "  2DGrid: stat=" << sr2d.n_stat
         << " (min=" << sr2d.n_min << ", sad=" << sr2d.n_sad << ", max=" << sr2d.n_max << ", deg=" << sr2d.n_deg << ")\n";
    cout << "==========================================================\n" << flush;
}

struct Candidate {
    double score;
    Params p;
    int n_unit, n_stat, n_min, n_sad, n_max;
    double min_logr, lift_logr, max_sad_l1;
};

int main(int argc, char** argv) {
    int n_samples_confocal = 500000;
    int n_samples_nonconf = 300000;
    int n_nm_stat = 800;
    int n_nm_min = 600;
    int n_nm_nonconf = 400;
    if (argc >= 2 && string(argv[1]) == "--heavy") {
        n_samples_confocal = 2000000;
        n_samples_nonconf = 600000;
        n_nm_stat = 2400;
        n_nm_min = 1800;
        n_nm_nonconf = 800;
    }

    cout << "Albouy-Cabral-Santos Problem 8 Adversarial Hunter v2 (Strict LongDouble + DE + Homotopy)\n";
    cout << "OpenMP threads: " << omp_get_max_threads() << "\n" << flush;

    mutex mtx;
    // ------------------------------------------------------------
    // CAMPAIGN A: Stratified Confocal Sampling
    // ------------------------------------------------------------
    cout << "\n--- CAMPAIGN A: Confocal Stratified Sampling (" << n_samples_confocal << " configs) ---\n" << flush;
    int best_conf_unit = 0, best_conf_stat = 0, best_conf_min = 0, best_conf_max = 0;
    double best_conf_lift_at12 = 1e9;
    Params best_conf_lift_p{};
    vector<Candidate> seeds_12, seeds_4min;
    long long morse_hist[10][16][10] = {{{0}}};
    long long unit_hist[17] = {0};
    Params ex_451{}, ex_264{}, ex_462{};
    bool has_451 = false, has_264 = false, has_462 = false;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ (uint64_t)(tid * 1000003 + 42));
        long long loc_morse[10][16][10] = {{{0}}};
        long long loc_unit[17] = {0};
        vector<Candidate> loc_s12, loc_s4m;
        int l_u = 0, l_s = 0, l_min = 0, l_max = 0;
        double l_lift = 1e9; Params l_lift_p{};

        #pragma omp for schedule(dynamic, 1024)
        for (int i = 0; i < n_samples_confocal; ++i) {
            Params p = random_params(rng, i % 8, true);
            SolveResult sr = solve_fast(p, false, true);
            if (!sr.converged) continue;
            if (sr.n_unit_roots >= 0 && sr.n_unit_roots <= 16) loc_unit[sr.n_unit_roots]++;
            if (!sr.morse_ok) continue;
            if (sr.n_min < 10 && sr.n_sad < 16 && sr.n_max < 10) loc_morse[sr.n_min][sr.n_sad][sr.n_max]++;
            l_u = max(l_u, sr.n_unit_roots);
            l_s = max(l_s, sr.n_stat);
            l_min = max(l_min, sr.n_min);
            l_max = max(l_max, sr.n_max);

            if (sr.n_min == 4 && sr.n_sad == 5 && sr.n_max == 1 && !has_451) {
                lock_guard<mutex> lk(mtx);
                if (!has_451) { has_451 = true; ex_451 = p; }
            }
            if (sr.n_min == 2 && sr.n_sad == 6 && sr.n_max == 4 && !has_264) {
                lock_guard<mutex> lk(mtx);
                if (!has_264) { has_264 = true; ex_264 = p; }
            }
            if (sr.n_min == 4 && sr.n_sad == 6 && sr.n_max == 2 && !has_462) {
                lock_guard<mutex> lk(mtx);
                if (!has_462) { has_462 = true; ex_462 = p; }
            }

            if (sr.n_stat >= 14 || sr.n_min >= 5) {
                SolveResult full = solve_fast(p, true, true);
                if (full.morse_ok && (full.n_stat >= 14 || full.n_min >= 5)) {
                    lock_guard<mutex> lk(mtx);
                    verify_and_report("SHOCK CONFOCAL SAMPLE", p, full);
                }
            }
            if (sr.n_stat >= 12) {
                if (sr.min_liftable_logr < l_lift) { l_lift = sr.min_liftable_logr; l_lift_p = p; }
                if ((int)loc_s12.size() < 60 || sr.min_liftable_logr < loc_s12.back().score) {
                    loc_s12.push_back({sr.min_liftable_logr, p, sr.n_unit_roots, sr.n_stat, sr.n_min, sr.n_sad, sr.n_max, sr.min_complex_logr, sr.min_liftable_logr, sr.max_saddle_lam1});
                    sort(loc_s12.begin(), loc_s12.end(), [](const Candidate& a, const Candidate& b){ return a.score < b.score; });
                    if (loc_s12.size() > 60) loc_s12.pop_back();
                }
            }
            if (sr.n_min >= 4) {
                if ((int)loc_s4m.size() < 60 || -sr.max_saddle_lam1 < loc_s4m.back().score) {
                    loc_s4m.push_back({-sr.max_saddle_lam1, p, sr.n_unit_roots, sr.n_stat, sr.n_min, sr.n_sad, sr.n_max, sr.min_complex_logr, sr.min_liftable_logr, sr.max_saddle_lam1});
                    sort(loc_s4m.begin(), loc_s4m.end(), [](const Candidate& a, const Candidate& b){ return a.score < b.score; });
                    if (loc_s4m.size() > 60) loc_s4m.pop_back();
                }
            }
        }
        lock_guard<mutex> lk(mtx);
        for (int a = 0; a < 10; ++a)
            for (int b = 0; b < 16; ++b)
                for (int c = 0; c < 10; ++c) morse_hist[a][b][c] += loc_morse[a][b][c];
        for (int k = 0; k <= 16; ++k) unit_hist[k] += loc_unit[k];
        best_conf_unit = max(best_conf_unit, l_u);
        best_conf_stat = max(best_conf_stat, l_s);
        best_conf_min = max(best_conf_min, l_min);
        best_conf_max = max(best_conf_max, l_max);
        if (l_lift < best_conf_lift_at12) { best_conf_lift_at12 = l_lift; best_conf_lift_p = l_lift_p; }
        seeds_12.insert(seeds_12.end(), loc_s12.begin(), loc_s12.end());
        seeds_4min.insert(seeds_4min.end(), loc_s4m.begin(), loc_s4m.end());
    }

    sort(seeds_12.begin(), seeds_12.end(), [](const Candidate& a, const Candidate& b){ return a.score < b.score; });
    sort(seeds_4min.begin(), seeds_4min.end(), [](const Candidate& a, const Candidate& b){ return a.score < b.score; });

    cout << "Confocal Sampling Summary:\n";
    cout << "  max unit_roots=" << best_conf_unit << " max stat=" << best_conf_stat
         << " max min=" << best_conf_min << " max max=" << best_conf_max << "\n";
    cout << "  Morse signatures (min, sad, max) -> count:\n";
    for (int m = 0; m < 10; ++m)
        for (int s = 0; s < 16; ++s)
            for (int M = 0; M < 10; ++M)
                if (morse_hist[m][s][M] > 0)
                    cout << "    (" << m << ", " << s << ", " << M << ") [tot=" << (m+s+M) << "]: " << morse_hist[m][s][M] << "\n";
    cout << "  Harvested 12-pt seeds: " << seeds_12.size() << " (best lift_logr=" << best_conf_lift_at12 << ")\n";
    cout << "  Harvested 4-min seeds: " << seeds_4min.size() << "\n";
    if (has_451) cout << "  Example (4,5,1): " << fmt_params(ex_451) << "\n";
    if (has_264) cout << "  Example (2,6,4): " << fmt_params(ex_264) << "\n";
    if (has_462) cout << "  Example (4,6,2): " << fmt_params(ex_462) << "\n" << flush;

    // ------------------------------------------------------------
    // CAMPAIGN B: Confocal Adversarial Root-Dragging (NM + DE)
    // ------------------------------------------------------------
    cout << "\n--- CAMPAIGN B: Confocal Adversarial Root-Dragging (" << n_nm_stat << " NM runs) ---\n" << flush;
    double best_lift_12 = 1e9;
    Params best_lift_12_p{};
    SolveResult best_lift_12_sr;
    int max_stat_B = best_conf_stat, max_min_B = best_conf_min;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xD1B54A32D192ED03ULL ^ (uint64_t)(tid * 2654435761ULL + 7));
        uniform_real_distribution<double> U(0.0, 1.0);
        double l_lift = 1e9; Params l_p{}; SolveResult l_sr;
        int l_s = 0, l_m = 0;

        #pragma omp for schedule(dynamic, 4)
        for (int run = 0; run < n_nm_stat; ++run) {
            bool coplanar_lock = (run % 5 == 0);
            double max_e = (run % 3 == 0) ? 0.999 : 0.99;
            Params p0;
            if (!seeds_12.empty() && run < (int)seeds_12.size() * 2) {
                p0 = seeds_12[run % seeds_12.size()].p;
                if (coplanar_lock) p0.inc = 0.0;
                if (run >= (int)seeds_12.size()) {
                    p0.a2 = max(0.01, min(0.999, p0.a2 + (U(rng)-0.5)*0.12));
                    p0.e1 = max(0.01, min(max_e, p0.e1 + (U(rng)-0.5)*0.12));
                    p0.e2 = max(0.01, min(max_e, p0.e2 + (U(rng)-0.5)*0.12));
                    p0.Om += (U(rng)-0.5)*0.25;
                    p0.om += (U(rng)-0.5)*0.25;
                    if (!coplanar_lock) p0.inc = max(0.0, min(PI, p0.inc + (U(rng)-0.5)*0.25));
                }
            } else {
                p0 = random_params(rng, coplanar_lock ? 1 : (run % 8), true);
            }

            bool printed_hit = false;
            int mode = run % 3;
            auto obj = [&](const vector<double>& x) -> double {
                Params p = clamp_params(x, true, coplanar_lock, max_e);
                double d_coinc = fabs(p.a2 - 1.0) + fabs(p.e1 - p.e2) + fabs(sin(p.inc)) + fabs(sin(0.5*(p.Om + p.om)));
                if (d_coinc < 1e-4) return 100.0;
                SolveResult sr = solve_fast(p, false, false);
                if (!sr.converged || sr.cond_c8 < 1e-12) return 50.0;
                if (sr.n_unit_roots >= 14) {
                    SolveResult full = solve_fast(p, true, true);
                    if (full.morse_ok && full.n_stat >= 14) {
                        if (!printed_hit) {
                            printed_hit = true;
                            lock_guard<mutex> lk(mtx);
                            verify_and_report("SHOCK CONFOCAL 14+ STAT", p, full);
                        }
                        return -1e9 - full.n_stat;
                    }
                    // If unit>=14 was just an R=0 ghost (stat<=12), penalize!
                    return 20.0 + full.min_liftable_logr;
                }
                double target = (mode == 0) ? sr.min_liftable_logr
                              : (mode == 1) ? sr.min_complex_logr
                              : (sr.min_liftable_logr + 0.5 * sr.second_complex_logr);
                if (target > 1e8) target = sr.min_complex_logr + 5.0;
                return target + 4.0 * max(0, 12 - sr.n_unit_roots);
            };

            vector<double> x0 = to_vec(p0, true);
            vector<double> step = {0.08, 0.08, 0.08, 0.15, coplanar_lock ? 1e-9 : 0.15, 0.15};
            auto [v1, xb1] = nelder_mead(x0, step, obj, 450);
            vector<double> step2 = {0.01, 0.01, 0.01, 0.02, coplanar_lock ? 1e-9 : 0.02, 0.02};
            auto [v2, xb2] = nelder_mead(xb1, step2, obj, 350);

            Params pf = clamp_params(xb2, true, coplanar_lock, max_e);
            SolveResult sr = solve_fast(pf, true, true);
            if (sr.converged && sr.morse_ok) {
                l_s = max(l_s, sr.n_stat);
                l_m = max(l_m, sr.n_min);
                if (sr.n_stat >= 14 || sr.n_min >= 5) {
                    lock_guard<mutex> lk(mtx);
                    verify_and_report("SHOCK CONFOCAL B-FINAL", pf, sr);
                }
                if (sr.n_stat >= 12 && sr.min_liftable_logr < l_lift) {
                    l_lift = sr.min_liftable_logr; l_p = pf; l_sr = sr;
                }
            }
        }
        lock_guard<mutex> lk(mtx);
        max_stat_B = max(max_stat_B, l_s);
        max_min_B = max(max_min_B, l_m);
        if (l_lift < best_lift_12) { best_lift_12 = l_lift; best_lift_12_p = l_p; best_lift_12_sr = l_sr; }
    }
    cout << "Campaign B Summary: max stat=" << max_stat_B << " max min=" << max_min_B
         << " best liftable_logr at 12-pt=" << best_lift_12 << "\n" << flush;
    if (best_lift_12 < 1e8) verify_and_report("CLOSEST 12-PT LIFTABLE ROOT (CONFOCAL)", best_lift_12_p, best_lift_12_sr);

    // ------------------------------------------------------------
    // CAMPAIGN C: Confocal Adversarial 5-Minima Hunt
    // ------------------------------------------------------------
    cout << "\n--- CAMPAIGN C: Confocal Adversarial 5-Minima Hunt (" << n_nm_min << " NM runs) ---\n" << flush;
    double best_sad_l1 = -1e9;
    Params best_sad_p{};
    SolveResult best_sad_sr;
    int max_min_C = max_min_B;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0x94D049BB133111EBULL ^ (uint64_t)(tid * 11400714819323198485ULL + 19));
        double l_sad = -1e9; Params l_p{}; SolveResult l_sr;
        int l_m = 0;

        #pragma omp for schedule(dynamic, 4)
        for (int run = 0; run < n_nm_min; ++run) {
            bool coplanar_lock = (run % 4 == 0);
            double max_e = (run % 3 == 0) ? 0.995 : 0.98;
            Params p0;
            if (!seeds_4min.empty() && run < (int)seeds_4min.size() * 2) {
                p0 = seeds_4min[run % seeds_4min.size()].p;
                if (coplanar_lock) p0.inc = 0.0;
            } else if (!seeds_12.empty() && run % 2 == 0) {
                p0 = seeds_12[run % seeds_12.size()].p;
                if (coplanar_lock) p0.inc = 0.0;
            } else {
                p0 = random_params(rng, coplanar_lock ? 1 : (run % 8), true);
            }

            bool printed = false;
            int mode = run % 2;
            auto obj = [&](const vector<double>& x) -> double {
                Params p = clamp_params(x, true, coplanar_lock, max_e);
                double d_coinc = fabs(p.a2 - 1.0) + fabs(p.e1 - p.e2) + fabs(sin(p.inc)) + fabs(sin(0.5*(p.Om + p.om)));
                if (d_coinc < 1e-4) return 100.0;
                SolveResult sr = solve_fast(p, false, true);
                if (!sr.converged || !sr.morse_ok) return 50.0;
                if (sr.n_min >= 5) {
                    SolveResult full = solve_fast(p, true, true);
                    if (full.morse_ok && full.n_min >= 5) {
                        if (!printed) {
                            printed = true;
                            lock_guard<mutex> lk(mtx);
                            verify_and_report("SHOCK CONFOCAL 5+ MINIMA", p, full);
                        }
                        return -1e9 - full.n_min;
                    }
                    return 50.0;
                }
                if (mode == 0) return -sr.max_saddle_lam1 + 2.0 * max(0, 4 - sr.n_min);
                else return min(sr.min_liftable_logr, sr.min_complex_logr + 5.0) + 2.0 * max(0, 4 - sr.n_min);
            };

            vector<double> x0 = to_vec(p0, true);
            vector<double> step = {0.07, 0.07, 0.07, 0.14, coplanar_lock ? 1e-9 : 0.14, 0.14};
            auto [v1, xb1] = nelder_mead(x0, step, obj, 350);
            vector<double> step2 = {0.01, 0.01, 0.01, 0.02, coplanar_lock ? 1e-9 : 0.02, 0.02};
            auto [v2, xb2] = nelder_mead(xb1, step2, obj, 250);

            Params pf = clamp_params(xb2, true, coplanar_lock, max_e);
            SolveResult sr = solve_fast(pf, true, true);
            if (sr.converged && sr.morse_ok) {
                l_m = max(l_m, sr.n_min);
                if (sr.n_min >= 4 && sr.max_saddle_lam1 > l_sad) {
                    l_sad = sr.max_saddle_lam1; l_p = pf; l_sr = sr;
                }
                if (sr.n_min >= 5) {
                    lock_guard<mutex> lk(mtx);
                    verify_and_report("SHOCK CONFOCAL 5+ MINIMA FINAL", pf, sr);
                }
            }
        }
        lock_guard<mutex> lk(mtx);
        max_min_C = max(max_min_C, l_m);
        if (l_sad > best_sad_l1) { best_sad_l1 = l_sad; best_sad_p = l_p; best_sad_sr = l_sr; }
    }
    cout << "Campaign C Summary: max min=" << max_min_C << " best max_saddle_lam1 at 4-min=" << best_sad_l1 << "\n" << flush;
    if (best_sad_l1 > -1e8) verify_and_report("CLOSEST 4-MIN SADDLE (CONFOCAL)", best_sad_p, best_sad_sr);

    // ------------------------------------------------------------
    // CAMPAIGN D: NON-CONFOCAL Exploration + Homotopy d -> 0
    // ------------------------------------------------------------
    cout << "\n--- CAMPAIGN D: Non-Confocal Exploration (" << n_samples_nonconf << " samples + " << n_nm_nonconf << " NM runs) ---\n" << flush;
    int nc_max_stat = 0, nc_max_min = 0, nc_max_max = 0;
    Params nc_best_stat_p{}, nc_best_min_p{};
    SolveResult nc_best_stat_sr, nc_best_min_sr;
    long long nc_morse_hist[10][16][10] = {{{0}}};
    vector<Candidate> nc_seeds;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xBF58476D1CE4E5B9ULL ^ (uint64_t)(tid * 999983 + 123));
        long long loc_m[10][16][10] = {{{0}}};
        int l_s = 0, l_min = 0, l_max = 0;
        Params l_sp{}, l_mp{};
        SolveResult l_ssr, l_msr;
        vector<Candidate> l_seeds;

        #pragma omp for schedule(dynamic, 1024)
        for (int i = 0; i < n_samples_nonconf; ++i) {
            Params p = random_params(rng, i % 8, false);
            SolveResult sr = solve_fast(p, false, true);
            if (!sr.converged || !sr.morse_ok) continue;
            if (sr.n_min < 10 && sr.n_sad < 16 && sr.n_max < 10) loc_m[sr.n_min][sr.n_sad][sr.n_max]++;
            if (sr.n_stat > l_s) { l_s = sr.n_stat; l_sp = p; l_ssr = sr; }
            if (sr.n_min > l_min) { l_min = sr.n_min; l_mp = p; l_msr = sr; }
            if (sr.n_max > l_max) l_max = sr.n_max;
            if (sr.n_stat >= 12) {
                double sc = sr.min_liftable_logr - 10.0 * sr.n_stat;
                if ((int)l_seeds.size() < 40 || sc < l_seeds.back().score) {
                    l_seeds.push_back({sc, p, sr.n_unit_roots, sr.n_stat, sr.n_min, sr.n_sad, sr.n_max, sr.min_complex_logr, sr.min_liftable_logr, sr.max_saddle_lam1});
                    sort(l_seeds.begin(), l_seeds.end(), [](const Candidate& a, const Candidate& b){ return a.score < b.score; });
                    if (l_seeds.size() > 40) l_seeds.pop_back();
                }
            }
        }
        lock_guard<mutex> lk(mtx);
        for (int a = 0; a < 10; ++a)
            for (int b = 0; b < 16; ++b)
                for (int c = 0; c < 10; ++c) nc_morse_hist[a][b][c] += loc_m[a][b][c];
        if (l_s > nc_max_stat) { nc_max_stat = l_s; nc_best_stat_p = l_sp; nc_best_stat_sr = l_ssr; }
        if (l_min > nc_max_min) { nc_max_min = l_min; nc_best_min_p = l_mp; nc_best_min_sr = l_msr; }
        nc_max_max = max(nc_max_max, l_max);
        nc_seeds.insert(nc_seeds.end(), l_seeds.begin(), l_seeds.end());
    }
    sort(nc_seeds.begin(), nc_seeds.end(), [](const Candidate& a, const Candidate& b){ return a.score < b.score; });

    vector<Params> nc_14plus_seeds;
    vector<Params> nc_5min_seeds;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0x123456789ABCDEFULL ^ (uint64_t)(tid * 777767 + 9));
        int l_s = 0, l_min = 0;
        Params l_sp{}, l_mp{};
        SolveResult l_ssr, l_msr;
        vector<Params> l14, l5m;

        #pragma omp for schedule(dynamic, 4)
        for (int run = 0; run < n_nm_nonconf; ++run) {
            bool coplanar_lock = (run % 4 == 0);
            Params p0 = (!nc_seeds.empty() && run < (int)nc_seeds.size())
                        ? nc_seeds[run].p
                        : random_params(rng, coplanar_lock ? 1 : (run % 8), false);
            if (coplanar_lock) { p0.inc = 0.0; p0.dz = 0.0; }
            auto obj = [&](const vector<double>& x) -> double {
                Params p = clamp_params(x, false, coplanar_lock, 0.99);
                if (coplanar_lock) p.dz = 0.0;
                SolveResult sr = solve_fast(p, false, false);
                if (!sr.converged || sr.cond_c8 < 1e-12) return 50.0;
                return min(sr.min_liftable_logr, sr.min_complex_logr + 5.0) + 4.0 * max(0, 16 - sr.n_unit_roots);
            };
            vector<double> x0 = to_vec(p0, false);
            vector<double> step = {0.08, 0.08, 0.08, 0.15, coplanar_lock ? 1e-9 : 0.15, 0.15, 0.1, 0.1, coplanar_lock ? 1e-9 : 0.1};
            auto [val, xb] = nelder_mead(x0, step, obj, 500);
            Params pf = clamp_params(xb, false, coplanar_lock, 0.99);
            if (coplanar_lock) pf.dz = 0.0;
            SolveResult sr = solve_fast(pf, true, true);
            if (sr.converged && sr.morse_ok) {
                if (sr.n_stat > l_s) { l_s = sr.n_stat; l_sp = pf; l_ssr = sr; }
                if (sr.n_min > l_min) { l_min = sr.n_min; l_mp = pf; l_msr = sr; }
                if (sr.n_stat >= 14) l14.push_back(pf);
                if (sr.n_min >= 5) l5m.push_back(pf);
            }
        }
        lock_guard<mutex> lk(mtx);
        if (l_s > nc_max_stat) { nc_max_stat = l_s; nc_best_stat_p = l_sp; nc_best_stat_sr = l_ssr; }
        if (l_min > nc_max_min) { nc_max_min = l_min; nc_best_min_p = l_mp; nc_best_min_sr = l_msr; }
        nc_14plus_seeds.insert(nc_14plus_seeds.end(), l14.begin(), l14.end());
        nc_5min_seeds.insert(nc_5min_seeds.end(), l5m.begin(), l5m.end());
    }

    cout << "Non-Confocal Summary:\n";
    cout << "  max stat=" << nc_max_stat << " max min=" << nc_max_min << " max max=" << nc_max_max << "\n";
    cout << "  Found " << nc_14plus_seeds.size() << " non-confocal 14+ stat configs, "
         << nc_5min_seeds.size() << " non-confocal 5+ min configs\n";
    cout << "  Morse signatures (min, sad, max) -> count (random sampling):\n";
    for (int m = 0; m < 10; ++m)
        for (int s = 0; s < 16; ++s)
            for (int M = 0; M < 10; ++M)
                if (nc_morse_hist[m][s][M] > 0)
                    cout << "    (" << m << ", " << s << ", " << M << ") [tot=" << (m+s+M) << "]: " << nc_morse_hist[m][s][M] << "\n";
    if (nc_max_stat > 0) verify_and_report("BEST NON-CONFOCAL STAT", nc_best_stat_p, nc_best_stat_sr);
    if (nc_max_min > 0) verify_and_report("BEST NON-CONFOCAL MIN", nc_best_min_p, nc_best_min_sr);

    // ------------------------------------------------------------
    // CAMPAIGN E: HOMOTOPY ||d|| -> 0 FROM 14+ STAT & 5+ MIN NON-CONFOCAL!
    // ------------------------------------------------------------
    if (!nc_14plus_seeds.empty() || !nc_5min_seeds.empty()) {
        cout << "\n--- CAMPAIGN E: Homotopy ||d|| -> 0 keeping >=14 stat or >=5 min ---\n" << flush;
        // Minimize ||d|| subject to n_stat >= 14
        if (!nc_14plus_seeds.empty()) {
            double best_d14 = 1e9;
            Params best_p14{};
            SolveResult best_sr14;
            int n_try = min((int)nc_14plus_seeds.size(), 60);
            #pragma omp parallel for schedule(dynamic, 1)
            for (int k = 0; k < n_try; ++k) {
                Params p0 = nc_14plus_seeds[k];
                auto obj = [&](const vector<double>& x) -> double {
                    Params p = clamp_params(x, false, false, 0.995);
                    SolveResult sr = solve_fast(p, false, true);
                    if (!sr.converged || !sr.morse_ok) return 100.0;
                    double dnorm = sqrt(p.dx*p.dx + p.dy*p.dy + p.dz*p.dz);
                    if (sr.n_stat >= 14) return dnorm;
                    return 10.0 + dnorm + 2.0 * (14 - sr.n_stat) + sr.min_liftable_logr;
                };
                vector<double> x = to_vec(p0, false);
                for (double sc : {0.1, 0.03, 0.008, 0.002}) {
                    vector<double> step = {sc, sc, sc, 2*sc, 2*sc, 2*sc, sc, sc, sc};
                    auto [v, xb] = nelder_mead(x, step, obj, 400);
                    x = xb;
                }
                Params pf = clamp_params(x, false, false, 0.995);
                SolveResult sr = solve_fast(pf, true, true);
                if (sr.converged && sr.morse_ok && sr.n_stat >= 14) {
                    double dnorm = sqrt(pf.dx*pf.dx + pf.dy*pf.dy + pf.dz*pf.dz);
                    lock_guard<mutex> lk(mtx);
                    if (dnorm < best_d14) { best_d14 = dnorm; best_p14 = pf; best_sr14 = sr; }
                }
            }
            if (best_d14 < 1e8) {
                cout << "  MINIMUM ||d|| FOR 14+ STAT: " << setprecision(10) << best_d14 << "\n";
                verify_and_report("CLOSEST-TO-CONFOCAL 14+ STAT", best_p14, best_sr14);
            }
        }
        // Minimize ||d|| subject to n_min >= 5
        if (!nc_5min_seeds.empty()) {
            double best_d5 = 1e9;
            Params best_p5{};
            SolveResult best_sr5;
            int n_try = min((int)nc_5min_seeds.size(), 60);
            #pragma omp parallel for schedule(dynamic, 1)
            for (int k = 0; k < n_try; ++k) {
                Params p0 = nc_5min_seeds[k];
                auto obj = [&](const vector<double>& x) -> double {
                    Params p = clamp_params(x, false, false, 0.995);
                    SolveResult sr = solve_fast(p, false, true);
                    if (!sr.converged || !sr.morse_ok) return 100.0;
                    double dnorm = sqrt(p.dx*p.dx + p.dy*p.dy + p.dz*p.dz);
                    if (sr.n_min >= 5) return dnorm;
                    return 10.0 + dnorm + 2.0 * (5 - sr.n_min);
                };
                vector<double> x = to_vec(p0, false);
                for (double sc : {0.1, 0.03, 0.008, 0.002}) {
                    vector<double> step = {sc, sc, sc, 2*sc, 2*sc, 2*sc, sc, sc, sc};
                    auto [v, xb] = nelder_mead(x, step, obj, 400);
                    x = xb;
                }
                Params pf = clamp_params(x, false, false, 0.995);
                SolveResult sr = solve_fast(pf, true, true);
                if (sr.converged && sr.morse_ok && sr.n_min >= 5) {
                    double dnorm = sqrt(pf.dx*pf.dx + pf.dy*pf.dy + pf.dz*pf.dz);
                    lock_guard<mutex> lk(mtx);
                    if (dnorm < best_d5) { best_d5 = dnorm; best_p5 = pf; best_sr5 = sr; }
                }
            }
            if (best_d5 < 1e8) {
                cout << "  MINIMUM ||d|| FOR 5+ MIN: " << setprecision(10) << best_d5 << "\n";
                verify_and_report("CLOSEST-TO-CONFOCAL 5+ MIN", best_p5, best_sr5);
            }
        }
    }

    cout << "\nALL CAMPAIGNS COMPLETE.\n" << flush;
    return 0;
}
