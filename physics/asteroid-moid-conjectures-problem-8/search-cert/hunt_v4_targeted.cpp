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
    double dx, dy, dz; // focus-2 offset c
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
    Vec3 a1v{1.0, 0.0, 0.0}, b1v{0.0, b1s, 0.0}, c1v{-p.e1, 0.0, 0.0};
    Vec3 a2v{p.a2*P.x, p.a2*P.y, p.a2*P.z}, b2v{b2s*Q.x, b2s*Q.y, b2s*Q.z};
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
        g.e1 = p.e2; g.a2s = inv; g.e2 = p.e1; g.K = inv * inv * p.e1 * p.e1;
    } else {
        g.swapped = false;
        g.a1 = a1v; g.b1 = b1v; g.a2 = a2v; g.b2 = b2v;
        g.w  = {c1v.x - c2v.x, c1v.y - c2v.y, c1v.z - c2v.z};
        g.e1 = p.e1; g.a2s = p.a2; g.e2 = p.e2; g.K = p.a2 * p.a2 * p.e2 * p.e2;
    }
    return g;
}

inline EllipseGeomL build_geom_L(const Params& p, bool allow_swap = true) {
    long double a2 = p.a2, e1 = p.e1, e2 = p.e2, Om = p.Om, inc = p.inc, om = p.om;
    long double dx = p.dx, dy = p.dy, dz = p.dz;
    long double b1s = sqrtl(max(1e-30L, 1.0L - e1*e1));
    long double b2s = a2 * sqrtl(max(1e-30L, 1.0L - e2*e2));
    long double cO = cosl(Om), sO = sinl(Om), ci = cosl(inc), si = sinl(inc), co = cosl(om), so = sinl(om);
    Vec3L P{cO*co - sO*so*ci, sO*co + cO*so*ci, so*si};
    Vec3L Q{-cO*so - sO*co*ci, -sO*so + cO*co*ci, co*si};
    Vec3L a1v{1.0L, 0.0L, 0.0L}, b1v{0.0L, b1s, 0.0L}, c1v{-e1, 0.0L, 0.0L};
    Vec3L a2v{a2*P.x, a2*P.y, a2*P.z}, b2v{b2s*Q.x, b2s*Q.y, b2s*Q.z};
    Vec3L c2v{-a2*e2*P.x + dx, -a2*e2*P.y + dy, -a2*e2*P.z + dz};

    EllipseGeomL g;
    if (allow_swap && e2 > e1) {
        g.swapped = true;
        long double inv = 1.0L / a2;
        g.a1 = {a2v.x*inv, a2v.y*inv, a2v.z*inv}; g.b1 = {b2v.x*inv, b2v.y*inv, b2v.z*inv};
        g.a2 = {a1v.x*inv, a1v.y*inv, a1v.z*inv}; g.b2 = {b1v.x*inv, b1v.y*inv, b1v.z*inv};
        g.w  = {(c2v.x - c1v.x)*inv, (c2v.y - c1v.y)*inv, (c2v.z - c1v.z)*inv};
        g.e1 = e2; g.a2s = inv; g.e2 = e1; g.K = inv * inv * e1 * e1;
    } else {
        g.swapped = false;
        g.a1 = a1v; g.b1 = b1v; g.a2 = a2v; g.b2 = b2v;
        g.w  = {c1v.x - c2v.x, c1v.y - c2v.y, c1v.z - c2v.z};
        g.e1 = e1; g.a2s = a2; g.e2 = e2; g.K = a2 * a2 * e2 * e2;
    }
    return g;
}

struct DFT17 {
    double cu[17], su[17], cr[9][17], ci[9][17];
    long double cuL[17], suL[17], crL[9][17], ciL[9][17];
    DFT17() {
        for (int j = 0; j < 17; ++j) {
            long double th = TWO_PI_L * j / 17.0L;
            cuL[j] = cosl(th); suL[j] = sinl(th); cu[j] = (double)cuL[j]; su[j] = (double)suL[j];
            for (int k = 0; k <= 8; ++k) {
                long double ang = TWO_PI_L * k * j / 17.0L;
                crL[k][j] = cosl(ang) / 17.0L; ciL[k][j] = -sinl(ang) / 17.0L;
                cr[k][j] = (double)crL[k][j]; ci[k][j] = (double)ciL[k][j];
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

inline long double phi_at_L(const EllipseGeomL& g, long double cu, long double su) {
    Vec3L r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
    Vec3L r1m{g.w.x + g.a1.x*cu + g.b1.x*su, g.w.y + g.a1.y*cu + g.b1.y*su, g.w.z + g.a1.z*cu + g.b1.z*su};
    long double A = -dot(g.a2, r1p), B = -dot(g.b2, r1p), C = dot(r1m, r1p);
    long double D = dot(r1m, g.b2), E = -dot(g.a2, r1m), K = g.K;
    long double R = A*A + B*B, V = A*E - B*D, C2 = C*C;
    return R*(C2*(D*D + E*E) - V*V) + 2.0L*K*C*(A*A*A*E + B*B*B*D - C2*(A*E + B*D)) + K*K*(C2*C2 - R*C2 + A*A*B*B);
}

// Recover complex partner (w = e^{iv}, r1_norm = 1 - e1 cos u, r2_norm = 1 - e2 cos v)
struct ComplexRootInfo {
    complex<double> z, w;
    double im_u, im_v, dist_t2;
    complex<double> r1n, r2n; // normalized focal radii: (1 - e1 cos u), (1 - e2 cos v)
};

inline ComplexRootInfo complex_partner_info(const EllipseGeom& g, complex<double> z) {
    ComplexRootInfo info{};
    info.z = z;
    double az = abs(z);
    if (az < 1e-14 || az > 1e14) { info.im_u = info.im_v = info.dist_t2 = 100.0; return info; }
    info.im_u = fabs(log(az));
    complex<double> invz = 1.0 / z;
    complex<double> cu = 0.5 * (z + invz);
    complex<double> su = complex<double>(0.0, -0.5) * (z - invz);
    info.r1n = 1.0 - g.e1 * cu;

    complex<double> r1px = -g.a1.x*su + g.b1.x*cu, r1py = -g.a1.y*su + g.b1.y*cu, r1pz = -g.a1.z*su + g.b1.z*cu;
    complex<double> r1mx = g.w.x + g.a1.x*cu + g.b1.x*su, r1my = g.w.y + g.a1.y*cu + g.b1.y*su, r1mz = g.w.z + g.a1.z*cu + g.b1.z*su;
    complex<double> A = -(g.a2.x*r1px + g.a2.y*r1py + g.a2.z*r1pz);
    complex<double> B = -(g.b2.x*r1px + g.b2.y*r1py + g.b2.z*r1pz);
    complex<double> C = r1mx*r1px + r1my*r1py + r1mz*r1pz;
    complex<double> D = r1mx*g.b2.x + r1my*g.b2.y + r1mz*g.b2.z;
    complex<double> E = -(r1mx*g.a2.x + r1my*g.a2.y + r1mz*g.a2.z);
    double K = g.K;
    complex<double> R = A*A + B*B;
    if (abs(R) < 1e-14) { info.im_v = 50.0; info.dist_t2 = 50.0; info.r2n = -100.0; return info; }
    complex<double> U = A*D + B*E, V = A*E - B*D;
    complex<double> M = -R*C*U + K*A*B*(2.0*C*C - R);
    complex<double> N = R*V + K*C*(B*B - A*A);
    complex<double> s;
    if (abs(N) > 1e-14 * (abs(M) + abs(R) + 1e-14)) s = -M / N;
    else {
        complex<double> sd = sqrt(R - C*C);
        complex<double> X1 = (-A*C - B*sd)/R, Y1 = (-B*C + A*sd)/R;
        complex<double> X2 = (-A*C + B*sd)/R, Y2 = (-B*C - A*sd)/R;
        s = (abs(D*X1 + E*Y1 + K*X1*Y1) <= abs(D*X2 + E*Y2 + K*X2*Y2)) ? sd : -sd;
    }
    complex<double> X = (-A*C - B*s) / R;
    complex<double> Y = (-B*C + A*s) / R;
    info.w = X + complex<double>(0.0, 1.0) * Y;
    info.r2n = 1.0 - g.e2 * X;
    double aw = abs(info.w);
    info.im_v = (aw < 1e-15 || aw > 1e15) ? 35.0 : fabs(log(aw));
    info.dist_t2 = max(info.im_u, info.im_v);
    return info;
}

struct StatPoint { double u, v, D, lam1, lam2; int index; };

struct SolveResult {
    int n_real_t2 = 0, n_stat = 0, n_min = 0, n_sad = 0, n_max = 0, n_deg = 0;
    bool morse_ok = false, converged = false;
    double min_dist_t2 = 1e9;
    double max_complex_min_re_r = -1e9; // max over non-real roots of min(Re(r1n), Re(r2n))
    int n_complex_both_pos = 0;         // count of non-real roots with Re(r1n) > 0 AND Re(r2n) > 0
    double max_saddle_lam1 = -1e9;
    vector<ComplexRootInfo> nonreal;
    vector<StatPoint> pts;
};

inline double torus_dist(double u1, double v1, double u2, double v2) {
    return hypot(atan2(sin(u1 - u2), cos(u1 - u2)), atan2(sin(v1 - v2), cos(v1 - v2)));
}

inline bool refine_uv_fast(const EllipseGeom& g, double u, double v, StatPoint& out) {
    for (int it = 0; it < 18; ++it) {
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
        double rn = fabs(f1)/max(1e-12, n1*max(1e-6, nd)) + fabs(f2)/max(1e-12, n2*max(1e-6, nd));
        double huu = dot(r1p, r1p) + dot(diff, r1pp), hvv = dot(r2p, r2p) - dot(diff, r2pp), huv = -dot(r1p, r2p);
        double det = huu*hvv - huv*huv;
        if (rn < 1e-12 && it >= 1) {
            double tr = huu + hvv, disc = sqrt(max(0.0, (huu - hvv)*(huu - hvv) + 4.0*huv*huv));
            double l1 = 0.5*(tr - disc), l2 = 0.5*(tr + disc);
            out.u = atan2(sin(u), cos(u)); out.v = atan2(sin(v), cos(v));
            out.D = dot(diff, diff); out.lam1 = l1; out.lam2 = l2;
            double sc = max(1e-12, max(fabs(l1), fabs(l2)));
            if (l1 > 1e-10*sc) out.index = 0; else if (l2 < -1e-10*sc) out.index = 2;
            else if (l1 < -1e-10*sc && l2 > 1e-10*sc) out.index = 1; else out.index = -1;
            return true;
        }
        if (fabs(det) < 1e-22) break;
        double du = -(hvv*f1 - huv*f2)/det, dv = -(-huv*f1 + huu*f2)/det;
        double st = hypot(du, dv); if (st > 0.35) { du *= 0.35/st; dv *= 0.35/st; }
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
        long double rn = fabsl(f1)/max(1e-14L, n1*max(1e-7L, nd)) + fabsl(f2)/max(1e-14L, n2*max(1e-7L, nd));
        long double huu = dot(r1p, r1p) + dot(diff, r1pp), hvv = dot(r2p, r2p) - dot(diff, r2pp), huv = -dot(r1p, r2p);
        long double det = huu*hvv - huv*huv;
        if (rn < 1e-14L && it >= 1) {
            long double tr = huu + hvv, disc = sqrtl(max(0.0L, (huu - hvv)*(huu - hvv) + 4.0L*huv*huv));
            long double l1 = 0.5L*(tr - disc), l2 = 0.5L*(tr + disc);
            out.u = (double)atan2l(sinl(u), cosl(u)); out.v = (double)atan2l(sinl(v), cosl(v));
            out.D = (double)dot(diff, diff); out.lam1 = (double)l1; out.lam2 = (double)l2;
            long double sc = max(1e-14L, max(fabsl(l1), fabsl(l2)));
            if (l1 > 1e-11L*sc) out.index = 0; else if (l2 < -1e-11L*sc) out.index = 2;
            else if (l1 < -1e-11L*sc && l2 > 1e-11L*sc) out.index = 1; else out.index = -1;
            return true;
        }
        if (fabsl(det) < 1e-28L) break;
        long double du = -(hvv*f1 - huv*f2)/det, dv = -(-huv*f1 + huu*f2)/det;
        long double st = hypotl(du, dv); if (st > 0.3L) { du *= 0.3L/st; dv *= 0.3L/st; }
        u += du; v += dv;
    }
    return false;
}

SolveResult solve_poly(const Params& p, bool use_ld = false, bool classify = true) {
    SolveResult sr;
    EllipseGeom g = build_geom(p, true);
    complex<double> roots[16];
    if (!use_ld) {
        double vals[17];
        for (int j = 0; j < 17; ++j) vals[j] = phi_at(g, G_DFT.cu[j], G_DFT.su[j]);
        complex<double> c[17]; double maxc = 0.0;
        for (int k = 0; k <= 8; ++k) {
            double re = 0.0, im = 0.0;
            for (int j = 0; j < 17; ++j) { re += vals[j]*G_DFT.cr[k][j]; im += vals[j]*G_DFT.ci[k][j]; }
            c[8+k] = {re, im}; c[8-k] = {re, -im}; maxc = max(maxc, hypot(re, im));
        }
        if (maxc == 0.0) return sr;
        for (int m = 0; m <= 16; ++m) c[m] /= maxc;
        if (abs(c[16]) < 1e-9) return solve_poly(p, true, classify);
        complex<double> inv = 1.0 / c[16];
        for (int m = 0; m <= 16; ++m) c[m] *= inv;
        for (int i = 0; i < 16; ++i) {
            double rad = (i % 2 == 0) ? 0.93 : 1.07, ang = TWO_PI * (i + 0.137) / 16.0;
            roots[i] = {rad * cos(ang), rad * sin(ang)};
        }
        bool ok = false;
        for (int it = 0; it < 80; ++it) {
            double md = 0.0;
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
                    roots[i] -= dz; md = max(md, abs(dz));
                } else {
                    complex<double> u = 1.0 / zi, q = c[0], dq = 0.0;
                    for (int m = 1; m <= 16; ++m) { dq = dq*u + q; q = q*u + c[m]; }
                    if (abs(q) < 1e-15) continue;
                    complex<double> w = zi / (16.0 - u*(dq/q)), s = 0.0;
                    for (int j = 0; j < 16; ++j) if (j != i) s += 1.0 / (zi - roots[j]);
                    complex<double> dz = w / (1.0 - w*s);
                    double rel = abs(dz) / max(1.0, abs(zi));
                    if (rel > 0.5) dz *= 0.5 / rel;
                    roots[i] -= dz; md = max(md, rel);
                }
            }
            if (md < 1e-12) { ok = true; break; }
        }
        if (!ok) return solve_poly(p, true, classify);
        sr.converged = true;
    } else {
        EllipseGeomL gL = build_geom_L(p, true);
        long double vals[17];
        for (int j = 0; j < 17; ++j) vals[j] = phi_at_L(gL, G_DFT.cuL[j], G_DFT.suL[j]);
        complex<long double> c[17]; long double maxc = 0.0L;
        for (int k = 0; k <= 8; ++k) {
            long double re = 0.0L, im = 0.0L;
            for (int j = 0; j < 17; ++j) { re += vals[j]*G_DFT.crL[k][j]; im += vals[j]*G_DFT.ciL[k][j]; }
            c[8+k] = {re, im}; c[8-k] = {re, -im}; maxc = max(maxc, hypotl(re, im));
        }
        if (maxc == 0.0L) return sr;
        for (int m = 0; m <= 16; ++m) c[m] /= maxc;
        if (abs(c[16]) < 1e-24L) return sr;
        complex<long double> inv = 1.0L / c[16];
        for (int m = 0; m <= 16; ++m) c[m] *= inv;
        complex<long double> zL[16];
        for (int i = 0; i < 16; ++i) {
            long double rad = (i % 2 == 0) ? 0.93L : 1.07L, ang = TWO_PI_L * (i + 0.137L) / 16.0L;
            zL[i] = {rad * cosl(ang), rad * sinl(ang)};
        }
        bool ok = false;
        for (int it = 0; it < 140; ++it) {
            long double md = 0.0L;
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
                    zL[i] -= dz; md = max(md, abs(dz));
                } else {
                    complex<long double> u = 1.0L / zi, q = c[0], dq = 0.0L;
                    for (int m = 1; m <= 16; ++m) { dq = dq*u + q; q = q*u + c[m]; }
                    if (abs(q) < 1e-18L) continue;
                    complex<long double> w = zi / (16.0L - u*(dq/q)), s = 0.0L;
                    for (int j = 0; j < 16; ++j) if (j != i) s += 1.0L / (zi - zL[j]);
                    complex<long double> dz = w / (1.0L - w*s);
                    long double rel = abs(dz) / max(1.0L, abs(zi));
                    if (rel > 0.5L) dz *= 0.5L / rel;
                    zL[i] -= dz; md = max(md, rel);
                }
            }
            if (md < 1e-15L) { ok = true; break; }
        }
        sr.converged = ok;
        for (int i = 0; i < 16; ++i) roots[i] = {(double)zL[i].real(), (double)zL[i].imag()};
    }

    double tol = use_ld ? 1e-6 : 1e-4;
    vector<double> real_u;
    for (int i = 0; i < 16; ++i) {
        auto info = complex_partner_info(g, roots[i]);
        if (info.dist_t2 < tol) {
            sr.n_real_t2++;
            real_u.push_back(arg(roots[i]));
        } else {
            sr.min_dist_t2 = min(sr.min_dist_t2, info.dist_t2);
            double mr = min(info.r1n.real(), info.r2n.real());
            sr.max_complex_min_re_r = max(sr.max_complex_min_re_r, mr);
            if (mr > 1e-6) sr.n_complex_both_pos++;
            sr.nonreal.push_back(info);
        }
    }
    if (!classify) return sr;

    EllipseGeomL gL = use_ld ? build_geom_L(p, true) : EllipseGeomL{};
    for (double u0 : real_u) {
        double cu = cos(u0), su = sin(u0);
        Vec3 r1p{-g.a1.x*su + g.b1.x*cu, -g.a1.y*su + g.b1.y*cu, -g.a1.z*su + g.b1.z*cu};
        Vec3 r1m{g.w.x + g.a1.x*cu + g.b1.x*su, g.w.y + g.a1.y*cu + g.b1.y*su, g.w.z + g.a1.z*cu + g.b1.z*su};
        double A = -dot(g.a2, r1p), B = -dot(g.b2, r1p), C = dot(r1m, r1p), R = A*A + B*B;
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
            bool ok = use_ld ? refine_uv_L(gL, u0, v0, sp) : refine_uv_fast(g, u0, v0, sp);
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

// =========================================================================
// MISSION 1: COPLANAR CONFOCAL SUPPORT FUNCTION f_-(theta) = h1(theta) - h2(theta)
// h(th; a, e, al) = a * (sqrt(1 - e^2 sin^2(th - al)) - e cos(th - al))
// h'(th)  = a * (-e^2 sin(d)cos(d)/S + e sin(d))
// h''(th) = a * (-e^2 cos(2d)/S - e^4 sin^2(d)cos^2(d)/S^3 + e cos(d))
// =========================================================================
inline void eval_fm(double th, double a2, double e1, double e2, double al, double& fp, double& fpp) {
    double s1 = sin(th), c1 = cos(th);
    double S1 = sqrt(max(1e-18, 1.0 - e1*e1*s1*s1));
    double hp1 = e1*s1 - e1*e1*s1*c1/S1;
    double hpp1 = e1*c1 - e1*e1*(c1*c1 - s1*s1)/S1 - (e1*e1*e1*e1*s1*s1*c1*c1)/(S1*S1*S1);

    double d = th - al;
    double s2 = sin(d), c2 = cos(d);
    double S2 = sqrt(max(1e-18, 1.0 - e2*e2*s2*s2));
    double hp2 = a2*(e2*s2 - e2*e2*s2*c2/S2);
    double hpp2 = a2*(e2*c2 - e2*e2*(c2*c2 - s2*s2)/S2 - (e2*e2*e2*e2*s2*s2*c2*c2)/(S2*S2*S2));

    fp = hp1 - hp2;
    fpp = hpp1 - hpp2;
}

struct FmInfo {
    int n_roots = 0;         // zeros of f_-'(theta)
    double min_infl_abs_fp = 1e9; // min |f_-'(theta)| at inflection points f_-''=0 (ignoring near-zero of existing roots)
};

FmInfo analyze_fm(double a2, double e1, double e2, double al, int N = 256) {
    FmInfo res;
    double prev_fp, prev_fpp;
    eval_fm(0.0, a2, e1, e2, al, prev_fp, prev_fpp);
    double dt = TWO_PI / N;
    for (int i = 1; i <= N; ++i) {
        double th = i * dt;
        double fp, fpp;
        eval_fm(th, a2, e1, e2, al, fp, fpp);
        if ((prev_fp <= 0 && fp > 0) || (prev_fp >= 0 && fp < 0)) {
            res.n_roots++;
        }
        // Inflection point: sign change of fpp where fp did NOT change sign (potential tangent saddle-node!)
        if ((prev_fpp <= 0 && fpp > 0) || (prev_fpp >= 0 && fpp < 0)) {
            // Bisect inflection point
            double lo = (i - 1) * dt, hi = th, vlo = prev_fpp;
            for (int it = 0; it < 20; ++it) {
                double mid = 0.5 * (lo + hi), mfp, mfpp;
                eval_fm(mid, a2, e1, e2, al, mfp, mfpp);
                if ((vlo <= 0 && mfpp <= 0) || (vlo >= 0 && mfpp >= 0)) { lo = mid; vlo = mfpp; }
                else hi = mid;
            }
            double mfp, mfpp;
            eval_fm(0.5*(lo+hi), a2, e1, e2, al, mfp, mfpp);
            // Only count if prev_fp and fp have same sign (not an existing root crossing!)
            if (prev_fp * fp > 0) {
                res.min_infl_abs_fp = min(res.min_infl_abs_fp, fabs(mfp));
            }
        }
        prev_fp = fp; prev_fpp = fpp;
    }
    return res;
}

string fmt_p(const Params& p) {
    ostringstream oss;
    oss << fixed << setprecision(8)
        << "a2=" << p.a2 << " e1=" << p.e1 << " e2=" << p.e2
        << " Om=" << p.Om << " inc=" << p.inc << " om=" << p.om
        << " c=(" << p.dx << "," << p.dy << "," << p.dz << ")";
    return oss.str();
}

int main() {
    auto t0 = chrono::steady_clock::now();
    auto el = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    mutex mtx;

    cout << "=== MISSION 1: COPLANAR CONFOCAL f_-'(theta)=0 ADVERSARIAL HUNT (fm -> 8?) ===\n" << flush;
    int fm_hist[12] = {0};
    vector<array<double, 4>> fm6_seeds;
    double best_infl = 1e9; array<double, 4> best_infl_p{};

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0x13579BDF2468ACE0ULL ^ (uint64_t)(tid * 1000003 + 7));
        uniform_real_distribution<double> U(0.0, 1.0);
        int lh[12] = {0}; vector<array<double,4>> ls;
        double lbi = 1e9; array<double,4> lbp{};
        #pragma omp for schedule(dynamic, 2048)
        for (int i = 0; i < 600000; ++i) {
            double a2 = (i % 4 == 0) ? (0.5 + 0.5*U(rng)) : pow(10.0, -2.5 + 2.5*U(rng));
            double e1 = (i % 3 == 0) ? (1.0 - pow(10.0, -1.0 - 3.5*U(rng))) : (0.01 + 0.98*U(rng));
            double e2 = (i % 3 == 0) ? (1.0 - pow(10.0, -1.0 - 3.5*U(rng))) : (0.01 + 0.98*U(rng));
            double al = (i % 5 == 0) ? (U(rng) - 0.5) * 0.4 : TWO_PI * U(rng);
            auto info = analyze_fm(a2, e1, e2, al, 256);
            if (info.n_roots >= 0 && info.n_roots < 12) lh[info.n_roots]++;
            if (info.n_roots >= 8) {
                lock_guard<mutex> lk(mtx);
                cout << "!!! SHOCK COPLANAR fm=" << info.n_roots << ": a2=" << a2 << " e1=" << e1 << " e2=" << e2 << " al=" << al << "\n" << flush;
            }
            if (info.n_roots >= 6) {
                if (info.min_infl_abs_fp < lbi) { lbi = info.min_infl_abs_fp; lbp = {a2, e1, e2, al}; }
                if (ls.size() < 30) ls.push_back({a2, e1, e2, al});
            }
        }
        lock_guard<mutex> lk(mtx);
        for (int k = 0; k < 12; ++k) fm_hist[k] += lh[k];
        if (lbi < best_infl) { best_infl = lbi; best_infl_p = lbp; }
        fm6_seeds.insert(fm6_seeds.end(), ls.begin(), ls.end());
    }
    cout << "  600k random fm hist: ";
    for (int k = 0; k < 12; ++k) if (fm_hist[k]) cout << k << ":" << fm_hist[k] << " ";
    cout << " | fm6 seeds=" << fm6_seeds.size() << " best_infl=" << best_infl << "\n";

    // Adversarial NM hunting fm >= 8 (starting from fm6 seeds + high-e starts)
    int adv_max_fm = 0;
    double adv_best_infl = 1e9; array<double, 4> adv_best_p{};
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0x2468ACE013579BDFULL ^ (uint64_t)(tid * 999983 + 5));
        uniform_real_distribution<double> U(0.0, 1.0);
        int lm = 0; double lbi = 1e9; array<double,4> lbp{};
        #pragma omp for schedule(dynamic, 4)
        for (int run = 0; run < 800; ++run) {
            vector<double> x0(4);
            if (!fm6_seeds.empty() && run < (int)fm6_seeds.size()) {
                auto s = fm6_seeds[run]; x0 = {s[0], s[1], s[2], s[3]};
            } else {
                x0 = {0.2 + 0.8*U(rng), 0.7 + 0.299*U(rng), 0.7 + 0.299*U(rng), (U(rng)-0.5)*1.0};
            }
            auto obj = [&](const vector<double>& x) -> double {
                double a2 = max(1e-4, min(1.0, x[0]));
                double e1 = max(1e-4, min(0.9999, x[1]));
                double e2 = max(1e-4, min(0.9999, x[2]));
                double al = x[3];
                if (fabs(a2 - 1.0) + fabs(e1 - e2) + fabs(sin(0.5*al)) < 1e-3) return 100.0;
                auto info = analyze_fm(a2, e1, e2, al, 512);
                if (info.n_roots >= 8) return -1e9 - info.n_roots;
                return info.min_infl_abs_fp + 2.0 * max(0, 6 - info.n_roots);
            };
            auto [v1, xb1] = nelder_mead(x0, {0.06, 0.04, 0.04, 0.1}, obj, 350);
            auto [v2, xb2] = nelder_mead(xb1, {0.008, 0.005, 0.005, 0.015}, obj, 300);
            double a2 = max(1e-4, min(1.0, xb2[0])), e1 = max(1e-4, min(0.9999, xb2[1])), e2 = max(1e-4, min(0.9999, xb2[2])), al = xb2[3];
            if (fabs(a2 - 1.0) + fabs(e1 - e2) + fabs(sin(0.5*al)) < 1e-3) continue;
            auto info = analyze_fm(a2, e1, e2, al, 2048);
            lm = max(lm, info.n_roots);
            if (info.n_roots >= 8) {
                lock_guard<mutex> lk(mtx);
                cout << "!!! SHOCK ADV COPLANAR fm=" << info.n_roots << ": a2=" << setprecision(10) << a2 << " e1=" << e1 << " e2=" << e2 << " al=" << al << "\n" << flush;
            }
            if (info.n_roots >= 6 && info.min_infl_abs_fp < lbi) { lbi = info.min_infl_abs_fp; lbp = {a2, e1, e2, al}; }
        }
        lock_guard<mutex> lk(mtx);
        adv_max_fm = max(adv_max_fm, lm);
        if (lbi < adv_best_infl) { adv_best_infl = lbi; adv_best_p = lbp; }
    }
    cout << "  [t=" << fixed << setprecision(1) << el() << "s] Mission 1 DONE: max_fm=" << adv_max_fm
         << " best_infl_fp@6=" << setprecision(8) << adv_best_infl
         << " at a2=" << adv_best_p[0] << " e1=" << adv_best_p[1] << " e2=" << adv_best_p[2] << " al=" << adv_best_p[3] << "\n\n" << flush;

    // =========================================================================
    // MISSION 2: 5-MINIMA NON-CONFOCAL -> CONFOCAL HOMOTOPY (c -> 0, FREE 3D!)
    // =========================================================================
    cout << "=== MISSION 2: 5-MINIMA HOMOTOPY c -> 0 (FROM GEOMETER'S 5-MIN EXAMPLE + FREE 3D!) ===\n" << flush;
    // Geometer's exact 5-min non-confocal example:
    // e1=0.96432, a2=0.64552, e2=0.99645, alpha=atan2(0.0291,-0.9996), I=0, c=(-1.6014,-0.3004,0)
    Params g5{0.64552, 0.96432, 0.99645, atan2(0.0291, -0.9996), 0.0, 0.0, -1.6014, -0.3004, 0.0};
    SolveResult sr_g5 = solve_poly(g5, true, true);
    cout << "  Verify Geometer 5-min seed: stat=" << sr_g5.n_stat
         << " (min=" << sr_g5.n_min << ", sad=" << sr_g5.n_sad << ", max=" << sr_g5.n_max << ") morse=" << sr_g5.morse_ok << "\n" << flush;

    double best_c5_all = 1e9, best_c5_3d = 1e9, best_c5_reg = 1e9;
    Params best_p5_all{}, best_p5_3d{}, best_p5_reg{};

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xFEEDFACECAFEBEEFULL ^ (uint64_t)(tid * 777767 + 13));
        uniform_real_distribution<double> U(0.0, 1.0);
        double l_all = 1e9, l_3d = 1e9, l_reg = 1e9;
        Params lp_all{}, lp_3d{}, lp_reg{};

        #pragma omp for schedule(dynamic, 1)
        for (int run = 0; run < 180; ++run) {
            bool reg = (run % 3 == 0);
            bool copl = (run % 4 == 0);
            double max_e = reg ? 0.985 : 0.999;
            // Perturb around Geometer's 5-min seed (allow full 3D inc, Om, om, dx, dy, dz!)
            Params p0 = g5;
            if (run > 0) {
                p0.a2 = max(0.05, min(0.99, g5.a2 + (U(rng)-0.5)*0.25));
                p0.e1 = max(0.5, min(max_e, g5.e1 + (U(rng)-0.5)*0.08));
                p0.e2 = max(0.5, min(max_e, g5.e2 + (U(rng)-0.5)*0.04));
                p0.Om = g5.Om + (U(rng)-0.5)*0.5;
                p0.inc = copl ? 0.0 : U(rng)*0.5;
                p0.om = (U(rng)-0.5)*0.5;
                p0.dx = g5.dx + (U(rng)-0.5)*0.4;
                p0.dy = g5.dy + (U(rng)-0.5)*0.4;
                p0.dz = copl ? 0.0 : (U(rng)-0.5)*0.2;
            }
            auto obj = [&](const vector<double>& x) -> double {
                Params p{};
                p.a2 = max(0.01, min(1.0, x[0]));
                p.e1 = max(0.01, min(max_e, x[1]));
                p.e2 = max(0.01, min(max_e, x[2]));
                p.Om = x[3];
                p.inc = copl ? 0.0 : max(0.0, min(PI, x[4]));
                p.om = x[5];
                p.dx = max(-3.0, min(3.0, x[6]));
                p.dy = max(-3.0, min(3.0, x[7]));
                p.dz = copl ? 0.0 : max(-3.0, min(3.0, x[8]));
                SolveResult sr = solve_poly(p, false, true);
                if (!sr.converged || !sr.morse_ok) return 100.0;
                double cn = sqrt(p.dx*p.dx + p.dy*p.dy + p.dz*p.dz);
                if (sr.n_min >= 5) return cn;
                return 10.0 + cn + 3.0 * (5 - sr.n_min) - 0.1 * sr.max_saddle_lam1;
            };
            vector<double> x = {p0.a2, p0.e1, p0.e2, p0.Om, p0.inc, p0.om, p0.dx, p0.dy, p0.dz};
            for (double sc : {0.15, 0.05, 0.015, 0.004}) {
                vector<double> step = {sc, sc*0.2, sc*0.1, sc, copl ? 1e-9 : sc, sc, sc*2, sc*2, copl ? 1e-9 : sc};
                auto [v, xb] = nelder_mead(x, step, obj, 300);
                x = xb;
            }
            Params pf{};
            pf.a2 = max(0.01, min(1.0, x[0])); pf.e1 = max(0.01, min(max_e, x[1])); pf.e2 = max(0.01, min(max_e, x[2]));
            pf.Om = x[3]; pf.inc = copl ? 0.0 : max(0.0, min(PI, x[4])); pf.om = x[5];
            pf.dx = max(-3.0, min(3.0, x[6])); pf.dy = max(-3.0, min(3.0, x[7])); pf.dz = copl ? 0.0 : max(-3.0, min(3.0, x[8]));
            SolveResult sr = solve_poly(pf, true, true);
            if (sr.converged && sr.morse_ok && sr.n_min >= 5) {
                double cn = sqrt(pf.dx*pf.dx + pf.dy*pf.dy + pf.dz*pf.dz);
                if (cn < l_all) { l_all = cn; lp_all = pf; }
                if (!copl && pf.inc > 0.05 && cn < l_3d) { l_3d = cn; lp_3d = pf; }
                if (reg && cn < l_reg) { l_reg = cn; lp_reg = pf; }
            }
        }
        lock_guard<mutex> lk(mtx);
        if (l_all < best_c5_all) { best_c5_all = l_all; best_p5_all = lp_all; }
        if (l_3d < best_c5_3d) { best_c5_3d = l_3d; best_p5_3d = lp_3d; }
        if (l_reg < best_c5_reg) { best_c5_reg = l_reg; best_p5_reg = lp_reg; }
    }
    cout << "  [t=" << fixed << setprecision(1) << el() << "s] Mission 2 DONE:\n";
    cout << "    min ||c|| for 5-min (all, e<=0.999): " << setprecision(8) << best_c5_all << "  | " << fmt_p(best_p5_all) << "\n";
    cout << "    min ||c|| for 5-min (3D inc>0.05):   " << best_c5_3d << "  | " << fmt_p(best_p5_3d) << "\n";
    cout << "    min ||c|| for 5-min (e<=0.985):      " << best_c5_reg << "  | " << fmt_p(best_p5_reg) << "\n\n" << flush;

    // =========================================================================
    // MISSION 3: COMPLEX FOCAL-RADIUS BARRIER TEST IN FULL 3D CONFOCAL!
    // For EVERY 12-pt confocal config, inspect Re(1 - e1 cos u_k) and Re(1 - e2 cos v_k)
    // of the 4 non-real roots! Can ANY non-real root of a 12-pt confocal config
    // EVER have BOTH Re(r1n) > 0 AND Re(r2n) > 0?!
    // =========================================================================
    cout << "=== MISSION 3: 3D CONFOCAL COMPLEX FOCAL-RADIUS BARRIER TEST (500k + Adversarial) ===\n" << flush;
    long long n_12_total = 0, n_12_any_both_pos = 0;
    double max_min_rer_12 = -1e9;
    Params max_min_rer_p{};
    vector<Params> seeds12;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(0xABCDEF0123456789ULL ^ (uint64_t)(tid * 1000003 + 29));
        uniform_real_distribution<double> U(0.0, 1.0);
        long long l12 = 0, lpos = 0;
        double lmaxr = -1e9; Params lmaxp{};
        vector<Params> ls;
        #pragma omp for schedule(dynamic, 1024)
        for (int i = 0; i < 400000; ++i) {
            Params p{};
            p.Om = TWO_PI * U(rng); p.om = TWO_PI * U(rng); p.inc = PI * U(rng);
            p.a2 = 0.05 + 0.95 * U(rng); p.e1 = 0.05 + 0.94 * U(rng); p.e2 = 0.05 + 0.94 * U(rng);
            if (i % 4 == 0) { // near-perpendicular 12-pt zone
                p.inc = PI*0.5 + (U(rng)-0.5)*0.5;
                p.Om = PI + (U(rng)-0.5)*0.8; p.om = (U(rng)-0.5)*0.8;
                p.a2 = 0.5 + 0.5*U(rng); p.e1 = 0.3 + 0.69*U(rng); p.e2 = 0.3 + 0.69*U(rng);
            } else if (i % 4 == 1) { // high-e tilted coplanar 12-pt zone
                p.inc = 0.4 * U(rng);
                p.e1 = 0.8 + 0.195*U(rng); p.e2 = 0.8 + 0.195*U(rng); p.a2 = 0.5 + 0.5*U(rng);
            }
            SolveResult sr = solve_poly(p, false, false);
            if (!sr.converged || sr.n_real_t2 < 12) continue;
            SolveResult full = solve_poly(p, true, true);
            if (!full.converged || !full.morse_ok || full.n_stat < 12) continue;
            l12++;
            if (full.n_complex_both_pos > 0) lpos++;
            if (full.max_complex_min_re_r > lmaxr) { lmaxr = full.max_complex_min_re_r; lmaxp = p; }
            if (ls.size() < 25) ls.push_back(p);
        }
        lock_guard<mutex> lk(mtx);
        n_12_total += l12; n_12_any_both_pos += lpos;
        if (lmaxr > max_min_rer_12) { max_min_rer_12 = lmaxr; max_min_rer_p = lmaxp; }
        seeds12.insert(seeds12.end(), ls.begin(), ls.end());
    }
    cout << "  Random 400k: found " << n_12_total << " 12-pt confocal configs; "
         << n_12_any_both_pos << " had a complex root with Re(r1)>0 AND Re(r2)>0!\n";
    cout << "  Max over 12-pt configs of min(Re(r1n), Re(r2n)): " << setprecision(6) << max_min_rer_12 << "\n";

    // Adversarial NM trying to MAXIMIZE min(Re(r1n), Re(r2n)) among the 4 complex roots of 12-pt confocal configs!
    double adv_max_rer = max_min_rer_12; Params adv_max_rer_p = max_min_rer_p;
    int n_try = min((int)seeds12.size(), 180);
    #pragma omp parallel for schedule(dynamic, 2)
    for (int k = 0; k < n_try; ++k) {
        Params p0 = seeds12[k];
        auto obj = [&](const vector<double>& x) -> double {
            Params p{};
            p.a2 = max(0.01, min(1.0, x[0])); p.e1 = max(0.01, min(0.995, x[1])); p.e2 = max(0.01, min(0.995, x[2]));
            p.Om = x[3]; p.inc = max(0.0, min(PI, x[4])); p.om = x[5];
            double dc = fabs(p.a2-1.0)+fabs(p.e1-p.e2)+fabs(sin(p.inc))+fabs(sin(0.5*(p.Om+p.om)));
            if (dc < 1e-3) return 100.0;
            SolveResult sr = solve_poly(p, false, false);
            if (!sr.converged) return 50.0;
            if (sr.n_real_t2 < 12) return 5.0 * (12 - sr.n_real_t2) - sr.max_complex_min_re_r;
            return -sr.max_complex_min_re_r;
        };
        vector<double> x0 = {p0.a2, p0.e1, p0.e2, p0.Om, p0.inc, p0.om};
        auto [v, xb] = nelder_mead(x0, {0.05, 0.05, 0.05, 0.1, 0.1, 0.1}, obj, 300);
        Params pf{};
        pf.a2 = max(0.01, min(1.0, xb[0])); pf.e1 = max(0.01, min(0.995, xb[1])); pf.e2 = max(0.01, min(0.995, xb[2]));
        pf.Om = xb[3]; pf.inc = max(0.0, min(PI, xb[4])); pf.om = xb[5];
        SolveResult sr = solve_poly(pf, true, true);
        if (sr.converged && sr.morse_ok && sr.n_stat >= 12) {
            lock_guard<mutex> lk(mtx);
            if (sr.max_complex_min_re_r > adv_max_rer) {
                adv_max_rer = sr.max_complex_min_re_r; adv_max_rer_p = pf;
            }
        }
    }
    cout << "  [t=" << fixed << setprecision(1) << el() << "s] Mission 3 Adversarial max min(Re(r1n), Re(r2n)) = "
         << setprecision(6) << adv_max_rer << "\n";
    cout << "    at " << fmt_p(adv_max_rer_p) << "\n";
    SolveResult sr_best = solve_poly(adv_max_rer_p, true, true);
    cout << "    stat=" << sr_best.n_stat << " (" << sr_best.n_min << "," << sr_best.n_sad << "," << sr_best.n_max << ") non-real roots:\n";
    for (const auto& nr : sr_best.nonreal) {
        cout << "      distT2=" << setprecision(5) << nr.dist_t2
             << " r1n=(" << nr.r1n.real() << "," << nr.r1n.imag() << ")"
             << " r2n=(" << nr.r2n.real() << "," << nr.r2n.imag() << ")\n";
    }
    return 0;
}
