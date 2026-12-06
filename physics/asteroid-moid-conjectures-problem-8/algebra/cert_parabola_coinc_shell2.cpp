// 100% Rigorous IEEE-754 Directed-Rounding Dual4-MVF Midpoint-Rouche Blow-Up Certificate
// for 3D Confocal Parabola Near-Coincidence Ball (Shell 2: eps in [0.002, 0.042]):
//   eps := max(1 - q, |sin(Om+om)|, |2 sin(I/2) cos Om|, |2 sin(I/2) sin Om|)
//
// Combined with cert_parabola_coinc (Shell 1: eps in (0, 0.002]), this certifies the ENTIRE
// coincidence ball eps in (0, 0.042], strictly covering coinc_tol = 0.020 (eps <= 0.040) in cert_parabolas_4d!
//
// Method:
//   Uses exact factored c_2(t), c_3(t) + exact dyadic symbolic c_4(t), c_5(t), c_6(t)
//   + exact rational L^1 tail majorant M7_HI * eps^5 (valid for ALL eps <= 0.042, kappa <= 0.501).
//   Uses 4-variable interval automatic differentiation (Dual4 Mean-Value Form) to preserve
//   ALL t-cancellation inside each partial derivative dP/du_i and pick the exact bottleneck split dim!
//
// Compile:
//   g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
//       cert_parabola_coinc_shell2.cpp -o cert_parabola_coinc_shell2

#pragma STDC FENV_ACCESS ON
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <omp.h>
#include <vector>

using namespace std;

constexpr double PI_LO = 3.141592653589793115997963468544185161590576171875;
constexpr double PI_HI = 3.141592653589793560087173318606801331043243408203125;
constexpr double TWO_PI_LO = 6.28318530717958623199592693708837032318115234375;
constexpr double TWO_PI_HI = 6.28318530717958712017434663721360266208648681640625;
constexpr double HALF_PI_LO = 1.5707963267948965579989817342720925807952880859375;
constexpr double HALF_PI_HI = 1.5707963267948967800435866593034006655216217041015625;

// Continuous FE_UPWARD IEEE-754 interval arithmetic (-RU(-x) = RD(x))
inline double add_up(double a, double b) { volatile double x = a, y = b; return x + y; }
inline double add_dn(double a, double b) { volatile double x = -a, y = -b; return -(x + y); }
inline double sub_up(double a, double b) { volatile double x = a, y = b; return x - y; }
inline double sub_dn(double a, double b) { volatile double x = b, y = a; return -(x - y); }
inline double mul_up(double a, double b) { volatile double x = a, y = b; return x * y; }
inline double mul_dn(double a, double b) { volatile double x = -a, y = b; return -(x * y); }
inline double div_up(double a, double b) { volatile double x = a, y = b; return x / y; }
inline double div_dn(double a, double b) { volatile double x = -a, y = b; return -(x / y); }

struct Iv {
    double lo, hi;
    constexpr Iv() : lo(0.0), hi(0.0) {}
    constexpr Iv(double v) : lo(v), hi(v) {}
    constexpr Iv(double l, double h) : lo(l), hi(h) {}
    inline double mid() const { return 0.5 * lo + 0.5 * hi; }
    inline double rad_up(double m) const { return max(sub_up(hi, m), sub_up(m, lo)); }
    inline double width_up() const { return sub_up(hi, lo); }
    inline double abs_hi() const { return max(fabs(lo), fabs(hi)); }
    inline bool is_zero() const { return lo == 0.0 && hi == 0.0; }
};

inline Iv operator+(const Iv& a, const Iv& b) { return {add_dn(a.lo, b.lo), add_up(a.hi, b.hi)}; }
inline Iv operator-(const Iv& a, const Iv& b) { return {sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)}; }
inline Iv operator-(const Iv& a) { return {-a.hi, -a.lo}; }
inline Iv operator*(const Iv& a, const Iv& b) {
    if (a.is_zero() || b.is_zero()) return {0.0, 0.0};
    double p1 = mul_dn(a.lo, b.lo), p2 = mul_dn(a.lo, b.hi), p3 = mul_dn(a.hi, b.lo), p4 = mul_dn(a.hi, b.hi);
    double q1 = mul_up(a.lo, b.lo), q2 = mul_up(a.lo, b.hi), q3 = mul_up(a.hi, b.lo), q4 = mul_up(a.hi, b.hi);
    return {min(min(p1, p2), min(p3, p4)), max(max(q1, q2), max(q3, q4))};
}
inline Iv sqr(const Iv& a) {
    if (a.lo >= 0.0) return {mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi)};
    if (a.hi <= 0.0) return {mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo)};
    double m = max(-a.lo, a.hi);
    return {0.0, mul_up(m, m)};
}

inline Iv pad_ulp(double l, double h, int n = 16) {
    for (int i = 0; i < n; ++i) {
        l = nextafter(l, -numeric_limits<double>::infinity());
        h = nextafter(h, numeric_limits<double>::infinity());
    }
    return {l, h};
}
inline Iv sqrt_iv(const Iv& a) {
    double lo = (a.lo <= 0.0) ? 0.0 : sqrt(a.lo);
    double hi = sqrt(a.hi);
    Iv r = pad_ulp(lo, hi, 8);
    if (r.lo < 0.0) r.lo = 0.0;
    return r;
}
inline Iv inv_pos_iv(const Iv& a) { return {div_dn(1.0, a.hi), div_up(1.0, a.lo)}; }
inline Iv cos_iv(const Iv& x) {
    if (sub_up(x.hi, x.lo) >= TWO_PI_LO) return {-1.0, 1.0};
    double ca = cos(x.lo), cb = cos(x.hi);
    Iv r = pad_ulp(min(ca, cb), max(ca, cb), 16);
    long long m_lo = (long long)floor((x.lo - 1e-12) / PI_LO);
    long long m_hi = (long long)ceil((x.hi + 1e-12) / PI_LO);
    for (long long m = m_lo; m <= m_hi; ++m) {
        double mp_lo = (m >= 0) ? m * PI_LO : m * PI_HI;
        double mp_hi = (m >= 0) ? m * PI_HI : m * PI_LO;
        if (mp_hi >= x.lo - 1e-12 && mp_lo <= x.hi + 1e-12) {
            if (m % 2 == 0) r.hi = 1.0;
            else r.lo = -1.0;
        }
    }
    r.lo = max(-1.0, r.lo); r.hi = min(1.0, r.hi);
    return r;
}
inline Iv sin_iv(const Iv& x) { return cos_iv(x - Iv(HALF_PI_LO, HALF_PI_HI)); }
inline Iv atan_iv(const Iv& x) { return pad_ulp(atan(x.lo), atan(x.hi), 16); }

// 4-variable interval Dual number (value + 4 exact partial derivatives in FE_UPWARD Iv!)
struct Dual4 {
    Iv v;
    Iv d[4];
    constexpr Dual4() : v(0.0), d{Iv(0.0), Iv(0.0), Iv(0.0), Iv(0.0)} {}
    constexpr Dual4(double c) : v(c), d{Iv(0.0), Iv(0.0), Iv(0.0), Iv(0.0)} {}
    constexpr Dual4(const Iv& c) : v(c), d{Iv(0.0), Iv(0.0), Iv(0.0), Iv(0.0)} {}
    static inline Dual4 var(const Iv& x, int idx) {
        Dual4 r(x);
        r.d[idx] = Iv(1.0);
        return r;
    }
};

inline Dual4 operator+(const Dual4& a, const Dual4& b) {
    Dual4 r; r.v = a.v + b.v;
    for (int i = 0; i < 4; ++i) r.d[i] = a.d[i] + b.d[i];
    return r;
}
inline Dual4 operator-(const Dual4& a, const Dual4& b) {
    Dual4 r; r.v = a.v - b.v;
    for (int i = 0; i < 4; ++i) r.d[i] = a.d[i] - b.d[i];
    return r;
}
inline Dual4 operator-(const Dual4& a) {
    Dual4 r; r.v = -a.v;
    for (int i = 0; i < 4; ++i) r.d[i] = -a.d[i];
    return r;
}
inline Dual4 operator*(const Dual4& a, const Dual4& b) {
    Dual4 r; r.v = a.v * b.v;
    for (int i = 0; i < 4; ++i) r.d[i] = a.d[i] * b.v + a.v * b.d[i];
    return r;
}
inline Dual4 sqr(const Dual4& a) {
    Dual4 r; r.v = sqr(a.v);
    Iv two_a = Iv(2.0) * a.v;
    for (int i = 0; i < 4; ++i) r.d[i] = two_a * a.d[i];
    return r;
}

struct CIv {
    Iv re, im;
    constexpr CIv() : re(0.0), im(0.0) {}
    constexpr CIv(Iv r, Iv i = Iv(0.0)) : re(r), im(i) {}
    inline double abs_hi() const {
        double a = re.abs_hi(), b = im.abs_hi();
        return sqrt_iv(Iv(add_up(mul_up(a, a), mul_up(b, b)))).hi;
    }
    inline double abs_lo() const {
        double a = (re.lo > 0.0) ? re.lo : ((re.hi < 0.0) ? -re.hi : 0.0);
        double b = (im.lo > 0.0) ? im.lo : ((im.hi < 0.0) ? -im.hi : 0.0);
        if (a == 0.0 && b == 0.0) return 0.0;
        return sqrt_iv(Iv(add_dn(mul_dn(a, a), mul_dn(b, b)))).lo;
    }
};
inline CIv operator+(const CIv& a, const CIv& b) { return {a.re + b.re, a.im + b.im}; }
inline CIv operator-(const CIv& a, const CIv& b) { return {a.re - b.re, a.im - b.im}; }
inline CIv operator*(const CIv& a, const CIv& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }
inline CIv operator*(const Iv& a, const CIv& b) { return {a * b.re, a * b.im}; }

#include "parabola_coinc_c4_c6.hpp"

// Precomputed circles |t - i| = r for 5 radii, coarse (32 arcs) + fine (96 arcs)
static constexpr int NRAD = 5;
static constexpr double RADII[NRAD] = {0.15, 0.30, 0.48, 0.64, 0.78};
static constexpr int NARC_C = 32;
static constexpr int NARC_F = 96;

template<int NA>
struct CircleGridT {
    CIv t_pt[NA + 1];
    CIv t_arc[NA];
    CIv op_pt[NA + 1], op2_pt[NA + 1], op3_pt[NA + 1];
    CIv op_arc[NA], op2_arc[NA], op3_arc[NA];
    double tpow_hi_arc[NA][10];
};
CircleGridT<NARC_C> GRIDS_C[NRAD];
CircleGridT<NARC_F> GRIDS_F[NRAD];

template<int NA>
void fill_grid(CircleGridT<NA>& g, double r) {
    Iv dth_iv(div_dn(TWO_PI_LO, (double)NA), div_up(TWO_PI_HI, (double)NA));
    Iv r_iv(r);
    for (int k = 0; k <= NA; ++k) {
        Iv th = Iv((double)k) * dth_iv;
        g.t_pt[k] = (k == 0 || k == NA)
            ? CIv(r_iv, Iv(1.0))
            : CIv(r_iv * cos_iv(th), Iv(1.0) + r_iv * sin_iv(th));
        CIv t2 = g.t_pt[k] * g.t_pt[k];
        g.op_pt[k] = CIv(Iv(1.0) + t2.re, t2.im);
        g.op2_pt[k] = g.op_pt[k] * g.op_pt[k];
        g.op3_pt[k] = g.op2_pt[k] * g.op_pt[k];
    }
    for (int k = 0; k < NA; ++k) {
        Iv th_lo = Iv((double)k) * dth_iv;
        Iv th_hi = Iv((double)(k + 1)) * dth_iv;
        Iv th_arc(th_lo.lo, th_hi.hi);
        g.t_arc[k] = CIv(r_iv * cos_iv(th_arc), Iv(1.0) + r_iv * sin_iv(th_arc));
        CIv t2 = g.t_arc[k] * g.t_arc[k];
        g.op_arc[k] = CIv(Iv(1.0) + t2.re, t2.im);
        g.op2_arc[k] = g.op_arc[k] * g.op_arc[k];
        g.op3_arc[k] = g.op2_arc[k] * g.op_arc[k];
        double ah = g.t_arc[k].abs_hi();
        g.tpow_hi_arc[k][0] = 1.0;
        for (int j = 1; j < 10; ++j) g.tpow_hi_arc[k][j] = mul_up(g.tpow_hi_arc[k][j - 1], ah);
    }
}

void init_grids() {
    fesetround(FE_UPWARD);
    for (int ri = 0; ri < NRAD; ++ri) {
        fill_grid<NARC_C>(GRIDS_C[ri], RADII[ri]);
        fill_grid<NARC_F>(GRIDS_F[ri], RADII[ri]);
    }
    fesetround(FE_TONEAREST);
}

struct Box {
    int face; // 0..6
    Iv u1, u2, u3;
    Iv eps;
    int depth;
};

template<typename T>
struct PolyCoeffsT {
    array<T, 4> w;
    T dkap_c;
    array<T, 7> eq6;
    array<T, 10> r4;
};

inline Iv compute_kappa_iv(const Iv& s2) {
    return inv_pos_iv(Iv(1.0) + sqrt_iv(Iv(1.0) - s2));
}
inline Dual4 compute_kappa_dual4(const Dual4& s2) {
    Iv ca = sqrt_iv(Iv(1.0) - s2.v);
    Iv kap = inv_pos_iv(Iv(1.0) + ca);
    Iv dkap_ds2 = sqr(kap) * inv_pos_iv(Iv(2.0) * ca);
    Dual4 r(kap);
    for (int i = 0; i < 4; ++i) r.d[i] = dkap_ds2 * s2.d[i];
    return r;
}

template<typename T>
PolyCoeffsT<T> eval_coeffs_t(const T& ell, const T& gam, const T& bx, const T& by, const T& eps, const T& kappa) {
    T s2 = sqr(eps * gam);
    T dkap = T(0.5) * s2 * sqr(kappa);

    T ell2 = sqr(ell), gam2 = sqr(gam), bx2 = sqr(bx), by2 = sqr(by);
    T bxy = bx * by, eg = ell * gam;
    T gam3 = gam * gam2, ell3 = ell * ell2;

    PolyCoeffsT<T> c;
    c.w[0] = T(-8.0)*bxy + T(4.0)*eg;
    c.w[1] = T(-8.0)*by2 + T(16.0)*bx2 + T(4.0)*gam2 + T(4.0)*ell2;
    c.w[2] = T(24.0)*bxy + T(12.0)*eg;
    c.w[3] = T(8.0)*by2  + T(8.0)*gam2;
    c.dkap_c = T(16.0) * dkap * gam2;

    c.eq6[0] = eps * (T(-2.0)*gam*by2 + (T(1.0) - T(4.0)*kappa)*gam3 + T(34.0)*ell*bxy + T(-16.0)*ell2*gam);
    c.eq6[1] = eps * (T(14.0)*gam*bxy + T(32.0)*ell*by2 + T(-64.0)*ell*bx2 + (T(9.0) - T(64.0)*kappa)*ell*gam2 + T(-12.0)*ell3);
    c.eq6[2] = eps * (T(6.0)*gam*by2 + T(-16.0)*gam*bx2 + (T(2.0) - T(20.0)*kappa)*gam3 + T(-64.0)*ell*bxy + T(-52.0)*ell2*gam);
    c.eq6[3] = eps * (T(-8.0)*gam*bxy + T(-4.0)*ell*by2 + T(-48.0)*ell*bx2 + (T(6.0) - T(104.0)*kappa)*ell*gam2 + T(-8.0)*ell3);
    c.eq6[4] = eps * (T(-2.0)*gam*by2 + (T(-3.0) - T(4.0)*kappa)*gam3 + T(-66.0)*ell*bxy + T(-24.0)*ell2*gam);
    c.eq6[5] = eps * (T(10.0)*gam*bxy + T(-20.0)*ell*by2 + (T(9.0) - T(40.0)*kappa)*ell*gam2);
    c.eq6[6] = eps * (T(6.0)*gam*by2 + T(12.0)*kappa*gam3);

    eval_exact_r4_to_r6_t<T>(ell, gam, bx, by, kappa, eps, c.r4);
    return c;
}

inline CIv eval_iv_node(const PolyCoeffsT<Iv>& c, const CIv& t, const CIv& op, const CIv& op2, const CIv& op3) {
    CIv W = ((CIv(c.w[3]) * t + CIv(c.w[2])) * t + CIv(c.w[1])) * t + CIv(c.w[0]);
    CIv Q(c.eq6[6]);
    for (int j = 5; j >= 0; --j) Q = Q * t + CIv(c.eq6[j]);
    CIv R4(c.r4[9]);
    for (int j = 8; j >= 0; --j) R4 = R4 * t + CIv(c.r4[j]);
    return op2 * W + (c.dkap_c * (t * op3)) + (op * Q) + R4;
}

// Extract partial-derivative PolyCoeffsT<Iv> for variable dim in 0..3 from Dual4 coeffs!
inline PolyCoeffsT<Iv> extract_deriv(const PolyCoeffsT<Dual4>& cd, int dim) {
    PolyCoeffsT<Iv> r;
    for (int i = 0; i < 4; ++i) r.w[i] = cd.w[i].d[dim];
    r.dkap_c = cd.dkap_c.d[dim];
    for (int i = 0; i < 7; ++i) r.eq6[i] = cd.eq6[i].d[dim];
    for (int i = 0; i < 10; ++i) r.r4[i] = cd.r4[i].d[dim];
    return r;
}

template<int NA>
bool cert_circle_mvf_t(const CircleGridT<NA>& g, const PolyCoeffsT<Iv>& cm,
                       const PolyCoeffsT<Iv> dP[4], const double h[4],
                       double eps_hi, double sens_out[4]) {
    double eh2 = mul_up(eps_hi, eps_hi);
    double eh5 = mul_up(mul_up(eh2, eh2), eps_hi);
    double rem7_rad[10];
    for (int j = 0; j < 10; ++j) rem7_rad[j] = mul_up(M7_HI[j], eh5);

    Iv total_ang(0.0);
    CIv w_prev = eval_iv_node(cm, g.t_pt[0], g.op_pt[0], g.op2_pt[0], g.op3_pt[0]);
    CIv w_first = w_prev;
    double local_sens[4] = {0.0, 0.0, 0.0, 0.0};

    for (int k = 0; k < NA; ++k) {
        CIv Vm = eval_iv_node(cm, g.t_arc[k], g.op_arc[k], g.op2_arc[k], g.op3_arc[k]);
        double vm_lo = Vm.abs_lo();
        if (vm_lo <= 0.0) return false;

        // Exact MVF error bound: sum_{i=0}^3 |dP/du_i(B; arc_k)|_hi * h_i (preserving full t-cancellation!)
        double diff_re = 0.0, diff_im = 0.0;
        for (int i = 0; i < 4; ++i) {
            CIv g_i = eval_iv_node(dP[i], g.t_arc[k], g.op_arc[k], g.op2_arc[k], g.op3_arc[k]);
            double cr = mul_up(g_i.re.abs_hi(), h[i]);
            double ci = mul_up(g_i.im.abs_hi(), h[i]);
            diff_re = add_up(diff_re, cr);
            diff_im = add_up(diff_im, ci);
            double s_i = mul_up(g_i.abs_hi(), h[i]);
            if (s_i > local_sens[i]) local_sens[i] = s_i;
        }
        double diff_hi = sqrt_iv(Iv(add_up(mul_up(diff_re, diff_re), mul_up(diff_im, diff_im)))).hi;
        double rb = 0.0;
        for (int j = 0; j < 10; ++j) rb = add_up(rb, mul_up(rem7_rad[j], g.tpow_hi_arc[k][j]));
        if (add_up(diff_hi, rb) >= vm_lo) {
            for (int i = 0; i < 4; ++i) sens_out[i] = local_sens[i];
            return false;
        }

        Iv dot_arc = Vm.re * w_prev.re + Vm.im * w_prev.im;
        if (dot_arc.lo <= 0.0) return false;
        CIv w_next = (k + 1 == NA) ? w_first
                     : eval_iv_node(cm, g.t_pt[k + 1], g.op_pt[k + 1], g.op2_pt[k + 1], g.op3_pt[k + 1]);
        Iv re_step = w_next.re * w_prev.re + w_next.im * w_prev.im;
        Iv im_step = w_next.im * w_prev.re - w_next.re * w_prev.im;
        if (re_step.lo <= 0.0) return false;
        total_ang = total_ang + atan_iv(im_step * inv_pos_iv(re_step));
        w_prev = w_next;
    }
    return total_ang.lo > mul_up(3.0, PI_HI);
}

bool certify_box(const Box& b, double sens_out[4]) {
    double m1 = b.u1.mid(), m2 = b.u2.mid(), m3 = b.u3.mid(), me = b.eps.mid();
    double h[4] = {b.u1.rad_up(m1), b.u2.rad_up(m2), b.u3.rad_up(m3), b.eps.rad_up(me)};

    // Build midpoint Iv params and box Dual4 params
    Iv ell_m, gam_m, bx_m, by_m;
    Dual4 ell_d, gam_d, bx_d, by_d;
    Dual4 du1 = Dual4::var(b.u1, 0), du2 = Dual4::var(b.u2, 1), du3 = Dual4::var(b.u3, 2), deps = Dual4::var(b.eps, 3);
    switch (b.face) {
        case 0: ell_m=Iv(1.0);  gam_m=Iv(m1); bx_m=Iv(m2); by_m=Iv(m3); ell_d=Dual4(1.0);  gam_d=du1; bx_d=du2; by_d=du3; break;
        case 1: ell_m=Iv(m1); gam_m=Iv(1.0);  bx_m=Iv(m2); by_m=Iv(m3); ell_d=du1; gam_d=Dual4(1.0);  bx_d=du2; by_d=du3; break;
        case 2: ell_m=Iv(m1); gam_m=Iv(-1.0); bx_m=Iv(m2); by_m=Iv(m3); ell_d=du1; gam_d=Dual4(-1.0); bx_d=du2; by_d=du3; break;
        case 3: ell_m=Iv(m1); gam_m=Iv(m2); bx_m=Iv(1.0);  by_m=Iv(m3); ell_d=du1; gam_d=du2; bx_d=Dual4(1.0);  by_d=du3; break;
        case 4: ell_m=Iv(m1); gam_m=Iv(m2); bx_m=Iv(-1.0); by_m=Iv(m3); ell_d=du1; gam_d=du2; bx_d=Dual4(-1.0); by_d=du3; break;
        case 5: ell_m=Iv(m1); gam_m=Iv(m2); bx_m=Iv(m3); by_m=Iv(1.0);  ell_d=du1; gam_d=du2; bx_d=du3; by_d=Dual4(1.0);  break;
        case 6: ell_m=Iv(m1); gam_m=Iv(m2); bx_m=Iv(m3); by_m=Iv(-1.0); ell_d=du1; gam_d=du2; bx_d=du3; by_d=Dual4(-1.0); break;
    }

    Iv kap_m = compute_kappa_iv(sqr(Iv(me) * gam_m));
    PolyCoeffsT<Iv> cm = eval_coeffs_t<Iv>(ell_m, gam_m, bx_m, by_m, Iv(me), kap_m);

    Dual4 kap_d = compute_kappa_dual4(sqr(deps * gam_d));
    PolyCoeffsT<Dual4> cd = eval_coeffs_t<Dual4>(ell_d, gam_d, bx_d, by_d, deps, kap_d);
    PolyCoeffsT<Iv> dP[4];
    for (int i = 0; i < 4; ++i) dP[i] = extract_deriv(cd, i);

    // Pick best radius at midpoint using fast float check
    double best_mn = -1.0;
    int best_ri = 0;
    for (int ri = 0; ri < NRAD; ++ri) {
        double r = RADII[ri];
        double mn = 1e30;
        for (int k = 0; k < 16; ++k) {
            double th = 2.0 * 3.14159265358979323846 * k / 16.0;
            complex<double> t(r * cos(th), 1.0 + r * sin(th));
            complex<double> op = 1.0 + t * t;
            complex<double> W = ((cm.w[3].mid()*t + cm.w[2].mid())*t + cm.w[1].mid())*t + cm.w[0].mid();
            complex<double> Q = cm.eq6[6].mid();
            for (int j = 5; j >= 0; --j) Q = Q * t + cm.eq6[j].mid();
            complex<double> R4 = cm.r4[9].mid();
            for (int j = 8; j >= 0; --j) R4 = R4 * t + cm.r4[j].mid();
            double v = abs(op*op*W + cm.dkap_c.mid()*t*op*op*op + op*Q + R4);
            if (v < mn) mn = v;
        }
        if (mn > best_mn) { best_mn = mn; best_ri = ri; }
    }

    for (int i = 0; i < 4; ++i) sens_out[i] = h[i];
    double s_best[4] = {0, 0, 0, 0};
    for (int i = 0; i < NRAD; ++i) {
        int ri = (best_ri + i) % NRAD;
        double st[4] = {0, 0, 0, 0};
        if (cert_circle_mvf_t<NARC_C>(GRIDS_C[ri], cm, dP, h, b.eps.hi, st)) return true;
        if (i == 0) for (int j = 0; j < 4; ++j) s_best[j] = st[j];
    }
    for (int i = 0; i < NRAD; ++i) {
        int ri = (best_ri + i) % NRAD;
        double st[4] = {0, 0, 0, 0};
        if (cert_circle_mvf_t<NARC_F>(GRIDS_F[ri], cm, dP, h, b.eps.hi, st)) return true;
        if (i == 0 && (st[0]+st[1]+st[2]+st[3] > 0.0)) for (int j = 0; j < 4; ++j) s_best[j] = st[j];
    }
    if (s_best[0] + s_best[1] + s_best[2] + s_best[3] > 0.0)
        for (int j = 0; j < 4; ++j) sens_out[j] = s_best[j];
    return false;
}

void self_test() {
    fesetround(FE_UPWARD);
    // Verify Dual4 partial derivatives against central finite differences!
    double p[4] = {-0.53, 0.41, -0.27, 0.031};
    Dual4 ell(1.0), gam = Dual4::var(Iv(p[0]), 0), bx = Dual4::var(Iv(p[1]), 1), by = Dual4::var(Iv(p[2]), 2), eps = Dual4::var(Iv(p[3]), 3);
    Dual4 kap = compute_kappa_dual4(sqr(eps * gam));
    PolyCoeffsT<Dual4> cd = eval_coeffs_t<Dual4>(ell, gam, bx, by, eps, kap);
    CIv t(Iv(0.3), Iv(1.2));
    CIv op = CIv(Iv(1.0)) + t * t;
    double max_err = 0.0;
    double dh = 1e-6;
    for (int dim = 0; dim < 4; ++dim) {
        PolyCoeffsT<Iv> dPi = extract_deriv(cd, dim);
        CIv ad = eval_iv_node(dPi, t, op, op*op, op*op*op);
        double pp[4], pm[4];
        for (int j = 0; j < 4; ++j) pp[j] = pm[j] = p[j];
        pp[dim] += dh; pm[dim] -= dh;
        auto eval_pt = [&](double q[4]) {
            Iv kp = compute_kappa_iv(sqr(Iv(q[3]) * Iv(q[0])));
            PolyCoeffsT<Iv> cp = eval_coeffs_t<Iv>(Iv(1.0), Iv(q[0]), Iv(q[1]), Iv(q[2]), Iv(q[3]), kp);
            return eval_iv_node(cp, t, op, op*op, op*op*op);
        };
        CIv vp = eval_pt(pp), vm = eval_pt(pm);
        double fd_re = (vp.re.mid() - vm.re.mid()) / (2.0 * dh);
        double fd_im = (vp.im.mid() - vm.im.mid()) / (2.0 * dh);
        max_err = max(max_err, hypot(ad.re.mid() - fd_re, ad.im.mid() - fd_im));
    }
    fesetround(FE_TONEAREST);
    cout << "Self-test Dual4 AD vs FD max error = " << max_err << "\n" << flush;
    assert(max_err < 1e-6);
}

int main(int argc, char** argv) {
    init_grids();
    self_test();
    auto t0 = chrono::steady_clock::now();
    double eps_lo = (argc >= 2) ? atof(argv[1]) : 0.002;
    double eps_hi = (argc >= 3) ? atof(argv[2]) : 0.042;
    int max_depth = (argc >= 4) ? atoi(argv[3]) : 24;
    assert(eps_lo >= 0.0 && eps_hi <= 0.042 && eps_hi > eps_lo);

    cout << "=== 100% RIGOROUS DUAL4-MVF MIDPOINT-ROUCHE PARABOLA COINCIDENCE CERTIFICATE ===\n";
    cout << "Domain: 7 faces of L_inf half-sphere x eps in [" << eps_lo << ", " << eps_hi << "]\n" << flush;

    vector<Box> init_boxes;
    int n_u = 4, n_e = 4;
    for (int f = 0; f < 7; ++f) {
        double a1 = (f == 0) ? -1.0 : 0.0, b1 = 1.0;
        for (int i1 = 0; i1 < n_u; ++i1) {
            Iv iv1(a1 + (b1 - a1) * i1 / n_u, a1 + (b1 - a1) * (i1 + 1) / n_u);
            for (int i2 = 0; i2 < n_u; ++i2) {
                Iv iv2(-1.0 + 2.0 * i2 / n_u, -1.0 + 2.0 * (i2 + 1) / n_u);
                for (int i3 = 0; i3 < n_u; ++i3) {
                    Iv iv3(-1.0 + 2.0 * i3 / n_u, -1.0 + 2.0 * (i3 + 1) / n_u);
                    for (int ie = 0; ie < n_e; ++ie) {
                        Iv ive(eps_lo + (eps_hi - eps_lo) * ie / n_e,
                               eps_lo + (eps_hi - eps_lo) * (ie + 1) / n_e);
                        init_boxes.push_back({f, iv1, iv2, iv3, ive, 0});
                    }
                }
            }
        }
    }

    atomic<long long> cnt_cert{0}, cnt_split{0}, cnt_fail{0}, cnt_done{0};
    atomic<int> max_d{0};
    mutex mtx;
    vector<Box> fails;

    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp for schedule(dynamic, 1)
        for (size_t idx = 0; idx < init_boxes.size(); ++idx) {
            vector<Box> stk;
            stk.push_back(init_boxes[idx]);
            while (!stk.empty()) {
                Box b = stk.back(); stk.pop_back();
                double sens[4];
                if (certify_box(b, sens)) { cnt_cert++; continue; }
                if (b.depth >= max_depth) {
                    cnt_fail++;
                    lock_guard<mutex> lk(mtx);
                    if (fails.size() < 5) fails.push_back(b);
                    continue;
                }
                cnt_split++;
                int cm = max_d.load();
                while (b.depth + 1 > cm && !max_d.compare_exchange_weak(cm, b.depth + 1)) {}

                int dim = 0;
                for (int j = 1; j < 4; ++j) if (sens[j] > sens[dim]) dim = j;
                Box c1 = b, c2 = b; c1.depth = c2.depth = b.depth + 1;
                if (dim == 0) { double m = b.u1.mid(); c1.u1 = {b.u1.lo, m}; c2.u1 = {m, b.u1.hi}; }
                else if (dim == 1) { double m = b.u2.mid(); c1.u2 = {b.u2.lo, m}; c2.u2 = {m, b.u2.hi}; }
                else if (dim == 2) { double m = b.u3.mid(); c1.u3 = {b.u3.lo, m}; c2.u3 = {m, b.u3.hi}; }
                else { double m = b.eps.mid(); c1.eps = {b.eps.lo, m}; c2.eps = {m, b.eps.hi}; }
                stk.push_back(c1); stk.push_back(c2);
            }
            long long dn = ++cnt_done;
            if (dn % 200 == 0 || dn == (long long)init_boxes.size()) {
                fesetround(FE_TONEAREST);
                lock_guard<mutex> lk(mtx);
                double sc = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                cout << "  [prog " << dn << "/" << init_boxes.size() << " @ " << fixed << setprecision(1) << sc
                     << "s] cert=" << cnt_cert.load() << " fail=" << cnt_fail.load() << " max_d=" << max_d.load() << "\n" << flush;
                fesetround(FE_UPWARD);
            }
        }
        fesetround(FE_TONEAREST);
    }

    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  Wall time:           " << fixed << setprecision(2) << secs << " s\n";
    cout << "  Certified boxes:     " << cnt_cert.load() << "\n";
    cout << "  Total splits:        " << cnt_split.load() << "\n";
    cout << "  Max recursion depth: " << max_d.load() << "\n";
    cout << "  UNRESOLVED / FAILED: " << cnt_fail.load() << "\n";
    for (const auto& fb : fails) {
        cout << "  FAIL face=" << fb.face << setprecision(5)
             << " u1=[" << fb.u1.lo << "," << fb.u1.hi
             << "] u2=[" << fb.u2.lo << "," << fb.u2.hi
             << "] u3=[" << fb.u3.lo << "," << fb.u3.hi
             << "] eps=[" << fb.eps.lo << "," << fb.eps.hi << "]\n";
    }
    return (cnt_fail.load() == 0) ? 0 : 1;
}
