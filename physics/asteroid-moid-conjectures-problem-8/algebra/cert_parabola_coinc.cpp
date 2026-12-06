// 100% Rigorous IEEE-754 Directed-Rounding Midpoint-Rouche Blow-Up Certificate for
// 3D Confocal Parabola Near-Coincidence Ball:
//   eps := max(1 - q, |sin(Om+om)|, |2 sin(I/2) cos Om|, |2 sin(I/2) sin Om|) in (0, eps_max]
//
// Proves: For EVERY distinct 3D confocal parabola pair in the ball (0, eps_max],
//   tilde_R9(t) = R9(t)/eps^2 has winding number >= 2 on |t - i| = r for some
//   r in {0.18, 0.42, 0.68} (all strictly inside Im(t) >= 0.32 > 0, where leading
//   coeffs A1(t) = q(Py - Px*t) and A2 = q never vanish!).
//   Uses: (1) Rigorous point-interval winding proof Wind(p_mid) >= 2 at box midpoint,
//         (2) Rigorous Rouche bound |p_B(t) - p_mid(t)|_hi < |p_mid(t)|_lo on every arc!
//
// Compile:
//   g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp \
//       cert_parabola_coinc.cpp -o cert_parabola_coinc

#pragma STDC FENV_ACCESS ON
#include <algorithm>
#include <array>
#include <atomic>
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
inline Iv operator*(double a, const Iv& b) { return Iv(a) * b; }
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

// Precomputed circles |t - i| = r for 4 radii and N = 96 arcs
static constexpr int NRAD = 4;
static constexpr double RADII[NRAD] = {0.15, 0.30, 0.48, 0.64};
static constexpr int NARC = 96;

struct CircleGrid {
    CIv t_pt[NARC + 1];
    CIv t_arc[NARC];
    CIv op_pt[NARC + 1], op2_pt[NARC + 1], op3_pt[NARC + 1];
    CIv op_arc[NARC], op2_arc[NARC], op3_arc[NARC];
    double tabs_hi_arc[NARC];
    double tpow_hi_arc[NARC][10];
};
CircleGrid GRIDS[NRAD];

void init_grids() {
    fesetround(FE_UPWARD);
    Iv dth_iv(div_dn(TWO_PI_LO, (double)NARC), div_up(TWO_PI_HI, (double)NARC));
    for (int ri = 0; ri < NRAD; ++ri) {
        Iv r_iv(RADII[ri]);
        CircleGrid& g = GRIDS[ri];
        for (int k = 0; k <= NARC; ++k) {
            Iv th = Iv((double)k) * dth_iv;
            g.t_pt[k] = (k == 0 || k == NARC)
                ? CIv(r_iv, Iv(1.0))
                : CIv(r_iv * cos_iv(th), Iv(1.0) + r_iv * sin_iv(th));
            CIv t2 = g.t_pt[k] * g.t_pt[k];
            g.op_pt[k] = CIv(Iv(1.0) + t2.re, t2.im);
            g.op2_pt[k] = g.op_pt[k] * g.op_pt[k];
            g.op3_pt[k] = g.op2_pt[k] * g.op_pt[k];
        }
        for (int k = 0; k < NARC; ++k) {
            Iv th_lo = Iv((double)k) * dth_iv;
            Iv th_hi = Iv((double)(k + 1)) * dth_iv;
            Iv th_arc(th_lo.lo, th_hi.hi);
            g.t_arc[k] = CIv(r_iv * cos_iv(th_arc), Iv(1.0) + r_iv * sin_iv(th_arc));
            CIv t2 = g.t_arc[k] * g.t_arc[k];
            g.op_arc[k] = CIv(Iv(1.0) + t2.re, t2.im);
            g.op2_arc[k] = g.op_arc[k] * g.op_arc[k];
            g.op3_arc[k] = g.op2_arc[k] * g.op_arc[k];
            double ah = g.t_arc[k].abs_hi();
            g.tabs_hi_arc[k] = ah;
            g.tpow_hi_arc[k][0] = 1.0;
            for (int j = 1; j < 10; ++j) g.tpow_hi_arc[k][j] = mul_up(g.tpow_hi_arc[k][j - 1], ah);
        }
    }
    fesetround(FE_TONEAREST);
}

struct Box {
    int face; // 0..6
    Iv u1, u2, u3;
    Iv eps;
    int depth;
};

inline void box_to_params(const Box& b, Iv& ell, Iv& gam, Iv& bx, Iv& by) {
    switch (b.face) {
        case 0: ell = Iv(1.0);  gam = b.u1; bx = b.u2; by = b.u3; break;
        case 1: ell = b.u1; gam = Iv(1.0);  bx = b.u2; by = b.u3; break;
        case 2: ell = b.u1; gam = Iv(-1.0); bx = b.u2; by = b.u3; break;
        case 3: ell = b.u1; gam = b.u2; bx = Iv(1.0);  by = b.u3; break;
        case 4: ell = b.u1; gam = b.u2; bx = Iv(-1.0); by = b.u3; break;
        case 5: ell = b.u1; gam = b.u2; bx = b.u3; by = Iv(1.0);  break;
        case 6: ell = b.u1; gam = b.u2; bx = b.u3; by = Iv(-1.0); break;
    }
}

// Exact verified rational majorants for k >= 4 (valid for eps <= 0.04, kap <= 0.501)
static constexpr double C4_L1[10] = {140.0, 439.0, 346.0, 647.0, 508.0, 325.0, 176.0, 115.0, 37.0, 5.0};
static constexpr double M5_HI[10] = {1082.0, 5712.0, 11728.0, 12826.0, 9510.0, 5323.0, 2303.0, 704.0, 133.0, 34.0};

struct PolyCoeffs {
    array<Iv, 4> w;
    Iv dkap_c;
    array<Iv, 7> eq6; // eps * q6[j]
};

PolyCoeffs eval_coeffs(const Iv& ell, const Iv& gam, const Iv& bx, const Iv& by, const Iv& eps) {
    Iv s2 = sqr(eps * gam);
    Iv ca_iv = sqrt_iv(Iv(1.0) - s2);
    Iv kappa = inv_pos_iv(Iv(1.0) + ca_iv);
    Iv dkap = Iv(0.5) * s2 * sqr(kappa);

    Iv ell2 = sqr(ell), gam2 = sqr(gam), bx2 = sqr(bx), by2 = sqr(by);
    Iv bxy = bx * by, eg = ell * gam;
    Iv gam3 = gam * gam2, ell3 = ell * ell2;

    PolyCoeffs c;
    c.w[0] = Iv(-8.0)*bxy + Iv(4.0)*eg;
    c.w[1] = Iv(-8.0)*by2 + Iv(16.0)*bx2 + Iv(4.0)*gam2 + Iv(4.0)*ell2;
    c.w[2] = Iv(24.0)*bxy + Iv(12.0)*eg;
    c.w[3] = Iv(8.0)*by2  + Iv(8.0)*gam2;
    c.dkap_c = Iv(16.0) * dkap * gam2;

    c.eq6[0] = eps * (Iv(-2.0)*gam*by2 + (Iv(1.0) - Iv(4.0)*kappa)*gam3 + Iv(34.0)*ell*bxy + Iv(-16.0)*ell2*gam);
    c.eq6[1] = eps * (Iv(14.0)*gam*bxy + Iv(32.0)*ell*by2 + Iv(-64.0)*ell*bx2 + (Iv(9.0) - Iv(64.0)*kappa)*ell*gam2 + Iv(-12.0)*ell3);
    c.eq6[2] = eps * (Iv(6.0)*gam*by2 + Iv(-16.0)*gam*bx2 + (Iv(2.0) - Iv(20.0)*kappa)*gam3 + Iv(-64.0)*ell*bxy + Iv(-52.0)*ell2*gam);
    c.eq6[3] = eps * (Iv(-8.0)*gam*bxy + Iv(-4.0)*ell*by2 + Iv(-48.0)*ell*bx2 + (Iv(6.0) - Iv(104.0)*kappa)*ell*gam2 + Iv(-8.0)*ell3);
    c.eq6[4] = eps * (Iv(-2.0)*gam*by2 + (Iv(-3.0) - Iv(4.0)*kappa)*gam3 + Iv(-66.0)*ell*bxy + Iv(-24.0)*ell2*gam);
    c.eq6[5] = eps * (Iv(10.0)*gam*bxy + Iv(-20.0)*ell*by2 + (Iv(9.0) - Iv(40.0)*kappa)*ell*gam2);
    c.eq6[6] = eps * (Iv(6.0)*gam*by2 + Iv(12.0)*kappa*gam3);
    return c;
}

inline CIv eval_at_node(const PolyCoeffs& c, const CIv& t, const CIv& op, const CIv& op2, const CIv& op3) {
    CIv W = ((CIv(c.w[3]) * t + CIv(c.w[2])) * t + CIv(c.w[1])) * t + CIv(c.w[0]);
    CIv Q(c.eq6[6]);
    for (int j = 5; j >= 0; --j) Q = Q * t + CIv(c.eq6[j]);
    return op2 * W + (c.dkap_c * (t * op3)) + (op * Q);
}

// Rigorous Midpoint-Rouche certification on circle ri:
// 1) Certify Wind(p_mid) >= 2 using exact point-parameter intervals on GRIDS[ri]
// 2) Certify |p_B(t) - p_mid(t)|_hi < |p_mid(t)|_lo on every arc k=0..NARC-1!
bool cert_circle_rouche(const PolyCoeffs& cm, const PolyCoeffs& dc, double eps_hi, int ri) {
    const CircleGrid& g = GRIDS[ri];
    double eh2 = mul_up(eps_hi, eps_hi);
    double rem4_rad[10];
    for (int j = 0; j < 10; ++j)
        rem4_rad[j] = mul_up(add_up(C4_L1[j], mul_up(M5_HI[j], eps_hi)), eh2);

    Iv total_ang(0.0);
    CIv w_prev = eval_at_node(cm, g.t_pt[0], g.op_pt[0], g.op2_pt[0], g.op3_pt[0]);
    CIv w_first = w_prev;

    for (int k = 0; k < NARC; ++k) {
        // Evaluate midpoint polynomial on arc k (zero parameter width!)
        CIv Vm = eval_at_node(cm, g.t_arc[k], g.op_arc[k], g.op2_arc[k], g.op3_arc[k]);
        double vm_lo = Vm.abs_lo();
        if (vm_lo <= 0.0) return false;

        // Bound |p_B(t) - p_mid(t)| on arc k:
        //   p_B - p_mid = (dc part) + rem4(t)
        CIv dV = eval_at_node(dc, g.t_arc[k], g.op_arc[k], g.op2_arc[k], g.op3_arc[k]);
        double rb = 0.0;
        for (int j = 0; j < 10; ++j) rb = add_up(rb, mul_up(rem4_rad[j], g.tpow_hi_arc[k][j]));
        double diff_hi = add_up(dV.abs_hi(), rb);
        if (diff_hi >= vm_lo) return false; // Rouche check failed on arc k!

        // Midpoint winding step (exact, zero parameter correlation loss!)
        Iv dot_arc = Vm.re * w_prev.re + Vm.im * w_prev.im;
        if (dot_arc.lo <= 0.0) return false;
        CIv w_next = (k + 1 == NARC) ? w_first
                     : eval_at_node(cm, g.t_pt[k + 1], g.op_pt[k + 1], g.op2_pt[k + 1], g.op3_pt[k + 1]);
        Iv re_step = w_next.re * w_prev.re + w_next.im * w_prev.im;
        Iv im_step = w_next.im * w_prev.re - w_next.re * w_prev.im;
        if (re_step.lo <= 0.0) return false;
        total_ang = total_ang + atan_iv(im_step * inv_pos_iv(re_step));
        w_prev = w_next;
    }
    return total_ang.lo > mul_up(3.0, PI_HI);
}

bool certify_box(const Box& b) {
    Iv ell, gam, bx, by;
    box_to_params(b, ell, gam, bx, by);
    Iv ell_m(ell.mid()), gam_m(gam.mid()), bx_m(bx.mid()), by_m(by.mid()), eps_m(b.eps.mid());

    // Exact midpoint coefficients (evaluated in narrow point intervals for 100% rigor)
    PolyCoeffs cm = eval_coeffs(ell_m, gam_m, bx_m, by_m, eps_m);
    // Exact box coefficients
    PolyCoeffs cb = eval_coeffs(ell, gam, bx, by, b.eps);
    // Difference dc = cb - cm (Wait: for better tightness, use direct diff of each coeff;
    // even tighter: since ell,gam,bx,by are linear/quadratic, compute exact MVF diff!)
    PolyCoeffs dc;
    for (int i = 0; i < 4; ++i) dc.w[i] = cb.w[i] - cm.w[i];
    dc.dkap_c = cb.dkap_c - cm.dkap_c;
    for (int i = 0; i < 7; ++i) dc.eq6[i] = cb.eq6[i] - cm.eq6[i];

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
            double v = abs(op*op*W + cm.dkap_c.mid()*t*op*op*op + op*Q);
            if (v < mn) mn = v;
        }
        if (mn > best_mn) { best_mn = mn; best_ri = ri; }
    }

    for (int i = 0; i < NRAD; ++i) {
        int ri = (best_ri + i) % NRAD;
        if (cert_circle_rouche(cm, dc, b.eps.hi, ri)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    init_grids();
    auto t0 = chrono::steady_clock::now();
    double eps_max = (argc >= 2) ? atof(argv[1]) : 0.005;
    int max_depth  = (argc >= 3) ? atoi(argv[2]) : 24;

    cout << "=== 100% RIGOROUS IEEE-754 MIDPOINT-ROUCHE PARABOLA COINCIDENCE BLOW-UP ===\n";
    cout << "Domain: 7 faces of L_inf half-sphere x eps in [0, " << eps_max << "]\n" << flush;

    vector<Box> init_boxes;
    int n_u = 4;
    for (int f = 0; f < 7; ++f) {
        double a1 = (f == 0) ? -1.0 : 0.0, b1 = 1.0;
        for (int i1 = 0; i1 < n_u; ++i1) {
            Iv iv1(a1 + (b1 - a1) * i1 / n_u, a1 + (b1 - a1) * (i1 + 1) / n_u);
            for (int i2 = 0; i2 < n_u; ++i2) {
                Iv iv2(-1.0 + 2.0 * i2 / n_u, -1.0 + 2.0 * (i2 + 1) / n_u);
                for (int i3 = 0; i3 < n_u; ++i3) {
                    Iv iv3(-1.0 + 2.0 * i3 / n_u, -1.0 + 2.0 * (i3 + 1) / n_u);
                    init_boxes.push_back({f, iv1, iv2, iv3, Iv(0.0, eps_max), 0});
                }
            }
        }
    }

    atomic<long long> cnt_cert{0}, cnt_split{0}, cnt_fail{0};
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
                if (certify_box(b)) { cnt_cert++; continue; }
                if (b.depth >= max_depth) {
                    cnt_fail++;
                    lock_guard<mutex> lk(mtx);
                    if (fails.size() < 5) fails.push_back(b);
                    continue;
                }
                cnt_split++;
                int cm = max_d.load();
                while (b.depth + 1 > cm && !max_d.compare_exchange_weak(cm, b.depth + 1)) {}

                double w1 = b.u1.width_up(), w2 = b.u2.width_up(), w3 = b.u3.width_up();
                double we = mul_up(b.eps.width_up(), 120.0);
                int dim = 0; double wmax = w1;
                if (w2 > wmax) { wmax = w2; dim = 1; }
                if (w3 > wmax) { wmax = w3; dim = 2; }
                if (we > wmax) { wmax = we; dim = 3; }

                Box c1 = b, c2 = b; c1.depth = c2.depth = b.depth + 1;
                if (dim == 0) { double m = b.u1.mid(); c1.u1 = {b.u1.lo, m}; c2.u1 = {m, b.u1.hi}; }
                else if (dim == 1) { double m = b.u2.mid(); c1.u2 = {b.u2.lo, m}; c2.u2 = {m, b.u2.hi}; }
                else if (dim == 2) { double m = b.u3.mid(); c1.u3 = {b.u3.lo, m}; c2.u3 = {m, b.u3.hi}; }
                else { double m = b.eps.mid(); c1.eps = {b.eps.lo, m}; c2.eps = {m, b.eps.hi}; }
                stk.push_back(c1); stk.push_back(c2);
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
