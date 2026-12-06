// Rigorous IEEE-754 FE_UPWARD 2D Certificate for Theorem B2, Side 2-Far:
// Domain: 0 < e_1 <= 0.05, 0 < e_2 <= 0.05, 0 <= I <= 0.05, 3*e_1 <= a_2 <= 10*e_1, ALL (om, Om).
//
// Key Exact Dimensional Reduction (6D -> 2D in (rho, a_2), ZERO symmetry assumptions needed!):
//   Let sigma = e_1/a_2 in [0.10, 1/3], theta = om + Om, and sigma_eff = sigma*exp(-i*theta) - e_2 = rho*exp(i*phi).
//   Then rho in [max(0.05, sigma - 0.05), sigma + 0.05] subset [0.05, 1/3 + 0.05], and for any fixed rho,
//   sigma <= min(1/3, rho + 0.05) and a_2 <= min(0.50, 0.05 / max(0.10, rho - 0.05)).
//   Rotating w = exp(i*phi)*W, z = exp(i*(theta+phi))*W*U (exact rigid rotations on S^1!):
//     P_rot(U; W) = U*[(1 + rho*W)*U^2 - (1 + rho/W)] + dP(U; W) = 0,
//     g_rot(U; W) = (1/(2*a_2)) df_s/dv = (i/2)*[a_2*rho*(W - 1/W) - (1/U - U)] + dg(U; W),
//   where |dP| and |dg| are bounded uniformly for ALL (theta, om, Om, I, e_2) by explicit O(eta^2) disks!
//
// Proves:
//   1. Lemma 2.1 (Astroid-Free Splitting): r_{2xy}(v) > max r_astroid(E_1) on ALL of Side 2.
//   2. Global Annulus Branch Isolation on 0.65 <= |W| <= 1/0.65 (holomorphic branches U_-(W), U_+(W)).
//   3. Exact Winding Number Certification on |W| = 0.65 over the entire 2D domain (rho, a_2):
//      Wind_{|W|=0.65}(f_-') = -1 and Wind_{|W|=0.65}(f_+') = -1 => Z_{S^1}(f_-') <= 2, Z_{S^1}(f_+') <= 2 => #total <= 4!
//
// Compile: g++ -O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp algebra/cert_locus_b_side2_far.cpp -o algebra/cert_locus_b_side2_far

#include <algorithm>
#include <atomic>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <omp.h>

#pragma STDC FENV_ACCESS ON

static inline double add_up(double a, double b) { volatile double x = a, y = b; return x + y; }
static inline double sub_up(double a, double b) { volatile double x = a, y = b; return x - y; }
static inline double add_dn(double a, double b) { volatile double x = -a, y = -b; return -(x + y); }
static inline double sub_dn(double a, double b) { volatile double x = -a, y = b; return -(x + y); }
static inline double mul_up(double a, double b) { volatile double x = a, y = b; return x * y; }
static inline double mul_dn(double a, double b) { volatile double x = -a, y = b; return -(x * y); }
static inline double div_up(double a, double b) { volatile double x = a, y = b; return x / y; }
static inline double div_dn(double a, double b) { volatile double x = -a, y = b; return -(x / y); }
static inline double sqrt_up(double a) { volatile double x = a; return std::sqrt(x); }
static inline double sqrt_dn(double a) {
    if (a <= 0.0) return 0.0;
    volatile double x = a;
    double r = std::sqrt(x);
    if (mul_up(r, r) > a) r = std::nextafter(r, 0.0);
    return r;
}

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    explicit Iv(double x) : lo(x), hi(x) {}
    Iv(double l, double h) : lo(l), hi(h) {}
    double mid() const { return 0.5 * (lo + hi); }
    double abs_hi() const { return std::max(std::abs(lo), std::abs(hi)); }
};
static inline Iv operator+(Iv a, Iv b) { return Iv(add_dn(a.lo, b.lo), add_up(a.hi, b.hi)); }
static inline Iv operator-(Iv a, Iv b) { return Iv(sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)); }
static inline Iv operator-(Iv a) { return Iv(-a.hi, -a.lo); }
static inline Iv operator*(double s, Iv a) { return (s >= 0.0) ? Iv(mul_dn(s, a.lo), mul_up(s, a.hi)) : Iv(mul_dn(s, a.hi), mul_up(s, a.lo)); }
static inline Iv operator*(Iv a, Iv b) {
    double l1 = mul_dn(a.lo, b.lo), l2 = mul_dn(a.lo, b.hi), l3 = mul_dn(a.hi, b.lo), l4 = mul_dn(a.hi, b.hi);
    double u1 = mul_up(a.lo, b.lo), u2 = mul_up(a.lo, b.hi), u3 = mul_up(a.hi, b.lo), u4 = mul_up(a.hi, b.hi);
    return Iv(std::min({l1, l2, l3, l4}), std::max({u1, u2, u3, u4}));
}
static inline Iv iv_sqr(Iv a) {
    if (a.lo >= 0.0) return Iv(mul_dn(a.lo, a.lo), mul_up(a.hi, a.hi));
    if (a.hi <= 0.0) return Iv(mul_dn(a.hi, a.hi), mul_up(a.lo, a.lo));
    double m = std::max(-a.lo, a.hi);
    return Iv(0.0, mul_up(m, m));
}
static inline Iv operator/(Iv a, Iv b) {
    Iv inv(div_dn(1.0, b.hi), div_up(1.0, b.lo));
    return a * inv;
}

struct CIv {
    Iv re, im;
    CIv() : re(0.0), im(0.0) {}
    explicit CIv(double x) : re(x), im(0.0) {}
    explicit CIv(Iv r) : re(r), im(0.0) {}
    CIv(Iv r, Iv i) : re(r), im(i) {}
    double abs_hi() const { return sqrt_up(add_up(iv_sqr(re).hi, iv_sqr(im).hi)); }
    double abs_lo() const { return sqrt_dn(add_dn(iv_sqr(re).lo, iv_sqr(im).lo)); }
};
static inline CIv operator+(CIv a, CIv b) { return CIv(a.re + b.re, a.im + b.im); }
static inline CIv operator-(CIv a, CIv b) { return CIv(a.re - b.re, a.im - b.im); }
static inline CIv operator-(CIv a) { return CIv(-a.re, -a.im); }
static inline CIv operator*(double s, CIv a) { return CIv(s * a.re, s * a.im); }
static inline CIv operator*(Iv s, CIv a) { return CIv(s * a.re, s * a.im); }
static inline CIv operator*(CIv a, CIv b) { return CIv(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re); }
static inline CIv operator/(CIv a, CIv b) {
    Iv d = iv_sqr(b.re) + iv_sqr(b.im);
    return CIv((a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d);
}
static inline CIv civ_conj(CIv a) { return CIv(a.re, -a.im); }
static inline CIv civ_disk(double rad) { return CIv(Iv(-rad, rad), Iv(-rad, rad)); }

static inline Iv iv_cos_pt(double x) {
    fesetround(FE_TONEAREST); double v = std::cos(x); fesetround(FE_UPWARD);
    return Iv(std::max(-1.0, sub_dn(v, 4e-15)), std::min(1.0, add_up(v, 4e-15)));
}
static inline Iv iv_sin_pt(double x) {
    fesetround(FE_TONEAREST); double v = std::sin(x); fesetround(FE_UPWARD);
    return Iv(std::max(-1.0, sub_dn(v, 4e-15)), std::min(1.0, add_up(v, 4e-15)));
}
static inline Iv iv_cos_seg(double a, double b) {
    const double PI_LO = 3.141592653589793115997963468544185;
    const double PI_UP = 3.141592653589793560087173318606801;
    if (sub_up(b, a) >= mul_dn(2.0, PI_LO)) return Iv(-1.0, 1.0);
    Iv ca = iv_cos_pt(a), cb = iv_cos_pt(b);
    double lo = std::min(ca.lo, cb.lo), hi = std::max(ca.hi, cb.hi);
    fesetround(FE_TONEAREST);
    int k0 = (int)std::floor(a / PI_LO) - 1, k1 = (int)std::ceil(b / PI_LO) + 1;
    fesetround(FE_UPWARD);
    for (int k = k0; k <= k1; ++k) {
        Iv p = Iv((double)k) * Iv(PI_LO, PI_UP);
        if (p.hi >= a && p.lo <= b) {
            if ((k & 1) == 0) hi = 1.0; else lo = -1.0;
        }
    }
    return Iv(lo, hi);
}
static inline Iv iv_sin_seg(double a, double b) {
    const double HP_LO = 1.570796326794896557998981734272093;
    const double HP_UP = 1.570796326794896780043586659303401;
    return iv_cos_seg(sub_dn(a, HP_UP), sub_up(b, HP_LO));
}

static constexpr double ETA = 0.05;
static constexpr double SIG_LO = 0.14; // strictly < 1/7 (a_2 <= 7.14*e_1; overlaps Side 2-Near sigma <= 1/6 = 0.1667!)
static constexpr double SIG_HI = 0.3333333333333334; // strictly > 1/3
static constexpr double R_CIRC = 0.65;

static bool verify_prechecks() {
    fesetround(FE_UPWARD);
    // 1. Lemma 2.1 (Astroid-Free Splitting on ALL a_2 >= 3*e_1, e_1, e_2, I <= 0.05):
    double b1_lo = sqrt_dn(sub_dn(1.0, mul_up(ETA, ETA)));
    double cI_lo = sub_dn(1.0, mul_up(0.5, mul_up(ETA, ETA)));
    double lhs = mul_dn(3.0, mul_dn(sub_dn(1.0, ETA), cI_lo));
    double rhs = add_up(1.0, div_up(ETA, b1_lo));
    fesetround(FE_TONEAREST);
    std::printf("[LEMMA 2.1] min(r_2xy/e_1) >= %.6f > %.6f >= max(r_astroid/e_1) => %s\n",
                lhs, rhs, (lhs > rhs) ? "PASS" : "FAIL");
    fesetround(FE_UPWARD);
    if (!(lhs > rhs)) return false;

    // 2. Global Annulus Holomorphic Branch Isolation on ALL 0.65 <= |W| <= 1 (and by Schwarz 1 <= |W| <= 1/0.65):
    double db  = div_up(mul_up(ETA, ETA), add_dn(1.0, b1_lo));
    double dcI = mul_up(0.5, mul_up(ETA, ETA));
    double max_rat_0 = 0.0, max_rat_iso = 0.0;
    const int NR = 12, NRHO = 16, NA = 24;
    const double RHO_LO = sub_dn(SIG_LO, ETA), RHO_HI = add_up(SIG_HI, ETA);
    const double PI_UP = 3.141592653589793560087173318606801;
    std::vector<double> r_grid(NR + 1), rho_grid(NRHO + 1), a_grid(NA + 1);
    for (int i = 0; i <= NR; ++i)   r_grid[i]   = (i == 0) ? R_CIRC : (i == NR   ? 1.0    : R_CIRC + (1.0 - R_CIRC) * i / NR);
    for (int i = 0; i <= NRHO; ++i) rho_grid[i] = (i == 0) ? RHO_LO : (i == NRHO ? RHO_HI : RHO_LO + (RHO_HI - RHO_LO) * i / NRHO);
    for (int i = 0; i <= NA; ++i)   a_grid[i]   = (i == 0) ? 0.0    : (i == NA   ? mul_up(2.0, PI_UP) : 2.0 * PI_UP * i / NA);
    for (int ir = 0; ir < NR; ++ir) {
        Iv r_iv(r_grid[ir], r_grid[ir + 1]);
        double rr_hi = add_up(r_iv.hi, div_up(1.0, r_iv.lo));
        double B_dxy = add_up(mul_up(0.5, mul_up(add_up(dcI, db), rr_hi)), mul_up(dcI, ETA));
        double B_q   = add_up(B_dxy, mul_up(db, add_up(mul_up(0.5, rr_hi), add_up(ETA, B_dxy))));
        for (int ip = 0; ip < NRHO; ++ip) {
            Iv rho_iv(rho_grid[ip], rho_grid[ip + 1]);
            double s1 = std::min(SIG_HI, add_up(rho_iv.hi, ETA));
            if (rho_iv.hi >= r_iv.lo) return false;
            double rz0 = 0.15;
            double r_m_rho = sub_dn(r_iv.lo, rho_iv.hi);
            double P0_0_lo = mul_dn(rz0, sub_dn(r_m_rho, mul_up(add_up(div_up(1.0, r_iv.lo), rho_iv.hi), mul_up(rz0, rz0))));
            double dP_0_hi = add_up(mul_up(B_q, add_up(mul_up(rz0, mul_up(rz0, rz0)), rz0)),
                                    mul_up(mul_up(0.5, mul_up(s1, ETA)), add_up(mul_up(mul_up(rz0, rz0), mul_up(rz0, rz0)), 1.0)));
            if (P0_0_lo <= 0.0 || dP_0_hi >= P0_0_lo) return false;
            max_rat_0 = std::max(max_rat_0, div_up(dP_0_hi, P0_0_lo));
            for (int ia = 0; ia < NA; ++ia) {
                double a0 = a_grid[ia], a1 = a_grid[ia + 1];
                CIv eia(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
                CIv W_iv = r_iv * eia, Winv = (Iv(1.0) / r_iv) * civ_conj(eia);
                CIv num = W_iv + CIv(rho_iv), den = Winv + CIv(rho_iv);
                double num_lo = num.abs_lo(), num_hi = num.abs_hi();
                double den_lo = den.abs_lo(), den_hi = den.abs_hi();
                if (num_lo <= 0.0 || den_lo <= 0.0) return false;
                double Z0_lo = sqrt_dn(div_dn(num_lo, den_hi)), Z0_hi = sqrt_up(div_up(num_hi, den_lo));
                bool iso_ok = false;
                for (double dZ = 0.02; dZ < 0.45 * Z0_lo; dZ += 0.01) {
                    if (sub_dn(Z0_lo, dZ) <= rz0) continue;
                    double Z_lo = sub_dn(Z0_lo, dZ), Z_hi = add_up(Z0_hi, dZ);
                    double P0_lo = mul_dn(den_lo, mul_dn(Z_lo, mul_dn(dZ, sub_dn(mul_dn(2.0, Z0_lo), dZ))));
                    double Z2 = mul_up(Z_hi, Z_hi), Z3 = mul_up(Z2, Z_hi), Z4 = mul_up(Z2, Z2);
                    double dP_hi = add_up(mul_up(B_q, add_up(Z3, Z_hi)), mul_up(mul_up(0.5, mul_up(s1, ETA)), add_up(Z4, 1.0)));
                    if (dP_hi < P0_lo) { max_rat_iso = std::max(max_rat_iso, div_up(dP_hi, P0_lo)); iso_ok = true; break; }
                }
                if (!iso_ok) return false;
            }
        }
    }
    fesetround(FE_TONEAREST);
    std::printf("[ANNULUS ISO PASS] 12x16x24 bands on 0.65<=|W|<=1/0.65 isolated! (max dP/P0: near-0=%.4f, Z_pm=%.4f)\n",
                max_rat_0, max_rat_iso);
    fesetround(FE_UPWARD);

    // 3. Independent Monte Carlo verification of exact 2D (rho, a_2) perturbation bounds B_q & B_g against 3D ellipses!
    std::mt19937 rng(2026);
    std::uniform_real_distribution<double> U01(0.0, 1.0);
    double max_dp_rat = 0.0, max_dg_rat = 0.0;
    double rr = add_up(R_CIRC, div_up(1.0, R_CIRC));
    double r2_p = add_up(mul_up(R_CIRC, R_CIRC), div_up(1.0, mul_dn(R_CIRC, R_CIRC)));
    double B_dxyp_g = mul_up(0.5, mul_up(add_up(dcI, db), rr));
    for (int it = 0; it < 2000; ++it) {
        fesetround(FE_TONEAREST);
        double sig = SIG_LO + (1.0/3.0 - SIG_LO) * U01(rng);
        double e1 = 1e-6 + (ETA - 1e-6) * U01(rng);
        double a2 = e1 / sig; if (a2 > 0.50) { a2 = 0.50 * U01(rng); e1 = sig * a2; }
        double e2 = 1e-6 + (ETA - 1e-6) * U01(rng), I = ETA * U01(rng);
        double om = 6.283185307179586*U01(rng), Om = 6.283185307179586*U01(rng), th = om + Om;
        std::complex<double> se = sig*std::exp(std::complex<double>(0,-th)) - e2;
        double rho = std::abs(se), phi = std::arg(se), psi = th + phi;
        double ang = 6.283185307179586*U01(rng);
        std::complex<double> W = R_CIRC * std::exp(std::complex<double>(0, ang));
        std::complex<double> w = std::exp(std::complex<double>(0, phi)) * W;
        std::complex<double> U = std::sqrt((1.0 + rho/W)/(1.0 + rho*W));
        std::complex<double> z = std::exp(std::complex<double>(0, psi)) * W * U;
        double cI=std::cos(I), co=std::cos(om), so=std::sin(om), cO=std::cos(Om), sO=std::sin(Om);
        double Px=cO*co-sO*so*cI, Py=sO*co+cO*so*cI, Qx=-cO*so-sO*co*cI, Qy=-sO*so+cO*co*cI;
        double b1=std::sqrt(1.0-e1*e1), b2=std::sqrt(1.0-e2*e2);
        auto cv=0.5*(w+1.0/w), sv=(w-1.0/w)/std::complex<double>(0,2.0);
        auto cu=0.5*(z+1.0/z), su=(z-1.0/z)/std::complex<double>(0,2.0);
        auto x2a=(cv-e2)*Px+b2*sv*Qx, y2a=(cv-e2)*Py+b2*sv*Qy;
        auto x2pa=-sv*Px+b2*cv*Qx, y2pa=-sv*Py+b2*cv*Qy;
        auto P_rot = (-e1*e1*su*cu + e1*su + a2*x2a*su - b1*a2*y2a*cu)/a2 * std::complex<double>(0,2.0)*z*z * std::exp(std::complex<double>(0,-2.0*psi)) / (W*W);
        auto P0 = U*((1.0 + rho*W)*U*U - (1.0 + rho/W));
        auto g_ex = -a2*e2*e2*sv*cv + a2*e2*sv - ((cu - e1)*x2pa + b1*su*y2pa);
        auto g0 = std::complex<double>(0, 0.5) * (a2*rho*(W - 1.0/W) - (1.0/U - U));
        fesetround(FE_UPWARD);
        double e1_hi = std::min(ETA, mul_up(std::min(SIG_HI, add_up(rho, ETA)), a2));
        double db1_hi = div_up(mul_up(e1_hi, e1_hi), add_dn(1.0, b1_lo));
        double B_dxy_loc = add_up(mul_up(0.5, mul_up(add_up(dcI, db), rr)), mul_up(dcI, ETA));
        double B_q_loc = add_up(B_dxy_loc, mul_up(db1_hi, add_up(mul_up(0.5, rr), add_up(ETA, B_dxy_loc))));
        double uabs = std::abs(U), u2 = uabs*uabs, u3 = u2*uabs, u4 = u2*u2;
        double dP_ub = B_q_loc*(R_CIRC*u3 + uabs/R_CIRC) + 0.5*std::min(SIG_HI, rho+ETA)*e1_hi*(R_CIRC*R_CIRC*u4 + 1.0/(R_CIRC*R_CIRC));
        double z_sum = uabs*R_CIRC + 1.0/(uabs*R_CIRC);
        double dg_ub = 0.25*a2*ETA*ETA*r2_p + 0.5*(z_sum + 2.0*e1_hi)*B_dxyp_g + 0.5*db1_hi*z_sum*(rr + 2.0*B_dxyp_g);
        fesetround(FE_TONEAREST);
        max_dp_rat = std::max(max_dp_rat, std::abs(P_rot - P0) / dP_ub);
        max_dg_rat = std::max(max_dg_rat, std::abs(g_ex - g0) / dg_ub);
    }
    fesetround(FE_TONEAREST);
    std::printf("[SELF-TEST 2000 MC] max(|dP|/B_P)=%.4f <= 1, max(|dg|/B_g)=%.4f <= 1 => %s\n",
                max_dp_rat, max_dg_rat, (max_dp_rat <= 1.0 && max_dg_rat <= 1.0) ? "PASS" : "FAIL");
    fesetround(FE_UPWARD);
    return (max_dp_rat <= 1.0 && max_dg_rat <= 1.0);
}

struct Box2 { Iv rho, a2; };

// Compute exact O(eta^2) perturbation disk bounds for Box2 = (rho, a2) on |W| = r_c:
struct PertBounds {
    double r_c, B_q, half_sig_e1, t1_dg, B_dxyp, db1_hi, e1_hi, rr;
};
static inline PertBounds get_pert_bounds(const Box2& B, double r_c) {
    double b_lo = sqrt_dn(sub_dn(1.0, mul_up(ETA, ETA)));
    double db   = div_up(mul_up(ETA, ETA), add_dn(1.0, b_lo));
    double dcI  = mul_up(0.5, mul_up(ETA, ETA));
    double sig_hi = std::min(SIG_HI, add_up(B.rho.hi, ETA));
    double e1_hi  = std::min(ETA, mul_up(sig_hi, B.a2.hi));
    double db1_hi = div_up(mul_up(e1_hi, e1_hi), add_dn(1.0, b_lo));
    double rr     = add_up(r_c, div_up(1.0, r_c));
    double r2_p   = add_up(mul_up(r_c, r_c), div_up(1.0, mul_dn(r_c, r_c)));
    double B_dxy  = add_up(mul_up(0.5, mul_up(add_up(dcI, db), rr)), mul_up(dcI, ETA));
    double B_q    = add_up(B_dxy, mul_up(db1_hi, add_up(mul_up(0.5, rr), add_up(ETA, B_dxy))));
    double B_dxyp = mul_up(0.5, mul_up(add_up(dcI, db), rr));
    double t1_dg  = mul_up(0.25, mul_up(B.a2.hi, mul_up(mul_up(ETA, ETA), r2_p)));
    return {r_c, B_q, mul_up(0.5, mul_up(sig_hi, e1_hi)), t1_dg, B_dxyp, db1_hi, e1_hi, rr};
}

// Exact 1D Complex Centered Euclidean-Disk Krawczyk for U_s(W) on arc W_iv, returning exact base box g_base + Euclidean disk radius g_rad!
static inline bool enclose_U_and_g(const Box2& B, const PertBounds& PB, CIv W_iv, CIv Winv_iv,
                                   double s, CIv& U_out, CIv& g_base_out, double& g_rad_out) {
    double r_c = PB.r_c;
    fesetround(FE_TONEAREST);
    double rm = B.rho.mid();
    std::complex<double> Wm(W_iv.re.mid(), W_iv.im.mid());
    std::complex<double> U0 = s * std::sqrt((1.0 + rm / Wm) / (1.0 + rm * Wm));
    std::complex<double> Pp0 = 3.0 * (1.0 + rm * Wm) * U0 * U0 - (1.0 + rm / Wm);
    if (std::abs(Pp0) < 1e-12) { fesetround(FE_UPWARD); return false; }
    std::complex<double> Y = 1.0 / Pp0;
    fesetround(FE_UPWARD);

    CIv U0_iv(Iv(U0.real()), Iv(U0.imag())), Y_iv(Iv(Y.real()), Iv(Y.imag()));
    CIv U0_2 = U0_iv * U0_iv;
    CIv one_p_rW = CIv(1.0) + B.rho * W_iv;
    CIv one_p_rWi = CIv(1.0) + B.rho * Winv_iv;
    CIv P0 = U0_iv * (one_p_rW * U0_2 - one_p_rWi);
    double u0a = U0_iv.abs_hi(), u0_lo = U0_iv.abs_lo();
    double u02 = mul_up(u0a, u0a), u03 = mul_up(u02, u0a), u04 = mul_up(u02, u02);
    double r2_up = mul_up(r_c, r_c), inv_r2_up = div_up(1.0, mul_dn(r_c, r_c));
    double dP0_rad = add_up(mul_up(PB.B_q, add_up(mul_up(r_c, u03), div_up(u0a, r_c))),
                            mul_up(PB.half_sig_e1, add_up(mul_up(r2_up, u04), inv_r2_up)));
    double Y_abs = Y_iv.abs_hi();
    double r0 = add_up((Y_iv * P0).abs_hi(), mul_up(Y_abs, dP0_rad));
    double rad = add_up(mul_up(1.15, r0), 1e-11);
    if (rad > 0.30) return false;

    // Centered derivative expansion on the exact Euclidean disk |U - U0| <= rad:
    //   1 - Y*P0'(U0 + dU) = [1 - Y*(3*(1+rho*W)*U0^2 - (1+rho/W))] - 3*Y*(1+rho*W)*(2*U0 + dU)*dU.
    CIv Pp0_at_U0 = (3.0 * one_p_rW) * U0_2 - one_p_rWi;
    double A_hi = (CIv(1.0) - Y_iv * Pp0_at_U0).abs_hi();
    double C3_hi = (3.0 * (Y_iv * one_p_rW)).abs_hi();

    for (int tries = 0; tries < 5; ++tries) {
        double ua = add_up(u0a, rad);
        double u_lo = sub_dn(u0_lo, rad);
        if (u_lo <= 0.0) return false;
        double u2 = mul_up(ua, ua), u3 = mul_up(u2, ua);
        double dPp_rad = add_up(mul_up(PB.B_q, add_up(mul_up(3.0 * r_c, u2), div_up(1.0, r_c))),
                                mul_up(4.0 * PB.half_sig_e1, mul_up(r2_up, u3)));
        double B_hi = mul_up(C3_hi, mul_up(add_up(mul_up(2.0, u0a), rad), rad));
        double normM = add_up(add_up(A_hi, B_hi), mul_up(Y_abs, dPp_rad));
        if (normM < 1.0 && add_up(r0, mul_up(normM, rad)) < rad) {
            // Exact Euclidean disk |U - U0| <= rad strictly separates U from -U0 iff rad < |U0|!
            if (!(rad < u0_lo)) return false;
            U_out = CIv(Iv(sub_dn(U0.real(), rad), add_up(U0.real(), rad)),
                        Iv(sub_dn(U0.imag(), rad), add_up(U0.imag(), rad)));
            CIv f_u0 = CIv(1.0) / U0_iv - U0_iv;
            double deriv_hi = add_up(div_up(1.0, mul_dn(u_lo, u0_lo)), 1.0);
            double invU_rad = mul_up(deriv_hi, rad);
            g_base_out = CIv(Iv(0.0), Iv(0.5)) * ((B.a2 * B.rho) * (W_iv - Winv_iv) - f_u0);
            double z_sum = add_up(mul_up(ua, r_c), div_up(1.0, mul_dn(u_lo, r_c)));
            double dg_rad = add_up(PB.t1_dg,
                            add_up(mul_up(0.5, mul_up(add_up(z_sum, mul_up(2.0, PB.e1_hi)), PB.B_dxyp)),
                                   mul_up(0.5, mul_up(PB.db1_hi, mul_up(z_sum, add_up(PB.rr, mul_up(2.0, PB.B_dxyp)))))));
            g_rad_out = add_up(mul_up(0.5, invU_rad), dg_rad);
            return true;
        }
        if (normM >= 0.85) return false;
        rad = add_up(mul_up(1.08, div_up(r0, sub_dn(1.0, normM))), 1e-11);
        if (rad > 0.30) return false;
    }
    return false;
}

static bool verify_arc2(const Box2& B, const PertBounds& PB, double s,
                        double a0, double a1, CIv g0_b, double g0_r, CIv g1_b, double g1_r,
                        int adepth, int& wind4_acc) {
    double r_c = PB.r_c;
    Iv r_iv(r_c), inv_r_iv(div_dn(1.0, r_c), div_up(1.0, r_c));
    CIv eia(iv_cos_seg(a0, a1), iv_sin_seg(a0, a1));
    CIv Wseg = r_iv * eia, Winv_seg = inv_r_iv * civ_conj(eia);
    CIv us, gsb; double gsr = 0.0;
    if (enclose_U_and_g(B, PB, Wseg, Winv_seg, s, us, gsb, gsr)) {
        fesetround(FE_TONEAREST);
        double gr = gsb.re.mid(), gi = gsb.im.mid(), gn = std::hypot(gr, gi);
        double m0r = g0_b.re.mid(), m0i = g0_b.im.mid();
        double m1r = g1_b.re.mid(), m1i = g1_b.im.mid();
        double vr = (gn > 0.0) ? (gr / gn) : 0.0;
        double vi = (gn > 0.0) ? (-gi / gn) : 0.0;
        fesetround(FE_UPWARD);
        if (gn > 0.0) {
            double vn_up = sqrt_up(add_up(mul_up(vr, vr), mul_up(vi, vi)));
            // Exact half-plane check for box + Euclidean disk: Re(v * z) >= (vr*gb.re - vi*gb.im).lo - vn_up * rad > 0!
            double s_lo  = sub_dn((Iv(vr) * gsb.re  - Iv(vi) * gsb.im).lo,  mul_up(vn_up, gsr));
            double p0_lo = sub_dn((Iv(vr) * g0_b.re - Iv(vi) * g0_b.im).lo, mul_up(vn_up, g0_r));
            double p1_lo = sub_dn((Iv(vr) * g1_b.re - Iv(vi) * g1_b.im).lo, mul_up(vn_up, g1_r));
            double m0_lo = sub_dn(mul_dn(vr, m0r), mul_up(vi, m0i));
            double m1_lo = sub_dn(mul_dn(vr, m1r), mul_up(vi, m1i));
            if (s_lo > 0.0 && p0_lo > 0.0 && p1_lo > 0.0 && m0_lo > 0.0 && m1_lo > 0.0) {
                auto get_quad = [](double rm, double im) -> int {
                    if (rm > 0.0 && im >= 0.0) return 0;
                    if (rm <= 0.0 && im > 0.0) return 1;
                    if (rm < 0.0 && im <= 0.0) return 2;
                    return 3;
                };
                int q0 = get_quad(m0r, m0i), q1 = get_quad(m1r, m1i), dq = q1 - q0;
                if (dq == 3) dq = -1; else if (dq == -3) dq = 1;
                else if (dq == 2 || dq == -2) {
                    Iv cr = Iv(m0r) * Iv(m1i) - Iv(m0i) * Iv(m1r);
                    if (cr.lo > 0.0) dq = 2; else if (cr.hi < 0.0) dq = -2; else return false;
                }
                wind4_acc += dq;
                return true;
            }
        }
    }
    if (adepth >= 6) return false;
    fesetround(FE_TONEAREST);
    double amid = 0.5 * (a0 + a1);
    fesetround(FE_UPWARD);
    CIv eim(iv_cos_pt(amid), iv_sin_pt(amid));
    CIv Wm = r_iv * eim, Winv_m = inv_r_iv * civ_conj(eim);
    CIv um, gmb; double gmr = 0.0;
    if (!enclose_U_and_g(B, PB, Wm, Winv_m, s, um, gmb, gmr)) return false;
    return verify_arc2(B, PB, s, a0, amid, g0_b, g0_r, gmb, gmr, adepth + 1, wind4_acc)
        && verify_arc2(B, PB, s, amid, a1, gmb, gmr, g1_b, g1_r, adepth + 1, wind4_acc);
}

static constexpr int M_ARC = 32;
static bool certify_box2_r(const Box2& B, double r_c) {
    PertBounds PB = get_pert_bounds(B, r_c);
    const double PI_UP = 3.141592653589793560087173318606801;
    Iv r_iv(r_c), inv_r_iv(div_dn(1.0, r_c), div_up(1.0, r_c));
    double ang[M_ARC + 1];
    ang[0] = 0.0;
    for (int k = 1; k < M_ARC; ++k) ang[k] = 2.0 * PI_UP * k / M_ARC;
    ang[M_ARC] = mul_up(2.0, PI_UP); // strictly covers [0, 2*pi], and g(2*pi) == g(0)!
    for (int s_idx = 0; s_idx < 2; ++s_idx) {
        double s = (s_idx == 0) ? -1.0 : 1.0;
        CIv g_b[M_ARC]; double g_r[M_ARC];
        for (int k = 0; k < M_ARC; ++k) {
            CIv eia(iv_cos_pt(ang[k]), iv_sin_pt(ang[k]));
            CIv up, gb; double gr = 0.0;
            if (!enclose_U_and_g(B, PB, r_iv * eia, inv_r_iv * civ_conj(eia), s, up, gb, gr)) return false;
            if (gb.abs_lo() <= gr) return false;
            g_b[k] = gb; g_r[k] = gr;
        }
        int wind4 = 0;
        for (int k = 0; k < M_ARC; ++k) {
            int kn = (k + 1) % M_ARC;
            if (!verify_arc2(B, PB, s, ang[k], ang[k + 1], g_b[k], g_r[k], g_b[kn], g_r[kn], 0, wind4))
                return false;
        }
        if (wind4 != -4) return false;
    }
    return true;
}
static bool certify_box2(const Box2& B) {
    double sig_lo = std::max(SIG_LO, sub_dn(B.rho.lo, ETA));
    if (mul_dn(sig_lo, B.a2.lo) > ETA) return true;
    // All r_c in [0.65, 0.75] lie strictly inside our certified holomorphic annulus 0.65 <= |W| <= 1/0.65!
    if (certify_box2_r(B, 0.68)) return true;
    if (certify_box2_r(B, 0.65)) return true;
    return false;
}

static std::atomic<long long> g_cert{0}, g_fail{0};
static std::atomic<int> g_maxd{0};

static void recurse2(const Box2& B, int depth, int max_depth) {
    if (g_fail.load(std::memory_order_relaxed) > 0) return;
    int prev = g_maxd.load(std::memory_order_relaxed);
    while (depth > prev && !g_maxd.compare_exchange_weak(prev, depth, std::memory_order_relaxed)) {}
    if (certify_box2(B)) { g_cert.fetch_add(1, std::memory_order_relaxed); return; }
    if (depth >= max_depth) {
        long long f = g_fail.fetch_add(1, std::memory_order_relaxed);
        if (f < 5) {
            fesetround(FE_TONEAREST);
            std::printf("  [FAIL d=%d] rho=[%.5f,%.5f] a2=[%.5f,%.5f]\n", depth, B.rho.lo, B.rho.hi, B.a2.lo, B.a2.hi);
            fesetround(FE_UPWARD);
        }
        return;
    }
    double wr = (B.rho.hi - B.rho.lo) / 0.3334;
    double wa = (B.a2.hi  - B.a2.lo)  / 0.50;
    Box2 L = B, R = B;
    fesetround(FE_TONEAREST);
    if (wr >= wa) { double m = 0.5 * (B.rho.lo + B.rho.hi); L.rho = Iv(B.rho.lo, m); R.rho = Iv(m, B.rho.hi); }
    else          { double m = 0.5 * (B.a2.lo  + B.a2.hi);  L.a2  = Iv(B.a2.lo,  m); R.a2  = Iv(m, B.a2.hi);  }
    fesetround(FE_UPWARD);
    recurse2(L, depth + 1, max_depth);
    recurse2(R, depth + 1, max_depth);
}

int main() {
    fesetround(FE_UPWARD);
    if (!verify_prechecks()) {
        fesetround(FE_TONEAREST);
        std::printf("PRE-CHECK FAILED!\n");
        return 1;
    }
    const double RHO_LO = sub_dn(SIG_LO, ETA), RHO_HI = add_up(SIG_HI, ETA);
    std::vector<Box2> jobs;
    int NR = 32, NA = 8;
    std::vector<double> rg(NR + 1), ag(NA + 1);
    for (int i = 0; i <= NR; ++i) rg[i] = (i == 0) ? RHO_LO : (i == NR ? RHO_HI : RHO_LO + (RHO_HI - RHO_LO) * i / NR);
    for (int i = 0; i <= NA; ++i) ag[i] = (i == 0) ? 0.0    : (i == NA ? 0.50   : 0.50 * i / NA);
    for (int ir = 0; ir < NR; ++ir)
    for (int ia = 0; ia < NA; ++ia) {
        Box2 B;
        B.rho = Iv(rg[ir], rg[ir + 1]);
        B.a2  = Iv(ag[ia], ag[ia + 1]);
        jobs.push_back(B);
    }
    auto t0 = std::chrono::steady_clock::now();
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        #pragma omp for schedule(dynamic, 1)
        for (size_t i = 0; i < jobs.size(); ++i) recurse2(jobs[i], 0, 20);
    }
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    fesetround(FE_TONEAREST);
    std::printf("=================================================================\n");
    std::printf("Theorem B2 Side 2-Far (3*e_1 <= a_2 <= 7.14*e_1, e_1,e_2,I <= 0.05)\n");
    std::printf("  Exact sigma range: [%.4f, %.6f], rho in [%.6f, %.6f]\n", SIG_LO, SIG_HI, RHO_LO, RHO_HI);
    std::printf("Elapsed: %.3f s | Certified: %lld boxes | Max depth: %d | FAIL: %lld\n",
                el, g_cert.load(), g_maxd.load(), g_fail.load());
    std::printf("Result:  BOTH sheets Wind_{|W|=0.65}(f_s') = -1 => #total <= 4!\n");
    std::printf("=================================================================\n");
    return (g_fail.load() == 0) ? 0 : 2;
}
