#pragma once
// Rigorous certification of >= 1 strictly non-real root (or 7-fold root at s=0)
// of Chart I's (F1, F2) near the codimension-3 critical curve:
//   d = 0, Px = 0, (1 + e1) * Py^2 = e1
// Combines:
//   1. Certified Lemma D0-7 (eta* = 0.04, R* = 1.55; cert_d0_crit7_lemma.cpp, FAIL=0)
//      with shifted holomorphic disk contraction + exact DualIv MVT in (d, Px) (closes (0,0,0)!), AND
//   2. Exact 1D Argument Principle (half-plane homotopy winding number) directly on the
//      exact Schur-reduced holomorphic function h(s) = F2(phi(s), s) with e1 linear centering
//      (ZERO Taylor truncation, ZERO Cauchy tail, ZERO 2D Jacobian ill-conditioning!).

#include <cmath>
#include <complex>
#include <vector>
#include <algorithm>

namespace d0_crit7 {

static constexpr double D0C7_ETA = 0.04;
static constexpr double D0C7_R   = 1.55;
static constexpr int    D0C7_DEG = 13; // exact Taylor h_0..h_13 for Lemma D0-7

struct DIv {
    Iv v, dd, dp, de; // value, d/dd, d/dPx, d/de1 (holding Del fixed!)
    DIv() : v(0.0), dd(0.0), dp(0.0), de(0.0) {}
    DIv(const Iv& v_) : v(v_), dd(0.0), dp(0.0), de(0.0) {}
    DIv(const Iv& v_, const Iv& dd_, const Iv& dp_, const Iv& de_ = Iv(0.0)) : v(v_), dd(dd_), dp(dp_), de(de_) {}
    DIv(double c) : v(c), dd(0.0), dp(0.0), de(0.0) {}
};
inline DIv operator+(const DIv& a, const DIv& b) { return {a.v+b.v, a.dd+b.dd, a.dp+b.dp, a.de+b.de}; }
inline DIv operator-(const DIv& a, const DIv& b) { return {a.v-b.v, a.dd-b.dd, a.dp-b.dp, a.de-b.de}; }
inline DIv operator-(const DIv& a) { return {-a.v, -a.dd, -a.dp, -a.de}; }
inline DIv operator*(const DIv& a, const DIv& b) {
    return {a.v*b.v, a.dd*b.v + a.v*b.dd, a.dp*b.v + a.v*b.dp, a.de*b.v + a.v*b.de};
}
inline DIv operator*(double c, const DIv& a) { return {Iv(c)*a.v, Iv(c)*a.dd, Iv(c)*a.dp, Iv(c)*a.de}; }

inline Iv iv_inv(const Iv& b) { return Iv(-div_up(-1.0, b.hi), div_up(1.0, b.lo)); }
inline Iv iv_div(const Iv& a, const Iv& b) { return a * iv_inv(b); }
inline DIv div_div(const DIv& a, const DIv& b) {
    Iv inv_b = iv_inv(b.v);
    Iv q = a.v * inv_b;
    return {q, (a.dd - q*b.dd)*inv_b, (a.dp - q*b.dp)*inv_b, (a.de - q*b.de)*inv_b};
}

// 1D exact complex linear centered form in e1 = e0 + delta (delta in [-h, h]):
struct CLin1 {
    Iv cr, ci, gr, gi, rr, ri;
    CLin1() : cr(0.0), ci(0.0), gr(0.0), gi(0.0), rr(0.0), ri(0.0) {}
    CLin1(const Iv& r, const Iv& i = Iv(0.0)) : cr(r), ci(i), gr(0.0), gi(0.0), rr(0.0), ri(0.0) {}
    CLin1(const Iv& cr_, const Iv& ci_, const Iv& gr_, const Iv& gi_, const Iv& rr_ = Iv(0.0), const Iv& ri_ = Iv(0.0))
        : cr(cr_), ci(ci_), gr(gr_), gi(gi_), rr(rr_), ri(ri_) {}
    inline CIv range(double h) const { Iv dh(-h, h); return {cr + gr*dh + rr, ci + gi*dh + ri}; }
};
inline CLin1 operator+(const CLin1& a, const CLin1& b) { return {a.cr+b.cr, a.ci+b.ci, a.gr+b.gr, a.gi+b.gi, a.rr+b.rr, a.ri+b.ri}; }
inline CLin1 operator-(const CLin1& a, const CLin1& b) { return {a.cr-b.cr, a.ci-b.ci, a.gr-b.gr, a.gi-b.gi, a.rr-b.rr, a.ri-b.ri}; }
inline CLin1 operator-(const CLin1& a) { return {-a.cr, -a.ci, -a.gr, -a.gi, -a.rr, -a.ri}; }
inline CLin1 cl_mul(const CLin1& a, const CLin1& b, double h) {
    Iv dh(-h, h), dh2(0.0, mul_up(h, h));
    Iv ncr = a.cr*b.cr - a.ci*b.ci, nci = a.cr*b.ci + a.ci*b.cr;
    Iv ngr = a.cr*b.gr + a.gr*b.cr - a.ci*b.gi - a.gi*b.ci;
    Iv ngi = a.cr*b.gi + a.gi*b.cr + a.ci*b.gr + a.gr*b.ci;
    Iv qrr = (a.gr*b.gr - a.gi*b.gi) * dh2, qri = (a.gr*b.gi + a.gi*b.gr) * dh2;
    Iv ar_lin = a.cr + a.gr*dh, ai_lin = a.ci + a.gi*dh;
    Iv br_all = b.cr + b.gr*dh + b.rr, bi_all = b.ci + b.gr*dh + b.ri;
    // Wait: fix typo b.gi*dh in bi_all!
    bi_all = b.ci + b.gi*dh + b.ri;
    Iv nrr = qrr + (a.rr*br_all - a.ri*bi_all) + (ar_lin*b.rr - ai_lin*b.ri);
    Iv nri = qri + (a.rr*bi_all + a.ri*br_all) + (ar_lin*b.ri + ai_lin*b.rr);
    return {ncr, nci, ngr, ngi, nrr, nri};
}
inline CLin1 cl_scale(double s, const CLin1& a) {
    Iv si(s); return {si*a.cr, si*a.ci, si*a.gr, si*a.gi, si*a.rr, si*a.ri};
}

// Compute exact h_0..h_13 (with d/dd, d/dPx, d/de1):
inline bool compute_h_dual(const Iv& d_iv, const Iv& mu_iv, const Iv& e1_iv,
                           const Iv& Px_iv, const Iv& Py_iv, const Iv& Qx_iv, const Iv& Qy_iv,
                           double r_t, DIv h_out[D0C7_DEG + 1], const Iv& dPy_de1 = Iv(0.0)) {
    DIv d(d_iv, Iv(1.0), Iv(0.0), Iv(0.0));
    DIv Px(Px_iv, Iv(0.0), Iv(1.0), Iv(0.0));
    DIv e1(e1_iv, Iv(0.0), Iv(0.0), Iv(1.0));
    DIv Py(Py_iv, Iv(0.0), Iv(0.0), dPy_de1);
    DIv mu(mu_iv), Qx(Qx_iv), Qy(Qy_iv);
    DIv d2 = d*d, mud2 = mu*d2;
    DIv e2 = DIv(1.0) - mud2, c2m = DIv(2.0) - mud2;
    DIv op = DIv(1.0) + e1, om = DIv(1.0) - e1;
    DIv op2 = op*op, om2 = om*om;
    DIv q1PT[5] = {op2*Py, (-2.0)*(op*Px), DIv(0.0), (-2.0)*(om*Px), -(om2*Py)};
    DIv q1QT[5] = {op2*Qy, (-2.0)*(op*Qx), DIv(0.0), (-2.0)*(om*Qx), -(om2*Qy)};
    DIv two_e1_c2m = 2.0*(e1*c2m), two_e1_mu = 2.0*(e1*mu), two_d = 2.0*d;
    DIv F1[5][3];
    for (int i = 0; i < 5; ++i) { F1[i][0] = d2*q1PT[i]; F1[i][1] = two_d*q1QT[i]; F1[i][2] = -q1PT[i]; }
    F1[1][0] = F1[1][0] - two_e1_c2m; F1[3][0] = F1[3][0] - two_e1_c2m;
    F1[1][2] = F1[1][2] - two_e1_mu;  F1[3][2] = F1[3][2] - two_e1_mu;

    DIv c2m2 = c2m*c2m, mu2 = mu*mu, d_c2m2 = d*c2m2, d_mu2 = d*mu2;
    DIv two_c2m = 2.0*c2m, two_mu = 2.0*mu;
    DIv U1P[3] = {Px, 2.0*Py, -Px}, U1Q[3] = {Qx, 2.0*Qy, -Qx};
    DIv two_e2_op = 2.0*(op*e2), two_e2_om = 2.0*(om*e2);
    DIv two_e2_d2_op = d2*two_e2_op, two_e2_d2_om = d2*two_e2_om;
    DIv F2[3][5];
    for (int i = 0; i < 3; ++i) {
        F2[i][0] = d_c2m2*U1Q[i]; F2[i][1] = -(two_c2m*U1P[i]); F2[i][2] = DIv(0.0);
        F2[i][3] = -(two_mu*U1P[i]); F2[i][4] = -(d_mu2*U1Q[i]);
    }
    F2[0][1] = F2[0][1] - two_e2_d2_op; F2[2][1] = F2[2][1] - two_e2_d2_om;
    F2[0][3] = F2[0][3] - two_e2_op;    F2[2][3] = F2[2][3] - two_e2_om;

    Iv t0(-r_t, r_t);
    for (int it = 0; it < 5; ++it) {
        double tm = t0.mid(); Iv tm_i(tm);
        Iv f_m = F1[0][0].v + tm_i*(F1[1][0].v + tm_i*(F1[2][0].v + tm_i*(F1[3][0].v + tm_i*F1[4][0].v)));
        Iv df  = F1[1][0].v + t0*(Iv(2.0)*F1[2][0].v + t0*(Iv(3.0)*F1[3][0].v + t0*(Iv(4.0)*F1[4][0].v)));
        if (df.contains_zero()) return false;
        Iv nt = tm_i - iv_div(f_m, df);
        double nlo = max(t0.lo, nt.lo), nhi = min(t0.hi, nt.hi);
        if (nlo > nhi) return false;
        t0 = Iv(nlo, nhi);
    }
    Iv t0_2 = t0*t0, t0_3 = t0_2*t0, t0_4 = t0_2*t0_2;
    Iv f1t_0 = F1[1][0].v + Iv(3.0)*F1[3][0].v*t0_2 + Iv(4.0)*F1[4][0].v*t0_3;
    if (f1t_0.contains_zero()) return false;
    Iv f1d_0 = F1[0][0].dd + F1[1][0].dd*t0 + F1[3][0].dd*t0_3 + F1[4][0].dd*t0_4;
    Iv f1p_0 = F1[0][0].dp + F1[1][0].dp*t0 + F1[3][0].dp*t0_3 + F1[4][0].dp*t0_4;
    Iv f1e_0 = F1[0][0].de + F1[1][0].de*t0 + F1[3][0].de*t0_3 + F1[4][0].de*t0_4;
    DIv phi[D0C7_DEG + 1];
    phi[0] = DIv(t0, iv_div(-f1d_0, f1t_0), iv_div(-f1p_0, f1t_0), iv_div(-f1e_0, f1t_0));

    DIv pp[5][D0C7_DEG + 1];
    pp[0][0] = DIv(1.0); pp[1][0] = phi[0]; pp[2][0] = phi[0]*phi[0];
    pp[3][0] = pp[2][0]*phi[0]; pp[4][0] = pp[2][0]*pp[2][0];
    DIv f1t0_d = F1[1][0] + 3.0*(F1[3][0]*pp[2][0]) + 4.0*(F1[4][0]*pp[3][0]);
    if (f1t0_d.v.contains_zero()) return false;

    for (int k = 1; k <= D0C7_DEG; ++k) {
        DIv p2_nok(0.0); for (int a = 1; a < k; ++a) p2_nok = p2_nok + phi[a]*phi[k-a];
        DIv p3_nok = phi[0]*p2_nok; for (int a = 1; a < k; ++a) p3_nok = p3_nok + phi[a]*pp[2][k-a];
        DIv p4_nok = 2.0*(pp[2][0]*p2_nok); for (int a = 1; a < k; ++a) p4_nok = p4_nok + pp[2][a]*pp[2][k-a];
        DIv rhs = F1[3][0]*p3_nok + F1[4][0]*p4_nok;
        for (int i = 0; i < 5; ++i) if (i != 2) rhs = rhs + F1[i][1]*pp[i][k-1];
        if (k >= 2) for (int i = 0; i < 5; ++i) if (i != 2) rhs = rhs + F1[i][2]*pp[i][k-2];
        phi[k] = -div_div(rhs, f1t0_d);
        pp[1][k] = phi[k];
        pp[2][k] = 2.0*(phi[0]*phi[k]) + p2_nok;
        pp[3][k] = 3.0*(pp[2][0]*phi[k]) + p3_nok;
        pp[4][k] = 4.0*(pp[3][0]*phi[k]) + p4_nok;
    }
    for (int k = 0; k <= D0C7_DEG; ++k) {
        DIv s(0.0);
        for (int i = 0; i < 3; ++i) for (int j = 0; j < 5; ++j) if (j != 2 && j <= k) s = s + F2[i][j]*pp[i][k-j];
        h_out[k] = s;
    }
    return true;
}

// Shifted holomorphic implicit-function Banach contraction on |s| <= r_s:
inline bool verify_implicit_disk(const Iv& d_iv, const Iv& mu_iv, const Iv& e1_iv,
                                 const Iv& Px_iv, const Iv& Py_iv, const Iv& Qx_iv, const Iv& Qy_iv,
                                 double& r_s_out, double& r_t_out, double& M_all_out) {
    Iv d2(mul_dn(d_iv.lo, d_iv.lo), mul_up(d_iv.hi, d_iv.hi));
    Iv mud2 = mu_iv * d2;
    Iv e2 = Iv(1.0) - mud2, c2m = Iv(2.0) - mud2;
    Iv op = Iv(1.0) + e1_iv, om = Iv(1.0) - e1_iv;
    Iv op2 = op*op, om2 = om*om;
    Iv q1PT[5] = {op2*Py_iv, Iv(-2.0)*op*Px_iv, Iv(0.0), Iv(-2.0)*om*Px_iv, -(om2*Py_iv)};
    Iv q1QT[5] = {op2*Qy_iv, Iv(-2.0)*op*Qx_iv, Iv(0.0), Iv(-2.0)*om*Qx_iv, -(om2*Qy_iv)};
    Iv F1[5][3];
    for (int i = 0; i < 5; ++i) { F1[i][0] = d2*q1PT[i]; F1[i][1] = Iv(2.0)*d_iv*q1QT[i]; F1[i][2] = -q1PT[i]; }
    F1[1][0] = F1[1][0] - Iv(2.0)*e1_iv*c2m; F1[3][0] = F1[3][0] - Iv(2.0)*e1_iv*c2m;
    F1[1][2] = F1[1][2] - Iv(2.0)*e1_iv*mu_iv; F1[3][2] = F1[3][2] - Iv(2.0)*e1_iv*mu_iv;

    double a10_lo = (F1[1][0].hi < 0.0) ? (-F1[1][0].hi) : ((F1[1][0].lo > 0.0) ? F1[1][0].lo : 0.0);
    if (a10_lo <= 0.05) return false;
    double inv_a10 = div_up(1.0, a10_lo);
    double c2 = -F1[0][2].mid() / F1[1][0].mid();
    Iv res_s2 = F1[0][2] + Iv(c2) * F1[1][0];

    static constexpr double RS_CANDS[6] = {0.72, 0.66, 0.60, 0.52, 0.44, 0.35};
    static constexpr double RW_CANDS[4] = {0.06, 0.10, 0.16, 0.24};
    for (double rs : RS_CANDS) {
        double rs2 = mul_up(rs, rs);
        if (!(mul_up(mu_iv.hi, rs2) < c2m.lo)) continue;
        double c2a = fabs(c2), t0 = mul_up(c2a, rs2);
        double t0_2 = mul_up(t0, t0), t0_3 = mul_up(t0_2, t0), t0_4 = mul_up(t0_2, t0_2);
        double f0_hi = add_up(F1[0][0].abs_hi(),
                       add_up(mul_up(F1[0][1].abs_hi(), rs),
                       add_up(mul_up(res_s2.abs_hi(), rs2),
                       add_up(mul_up(F1[1][1].abs_hi(), mul_up(t0, rs)),
                       add_up(mul_up(F1[1][2].abs_hi(), mul_up(t0, rs2)),
                       add_up(mul_up(add_up(F1[3][0].abs_hi(), add_up(mul_up(F1[3][1].abs_hi(), rs), mul_up(F1[3][2].abs_hi(), rs2))), t0_3),
                              mul_up(add_up(F1[4][0].abs_hi(), add_up(mul_up(F1[4][1].abs_hi(), rs), mul_up(F1[4][2].abs_hi(), rs2))), t0_4)))))));
        double eps0 = mul_up(inv_a10, f0_hi);
        for (double rw : RW_CANDS) {
            double rt = add_up(t0, rw);
            double rt2 = mul_up(rt, rt), rt3 = mul_up(rt2, rt);
            if (!(mul_up(om.abs_hi(), rt2) < op.lo)) continue;
            double df_rem = 0.0;
            for (int i = 1; i < 5; ++i) for (int j = 0; j < 3; ++j) {
                if (i == 2 || (i == 1 && j == 0)) continue;
                double c = F1[i][j].abs_hi();
                double tp = (i == 1) ? 1.0 : ((i == 3) ? rt2 : rt3);
                double sp = (j == 0) ? 1.0 : ((j == 1) ? rs : rs2);
                df_rem = add_up(df_rem, mul_up(mul_up((double)i, c), mul_up(tp, sp)));
            }
            double alpha = mul_up(inv_a10, df_rem);
            if (alpha < 0.92 && add_up(eps0, mul_up(alpha, rw)) < rw) {
                Iv c2m2 = c2m*c2m, mu2 = mu_iv*mu_iv;
                Iv U1P[3] = {Px_iv, Iv(2.0)*Py_iv, -Px_iv}, U1Q[3] = {Qx_iv, Iv(2.0)*Qy_iv, -Qx_iv};
                Iv F2[3][5];
                for (int i = 0; i < 3; ++i) {
                    F2[i][0] = (d_iv*c2m2)*U1Q[i]; F2[i][1] = -(Iv(2.0)*c2m*U1P[i]); F2[i][2] = Iv(0.0);
                    F2[i][3] = -(Iv(2.0)*mu_iv*U1P[i]); F2[i][4] = -(d_iv*mu2*U1Q[i]);
                }
                F2[0][1] = F2[0][1] - Iv(2.0)*e2*d2*op; F2[2][1] = F2[2][1] - Iv(2.0)*e2*d2*om;
                F2[0][3] = F2[0][3] - Iv(2.0)*e2*op;    F2[2][3] = F2[2][3] - Iv(2.0)*e2*om;
                double tp_a[3] = {1.0, rt, rt2};
                double sp_a[5] = {1.0, rs, rs2, mul_up(rs2, rs), mul_up(rs2, rs2)};
                double Mall = 0.0;
                for (int i = 0; i < 3; ++i) for (int j = 0; j < 5; ++j) if (j != 2)
                    Mall = add_up(Mall, mul_up(F2[i][j].abs_hi(), mul_up(tp_a[i], sp_a[j])));
                r_s_out = rs; r_t_out = rt; M_all_out = Mall;
                return true;
            }
        }
    }
    return false;
}

// Fast Path A: Exact 1D Argument Principle (half-plane homotopy winding number) directly on
// h(s) = F2(phi(s), s) inside the certified holomorphic disk |s| <= r_s!
// Uses exact CLin1 in e1 for phi(s) and F2(phi(s), s) on M=20 arcs -> ZERO Taylor truncation, ZERO Cauchy tail!
inline bool verify_1d_arg_principle(const Iv& d_iv, const Iv& mu_iv, const Iv& e1_iv,
                                    const Iv& Px_iv, const Iv& Del_iv, double sgn_Py, const Iv& Py_iv,
                                    const Iv& Qx_iv, const Iv& Qy_iv,
                                    const DIv h[D0C7_DEG + 1], double r_s, double r_t) {
    // 1. Seed candidate roots z0 in Im(s) > 0, |s| < 0.90*r_s from midpoint degree-7 h(s):
    fesetround(FE_TONEAREST);
    double hc[8]; for (int k = 0; k <= 7; ++k) hc[k] = h[k].v.mid();
    double c7 = hc[7];
    if (fabs(c7) < 0.1) { fesetround(FE_UPWARD); return false; }
    double lam = std::max({std::pow(fabs(hc[0]/c7), 1.0/7.0), std::pow(fabs(hc[1]/c7), 1.0/6.0),
                           std::pow(fabs(hc[2]/c7), 1.0/5.0), std::pow(fabs(hc[3]/c7), 1.0/4.0)});
    if (lam < 1e-7 || lam > r_s) { fesetround(FE_UPWARD); return false; }
    std::complex<double> rs[7];
    for (int k = 0; k < 7; ++k) { double a = 6.283185307179586*(k+0.17)/7.0; rs[k] = {lam*cos(a), lam*sin(a)}; }
    for (int it = 0; it < 35; ++it) {
        double md = 0.0;
        for (int i = 0; i < 7; ++i) {
            std::complex<double> z = rs[i], pv = hc[7], dpv = 0;
            for (int m = 6; m >= 0; --m) { dpv = dpv*z + pv; pv = pv*z + hc[m]; }
            if (abs(pv) < 1e-15) continue;
            std::complex<double> sm = 0;
            for (int j = 0; j < 7; ++j) if (j != i && abs(z - rs[j]) > 1e-14) sm += 1.0 / (z - rs[j]);
            std::complex<double> dz = pv / (dpv - pv * sm);
            rs[i] -= dz; md = std::max(md, abs(dz) / std::max(1e-6, abs(z)));
        }
        if (md < 1e-11) break;
    }
    fesetround(FE_UPWARD);

    // 2. Build CLin1 in e1 for F1 and F2 (cancels O(h_e1) wrapping identically!):
    double e0 = e1_iv.mid(), he = max(sub_up(e1_iv.hi, e0), sub_up(e0, e1_iv.lo));
    Iv num0 = Iv(e0) + Del_iv; if (num0.lo <= 1e-4) return false;
    Iv py2_0 = iv_div(num0, Iv(1.0) + Iv(e0)); if (py2_0.lo <= 1e-4) return false;
    Iv py0(sqrt_dn_upmode(py2_0.lo), sqrt_up(py2_0.hi)); if (sgn_Py < 0.0) py0 = -py0;
    Iv op_iv = Iv(1.0) + e1_iv;
    Iv dpy_iv = iv_div(Iv(1.0) - Del_iv, Iv(2.0)*(op_iv*op_iv)*Py_iv);
    double dpy_m = dpy_iv.mid();
    Iv dpy_rem = (dpy_iv - Iv(dpy_m)) * Iv(-he, he);
    CLin1 e1_l(Iv(e0), Iv(0.0), Iv(1.0), Iv(0.0));
    CLin1 Py_l(py0, Iv(0.0), Iv(dpy_m), Iv(0.0), dpy_rem, Iv(0.0));

    Iv d2(mul_dn(d_iv.lo, d_iv.lo), mul_up(d_iv.hi, d_iv.hi));
    Iv mud2 = mu_iv * d2, e2 = Iv(1.0) - mud2, c2m = Iv(2.0) - mud2;
    CLin1 d_l(d_iv), d2_l(d2), mu_l(mu_iv), e2_l(e2), c2m_l(c2m), Px_l(Px_iv), Qx_l(Qx_iv), Qy_l(Qy_iv);
    CLin1 op_l = CLin1(Iv(1.0)) + e1_l, om_l = CLin1(Iv(1.0)) - e1_l;
    CLin1 op2_l = cl_mul(op_l, op_l, he), om2_l = cl_mul(om_l, om_l, he);
    CLin1 q1PT[5] = {cl_mul(op2_l, Py_l, he), cl_scale(-2.0, cl_mul(op_l, Px_l, he)), CLin1(),
                     cl_scale(-2.0, cl_mul(om_l, Px_l, he)), -cl_mul(om2_l, Py_l, he)};
    CLin1 q1QT[5] = {cl_mul(op2_l, Qy_l, he), cl_scale(-2.0, cl_mul(op_l, Qx_l, he)), CLin1(),
                     cl_scale(-2.0, cl_mul(om_l, Qx_l, he)), -cl_mul(om2_l, Qy_l, he)};
    CLin1 two_e1_c2m = cl_scale(2.0, cl_mul(e1_l, c2m_l, he));
    CLin1 two_e1_mu  = cl_scale(2.0, cl_mul(e1_l, mu_l, he));
    CLin1 two_d = cl_scale(2.0, d_l);
    CLin1 F1l[5][3];
    for (int i = 0; i < 5; ++i) {
        F1l[i][0] = cl_mul(d2_l, q1PT[i], he); F1l[i][1] = cl_mul(two_d, q1QT[i], he); F1l[i][2] = -q1PT[i];
    }
    F1l[1][0] = F1l[1][0] - two_e1_c2m; F1l[3][0] = F1l[3][0] - two_e1_c2m;
    F1l[1][2] = F1l[1][2] - two_e1_mu;  F1l[3][2] = F1l[3][2] - two_e1_mu;

    CLin1 d_c2m2(d_iv*(c2m*c2m)), d_mu2(d_iv*(mu_iv*mu_iv));
    CLin1 U1P[3] = {Px_l, cl_scale(2.0, Py_l), -Px_l}, U1Q[3] = {Qx_l, cl_scale(2.0, Qy_l), -Qx_l};
    CLin1 two_e2_op = cl_scale(2.0, cl_mul(op_l, e2_l, he)), two_e2_om = cl_scale(2.0, cl_mul(om_l, e2_l, he));
    CLin1 F2l[3][5];
    for (int i = 0; i < 3; ++i) {
        F2l[i][0] = cl_mul(d_c2m2, U1Q[i], he); F2l[i][1] = -cl_scale(2.0, cl_mul(c2m_l, U1P[i], he));
        F2l[i][2] = CLin1();
        F2l[i][3] = -cl_scale(2.0, cl_mul(mu_l, U1P[i], he)); F2l[i][4] = -cl_mul(d_mu2, U1Q[i], he);
    }
    F2l[0][1] = F2l[0][1] - cl_mul(d2_l, two_e2_op, he); F2l[2][1] = F2l[2][1] - cl_mul(d2_l, two_e2_om, he);
    F2l[0][3] = F2l[0][3] - two_e2_op;                   F2l[2][3] = F2l[2][3] - two_e2_om;

    double F1m[5][3], F1g[5][3], F2m[3][5];
    for (int i = 0; i < 5; ++i) for (int j = 0; j < 3; ++j) { F1m[i][j] = F1l[i][j].cr.mid(); F1g[i][j] = F1l[i][j].gr.mid(); }
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 5; ++j) F2m[i][j] = F2l[i][j].cr.mid();

    // Helper: midpoint Newton for phi(s) and h_mid(s) = F2_mid(phi(s), s) in FE_TONEAREST:
    double c2_ap = -F1m[0][2] / F1m[1][0];
    auto solve_phi_mid = [&](std::complex<double> s, std::complex<double>& t_out, std::complex<double>& gt_out, std::complex<double>& df1t_out) -> bool {
        std::complex<double> t = c2_ap * s * s;
        std::complex<double> sp[3] = {1.0, s, s*s};
        for (int it = 0; it < 10; ++it) {
            std::complex<double> tp[5]{1.0}; for (int k=1;k<5;++k) tp[k]=tp[k-1]*t;
            std::complex<double> f1=0, df1=0;
            for (int i=0;i<5;++i) if (i!=2) for (int j=0;j<3;++j) {
                f1 += F1m[i][j]*tp[i]*sp[j];
                if (i>0) df1 += (double)i*F1m[i][j]*tp[i-1]*sp[j];
            }
            if (abs(df1) < 1e-12) return false;
            std::complex<double> dt = f1 / df1; t -= dt;
            if (abs(dt) < 1e-13) break;
        }
        std::complex<double> tp[5]{1.0}; for (int k=1;k<5;++k) tp[k]=tp[k-1]*t;
        std::complex<double> df1=0, df1e=0;
        for (int i=0;i<5;++i) if (i!=2) for (int j=0;j<3;++j) {
            if (i>0) df1 += (double)i*F1m[i][j]*tp[i-1]*sp[j];
            df1e += F1g[i][j]*tp[i]*sp[j];
        }
        if (abs(df1) < 1e-10) return false;
        t_out = t; gt_out = -df1e / df1; df1t_out = df1;
        return true;
    };

    // Helper: Rigorous enclosure of h(s) = F2(phi(s), s) on arc S_arc via Mean-Value Theorem around s_mid:
    //   1. Evaluate ULTRA-TIGHT point enclosure H_0 = h(s_mid) with CLin1 in e1 (ZERO arc width!).
    //   2. Enclose phi(S_arc) in TB_arc via 1D Krawczyk on F1(t, S_arc)=0, and bound B' = sup |h'(s)| on (TB_arc, S_arc).
    //   3. By MVT on convex S_arc: |h(s) - h(s_mid)| <= B' * max_{s in S_arc} |s - s_mid|!
    Iv F1r[5][3], F2r[3][5];
    for (int i=0;i<5;++i) for (int j=0;j<3;++j) F1r[i][j] = F1l[i][j].range(he).re;
    for (int i=0;i<3;++i) for (int j=0;j<5;++j) F2r[i][j] = F2l[i][j].range(he).re;

    auto eval_h_arc = [&](const CIv& S_arc, std::complex<double> s_mid, CIv& H_out) -> bool {
        fesetround(FE_TONEAREST);
        std::complex<double> t0, gt, df1t;
        if (!solve_phi_mid(s_mid, t0, gt, df1t)) { fesetround(FE_UPWARD); return false; }
        std::complex<double> y0 = 1.0 / df1t;
        fesetround(FE_UPWARD);

        // Step 1: Point enclosure of phi(s_mid) and H_0 = F2(phi(s_mid), s_mid) with CLin1 in e1:
        CLin1 S_pt(Iv(s_mid.real()), Iv(s_mid.imag()));
        CLin1 spl[3] = {CLin1(Iv(1.0)), S_pt, cl_mul(S_pt, S_pt, he)};
        CLin1 t_l(Iv(t0.real()), Iv(t0.imag()), Iv(gt.real()), Iv(gt.imag()));
        CLin1 tpl[5]{CLin1(Iv(1.0))};
        for (int k=1;k<5;++k) tpl[k] = cl_mul(tpl[k-1], t_l, he);
        CLin1 f1_c;
        for (int i=0;i<5;++i) if (i!=2) for (int j=0;j<3;++j)
            f1_c = f1_c + cl_mul(F1l[i][j], cl_mul(tpl[i], spl[j], he), he);
        CLin1 y_l(Iv(y0.real()), Iv(y0.imag()));
        CIv v = cl_mul(y_l, f1_c, he).range(he);
        double eT = max(v.re.abs_hi(), v.im.abs_hi());
        double rT = max(1e-9, mul_up(2.0, eT));
        CLin1 TB_l = t_l; TB_l.rr = TB_l.rr + Iv(-rT, rT); TB_l.ri = TB_l.ri + Iv(-rT, rT);
        if (!(TB_l.range(he).abs_hi() <= r_t)) return false;
        CLin1 tpb[4]{CLin1(Iv(1.0))};
        for (int k=1;k<4;++k) tpb[k] = cl_mul(tpb[k-1], TB_l, he);
        CLin1 df1_l;
        for (int i=1;i<5;++i) if (i!=2) for (int j=0;j<3;++j)
            df1_l = df1_l + cl_scale((double)i, cl_mul(F1l[i][j], cl_mul(tpb[i-1], spl[j], he), he));
        CIv K = (CLin1(Iv(1.0)) - cl_mul(y_l, df1_l, he)).range(he);
        CIv dT(Iv(-rT, rT), Iv(-rT, rT));
        CIv img = (CIv(Iv(0.0)) - v) + K * dT;
        if (!(max(img.re.abs_hi(), img.im.abs_hi()) < rT)) return false;
        CLin1 sp5[5]{CLin1(Iv(1.0))};
        for (int k=1;k<5;++k) sp5[k] = cl_mul(sp5[k-1], S_pt, he);
        CLin1 tpb2[3] = {CLin1(Iv(1.0)), TB_l, cl_mul(TB_l, TB_l, he)};
        CLin1 f2_l;
        for (int i=0;i<3;++i) for (int j=0;j<5;++j) if (j!=2)
            f2_l = f2_l + cl_mul(F2l[i][j], cl_mul(tpb2[i], sp5[j], he), he);
        CIv H0 = f2_l.range(he);

        // Step 2: Enclose phi(S_arc) in TB_arc via 1D Krawczyk on F1(t, S_arc) = 0, and bound |h'(s)| on S_arc:
        CIv Sa[5]{CIv(Iv(1.0))}; for (int k=1;k<5;++k) Sa[k] = Sa[k-1]*S_arc;
        CIv ct0(Iv(t0.real()), Iv(t0.imag()));
        CIv tp0[5]{CIv(Iv(1.0))}; for (int k=1;k<5;++k) tp0[k] = tp0[k-1]*ct0;
        CIv f1a(Iv(0.0));
        for (int i=0;i<5;++i) if (i!=2) for (int j=0;j<3;++j) f1a = f1a + CIv(F1r[i][j])*(tp0[i]*Sa[j]);
        CIv y0i(Iv(y0.real()), Iv(y0.imag()));
        CIv va = y0i * f1a;
        double rTa = max(1e-8, mul_up(2.5, max(va.re.abs_hi(), va.im.abs_hi())));
        CIv TBa(Iv(sub_dn(t0.real(),rTa),add_up(t0.real(),rTa)), Iv(sub_dn(t0.imag(),rTa),add_up(t0.imag(),rTa)));
        if (!(TBa.abs_hi() <= r_t)) return false;
        CIv tpa[5]{CIv(Iv(1.0))}; for (int k=1;k<5;++k) tpa[k] = tpa[k-1]*TBa;
        CIv F1t(Iv(0.0)), F1s(Iv(0.0));
        for (int i=0;i<5;++i) if (i!=2) for (int j=0;j<3;++j) {
            if (i>0) F1t = F1t + CIv(Iv((double)i)*F1r[i][j])*(tpa[i-1]*Sa[j]);
            if (j>0) F1s = F1s + CIv(Iv((double)j)*F1r[i][j])*(tpa[i]*Sa[j-1]);
        }
        CIv Ka = CIv(Iv(1.0)) - y0i*F1t;
        CIv dTa(Iv(-rTa,rTa), Iv(-rTa,rTa));
        CIv imga = (CIv(Iv(0.0)) - va) + Ka*dTa;
        if (!(max(imga.re.abs_hi(), imga.im.abs_hi()) < rTa)) return false;
        // Exact bound on |h'(s)| = |F2_s - F2_t * F1_s / F1_t| on (TBa, S_arc):
        CIv F2t(Iv(0.0)), F2s(Iv(0.0));
        for (int i=0;i<3;++i) for (int j=0;j<5;++j) if (j!=2) {
            if (i>0) F2t = F2t + CIv(Iv((double)i)*F2r[i][j])*(tpa[i-1]*Sa[j]);
            if (j>0) F2s = F2s + CIv(Iv((double)j)*F2r[i][j])*(tpa[i]*Sa[j-1]);
        }
        // Lower bound on |F1t|:
        double f1t_re_lo = F1t.re.contains_zero() ? 0.0 : min(fabs(F1t.re.lo), fabs(F1t.re.hi));
        double f1t_im_lo = F1t.im.contains_zero() ? 0.0 : min(fabs(F1t.im.lo), fabs(F1t.im.hi));
        double f1t_lo = sqrt_dn_upmode(add_dn(mul_dn(f1t_re_lo, f1t_re_lo), mul_dn(f1t_im_lo, f1t_im_lo)));
        if (f1t_lo <= 0.1) return false;
        // Complex interval division -F1s / F1t via exact conj(F1t) / |F1t|^2!
        Iv f1t_n2 = F1t.re*F1t.re + F1t.im*F1t.im;
        if (f1t_n2.lo <= 0.01) return false;
        Iv inv_n2 = iv_inv(f1t_n2);
        CIv inv_F1t(F1t.re*inv_n2, (-F1t.im)*inv_n2);
        CIv dh_arc = F2s - (F2t * F1s) * inv_F1t;
        double Bprime = dh_arc.abs_hi();
        CIv diff_s(S_arc.re - Iv(s_mid.real()), S_arc.im - Iv(s_mid.imag()));
        double h_arc = diff_s.abs_hi();
        double mvt_err = mul_up(Bprime, h_arc);
        H_out = {H0.re + Iv(-mvt_err, mvt_err), H0.im + Iv(-mvt_err, mvt_err)};
        return true;
    };

    // 3. Test circles around midpoint Im(s) > 0 roots with fast M=32 first, escalating to M=80 only if needed:
    constexpr double TWO_PI_HI_V = 6.28318530717958712017434663721360266;
    for (int k = 0; k < 7; ++k) {
        std::complex<double> z0 = rs[k];
        if (z0.imag() <= 1e-6 || abs(z0) >= 0.90 * r_s) continue;
        // Refine z0 on exact midpoint h(s) = F2(phi(s), s) (5 secant/Newton steps in FE_TONEAREST):
        fesetround(FE_TONEAREST);
        auto eval_h_mid = [&](std::complex<double> s, std::complex<double>& hval) -> bool {
            std::complex<double> t, gt, df1;
            if (!solve_phi_mid(s, t, gt, df1)) return false;
            std::complex<double> tp[3]={1.0,t,t*t}, sp[5]{1.0};
            for(int m=1;m<5;++m) sp[m]=sp[m-1]*s;
            hval = 0.0;
            for(int i=0;i<3;++i) for(int j=0;j<5;++j) if(j!=2) hval += F2m[i][j]*tp[i]*sp[j];
            return true;
        };
        for (int it = 0; it < 6; ++it) {
            std::complex<double> h0, h1;
            double eps_fd = 1e-6 * std::max(0.01, abs(z0));
            if (!eval_h_mid(z0, h0) || !eval_h_mid(z0 + eps_fd, h1)) break;
            std::complex<double> dh = (h1 - h0) / eps_fd;
            if (abs(dh) < 1e-12) break;
            std::complex<double> dz = h0 / dh;
            z0 -= dz;
            if (abs(dz) < 1e-11) break;
        }
        fesetround(FE_UPWARD);
        if (!std::isfinite(z0.real()) || !std::isfinite(z0.imag()) || z0.imag() <= 1e-6) continue;
        double max_R = min(sub_dn(z0.imag(), 1e-6), sub_dn(r_s, add_up(abs(z0), 1e-4)));
        if (max_R <= 1e-6) continue;

        auto try_circle = [&](double R, int M) -> bool {
            fesetround(FE_TONEAREST);
            std::vector<std::complex<double>> u(M);
            bool u_ok = true;
            for (int m = 0; m < M; ++m) {
                double th = 6.283185307179586 * m / M;
                std::complex<double> sm = z0 + std::complex<double>(R * cos(th), R * sin(th));
                std::complex<double> hm;
                if (!eval_h_mid(sm, hm) || abs(hm) < 1e-12) { u_ok = false; break; }
                u[m] = hm / abs(hm);
            }
            double tot_ang = 0.0;
            if (u_ok) {
                for (int m = 0; m < M; ++m) {
                    auto a = u[m], b = u[(m + 1) % M];
                    double dot = a.real()*b.real() + a.imag()*b.imag();
                    double cr  = a.real()*b.imag() - a.imag()*b.real();
                    if (dot <= 0.15) { u_ok = false; break; }
                    tot_ang += atan2(cr, dot);
                }
            }
            fesetround(FE_UPWARD);
            if (!u_ok || fabs(tot_ang) < 5.0) return false;
            for (int m = 0; m < M; ++m) {
                Iv th_iv(mul_dn(TWO_PI_HI_V, (double)m / M), mul_up(TWO_PI_HI_V, (double)(m + 1) / M));
                if (m == 0) th_iv.lo = 0.0;
                if (m == M - 1) th_iv.hi = TWO_PI_HI_V;
                Iv ct = cos_iv(th_iv), st = sin_iv(th_iv);
                CIv S_arc(Iv(z0.real()) + Iv(R)*ct, Iv(z0.imag()) + Iv(R)*st);
                if (!(S_arc.abs_hi() <= r_s) || S_arc.im.lo <= 0.0) return false;
                double th_m = 0.5 * (th_iv.lo + th_iv.hi);
                std::complex<double> s_mid = z0 + std::complex<double>(R * cos(th_m), R * sin(th_m));
                CIv H_m;
                if (!eval_h_arc(S_arc, s_mid, H_m)) return false;
                auto ua = u[m], ub = u[(m + 1) % M];
                Iv da = H_m.re * Iv(ua.real()) + H_m.im * Iv(ua.imag());
                Iv db = H_m.re * Iv(ub.real()) + H_m.im * Iv(ub.imag());
                if (!(da.lo > 0.0 && db.lo > 0.0)) return false;
            }
            return true;
        };

        for (double frac : {0.60, 0.80, 0.35}) {
            double R = mul_dn(frac, max_R);
            if (R <= 1e-6) continue;
            if (try_circle(R, 32)) return true;
        }
        // Only escalate to M=144 once on the best radius if fast M=32 missed:
        double R2 = mul_dn(0.55, max_R);
        if (R2 > 1e-6 && try_circle(R2, 144)) return true;
    }
    return false;
}

// Fast Path B: Certified Lemma D0-7 (eta*=0.04, R*=1.55) via exact MVT on (d, Px) in [0, d_hi] x hull(0, Px)!
inline bool verify_d0_lemma_cell(const Iv& d_iv, const Iv& mu_iv, const Iv& e1_iv,
                                 const Iv& Px_iv, const Iv& Py_iv, const Iv& Qx_iv, const Iv& Qy_iv,
                                 double r_s, double r_t, double M_all,
                                 const DIv h_cell[D0C7_DEG + 1]) {
    if (!(h_cell[7].v.hi < -0.1)) return false;
    double c7_lo = -h_cell[7].v.hi, c7_hi = -h_cell[7].v.lo;

    double r0 = div_up(h_cell[0].v.abs_hi(), c7_lo);
    double r1 = div_up(h_cell[1].v.abs_hi(), c7_lo);
    double r2 = div_up(h_cell[2].v.abs_hi(), c7_lo);
    double r3 = div_up(h_cell[3].v.abs_hi(), c7_lo);
    fesetround(FE_TONEAREST);
    double l0 = (r0 > 0.0) ? std::pow(r0, 1.0/7.0) : 0.0;
    double l1 = (r1 > 0.0) ? std::pow(r1, 1.0/6.0) : 0.0;
    double l2 = (r2 > 0.0) ? std::pow(r2, 1.0/5.0) : 0.0;
    double l3 = (r3 > 0.0) ? std::pow(r3, 1.0/4.0) : 0.0;
    fesetround(FE_UPWARD);
    auto fix_root_up = [](double v, int p, double rhs) {
        if (rhs <= 0.0) return 0.0;
        v = nextafter(nextafter(v, 1e300), 1e300);
        for (int it = 0; it < 8; ++it) {
            double pw = 1.0; for (int k = 0; k < p; ++k) pw = mul_dn(pw, v);
            if (pw >= rhs) break;
            v = nextafter(v, 1e300);
        }
        return v;
    };
    double lam_max = std::max({fix_root_up(l0, 7, r0), fix_root_up(l1, 6, r1),
                               fix_root_up(l2, 5, r2), fix_root_up(l3, 4, r3)});
    double s_max = mul_up(D0C7_R, lam_max);
    if (!(s_max < mul_dn(0.75, r_s))) return false;
    if (lam_max == 0.0) return true;

    Iv d_ext(0.0, d_iv.hi), Px_ext(min(0.0, Px_iv.lo), max(0.0, Px_iv.hi));
    DIv h_d[D0C7_DEG + 1], h_p0[D0C7_DEG + 1];
    if (!compute_h_dual(d_ext, mu_iv, e1_iv, Px_iv, Py_iv, Qx_iv, Qy_iv, r_t, h_d)) return false;
    if (!compute_h_dual(Iv(0.0), mu_iv, e1_iv, Px_ext, Py_iv, Qx_iv, Qy_iv, r_t, h_p0)) return false;

    double L0d = (h_d[0].dd.lo > 0.0) ? h_d[0].dd.lo : ((h_d[0].dd.hi < 0.0) ? (-h_d[0].dd.hi) : 0.0);
    double L2d = (h_d[2].dd.lo > 0.0) ? h_d[2].dd.lo : ((h_d[2].dd.hi < 0.0) ? (-h_d[2].dd.hi) : 0.0);
    double d_l3 = 1e300;
    double lp[D0C7_DEG + 2]; lp[0] = 1.0; for (int k = 1; k <= D0C7_DEG + 1; ++k) lp[k] = mul_up(lp[k-1], lam_max);
    if (L0d > 0.0) d_l3 = min(d_l3, mul_up(div_up(c7_hi, L0d), lp[4]));
    if (L2d > 0.0) d_l3 = min(d_l3, mul_up(div_up(c7_hi, L2d), lp[2]));
    if (!(d_l3 < 1e200)) return false;
    double d_l2 = mul_up(d_l3, lam_max), d_l1 = mul_up(d_l2, lam_max);

    double L1P = (h_p0[1].dp.lo > 0.0) ? h_p0[1].dp.lo : ((h_p0[1].dp.hi < 0.0) ? (-h_p0[1].dp.hi) : 0.0);
    if (L1P <= 0.1) return false;
    double Px_l2 = div_up(add_up(mul_up(c7_hi, lp[4]), mul_up(h_d[1].dd.abs_hi(), d_l2)), L1P);

    double Rp[D0C7_DEG + 2]; Rp[0] = 1.0;
    for (int k = 1; k <= D0C7_DEG + 1; ++k) Rp[k] = mul_up(Rp[k-1], D0C7_R);

    double esum = 0.0;
    esum = add_up(esum, mul_up(Rp[4], mul_up(h_d[4].dd.abs_hi(), d_l3)));
    esum = add_up(esum, mul_up(Rp[5], add_up(mul_up(h_d[5].dd.abs_hi(), d_l2), mul_up(h_p0[5].dp.abs_hi(), Px_l2))));
    esum = add_up(esum, mul_up(Rp[6], mul_up(h_d[6].dd.abs_hi(), d_l1)));
    esum = add_up(esum, mul_up(Rp[8], min(mul_up(h_cell[8].v.abs_hi(), lp[1]), mul_up(h_d[8].dd.abs_hi(), mul_up(d_l1, lp[2])))));
    for (int k = 9; k <= D0C7_DEG; ++k) esum = add_up(esum, mul_up(Rp[k], mul_up(h_cell[k].v.abs_hi(), lp[k - 7])));
    double q_sr = div_up(s_max, r_s);
    double r_ov = div_up(D0C7_R, r_s), r_ov_p = 1.0;
    for (int k = 0; k < D0C7_DEG + 1; ++k) r_ov_p = mul_up(r_ov_p, r_ov);
    esum = add_up(esum, div_up(mul_up(M_all, mul_up(r_ov_p, lp[D0C7_DEG + 1 - 7])), sub_dn(1.0, q_sr)));

    return (div_up(esum, c7_lo) < D0C7_ETA);
}

inline bool certify_d0_crit7_box(const Iv box[6], double& r_s_out, int max_micro = 500) {
    if (box[0].hi > 0.006) return false;
    Iv ca = cos_iv(box[3]), sa = sin_iv(box[3]);
    Iv cb = cos_iv(box[5]), sb = sin_iv(box[5]);
    Iv hp = Iv(0.5)*(Iv(1.0) + box[4]), hm = Iv(0.5)*(Iv(1.0) - box[4]);
    Iv Px_r = hp*ca + hm*cb, Py_r = hp*sa + hm*sb;
    Iv Qx_r = hm*sb - hp*sa, Qy_r = hp*ca - hm*cb;
    if (Px_r.abs_hi() > 0.025) return false;
    if (Py_r.contains_zero()) return false;
    double sgn_Py = (Py_r.lo > 0.0) ? 1.0 : -1.0;
    Iv Delta_r = (Iv(1.0) + box[2])*(Py_r*Py_r) - box[2];
    if (Delta_r.abs_hi() > 0.06) return false;

    double r_s = 0.0, r_t = 0.0, M_all = 0.0;
    Iv d_hull(0.0, box[0].hi), Px_hull(min(0.0, Px_r.lo), max(0.0, Px_r.hi));
    if (!verify_implicit_disk(d_hull, box[1], box[2], Px_hull, Py_r, Qx_r, Qy_r, r_s, r_t, M_all)) return false;

    struct Cell3 { Iv d, Px, Del; int depth; };
    std::vector<Cell3> stk;
    stk.reserve(128);
    stk.push_back({box[0], Px_r, Delta_r, 0});
    int visited = 0;

    while (!stk.empty()) {
        if (++visited > max_micro) return false;
        Cell3 c = stk.back(); stk.pop_back();
        Iv num = box[2] + c.Del;
        if (num.lo <= 1e-4) return false;
        Iv py2 = iv_div(num, Iv(1.0) + box[2]);
        if (py2.lo <= 1e-4) return false;
        Iv Py_c(sqrt_dn_upmode(py2.lo), sqrt_up(py2.hi));
        if (sgn_Py < 0.0) Py_c = -Py_c;
        double plo = max(Py_c.lo, Py_r.lo), phi_v = min(Py_c.hi, Py_r.hi);
        if (plo > phi_v) continue;
        Py_c = Iv(plo, phi_v);

        Iv op_c = Iv(1.0) + box[2];
        Iv dPy_de1 = iv_div(Iv(1.0) - c.Del, Iv(2.0)*(op_c*op_c)*Py_c);
        DIv h_cell[D0C7_DEG + 1];
        if (!compute_h_dual(c.d, box[1], box[2], c.Px, Py_c, Qx_r, Qy_r, r_t, h_cell, dPy_de1)) return false;
        double e0 = box[2].mid(), he = max(sub_up(box[2].hi, e0), sub_up(e0, box[2].lo));
        if (he > 0.0) {
            Iv num0 = Iv(e0) + c.Del;
            if (num0.lo > 1e-4) {
                Iv py2_0 = iv_div(num0, Iv(1.0) + Iv(e0));
                if (py2_0.lo > 1e-4) {
                    Iv Py0(sqrt_dn_upmode(py2_0.lo), sqrt_up(py2_0.hi));
                    if (sgn_Py < 0.0) Py0 = -Py0;
                    DIv h_mid[D0C7_DEG + 1];
                    if (compute_h_dual(c.d, box[1], Iv(e0), c.Px, Py0, Qx_r, Qy_r, r_t, h_mid)) {
                        Iv dhe(-he, he);
                        for (int k = 0; k <= D0C7_DEG; ++k) {
                            Iv mv = h_mid[k].v + h_cell[k].de * dhe;
                            double nlo = max(h_cell[k].v.lo, mv.lo), nhi = min(h_cell[k].v.hi, mv.hi);
                            if (nlo <= nhi) h_cell[k].v = Iv(nlo, nhi);
                        }
                    }
                }
            }
        }

        if (verify_d0_lemma_cell(c.d, box[1], box[2], c.Px, Py_c, Qx_r, Qy_r, r_s, r_t, M_all, h_cell)) continue;
        if (verify_1d_arg_principle(c.d, box[1], box[2], c.Px, c.Del, sgn_Py, Py_c, Qx_r, Qy_r, h_cell, r_s, r_t)) continue;

        if (c.depth >= 48) return false;
        double wd = c.d.width_up(), wp = c.Px.width_up(), wdel = c.Del.width_up();
        Cell3 cL = c, cR = c; cL.depth = cR.depth = c.depth + 1;
        bool at_orig = c.d.contains_zero() && c.Px.contains_zero() && c.Del.contains_zero();
        double sd, sp, sl;
        if (at_orig) {
            // Near (0,0,0): balance actual lam = max(|h0/c7|^{1/7}, |h1/c7|^{1/6}, |h2/c7|^{1/5}, |h3/c7|^{1/4})!
            double c7a = max(0.5, fabs(h_cell[7].v.mid()));
            sd = max(std::pow(h_cell[0].v.abs_hi()/c7a, 1.0/7.0), std::pow(h_cell[2].v.abs_hi()/c7a, 1.0/5.0));
            sp = std::pow(h_cell[1].v.abs_hi()/c7a, 1.0/6.0);
            sl = std::pow(h_cell[3].v.abs_hi()/c7a, 1.0/4.0);
        } else {
            // Away from (0,0,0): balance actual width contribution to h(s) at |s| ~ lam!
            double c7a = max(0.5, fabs(h_cell[7].v.mid()));
            double lam_est = max({std::pow(fabs(h_cell[0].v.mid())/c7a, 1.0/7.0), std::pow(fabs(h_cell[1].v.mid())/c7a, 1.0/6.0),
                                  std::pow(fabs(h_cell[2].v.mid())/c7a, 1.0/5.0), std::pow(fabs(h_cell[3].v.mid())/c7a, 1.0/4.0), 0.05});
            sd = wd * (fabs(h_cell[0].dd.mid()) + fabs(h_cell[2].dd.mid()) * lam_est * lam_est);
            sp = wp * fabs(h_cell[1].dp.mid()) * lam_est;
            sl = wdel * 4.0 * lam_est * lam_est * lam_est;
        }
        if (sd >= sp && sd >= sl) { double m = c.d.mid(); cL.d = Iv(c.d.lo, m); cR.d = Iv(m, c.d.hi); }
        else if (sp >= sl) { double m = c.Px.mid(); cL.Px = Iv(c.Px.lo, m); cR.Px = Iv(m, c.Px.hi); }
        else { double m = c.Del.mid(); cL.Del = Iv(c.Del.lo, m); cR.Del = Iv(m, c.Del.hi); }
        stk.push_back(cR); stk.push_back(cL);
    }
    r_s_out = r_s;
    return true;
}

} // namespace d0_crit7
