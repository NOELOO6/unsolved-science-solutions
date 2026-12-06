#pragma once
// Exact 1D Argument-Principle Winding-Number Certifier for Conjecture 8A (<= 12 real stationary points)
// Uses Gronchi's exact self-reciprocal degree-16 resultant (homogeneous in a1, a2; works in BOTH z1 and swapped z2!):
//   H_1(z1) = a1^4 * (16 / a2^2) * z1^8 * Res_{z2}(p, q)
//   H_2(z2) = a2^4 * (16 / a1^2) * z2^8 * Res_{z1}(p, q)
//
// Pipeline (100% FE_UPWARD rigor, ~20 us reject / ~200 us TM1 certify / TM2 fallback):
//   1. ~20 us pure-double Dual6 (FE_TONEAREST) pre-screen across z1 & z2 and candidate radii:
//      picks winning (dir, R*, M_hint) or rejects early (returning false, populating WindFailInfo.sens).
//   2. ~200 us rigorous FE_UPWARD TM1 assembly + Open-Half-Plane exact integer ray-crossing certifier
//      across M in {16, 32, 64, 128, 256, 512}.
//   3. Rigorous FE_UPWARD TM2 fallback ONLY on the ~5-10% where TM1's O(h^2) remainder blocked certification.

struct WindTab {
    int M;
    double h_th, h2, h3;
    double cm[512][17], ce[512][17], sm[512][17], se[512][17];
    void init(int M_) {
        M = M_;
        fesetround(FE_UPWARD);
        constexpr double TWO_PI_HI_V = 6.28318530717958712017434663721360266;
        double step_lo = -div_up(-TWO_PI_LO, (double)M);
        double step_hi = div_up(TWO_PI_HI_V, (double)M);
        h_th = 0.0;
        for (int m = 0; m < M; ++m) {
            Iv th_arc(mul_dn((double)m, step_lo), mul_up((double)(m + 1), step_hi));
            double th_m = th_arc.mid();
            double aw = max(sub_up(th_arc.hi, th_m), sub_up(th_m, th_arc.lo));
            if (aw > h_th) h_th = aw;
            for (int k = 0; k <= 16; ++k) {
                Iv kth = Iv((double)k) * Iv(th_m);
                Iv ck = cos_iv(kth), sk = sin_iv(kth);
                cm[m][k] = ck.mid();
                ce[m][k] = max(fabs(sub_dn(ck.lo, cm[m][k])), fabs(sub_up(ck.hi, cm[m][k])));
                sm[m][k] = sk.mid();
                se[m][k] = max(fabs(sub_dn(sk.lo, sm[m][k])), fabs(sub_up(sk.hi, sm[m][k])));
            }
        }
        h2 = mul_up(h_th, h_th);
        h3 = mul_up(h2, h_th);
    }
};

static WindTab WT16, WT32, WT64, WT128, WT256, WT512;
static void init_wind_tables() {
    WT16.init(16);
    WT32.init(32);
    WT64.init(64);
    WT128.init(128);
    WT256.init(256);
    WT512.init(512);
}

struct WindFailInfo {
    double ratio = 1e9;
    double sens[6]{};
};

// ============================================================================
// 1. Pure-double Dual6 (FE_TONEAREST) Pre-Screen (~20 us total!)
//    NEVER certifies; ONLY selects best (swap_z2, R_best[2]) or early-rejects!
// ============================================================================
struct D6 {
    double c, g[6];
    constexpr D6() : c(0.0), g{0,0,0,0,0,0} {}
    constexpr D6(double v) : c(v), g{0,0,0,0,0,0} {}
};
inline D6 operator-(const D6& a) { D6 r; r.c=-a.c; for(int i=0;i<6;++i) r.g[i]=-a.g[i]; return r; }
inline D6 operator+(const D6& a, const D6& b) { D6 r; r.c=a.c+b.c; for(int i=0;i<6;++i) r.g[i]=a.g[i]+b.g[i]; return r; }
inline D6 operator-(const D6& a, const D6& b) { D6 r; r.c=a.c-b.c; for(int i=0;i<6;++i) r.g[i]=a.g[i]-b.g[i]; return r; }
inline D6 operator*(double s, const D6& a) { D6 r; r.c=s*a.c; for(int i=0;i<6;++i) r.g[i]=s*a.g[i]; return r; }
inline D6 operator*(const D6& a, const D6& b) {
    D6 r; r.c=a.c*b.c;
    for(int i=0;i<6;++i) r.g[i]=a.c*b.g[i]+b.c*a.g[i];
    return r;
}
inline D6 d6_sqrt(const D6& a) {
    double s = sqrt(max(1e-30, a.c)), inv2s = 0.5 / s;
    D6 r(s); for(int i=0;i<6;++i) r.g[i]=inv2s*a.g[i];
    return r;
}
struct CD6 {
    D6 re, im;
    constexpr CD6() : re(), im() {}
    constexpr CD6(const D6& r, const D6& i) : re(r), im(i) {}
};
inline CD6 operator+(const CD6& a, const CD6& b) { return {a.re+b.re, a.im+b.im}; }
inline CD6 operator-(const CD6& a, const CD6& b) { return {a.re-b.re, a.im-b.im}; }
inline CD6 operator*(const CD6& a, const CD6& b) { return {a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }
inline CD6 cd6_scale(const D6& s, const CD6& a) { return {s*a.re, s*a.im}; }

struct Poly17_S { int D; complex<double> c[17]; };
inline Poly17_S s_pmul(const Poly17_S& a, const Poly17_S& b) {
    Poly17_S r; r.D = a.D + b.D;
    for (int i = 0; i <= 2 * r.D; ++i) r.c[i] = 0.0;
    for (int i = 0; i <= 2 * a.D; ++i)
        for (int j = 0; j <= 2 * b.D; ++j)
            r.c[i + j] += a.c[i] * b.c[j];
    return r;
}
inline Poly17_S s_padd(const Poly17_S& a, const Poly17_S& b) {
    Poly17_S r; r.D = max(a.D, b.D);
    for (int i = 0; i <= 2 * r.D; ++i) r.c[i] = 0.0;
    int oa = r.D - a.D, ob = r.D - b.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i + oa] += a.c[i];
    for (int i = 0; i <= 2 * b.D; ++i) r.c[i + ob] += b.c[i];
    return r;
}
inline Poly17_S s_psub(const Poly17_S& a, const Poly17_S& b) {
    Poly17_S r; r.D = max(a.D, b.D);
    for (int i = 0; i <= 2 * r.D; ++i) r.c[i] = 0.0;
    int oa = r.D - a.D, ob = r.D - b.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i + oa] += a.c[i];
    for (int i = 0; i <= 2 * b.D; ++i) r.c[i + ob] -= b.c[i];
    return r;
}
inline Poly17_S s_pscale(double s, const Poly17_S& a) {
    Poly17_S r; r.D = a.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i] = s * a.c[i];
    return r;
}
inline Poly17_S wind_assemble_H_scalar(double a1, double a2, double e1, double b1,
                                       double e2, double b2,
                                       double Px, double Py, double Qx, double Qy) {
    using cd = complex<double>;
    double a22 = a2 * a2, E0t = -(e2 * e2), E02 = E0t * E0t, twoE0 = 2.0 * E0t;
    double a2_e2 = a2 * e2, two_a22 = 2.0 * a22, a1_e1 = a1 * e1, a1_e1sq = a1_e1 * e1;
    double a1_Px = a1 * Px, a1_b1_Py = a1 * (b1 * Py), a1_b2_Qx = a1 * (b2 * Qx), a1_b2_b1_Qy = a1 * (b2 * (b1 * Qy));
    double b1_Py = b1 * Py, b1_Qy = b1 * Qy, c_Ds0 = a2_e2 - a1_e1 * Px, c_Dc0 = b2 * (a1_e1 * Qx);

    Poly17_S At; At.D = 1;
    At.c[0] = cd(0.5 * b1_Py, -0.5 * Px); At.c[1] = 0.0; At.c[2] = cd(0.5 * b1_Py, 0.5 * Px);
    Poly17_S Bt; Bt.D = 1;
    Bt.c[0] = cd(0.5 * (b2 * b1_Qy), -0.5 * (b2 * Qx)); Bt.c[1] = 0.0; Bt.c[2] = cd(0.5 * (b2 * b1_Qy), 0.5 * (b2 * Qx));
    Poly17_S C; C.D = 2;
    C.c[0] = cd(0.0, 0.25 * a1_e1sq);
    C.c[1] = (-a2_e2) * At.c[0] + cd(0.0, -0.5 * a1_e1);
    C.c[2] = 0.0;
    C.c[3] = (-a2_e2) * At.c[2] + cd(0.0,  0.5 * a1_e1);
    C.c[4] = cd(0.0, -0.25 * a1_e1sq);
    Poly17_S Ds; Ds.D = 1;
    Ds.c[0] = cd(0.5 * a1_Px, 0.5 * a1_b1_Py); Ds.c[1] = cd(c_Ds0, 0.0); Ds.c[2] = cd(0.5 * a1_Px, -0.5 * a1_b1_Py);
    Poly17_S Dc; Dc.D = 1;
    Dc.c[0] = cd(-0.5 * a1_b2_Qx, -0.5 * a1_b2_b1_Qy); Dc.c[1] = cd(c_Dc0, 0.0); Dc.c[2] = cd(-0.5 * a1_b2_Qx, 0.5 * a1_b2_b1_Qy);

    Poly17_S At2 = s_pmul(At, At), Bt2 = s_pmul(Bt, Bt), C2 = s_pmul(C, C);
    Poly17_S KA = s_psub(C2, s_pscale(a22, At2)), KB = s_psub(C2, s_pscale(a22, Bt2));
    Poly17_S term1 = s_pscale(E02, s_pmul(KA, KB));
    Poly17_S term2 = s_pscale(twoE0, s_pmul(C, s_padd(s_pmul(s_pmul(Bt, Dc), KB), s_pmul(s_pmul(At, Ds), KA))));
    Poly17_S term3 = s_pmul(s_padd(At2, Bt2),
                            s_padd(s_padd(s_pmul(KB, s_pmul(Dc, Dc)), s_pmul(KA, s_pmul(Ds, Ds))),
                                   s_pscale(two_a22, s_pmul(s_pmul(At, Bt), s_pmul(Dc, Ds)))));
    return s_padd(s_psub(term1, term2), term3);
}

// Extract top-2 root-free annulus gaps (lo[g], hi[g]) with >= 2 roots inside from pure scalar Poly17_S (~6 us!)
inline int wind_pick_gaps_from_scalar(const Poly17_S& H, double gap_lo[2], double gap_hi[2]) {
    using cd = complex<double>;
    cd hc[17];
    double maxc = 0.0;
    for (int k = 0; k <= 16; ++k) {
        hc[k] = H.c[k];
        maxc = max(maxc, abs(hc[k]));
    }
    if (!(maxc > 1e-30)) return 0;
    int k0 = 0, deg = 16;
    while (k0 < 16 && abs(hc[k0]) <= 1e-13 * maxc) ++k0;
    while (deg > k0 && abs(hc[deg]) <= 1e-13 * maxc) --deg;
    int d = deg - k0;
    double r_in[18]; int nr = 0;
    for (int j = 0; j < k0; ++j) r_in[nr++] = 0.0;
    if (d > 0) {
        cd p[17], z[16];
        for (int j = 0; j <= d; ++j) p[j] = hc[k0 + j] / hc[deg];
        for (int j = 0; j < d; ++j) {
            double ang = 2.0 * M_PI * j / d + 0.12345;
            double rad = (j & 1) ? 0.65 : 1.35;
            z[j] = polar(rad, ang);
        }
        for (int it = 0; it < 30; ++it) {
            double max_step = 0.0;
            for (int j = 0; j < d; ++j) {
                cd v = p[d], dv = 0.0;
                for (int k = d - 1; k >= 0; --k) { dv = dv * z[j] + v; v = v * z[j] + p[k]; }
                if (abs(v) < 1e-14) continue;
                cd sum = 0.0;
                for (int l = 0; l < d; ++l) if (l != j) {
                    cd diff = z[j] - z[l];
                    if (abs(diff) > 1e-15) sum += 1.0 / diff;
                }
                cd denom = dv - v * sum;
                if (abs(denom) < 1e-30) continue;
                cd step = v / denom;
                if (abs(step) > 2.0) step *= (2.0 / abs(step));
                z[j] -= step;
                max_step = max(max_step, abs(step));
            }
            if (max_step < 1e-9) break;
        }
        for (int j = 0; j < d; ++j) {
            double r = abs(z[j]);
            if (isfinite(r) && r < 0.997) r_in[nr++] = r;
        }
    }
    if (nr < 2) return 0;
    sort(r_in, r_in + nr);
    r_in[nr++] = 1.0;
    double best_gap[2] = {0.0, 0.0};
    int ng = 0;
    for (int k = 2; k < nr; ++k) {
        double lo = max(0.02, r_in[k - 1]);
        double hi = r_in[k];
        if (hi <= lo * 1.03) continue;
        double gap = hi / lo;
        if (gap > best_gap[0]) {
            best_gap[1] = best_gap[0]; gap_lo[1] = gap_lo[0]; gap_hi[1] = gap_hi[0];
            best_gap[0] = gap; gap_lo[0] = lo; gap_hi[0] = hi;
            ng = min(2, ng + 1);
        } else if (gap > best_gap[1]) {
            best_gap[1] = gap; gap_lo[1] = lo; gap_hi[1] = hi;
            ng = 2;
        }
    }
    return ng;
}

struct WindPreResult {
    bool swap_z2 = false;
    int nR = 0;
    double R_best[2]{0.0, 0.0};
    double pred_ratio = 1e9;
    double sens[6]{};
};

// Direct pointwise 16-angle Dual6 evaluation of H(R * e^{i th_m}): ~15 us total (ZERO Poly17_D6 assembly!)
inline void wind_scan_fast_dir(const D6& a1, const D6& a2, const D6& e1, const D6& b1,
                               const D6& e2, const D6& b2,
                               const D6& Px, const D6& Py, const D6& Qx, const D6& Qy,
                               bool swap_z2, WindPreResult& best) {
    // 1. ~0.5 us scalar Poly17_S + ~6 us Aberth-Ehrlich root-gap check -> instant reject if no gap!
    Poly17_S Hs = wind_assemble_H_scalar(a1.c, a2.c, e1.c, b1.c, e2.c, b2.c, Px.c, Py.c, Qx.c, Qy.c);
    double gap_lo[2]{}, gap_hi[2]{};
    int ng = wind_pick_gaps_from_scalar(Hs, gap_lo, gap_hi);
    if (ng == 0) return;

    double cands[16]; int nc = 0;
    auto push_c = [&](double R) {
        R = min(0.985, max(0.02, R));
        for (int i = 0; i < nc; ++i) if (fabs(cands[i] - R) < 0.015) return;
        if (nc < 16) cands[nc++] = R;
    };
    {
        static constexpr double ts[9] = {0.15, 0.24, 0.33, 0.42, 0.51, 0.60, 0.70, 0.80, 0.88};
        for (double t : ts) push_c(pow(gap_lo[0], 1.0 - t) * pow(gap_hi[0], t));
    }
    if (ng >= 2) {
        static constexpr double ts2[4] = {0.22, 0.36, 0.50, 0.65};
        for (double t : ts2) push_c(pow(gap_lo[1], 1.0 - t) * pow(gap_hi[1], t));
    }
    double r_C = (1.0 - sqrt(max(0.0, 1.0 - e1.c * e1.c))) / max(1e-6, e1.c);
    push_c(0.55 * r_C + 0.45);
    push_c(0.35 * r_C + 0.65);

    double h_abs[17];
    for (int k = 0; k <= 16; ++k) h_abs[k] = abs(Hs.c[k]);

    // 2. ~2 us pure-scalar ranking of candidate radii -> keep top 3 radii for 16-angle pointwise D6!
    double r_sc[16];
    for (int ci = 0; ci < nc; ++ci) {
        double R = cands[ci], rk[17]; rk[0] = 1.0;
        for (int k = 1; k <= 16; ++k) rk[k] = rk[k - 1] * R;
        double M0 = 0.0, M3 = 0.0;
        for (int k = 0; k <= 16; ++k) {
            double term = h_abs[k] * rk[k];
            M0 += term;
            if (k > 0) M3 += (double)(k * k * k) * term;
        }
        double r3_512 = 0.16666666666666669 * M3 * WT512.h3;
        double worst_s = 0.0;
        for (int m = 0; m < 64; m += 2) {
            double sr = 0.0, si = 0.0, d1r = 0.0, d1i = 0.0;
            for (int k = 0; k <= 16; ++k) {
                double c = WT64.cm[m][k] * rk[k], s = WT64.sm[m][k] * rk[k];
                double hrk = Hs.c[k].real(), hik = Hs.c[k].imag();
                sr += c * hrk - s * hik;
                si += c * hik + s * hrk;
                if (k > 0) {
                    double kf = (double)k;
                    d1r += kf * (-s * hrk - c * hik);
                    d1i += kf * ( c * hrk - s * hik);
                }
            }
            double mag = hypot(sr, si);
            if (!(mag > 1e-30)) { worst_s = 1e20; break; }
            double d1u = fabs((sr * d1r + si * d1i) / mag);
            double sc = (0.005 * M0 + d1u * WT512.h_th + r3_512) / mag;
            if (sc > worst_s) worst_s = sc;
        }
        r_sc[ci] = worst_s;
    }
    int top_idx[3] = {-1, -1, -1}; int nt = 0;
    for (int k = 0; k < min(3, nc); ++k) {
        int bi = -1; double bv = 1e25;
        for (int ci = 0; ci < nc; ++ci) {
            bool used = false;
            for (int j = 0; j < nt; ++j) if (top_idx[j] == ci) used = true;
            if (!used && r_sc[ci] < bv) { bv = r_sc[ci]; bi = ci; }
        }
        if (bi >= 0) top_idx[nt++] = bi;
    }
    if (nt == 0) return;

    // 3. ~12 us direct pointwise 16-angle D6 evaluation on ONLY the top-3 candidate radii!
    D6 a22 = a2 * a2, E0t = -(e2 * e2), E02 = E0t * E0t, twoE0 = 2.0 * E0t;
    D6 a2_e2 = a2 * e2, two_a22 = 2.0 * a22, a1_e1 = a1 * e1, a1_e1sq = a1_e1 * e1;
    D6 a1_Px = a1 * Px, a1_b1_Py = a1 * (b1 * Py), a1_b2_Qx = a1 * (b2 * Qx), a1_b2_b1_Qy = a1 * (b2 * (b1 * Qy));
    D6 b1_Py = b1 * Py, b2_Qx = b2 * Qx, b2_b1_Qy = b2 * (b1 * Qy);
    D6 c_Ds0 = a2_e2 - a1_e1 * Px, c_Dc0 = b2 * (a1_e1 * Qx);

    auto cd6_lin = [](const D6& x, complex<double> w) -> CD6 {
        return CD6(w.real() * x, w.imag() * x);
    };

    double b_sc[2] = {1e30, 1e30}, R_loc[2] = {0.0, 0.0};
    double b_sens[6]{};
    int nb = 0;

    for (int ti = 0; ti < nt; ++ti) {
        if (ti == 2 && b_sc[0] < 0.72) break;
        double R = cands[top_idx[ti]];
        double rk[17]; rk[0] = 1.0;
        for (int k = 1; k <= 16; ++k) rk[k] = rk[k - 1] * R;
        double M3 = 0.0;
        for (int k = 1; k <= 16; ++k) M3 += (double)(k * k * k) * h_abs[k] * rk[k];
        double r3_512 = 0.16666666666666669 * M3 * WT512.h3;
        double invR = 1.0 / R, hpR = 0.5 * (R + invR), hmR = 0.5 * (R - invR), R8 = rk[8];

        double worst = 0.0, wsens[6]{};
        for (int m = 0; m < 64; m += 2) {
            double cth = WT64.cm[m][1], sth = WT64.sm[m][1];
            complex<double> cu(hpR * cth, hmR * sth), su(hpR * sth, -hmR * cth), sucu = su * cu;
            complex<double> z8(R8 * WT64.cm[m][8], R8 * WT64.sm[m][8]);

            CD6 At = cd6_lin(b1_Py, cu) - cd6_lin(Px, su);
            CD6 Bt = cd6_lin(b2_b1_Qy, cu) - cd6_lin(b2_Qx, su);
            CD6 C  = cd6_scale(-a2_e2, At) - cd6_lin(a1_e1, su) + cd6_lin(a1_e1sq, sucu);
            CD6 Ds = CD6(c_Ds0, D6(0.0)) + cd6_lin(a1_Px, cu) + cd6_lin(a1_b1_Py, su);
            CD6 Dc = CD6(c_Dc0, D6(0.0)) - cd6_lin(a1_b2_Qx, cu) - cd6_lin(a1_b2_b1_Qy, su);

            CD6 At2 = At * At, Bt2 = Bt * Bt, C2 = C * C;
            CD6 KA = C2 - cd6_scale(a22, At2), KB = C2 - cd6_scale(a22, Bt2);
            CD6 raw = cd6_scale(E02, KA * KB)
                    - cd6_scale(twoE0, C * ((Bt * Dc) * KB + (At * Ds) * KA))
                    + (At2 + Bt2) * (KB * (Dc * Dc) + KA * (Ds * Ds) + cd6_scale(two_a22, (At * Bt) * (Dc * Ds)));
            // Multiply by scalar z8 = R^8 e^{i 8 th}
            D6 hr = z8.real() * raw.re - z8.imag() * raw.im;
            D6 hi = z8.real() * raw.im + z8.imag() * raw.re;

            double mag = hypot(hr.c, hi.c);
            if (!(mag > 1e-30)) { worst = 1e20; break; }
            double urm = hr.c / mag, uim = hi.c / mag, lr = 0.0, gs[6];
            for (int a = 0; a < 6; ++a) { gs[a] = fabs(urm * hr.g[a] + uim * hi.g[a]); lr += gs[a]; }
            double d1r = 0.0, d1i = 0.0;
            for (int k = 1; k <= 16; ++k) {
                double c = WT64.cm[m][k] * rk[k], s = WT64.sm[m][k] * rk[k], kf = (double)k;
                double hrk = Hs.c[k].real(), hik = Hs.c[k].imag();
                d1r += kf * (-s * hrk - c * hik);
                d1i += kf * ( c * hrk - s * hik);
            }
            double d1u = fabs(urm * d1r + uim * d1i);
            double ratio = (lr + d1u * WT512.h_th + r3_512) / mag;
            if (ratio > worst) {
                worst = ratio;
                for (int a = 0; a < 6; ++a) wsens[a] = gs[a];
            }
        }
        if (worst < b_sc[0]) {
            b_sc[1] = b_sc[0]; R_loc[1] = R_loc[0];
            b_sc[0] = worst; R_loc[0] = R;
            for (int a = 0; a < 6; ++a) b_sens[a] = wsens[a];
            nb = min(2, nb + 1);
        } else if (worst < b_sc[1]) {
            b_sc[1] = worst; R_loc[1] = R;
            nb = 2;
        }
    }
    if (nb > 0 && b_sc[0] < best.pred_ratio) {
        best.swap_z2 = swap_z2;
        best.nR = nb;
        best.R_best[0] = R_loc[0]; best.R_best[1] = R_loc[1];
        best.pred_ratio = b_sc[0];
        for (int a = 0; a < 6; ++a) best.sens[a] = b_sens[a];
    }
}

// ============================================================================
// 2. Rigorous FE_UPWARD TM1 Assembly & Certifier (~200 us, 7x faster than TM2!)
// ============================================================================
inline TM1 wind_sqrt_tm1(const TM1& x, bool& ok) {
    Iv xr = x.range();
    if (xr.lo <= 0.0) { ok = false; return TM1(0.0); }
    Iv s0(sqrt_dn_upmode(x.c), sqrt_up(x.c));
    double sm = s0.mid();
    Iv cerr = s0 - Iv(sm);
    Iv inv2s(-div_up(-0.5, s0.hi), div_up(0.5, s0.lo));
    TM1 r(sm);
    double ge = 0.0;
    for (int a = 0; a < 6; ++a) {
        Iv gi = inv2s * Iv(x.g[a]);
        r.g[a] = gi.mid();
        double e = max(fabs(sub_dn(gi.lo, r.g[a])), fabs(sub_up(gi.hi, r.g[a])));
        ge = add_up(ge, e);
    }
    Iv r_lin = inv2s * x.rem;
    double dx = add_up(x.lin_rad_up(), x.rem.abs_hi());
    double s_lo = sqrt_dn_upmode(xr.lo);
    double q_err = div_up(mul_up(0.125, mul_up(dx, dx)), mul_dn(xr.lo, s_lo));
    double tot = add_up(ge, q_err);
    r.rem = cerr + r_lin + Iv(-tot, tot);
    return r;
}

struct Poly17_1 { int D; CTM1 c[17]; };
inline CTM1 wind_ctm1_scale(const TM1& s, const CTM1& a) { return {s * a.re, s * a.im}; }
inline Poly17_1 wind_pmul1(const Poly17_1& a, const Poly17_1& b) {
    Poly17_1 r; r.D = a.D + b.D;
    for (int i = 0; i <= 2 * a.D; ++i)
        for (int j = 0; j <= 2 * b.D; ++j)
            r.c[i + j] = r.c[i + j] + a.c[i] * b.c[j];
    return r;
}
inline Poly17_1 wind_padd1(const Poly17_1& a, const Poly17_1& b) {
    Poly17_1 r; r.D = max(a.D, b.D);
    int oa = r.D - a.D, ob = r.D - b.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i + oa] = r.c[i + oa] + a.c[i];
    for (int i = 0; i <= 2 * b.D; ++i) r.c[i + ob] = r.c[i + ob] + b.c[i];
    return r;
}
inline Poly17_1 wind_psub1(const Poly17_1& a, const Poly17_1& b) {
    Poly17_1 r; r.D = max(a.D, b.D);
    int oa = r.D - a.D, ob = r.D - b.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i + oa] = r.c[i + oa] + a.c[i];
    for (int i = 0; i <= 2 * b.D; ++i) r.c[i + ob] = r.c[i + ob] - b.c[i];
    return r;
}
inline Poly17_1 wind_pscale1(const TM1& s, const Poly17_1& a) {
    Poly17_1 r; r.D = a.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i] = wind_ctm1_scale(s, a.c[i]);
    return r;
}

__attribute__((noinline)) Poly17_1 wind_assemble_H_tm1(const TM1& a1, const TM1& a2, const TM1& e1, const TM1& b1,
                                    const TM1& e2, const TM1& b2,
                                    const TM1& Px, const TM1& Py, const TM1& Qx, const TM1& Qy) {
    TM1 a22 = a2 * a2, E0t = -(e2 * e2), E02 = E0t * E0t, twoE0 = 2.0 * E0t;
    TM1 a2_e2 = a2 * e2, two_a22 = 2.0 * a22, a1_e1 = a1 * e1, a1_e1sq = a1_e1 * e1;
    TM1 a1_Px = a1 * Px, a1_b1_Py = a1 * (b1 * Py), a1_b2_Qx = a1 * (b2 * Qx), a1_b2_b1_Qy = a1 * (b2 * (b1 * Qy));
    TM1 b1_Py = b1 * Py, b1_Qy = b1 * Qy, c_Ds0 = a2_e2 - a1_e1 * Px, c_Dc0 = b2 * (a1_e1 * Qx);

    Poly17_1 At; At.D = 1;
    At.c[0] = CTM1(0.5 * b1_Py, -0.5 * Px);
    At.c[2] = CTM1(0.5 * b1_Py,  0.5 * Px);
    Poly17_1 Bt; Bt.D = 1;
    Bt.c[0] = CTM1(0.5 * (b2 * b1_Qy), -0.5 * (b2 * Qx));
    Bt.c[2] = CTM1(0.5 * (b2 * b1_Qy),  0.5 * (b2 * Qx));
    Poly17_1 C; C.D = 2;
    C.c[0] = CTM1(TM1(0.0),  0.25 * a1_e1sq);
    C.c[1] = wind_ctm1_scale(-a2_e2, At.c[0]) + CTM1(TM1(0.0), -0.5 * a1_e1);
    C.c[3] = wind_ctm1_scale(-a2_e2, At.c[2]) + CTM1(TM1(0.0),  0.5 * a1_e1);
    C.c[4] = CTM1(TM1(0.0), -0.25 * a1_e1sq);
    Poly17_1 Ds; Ds.D = 1;
    Ds.c[0] = CTM1(0.5 * a1_Px,  0.5 * a1_b1_Py);
    Ds.c[1] = CTM1(c_Ds0,        TM1(0.0));
    Ds.c[2] = CTM1(0.5 * a1_Px, -0.5 * a1_b1_Py);
    Poly17_1 Dc; Dc.D = 1;
    Dc.c[0] = CTM1(-0.5 * a1_b2_Qx, -0.5 * a1_b2_b1_Qy);
    Dc.c[1] = CTM1(c_Dc0,            TM1(0.0));
    Dc.c[2] = CTM1(-0.5 * a1_b2_Qx,  0.5 * a1_b2_b1_Qy);

    Poly17_1 At2 = wind_pmul1(At, At), Bt2 = wind_pmul1(Bt, Bt), C2 = wind_pmul1(C, C);
    Poly17_1 KA = wind_psub1(C2, wind_pscale1(a22, At2)), KB = wind_psub1(C2, wind_pscale1(a22, Bt2));
    Poly17_1 term1 = wind_pscale1(E02, wind_pmul1(KA, KB));
    Poly17_1 term2 = wind_pscale1(twoE0, wind_pmul1(C, wind_padd1(wind_pmul1(wind_pmul1(Bt, Dc), KB),
                                                                  wind_pmul1(wind_pmul1(At, Ds), KA))));
    Poly17_1 term3 = wind_pmul1(wind_padd1(At2, Bt2),
                                wind_padd1(wind_padd1(wind_pmul1(KB, wind_pmul1(Dc, Dc)),
                                                      wind_pmul1(KA, wind_pmul1(Ds, Ds))),
                                           wind_pscale1(two_a22, wind_pmul1(wind_pmul1(At, Bt), wind_pmul1(Dc, Ds)))));
    return wind_padd1(wind_psub1(term1, term2), term3);
}

// Rigorous FE_UPWARD Open-Half-Plane Radial Winding Certifier on TM1 across M in {16, 32, 64, 128, 256, 512}:
__attribute__((noinline)) int certify_winding_radius_tm1(const Poly17_1& H, double R, WindFailInfo* finfo, bool& rem_killed) {
    rem_killed = false;
    if (!(R > 0.0 && R < 1.0)) return -1;
    Iv Rk[17]; Rk[0] = Iv(1.0);
    Iv R_iv(R);
    for (int k = 1; k <= 16; ++k) Rk[k] = Rk[k - 1] * R_iv;

    double Rkm[17], Rke[17], hr[17], hi[17];
    double M3 = 0.0;
    for (int k = 0; k <= 16; ++k) {
        Rkm[k] = Rk[k].mid();
        Rke[k] = max(fabs(sub_dn(Rk[k].lo, Rkm[k])), fabs(sub_up(Rk[k].hi, Rkm[k])));
        hr[k] = H.c[k].re.range().abs_hi();
        hi[k] = H.c[k].im.range().abs_hi();
        if (k > 0) {
            double ca = sqrt_up(add_up(mul_up(hr[k], hr[k]), mul_up(hi[k], hi[k])));
            M3 = add_up(M3, mul_up((double)(k * k * k), mul_up(ca, Rk[k].hi)));
        }
    }

    TM1 Hre[17], Him[17];
    double Hra[17], Hia[17], Hrem_r[17], Hrem_i[17], Hlin_r[17], Hlin_i[17];
    double sum_rem = 0.0;
    for (int k = 0; k <= 16; ++k) {
        Hre[k] = Rkm[k] * H.c[k].re;
        double er = mul_up(Rke[k], hr[k]);
        Hre[k].rem = Hre[k].rem + Iv(-er, er);
        Him[k] = Rkm[k] * H.c[k].im;
        double ei = mul_up(Rke[k], hi[k]);
        Him[k].rem = Him[k].rem + Iv(-ei, ei);
        Hra[k] = Hre[k].range().abs_hi();
        Hia[k] = Him[k].range().abs_hi();
        Hrem_r[k] = Hre[k].rem.abs_hi();
        Hrem_i[k] = Him[k].rem.abs_hi();
        Hlin_r[k] = add_up(Hre[k].lin_rad_up(), Hrem_r[k]);
        Hlin_i[k] = add_up(Him[k].lin_rad_up(), Hrem_i[k]);
        sum_rem += hypot(Hrem_r[k], Hrem_i[k]);
    }

    const WindTab* tabs[6] = {&WT16, &WT32, &WT64, &WT128, &WT256, &WT512};
    double ur[512], ui[512];
    int chosen_t = -1;

    fesetround(FE_TONEAREST);
    for (int ti = 0; ti < 6; ++ti) {
        const WindTab& WT = *tabs[ti];
        double rad3_approx = 0.16666666666666669 * M3 * WT.h3;
        bool pre_fail = false;
        double worst_ratio = 0.0, worst_sens[6]{};
        for (int m = 0; m < WT.M; ++m) {
            double sr = 0.0, si = 0.0, d1r = 0.0, d1i = 0.0, d2r = 0.0, d2i = 0.0;
            double gr[6]{}, gi[6]{};
            for (int k = 0; k <= 16; ++k) {
                double c = WT.cm[m][k], s = WT.sm[m][k];
                double hrk = Hre[k].c, hik = Him[k].c;
                sr += c * hrk - s * hik;
                si += c * hik + s * hrk;
                for (int a = 0; a < 6; ++a) {
                    gr[a] += c * Hre[k].g[a] - s * Him[k].g[a];
                    gi[a] += c * Him[k].g[a] + s * Hre[k].g[a];
                }
                if (k > 0) {
                    double kf = (double)k, k2f = (double)(k * k);
                    d1r += kf * (-s * hrk - c * hik);
                    d1i += kf * ( c * hrk - s * hik);
                    d2r += -k2f * (c * hrk - s * hik);
                    d2i += -k2f * (c * hik + s * hrk);
                }
            }
            double mag = hypot(sr, si);
            if (!(mag > 1e-30)) { pre_fail = true; worst_ratio = 1e9; break; }
            double urm = sr / mag, uim = si / mag;
            ur[m] = urm; ui[m] = uim;
            double lr = 0.0, gs[6];
            for (int a = 0; a < 6; ++a) { gs[a] = fabs(urm * gr[a] + uim * gi[a]); lr += gs[a]; }
            double d1u = fabs(urm * d1r + uim * d1i);
            double d2u = fabs(urm * d2r + uim * d2i);
            double rad_u = lr + 0.65 * sum_rem + d1u * WT.h_th + 0.5 * d2u * WT.h2 + rad3_approx;
            if (mag <= 1.01 * rad_u) {
                pre_fail = true;
                double r_m = rad_u / mag;
                if (r_m > worst_ratio) {
                    worst_ratio = r_m;
                    for (int a = 0; a < 6; ++a) worst_sens[a] = gs[a];
                }
                if (ti < 5) break;
            }
        }
        if (!pre_fail) {
            bool dots_ok = true;
            for (int m = 0; m < WT.M; ++m) {
                int mn = (m + 1 == WT.M) ? 0 : (m + 1);
                if (!(ur[m] * ur[mn] + ui[m] * ui[mn] > 1e-4)) { dots_ok = false; break; }
            }
            if (dots_ok) { chosen_t = ti; break; }
        } else if (ti == 5) {
            // Check if rem alone killed it while linear+arc would pass -> flag for TM2 fallback!
            if (worst_ratio < 2.5 && sum_rem > 0.0) rem_killed = true;
            if (finfo && worst_ratio < finfo->ratio) {
                finfo->ratio = worst_ratio;
                for (int a = 0; a < 6; ++a) finfo->sens[a] = worst_sens[a];
            }
        }
    }
    fesetround(FE_UPWARD);
    if (chosen_t < 0) return -1;

    for (int ti = chosen_t; ti < 6; ++ti) {
        const WindTab& WT = *tabs[ti];
        if (ti > chosen_t) {
            fesetround(FE_TONEAREST);
            bool ok_u = true;
            for (int m = 0; m < WT.M; ++m) {
                double sr = 0.0, si = 0.0;
                for (int k = 0; k <= 16; ++k) {
                    sr += WT.cm[m][k] * Hre[k].c - WT.sm[m][k] * Him[k].c;
                    si += WT.cm[m][k] * Him[k].c + WT.sm[m][k] * Hre[k].c;
                }
                double mag = hypot(sr, si);
                if (!(mag > 1e-30)) { ok_u = false; break; }
                ur[m] = sr / mag; ui[m] = si / mag;
            }
            fesetround(FE_UPWARD);
            if (!ok_u) return -1;
        }
        double chosen_rad3 = mul_up(0.16666666666666669, mul_up(M3, WT.h3));

        bool dots_ok = true;
        for (int m = 0; m < WT.M; ++m) {
            int mn = (m + 1 == WT.M) ? 0 : (m + 1);
            double norm2_lo = add_dn(mul_dn(ur[m], ur[m]), mul_dn(ui[m], ui[m]));
            double dot_lo = add_dn(mul_dn(ur[m], ur[mn]), mul_dn(ui[m], ui[mn]));
            if (!(norm2_lo > 0.0 && dot_lo > 0.0)) { dots_ok = false; break; }
        }
        if (!dots_ok) continue;

        bool arc_ok = true, retry_finer = false;
        for (int m = 0; m < WT.M; ++m) {
            double urm = ur[m], uim = ui[m];
            double u_abs = sqrt_up(add_up(mul_up(urm, urm), mul_up(uim, uim)));
            double rad3_u = mul_up(u_abs, chosen_rad3);

            double clo = 0.0, glo[6]{}, ghi[6]{};
            Iv rem1(0.0);
            double d1lo = 0.0, d1hi = 0.0, d1e = 0.0;
            double d2lo = 0.0, d2hi = 0.0, d2e = 0.0;

            for (int k = 0; k <= 16; ++k) {
                Iv ck(sub_dn(WT.cm[m][k], WT.ce[m][k]), add_up(WT.cm[m][k], WT.ce[m][k]));
                Iv sk(sub_dn(WT.sm[m][k], WT.se[m][k]), add_up(WT.sm[m][k], WT.se[m][k]));
                Iv Aiv = Iv(urm) * ck + Iv(uim) * sk;
                Iv Biv = Iv(uim) * ck - Iv(urm) * sk;
                double am = Aiv.mid(), bm = Biv.mid();
                double ae = max(fabs(sub_dn(Aiv.lo, am)), fabs(sub_up(Aiv.hi, am)));
                double be = max(fabs(sub_dn(Biv.lo, bm)), fabs(sub_up(Biv.hi, bm)));

                clo = add_dn(clo, add_dn(mul_dn(am, Hre[k].c), mul_dn(bm, Him[k].c)));
                for (int a = 0; a < 6; ++a) {
                    glo[a] = add_dn(glo[a], add_dn(mul_dn(am, Hre[k].g[a]), mul_dn(bm, Him[k].g[a])));
                    ghi[a] = add_up(ghi[a], add_up(mul_up(am, Hre[k].g[a]), mul_up(bm, Him[k].g[a])));
                }
                double e0 = add_up(mul_up(ae, Hra[k]), mul_up(be, Hia[k]));
                rem1 = rem1 + Iv(am) * Hre[k].rem + Iv(bm) * Him[k].rem + Iv(-e0, e0);

                if (k > 0) {
                    double kf = (double)k, k2f = (double)(k * k);
                    // Fast rigorous scalar d1 & d2 bounds (eliminates 6D Iv*Iv loop -> 6x faster FE_UPWARD!)
                    Iv d1A = Iv(kf) * Biv, d1B = -(Iv(kf) * Aiv);
                    Iv p1 = d1A * Iv(Hre[k].c) + d1B * Iv(Him[k].c);
                    d1lo = add_dn(d1lo, p1.lo); d1hi = add_up(d1hi, p1.hi);
                    d1e = add_up(d1e, add_up(mul_up(d1A.abs_hi(), Hlin_r[k]), mul_up(d1B.abs_hi(), Hlin_i[k])));

                    Iv d2A = -(Iv(k2f) * Aiv), d2B = -(Iv(k2f) * Biv);
                    Iv p2 = d2A * Iv(Hre[k].c) + d2B * Iv(Him[k].c);
                    d2lo = add_dn(d2lo, p2.lo); d2hi = add_up(d2hi, p2.hi);
                    d2e = add_up(d2e, add_up(mul_up(d2A.abs_hi(), Hlin_r[k]), mul_up(d2B.abs_hi(), Hlin_i[k])));
                }
            }

            double lr = 0.0;
            double d1_abs = add_up(max(fabs(d1lo), fabs(d1hi)), d1e);
            double d2_abs = add_up(max(fabs(d2lo), fabs(d2hi)), d2e);
            for (int a = 0; a < 6; ++a) lr = add_up(lr, max(fabs(glo[a]), fabs(ghi[a])));
            double r_arc = add_up(add_up(mul_up(d1_abs, WT.h_th), mul_up(0.5, mul_up(d2_abs, WT.h2))), rad3_u);
            double g_lo_no_arc = sub_dn(add_dn(clo, rem1.lo), lr);
            double g_lo = sub_dn(g_lo_no_arc, r_arc);

            if (!(g_lo > 0.0)) {
                arc_ok = false;
                if (ti < 5 && g_lo_no_arc > 0.0) { retry_finer = true; break; }
                // If linear + arc would pass without TM1's O(h^2) rem1, signal TM2 fallback!
                if (sub_dn(clo, add_up(lr, r_arc)) > 0.0) rem_killed = true;
                if (finfo) {
                    double ratio = (clo > 1e-18) ? (sub_up(clo, g_lo) / clo) : 1e9;
                    if (ratio < finfo->ratio) {
                        finfo->ratio = ratio;
                        for (int a = 0; a < 6; ++a) finfo->sens[a] = max(fabs(glo[a]), fabs(ghi[a]));
                    }
                }
                return -1;
            }
        }
        if (!arc_ok) { if (retry_finer) continue; return -1; }

        int w = 0;
        bool w_ok = true;
        for (int m = 0; m < WT.M; ++m) {
            int mn = (m + 1 == WT.M) ? 0 : (m + 1);
            double x0 = ur[m], y0 = ui[m], x1 = ur[mn], y1 = ui[mn];
            if (y0 <= 0.0 && y1 > 0.0) {
                double det_lo = sub_dn(mul_dn(x0, y1), mul_up(y0, x1));
                double det_hi = sub_up(mul_up(x0, y1), mul_dn(y0, x1));
                if (det_lo > 0.0) ++w;
                else if (!(det_hi < 0.0)) { w_ok = false; break; }
            } else if (y0 > 0.0 && y1 <= 0.0) {
                double det_lo = sub_dn(mul_dn(x0, y1), mul_up(y0, x1));
                double det_hi = sub_up(mul_up(x0, y1), mul_dn(y0, x1));
                if (det_hi < 0.0) --w;
                else if (!(det_lo > 0.0)) { w_ok = false; break; }
            }
        }
        if (w_ok) return w;
    }
    return -1;
}

// ============================================================================
// 3. Rigorous FE_UPWARD TM2 Fallback (ONLY called when TM1 rem1 blocked pass!)
// ============================================================================
inline TM2 wind_iv_to_tm2(const Iv& iv, int idx) {
    double m = iv.mid(), h = max(sub_up(iv.hi, m), sub_up(m, iv.lo));
    TM2 r(m); r.g[idx] = h; return r;
}
inline TM2 wind_cos_tm2(double x0, double h, int idx) {
    Iv c0 = cos_iv(Iv(x0)), s0 = sin_iv(Iv(x0));
    double c = c0.mid(); Iv cerr = c0 - Iv(c);
    Iv giv = (-h) * s0;
    double g = giv.mid(), ge = max(fabs(sub_dn(giv.lo, g)), fabs(sub_up(giv.hi, g)));
    double h2l = mul_dn(h, h), h2h = mul_up(h, h);
    Iv qiv = Iv(-0.5) * Iv(h2l, h2h) * c0;
    double q = qiv.mid(), qe = max(fabs(sub_dn(qiv.lo, q)), fabs(sub_up(qiv.hi, q)));
    Iv sB = sin_iv(Iv(sub_dn(x0, h), add_up(x0, h)));
    double h3 = mul_up(0.16666666666666669, mul_up(h2h, h));
    double err = add_up(ge, qe);
    TM2 r(c); r.g[idx] = g; r.q[QIDX[idx][idx]] = q;
    r.rem = cerr + Iv(-err, err) + Iv(-h3, h3) * sB;
    return r;
}
inline TM2 wind_sin_tm2(double x0, double h, int idx) {
    Iv s0 = sin_iv(Iv(x0)), c0 = cos_iv(Iv(x0));
    double c = s0.mid(); Iv cerr = s0 - Iv(c);
    Iv giv = Iv(h) * c0;
    double g = giv.mid(), ge = max(fabs(sub_dn(giv.lo, g)), fabs(sub_up(giv.hi, g)));
    double h2l = mul_dn(h, h), h2h = mul_up(h, h);
    Iv qiv = Iv(-0.5) * Iv(h2l, h2h) * s0;
    double q = qiv.mid(), qe = max(fabs(sub_dn(qiv.lo, q)), fabs(sub_up(qiv.hi, q)));
    Iv cB = cos_iv(Iv(sub_dn(x0, h), add_up(x0, h)));
    double h3 = mul_up(0.16666666666666669, mul_up(h2h, h));
    double err = add_up(ge, qe);
    TM2 r(c); r.g[idx] = g; r.q[QIDX[idx][idx]] = q;
    r.rem = cerr + Iv(-err, err) + Iv(-h3, h3) * cB;
    return r;
}
inline TM2 wind_sqrt_tm2(const TM2& x, bool& ok) {
    Iv xr = x.range();
    if (xr.lo <= 0.0) { ok = false; return TM2(0.0); }
    double x0 = x.c;
    Iv s0(sqrt_dn_upmode(x0), sqrt_up(x0));
    Iv is0(-div_up(-1.0, s0.hi), div_up(1.0, s0.lo));
    Iv c1 = Iv(0.5) * is0;
    Iv c2 = Iv(-0.125) * is0 * Iv(-div_up(-1.0, x0), div_up(1.0, x0));
    TM2 dx = x; dx.c = 0.0;
    TM2 dx2 = dx * dx;
    double c1m = c1.mid(), c1e = max(fabs(sub_dn(c1.lo, c1m)), fabs(sub_up(c1.hi, c1m)));
    double c2m = c2.mid(), c2e = max(fabs(sub_dn(c2.lo, c2m)), fabs(sub_up(c2.hi, c2m)));
    double s0m = s0.mid();
    TM2 r = TM2(s0m) + c1m * dx + c2m * dx2;
    double dx_abs = dx.abs_hi(), dx2_abs = dx2.abs_hi();
    double dx3 = mul_up(mul_up(dx_abs, dx_abs), dx_abs);
    double s_lo = sqrt_dn_upmode(xr.lo);
    double xl2 = mul_dn(xr.lo, xr.lo);
    double rem3 = div_up(mul_up(0.0625, dx3), mul_dn(xl2, s_lo));
    double ce = add_up(add_up(mul_up(c1e, dx_abs), mul_up(c2e, dx2_abs)), rem3);
    r.rem = r.rem + (s0 - Iv(s0m)) + Iv(-ce, ce);
    return r;
}

struct Poly17_2 { int D; CTM2 c[17]; };
inline CTM2 wind_ctm2_scale(const TM2& s, const CTM2& a) { return {s * a.re, s * a.im}; }
inline Poly17_2 wind_pmul(const Poly17_2& a, const Poly17_2& b) {
    Poly17_2 r; r.D = a.D + b.D;
    for (int i = 0; i <= 2 * a.D; ++i)
        for (int j = 0; j <= 2 * b.D; ++j)
            r.c[i + j] = r.c[i + j] + a.c[i] * b.c[j];
    return r;
}
inline Poly17_2 wind_padd(const Poly17_2& a, const Poly17_2& b) {
    Poly17_2 r; r.D = max(a.D, b.D);
    int oa = r.D - a.D, ob = r.D - b.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i + oa] = r.c[i + oa] + a.c[i];
    for (int i = 0; i <= 2 * b.D; ++i) r.c[i + ob] = r.c[i + ob] + b.c[i];
    return r;
}
inline Poly17_2 wind_psub(const Poly17_2& a, const Poly17_2& b) {
    Poly17_2 r; r.D = max(a.D, b.D);
    int oa = r.D - a.D, ob = r.D - b.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i + oa] = r.c[i + oa] + a.c[i];
    for (int i = 0; i <= 2 * b.D; ++i) r.c[i + ob] = r.c[i + ob] - b.c[i];
    return r;
}
inline Poly17_2 wind_pscale(const TM2& s, const Poly17_2& a) {
    Poly17_2 r; r.D = a.D;
    for (int i = 0; i <= 2 * a.D; ++i) r.c[i] = wind_ctm2_scale(s, a.c[i]);
    return r;
}

__attribute__((noinline)) Poly17_2 wind_assemble_H(const TM2& a1, const TM2& a2, const TM2& e1, const TM2& b1,
                                const TM2& e2, const TM2& b2,
                                const TM2& Px, const TM2& Py, const TM2& Qx, const TM2& Qy) {
    TM2 a22 = a2 * a2, E0t = -(e2 * e2), E02 = E0t * E0t, twoE0 = 2.0 * E0t;
    TM2 a2_e2 = a2 * e2, two_a22 = 2.0 * a22, a1_e1 = a1 * e1, a1_e1sq = a1_e1 * e1;
    TM2 a1_Px = a1 * Px, a1_b1_Py = a1 * (b1 * Py), a1_b2_Qx = a1 * (b2 * Qx), a1_b2_b1_Qy = a1 * (b2 * (b1 * Qy));
    TM2 b1_Py = b1 * Py, b1_Qy = b1 * Qy, c_Ds0 = a2_e2 - a1_e1 * Px, c_Dc0 = b2 * (a1_e1 * Qx);

    Poly17_2 At; At.D = 1;
    At.c[0] = CTM2(0.5 * b1_Py, -0.5 * Px);
    At.c[2] = CTM2(0.5 * b1_Py,  0.5 * Px);
    Poly17_2 Bt; Bt.D = 1;
    Bt.c[0] = CTM2(0.5 * (b2 * b1_Qy), -0.5 * (b2 * Qx));
    Bt.c[2] = CTM2(0.5 * (b2 * b1_Qy),  0.5 * (b2 * Qx));
    Poly17_2 C; C.D = 2;
    C.c[0] = CTM2(TM2(0.0),  0.25 * a1_e1sq);
    C.c[1] = wind_ctm2_scale(-a2_e2, At.c[0]) + CTM2(TM2(0.0), -0.5 * a1_e1);
    C.c[3] = wind_ctm2_scale(-a2_e2, At.c[2]) + CTM2(TM2(0.0),  0.5 * a1_e1);
    C.c[4] = CTM2(TM2(0.0), -0.25 * a1_e1sq);
    Poly17_2 Ds; Ds.D = 1;
    Ds.c[0] = CTM2(0.5 * a1_Px,  0.5 * a1_b1_Py);
    Ds.c[1] = CTM2(c_Ds0,        TM2(0.0));
    Ds.c[2] = CTM2(0.5 * a1_Px, -0.5 * a1_b1_Py);
    Poly17_2 Dc; Dc.D = 1;
    Dc.c[0] = CTM2(-0.5 * a1_b2_Qx, -0.5 * a1_b2_b1_Qy);
    Dc.c[1] = CTM2(c_Dc0,            TM2(0.0));
    Dc.c[2] = CTM2(-0.5 * a1_b2_Qx,  0.5 * a1_b2_b1_Qy);

    Poly17_2 At2 = wind_pmul(At, At), Bt2 = wind_pmul(Bt, Bt), C2 = wind_pmul(C, C);
    Poly17_2 KA = wind_psub(C2, wind_pscale(a22, At2)), KB = wind_psub(C2, wind_pscale(a22, Bt2));
    Poly17_2 term1 = wind_pscale(E02, wind_pmul(KA, KB));
    Poly17_2 term2 = wind_pscale(twoE0, wind_pmul(C, wind_padd(wind_pmul(wind_pmul(Bt, Dc), KB),
                                                               wind_pmul(wind_pmul(At, Ds), KA))));
    Poly17_2 term3 = wind_pmul(wind_padd(At2, Bt2),
                               wind_padd(wind_padd(wind_pmul(KB, wind_pmul(Dc, Dc)),
                                                   wind_pmul(KA, wind_pmul(Ds, Ds))),
                                         wind_pscale(two_a22, wind_pmul(wind_pmul(At, Bt), wind_pmul(Dc, Ds)))));
    return wind_padd(wind_psub(term1, term2), term3);
}

__attribute__((noinline)) int certify_winding_radius(const Poly17_2& H, double R, WindFailInfo* finfo = nullptr) {
    if (!(R > 0.0 && R < 1.0)) return -1;
    Iv Rk[17]; Rk[0] = Iv(1.0);
    Iv R_iv(R);
    for (int k = 1; k <= 16; ++k) Rk[k] = Rk[k - 1] * R_iv;

    double Rkm[17], Rke[17], hr[17], hi[17];
    double M3 = 0.0;
    for (int k = 0; k <= 16; ++k) {
        Rkm[k] = Rk[k].mid();
        Rke[k] = max(fabs(sub_dn(Rk[k].lo, Rkm[k])), fabs(sub_up(Rk[k].hi, Rkm[k])));
        hr[k] = H.c[k].re.abs_hi();
        hi[k] = H.c[k].im.abs_hi();
        if (k > 0) {
            double ca = sqrt_up(add_up(mul_up(hr[k], hr[k]), mul_up(hi[k], hi[k])));
            M3 = add_up(M3, mul_up((double)(k * k * k), mul_up(ca, Rk[k].hi)));
        }
    }

    TM2 Hre[17], Him[17];
    double Hra[17], Hia[17], Hq_r[17], Hq_i[17], Hlin_r[17], Hlin_i[17];
    Iv Hrem1_r[17], Hrem1_i[17];
    double sum_true_rem = 0.0;
    for (int k = 0; k <= 16; ++k) {
        Hre[k] = Rkm[k] * H.c[k].re;
        double er = mul_up(Rke[k], hr[k]);
        Hre[k].rem = Hre[k].rem + Iv(-er, er);
        Him[k] = Rkm[k] * H.c[k].im;
        double ei = mul_up(Rke[k], hi[k]);
        Him[k].rem = Him[k].rem + Iv(-ei, ei);
        Hra[k] = Hre[k].abs_hi();
        Hia[k] = Him[k].abs_hi();
        Hq_r[k] = add_up(Hre[k].quad_abs_up(), Hre[k].rem.abs_hi());
        Hq_i[k] = add_up(Him[k].quad_abs_up(), Him[k].rem.abs_hi());
        double lnr = 0.0, lni = 0.0;
        for (int a = 0; a < 6; ++a) { lnr = add_up(lnr, fabs(Hre[k].g[a])); lni = add_up(lni, fabs(Him[k].g[a])); }
        Hlin_r[k] = add_up(lnr, Hq_r[k]);
        Hlin_i[k] = add_up(lni, Hq_i[k]);
        Hrem1_r[k] = Hre[k].rem + Hre[k].quad_range();
        Hrem1_i[k] = Him[k].rem + Him[k].quad_range();
        sum_true_rem += hypot(Hre[k].rem.abs_hi(), Him[k].rem.abs_hi());
    }

    const WindTab* tabs[6] = {&WT16, &WT32, &WT64, &WT128, &WT256, &WT512};
    double ur[512], ui[512];
    int chosen_t = -1;

    fesetround(FE_TONEAREST);
    for (int ti = 0; ti < 6; ++ti) {
        const WindTab& WT = *tabs[ti];
        double rad3_approx = 0.16666666666666669 * M3 * WT.h3;
        bool pre_fail = false;
        double worst_ratio = 0.0, worst_sens[6]{};
        for (int m = 0; m < WT.M; ++m) {
            double sr = 0.0, si = 0.0, d1r = 0.0, d1i = 0.0, d2r = 0.0, d2i = 0.0;
            double gr[6]{}, gi[6]{};
            for (int k = 0; k <= 16; ++k) {
                double c = WT.cm[m][k], s = WT.sm[m][k];
                double hrk = Hre[k].c, hik = Him[k].c;
                sr += c * hrk - s * hik;
                si += c * hik + s * hrk;
                for (int a = 0; a < 6; ++a) {
                    gr[a] += c * Hre[k].g[a] - s * Him[k].g[a];
                    gi[a] += c * Him[k].g[a] + s * Hre[k].g[a];
                }
                if (k > 0) {
                    double kf = (double)k, k2f = (double)(k * k);
                    d1r += kf * (-s * hrk - c * hik);
                    d1i += kf * ( c * hrk - s * hik);
                    d2r += -k2f * (c * hrk - s * hik);
                    d2i += -k2f * (c * hik + s * hrk);
                }
            }
            double mag = hypot(sr, si);
            if (!(mag > 1e-30)) { pre_fail = true; worst_ratio = 1e9; break; }
            double urm = sr / mag, uim = si / mag;
            ur[m] = urm; ui[m] = uim;
            double lr = 0.0, gs[6];
            for (int a = 0; a < 6; ++a) { gs[a] = fabs(urm * gr[a] + uim * gi[a]); lr += gs[a]; }
            double d1u = fabs(urm * d1r + uim * d1i);
            double d2u = fabs(urm * d2r + uim * d2i);
            double rad_u = lr + 0.5 * sum_true_rem + d1u * WT.h_th + 0.5 * d2u * WT.h2 + rad3_approx;
            if (mag <= 1.01 * rad_u) {
                pre_fail = true;
                double r_m = rad_u / mag;
                if (r_m > worst_ratio) {
                    worst_ratio = r_m;
                    for (int a = 0; a < 6; ++a) worst_sens[a] = gs[a];
                    if (0.5 * sum_true_rem > 0.3 * lr) {
                        for (int a = 0; a < 6; ++a) {
                            double qa = 0.0; int qd = QIDX[a][a];
                            for (int k = 0; k <= 16; ++k) qa += fabs(Hre[k].q[qd]) + fabs(Him[k].q[qd]);
                            worst_sens[a] += 0.25 * qa;
                        }
                    }
                }
                if (ti < 5) break;
            }
        }
        if (!pre_fail) {
            bool dots_ok = true;
            for (int m = 0; m < WT.M; ++m) {
                int mn = (m + 1 == WT.M) ? 0 : (m + 1);
                if (!(ur[m] * ur[mn] + ui[m] * ui[mn] > 1e-4)) { dots_ok = false; break; }
            }
            if (dots_ok) { chosen_t = ti; break; }
        } else if (ti == 5 && finfo && worst_ratio < finfo->ratio) {
            finfo->ratio = worst_ratio;
            for (int a = 0; a < 6; ++a) finfo->sens[a] = worst_sens[a];
        }
    }
    fesetround(FE_UPWARD);
    if (chosen_t < 0) return -1;

    for (int ti = chosen_t; ti < 6; ++ti) {
        const WindTab& WT = *tabs[ti];
        if (ti > chosen_t) {
            fesetround(FE_TONEAREST);
            bool ok_u = true;
            for (int m = 0; m < WT.M; ++m) {
                double sr = 0.0, si = 0.0;
                for (int k = 0; k <= 16; ++k) {
                    sr += WT.cm[m][k] * Hre[k].c - WT.sm[m][k] * Him[k].c;
                    si += WT.cm[m][k] * Him[k].c + WT.sm[m][k] * Hre[k].c;
                }
                double mag = hypot(sr, si);
                if (!(mag > 1e-30)) { ok_u = false; break; }
                ur[m] = sr / mag; ui[m] = si / mag;
            }
            fesetround(FE_UPWARD);
            if (!ok_u) return -1;
        }
        double chosen_rad3 = mul_up(0.16666666666666669, mul_up(M3, WT.h3));

        bool dots_ok = true;
        for (int m = 0; m < WT.M; ++m) {
            int mn = (m + 1 == WT.M) ? 0 : (m + 1);
            double norm2_lo = add_dn(mul_dn(ur[m], ur[m]), mul_dn(ui[m], ui[m]));
            double dot_lo = add_dn(mul_dn(ur[m], ur[mn]), mul_dn(ui[m], ui[mn]));
            if (!(norm2_lo > 0.0 && dot_lo > 0.0)) { dots_ok = false; break; }
        }
        if (!dots_ok) continue;

        bool arc_ok = true, retry_finer = false;
        for (int m = 0; m < WT.M; ++m) {
            double urm = ur[m], uim = ui[m];
            double u_abs = sqrt_up(add_up(mul_up(urm, urm), mul_up(uim, uim)));
            double rad3_u = mul_up(u_abs, chosen_rad3);

            double clo = 0.0, glo[6]{}, ghi[6]{};
            Iv rem1(0.0);
            double d1lo = 0.0, d1hi = 0.0, d1e = 0.0;
            double d2lo = 0.0, d2hi = 0.0, d2e = 0.0;
            double Am[17], Bm[17], Ae[17], Be[17];

            for (int k = 0; k <= 16; ++k) {
                Iv ck(sub_dn(WT.cm[m][k], WT.ce[m][k]), add_up(WT.cm[m][k], WT.ce[m][k]));
                Iv sk(sub_dn(WT.sm[m][k], WT.se[m][k]), add_up(WT.sm[m][k], WT.se[m][k]));
                Iv Aiv = Iv(urm) * ck + Iv(uim) * sk;
                Iv Biv = Iv(uim) * ck - Iv(urm) * sk;
                double am = Aiv.mid(), bm = Biv.mid();
                double ae = max(fabs(sub_dn(Aiv.lo, am)), fabs(sub_up(Aiv.hi, am)));
                double be = max(fabs(sub_dn(Biv.lo, bm)), fabs(sub_up(Biv.hi, bm)));
                Am[k] = am; Bm[k] = bm; Ae[k] = ae; Be[k] = be;

                clo = add_dn(clo, add_dn(mul_dn(am, Hre[k].c), mul_dn(bm, Him[k].c)));
                for (int a = 0; a < 6; ++a) {
                    glo[a] = add_dn(glo[a], add_dn(mul_dn(am, Hre[k].g[a]), mul_dn(bm, Him[k].g[a])));
                    ghi[a] = add_up(ghi[a], add_up(mul_up(am, Hre[k].g[a]), mul_up(bm, Him[k].g[a])));
                }
                double e0 = add_up(mul_up(ae, Hra[k]), mul_up(be, Hia[k]));
                rem1 = rem1 + Iv(am) * Hrem1_r[k] + Iv(bm) * Hrem1_i[k] + Iv(-e0, e0);

                if (k > 0) {
                    double kf = (double)k, k2f = (double)(k * k);
                    Iv d1A = Iv(kf) * Biv, d1B = -(Iv(kf) * Aiv);
                    Iv p1 = d1A * Iv(Hre[k].c) + d1B * Iv(Him[k].c);
                    d1lo = add_dn(d1lo, p1.lo); d1hi = add_up(d1hi, p1.hi);
                    d1e = add_up(d1e, add_up(mul_up(d1A.abs_hi(), Hlin_r[k]), mul_up(d1B.abs_hi(), Hlin_i[k])));

                    Iv d2A = -(Iv(k2f) * Aiv), d2B = -(Iv(k2f) * Biv);
                    Iv p2 = d2A * Iv(Hre[k].c) + d2B * Iv(Him[k].c);
                    d2lo = add_dn(d2lo, p2.lo); d2hi = add_up(d2hi, p2.hi);
                    d2e = add_up(d2e, add_up(mul_up(d2A.abs_hi(), Hlin_r[k]), mul_up(d2B.abs_hi(), Hlin_i[k])));
                }
            }

            double lr = 0.0;
            double d1_abs = add_up(max(fabs(d1lo), fabs(d1hi)), d1e);
            double d2_abs = add_up(max(fabs(d2lo), fabs(d2hi)), d2e);
            for (int a = 0; a < 6; ++a) lr = add_up(lr, max(fabs(glo[a]), fabs(ghi[a])));
            double r_arc = add_up(add_up(mul_up(d1_abs, WT.h_th), mul_up(0.5, mul_up(d2_abs, WT.h2))), rad3_u);
            double tot = add_up(lr, r_arc);
            double g_lo = sub_dn(add_dn(clo, rem1.lo), tot);

            if (!(g_lo > 0.0)) {
                double qlo[21]{}, qhi[21]{};
                Iv rem2(0.0);
                for (int k = 0; k <= 16; ++k) {
                    double am = Am[k], bm = Bm[k];
                    for (int q = 0; q < 21; ++q) {
                        qlo[q] = add_dn(qlo[q], add_dn(mul_dn(am, Hre[k].q[q]), mul_dn(bm, Him[k].q[q])));
                        qhi[q] = add_up(qhi[q], add_up(mul_up(am, Hre[k].q[q]), mul_up(bm, Him[k].q[q])));
                    }
                    double e0 = add_up(mul_up(Ae[k], Hra[k]), mul_up(Be[k], Hia[k]));
                    rem2 = rem2 + Iv(am) * Hre[k].rem + Iv(bm) * Him[k].rem + Iv(-e0, e0);
                }
                double ql = 0.0;
                for (int q = 0; q < 21; ++q) {
                    if (QDIAG[q]) { if (qlo[q] < 0.0) ql = add_dn(ql, qlo[q]); }
                    else ql = sub_dn(ql, max(fabs(qlo[q]), fabs(qhi[q])));
                }
                double g_lo_no_arc = sub_dn(add_dn(add_dn(clo, ql), rem2.lo), lr);
                g_lo = sub_dn(g_lo_no_arc, r_arc);
                if (!(g_lo > 0.0)) {
                    arc_ok = false;
                    if (ti < 5 && g_lo_no_arc > 0.0) { retry_finer = true; break; }
                    if (finfo) {
                        double ratio = (clo > 1e-18) ? (sub_up(clo, g_lo) / clo) : 1e9;
                        if (ratio < finfo->ratio) {
                            finfo->ratio = ratio;
                            for (int a = 0; a < 6; ++a) finfo->sens[a] = max(fabs(glo[a]), fabs(ghi[a]));
                        }
                    }
                    return -1;
                }
            }
        }
        if (!arc_ok) { if (retry_finer) continue; return -1; }

        int w = 0;
        bool w_ok = true;
        for (int m = 0; m < WT.M; ++m) {
            int mn = (m + 1 == WT.M) ? 0 : (m + 1);
            double x0 = ur[m], y0 = ui[m], x1 = ur[mn], y1 = ui[mn];
            if (y0 <= 0.0 && y1 > 0.0) {
                double det_lo = sub_dn(mul_dn(x0, y1), mul_up(y0, x1));
                double det_hi = sub_up(mul_up(x0, y1), mul_dn(y0, x1));
                if (det_lo > 0.0) ++w;
                else if (!(det_hi < 0.0)) { w_ok = false; break; }
            } else if (y0 > 0.0 && y1 <= 0.0) {
                double det_lo = sub_dn(mul_dn(x0, y1), mul_up(y0, x1));
                double det_hi = sub_up(mul_up(x0, y1), mul_dn(y0, x1));
                if (det_hi < 0.0) --w;
                else if (!(det_lo > 0.0)) { w_ok = false; break; }
            }
        }
        if (w_ok) return w;
    }
    return -1;
}

// ============================================================================
// 4. Top-Level Chart II & Chart I Winding Entries: Dual6 (~20 us) -> TM1 (~200 us) -> TM2 fallback
// ============================================================================
inline bool try_certify_winding_c2(const Iv box[6], WindFailInfo* finfo = nullptr) {
    if (!(box[0].lo > 0.0 && box[1].lo >= 0.0 && box[1].hi < 0.999 && box[2].lo > 0.0 && box[2].hi < 0.9999)) return false;

    bool can_z2 = (box[1].lo > 0.0);
    // Precompute Dual6 geometry once in FE_TONEAREST, then restore FE_UPWARD immediately
    D6 a1_d, a2_d, e1_d, b1_d, e2_d, b2_d, Px_d, Py_d, Qx_d, Qy_d;
    bool prefer_z2 = false;
    {
        fesetround(FE_TONEAREST);
        D6 nu(0.5 * (box[0].lo + box[0].hi)); nu.g[0] = 0.5 * (box[0].hi - box[0].lo);
        D6 s2(0.5 * (box[1].lo + box[1].hi)); s2.g[1] = 0.5 * (box[1].hi - box[1].lo);
        e1_d = D6(0.5 * (box[2].lo + box[2].hi)); e1_d.g[2] = 0.5 * (box[2].hi - box[2].lo);
        double am = 0.5 * (box[3].lo + box[3].hi), ah = 0.5 * (box[3].hi - box[3].lo);
        double bm = 0.5 * (box[5].lo + box[5].hi), bh = 0.5 * (box[5].hi - box[5].lo);
        D6 ca(cos(am)); ca.g[3] = -sin(am) * ah;
        D6 sa(sin(am)); sa.g[3] =  cos(am) * ah;
        D6 cI(0.5 * (box[4].lo + box[4].hi)); cI.g[4] = 0.5 * (box[4].hi - box[4].lo);
        D6 cb(cos(bm)); cb.g[5] = -sin(bm) * bh;
        D6 sb(sin(bm)); sb.g[5] =  cos(bm) * bh;
        D6 hp = 0.5 * (D6(1.0) + cI), hm = 0.5 * (D6(1.0) - cI);
        Px_d = hp * ca + hm * cb; Py_d = hp * sa + hm * sb;
        Qx_d = hm * sb - hp * sa; Qy_d = hp * ca - hm * cb;
        D6 s2sq = s2 * s2;
        e2_d = D6(1.0) - s2sq;
        if (!(e2_d.c > 0.0)) { fesetround(FE_UPWARD); return false; }
        D6 om_e1sq = D6(1.0) - e1_d * e1_d;
        b1_d = d6_sqrt(om_e1sq); b2_d = s2 * d6_sqrt(D6(2.0) - s2sq);
        a1_d = D6(1.0) + e2_d; a2_d = nu * om_e1sq;
        prefer_z2 = can_z2 && (e2_d.c > 1.15 * e1_d.c);
        fesetround(FE_UPWARD);
    }

    const bool dirs[2] = { prefer_z2, !prefer_z2 };
    const int ndirs = can_z2 ? 2 : 1;
    WindPreResult pres[2];
    bool rem_killed[2] = { false, false };

    // Lazy TM1 geometry (built at most once if Stage 1 accepts at least one direction)
    bool tm1_built = false, tm1_ok = false, tm1_z2_ok = false;
    TM1 a1_1, a2_1, e1_1, b1_1, e2_1, b2_1, Px_1, Py_1, Qx_1, Qy_1;
    auto ensure_tm1 = [&]() {
        if (tm1_built) return;
        tm1_built = true;
        bool ok = true;
        TM1 nu = iv_to_tm1(box[0], 0), s2 = iv_to_tm1(box[1], 1);
        e1_1 = iv_to_tm1(box[2], 2);
        double am = box[3].mid(), ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
        TM1 ca = cos_tm1(am, ah, 3), sa = sin_tm1(am, ah, 3);
        TM1 cI = iv_to_tm1(box[4], 4);
        double bm = box[5].mid(), bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
        TM1 cb = cos_tm1(bm, bh, 5), sb = sin_tm1(bm, bh, 5);
        TM1 hp = 0.5 * (TM1(1.0) + cI), hm = 0.5 * (TM1(1.0) - cI);
        Px_1 = hp * ca + hm * cb; Py_1 = hp * sa + hm * sb;
        Qx_1 = hm * sb - hp * sa; Qy_1 = hp * ca - hm * cb;
        TM1 s2sq = s2 * s2;
        e2_1 = TM1(1.0) - s2sq;
        Iv e2_r = e2_1.range();
        if (!(e2_r.lo > 0.0)) return;
        TM1 om_e1sq = TM1(1.0) - e1_1 * e1_1;
        b1_1 = wind_sqrt_tm1(om_e1sq, ok);
        b2_1 = s2 * wind_sqrt_tm1(TM1(2.0) - s2sq, ok);
        a1_1 = TM1(1.0) + e2_1; a2_1 = nu * om_e1sq;
        tm1_z2_ok = can_z2 && (e2_r.hi < 1.0);
        tm1_ok = ok && (a1_1.range().lo > 0.0) && (a2_1.range().lo > 0.0);
    };

    // Stage 1 -> Stage 2 (TM1) per direction: fall back to the other direction if TM1 fails!
    for (int di = 0; di < ndirs; ++di) {
        const bool sw = dirs[di];
        fesetround(FE_TONEAREST);
        if (sw) wind_scan_fast_dir(a2_d, a1_d, e2_d, b2_d, e1_d, b1_d, Px_d, Qx_d, Py_d, Qy_d, true, pres[di]);
        else    wind_scan_fast_dir(a1_d, a2_d, e1_d, b1_d, e2_d, b2_d, Px_d, Py_d, Qx_d, Qy_d, false, pres[di]);
        fesetround(FE_UPWARD);

        if (pres[di].nR == 0 || pres[di].pred_ratio >= 0.98) {
            if (finfo && pres[di].pred_ratio < finfo->ratio) {
                finfo->ratio = pres[di].pred_ratio;
                for (int a = 0; a < 6; ++a) finfo->sens[a] = pres[di].sens[a];
            }
            continue;
        }
        ensure_tm1();
        if (!tm1_ok || (sw && !tm1_z2_ok)) continue;
        Poly17_1 H1 = sw
            ? wind_assemble_H_tm1(a2_1, a1_1, e2_1, b2_1, e1_1, b1_1, Px_1, Qx_1, Py_1, Qy_1)
            : wind_assemble_H_tm1(a1_1, a2_1, e1_1, b1_1, e2_1, b2_1, Px_1, Py_1, Qx_1, Qy_1);
        for (int i = 0; i < pres[di].nR; ++i) {
            bool rk = false;
            if (certify_winding_radius_tm1(H1, pres[di].R_best[i], finfo, rk) >= 2) return true;
            if (rk) rem_killed[di] = true;
        }
    }

    // Stage 3: Rigorous FE_UPWARD TM2 fallback ONLY for direction(s) where TM1 remainder blocked pass!
    bool need_tm2 = false;
    for (int di = 0; di < ndirs; ++di)
        if (rem_killed[di] && pres[di].pred_ratio <= 0.95) need_tm2 = true;
    if (!need_tm2) return false;
    {
        bool ok = true;
        TM2 nu = wind_iv_to_tm2(box[0], 0), s2 = wind_iv_to_tm2(box[1], 1), e1 = wind_iv_to_tm2(box[2], 2);
        double am = box[3].mid(), ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
        TM2 ca = wind_cos_tm2(am, ah, 3), sa = wind_sin_tm2(am, ah, 3);
        TM2 cI = wind_iv_to_tm2(box[4], 4);
        double bm = box[5].mid(), bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
        TM2 cb = wind_cos_tm2(bm, bh, 5), sb = wind_sin_tm2(bm, bh, 5);
        TM2 hp = 0.5 * (TM2(1.0) + cI), hm = 0.5 * (TM2(1.0) - cI);
        TM2 Px = hp * ca + hm * cb, Py = hp * sa + hm * sb;
        TM2 Qx = hm * sb - hp * sa, Qy = hp * ca - hm * cb;
        TM2 s2sq = s2 * s2, e2 = TM2(1.0) - s2sq;
        Iv e2_r = e2.range();
        if (e2_r.lo <= 0.0) return false;
        TM2 om_e1sq = TM2(1.0) - e1 * e1;
        TM2 b1 = wind_sqrt_tm2(om_e1sq, ok);
        TM2 b2 = s2 * wind_sqrt_tm2(TM2(2.0) - s2sq, ok);
        TM2 a1 = TM2(1.0) + e2, a2 = nu * om_e1sq;
        if (!ok || a1.range().lo <= 0.0 || a2.range().lo <= 0.0) return false;
        bool tm2_z2_ok = can_z2 && (e2_r.hi < 1.0);
        for (int di = 0; di < ndirs; ++di) {
            if (!rem_killed[di] || pres[di].pred_ratio > 0.95) continue;
            const bool sw = dirs[di];
            if (sw && !tm2_z2_ok) continue;
            Poly17_2 H2 = sw
                ? wind_assemble_H(a2, a1, e2, b2, e1, b1, Px, Qx, Py, Qy)
                : wind_assemble_H(a1, a2, e1, b1, e2, b2, Px, Py, Qx, Qy);
            for (int i = 0; i < pres[di].nR; ++i)
                if (certify_winding_radius(H2, pres[di].R_best[i], finfo) >= 2) return true;
        }
    }
    return false;
}

inline bool try_certify_winding_c1(const Iv box[6], WindFailInfo* finfo = nullptr) {
    if (!(box[0].lo >= 0.0 && box[1].lo > 0.0 && box[2].lo > 0.0 && box[2].hi < 0.9999)) return false;

    bool can_z2 = (box[0].lo > 0.0);
    // Precompute Dual6 geometry once in FE_TONEAREST, then restore FE_UPWARD immediately
    D6 a1_d, a2_d, e1_d, b1_d, e2_d, b2_d, Px_d, Py_d, Qx_d, Qy_d;
    bool prefer_z2 = false;
    {
        fesetround(FE_TONEAREST);
        D6 d (0.5 * (box[0].lo + box[0].hi)); d.g[0]  = 0.5 * (box[0].hi - box[0].lo);
        D6 mu(0.5 * (box[1].lo + box[1].hi)); mu.g[1] = 0.5 * (box[1].hi - box[1].lo);
        e1_d = D6(0.5 * (box[2].lo + box[2].hi)); e1_d.g[2] = 0.5 * (box[2].hi - box[2].lo);
        double am = 0.5 * (box[3].lo + box[3].hi), ah = 0.5 * (box[3].hi - box[3].lo);
        double bm = 0.5 * (box[5].lo + box[5].hi), bh = 0.5 * (box[5].hi - box[5].lo);
        D6 ca(cos(am)); ca.g[3] = -sin(am) * ah;
        D6 sa(sin(am)); sa.g[3] =  cos(am) * ah;
        D6 cI(0.5 * (box[4].lo + box[4].hi)); cI.g[4] = 0.5 * (box[4].hi - box[4].lo);
        D6 cb(cos(bm)); cb.g[5] = -sin(bm) * bh;
        D6 sb(sin(bm)); sb.g[5] =  cos(bm) * bh;
        D6 hp = 0.5 * (D6(1.0) + cI), hm = 0.5 * (D6(1.0) - cI);
        Px_d = hp * ca + hm * cb; Py_d = hp * sa + hm * sb;
        Qx_d = hm * sb - hp * sa; Qy_d = hp * ca - hm * cb;
        D6 mud2 = mu * (d * d), c2m = D6(2.0) - mud2;
        e2_d = D6(1.0) - mud2;
        if (!(e2_d.c > 0.0)) { fesetround(FE_UPWARD); return false; }
        D6 om_e1sq = D6(1.0) - e1_d * e1_d;
        b1_d = d6_sqrt(om_e1sq); b2_d = d * d6_sqrt(mu * c2m);
        a1_d = mu * c2m; a2_d = om_e1sq;
        prefer_z2 = can_z2 && (e2_d.c > 1.15 * e1_d.c);
        fesetround(FE_UPWARD);
    }

    const bool dirs[2] = { prefer_z2, !prefer_z2 };
    const int ndirs = can_z2 ? 2 : 1;
    WindPreResult pres[2];
    bool rem_killed[2] = { false, false };

    // Lazy TM1 geometry (built at most once if Stage 1 accepts at least one direction)
    bool tm1_built = false, tm1_ok = false, tm1_z2_ok = false;
    TM1 a1_1, a2_1, e1_1, b1_1, e2_1, b2_1, Px_1, Py_1, Qx_1, Qy_1;
    auto ensure_tm1 = [&]() {
        if (tm1_built) return;
        tm1_built = true;
        bool ok = true;
        TM1 d = iv_to_tm1(box[0], 0), mu = iv_to_tm1(box[1], 1);
        e1_1 = iv_to_tm1(box[2], 2);
        double am = box[3].mid(), ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
        TM1 ca = cos_tm1(am, ah, 3), sa = sin_tm1(am, ah, 3);
        TM1 cI = iv_to_tm1(box[4], 4);
        double bm = box[5].mid(), bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
        TM1 cb = cos_tm1(bm, bh, 5), sb = sin_tm1(bm, bh, 5);
        TM1 hp = 0.5 * (TM1(1.0) + cI), hm = 0.5 * (TM1(1.0) - cI);
        Px_1 = hp * ca + hm * cb; Py_1 = hp * sa + hm * sb;
        Qx_1 = hm * sb - hp * sa; Qy_1 = hp * ca - hm * cb;
        TM1 mud2 = mu * (d * d), c2m = TM1(2.0) - mud2;
        e2_1 = TM1(1.0) - mud2;
        Iv e2_r = e2_1.range();
        if (!(e2_r.lo > 0.0)) return;
        TM1 om_e1sq = TM1(1.0) - e1_1 * e1_1;
        b1_1 = wind_sqrt_tm1(om_e1sq, ok);
        b2_1 = d * wind_sqrt_tm1(mu * c2m, ok);
        a1_1 = mu * c2m; a2_1 = om_e1sq;
        tm1_z2_ok = can_z2 && (e2_r.hi < 1.0);
        tm1_ok = ok && (a1_1.range().lo > 0.0) && (a2_1.range().lo > 0.0);
    };

    // Stage 1 -> Stage 2 (TM1) per direction: fall back to the other direction if TM1 fails!
    for (int di = 0; di < ndirs; ++di) {
        const bool sw = dirs[di];
        fesetround(FE_TONEAREST);
        if (sw) wind_scan_fast_dir(a2_d, a1_d, e2_d, b2_d, e1_d, b1_d, Px_d, Qx_d, Py_d, Qy_d, true, pres[di]);
        else    wind_scan_fast_dir(a1_d, a2_d, e1_d, b1_d, e2_d, b2_d, Px_d, Py_d, Qx_d, Qy_d, false, pres[di]);
        fesetround(FE_UPWARD);

        if (pres[di].nR == 0 || pres[di].pred_ratio >= 0.98) {
            if (finfo && pres[di].pred_ratio < finfo->ratio) {
                finfo->ratio = pres[di].pred_ratio;
                for (int a = 0; a < 6; ++a) finfo->sens[a] = pres[di].sens[a];
            }
            continue;
        }
        ensure_tm1();
        if (!tm1_ok || (sw && !tm1_z2_ok)) continue;
        Poly17_1 H1 = sw
            ? wind_assemble_H_tm1(a2_1, a1_1, e2_1, b2_1, e1_1, b1_1, Px_1, Qx_1, Py_1, Qy_1)
            : wind_assemble_H_tm1(a1_1, a2_1, e1_1, b1_1, e2_1, b2_1, Px_1, Py_1, Qx_1, Qy_1);
        for (int i = 0; i < pres[di].nR; ++i) {
            bool rk = false;
            if (certify_winding_radius_tm1(H1, pres[di].R_best[i], finfo, rk) >= 2) return true;
            if (rk) rem_killed[di] = true;
        }
    }

    // Stage 3: Rigorous FE_UPWARD TM2 fallback ONLY for direction(s) where TM1 remainder blocked pass!
    bool need_tm2 = false;
    for (int di = 0; di < ndirs; ++di)
        if (rem_killed[di] && pres[di].pred_ratio <= 0.95) need_tm2 = true;
    if (!need_tm2) return false;
    {
        bool ok = true;
        TM2 d = wind_iv_to_tm2(box[0], 0), mu = wind_iv_to_tm2(box[1], 1), e1 = wind_iv_to_tm2(box[2], 2);
        double am = box[3].mid(), ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
        TM2 ca = wind_cos_tm2(am, ah, 3), sa = wind_sin_tm2(am, ah, 3);
        TM2 cI = wind_iv_to_tm2(box[4], 4);
        double bm = box[5].mid(), bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
        TM2 cb = wind_cos_tm2(bm, bh, 5), sb = wind_sin_tm2(bm, bh, 5);
        TM2 hp = 0.5 * (TM2(1.0) + cI), hm = 0.5 * (TM2(1.0) - cI);
        TM2 Px = hp * ca + hm * cb, Py = hp * sa + hm * sb;
        TM2 Qx = hm * sb - hp * sa, Qy = hp * ca - hm * cb;
        TM2 mud2 = mu * (d * d), c2m = TM2(2.0) - mud2, e2 = TM2(1.0) - mud2;
        Iv e2_r = e2.range();
        if (e2_r.lo <= 0.0) return false;
        TM2 om_e1sq = TM2(1.0) - e1 * e1;
        TM2 b1 = wind_sqrt_tm2(om_e1sq, ok);
        TM2 b2 = d * wind_sqrt_tm2(mu * c2m, ok);
        TM2 a1 = mu * c2m, a2 = om_e1sq;
        if (!ok || a1.range().lo <= 0.0 || a2.range().lo <= 0.0) return false;
        bool tm2_z2_ok = can_z2 && (e2_r.hi < 1.0);
        for (int di = 0; di < ndirs; ++di) {
            if (!rem_killed[di] || pres[di].pred_ratio > 0.95) continue;
            const bool sw = dirs[di];
            if (sw && !tm2_z2_ok) continue;
            Poly17_2 H2 = sw
                ? wind_assemble_H(a2, a1, e2, b2, e1, b1, Px, Qx, Py, Qy)
                : wind_assemble_H(a1, a2, e1, b1, e2, b2, Px, Py, Qx, Qy);
            for (int i = 0; i < pres[di].nR; ++i)
                if (certify_winding_radius(H2, pres[di].R_best[i], finfo) >= 2) return true;
        }
    }
    return false;
}
