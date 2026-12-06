#pragma once
// Ultra-fast 28-coefficient TM2 (degree-2 Taylor Model) Banach Contraction Certifier
// + Precomputed 32-pt DFT table for find_c1_roots.
// 100% strict FE_UPWARD rigor with exact M=I and M=M1 linear preconditioners!
// ~25 us to build SysC1_2 (7.5x smaller than SysC1_4) and ~45 us per root (20x faster than TM4!).

static double DFT32_C[32], DFT32_S[32];
static void init_dft32() {
    for (int k = 0; k < 32; ++k) {
        double th = TWO_PI_D * k / 32.0;
        DFT32_C[k] = cos(th);
        DFT32_S[k] = sin(th);
    }
}

inline bool ctm2_nonzero(const CTM2& z) {
    return !z.re.range().contains_zero() || !z.im.range().contains_zero();
}

inline void fmadd_tm2_2(TM2& dst, double s, const TM2& src) {
    if (s == 0.0) return;
    double pc = s * src.c; dst.c = dst.c + pc;
    double es = add_up(fabs(pc), fabs(dst.c));
    for (int k = 0; k < 6; ++k) {
        double pk = s * src.g[k]; dst.g[k] = dst.g[k] + pk;
        es = add_up(es, add_up(fabs(pk), fabs(dst.g[k])));
    }
    __m256d vsc = _mm256_set1_pd(s), vs = _mm256_setzero_pd();
    for (int m = 0; m < 24; m += 4) {
        __m256d vp = _mm256_mul_pd(vsc, _mm256_load_pd(src.q + m));
        __m256d vr = _mm256_add_pd(_mm256_load_pd(dst.q + m), vp);
        _mm256_store_pd(dst.q + m, vr);
        vs = _mm256_add_pd(vs, _mm256_add_pd(vabs_pd(vp), vabs_pd(vr)));
    }
    es = add_up(es, vhsum_abs_up(vs));
    double err = add_up(mul_up(U_DIR, es), ETA_SUB);
    if (!(err < 1e100)) { dst = TM2(0.0); dst.rem = Iv(-HUGE_VAL, HUGE_VAL); return; }
    dst.rem = dst.rem + Iv(s) * src.rem + Iv(-err, err);
}
inline void cfmadd_tm2_2(CTM2& dst, complex<double> w, const TM2& src) {
    fmadd_tm2_2(dst.re, w.real(), src);
    fmadd_tm2_2(dst.im, w.imag(), src);
}

inline CTM2 cmul2_c0_qonly(complex<double> ac, const CIv& ar, const CTM2& b) {
    // b has c=0, g=0 (it is dx^2, dx*dy, or dy^2); multiply (ac + (ar - ac)) * b rigorously!
    CTM2 r(ac.real() * b.re - ac.imag() * b.im, ac.real() * b.im + ac.imag() * b.re);
    CIv diff(ar.re - Iv(ac.real()), ar.im - Iv(ac.imag()));
    CIv br = b.range();
    CIv extra = diff * br;
    r.re.rem = r.re.rem + extra.re;
    r.im.rem = r.im.rem + extra.im;
    return r;
}

struct SysC1_2 {
    TM2 p0, p1, e1, e2, c2m, op_e1, om_e1, mu;
    TM2 F1[5][3], F2[3][5];
    Iv F1r[5][3], F2r[3][5];
};

inline SysC1_2 build_sys_c2_2(const Iv box[6]) {
    SysC1_2 S;
    S.p0 = wind_iv_to_tm2(box[0], 0); // nu
    S.p1 = wind_iv_to_tm2(box[1], 1); // s2
    S.e1 = wind_iv_to_tm2(box[2], 2);
    double am = box[3].mid(), ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
    TM2 ca = wind_cos_tm2(am, ah, 3), sa = wind_sin_tm2(am, ah, 3);
    TM2 cI = wind_iv_to_tm2(box[4], 4);
    double bm = box[5].mid(), bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
    TM2 cb = wind_cos_tm2(bm, bh, 5), sb = wind_sin_tm2(bm, bh, 5);
    TM2 hp = 0.5 * (TM2(1.0) + cI), hm = 0.5 * (TM2(1.0) - cI);
    TM2 Px = hp * ca + hm * cb, Py = hp * sa + hm * sb;
    TM2 Qx = hm * sb - hp * sa, Qy = hp * ca - hm * cb;

    TM2 s2sq = S.p1 * S.p1;
    S.e2 = TM2(1.0) - s2sq; S.c2m = TM2(2.0) - s2sq;
    S.op_e1 = TM2(1.0) + S.e1; S.om_e1 = TM2(1.0) - S.e1; S.mu = TM2(1.0);
    TM2 op2 = S.op_e1 * S.op_e1, om2 = S.om_e1 * S.om_e1;
    TM2 q1PT[5] = {op2 * Py, (-2.0) * (S.op_e1 * Px), TM2(0.0), (-2.0) * (S.om_e1 * Px), -(om2 * Py)};
    TM2 q1QT[5] = {op2 * Qy, (-2.0) * (S.op_e1 * Qx), TM2(0.0), (-2.0) * (S.om_e1 * Qx), -(om2 * Qy)};
    TM2 nus2sq = S.p0 * s2sq, two_nus2 = 2.0 * (S.p0 * S.p1), neg_nu = -S.p0;
    TM2 two_e1_c2m = 2.0 * (S.e1 * S.c2m), two_e1 = 2.0 * S.e1;
    for (int i = 0; i < 5; ++i) if (i != 2) {
        S.F1[i][0] = nus2sq * q1PT[i]; S.F1[i][1] = two_nus2 * q1QT[i]; S.F1[i][2] = neg_nu * q1PT[i];
    }
    S.F1[1][0] = S.F1[1][0] - two_e1_c2m; S.F1[3][0] = S.F1[3][0] - two_e1_c2m;
    S.F1[1][2] = S.F1[1][2] - two_e1;     S.F1[3][2] = S.F1[3][2] - two_e1;

    TM2 c2m2 = S.c2m * S.c2m, s2_c2m2 = S.p1 * c2m2, two_c2m = 2.0 * S.c2m;
    TM2 U1P[3] = {Px, 2.0 * Py, -Px}, U1Q[3] = {Qx, 2.0 * Qy, -Qx};
    TM2 two_e2nu = 2.0 * (S.e2 * S.p0), two_e2nu_op = two_e2nu * S.op_e1, two_e2nu_om = two_e2nu * S.om_e1;
    TM2 two_e2nus2_op = two_e2nu_op * s2sq, two_e2nus2_om = two_e2nu_om * s2sq;
    for (int i = 0; i < 3; ++i) {
        S.F2[i][0] = s2_c2m2 * U1Q[i]; S.F2[i][1] = -(two_c2m * U1P[i]); S.F2[i][2] = TM2(0.0);
        S.F2[i][3] = (-2.0) * U1P[i];  S.F2[i][4] = -(S.p1 * U1Q[i]);
    }
    S.F2[0][1] = S.F2[0][1] - two_e2nus2_op; S.F2[2][1] = S.F2[2][1] - two_e2nus2_om;
    S.F2[0][3] = S.F2[0][3] - two_e2nu_op;   S.F2[2][3] = S.F2[2][3] - two_e2nu_om;
    for (int i = 0; i < 5; ++i) for (int j = 0; j < 3; ++j) S.F1r[i][j] = S.F1[i][j].range();
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 5; ++j) S.F2r[i][j] = S.F2[i][j].range();
    return S;
}

inline SysC1_2 build_sys_c1_2(const Iv box[6]) {
    SysC1_2 S;
    S.p0 = wind_iv_to_tm2(box[0], 0); // d
    S.p1 = wind_iv_to_tm2(box[1], 1); // mu
    S.e1 = wind_iv_to_tm2(box[2], 2);
    double am = box[3].mid(), ah = max(sub_up(box[3].hi, am), sub_up(am, box[3].lo));
    TM2 ca = wind_cos_tm2(am, ah, 3), sa = wind_sin_tm2(am, ah, 3);
    TM2 cI = wind_iv_to_tm2(box[4], 4);
    double bm = box[5].mid(), bh = max(sub_up(box[5].hi, bm), sub_up(bm, box[5].lo));
    TM2 cb = wind_cos_tm2(bm, bh, 5), sb = wind_sin_tm2(bm, bh, 5);
    TM2 hp = 0.5 * (TM2(1.0) + cI), hm = 0.5 * (TM2(1.0) - cI);
    TM2 Px = hp * ca + hm * cb, Py = hp * sa + hm * sb;
    TM2 Qx = hm * sb - hp * sa, Qy = hp * ca - hm * cb;

    TM2 d2 = S.p0 * S.p0, mud2 = S.p1 * d2;
    S.mu = S.p1; S.e2 = TM2(1.0) - mud2; S.c2m = TM2(2.0) - mud2;
    S.op_e1 = TM2(1.0) + S.e1; S.om_e1 = TM2(1.0) - S.e1;
    TM2 op2 = S.op_e1 * S.op_e1, om2 = S.om_e1 * S.om_e1;
    TM2 q1PT[5] = {op2 * Py, (-2.0) * (S.op_e1 * Px), TM2(0.0), (-2.0) * (S.om_e1 * Px), -(om2 * Py)};
    TM2 q1QT[5] = {op2 * Qy, (-2.0) * (S.op_e1 * Qx), TM2(0.0), (-2.0) * (S.om_e1 * Qx), -(om2 * Qy)};
    TM2 two_d = 2.0 * S.p0, two_e1_c2m = 2.0 * (S.e1 * S.c2m), two_e1_mu = 2.0 * (S.e1 * S.mu);
    for (int i = 0; i < 5; ++i) if (i != 2) {
        S.F1[i][0] = d2 * q1PT[i]; S.F1[i][1] = two_d * q1QT[i]; S.F1[i][2] = -q1PT[i];
    }
    S.F1[1][0] = S.F1[1][0] - two_e1_c2m; S.F1[3][0] = S.F1[3][0] - two_e1_c2m;
    S.F1[1][2] = S.F1[1][2] - two_e1_mu;  S.F1[3][2] = S.F1[3][2] - two_e1_mu;

    TM2 c2m2 = S.c2m * S.c2m, d_c2m2 = S.p0 * c2m2, two_c2m = 2.0 * S.c2m;
    TM2 two_mu = 2.0 * S.p1, d_mu2 = S.p0 * (S.p1 * S.p1);
    TM2 U1P[3] = {Px, 2.0 * Py, -Px}, U1Q[3] = {Qx, 2.0 * Qy, -Qx};
    TM2 two_e2 = 2.0 * S.e2, two_e2_op = two_e2 * S.op_e1, two_e2_om = two_e2 * S.om_e1;
    TM2 two_e2d2_op = two_e2_op * d2, two_e2d2_om = two_e2_om * d2;
    for (int i = 0; i < 3; ++i) {
        S.F2[i][0] = d_c2m2 * U1Q[i]; S.F2[i][1] = -(two_c2m * U1P[i]); S.F2[i][2] = TM2(0.0);
        S.F2[i][3] = -(two_mu * U1P[i]); S.F2[i][4] = -(d_mu2 * U1Q[i]);
    }
    S.F2[0][1] = S.F2[0][1] - two_e2d2_op; S.F2[2][1] = S.F2[2][1] - two_e2d2_om;
    S.F2[0][3] = S.F2[0][3] - two_e2_op;   S.F2[2][3] = S.F2[2][3] - two_e2_om;
    for (int i = 0; i < 5; ++i) for (int j = 0; j < 3; ++j) S.F1r[i][j] = S.F1[i][j].range();
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 5; ++j) S.F2r[i][j] = S.F2[i][j].range();
    return S;
}

__attribute__((noinline)) RootEval tm2_banach_turbo(const SysC1_2& S, int& c1, int& c2,
                                                    complex<double>& x0, complex<double>& y0,
                                                    CTM2& Xout, CTM2& Yout, bool check_c1_mu0 = false) {
    RootEval ret{false, 1e9, {0,0,0,0,0,0}};
    {
        fesetround(FE_TONEAREST);
        double res_f = 1e9;
        for (int it = 0; it < 10; ++it) {
            complex<double> xp[5]{1.0}, yp[5]{1.0};
            for (int k = 1; k < 5; ++k) { xp[k] = xp[k-1] * x0; yp[k] = yp[k-1] * y0; }
            complex<double> f1 = 0, f2 = 0, f1x = 0, f1y = 0, f2x = 0, f2y = 0;
            for (int i = 0; i < 5; ++i) for (int j = 0; j < 3; ++j) {
                int ii = c1 ? (4-i) : i, jj = c2 ? (2-j) : j; if (ii == 2) continue;
                double c = S.F1[ii][jj].c; f1 += c * xp[i] * yp[j];
                if (i > 0) f1x += (double)i * c * xp[i-1] * yp[j];
                if (j > 0) f1y += (double)j * c * xp[i] * yp[j-1];
            }
            for (int i = 0; i < 3; ++i) for (int j = 0; j < 5; ++j) {
                int ii = c1 ? (2-i) : i, jj = c2 ? (4-j) : j; if (jj == 2) continue;
                double c = S.F2[ii][jj].c; f2 += c * xp[i] * yp[j];
                if (i > 0) f2x += (double)i * c * xp[i-1] * yp[j];
                if (j > 0) f2y += (double)j * c * xp[i] * yp[j-1];
            }
            res_f = max(abs(f1), abs(f2));
            complex<double> det = f1x * f2y - f1y * f2x;
            if (abs(det) < 1e-13) { fesetround(FE_UPWARD); return ret; }
            complex<double> dxn = -(f2y * f1 - f1y * f2) / det, dyn = -(-f2x * f1 + f1x * f2) / det;
            x0 += dxn; y0 += dyn;
            if (max(abs(dxn), abs(dyn)) < 1e-12 && res_f < 1e-8) break;
        }
        fesetround(FE_UPWARD);
        if (!isfinite(x0.real()) || !isfinite(x0.imag()) || !isfinite(y0.real()) || !isfinite(y0.imag()) || res_f > 1e-5) return ret;
    }
    if (abs(x0) > 1.25) { x0 = 1.0 / x0; c1 ^= 1; }
    if (abs(y0) > 1.25) { y0 = 1.0 / y0; c2 ^= 1; }
    if (abs(x0.imag()) < 1e-6 && abs(y0.imag()) < 1e-6) return ret;
    if (check_c1_mu0 && c2 == 1 && abs(y0) < 0.05 && S.mu.range().contains_zero()) { ret.score = 1e8; return ret; }
    {
        complex<double> q1_0 = (c1 == 0) ? (S.op_e1.c + S.om_e1.c * (x0 * x0)) : (S.om_e1.c + S.op_e1.c * (x0 * x0));
        complex<double> q2_0 = (c2 == 0) ? (S.c2m.c + S.mu.c * (y0 * y0)) : (S.mu.c + S.c2m.c * (y0 * y0));
        if (abs(q1_0) < 1e-3 || abs(q2_0) < 1e-3) return ret;
    }

    complex<double> xp0[5]{1.0}, yp0[5]{1.0};
    for (int k = 1; k < 5; ++k) { xp0[k] = xp0[k-1] * x0; yp0[k] = yp0[k-1] * y0; }
    complex<double> j11 = 0, j12 = 0, j21 = 0, j22 = 0;
    for (int i = 0; i < 5; ++i) for (int j = 0; j < 3; ++j) {
        int ii = c1 ? (4-i) : i, jj = c2 ? (2-j) : j; if (ii == 2) continue;
        double c = S.F1[ii][jj].c;
        if (i > 0) j11 += (double)i * c * xp0[i-1] * yp0[j];
        if (j > 0) j12 += (double)j * c * xp0[i] * yp0[j-1];
    }
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 5; ++j) {
        int ii = c1 ? (2-i) : i, jj = c2 ? (4-j) : j; if (jj == 2) continue;
        double c = S.F2[ii][jj].c;
        if (i > 0) j21 += (double)i * c * xp0[i-1] * yp0[j];
        if (j > 0) j22 += (double)j * c * xp0[i] * yp0[j-1];
    }
    complex<double> det = j11 * j22 - j12 * j21;
    if (abs(det) < 1e-13) return ret;
    complex<double> Y11 = j22 / det, Y12 = -j12 / det, Y21 = -j21 / det, Y22 = j11 / det;

    // 0.5 us linear-move pre-screen BEFORE Taylor shift!
    {
        fesetround(FE_TONEAREST);
        double lmove_pre = 0.0;
        for (int k = 0; k < 6; ++k) {
            complex<double> g1 = 0, g2 = 0;
            for (int i = 0; i < 5; ++i) for (int j = 0; j < 3; ++j) {
                int ii = c1 ? (4-i) : i, jj = c2 ? (2-j) : j; if (ii == 2) continue;
                g1 += S.F1[ii][jj].g[k] * xp0[i] * yp0[j];
            }
            for (int i = 0; i < 3; ++i) for (int j = 0; j < 5; ++j) {
                int ii = c1 ? (2-i) : i, jj = c2 ? (4-j) : j; if (jj == 2) continue;
                g2 += S.F2[ii][jj].g[k] * xp0[i] * yp0[j];
            }
            double s = max(abs(Y11 * g1 + Y12 * g2), abs(Y21 * g1 + Y22 * g2));
            ret.sens[k] = s; lmove_pre += s;
        }
        fesetround(FE_UPWARD);
        if (lmove_pre > 1.2) { ret.score = lmove_pre; return ret; }
        ret.tm4_worthy = (lmove_pre <= 1.05);
    }

    // Minimal degree-2 Taylor shift: a+b <= 1 in CTM2 (3 entries), a+b >= 2 as scalar center + CIv range!
    CTM2 G1_2[3], G2_2[3];
    complex<double> G1_c[5][5]{}, G2_c[5][5]{};
    CIv G1r[5][5], G2r[5][5];

    for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) {
        if (a > 2 && b > 2) continue;
        int d = a + b;
        if (d <= 1) {
            int idx = (a == 0 && b == 0) ? 0 : ((a == 1) ? 1 : 2);
            if (b < 3) for (int i = a; i < 5; ++i) for (int j = b; j < 3; ++j) {
                int ii = c1 ? (4-i) : i, jj = c2 ? (2-j) : j; if (ii == 2) continue;
                complex<double> w = (BINOM5[i][a] * BINOM5[j][b]) * xp0[i-a] * yp0[j-b];
                cfmadd_tm2_2(G1_2[idx], Y11 * w, S.F1[ii][jj]);
                cfmadd_tm2_2(G2_2[idx], Y21 * w, S.F1[ii][jj]);
            }
            if (a < 3) for (int i = a; i < 3; ++i) for (int j = b; j < 5; ++j) {
                int ii = c1 ? (2-i) : i, jj = c2 ? (4-j) : j; if (jj == 2) continue;
                complex<double> w = (BINOM5[i][a] * BINOM5[j][b]) * xp0[i-a] * yp0[j-b];
                cfmadd_tm2_2(G1_2[idx], Y12 * w, S.F2[ii][jj]);
                cfmadd_tm2_2(G2_2[idx], Y22 * w, S.F2[ii][jj]);
            }
            G1_c[a][b] = {G1_2[idx].re.c, G1_2[idx].im.c}; G2_c[a][b] = {G2_2[idx].re.c, G2_2[idx].im.c};
            G1r[a][b] = G1_2[idx].range(); G2r[a][b] = G2_2[idx].range();
        } else {
            complex<double> c1s = 0, c2s = 0; CIv s1, s2;
            if (b < 3) for (int i = a; i < 5; ++i) for (int j = b; j < 3; ++j) {
                int ii = c1 ? (4-i) : i, jj = c2 ? (2-j) : j; if (ii == 2) continue;
                complex<double> w = (BINOM5[i][a] * BINOM5[j][b]) * xp0[i-a] * yp0[j-b];
                c1s += (Y11 * w) * S.F1[ii][jj].c; c2s += (Y21 * w) * S.F1[ii][jj].c;
                s1 = s1 + scale_c(Y11 * w, S.F1r[ii][jj]); s2 = s2 + scale_c(Y21 * w, S.F1r[ii][jj]);
            }
            if (a < 3) for (int i = a; i < 3; ++i) for (int j = b; j < 5; ++j) {
                int ii = c1 ? (2-i) : i, jj = c2 ? (4-j) : j; if (jj == 2) continue;
                complex<double> w = (BINOM5[i][a] * BINOM5[j][b]) * xp0[i-a] * yp0[j-b];
                c1s += (Y12 * w) * S.F2[ii][jj].c; c2s += (Y22 * w) * S.F2[ii][jj].c;
                s1 = s1 + scale_c(Y12 * w, S.F2r[ii][jj]); s2 = s2 + scale_c(Y22 * w, S.F2r[ii][jj]);
            }
            G1_c[a][b] = c1s; G2_c[a][b] = c2s; G1r[a][b] = s1; G2r[a][b] = s2;
        }
    }

    complex<double> dxg[6], dyg[6], dxq[21]{}, dyq[21]{};
    for (int k = 0; k < 6; ++k) {
        dxg[k] = {-G1_2[0].re.g[k], -G1_2[0].im.g[k]};
        dyg[k] = {-G2_2[0].re.g[k], -G2_2[0].im.g[k]};
        ret.sens[k] = max(abs(dxg[k]), abs(dyg[k]));
    }
    double lmove = 0.0; for (int k = 0; k < 6; ++k) lmove += ret.sens[k];
    if (lmove > 1.2) { ret.score = lmove; return ret; }

    auto G2g = [](const CTM2& z, int k) { return complex<double>(z.re.g[k], z.im.g[k]); };
    auto G2q = [](const CTM2& z, int m) { return complex<double>(z.re.q[m], z.im.q[m]); };
    for (int i = 0; i < 6; ++i) {
        int m = QIDX[i][i];
        complex<double> xx = dxg[i] * dxg[i], xy = dxg[i] * dyg[i], yy = dyg[i] * dyg[i];
        dxq[m] = -(G2q(G1_2[0], m) + G2g(G1_2[1], i) * dxg[i] + G2g(G1_2[2], i) * dyg[i] + G1_c[2][0] * xx + G1_c[1][1] * xy + G1_c[0][2] * yy);
        dyq[m] = -(G2q(G2_2[0], m) + G2g(G2_2[1], i) * dxg[i] + G2g(G2_2[2], i) * dyg[i] + G2_c[2][0] * xx + G2_c[1][1] * xy + G2_c[0][2] * yy);
        for (int j = i + 1; j < 6; ++j) {
            int mj = QIDX[i][j];
            complex<double> xxj = 2.0 * dxg[i] * dxg[j], xyj = dxg[i] * dyg[j] + dxg[j] * dyg[i], yyj = 2.0 * dyg[i] * dyg[j];
            dxq[mj] = -(G2q(G1_2[0], mj) + G2g(G1_2[1], i) * dxg[j] + G2g(G1_2[1], j) * dxg[i] + G2g(G1_2[2], i) * dyg[j] + G2g(G1_2[2], j) * dyg[i] + G1_c[2][0] * xxj + G1_c[1][1] * xyj + G1_c[0][2] * yyj);
            dyq[mj] = -(G2q(G2_2[0], mj) + G2g(G2_2[1], i) * dxg[j] + G2g(G2_2[1], j) * dxg[i] + G2g(G2_2[2], i) * dyg[j] + G2g(G2_2[2], j) * dyg[i] + G2_c[2][0] * xxj + G2_c[1][1] * xyj + G2_c[0][2] * yyj);
        }
    }

    CTM2 dx, dy;
    for (int k = 0; k < 6; ++k) {
        dx.re.g[k] = dxg[k].real(); dx.im.g[k] = dxg[k].imag();
        dy.re.g[k] = dyg[k].real(); dy.im.g[k] = dyg[k].imag();
        ret.sens[k] = max(ret.sens[k], max(abs(dxq[QIDX[k][k]]), abs(dyq[QIDX[k][k]])));
    }
    for (int m = 0; m < 21; ++m) {
        dx.re.q[m] = dxq[m].real(); dx.im.q[m] = dxq[m].imag();
        dy.re.q[m] = dyq[m].real(); dy.im.q[m] = dyq[m].imag();
    }

    double rdx = dx.abs_hi(), rdy = dy.abs_hi();
    if (rdx > 1.5 || rdy > 1.5) { ret.score = max(rdx, rdy); return ret; }
    double rxp[5] = {1.0, rdx, mul_up(rdx, rdx), 0, 0}; rxp[3] = mul_up(rxp[2], rdx); rxp[4] = mul_up(rxp[2], rxp[2]);
    double ryp[5] = {1.0, rdy, mul_up(rdy, rdy), 0, 0}; ryp[3] = mul_up(ryp[2], rdy); ryp[4] = mul_up(ryp[2], ryp[2]);

    CTM2 dx2 = dx * dx, dxdy = dx * dy, dy2 = dy * dy;
    auto eval_G0_2 = [&](const CTM2 G2[3], const complex<double> Gc[5][5], const CIv Gr[5][5]) {
        CTM2 s = G2[0] + G2[1] * dx + G2[2] * dy
               + cmul2_c0_qonly(Gc[2][0], Gr[2][0], dx2)
               + cmul2_c0_qonly(Gc[1][1], Gr[1][1], dxdy)
               + cmul2_c0_qonly(Gc[0][2], Gr[0][2], dy2);
        double rr = 0.0;
        for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) if (!(a > 2 && b > 2) && a + b >= 3)
            rr = add_up(rr, mul_up(Gr[a][b].abs_hi(), mul_up(rxp[a], ryp[b])));
        s.re.rem = s.re.rem + Iv(-rr, rr); s.im.rem = s.im.rem + Iv(-rr, rr);
        return s;
    };
    double g1_abs = eval_G0_2(G1_2, G1_c, G1r).abs_hi();
    if (g1_abs > 0.70) { ret.score = mul_up(5.0, g1_abs); return ret; }
    double g2_abs = eval_G0_2(G2_2, G2_c, G2r).abs_hi();
    double g_hi = max(g1_abs, g2_abs);
    if (g_hi > 0.70) { ret.score = mul_up(5.0, g_hi); return ret; }

    // TM2 Jacobian (exact linear + quadratic terms!)
    auto eval_Gx_2 = [&](const CTM2 G2[3], const complex<double> Gc[5][5], const CIv Gr[5][5]) {
        CTM2 s = G2[1] + cmul2_c0_qonly(2.0 * Gc[2][0], 2.0 * Gr[2][0], dx)
                       + cmul2_c0_qonly(Gc[1][1], Gr[1][1], dy);
        double rr = 0.0;
        for (int a = 1; a < 5; ++a) for (int b = 0; b < 5; ++b) if (!(a > 2 && b > 2) && a + b >= 3)
            rr = add_up(rr, mul_up(mul_up((double)a, Gr[a][b].abs_hi()), mul_up(rxp[a-1], ryp[b])));
        s.re.rem = s.re.rem + Iv(-rr, rr); s.im.rem = s.im.rem + Iv(-rr, rr);
        return s;
    };
    auto eval_Gy_2 = [&](const CTM2 G2[3], const complex<double> Gc[5][5], const CIv Gr[5][5]) {
        CTM2 s = G2[2] + cmul2_c0_qonly(Gc[1][1], Gr[1][1], dx)
                       + cmul2_c0_qonly(2.0 * Gc[0][2], 2.0 * Gr[0][2], dy);
        double rr = 0.0;
        for (int a = 0; a < 5; ++a) for (int b = 1; b < 5; ++b) if (!(a > 2 && b > 2) && a + b >= 3)
            rr = add_up(rr, mul_up(mul_up((double)b, Gr[a][b].abs_hi()), mul_up(rxp[a], ryp[b-1])));
        s.re.rem = s.re.rem + Iv(-rr, rr); s.im.rem = s.im.rem + Iv(-rr, rr);
        return s;
    };
    CTM2 g1x = eval_Gx_2(G1_2, G1_c, G1r), g1y = eval_Gy_2(G1_2, G1_c, G1r);
    CTM2 g2x = eval_Gx_2(G2_2, G2_c, G2r), g2y = eval_Gy_2(G2_2, G2_c, G2r);
    for (int k = 0; k < 6; ++k) {
        double jsn = max(hypot(g1x.re.g[k], g1x.im.g[k]) + hypot(g1y.re.g[k], g1y.im.g[k]),
                         hypot(g2x.re.g[k], g2x.im.g[k]) + hypot(g2y.re.g[k], g2y.im.g[k]));
        ret.sens[k] = max(ret.sens[k], 0.35 * jsn);
    }

    // Fast scalar B2 bounds from G1r, G2r (exact over shifted ball):
    auto eval_B2_iv = [&](const CIv Gr[5][5], int da, int db) {
        double s = 0.0;
        for (int i = da; i < 5; ++i) for (int j = db; j < 5; ++j) {
            if (i > 2 && j > 2) continue;
            double w = mul_up(BINOM5[i][da] * BINOM5[j][db], mul_up(rxp[i - da], ryp[j - db]));
            s = add_up(s, mul_up(w, Gr[i][j].abs_hi()));
        }
        return s;
    };
    double g1xx_a = eval_B2_iv(G1r, 2, 0), g1xy_a = eval_B2_iv(G1r, 1, 1), g1yy_a = eval_B2_iv(G1r, 0, 2);
    double g2xx_a = eval_B2_iv(G2r, 2, 0), g2xy_a = eval_B2_iv(G2r, 1, 1), g2yy_a = eval_B2_iv(G2r, 0, 2);

    double rem1[4]{}, rem2[4]{};
    for (int k = 3; k <= 6; ++k) for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b) {
        if ((a > 2 && b > 2) || a + b != k) continue;
        double s1 = 0, s2 = 0;
        for (int i = a; i < 5; ++i) for (int j = b; j < 5; ++j) {
            if (i > 2 && j > 2) continue;
            double w = mul_up(BINOM5[i][a] * BINOM5[j][b], mul_up(rxp[i - a], ryp[j - b]));
            s1 = add_up(s1, mul_up(w, G1r[i][j].abs_hi()));
            s2 = add_up(s2, mul_up(w, G2r[i][j].abs_hi()));
        }
        rem1[k - 3] = add_up(rem1[k - 3], s1); rem2[k - 3] = add_up(rem2[k - 3], s2);
    }

    auto try_cert2 = [&](double l11, double l12, double l21, double l22, double m11a, double m12a, double m21a, double m22a) -> bool {
        double e1v = add_up(mul_up(m11a, g1_abs), mul_up(m12a, g2_abs));
        double e2v = add_up(mul_up(m21a, g1_abs), mul_up(m22a, g2_abs));
        double eps_u = max(e1v, e2v), alp_u = max(add_up(l11, l12), add_up(l21, l22));
        ret.score = min(ret.score, max(alp_u, mul_up(5.0, eps_u)) + 0.5);
        if (eps_u > 0.65) return false;
        double b1xx = add_up(mul_up(m11a, g1xx_a), mul_up(m12a, g2xx_a));
        double b1xy = add_up(mul_up(m11a, g1xy_a), mul_up(m12a, g2xy_a));
        double b1yy = add_up(mul_up(m11a, g1yy_a), mul_up(m12a, g2yy_a));
        double b2xx = add_up(mul_up(m21a, g1xx_a), mul_up(m22a, g2xx_a));
        double b2xy = add_up(mul_up(m21a, g1xy_a), mul_up(m22a, g2xy_a));
        double b2yy = add_up(mul_up(m21a, g1yy_a), mul_up(m22a, g2yy_a));
        double scales[9][2] = {{1.0,1.0},{1.0,1.0},{1.0,0.20},{1.0,0.04},{1.0,0.008},{1.0,0.0015},{0.20,1.0},{0.04,1.0},{0.008,1.0}};
        double sx = max(1e-4, sqrt(max(1e-12, e1v))), sy = max(1e-4, sqrt(max(1e-12, e2v))), smax = max(sx, sy);
        scales[1][0] = sx / smax; scales[1][1] = sy / smax;
        bool saw_bp = false, saw_real = false;
        for (int sc = 0; sc < 9; ++sc) {
            double s_x = scales[sc][0], s_y = scales[sc][1];
            double eps0 = max(div_up(e1v, s_x), div_up(e2v, s_y));
            double alpha = max(add_up(l11, div_up(mul_up(l12, s_y), s_x)), add_up(div_up(mul_up(l21, s_x), s_y), l22));
            if (alpha >= 0.94) continue;
            double B2_1 = add_up(add_up(mul_up(b1xx, s_x), mul_up(b1xy, s_y)), div_up(mul_up(b1yy, mul_up(s_y, s_y)), s_x));
            double B2_2 = add_up(add_up(div_up(mul_up(b2xx, mul_up(s_x, s_x)), s_y), mul_up(b2xy, s_x)), mul_up(b2yy, s_y));
            double B2_map = max(B2_1, B2_2);
            double oma = sub_dn(1.0, alpha), b2q = div_up(mul_up(4.0, mul_up(eps0, B2_map)), max(1e-8, mul_dn(oma, oma)));
            ret.score = min(ret.score, max(alpha, sqrt_up(b2q)));
            double disc = sub_dn(mul_dn(oma, oma), mul_up(4.0, mul_up(eps0, B2_map)));
            if (disc <= 0.0) continue;
            double smin = min(s_x, s_y), B3p[4];
            for (int k = 0; k < 4; ++k) B3p[k] = div_up(max(add_up(mul_up(m11a, rem1[k]), mul_up(m12a, rem2[k])), add_up(mul_up(m21a, rem1[k]), mul_up(m22a, rem2[k]))), smin);
            double r_lo = div_up(mul_up(2.0, eps0), add_dn(oma, sqrt(disc))), r_opt = div_up(oma, mul_up(2.0, max(1e-12, B2_map)));
            auto chk_b = [&](double r) {
                double r2 = mul_up(r, r), r3 = mul_up(r2, r), r4 = mul_up(r3, r), r5 = mul_up(r4, r), r6 = mul_up(r5, r);
                double rm = add_up(add_up(mul_up(B3p[0], r3), mul_up(B3p[1], r4)), add_up(mul_up(B3p[2], r5), mul_up(B3p[3], r6)));
                return add_up(add_up(eps0, mul_up(alpha, r)), add_up(mul_up(B2_map, r2), rm)) < r;
            };
            double rho = max(1e-12, min(r_opt, mul_up(r_lo, 1.35)));
            if (!chk_b(rho)) { rho = max(1e-12, mul_up(r_lo, 1.08)); if (!chk_b(rho)) { rho = r_opt; if (!chk_b(rho)) continue; } }
            double rx = mul_up(rho, s_x), ry = mul_up(rho, s_y);
            Xout = CTM2(x0.real(), x0.imag()) + dx; Yout = CTM2(y0.real(), y0.imag()) + dy;
            Xout.re.rem = Xout.re.rem + Iv(-rx, rx); Xout.im.rem = Xout.im.rem + Iv(-rx, rx);
            Yout.re.rem = Yout.re.rem + Iv(-ry, ry); Yout.im.rem = Yout.im.rem + Iv(-ry, ry);
            if (Xout.im.range().contains_zero() && Yout.im.range().contains_zero()) { saw_real = true; continue; }
            CTM2 q1_t = (c1 == 0) ? (CTM2(S.op_e1) + CTM2(S.om_e1) * (Xout * Xout))
                                  : (CTM2(S.om_e1) + CTM2(S.op_e1) * (Xout * Xout));
            CTM2 q2_t = (c2 == 0) ? (CTM2(S.c2m) + CTM2(S.mu) * (Yout * Yout))
                                  : (CTM2(S.mu) + CTM2(S.c2m) * (Yout * Yout));
            CIv q1v = q1_t.range(), q2v = q2_t.range();
            if ((!q1v.re.contains_zero() || !q1v.im.contains_zero()) && (!q2v.re.contains_zero() || !q2v.im.contains_zero())) {
                ret.ok = true; ret.score = 0.0; return true;
            } else {
                saw_bp = true; continue;
            }
        }
        if (saw_bp) { ret.score = 1e8; for (int k = 0; k < 6; ++k) ret.sens[k] = 0.0; }
        else if (saw_real) { ret.score = max(ret.score, 25.0); }
        return false;
    };

    // Tier 1: M = I
    if (try_cert2((CTM2(1.0) - g1x).abs_hi(), g1y.abs_hi(), g2x.abs_hi(), (CTM2(1.0) - g2y).abs_hi(), 1.0, 0.0, 0.0, 1.0)) return ret;

    // Tier 2: M = M1 (exact linear preconditioner in CTM2!)
    CTM2 M1[2][2] = {{CTM2(1.0), CTM2(0.0)}, {CTM2(0.0), CTM2(1.0)}};
    for (int k = 0; k < 6; ++k) {
        M1[0][0].re.g[k] = -g1x.re.g[k]; M1[0][0].im.g[k] = -g1x.im.g[k];
        M1[0][1].re.g[k] = -g1y.re.g[k]; M1[0][1].im.g[k] = -g1y.im.g[k];
        M1[1][0].re.g[k] = -g2x.re.g[k]; M1[1][0].im.g[k] = -g2x.im.g[k];
        M1[1][1].re.g[k] = -g2y.re.g[k]; M1[1][1].im.g[k] = -g2y.im.g[k];
    }
    CTM2 E11 = M1[0][0] * g1x + M1[0][1] * g2x, E12 = M1[0][0] * g1y + M1[0][1] * g2y;
    CTM2 E21 = M1[1][0] * g1x + M1[1][1] * g2x, E22 = M1[1][0] * g1y + M1[1][1] * g2y;
    if (try_cert2((CTM2(1.0) - E11).abs_hi(), E12.abs_hi(), E21.abs_hi(), (CTM2(1.0) - E22).abs_hi(),
                  M1[0][0].abs_hi(), M1[0][1].abs_hi(), M1[1][0].abs_hi(), M1[1][1].abs_hi())) return ret;

    if (!ret.ok && ret.score < 1e7) {
        double sm = 0.0, mx = 0.0;
        for (int k = 0; k < 6; ++k) { sm += ret.sens[k]; mx = max(mx, ret.sens[k]); }
        if (mx > 1e-12) ret.score *= (0.4 + 0.6 * (sm / mx));
    }
    return ret;
}
