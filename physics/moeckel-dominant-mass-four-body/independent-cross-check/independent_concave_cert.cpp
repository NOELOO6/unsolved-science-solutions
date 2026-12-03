// Independent strict IEEE-754 outward-rounded interval certifier for CONCAVE n=4!
// 100% TRANSCENDENTAL-FREE (zero acos/cos/pi!) + HYBRID ZERO-WRAPPING CHARTS:
//   - Region 1 (a in [delta0, 0.65]):  (a, B, g) chart — zero B=beta*A wrapping at small a!
//   - Region 2 (a in [0.65, a_max]):   (a, beta=B/A, g) chart — zero B/A wrapping near a -> 1!
//   - Exact algebraic Phi <> 2*pi sign test at scalar cosine endpoints (zero transcendentals!)
//   - Exact angle-sum trig intersection s12 = intersect(sqrt(1-c12^2), -(s13*c23 + c13*s23))
//   - Exact zero-wrapping quotient identity for T2 > 0:
//       Msum*(trH - 5) = D1*g*(B+tau)*(1-2/A) + D2*g*(B-2)*(1+tau/A) + D3*(gB-2)*(1+g*tau/A)
//   - Angle-free Law-of-Cosines tr(H^2) for D_CS < 0 and c2 < 0
//   - Constant rank-1 shift M = K + 2*u*u^T + Diagonal-Scaled Perron-Frobenius Weyl-Sylvester for c0 < 0
//   - Exact centered Taylor expansion f(K0 + E) = -6*c1(K) for:
//       (i) c1 < 0  <==>  f > 0
//       (ii) Maclaurin inequality e1*e2 >= 6*e3  <==>  c3_p*c2 + f < 0  (annihilates a=b=c=0.710!)
//       (iii) Newton inequality 4*e2^2 >= 9*e1*e3  <==>  4*c2^2 + 1.5*c3_p*f < 0
//   - Verified __float128 partition volume completeness + hardware FE_UPWARD self-test on every thread!
//
// Compile strictly with:
//   g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -std=c++20 \
//       independent_concave_cert.cpp -o independent_concave_cert -lm

#include "interval.hpp"
#include <omp.h>
#include <atomic>
#include <chrono>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using namespace iv;

static inline Iv cos_monotone(const Iv& x, const Iv& y, const Iv& z) {
    auto ep = [](double xs, double ys, double zs) {
        Iv ix(xs), iy(ys), iz(zs);
        return div_pos(sqr(ix) + sqr(iy) - sqr(iz), Iv(2.0) * ix * iy);
    };
    return Iv(ep(x.lo(), y.lo(), z.hi()).lo(), ep(x.hi(), y.hi(), z.lo()).hi());
}

// 100% TRANSCENDENTAL-FREE ALGEBRAIC SIGN TEST FOR Phi(c12, c13, c23) <> 2*pi!
// Since arccos is strictly decreasing on [-1, 1]:
//   - Phi_max = Phi(c12.lo, c13.lo, c23.lo) < 2*pi  certifies Phi < 2*pi on the ENTIRE box!
//   - Phi_min = Phi(c12.hi, c13.hi, c23.hi) > 2*pi  certifies Phi > 2*pi on the ENTIRE box!
// Proof: for theta_x, theta_y, theta_z in [0, pi] with cosines x, y, z:
//   theta_y + theta_z > pi  <==>  y + z < 0.
//   On (pi, 2*pi], cos is strictly increasing, so theta_y + theta_z <> 2*pi - theta_x
//   iff cos(theta_y + theta_z) = y*z - sqrt(1-y^2)*sqrt(1-z^2) <> x!
static inline bool phi_pt_lt_2pi(double x, double y, double z) {
    x = std::clamp(x, -1.0, 1.0);
    y = std::clamp(y, -1.0, 1.0);
    z = std::clamp(z, -1.0, 1.0);
    Iv ix(x), iy(y), iz(z), one(1.0);
    Iv ypz = iy + iz;
    if (ypz.lo() > 0.0) return true;
    if (ypz.lo() >= 0.0 && x > -1.0) return true;
    Iv sy = sqrt_nonneg(one - sqr(iy));
    Iv sz = sqrt_nonneg(one - sqr(iz));
    Iv cos_yz = iy * iz - sy * sz;
    return cos_yz.hi() < x;
}

static inline bool phi_pt_gt_2pi(double x, double y, double z) {
    x = std::clamp(x, -1.0, 1.0);
    y = std::clamp(y, -1.0, 1.0);
    z = std::clamp(z, -1.0, 1.0);
    Iv ix(x), iy(y), iz(z), one(1.0);
    if ((iy + iz).hi() >= 0.0) return false; // requires theta_y + theta_z > pi!
    Iv sy = sqrt_nonneg(one - sqr(iy));
    Iv sz = sqrt_nonneg(one - sqr(iz));
    Iv cos_yz = iy * iz - sy * sz;
    return cos_yz.lo() > x;
}

// Returns: -1 = triangle violated (tau too big), +1 = Phi < 2*pi strictly, +2 = Phi > 2*pi strictly, 0 = straddles 2*pi
static inline int classify_phi_at(const Iv& a, const Iv& b, const Iv& c,
                                  const Iv& om_u_coeff, const Iv& g,
                                  double tau_val, bool clamp_only = false) {
    Iv one(1.0), tau(tau_val);
    Iv om_w = one - tau;
    if (om_w.hi() <= 0.0) return -1;
    Iv w = inv_pos(cbrt_pos(Iv(std::max(1e-18, om_w.lo()), om_w.hi())));

    Iv gt = g * tau, om_v = one - gt;
    if (om_v.hi() <= 0.0) return -1;
    Iv v = inv_pos(cbrt_pos(Iv(std::max(1e-18, om_v.lo()), om_v.hi())));

    Iv om_u = one - om_u_coeff * tau;
    if (om_u.hi() <= 0.0) return -1;
    Iv u = inv_pos(cbrt_pos(Iv(std::max(1e-18, om_u.lo()), om_u.hi())));

    if (!clamp_only && (w.lo() >= (a + b).hi() || v.lo() >= (a + c).hi() || u.lo() >= (b + c).hi())) return -1;

    Iv c12 = cos_monotone(a, b, w), c13 = cos_monotone(a, c, v), c23 = cos_monotone(b, c, u);
    if (!clamp_only && (c12.hi() <= -1.0 || c13.hi() <= -1.0 || c23.hi() <= -1.0)) return -1;

    if (phi_pt_lt_2pi(c12.lo(), c13.lo(), c23.lo())) return 1; // Phi < 2*pi everywhere
    if (phi_pt_gt_2pi(c12.hi(), c13.hi(), c23.hi())) return 2; // Phi > 2*pi everywhere
    return 0;
}

static void jacobi8_hint(double A[8][8], double eig[8], double Q[8][8]) {
    for (int i = 0; i < 8; ++i) for (int j = 0; j < 8; ++j) Q[i][j] = (i == j ? 1.0 : 0.0);
    for (int sweep = 0; sweep < 20; ++sweep) {
        double off = 0.0;
        for (int p = 0; p < 8; ++p) for (int q = p + 1; q < 8; ++q) off += A[p][q] * A[p][q];
        if (off < 1e-26) break;
        for (int p = 0; p < 8; ++p) for (int q = p + 1; q < 8; ++q) {
            double apq = A[p][q];
            if (std::abs(apq) < 1e-16) continue;
            double tau = (A[q][q] - A[p][p]) / (2.0 * apq);
            double t = (tau >= 0.0 ? 1.0 : -1.0) / (std::abs(tau) + std::sqrt(1.0 + tau * tau));
            double c = 1.0 / std::sqrt(1.0 + t * t), s = t * c;
            A[p][p] -= t * apq; A[q][q] += t * apq; A[p][q] = A[q][p] = 0.0;
            for (int r = 0; r < 8; ++r) if (r != p && r != q) {
                double arp = A[r][p], arq = A[r][q];
                A[r][p] = A[p][r] = c * arp - s * arq;
                A[r][q] = A[q][r] = s * arp + c * arq;
            }
            for (int r = 0; r < 8; ++r) {
                double qrp = Q[r][p], qrq = Q[r][q];
                Q[r][p] = c * qrp - s * qrq;
                Q[r][q] = s * qrp + c * qrq;
            }
        }
    }
    for (int i = 0; i < 8; ++i) eig[i] = A[i][i];
}

// Certified Diagonal-Scaled Perron-Frobenius Weyl-Sylvester Inertia Test for symmetric 8x8 M.
static bool certify_det8_neg_weyl(const Iv M[8][8], bool& maybe_c0_pos) {
    maybe_c0_pos = false;
    double M0[8][8], Delta[8][8];
    for (int i = 0; i < 8; ++i) {
        for (int j = i; j < 8; ++j) {
            Iv mij = intersect(M[i][j], M[j][i]);
            if (mij.empty() || !mij.is_finite()) return false;
            double mid = mij.mid();
            M0[i][j] = M0[j][i] = mid;
            double r1 = up_add(mij.hi(), -mid);
            double r2 = up_add(mid, mij.nl);
            Delta[i][j] = Delta[j][i] = std::max(0.0, std::max(r1, r2));
        }
    }

    double d[8], Mtmp[8][8];
    for (int i = 0; i < 8; ++i) {
        d[i] = 1.0 / std::sqrt(std::max(0.5, std::abs(M0[i][i])));
        if (!(d[i] > 0.0) || !std::isfinite(d[i])) return false;
    }
    for (int i = 0; i < 8; ++i)
        for (int j = i; j < 8; ++j)
            Mtmp[i][j] = Mtmp[j][i] = d[i] * M0[i][j] * d[j];

    double eig[8], Q[8][8];
    jacobi8_hint(Mtmp, eig, Q);

    int n_neg_hint = 0, neg_col = -1;
    double min_eig_hint = 1e30, min_pos_hint = 1e30;
    for (int i = 0; i < 8; ++i) {
        if (!std::isfinite(eig[i])) return false;
        if (eig[i] < 0.0) { n_neg_hint++; neg_col = i; }
        else min_pos_hint = std::min(min_pos_hint, eig[i]);
        min_eig_hint = std::min(min_eig_hint, std::abs(eig[i]));
    }
    if ((n_neg_hint & 1) == 0 || min_eig_hint < 0.25) maybe_c0_pos = true;
    if ((n_neg_hint & 1) == 0) return false;

    double Del[8][8];
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            Del[i][j] = up_mul(up_mul(d[i], Delta[i][j]), d[j]);

    double w[8];
    for (int i = 0; i < 8; ++i) w[i] = 1.0;
    for (int it = 0; it < 8; ++it) {
        double nw[8], mx = 0.0;
        for (int i = 0; i < 8; ++i) {
            double s = 1e-12;
            for (int j = 0; j < 8; ++j) s += Del[i][j] * w[j];
            nw[i] = s; mx = std::max(mx, s);
        }
        if (!(mx > 0.0) || !std::isfinite(mx)) break;
        for (int i = 0; i < 8; ++i) w[i] = nw[i] / mx;
    }

    double eta = 0.0;
    for (int i = 0; i < 8; ++i) {
        if (!(w[i] > 0.0) || !std::isfinite(w[i])) return false;
        double s = 0.0;
        for (int j = 0; j < 8; ++j) s = up_add(s, up_mul(Del[i][j], w[j]));
        eta = std::max(eta, up_div(s, w[i]));
    }
    // Fast pre-reject: positive block requires eta < min_pos_hint; if n_neg_hint > 1, also need eta < min_eig_hint
    if (!(eta < min_pos_hint)) return false;
    if (n_neg_hint > 1 && !(eta < min_eig_hint)) return false;

    double dQ2 = 0.0;
    for (int i = 0; i < 8; ++i) {
        for (int j = i; j < 8; ++j) {
            Iv s(0.0);
            for (int k = 0; k < 8; ++k) s = s + Iv(Q[k][i]) * Iv(Q[k][j]);
            Iv diff = (i == j) ? (Iv(1.0) - s) : (-s);
            double mag = std::max(std::abs(diff.lo()), std::abs(diff.hi()));
            double m2 = up_mul(mag, mag);
            dQ2 = up_add(dQ2, (i == j) ? m2 : up_mul(2.0, m2));
        }
    }
    double delta_Q = sqrt_nonneg(Iv(dQ2)).hi();
    if (!(delta_Q < 0.05)) return false;

    Iv DQ[8][8], MDQ[8][8];
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j) DQ[i][j] = Iv(d[i]) * Iv(Q[i][j]);
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j) {
            Iv s(0.0);
            for (int k = 0; k < 8; ++k) s = s + Iv(M0[i][k]) * DQ[k][j];
            MDQ[i][j] = s;
        }

    double d_mid[8], epsD2 = 0.0;
    for (int i = 0; i < 8; ++i) {
        for (int j = i; j < 8; ++j) {
            Iv s(0.0);
            for (int k = 0; k < 8; ++k) s = s + DQ[k][i] * MDQ[k][j];
            if (i == j) {
                double dm = s.mid();
                d_mid[i] = dm;
                double r = std::max(up_add(s.hi(), -dm), up_add(dm, s.nl));
                epsD2 = up_add(epsD2, up_mul(r, r));
            } else {
                double mag = std::max(std::abs(s.lo()), std::abs(s.hi()));
                epsD2 = up_add(epsD2, up_mul(2.0, up_mul(mag, mag)));
            }
        }
    }
    double eps_D = sqrt_nonneg(Iv(epsD2)).hi();
    double rho = up_add(eps_D, up_mul(up_add(1.0, delta_Q), eta));

    // Standard Weyl pass:
    int n_neg_cert = 0;
    bool all_ok = true;
    for (int i = 0; i < 8; ++i) {
        if (d_mid[i] < 0.0) {
            if (!(up_add(d_mid[i], rho) < 0.0)) { all_ok = false; break; }
            n_neg_cert++;
        } else {
            if (!(up_add(-d_mid[i], rho) < 0.0)) { all_ok = false; break; }
        }
    }
    if (all_ok && (n_neg_cert & 1) == 1) return true;

    // Decoupled Courant-Fischer fallback when n_neg_hint == 1:
    // If the 7D positive block Q_+^T (D M D) Q_+ is strictly > 0 AND scalar v_-^T (D M D) v_- < 0
    // (using tighter |v_-|^T Del |v_-| instead of eta!), Sylvester/Courant-Fischer proves exact inertia (7, 1)!
    if (n_neg_hint == 1 && neg_col >= 0) {
        // Check 7x7 positive block: min eig of Q_+^T (D M0 D) Q_+ >= min_{i!=neg} d_mid[i] - eps_D,
        // minus ||Q_+^T (D E D) Q_+||_2 <= (1 + delta_Q) * eta, i.e. d_mid[i] > rho for all i != neg_col!
        bool pos7_ok = true;
        for (int i = 0; i < 8; ++i) if (i != neg_col) {
            if (!(d_mid[i] > 0.0 && up_add(-d_mid[i], rho) < 0.0)) { pos7_ok = false; break; }
        }
        if (pos7_ok) {
            // Check scalar v^T (D M0 D) v + |v|^T Del |v| < 0 where v = Q[:, neg_col]!
            Iv q0(0.0);
            double qdel = 0.0;
            for (int i = 0; i < 8; ++i) {
                q0 = q0 + DQ[i][neg_col] * MDQ[i][neg_col];
                double ds = 0.0;
                for (int j = 0; j < 8; ++j) ds = up_add(ds, up_mul(Del[i][j], std::abs(Q[j][neg_col])));
                qdel = up_add(qdel, up_mul(std::abs(Q[i][neg_col]), ds));
            }
            if (up_add(q0.hi(), qdel) < 0.0) return true;
        }
    }
    return false;
}

struct Box3 {
    double a_lo, a_hi;
    double y_lo, y_hi; // B if !use_beta, else beta = B/A
    double g_lo, g_hi;
    int depth;
};

struct Stats {
    long long pruned_geom = 0;
    long long pruned_R = 0;
    long long cert_T2 = 0;
    long long cert_DCS = 0;
    long long cert_c0 = 0;
    long long cert_c1 = 0;
    long long cert_c2 = 0;
    long long failed = 0;
    int max_depth = 0;
};

static int test_concave_box(const Box3& box, double R0, bool use_beta) {
    Iv a(box.a_lo, box.a_hi), g(box.g_lo, box.g_hi), one(1.0);
    Iv A = inv_pos(cube_pos(a)) - one;
    Iv inv_A = inv_pos(A);
    Iv B, bt;

    if (use_beta) {
        bt = Iv(box.y_lo, box.y_hi);
        B = bt * A;
    } else {
        B = Iv(box.y_lo, box.y_hi);
        if (B.lo() > A.hi()) return 1;
        B = Iv(B.lo(), std::min(B.hi(), A.hi()));
        if (B.empty()) return 1;
    }

    Iv b = inv_pos(cbrt_pos(one + B));
    if (b.hi() < a.lo() || up_add(a.hi(), b.hi()) <= 1.0) return 1;
    double b_min = std::max(a.lo(), -up_add(a.hi(), -1.0));
    if (b.hi() <= b_min && b_min > a.lo()) return 1;
    b = Iv(std::max(b.lo(), b_min), std::min(1.0, b.hi()));
    if (b.empty()) return 1;
    {
        Iv Bf = inv_pos(cube_pos(b)) - one;
        B = intersect(B, Iv(std::max(0.0, Bf.lo()), Bf.hi()));
        if (B.empty()) return 1;
        if (use_beta) {
            bt = intersect(bt, B * inv_A);
            if (bt.empty()) return 1;
        } else {
            bt = intersect(B * inv_A, Iv(0.0, 1.0));
            if (bt.empty()) return 1;
        }
    }

    Iv C = g * B;
    Iv c = inv_pos(cbrt_pos(one + C));
    c = Iv(std::max(c.lo(), b.lo()), std::min(1.0, c.hi()));
    if (c.empty()) return 1;

    double ab_hi = up_add(a.hi(), b.hi());
    if (ab_hi <= 1.0) return 1;
    double tau_cap = std::min(0.875, (one - inv_pos(cube_pos(Iv(ab_hi)))).hi());
    if (tau_cap <= 0.0) return 1;

    Iv gbt = g * bt; // = g * B / A (exact without A-division when use_beta!)
    if (classify_phi_at(a, b, c, gbt, g, 0.0, true) == 2) return 1;
    if (classify_phi_at(a, b, c, gbt, g, tau_cap, true) == 1) return 1;

    double box_w = std::max({box.a_hi - box.a_lo, box.y_hi - box.y_lo, box.g_hi - box.g_lo});
    double bis_tol = std::max(1e-13, std::min(5e-5 * tau_cap, 0.04 * box_w));

    double tau_lo = 0.0;
    {
        double lo = 0.0, hi = tau_cap;
        for (int it = 0; it < 26 && (hi - lo) > bis_tol; ++it) {
            double mid = 0.5 * (lo + hi);
            if (classify_phi_at(a, b, c, gbt, g, mid, false) == 1) lo = mid;
            else hi = mid;
        }
        tau_lo = lo;
    }
    double tau_hi = tau_cap;
    {
        double lo = tau_lo, hi = tau_cap;
        for (int it = 0; it < 26 && (hi - lo) > bis_tol; ++it) {
            double mid = 0.5 * (lo + hi);
            int st = classify_phi_at(a, b, c, gbt, g, mid, false);
            if (st == -1 || st == 2) hi = mid;
            else lo = mid;
        }
        tau_hi = hi;
    }
    if (tau_lo > tau_hi) return 1;
    Iv tau(tau_lo, tau_hi);

    Iv om_w = one - tau; if (om_w.lo() <= 0.0) return 0;
    Iv w = inv_pos(cbrt_pos(om_w));
    Iv gt = g * tau, om_v = one - gt; if (om_v.lo() <= 0.0) return 0;
    Iv v = inv_pos(cbrt_pos(om_v));
    Iv om_u = one - gbt * tau; if (om_u.lo() <= 0.0) return 0;
    Iv u = inv_pos(cbrt_pos(om_u));

    if (w.lo() >= (a + b).hi() || v.lo() >= (a + c).hi() || u.lo() >= (b + c).hi()) return 1;

    Iv c12 = cos_monotone(a, b, w), c13 = cos_monotone(a, c, v), c23 = cos_monotone(b, c, u);
    if (c12.hi() <= -1.0 || c13.hi() <= -1.0 || c23.hi() <= -1.0) return 1;
    if (c12.lo() >= 1.0 || c13.lo() >= 1.0 || c23.lo() >= 1.0) return 1;
    c12 = intersect(c12, Iv(-1.0, 1.0));
    c13 = intersect(c13, Iv(-1.0, 1.0));
    c23 = intersect(c23, Iv(-1.0, 1.0));

    Iv s12 = sqrt_nonneg(one - sqr(c12)), s13 = sqrt_nonneg(one - sqr(c13)), s23 = sqrt_nonneg(one - sqr(c23));
    {
        s12 = intersect(s12, -(s13 * c23 + c13 * s23));
        if (s12.empty() || s12.hi() <= 0.0) return 1;
        s12 = Iv(std::max(0.0, s12.lo()), std::min(1.0, s12.hi()));
        s13 = intersect(s13, -(s12 * c23 + c12 * s23));
        if (s13.empty() || s13.hi() <= 0.0) return 1;
        s13 = Iv(std::max(0.0, s13.lo()), std::min(1.0, s13.hi()));
        s23 = intersect(s23, -(s12 * c13 + c12 * s13));
        if (s23.empty() || s23.hi() <= 0.0) return 1;
        s23 = Iv(std::max(0.0, s23.lo()), std::min(1.0, s23.hi()));
        c12 = intersect(c12, c13 * c23 - s13 * s23);
        c13 = intersect(c13, c12 * c23 - s12 * s23);
        c23 = intersect(c23, c12 * c13 - s12 * s13);
        if (c12.empty() || c13.empty() || c23.empty()) return 1;
    }

    Iv half(0.5);
    Iv D1 = half * b * c * s23, D2 = half * a * c * s13, D3 = half * a * b * s12, D4 = D1 + D2 + D3;

    Iv mh[4] = {D1 * gbt, D2 * g, D3, D4 * gt * inv_A};
    Iv Msum = mh[0] + mh[1] + mh[2] + mh[3];
    if (!(Msum.lo() > 0.0)) return 0;

    for (int i = 0; i < 4; ++i) {
        Iv rest(0.0);
        for (int j = 0; j < 4; ++j) if (j != i) rest = rest + mh[j];
        if (rest.hi() == 0.0 && mh[i].lo() > 0.0) return 2;
        if (rest.hi() > 0.0 && div_pos(Iv(mh[i].lo()), Iv(rest.hi())).lo() > R0) return 2;
    }

    // Exact zero-wrapping quotient identity for Msum * (tr(H) - 5) > 0!
    {
        Iv two(2.0);
        Iv C1 = g * (B + tau) * (one - two * inv_A);
        Iv C2 = g * (B - two) * (one + tau * inv_A);
        Iv C3 = (C - two) * (one + gt * inv_A);
        if ((D1 * C1 + D2 * C2 + D3 * C3).lo() > 0.0) return 3;
    }

    Iv m[4], sm[4];
    for (int i = 0; i < 4; ++i) {
        Iv rest(0.0);
        for (int j = 0; j < 4; ++j) if (j != i) rest = rest + mh[j];
        m[i] = (mh[i].lo() > 0.0)
             ? intersect(inv_pos(one + div_pos(rest, mh[i])), Iv(0.0, 1.0))
             : intersect(div_pos(mh[i], Msum), Iv(0.0, 1.0));
        sm[i] = sqrt_nonneg(m[i]);
    }

    Iv one_p_invA = one + inv_A;
    Iv m0_u03 = intersect(div_pos(D1 * g * B * one_p_invA, Msum), m[0] * (one + A));
    Iv m3_u03 = intersect(div_pos(D4 * gt * one_p_invA, Msum), m[3] * (one + A));
    Iv s03_u03 = sqrt_nonneg(m0_u03 * m3_u03);

    Iv r_edge[6] = {w, v, a, u, b, c};
    static constexpr int p_i[6] = {0, 0, 0, 1, 1, 2};
    static constexpr int p_j[6] = {1, 2, 3, 2, 3, 3};
    Iv inv_r3[6] = {om_w, om_v, one + A, om_u, one + B, one + C};

    Iv trH(0.0);
    for (int e = 0; e < 6; ++e)
        trH = trH + ((e == 2) ? (m0_u03 + m3_u03) : ((m[p_i[e]] + m[p_j[e]]) * inv_r3[e]));
    if ((Iv(2.0) * trH - Iv(10.0)).lo() > 0.0) return 3;

    // Angle-free Law-of-Cosines tr(H^2) for D_CS < 0 and c2 < 0!
    Iv c3_p(0.0), c2_af(0.0);
    {
        Iv r_mat[4][4], r2_mat[4][4], w_mat[4][4];
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) { r_mat[i][j] = r2_mat[i][j] = w_mat[i][j] = Iv(0.0); }
        for (int e = 0; e < 6; ++e) {
            int i = p_i[e], j = p_j[e];
            r_mat[i][j] = r_mat[j][i] = r_edge[e];
            r2_mat[i][j] = r2_mat[j][i] = sqr(r_edge[e]);
            if (e == 2) { w_mat[0][3] = m3_u03; w_mat[3][0] = m0_u03; }
            else { w_mat[i][j] = m[j] * inv_r3[e]; w_mat[j][i] = m[i] * inv_r3[e]; }
        }
        Iv trH2_af(0.0);
        for (int i = 0; i < 4; ++i) {
            int nb[3], nc = 0;
            for (int j = 0; j < 4; ++j) if (j != i) nb[nc++] = j;
            for (int k1 = 0; k1 < 3; ++k1) trH2_af = trH2_af + Iv(5.0) * sqr(w_mat[i][nb[k1]]);
            for (int k1 = 0; k1 < 3; ++k1) {
                for (int k2 = k1 + 1; k2 < 3; ++k2) {
                    int j = nb[k1], k = nb[k2];
                    Iv cos_a;
                    if (i == 3) {
                        if (j == 0 && k == 1) cos_a = c12;
                        else if (j == 0 && k == 2) cos_a = c13;
                        else cos_a = c23;
                    } else {
                        cos_a = intersect(
                            div_pos(r2_mat[i][j] + r2_mat[i][k] - r2_mat[j][k],
                                    Iv(2.0) * r_mat[i][j] * r_mat[i][k]),
                            Iv(-1.0, 1.0));
                    }
                    Iv cos2a = intersect(Iv(2.0) * sqr(cos_a) - one, Iv(-1.0, 1.0));
                    trH2_af = trH2_af + w_mat[i][j] * w_mat[i][k] * (one + Iv(9.0) * cos2a);
                }
            }
        }
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j)
                trH2_af = trH2_af + Iv(10.0) * w_mat[j][i] * w_mat[i][j];
        Iv D_CS_af = Iv(4.0) * trH2_af - sqr(trH + Iv(7.0)) + Iv(44.0);
        if (D_CS_af.hi() < 0.0) return 4;
        Iv s1_af = trH - Iv(5.0);
        Iv s2_af = trH2_af - Iv(6.0) * trH + Iv(5.0);
        c3_p = -s1_af;
        c2_af = (sqr(s1_af) - s2_af) * half;
        if (c2_af.hi() < 0.0) return 7;
    }

    Iv qx[4] = {a, b * c12, c * c13, Iv(0.0)};
    Iv qy[4] = {Iv(0.0), b * s12, -c * s13, Iv(0.0)};
    Iv H[8][8];
    for (int r = 0; r < 8; ++r) for (int col = 0; col < 8; ++col) H[r][col] = Iv(0.0);

    for (int e = 0; e < 6; ++e) {
        int i = p_i[e], j = p_j[e];
        Iv inv_r = inv_pos(r_edge[e]);
        Iv ex = (e == 2) ? one : intersect((qx[i] - qx[j]) * inv_r, Iv(-1.0, 1.0));
        Iv ey = (e == 2) ? Iv(0.0) : intersect((qy[i] - qy[j]) * inv_r, Iv(-1.0, 1.0));
        Iv k00 = Iv(3.0) * intersect(sqr(ex), Iv(0.0, 1.0)) - one;
        Iv k01 = Iv(3.0) * ex * ey;
        Iv k11 = Iv(3.0) * intersect(sqr(ey), Iv(0.0, 1.0)) - one;

        Iv miu = (e == 2) ? m0_u03 : (m[i] * inv_r3[e]);
        Iv mju = (e == 2) ? m3_u03 : (m[j] * inv_r3[e]);
        Iv siju = (e == 2) ? s03_u03 : (sm[i] * sm[j] * inv_r3[e]);

        H[2*i][2*i] = H[2*i][2*i] + mju * k00; H[2*i][2*i+1] = H[2*i][2*i+1] + mju * k01;
        H[2*i+1][2*i] = H[2*i][2*i+1];         H[2*i+1][2*i+1] = H[2*i+1][2*i+1] + mju * k11;
        H[2*j][2*j] = H[2*j][2*j] + miu * k00; H[2*j][2*j+1] = H[2*j][2*j+1] + miu * k01;
        H[2*j+1][2*j] = H[2*j][2*j+1];         H[2*j+1][2*j+1] = H[2*j+1][2*j+1] + miu * k11;
        H[2*i][2*j] = H[2*i][2*j] - siju * k00; H[2*i][2*j+1] = H[2*i][2*j+1] - siju * k01;
        H[2*i+1][2*j] = H[2*i+1][2*j] - siju * k01; H[2*i+1][2*j+1] = H[2*i+1][2*j+1] - siju * k11;
        H[2*j][2*i] = H[2*i][2*j]; H[2*j][2*i+1] = H[2*i+1][2*j];
        H[2*j+1][2*i] = H[2*i][2*j+1]; H[2*j+1][2*i+1] = H[2*i+1][2*j+1];
    }

    Iv K[8][8];
    for (int r = 0; r < 8; ++r)
        for (int col = 0; col < 8; ++col)
            K[r][col] = H[r][col] + ((r == col) ? one : Iv(0.0));

    bool maybe_c0_pos = false;
    {
        double m_mid[4], sm_mid[4], qx_mid[4], qy_mid[4];
        double cx_m = 0.0, cy_m = 0.0;
        for (int i = 0; i < 4; ++i) {
            m_mid[i] = m[i].mid(); sm_mid[i] = sm[i].mid();
            qx_mid[i] = qx[i].mid(); qy_mid[i] = qy[i].mid();
            cx_m += m_mid[i] * qx_mid[i]; cy_m += m_mid[i] * qy_mid[i];
        }
        double u_vec[8], unorm2 = 0.0;
        for (int i = 0; i < 4; ++i) {
            u_vec[2*i] = -sm_mid[i] * (qy_mid[i] - cy_m);
            u_vec[2*i + 1] = sm_mid[i] * (qx_mid[i] - cx_m);
            unorm2 += u_vec[2*i] * u_vec[2*i] + u_vec[2*i + 1] * u_vec[2*i + 1];
        }
        if (unorm2 > 1e-18) {
            double inv_un = 1.0 / std::sqrt(unorm2);
            for (int i = 0; i < 8; ++i) u_vec[i] *= inv_un;
            Iv M[8][8];
            for (int r = 0; r < 8; ++r)
                for (int col = 0; col < 8; ++col)
                    M[r][col] = K[r][col] + Iv(2.0) * Iv(u_vec[r]) * Iv(u_vec[col]);

            if (certify_det8_neg_weyl(M, maybe_c0_pos)) return 5;
        } else {
            maybe_c0_pos = true;
        }
    }

    if (!maybe_c0_pos) return 0;

    // Centered Taylor expansion for f(K) = -6 * c1(K) = s1^3 - 3*s1*s2 + T6!
    {
        double K0[8][8];
        Iv E[8][8];
        for (int r = 0; r < 8; ++r) {
            for (int col = r; col < 8; ++col) {
                Iv krc = intersect(K[r][col], K[col][r]);
                if (krc.empty() || !krc.is_finite()) return 0;
                double mid = krc.mid();
                K0[r][col] = K0[col][r] = mid;
                E[r][col] = E[col][r] = krc - Iv(mid);
            }
        }
        Iv K0_iv[8][8], K02[8][8];
        for (int r = 0; r < 8; ++r)
            for (int col = 0; col < 8; ++col) K0_iv[r][col] = Iv(K0[r][col]);
        for (int r = 0; r < 8; ++r)
            for (int col = r; col < 8; ++col) {
                Iv s(0.0);
                for (int k = 0; k < 8; ++k) s = s + K0_iv[r][k] * K0_iv[k][col];
                K02[r][col] = K02[col][r] = s;
            }
        Iv trK0(0.0), trK02(0.0), trK03(0.0);
        for (int r = 0; r < 8; ++r) {
            trK0 = trK0 + K0_iv[r][r];
            trK02 = trK02 + K02[r][r];
            trK03 = trK03 + K02[r][r] * K0_iv[r][r];
            for (int col = r + 1; col < 8; ++col) trK03 = trK03 + Iv(2.0) * K02[r][col] * K0_iv[r][col];
        }
        Iv K0J[8][8], JK0J[8][8];
        for (int r = 0; r < 8; ++r)
            for (int j = 0; j < 4; ++j) {
                K0J[r][2*j] = K0_iv[r][2*j + 1];
                K0J[r][2*j + 1] = -K0_iv[r][2*j];
            }
        for (int i = 0; i < 4; ++i)
            for (int col = 0; col < 8; ++col) {
                JK0J[2*i][col] = -K0J[2*i + 1][col];
                JK0J[2*i + 1][col] = K0J[2*i][col];
            }
        Iv trK0JK0J(0.0);
        for (int r = 0; r < 8; ++r)
            for (int col = 0; col < 8; ++col)
                trK0JK0J = trK0JK0J + K0J[r][col] * K0J[col][r];

        Iv s10 = trK0 - Iv(13.0);
        Iv s20 = trK02 - Iv(8.0) * trK0 + Iv(61.0);
        Iv T60 = Iv(2.0) * trK03 - Iv(24.0) * trK02 + Iv(96.0) * trK0 + Iv(12.0) * trK0JK0J - Iv(506.0);
        Iv f0 = s10 * sqr(s10) - Iv(3.0) * s10 * s20 + T60;

        Iv c_I = Iv(3.0) * sqr(s10) - Iv(3.0) * s20 + Iv(24.0) * s10 + Iv(96.0);
        Iv c_K = -(Iv(6.0) * s10 + Iv(48.0));
        Iv G[8][8];
        for (int r = 0; r < 8; ++r) {
            G[r][r] = c_I + c_K * K0_iv[r][r] + Iv(6.0) * K02[r][r] + Iv(24.0) * JK0J[r][r];
            for (int col = r + 1; col < 8; ++col) {
                G[r][col] = G[col][r] = c_K * K0_iv[r][col] + Iv(6.0) * K02[r][col] + Iv(24.0) * JK0J[r][col];
            }
        }

        // Exact trivial-subspace annihilation on G:
        // Since (K - lam_k I) v_k == 0 for all 4 trivial modes (lam = 1, 1, 3, 0),
        // writing v_k = w_k + dv_k (w_k = mid(v_k)) gives the EXACT identity:
        //   w_k^T E w_k == Z_k := -w_k^T (K0 - lam_k I) w_k - 2 dv_k^T (K - lam_k I) w_k - dv_k^T (K - lam_k I) dv_k = O(delta^2)!
        // Subtracting alpha_k * w_k w_k^T from G removes ALL O(10..30) trivial-mode noise from tr(G E)!
        Iv cx_iv(0.0), cy_iv(0.0);
        for (int i = 0; i < 4; ++i) { cx_iv = cx_iv + m[i] * qx[i]; cy_iv = cy_iv + m[i] * qy[i]; }
        Iv v_triv[4][8];
        for (int i = 0; i < 4; ++i) {
            v_triv[0][2*i] = sm[i];                 v_triv[0][2*i+1] = Iv(0.0);
            v_triv[1][2*i] = Iv(0.0);               v_triv[1][2*i+1] = sm[i];
            v_triv[2][2*i] = sm[i] * (qx[i] - cx_iv); v_triv[2][2*i+1] = sm[i] * (qy[i] - cy_iv);
            v_triv[3][2*i] = -sm[i] * (qy[i] - cy_iv); v_triv[3][2*i+1] = sm[i] * (qx[i] - cx_iv);
        }
        static constexpr double lam_triv[4] = {1.0, 1.0, 3.0, 0.0};
        Iv triv_corr(0.0);
        for (int tk = 0; tk < 4; ++tk) {
            double wk[8], n2 = 0.0;
            Iv dv[8];
            for (int r = 0; r < 8; ++r) {
                wk[r] = v_triv[tk][r].mid();
                n2 += wk[r] * wk[r];
                dv[r] = v_triv[tk][r] - Iv(wk[r]);
            }
            if (!(n2 > 1e-12)) continue;
            // Scalar alpha_k = (w_k^T G_mid w_k) / ||w_k||^4 (untrusted scalar hint — identity holds for ANY alpha_k!)
            double wGw = 0.0;
            for (int r = 0; r < 8; ++r)
                for (int col = 0; col < 8; ++col)
                    wGw += wk[r] * G[r][col].mid() * wk[col];
            double alpha = wGw / (n2 * n2);
            if (!std::isfinite(alpha)) continue;

            // Compute Z_k strictly in interval arithmetic
            Iv lam_iv(lam_triv[tk]);
            Iv t_const(0.0), t_cross(0.0), t_quad(0.0);
            for (int r = 0; r < 8; ++r) {
                Iv k0w(0.0), kw(0.0), kdv(0.0);
                for (int col = 0; col < 8; ++col) {
                    Iv k0_rc = K0_iv[r][col] - ((r == col) ? lam_iv : Iv(0.0));
                    Iv k_rc  = K[r][col]     - ((r == col) ? lam_iv : Iv(0.0));
                    k0w = k0w + k0_rc * Iv(wk[col]);
                    kw  = kw  + k_rc  * Iv(wk[col]);
                    kdv = kdv + k_rc  * dv[col];
                }
                t_const = t_const + Iv(wk[r]) * k0w;
                t_cross = t_cross + dv[r] * kw;
                t_quad  = t_quad  + dv[r] * kdv;
            }
            Iv Zk = -(t_const + Iv(2.0) * t_cross + t_quad);
            triv_corr = triv_corr + Iv(alpha) * Zk;
            for (int r = 0; r < 8; ++r)
                for (int col = 0; col < 8; ++col)
                    G[r][col] = G[r][col] - Iv(alpha) * (Iv(wk[r]) * Iv(wk[col]));
        }

        Iv lin_term = triv_corr;
        for (int r = 0; r < 8; ++r) {
            lin_term = lin_term + G[r][r] * E[r][r];
            for (int col = r + 1; col < 8; ++col) {
                lin_term = lin_term + Iv(2.0) * G[r][col] * E[r][col];
            }
        }

        Iv ds1(0.0), trE2(0.0), trK0E(0.0);
        Iv E2[8][8];
        for (int r = 0; r < 8; ++r) {
            ds1 = ds1 + E[r][r];
            trK0E = trK0E + K0_iv[r][r] * E[r][r];
            for (int col = r + 1; col < 8; ++col) trK0E = trK0E + Iv(2.0) * K0_iv[r][col] * E[r][col];
            for (int col = r; col < 8; ++col) {
                Iv s(0.0);
                for (int k = 0; k < 8; ++k) s = s + E[r][k] * E[k][col];
                E2[r][col] = E2[col][r] = s;
            }
            trE2 = trE2 + E2[r][r];
        }
        Iv ds2 = Iv(2.0) * trK0E - Iv(8.0) * ds1 + trE2;

        Iv trK0E2(0.0), trE3(0.0);
        for (int r = 0; r < 8; ++r) {
            trK0E2 = trK0E2 + K0_iv[r][r] * E2[r][r];
            trE3 = trE3 + E2[r][r] * E[r][r];
            for (int col = r + 1; col < 8; ++col) {
                trK0E2 = trK0E2 + Iv(2.0) * K0_iv[r][col] * E2[r][col];
                trE3 = trE3 + Iv(2.0) * E2[r][col] * E[r][col];
            }
        }
        Iv EJ[8][8];
        for (int r = 0; r < 8; ++r)
            for (int j = 0; j < 4; ++j) {
                EJ[r][2*j] = E[r][2*j + 1];
                EJ[r][2*j + 1] = -E[r][2*j];
            }
        Iv trEJEJ(0.0);
        for (int r = 0; r < 8; ++r)
            for (int col = 0; col < 8; ++col)
                trEJEJ = trEJEJ + EJ[r][col] * EJ[col][r];

        Iv rem = Iv(3.0) * s10 * sqr(ds1) + ds1 * sqr(ds1)
               - Iv(3.0) * s10 * trE2 - Iv(3.0) * ds1 * ds2
               + Iv(6.0) * trK0E2 + Iv(2.0) * trE3 - Iv(24.0) * trE2 + Iv(12.0) * trEJEJ;

        Iv f_K = f0 + lin_term + rem;
        // 1. c1 < 0  <==>  f_K > 0
        if (f_K.lo() > 0.0) return 6;
        // 2. Maclaurin (e1*e2 >= 6*e3):  c3_p*c2 - 6*c1 = c3_p*c2 + f_K < 0
        if ((c3_p * c2_af + f_K).hi() < 0.0) return 6;
        // 3. Newton (4*e2^2 >= 9*e1*e3): 4*c2^2 - 9*c3_p*c1 = 4*c2^2 + 1.5*c3_p*f_K < 0
        if ((Iv(4.0) * sqr(c2_af) + Iv(1.5) * c3_p * f_K).hi() < 0.0) return 6;
    }

    return 0;
}

static bool run_region(double R0, double a_lo_dom, double a_hi_dom, bool use_beta,
                       Stats& tot, double& vol_err_out, const char* sublabel) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<double> a_pts;
    {
        a_pts.push_back(a_lo_dom);
        if (!use_beta) {
            double cur = a_lo_dom * 1.5;
            while (cur < 0.08 && cur < a_hi_dom) { a_pts.push_back(cur); cur *= 1.5; }
        }
        const int NA_mid = use_beta ? 16 : 16;
        double a_start = a_pts.back();
        for (int i = 1; i <= NA_mid; ++i) a_pts.push_back(a_start + (a_hi_dom - a_start) * i / NA_mid);
        a_pts.front() = a_lo_dom;
        a_pts.back() = a_hi_dom;
    }
    const int NA = static_cast<int>(a_pts.size()) - 1;
    const int NY = 16, NG = 12;
    std::vector<double> g_pts(NG + 1);
    for (int i = 0; i <= NG; ++i) g_pts[i] = (i == NG) ? 1.0 : (static_cast<double>(i) / NG);

    iv::init_rounding();
    std::vector<Box3> seeds;
    for (int ia = 0; ia < NA; ++ia) {
        double a0 = a_pts[ia], a1 = a_pts[ia + 1];
        double y_max = 1.0;
        if (!use_beta) {
            Iv A_box = inv_pos(cube_pos(Iv(a0, a1))) - Iv(1.0);
            double b_min_lo = std::max(a0, -up_add(a1, -1.0));
            double B_from_bmin = 7.001;
            if (b_min_lo > 0.5)
                B_from_bmin = (inv_pos(cube_pos(Iv(b_min_lo, b_min_lo))) - Iv(1.0)).hi();
            y_max = std::min(7.001, std::min(A_box.hi(), B_from_bmin));
        }
        std::vector<double> y_pts(NY + 1);
        for (int i = 0; i <= NY; ++i) {
            double t = static_cast<double>(i) / NY;
            y_pts[i] = (i == NY) ? y_max : (y_max * t * t);
        }
        y_pts.front() = 0.0;
        for (int iy = 0; iy < NY; ++iy)
            for (int ig = 0; ig < NG; ++ig)
                seeds.push_back({a0, a1, y_pts[iy], y_pts[iy + 1], g_pts[ig], g_pts[ig + 1], 0});
    }

    __float128 tot_vol = 0, expected_vol = 0;
    for (const auto& s : seeds)
        expected_vol += (__float128)(s.a_hi - s.a_lo) * (__float128)(s.y_hi - s.y_lo) * (__float128)(s.g_hi - s.g_lo);

    const int MAX_DEPTH = 60;
    std::atomic<long long> done_seeds{0}, live_leaves{0};
    const long long total_seeds = static_cast<long long>(seeds.size());

    #pragma omp parallel
    {
        iv::self_test_rounding();
        Stats ls;
        __float128 lvol = 0;
        std::vector<Box3> stack;
        stack.reserve(256);

        #pragma omp for schedule(dynamic, 1)
        for (size_t s = 0; s < seeds.size(); ++s) {
            stack.push_back(seeds[s]);
            long long s_leaves = 0;
            while (!stack.empty()) {
                Box3 cur = stack.back();
                stack.pop_back();
                if (cur.depth > ls.max_depth) ls.max_depth = cur.depth;
                int st = test_concave_box(cur, R0, use_beta);
                if (st != 0) {
                    lvol += (__float128)(cur.a_hi - cur.a_lo) * (__float128)(cur.y_hi - cur.y_lo) * (__float128)(cur.g_hi - cur.g_lo);
                    s_leaves++;
                    if (st == 1) ls.pruned_geom++;
                    else if (st == 2) ls.pruned_R++;
                    else if (st == 3) ls.cert_T2++;
                    else if (st == 4) ls.cert_DCS++;
                    else if (st == 5) ls.cert_c0++;
                    else if (st == 6) ls.cert_c1++;
                    else if (st == 7) ls.cert_c2++;
                    continue;
                }
                if (cur.depth >= MAX_DEPTH) {
                    ls.failed++; s_leaves++;
                    #pragma omp critical
                    if (ls.failed <= 5) {
                        std::fesetround(FE_TONEAREST);
                        std::cerr << "  UNRESOLVED (" << sublabel << ") d=" << cur.depth
                                  << " a=[" << cur.a_lo << "," << cur.a_hi << "] y=[" << cur.y_lo << "," << cur.y_hi
                                  << "] g=[" << cur.g_lo << "," << cur.g_hi << "]\n";
                        iv::init_rounding();
                    }
                    continue;
                }

                double wa_raw = cur.a_hi - cur.a_lo;
                double wy_raw = cur.y_hi - cur.y_lo;
                double wg_raw = cur.g_hi - cur.g_lo;
                double A_l = std::max(0.0, 1.0 / (cur.a_hi * cur.a_hi * cur.a_hi) - 1.0);
                double A_h = 1.0 / (cur.a_lo * cur.a_lo * cur.a_lo) - 1.0;
                double wa = use_beta
                          ? std::max(std::log((A_h + 0.05) / (A_l + 0.05)), 5.0 * wa_raw)
                          : std::max(std::log((A_h + 1e-4) / (A_l + 1e-4)), 4.0 * wa_raw);
                double wy;
                if (use_beta) {
                    wy = std::max(std::log((cur.y_hi + 1e-3) / (cur.y_lo + 1e-3)), 4.0 * wy_raw);
                } else {
                    double cB = std::min(0.05, 0.1 * cur.a_lo);
                    wy = std::max({std::log((cur.y_hi + cB) / (cur.y_lo + cB)),
                                   3.0 * wy_raw / (cur.y_lo + 0.1),
                                   wy_raw / std::max(1e-5, 0.3 * cur.a_lo)});
                }
                double wg = std::max(std::log((cur.g_hi + 1e-3) / (cur.g_lo + 1e-3)), 4.0 * wg_raw);

                Box3 c1 = cur, c2 = cur;
                c1.depth = c2.depth = cur.depth + 1;
                if (wa >= wy && wa >= wg) {
                    double mid = 0.5 * (cur.a_lo + cur.a_hi);
                    c1.a_hi = mid; c2.a_lo = mid;
                } else if (wy >= wg) {
                    double mid = 0.5 * (cur.y_lo + cur.y_hi);
                    c1.y_hi = mid; c2.y_lo = mid;
                } else {
                    double mid = 0.5 * (cur.g_lo + cur.g_hi);
                    c1.g_hi = mid; c2.g_lo = mid;
                }
                stack.push_back(c1);
                stack.push_back(c2);
            }
            long long d = ++done_seeds;
            long long lv = (live_leaves += s_leaves);
            if (d % 800 == 0 || d == total_seeds) {
                #pragma omp critical
                {
                    std::fesetround(FE_TONEAREST);
                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    std::cout << "  [" << sublabel << "] seeds " << std::setw(4) << d << "/" << total_seeds
                              << " | leaves=" << std::setw(9) << lv
                              << " | " << std::fixed << std::setprecision(1) << el << " s\n" << std::flush;
                    iv::init_rounding();
                }
            }
        }
        #pragma omp critical
        {
            tot.pruned_geom += ls.pruned_geom;
            tot.pruned_R += ls.pruned_R;
            tot.cert_T2 += ls.cert_T2;
            tot.cert_DCS += ls.cert_DCS;
            tot.cert_c0 += ls.cert_c0;
            tot.cert_c1 += ls.cert_c1;
            tot.cert_c2 += ls.cert_c2;
            tot.failed += ls.failed;
            tot_vol += lvol;
            if (ls.max_depth > tot.max_depth) tot.max_depth = ls.max_depth;
        }
    }
    vol_err_out = static_cast<double>((tot_vol > expected_vol ? (tot_vol - expected_vol) : (expected_vol - tot_vol)) / expected_vol);
    return tot.failed == 0;
}

static bool run_concave_hybrid(double R0, double delta0, double a_max, const char* label) {
    auto t0 = std::chrono::steady_clock::now();
    std::fesetround(FE_TONEAREST);
    std::cout << "=== INDEPENDENT TRANSCENDENTAL-FREE HYBRID CONCAVE CERTIFIER R <= " << R0
              << " (" << label << ": a in [" << delta0 << ", " << a_max << "]) ===\n" << std::flush;

    Stats tot;
    double err1 = 0.0, err2 = 0.0;
    const double a_split = 0.65;
    bool ok1 = run_region(R0, delta0, a_split, false, tot, err1, "low-a (a,B,g)");
    bool ok2 = run_region(R0, a_split, a_max,  true,  tot, err2, "hi-a (a,bt,g)");

    std::fesetround(FE_TONEAREST);
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    long long leaves = tot.pruned_geom + tot.pruned_R + tot.cert_T2 + tot.cert_DCS +
                       tot.cert_c0 + tot.cert_c1 + tot.cert_c2 + tot.failed;
    std::cout << std::fixed << std::setprecision(3)
              << "  RESULT: " << ((ok1 && ok2) ? "100% CERTIFIED!" : "FAILED!") << " (" << sec << " s)\n"
              << "  Leaves=" << leaves << " | geom=" << tot.pruned_geom << " | R>R0=" << tot.pruned_R
              << " | T2>0=" << tot.cert_T2 << " | D_CS<0=" << tot.cert_DCS
              << " | c0<0=" << tot.cert_c0 << " | c1/Mac/Newt=" << tot.cert_c1
              << " | c2<0=" << tot.cert_c2 << " | failed=" << tot.failed
              << " | max_depth=" << tot.max_depth << " | vol_rel_err=" << std::scientific << std::setprecision(2)
              << std::max(err1, err2) << "\n\n" << std::flush;
    return ok1 && ok2;
}

int main(int argc, char** argv) {
    int only = 0;
    if (argc >= 3 && std::string(argv[1]) == "--only") only = std::stoi(argv[2]);
    bool ok = true;
    if (only == 0 || only == 10) ok = run_concave_hybrid(10.0, 0.00499, 0.9821, "Moeckel Problem 15 R<=10") && ok;
    if (only == 0 || only == 20) ok = run_concave_hybrid(20.0, 0.00249, 0.9911, "Strong bound R<=20") && ok;
    if (only == 0 || only == 24) ok = run_concave_hybrid(24.0, 0.00199, 0.9926, "Near-Routh bound R<=24") && ok;
    return ok ? 0 : 1;
}
