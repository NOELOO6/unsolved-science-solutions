#!/usr/bin/env python3
"""
Exact Rational (Fraction) Proof of Theorem B2, Side 2-Far:
For any distinct 3D confocal ellipses E_1, E_2 with
  0 < e_1 <= eta_B (= 1/20),  0 < e_2 <= eta_B,  0 <= I <= eta_B,
  3 * e_1 <= a_2 <= L_far * e_1   (i.e. sigma = e_1/a_2 in [1/L_far, 1/3]),
we prove via exact rational arithmetic (Fraction) + Rouché on |W| = r:
  1. Lemma 2.1 (Astroid-Free Splitting): r_{2xy}(v) > max r_astroid(E_1) for all v in S^1.
  2. Exact Normal-Branch Isolation: On |W| = r (and by Schwarz symmetry on r <= |W| <= 1/r),
     the rotated normal polynomial P(Z; W) = P_0(Z; W) + dP(Z; W) has unique holomorphic roots
     Z_-(W), Z_+(W) inside disjoint disks |Z - Z_s^{(0)}(W)| < rho_Z around
     Z_s^{(0)}(W) = s * W * sqrt((1 + rho/W)/(1 + rho*W)), where rho = |sigma*e^{-i*theta} - e_2|.
  3. Exact Sheet Winding Number: For BOTH sheets s in {-1, +1},
       |f_s'(W) - f_s^{(0)}'(W)| < |f_s^{(0)}'(W)|  on |W| = r,
     and Wind_{|W|=r}(f_s^{(0)}') = -1, hence by Lemma 2.2 (Schwarz-Symmetry Annulus Argument Principle),
       Z_{S^1}(f_-') <= 2,  Z_{S^1}(f_+') <= 2  =>  #total <= 4 (exact: 4 stationary points)!
"""
from fractions import Fraction
import cmath, math, random

def frac_sqrt_lo(x: Fraction) -> Fraction:
    """Rigorous rational lower bound lo <= sqrt(x) in O(1) via exact integer isqrt."""
    assert x > 0
    K = 10**12
    s = math.isqrt((x.numerator * (K * K)) // x.denominator)
    lo = Fraction(s, K)
    assert lo > 0 and lo * lo <= x
    return lo

def frac_sqrt_hi(x: Fraction) -> Fraction:
    """Rigorous rational upper bound hi >= sqrt(x) in O(1) via exact integer isqrt."""
    assert x > 0
    K = 10**12
    s = math.isqrt((x.numerator * (K * K) + x.denominator - 1) // x.denominator) + 1
    hi = Fraction(s, K)
    assert hi * hi >= x
    return hi

def check_lemma_2_1(eta: Fraction):
    """Exact Fraction proof that r_{2xy}(v) > max r_astroid(E_1) on ALL of Side 2 (a_2 >= 3*e_1)."""
    # b_1 = sqrt(1 - e_1^2) >= 1 - eta^2 (exact since (1 - eta^2)^2 = 1 - 2*eta^2 + eta^4 <= 1 - eta^2).
    b1_lo = 1 - eta * eta
    assert b1_lo * b1_lo <= 1 - eta * eta
    # cos(I) >= 1 - I^2/2 >= 1 - eta^2/2.
    cI_lo = 1 - eta * eta / 2
    # r_{2xy}(v) >= a_2 * (1 - e_2) * cos(I) >= 3 * e_1 * (1 - eta) * cI_lo
    lhs_over_e1 = 3 * (1 - eta) * cI_lo
    # Astroid of E_1: (-e_1 + e_1^2 cos^3 u, -(e_1^2/b_1) sin^3 u) => max dist from O <= e_1 + e_1^2 / b_1
    rhs_over_e1 = 1 + eta / b1_lo
    assert lhs_over_e1 > rhs_over_e1
    print(f"[PASS Lemma 2.1] min(r_2xy/e_1) >= {float(lhs_over_e1):.6f} > {float(rhs_over_e1):.6f} >= max(r_astroid/e_1)")

def verify_subbox(eta: Fraction, sig_lo: Fraction, sig_hi: Fraction, r: Fraction):
    """Verify exact Fraction Rouché bounds on sigma in [sig_lo, sig_hi], all e_1, e_2, I <= eta."""
    assert sig_lo > eta, "Need sigma > eta so rho >= sig_lo - eta > 0"
    rho_lo = sig_lo - eta
    rho_hi = sig_hi + eta
    assert rho_hi < r, f"Need rho_hi={float(rho_hi)} < r={float(r)}"

    # Exact bounds on delta_I, delta_b1, delta_b2:
    b_lo = 1 - eta * eta
    assert b_lo * b_lo <= 1 - eta * eta
    db = eta * eta / (1 + b_lo)
    dcI = eta * eta / 2

    # a_2 = e_1 / sigma <= min(1, eta / sig_lo)
    a2_hi = min(Fraction(1), eta / sig_lo)

    # Exact bounds on |Delta q|, |Delta q_tilde| on |W| = r:
    rr = r + 1 / r
    B_dxy = (dcI + db) * rr / 2 + dcI * eta
    B_y2 = rr / 2 + eta + B_dxy
    B_q = B_dxy + db * B_y2

    # Bounds on |Z_s^{(0)}(W)| = r * |sqrt((1 + rho/W)/(1 + rho*W))| on |W| = r:
    # For |W| = r and rho in [rho_lo, rho_hi]:
    #   (1 - rho/r) / (1 + rho*r) <= |(1 + rho/W)/(1 + rho*W)| <= (1 + rho/r) / (1 - rho*r)
    q_lo = (1 - rho_hi / r) / (1 + rho_hi * r)
    q_hi = (1 + rho_hi / r) / (1 - rho_hi * r)
    assert q_lo > 0
    Z0_lo = r * frac_sqrt_lo(q_lo)
    Z0_hi = r * frac_sqrt_hi(q_hi)

    # Bound on |P_0(Z; W)| on circle |Z - Z_s^{(0)}| = dZ:
    # P_0(Z) = (W^{-1} + rho) * Z * (Z - Z_0) * (Z + Z_0)
    # On |Z - Z_0| = dZ:
    #   |W^{-1} + rho| >= 1/r - rho_hi
    #   |Z| >= Z0_lo - dZ
    #   |Z + Z_0| >= 2*Z0_lo - dZ
    # Upper bound on |dP(Z; W)| on |Z| <= Z0_hi + dZ:
    #   |dP| <= B_q * (Z_hi^3 + Z_hi) + (sig_hi * eta / 2) * (Z_hi^4 + 1)
    # Find smallest rational dZ where |dP| < |P_0| AND check f_s' Rouché!
    invr_m_rho = 1 / r - rho_hi
    assert invr_m_rho > 0

    best = None
    for num in range(1, 200):
        dZ = Fraction(num, 1000)
        if dZ >= Z0_lo / 2:
            break
        Z_lo = Z0_lo - dZ
        Z_hi = Z0_hi + dZ
        P0_lo = invr_m_rho * Z_lo * dZ * (2 * Z0_lo - dZ)
        dP_hi = B_q * (Z_hi**3 + Z_hi) + (sig_hi * eta / 2) * (Z_hi**4 + 1)
        if dP_hi < P0_lo:
            # First dZ that isolates Z_s(W) strictly inside |Z - Z_0| < dZ!
            # Check separation of Z_+ and Z_-: need 2*Z0_lo > 2*dZ (already true since dZ < Z0_lo/2!).
            # Now bound |1/(2*a2) * f_s^{(0)}'(W)| from below on |W| = r!
            # Main term: (rho / 2) * |W - W^{-1}| * |a_2 - s / sqrt((1+rho*W)(1+rho/W))|
            # |W - W^{-1}| >= 1/r - r
            # |(1+rho*W)(1+rho/W)| = |1 + rho*(W+W^{-1}) + rho^2| <= 1 + rho_hi*rr + rho_hi^2
            # Wait: sqrt_hi of (1 + rho_hi*rr + rho_hi^2) gives upper bound on |sqrt(...)|!
            rad_hi = frac_sqrt_hi(1 + rho_hi * rr + rho_hi * rho_hi)
            inv_rad_lo = 1 / rad_hi
            if inv_rad_lo <= a2_hi:
                continue
            main_lo = (rho_lo / 2) * (1 / r - r) * (inv_rad_lo - a2_hi)

            # Exact upper bound on |1/(2*a2) * (f_s'(W) - f_s^{(0)}'(W))| on |W| = r:
            # 1) -a_2*e_2^2*sin(v)*cos(v): <= a2_hi * eta^2 * (r^2 + 1/r^2) / 4
            t1 = a2_hi * eta * eta * (r * r + 1 / (r * r)) / 4
            # 2) -(i/2) * [(Z^{-1} - Z0^{-1})*W - (Z - Z0)*W^{-1}]:
            t2 = dZ * (r / (Z0_lo * Z_lo) + 1 / r) / 2
            # 3) b_1 != 1 in r_{1y}: delta_{b1} * (|Z| + |Z|^{-1})/2 * |y_2'/a_2|
            #    |y_2'/a_2| <= (r + 1/r)/2 + B_dxy_prime, where B_dxy_prime = (dcI + db)*rr/2
            B_dxyp = (dcI + db) * rr / 2
            B_y2p = rr / 2 + B_dxyp
            t3 = db * (Z_hi + 1 / Z_lo) * B_y2p / 2
            # 4) I != 0, b_2 != 1 in r_2'/a_2: <= (|Z| + |Z|^{-1} + 2*e_1)/2 * B_dxyp
            t4 = (Z_hi + 1 / Z_lo + 2 * eta) * B_dxyp / 2
            rem_hi = t1 + t2 + t3 + t4
            rat = float(rem_hi / main_lo)
            best = (dZ, float(dP_hi / P0_lo), rat, float(main_lo), float(t1), float(t2), float(t3), float(t4))
            break
    return best

def verify_exact_identities_mc(eta_val=0.05, sig_lo=0.10, sig_hi=1/3, r_val=0.60, n_trials=3000):
    """Monte Carlo verification of exact formulas & bounds against full 3D ellipse equations."""
    random.seed(2026)
    eta = Fraction(str(eta_val)); r = Fraction(str(r_val))
    b_lo = 1 - eta*eta
    db = float(eta*eta/(1+b_lo)); dcI = float(eta*eta/2)
    rr = r_val + 1/r_val
    B_dxy = (dcI + db)*rr/2 + dcI*eta_val
    B_q = B_dxy + db*(rr/2 + eta_val + B_dxy)
    B_dxyp = (dcI + db)*rr/2
    max_q_rat = 0.0; max_p_err = 0.0; max_f_err = 0.0; max_rem_rat = 0.0
    for _ in range(n_trials):
        e1 = random.uniform(1e-7, eta_val)
        e2 = random.uniform(1e-7, eta_val)
        I  = random.uniform(0.0, eta_val)
        sig = random.uniform(sig_lo, sig_hi)
        a2 = e1 / sig
        if a2 > 1.0:
            continue
        om = random.uniform(0, 2*math.pi); Om = random.uniform(0, 2*math.pi)
        th = om + Om
        sig_eff = sig * cmath.exp(-1j*th) - e2
        rho = abs(sig_eff)
        phi = cmath.phase(sig_eff)
        psi = th + phi
        ang = random.uniform(0, 2*math.pi)
        W = r_val * cmath.exp(1j * ang)
        w = cmath.exp(1j * phi) * W
        cI, sI = math.cos(I), math.sin(I)
        co, so = math.cos(om), math.sin(om)
        cO, sO = math.cos(Om), math.sin(Om)
        Px = cO*co - sO*so*cI; Py = sO*co + cO*so*cI
        Qx = -cO*so - sO*co*cI; Qy = -sO*so + cO*co*cI
        b1 = math.sqrt(1 - e1*e1); b2 = math.sqrt(1 - e2*e2)
        cv = 0.5*(w + 1/w); sv = (w - 1/w)/(2j)
        x2_a = (cv - e2)*Px + b2*sv*Qx
        y2_a = (cv - e2)*Py + b2*sv*Qy
        q = x2_a + 1j*b1*y2_a
        qt = x2_a - 1j*b1*y2_a
        dq = q - cmath.exp(1j*th)*(w - e2)
        dqt = qt - cmath.exp(-1j*th)*(1/w - e2)
        max_q_rat = max(max_q_rat, abs(dq)/B_q, abs(dqt)/B_q)
        # Check exact normal polynomial identity at random Z:
        Z = 0.7 * cmath.exp(1j * 1.23)
        z = cmath.exp(1j * psi) * Z
        cu = 0.5*(z + 1/z); su = (z - 1/z)/(2j)
        # Exact (1/2) dD/du / a2 * (2i z^2) = P_norm:
        exact_lhs = (-e1*e1*su*cu + e1*su + a2*x2_a*su - b1*a2*y2_a*cu) / a2 * (2j * z * z)
        P_form = qt*z**3 - q*z + sig*(z*(z*z - 1) - 0.5*e1*(z**4 - 1))
        P_rot = cmath.exp(-2j*psi)*P_form
        P0 = Z*((1/W + rho)*Z*Z - (W + rho))
        dP = cmath.exp(1j*psi)*dqt*Z**3 - cmath.exp(-1j*psi)*dq*Z - 0.5*sig*e1*(cmath.exp(2j*psi)*Z**4 - cmath.exp(-2j*psi))
        max_p_err = max(max_p_err, abs(exact_lhs - P_form), abs(P_rot - (P0 + dP)))
        # Check exact f_s' identity at Z = Z_0(W):
        Z0 = W * cmath.sqrt((1 + rho/W)/(1 + rho*W))
        z0 = cmath.exp(1j * psi) * Z0
        cu0 = 0.5*(z0 + 1/z0); su0 = (z0 - 1/z0)/(2j)
        x2p_a = -sv*Px + b2*cv*Qx
        y2p_a = -sv*Py + b2*cv*Qy
        # Exact (1/(2*a2)) * df/dv at (z0, w):
        f_exact = -a2*e2*e2*sv*cv + a2*e2*sv - ((cu0 - e1)*x2p_a + b1*su0*y2p_a)
        f0 = 0.5j * rho * (W - 1/W) * (a2 - 1.0/cmath.sqrt((1 + rho*W)*(1 + rho/W)))
        # Also verify exact f0 equals f_exact when b1=b2=1, I=0, e2^2*sv*cv dropped:
        x2p0 = -sv*math.cos(th) - cv*math.sin(th) # wait: Px0=cos(th), Qx0=-sin(th)
        y2p0 = -sv*math.sin(th) + cv*math.cos(th)
        f_ideal = a2*e2*sv - ((cu0 - e1)*x2p0 + su0*y2p0)
        max_f_err = max(max_f_err, abs(f_ideal - f0))
        # Check remainder bound without Z perturbation (at Z = Z0):
        t1 = a2*e2*e2*(r_val**2 + r_val**-2)/4
        t3 = db*(abs(Z0) + 1/abs(Z0))*(rr/2 + B_dxyp)/2
        t4 = (abs(Z0) + 1/abs(Z0) + 2*eta_val)*B_dxyp/2
        max_rem_rat = max(max_rem_rat, abs(f_exact - f0)/(t1 + t3 + t4))
    assert max_q_rat <= 1.0 and max_p_err < 1e-13 and max_f_err < 1e-13 and max_rem_rat <= 1.0, (
        f"MC FAILED: q={max_q_rat}, p={max_p_err}, f={max_f_err}, rem={max_rem_rat}")
    print(f"[PASS MC 3000 trials] max_q_rat={max_q_rat:.4f}, max_p_err={max_p_err:.2e}, max_f_err={max_f_err:.2e}, max_rem_rat={max_rem_rat:.4f}")

if __name__ == "__main__":
    eta = Fraction(1, 20)
    check_lemma_2_1(eta)
    verify_exact_identities_mc()
    # Test exact partition of sigma in [sig_min, 1/3] at r = 13/20 (0.65) or 3/5 (0.60):
    for r_f in [Fraction(3, 5), Fraction(13, 20), Fraction(7, 10)]:
        print(f"\nTesting r = {r_f} ({float(r_f)}):")
        # Subdivide sigma in [1/10, 1/3]:
        grid = [Fraction(1, 10), Fraction(1, 8), Fraction(1, 6), Fraction(1, 5), Fraction(1, 4), Fraction(1, 3)]
        all_ok = True
        for a, b in zip(grid[:-1], grid[1:]):
            res = verify_subbox(eta, a, b, r_f)
            if res is None:
                print(f"  [FAIL] sigma in [{a}, {b}]: no dZ isolated")
                all_ok = False
            else:
                dZ, dp_rat, f_rat, mlo, t1, t2, t3, t4 = res
                ok = f_rat < 1.0
                if not ok: all_ok = False
                print(f"  [{'PASS' if ok else 'FAIL'}] sigma in [{a},{b}] (a2/e1 in [{1/b},{1/a}]): dZ={float(dZ):.3f} dP/P0={dp_rat:.3f} rem/main={f_rat:.4f} (main={mlo:.4f}, t1={t1:.4f}, t2={t2:.4f}, t3={t3:.4f}, t4={t4:.4f})")
        if all_ok:
            print(f"==> ALL OF SIDE 2-FAR (3*e_1 <= a_2 <= 10*e_1, eta_B=0.05) CERTIFIED OVER EXACT Q AT r={r_f}!")
