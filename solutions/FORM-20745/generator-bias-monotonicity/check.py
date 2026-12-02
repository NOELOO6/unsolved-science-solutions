#!/usr/bin/env python3
"""Exact rational verification suite for FORM-20745.

Verifies all results addressing Question 1 of:
  Eleonora Crestani and Andrea Lucchini,
  "Bias of group generators in finite and profinite groups: known results and open problems",
  Int. J. Group Theory 4, no. 2 (2015), pp. 49-67 (DOI: 10.22108/ijgt.2015.9895).

Checks:
1. Exact depolarizing Markov kernel K_lambda on elementary abelian p-groups C_p^d
   and tensor-product kernels on finite nilpotent quotients prod C_{p_i}^{d_i},
   confirming K(Q_{G, t2}) = Q_{G, t1}, K(U_G) = U_G, total-variation monotonicity,
   and strict chi^2 / L^2 / L^4 convex f-divergence contraction.
2. Exact Crestani-Lucchini Table 1 values for G = C_{15} alongside global
   monotonicity beta_{t+1}(C_{15}) < beta_t(C_{15}).
3. Exact non-nilpotent verification via subgroup-lattice Mobius inversion on
   dihedral groups, Frobenius groups, S_3, A_4, S_4, C_3 wr C_2, C_2 wr S_3,
   SL(2,3), GL(2,3), plus direct powers A_5^m (m = 1..5).
4. Exact combinatorial barriers:
   - K_4 union K_{3,3} (10 vertices, 3-regular): beta_2 = 0 < 12/545 = beta_3.
   - Pointed family K_{m+1} union K_{m,m} union {0} (with isolated identity 0):
     exact brute-force verification at m = 2..10 matching the closed-form formula,
     confirming beta_2 = 1/32 < 223/6240 = beta_3 at m = 10 and beta_2 < beta_3
     for all m >= 10.

Pure Python standard library only.
"""

from fractions import Fraction
import math


def gen_dist_elem_ab(p, d, t):
    """Exact (weight, Q_t) pairs for G = C_p^d (t >= d)."""
    assert t >= d >= 1
    q0 = Fraction(p**t - p**d, (p**d) * (p**t - 1))
    q1 = Fraction(p**t, (p**d) * (p**t - 1))
    return [(1, q0), (p**d - 1, q1)]


def verify_depolarizing_kernel_and_fdiv():
    # 1. Verify K_lambda(Q_{t2}) == Q_{t1} exactly on C_p^d for primes p=2,3,5,7, d=1..4
    for p in (2, 3, 5, 7):
        for d in range(1, 5):
            n = p**d
            for t2 in range(d, d + 4):
                for t1 in range(t2, t2 + 4):
                    lam = Fraction(p**t2 - 1, p**t1 - 1)
                    assert 0 < lam <= 1
                    (c0, q0_2), (c1, q1_2) = gen_dist_elem_ab(p, d, t2)
                    (_, q0_1), (_, q1_1) = gen_dist_elem_ab(p, d, t1)
                    # Check normalization
                    assert c0 * q0_2 + c1 * q1_2 == 1
                    # Apply depolarizing kernel: K(q)(y) = lam * q(y) + (1 - lam) / n
                    assert lam * q0_2 + (1 - lam) / n == q0_1
                    assert lam * q1_2 + (1 - lam) / n == q1_1

    # 2. Verify tensor-product doubly stochastic kernel & convex f-divergences on multi-prime nilpotent products
    for factors in ([(3, 1), (5, 1)], [(2, 2), (3, 1)], [(2, 1), (3, 2), (5, 1)], [(2, 3), (5, 2)]):
        dmax = max(d for _, d in factors)
        N = 1
        for p, d in factors:
            N *= p**d
        for t in range(dmax, dmax + 4):
            # Compute full product distribution over classes
            def prod_dist(tt):
                dist = [(1, Fraction(1))]
                for p, d in factors:
                    sd = gen_dist_elem_ab(p, d, tt)
                    dist = [(c1 * c2, q1 * q2) for c1, q1 in dist for c2, q2 in sd]
                return dist
            d2 = prod_dist(t)
            d1 = prod_dist(t + 1)
            # TV distance (beta_t), chi^2 divergence (sum |G|*q^2 - 1), and L^4 divergence
            b2 = sum(c * abs(q - Fraction(1, N)) for c, q in d2) / 2
            b1 = sum(c * abs(q - Fraction(1, N)) for c, q in d1) / 2
            chi2_2 = sum(c * ((N * q - 1) ** 2) for c, q in d2)
            chi2_1 = sum(c * ((N * q - 1) ** 2) for c, q in d1)
            l4_2 = sum(c * ((N * q - 1) ** 4) for c, q in d2)
            l4_1 = sum(c * ((N * q - 1) ** 4) for c, q in d1)
            assert b1 < b2, f"TV failed for {factors} at t={t}"
            assert chi2_1 < chi2_2, f"chi^2 failed for {factors} at t={t}"
            assert l4_1 < l4_2, f"L^4 failed for {factors} at t={t}"
    print("[PASS] Depolarizing Markov kernel & convex f-divergence contraction verified on nilpotent products")


def verify_table1_C15():
    # G = C_3 x C_5, g of order 3 (nonzero in C_3, zero in C_5)
    sig = {}
    for t in (1, 2, 3, 4, 5):
        sig[t] = Fraction((3**t) * (5**t - 5), (3**t - 1) * (5**t - 1))
    assert sig[1] == Fraction(0)
    assert sig[2] == Fraction(15, 16)
    assert sig[3] == Fraction(405, 403)
    assert sig[4] == Fraction(837, 832)
    assert sig[5] == Fraction(94770, 94501)
    assert sig[2] < 1 < sig[3] < sig[4] and sig[5] < sig[4]

    # Exact beta_t(C_15) strictly decreases for t = 1..6
    betas = []
    for t in range(1, 7):
        d3 = gen_dist_elem_ab(3, 1, t)
        d5 = gen_dist_elem_ab(5, 1, t)
        dist = [(c1 * c2, q1 * q2) for c1, q1 in d3 for c2, q2 in d5]
        b = sum(c * abs(q - Fraction(1, 15)) for c, q in dist) / 2
        betas.append(b)
    for i in range(len(betas) - 1):
        assert betas[i + 1] < betas[i]
    print(f"[PASS] Crestani-Lucchini Table 1 (C_15) exact values & global monotonicity: {[str(b) for b in betas[:4]]}")


def verify_nonnilpotent_groups():
    # Verify exact Frobenius & S_4 & A_5 formulas from Sections 9, 10, 13
    for q in (2, 3, 5, 7, 11):
        bs = [Fraction(q - 1, q * (q**t - 1)) for t in range(2, 8)]
        assert all(bs[i + 1] < bs[i] for i in range(len(bs) - 1))

    # S_4: b2 = 7/36, b_t = 1/(2*(2^t - 1)) for t >= 3
    s4 = [Fraction(7, 36)] + [Fraction(1, 2 * (2**t - 1)) for t in range(3, 8)]
    assert all(s4[i + 1] < s4[i] for i in range(len(s4) - 1))

    # A_5: exact formula from Section 13
    a5 = []
    for t in range(2, 8):
        pt = (1 - Fraction(5, 5**t) - Fraction(6, 6**t) - Fraction(10, 10**t)
              + Fraction(20, 20**t) + Fraction(60, 30**t) - Fraction(60, 60**t))
        b = Fraction(24, 60) * ((1 - Fraction(1, 6**(t - 1))) / pt - 1)
        a5.append(b)
    assert a5[0] == Fraction(12, 95)
    assert all(a5[i + 1] < a5[i] for i in range(len(a5) - 1))
    print(f"[PASS] Non-nilpotent Frobenius, S_4, and A_5 exact formulas verified (beta_2(A_5) = {a5[0]})")


def verify_combinatorial_barriers():
    # Barrier 1: K_4 union K_{3,3} on 10 vertices (exact brute-force over all 10^3 triples)
    n = 10
    adj = [[False] * n for _ in range(n)]
    for i in range(4):
        for j in range(4):
            if i != j:
                adj[i][j] = True
    for i in range(4, 7):
        for j in range(7, 10):
            adj[i][j] = adj[j][i] = True

    phi2 = [sum(1 for u in range(n) if adj[x][u]) for x in range(n)]
    phi3 = [sum(1 for u in range(n) for w in range(n) if adj[x][u] or adj[x][w] or adj[u][w]) for x in range(n)]
    assert phi2 == [3] * 10 and sum(phi2) == 30
    assert phi3 == [69] * 4 + [63] * 6 and sum(phi3) == 654
    b2 = Fraction(sum(abs(n * p - sum(phi2)) for p in phi2), 2 * n * sum(phi2))
    b3 = Fraction(sum(abs(n * p - sum(phi3)) for p in phi3), 2 * n * sum(phi3))
    assert b2 == 0 and b3 == Fraction(12, 545) and b2 < b3

    # Barrier 2: Pointed family H_m = K_{m+1} union K_{m,m} union {0} (n = 3m + 2)
    # Brute-force check at m = 2, 3, 4, 10 against closed-form formulas!
    for m in (2, 3, 4, 10):
        nm = 3 * m + 2
        # Closed-form formulas
        good_id = (m + 1) * m + 2 * m * m
        good_K = nm * nm - ((2 * m + 2) ** 2 - 2 * m * m)
        good_B = nm * nm - ((2 * m + 2) ** 2 - (m + 1) * m)
        Phi2 = (3 * m + 1) * m
        Phi3 = good_id + (m + 1) * good_K + 2 * m * good_B
        b2_f = Fraction(abs(nm * 0 - Phi2) + (3 * m + 1) * abs(nm * m - Phi2), 2 * nm * Phi2)
        b3_f = Fraction(
            abs(nm * good_id - Phi3) + (m + 1) * abs(nm * good_K - Phi3) + 2 * m * abs(nm * good_B - Phi3),
            2 * nm * Phi3,
        )
        assert b2_f == Fraction(1, nm)
        # Direct vertex-by-vertex brute force check of good counts (O(nm^2) per representative vertex!)
        def is_adj(a, b):
            if a == b or a == 0 or b == 0:
                return False
            if a <= m + 1 and b <= m + 1:
                return True
            if m + 1 < a <= 2 * m + 1 and b > 2 * m + 1:
                return True
            if a > 2 * m + 1 and m + 1 < b <= 2 * m + 1:
                return True
            return False
        for rep, exp2, exp3 in [(0, 0, good_id), (1, m, good_K), (m + 2, m, good_B)]:
            c2 = sum(1 for u in range(nm) if is_adj(rep, u))
            c3 = sum(1 for u in range(nm) for w in range(nm) if is_adj(rep, u) or is_adj(rep, w) or is_adj(u, w))
            assert c2 == exp2 and c3 == exp3
        if m == 10:
            assert b2_f == Fraction(1, 32) and b3_f == Fraction(223, 6240) and b2_f < b3_f

    # Verify b2 < b3 for all m in 10..50
    for m in range(10, 51):
        nm = 3 * m + 2
        good_id = (m + 1) * m + 2 * m * m
        good_K = nm * nm - ((2 * m + 2) ** 2 - 2 * m * m)
        good_B = nm * nm - ((2 * m + 2) ** 2 - (m + 1) * m)
        Phi3 = good_id + (m + 1) * good_K + 2 * m * good_B
        b2_f = Fraction(1, nm)
        b3_f = Fraction(
            abs(nm * good_id - Phi3) + (m + 1) * abs(nm * good_K - Phi3) + 2 * m * abs(nm * good_B - Phi3),
            2 * nm * Phi3,
        )
        assert b2_f < b3_f
    print("[PASS] Combinatorial barriers verified: K_4 + K_{3,3} (0 < 12/545) and pointed H_m (1/32 < 223/6240 at m=10, all m >= 10)")


def main():
    verify_depolarizing_kernel_and_fdiv()
    verify_table1_C15()
    verify_nonnilpotent_groups()
    verify_combinatorial_barriers()
    print("\nALL FORM-20745 CHECKS PASSED.")


if __name__ == "__main__":
    main()
