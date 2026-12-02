#!/usr/bin/env python3
"""
Exact verification script for FORM-21098:
Resolution of Section 2 Open Problem in S. Cabello,
"Some Open Problems in Computational Geometry", MFCS 2020, LIPIcs 170, pp. 2:1-2:6,
doi:10.4230/LIPIcs.MFCS.2020.2.

Verifies the parameterized reduction from #Multicolored-k-Clique (and Multicolored-k-Clique)
to computing / deciding the expected volume of the bounding box of a stochastic point set
in R^{2k}:
  1. Pairwise distinctness and exact cardinality of the constructed point set P_U ∪ {o}.
  2. Exact equality between brute-force subset expectation
       E[Vol(BB(R))] = sum_{R <= P_U} Pr[R] * prod_j (max_{p in R u {o}} p_j - min_{p in R u {o}} p_j)
     and the inclusion-exclusion grid-cell formula.
  3. Exact base-B extraction:
       B^{|P_U|} * E[Vol(BB(R))] == F(U) (mod B)  for every B > N^{2|U|},
     where F(U) = sum_{S <= U} (N(N-1)/2)^{|U|-|S|} * #Cliques(G, S).
  4. Exact Mobius inversion over U <= [k]:
       sum_{U <= [k]} (-N(N-1)/2)^{k - |U|} * F(U) == #MulticoloredCliques_k(G).
  5. Exact binary-search recovery of B^{|P_U|} * E[Vol(BB(R))] using ONLY decision queries
     "is E[Vol(BB(R))] >= tau?", with O((|P_U| + 1) * k * log N) queries.
  6. Exact equivalence with constant-probability (pi = 1/2) reduction via M-fold point copies
     (2^M > N^{2k}).

Uses Python standard library only (fractions.Fraction, itertools, math).
"""

from fractions import Fraction
from itertools import combinations, product
import math


def build_points(k, N, edges, U):
    """
    Build the non-origin point set P_U subset {0, ..., N}^{2|U|} for a color subset U <= range(k).
    edges is a set of tuples (i, u, j, v) with 0 <= i < j < k and u, v in range(N).
    Returns (d, points_list), where d = 2 * len(U).
    """
    U = sorted(U)
    u_len = len(U)
    d = 2 * u_len
    pos = {r: idx for idx, r in enumerate(U)}
    pts = []

    # 1. Axis-ceiling points e^(c) (N in coordinate c, 0 elsewhere)
    for c in range(d):
        v = [0] * d
        v[c] = N
        pts.append(tuple(v))

    # 2. Staircase points A_{r, t} for r in U, t in {0, ..., N-2}
    #    coord 2*idx = t + 1, coord 2*idx + 1 = N - 1 - t
    for idx in range(u_len):
        for t in range(N - 1):
            v = [0] * d
            v[2 * idx] = t + 1
            v[2 * idx + 1] = N - 1 - t
            pts.append(tuple(v))

    # 3. Non-edge points p(i, u, j, v) for i < j in U with (i, u, j, v) not in edges
    for a in range(u_len):
        for b in range(a + 1, u_len):
            i, j = U[a], U[b]
            for u in range(N):
                for w in range(N):
                    if (i, u, j, w) not in edges:
                        v = [0] * d
                        v[2 * a] = u
                        v[2 * a + 1] = N - 1 - u
                        v[2 * b] = w
                        v[2 * b + 1] = N - 1 - w
                        pts.append(tuple(v))

    return d, pts


def expected_vol_bruteforce(d, pts, pi):
    """
    Exact rational expected bounding-box volume E[Vol(BB(R u {o}))]
    over all 2^{|pts|} subsets R <= pts, where o = (0,...,0) has prob 1
    and each p in pts has independent inclusion prob pi (Fraction).
    """
    if d == 0:
        return Fraction(1, 1)
    m = len(pts)
    q = Fraction(1, 1) - pi
    total = Fraction(0, 1)
    for mask in range(1 << m):
        prob = Fraction(1, 1)
        maxc = [0] * d
        for idx in range(m):
            if (mask >> idx) & 1:
                prob *= pi
                p = pts[idx]
                for c in range(d):
                    if p[c] > maxc[c]:
                        maxc[c] = p[c]
            else:
                prob *= q
        vol = 1
        for c in range(d):
            vol *= maxc[c]
        total += prob * vol
    return total


def expected_vol_ie_scaled(d, N, pts, B):
    """
    Exact integer B^{|pts|} * E[Vol(BB(R u {o}))] computed via the grid-cell
    inclusion-exclusion identity:
      sum_{a in {0..N-1}^d} sum_{J <= [d]} (-1)^{|J|} * B^{|{p in pts : forall j in J, p_j <= a_j}|}.
    """
    if d == 0:
        return 1
    total = 0
    for a in product(range(N), repeat=d):
        for jmask in range(1 << d):
            J = [j for j in range(d) if (jmask >> j) & 1]
            dom = sum(1 for p in pts if all(p[j] <= a[j] for j in J))
            sign = -1 if (len(J) % 2 == 1) else 1
            total += sign * (B ** dom)
    return total


def count_cliques_on_subset(N, edges, S):
    """Direct exact count of multicolored |S|-cliques on color subset S."""
    S = sorted(S)
    cnt = 0
    for tup in product(range(N), repeat=len(S)):
        ok = True
        for a in range(len(S)):
            for b in range(a + 1, len(S)):
                if (S[a], tup[a], S[b], tup[b]) not in edges:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
    return cnt


def binary_search_exact_scaled(d, N, m, B, true_scaled_val):
    """
    Simulate exact recovery of V = B^m * E[Vol(BB(R))] using ONLY decision queries
    oracle(tau) := (E[Vol(BB(R))] >= tau).
    """
    lo = 0
    hi = (N ** d) * (B ** m)
    queries = 0
    while lo < hi:
        mid = (lo + hi + 1) // 2
        tau = Fraction(mid, B ** m)
        # Decision query: is true_scaled_val / B^m >= tau ?
        queries += 1
        if Fraction(true_scaled_val, B ** m) >= tau:
            lo = mid
        else:
            hi = mid - 1
    assert lo == true_scaled_val
    max_queries = math.ceil(math.log2((N ** d) * (B ** m) + 1)) + 1
    assert queries <= max_queries
    return lo, queries


def verify_graph_instance(name, k, N, edges, run_bruteforce=False):
    B = N ** (2 * k) + 1
    T = N * (N - 1) // 2
    true_k_cliques = count_cliques_on_subset(N, edges, range(k))

    F_vals = {}
    total_queries = 0
    for umask in range(1 << k):
        U = [r for r in range(k) if (umask >> r) & 1]
        if not U:
            F_vals[umask] = 1
            continue
        d, pts = build_points(k, N, edges, U)
        origin = (0,) * d
        # Verify pairwise distinctness (including origin) for N >= 2
        if N >= 2:
            assert origin not in pts, f"Origin duplicated in {name}, U={U}"
            assert len(pts) == len(set(pts)), f"Duplicate point in {name}, U={U}"

        # Exact expected size bound
        m = len(pts)
        assert m <= d + len(U) * (N - 1) + (len(U) * (len(U) - 1) // 2) * (N * N)

        # Compute exact scaled expectation via inclusion-exclusion
        V_ie = expected_vol_ie_scaled(d, N, pts, B)
        assert 0 <= V_ie <= (N ** d) * (B ** m)

        # Cross-check against full 2^m brute-force subset sum when small
        if run_bruteforce and m <= 14:
            pi = Fraction(B - 1, B)
            ev_bf = expected_vol_bruteforce(d, pts, pi)
            assert ev_bf * (B ** m) == V_ie, f"Brute-force mismatch on {name}, U={U}"

        # Recover V via decision-oracle binary search
        V_rec, qcnt = binary_search_exact_scaled(d, N, m, B, V_ie)
        total_queries += qcnt
        F_U = V_rec % B

        # Cross-check F(U) against direct clique-polynomial formula
        F_expected = 0
        for smask in range(1 << len(U)):
            S = [U[idx] for idx in range(len(U)) if (smask >> idx) & 1]
            F_expected += (T ** (len(U) - len(S))) * count_cliques_on_subset(N, edges, S)
        assert F_U == F_expected, f"F(U) mismatch on {name}, U={U}: {F_U} != {F_expected}"
        F_vals[umask] = F_U

    # Mobius inversion over U <= [k]
    mobius_sum = 0
    for umask in range(1 << k):
        u_size = bin(umask).count("1")
        mobius_sum += ((-T) ** (k - u_size)) * F_vals[umask]

    assert mobius_sum == true_k_cliques, (
        f"Mobius inversion failed on {name}: got {mobius_sum}, expected {true_k_cliques}"
    )
    print(
        f"[PASS] {name}: k={k}, N={N}, |E|={len(edges)}, "
        f"#cliques={true_k_cliques}, B={B}, decision_queries={total_queries}"
    )


def verify_half_prob_duplication():
    """Verify M-fold point duplication gives exact pi = 1/2 equivalence on a k=2, N=2 graph."""
    k, N = 2, 2
    edges = {(0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 1, 1)}  # 3 multicolored 2-cliques
    U = [0, 1]
    d, pts = build_points(k, N, edges, U)
    M = math.ceil(math.log2(N ** (2 * k) + 1))  # 2^5 = 32 > 16
    B2 = 1 << M
    assert B2 > N ** d
    V_B2 = expected_vol_ie_scaled(d, N, pts, B2)
    # Build duplicated point list (each point repeated M times with pi = 1/2)
    # Note: 2^{M*m} * E_{1/2}[Vol(BB)] equals B2^m * E_{1 - 1/B2}[Vol(BB)] identically.
    # For small m=7, M=5 -> 35 points would be huge to brute-force; test M=2 (B2=4) directly on brute force!
    M_small = 2
    dup_pts = [p for p in pts for _ in range(M_small)]
    ev_half = expected_vol_bruteforce(d, dup_pts, Fraction(1, 2))
    ev_pow = expected_vol_bruteforce(d, pts, Fraction(3, 4))
    assert ev_half == ev_pow, f"Duplication mismatch: {ev_half} != {ev_pow}"
    assert V_B2 % B2 == 3 + 2 * 1 + 2 * 1 + 1 * 1  # c({0,1})=3, c({0})=2, c({1})=2, c(empty)=1, T=1
    print(
        f"[PASS] Constant pi=1/2 M-fold duplication verified identically "
        f"(ev_half = ev_{{3/4}} = {ev_half}; B=2^{M}={B2} extracts F({U}) = {V_B2 % B2})."
    )


def main():
    # 1. k=2, N=2 with full brute-force cross-check (0, 1, 3, 4 cliques)
    verify_graph_instance("k2_N2_empty", 2, 2, set(), run_bruteforce=True)
    verify_graph_instance("k2_N2_single", 2, 2, {(0, 1, 1, 0)}, run_bruteforce=True)
    verify_graph_instance(
        "k2_N2_three", 2, 2, {(0, 0, 1, 0), (0, 0, 1, 1), (0, 1, 1, 1)}, run_bruteforce=True
    )
    verify_graph_instance(
        "k2_N2_complete",
        2,
        2,
        {(0, u, 1, v) for u in range(2) for v in range(2)},
        run_bruteforce=True,
    )

    # 2. k=2, N=3 (d=4, B=82)
    edges_23 = {(0, 0, 1, 1), (0, 1, 1, 2), (0, 2, 1, 0), (0, 2, 1, 2)}
    verify_graph_instance("k2_N3_four_edges", 2, 3, edges_23, run_bruteforce=True)

    # 3. k=3, N=2 (d=6, B=65) with 0, 1, and 2 triangles!
    edges_32_no_tri = {
        (0, 0, 1, 0), (0, 1, 1, 1),
        (1, 0, 2, 1), (1, 1, 2, 0),
        (0, 0, 2, 0), (0, 1, 2, 1),
    }
    verify_graph_instance("k3_N2_no_triangle", 3, 2, edges_32_no_tri, run_bruteforce=False)

    edges_32_one_tri = edges_32_no_tri | {(1, 0, 2, 0)}  # creates (0, 0, 0) triangle
    verify_graph_instance("k3_N2_one_triangle", 3, 2, edges_32_one_tri, run_bruteforce=False)

    edges_32_two_tri = edges_32_one_tri | {(1, 1, 2, 1)}  # creates (1, 1, 1) triangle too
    verify_graph_instance("k3_N2_two_triangles", 3, 2, edges_32_two_tri, run_bruteforce=False)

    # 4. Constant pi = 1/2 M-fold duplication check
    verify_half_prob_duplication()

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
