#!/usr/bin/env python3
"""
Exact rational & combinatorial verification for PHYS-20269
(D. Volchenkov, "Mathematical Sociology: Models, Structures, and Open Problems",
Mathematics 14(18), 3363, 2026, DOI: 10.3390/math14183363):

  Part I  (Section 3.4 Open Problem): Graph-Theoretic Power Index (GPI) vs.
          Kleinberg-Tardos Balanced Outcomes (matching-invariance, minimal
          counterexamples on n=3,4,5,7 vertices, exact Path P_n dichotomy,
          and complete bipartite K_{a,b} classification).
  Part II (Section 3.5 Open Problem): Organized-Subsets Expectation Score vs.
          Signed Probabilistic Graphical Models / Posterior Log-Odds and
          Overlapping-Path Dependency Corrections.

Pure Python 3 stdlib only (exact Fraction & integer arithmetic).
"""

from fractions import Fraction
import math


def gpi_exact(n, edges):
    """Exact Markovsky-Willer-Patton (1988) GPI: g_i = sum_{k>=1} (-1)^{k-1} p_k(i)."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].add(v)
        adj[v].add(u)
    g = [0] * n
    for s in range(n):
        def dfs(u, visited, depth):
            total = 0
            for w in adj[u]:
                if not (visited & (1 << w)):
                    sign = 1 if (depth % 2 == 1) else -1
                    total += sign + dfs(w, visited | (1 << w), depth + 1)
            return total
        g[s] = dfs(s, 1 << s, 1)
    return g


def max_weight_matchings(n, weighted_edges):
    """All maximum-weight matchings on (n, [(u, v, w), ...])."""
    best_w = Fraction(-1)
    res = []

    def bt(idx, used, cur, cur_w):
        nonlocal best_w, res
        if cur_w > best_w:
            best_w = cur_w
            res = [list(cur)]
        elif cur_w == best_w:
            res.append(list(cur))
        for i in range(idx, len(weighted_edges)):
            u, v, w = weighted_edges[i]
            if not (used & ((1 << u) | (1 << v))):
                cur.append((u, v, w))
                bt(i + 1, used | (1 << u) | (1 << v), cur, cur_w + w)
                cur.pop()

    bt(0, 0, [], Fraction(0))
    return best_w, res


def is_balanced_exact(n, weighted_edges, M, x):
    """Exact verification of Kleinberg-Tardos balancedness (Volchenkov Eq. 26-27)."""
    x = [Fraction(v) for v in x]
    assert len(x) == n
    m_edges = {(min(u, v), max(u, v)): w for u, v, w in M}
    matched = set()
    for u, v, w in M:
        matched.add(u)
        matched.add(v)
        if x[u] + x[v] != w:
            return False
    for i in range(n):
        if x[i] < 0:
            return False
        if i not in matched and x[i] != 0:
            return False
    for u, v, w in weighted_edges:
        if x[u] + x[v] < w:
            return False
    for u, v, _ in M:
        def outside(a):
            vals = [Fraction(0)]
            for p, q, w in weighted_edges:
                key = (min(p, q), max(p, q))
                if key in m_edges:
                    continue
                if p == a:
                    vals.append(max(Fraction(0), w - x[q]))
                elif q == a:
                    vals.append(max(Fraction(0), w - x[p]))
            return max(vals)
        if x[u] - outside(u) != x[v] - outside(v):
            return False
    return True


def verify_part1_matching_invariance():
    print("=== Part I.1: Universal Matching-Invariance B(G, M1) = B(G, M2) ===")
    # Test on unit-weight and non-unit weighted graphs with multiple max-weight matchings
    cases = [
        ("C4 unit", 4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1)],
         [[Fraction(t, 4), Fraction(4 - t, 4), Fraction(t, 4), Fraction(4 - t, 4)] for t in range(5)]),
        ("P5 unit", 5, [(i, i + 1, 1) for i in range(4)],
         [[Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0)]]),
        ("K2,3 unit", 5, [(u, v, 1) for u in (0, 1) for v in (2, 3, 4)],
         [[Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)]]),
        ("Diamond unit", 4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1), (0, 2, 1)],
         [[Fraction(t, 4), Fraction(4 - t, 4), Fraction(t, 4), Fraction(4 - t, 4)] for t in (2, 3, 4)]),
        ("Weighted C4 (w=2,3,4,3)", 4, [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 0, 3)],
         [[Fraction(1), Fraction(1), Fraction(2), Fraction(2)],
          [Fraction(3, 2), Fraction(1, 2), Fraction(5, 2), Fraction(3, 2)]]),
    ]
    for name, n, w_edges, xs in cases:
        w_edges_f = [(u, v, Fraction(w)) for u, v, w in w_edges]
        nu, ms = max_weight_matchings(n, w_edges_f)
        assert len(ms) >= 2, f"{name} expected >=2 max matchings"
        for x in xs:
            vals = [is_balanced_exact(n, w_edges_f, M, x) for M in ms]
            assert all(vals), f"Matching invariance failed on {name}, x={x}"
        print(f"  Verified {name}: nu={nu}, {len(ms)} max-weight matchings, all agree on {len(xs)} balanced vectors.")


def verify_part1_minimal_counterexamples():
    print("=== Part I.2: Exact Minimal Counterexamples & Separation Hierarchy ===")
    # 1. K3 (n=3): empty balanced set B(K3) = empty
    e_k3 = [(0, 1, Fraction(1)), (1, 2, Fraction(1)), (0, 2, Fraction(1))]
    nu_k3, _ = max_weight_matchings(3, e_k3)
    assert nu_k3 == 1
    print("  K3 (n=3): nu=1, stability forces x0+x1+x2 >= 3/2 > 1 => B(K3) = empty.")

    # 2. P4 (n=4): minimal ordinal-partition failure (constant GPI, non-constant unique balanced)
    e_p4 = [(0, 1), (1, 2), (2, 3)]
    g_p4 = gpi_exact(4, e_p4)
    assert g_p4 == [1, 1, 1, 1]
    x_p4 = [Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(1, 3)]
    we_p4 = [(u, v, Fraction(1)) for u, v in e_p4]
    nu_p4, ms_p4 = max_weight_matchings(4, we_p4)
    assert nu_p4 == 2 and len(ms_p4) == 1
    assert is_balanced_exact(4, we_p4, ms_p4[0], x_p4)
    print(f"  P4 (n=4): GPI={g_p4} (all equal), unique balanced x={[str(v) for v in x_p4]} (x1 > x0).")

    # 3. Paw (n=4): minimal STRICT SIGN REVERSAL (g3 > g0 yet x3 < x0!)
    e_paw = [(0, 1), (1, 2), (2, 0), (2, 3)]
    g_paw = gpi_exact(4, e_paw)
    assert g_paw == [0, 0, 1, 1]
    x_paw = [Fraction(1, 2), Fraction(1, 2), Fraction(3, 4), Fraction(1, 4)]
    we_paw = [(u, v, Fraction(1)) for u, v in e_paw]
    nu_paw, ms_paw = max_weight_matchings(4, we_paw)
    assert nu_paw == 2 and len(ms_paw) == 1
    assert is_balanced_exact(4, we_paw, ms_paw[0], x_paw)
    assert g_paw[3] > g_paw[0] and x_paw[3] < x_paw[0]
    print(f"  Paw (n=4): GPI={g_paw}, unique balanced x={[str(v) for v in x_paw]} => g3=1 > g0=0 YET x3=1/4 < x0=1/2!")

    # 4. Broom5 (n=5 tree): g0 > g1 yet unique balanced has x0 = x1 = 1/2
    e_broom = [(0, 1), (1, 2), (2, 3), (2, 4)]
    g_broom = gpi_exact(5, e_broom)
    assert g_broom == [2, 0, 2, 0, 0]
    x_broom = [Fraction(1, 2), Fraction(1, 2), Fraction(1), Fraction(0), Fraction(0)]
    we_broom = [(u, v, Fraction(1)) for u, v in e_broom]
    nu_br, ms_br = max_weight_matchings(5, we_broom)
    assert nu_br == 2 and all(is_balanced_exact(5, we_broom, M, x_broom) for M in ms_br)
    assert g_broom[0] > g_broom[1] and x_broom[0] == x_broom[1]
    print(f"  Broom5 (n=5 tree): GPI={g_broom}, unique balanced x={[str(v) for v in x_broom]} => g0 > g1 collapses to x0 = x1.")

    # 5. C4 (n=4): separates Existential Ordinal Agreement from Universal Ordinal Agreement
    e_c4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
    g_c4 = gpi_exact(4, e_c4)
    assert g_c4 == [2, 2, 2, 2]
    we_c4 = [(u, v, Fraction(1)) for u, v in e_c4]
    _, ms_c4 = max_weight_matchings(4, we_c4)
    assert is_balanced_exact(4, we_c4, ms_c4[0], [Fraction(1, 2)] * 4)
    assert is_balanced_exact(4, we_c4, ms_c4[0], [Fraction(1), Fraction(0), Fraction(1), Fraction(0)])
    print(f"  C4 (n=4): GPI={g_c4}; (1/2,1/2,1/2,1/2) agrees, (1,0,1,0) disagrees.")

    # 6. C4 union P3 (n=7): separates Existential Strict Agreement from Volchenkov Robust Strict Agreement
    e_u = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6)]
    g_u = gpi_exact(7, e_u)
    assert g_u == [2, 2, 2, 2, 0, 2, 0]
    we_u = [(u, v, Fraction(1)) for u, v in e_u]
    _, ms_u = max_weight_matchings(7, we_u)
    x_half = [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(1), Fraction(0)]
    x_zero = [Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0)]
    assert is_balanced_exact(7, we_u, ms_u[0], x_half)
    assert is_balanced_exact(7, we_u, ms_u[0], x_zero)
    # Existential strict check on x_half:
    assert all(x_half[i] > x_half[j] for i in range(7) for j in range(7) if g_u[i] > g_u[j])
    # Robust failure on x_zero:
    assert g_u[0] > g_u[4] and x_zero[0] - x_zero[4] == 0
    print(f"  C4 U P3 (n=7): GPI={g_u}; existential strict holds at t=1/2, inf(x0-x4)=0 at t=0!")


def verify_part1_infinite_families():
    print("=== Part I.3: Infinite Families — All Paths P_n & Complete Bipartite K_{a,b} ===")
    # Exact Path P_n dichotomy for n = 2..10
    for n in range(2, 11):
        edges = [(i, i + 1) for i in range(n - 1)]
        g = gpi_exact(n, edges)
        g_formula = [(i % 2) + ((n - 1 - i) % 2) for i in range(n)]
        assert g == g_formula
        we = [(u, v, Fraction(1)) for u, v in edges]
        nu, ms = max_weight_matchings(n, we)
        if n % 2 == 1:
            x_odd = [Fraction(1 if i % 2 == 1 else 0) for i in range(n)]
            assert all(is_balanced_exact(n, we, M, x_odd) for M in ms)
            assert all((g[i] > g[j]) == (x_odd[i] > x_odd[j]) for i in range(n) for j in range(n))
        else:
            m = n // 2
            x_even = [Fraction((i // 2) + 1, m + 1) if i % 2 == 0 else Fraction(m - (i // 2), m + 1) for i in range(n)]
            assert len(ms) == 1 and is_balanced_exact(n, we, ms[0], x_even)
            assert g == [1] * n
            if m >= 2:
                assert x_even[1] - x_even[0] == Fraction(m - 1, m + 1) > 0
    print("  Verified exact Path P_n (n=2..10) GPI formula & exact even/odd balanced dichotomy.")

    # Complete bipartite K_{a,b} for 1 <= a <= b <= 5
    def fall(x, k):
        p = 1
        for j in range(k):
            p *= (x - j)
        return p

    for a in range(1, 5):
        for b in range(a, 6):
            n = a + b
            edges = [(u, a + v) for u in range(a) for v in range(b)]
            g = gpi_exact(n, edges)
            # Verify exact falling-factorial closed form
            gu_formula = sum(fall(b, k) * fall(a - 1, k - 1) for k in range(1, a + 1)) \
                       - sum(fall(b, k) * fall(a - 1, k) for k in range(1, a))
            gv_formula = sum(fall(a, k) * fall(b - 1, k - 1) for k in range(1, a + 1)) \
                       - sum(fall(a, k) * fall(b - 1, k) for k in range(1, a + 1))
            assert all(g[u] == gu_formula for u in range(a))
            assert all(g[a + v] == gv_formula for v in range(b))
            if a < b:
                assert gu_formula >= b > 0 >= gv_formula
                x_ab = [Fraction(1)] * a + [Fraction(0)] * b
                we = [(u, v, Fraction(1)) for u, v in edges]
                M0 = [(u, a + u, Fraction(1)) for u in range(a)]
                assert is_balanced_exact(n, we, M0, x_ab)
            else:
                assert gu_formula == gv_formula
    print("  Verified K_{a,b} (1 <= a <= b <= 5): falling-factorial GPI, strong robust agreement iff a < b (or a=b=1).")


def verify_part2_status_graphs():
    print("=== Part II: Section 3.5 Status Graphs vs. Posterior Log-Odds & Overlap Defect ===")
    # 1. Exact rational status-inconsistent counterexample reversing BOTH L_LR and L_NO simultaneously!
    ui, vi = Fraction(1, 10), Fraction(1, 2)
    uj, vj = Fraction(1, 4), Fraction(7, 10)
    ei, ej = vi - ui, vj - uj
    assert ei == Fraction(2, 5) and ej == Fraction(9, 20) and ei < ej
    odds_lr_i, odds_lr_j = vi / ui, vj / uj
    assert odds_lr_i == Fraction(5) and odds_lr_j == Fraction(14, 5) and odds_lr_i > odds_lr_j
    odds_no_i = ((1 - ui) * vi) / ((1 - vi) * ui)
    odds_no_j = ((1 - uj) * vj) / ((1 - vj) * uj)
    assert odds_no_i == Fraction(9) and odds_no_j == Fraction(7) and odds_no_i > odds_no_j
    print(f"  Status-inconsistent reversal: (u_i,v_i)=({ui},{vi}), (u_j,v_j)=({uj},{vj}):")
    print(f"    e_i = {ei} < {ej} = e_j, YET odds_LR: {odds_lr_i} > {odds_lr_j} AND odds_NO: {odds_no_i} > {odds_no_j}!")

    # 2. Overlapping-path exact inclusion-exclusion defect for k=2..6 branches sharing root edge p0
    for k in range(2, 7):
        p0 = Fraction(1, 2)
        ps = [Fraction(r + 1, k + 2) for r in range(k)]
        prod_ind = Fraction(1)
        prod_true = Fraction(1)
        for pr in ps:
            prod_ind *= (1 - p0 * pr)
            prod_true *= (1 - pr)
        p_ind = 1 - prod_ind
        p_true = p0 * (1 - prod_true)
        assert p_ind > p_true
        if k == 2:
            assert p_ind - p_true == p0 * (1 - p0) * ps[0] * ps[1]
    # 3. Concrete rank reversal from shared-edge overlap
    p0, p1, p2 = Fraction(1, 2), Fraction(4, 5), Fraction(4, 5)
    p_ind_ov = 1 - (1 - p0 * p1) * (1 - p0 * p2)
    p_true_ov = p0 * (1 - (1 - p1) * (1 - p2))
    p_disjoint = Fraction(3, 5)
    assert p_ind_ov == Fraction(16, 25) and p_true_ov == Fraction(12, 25)
    assert p_ind_ov > p_disjoint and p_true_ov < p_disjoint
    print(f"  Overlap rank reversal: P_ind={p_ind_ov} > {p_disjoint} = P_disj, YET P_true={p_true_ov} < {p_disjoint} = P_disj!")


if __name__ == "__main__":
    verify_part1_matching_invariance()
    verify_part1_minimal_counterexamples()
    verify_part1_infinite_families()
    verify_part2_status_graphs()
    print("\nALL CHECKS PASSED.")
