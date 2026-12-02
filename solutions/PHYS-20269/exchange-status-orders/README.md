# Exchange-Network Power vs. Balanced Outcomes and Status-Graph Aggregation vs. Posterior Log-Odds (`PHYS-20269`)

## Abstract

We formally resolve two explicit mathematical open problems posed in Dimitri Volchenkov, *"Mathematical Sociology: Models, Structures, and Open Problems"* (*Mathematics* **14**(18), 3363, 2026; DOI `10.3390/math14183363`):

1. **Section 3.4 Open Problem (Eqs. 25–27) — Graph-Theoretic Power Index (GPI) vs. Kleinberg–Tardos Balanced Outcomes:**
   - **Universal Matching-Invariance Theorem:** For *every* finite weighted undirected graph $G = (V, E, w)$ ($w \ge 0$) and *every* pair of maximum-weight matchings $M_1, M_2 \in \mathcal{M}_{\max}(G)$, $B(G, M_1) = B(G, M_2) = B(G)$. Matching-conditioned ordinal agreement therefore collapses identically to global $B(G)$ agreement on every weighted graph.
   - **Minimal Counterexamples & Complete Separation Hierarchy:** We establish the exact minimal separations across all agreement regimes: $B(K_3) = \emptyset$ ($n = 3$); $P_4$ ($n = 4$) has constant GPI $(1,1,1,1)$ yet unique balanced payoff $(1/3, 2/3, 2/3, 1/3)$; the 4-vertex **Paw graph** achieves strict sign reversal ($g_3 = 1 > 0 = g_0$ yet $x_3 = 1/4 < 1/2 = x_0$ in the unique balanced outcome); the 5-vertex **Broom tree** collapses $g_0 = 2 > 0 = g_1$ to $x_0 = x_1 = 1/2$; $C_4$ ($n = 4$) separates existential from universal ordinal agreement; and $C_4 \sqcup P_3$ ($n = 7$) separates existential strict agreement ($t = 1/2$) from Volchenkov's robust strict agreement ($g_0 > g_4$ with $\inf_{x \in B(G)} (x_0 - x_4) = 0$ at $t = 0$).
   - **Complete Infinite-Family Classifications:** We prove the exact closed-form GPI $g_i(P_n) = (i \bmod 2) + ((n - 1 - i) \bmod 2)$ and establish the exact path dichotomy: $P_n$ ($n \ge 2$) admits ordinal agreement if and only if $n = 2$ or $n$ is odd (every odd path $P_{2m+1}$ satisfies strong robust agreement with uniform margin $1$, while every even path $P_{2m}$, $m \ge 1$, has unique harmonic balanced vector $x_{2k} = \frac{k+1}{m+1},\ x_{2k+1} = \frac{m-k}{m+1}$). For complete bipartite graphs $K_{a, b}$ ($1 \le a \le b$), every strictly unbalanced $K_{a, b}$ ($1 \le a < b$, including all stars $K_{1, m}$) satisfies $g_u \ge b > 0 \ge g_v$ and strong robust agreement with margin $1$, whereas every balanced $K_{a, a}$ ($a \ge 2$) separates existential from universal ordinal agreement.

2. **Section 3.5 Open Problem (Eq. 28) — Organized-Subsets Expectation Score vs. Signed Probabilistic Graphical Models, Posterior Log-Odds, and Path-Overlap Corrections:**
   - We construct both canonical normalized signed probabilistic graphical models with explicit latent Bernoulli path activations — the independent multiplicative likelihood-ratio model $L_{\mathrm{LR}}(u, v) = \log(v / u)$ and the normalized single-sign opposing noisy-OR model $L_{\mathrm{NO}}(u, v) = \log\frac{(1 - u) v}{(1 - v) u}$ — and compare them against the organized-subsets score $e(u, v) = (1 - u) - (1 - v) = v - u$.
   - **Exact Positive Regimes:** Exact sign agreement holds across all univalent (consistent one-sign) status graphs ($v_1 = v_2 \in (0, 1]$) and all Pareto-ordered profiles ($u_1 \le u_2,\ v_1 \ge v_2$, at least one strict).
   - **Status-Inconsistent Disagreement:** On status-inconsistent profiles ($u, v \in (0, 1)$), $(u_i, v_i) = (1/10, 1/2)$ vs. $(u_j, v_j) = (1/4, 7/10)$ simultaneously reverses $e$ ($2/5 < 9/20$) against *both* $L_{\mathrm{LR}}$ ($\log 5 > \log(14/5)$) and $L_{\mathrm{NO}}$ ($\log 9 > \log 7$); moreover, local rank reversal against $L_{\mathrm{LR}}$ exists at *every* asymmetric status-inconsistent point $(u_0, v_0) \in (0, 1)^2$ with $u_0 \neq v_0$.
   - **Overlapping-Path Dependency Defect:** For $k \ge 2$ positive paths sharing an initial edge with transmission probability $p_0 \in (0, 1)$ and conditionally independent tails $p_r \in (0, 1)$, ignoring overlap strictly overestimates activation for every $k \ge 2$ (exact defect $p_0(1 - p_0) p_1 p_2 > 0$ for $k = 2$) and reverses actor rankings ($16/25 > 3/5$ vs. $12/25 < 3/5$).

All theorems are machine-checked in Lean 4.36.0 (`ExchangeStatusOrders.lean`, zero `sorry`, standard axioms only) and cross-verified in exact rational arithmetic (`check.py`).

---

## 1. Problem Statement and Background

In *Mathematical Sociology: Models, Structures, and Open Problems* (*Mathematics* **14**(18), 3363, 2026), D. Volchenkov reconstructs classical formal sociological programs within a unified state–structure–transition–observation template and formulates explicit mathematical open problems in each family. Two concrete graph-theoretic and probabilistic open problems arise in Sections 3.4 and 3.5:

1. **Section 3.4 Open Problem (Exchange Networks — GPI vs. Balanced Outcomes, Eqs. 25–27):**
   Given a finite graph $G = (V, E)$ with edge pools $w_{ij}$ (unit weights $w_{ij} = 1$ in the unweighted benchmark), let $g_i = \sum_{k \ge 1} (-1)^{k-1} p_k(i)$ be the Markovsky–Willer–Patton (1988) Graph-Theoretic Power Index (alternating count of vertex-simple paths starting at $i$), and let $B(G) = \bigcup_{M \in \mathcal{M}_{\max}(G)} B(G, M)$ be the set of Kleinberg–Tardos (2008) balanced payoff vectors over all maximum-weight matchings $M \in \mathcal{M}_{\max}(G)$:
   $$x_i = 0 \ (i \notin V(M)), \qquad x_i + x_j = w_{ij} \ ((i, j) \in M), \qquad x_i + x_j \ge w_{ij} \ ((i, j) \in E),$$
   $$x_i - \alpha_i(x, M) = x_j - \alpha_j(x, M) \ ((i, j) \in M), \qquad \alpha_i(x, M) = \max\Bigl(\{0\} \cup \{(w_{ik} - x_k)_+ : (i, k) \in E \setminus M\}\Bigr).$$
   Volchenkov asks: *For which graph classes does the ordinal power partition induced by $g_i$ agree with the payoff ordering of balanced outcomes — either matching-conditioned, existentially, or robustly ($g_i > g_j \implies \inf_{x \in B(G)} (x_i - x_j) > 0$) — and what minimal counterexamples separate these cases?*

2. **Section 3.5 Open Problem (Status Characteristics — Organized Subsets vs. Posterior Log-Odds, Eq. 28):**
   Given positive and negative relevance path sets $P_x^+, P_x^-$ with path strengths $f(\ell_r) \in [0, 1)$, let $u_x = \prod_{r \in P_x^+} (1 - f(\ell_r))$ and $v_x = \prod_{r \in P_x^-} (1 - f(\ell_r))$. The principle of organized subsets aggregates signs as
   $$e_x^+ = 1 - u_x, \qquad e_x^- = -(1 - v_x), \qquad e_x = e_x^+ + e_x^- = v_x - u_x.$$
   Volchenkov asks: *Construct a signed probabilistic graphical model with explicit latent path activations and a normalized combination rule, characterize the status graphs on which $\operatorname{sgn}(e_i - e_j) = \operatorname{sgn}(L_i - L_j)$ for posterior log-odds $L_x$, and derive dependency corrections where relevance paths overlap.*

---

## 2. Main Results

### Part I — Section 3.4: Exchange Networks (GPI vs. Balanced Outcomes)

- **Theorem 1 (Universal Matching-Invariance, `balanced_matching_invariant`, `isMaxWeightMatching_of_isBalanced`):**
  For *every* finite weighted graph $(G, w)$ with $w \ge 0$, any balanced vector $x \in B(G, M_1)$ certifies $M_1 \in \mathcal{M}_{\max}(G)$, and for *every* $M_2 \in \mathcal{M}_{\max}(G)$ we have $B(G, M_1) = B(G, M_2) = B(G)$. Matching-conditioned agreement therefore never separates distinct maximum-weight matchings.
- **Theorem 2 (Anti-Loophole Simple-Path Identity, `gpi_eq_alternating_path_sum`):**
  For every finite graph and vertex $u$, `gpi adj u` equals $\sum_{t} (-1)^{|t| - 1}$ summed over the exact finset of all non-empty duplicate-free simple path tails starting at $u$.
- **Theorem 3 (Minimal Counterexamples & Separation Hierarchy):**
  1. `k3_balanced_empty` ($n = 3$): $B(K_3) = \emptyset$.
  2. `path_ordinal_agreement_iff` ($P_4$, $n = 4$): constant GPI $g \equiv (1,1,1,1)$ vs. unique balanced outcome $(1/3, 2/3, 2/3, 1/3)$ (minimal ordinal-partition disagreement).
  3. `paw_strict_sign_reversal` (Paw, $n = 4$): $g = (0,0,1,1)$ vs. unique balanced outcome $(1/2, 1/2, 3/4, 1/4)$, giving strict sign reversal $g_3 > g_0$ with $x_3 - x_0 = -1/4 < 0$ across all $x \in B(\text{Paw})$.
  4. `broom5_tree_robust_failure` (Broom5, $n = 5$ tree): $g = (2,0,2,0,0)$ vs. unique balanced outcome $(1/2, 1/2, 1, 0, 0)$, collapsing $g_0 > g_1$ to $x_0 = x_1$.
  5. `completeBipartite_balanced_separation` ($C_4 = K_{2,2}$, $n = 4$, and all $K_{a,a}$, $a \ge 2$): separates `ExistentialOrdinalAgrees` ($t = 1/2$) from `UniversalOrdinalAgrees` ($t = 1$).
  6. `c4_union_p3_separates_existential_and_robust` ($C_4 \sqcup P_3$, $n = 7$): separates `ExistentialStrictAgrees` ($t = 1/2$) from Volchenkov's `RobustStrictAgrees` ($g_0 = 2 > 0 = g_4$, $\inf_{x \in B(G)} (x_0 - x_4) = 0$ at $t = 0$).
- **Theorem 4 (Infinite Families — Paths $P_n$ and Complete Bipartite Graphs $K_{a, b}$):**
  - *Paths (`pathGraph_gpi_exact`, `odd_path_strong_robust_agreement`, `even_path_unique_balanced_harmonic`, `path_ordinal_agreement_iff`):* $g_i(P_n) = (i \bmod 2) + ((n - 1 - i) \bmod 2)$ for all $n \ge 2$. Every odd path $P_{2m+1}$ ($m \ge 1$) has unique balanced outcome $(0, 1, 0, 1, \dots, 0)$ and satisfies both `UniversalOrdinalAgrees` and `RobustStrictAgrees` (margin $1$). Every even path $P_{2m}$ ($m \ge 1$) has unique harmonic balanced vector $x_{2k} = \frac{k+1}{m+1},\ x_{2k+1} = \frac{m-k}{m+1}$. Hence $P_n$ ($n \ge 2$) admits existential ordinal agreement if and only if $n = 2$ or $n$ is odd.
  - *Complete Bipartite (`completeBipartite_gpi_unbalanced`, `completeBipartite_unbalanced_strong_robust`, `completeBipartite_balanced_separation`):* For every $1 \le a < b$ (including all stars $K_{1,m}$), $g_u \ge b > 0 \ge g_v$, $B(K_{a,b})$ is the unique $(1, \dots, 1, 0, \dots, 0)$, and both `UniversalOrdinalAgrees` and `RobustStrictAgrees` hold with margin $1$. For every $a \ge 2$, $K_{a,a}$ separates existential from universal ordinal agreement.

### Part II — Section 3.5: Status Graphs vs. Posterior Log-Odds & Overlap Corrections

- **Theorem 5 (Signed Graphical Model & Exact Ordinal Regimes, `logOddsNoisyOR_eq_logit_posterior`, `status_univalent_pos_exact_agreement`, `status_pareto_agreement`):**
  The normalized opposing noisy-OR posterior $p = \frac{(1 - u)v}{(1 - u)v + (1 - v)u}$ has exact log-odds $L_{\mathrm{NO}}(u, v) = \log\frac{(1 - u)v}{(1 - v)u}$. On all univalent (consistent one-sign) status graphs ($v_1 = v_2$) and all Pareto-ordered profiles, $e(u, v) = v - u$, $L_{\mathrm{LR}}(u, v) = \log(v/u)$, and $L_{\mathrm{NO}}(u, v)$ agree ordinally.
- **Theorem 6 (Status-Inconsistent Reversal & Local Non-Monotonicity, `status_inconsistent_simultaneous_reversal`, `status_inconsistent_local_nonmonotone_lr`):**
  At $(u_i, v_i) = (1/10, 1/2)$ vs. $(u_j, v_j) = (1/4, 7/10)$, $e_i = 2/5 < 9/20 = e_j$ while *both* $L_{\mathrm{LR}}$ and $L_{\mathrm{NO}}$ strictly reverse the ranking ($\log 5 > \log(14/5)$ and $\log 9 > \log 7$). Moreover, at every asymmetric point $(u_0, v_0) \in (0, 1)^2$ ($u_0 \neq v_0$), an explicit admissible perturbation $(u_1, v_1) \in (0, 1)^2$ reverses $e$ against $L_{\mathrm{LR}}$.
- **Theorem 7 (Overlapping-Path Inclusion–Exclusion Defect & Rank Reversal, `shared_edge_overlap_defect_two`, `shared_edge_overlap_strict_all_k`, `shared_edge_overlap_rank_reversal`):**
  For $k \ge 2$ positive paths sharing a root edge $p_0 \in (0, 1)$ with independent tails $p_r \in (0, 1)$, the independence formula Eq. (28) strictly overestimates true activation for all $k \ge 2$ (with exact defect $p_0(1 - p_0) p_1 p_2 > 0$ for $k = 2$) and flips the ordinal ranking of an overlapping-path actor ($16/25$ vs. $12/25$) relative to an edge-disjoint actor ($3/5$).

---

## 3. Method and Proof Strategy

1. **Involution-Based Matching Duality:** Representing a matching $M$ as a partial involution `partner : V → Option V` eliminates quotient overhead and gives `2 * ∑ x_u = M.twiceWeight` via a single bijection `Fintype.sum_equiv`. Non-negativity of `x_u + x_v - w_{uv}` immediately yields LP duality (`isMaxWeightMatching_of_isBalanced`) and complementary slackness (`complementary_slackness_of_isBalanced`), from which matching-invariance (`balanced_matching_invariant`) follows by splitting edges of $M_2$ into $M_2 \cap M_1$ (identical outside options) and $M_2 \setminus M_1$ (both endpoints achieve zero surplus $x_w = \alpha_w$).
2. **Structural Recursion for Exact GPI:** Defining `gpiFrom` recursively over unvisited neighbors and proving its identity with the literal alternating sum over `simplePathTails : Finset (List V)` yields both exact `decide` evaluation on small counterexamples (`Paw`, `Broom5`, `C₄ ⊔ P₃`) and clean inductive closed forms on infinite families (`pathGraph_gpi_exact` by directional chain invariance; `bip_gpiFrom_eq` + strong mutual sign induction `bipGPI_sign_bounds` on $K_{a, b}$).
3. **Harmonic Recurrence on Even Paths:** On $P_{2m}$, the balancedness equations collapse to the discrete harmonic recurrence $x_{2k} - x_{2k-2} = x_{2k+2} - x_{2k}$ with boundary conditions $x_2 = 2 x_0$ and $(m + 1) x_0 = 1$, uniquely forcing $x_{2k} = (k + 1)/(m + 1)$ for all $m \ge 1$.
4. **Exact Algebraic Perturbation & Multiplicative Induction in Section 3.5:** Local non-monotonicity uses the directional step $(u_0 + \delta, v_0 + \frac{u_0 + v_0}{2 u_0} \delta)$ bisecting the level sets of $e$ and $L_{\mathrm{LR}}$, while the $k$-branch overlap inequality follows by induction on $k \ge 2$ via the exact defect identity $p_0(1 - p_0) a (1 - \prod_{r=1}^n (1 - q_r)) > 0$.

---

## 4. Scope and Limitations

- **Scope within `PHYS-20269`:** Volchenkov (2026) surveys multiple programs across mathematical sociology (exchange, status, mobility, organizational ecology, social influence, continuum propagation, and institutional trust). This contribution specifically targets and resolves the explicit graph-theoretic open problem in **Section 3.4** (GPI vs. Kleinberg–Tardos balanced outcomes) and the explicit probabilistic open problem in **Section 3.5** (organized-subsets expectation ranking vs. signed graphical models, posterior log-odds, and overlapping-path corrections).
- **Computational Complexity of Deciding GPI–Balanced Agreement on General Graphs:** While our theorems completely collapse matching-conditioning on all weighted graphs, establish the minimal separation counterexamples, and classify all paths $P_n$ and complete bipartite graphs $K_{a, b}$, determining the exact computational complexity class of deciding GPI–balanced ordinal agreement on arbitrary graphs (note that exact GPI computation counts Hamiltonian/simple paths and is `#P`-hard in general, whereas Kleinberg–Tardos balanced outcomes are computable in polynomial time when $B(G) \neq \emptyset$) is left outside the Lean formalization.
- **General DAG Overlap Topology:** Section 5 formalizes the exact shared-root-edge overlap defect for arbitrary fan-out $k \ge 2$ and its resulting rank reversal; general multi-junction DAG overlap corrections require exact Bayesian network inference (e.g., junction-tree elimination) beyond the single-root branching topology.

---

## 5. Formal Verification and Reproduction

### Lean 4.36.0 Verification (`ExchangeStatusOrders.lean`)

Verified in Lean 4.36.0 with targeted Mathlib imports, zero `sorry`, zero `admit`, zero custom `axiom`, `leanchecker` inert-export kernel recheck, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

- `ExchangeStatusOrders.isMaxWeightMatching_of_isBalanced`, `complementary_slackness_of_isBalanced`, `balanced_matching_invariant`, `inBalancedSet_iff_of_max`
- `ExchangeStatusOrders.mem_simplePathTails`, `gpiFrom_eq_sum_simplePathTails`, `gpi_eq_alternating_path_sum`
- `ExchangeStatusOrders.k3_balanced_empty`, `paw_strict_sign_reversal`, `broom5_tree_robust_failure`, `c4_union_p3_separates_existential_and_robust`
- `ExchangeStatusOrders.pathGraph_gpi_exact`, `odd_path_strong_robust_agreement`, `even_path_unique_balanced_harmonic`, `path_ordinal_agreement_iff`
- `ExchangeStatusOrders.completeBipartite_gpi_unbalanced`, `completeBipartite_unbalanced_strong_robust`, `completeBipartite_balanced_separation`
- `ExchangeStatusOrders.logOddsNoisyOR_eq_logit_posterior`, `status_univalent_pos_exact_agreement`, `status_pareto_agreement`, `status_inconsistent_simultaneous_reversal`, `status_inconsistent_local_nonmonotone_lr`, `shared_edge_overlap_defect_two`, `shared_edge_overlap_strict_all_k`, `shared_edge_overlap_rank_reversal`

Reproduction command:

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck ExchangeStatusOrders.lean
```

### Exact Rational Verification (`check.py`)

```bash
python3 check.py
```

Verified output:

```text
=== Part I.1: Universal Matching-Invariance B(G, M1) = B(G, M2) ===
  Verified C4 unit: nu=2, 2 max-weight matchings, all agree on 5 balanced vectors.
  Verified P5 unit: nu=2, 3 max-weight matchings, all agree on 1 balanced vectors.
  Verified K2,3 unit: nu=2, 6 max-weight matchings, all agree on 1 balanced vectors.
  Verified Diamond unit: nu=2, 2 max-weight matchings, all agree on 3 balanced vectors.
  Verified Weighted C4 (w=2,3,4,3): nu=6, 2 max-weight matchings, all agree on 2 balanced vectors.
=== Part I.2: Exact Minimal Counterexamples & Separation Hierarchy ===
  K3 (n=3): nu=1, stability forces x0+x1+x2 >= 3/2 > 1 => B(K3) = empty.
  P4 (n=4): GPI=[1, 1, 1, 1] (all equal), unique balanced x=['1/3', '2/3', '2/3', '1/3'] (x1 > x0).
  Paw (n=4): GPI=[0, 0, 1, 1], unique balanced x=['1/2', '1/2', '3/4', '1/4'] => g3=1 > g0=0 YET x3=1/4 < x0=1/2!
  Broom5 (n=5 tree): GPI=[2, 0, 2, 0, 0], unique balanced x=['1/2', '1/2', '1', '0', '0'] => g0 > g1 collapses to x0 = x1.
  C4 (n=4): GPI=[2, 2, 2, 2]; (1/2,1/2,1/2,1/2) agrees, (1,0,1,0) disagrees.
  C4 U P3 (n=7): GPI=[2, 2, 2, 2, 0, 2, 0]; existential strict holds at t=1/2, inf(x0-x4)=0 at t=0!
=== Part I.3: Infinite Families — All Paths P_n & Complete Bipartite K_{a,b} ===
  Verified exact Path P_n (n=2..10) GPI formula & exact even/odd balanced dichotomy.
  Verified K_{a,b} (1 <= a <= b <= 5): falling-factorial GPI, strong robust agreement iff a < b (or a=b=1).
=== Part II: Section 3.5 Status Graphs vs. Posterior Log-Odds & Overlap Defect ===
  Status-inconsistent reversal: (u_i,v_i)=(1/10,1/2), (u_j,v_j)=(1/4,7/10):
    e_i = 2/5 < 9/20 = e_j, YET odds_LR: 5 > 14/5 AND odds_NO: 9 > 7!
  Overlap rank reversal: P_ind=16/25 > 3/5 = P_disj, YET P_true=12/25 < 3/5 = P_disj!

ALL CHECKS PASSED.
```

---

## 6. References

1. D. Volchenkov, *"Mathematical Sociology: Models, Structures, and Open Problems"*, Mathematics **14**(18), 3363 (2026). DOI: `https://doi.org/10.3390/math14183363`
2. B. Markovsky, D. Willer, and T. Patton, *"Power Relations in Exchange Networks"*, American Sociological Review **53**(2), 220–236 (1988).
3. J. Kleinberg and É. Tardos, *"Balanced Outcomes in Social Exchange Networks"*, Proceedings of the 40th ACM Symposium on Theory of Computing (STOC '08), pp. 295–304 (2008).
4. J. Berger, M. H. Fişek, R. Z. Norman, and M. Zelditch, *Status Characteristics and Social Interaction: An Expectation-States Approach*, Elsevier, New York (1977).
5. Repository archive: `https://github.com/NOELOO6/unsolved-science-solutions/tree/main/solutions/PHYS-20269/exchange-status-orders`
