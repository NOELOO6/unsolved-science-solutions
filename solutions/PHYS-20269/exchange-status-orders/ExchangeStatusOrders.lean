import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Exchange-Network Power vs. Balanced Outcomes & Status-Graph Aggregation vs. Posterior Log-Odds (`PHYS-20269`)

Formal Lean 4.36 resolution of two explicit mathematical open problems posed in:
  D. Volchenkov, *"Mathematical Sociology: Models, Structures, and Open Problems"*,
  *Mathematics* **14**(18), 3363 (2026), DOI `10.3390/math14183363`.

## Summary of Formally Proved Results

### Part I — Section 3.4 Open Problem (Eqs. 25–27): GPI vs. Kleinberg–Tardos Balanced Outcomes
1. **Universal Matching-Invariance Theorem (`balanced_matching_invariant`):**
   For EVERY finite weighted undirected graph `G = (V, E, w)` (`w ≥ 0`) and EVERY pair of
   maximum-weight matchings `M₁, M₂ ∈ M_max(G)`, `IsBalanced G M₁ x ↔ IsBalanced G M₂ x`,
   so `B(G, M₁) = B(G, M₂) = B(G)`. Matching-conditioned agreement therefore collapses
   universally to global `B(G)` agreement.
2. **Exact GPI Equivalence (`gpi_eq_alternating_path_sum`):**
   Formalizes the Markovsky–Willer–Patton (1988) Graph-Theoretic Power Index (GPI) and proves
   it equals the exact alternating sum `∑ (-1)^(len - 1)` over all vertex-simple paths starting
   at `u`.
3. **Complete Separation Hierarchy & Minimal Counterexamples (`n = 3, 4, 5, 7`):**
   - `k3_balanced_empty`: `B(K₃) = ∅` (minimal empty balanced set, `n = 3`).
   - `p4_unique_balanced_and_disagreement`: `P₄` (`n = 4`) has constant GPI `(1,1,1,1)` yet
     unique balanced outcome `(1/3, 2/3, 2/3, 1/3)` (minimal ordinal-partition failure).
   - `paw_strict_sign_reversal`: The 4-vertex Paw graph (`n = 4`) has GPI `(0,0,1,1)` yet
     unique balanced outcome `(1/2, 1/2, 3/4, 1/4)`, achieving strict sign reversal
     `g₃ = 1 > 0 = g₀` with `x₃ = 1/4 < 1/2 = x₀`.
   - `broom5_tree_robust_failure`: The 5-vertex Broom tree has GPI `(2,0,2,0,0)` yet unique
     balanced outcome `(1/2, 1/2, 1, 0, 0)`, collapsing `g₀ > g₁` to `x₀ = x₁`.
   - `c4_separates_existential_and_universal`: `C₄` (`n = 4`) satisfies `ExistentialOrdinalAgrees`
     (`t = 1/2`) while failing `UniversalOrdinalAgrees` (`t = 1`).
   - `c4_union_p3_separates_existential_and_robust`: `C₄ ⊔ P₃` (`n = 7`) satisfies
     `ExistentialStrictAgrees` (`t = 1/2`) while failing Volchenkov's `RobustStrictAgrees`
     (`inf_{x ∈ B(G)} (x₀ - x₄) = 0` at `t = 0` despite `g₀ = 2 > 0 = g₄`).
4. **Infinite Families — Exact Path Dichotomy & Complete Bipartite Classification:**
   - `pathGraph_gpi_exact`: `gpi (pathGraph n) i = (i % 2) + ((n - 1 - i) % 2)` for all `n ≥ 2`.
   - `odd_path_strong_robust_agreement`: Every odd path `P_{2m+1}` (`m ≥ 1`) has unique balanced
     outcome `(0, 1, 0, 1, ..., 0)` and satisfies `UniversalOrdinalAgrees` & `RobustStrictAgrees`
     with uniform margin `1`.
   - `even_path_unique_balanced_harmonic` & `even_path_ordinal_disagreement`: Every even path
     `P_{2m}` (`m ≥ 1`) has unique balanced outcome `x_{2k} = (k+1)/(m+1)`, `x_{2k+1} = (m-k)/(m+1)`,
     and fails `ExistentialOrdinalAgrees` for every `m ≥ 2` (`path_ordinal_agreement_iff`).
   - `completeBipartite_unbalanced_strong_robust`: Every strictly unbalanced complete bipartite
     graph `K_{a,b}` (`1 ≤ a < b`, including all stars `K_{1,m}`) satisfies `g_u ≥ b > 0 ≥ g_v`
     and has unique balanced outcome `x_u = 1, x_v = 0`, giving `UniversalOrdinalAgrees` &
     `RobustStrictAgrees` with uniform margin `1`.
   - `completeBipartite_balanced_separation`: Every balanced `K_{a,a}` (`a ≥ 2`) satisfies
     `ExistentialOrdinalAgrees ∧ ¬ UniversalOrdinalAgrees`.

### Part II — Section 3.5 Open Problem (Eq. 28): Status Graphs vs. Posterior Log-Odds & Overlap Defect
5. **Signed Probabilistic Graphical Model & Exact Ordinal Characterization:**
   - `status_univalent_pos_exact_agreement` & `status_pareto_agreement`: Exact ordinal equivalence
     between Eq. (28) expectation score `e = v - u`, multiplicative Bayesian log-odds `log(v/u)`,
     and normalized single-sign opposing noisy-OR log-odds `log(((1-u)v)/((1-v)u))` on univalent
     (one-sign) and Pareto-ordered status profiles.
   - `status_inconsistent_simultaneous_reversal` & `status_inconsistent_local_nonmonotone_lr`:
     Explicit rational status-inconsistent witness `(1/10, 1/2)` vs `(1/4, 7/10)` simultaneously
     reversing `e` against BOTH `logOddsLR` and `logOddsNoisyOR`, plus local non-monotonicity at
     every asymmetric status-inconsistent point `(u₀, v₀) ∈ (0,1)²`, `u₀ ≠ v₀`.
   - `shared_edge_overlap_defect_two`, `shared_edge_overlap_strict_all_k`, &
     `shared_edge_overlap_rank_reversal`: Exact inclusion–exclusion defect `p₀(1-p₀)p₁p₂ > 0` for
     shared-edge overlap, strict overestimation for all `k ≥ 2` branches, and concrete rank reversal.
-/

namespace ExchangeStatusOrders

/-! ## Section 1: Weighted Exchange Graphs, Matchings, Balanced Outcomes & Matching-Invariance -/

/-- A finite simple undirected graph with symmetric non-negative edge weights `w_{uv} ≥ 0`. -/
structure WeightedGraph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u
  weight : V → V → ℝ
  weight_symm : ∀ u v, weight u v = weight v u
  weight_nonneg : ∀ u v, 0 ≤ weight u v

/-- Unit-weight graph (`w_{uv} = 1` on all edges). -/
abbrev unitGraph {V : Type*} (adj : V → V → Prop) (symm : ∀ u v, adj u v → adj v u)
    (loopless : ∀ u, ¬ adj u u) : WeightedGraph V where
  adj := adj
  symm := symm
  loopless := loopless
  weight := fun _ _ => 1
  weight_symm := fun _ _ => rfl
  weight_nonneg := fun _ _ => zero_le_one

/-- A matching in `G`, represented as a partial involution `partner : V → Option V`
    whose matched pairs are adjacent in `G`. -/
structure Matching {V : Type*} (G : WeightedGraph V) where
  partner : V → Option V
  symm : ∀ u v, partner u = some v → partner v = some u
  adj_of_some : ∀ u v, partner u = some v → G.adj u v

/-- Twice the total weight of a matching `M`: `∑_{u ∈ V} w(u, M(u))` (0 for unmatched `u`).
    Maximizing `twiceWeight M` is equivalent to maximizing total edge weight `∑_{e ∈ M} w_e`. -/
def Matching.twiceWeight {V : Type*} [Fintype V] {G : WeightedGraph V} (M : Matching G) : ℝ :=
  ∑ u : V, match M.partner u with
    | some v => G.weight u v
    | none => 0

/-- `M` is a maximum-weight matching in `G` iff no matching has strictly greater weight. -/
def IsMaxWeightMatching {V : Type*} [Fintype V] (G : WeightedGraph V) (M : Matching G) : Prop :=
  ∀ M' : Matching G, M'.twiceWeight ≤ M.twiceWeight

private lemma univ_nonempty_of {V : Type*} [Fintype V] (u : V) :
    (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩

open Classical in
/-- Outside option `α_u(x, M) = max({0} ∪ {(w_{uk} - x_k)_+ : (u,k) ∈ E \ M})`
    from Kleinberg–Tardos (2008) and Volchenkov (2026), Eq. (26). -/
noncomputable def outsideOption {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M : Matching G) (x : V → ℝ) (u : V) : ℝ :=
  Finset.univ.sup' (univ_nonempty_of u) fun k =>
    if G.adj u k ∧ M.partner u ≠ some k then max 0 (G.weight u k - x k) else 0

lemma zero_le_outsideOption {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M : Matching G) (x : V → ℝ) (u : V) :
    0 ≤ outsideOption G M x u := by
  classical
  unfold outsideOption
  have h := Finset.le_sup' (f := fun k =>
    if G.adj u k ∧ M.partner u ≠ some k then max 0 (G.weight u k - x k) else 0)
    (Finset.mem_univ u)
  split_ifs at h with hc
  · exact absurd hc.1 (G.loopless u)
  · exact h

lemma sub_le_outsideOption {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M : Matching G) (x : V → ℝ) {u k : V}
    (hadj : G.adj u k) (hne : M.partner u ≠ some k) :
    G.weight u k - x k ≤ outsideOption G M x u := by
  classical
  unfold outsideOption
  have h := Finset.le_sup' (f := fun k =>
    if G.adj u k ∧ M.partner u ≠ some k then max 0 (G.weight u k - x k) else 0)
    (Finset.mem_univ k)
  split_ifs at h with hc
  · exact le_trans (le_max_right 0 _) h
  · exact absurd ⟨hadj, hne⟩ hc

lemma outsideOption_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M : Matching G) (x : V → ℝ) (u : V) (α : ℝ) :
    outsideOption G M x u ≤ α ↔
      0 ≤ α ∧ ∀ k : V, G.adj u k → M.partner u ≠ some k → G.weight u k - x k ≤ α := by
  classical
  unfold outsideOption
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨?_, fun k hadj hne => ?_⟩
    · have hu := h u (Finset.mem_univ u)
      split_ifs at hu with hc
      · exact absurd hc.1 (G.loopless u)
      · exact hu
    · have hk := h k (Finset.mem_univ k)
      split_ifs at hk with hc
      · exact le_trans (le_max_right 0 _) hk
      · exact absurd ⟨hadj, hne⟩ hc
  · rintro ⟨h0, hk⟩ k _
    split_ifs with h
    · exact max_le h0 (hk k h.1 h.2)
    · exact h0

/-- Kleinberg–Tardos balanced outcome for `(G, M)` (Volchenkov 2026, Eqs. 26–27). -/
structure IsBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M : Matching G) (x : V → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ x u
  unmatched_zero : ∀ u, M.partner u = none → x u = 0
  matched_eff : ∀ u v, M.partner u = some v → x u + x v = G.weight u v
  stable : ∀ u v, G.adj u v → G.weight u v ≤ x u + x v
  balanced : ∀ u v, M.partner u = some v →
    x u - outsideOption G M x u = x v - outsideOption G M x v

/-- Global balanced payoff set `B(G) = ⋃_{M ∈ M_max(G)} B(G, M)` (Volchenkov 2026, Sec. 3.4). -/
def InBalancedSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (x : V → ℝ) : Prop :=
  ∃ M : Matching G, IsMaxWeightMatching G M ∧ IsBalanced G M x

/-- Helper involution: swapping matched partners preserves any vertex sum. -/
private lemma sum_partner_eq {V : Type*} [Fintype V] {G : WeightedGraph V}
    (M : Matching G) (x : V → ℝ) :
    ∑ u : V, (match M.partner u with | some v => x v | none => x u) = ∑ u : V, x u := by
  let σ : V → V := fun u => match M.partner u with | some v => v | none => u
  have hinv : Function.Involutive σ := by
    intro u
    dsimp only [σ]
    cases h : M.partner u with
    | none => simp [h]
    | some v => simp [M.symm u v h]
  have hsum : ∑ u : V, x (σ u) = ∑ u : V, x u :=
    Fintype.sum_equiv (Equiv.ofBijective σ hinv.bijective) _ _ (fun _ => rfl)
  convert hsum using 1
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [σ]
  cases M.partner u <;> rfl

/-- Helper: twice the total vertex payoff equals the sum of matched-pair sums plus twice unmatched payoffs. -/
private lemma twice_sum_eq_matching_decomp {V : Type*} [Fintype V] {G : WeightedGraph V}
    (M : Matching G) (x : V → ℝ) :
    2 * ∑ u : V, x u =
      ∑ u : V, (match M.partner u with | some v => x u + x v | none => 2 * x u) := by
  calc 2 * ∑ u : V, x u
      = ∑ u : V, x u + ∑ u : V, x u := by ring
    _ = ∑ u : V, x u + ∑ u : V, (match M.partner u with | some v => x v | none => x u) := by
          rw [sum_partner_eq M x]
    _ = ∑ u : V, (x u + match M.partner u with | some v => x v | none => x u) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ u : V, (match M.partner u with | some v => x u + x v | none => 2 * x u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          cases M.partner u <;> ring

/-- **LP Duality Certificate**: Any balanced payoff vector `x` on `(G, M)` automatically certifies
    that `M` is a maximum-weight matching of `G` and `2 ∑ x_u = M.twiceWeight`. -/
theorem isMaxWeightMatching_of_isBalanced {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {M : Matching G} {x : V → ℝ} (hx : IsBalanced G M x) :
    IsMaxWeightMatching G M ∧ 2 * ∑ u : V, x u = M.twiceWeight := by
  have heq : 2 * ∑ u : V, x u = M.twiceWeight := by
    rw [twice_sum_eq_matching_decomp M x]
    unfold Matching.twiceWeight
    refine Finset.sum_congr rfl fun u _ => ?_
    cases h : M.partner u with
    | none => rw [hx.unmatched_zero u h, mul_zero]
    | some v => exact hx.matched_eff u v h
  refine ⟨fun M' => ?_, heq⟩
  rw [← heq, twice_sum_eq_matching_decomp M' x]
  unfold Matching.twiceWeight
  refine Finset.sum_le_sum fun u _ => ?_
  cases h : M'.partner u with
  | none => linarith [hx.nonneg u]
  | some v => exact hx.stable u v (M'.adj_of_some u v h)

/-- **Complementary Slackness**: If `x` is balanced for `(G, M₁)` and `M₂` is ANY maximum-weight
    matching, then `x` is automatically zero on all `M₂`-unmatched vertices and efficient on all
    `M₂`-matched edges. -/
theorem complementary_slackness_of_isBalanced {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {M₁ M₂ : Matching G} {x : V → ℝ}
    (hx : IsBalanced G M₁ x) (hM₂ : IsMaxWeightMatching G M₂) :
    (∀ u, M₂.partner u = none → x u = 0) ∧
    (∀ u v, M₂.partner u = some v → x u + x v = G.weight u v) := by
  have ⟨hM₁, hsum1⟩ := isMaxWeightMatching_of_isBalanced hx
  have hw_eq : M₁.twiceWeight = M₂.twiceWeight := le_antisymm (hM₂ M₁) (hM₁ M₂)
  have hdiff_zero :
      ∑ u : V, ((match M₂.partner u with | some v => x u + x v | none => 2 * x u) -
        (match M₂.partner u with | some v => G.weight u v | none => 0)) = 0 := by
    rw [Finset.sum_sub_distrib, ← twice_sum_eq_matching_decomp M₂ x, hsum1, hw_eq]
    unfold Matching.twiceWeight
    exact sub_self _
  have hterm_nn : ∀ u ∈ (Finset.univ : Finset V),
      0 ≤ (match M₂.partner u with | some v => x u + x v | none => 2 * x u) -
        (match M₂.partner u with | some v => G.weight u v | none => 0) := by
    intro u _
    cases h : M₂.partner u with
    | none => linarith [hx.nonneg u]
    | some v => linarith [hx.stable u v (M₂.adj_of_some u v h)]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero
  constructor
  · intro u hu
    have h0 := hall u (Finset.mem_univ u)
    rw [hu] at h0; linarith
  · intro u v huv
    have h0 := hall u (Finset.mem_univ u)
    rw [huv] at h0; linarith

/-- **Universal Matching-Invariance Theorem (Resolves Volchenkov Sec. 3.4 Matching-Conditioning):**
    For EVERY finite weighted graph `G` (`w ≥ 0`) and EVERY two maximum-weight matchings `M₁, M₂`,
    `IsBalanced G M₁ x ↔ IsBalanced G M₂ x`. Consequently, `B(G, M₁) = B(G, M₂) = B(G)`. -/
theorem balanced_matching_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M₁ M₂ : Matching G)
    (hM₁ : IsMaxWeightMatching G M₁) (hM₂ : IsMaxWeightMatching G M₂) (x : V → ℝ) :
    IsBalanced G M₁ x ↔ IsBalanced G M₂ x := by
  suffices h : ∀ (A B : Matching G), IsMaxWeightMatching G B → IsBalanced G A x → IsBalanced G B x by
    exact ⟨h M₁ M₂ hM₂, h M₂ M₁ hM₁⟩
  intro A B hB hx
  obtain ⟨hunmB, heffB⟩ := complementary_slackness_of_isBalanced hx hB
  refine ⟨hx.nonneg, hunmB, heffB, hx.stable, fun u v hBuv => ?_⟩
  have hle_self : ∀ w, outsideOption G B x w ≤ x w := fun w =>
    (outsideOption_le_iff G B x w (x w)).mpr
      ⟨hx.nonneg w, fun k hadj _ => by linarith [hx.stable w k hadj]⟩
  by_cases hsame : A.partner u = some v
  · -- Edge `{u, v}` belongs to both `A` and `B`: identical outside options!
    have hAvu : A.partner v = some u := A.symm u v hsame
    have hBvu : B.partner v = some u := B.symm u v hBuv
    have hαu : outsideOption G B x u = outsideOption G A x u := by
      apply le_antisymm
      · rw [outsideOption_le_iff]
        refine ⟨zero_le_outsideOption G A x u, fun k hadj hne => ?_⟩
        exact sub_le_outsideOption G A x hadj (by rwa [hsame, ← hBuv])
      · rw [outsideOption_le_iff]
        refine ⟨zero_le_outsideOption G B x u, fun k hadj hne => ?_⟩
        exact sub_le_outsideOption G B x hadj (by rwa [hBuv, ← hsame])
    have hαv : outsideOption G B x v = outsideOption G A x v := by
      apply le_antisymm
      · rw [outsideOption_le_iff]
        refine ⟨zero_le_outsideOption G A x v, fun k hadj hne => ?_⟩
        exact sub_le_outsideOption G A x hadj (by rwa [hAvu, ← hBvu])
      · rw [outsideOption_le_iff]
        refine ⟨zero_le_outsideOption G B x v, fun k hadj hne => ?_⟩
        exact sub_le_outsideOption G B x hadj (by rwa [hBvu, ← hAvu])
    rw [hαu, hαv]
    exact hx.balanced u v hsame
  · -- Edge `{u, v} ∈ B \ A`: both endpoints achieve zero surplus (`x_u = α_u`, `x_v = α_v`)!
    have hsurplus_zero : ∀ w z, B.partner w = some z → A.partner w ≠ some z →
        outsideOption G B x w = x w := fun w z hBwz hAne => by
      apply le_antisymm (hle_self w)
      cases hAw : A.partner w with
      | none =>
        rw [hx.unmatched_zero w hAw]
        exact zero_le_outsideOption G B x w
      | some w' =>
        have hne : B.partner w ≠ some w' := by
          intro heq
          rw [hBwz] at heq
          have hz : z = w' := Option.some.inj heq
          subst hz; exact hAne hAw
        have hle := sub_le_outsideOption G B x (A.adj_of_some w w' hAw) hne
        linarith [hx.matched_eff w w' hAw]
    have hBvu : B.partner v = some u := B.symm u v hBuv
    have hAvne : A.partner v ≠ some u := fun h => hsame (A.symm v u h)
    rw [hsurplus_zero u v hBuv hsame, hsurplus_zero v u hBvu hAvne, sub_self, sub_self]

/-- Corollary: given ANY maximum-weight matching `M`, `InBalancedSet G x ↔ IsBalanced G M x`. -/
theorem inBalancedSet_iff_of_max {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {M : Matching G} (hM : IsMaxWeightMatching G M) (x : V → ℝ) :
    InBalancedSet G x ↔ IsBalanced G M x := by
  constructor
  · rintro ⟨M', hM', hx'⟩
    exact (balanced_matching_invariant G M' M hM' hM x).mp hx'
  · intro hx
    exact ⟨M, hM, hx⟩

/-! ## Section 2: Markovsky–Willer–Patton (1988) GPI & Exact Path-Sum Equivalence -/

/-- Recursive alternating simple-path sum `gpiFrom adj fuel visited u`. -/
def gpiFrom {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] : ℕ → Finset V → V → ℤ
  | 0, _, _ => 0
  | fuel + 1, visited, u =>
    ∑ w ∈ Finset.univ.filter (fun w => adj u w ∧ w ∉ visited),
      (1 - gpiFrom adj fuel (insert w visited) w)

/-- Graph-Theoretic Power Index (Markovsky–Willer–Patton 1988; Volchenkov 2026 Sec. 3.4):
    `g_u = ∑_{k ≥ 1} (-1)^{k-1} p_k(u)` where `p_k(u)` counts simple paths of length `k` from `u`. -/
def gpi {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (u : V) : ℤ :=
  gpiFrom adj (Fintype.card V) {u} u

/-- Explicit finite set of all non-empty simple path tails `t = [v₁, ..., v_k]` (`1 ≤ k ≤ fuel`)
    starting from `u` and avoiding `visited`. -/
def simplePathTails {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] : ℕ → Finset V → V → Finset (List V)
  | 0, _, _ => ∅
  | fuel + 1, visited, u =>
    (Finset.univ.filter (fun w => adj u w ∧ w ∉ visited)).biUnion fun w =>
      insert [w] ((simplePathTails adj fuel (insert w visited) w).image (w :: ·))

/-- Exact combinatorial characterization of `simplePathTails`: every element is a non-empty,
    duplicate-free path tail avoiding `visited` whose prepending by `u` is an `adj`-chain. -/
theorem mem_simplePathTails {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] :
    ∀ (fuel : ℕ) (visited : Finset V) (u : V) (t : List V),
      t ∈ simplePathTails adj fuel visited u ↔
        t ≠ [] ∧ t.length ≤ fuel ∧ t.Nodup ∧ (∀ x ∈ t, x ∉ visited) ∧ List.IsChain adj (u :: t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro visited u t
    simp only [simplePathTails, Finset.notMem_empty, false_iff, not_and]
    intro hne hle
    exact absurd (List.length_pos_of_ne_nil hne) (by omega)
  | succ fuel ih =>
    intro visited u t
    simp only [simplePathTails, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨hadj, hwnot⟩, rfl | ⟨t', ht', rfl⟩⟩
      · refine ⟨by simp, by simp, by simp, by simp [hwnot], ?_⟩
        exact List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton w⟩
      · obtain ⟨ht'ne, ht'len, ht'nd, ht'vis, ht'ch⟩ := (ih (insert w visited) w t').mp ht'
        refine ⟨by simp, by simp; omega, ?_, ?_, ?_⟩
        · exact List.nodup_cons.mpr ⟨fun hmem => ht'vis w hmem (Finset.mem_insert_self w visited), ht'nd⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hwnot
          · exact fun hxv => ht'vis x hx' (Finset.mem_insert_of_mem hxv)
        · exact List.isChain_cons_cons.mpr ⟨hadj, ht'ch⟩
    · rintro ⟨hne, hlen, hnd, hvis, hch⟩
      cases t with
      | nil => exact absurd rfl hne
      | cons w t' =>
        have hch' := List.isChain_cons_cons.mp hch
        have hwnot : w ∉ visited := hvis w List.mem_cons_self
        refine ⟨w, ⟨hch'.1, hwnot⟩, ?_⟩
        cases t' with
        | nil => left; rfl
        | cons z t'' =>
          right
          refine ⟨z :: t'', (ih (insert w visited) w (z :: t'')).mpr ?_, rfl⟩
          have hnd' := List.nodup_cons.mp hnd
          refine ⟨by simp, by simp only [List.length_cons] at hlen ⊢; omega, hnd'.2, ?_, hch'.2⟩
          intro x hx hmem
          rcases Finset.mem_insert.mp hmem with rfl | hxv
          · exact hnd'.1 hx
          · exact hvis x (List.mem_cons_of_mem w hx) hxv

/-- **Exact Anti-Loophole Equivalence**: `gpiFrom` equals the literal alternating sum
    `∑_{t ∈ simplePathTails} (-1)^{len(t) - 1}` over all vertex-simple paths. -/
theorem gpiFrom_eq_sum_simplePathTails {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] :
    ∀ (fuel : ℕ) (visited : Finset V) (u : V),
      gpiFrom adj fuel visited u =
        ∑ t ∈ simplePathTails adj fuel visited u, (-1 : ℤ) ^ (t.length - 1) := by
  intro fuel
  induction fuel with
  | zero => intro visited u; simp [gpiFrom, simplePathTails]
  | succ fuel ih =>
    intro visited u
    simp only [gpiFrom, simplePathTails]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun w _ => ?_
      have hnotmem : [w] ∉ (simplePathTails adj fuel (insert w visited) w).image (w :: ·) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro t ht heq
        have htne := ((mem_simplePathTails adj fuel (insert w visited) w t).mp ht).1
        cases t with
        | nil => exact htne rfl
        | cons _ _ => simp at heq
      rw [Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h => List.cons.inj h |>.2)]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [ih (insert w visited) w, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [List.length_nil, pow_zero]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hpos : 1 ≤ t.length :=
        List.length_pos_of_ne_nil ((mem_simplePathTails adj fuel (insert w visited) w t).mp ht).1
      have hpow : (-1 : ℤ) ^ t.length = (-1 : ℤ) ^ (t.length - 1 + 1) := by congr 1; omega
      rw [hpow, pow_succ]; ring
    · intro w₁ _ w₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      have hh : ∀ w, t ∈ insert [w] ((simplePathTails adj fuel (insert w visited) w).image (w :: ·)) →
          t.head? = some w := fun w ht => by
        rcases Finset.mem_insert.mp ht with rfl | him
        · rfl
        · rcases Finset.mem_image.mp him with ⟨_, _, rfl⟩; rfl
      have h1 := hh w₁ ht₁
      have h2 := hh w₂ ht₂
      rw [h1] at h2
      exact hne (Option.some.inj h2)

/-- Every vertex-simple path starting at `u` has tail length `≤ Fintype.card V`, so `gpi adj u`
    sums over ALL vertex-simple paths starting at `u` with no truncation. -/
theorem gpi_eq_alternating_path_sum {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (u : V) :
    gpi adj u = ∑ t ∈ simplePathTails adj (Fintype.card V) {u} u, (-1 : ℤ) ^ (t.length - 1) ∧
    ∀ t : List V, t ∈ simplePathTails adj (Fintype.card V) {u} u ↔
      t ≠ [] ∧ t.Nodup ∧ u ∉ t ∧ List.IsChain adj (u :: t) := by
  refine ⟨gpiFrom_eq_sum_simplePathTails adj (Fintype.card V) {u} u, fun t => ?_⟩
  rw [mem_simplePathTails]
  constructor
  · rintro ⟨hne, _, hnd, hvis, hch⟩
    exact ⟨hne, hnd, fun hu => hvis u hu (Finset.mem_singleton_self u), hch⟩
  · rintro ⟨hne, hnd, hunot, hch⟩
    have hlen : t.length ≤ Fintype.card V := by
      have hsub : t.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, Finset.card_univ] at hcard
      exact hcard
    refine ⟨hne, hlen, hnd, fun x hx hmem => ?_, hch⟩
    rw [Finset.mem_singleton] at hmem; subst hmem; exact hunot hx

/-! ### Agreement Predicates (Volchenkov 2026, Section 3.4) -/

/-- Exact ordinal partition agreement between GPI `g` and payoff vector `x`. -/
def OrdinalAgrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) [DecidableRel G.adj] (x : V → ℝ) : Prop :=
  ∀ i j : V, gpi G.adj i < gpi G.adj j ↔ x i < x j

/-- Strict monotone agreement: `g_i < g_j → x_i < x_j`. -/
def StrictAgrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) [DecidableRel G.adj] (x : V → ℝ) : Prop :=
  ∀ i j : V, gpi G.adj i < gpi G.adj j → x i < x j

/-- Existential ordinal agreement: some balanced outcome induces the exact same ordinal partition as GPI. -/
def ExistentialOrdinalAgrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) [DecidableRel G.adj] : Prop :=
  ∃ x : V → ℝ, InBalancedSet G x ∧ OrdinalAgrees G x

/-- Universal ordinal agreement: `B(G) ≠ ∅` and EVERY balanced outcome induces the exact same ordinal partition. -/
def UniversalOrdinalAgrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) [DecidableRel G.adj] : Prop :=
  (∃ x : V → ℝ, InBalancedSet G x) ∧ ∀ x : V → ℝ, InBalancedSet G x → OrdinalAgrees G x

/-- Existential strict agreement: some balanced outcome satisfies `g_i > g_j → x_i > x_j`. -/
def ExistentialStrictAgrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) [DecidableRel G.adj] : Prop :=
  ∃ x : V → ℝ, InBalancedSet G x ∧ StrictAgrees G x

/-- Volchenkov's Robust Strict Agreement (Sec. 3.4): `B(G) ≠ ∅` and whenever `g_i > g_j`,
    there is a strictly positive uniform lower bound `ε > 0` on `x_i - x_j` across ALL `x ∈ B(G)`
    (equivalently `inf_{x ∈ B(G)} (x_i - x_j) > 0`). -/
def RobustStrictAgrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) [DecidableRel G.adj] : Prop :=
  (∃ x : V → ℝ, InBalancedSet G x) ∧
  ∀ i j : V, gpi G.adj j < gpi G.adj i →
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : V → ℝ, InBalancedSet G x → ε ≤ x i - x j

/-! ## Section 3: Minimal Counterexamples & Exact Separation Hierarchy (`n = 3, 4, 5, 7`) -/

/-- Triangle `K₃` on `Fin 3`. -/
abbrev k3Graph : WeightedGraph (Fin 3) :=
  unitGraph (fun u v => u ≠ v) (fun _ _ h => h.symm) (fun _ h => h rfl)

/-- **Minimal Empty Balanced Set (`n = 3`)**: `B(K₃) = ∅` because stability forces `x₀+x₁+x₂ ≥ 3/2 > 1 = ν(K₃)`. -/
theorem k3_balanced_empty : ∀ x : Fin 3 → ℝ, ¬ InBalancedSet k3Graph x := by
  rintro x ⟨M, _, hx⟩
  have h01 : (1 : ℝ) ≤ x 0 + x 1 := hx.stable 0 1 (by decide)
  have h12 : (1 : ℝ) ≤ x 1 + x 2 := hx.stable 1 2 (by decide)
  have h20 : (1 : ℝ) ≤ x 2 + x 0 := hx.stable 2 0 (by decide)
  have htw := (isMaxWeightMatching_of_isBalanced hx).2
  have hsum : ∑ u : Fin 3, x u = x 0 + x 1 + x 2 := by simp [Fin.sum_univ_three, add_assoc]
  have hMle : M.twiceWeight ≤ 2 := by
    unfold Matching.twiceWeight
    rw [Fin.sum_univ_three]
    cases h0 : M.partner 0 with
    | none =>
      cases h1 : M.partner 1 <;> cases h2 : M.partner 2 <;> (simp; try norm_num)
    | some v0 =>
      have hv0 : v0 ≠ 0 := (M.adj_of_some 0 v0 h0).symm
      fin_cases v0
      · exact absurd rfl hv0
      · have h1 : M.partner 1 = some 0 := M.symm 0 1 h0
        have h2 : M.partner 2 = none := by
          cases h2' : M.partner 2 with
          | none => rfl
          | some w =>
            have hw2 : w ≠ 2 := (M.adj_of_some 2 w h2').symm
            fin_cases w
            · have := M.symm 2 0 h2'; rw [h0] at this; simp at this
            · have := M.symm 2 1 h2'; rw [h1] at this; simp at this
            · exact absurd rfl hw2
        simp [h1, h2]; norm_num
      · have h2 : M.partner 2 = some 0 := M.symm 0 2 h0
        have h1 : M.partner 1 = none := by
          cases h1' : M.partner 1 with
          | none => rfl
          | some w =>
            have hw1 : w ≠ 1 := (M.adj_of_some 1 w h1').symm
            fin_cases w
            · have := M.symm 1 0 h1'; rw [h0] at this; simp at this
            · exact absurd rfl hw1
            · have := M.symm 1 2 h1'; rw [h2] at this; simp at this
        simp [h1, h2]; norm_num
  rw [hsum] at htw
  linarith

/-- The 4-vertex Paw graph (`K₃` on `{0, 1, 2}` plus pendant edge `(2, 3)`). -/
def pawAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

instance : DecidableRel pawAdj := fun u v => by unfold pawAdj; infer_instance

abbrev pawGraph : WeightedGraph (Fin 4) :=
  unitGraph pawAdj (by decide) (by decide)

def pawMatch : Matching pawGraph where
  partner := fun
    | 0 => some 1
    | 1 => some 0
    | 2 => some 3
    | 3 => some 2
  symm := by decide
  adj_of_some := by decide

/-- **Minimal Strict Sign-Reversal Counterexample (`n = 4`, Paw Graph)**:
    GPI gives `g = (0, 0, 1, 1)`, yet `B(Paw)` is the UNIQUE singleton `(1/2, 1/2, 3/4, 1/4)`.
    In particular `g₃ = 1 > 0 = g₀` strictly, while `x₃ = 1/4 < 1/2 = x₀` strictly for EVERY `x ∈ B(Paw)`! -/
theorem paw_strict_sign_reversal :
    gpi pawGraph.adj 0 = 0 ∧ gpi pawGraph.adj 1 = 0 ∧
    gpi pawGraph.adj 2 = 1 ∧ gpi pawGraph.adj 3 = 1 ∧
    (∀ x : Fin 4 → ℝ, InBalancedSet pawGraph x ↔
      x 0 = 1 / 2 ∧ x 1 = 1 / 2 ∧ x 2 = 3 / 4 ∧ x 3 = 1 / 4) ∧
    gpi pawGraph.adj 0 < gpi pawGraph.adj 3 ∧
    (∀ x : Fin 4 → ℝ, InBalancedSet pawGraph x → x 3 - x 0 = -(1 / 4)) ∧
    ¬ ExistentialStrictAgrees pawGraph := by
  have hg0 : gpi pawGraph.adj 0 = 0 := by decide
  have hg1 : gpi pawGraph.adj 1 = 0 := by decide
  have hg2 : gpi pawGraph.adj 2 = 1 := by decide
  have hg3 : gpi pawGraph.adj 3 = 1 := by decide
  let xStar : Fin 4 → ℝ := fun | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 3 / 4 | 3 => 1 / 4
  have hxStar_bal : IsBalanced pawGraph pawMatch xStar := by
    have hα : ∀ u : Fin 4, outsideOption pawGraph pawMatch xStar u =
        match u with | 0 => 1 / 4 | 1 => 1 / 4 | 2 => 1 / 2 | 3 => 0 := by
      intro u; fin_cases u
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨by norm_num, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xStar]; try norm_num)
        · have h := sub_le_outsideOption pawGraph pawMatch xStar (u := 0) (k := 2) (by decide) (by decide)
          exact le_trans (by dsimp only [xStar]; norm_num) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨by norm_num, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xStar]; try norm_num)
        · have h := sub_le_outsideOption pawGraph pawMatch xStar (u := 1) (k := 2) (by decide) (by decide)
          exact le_trans (by dsimp only [xStar]; norm_num) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨by norm_num, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xStar]; try norm_num)
        · have h := sub_le_outsideOption pawGraph pawMatch xStar (u := 2) (k := 0) (by decide) (by decide)
          exact le_trans (by dsimp only [xStar]; norm_num) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne
        · exact zero_le_outsideOption _ _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; fin_cases u <;> (simp [xStar]; try norm_num)
    · intro u hu; fin_cases u <;> simp [pawMatch] at hu
    · intro u v huv; fin_cases u <;> fin_cases v <;> simp [pawMatch] at huv <;>
        (simp [xStar]; try norm_num)
    · intro u v hadj; fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | (simp [xStar]; try norm_num)
    · intro u v huv; rw [hα u, hα v]
      fin_cases u <;> fin_cases v <;> simp [pawMatch] at huv <;> (simp [xStar]; try norm_num)
  have hMmax : IsMaxWeightMatching pawGraph pawMatch :=
    (isMaxWeightMatching_of_isBalanced hxStar_bal).1
  have hchar : ∀ x : Fin 4 → ℝ, InBalancedSet pawGraph x ↔
      x 0 = 1 / 2 ∧ x 1 = 1 / 2 ∧ x 2 = 3 / 4 ∧ x 3 = 1 / 4 := by
    intro x
    rw [inBalancedSet_iff_of_max hMmax]
    constructor
    · intro hx
      have he01 : x 0 + x 1 = 1 := hx.matched_eff 0 1 rfl
      have he23 : x 2 + x 3 = 1 := hx.matched_eff 2 3 rfl
      -- Both 0 and 1 have ONLY non-matching neighbor 2, so α₀ = α₁ = max 0 (1 - x 2)!
      have hα0 : outsideOption pawGraph pawMatch x 0 = max 0 (1 - x 2) := by
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨le_max_left 0 _, fun k hadj hne => ?_⟩
          fin_cases k
          · exact absurd hadj (by decide)
          · exact absurd rfl hne
          · exact le_max_right 0 _
          · exact absurd hadj (by decide)
        · exact max_le (zero_le_outsideOption _ _ _ _)
            (sub_le_outsideOption pawGraph pawMatch x (by decide) (by decide))
      have hα1 : outsideOption pawGraph pawMatch x 1 = max 0 (1 - x 2) := by
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨le_max_left 0 _, fun k hadj hne => ?_⟩
          fin_cases k
          · exact absurd rfl hne
          · exact absurd hadj (by decide)
          · exact le_max_right 0 _
          · exact absurd hadj (by decide)
        · exact max_le (zero_le_outsideOption _ _ _ _)
            (sub_le_outsideOption pawGraph pawMatch x (by decide) (by decide))
      have hb01 := hx.balanced 0 1 rfl
      rw [hα0, hα1] at hb01
      have hx0 : x 0 = 1 / 2 := by linarith
      have hx1 : x 1 = 1 / 2 := by linarith
      have hα2 : outsideOption pawGraph pawMatch x 2 = 1 / 2 := by
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨by norm_num, fun k hadj hne => ?_⟩
          fin_cases k
          · simp [hx0]; norm_num
          · simp [hx1]; norm_num
          · exact absurd hadj (by decide)
          · exact absurd rfl hne
        · have h := sub_le_outsideOption pawGraph pawMatch x (u := 2) (k := 0) (by decide) (by decide)
          exact le_trans (by dsimp only; linarith) h
      have hα3 : outsideOption pawGraph pawMatch x 3 = 0 := by
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k
          · exact absurd hadj (by decide)
          · exact absurd hadj (by decide)
          · exact absurd rfl hne
          · exact absurd hadj (by decide)
        · exact zero_le_outsideOption _ _ _ _
      have hb23 := hx.balanced 2 3 rfl
      rw [hα2, hα3] at hb23
      exact ⟨hx0, hx1, by linarith, by linarith⟩
    · rintro ⟨hx0, hx1, hx2, hx3⟩
      have hxeq : x = xStar := by
        ext u; fin_cases u
        · exact hx0
        · exact hx1
        · exact hx2
        · exact hx3
      rw [hxeq]; exact hxStar_bal
  refine ⟨hg0, hg1, hg2, hg3, hchar, by omega, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx0, _, _, hx3⟩ := (hchar x).mp hx
    linarith
  · rintro ⟨x, hx, hstr⟩
    obtain ⟨hx0, _, _, hx3⟩ := (hchar x).mp hx
    have hlt := hstr 0 3 (by omega)
    linarith

/-- The 5-vertex Broom tree: edges `(0,1), (1,2), (2,3), (2,4)`. -/
def broom5Adj (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)

instance : DecidableRel broom5Adj := fun u v => by unfold broom5Adj; infer_instance

abbrev broom5Graph : WeightedGraph (Fin 5) :=
  unitGraph broom5Adj (by decide) (by decide)

def broom5Match : Matching broom5Graph where
  partner := fun
    | 0 => some 1
    | 1 => some 0
    | 2 => some 3
    | 3 => some 2
    | 4 => none
  symm := by decide
  adj_of_some := by decide

/-- **Minimal Tree Counterexample (`n = 5`, Broom5)**:
    GPI gives `g = (2, 0, 2, 0, 0)`, yet `B(Broom5)` is the UNIQUE singleton `(1/2, 1/2, 1, 0, 0)`.
    Thus `g₀ = 2 > 0 = g₁` collapses to `x₀ = x₁ = 1/2` (failing strict/robust agreement even on a tree!). -/
theorem broom5_tree_robust_failure :
    gpi broom5Graph.adj 0 = 2 ∧ gpi broom5Graph.adj 1 = 0 ∧
    gpi broom5Graph.adj 2 = 2 ∧ gpi broom5Graph.adj 3 = 0 ∧ gpi broom5Graph.adj 4 = 0 ∧
    (∀ x : Fin 5 → ℝ, InBalancedSet broom5Graph x ↔
      x 0 = 1 / 2 ∧ x 1 = 1 / 2 ∧ x 2 = 1 ∧ x 3 = 0 ∧ x 4 = 0) ∧
    ¬ ExistentialStrictAgrees broom5Graph := by
  have hg0 : gpi broom5Graph.adj 0 = 2 := by decide
  have hg1 : gpi broom5Graph.adj 1 = 0 := by decide
  have hg2 : gpi broom5Graph.adj 2 = 2 := by decide
  have hg3 : gpi broom5Graph.adj 3 = 0 := by decide
  have hg4 : gpi broom5Graph.adj 4 = 0 := by decide
  -- Witness balanced outcome `x* = (1/2, 1/2, 1, 0, 0)` on `broom5Match` (which certifies `IsMaxWeightMatching`!).
  let xStar : Fin 5 → ℝ := fun | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 1 | 3 => 0 | 4 => 0
  have hxStar_bal : IsBalanced broom5Graph broom5Match xStar := by
    have hα : ∀ u : Fin 5, outsideOption broom5Graph broom5Match xStar u =
        match u with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 := by
      intro u; fin_cases u
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne
        · exact zero_le_outsideOption _ _ _ _
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xStar])
        · exact zero_le_outsideOption _ _ _ _
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨by norm_num, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xStar]; try norm_num)
        · have h := sub_le_outsideOption broom5Graph broom5Match xStar (u := 2) (k := 4) (by decide) (by decide)
          exact le_trans (by dsimp only [xStar]; norm_num) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne
        · exact zero_le_outsideOption _ _ _ _
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xStar])
        · exact zero_le_outsideOption _ _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; fin_cases u <;> (simp [xStar]; try norm_num)
    · intro u hu; fin_cases u <;> simp [broom5Match, xStar] at hu ⊢
    · intro u v huv; fin_cases u <;> fin_cases v <;> simp [broom5Match] at huv <;>
        (simp [xStar]; try norm_num)
    · intro u v hadj; fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | (simp [xStar]; try norm_num)
    · intro u v huv; rw [hα u, hα v]
      fin_cases u <;> fin_cases v <;> simp [broom5Match] at huv <;> simp [xStar]
  have hMmax : IsMaxWeightMatching broom5Graph broom5Match :=
    (isMaxWeightMatching_of_isBalanced hxStar_bal).1
  have hchar : ∀ x : Fin 5 → ℝ, InBalancedSet broom5Graph x ↔
      x 0 = 1 / 2 ∧ x 1 = 1 / 2 ∧ x 2 = 1 ∧ x 3 = 0 ∧ x 4 = 0 := by
    intro x
    rw [inBalancedSet_iff_of_max hMmax]
    constructor
    · intro hx
      have hx4 : x 4 = 0 := hx.unmatched_zero 4 rfl
      have h24 : 1 ≤ x 2 + x 4 := hx.stable 2 4 (by decide)
      have he23 : x 2 + x 3 = 1 := hx.matched_eff 2 3 rfl
      have hx3nn : 0 ≤ x 3 := hx.nonneg 3
      have hx2 : x 2 = 1 := by linarith
      have hx3 : x 3 = 0 := by linarith
      have hα0 : outsideOption broom5Graph broom5Match x 0 = 0 := by
        apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne
        · exact zero_le_outsideOption _ _ _ _
      have hα1 : outsideOption broom5Graph broom5Match x 1 = 0 := by
        apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [hx2])
        · exact zero_le_outsideOption _ _ _ _
      have hb01 := hx.balanced 0 1 rfl
      rw [hα0, hα1] at hb01
      have he01 : x 0 + x 1 = 1 := hx.matched_eff 0 1 rfl
      exact ⟨by linarith, by linarith, hx2, hx3, hx4⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩
      have hxeq : x = xStar := by
        ext u; fin_cases u
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
      rw [hxeq]; exact hxStar_bal
  refine ⟨hg0, hg1, hg2, hg3, hg4, hchar, ?_⟩
  rintro ⟨x, hx, hstr⟩
  obtain ⟨h0, h1, _, _, _⟩ := (hchar x).mp hx
  have hlt := hstr 1 0 (by omega)
  linarith

/-- Disjoint union `C₄ ⊔ P₃` on `Fin 7`: `C₄` on `{0, 1, 2, 3}` and `P₃` on `{4, 5, 6}`. -/
def c4uP3Adj (u v : Fin 7) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
  (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
  (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)

instance : DecidableRel c4uP3Adj := fun u v => by unfold c4uP3Adj; infer_instance

abbrev c4uP3Graph : WeightedGraph (Fin 7) :=
  unitGraph c4uP3Adj (by decide) (by decide)

def c4uP3Match : Matching c4uP3Graph where
  partner := fun
    | 0 => some 1
    | 1 => some 0
    | 2 => some 3
    | 3 => some 2
    | 4 => some 5
    | 5 => some 4
    | 6 => none
  symm := by decide
  adj_of_some := by decide

/-- **Separation of Existential Strict Agreement vs. Volchenkov's Robust Strict Agreement (`C₄ ⊔ P₃`)**:
    GPI is `(2, 2, 2, 2, 0, 2, 0)`. The balanced set contains `(t, 1-t, t, 1-t, 0, 1, 0)` for all
    `t ∈ [0, 1]`. Thus `t = 1/2` witnesses `ExistentialStrictAgrees`, whereas `t = 0` gives
    `x₀ - x₄ = 0` despite `g₀ = 2 > 0 = g₄`, refuting `RobustStrictAgrees` (`inf(x₀ - x₄) = 0`). -/
theorem c4_union_p3_separates_existential_and_robust :
    gpi c4uP3Graph.adj 0 = 2 ∧ gpi c4uP3Graph.adj 4 = 0 ∧
    ExistentialStrictAgrees c4uP3Graph ∧
    ¬ RobustStrictAgrees c4uP3Graph := by
  have hg0 : gpi c4uP3Graph.adj 0 = 2 := by decide
  have hg1 : gpi c4uP3Graph.adj 1 = 2 := by decide
  have hg2 : gpi c4uP3Graph.adj 2 = 2 := by decide
  have hg3 : gpi c4uP3Graph.adj 3 = 2 := by decide
  have hg4 : gpi c4uP3Graph.adj 4 = 0 := by decide
  have hg5 : gpi c4uP3Graph.adj 5 = 2 := by decide
  have hg6 : gpi c4uP3Graph.adj 6 = 0 := by decide
  let xt : ℝ → Fin 7 → ℝ := fun t => fun
    | 0 => t | 1 => 1 - t | 2 => t | 3 => 1 - t | 4 => 0 | 5 => 1 | 6 => 0
  have hbal : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsBalanced c4uP3Graph c4uP3Match (xt t) := by
    intro t ht0 ht1
    have hα : ∀ u : Fin 7, outsideOption c4uP3Graph c4uP3Match (xt t) u =
        match u with | 0 => t | 1 => 1 - t | 2 => t | 3 => 1 - t | 4 => 0 | 5 => 1 | 6 => 0 := by
      intro u; fin_cases u
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨ht0, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xt])
        · have h := sub_le_outsideOption c4uP3Graph c4uP3Match (xt t) (u := 0) (k := 3) (by decide) (by decide)
          exact le_trans (by dsimp only [xt]; linarith) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨by linarith, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xt])
        · have h := sub_le_outsideOption c4uP3Graph c4uP3Match (xt t) (u := 1) (k := 2) (by decide) (by decide)
          exact le_trans (by dsimp only [xt]; linarith) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨ht0, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xt])
        · have h := sub_le_outsideOption c4uP3Graph c4uP3Match (xt t) (u := 2) (k := 1) (by decide) (by decide)
          exact le_trans (by dsimp only [xt]; linarith) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨by linarith, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xt])
        · have h := sub_le_outsideOption c4uP3Graph c4uP3Match (xt t) (u := 3) (k := 0) (by decide) (by decide)
          exact le_trans (by dsimp only [xt]; linarith) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne
        · exact zero_le_outsideOption _ _ _ _
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨by norm_num, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xt])
        · have h := sub_le_outsideOption c4uP3Graph c4uP3Match (xt t) (u := 5) (k := 6) (by decide) (by decide)
          exact le_trans (by dsimp only [xt]; norm_num) h
      · apply le_antisymm
        · rw [outsideOption_le_iff]; refine ⟨le_rfl, fun k hadj hne => ?_⟩
          fin_cases k <;> first | exact absurd hadj (by decide) | exact absurd rfl hne | (simp [xt])
        · exact zero_le_outsideOption _ _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; fin_cases u <;> (simp [xt]; try linarith)
    · intro u hu; fin_cases u <;> simp [c4uP3Match, xt] at hu ⊢
    · intro u v huv; fin_cases u <;> fin_cases v <;> simp [c4uP3Match] at huv <;> simp [xt]
    · intro u v hadj; fin_cases u <;> fin_cases v <;>
        first | exact absurd hadj (by decide) | (simp [xt]; try linarith)
    · intro u v huv; rw [hα u, hα v]
      fin_cases u <;> fin_cases v <;> simp [c4uP3Match] at huv <;> simp [xt]
  have hMmax : IsMaxWeightMatching c4uP3Graph c4uP3Match :=
    (isMaxWeightMatching_of_isBalanced (hbal (1 / 2) (by norm_num) (by norm_num))).1
  refine ⟨hg0, hg4, ?_, ?_⟩
  · refine ⟨xt (1 / 2), ⟨c4uP3Match, hMmax, hbal (1 / 2) (by norm_num) (by norm_num)⟩, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hg0, hg1, hg2, hg3, hg4, hg5, hg6, xt] at hij ⊢ <;> norm_num
  · rintro ⟨_, hrob⟩
    obtain ⟨ε, hε, hbound⟩ := hrob 0 4 (by omega)
    have h0in : InBalancedSet c4uP3Graph (xt 0) :=
      ⟨c4uP3Match, hMmax, hbal 0 le_rfl zero_le_one⟩
    have hle := hbound (xt 0) h0in
    simp only [xt, sub_zero] at hle
    linarith

/-! ## Section 4: Infinite Families — Complete Path `P_n` Dichotomy & Complete Bipartite `K_{a,b}` -/

/-- Path graph `P_n` on `Fin n` with unit edge weights. -/
def pathAdj (n : ℕ) (u v : Fin n) : Prop :=
  u.val + 1 = v.val ∨ v.val + 1 = u.val

instance (n : ℕ) : DecidableRel (pathAdj n) := fun u v => by unfold pathAdj; infer_instance

abbrev pathGraph (n : ℕ) : WeightedGraph (Fin n) :=
  unitGraph (pathAdj n) (fun _ _ h => h.symm) (fun _ h => by unfold pathAdj at h; omega)

/-- Helper: moving strictly left from `i` along `P_n` gives alternating sum `(i % 2 : ℤ)`. -/
private lemma path_gpiFrom_left (n : ℕ) :
    ∀ (i fuel : ℕ) (hi : i < n) (S : Finset (Fin n)),
      i ≤ fuel →
      ⟨i, hi⟩ ∈ S →
      (∀ h : i + 1 < n, (⟨i + 1, h⟩ : Fin n) ∈ S) →
      (∀ j : Fin n, j.val < i → j ∉ S) →
      gpiFrom (pathAdj n) fuel S ⟨i, hi⟩ = (i % 2 : ℤ) := by
  intro i
  induction i with
  | zero =>
    intro fuel hi S _ _ hright _
    cases fuel with
    | zero => simp [gpiFrom]
    | succ fuel =>
      simp only [gpiFrom]
      have hempty : Finset.univ.filter (fun w : Fin n => pathAdj n ⟨0, hi⟩ w ∧ w ∉ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ ⟨hadj, hwnot⟩
        unfold pathAdj at hadj
        dsimp only at hadj
        have hw1 : w.val = 1 := by omega
        have h1lt : 1 < n := by omega
        have hweq : w = ⟨1, h1lt⟩ := Fin.ext hw1
        rw [hweq] at hwnot
        exact hwnot (hright h1lt)
      rw [hempty, Finset.sum_empty]; rfl
  | succ k ih =>
    intro fuel hi S hle hmem hright hleft
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [gpiFrom]
      have hklt : k < n := by omega
      have hsing : Finset.univ.filter (fun w : Fin n => pathAdj n ⟨k + 1, hi⟩ w ∧ w ∉ S) =
          {⟨k, hklt⟩} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hwnot⟩
          unfold pathAdj at hadj
          dsimp only at hadj
          rcases hadj with h1 | h2
          · have hlt : k + 2 < n := by omega
            have hweq : w = ⟨k + 2, hlt⟩ := Fin.ext (by dsimp only; omega)
            rw [hweq] at hwnot
            exact absurd (hright hlt) hwnot
          · exact Fin.ext (by dsimp only; omega)
        · rintro rfl
          exact ⟨Or.inr rfl, hleft ⟨k, hklt⟩ (Nat.lt_succ_self k)⟩
      rw [hsing, Finset.sum_singleton]
      have hrec := ih fuel hklt (insert ⟨k, hklt⟩ S) (by omega)
        (Finset.mem_insert_self _ _)
        (fun _ => Finset.mem_insert_of_mem hmem)
        (fun j hj hjm => by
          rcases Finset.mem_insert.mp hjm with rfl | hjS
          · dsimp only at hj; omega
          · exact hleft j (by omega) hjS)
      rw [hrec]
      omega

/-- Helper: moving strictly right from `i` along `P_n` gives alternating sum `((n - 1 - i) % 2 : ℤ)`. -/
private lemma path_gpiFrom_right (n : ℕ) :
    ∀ (d i fuel : ℕ) (hi : i < n) (S : Finset (Fin n)),
      n - 1 - i = d →
      d ≤ fuel →
      ⟨i, hi⟩ ∈ S →
      (∀ h : 0 < i, (⟨i - 1, by omega⟩ : Fin n) ∈ S) →
      (∀ j : Fin n, i < j.val → j ∉ S) →
      gpiFrom (pathAdj n) fuel S ⟨i, hi⟩ = (d % 2 : ℤ) := by
  intro d
  induction d with
  | zero =>
    intro i fuel hi S hd _ _ hleft _
    cases fuel with
    | zero => simp [gpiFrom]
    | succ fuel =>
      simp only [gpiFrom]
      have hempty : Finset.univ.filter (fun w : Fin n => pathAdj n ⟨i, hi⟩ w ∧ w ∉ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ ⟨hadj, hwnot⟩
        unfold pathAdj at hadj
        dsimp only at hadj
        rcases hadj with h1 | h2
        · omega
        · have h0 : 0 < i := by omega
          have hweq : w = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hweq] at hwnot
          exact hwnot (hleft h0)
      rw [hempty, Finset.sum_empty]; rfl
  | succ d ih =>
    intro i fuel hi S hd hle hmem hleft hright
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [gpiFrom]
      have hi1 : i + 1 < n := by omega
      have hsing : Finset.univ.filter (fun w : Fin n => pathAdj n ⟨i, hi⟩ w ∧ w ∉ S) =
          {⟨i + 1, hi1⟩} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hwnot⟩
          unfold pathAdj at hadj
          dsimp only at hadj
          rcases hadj with h1 | h2
          · exact Fin.ext (by dsimp only; omega)
          · have h0 : 0 < i := by omega
            have hweq : w = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hweq] at hwnot
            exact absurd (hleft h0) hwnot
        · rintro rfl
          exact ⟨Or.inl rfl, hright ⟨i + 1, hi1⟩ (Nat.lt_succ_self i)⟩
      rw [hsing, Finset.sum_singleton]
      have hrec := ih (i + 1) fuel hi1 (insert ⟨i + 1, hi1⟩ S) (by omega) (by omega)
        (Finset.mem_insert_self _ _)
        (fun _ => Finset.mem_insert_of_mem (by convert hmem using 1; exact Fin.ext (by dsimp only; omega)))
        (fun j hj hjm => by
          rcases Finset.mem_insert.mp hjm with rfl | hjS
          · dsimp only at hj; omega
          · exact hright j (by omega) hjS)
      rw [hrec]
      omega

/-- **Exact Closed-Form GPI for ALL Paths `P_n` (`n ≥ 2`)**:
    `g_i(P_n) = (i mod 2) + ((n - 1 - i) mod 2)`. -/
theorem pathGraph_gpi_exact (n : ℕ) (hn : 2 ≤ n) (u : Fin n) :
    gpi (pathGraph n).adj u = (u.val % 2 : ℤ) + ((n - 1 - u.val) % 2 : ℤ) := by
  rcases u with ⟨i, hi⟩
  unfold gpi
  rw [Fintype.card_fin]
  dsimp only [pathGraph, unitGraph]
  have hfuel : gpiFrom (pathAdj n) n {⟨i, hi⟩} ⟨i, hi⟩ =
      gpiFrom (pathAdj n) ((n - 1) + 1) {⟨i, hi⟩} ⟨i, hi⟩ := by congr 1; omega
  rw [hfuel]
  simp only [gpiFrom]
  by_cases hi0 : i = 0
  · subst hi0
    have h1lt : 1 < n := by omega
    have hsing : Finset.univ.filter (fun w : Fin n => pathAdj n ⟨0, hi⟩ w ∧ w ∉ ({⟨0, hi⟩} : Finset (Fin n))) =
        {⟨1, h1lt⟩} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pathAdj]
      constructor
      · rintro ⟨h1 | h2, _⟩
        · exact Fin.ext (by dsimp only at h1 ⊢; omega)
        · omega
      · rintro rfl; exact ⟨Or.inl rfl, by intro h; simp at h⟩
    rw [hsing, Finset.sum_singleton]
    have hrec := path_gpiFrom_right n (n - 2) 1 (n - 1) h1lt (insert ⟨1, h1lt⟩ {⟨0, hi⟩})
      (by omega) (by omega) (Finset.mem_insert_self _ _)
      (fun _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (fun j hj hjm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjm
        rcases hjm with rfl | rfl <;> (dsimp only at hj; omega))
    rw [hrec]; omega
  · by_cases hin : i + 1 = n
    · have hlt : i - 1 < n := by omega
      have hsing : Finset.univ.filter (fun w : Fin n => pathAdj n ⟨i, hi⟩ w ∧ w ∉ ({⟨i, hi⟩} : Finset (Fin n))) =
          {⟨i - 1, hlt⟩} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pathAdj]
        constructor
        · rintro ⟨h1 | h2, _⟩
          · omega
          · exact Fin.ext (by dsimp only at h2 ⊢; omega)
        · rintro rfl; exact ⟨Or.inr (by dsimp only; omega), by intro h; simp only [Fin.mk.injEq] at h; omega⟩
      rw [hsing, Finset.sum_singleton]
      have hrec := path_gpiFrom_left n (i - 1) (n - 1) hlt (insert ⟨i - 1, hlt⟩ {⟨i, hi⟩})
        (by omega) (Finset.mem_insert_self _ _)
        (fun h => Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))))
        (fun j hj hjm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjm
          rcases hjm with rfl | rfl <;> (dsimp only at hj; omega))
      rw [hrec]; omega
    · -- Interior vertex `0 < i` and `i + 1 < n`: exactly two neighbors `i - 1` and `i + 1`!
      have hl : i - 1 < n := by omega
      have hr : i + 1 < n := by omega
      have hpair : Finset.univ.filter (fun w : Fin n => pathAdj n ⟨i, hi⟩ w ∧ w ∉ ({⟨i, hi⟩} : Finset (Fin n))) =
          {⟨i - 1, hl⟩, ⟨i + 1, hr⟩} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, pathAdj]
        constructor
        · rintro ⟨h1 | h2, _⟩
          · right; exact Fin.ext (by dsimp only at h1 ⊢; omega)
          · left; exact Fin.ext (by dsimp only at h2 ⊢; omega)
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (by dsimp only; omega), by intro h; simp only [Fin.mk.injEq] at h; omega⟩
          · exact ⟨Or.inl rfl, by intro h; simp only [Fin.mk.injEq] at h; omega⟩
      have hne : (⟨i - 1, hl⟩ : Fin n) ≠ ⟨i + 1, hr⟩ := by intro h; simp only [Fin.mk.injEq] at h; omega
      rw [hpair, Finset.sum_pair hne]
      have hL := path_gpiFrom_left n (i - 1) (n - 1) hl (insert ⟨i - 1, hl⟩ {⟨i, hi⟩})
        (by omega) (Finset.mem_insert_self _ _)
        (fun h => Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))))
        (fun j hj hjm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjm
          rcases hjm with rfl | rfl <;> (dsimp only at hj; omega))
      have hR := path_gpiFrom_right n (n - 1 - (i + 1)) (i + 1) (n - 1) hr (insert ⟨i + 1, hr⟩ {⟨i, hi⟩})
        rfl (by omega) (Finset.mem_insert_self _ _)
        (fun _ => Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))))
        (fun j hj hjm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjm
          rcases hjm with rfl | rfl <;> (dsimp only at hj; omega))
      rw [hL, hR]
      omega

/-- Canonical maximum matching on an odd path `P_{2m+1}`: `{(0,1), (2,3), ..., (2m-2, 2m-1)}` leaving `2m` unmatched. -/
def oddPathMatch (m : ℕ) : Matching (pathGraph (2 * m + 1)) where
  partner := fun u =>
    if h : u.val = 2 * m then none
    else if h2 : u.val % 2 = 0 then some ⟨u.val + 1, by omega⟩
    else some ⟨u.val - 1, by omega⟩
  symm := by
    intro u v huv
    by_cases h0 : u.val = 2 * m
    · simp only [h0, ↓reduceDIte] at huv; cases huv
    · simp only [h0, ↓reduceDIte] at huv
      by_cases h1 : u.val % 2 = 0
      · simp only [h1, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl
        have hne : u.val + 1 ≠ 2 * m := by omega
        have hmod : (u.val + 1) % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceDIte, hmod]
        exact congrArg some (Fin.ext (by dsimp only; omega))
      · simp only [h1, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl
        have hne : u.val - 1 ≠ 2 * m := by omega
        have hmod : (u.val - 1) % 2 = 0 := by omega
        simp only [hne, ↓reduceDIte, hmod]
        exact congrArg some (Fin.ext (by dsimp only; omega))
  adj_of_some := by
    intro u v huv
    by_cases h0 : u.val = 2 * m
    · simp only [h0, ↓reduceDIte] at huv; cases huv
    · simp only [h0, ↓reduceDIte] at huv
      by_cases h1 : u.val % 2 = 0
      · simp only [h1, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl; exact Or.inl rfl
      · simp only [h1, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl; exact Or.inr (by dsimp only; omega)

/-- **Infinite Positive Family 1 — ALL Odd Paths `P_{2m+1}` (`m ≥ 1`)**:
    Unique balanced outcome `x_{2k} = 0, x_{2k+1} = 1`; exact GPI `g_{2k} = 0, g_{2k+1} = 2`;
    both `UniversalOrdinalAgrees` and `RobustStrictAgrees` (uniform margin `1`) hold! -/
theorem odd_path_strong_robust_agreement (m : ℕ) (hm : 1 ≤ m) :
    let G := pathGraph (2 * m + 1)
    let xStar : Fin (2 * m + 1) → ℝ := fun u => if u.val % 2 = 0 then 0 else 1
    (∀ x : Fin (2 * m + 1) → ℝ, InBalancedSet G x ↔ x = xStar) ∧
    UniversalOrdinalAgrees G ∧
    RobustStrictAgrees G := by
  intro G xStar
  have hxStar_bal : IsBalanced G (oddPathMatch m) xStar := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; dsimp only [xStar]; split_ifs <;> norm_num
    · intro u hu
      dsimp only [oddPathMatch] at hu
      by_cases h0 : u.val = 2 * m
      · dsimp only [xStar]; simp [h0]
      · simp only [h0, ↓reduceDIte] at hu
        by_cases h1 : u.val % 2 = 0
        · simp only [h1, ↓reduceDIte] at hu; cases hu
        · simp only [h1, ↓reduceDIte] at hu; cases hu
    · intro u v huv
      dsimp only [oddPathMatch] at huv
      by_cases h0 : u.val = 2 * m
      · simp only [h0, ↓reduceDIte] at huv; cases huv
      · simp only [h0, ↓reduceDIte] at huv
        by_cases h1 : u.val % 2 = 0
        · simp only [h1, ↓reduceDIte] at huv
          rcases Option.some.inj huv with rfl
          have hodd : (u.val + 1) % 2 ≠ 0 := by omega
          dsimp only [xStar, G, pathGraph, unitGraph]
          simp [h1, hodd]
        · simp only [h1, ↓reduceDIte] at huv
          rcases Option.some.inj huv with rfl
          have heven : (u.val - 1) % 2 = 0 := by omega
          dsimp only [xStar, G, pathGraph, unitGraph]
          simp [h1, heven]
    · intro u v hadj
      dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj ⊢
      dsimp only [xStar]
      rcases hadj with h1 | h2
      · by_cases he : u.val % 2 = 0
        · have ho : v.val % 2 ≠ 0 := by omega
          simp [he, ho]
        · have hev : v.val % 2 = 0 := by omega
          simp [he, hev]
      · by_cases he : u.val % 2 = 0
        · have ho : v.val % 2 ≠ 0 := by omega
          simp [he, ho]
        · have hev : v.val % 2 = 0 := by omega
          simp [he, hev]
    · intro u v huv
      have hα_even : ∀ w : Fin (2 * m + 1), w.val % 2 = 0 →
          outsideOption G (oddPathMatch m) xStar w = 0 := fun w hw => by
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨le_rfl, fun k hadj _ => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj ⊢
          have hk : k.val % 2 ≠ 0 := by omega
          dsimp only [xStar]; simp [hk]
        · exact zero_le_outsideOption _ _ _ _
      have hα_odd : ∀ w : Fin (2 * m + 1), w.val % 2 ≠ 0 →
          outsideOption G (oddPathMatch m) xStar w = 1 := fun w hw => by
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨zero_le_one, fun k _ _ => ?_⟩
          dsimp only [G, pathGraph, unitGraph, xStar]
          split_ifs <;> norm_num
        · have hw1 : w.val + 1 < 2 * m + 1 := by omega
          have hadj : G.adj w ⟨w.val + 1, hw1⟩ := Or.inl rfl
          have hne : (oddPathMatch m).partner w ≠ some ⟨w.val + 1, hw1⟩ := by
            dsimp only [oddPathMatch]
            have hwm : w.val ≠ 2 * m := by omega
            simp only [hwm, hw, ↓reduceDIte]
            intro heq; have hval := congrArg Fin.val (Option.some.inj heq); dsimp only at hval; omega
          have h := sub_le_outsideOption G (oddPathMatch m) xStar hadj hne
          have hk0 : (w.val + 1) % 2 = 0 := by omega
          dsimp only [G, pathGraph, unitGraph, xStar] at h
          simp only [hk0, ↓reduceIte, sub_zero] at h
          exact h
      dsimp only [oddPathMatch] at huv
      by_cases h0 : u.val = 2 * m
      · simp only [h0, ↓reduceDIte] at huv; cases huv
      · simp only [h0, ↓reduceDIte] at huv
        by_cases h1 : u.val % 2 = 0
        · simp only [h1, ↓reduceDIte] at huv
          rcases Option.some.inj huv with rfl
          have ho : (u.val + 1) % 2 ≠ 0 := by omega
          rw [hα_even u h1, hα_odd ⟨u.val + 1, _⟩ (by dsimp only; exact ho)]
          dsimp only [xStar]; simp [h1, ho]
        · simp only [h1, ↓reduceDIte] at huv
          rcases Option.some.inj huv with rfl
          have he : (u.val - 1) % 2 = 0 := by omega
          rw [hα_odd u h1, hα_even ⟨u.val - 1, _⟩ (by dsimp only; exact he)]
          dsimp only [xStar]; simp [h1, he]
  have hMmax : IsMaxWeightMatching G (oddPathMatch m) :=
    (isMaxWeightMatching_of_isBalanced hxStar_bal).1
  have huniq : ∀ x : Fin (2 * m + 1) → ℝ, InBalancedSet G x ↔ x = xStar := by
    intro x
    rw [inBalancedSet_iff_of_max hMmax]
    constructor
    · intro hx
      -- Backwards induction from `2m` down to `0` using stability + matched efficiency!
      have hind : ∀ d : ℕ, ∀ (i : ℕ) (hi : i < 2 * m + 1), 2 * m - i = d →
          x ⟨i, hi⟩ = if i % 2 = 0 then 0 else 1 := by
        intro d
        induction d with
        | zero =>
          intro i hi hd
          have hi2m : i = 2 * m := by omega
          subst hi2m
          have hunm : (oddPathMatch m).partner ⟨2 * m, hi⟩ = none := by
            dsimp only [oddPathMatch]; simp
          rw [hx.unmatched_zero _ hunm]
          simp
        | succ d ih =>
          intro i hi hd
          have hi1 : i + 1 < 2 * m + 1 := by omega
          have hnext := ih (i + 1) hi1 (by omega)
          by_cases he : i % 2 = 0
          · -- Even `i < 2m`: matched to `i + 1`, where `x (i + 1) = 1`!
            have ho : (i + 1) % 2 ≠ 0 := by omega
            simp only [ho, ↓reduceIte] at hnext
            have hpart : (oddPathMatch m).partner ⟨i, hi⟩ = some ⟨i + 1, hi1⟩ := by
              dsimp only [oddPathMatch]
              have hne : i ≠ 2 * m := by omega
              simp [hne, he]
            have heff := hx.matched_eff ⟨i, hi⟩ ⟨i + 1, hi1⟩ hpart
            dsimp only [G, pathGraph, unitGraph] at heff
            simp only [he, ↓reduceIte]; linarith
          · -- Odd `i < 2m`: adjacent to even `i + 1` with `x (i + 1) = 0`, matched to `i - 1`!
            have he1 : (i + 1) % 2 = 0 := by omega
            simp only [he1, ↓reduceIte] at hnext
            have hst := hx.stable ⟨i, hi⟩ ⟨i + 1, hi1⟩ (Or.inl rfl)
            have him : i - 1 < 2 * m + 1 := by omega
            have hpart : (oddPathMatch m).partner ⟨i, hi⟩ = some ⟨i - 1, him⟩ := by
              dsimp only [oddPathMatch]
              have hne : i ≠ 2 * m := by omega
              simp [hne, he]
            have heff := hx.matched_eff ⟨i, hi⟩ ⟨i - 1, him⟩ hpart
            have hnn := hx.nonneg ⟨i - 1, him⟩
            dsimp only [G, pathGraph, unitGraph] at hst heff
            simp only [he, ↓reduceIte]; linarith
      ext u; exact hind (2 * m - u.val) u.val u.isLt rfl
    · rintro rfl; exact hxStar_bal
  have hg_val : ∀ u : Fin (2 * m + 1), gpi G.adj u = if u.val % 2 = 0 then 0 else 2 := fun u => by
    have h := pathGraph_gpi_exact (2 * m + 1) (by omega) u
    dsimp only [G]
    rw [h]; omega
  refine ⟨huniq, ⟨⟨xStar, (huniq xStar).mpr rfl⟩, fun x hx i j => ?_⟩,
    ⟨⟨xStar, (huniq xStar).mpr rfl⟩, fun i j hij => ?_⟩⟩
  · rw [(huniq x).mp hx, hg_val i, hg_val j]
    dsimp only [xStar]
    split_ifs <;> norm_num
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    rw [(huniq x).mp hx]
    rw [hg_val i, hg_val j] at hij
    dsimp only [xStar]
    split_ifs at hij ⊢ <;> first | (exfalso; omega) | norm_num

/-- Unique perfect matching on an even path `P_{2m}`: `{(0,1), (2,3), ..., (2m-2, 2m-1)}`. -/
def evenPathMatch (m : ℕ) : Matching (pathGraph (2 * m)) where
  partner := fun u =>
    if h2 : u.val % 2 = 0 then some ⟨u.val + 1, by omega⟩
    else some ⟨u.val - 1, by omega⟩
  symm := by
    intro u v huv
    by_cases h1 : u.val % 2 = 0
    · simp only [h1, ↓reduceDIte] at huv
      rcases Option.some.inj huv with rfl
      have ho : (u.val + 1) % 2 ≠ 0 := by omega
      simp only [ho, ↓reduceDIte]
      exact congrArg some (Fin.ext (by dsimp only; omega))
    · simp only [h1, ↓reduceDIte] at huv
      rcases Option.some.inj huv with rfl
      have he : (u.val - 1) % 2 = 0 := by omega
      simp only [he, ↓reduceDIte]
      exact congrArg some (Fin.ext (by dsimp only; omega))
  adj_of_some := by
    intro u v huv
    by_cases h1 : u.val % 2 = 0
    · simp only [h1, ↓reduceDIte] at huv
      rcases Option.some.inj huv with rfl; exact Or.inl rfl
    · simp only [h1, ↓reduceDIte] at huv
      rcases Option.some.inj huv with rfl; exact Or.inr (by dsimp only; omega)

/-- **Infinite Negative Family — ALL Even Paths `P_{2m}` (`m ≥ 1`)**:
    `B(P_{2m})` is the UNIQUE harmonic payoff vector `x_{2k} = (k+1)/(m+1)`, `x_{2k+1} = (m-k)/(m+1)`. -/
theorem even_path_unique_balanced_harmonic (m : ℕ) (hm : 1 ≤ m) :
    let G := pathGraph (2 * m)
    let xHarm : Fin (2 * m) → ℝ := fun u =>
      if u.val % 2 = 0 then ((u.val / 2 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
      else ((m - u.val / 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    ∀ x : Fin (2 * m) → ℝ, InBalancedSet G x ↔ x = xHarm := by
  intro G xHarm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hxHarm_bal : IsBalanced G (evenPathMatch m) xHarm := by
    have hα_even : ∀ u : Fin (2 * m), u.val % 2 = 0 →
        outsideOption G (evenPathMatch m) xHarm u = ((u.val / 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      intro u hu
      by_cases hu0 : u.val = 0
      · apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨by simp [hu0], fun k hadj hne => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj
          have hk1 : k.val = 1 := by omega
          have hkeq : k = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          exfalso; apply hne
          dsimp only [evenPathMatch]; simp [hu, hkeq]
        · rw [hu0]; simp [zero_le_outsideOption]
      · have hprev : u.val - 1 < 2 * m := by omega
        have hne_prev : (evenPathMatch m).partner u ≠ some ⟨u.val - 1, hprev⟩ := by
          dsimp only [evenPathMatch]; simp only [hu, ↓reduceDIte]
          intro heq; have hval := congrArg Fin.val (Option.some.inj heq); dsimp only at hval; omega
        have hprev_val : 1 - xHarm ⟨u.val - 1, hprev⟩ = ((u.val / 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          have ho : (u.val - 1) % 2 ≠ 0 := by omega
          have hd : (u.val - 1) / 2 = u.val / 2 - 1 := by omega
          dsimp only [xHarm]; simp only [ho, ↓reduceIte, hd]
          have hle : u.val / 2 - 1 ≤ m := by omega
          have hpos : 1 ≤ u.val / 2 := by omega
          field_simp [hm1_pos.ne']
          push_cast [Nat.cast_sub hle, Nat.cast_sub hpos]
          ring
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨by positivity, fun k hadj hne => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj ⊢
          rcases hadj with h1 | h2
          · exfalso; apply hne
            dsimp only [evenPathMatch]; simp only [hu, ↓reduceDIte]
            exact congrArg some (Fin.ext (by dsimp only; omega))
          · have hkeq : k = ⟨u.val - 1, hprev⟩ := Fin.ext (by dsimp only; omega)
            rw [hkeq, hprev_val]
        · have h := sub_le_outsideOption G (evenPathMatch m) xHarm (Or.inr (by dsimp only; omega)) hne_prev
          dsimp only [G, pathGraph, unitGraph] at h
          linarith
    have hα_odd : ∀ u : Fin (2 * m), u.val % 2 ≠ 0 →
        outsideOption G (evenPathMatch m) xHarm u =
          ((m - 1 - u.val / 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      intro u hu
      by_cases hulast : u.val + 1 = 2 * m
      · have hdiv : m - 1 - u.val / 2 = 0 := by omega
        rw [hdiv]; simp only [Nat.cast_zero, zero_div]
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨le_rfl, fun k hadj hne => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj
          rcases hadj with h1 | h2
          · omega
          · exfalso; apply hne
            dsimp only [evenPathMatch]; simp only [hu, ↓reduceDIte]
            exact congrArg some (Fin.ext (by dsimp only; omega))
        · exact zero_le_outsideOption _ _ _ _
      · have hnext : u.val + 1 < 2 * m := by omega
        have hne_next : (evenPathMatch m).partner u ≠ some ⟨u.val + 1, hnext⟩ := by
          dsimp only [evenPathMatch]; simp only [hu, ↓reduceDIte]
          intro heq; have hval := congrArg Fin.val (Option.some.inj heq); dsimp only at hval; omega
        have hnext_val : 1 - xHarm ⟨u.val + 1, hnext⟩ =
            ((m - 1 - u.val / 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          have he : (u.val + 1) % 2 = 0 := by omega
          have hd : (u.val + 1) / 2 = u.val / 2 + 1 := by omega
          dsimp only [xHarm]; simp only [he, ↓reduceIte, hd]
          have hle1 : 1 ≤ m := hm
          have hle2 : u.val / 2 ≤ m - 1 := by omega
          field_simp [hm1_pos.ne']
          push_cast [Nat.cast_sub hle2, Nat.cast_sub hle1]
          ring
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨by positivity, fun k hadj hne => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj ⊢
          rcases hadj with h1 | h2
          · have hkeq : k = ⟨u.val + 1, hnext⟩ := Fin.ext (by dsimp only; omega)
            rw [hkeq, hnext_val]
          · exfalso; apply hne
            dsimp only [evenPathMatch]; simp only [hu, ↓reduceDIte]
            exact congrArg some (Fin.ext (by dsimp only; omega))
        · have h := sub_le_outsideOption G (evenPathMatch m) xHarm (Or.inl rfl) hne_next
          dsimp only [G, pathGraph, unitGraph] at h
          linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; dsimp only [xHarm]; split_ifs <;> positivity
    · intro u hu; dsimp only [evenPathMatch] at hu; split_ifs at hu <;> simp at hu
    · intro u v huv
      dsimp only [evenPathMatch] at huv
      by_cases h1 : u.val % 2 = 0
      · simp only [h1, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl
        have ho : (u.val + 1) % 2 ≠ 0 := by omega
        have hd : (u.val + 1) / 2 = u.val / 2 := by omega
        have hle : u.val / 2 ≤ m := by omega
        dsimp only [xHarm, G, pathGraph, unitGraph]; simp only [h1, ho, ↓reduceIte, hd]
        field_simp [hm1_pos.ne']; push_cast [Nat.cast_sub hle]; ring
      · simp only [h1, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl
        have he : (u.val - 1) % 2 = 0 := by omega
        have hd : (u.val - 1) / 2 = u.val / 2 := by omega
        have hle : u.val / 2 ≤ m := by omega
        dsimp only [xHarm, G, pathGraph, unitGraph]; simp only [h1, he, ↓reduceIte, hd]
        field_simp [hm1_pos.ne']; push_cast [Nat.cast_sub hle]; ring
    · intro u v hadj
      dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj ⊢
      have hpair : ∀ (a b : Fin (2 * m)), a.val + 1 = b.val → 1 ≤ xHarm a + xHarm b := fun a b hab => by
        dsimp only [xHarm]
        by_cases ha : a.val % 2 = 0
        · have hb : b.val % 2 ≠ 0 := by omega
          have hd : b.val / 2 = a.val / 2 := by omega
          have hle : a.val / 2 ≤ m := by omega
          simp only [ha, hb, ↓reduceIte, hd]
          rw [← add_div, le_div_iff₀ hm1_pos, one_mul]
          push_cast [Nat.cast_sub hle]; linarith
        · have hb : b.val % 2 = 0 := by omega
          have hd : b.val / 2 = a.val / 2 + 1 := by omega
          have hle : a.val / 2 ≤ m := by omega
          simp only [ha, hb, ↓reduceIte, hd]
          rw [← add_div, le_div_iff₀ hm1_pos, one_mul]
          push_cast [Nat.cast_sub hle]; linarith
      rcases hadj with h1 | h2
      · exact hpair u v h1
      · rw [add_comm]; exact hpair v u h2
    · intro u v huv
      have hdiff_even : ∀ (w : Fin (2 * m)), w.val % 2 = 0 →
          xHarm w - outsideOption G (evenPathMatch m) xHarm w = 1 / ((m + 1 : ℕ) : ℝ) := fun w hw => by
        rw [hα_even w hw]; dsimp only [xHarm]; simp only [hw, ↓reduceIte]
        field_simp [hm1_pos.ne']; push_cast; ring
      have hdiff_odd : ∀ (w : Fin (2 * m)), w.val % 2 ≠ 0 →
          xHarm w - outsideOption G (evenPathMatch m) xHarm w = 1 / ((m + 1 : ℕ) : ℝ) := fun w hw => by
        rw [hα_odd w hw]; dsimp only [xHarm]; simp only [hw, ↓reduceIte]
        have hle1 : 1 ≤ m := hm
        have hle2 : w.val / 2 ≤ m - 1 := by omega
        have hle3 : w.val / 2 ≤ m := by omega
        field_simp [hm1_pos.ne']
        push_cast [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_sub hle3]
        ring
      dsimp only [evenPathMatch] at huv
      by_cases h1 : u.val % 2 = 0
      · simp only [h1, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl
        rw [hdiff_even u h1, hdiff_odd ⟨u.val + 1, _⟩ (by dsimp only; omega)]
      · simp only [h1, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl
        rw [hdiff_odd u h1, hdiff_even ⟨u.val - 1, _⟩ (by dsimp only; omega)]
  have hMmax : IsMaxWeightMatching G (evenPathMatch m) :=
    (isMaxWeightMatching_of_isBalanced hxHarm_bal).1
  intro x
  rw [inBalancedSet_iff_of_max hMmax]
  constructor
  · intro hx
    -- Exact arithmetic progression on even indices: `x_{2k} = (k + 1) * x_0` and `(m + 1) * x_0 = 1`!
    have hmatch_pair : ∀ (k : ℕ) (hk : k < m),
        x ⟨2 * k, by omega⟩ + x ⟨2 * k + 1, by omega⟩ = 1 := fun k hk => by
      have hp : (evenPathMatch m).partner ⟨2 * k, by omega⟩ = some ⟨2 * k + 1, by omega⟩ := by
        dsimp only [evenPathMatch]; simp
      exact hx.matched_eff _ _ hp
    have hα_e : ∀ (k : ℕ) (hk : k < m),
        outsideOption G (evenPathMatch m) x ⟨2 * k, by omega⟩ =
          if h0 : k = 0 then 0 else 1 - x ⟨2 * k - 1, by omega⟩ := fun k hk => by
      by_cases h0 : k = 0
      · subst h0; simp only [↓reduceDIte]
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨le_rfl, fun w hadj hne => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj
          have hw1 : w.val = 1 := by omega
          exfalso; apply hne
          dsimp only [evenPathMatch]; simp only [Nat.mul_zero, Nat.zero_mod, ↓reduceDIte]
          exact congrArg some (Fin.ext (by dsimp only; omega))
        · exact zero_le_outsideOption _ _ _ _
      · simp only [h0, ↓reduceDIte]
        have hprev_lt : 2 * k - 1 < 2 * m := by omega
        have hprev_le1 : x ⟨2 * k - 1, hprev_lt⟩ ≤ 1 := by
          have := hmatch_pair (k - 1) (by omega)
          have hnn := hx.nonneg ⟨2 * (k - 1), by omega⟩
          have heq : (⟨2 * (k - 1) + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * k - 1, hprev_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at this; linarith
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨by linarith, fun w hadj hne => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj ⊢
          rcases hadj with h1 | h2
          · exfalso; apply hne
            dsimp only [evenPathMatch]; simp only [Nat.mul_mod_right, ↓reduceDIte]
            exact congrArg some (Fin.ext (by dsimp only; omega))
          · have hweq : w = ⟨2 * k - 1, hprev_lt⟩ := Fin.ext (by dsimp only; omega)
            rw [hweq]
        · have hne : (evenPathMatch m).partner ⟨2 * k, by omega⟩ ≠ some ⟨2 * k - 1, hprev_lt⟩ := by
            dsimp only [evenPathMatch]; simp only [Nat.mul_mod_right, ↓reduceDIte]
            intro heq; have hval := congrArg Fin.val (Option.some.inj heq); dsimp only at hval; omega
          exact sub_le_outsideOption G (evenPathMatch m) x (Or.inr (by dsimp only; omega)) hne
    have hα_o : ∀ (k : ℕ) (hk : k < m),
        outsideOption G (evenPathMatch m) x ⟨2 * k + 1, by omega⟩ =
          if hlast : k + 1 = m then 0 else 1 - x ⟨2 * k + 2, by omega⟩ := fun k hk => by
      by_cases hlast : k + 1 = m
      · simp only [hlast, ↓reduceDIte]
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨le_rfl, fun w hadj hne => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj
          rcases hadj with h1 | h2
          · omega
          · exfalso; apply hne
            dsimp only [evenPathMatch]
            have ho : (2 * k + 1) % 2 ≠ 0 := by omega
            simp only [ho, ↓reduceDIte]
            exact congrArg some (Fin.ext (by dsimp only; omega))
        · exact zero_le_outsideOption _ _ _ _
      · simp only [hlast, ↓reduceDIte]
        have hnext_lt : 2 * k + 2 < 2 * m := by omega
        have hnext_le1 : x ⟨2 * k + 2, hnext_lt⟩ ≤ 1 := by
          have := hmatch_pair (k + 1) (by omega)
          have hnn := hx.nonneg ⟨2 * (k + 1) + 1, by omega⟩
          have heq : (⟨2 * (k + 1), by omega⟩ : Fin (2 * m)) = ⟨2 * k + 2, hnext_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at this; linarith
        apply le_antisymm
        · rw [outsideOption_le_iff]
          refine ⟨by linarith, fun w hadj hne => ?_⟩
          dsimp only [G, pathGraph, unitGraph, pathAdj] at hadj ⊢
          rcases hadj with h1 | h2
          · have hweq : w = ⟨2 * k + 2, hnext_lt⟩ := Fin.ext (by dsimp only; omega)
            rw [hweq]
          · exfalso; apply hne
            dsimp only [evenPathMatch]
            have ho : (2 * k + 1) % 2 ≠ 0 := by omega
            simp only [ho, ↓reduceDIte]
            exact congrArg some (Fin.ext (by dsimp only; omega))
        · have hne : (evenPathMatch m).partner ⟨2 * k + 1, by omega⟩ ≠ some ⟨2 * k + 2, hnext_lt⟩ := by
            dsimp only [evenPathMatch]
            have ho : (2 * k + 1) % 2 ≠ 0 := by omega
            simp only [ho, ↓reduceDIte]
            intro heq; have hval := congrArg Fin.val (Option.some.inj heq); dsimp only at hval; omega
          exact sub_le_outsideOption G (evenPathMatch m) x (Or.inl rfl) hne
    -- Prove by strong induction on `k < m` that `x (2*k) = (k + 1) * x 0`!
    set x0 : ℝ := x ⟨0, by omega⟩
    have hlin : ∀ (k : ℕ) (hk : k < m), x ⟨2 * k, by omega⟩ = ((k + 1 : ℕ) : ℝ) * x0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _ | k
        · intro _; simp [x0]
        · intro hk1
          have hk : k < m := by omega
          have hb := hx.balanced ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩
            (by dsimp only [evenPathMatch]; simp)
          rw [hα_e k hk, hα_o k hk] at hb
          have hnotlast : k + 1 ≠ m := by omega
          simp only [hnotlast, ↓reduceDIte] at hb
          have heffk := hmatch_pair k hk
          have ihk := ih k (Nat.lt_succ_self k) hk
          have hnext_eq : (⟨2 * (k + 1), by omega⟩ : Fin (2 * m)) = ⟨2 * k + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hnext_eq]
          by_cases hk0 : k = 0
          · subst hk0
            simp only [↓reduceDIte, Nat.mul_zero, Nat.zero_add, Nat.cast_one, one_mul] at hb ihk ⊢
            push_cast; linarith
          · simp only [hk0, ↓reduceDIte] at hb
            have hprev_eff := hmatch_pair (k - 1) (by omega)
            have hprev_e := ih (k - 1) (by omega) (by omega)
            have heq1 : (⟨2 * (k - 1) + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq1] at hprev_eff
            have hcast : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
            rw [hcast] at hprev_e
            push_cast at ihk ⊢
            linarith
    -- Boundary at `k = m - 1` fixes `(m + 1) * x0 = 1`!
    have hx0_val : x0 = 1 / ((m + 1 : ℕ) : ℝ) := by
      have hm1 : m - 1 < m := by omega
      have hb := hx.balanced ⟨2 * (m - 1), by omega⟩ ⟨2 * (m - 1) + 1, by omega⟩
        (by dsimp only [evenPathMatch]; simp)
      rw [hα_e (m - 1) hm1, hα_o (m - 1) hm1] at hb
      have hlast : (m - 1) + 1 = m := by omega
      simp only [hlast, ↓reduceDIte] at hb
      have heffm := hmatch_pair (m - 1) hm1
      have hlinm := hlin (m - 1) hm1
      have hcm : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by rw [Nat.sub_add_cancel hm]
      rw [hcm] at hlinm
      have hprod : ((m + 1 : ℕ) : ℝ) * x0 = 1 := by
        by_cases hm_eq1 : m - 1 = 0
        · simp only [hm_eq1, ↓reduceDIte] at hb
          have hmval : m = 1 := by omega
          subst hmval; simp at hb heffm hlinm ⊢; linarith
        · simp only [hm_eq1, ↓reduceDIte] at hb
          have hprev_eff := hmatch_pair (m - 2) (by omega)
          have hprev_lin := hlin (m - 2) (by omega)
          have heq1 : (⟨2 * (m - 2) + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * (m - 1) - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq1] at hprev_eff
          have hcm2 : ((m - 2 + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            have : m - 2 + 1 = m - 1 := by omega
            rw [this, Nat.cast_sub hm]; push_cast; ring
          rw [hcm2] at hprev_lin
          push_cast; linarith
      rw [eq_div_iff hm1_pos.ne']
      linarith
    ext u
    dsimp only [xHarm]
    by_cases hu : u.val % 2 = 0
    · simp only [hu, ↓reduceIte]
      have hku : u.val / 2 < m := by omega
      have hu_eq : u = ⟨2 * (u.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hux : x u = x ⟨2 * (u.val / 2), by omega⟩ := congrArg x hu_eq
      rw [hux, hlin (u.val / 2) hku, hx0_val]; ring
    · simp only [hu, ↓reduceIte]
      have hku : u.val / 2 < m := by omega
      have hu_eq : u = ⟨2 * (u.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hux : x u = x ⟨2 * (u.val / 2) + 1, by omega⟩ := congrArg x hu_eq
      have heff := hmatch_pair (u.val / 2) hku
      have hlin_e := hlin (u.val / 2) hku
      have hx1 : x ⟨2 * (u.val / 2) + 1, by omega⟩ = 1 - x ⟨2 * (u.val / 2), by omega⟩ := by linarith
      rw [hux, hx1, hlin_e, hx0_val]
      have hle : u.val / 2 ≤ m := by omega
      field_simp [hm1_pos.ne']
      push_cast [Nat.cast_sub hle]
      ring
  · rintro rfl; exact hxHarm_bal

/-- **Complete Path Dichotomy (`n ≥ 2`)**:
    `P_n` satisfies `ExistentialOrdinalAgrees` if and only if `n = 2` or `n` is odd!
    In particular, `P₄` (`m = 2`) is the minimal even-path counterexample. -/
theorem path_ordinal_agreement_iff (n : ℕ) (hn : 2 ≤ n) :
    ExistentialOrdinalAgrees (pathGraph n) ↔ n = 2 ∨ n % 2 = 1 := by
  constructor
  · intro ⟨x, hx, hord⟩
    by_cases hodd : n % 2 = 1
    · exact Or.inr hodd
    · left
      by_contra hne2
      obtain ⟨m, hnm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm2 : 2 ≤ m := by omega
      subst hnm
      have hx_eq := (even_path_unique_balanced_harmonic m (by omega) x).mp hx
      have hg0 := pathGraph_gpi_exact (2 * m) (by omega) ⟨0, by omega⟩
      have hg1 := pathGraph_gpi_exact (2 * m) (by omega) ⟨1, by omega⟩
      have hgeq : gpi (pathGraph (2 * m)).adj ⟨0, by omega⟩ =
          gpi (pathGraph (2 * m)).adj ⟨1, by omega⟩ := by rw [hg0, hg1]; dsimp only; omega
      have hnotlt : ¬ (x ⟨0, by omega⟩ < x ⟨1, by omega⟩) := by
        rw [← hord, hgeq]; exact lt_irrefl _
      rw [hx_eq] at hnotlt
      apply hnotlt
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      dsimp only
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.zero_add,
        show (1 : ℕ) % 2 ≠ 0 by omega, show (1 : ℕ) / 2 = 0 by omega, Nat.sub_zero]
      rw [div_lt_div_iff_of_pos_right hm1_pos]
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      simpa using this
  · rintro (rfl | hodd)
    · -- `P₂`: constant GPI `(1, 1)` and unique balanced outcome `(1/2, 1/2)`.
      have h1 := even_path_unique_balanced_harmonic 1 le_rfl
      refine ⟨fun _ => 1 / 2, ?_, ?_⟩
      · rw [h1]; ext u; fin_cases u <;> (simp; try norm_num)
      · intro i j
        have hconst : ∀ u : Fin 2, gpi (pathGraph 2).adj u = 1 := fun u => by fin_cases u <;> decide
        rw [hconst i, hconst j]
        simp
    · obtain ⟨m, hnm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      subst hnm
      obtain ⟨_, ⟨⟨x, hx⟩, huniv⟩, _⟩ := odd_path_strong_robust_agreement m hm
      exact ⟨x, hx, huniv x hx⟩

/-- Complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b` with unit edge weights. -/
def bipAdj (a b : ℕ) : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → Prop
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

instance (a b : ℕ) : DecidableRel (bipAdj a b) := fun u v => by
  cases u <;> cases v <;> unfold bipAdj <;> infer_instance

abbrev completeBipartite (a b : ℕ) : WeightedGraph (Fin a ⊕ Fin b) :=
  unitGraph (bipAdj a b)
    (fun u v h => by cases u <;> cases v <;> simpa [bipAdj] using h)
    (fun u h => by cases u <;> simp [bipAdj] at h)

/-- Closed-form recursion for GPI on `K_{a, b}` with `r` unvisited opposite vertices and `s` unvisited same-side vertices. -/
def bipGPI : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel + 1, r, s => (r : ℤ) * (1 - bipGPI fuel s (r - 1))

/-- Exact reduction of `gpiFrom` on `K_{a, b}` to `bipGPI`. -/
private lemma bip_gpiFrom_eq (a b : ℕ) :
    ∀ (fuel : ℕ) (S : Finset (Fin a ⊕ Fin b)),
      (∀ u : Fin a, gpiFrom (bipAdj a b) fuel S (Sum.inl u) =
        bipGPI fuel
          (Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ S)).card
          (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ S)).card) ∧
      (∀ v : Fin b, gpiFrom (bipAdj a b) fuel S (Sum.inr v) =
        bipGPI fuel
          (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ S)).card
          (Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ S)).card) := by
  intro fuel
  induction fuel with
  | zero => intro S; simp [gpiFrom, bipGPI]
  | succ fuel ih =>
    intro S
    constructor
    · intro u
      simp only [gpiFrom, bipGPI]
      set T := Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ S)
      have hfilt : Finset.univ.filter (fun w : Fin a ⊕ Fin b => bipAdj a b (Sum.inl u) w ∧ w ∉ S) =
          T.image Sum.inr := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T]
        cases w with
        | inl x =>
          constructor
          · rintro ⟨h, _⟩; exact h.elim
          · rintro ⟨_, _, h⟩; cases h
        | inr y =>
          constructor
          · rintro ⟨_, hy⟩; exact ⟨y, hy, rfl⟩
          · rintro ⟨y', hy', heq⟩; cases heq; exact ⟨trivial, hy'⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      have hconst : ∀ y ∈ T,
          1 - gpiFrom (bipAdj a b) fuel (insert (Sum.inr y) S) (Sum.inr y) =
          1 - bipGPI fuel (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ S)).card (T.card - 1) := by
        intro y hy
        rw [(ih (insert (Sum.inr y) S)).2 y]
        have hA : Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ insert (Sum.inr y) S) =
            Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ S) := by
          ext x; simp
        have hB : Finset.univ.filter (fun y' : Fin b => Sum.inr y' ∉ insert (Sum.inr y) S) =
            T.erase y := by
          ext y'; simp [T]
        rw [hA, hB, Finset.card_erase_of_mem hy]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    · intro v
      simp only [gpiFrom, bipGPI]
      set T := Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ S)
      have hfilt : Finset.univ.filter (fun w : Fin a ⊕ Fin b => bipAdj a b (Sum.inr v) w ∧ w ∉ S) =
          T.image Sum.inl := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T]
        cases w with
        | inl x =>
          constructor
          · rintro ⟨_, hx⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x', hx', heq⟩; cases heq; exact ⟨trivial, hx'⟩
        | inr y =>
          constructor
          · rintro ⟨h, _⟩; exact h.elim
          · rintro ⟨_, _, h⟩; cases h
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
      have hconst : ∀ x ∈ T,
          1 - gpiFrom (bipAdj a b) fuel (insert (Sum.inl x) S) (Sum.inl x) =
          1 - bipGPI fuel (Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ S)).card (T.card - 1) := by
        intro x hx
        rw [(ih (insert (Sum.inl x) S)).1 x]
        have hB : Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ insert (Sum.inl x) S) =
            Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ S) := by
          ext y; simp
        have hA : Finset.univ.filter (fun x' : Fin a => Sum.inl x' ∉ insert (Sum.inl x) S) =
            T.erase x := by
          ext x'; simp [T]
        rw [hA, hB, Finset.card_erase_of_mem hx]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Key mutual sign induction for `bipGPI`: whenever `fuel ≥ r + s + 1`,
    `(s < r → r ≤ bipGPI fuel r s)` AND `(1 ≤ r → r ≤ s → bipGPI fuel r s ≤ 0)`. -/
private lemma bipGPI_sign_bounds :
    ∀ (k fuel r s : ℕ), r + s = k → r + s + 1 ≤ fuel →
      (s < r → (r : ℤ) ≤ bipGPI fuel r s) ∧
      (1 ≤ r → r ≤ s → bipGPI fuel r s ≤ 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro fuel r s hrs hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [bipGPI]
      constructor
      · intro hsr
        by_cases hs0 : s = 0
        · subst hs0
          cases fuel with
          | zero => simp [bipGPI]
          | succ fuel => simp [bipGPI]
        · have hrec := (ih (s + (r - 1)) (by omega) fuel s (r - 1) rfl (by omega)).2
            (by omega) (by omega)
          have h1 : (1 : ℤ) ≤ 1 - bipGPI fuel s (r - 1) := by omega
          have hrnn : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
          nlinarith
      · intro hr1 hrs_le
        have hrec := (ih (s + (r - 1)) (by omega) fuel s (r - 1) rfl (by omega)).1 (by omega)
        have h1 : 1 - bipGPI fuel s (r - 1) ≤ 0 := by omega
        have hrnn : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
        nlinarith

/-- **Strict GPI Sign Separation on ALL Unbalanced Complete Bipartite Graphs `K_{a, b}` (`1 ≤ a < b`)**:
    Every minority vertex `u ∈ A` satisfies `g_u ≥ b > 0`, and every majority vertex `v ∈ B`
    satisfies `g_v ≤ 0`. -/
theorem completeBipartite_gpi_unbalanced (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    (∀ u : Fin a, (b : ℤ) ≤ gpi (completeBipartite a b).adj (Sum.inl u)) ∧
    (∀ v : Fin b, gpi (completeBipartite a b).adj (Sum.inr v) ≤ 0) := by
  have hcard : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  constructor
  · intro u
    unfold gpi; rw [hcard]
    dsimp only [completeBipartite, unitGraph]
    rw [(bip_gpiFrom_eq a b (a + b) {Sum.inl u}).1 u]
    have hB : (Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin b)))).card = b := by
      simp
    have hA : (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin b)))).card = a - 1 := by
      have heq : Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin b))) =
          Finset.univ.erase u := by ext x; simp
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    rw [hB, hA]
    exact (bipGPI_sign_bounds (b + (a - 1)) (a + b) b (a - 1) rfl (by omega)).1 (by omega)
  · intro v
    unfold gpi; rw [hcard]
    dsimp only [completeBipartite, unitGraph]
    rw [(bip_gpiFrom_eq a b (a + b) {Sum.inr v}).2 v]
    have hA : (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin b)))).card = a := by
      simp
    have hB : (Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin b)))).card = b - 1 := by
      have heq : Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin b))) =
          Finset.univ.erase v := by ext y; simp
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    rw [hA, hB]
    exact (bipGPI_sign_bounds (a + (b - 1)) (a + b) a (b - 1) rfl (by omega)).2 ha (by omega)

/-- Canonical maximum matching on `K_{a, b}` (`a ≤ b`): matches `inl i` with `inr i` for `i < a`. -/
def bipMatch (a b : ℕ) (hab : a ≤ b) : Matching (completeBipartite a b) where
  partner := fun
    | Sum.inl i => some (Sum.inr ⟨i.val, by omega⟩)
    | Sum.inr j => if h : j.val < a then some (Sum.inl ⟨j.val, h⟩) else none
  symm := by
    intro u v huv
    cases u with
    | inl i =>
      rcases Option.some.inj huv with rfl
      simp [i.isLt]
    | inr j =>
      dsimp only at huv
      by_cases h : j.val < a
      · simp only [h, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl; rfl
      · simp only [h, ↓reduceDIte] at huv; cases huv
  adj_of_some := by
    intro u v huv
    cases u with
    | inl i => rcases Option.some.inj huv with rfl; trivial
    | inr j =>
      dsimp only at huv
      by_cases h : j.val < a
      · simp only [h, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl; trivial
      · simp only [h, ↓reduceDIte] at huv; cases huv

/-- **Infinite Positive Family 2 — ALL Unbalanced Complete Bipartite Graphs `K_{a, b}` (`1 ≤ a < b`)**
    (including ALL stars `K_{1, m}`, `m ≥ 2`): unique balanced outcome `x(inl u) = 1, x(inr v) = 0`,
    and BOTH `UniversalOrdinalAgrees` and `RobustStrictAgrees` (uniform margin `1`) hold! -/
theorem completeBipartite_unbalanced_strong_robust (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    let G := completeBipartite a b
    let xStar : Fin a ⊕ Fin b → ℝ := fun | Sum.inl _ => 1 | Sum.inr _ => 0
    (∀ x : Fin a ⊕ Fin b → ℝ, InBalancedSet G x ↔ x = xStar) ∧
    UniversalOrdinalAgrees G ∧
    RobustStrictAgrees G := by
  intro G xStar
  let M0 := bipMatch a b hab.le
  have hxStar_bal : IsBalanced G M0 xStar := by
    have hαA : ∀ u : Fin a, outsideOption G M0 xStar (Sum.inl u) = 1 := fun u => by
      apply le_antisymm
      · rw [outsideOption_le_iff]
        refine ⟨zero_le_one, fun k _ _ => ?_⟩
        dsimp only [G]; cases k <;> simp [xStar]
      · have hne : M0.partner (Sum.inl u) ≠ some (Sum.inr ⟨a, hab⟩) := by
          dsimp only [M0, bipMatch]; intro heq
          have hval := congrArg Fin.val (Sum.inr.inj (Option.some.inj heq)); dsimp only at hval; omega
        have h := sub_le_outsideOption G M0 xStar (u := Sum.inl u) (k := Sum.inr ⟨a, hab⟩) trivial hne
        dsimp only [G, xStar] at h; linarith
    have hαB : ∀ v : Fin b, outsideOption G M0 xStar (Sum.inr v) = 0 := fun v => by
      apply le_antisymm
      · rw [outsideOption_le_iff]
        refine ⟨le_rfl, fun k hadj _ => ?_⟩
        dsimp only [G] at hadj ⊢
        cases k with
        | inl _ => simp [xStar]
        | inr _ => exact absurd hadj (by simp [bipAdj])
      · exact zero_le_outsideOption _ _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w; cases w <;> simp [xStar]
    · intro w hw; cases w with
      | inl i => simp [M0, bipMatch] at hw
      | inr j => rfl
    · intro u v huv
      dsimp only [G]
      cases u <;> cases v <;> simp [M0, bipMatch] at huv <;> simp [xStar]
    · intro u v hadj
      dsimp only [G] at hadj ⊢
      cases u <;> cases v <;> simp [bipAdj] at hadj <;> simp [xStar]
    · intro u v huv
      cases u with
      | inl i =>
        dsimp only [M0, bipMatch] at huv
        rcases Option.some.inj huv with rfl
        rw [hαA i, hαB _]; simp [xStar]
      | inr j =>
        dsimp only [M0, bipMatch] at huv
        by_cases hj : j.val < a
        · simp only [hj, ↓reduceDIte] at huv
          rcases Option.some.inj huv with rfl
          rw [hαB j, hαA _]; simp [xStar]
        · simp only [hj, ↓reduceDIte] at huv; cases huv
  have hMmax : IsMaxWeightMatching G M0 := (isMaxWeightMatching_of_isBalanced hxStar_bal).1
  have huniq : ∀ x : Fin a ⊕ Fin b → ℝ, InBalancedSet G x ↔ x = xStar := by
    intro x
    rw [inBalancedSet_iff_of_max hMmax]
    constructor
    · intro hx
      have hv_unm : x (Sum.inr ⟨a, hab⟩) = 0 := by
        apply hx.unmatched_zero
        dsimp only [M0, bipMatch]; simp
      have hA_one : ∀ u : Fin a, x (Sum.inl u) = 1 := fun u => by
        have hst := hx.stable (Sum.inl u) (Sum.inr ⟨a, hab⟩) trivial
        have heff := hx.matched_eff (Sum.inl u) (Sum.inr ⟨u.val, by omega⟩) rfl
        have hnn := hx.nonneg (Sum.inr ⟨u.val, by omega⟩)
        dsimp only [G, completeBipartite, unitGraph] at hst heff
        linarith
      ext w
      cases w with
      | inl u => exact hA_one u
      | inr v =>
        dsimp only [xStar]
        by_cases hv : v.val < a
        · have heff := hx.matched_eff (Sum.inl ⟨v.val, hv⟩) (Sum.inr v) rfl
          have h1 := hA_one ⟨v.val, hv⟩
          dsimp only [G, completeBipartite, unitGraph] at heff
          linarith
        · exact hx.unmatched_zero (Sum.inr v) (by dsimp only [M0, bipMatch]; simp [hv])
    · rintro rfl; exact hxStar_bal
  have hg_const_A : ∀ u₁ u₂ : Fin a, gpi G.adj (Sum.inl u₁) = gpi G.adj (Sum.inl u₂) := fun u₁ u₂ => by
    unfold gpi; dsimp only [G, completeBipartite, unitGraph]
    rw [(bip_gpiFrom_eq a b _ {Sum.inl u₁}).1 u₁, (bip_gpiFrom_eq a b _ {Sum.inl u₂}).1 u₂]
    have hA : ∀ u : Fin a,
        (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin b)))).card = a - 1 := by
      intro u
      have heq : Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin b))) =
          Finset.univ.erase u := by ext x; simp
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hB : ∀ u : Fin a,
        (Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin b)))).card = b := by
      intro u; simp
    rw [hA u₁, hA u₂, hB u₁, hB u₂]
  have hg_const_B : ∀ v₁ v₂ : Fin b, gpi G.adj (Sum.inr v₁) = gpi G.adj (Sum.inr v₂) := fun v₁ v₂ => by
    unfold gpi; dsimp only [G, completeBipartite, unitGraph]
    rw [(bip_gpiFrom_eq a b _ {Sum.inr v₁}).2 v₁, (bip_gpiFrom_eq a b _ {Sum.inr v₂}).2 v₂]
    have hB : ∀ v : Fin b,
        (Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin b)))).card = b - 1 := by
      intro v
      have heq : Finset.univ.filter (fun y : Fin b => Sum.inr y ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin b))) =
          Finset.univ.erase v := by ext y; simp
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hA : ∀ v : Fin b,
        (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin b)))).card = a := by
      intro v; simp
    rw [hA v₁, hA v₂, hB v₁, hB v₂]
  obtain ⟨hposA, hleB⟩ := completeBipartite_gpi_unbalanced a b ha hab
  refine ⟨huniq, ⟨⟨xStar, (huniq xStar).mpr rfl⟩, fun x hx i j => ?_⟩,
    ⟨⟨xStar, (huniq xStar).mpr rfl⟩, fun i j hij => ?_⟩⟩
  · rw [(huniq x).mp hx]
    cases i with
    | inl u₁ =>
      cases j with
      | inl u₂ => rw [hg_const_A u₁ u₂]; simp [xStar]
      | inr v₂ =>
        have h1 := hposA u₁; have h2 := hleB v₂
        have hgt : gpi G.adj (Sum.inr v₂) < gpi G.adj (Sum.inl u₁) :=
          lt_of_le_of_lt h2 (lt_of_lt_of_le (by omega) h1)
        simp only [xStar]
        constructor
        · intro h; exact absurd (lt_trans h hgt) (lt_irrefl _)
        · intro h; linarith
    | inr v₁ =>
      cases j with
      | inl u₂ =>
        have h1 := hposA u₂; have h2 := hleB v₁
        simp only [xStar]
        constructor
        · intro _; norm_num
        · intro _; exact lt_of_le_of_lt h2 (lt_of_lt_of_le (by omega) h1)
      | inr v₂ => rw [hg_const_B v₁ v₂]; simp [xStar]
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    rw [(huniq x).mp hx]
    cases i with
    | inl u₁ =>
      cases j with
      | inl u₂ => rw [hg_const_A u₁ u₂] at hij; exact absurd hij (lt_irrefl _)
      | inr v₂ => simp [xStar]
    | inr v₁ =>
      cases j with
      | inl u₂ =>
        have h1 := hposA u₂; have h2 := hleB v₁
        exact absurd (lt_trans hij (lt_of_le_of_lt h2 (lt_of_lt_of_le (by omega) h1))) (lt_irrefl _)
      | inr v₂ => rw [hg_const_B v₁ v₂] at hij; exact absurd hij (lt_irrefl _)

/-- **Infinite Separation Family — ALL Balanced Complete Bipartite Graphs `K_{a, a}` (`a ≥ 2`, incl. `C₄ = K_{2,2}`)**:
    GPI is constant across all `2a` vertices, while `B(K_{a,a})` contains `(t,...,t, 1-t,...,1-t)` for
    all `t ∈ [0, 1]`. Hence `ExistentialOrdinalAgrees` holds (`t = 1/2`) while `UniversalOrdinalAgrees`
    fails (`t = 1`). -/
theorem completeBipartite_balanced_separation (a : ℕ) (ha : 2 ≤ a) :
    let G := completeBipartite a a
    (∀ u v : Fin a ⊕ Fin a, gpi G.adj u = gpi G.adj v) ∧
    ExistentialOrdinalAgrees G ∧
    ¬ UniversalOrdinalAgrees G := by
  intro G
  have hconst : ∀ u v : Fin a ⊕ Fin a, gpi G.adj u = gpi G.adj v := by
    have hval : ∀ w : Fin a ⊕ Fin a, gpi G.adj w = bipGPI (Fintype.card (Fin a ⊕ Fin a)) a (a - 1) := by
      intro w
      unfold gpi; dsimp only [G, completeBipartite, unitGraph]
      cases w with
      | inl u =>
        rw [(bip_gpiFrom_eq a a _ {Sum.inl u}).1 u]
        have hA : (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin a)))).card = a - 1 := by
          have heq : Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin a))) =
              Finset.univ.erase u := by ext x; simp
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        have hB : (Finset.univ.filter (fun y : Fin a => Sum.inr y ∉ ({Sum.inl u} : Finset (Fin a ⊕ Fin a)))).card = a := by
          simp
        rw [hA, hB]
      | inr v =>
        rw [(bip_gpiFrom_eq a a _ {Sum.inr v}).2 v]
        have hB : (Finset.univ.filter (fun y : Fin a => Sum.inr y ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin a)))).card = a - 1 := by
          have heq : Finset.univ.filter (fun y : Fin a => Sum.inr y ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin a))) =
              Finset.univ.erase v := by ext y; simp
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        have hA : (Finset.univ.filter (fun x : Fin a => Sum.inl x ∉ ({Sum.inr v} : Finset (Fin a ⊕ Fin a)))).card = a := by
          simp
        rw [hA, hB]
    intro u v; rw [hval u, hval v]
  let M0 := bipMatch a a le_rfl
  let xt : ℝ → Fin a ⊕ Fin a → ℝ := fun t => fun | Sum.inl _ => t | Sum.inr _ => 1 - t
  have hbal : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsBalanced G M0 (xt t) := by
    intro t ht0 ht1
    have hαA : ∀ u : Fin a, outsideOption G M0 (xt t) (Sum.inl u) = t := fun u => by
      apply le_antisymm
      · rw [outsideOption_le_iff]; refine ⟨ht0, fun k hadj _ => ?_⟩
        dsimp only [G] at hadj ⊢
        cases k with
        | inl _ => exact absurd hadj (by simp [bipAdj])
        | inr _ => simp [xt]
      · -- Since `a ≥ 2`, pick `j ≠ u` in `Fin a`!
        obtain ⟨j, hju⟩ : ∃ j : Fin a, j.val ≠ u.val := by
          by_cases hu0 : u.val = 0
          · exact ⟨⟨1, by omega⟩, by dsimp only; omega⟩
          · exact ⟨⟨0, by omega⟩, by dsimp only; omega⟩
        have hne : M0.partner (Sum.inl u) ≠ some (Sum.inr j) := by
          dsimp only [M0, bipMatch]; intro heq
          have hval := congrArg Fin.val (Sum.inr.inj (Option.some.inj heq)); dsimp only at hval; exact hju hval.symm
        have h := sub_le_outsideOption G M0 (xt t) (u := Sum.inl u) (k := Sum.inr j) trivial hne
        dsimp only [G, xt] at h; linarith
    have hαB : ∀ v : Fin a, outsideOption G M0 (xt t) (Sum.inr v) = 1 - t := fun v => by
      apply le_antisymm
      · rw [outsideOption_le_iff]; refine ⟨by linarith, fun k hadj _ => ?_⟩
        dsimp only [G] at hadj ⊢
        cases k with
        | inl _ => simp [xt]
        | inr _ => exact absurd hadj (by simp [bipAdj])
      · obtain ⟨i, hiv⟩ : ∃ i : Fin a, i.val ≠ v.val := by
          by_cases hv0 : v.val = 0
          · exact ⟨⟨1, by omega⟩, by dsimp only; omega⟩
          · exact ⟨⟨0, by omega⟩, by dsimp only; omega⟩
        have hne : M0.partner (Sum.inr v) ≠ some (Sum.inl i) := by
          dsimp only [M0, bipMatch]; simp only [v.isLt, ↓reduceDIte]; intro heq
          have hval := congrArg Fin.val (Sum.inl.inj (Option.some.inj heq)); dsimp only at hval; exact hiv hval.symm
        have h := sub_le_outsideOption G M0 (xt t) (u := Sum.inr v) (k := Sum.inl i) trivial hne
        dsimp only [G, xt] at h; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w; cases w <;> simp [xt] <;> linarith
    · intro w hw; cases w with
      | inl i => simp [M0, bipMatch] at hw
      | inr j => simp [M0, bipMatch, j.isLt] at hw
    · intro u v huv
      dsimp only [G, M0, bipMatch] at huv ⊢
      cases u with
      | inl i => rcases Option.some.inj huv with rfl; simp [xt]
      | inr j => simp only [j.isLt, ↓reduceDIte] at huv; rcases Option.some.inj huv with rfl; simp [xt]
    · intro u v hadj
      dsimp only [G] at hadj ⊢
      cases u <;> cases v <;> simp [bipAdj] at hadj <;> simp [xt]
    · intro u v huv
      cases u with
      | inl i =>
        dsimp only [M0, bipMatch] at huv; rcases Option.some.inj huv with rfl
        rw [hαA i, hαB _]; simp [xt]
      | inr j =>
        dsimp only [M0, bipMatch] at huv; simp only [j.isLt, ↓reduceDIte] at huv
        rcases Option.some.inj huv with rfl
        rw [hαB j, hαA _]; simp [xt]
  have hMmax : IsMaxWeightMatching G M0 :=
    (isMaxWeightMatching_of_isBalanced (hbal (1 / 2) (by norm_num) (by norm_num))).1
  refine ⟨hconst, ?_, ?_⟩
  · refine ⟨xt (1 / 2), ⟨M0, hMmax, hbal (1 / 2) (by norm_num) (by norm_num)⟩, fun i j => ?_⟩
    rw [hconst i j]
    cases i <;> cases j <;> (simp [xt]; try norm_num)
  · rintro ⟨_, huniv⟩
    have h1 := huniv (xt 1) ⟨M0, hMmax, hbal 1 zero_le_one le_rfl⟩
      (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩)
    rw [hconst (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩)] at h1
    dsimp only [xt] at h1
    exact lt_irrefl _ (h1.mpr (by norm_num))

/-! ## Section 5: Volchenkov Section 3.5 Open Problem (Eq. 28) — Status Graphs vs. Posterior Log-Odds & Overlap Corrections -/

/-- Organized-subsets expectation score `e(u, v) = (1 - u) - (1 - v) = v - u` (Volchenkov Eq. 28),
    where `u = ∏_{r ∈ P^+} (1 - f(ℓ_r))` and `v = ∏_{r ∈ P^-} (1 - f(ℓ_r))`. -/
def expectationScore (u v : ℝ) : ℝ := v - u

lemma expectationScore_eq_organized_subsets (u v : ℝ) :
    (1 - u) + (-(1 - v)) = expectationScore u v := by
  unfold expectationScore; ring

/-- Multiplicative independent-channel Bayesian posterior log-odds `L_LR(u, v) = log(v / u)`. -/
noncomputable def logOddsLR (u v : ℝ) : ℝ := Real.log (v / u)

/-- Normalized single-sign opposing noisy-OR posterior probability of positive competence
    conditioned on non-conflicting activation `(A⁺ = 1, A⁻ = 0) ∨ (A⁺ = 0, A⁻ = 1)`. -/
noncomputable def noisyORPosterior (u v : ℝ) : ℝ :=
  ((1 - u) * v) / ((1 - u) * v + (1 - v) * u)

/-- Normalized single-sign opposing noisy-OR posterior log-odds `L_NO(u, v) = log(((1-u)v) / ((1-v)u))`. -/
noncomputable def logOddsNoisyOR (u v : ℝ) : ℝ :=
  Real.log (((1 - u) * v) / ((1 - v) * u))

/-- Exact derivation of `logOddsNoisyOR` as `log(p / (1 - p))` for `p = noisyORPosterior u v`. -/
theorem logOddsNoisyOR_eq_logit_posterior {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hv0 : 0 < v) (hv1 : v < 1) :
    Real.log (noisyORPosterior u v / (1 - noisyORPosterior u v)) = logOddsNoisyOR u v := by
  unfold noisyORPosterior logOddsNoisyOR
  have hpos1 : 0 < (1 - u) * v := mul_pos (by linarith) hv0
  have hpos2 : 0 < (1 - v) * u := mul_pos (by linarith) hu0
  have hden : 0 < (1 - u) * v + (1 - v) * u := add_pos hpos1 hpos2
  congr 1
  field_simp [hden.ne', hpos2.ne']
  ring

/-- **Exact Ordinal Equivalence on Univalent (Consistent) Status Graphs (`v₁ = v₂`)**:
    Whenever two actors have identical negative survival `v₁ = v₂ ∈ (0, 1]` (in particular all
    univalent positive status graphs with `P⁻ = ∅`, `v₁ = v₂ = 1`), `expectationScore` and
    `logOddsLR` induce the EXACT SAME ordering (and when `v < 1`, `logOddsNoisyOR` agrees too!). -/
theorem status_univalent_pos_exact_agreement {u₁ u₂ v : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv : 0 < v) :
    (expectationScore u₁ v < expectationScore u₂ v ↔ logOddsLR u₁ v < logOddsLR u₂ v) ∧
    (u₁ < 1 → u₂ < 1 → v < 1 →
      (expectationScore u₁ v < expectationScore u₂ v ↔ logOddsNoisyOR u₁ v < logOddsNoisyOR u₂ v)) := by
  constructor
  · unfold expectationScore logOddsLR
    rw [Real.log_lt_log_iff (div_pos hv hu₁) (div_pos hv hu₂),
      div_lt_div_iff₀ hu₁ hu₂]
    constructor <;> intro h <;> nlinarith
  · intro hu₁1 hu₂1 hv1
    unfold expectationScore logOddsNoisyOR
    have hp1 : 0 < (1 - u₁) * v / ((1 - v) * u₁) :=
      div_pos (mul_pos (by linarith) hv) (mul_pos (by linarith) hu₁)
    have hp2 : 0 < (1 - u₂) * v / ((1 - v) * u₂) :=
      div_pos (mul_pos (by linarith) hv) (mul_pos (by linarith) hu₂)
    rw [Real.log_lt_log_iff hp1 hp2,
      div_lt_div_iff₀ (mul_pos (by linarith) hu₁) (mul_pos (by linarith) hu₂)]
    have hfac : ((1 - u₂) * v) * ((1 - v) * u₁) - ((1 - u₁) * v) * ((1 - v) * u₂) =
        v * (1 - v) * (u₁ - u₂) := by ring
    have hvpos : 0 < v * (1 - v) := mul_pos hv (by linarith)
    constructor <;> intro h <;> nlinarith

/-- **Pareto-Ordered Status Profiles Always Agree Across All Three Rankings**:
    If `u₁ ≤ u₂` and `v₁ ≥ v₂` with at least one strict, then `expectationScore`, `logOddsLR`,
    and `logOddsNoisyOR` ALL rank actor 1 strictly above actor 2. -/
theorem status_pareto_agreement {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 < u₁) (hu₁1 : u₁ < 1) (hv₁ : 0 < v₁) (hv₁1 : v₁ < 1)
    (hu₂ : 0 < u₂) (hu₂1 : u₂ < 1) (hv₂ : 0 < v₂) (hv₂1 : v₂ < 1)
    (hu : u₁ ≤ u₂) (hv : v₂ ≤ v₁) (hstrict : u₁ < u₂ ∨ v₂ < v₁) :
    expectationScore u₂ v₂ < expectationScore u₁ v₁ ∧
    logOddsLR u₂ v₂ < logOddsLR u₁ v₁ ∧
    logOddsNoisyOR u₂ v₂ < logOddsNoisyOR u₁ v₁ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold expectationScore; rcases hstrict with h | h <;> linarith
  · unfold logOddsLR
    rw [Real.log_lt_log_iff (div_pos hv₂ hu₂) (div_pos hv₁ hu₁), div_lt_div_iff₀ hu₂ hu₁]
    rcases hstrict with h | h <;> nlinarith
  · unfold logOddsNoisyOR
    have hd1 : 0 < (1 - v₁) * u₁ := mul_pos (by linarith) hu₁
    have hd2 : 0 < (1 - v₂) * u₂ := mul_pos (by linarith) hu₂
    rw [Real.log_lt_log_iff (div_pos (mul_pos (by linarith) hv₂) hd2)
      (div_pos (mul_pos (by linarith) hv₁) hd1), div_lt_div_iff₀ hd2 hd1]
    have h1 : (1 - u₂) * u₁ ≤ (1 - u₁) * u₂ := by nlinarith
    have h2 : v₂ * (1 - v₁) ≤ v₁ * (1 - v₂) := by nlinarith
    have hstrict' : (1 - u₂) * u₁ < (1 - u₁) * u₂ ∨ v₂ * (1 - v₁) < v₁ * (1 - v₂) := by
      rcases hstrict with h | h
      · left; nlinarith
      · right; nlinarith
    have hpos_a : 0 < (1 - u₂) * u₁ := mul_pos (by linarith) hu₁
    have hpos_b : 0 < v₂ * (1 - v₁) := mul_pos hv₂ (by linarith)
    have hpos_c : 0 < (1 - u₁) * u₂ := mul_pos (by linarith) hu₂
    have hpos_d : 0 < v₁ * (1 - v₂) := mul_pos hv₁ (by linarith)
    have hmul_lt : ((1 - u₂) * u₁) * (v₂ * (1 - v₁)) < ((1 - u₁) * u₂) * (v₁ * (1 - v₂)) := by
      rcases hstrict' with h | h <;> nlinarith
    linarith [show ((1 - u₂) * v₂) * ((1 - v₁) * u₁) = ((1 - u₂) * u₁) * (v₂ * (1 - v₁)) by ring,
      show ((1 - u₁) * v₁) * ((1 - v₂) * u₂) = ((1 - u₁) * u₂) * (v₁ * (1 - v₂)) by ring]

/-- **Concrete Status-Inconsistent Simultaneous Reversal**:
    Actor `i` with `(u_i, v_i) = (1/10, 1/2)` vs. Actor `j` with `(u_j, v_j) = (1/4, 7/10)`:
    `expectationScore` ranks `j` strictly above `i` (`2/5 < 9/20`), YET BOTH `logOddsLR`
    (`log 5 > log(14/5)`) AND `logOddsNoisyOR` (`log 9 > log 7`) rank `i` strictly above `j`! -/
theorem status_inconsistent_simultaneous_reversal :
    expectationScore (1 / 10) (1 / 2) < expectationScore (1 / 4) (7 / 10) ∧
    logOddsLR (1 / 4) (7 / 10) < logOddsLR (1 / 10) (1 / 2) ∧
    logOddsNoisyOR (1 / 4) (7 / 10) < logOddsNoisyOR (1 / 10) (1 / 2) := by
  refine ⟨by unfold expectationScore; norm_num, ?_, ?_⟩
  · unfold logOddsLR
    rw [Real.log_lt_log_iff (by norm_num) (by norm_num)]; norm_num
  · unfold logOddsNoisyOR
    rw [Real.log_lt_log_iff (by norm_num) (by norm_num)]; norm_num

/-- **Universal Local Non-Monotonicity on Status-Inconsistent Profiles**:
    At EVERY asymmetric status-inconsistent profile `(u₀, v₀) ∈ (0, 1)²` with `u₀ ≠ v₀`, there
    exists another valid profile `(u₁, v₁) ∈ (0, 1)²` strictly reversing `expectationScore`
    against `logOddsLR`! -/
theorem status_inconsistent_local_nonmonotone_lr {u₀ v₀ : ℝ}
    (hu0 : 0 < u₀) (hu1 : u₀ < 1) (hv0 : 0 < v₀) (hv1 : v₀ < 1) (hne : u₀ ≠ v₀) :
    ∃ u₁ v₁ : ℝ, 0 < u₁ ∧ u₁ < 1 ∧ 0 < v₁ ∧ v₁ < 1 ∧
      (expectationScore u₀ v₀ < expectationScore u₁ v₁ ∧ logOddsLR u₁ v₁ < logOddsLR u₀ v₀ ∨
       expectationScore u₁ v₁ < expectationScore u₀ v₀ ∧ logOddsLR u₀ v₀ < logOddsLR u₁ v₁) := by
  -- Choose step `δ > 0` small enough that `(u₀ + δ, v₀ + (u₀ + v₀) / (2 u₀) * δ)` stays in `(0, 1)²`!
  set m : ℝ := (u₀ + v₀) / (2 * u₀)
  have hm_pos : 0 < m := div_pos (add_pos hu0 hv0) (by linarith)
  set δ : ℝ := min ((1 - u₀) / 2) ((1 - v₀) / (2 * m))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hδ_u : δ ≤ (1 - u₀) / 2 := min_le_left _ _
  have hδ_v : δ ≤ (1 - v₀) / (2 * m) := min_le_right _ _
  set u₁ : ℝ := u₀ + δ
  set v₁ : ℝ := v₀ + m * δ
  have hu₁0 : 0 < u₁ := by dsimp only [u₁]; linarith
  have hu₁1 : u₁ < 1 := by dsimp only [u₁]; linarith
  have hv₁0 : 0 < v₁ := by dsimp only [v₁]; nlinarith
  have hv₁1 : v₁ < 1 := by
    have hmδ : m * δ ≤ (1 - v₀) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hδ_v hm_pos.le
      have heq : m * ((1 - v₀) / (2 * m)) = (1 - v₀) / 2 := by field_simp [hm_pos.ne']
      linarith
    dsimp only [v₁]; linarith
  refine ⟨u₁, v₁, hu₁0, hu₁1, hv₁0, hv₁1, ?_⟩
  have hdiff_e : expectationScore u₁ v₁ - expectationScore u₀ v₀ =
      δ * (v₀ - u₀) / (2 * u₀) := by
    unfold expectationScore; dsimp only [u₁, v₁, m]; field_simp [hu0.ne']; ring
  have hdiff_odds : v₁ * u₀ - v₀ * u₁ = δ * (u₀ - v₀) / 2 := by
    dsimp only [u₁, v₁, m]; field_simp [hu0.ne']; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    refine ⟨?_, ?_⟩
    · have hpos : 0 < δ * (v₀ - u₀) / (2 * u₀) := div_pos (mul_pos hδ_pos (by linarith)) (by linarith)
      linarith
    · unfold logOddsLR
      rw [Real.log_lt_log_iff (div_pos hv₁0 hu₁0) (div_pos hv0 hu0), div_lt_div_iff₀ hu₁0 hu0]
      have hneg : δ * (u₀ - v₀) / 2 < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ_pos (by linarith)) (by norm_num)
      linarith
  · right
    refine ⟨?_, ?_⟩
    · have hneg : δ * (v₀ - u₀) / (2 * u₀) < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ_pos (by linarith)) (by linarith)
      linarith
    · unfold logOddsLR
      rw [Real.log_lt_log_iff (div_pos hv0 hu0) (div_pos hv₁0 hu₁0), div_lt_div_iff₀ hu0 hu₁0]
      have hpos : 0 < δ * (u₀ - v₀) / 2 := div_pos (mul_pos hδ_pos (by linarith)) (by norm_num)
      linarith

/-- **Exact Overlapping-Path Dependency Correction (2 Branches Sharing Root Edge `p₀`)**:
    Assuming independence across two paths sharing an initial edge with transmission probability
    `p₀ ∈ (0, 1)` and independent branch tails `p₁, p₂ ∈ (0, 1)` strictly OVERESTIMATES same-sign
    activation by exact defect `p₀ (1 - p₀) p₁ p₂ > 0`. -/
theorem shared_edge_overlap_defect_two (p₀ p₁ p₂ : ℝ) :
    (1 - (1 - p₀ * p₁) * (1 - p₀ * p₂)) - p₀ * (1 - (1 - p₁) * (1 - p₂)) =
      p₀ * (1 - p₀) * p₁ * p₂ := by
  ring

/-- **Strict Overestimation for ANY Number `k ≥ 2` of Branches Sharing Root Edge `p₀`**:
    `1 - ∏_{r=1}^k (1 - p₀ p_r) > p₀ (1 - ∏_{r=1}^k (1 - p_r))` for all `p₀, p_r ∈ (0, 1)`. -/
theorem shared_edge_overlap_strict_all_k {k : ℕ} (hk : 2 ≤ k) {p₀ : ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) {p : Fin k → ℝ}
    (hp0 : ∀ r, 0 < p r) (hp1 : ∀ r, p r < 1) :
    p₀ * (1 - ∏ r : Fin k, (1 - p r)) < 1 - ∏ r : Fin k, (1 - p₀ * p r) := by
  -- Equivalent to `∏ (1 - p₀ p_r) < (1 - p₀) + p₀ ∏ (1 - p_r)`, proved by induction on `k ≥ 2`!
  suffices h : ∀ (n : ℕ), 2 ≤ n → ∀ (q : Fin n → ℝ), (∀ r, 0 < q r) → (∀ r, q r < 1) →
      ∏ r : Fin n, (1 - p₀ * q r) < (1 - p₀) + p₀ * ∏ r : Fin n, (1 - q r) by
    have := h k hk p hp0 hp1
    linarith
  intro n
  induction n with
  | zero => intro h2; omega
  | succ n ih =>
    intro h2 q hq0 hq1
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    set q' : Fin n → ℝ := fun r => q r.castSucc
    set a : ℝ := q (Fin.last n)
    have ha0 : 0 < a := hq0 (Fin.last n)
    have ha1 : a < 1 := hq1 (Fin.last n)
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Fin.prod_univ_one]
      have h00 : 0 < q' 0 := hq0 (Fin.castSucc 0)
      have h01 : q' 0 < 1 := hq1 (Fin.castSucc 0)
      have hid : ((1 - p₀) + p₀ * ((1 - q' 0) * (1 - a))) - (1 - p₀ * q' 0) * (1 - p₀ * a) =
          p₀ * (1 - p₀) * q' 0 * a := by ring
      have hpos : 0 < p₀ * (1 - p₀) * q' 0 * a := by positivity
      linarith
    · have hn2 : 2 ≤ n := by omega
      have hih := ih hn2 q' (fun r => hq0 r.castSucc) (fun r => hq1 r.castSucc)
      have hprod_lt1 : ∏ r : Fin n, (1 - q' r) < 1 := by
        have hbounds : ∀ s : Finset (Fin n),
            0 ≤ ∏ r ∈ s, (1 - q' r) ∧ ∏ r ∈ s, (1 - q' r) ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert r s hrs ihs =>
            rw [Finset.prod_insert hrs]
            have hr0 : 0 ≤ 1 - q' r := by linarith [hq1 r.castSucc]
            have hr1 : 1 - q' r ≤ 1 := by linarith [hq0 r.castSucc]
            exact ⟨mul_nonneg hr0 ihs.1, by nlinarith⟩
        have h0nn : 0 ≤ 1 - q' ⟨0, by omega⟩ := by linarith [hq1 (Fin.castSucc ⟨0, by omega⟩)]
        have h0lt : 1 - q' ⟨0, by omega⟩ < 1 := by linarith [hq0 (Fin.castSucc ⟨0, by omega⟩)]
        have hsplit := Finset.mul_prod_erase Finset.univ (fun r : Fin n => 1 - q' r)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
        obtain ⟨hrest_nn, hrest_le⟩ := hbounds (Finset.univ.erase (⟨0, by omega⟩ : Fin n))
        rw [← hsplit]; nlinarith
      have h1pa : 0 < 1 - p₀ * a := by nlinarith
      have hstep1 : (∏ r : Fin n, (1 - p₀ * q' r)) * (1 - p₀ * a) <
          ((1 - p₀) + p₀ * ∏ r : Fin n, (1 - q' r)) * (1 - p₀ * a) :=
        mul_lt_mul_of_pos_right hih h1pa
      have hstep2 : ((1 - p₀) + p₀ * ∏ r : Fin n, (1 - q' r)) * (1 - p₀ * a) <
          (1 - p₀) + p₀ * ((∏ r : Fin n, (1 - q' r)) * (1 - a)) := by
        have hid : ((1 - p₀) + p₀ * ((∏ r : Fin n, (1 - q' r)) * (1 - a))) -
            ((1 - p₀) + p₀ * ∏ r : Fin n, (1 - q' r)) * (1 - p₀ * a) =
            p₀ * (1 - p₀) * a * (1 - ∏ r : Fin n, (1 - q' r)) := by ring
        have hpos : 0 < p₀ * (1 - p₀) * a * (1 - ∏ r : Fin n, (1 - q' r)) := by
          have : 0 < 1 - ∏ r : Fin n, (1 - q' r) := by linarith
          positivity
        linarith
      linarith

/-- **Concrete Rank Reversal Caused by Overlapping Relevance Paths**:
    An actor with two overlapping positive paths (`p₀ = 1/2`, `p₁ = p₂ = 4/5`, marginal strengths
    `f₁ = f₂ = 2/5`) has independence score `P_ind = 16/25 > 3/5`, exceeding an edge-disjoint
    actor (`P_disj = 3/5`), whereas the true graphical model gives `P_true = 12/25 < 3/5`. -/
theorem shared_edge_overlap_rank_reversal :
    let p₀ : ℝ := 1 / 2
    let p₁ : ℝ := 4 / 5
    let p₂ : ℝ := 4 / 5
    let p_ind := 1 - (1 - p₀ * p₁) * (1 - p₀ * p₂)
    let p_true := p₀ * (1 - (1 - p₁) * (1 - p₂))
    let p_disj : ℝ := 3 / 5
    p_ind = 16 / 25 ∧ p_true = 12 / 25 ∧ p_disj < p_ind ∧ p_true < p_disj := by
  norm_num

end ExchangeStatusOrders
