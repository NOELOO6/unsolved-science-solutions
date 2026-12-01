import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Compact-Set Achievement Sets (FORM-21941 / arXiv:2012.00813 §4.1)

Resolves the open questions of Section 4.1 of Justin Jacob,
*Subsums of Null Sequences: A Survey and Open Questions* (arXiv:2012.00813):

1. **Foundation & Fundamental Gap-Tail Lemma**: Under the summability hypothesis
   `Summable M` (required for convergence and compactness), every compact-set
   achievement set `CompactAch K` is nonempty, compact, and perfect (correcting
   the endpoint-perturbation sign issue in Lemma 1 of arXiv:2012.00813). Every
   bounded gap `(a, b)` of `CompactAch K` embeds the tail `TailAch K z` directly
   into `CompactAch K` on both sides (`b + R_z ⊆ S` and `a - (r_z - R_z) ⊆ S`)
   once `M n < b - a` for all `n ≥ z`.
2. **Answer to Q2 (Interval & finite-union-of-intervals criteria)**:
   - Generalized Kakeya theorem: if every gap of `K n` has width at most the
     remaining tail diameter `r_{n+1}`, then `CompactAch K = [0, r_0]`.
   - Tail finite-union-of-intervals sufficiency: if every point of `TailAch K z`
     belongs to a closed subinterval of `TailAch K z` of length at least `δ > 0`,
     then every connected component of `CompactAch K` has length at least `δ`
     (hence `CompactAch K` is a finite union of nondegenerate closed intervals).
   - Sharp failure of the classical converse: `K 0 = [0, 1]`, `K (n+1) = {0, 3^{-(n+1)}}`
     has `CompactAch K = [0, 3/2]` (a single closed interval) while EVERY tail
     `TailAch K z` (`z ≥ 1`) has empty interior (is a nowhere-dense Cantor set).
3. **Answer to Q3 (Exact L-, R-, and M-Cantorval realizations)**:
   Unlike classical binary achievement sets (which can only be M-Cantorvals),
   compact-set achievement sets realize ALL THREE Cantorval types — even using
   finite sets `K n`:
   - `K_L n = {0, 1, 2, 3, 6} · 4^{-(n+1)}` gives an exact **L-Cantorval**;
   - `K_R n = {0, 3, 4, 5, 6} · 4^{-(n+1)}` gives an exact **R-Cantorval**;
   - `K_M n = {0, 3, 4, 5, 6, 7, 10} · 5^{-(n+1)}` gives an exact **M-Cantorval**.
4. **Answer to Q1 (Topological diversity beyond Guthrie–Nymann–Saenz)**:
   We construct an explicit infinite family `(S_seq m)_{m ≥ 1}` of compact-set
   achievement sets whose singleton connected components have exact cardinality `m`,
   proving `Nonempty (S_seq m₁ ≃ₜ S_seq m₂) → m₁ = m₂`, and showing every `S_seq m`
   lies outside all five classical classes (Cantor set, finite union of intervals,
   M-, L-, and R-Cantorvals).
-/

open Set Filter Topology

namespace CompactAchievementSets

noncomputable section

/-! ## Core Definitions -/

/-- The achievement set of a sequence of compact sets `K : ℕ → Set ℝ`. -/
def CompactAch (K : ℕ → Set ℝ) : Set ℝ :=
  { s | ∃ x : ℕ → ℝ, (∀ n, x n ∈ K n) ∧ HasSum x s }

/-- The `z`-th tail achievement set `R_z = { ∑_{n ≥ z} x_n | x_n ∈ K_n }`. -/
def TailAch (K : ℕ → Set ℝ) (z : ℕ) : Set ℝ :=
  CompactAch (fun n => K (z + n))

/-- `(a, b)` is a bounded gap of `S ⊆ ℝ` if `a < b`, `a, b ∈ S`, and `(a, b) ∩ S = ∅`. -/
def IsBoundedGap (S : Set ℝ) (a b : ℝ) : Prop :=
  a < b ∧ a ∈ S ∧ b ∈ S ∧ Set.Ioo a b ∩ S = ∅

/-- A subset `S ⊆ ℝ` has no isolated points (is perfect when closed). -/
def IsPerfectSet (S : Set ℝ) : Prop :=
  ∀ s ∈ S, ∀ ε > 0, ∃ t ∈ S, t ≠ s ∧ |t - s| < ε

/-- Left-accumulated by both bounded gaps and nontrivial closed intervals of `S`. -/
def LeftAccumulated (S : Set ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0,
    (∃ u v, a - ε < u ∧ u < v ∧ v < a ∧ IsBoundedGap S u v) ∧
    (∃ u v, a - ε < u ∧ u < v ∧ v < a ∧ Set.Icc u v ⊆ S)

/-- Right-accumulated by both bounded gaps and nontrivial closed intervals of `S`. -/
def RightAccumulated (S : Set ℝ) (b : ℝ) : Prop :=
  ∀ ε > 0,
    (∃ u v, b < u ∧ u < v ∧ v < b + ε ∧ IsBoundedGap S u v) ∧
    (∃ u v, b < u ∧ u < v ∧ v < b + ε ∧ Set.Icc u v ⊆ S)

/-- An L-Cantorval: compact, nonempty, perfect, with at least one bounded gap, where every
bounded gap has a nontrivial closed interval adjacent on its right and is accumulated on its
left by infinitely many gaps and nontrivial intervals (Jacob, arXiv:2012.00813, Def. 2). -/
def IsLCantorval (S : Set ℝ) : Prop :=
  IsCompact S ∧ S.Nonempty ∧ IsPerfectSet S ∧ (∃ a b, IsBoundedGap S a b) ∧
  ∀ a b, IsBoundedGap S a b →
    (∃ δ > 0, Set.Icc b (b + δ) ⊆ S) ∧ LeftAccumulated S a

/-- An R-Cantorval: mirror image of an L-Cantorval. -/
def IsRCantorval (S : Set ℝ) : Prop :=
  IsCompact S ∧ S.Nonempty ∧ IsPerfectSet S ∧ (∃ a b, IsBoundedGap S a b) ∧
  ∀ a b, IsBoundedGap S a b →
    (∃ δ > 0, Set.Icc (a - δ) a ⊆ S) ∧ RightAccumulated S b

/-- An M-Cantorval (symmetric Cantorval): every bounded gap is accumulated on both sides
by infinitely many gaps and nontrivial intervals. -/
def IsMCantorval (S : Set ℝ) : Prop :=
  IsCompact S ∧ S.Nonempty ∧ IsPerfectSet S ∧ (∃ a b, IsBoundedGap S a b) ∧
  ∀ a b, IsBoundedGap S a b → LeftAccumulated S a ∧ RightAccumulated S b

/-! ## Basic Helper Lemmas on Series and Bounded Sequences -/

lemma summable_of_mem_K {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n) (hM : Summable M)
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ K n) : Summable x := by
  refine Summable.of_nonneg_of_le (fun n => (hbound n (x n) (hx n)).1)
    (fun n => (hbound n (x n) (hx n)).2) hM

lemma mem_compactAch_bounds {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n) (hM : Summable M)
    {s : ℝ} (hs : s ∈ CompactAch K) : s ∈ Set.Icc 0 (∑' n, M n) := by
  obtain ⟨x, hx, hsum⟩ := hs
  constructor
  · exact hsum.nonneg (fun n => (hbound n (x n) (hx n)).1)
  · rw [← hsum.tsum_eq]
    exact Summable.tsum_le_tsum (fun n => (hbound n (x n) (hx n)).2)
      hsum.summable hM

lemma zero_mem_compactAch {K : ℕ → Set ℝ} (h0 : ∀ n, (0 : ℝ) ∈ K n) :
    (0 : ℝ) ∈ CompactAch K :=
  ⟨fun _ => 0, h0, hasSum_zero⟩

lemma max_mem_compactAch {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (hMmem : ∀ n, M n ∈ K n) (hM : Summable M) :
    (∑' n, M n) ∈ CompactAch K :=
  ⟨M, hMmem, hM.hasSum⟩

lemma hasSum_update_real {x : ℕ → ℝ} {s : ℝ} (hsum : HasSum x s) (k : ℕ) (v : ℝ) :
    HasSum (Function.update x k v) (s + (v - x k)) := by
  have hdiff : Function.update x k v = fun n => x n + (if n = k then v - x k else 0) := by
    ext n
    by_cases hn : n = k
    · subst hn; simp
    · simp [hn]
  rw [hdiff]
  exact hsum.add (hasSum_ite_eq k (v - x k))

/-! ## Theorem 1: Compactness, Perfection, and Fundamental Gap-Tail Lemma -/

/-- Under `Summable M`, `CompactAch K` is compact (continuous image of `∏ K n`). -/
theorem compactAch_isCompact {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (hcomp : ∀ n, IsCompact (K n))
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n)
    (hM : Summable M) : IsCompact (CompactAch K) := by
  let P : Set (ℕ → ℝ) := Set.pi Set.univ K
  have hP_comp : IsCompact P := isCompact_univ_pi hcomp
  let f : (ℕ → ℝ) → ℝ := fun x => ∑' n, x n
  have hf_eq : CompactAch K = f '' P := by
    ext s
    constructor
    · rintro ⟨x, hx, hsum⟩
      exact ⟨x, fun n _ => hx n, hsum.tsum_eq⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : ∀ n, x n ∈ K n := fun n => hx n (Set.mem_univ n)
      exact ⟨x, hx', (summable_of_mem_K hbound hM hx').hasSum⟩
  rw [hf_eq]
  have hcont : ContinuousOn f P := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (f := fun n (x : P) => x.1 n) (u := M)
      (fun n => (continuous_apply n).comp continuous_subtype_val) hM ?_
    intro n x
    have hxn := hbound n (x.1 n) (x.2 n (Set.mem_univ n))
    rw [Real.norm_eq_abs, abs_of_nonneg hxn.1]
    exact hxn.2
  exact hP_comp.image_of_continuousOn hcont

/-- Every compact-set achievement set with `0, M n ∈ K n`, `0 < M n`, and `Summable M`
is perfect (fixes the endpoint sign bug in Lemma 1 of arXiv:2012.00813). -/
theorem compactAch_isPerfect {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (h0 : ∀ n, (0 : ℝ) ∈ K n)
    (hMmem : ∀ n, M n ∈ K n)
    (hMpos : ∀ n, 0 < M n)
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n)
    (hM : Summable M) : IsPerfectSet (CompactAch K) := by
  intro s hs ε hε
  obtain ⟨x, hx, hsum⟩ := hs
  have htend : Tendsto M atTop (𝓝 0) := hM.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  have hMN : M N < ε := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (hMpos N)] at h1
    exact h1
  by_cases hxN : x N = 0
  · refine ⟨s + (M N - x N), ?_, ?_, ?_⟩
    · refine ⟨Function.update x N (M N), ?_, hasSum_update_real hsum N (M N)⟩
      intro n
      by_cases hn : n = N
      · rw [hn]; simpa using hMmem N
      · simp [Function.update_of_ne hn, hx n]
    · rw [hxN, sub_zero]; linarith [hMpos N]
    · rw [hxN, sub_zero, add_sub_cancel_left, abs_of_pos (hMpos N)]; exact hMN
  · have hxNpos : 0 < x N := lt_of_le_of_ne (hbound N (x N) (hx N)).1 (Ne.symm hxN)
    have hxNle : x N ≤ M N := (hbound N (x N) (hx N)).2
    refine ⟨s + (0 - x N), ?_, ?_, ?_⟩
    · refine ⟨Function.update x N 0, ?_, hasSum_update_real hsum N 0⟩
      intro n
      by_cases hn : n = N
      · rw [hn]; simpa using h0 N
      · simp [Function.update_of_ne hn, hx n]
    · linarith
    · rw [zero_sub, add_sub_cancel_left, abs_neg, abs_of_pos hxNpos]
      exact lt_of_le_of_lt hxNle hMN

/-- Fundamental Gap-Tail Inclusion (Right side): if `(a, b)` is a bounded gap of `CompactAch K`
and `M n < b - a` for all `n ≥ z`, then `b + R_z ⊆ CompactAch K`. -/
theorem gap_tail_right_subset {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (h0 : ∀ n, (0 : ℝ) ∈ K n)
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n)
    (_hM : Summable M)
    {a b : ℝ} (hgap : IsBoundedGap (CompactAch K) a b)
    {z : ℕ} (hsmall : ∀ n ≥ z, M n < b - a) :
    ∀ r ∈ TailAch K z, b + r ∈ CompactAch K := by
  rcases hgap with ⟨hab, _, ⟨y, hy, hysum⟩, hdisj⟩
  have hy_zero : ∀ n ≥ z, y n = 0 := by
    intro n hnz
    by_contra hne
    have hypos : 0 < y n := lt_of_le_of_ne (hbound n (y n) (hy n)).1 (Ne.symm hne)
    have hyle : y n ≤ M n := (hbound n (y n) (hy n)).2
    have hmem : b + (0 - y n) ∈ CompactAch K := by
      refine ⟨Function.update y n 0, ?_, hasSum_update_real hysum n 0⟩
      intro m
      by_cases hm : m = n
      · rw [hm]; simpa using h0 n
      · simp [Function.update_of_ne hm, hy m]
    have hlt : b + (0 - y n) < b := by linarith
    have hgt : a < b + (0 - y n) := by linarith [hsmall n hnz]
    have hbot : b + (0 - y n) ∈ Set.Ioo a b ∩ CompactAch K := ⟨⟨hgt, hlt⟩, hmem⟩
    rw [hdisj] at hbot
    exact hbot
  intro r hr
  obtain ⟨t, ht, htsum⟩ := hr
  let w : ℕ → ℝ := fun n => if n < z then y n else t (n - z)
  have hw_mem : ∀ n, w n ∈ K n := by
    intro n
    by_cases hlt : n < z
    · simp [w, hlt, hy n]
    · simp only [w, hlt, ↓reduceIte]
      have heq : z + (n - z) = n := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
      simpa [heq] using ht (n - z)
  have hpref : HasSum (fun n => if n < z then y n else 0) b := by
    convert hysum using 1
    ext n
    by_cases hlt : n < z
    · simp [hlt]
    · simp [hlt, hy_zero n (Nat.le_of_not_lt hlt)]
  have hshift : HasSum (fun n => if n < z then 0 else t (n - z)) r := by
    rw [← hasSum_nat_add_iff' z]
    have hfin : ∑ i ∈ Finset.range z, (if i < z then (0 : ℝ) else t (i - z)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [hfin, sub_zero]
    convert htsum using 1
    ext n
    have hnot : ¬ (n + z < z) := by omega
    have hsub : n + z - z = n := Nat.add_sub_cancel n z
    simp [hnot, hsub]
  have hw_eq : w = fun n => (if n < z then y n else 0) + (if n < z then 0 else t (n - z)) := by
    ext n
    by_cases hlt : n < z <;> simp [w, hlt]
  refine ⟨w, hw_mem, ?_⟩
  rw [hw_eq]
  exact hpref.add hshift

/-- Fundamental Gap-Tail Inclusion (Left side): if `(a, b)` is a bounded gap of `CompactAch K`
and `M n < b - a` for all `n ≥ z`, then `a - (r_z - r) ∈ CompactAch K` for every `r ∈ R_z`. -/
theorem gap_tail_left_subset {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (hMmem : ∀ n, M n ∈ K n)
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n)
    (hM : Summable M)
    {a b : ℝ} (hgap : IsBoundedGap (CompactAch K) a b)
    {z : ℕ} (hsmall : ∀ n ≥ z, M n < b - a) :
    ∀ r ∈ TailAch K z, a - ((∑' n, M (z + n)) - r) ∈ CompactAch K := by
  rcases hgap with ⟨hab, ⟨x, hx, hxsum⟩, _, hdisj⟩
  have hx_max : ∀ n ≥ z, x n = M n := by
    intro n hnz
    by_contra hne
    have hxlt : x n < M n := lt_of_le_of_ne (hbound n (x n) (hx n)).2 hne
    have hmem : a + (M n - x n) ∈ CompactAch K := by
      refine ⟨Function.update x n (M n), ?_, hasSum_update_real hxsum n (M n)⟩
      intro m
      by_cases hm : m = n
      · rw [hm]; simpa using hMmem n
      · simp [Function.update_of_ne hm, hx m]
    have hgt : a < a + (M n - x n) := by linarith
    have hlt : a + (M n - x n) < b := by
      linarith [(hbound n (x n) (hx n)).1, hsmall n hnz]
    have hbot : a + (M n - x n) ∈ Set.Ioo a b ∩ CompactAch K := ⟨⟨hgt, hlt⟩, hmem⟩
    rw [hdisj] at hbot
    exact hbot
  intro r hr
  obtain ⟨t, ht, htsum⟩ := hr
  let w : ℕ → ℝ := fun n => if n < z then x n else t (n - z)
  have hw_mem : ∀ n, w n ∈ K n := by
    intro n
    by_cases hlt : n < z
    · simp [w, hlt, hx n]
    · simp only [w, hlt, ↓reduceIte]
      have heq : z + (n - z) = n := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
      simpa [heq] using ht (n - z)
  have hMtail : Summable (fun n => M (z + n)) := by
    have := (summable_nat_add_iff z).mpr hM
    convert this using 1; ext n; rw [add_comm]
  have hx_tail : HasSum (fun n => if n < z then 0 else x n) (∑' n, M (z + n)) := by
    rw [← hasSum_nat_add_iff' z]
    have hfin : ∑ i ∈ Finset.range z, (if i < z then (0 : ℝ) else x i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi; simp [Finset.mem_range.mp hi]
    rw [hfin, sub_zero]
    convert hMtail.hasSum using 1
    ext n
    have hnot : ¬ (n + z < z) := by omega
    simp only [hnot, ↓reduceIte]
    rw [hx_max (n + z) (by omega), add_comm]
  have hx_pref : HasSum (fun n => if n < z then x n else 0) (a - ∑' n, M (z + n)) := by
    have hsplit : (fun n => if n < z then x n else 0) =
        fun n => x n - (if n < z then 0 else x n) := by
      ext n; by_cases hlt : n < z <;> simp [hlt]
    rw [hsplit]
    exact hxsum.sub hx_tail
  have hshift : HasSum (fun n => if n < z then 0 else t (n - z)) r := by
    rw [← hasSum_nat_add_iff' z]
    have hfin : ∑ i ∈ Finset.range z, (if i < z then (0 : ℝ) else t (i - z)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi; simp [Finset.mem_range.mp hi]
    rw [hfin, sub_zero]
    convert htsum using 1
    ext n
    have hnot : ¬ (n + z < z) := by omega
    simp [hnot, Nat.add_sub_cancel n z]
  have hw_eq : w = fun n => (if n < z then x n else 0) + (if n < z then 0 else t (n - z)) := by
    ext n; by_cases hlt : n < z <;> simp [w, hlt]
  refine ⟨w, hw_mem, ?_⟩
  rw [hw_eq]
  have hres := hx_pref.add hshift
  convert hres using 1
  ring

/-- Tail Criterion Corollary (Right-adjacent interval): if arbitrarily far tails contain an
interval `[0, δ_z]`, then EVERY bounded gap `(a, b)` of `CompactAch K` has an adjacent
nontrivial closed interval on its right. -/
theorem gap_right_interval_of_tail_zero_interval {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (h0 : ∀ n, (0 : ℝ) ∈ K n)
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n)
    (hM : Summable M)
    (htail : ∀ N, ∃ z ≥ N, ∃ δ > 0, Set.Icc 0 δ ⊆ TailAch K z)
    {a b : ℝ} (hgap : IsBoundedGap (CompactAch K) a b) :
    ∃ δ > 0, Set.Icc b (b + δ) ⊆ CompactAch K := by
  have htend : Tendsto M atTop (𝓝 0) := hM.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (b - a) (sub_pos.mpr hgap.1)
  obtain ⟨z, hzN, δ, hδ, hsub⟩ := htail N
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hsmall : ∀ n ≥ z, M n < b - a := by
    intro n hnz
    have h1 := hN n (le_trans hzN hnz)
    rw [Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  have hr : y - b ∈ TailAch K z := hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmem := gap_tail_right_subset h0 hbound hM hgap hsmall (y - b) hr
  simpa using hmem

/-- Tail Criterion Corollary (Left-adjacent interval): if arbitrarily far tails contain an
interval `[r_z - δ_z, r_z]`, then EVERY bounded gap `(a, b)` of `CompactAch K` has an
adjacent nontrivial closed interval on its left. -/
theorem gap_left_interval_of_tail_top_interval {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (hMmem : ∀ n, M n ∈ K n)
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n)
    (hM : Summable M)
    (htail : ∀ N, ∃ z ≥ N, ∃ δ > 0, Set.Icc ((∑' n, M (z + n)) - δ) (∑' n, M (z + n)) ⊆ TailAch K z)
    {a b : ℝ} (hgap : IsBoundedGap (CompactAch K) a b) :
    ∃ δ > 0, Set.Icc (a - δ) a ⊆ CompactAch K := by
  have htend : Tendsto M atTop (𝓝 0) := hM.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (b - a) (sub_pos.mpr hgap.1)
  obtain ⟨z, hzN, δ, hδ, hsub⟩ := htail N
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hsmall : ∀ n ≥ z, M n < b - a := by
    intro n hnz
    have h1 := hN n (le_trans hzN hnz)
    rw [Real.dist_eq, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  let rz := ∑' n, M (z + n)
  have hr : rz - (a - y) ∈ TailAch K z := hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmem := gap_tail_left_subset hMmem hbound hM hgap hsmall (rz - (a - y)) hr
  convert hmem using 1
  ring

/-! ## Theorem 2 (Q2): Generalized Kakeya Criterion & Failure of Classical Tail Converse -/

/-- Tail sum identity: `∑' j, M (n + j) = M n + ∑' j, M (n + 1 + j)`. -/
lemma tail_sum_succ {M : ℕ → ℝ} (hM : Summable M) (n : ℕ) :
    (∑' j, M (n + j)) = M n + ∑' j, M (n + 1 + j) := by
  have h1 : Summable (fun j => M (n + j)) := by
    convert (summable_nat_add_iff n).mpr hM using 1; ext j; rw [add_comm]
  rw [h1.tsum_eq_zero_add]
  simp only [add_zero]
  congr 1
  exact tsum_congr (fun j => by congr 1; omega)

/-- Tail sums converge to `0` as `n → ∞`. -/
lemma tail_sum_tendsto_zero {M : ℕ → ℝ} (hM : Summable M) :
    Tendsto (fun n => ∑' j, M (n + j)) atTop (𝓝 0) := by
  have h1 := hM.hasSum.tendsto_sum_nat
  have h2 : ∀ n, (∑' j, M (n + j)) = (∑' k, M k) - ∑ i ∈ Finset.range n, M i := by
    intro n
    have := hM.sum_add_tsum_nat_add n
    have hcomm : (∑' i, M (i + n)) = ∑' j, M (n + j) :=
      tsum_congr (fun j => by rw [add_comm])
    linarith
  simp_rw [h2]
  simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, M k)).sub h1

/-- **Generalized Kakeya Interval Theorem (Q2 sufficiency):**
If for every `n`, every `t ∈ [0, M n]` has `x ∈ K n` with `x ≤ t ≤ x + r_{n+1}`
(equivalently the maximum gap of `K n` is at most the tail sum `r_{n+1}`), then
`CompactAch K = [0, r_0]`. When `K n = {0, a_n}`, this reduces literally to
Kakeya's classical criterion `a_n ≤ ∑_{j > n} a_j`. -/
theorem generalized_kakeya_interval {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (hMmem : ∀ n, M n ∈ K n)
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n)
    (hM : Summable M)
    (hgap_le : ∀ n, ∀ t ∈ Set.Icc 0 (M n), ∃ x ∈ K n, x ≤ t ∧ t ≤ x + ∑' j, M (n + 1 + j)) :
    CompactAch K = Set.Icc 0 (∑' n, M n) := by
  apply Set.Subset.antisymm (fun _ hs => mem_compactAch_bounds hbound hM hs)
  intro s hs
  have hstep : ∀ n (u : ℝ), 0 ≤ u → u ≤ ∑' j, M (n + j) →
      ∃ x ∈ K n, 0 ≤ u - x ∧ u - x ≤ ∑' j, M (n + 1 + j) := by
    intro n u hu0 hu1
    by_cases hle : u ≤ M n
    · obtain ⟨x, hxK, hxu, hux⟩ := hgap_le n u ⟨hu0, hle⟩
      exact ⟨x, hxK, sub_nonneg.mpr hxu, by linarith⟩
    · refine ⟨M n, hMmem n, by linarith, ?_⟩
      have := tail_sum_succ hM n
      linarith
  let stepFn : (n : ℕ) → { u : ℝ // 0 ≤ u ∧ u ≤ ∑' j, M (n + j) } →
      ℝ × { u : ℝ // 0 ≤ u ∧ u ≤ ∑' j, M (n + 1 + j) } := fun n p =>
    let ex := hstep n p.1 p.2.1 p.2.2
    (Classical.choose ex,
      ⟨p.1 - Classical.choose ex, (Classical.choose_spec ex).2.1, (Classical.choose_spec ex).2.2⟩)
  let rem : (n : ℕ) → { u : ℝ // 0 ≤ u ∧ u ≤ ∑' j, M (n + j) } := fun n =>
    Nat.rec (motive := fun k => { u : ℝ // 0 ≤ u ∧ u ≤ ∑' j, M (k + j) })
      ⟨s, hs.1, by simpa using hs.2⟩
      (fun k pk => (stepFn k pk).2) n
  let x : ℕ → ℝ := fun n => (stepFn n (rem n)).1
  have hx_mem : ∀ n, x n ∈ K n := fun n =>
    (Classical.choose_spec (hstep n (rem n).1 (rem n).2.1 (rem n).2.2)).1
  have hrem_succ : ∀ n, (rem (n + 1)).1 = (rem n).1 - x n := fun _ => rfl
  have hrem : ∀ n, ∑ i ∈ Finset.range n, x i + (rem n).1 = s := by
    intro n
    induction n with
    | zero => simp [rem]
    | succ n ih =>
      rw [Finset.sum_range_succ, hrem_succ]
      linarith
  refine ⟨x, hx_mem, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (hbound n (x n) (hx_mem n)).1)]
  have heq : ∀ n, ∑ i ∈ Finset.range n, x i = s - (rem n).1 := fun n => by linarith [hrem n]
  simp_rw [heq]
  have hrem0 : Tendsto (fun n => (rem n).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail_sum_tendsto_zero hM)
      (fun n => (rem n).2.1) (fun n => (rem n).2.2)
  simpa using tendsto_const_nhds.sub hrem0

/-- **Finite-Union-of-Intervals Tail Criterion (Q2 sufficiency):**
If every point of `TailAch K z` lies inside a closed subinterval of `TailAch K z` of width
at least `δ > 0`, then EVERY point of `CompactAch K` lies inside a closed subinterval of
`CompactAch K` of width at least `δ > 0` (so `CompactAch K` has finitely many connected
components, each a nondegenerate closed interval). -/
theorem every_point_in_wide_interval_of_tail {K : ℕ → Set ℝ} {M : ℕ → ℝ}
    (hbound : ∀ n, ∀ x ∈ K n, 0 ≤ x ∧ x ≤ M n) (hM : Summable M)
    {z : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (htail : ∀ r ∈ TailAch K z, ∃ u v, u ≤ r ∧ r ≤ v ∧ δ ≤ v - u ∧ Set.Icc u v ⊆ TailAch K z) :
    ∀ s ∈ CompactAch K, ∃ u v, u ≤ s ∧ s ≤ v ∧ δ ≤ v - u ∧ Set.Icc u v ⊆ CompactAch K := by
  intro s hs
  obtain ⟨x, hx, hsum⟩ := hs
  let p := ∑ i ∈ Finset.range z, x i
  have hr_sum : HasSum (fun n => x (z + n)) (s - p) := by
    have h1 := (hasSum_nat_add_iff' z).mpr hsum
    convert h1 using 1
    ext n; rw [add_comm]
  have hr_mem : s - p ∈ TailAch K z := ⟨fun n => x (z + n), fun n => hx (z + n), hr_sum⟩
  obtain ⟨u, v, hur, hrv, huv, hsub⟩ := htail (s - p) hr_mem
  refine ⟨p + u, p + v, by linarith, by linarith, by linarith, ?_⟩
  intro y hy
  have hy_tail : y - p ∈ TailAch K z := hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨t, ht, htsum⟩ := hy_tail
  let w : ℕ → ℝ := fun n => if n < z then x n else t (n - z)
  have hw_mem : ∀ n, w n ∈ K n := by
    intro n
    by_cases hlt : n < z
    · simp [w, hlt, hx n]
    · simp only [w, hlt, ↓reduceIte]
      have heq : z + (n - z) = n := Nat.add_sub_of_le (Nat.le_of_not_lt hlt)
      simpa [heq] using ht (n - z)
  have hp_sum : HasSum (fun n => if n < z then x n else 0) p := by
    have hfin : HasSum (fun n => if n < z then x n else 0)
        (∑ i ∈ Finset.range z, if i < z then x i else 0) :=
      hasSum_sum_of_ne_finset_zero (by
        intro n hn
        simp only [Finset.mem_range] at hn
        simp [hn])
    convert hfin using 1
    exact (Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])).symm
  have ht_shift : HasSum (fun n => if n < z then 0 else t (n - z)) (y - p) := by
    rw [← hasSum_nat_add_iff' z]
    have h0 : ∑ i ∈ Finset.range z, (if i < z then (0 : ℝ) else t (i - z)) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; simp [Finset.mem_range.mp hi]
    rw [h0, sub_zero]
    convert htsum using 1
    ext n
    have hnot : ¬ (n + z < z) := by omega
    simp [hnot, Nat.add_sub_cancel n z]
  have hw_eq : w = fun n => (if n < z then x n else 0) + (if n < z then 0 else t (n - z)) := by
    ext n; by_cases hlt : n < z <;> simp [w, hlt]
  refine ⟨w, hw_mem, ?_⟩
  rw [hw_eq]
  simpa [add_sub_cancel] using hp_sum.add ht_shift

/-- Witness sequence for failure of the classical tail converse:
`K 0 = [0, 1]` and `K (n+1) = {0, 3^{-(n+1)}}`. -/
def K_intCantor : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 => {0, (1 / 3 : ℝ) ^ (n + 1)}

lemma geom_third_hasSum (z : ℕ) :
    HasSum (fun n : ℕ => (1 / 3 : ℝ) ^ (z + 1 + n)) ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ z) := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hmul := h.mul_left ((1 / 3 : ℝ) ^ (z + 1))
  convert hmul using 1
  · ext n; rw [pow_add]
  · ring

/-- **Sharp Failure of the Classical Converse (Q2):**
`CompactAch K_intCantor = [0, 3/2]` is a single closed interval, yet for EVERY `z ≥ 1`
the tail `TailAch K_intCantor z` has empty interior (is nowhere dense). -/
theorem interval_with_nowhere_dense_cantor_tails :
    CompactAch K_intCantor = Set.Icc (0 : ℝ) (3 / 2) ∧
    ∀ z ≥ 1, interior (TailAch K_intCantor z) = ∅ := by
  have hM1 : HasSum (fun n : ℕ => (1 / 3 : ℝ) ^ (1 + n)) (1 / 2 : ℝ) := by
    simpa using geom_third_hasSum 0
  constructor
  · apply Set.Subset.antisymm
    · intro s ⟨x, hx, hsum⟩
      have hx0 := hx 0
      change x 0 ∈ Set.Icc (0 : ℝ) 1 at hx0
      have htail : HasSum (fun n => x (n + 1)) (s - x 0) := by
        have := (hasSum_nat_add_iff' 1).mpr hsum
        simpa using this
      have hle : s - x 0 ≤ 1 / 2 := by
        rw [← htail.tsum_eq, ← hM1.tsum_eq]
        refine Summable.tsum_le_tsum (fun n => ?_) htail.summable hM1.summable
        have hxn := hx (n + 1)
        change x (n + 1) = 0 ∨ x (n + 1) = (1 / 3 : ℝ) ^ (n + 1) at hxn
        rcases hxn with h0 | h1
        · rw [h0]; positivity
        · rw [h1, add_comm]
      have hge : 0 ≤ s - x 0 := htail.nonneg (fun n => by
        rcases hx (n + 1) with h0 | h1
        · rw [h0]
        · rw [h1]; positivity)
      exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
    · intro s hs
      by_cases hs1 : s ≤ 1
      · refine ⟨fun n => if n = 0 then s else 0, ?_, ?_⟩
        · intro n; cases n with
          | zero => simp [K_intCantor, hs.1, hs1]
          | succ m => simp [K_intCantor]
        · simpa using hasSum_ite_eq (0 : ℕ) s
      · refine ⟨fun n => if n = 0 then s - 1 / 2 else (1 / 3 : ℝ) ^ n, ?_, ?_⟩
        · intro n; cases n with
          | zero => simp [K_intCantor]; exact ⟨by linarith, by linarith [hs.2]⟩
          | succ m => simp [K_intCantor]
        · rw [← hasSum_nat_add_iff' 1]
          simp only [Finset.sum_range_one, ↓reduceIte]
          convert hM1 using 1
          · ext n; simp [add_comm]
          · ring
  · intro z hz
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨ε, hε, hball⟩ := hy
    -- Pick `m` so that `(1/3)^(z + m) < ε / 2`.
    have htend : Tendsto (fun m : ℕ => (1 / 3 : ℝ) ^ (z + m)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => (1 / 3 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_add] using h0.const_mul ((1 / 3 : ℝ) ^ z)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨m, hm⟩ := htend (ε / 2) (by linarith)
    have hpow : (1 / 3 : ℝ) ^ (z + m) < ε / 2 := by
      have h1 := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      exact h1
    -- Since `y ∈ TailAch K_intCantor z`, write `y = ∑ x_n` and replace tail `≥ m+1` with all `0`s
    -- vs prefix sum + `3/4 * (1/3)^(z + m)`, which lies strictly in a gap of `TailAch K_intCantor z`!
    have hy_mem : y ∈ TailAch K_intCantor z := hball (Metric.mem_ball_self hε)
    obtain ⟨x, hx, hysum⟩ := hy_mem
    -- Prefix sum `p = ∑_{i < m} x i` (each term is `0` or `(1/3)^(z+i)`, an integer multiple of `(1/3)^(z+m)`!).
    let p : ℝ := ∑ i ∈ Finset.range m, x i
    -- Every `w ∈ TailAch K_intCantor z` has prefix `q = ∑_{i < m} w i` an integer multiple of `3 * (1/3)^(z+m)`?
    -- Actually, each term for `i ≤ m` is a multiple of `(1/3)^(z+m)`, and the tail `> m` is in `[0, (1/2)*(1/3)^(z+m)]`!
    -- So NO point of `TailAch K_intCantor z` can lie in `(k * (1/3)^(z+m) + (1/2)*(1/3)^(z+m), (k+1) * (1/3)^(z+m))`!
    let step : ℝ := (1 / 3 : ℝ) ^ (z + m)
    have hstep_pos : 0 < step := by positivity
    -- Show `p + x m = k * step` for some `k : ℕ` (actually even `∑_{i ≤ m} x i` is `k * step`).
    have hprefix_int : ∀ (w : ℕ → ℝ), (∀ n, w n ∈ K_intCantor (z + n)) →
        ∃ k : ℤ, ∑ i ∈ Finset.range (m + 1), w i = (k : ℝ) * step := by
      intro w hw
      have hterm : ∀ i ∈ Finset.range (m + 1), ∃ c : ℤ, w i = (c : ℝ) * step := by
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hzi : 1 ≤ z + i := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hzi
        have hwi := hw i
        rw [show z + i = (d + 1 - 1) + 1 by omega] at hwi
        rcases hwi with h0 | h1
        · exact ⟨0, by simp [h0]⟩
        · refine ⟨(3 : ℤ) ^ (m - i), ?_⟩
          have h1' : w i = (1 / 3 : ℝ) ^ (z + i) := by
            rw [Set.mem_singleton_iff] at h1
            rwa [show d + 1 - 1 + 1 = z + i by omega] at h1
          have hpoweq : (1 / 3 : ℝ) ^ (z + m) = (1 / 3 : ℝ) ^ (z + i) * (1 / 3 : ℝ) ^ (m - i) := by
            rw [← pow_add]; congr 1; omega
          rw [h1']
          dsimp only [step]
          rw [hpoweq]
          push_cast
          have hcancel : (3 : ℝ) ^ (m - i) * (1 / 3 : ℝ) ^ (m - i) = 1 := by
            rw [← mul_pow]; norm_num
          calc (1 / 3 : ℝ) ^ (z + i)
              = (1 / 3 : ℝ) ^ (z + i) * ((3 : ℝ) ^ (m - i) * (1 / 3 : ℝ) ^ (m - i)) := by rw [hcancel, mul_one]
            _ = (3 : ℝ) ^ (m - i) * ((1 / 3 : ℝ) ^ (z + i) * (1 / 3 : ℝ) ^ (m - i)) := by ring
      choose c hc using hterm
      refine ⟨∑ i ∈ Finset.range (m + 1), if h : i ∈ Finset.range (m + 1) then c i h else 0, ?_⟩
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp [hi, hc i hi]
    obtain ⟨k0, hk0⟩ := hprefix_int x hx
    -- Show `y` is within `[k0 * step, k0 * step + step / 2]`.
    have hy_tail : HasSum (fun n => x (m + 1 + n)) (y - ∑ i ∈ Finset.range (m + 1), x i) := by
      have := (hasSum_nat_add_iff' (m + 1)).mpr hysum
      convert this using 1; ext n; rw [add_comm]
    have hM_tail : HasSum (fun n => (1 / 3 : ℝ) ^ (z + m + 1 + n)) ((1 / 2 : ℝ) * step) :=
      geom_third_hasSum (z + m)
    have htail_bounds : ∀ (w : ℕ → ℝ) (s : ℝ), (∀ n, w n ∈ K_intCantor (z + n)) → HasSum w s →
        0 ≤ s - ∑ i ∈ Finset.range (m + 1), w i ∧
        s - ∑ i ∈ Finset.range (m + 1), w i ≤ (1 / 2 : ℝ) * step := by
      intro w s hw hwsum
      have hwt : HasSum (fun n => w (m + 1 + n)) (s - ∑ i ∈ Finset.range (m + 1), w i) := by
        have := (hasSum_nat_add_iff' (m + 1)).mpr hwsum
        convert this using 1; ext n; rw [add_comm]
      have hnonneg : ∀ n, 0 ≤ w (m + 1 + n) := by
        intro n
        have hzn : z + (m + 1 + n) = (z + m + n) + 1 := by omega
        have hwn := hw (m + 1 + n)
        rw [hzn] at hwn
        rcases hwn with h0 | h1
        · rw [h0]
        · rw [h1]; positivity
      have hle : ∀ n, w (m + 1 + n) ≤ (1 / 3 : ℝ) ^ (z + m + 1 + n) := by
        intro n
        have hzn : z + (m + 1 + n) = (z + m + n) + 1 := by omega
        have hwn := hw (m + 1 + n)
        rw [hzn] at hwn
        rcases hwn with h0 | h1
        · rw [h0]; positivity
        · rw [h1, show z + m + n + 1 = z + m + 1 + n by omega]
      exact ⟨hwt.nonneg hnonneg, by
        rw [← hwt.tsum_eq, ← hM_tail.tsum_eq]
        exact Summable.tsum_le_tsum hle hwt.summable hM_tail.summable⟩
    have hy_b := htail_bounds x y hx hysum
    -- Point `q = (k0 : ℝ) * step + (3/4) * step` lies in `Metric.ball y ε` (since `|q - y| ≤ (3/4) * step < ε`),
    -- yet `q ∉ TailAch K_intCantor z`!
    let q : ℝ := (k0 : ℝ) * step + (3 / 4 : ℝ) * step
    have hq_ball : q ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [q]
      have hstep_lt : step < ε / 2 := hpow
      constructor <;> linarith [hy_b.1, hy_b.2, hk0, hstep_lt, hstep_pos]
    have hq_mem : q ∈ TailAch K_intCantor z := hball hq_ball
    obtain ⟨w, hw, hwsum⟩ := hq_mem
    obtain ⟨k1, hk1⟩ := hprefix_int w hw
    have hw_b := htail_bounds w q hw hwsum
    have h1 : (k1 : ℝ) * step ≤ (k0 : ℝ) * step + (3 / 4 : ℝ) * step := by
      dsimp only [q] at hw_b; linarith [hw_b.1, hk1]
    have h2 : (k0 : ℝ) * step + (3 / 4 : ℝ) * step ≤ (k1 : ℝ) * step + (1 / 2 : ℝ) * step := by
      dsimp only [q] at hw_b; linarith [hw_b.2, hk1]
    have h1' : (k1 : ℝ) ≤ (k0 : ℝ) + 3 / 4 := by nlinarith
    have h2' : (k0 : ℝ) + 1 / 4 ≤ (k1 : ℝ) := by nlinarith
    have hk_le : k1 ≤ k0 := by
      by_contra h
      push_neg at h
      have : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
      linarith
    have hk_ge : k0 + 1 ≤ k1 := by
      by_contra h
      push_neg at h
      have : (k1 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast (Int.lt_add_one_iff.mp h)
      linarith
    omega

/-! ## Theorem 3 (Q3): Exact L-, R-, and M-Cantorvals from Finite Compact Sets -/

/-- Generic digit-set achievement set `K_digits base D n = { d * base^{-(n+1)} | d ∈ D }`. -/
def K_digits (base : ℝ) (D : Set ℝ) (n : ℕ) : Set ℝ :=
  (fun d => d * (1 / base) ^ (n + 1)) '' D

lemma geom_base_hasSum {b : ℝ} (hb : 1 < b) :
    HasSum (fun n : ℕ => (1 / b) ^ (n + 1)) (1 / (b - 1)) := by
  have h0 : (0 : ℝ) ≤ 1 / b := by positivity
  have h1 : (1 / b : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hb
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 / b)
  convert hg using 1
  · ext n; rw [pow_succ']
  · field_simp [show b ≠ 0 by linarith, show b - 1 ≠ 0 by linarith]

lemma digits_self_similar {b : ℝ} (hb : 1 < b) (D : Set ℝ) :
    CompactAch (K_digits b D) =
      { s | ∃ d ∈ D, ∃ y ∈ CompactAch (K_digits b D), s = (d + y) / b } := by
  have hb0 : b ≠ 0 := by linarith
  ext s
  constructor
  · rintro ⟨x, hx, hsum⟩
    obtain ⟨d, hdD, hd0⟩ := hx 0
    have htail : HasSum (fun n => x (n + 1)) (s - x 0) := by
      have := (hasSum_nat_add_iff' 1).mpr hsum
      simpa using this
    let y : ℕ → ℝ := fun n => b * x (n + 1)
    have hy_mem : ∀ n, y n ∈ K_digits b D n := by
      intro n
      obtain ⟨dn, hdnD, hdn⟩ := hx (n + 1)
      refine ⟨dn, hdnD, ?_⟩
      change dn * (1 / b) ^ (n + 1) = b * x (n + 1)
      change dn * (1 / b) ^ (n + 1 + 1) = x (n + 1) at hdn
      rw [← hdn, pow_succ]
      have hbc : b * (1 / b) = 1 := mul_one_div_cancel hb0
      calc dn * (1 / b) ^ (n + 1)
          = dn * (1 / b) ^ (n + 1) * (b * (1 / b)) := by rw [hbc, mul_one]
        _ = b * (dn * ((1 / b) ^ (n + 1) * (1 / b))) := by ring
    have hy_sum : HasSum y (b * (s - x 0)) := htail.mul_left b
    refine ⟨d, hdD, b * (s - x 0), ⟨y, hy_mem, hy_sum⟩, ?_⟩
    change d * (1 / b) ^ (0 + 1) = x 0 at hd0
    rw [← hd0]
    simp only [zero_add, pow_one, one_div]
    field_simp [hb0]
    ring
  · rintro ⟨d, hdD, y, ⟨t, ht, htsum⟩, rfl⟩
    let x : ℕ → ℝ := fun n => match n with
      | 0 => d * (1 / b) ^ 1
      | k + 1 => t k / b
    have hx_mem : ∀ n, x n ∈ K_digits b D n := by
      intro n; cases n with
      | zero => exact ⟨d, hdD, rfl⟩
      | succ k =>
        obtain ⟨dk, hdkD, hdk⟩ := ht k
        refine ⟨dk, hdkD, ?_⟩
        change dk * (1 / b) ^ (k + 1 + 1) = t k / b
        rw [← hdk, pow_succ']
        field_simp [hb0]
    have hx_sum : HasSum x ((d + y) / b) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one]
      have hdiv : HasSum (fun k => t k / b) (y / b) := htsum.div_const b
      convert hdiv using 1
      change (d + y) / b - d * (1 / b) ^ 1 = y / b
      field_simp [hb0]
      ring
    exact ⟨x, hx_mem, hx_sum⟩

/-- Exact L-Cantorval digit set `D_L = {0, 1, 2, 3, 6}` in base `4`. -/
def D_L : Set ℝ := {0, 1, 2, 3, 6}
def K_L : ℕ → Set ℝ := K_digits 4 D_L
def S_L : Set ℝ := CompactAch K_L

lemma K_L_isCompact (n : ℕ) : IsCompact (K_L n) := by
  have hfin : D_L.Finite := by
    simp [D_L]
  exact (hfin.image _).isCompact

lemma K_L_bounds (n : ℕ) : ∀ x ∈ K_L n, 0 ≤ x ∧ x ≤ 6 * (1 / 4 : ℝ) ^ (n + 1) := by
  rintro x ⟨d, hd, rfl⟩
  simp only [D_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> constructor <;> nlinarith

lemma M_L_hasSum : HasSum (fun n : ℕ => 6 * (1 / 4 : ℝ) ^ (n + 1)) 2 := by
  have h := (geom_base_hasSum (by norm_num : (1 : ℝ) < 4)).mul_left 6
  convert h using 1; norm_num

lemma S_L_subset_Icc : S_L ⊆ Set.Icc (0 : ℝ) 2 := by
  intro s hs
  have h := mem_compactAch_bounds K_L_bounds M_L_hasSum.summable hs
  rw [M_L_hasSum.tsum_eq] at h
  exact h

lemma zero_mem_S_L : (0 : ℝ) ∈ S_L :=
  zero_mem_compactAch (fun n => ⟨0, by simp [D_L], by simp⟩)

lemma two_mem_S_L : (2 : ℝ) ∈ S_L := by
  have h := max_mem_compactAch (K := K_L) (fun n => ⟨6, by simp [D_L], rfl⟩) M_L_hasSum.summable
  rw [M_L_hasSum.tsum_eq] at h
  exact h

lemma S_L_self_sim : S_L = { s | ∃ d ∈ D_L, ∃ y ∈ S_L, s = (d + y) / 4 } :=
  digits_self_similar (by norm_num : (1 : ℝ) < 4) D_L

/-- `[0, 1] ⊆ S_L` via Generalized Kakeya on the sub-digit set `{0, 1, 2, 3} ⊆ D_L`. -/
lemma Icc_zero_one_subset_S_L : Set.Icc (0 : ℝ) 1 ⊆ S_L := by
  let D0 : Set ℝ := {0, 1, 2, 3}
  let K0 : ℕ → Set ℝ := K_digits 4 D0
  let M0 : ℕ → ℝ := fun n => 3 * (1 / 4 : ℝ) ^ (n + 1)
  have hM0 : HasSum M0 1 := by
    have h := (geom_base_hasSum (by norm_num : (1 : ℝ) < 4)).mul_left 3
    convert h using 1; norm_num
  have hM0_tail : ∀ n, ∑' j, M0 (n + 1 + j) = (1 / 4 : ℝ) ^ (n + 1) := by
    intro n
    have h := (geom_base_hasSum (by norm_num : (1 : ℝ) < 4)).mul_left (3 * (1 / 4 : ℝ) ^ (n + 1))
    have heq : (fun j => M0 (n + 1 + j)) = fun j => 3 * (1 / 4 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ (j + 1) := by
      ext j; simp only [M0]; rw [show n + 1 + j + 1 = (n + 1) + (j + 1) by omega, pow_add]; ring
    rw [heq, h.tsum_eq]; ring
  have hK0_eq : CompactAch K0 = Set.Icc 0 1 := by
    rw [← hM0.tsum_eq]
    refine generalized_kakeya_interval (fun n => ⟨3, by simp [D0], rfl⟩) ?_ hM0.summable ?_
    · rintro n x ⟨d, hd, rfl⟩
      simp only [D0, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
      rcases hd with rfl | rfl | rfl | rfl <;> constructor <;> nlinarith
    · intro n t ht
      rw [hM0_tail n]
      let p := (1 / 4 : ℝ) ^ (n + 1)
      have hp : 0 < p := by positivity
      by_cases h1 : t < p
      · exact ⟨0 * p, ⟨0, by simp [D0], rfl⟩, by linarith [ht.1], by linarith⟩
      · by_cases h2 : t < 2 * p
        · exact ⟨1 * p, ⟨1, by simp [D0], rfl⟩, by linarith, by linarith⟩
        · by_cases h3 : t < 3 * p
          · exact ⟨2 * p, ⟨2, by simp [D0], rfl⟩, by linarith, by linarith⟩
          · exact ⟨3 * p, ⟨3, by simp [D0], rfl⟩, by linarith, by linarith [ht.2]⟩
  intro s hs
  rw [← hK0_eq] at hs
  obtain ⟨x, hx, hsum⟩ := hs
  refine ⟨x, fun n => ?_, hsum⟩
  obtain ⟨d, hd, hdx⟩ := hx n
  refine ⟨d, ?_, hdx⟩
  simp only [D0, D_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl <;> simp

lemma mem_S_L_of_map3 {y : ℝ} (hy : y ∈ S_L) : (3 + y) / 4 ∈ S_L := by
  rw [S_L_self_sim]; exact ⟨3, by simp [D_L], y, hy, rfl⟩

lemma mem_S_L_of_map6 {y : ℝ} (hy : y ∈ S_L) : (6 + y) / 4 ∈ S_L := by
  rw [S_L_self_sim]; exact ⟨6, by simp [D_L], y, hy, rfl⟩

/-- On `(1, 5/4]`, `x ∈ S_L ↔ 4*x - 3 ∈ S_L`. -/
lemma mem_S_L_iff_map3 {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 5 / 4) :
    x ∈ S_L ↔ 4 * x - 3 ∈ S_L := by
  constructor
  · intro hx
    rw [S_L_self_sim] at hx
    obtain ⟨d, hd, y, hy, hxy⟩ := hx
    have hyb := S_L_subset_Icc hy
    simp only [D_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · have : y = 4 * x - 3 := by linarith
      rwa [← this]
    · linarith [hyb.1]
  · intro h
    have := mem_S_L_of_map3 h
    convert this using 1; ring

/-- On `[3/2, 2]`, `x ∈ S_L ↔ 4*x - 6 ∈ S_L`. -/
lemma mem_S_L_iff_map6 {x : ℝ} (hx1 : 3 / 2 ≤ x) (hx2 : x ≤ 2) :
    x ∈ S_L ↔ 4 * x - 6 ∈ S_L := by
  constructor
  · intro hx
    rw [S_L_self_sim] at hx
    obtain ⟨d, hd, y, hy, hxy⟩ := hx
    have hyb := S_L_subset_Icc hy
    simp only [D_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · have : y = 4 * x - 6 := by linarith
      rwa [← this]
  · intro h
    have := mem_S_L_of_map6 h
    convert this using 1; ring

/-- Main gap `(5/4, 3/2)` of `S_L`. -/
lemma S_L_main_gap : IsBoundedGap S_L (5 / 4) (3 / 2) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have := mem_S_L_of_map3 two_mem_S_L; norm_num at this; exact this
  · have := mem_S_L_of_map6 zero_mem_S_L; norm_num at this; exact this
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx1, hx2⟩, hxS⟩
    rw [S_L_self_sim] at hxS
    obtain ⟨d, hd, y, hy, hxy⟩ := hxS
    have hyb := S_L_subset_Icc hy
    simp only [D_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith [hyb.1, hyb.2]

/-- Sequences of gaps and intervals in `S_L` converging to `2` from the left. -/
lemma S_L_left_accum_two : LeftAccumulated S_L 2 := by
  -- Iterated map `T(x) = (6 + x) / 4 = 2 - (2 - x) / 4` preserves gaps and intervals inside `[3/2, 2]`.
  have hgap_iter : ∀ k : ℕ, IsBoundedGap S_L (2 - (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)
      (2 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      convert S_L_main_gap using 1 <;> norm_num
    | succ k ih =>
      rcases ih with ⟨hlt, hu, hv, hdisj⟩
      have hpow : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
      have ha_eq : (6 + (2 - (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) / 4 =
          2 - (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      have hb_eq : (6 + (2 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k)) / 4 =
          2 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      refine ⟨by rw [pow_succ]; nlinarith, ?_, ?_, ?_⟩
      · rw [← ha_eq]; exact mem_S_L_of_map6 hu
      · rw [← hb_eq]; exact mem_S_L_of_map6 hv
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨hx1, hx2⟩, hxS⟩
        have hpow_le : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
          rw [pow_succ']
          have : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        have h32 : 3 / 2 ≤ x := by linarith
        have hle2 : x ≤ 2 := by linarith
        have h4x : 4 * x - 6 ∈ S_L := (mem_S_L_iff_map6 h32 hle2).mp hxS
        have hbot : 4 * x - 6 ∈ Set.Ioo (2 - (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)
            (2 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) ∩ S_L := by
          refine ⟨⟨?_, ?_⟩, h4x⟩ <;> rw [pow_succ] at hx1 hx2 <;> linarith
        rw [hdisj] at hbot; exact hbot
  have hint_iter : ∀ k : ℕ, Set.Icc (2 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k)
      (2 - (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) ⊆ S_L := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have h1 : 3 / 2 ≤ x := by linarith [hx.1]
      have h2 : x ≤ 2 := by linarith [hx.2]
      rw [mem_S_L_iff_map6 h1 h2]
      exact Icc_zero_one_subset_S_L ⟨by linarith [hx.1], by linarith [hx.2]⟩
    | succ k ih =>
      intro x hx
      have hpow_le : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
        rw [pow_succ']
        have : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have h1 : 3 / 2 ≤ x := by linarith [hx.1]
      have h2 : x ≤ 2 := by
        have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
        linarith [hx.2]
      rw [mem_S_L_iff_map6 h1 h2]
      refine ih ⟨?_, ?_⟩ <;> rw [pow_succ] at hx <;> linarith [hx.1, hx.2]
  intro ε hε
  have htend : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨k, hk⟩ := htend ε hε
  have hpk : (1 / 4 : ℝ) ^ k < ε := by
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    exact h1
  have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
  exact ⟨⟨_, _, by linarith, by linarith, by linarith, hgap_iter k⟩,
         ⟨_, _, by linarith, by linarith, by linarith, hint_iter k⟩⟩

/-- Every bounded gap of `S_L` satisfies `1 < a`. -/
lemma S_L_gap_gt_one {a b : ℝ} (hgap : IsBoundedGap S_L a b) : 1 < a := by
  by_contra hle
  push_neg at hle
  by_cases hlt : a < 1
  · let m := min 1 ((a + b) / 2)
    have hm_in : m ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (by norm_num) (by linarith [(S_L_subset_Icc hgap.2.1).1, hgap.1]), min_le_left _ _⟩
    have hm_ioo : m ∈ Set.Ioo a b := ⟨lt_min hlt (by linarith [hgap.1]), lt_of_le_of_lt (min_le_right _ _) (by linarith [hgap.1])⟩
    have hbot : m ∈ Set.Ioo a b ∩ S_L := ⟨hm_ioo, Icc_zero_one_subset_S_L hm_in⟩
    rw [hgap.2.2.2] at hbot; exact hbot
  · have ha1 : a = 1 := le_antisymm hle (not_lt.mp hlt)
    -- For large `k`, `1 + (1/2) * (1/4)^k ∈ S_L ∩ (1, b)`.
    have hpt : ∀ k : ℕ, 1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ∈ S_L := by
      intro k
      induction k with
      | zero =>
        have := mem_S_L_of_map6 zero_mem_S_L; norm_num at this ⊢; exact this
      | succ k ih =>
        have := mem_S_L_of_map3 ih
        convert this using 1; rw [pow_succ]; ring
    have htend : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨k, hk⟩ := htend (b - 1) (by linarith [hgap.1, ha1])
    have hpk : (1 / 4 : ℝ) ^ k < b - 1 := by
      have h1 := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1; exact h1
    have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    have hbot : 1 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ∈ Set.Ioo a b ∩ S_L :=
      ⟨⟨by linarith, by linarith⟩, hpt k⟩
    rw [hgap.2.2.2] at hbot; exact hbot

/-- **Theorem 3(a) (Q3): `S_L` is an exact L-Cantorval** generated by the finite sets
`K_L n = {0, 1, 2, 3, 6} · 4^{-(n+1)}`. -/
theorem lCantorval_exists : IsLCantorval S_L := by
  refine ⟨compactAch_isCompact K_L_isCompact K_L_bounds M_L_hasSum.summable,
    ⟨0, zero_mem_S_L⟩,
    compactAch_isPerfect (fun n => ⟨0, by simp [D_L], by simp⟩)
      (fun n => ⟨6, by simp [D_L], rfl⟩) (fun n => by positivity) K_L_bounds M_L_hasSum.summable,
    ⟨5 / 4, 3 / 2, S_L_main_gap⟩, ?_⟩
  -- Prove for all gaps `(a, b)` by induction on `n` where `2 < 4^n * (b - a)`.
  suffices h : ∀ n : ℕ, ∀ a b, IsBoundedGap S_L a b → 2 < (4 : ℝ) ^ n * (b - a) →
      (∃ δ > 0, Set.Icc b (b + δ) ⊆ S_L) ∧ LeftAccumulated S_L a by
    intro a b hgap
    have hba : 0 < b - a := sub_pos.mpr hgap.1
    have htend : Tendsto (fun n : ℕ => (4 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨n, hn⟩ := htend (3 / (b - a))
    refine h n a b hgap ?_
    have h4n := hn n le_rfl
    have := (div_le_iff₀ hba).mp h4n
    linarith
  intro n
  induction n with
  | zero =>
    intro a b hgap hlen
    have ha := S_L_subset_Icc hgap.2.1
    have hb := S_L_subset_Icc hgap.2.2.1
    simp at hlen
    linarith [ha.1, hb.2]
  | succ n ih =>
    intro a b hgap hlen
    have ha1 : 1 < a := S_L_gap_gt_one hgap
    have hb2 : b ≤ 2 := (S_L_subset_Icc hgap.2.2.1).2
    -- Three cases: `(a, b) = (5/4, 3/2)`, `b ≤ 5/4`, or `3/2 ≤ a`.
    by_cases hmid : a < 3 / 2 ∧ 5 / 4 < b
    · -- Since `5/4 ∈ S_L`, `3/2 ∈ S_L`, and `(5/4, 3/2) ∩ S_L = ∅`, we must have `a = 5/4` and `b = 3/2`.
      have ha54 : a = 5 / 4 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbot : (5 / 4 : ℝ) ∈ Set.Ioo a b ∩ S_L := ⟨⟨hlt, hmid.2⟩, S_L_main_gap.2.1⟩
          rw [hgap.2.2.2] at hbot; exact hbot
        · have hbot : a ∈ Set.Ioo (5 / 4) (3 / 2) ∩ S_L := ⟨⟨hgt, hmid.1⟩, hgap.2.1⟩
          rw [S_L_main_gap.2.2.2] at hbot; exact hbot
      have hb32 : b = 3 / 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hbot : b ∈ Set.Ioo (5 / 4) (3 / 2) ∩ S_L := ⟨⟨hmid.2, hlt⟩, hgap.2.2.1⟩
          rw [S_L_main_gap.2.2.2] at hbot; exact hbot
        · have hbot : (3 / 2 : ℝ) ∈ Set.Ioo a b ∩ S_L := ⟨⟨hmid.1, hgt⟩, S_L_main_gap.2.2.1⟩
          rw [hgap.2.2.2] at hbot; exact hbot
      subst ha54; subst hb32
      constructor
      · refine ⟨1 / 4, by norm_num, ?_⟩
        intro x hx
        rw [mem_S_L_iff_map6 (by linarith [hx.1]) (by linarith [hx.2])]
        exact Icc_zero_one_subset_S_L ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · -- Pull back `S_L_left_accum_two` via `x ↦ (3 + x) / 4` on `(1, 5/4]`.
        intro ε hε
        let ε' := min (4 * ε) 1
        have hε' : 0 < ε' := lt_min (by linarith) (by norm_num)
        obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := S_L_left_accum_two ε' hε'
        have hε'_le1 : ε' ≤ 1 := min_le_right _ _
        have hε'_le4 : ε' ≤ 4 * ε := min_le_left _ _
        constructor
        · refine ⟨(3 + u) / 4, (3 + v) / 4, by linarith, by linarith, by linarith, ?_⟩
          refine ⟨by linarith, mem_S_L_of_map3 hguv.2.1, mem_S_L_of_map3 hguv.2.2.1, ?_⟩
          rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨⟨hx1, hx2⟩, hxS⟩
          have h4x : 4 * x - 3 ∈ S_L := (mem_S_L_iff_map3 (by linarith) (by linarith)).mp hxS
          have hbot : 4 * x - 3 ∈ Set.Ioo u v ∩ S_L := ⟨⟨by linarith, by linarith⟩, h4x⟩
          rw [hguv.2.2.2] at hbot; exact hbot
        · refine ⟨(3 + u') / 4, (3 + v') / 4, by linarith, by linarith, by linarith, ?_⟩
          intro x hx
          rw [mem_S_L_iff_map3 (by linarith [hx.1]) (by linarith [hx.2])]
          exact hiuv ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · -- Either `b ≤ 5/4` or `3/2 ≤ a`.
      have hcases : b ≤ 5 / 4 ∨ 3 / 2 ≤ a := by
        by_contra h
        push_neg at h
        exact hmid ⟨h.2, h.1⟩
      rcases hcases with hb54 | ha32
      · -- Scale via `x ↦ 4*x - 3`.
        have hgap' : IsBoundedGap S_L (4 * a - 3) (4 * b - 3) := by
          refine ⟨by linarith [hgap.1], (mem_S_L_iff_map3 ha1 (by linarith [hgap.1])).mp hgap.2.1,
            (mem_S_L_iff_map3 (by linarith [hgap.1]) hb54).mp hgap.2.2.1, ?_⟩
          rw [Set.eq_empty_iff_forall_notMem]
          rintro y ⟨⟨hy1, hy2⟩, hyS⟩
          have hbot : (3 + y) / 4 ∈ Set.Ioo a b ∩ S_L :=
            ⟨⟨by linarith, by linarith⟩, mem_S_L_of_map3 hyS⟩
          rw [hgap.2.2.2] at hbot; exact hbot
        have hlen' : 2 < (4 : ℝ) ^ n * ((4 * b - 3) - (4 * a - 3)) := by
          rw [pow_succ] at hlen; linarith
        obtain ⟨⟨δ, hδ, hI⟩, hLA⟩ := ih (4 * a - 3) (4 * b - 3) hgap' hlen'
        constructor
        · refine ⟨δ / 4, by linarith, ?_⟩
          intro x hx
          have h1 : 4 * x - 3 ∈ Set.Icc (4 * b - 3) (4 * b - 3 + δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hmem := mem_S_L_of_map3 (hI h1)
          convert hmem using 1; ring
        · intro ε hε
          let ε' := min (4 * ε) (4 * a - 4)
          have hε' : 0 < ε' := lt_min (by linarith) (by linarith)
          obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := hLA ε' hε'
          have hε'_le1 : ε' ≤ 4 * a - 4 := min_le_right _ _
          have hε'_le4 : ε' ≤ 4 * ε := min_le_left _ _
          constructor
          · refine ⟨(3 + u) / 4, (3 + v) / 4, by linarith, by linarith, by linarith, ?_⟩
            refine ⟨by linarith, mem_S_L_of_map3 hguv.2.1, mem_S_L_of_map3 hguv.2.2.1, ?_⟩
            rw [Set.eq_empty_iff_forall_notMem]
            rintro x ⟨⟨hx1, hx2⟩, hxS⟩
            have h4x : 4 * x - 3 ∈ S_L := (mem_S_L_iff_map3 (by linarith) (by linarith [hgap.1])).mp hxS
            have hbot : 4 * x - 3 ∈ Set.Ioo u v ∩ S_L := ⟨⟨by linarith, by linarith⟩, h4x⟩
            rw [hguv.2.2.2] at hbot; exact hbot
          · refine ⟨(3 + u') / 4, (3 + v') / 4, by linarith, by linarith, by linarith, ?_⟩
            intro x hx
            have hmem := mem_S_L_of_map3 (hiuv (show 4 * x - 3 ∈ Set.Icc u' v' from ⟨by linarith [hx.1], by linarith [hx.2]⟩))
            convert hmem using 1; ring
      · -- Scale via `x ↦ 4*x - 6` on `[3/2, 2]`.
        have hgap' : IsBoundedGap S_L (4 * a - 6) (4 * b - 6) := by
          refine ⟨by linarith [hgap.1], (mem_S_L_iff_map6 ha32 (by linarith [hgap.1])).mp hgap.2.1,
            (mem_S_L_iff_map6 (by linarith [hgap.1]) hb2).mp hgap.2.2.1, ?_⟩
          rw [Set.eq_empty_iff_forall_notMem]
          rintro y ⟨⟨hy1, hy2⟩, hyS⟩
          have hbot : (6 + y) / 4 ∈ Set.Ioo a b ∩ S_L :=
            ⟨⟨by linarith, by linarith⟩, mem_S_L_of_map6 hyS⟩
          rw [hgap.2.2.2] at hbot; exact hbot
        have hlen' : 2 < (4 : ℝ) ^ n * ((4 * b - 6) - (4 * a - 6)) := by
          rw [pow_succ] at hlen; linarith
        obtain ⟨⟨δ, hδ, hI⟩, hLA⟩ := ih (4 * a - 6) (4 * b - 6) hgap' hlen'
        constructor
        · refine ⟨δ / 4, by linarith, ?_⟩
          intro x hx
          have hmem := mem_S_L_of_map6 (hI (show 4 * x - 6 ∈ Set.Icc (4 * b - 6) (4 * b - 6 + δ) from ⟨by linarith [hx.1], by linarith [hx.2]⟩))
          convert hmem using 1; ring
        · intro ε hε
          have h4a_gt1 : 1 < 4 * a - 6 := S_L_gap_gt_one hgap'
          let ε' := min (4 * ε) (4 * a - 6)
          have hε' : 0 < ε' := lt_min (by linarith) (by linarith)
          obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := hLA ε' hε'
          have hε'_le1 : ε' ≤ 4 * a - 6 := min_le_right _ _
          have hε'_le4 : ε' ≤ 4 * ε := min_le_left _ _
          constructor
          · refine ⟨(6 + u) / 4, (6 + v) / 4, by linarith, by linarith, by linarith, ?_⟩
            refine ⟨by linarith, mem_S_L_of_map6 hguv.2.1, mem_S_L_of_map6 hguv.2.2.1, ?_⟩
            rw [Set.eq_empty_iff_forall_notMem]
            rintro x ⟨⟨hx1, hx2⟩, hxS⟩
            have h4x : 4 * x - 6 ∈ S_L := (mem_S_L_iff_map6 (by linarith) (by linarith [hgap.1])).mp hxS
            have hbot : 4 * x - 6 ∈ Set.Ioo u v ∩ S_L := ⟨⟨by linarith, by linarith⟩, h4x⟩
            rw [hguv.2.2.2] at hbot; exact hbot
          · refine ⟨(6 + u') / 4, (6 + v') / 4, by linarith, by linarith, by linarith, ?_⟩
            intro x hx
            have hmem := mem_S_L_of_map6 (hiuv (show 4 * x - 6 ∈ Set.Icc u' v' from ⟨by linarith [hx.1], by linarith [hx.2]⟩))
            convert hmem using 1; ring

/-- Exact R-Cantorval digit set `D_R = {0, 3, 4, 5, 6}` in base `4`, realizing `2 - S_L`. -/
def D_R : Set ℝ := {0, 3, 4, 5, 6}
def K_R : ℕ → Set ℝ := K_digits 4 D_R
def S_R : Set ℝ := CompactAch K_R

lemma S_R_eq_reflect_S_L : S_R = (fun x => 2 - x) '' S_L := by
  ext s
  constructor
  · rintro ⟨x, hx, hsum⟩
    refine ⟨2 - s, ?_, by ring⟩
    refine ⟨fun n => 6 * (1 / 4 : ℝ) ^ (n + 1) - x n, fun n => ?_, M_L_hasSum.sub hsum⟩
    obtain ⟨d, hd, hdx⟩ := hx n
    refine ⟨6 - d, ?_, ?_⟩
    · simp only [D_R, D_L, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · dsimp only at hdx ⊢; rw [← hdx]; ring
  · rintro ⟨t, ⟨x, hx, hsum⟩, rfl⟩
    refine ⟨fun n => 6 * (1 / 4 : ℝ) ^ (n + 1) - x n, fun n => ?_, M_L_hasSum.sub hsum⟩
    obtain ⟨d, hd, hdx⟩ := hx n
    refine ⟨6 - d, ?_, ?_⟩
    · simp only [D_L, D_R, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · dsimp only at hdx ⊢; rw [← hdx]; ring

/-- **Theorem 3(b) (Q3): `S_R` is an exact R-Cantorval** generated by the finite sets
`K_R n = {0, 3, 4, 5, 6} · 4^{-(n+1)}`. -/
theorem rCantorval_exists : IsRCantorval S_R := by
  rcases lCantorval_exists with ⟨hcomp, ⟨x0, hx0⟩, hperf, ⟨a0, b0, hgap0⟩, hL⟩
  have hmem_iff : ∀ y, y ∈ S_R ↔ 2 - y ∈ S_L := by
    intro y
    rw [S_R_eq_reflect_S_L]
    constructor
    · rintro ⟨t, ht, rfl⟩; simpa using ht
    · intro h; exact ⟨2 - y, h, by ring⟩
  have hgap_iff : ∀ a b, IsBoundedGap S_R a b ↔ IsBoundedGap S_L (2 - b) (2 - a) := by
    intro a b
    constructor <;> rintro ⟨hab, ha, hb, hdisj⟩
    · refine ⟨by linarith, (hmem_iff b).mp hb, (hmem_iff a).mp ha, ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hx1, hx2⟩, hxL⟩
      have hbot : 2 - x ∈ Set.Ioo a b ∩ S_R := ⟨⟨by linarith, by linarith⟩, (hmem_iff _).mpr (by simpa using hxL)⟩
      rw [hdisj] at hbot; exact hbot
    · refine ⟨by linarith, (hmem_iff a).mpr hb, (hmem_iff b).mpr ha, ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hx1, hx2⟩, hxR⟩
      have hbot : 2 - x ∈ Set.Ioo (2 - b) (2 - a) ∩ S_L := ⟨⟨by linarith, by linarith⟩, (hmem_iff _).mp hxR⟩
      rw [hdisj] at hbot; exact hbot
  refine ⟨?_, ⟨2 - x0, (hmem_iff _).mpr (by simpa using hx0)⟩, ?_, ⟨2 - b0, 2 - a0, ?_⟩, ?_⟩
  · rw [S_R_eq_reflect_S_L]
    exact hcomp.image (continuous_const.sub continuous_id)
  · intro s hs ε hε
    obtain ⟨t, ht, hne, hdist⟩ := hperf (2 - s) ((hmem_iff s).mp hs) ε hε
    refine ⟨2 - t, (hmem_iff _).mpr (by simpa using ht), by intro heq; exact hne (by linarith), ?_⟩
    have : |(2 - t) - s| = |t - (2 - s)| := by rw [← abs_neg]; congr 1; ring
    rw [this]; exact hdist
  · rw [hgap_iff]; simpa using hgap0
  · intro a b hgap
    obtain ⟨⟨δ, hδ, hI⟩, hLA⟩ := hL (2 - b) (2 - a) ((hgap_iff a b).mp hgap)
    constructor
    · refine ⟨δ, hδ, fun y hy => (hmem_iff y).mpr (hI ⟨by linarith [hy.2], by linarith [hy.1]⟩)⟩
    · intro ε hε
      obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := hLA ε hε
      refine ⟨⟨2 - v, 2 - u, by linarith, by linarith, by linarith, ?_⟩,
              ⟨2 - v', 2 - u', by linarith, by linarith, by linarith, ?_⟩⟩
      · rw [hgap_iff]; simpa using hguv
      · intro y hy; exact (hmem_iff y).mpr (hiuv ⟨by linarith [hy.2], by linarith [hy.1]⟩)

/-- Exact symmetric M-Cantorval digit set `D_M = {0, 3, 4, 5, 6, 7, 10}` in base `5`. -/
def D_M : Set ℝ := {0, 3, 4, 5, 6, 7, 10}
def K_M : ℕ → Set ℝ := K_digits 5 D_M
def S_M : Set ℝ := CompactAch K_M

lemma K_M_isCompact (n : ℕ) : IsCompact (K_M n) := by
  have hfin : D_M.Finite := by simp [D_M]
  exact (hfin.image _).isCompact

lemma K_M_bounds (n : ℕ) : ∀ x ∈ K_M n, 0 ≤ x ∧ x ≤ 10 * (1 / 5 : ℝ) ^ (n + 1) := by
  rintro x ⟨d, hd, rfl⟩
  simp only [D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ (n + 1) := by positivity
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> nlinarith

lemma M_M_hasSum : HasSum (fun n : ℕ => 10 * (1 / 5 : ℝ) ^ (n + 1)) (5 / 2) := by
  have h := (geom_base_hasSum (by norm_num : (1 : ℝ) < 5)).mul_left 10
  convert h using 1; norm_num

lemma S_M_subset_Icc : S_M ⊆ Set.Icc (0 : ℝ) (5 / 2) := by
  intro s hs
  have h := mem_compactAch_bounds K_M_bounds M_M_hasSum.summable hs
  rw [M_M_hasSum.tsum_eq] at h
  exact h

lemma zero_mem_S_M : (0 : ℝ) ∈ S_M :=
  zero_mem_compactAch (fun n => ⟨0, by simp [D_M], by simp⟩)

lemma top_mem_S_M : (5 / 2 : ℝ) ∈ S_M := by
  have h := max_mem_compactAch (K := K_M) (fun n => ⟨10, by simp [D_M], rfl⟩) M_M_hasSum.summable
  rw [M_M_hasSum.tsum_eq] at h
  exact h

lemma S_M_self_sim : S_M = { s | ∃ d ∈ D_M, ∃ y ∈ S_M, s = (d + y) / 5 } :=
  digits_self_similar (by norm_num : (1 : ℝ) < 5) D_M

lemma S_M_symm {x : ℝ} (hx : x ∈ S_M) : (5 / 2 : ℝ) - x ∈ S_M := by
  obtain ⟨seq, hseq, hsum⟩ := hx
  refine ⟨fun n => 10 * (1 / 5 : ℝ) ^ (n + 1) - seq n, fun n => ?_, M_M_hasSum.sub hsum⟩
  obtain ⟨d, hd, hdn⟩ := hseq n
  refine ⟨10 - d, ?_, ?_⟩
  · simp only [D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · dsimp only at hdn ⊢; rw [← hdn]; ring

lemma mem_S_M_of_digit {d : ℝ} (hd : d ∈ D_M) {y : ℝ} (hy : y ∈ S_M) : (d + y) / 5 ∈ S_M := by
  rw [S_M_self_sim]; exact ⟨d, hd, y, hy, rfl⟩

/-- Core interval `[3/4, 7/4] ⊆ S_M` via `{3, 4, 5, 6, 7} = 3 + {0, 1, 2, 3, 4}` in base 5. -/
lemma core_subset_S_M : Set.Icc (3 / 4 : ℝ) (7 / 4) ⊆ S_M := by
  let D0 : Set ℝ := {0, 1, 2, 3, 4}
  let K0 : ℕ → Set ℝ := K_digits 5 D0
  let M0 : ℕ → ℝ := fun n => 4 * (1 / 5 : ℝ) ^ (n + 1)
  have hM0 : HasSum M0 1 := by
    have h := (geom_base_hasSum (by norm_num : (1 : ℝ) < 5)).mul_left 4
    convert h using 1; norm_num
  have hM0_tail : ∀ n, ∑' j, M0 (n + 1 + j) = (1 / 5 : ℝ) ^ (n + 1) := by
    intro n
    have h := (geom_base_hasSum (by norm_num : (1 : ℝ) < 5)).mul_left (4 * (1 / 5 : ℝ) ^ (n + 1))
    have heq : (fun j => M0 (n + 1 + j)) = fun j => 4 * (1 / 5 : ℝ) ^ (n + 1) * (1 / 5 : ℝ) ^ (j + 1) := by
      ext j; simp only [M0]; rw [show n + 1 + j + 1 = (n + 1) + (j + 1) by omega, pow_add]; ring
    rw [heq, h.tsum_eq]; ring
  have hK0_eq : CompactAch K0 = Set.Icc 0 1 := by
    rw [← hM0.tsum_eq]
    refine generalized_kakeya_interval (fun n => ⟨4, by simp [D0], rfl⟩) ?_ hM0.summable ?_
    · rintro n x ⟨d, hd, rfl⟩
      simp only [D0, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ (n + 1) := by positivity
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> constructor <;> nlinarith
    · intro n t ht
      rw [hM0_tail n]
      let p := (1 / 5 : ℝ) ^ (n + 1)
      have hp : 0 < p := by positivity
      by_cases h1 : t < p
      · exact ⟨0 * p, ⟨0, by simp [D0], rfl⟩, by linarith [ht.1], by linarith⟩
      · by_cases h2 : t < 2 * p
        · exact ⟨1 * p, ⟨1, by simp [D0], rfl⟩, by linarith, by linarith⟩
        · by_cases h3 : t < 3 * p
          · exact ⟨2 * p, ⟨2, by simp [D0], rfl⟩, by linarith, by linarith⟩
          · by_cases h4 : t < 4 * p
            · exact ⟨3 * p, ⟨3, by simp [D0], rfl⟩, by linarith, by linarith⟩
            · exact ⟨4 * p, ⟨4, by simp [D0], rfl⟩, by linarith, by linarith [ht.2]⟩
  have h3_sum : HasSum (fun n : ℕ => 3 * (1 / 5 : ℝ) ^ (n + 1)) (3 / 4) := by
    have h := (geom_base_hasSum (by norm_num : (1 : ℝ) < 5)).mul_left 3
    convert h using 1; norm_num
  intro s hs
  have hs0 : s - 3 / 4 ∈ CompactAch K0 := by rw [hK0_eq]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨x, hx, hsum⟩ := hs0
  refine ⟨fun n => 3 * (1 / 5 : ℝ) ^ (n + 1) + x n, fun n => ?_, ?_⟩
  · obtain ⟨d, hd, hdx⟩ := hx n
    refine ⟨3 + d, ?_, ?_⟩
    · simp only [D0, D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · dsimp only at hdx ⊢; rw [← hdx]; ring
  · convert h3_sum.add hsum using 1; ring

lemma mem_S_M_iff_0 {x : ℝ} (hx1 : 0 ≤ x) (hx2 : x ≤ 1 / 2) : x ∈ S_M ↔ 5 * x ∈ S_M := by
  constructor
  · intro hx
    rw [S_M_self_sim] at hx
    obtain ⟨d, hd, y, hy, hxy⟩ := hx
    have hyb := S_M_subset_Icc hy
    simp only [D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : y = 5 * x := by linarith
      rwa [← this]
    all_goals linarith [hyb.1, hyb.2]
  · intro h
    have := mem_S_M_of_digit (by simp [D_M] : (0 : ℝ) ∈ D_M) h
    convert this using 1; ring

lemma mem_S_M_iff_3 {x : ℝ} (hx1 : 3 / 5 ≤ x) (hx2 : x < 3 / 4) : x ∈ S_M ↔ 5 * x - 3 ∈ S_M := by
  constructor
  · intro hx
    rw [S_M_self_sim] at hx
    obtain ⟨d, hd, y, hy, hxy⟩ := hx
    have hyb := S_M_subset_Icc hy
    simp only [D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith [hyb.2]
    · have : y = 5 * x - 3 := by linarith
      rwa [← this]
    all_goals linarith [hyb.1, hyb.2]
  · intro h
    have := mem_S_M_of_digit (by simp [D_M] : (3 : ℝ) ∈ D_M) h
    convert this using 1; ring

lemma mem_S_M_iff_7 {x : ℝ} (hx1 : 7 / 4 < x) (hx2 : x ≤ 19 / 10) : x ∈ S_M ↔ 5 * x - 7 ∈ S_M := by
  constructor
  · intro hx
    rw [S_M_self_sim] at hx
    obtain ⟨d, hd, y, hy, hxy⟩ := hx
    have hyb := S_M_subset_Icc hy
    simp only [D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · have : y = 5 * x - 7 := by linarith
      rwa [← this]
    · linarith [hyb.1]
  · intro h
    have := mem_S_M_of_digit (by simp [D_M] : (7 : ℝ) ∈ D_M) h
    convert this using 1; ring

lemma mem_S_M_iff_10 {x : ℝ} (hx1 : 2 ≤ x) (hx2 : x ≤ 5 / 2) : x ∈ S_M ↔ 5 * x - 10 ∈ S_M := by
  constructor
  · intro hx
    rw [S_M_self_sim] at hx
    obtain ⟨d, hd, y, hy, hxy⟩ := hx
    have hyb := S_M_subset_Icc hy
    simp only [D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · linarith [hyb.2]
    · have : y = 5 * x - 10 := by linarith
      rwa [← this]
  · intro h
    have := mem_S_M_of_digit (by simp [D_M] : (10 : ℝ) ∈ D_M) h
    convert this using 1; ring

lemma S_M_left_gap : IsBoundedGap S_M (1 / 2) (3 / 5) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have := mem_S_M_of_digit (by simp [D_M] : (0 : ℝ) ∈ D_M) top_mem_S_M; norm_num at this; exact this
  · have := mem_S_M_of_digit (by simp [D_M] : (3 : ℝ) ∈ D_M) zero_mem_S_M; norm_num at this; exact this
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx1, hx2⟩, hxS⟩
    rw [S_M_self_sim] at hxS
    obtain ⟨d, hd, y, hy, hxy⟩ := hxS
    have hyb := S_M_subset_Icc hy
    simp only [D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [hyb.1, hyb.2]

lemma S_M_right_gap : IsBoundedGap S_M (19 / 10) 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have := mem_S_M_of_digit (by simp [D_M] : (7 : ℝ) ∈ D_M) top_mem_S_M; norm_num at this; exact this
  · have := mem_S_M_of_digit (by simp [D_M] : (10 : ℝ) ∈ D_M) zero_mem_S_M; norm_num at this; exact this
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx1, hx2⟩, hxS⟩
    rw [S_M_self_sim] at hxS
    obtain ⟨d, hd, y, hy, hxy⟩ := hxS
    have hyb := S_M_subset_Icc hy
    simp only [D_M, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [hyb.1, hyb.2]

lemma S_M_right_accum_zero : RightAccumulated S_M 0 := by
  have hgap_iter : ∀ k : ℕ, IsBoundedGap S_M ((1 / 2 : ℝ) * (1 / 5 : ℝ) ^ k)
      ((3 / 5 : ℝ) * (1 / 5 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simpa using S_M_left_gap
    | succ k ih =>
      rcases ih with ⟨hlt, hu, hv, hdisj⟩
      have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ k := by positivity
      have hpow_le : (1 / 5 : ℝ) ^ (k + 1) ≤ 1 / 5 := by
        rw [pow_succ']; have : (1 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
      refine ⟨by rw [pow_succ]; nlinarith, ?_, ?_, ?_⟩
      · have := mem_S_M_of_digit (by simp [D_M] : (0 : ℝ) ∈ D_M) hu
        convert this using 1; rw [pow_succ]; ring
      · have := mem_S_M_of_digit (by simp [D_M] : (0 : ℝ) ∈ D_M) hv
        convert this using 1; rw [pow_succ]; ring
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨hx1, hx2⟩, hxS⟩
        have h5x : 5 * x ∈ S_M := (mem_S_M_iff_0 (by
          have : (0 : ℝ) < (1 / 5 : ℝ) ^ (k + 1) := by positivity
          linarith [hx1]) (by linarith)).mp hxS
        have hbot : 5 * x ∈ Set.Ioo ((1 / 2 : ℝ) * (1 / 5 : ℝ) ^ k) ((3 / 5 : ℝ) * (1 / 5 : ℝ) ^ k) ∩ S_M :=
          ⟨⟨by rw [pow_succ] at hx1; linarith, by rw [pow_succ] at hx2; linarith⟩, h5x⟩
        rw [hdisj] at hbot; exact hbot
  have hint_iter : ∀ k : ℕ, Set.Icc ((3 / 4 : ℝ) * (1 / 5 : ℝ) ^ k)
      ((7 / 4 : ℝ) * (1 / 5 : ℝ) ^ k) ⊆ S_M := by
    intro k
    induction k with
    | zero => simpa using core_subset_S_M
    | succ k ih =>
      intro x hx
      have hpow_le : (1 / 5 : ℝ) ^ (k + 1) ≤ 1 / 5 := by
        rw [pow_succ']; have : (1 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
      rw [mem_S_M_iff_0 (by linarith [hx.1, show (0 : ℝ) < (1 / 5 : ℝ) ^ (k + 1) by positivity]) (by linarith [hx.2])]
      exact ih ⟨by rw [pow_succ] at hx; linarith [hx.1], by rw [pow_succ] at hx; linarith [hx.2]⟩
  intro ε hε
  have htend : Tendsto (fun k : ℕ => (1 / 5 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨k, hk⟩ := htend (ε / 2) (by linarith)
  have hpk : (1 / 5 : ℝ) ^ k < ε / 2 := by
    have h1 := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1; exact h1
  have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ k := by positivity
  exact ⟨⟨_, _, by linarith, by linarith, by linarith, hgap_iter k⟩,
         ⟨_, _, by linarith, by linarith, by linarith, hint_iter k⟩⟩

lemma S_M_left_accum_top : LeftAccumulated S_M (5 / 2) := by
  intro ε hε
  obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := S_M_right_accum_zero ε hε
  refine ⟨⟨5 / 2 - v, 5 / 2 - u, by linarith, by linarith, by linarith, ?_⟩,
          ⟨5 / 2 - v', 5 / 2 - u', by linarith, by linarith, by linarith, ?_⟩⟩
  · refine ⟨by linarith, S_M_symm hguv.2.2.1, S_M_symm hguv.2.1, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx1, hx2⟩, hxS⟩
    have hbot : 5 / 2 - x ∈ Set.Ioo u v ∩ S_M := ⟨⟨by linarith, by linarith⟩, S_M_symm hxS⟩
    rw [hguv.2.2.2] at hbot; exact hbot
  · intro x hx
    have := S_M_symm (hiuv (show 5 / 2 - x ∈ Set.Icc u' v' from ⟨by linarith [hx.2], by linarith [hx.1]⟩))
    convert this using 1; ring

lemma S_M_gap_outside_core {a b : ℝ} (hgap : IsBoundedGap S_M a b) : b < 3 / 4 ∨ 7 / 4 < a := by
  by_contra h
  push_neg at h
  rcases h with ⟨hb, ha⟩
  by_cases hlt1 : a < 3 / 4 ∧ 3 / 4 < b
  · have hbot : (3 / 4 : ℝ) ∈ Set.Ioo a b ∩ S_M := ⟨hlt1, core_subset_S_M ⟨le_rfl, by norm_num⟩⟩
    rw [hgap.2.2.2] at hbot; exact hbot
  · by_cases hlt2 : a < 7 / 4 ∧ 7 / 4 < b
    · have hbot : (7 / 4 : ℝ) ∈ Set.Ioo a b ∩ S_M := ⟨hlt2, core_subset_S_M ⟨by norm_num, le_rfl⟩⟩
      rw [hgap.2.2.2] at hbot; exact hbot
    · by_cases hin : 3 / 4 ≤ a ∧ b ≤ 7 / 4
      · have hbot : (a + b) / 2 ∈ Set.Ioo a b ∩ S_M :=
          ⟨⟨by linarith [hgap.1], by linarith [hgap.1]⟩, core_subset_S_M ⟨by linarith [hgap.1], by linarith [hgap.1]⟩⟩
        rw [hgap.2.2.2] at hbot; exact hbot
      · -- Only remaining boundary cases: `b = 3/4` or `a = 7/4`!
        have hb34_or_ha74 : b = 3 / 4 ∨ a = 7 / 4 := by
          by_cases h1 : b = 3 / 4
          · exact Or.inl h1
          · by_cases h2 : a = 7 / 4
            · exact Or.inr h2
            · exfalso
              have hb' : 3 / 4 < b := lt_of_le_of_ne hb (Ne.symm h1)
              have ha' : a < 7 / 4 := lt_of_le_of_ne ha h2
              by_cases ha34 : a < 3 / 4
              · exact hlt1 ⟨ha34, hb'⟩
              · by_cases hb74 : 7 / 4 < b
                · exact hlt2 ⟨ha', hb74⟩
                · exact hin ⟨not_lt.mp ha34, not_lt.mp hb74⟩
        -- Points `(3/4) - (3/4)*(1/5)^k` lie in `S_M` and approach `3/4` from the left!
        have hleft34 : ∀ k : ℕ, (3 / 4 : ℝ) - (3 / 4 : ℝ) * (1 / 5 : ℝ) ^ k ∈ S_M := by
          intro k
          induction k with
          | zero => simpa using zero_mem_S_M
          | succ k ih =>
            have := mem_S_M_of_digit (by simp [D_M] : (3 : ℝ) ∈ D_M) ih
            convert this using 1; rw [pow_succ]; ring
        have htend : Tendsto (fun k : ℕ => (1 / 5 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        rw [Metric.tendsto_atTop] at htend
        rcases hb34_or_ha74 with hb34 | ha74
        · obtain ⟨k, hk⟩ := htend (3 / 4 - a) (by linarith [hgap.1, hb34])
          have hpk : (1 / 5 : ℝ) ^ k < 3 / 4 - a := by
            have h1 := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1; exact h1
          have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ k := by positivity
          have hbot : (3 / 4 : ℝ) - (3 / 4 : ℝ) * (1 / 5 : ℝ) ^ k ∈ Set.Ioo a b ∩ S_M :=
            ⟨⟨by linarith, by linarith⟩, hleft34 k⟩
          rw [hgap.2.2.2] at hbot; exact hbot
        · obtain ⟨k, hk⟩ := htend (b - 7 / 4) (by linarith [hgap.1, ha74])
          have hpk : (1 / 5 : ℝ) ^ k < b - 7 / 4 := by
            have h1 := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1; exact h1
          have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ k := by positivity
          have hmem : (7 / 4 : ℝ) + (3 / 4 : ℝ) * (1 / 5 : ℝ) ^ k ∈ S_M := by
            have := S_M_symm (hleft34 k); convert this using 1; ring
          have hbot : (7 / 4 : ℝ) + (3 / 4 : ℝ) * (1 / 5 : ℝ) ^ k ∈ Set.Ioo a b ∩ S_M :=
            ⟨⟨by linarith, by linarith⟩, hmem⟩
          rw [hgap.2.2.2] at hbot; exact hbot

/-- **Theorem 3(c) (Q3): `S_M` is an exact M-Cantorval** generated by the finite sets
`K_M n = {0, 3, 4, 5, 6, 7, 10} · 5^{-(n+1)}`. -/
theorem mCantorval_exists : IsMCantorval S_M := by
  refine ⟨compactAch_isCompact K_M_isCompact K_M_bounds M_M_hasSum.summable,
    ⟨0, zero_mem_S_M⟩,
    compactAch_isPerfect (fun n => ⟨0, by simp [D_M], by simp⟩)
      (fun n => ⟨10, by simp [D_M], rfl⟩) (fun n => by positivity) K_M_bounds M_M_hasSum.summable,
    ⟨1 / 2, 3 / 5, S_M_left_gap⟩, ?_⟩
  -- Helper: affine pull-back of `LeftAccumulated` and `RightAccumulated` on isolated branches.
  have hL_pull : ∀ (d lo hi : ℝ), d ∈ D_M →
      (∀ x, lo < x → x ≤ hi → (x ∈ S_M ↔ 5 * x - d ∈ S_M)) →
      ∀ a, lo < a → a ≤ hi → LeftAccumulated S_M (5 * a - d) → LeftAccumulated S_M a := by
    intro d lo hi hd hiff a halo hahi hLA ε hε
    let ε' := min (5 * ε) (5 * a - 5 * lo)
    have hε' : 0 < ε' := lt_min (by linarith) (by linarith)
    obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := hLA ε' hε'
    have h1 : ε' ≤ 5 * ε := min_le_left _ _
    have h2 : ε' ≤ 5 * a - 5 * lo := min_le_right _ _
    refine ⟨⟨(d + u) / 5, (d + v) / 5, by linarith, by linarith, by linarith, ?_⟩,
            ⟨(d + u') / 5, (d + v') / 5, by linarith, by linarith, by linarith, ?_⟩⟩
    · refine ⟨by linarith, mem_S_M_of_digit hd hguv.2.1, mem_S_M_of_digit hd hguv.2.2.1, ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hx1, hx2⟩, hxS⟩
      have h5x := (hiff x (by linarith) (by linarith)).mp hxS
      have hbot : 5 * x - d ∈ Set.Ioo u v ∩ S_M := ⟨⟨by linarith, by linarith⟩, h5x⟩
      rw [hguv.2.2.2] at hbot; exact hbot
    · intro x hx
      have := mem_S_M_of_digit hd (hiuv (show 5 * x - d ∈ Set.Icc u' v' from ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      convert this using 1; ring
  have hR_pull : ∀ (d lo hi : ℝ), d ∈ D_M →
      (∀ x, lo ≤ x → x < hi → (x ∈ S_M ↔ 5 * x - d ∈ S_M)) →
      ∀ b, lo ≤ b → b < hi → RightAccumulated S_M (5 * b - d) → RightAccumulated S_M b := by
    intro d lo hi hd hiff b hblo hbhi hRA ε hε
    let ε' := min (5 * ε) (5 * hi - 5 * b)
    have hε' : 0 < ε' := lt_min (by linarith) (by linarith)
    obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := hRA ε' hε'
    have h1 : ε' ≤ 5 * ε := min_le_left _ _
    have h2 : ε' ≤ 5 * hi - 5 * b := min_le_right _ _
    refine ⟨⟨(d + u) / 5, (d + v) / 5, by linarith, by linarith, by linarith, ?_⟩,
            ⟨(d + u') / 5, (d + v') / 5, by linarith, by linarith, by linarith, ?_⟩⟩
    · refine ⟨by linarith, mem_S_M_of_digit hd hguv.2.1, mem_S_M_of_digit hd hguv.2.2.1, ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hx1, hx2⟩, hxS⟩
      have h5x := (hiff x (by linarith) (by linarith)).mp hxS
      have hbot : 5 * x - d ∈ Set.Ioo u v ∩ S_M := ⟨⟨by linarith, by linarith⟩, h5x⟩
      rw [hguv.2.2.2] at hbot; exact hbot
    · intro x hx
      have := mem_S_M_of_digit hd (hiuv (show 5 * x - d ∈ Set.Icc u' v' from ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      convert this using 1; ring
  suffices h : ∀ n : ℕ, ∀ a b, IsBoundedGap S_M a b → 5 / 2 < (5 : ℝ) ^ n * (b - a) →
      LeftAccumulated S_M a ∧ RightAccumulated S_M b by
    intro a b hgap
    have hba : 0 < b - a := sub_pos.mpr hgap.1
    have htend : Tendsto (fun n : ℕ => (5 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨n, hn⟩ := htend (3 / (b - a))
    refine h n a b hgap ?_
    have := (div_le_iff₀ hba).mp (hn n le_rfl)
    linarith
  intro n
  induction n with
  | zero =>
    intro a b hgap hlen
    have ha := S_M_subset_Icc hgap.2.1
    have hb := S_M_subset_Icc hgap.2.2.1
    simp at hlen; linarith [ha.1, hb.2]
  | succ n ih =>
    have hLA12 : LeftAccumulated S_M (1 / 2) :=
      hL_pull 0 0 (1 / 2) (by simp [D_M]) (fun x h1 h2 => by simpa using mem_S_M_iff_0 (le_of_lt h1) h2)
        (1 / 2) (by norm_num) le_rfl (by convert S_M_left_accum_top using 1; norm_num)
    have hRA35 : RightAccumulated S_M (3 / 5) :=
      hR_pull 3 (3 / 5) (3 / 4) (by simp [D_M]) (fun x h1 h2 => mem_S_M_iff_3 h1 h2)
        (3 / 5) le_rfl (by norm_num) (by convert S_M_right_accum_zero using 1; norm_num)
    have hleft_side : ∀ a b, IsBoundedGap S_M a b → 5 / 2 < (5 : ℝ) ^ (n + 1) * (b - a) →
        b < 3 / 4 → LeftAccumulated S_M a ∧ RightAccumulated S_M b := by
      intro a b hgap hlen hb34
      have ha0 := (S_M_subset_Icc hgap.2.1).1
      by_cases hmid : a < 3 / 5 ∧ 1 / 2 < b
      · have ha12 : a = 1 / 2 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hbot : (1 / 2 : ℝ) ∈ Set.Ioo a b ∩ S_M := ⟨⟨hlt, hmid.2⟩, S_M_left_gap.2.1⟩
            rw [hgap.2.2.2] at hbot; exact hbot
          · have hbot : a ∈ Set.Ioo (1 / 2) (3 / 5) ∩ S_M := ⟨⟨hgt, hmid.1⟩, hgap.2.1⟩
            rw [S_M_left_gap.2.2.2] at hbot; exact hbot
        have hb35 : b = 3 / 5 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hbot : b ∈ Set.Ioo (1 / 2) (3 / 5) ∩ S_M := ⟨⟨hmid.2, hlt⟩, hgap.2.2.1⟩
            rw [S_M_left_gap.2.2.2] at hbot; exact hbot
          · have hbot : (3 / 5 : ℝ) ∈ Set.Ioo a b ∩ S_M := ⟨⟨hmid.1, hgt⟩, S_M_left_gap.2.2.1⟩
            rw [hgap.2.2.2] at hbot; exact hbot
        subst ha12; subst hb35
        exact ⟨hLA12, hRA35⟩
      · have hcases : b ≤ 1 / 2 ∨ 3 / 5 ≤ a := by
          by_contra hc; push Not at hc; exact hmid ⟨hc.2, hc.1⟩
        rcases hcases with hb12 | ha35
        · have hgap' : IsBoundedGap S_M (5 * a) (5 * b) := by
            refine ⟨by linarith [hgap.1], (mem_S_M_iff_0 ha0 (by linarith [hgap.1])).mp hgap.2.1,
              (mem_S_M_iff_0 (by linarith [hgap.1]) hb12).mp hgap.2.2.1, ?_⟩
            rw [Set.eq_empty_iff_forall_notMem]
            rintro y ⟨⟨hy1, hy2⟩, hyS⟩
            have hbot : y / 5 ∈ Set.Ioo a b ∩ S_M := ⟨⟨by linarith, by linarith⟩, by
              have := mem_S_M_of_digit (by simp [D_M] : (0 : ℝ) ∈ D_M) hyS; simpa using this⟩
            rw [hgap.2.2.2] at hbot; exact hbot
          have hlen' : 5 / 2 < (5 : ℝ) ^ n * (5 * b - 5 * a) := by rw [pow_succ] at hlen; linarith
          obtain ⟨hLA, hRA⟩ := ih (5 * a) (5 * b) hgap' hlen'
          have ha_pos : 0 < a := by
            by_contra h0; push Not at h0
            have haeq : a = 0 := le_antisymm h0 ha0
            subst haeq
            obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, _⟩ := S_M_right_accum_zero b hgap.1
            have hbot : u ∈ Set.Ioo 0 b ∩ S_M := ⟨⟨hu1, by linarith⟩, hguv.2.1⟩
            rw [hgap.2.2.2] at hbot; exact hbot
          have hb_lt12 : b < 1 / 2 := by
            by_contra hge; push Not at hge
            have hbeq : b = 1 / 2 := le_antisymm hb12 hge
            obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, _⟩ := hLA12 (1 / 2 - a) (by linarith [hgap.1, hbeq])
            have hbot : v ∈ Set.Ioo a b ∩ S_M := ⟨⟨by linarith, by linarith⟩, hguv.2.2.1⟩
            rw [hgap.2.2.2] at hbot; exact hbot
          exact ⟨hL_pull 0 0 (1 / 2) (by simp [D_M]) (fun x h1 h2 => by simpa using mem_S_M_iff_0 (le_of_lt h1) h2) a ha_pos (by linarith [hgap.1]) (by simpa using hLA),
                 hR_pull 0 0 (1 / 2) (by simp [D_M]) (fun x h1 h2 => by simpa using mem_S_M_iff_0 h1 (le_of_lt h2)) b (by linarith [hgap.1]) hb_lt12 (by simpa using hRA)⟩
        · have hgap' : IsBoundedGap S_M (5 * a - 3) (5 * b - 3) := by
            refine ⟨by linarith [hgap.1], (mem_S_M_iff_3 ha35 (by linarith [hgap.1])).mp hgap.2.1,
              (mem_S_M_iff_3 (by linarith [hgap.1]) hb34).mp hgap.2.2.1, ?_⟩
            rw [Set.eq_empty_iff_forall_notMem]
            rintro y ⟨⟨hy1, hy2⟩, hyS⟩
            have hbot : (3 + y) / 5 ∈ Set.Ioo a b ∩ S_M :=
              ⟨⟨by linarith, by linarith⟩, mem_S_M_of_digit (by simp [D_M] : (3 : ℝ) ∈ D_M) hyS⟩
            rw [hgap.2.2.2] at hbot; exact hbot
          have hlen' : 5 / 2 < (5 : ℝ) ^ n * ((5 * b - 3) - (5 * a - 3)) := by rw [pow_succ] at hlen; linarith
          obtain ⟨hLA, hRA⟩ := ih (5 * a - 3) (5 * b - 3) hgap' hlen'
          have ha_gt : 3 / 5 < a := by
            by_contra h0; push Not at h0
            have haeq : a = 3 / 5 := le_antisymm h0 ha35
            subst haeq
            obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, _⟩ := hRA35 (b - 3 / 5) (sub_pos.mpr hgap.1)
            have hbot : u ∈ Set.Ioo (3 / 5) b ∩ S_M := ⟨⟨hu1, by linarith⟩, hguv.2.1⟩
            rw [hgap.2.2.2] at hbot; exact hbot
          exact ⟨hL_pull 3 (3 / 5) a (by simp [D_M])
                   (fun x h1 h2 => mem_S_M_iff_3 (le_of_lt h1) (by linarith [hgap.1, hb34])) a ha_gt le_rfl hLA,
                 hR_pull 3 (3 / 5) (3 / 4) (by simp [D_M]) (fun x h1 h2 => mem_S_M_iff_3 h1 h2) b (by linarith [hgap.1]) hb34 hRA⟩
    intro a b hgap hlen
    rcases S_M_gap_outside_core hgap with hb34 | ha74
    · exact hleft_side a b hgap hlen hb34
    · have hgap_sym : IsBoundedGap S_M (5 / 2 - b) (5 / 2 - a) := by
        refine ⟨by linarith [hgap.1], S_M_symm hgap.2.2.1, S_M_symm hgap.2.1, ?_⟩
        rw [Set.eq_empty_iff_forall_notMem]
        rintro y ⟨⟨hy1, hy2⟩, hyS⟩
        have hbot : 5 / 2 - y ∈ Set.Ioo a b ∩ S_M := ⟨⟨by linarith, by linarith⟩, S_M_symm hyS⟩
        rw [hgap.2.2.2] at hbot; exact hbot
      have hlen_sym : 5 / 2 < (5 : ℝ) ^ (n + 1) * ((5 / 2 - a) - (5 / 2 - b)) := by
        convert hlen using 2; ring
      have hsym_done := hleft_side (5 / 2 - b) (5 / 2 - a) hgap_sym hlen_sym (by linarith)
      constructor
      · intro ε hε
        obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := hsym_done.2 ε hε
        refine ⟨⟨5 / 2 - v, 5 / 2 - u, by linarith, by linarith, by linarith, ?_⟩,
                ⟨5 / 2 - v', 5 / 2 - u', by linarith, by linarith, by linarith, ?_⟩⟩
        · refine ⟨by linarith, S_M_symm hguv.2.2.1, S_M_symm hguv.2.1, ?_⟩
          rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨⟨hx1, hx2⟩, hxS⟩
          have hbot : 5 / 2 - x ∈ Set.Ioo u v ∩ S_M := ⟨⟨by linarith, by linarith⟩, S_M_symm hxS⟩
          rw [hguv.2.2.2] at hbot; exact hbot
        · intro x hx
          have := S_M_symm (hiuv (show 5 / 2 - x ∈ Set.Icc u' v' from ⟨by linarith [hx.2], by linarith [hx.1]⟩))
          convert this using 1; ring
      · intro ε hε
        obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, ⟨u', v', hu1', huv', hv2', hiuv⟩⟩ := hsym_done.1 ε hε
        refine ⟨⟨5 / 2 - v, 5 / 2 - u, by linarith, by linarith, by linarith, ?_⟩,
                ⟨5 / 2 - v', 5 / 2 - u', by linarith, by linarith, by linarith, ?_⟩⟩
        · refine ⟨by linarith, S_M_symm hguv.2.2.1, S_M_symm hguv.2.1, ?_⟩
          rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨⟨hx1, hx2⟩, hxS⟩
          have hbot : 5 / 2 - x ∈ Set.Ioo u v ∩ S_M := ⟨⟨by linarith, by linarith⟩, S_M_symm hxS⟩
          rw [hguv.2.2.2] at hbot; exact hbot
        · intro x hx
          have := S_M_symm (hiuv (show 5 / 2 - x ∈ Set.Icc u' v' from ⟨by linarith [hx.2], by linarith [hx.1]⟩))
          convert this using 1; ring

/-! ## Theorem 4 (Q1): Infinite Pairwise Non-Homeomorphic Family Outside Classical Classes -/

/-- Base compact-set sequence `K_base n = {0} ∪ [(1/2) * 4^{-(n+1)}, 4^{-(n+1)}]`. -/
def K_base (n : ℕ) : Set ℝ :=
  {0} ∪ Set.Icc ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) ((1 / 4 : ℝ) ^ (n + 1))

/-- Family `K_seq m` (`m ≥ 1`) whose achievement set `S_seq m` has exact `m` singleton
connected components `{0, 2, ..., 2(m-1)}` and `diam(K_seq m n) > 0` for EVERY `n`. -/
def K_seq (m : ℕ) : ℕ → Set ℝ :=
  if m ≤ 1 then K_base
  else fun n => match n with
    | 0 => { x | ∃ k < m, x = 2 * (k : ℝ) }
    | k + 1 => K_base k

def S_base : Set ℝ := CompactAch K_base
def S_seq (m : ℕ) : Set ℝ := CompactAch (K_seq m)

lemma geom_quarter_tail (k : ℕ) :
    HasSum (fun j : ℕ => (1 / 4 : ℝ) ^ (k + 1 + j + 1)) ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) := by
  have h := (geom_base_hasSum (by norm_num : (1 : ℝ) < 4)).mul_left ((1 / 4 : ℝ) ^ (k + 1))
  convert h using 1
  · ext j; rw [show k + 1 + j + 1 = (k + 1) + (j + 1) by omega, pow_add]
  · ring

/-- Exact closed-form decomposition of `S_base`:
`S_base = {0} ∪ ⋃ n, [(1/2) · 4^{-(n+1)}, (4/3) · 4^{-(n+1)}]`. -/
theorem S_base_exact :
    S_base = {0} ∪ ⋃ n : ℕ, Set.Icc ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + 1))
      ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
  ext s
  constructor
  · rintro ⟨x, hx, hsum⟩
    by_cases hall : ∀ n, x n = 0
    · left
      have h0 : HasSum x 0 := by convert hasSum_zero using 1; ext n; exact hall n
      exact hsum.unique h0
    · right
      push_neg at hall
      let k := Nat.find hall
      have hxk_ne : x k ≠ 0 := Nat.find_spec hall
      have hlt_zero : ∀ i < k, x i = 0 := fun i hi => of_not_not (Nat.find_min hall hi)
      have hxk_mem : x k ∈ Set.Icc ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) ((1 / 4 : ℝ) ^ (k + 1)) := by
        rcases hx k with h0 | hI
        · exact absurd h0 hxk_ne
        · exact hI
      have htail : HasSum (fun j => x (k + 1 + j)) (s - x k) := by
        have h1 := (hasSum_nat_add_iff' (k + 1)).mpr hsum
        have hpref : ∑ i ∈ Finset.range (k + 1), x i = x k := by
          rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => hlt_zero i (Finset.mem_range.mp hi)), zero_add]
        rw [hpref] at h1
        convert h1 using 1; ext j; rw [add_comm]
      have htail_nonneg : 0 ≤ s - x k := htail.nonneg (fun j => by
        rcases hx (k + 1 + j) with h0 | hI
        · rw [h0]
        · exact le_trans (by positivity) hI.1)
      have htail_le : s - x k ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
        rw [← htail.tsum_eq, ← (geom_quarter_tail k).tsum_eq]
        refine Summable.tsum_le_tsum (fun j => ?_) htail.summable (geom_quarter_tail k).summable
        rcases hx (k + 1 + j) with h0 | hI
        · rw [h0]; positivity
        · exact hI.2
      exact Set.mem_iUnion.mpr ⟨k, ⟨by linarith [hxk_mem.1], by linarith [hxk_mem.2]⟩⟩
  · rintro (rfl | hs)
    · exact zero_mem_compactAch (fun n => Or.inl rfl)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
      by_cases hle : s ≤ (1 / 4 : ℝ) ^ (k + 1)
      · refine ⟨fun n => if n = k then s else 0, fun n => ?_, ?_⟩
        · by_cases hn : n = k
          · subst hn; simp; right; exact ⟨hk.1, hle⟩
          · simp [hn]; left; rfl
        · simpa using hasSum_ite_eq k s
      · let x : ℕ → ℝ := fun n =>
          if n < k then 0
          else if n = k then s - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)
          else (1 / 4 : ℝ) ^ (n + 1)
        refine ⟨x, fun n => ?_, ?_⟩
        · by_cases hlt : n < k
          · simp [x, hlt]; left; rfl
          · by_cases heq : n = k
            · subst heq
              simp only [x, lt_irrefl, ↓reduceIte, K_base]
              right
              have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
              exact ⟨by linarith, by linarith [hk.2]⟩
            · simp only [x, hlt, heq, ↓reduceIte, K_base]
              right
              have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
              exact ⟨by linarith, le_rfl⟩
        · rw [← hasSum_nat_add_iff' (k + 1)]
          have hpref : ∑ i ∈ Finset.range (k + 1), x i = s - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
            rw [Finset.sum_range_succ]
            have h0 : ∑ i ∈ Finset.range k, x i = 0 :=
              Finset.sum_eq_zero (fun i hi => by simp [x, Finset.mem_range.mp hi])
            rw [h0, zero_add]; simp [x]
          rw [hpref]
          convert geom_quarter_tail k using 1
          · ext j
            have h1 : ¬ (j + (k + 1) < k) := by omega
            have h2 : j + (k + 1) ≠ k := by omega
            simp only [x, h1, h2, ↓reduceIte]
            congr 1; omega
          · ring

lemma S_base_subset_Icc : S_base ⊆ Set.Icc (0 : ℝ) (1 / 3) := by
  intro s hs
  rw [S_base_exact] at hs
  rcases hs with rfl | hs
  · exact ⟨le_rfl, by norm_num⟩
  · obtain ⟨k, hk1, hk2⟩ := Set.mem_iUnion.mp hs
    have hpow_le : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
      rw [pow_succ']
      have : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    exact ⟨le_trans (by positivity) hk1, by linarith⟩

theorem S_seq_exact {m : ℕ} (hm : 1 ≤ m) :
    S_seq m = ⋃ k : Fin m, (fun x => 2 * (k.1 : ℝ) + x) '' S_base := by
  by_cases hm1 : m = 1
  · subst hm1
    ext s
    simp only [S_seq, K_seq, le_refl, ↓reduceIte, S_base, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hs; exact ⟨⟨0, by omega⟩, s, hs, by simp⟩
    · rintro ⟨⟨k, hk⟩, x, hx, rfl⟩
      have : k = 0 := by omega
      subst this; simpa using hx
  · have hnot : ¬ (m ≤ 1) := by omega
    ext s
    simp only [S_seq, K_seq, hnot, ↓reduceIte, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hsum⟩
      obtain ⟨k, hkm, hxk⟩ := hx 0
      have htail : HasSum (fun n => x (n + 1)) (s - x 0) := by
        have := (hasSum_nat_add_iff' 1).mpr hsum
        simpa using this
      exact ⟨⟨k, hkm⟩, s - x 0, ⟨fun n => x (n + 1), fun n => hx (n + 1), htail⟩, by linarith⟩
    · rintro ⟨⟨k, hkm⟩, y, ⟨t, ht, htsum⟩, rfl⟩
      let x : ℕ → ℝ := fun n => match n with | 0 => 2 * (k : ℝ) | j + 1 => t j
      refine ⟨x, fun n => ?_, ?_⟩
      · cases n with
        | zero => exact ⟨k, hkm, rfl⟩
        | succ j => exact ht j
      · rw [← hasSum_nat_add_iff' 1]
        simpa [x] using htsum

/-- The connected component in `S_seq m` of `x` is a singleton iff `x ∈ {0, 2, ..., 2(m-1)}`. -/
theorem S_seq_singleton_iff {m : ℕ} (hm : 1 ≤ m) (x : S_seq m) :
    connectedComponent x = {x} ↔ ∃ k : Fin m, (x : ℝ) = 2 * (k.1 : ℝ) := by
  have hS := S_seq_exact hm
  constructor
  · intro hsing
    have hx : (x : ℝ) ∈ ⋃ k : Fin m, (fun x => 2 * (k.1 : ℝ) + x) '' S_base := hS ▸ x.2
    rw [Set.mem_iUnion] at hx
    obtain ⟨k, y, hy, hxy⟩ := hx
    rw [S_base_exact] at hy
    rcases hy with rfl | hy
    · exact ⟨k, by linarith⟩
    · exfalso
      obtain ⟨n, hn1, hn2⟩ := Set.mem_iUnion.mp hy
      let a := 2 * (k.1 : ℝ) + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)
      let b := 2 * (k.1 : ℝ) + (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)
      have hab : a < b := by
        have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
        dsimp [a, b]; linarith
      have hsub : Set.Icc a b ⊆ S_seq m := by
        intro z hz
        rw [hS, Set.mem_iUnion]
        refine ⟨k, z - 2 * (k.1 : ℝ), ?_, by ring⟩
        rw [S_base_exact]; right
        dsimp only [a, b] at hz
        exact Set.mem_iUnion.mpr ⟨n, by linarith [hz.1], by linarith [hz.2]⟩
      let f : Set.Icc a b → S_seq m := fun z => ⟨z.1, hsub z.2⟩
      have hf_cont : Continuous f := continuous_subtype_val.subtype_mk _
      haveI : PreconnectedSpace (Set.Icc a b) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have hU_pre : IsPreconnected (Set.range f) := isPreconnected_range hf_cont
      have hxU : x ∈ Set.range f :=
        ⟨⟨(x : ℝ), by dsimp only [a, b]; linarith, by dsimp only [a, b]; linarith⟩, Subtype.ext rfl⟩
      have hU_sub : Set.range f ⊆ connectedComponent x := hU_pre.subset_connectedComponent hxU
      -- Pick the endpoint `a` or `b` distinct from `x`.
      by_cases hxa : (x : ℝ) = a
      · let xb : S_seq m := ⟨b, hsub ⟨le_of_lt hab, le_rfl⟩⟩
        have hxb_mem : xb ∈ connectedComponent x :=
          hU_sub ⟨⟨b, le_of_lt hab, le_rfl⟩, rfl⟩
        rw [hsing, Set.mem_singleton_iff] at hxb_mem
        have : b = (x : ℝ) := congrArg Subtype.val hxb_mem
        linarith
      · let xa : S_seq m := ⟨a, hsub ⟨le_rfl, le_of_lt hab⟩⟩
        have hxa_mem : xa ∈ connectedComponent x :=
          hU_sub ⟨⟨a, le_rfl, le_of_lt hab⟩, rfl⟩
        rw [hsing, Set.mem_singleton_iff] at hxa_mem
        have : a = (x : ℝ) := congrArg Subtype.val hxa_mem
        exact hxa this.symm
  · rintro ⟨k, hxk⟩
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
    intro y hy
    rw [Set.mem_singleton_iff]
    by_contra hne
    have hval_ne : (y : ℝ) ≠ (x : ℝ) := fun h => hne (Subtype.ext h)
    -- Separate `x` and `y` by a point `c ∉ S_seq m` strictly between `(x : ℝ)` and `(y : ℝ)`!
    have hsep : ∃ c : ℝ, c ∉ S_seq m ∧ (((x : ℝ) < c ∧ c < (y : ℝ)) ∨ ((y : ℝ) < c ∧ c < (x : ℝ))) := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · -- `y < x = 2k`: `c = 2k - 1/2 ∉ S_seq m` separates `y` and `x`!
        have hy_lt_c : (y : ℝ) < 2 * (k.1 : ℝ) - 1 / 2 := by
          have hyS : (y : ℝ) ∈ ⋃ k : Fin m, (fun x => 2 * (k.1 : ℝ) + x) '' S_base := hS ▸ y.2
          rw [Set.mem_iUnion] at hyS
          obtain ⟨j, z, hz, hyz⟩ := hyS
          have hzb := S_base_subset_Icc hz
          have hjlt : j.1 < k.1 := by
            by_contra hge; push_neg at hge
            have : (k.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hge
            linarith [hzb.1]
          have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hjlt
          linarith [hzb.2]
        refine ⟨2 * (k.1 : ℝ) - 1 / 2, ?_, Or.inr ⟨hy_lt_c, by linarith⟩⟩
        intro hc
        rw [hS, Set.mem_iUnion] at hc
        obtain ⟨j, z, hz, hcz⟩ := hc
        have hzb := S_base_subset_Icc hz
        by_cases hj : j.1 < k.1
        · have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hj
          linarith [hzb.2]
        · have : (k.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hj)
          linarith [hzb.1]
      · -- `x = 2k < y`: pick `n` so `(1/3) * 4^{-(n+1)} < (y - x) / 2` and separate at `2k + (5/12) * 4^{-(n+1)}`!
        have htend : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa [pow_succ'] using h0.const_mul (1 / 4 : ℝ)
        rw [Metric.tendsto_atTop] at htend
        obtain ⟨n, hn⟩ := htend ((y : ℝ) - (x : ℝ)) (sub_pos.mpr hgt)
        have hpn : (1 / 4 : ℝ) ^ (n + 1) < (y : ℝ) - (x : ℝ) := by
          have h1 := hn n le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1; exact h1
        have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
        let c := 2 * (k.1 : ℝ) + (5 / 12 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)
        refine ⟨c, ?_, Or.inl ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩⟩
        intro hc
        rw [hS, Set.mem_iUnion] at hc
        obtain ⟨j, z, hz, hcz⟩ := hc
        have hzb := S_base_subset_Icc hz
        have hpn_le : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 4 := by
          rw [pow_succ']; have : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
        have hjk : j = k := by
          apply Fin.ext
          by_contra hne_jk
          rcases lt_or_gt_of_ne hne_jk with hjlt | hjgt
          · have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hjlt
            dsimp [c] at hcz; linarith [hzb.2]
          · have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hjgt
            dsimp [c] at hcz; linarith [hzb.1]
        subst hjk
        have hz_eq : z = (5 / 12 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by dsimp [c] at hcz; linarith
        rw [S_base_exact] at hz
        rcases hz with hz0 | hzi
        · rw [Set.mem_singleton_iff] at hz0; linarith
        · obtain ⟨r, hr1, hr2⟩ := Set.mem_iUnion.mp hzi
          by_cases hrn : r ≤ n
          · have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (r + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith
          · have hrge : n + 1 ≤ r := by omega
            have hpow : (1 / 4 : ℝ) ^ (r + 1) ≤ (1 / 4 : ℝ) ^ (n + 2) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hpow2 : (1 / 4 : ℝ) ^ (n + 2) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
              rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
            linarith
    -- Now use `c ∉ S_seq m` to contradict `y ∈ connectedComponent x`!
    obtain ⟨c, hc_not, hbetween⟩ := hsep
    have hconn_img : IsPreconnected (((↑) : S_seq m → ℝ) '' connectedComponent x) :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hx_img : (x : ℝ) ∈ ((↑) : S_seq m → ℝ) '' connectedComponent x := ⟨x, mem_connectedComponent, rfl⟩
    have hy_img : (y : ℝ) ∈ ((↑) : S_seq m → ℝ) '' connectedComponent x := ⟨y, hy, rfl⟩
    have hc_img : c ∈ ((↑) : S_seq m → ℝ) '' connectedComponent x := by
      rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hconn_img.Icc_subset hx_img hy_img ⟨le_of_lt h1, le_of_lt h2⟩
      · exact hconn_img.Icc_subset hy_img hx_img ⟨le_of_lt h1, le_of_lt h2⟩
    obtain ⟨w, _, rfl⟩ := hc_img
    exact hc_not w.2

/-- **Theorem 4(a) (Q1): Infinitely many pairwise non-homeomorphic compact-set achievement sets!**
For all `m₁, m₂ ≥ 1`, `S_seq m₁` and `S_seq m₂` are homeomorphic if and only if `m₁ = m₂`. -/
theorem S_seq_non_homeomorphic {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (e : S_seq m₁ ≃ₜ S_seq m₂) : m₁ = m₂ := by
  let Sing (m : ℕ) := { x : S_seq m // connectedComponent x = {x} }
  -- A homeomorphism preserves singleton connected components.
  have hpres : ∀ (x : S_seq m₁), connectedComponent (e x) = {e x} ↔ connectedComponent x = {x} := by
    intro x
    have himg : connectedComponent (e x) = e '' connectedComponent x := by
      apply Set.Subset.antisymm
      · have hsub : e.symm '' connectedComponent (e x) ⊆ connectedComponent x := by
          have hc : IsPreconnected (e.symm '' connectedComponent (e x)) :=
            isPreconnected_connectedComponent.image e.symm e.symm.continuous.continuousOn
          exact hc.subset_connectedComponent ⟨e x, mem_connectedComponent, e.symm_apply_apply x⟩
        intro z hz
        refine ⟨e.symm z, hsub ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩
      · have hc : IsPreconnected (e '' connectedComponent x) :=
          isPreconnected_connectedComponent.image e e.continuous.continuousOn
        exact hc.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
    rw [himg]
    constructor
    · intro h
      apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
      intro z hz
      have : e z ∈ ({e x} : Set (S_seq m₂)) := h ▸ ⟨z, hz, rfl⟩
      exact e.injective (Set.mem_singleton_iff.mp this)
    · intro h
      rw [h, Set.image_singleton]
  let eqSing : Sing m₁ ≃ Sing m₂ :=
    { toFun := fun x => ⟨e x.1, (hpres x.1).mpr x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hpres (e.symm y.1)).mp (by simpa using y.2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  -- Each `Sing m` is in bijection with `Fin m`.
  have hFin : ∀ m, 1 ≤ m → Nonempty (Sing m ≃ Fin m) := by
    intro m hm
    have hmem : ∀ k : Fin m, 2 * (k.1 : ℝ) ∈ S_seq m := by
      intro k
      rw [S_seq_exact hm, Set.mem_iUnion]
      exact ⟨k, 0, by rw [S_base_exact]; left; rfl, by simp⟩
    let toSing : Fin m → Sing m := fun k =>
      ⟨⟨2 * (k.1 : ℝ), hmem k⟩, (S_seq_singleton_iff hm _).mpr ⟨k, rfl⟩⟩
    have hinj : Function.Injective toSing := by
      intro k₁ k₂ h
      have hval : (2 * (k₁.1 : ℝ)) = 2 * (k₂.1 : ℝ) := congrArg (fun z => (z.1 : ℝ)) h
      have : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective this)
    have hsurj : Function.Surjective toSing := by
      intro x
      obtain ⟨k, hk⟩ := (S_seq_singleton_iff hm x.1).mp x.2
      exact ⟨k, Subtype.ext (Subtype.ext hk.symm)⟩
    exact ⟨(Equiv.ofBijective toSing ⟨hinj, hsurj⟩).symm⟩
  obtain ⟨e₁⟩ := hFin m₁ hm₁
  obtain ⟨e₂⟩ := hFin m₂ hm₂
  have hcard : Fintype.card (Fin m₁) = Fintype.card (Fin m₂) :=
    Fintype.card_congr (e₁.symm.trans (eqSing.trans e₂))
  simpa using hcard

/-- **Theorem 4(b) (Q1): Every `S_seq m` (`m ≥ 1`) lies outside ALL five classical classes:**
it has nonempty interior (not a Cantor set), has infinitely many bounded gaps (not a finite
union of intervals), and has a bounded gap `(1/12, 1/8)` with nontrivial closed intervals
adjacent on BOTH sides (so it is neither an M-, L-, nor R-Cantorval). -/
theorem S_seq_outside_classical_classes {m : ℕ} (hm : 1 ≤ m) :
    (Set.Icc (1 / 8 : ℝ) (1 / 3) ⊆ S_seq m) ∧
    (∀ n : ℕ, IsBoundedGap (S_seq m) ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1))
      ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + 1))) ∧
    ¬ IsMCantorval (S_seq m) ∧ ¬ IsLCantorval (S_seq m) ∧ ¬ IsRCantorval (S_seq m) := by
  have hbase_sub : S_base ⊆ S_seq m := by
    intro x hx
    rw [S_seq_exact hm, Set.mem_iUnion]
    exact ⟨⟨0, hm⟩, x, hx, by simp⟩
  have hI0 : Set.Icc (1 / 8 : ℝ) (1 / 3) ⊆ S_seq m := by
    intro x hx
    apply hbase_sub
    rw [S_base_exact]; right
    exact Set.mem_iUnion.mpr ⟨0, by norm_num; exact hx.1, by norm_num; exact hx.2⟩
  have hI1 : Set.Icc (1 / 32 : ℝ) (1 / 12) ⊆ S_seq m := by
    intro x hx
    apply hbase_sub
    rw [S_base_exact]; right
    exact Set.mem_iUnion.mpr ⟨1, by norm_num; exact hx.1, by norm_num; exact hx.2⟩
  have hgaps : ∀ n : ℕ, IsBoundedGap (S_seq m) ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (n + 1))
      ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (n + 1)) := by
    intro n
    have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
    have hpow_le : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 4 := by
      rw [pow_succ']; have : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · apply hbase_sub; rw [S_base_exact]; right
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_, ?_⟩
      · have h1 : (1 / 4 : ℝ) ^ (n + 1 + 1) = (1 / 4 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) := pow_succ _ _
        linarith
      · have h1 : (1 / 4 : ℝ) ^ (n + 1 + 1) = (1 / 4 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) := pow_succ _ _
        linarith
    · apply hbase_sub; rw [S_base_exact]; right
      exact Set.mem_iUnion.mpr ⟨n, le_rfl, by linarith⟩
    · rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hx1, hx2⟩, hxS⟩
      rw [S_seq_exact hm, Set.mem_iUnion] at hxS
      obtain ⟨j, z, hz, hxz⟩ := hxS
      have hzb := S_base_subset_Icc hz
      have hj0 : j.1 = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
        linarith [hzb.1]
      rw [hj0] at hxz; simp at hxz
      subst hxz
      rw [S_base_exact] at hz
      rcases hz with rfl | hzi
      · linarith
      · obtain ⟨r, hr1, hr2⟩ := Set.mem_iUnion.mp hzi
        by_cases hrn : r ≤ n
        · have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (r + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        · have hpow : (1 / 4 : ℝ) ^ (r + 1) ≤ (1 / 4 : ℝ) ^ (n + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hpow2 : (1 / 4 : ℝ) ^ (n + 2) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
          linarith
  have hgap0 : IsBoundedGap (S_seq m) (1 / 12) (1 / 8) := by
    have := hgaps 0; norm_num at this; exact this
  have hnot_LA : ¬ LeftAccumulated (S_seq m) (1 / 12) := by
    intro hLA
    obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, _⟩ := hLA (1 / 12 - 1 / 32) (by norm_num)
    have hbot : (u + v) / 2 ∈ Set.Ioo u v ∩ S_seq m :=
      ⟨⟨by linarith, by linarith⟩, hI1 ⟨by linarith, by linarith⟩⟩
    rw [hguv.2.2.2] at hbot; exact hbot
  have hnot_RA : ¬ RightAccumulated (S_seq m) (1 / 8) := by
    intro hRA
    obtain ⟨⟨u, v, hu1, huv, hv2, hguv⟩, _⟩ := hRA (1 / 3 - 1 / 8) (by norm_num)
    have hbot : (u + v) / 2 ∈ Set.Ioo u v ∩ S_seq m :=
      ⟨⟨by linarith, by linarith⟩, hI0 ⟨by linarith, by linarith⟩⟩
    rw [hguv.2.2.2] at hbot; exact hbot
  refine ⟨hI0, hgaps, ?_, ?_, ?_⟩
  · intro hM; exact hnot_LA (hM.2.2.2.2 _ _ hgap0).1
  · intro hL; exact hnot_LA (hL.2.2.2.2 _ _ hgap0).2
  · intro hR; exact hnot_RA (hR.2.2.2.2 _ _ hgap0).2

end

end CompactAchievementSets
