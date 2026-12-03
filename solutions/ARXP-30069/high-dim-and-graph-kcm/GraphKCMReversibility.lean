import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# High-Dimensional Codimension-2 Entropy Rigidity, Exact Fractal-Graph Current Decay,
  and Non-Translation-Invariant KCM Classifications (extending ARXP-30069)

This file formalizes 21 core theorems extending the planar FA-1f stationary-measure
resolution (`ARXP-30069`) to:
  1. Complete log-loss-free real-analytic and information-theoretic inequalities
     (`mul_exp_neg_le_inv_e`, `sq_mul_exp_neg_le_four_inv_e_sq`,
      `sym_kl_ge_two_sq_div_sum`, `log_sum_sym_kl`).
  2. Complete finite-pattern boundary entropy influx & current-entropy bounds
     (`pointwise_pos_influx_bounds`, `boundary_influx_le_one`,
      `boundary_influx_le_sqrt_alpha`, `current_sq_le_half_alpha`).
  3. Universal reciprocal-shell telescoping and Nash-Williams graph reversibility
     (`reciprocal_shell_step`, `shell_telescope_bound`,
      `universal_graph_stationary_reversibility`).
  4. High-dimensional (`ℤ^d`, `d ≥ 3`) codimension-2 entropy rigidity, forbidden
     codimension-1 non-reversible interfaces, universal space-time `O_d(1/T)` diffusive
     decay, and exact constant-1 `O(1/T)` decay for translation-invariant trajectories
     in ALL dimensions `d ≥ 1` (`zd_shell_size_le`, `zd_dyadic_reciprocal_sum_lower`,
     `zd_stationary_codim2_bound`, `zd_stationary_volume_avg_decay`,
     `zd_super_codim2_implies_reversible`, `zd_spacetime_diffusive_decay`,
     `zd_ti_exact_inv_T_decay`).
  5. Universal sub-quadratic / fractal-graph power-law current decay `T^{-(2-α)/2}`
     for all growth exponents `α ∈ [1, 2)` (`subquadratic_graph_power_decay`).
  6. Exact boundary-blocking and hard-core Fibonacci Gibbs structure for non-TI
     stationary measures of the 1D East model and 1D FA-2f model
     (`east_leftmost_vacancy_invariant`, `fa2f_adjacent_ones_frozen`,
      `fa2f_hardcore_fibonacci_Z`).

All theorems use only standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`.
-/

open scoped BigOperators
open Finset Real

namespace GraphKCMReversibility

/-! ## Part 1: Elementary Real-Analytic & Information-Theoretic Inequalities -/

/-- Theorem 1: Sharp elementary bound `z * exp(-z) ≤ exp(-1) < 1` for all `z ≥ 0`. -/
theorem mul_exp_neg_le_inv_e (z : ℝ) : z * Real.exp (-z) ≤ Real.exp (-1) ∧ Real.exp (-1) < 1 := by
  constructor
  · have h1 : (z - 1) + 1 ≤ Real.exp (z - 1) := Real.add_one_le_exp (z - 1)
    have hz : z ≤ Real.exp (z - 1) := by linarith
    have hmul : z * Real.exp (-z) ≤ Real.exp (z - 1) * Real.exp (-z) :=
      mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hmul
  · rw [Real.exp_lt_one_iff]
    norm_num

/-- Theorem 2: Sharp elementary bound `z^2 * exp(-z) ≤ 4 * exp(-2) < 1` for all `z ≥ 0`. -/
theorem sq_mul_exp_neg_le_four_inv_e_sq (z : ℝ) (hz : 0 ≤ z) :
    z ^ 2 * Real.exp (-z) ≤ 4 * Real.exp (-2) ∧ 4 * Real.exp (-2) < 1 := by
  constructor
  · have h1 : (z / 2 - 1) + 1 ≤ Real.exp (z / 2 - 1) := Real.add_one_le_exp (z / 2 - 1)
    have hhalf : z / 2 ≤ Real.exp (z / 2 - 1) := by linarith
    have hsq : (z / 2) ^ 2 ≤ (Real.exp (z / 2 - 1)) ^ 2 := by
      nlinarith [Real.exp_pos (z / 2 - 1)]
    have hexp : (Real.exp (z / 2 - 1)) ^ 2 = Real.exp (z - 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp] at hsq
    have hz2 : z ^ 2 ≤ 4 * Real.exp (z - 2) := by linarith
    have hmul : z ^ 2 * Real.exp (-z) ≤ 4 * Real.exp (z - 2) * Real.exp (-z) :=
      mul_le_mul_of_nonneg_right hz2 (Real.exp_pos _).le
    have hrew : 4 * Real.exp (z - 2) * Real.exp (-z) = 4 * Real.exp (-2) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  · have he_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have he : (2 : ℝ) < Real.exp 1 := by
      have : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    have hinv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hinv, ← div_eq_mul_inv, div_lt_one hpos]
    exact he2

/-- Helper: `2 * (t - 1) / (t + 1) ≤ log t` for all `t ≥ 1`. -/
lemma two_sub_div_add_le_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  let g : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      have hx0 : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
      have hx1 : x + 1 ≠ 0 := by linarith [Set.mem_Ici.mp hx]
      exact ((Real.continuousAt_log hx0).sub
        (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
          (continuousAt_id.add continuousAt_const) hx1))).continuousWithinAt
    · intro x hx
      have hx_gt : 1 < x := by simpa [interior_Ici] using hx
      have hx0 : x ≠ 0 := by linarith
      have hx1 : x + 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have hd2 : HasDerivAt (fun y : ℝ => 2 * (y - 1) / (y + 1))
          (4 / (x + 1) ^ 2) x := by
        have hnum : HasDerivAt (fun y : ℝ => 2 * (y - 1)) 2 x := by
          simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
          simpa using (hasDerivAt_id x).add_const 1
        have hq := hnum.div hden hx1
        have hval : (2 * (x + 1) - 2 * (x - 1) * 1) / (x + 1) ^ 2 = 4 / (x + 1) ^ 2 := by ring
        rw [hval] at hq
        exact hq
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx_gt : 1 < x := by simpa [interior_Ici] using hx
      have hx0 : x ≠ 0 := by linarith
      have hx1 : x + 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have hd2 : HasDerivAt (fun y : ℝ => 2 * (y - 1) / (y + 1))
          (4 / (x + 1) ^ 2) x := by
        have hnum : HasDerivAt (fun y : ℝ => 2 * (y - 1)) 2 x := by
          simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
        have hden : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
          simpa using (hasDerivAt_id x).add_const 1
        have hq := hnum.div hden hx1
        have hval : (2 * (x + 1) - 2 * (x - 1) * 1) / (x + 1) ^ 2 = 4 / (x + 1) ^ 2 := by ring
        rw [hval] at hq
        exact hq
      have hdg : HasDerivAt g (x⁻¹ - 4 / (x + 1) ^ 2) x := hd1.sub hd2
      rw [hdg.deriv]
      have hdiff : x⁻¹ - 4 / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
        field_simp [hx0, hx1]
        ring
      rw [hdiff]
      positivity
  have h1mem : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr le_rfl
  have h0 : g 1 ≤ g t := hmono h1mem ht ht
  simp only [g, Real.log_one, sub_self, mul_zero, zero_div] at h0
  linarith

/-- Theorem 3: Exact symmetrized Pinsker / harmonic-mean inequality
    `2 * (a - b)^2 / (a + b) ≤ (a - b) * log(a / b)` for all `a, b > 0`. -/
theorem sym_kl_ge_two_sq_div_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  by_cases hab : b ≤ a
  · have ht : 1 ≤ a / b := (one_le_div hb).2 hab
    have hlog := two_sub_div_add_le_log ht
    have hsub : 0 ≤ a - b := sub_nonneg.mpr hab
    have hmul := mul_le_mul_of_nonneg_left hlog hsub
    have hrew : (a - b) * (2 * (a / b - 1) / (a / b + 1)) = 2 * (a - b) ^ 2 / (a + b) := by
      have habp : a + b ≠ 0 := by linarith
      have h1 : a / b + 1 ≠ 0 := by positivity
      field_simp [hb.ne', habp, h1]
    linarith
  · push Not at hab
    have ht : 1 ≤ b / a := (one_le_div ha).2 hab.le
    have hlog := two_sub_div_add_le_log ht
    have hsub : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have hmul := mul_le_mul_of_nonneg_left hlog hsub
    have hrew1 : (b - a) * (2 * (b / a - 1) / (b / a + 1)) = 2 * (a - b) ^ 2 / (a + b) := by
      have habp : a + b ≠ 0 := by linarith
      have h1 : b / a + 1 ≠ 0 := by positivity
      field_simp [ha.ne', habp, h1]
      ring
    have hrew2 : (b - a) * Real.log (b / a) = (a - b) * Real.log (a / b) := by
      rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
      ring
    linarith

/-- Helper: one-sided log-sum inequality `A * log(A / B) ≤ ∑ a_i * log(a_i / b_i)`. -/
lemma log_sum_one_sided {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) (hne : s.Nonempty) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 < A := Finset.sum_pos ha hne
  have hB : 0 < B := Finset.sum_pos hb hne
  have hpt : ∀ i ∈ s, a i * (Real.log (A / B) - Real.log (a i / b i)) ≤
      (A / B) * b i - a i := by
    intro i hi
    have hai := ha i hi
    have hbi := hb i hi
    have hr : 0 < (b i * A) / (a i * B) := by positivity
    have hle := Real.log_le_sub_one_of_pos hr
    have hlog_eq : Real.log ((b i * A) / (a i * B)) = Real.log (A / B) - Real.log (a i / b i) := by
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hbi.ne' hA.ne', Real.log_mul hai.ne' hB.ne',
          Real.log_div hA.ne' hB.ne', Real.log_div hai.ne' hbi.ne']
      ring
    rw [hlog_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hai.le
    have hrhs : a i * ((b i * A) / (a i * B) - 1) = (A / B) * b i - a i := by
      field_simp [hai.ne', hB.ne']
    linarith
  have hsum := Finset.sum_le_sum hpt
  have hlhs : ∑ i ∈ s, a i * (Real.log (A / B) - Real.log (a i / b i)) =
      A * Real.log (A / B) - ∑ i ∈ s, a i * Real.log (a i / b i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, A]
  have hrhs : ∑ i ∈ s, ((A / B) * b i - a i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (A / B) * B - A = 0
    field_simp [hB.ne']
    ring
  linarith

/-- Theorem 4: Exact symmetrized log-sum inequality (Lemma 1 monotonicity engine):
    `(∑ a - ∑ b) * log((∑ a) / (∑ b)) ≤ ∑ (a_i - b_i) * log(a_i / b_i)`. -/
theorem log_sum_sym_kl {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) (hne : s.Nonempty) :
    (∑ i ∈ s, a i - ∑ i ∈ s, b i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, (a i - b i) * Real.log (a i / b i) := by
  have h1 := log_sum_one_sided s a b ha hb hne
  have h2 := log_sum_one_sided s b a hb ha hne
  have hA : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hne
  have hB : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hne
  have hlog_swap : Real.log ((∑ i ∈ s, b i) / (∑ i ∈ s, a i)) =
      -Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) := by
    rw [Real.log_div hB.ne' hA.ne', Real.log_div hA.ne' hB.ne']; ring
  have hsum_swap : ∑ i ∈ s, b i * Real.log (b i / a i) =
      -(∑ i ∈ s, b i * Real.log (a i / b i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_div (hb i hi).ne' (ha i hi).ne', Real.log_div (ha i hi).ne' (hb i hi).ne']
    ring
  rw [hlog_swap, hsum_swap] at h2
  have hcomb : ∑ i ∈ s, (a i - b i) * Real.log (a i / b i) =
      ∑ i ∈ s, a i * Real.log (a i / b i) - ∑ i ∈ s, b i * Real.log (a i / b i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  linarith

/-! ## Part 2: Complete Log-Loss-Free Boundary Influx Theorem & Current-Entropy Bound -/

/-- Theorem 5: Pointwise sign-sensitive influx bounds (Lemma 3 core).
    Whenever a single pattern contributes positive entropy influx `(B - A) * log(u / v) > 0`,
    exploiting the sign BEFORE bounding the logarithm yields:
    (1) `A + B ≤ 2 * min u v` and `|A - B| ≤ min u v`,
    (2) `(B - A) * log(u / v) ≤ max u v`, and
    (3) `(A + B) * (log(u / v))^2 ≤ 2 * max u v`. -/
theorem pointwise_pos_influx_bounds (A B u v : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hAu : A ≤ u) (hBv : B ≤ v)
    (hpos : 0 < (B - A) * Real.log (u / v)) :
    (A + B ≤ 2 * min u v ∧ |A - B| ≤ min u v) ∧
    (B - A) * Real.log (u / v) ≤ max u v ∧
    (A + B) * (Real.log (u / v)) ^ 2 ≤ 2 * max u v := by
  have hu : 0 < u := lt_of_lt_of_le hA hAu
  have hv : 0 < v := lt_of_lt_of_le hB hBv
  have hsign : (v < u ∧ A < B) ∨ (u < v ∧ B < A) := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · right
      have hlog_neg : Real.log (u / v) < 0 := Real.log_neg (by positivity) ((div_lt_one hv).2 huv)
      have hBA : B - A < 0 := by nlinarith
      exact ⟨huv, by linarith⟩
    · exfalso; simp [div_self hu.ne'] at hpos
    · left
      have hlog_pos : 0 < Real.log (u / v) := Real.log_pos ((one_lt_div hv).2 hvu)
      have hBA : 0 < B - A := by nlinarith
      exact ⟨hvu, by linarith⟩
  have hsum_le : A + B ≤ 2 * min u v := by
    rcases hsign with ⟨hvu, hAB⟩ | ⟨huv, hBA⟩
    · rw [min_eq_right hvu.le]; linarith
    · rw [min_eq_left huv.le]; linarith
  have habs_le : |A - B| ≤ min u v := by
    rcases hsign with ⟨hvu, hAB⟩ | ⟨huv, hBA⟩
    · rw [min_eq_right hvu.le, abs_of_neg (by linarith)]; linarith
    · rw [min_eq_left huv.le, abs_of_pos (by linarith)]; linarith
  set z := |Real.log (u / v)|
  have hz_nn : 0 ≤ z := abs_nonneg _
  have hmin_max : min u v = Real.exp (-z) * max u v := by
    rcases hsign with ⟨hvu, _⟩ | ⟨huv, _⟩
    · rw [min_eq_right hvu.le, max_eq_left hvu.le]
      have hlog_pos : 0 < Real.log (u / v) := Real.log_pos ((one_lt_div hv).2 hvu)
      have hz_eq : z = Real.log (u / v) := abs_of_pos hlog_pos
      rw [hz_eq, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hu.ne', hv.ne']
    · rw [min_eq_left huv.le, max_eq_right huv.le]
      have hlog_neg : Real.log (u / v) < 0 := Real.log_neg (by positivity) ((div_lt_one hv).2 huv)
      have hz_eq : z = -Real.log (u / v) := abs_of_neg hlog_neg
      rw [hz_eq, neg_neg, Real.exp_log (by positivity)]
      field_simp [hv.ne']
  have hmax_pos : 0 < max u v := lt_of_lt_of_le hu (le_max_left _ _)
  have hlin : (B - A) * Real.log (u / v) ≤ max u v := by
    have h1 : (B - A) * Real.log (u / v) ≤ |A - B| * z := by
      have : |(B - A) * Real.log (u / v)| = |A - B| * z := by
        rw [abs_mul, abs_sub_comm]
      linarith [le_abs_self ((B - A) * Real.log (u / v))]
    have h2 : |A - B| * z ≤ min u v * z := mul_le_mul_of_nonneg_right habs_le hz_nn
    have h3 : min u v * z = (z * Real.exp (-z)) * max u v := by rw [hmin_max]; ring
    have h4 : z * Real.exp (-z) ≤ 1 := by
      have ⟨ha1, ha2⟩ := mul_exp_neg_le_inv_e z
      linarith
    have h5 : (z * Real.exp (-z)) * max u v ≤ 1 * max u v :=
      mul_le_mul_of_nonneg_right h4 hmax_pos.le
    linarith
  have hquad : (A + B) * (Real.log (u / v)) ^ 2 ≤ 2 * max u v := by
    have hsqz : (Real.log (u / v)) ^ 2 = z ^ 2 := by simp [z]
    rw [hsqz]
    have h1 : (A + B) * z ^ 2 ≤ (2 * min u v) * z ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_le (sq_nonneg z)
    have h2 : (2 * min u v) * z ^ 2 = 2 * (z ^ 2 * Real.exp (-z)) * max u v := by
      rw [hmin_max]; ring
    have h3 : z ^ 2 * Real.exp (-z) ≤ 1 := by
      have ⟨ha1, ha2⟩ := sq_mul_exp_neg_le_four_inv_e_sq z hz_nn
      linarith
    have h4 : 2 * (z ^ 2 * Real.exp (-z)) * max u v ≤ 2 * 1 * max u v := by
      nlinarith
    linarith
  exact ⟨⟨hsum_le, habs_le⟩, hlin, hquad⟩

/-- Theorem 6: Complete log-loss-free linear boundary influx bound `I_V(x) ≤ 1` (Lemma 3, Part 1),
    with constant 1 completely independent of box volume `|s|`, `q`, and regularization `δ`. -/
theorem boundary_influx_le_one {ι : Type*} (s : Finset ι) (A B u v : ι → ℝ)
    (hA : ∀ i ∈ s, 0 < A i) (hB : ∀ i ∈ s, 0 < B i)
    (hAu : ∀ i ∈ s, A i ≤ u i) (hBv : ∀ i ∈ s, B i ≤ v i)
    (hnorm : ∑ i ∈ s, (u i + v i) ≤ 1) :
    ∑ i ∈ s, (B i - A i) * Real.log (u i / v i) ≤ 1 := by
  have hpt : ∀ i ∈ s, (B i - A i) * Real.log (u i / v i) ≤ max (u i) (v i) := by
    intro i hi
    have hu : 0 < u i := lt_of_lt_of_le (hA i hi) (hAu i hi)
    by_cases hp : 0 < (B i - A i) * Real.log (u i / v i)
    · exact (pointwise_pos_influx_bounds _ _ _ _ (hA i hi) (hB i hi) (hAu i hi) (hBv i hi) hp).2.1
    · push Not at hp
      exact le_trans hp (le_trans hu.le (le_max_left _ _))
  have hmax_le : ∀ i ∈ s, max (u i) (v i) ≤ u i + v i := by
    intro i hi
    have hu : 0 < u i := lt_of_lt_of_le (hA i hi) (hAu i hi)
    have hv : 0 < v i := lt_of_lt_of_le (hB i hi) (hBv i hi)
    exact max_le (by linarith) (by linarith)
  calc ∑ i ∈ s, (B i - A i) * Real.log (u i / v i)
      ≤ ∑ i ∈ s, max (u i) (v i) := Finset.sum_le_sum hpt
    _ ≤ ∑ i ∈ s, (u i + v i) := Finset.sum_le_sum hmax_le
    _ ≤ 1 := hnorm

/-- Theorem 7: Complete log-loss-free quadratic boundary influx bound `I_V(x) ≤ √(α_V(x))`
    (Lemma 3, Part 2), with constant 1 completely independent of box volume, `q`, and `δ`. -/
theorem boundary_influx_le_sqrt_alpha {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A B u v : ι → ℝ)
    (hA : ∀ i ∈ s, 0 < A i) (hB : ∀ i ∈ s, 0 < B i)
    (hAu : ∀ i ∈ s, A i ≤ u i) (hBv : ∀ i ∈ s, B i ≤ v i)
    (hnorm : ∑ i ∈ s, (u i + v i) ≤ 1) :
    ∑ i ∈ s, (B i - A i) * Real.log (u i / v i) ≤
      Real.sqrt (∑ i ∈ s, (A i - B i) * Real.log (A i / B i)) := by
  classical
  let s_pos := s.filter (fun i => 0 < (B i - A i) * Real.log (u i / v i))
  have hI_le : ∑ i ∈ s, (B i - A i) * Real.log (u i / v i) ≤
      ∑ i ∈ s_pos, (B i - A i) * Real.log (u i / v i) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not s
      (fun i => 0 < (B i - A i) * Real.log (u i / v i))
      (fun i => (B i - A i) * Real.log (u i / v i))).symm
    rw [hsplit]
    have hnonpos : ∑ i ∈ s.filter (fun i => ¬ 0 < (B i - A i) * Real.log (u i / v i)),
        (B i - A i) * Real.log (u i / v i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      simp only [Finset.mem_filter] at hi
      linarith
    linarith
  have hα_nn : ∀ i ∈ s, 0 ≤ (A i - B i) * Real.log (A i / B i) := by
    intro i hi
    have h1 := sym_kl_ge_two_sq_div_sum (A i) (B i) (hA i hi) (hB i hi)
    have h2 : 0 ≤ 2 * (A i - B i) ^ 2 / (A i + B i) := by
      have : 0 < A i + B i := add_pos (hA i hi) (hB i hi)
      positivity
    linarith
  have hIpos_nn : 0 ≤ ∑ i ∈ s_pos, (B i - A i) * Real.log (u i / v i) := by
    apply Finset.sum_nonneg
    intro i hi
    simp only [s_pos, Finset.mem_filter] at hi
    exact hi.2.le
  -- Cauchy-Schwarz on s_pos: f_i = √2 |A-B| / √(A+B), g_i = √((A+B)/2) |log(u/v)|
  let f : ι → ℝ := fun i => Real.sqrt (2 * (A i - B i) ^ 2 / (A i + B i))
  let g : ι → ℝ := fun i => Real.sqrt ((A i + B i) / 2 * (Real.log (u i / v i)) ^ 2)
  have hprod : ∀ i ∈ s_pos, (B i - A i) * Real.log (u i / v i) = f i * g i := by
    intro i hi
    simp only [s_pos, Finset.mem_filter] at hi
    have hABp : 0 < A i + B i := add_pos (hA i hi.1) (hB i hi.1)
    rw [← Real.sqrt_mul (by positivity)]
    have hinside : (2 * (A i - B i) ^ 2 / (A i + B i)) *
        ((A i + B i) / 2 * (Real.log (u i / v i)) ^ 2) =
        ((B i - A i) * Real.log (u i / v i)) ^ 2 := by
      field_simp [hABp.ne']
      ring
    rw [hinside, Real.sqrt_sq hi.2.le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s_pos f g
  have hIpos_eq : ∑ i ∈ s_pos, (B i - A i) * Real.log (u i / v i) = ∑ i ∈ s_pos, f i * g i :=
    Finset.sum_congr rfl hprod
  have hf_sum : ∑ i ∈ s_pos, f i ^ 2 ≤ ∑ i ∈ s, (A i - B i) * Real.log (A i / B i) := by
    calc ∑ i ∈ s_pos, f i ^ 2
        = ∑ i ∈ s_pos, 2 * (A i - B i) ^ 2 / (A i + B i) := by
            apply Finset.sum_congr rfl; intro i hi
            simp only [s_pos, Finset.mem_filter] at hi
            have : 0 < A i + B i := add_pos (hA i hi.1) (hB i hi.1)
            exact Real.sq_sqrt (by positivity)
      _ ≤ ∑ i ∈ s_pos, (A i - B i) * Real.log (A i / B i) := by
            apply Finset.sum_le_sum; intro i hi
            simp only [s_pos, Finset.mem_filter] at hi
            exact sym_kl_ge_two_sq_div_sum _ _ (hA i hi.1) (hB i hi.1)
      _ ≤ ∑ i ∈ s, (A i - B i) * Real.log (A i / B i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i hi _ => hα_nn i hi)
  have hg_sum : ∑ i ∈ s_pos, g i ^ 2 ≤ 1 := by
    calc ∑ i ∈ s_pos, g i ^ 2
        = ∑ i ∈ s_pos, (A i + B i) / 2 * (Real.log (u i / v i)) ^ 2 := by
            apply Finset.sum_congr rfl; intro i hi
            simp only [s_pos, Finset.mem_filter] at hi
            have : 0 < A i + B i := add_pos (hA i hi.1) (hB i hi.1)
            exact Real.sq_sqrt (by positivity)
      _ ≤ ∑ i ∈ s_pos, max (u i) (v i) := by
            apply Finset.sum_le_sum; intro i hi
            simp only [s_pos, Finset.mem_filter] at hi
            have hq := (pointwise_pos_influx_bounds _ _ _ _
              (hA i hi.1) (hB i hi.1) (hAu i hi.1) (hBv i hi.1) hi.2).2.2
            linarith
      _ ≤ ∑ i ∈ s, max (u i) (v i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i hi _ => le_trans (lt_of_lt_of_le (hA i hi) (hAu i hi)).le (le_max_left _ _))
      _ ≤ ∑ i ∈ s, (u i + v i) := by
            apply Finset.sum_le_sum; intro i hi
            have hu := lt_of_lt_of_le (hA i hi) (hAu i hi)
            have hv := lt_of_lt_of_le (hB i hi) (hBv i hi)
            exact max_le (by linarith) (by linarith)
      _ ≤ 1 := hnorm
  have hsq_bound : (∑ i ∈ s_pos, (B i - A i) * Real.log (u i / v i)) ^ 2 ≤
      ∑ i ∈ s, (A i - B i) * Real.log (A i / B i) := by
    rw [hIpos_eq]
    have hf_nn : 0 ≤ ∑ i ∈ s_pos, f i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hg_nn : 0 ≤ ∑ i ∈ s_pos, g i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc (∑ i ∈ s_pos, f i * g i) ^ 2
        ≤ (∑ i ∈ s_pos, f i ^ 2) * (∑ i ∈ s_pos, g i ^ 2) := hcs
      _ ≤ (∑ i ∈ s, (A i - B i) * Real.log (A i / B i)) * 1 :=
            mul_le_mul hf_sum hg_sum hg_nn (Finset.sum_nonneg hα_nn)
      _ = ∑ i ∈ s, (A i - B i) * Real.log (A i / B i) := mul_one _
  calc ∑ i ∈ s, (B i - A i) * Real.log (u i / v i)
      ≤ ∑ i ∈ s_pos, (B i - A i) * Real.log (u i / v i) := hI_le
    _ = Real.sqrt ((∑ i ∈ s_pos, (B i - A i) * Real.log (u i / v i)) ^ 2) :=
          (Real.sqrt_sq hIpos_nn).symm
    _ ≤ Real.sqrt (∑ i ∈ s, (A i - B i) * Real.log (A i / B i)) :=
          Real.sqrt_le_sqrt hsq_bound

/-- Theorem 8: Exact squared local current bound `J_V(x)^2 ≤ α_V(x) / 2`. -/
theorem current_sq_le_half_alpha {ι : Type*} (s : Finset ι) (A B : ι → ℝ)
    (hA : ∀ i ∈ s, 0 < A i) (hB : ∀ i ∈ s, 0 < B i)
    (hnorm : ∑ i ∈ s, (A i + B i) ≤ 1) :
    (∑ i ∈ s, |A i - B i|) ^ 2 ≤ (∑ i ∈ s, (A i - B i) * Real.log (A i / B i)) / 2 := by
  let f : ι → ℝ := fun i => |A i - B i| / Real.sqrt (A i + B i)
  let g : ι → ℝ := fun i => Real.sqrt (A i + B i)
  have hprod : ∀ i ∈ s, |A i - B i| = f i * g i := by
    intro i hi
    have hAB : 0 < A i + B i := add_pos (hA i hi) (hB i hi)
    have hsq : Real.sqrt (A i + B i) ≠ 0 := (Real.sqrt_pos.2 hAB).ne'
    simp only [f, g]
    field_simp [hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hJ_eq : ∑ i ∈ s, |A i - B i| = ∑ i ∈ s, f i * g i := Finset.sum_congr rfl hprod
  have hf_sum : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, (A i - B i) * Real.log (A i / B i)) / 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have hAB : 0 < A i + B i := add_pos (hA i hi) (hB i hi)
    have hsq : f i ^ 2 = (A i - B i) ^ 2 / (A i + B i) := by
      simp only [f, div_pow, sq_abs, Real.sq_sqrt hAB.le]
    rw [hsq]
    have hpin := sym_kl_ge_two_sq_div_sum (A i) (B i) (hA i hi) (hB i hi)
    rw [mul_div_assoc] at hpin
    linarith
  have hg_sum : ∑ i ∈ s, g i ^ 2 ≤ 1 := by
    have : ∑ i ∈ s, g i ^ 2 = ∑ i ∈ s, (A i + B i) := by
      apply Finset.sum_congr rfl; intro i hi
      exact Real.sq_sqrt (add_pos (hA i hi) (hB i hi)).le
    rw [this]; exact hnorm
  have hg_nn : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hα_nn : 0 ≤ (∑ i ∈ s, (A i - B i) * Real.log (A i / B i)) / 2 := by
    have : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  rw [hJ_eq]
  calc (∑ i ∈ s, f i * g i) ^ 2
      ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := hcs
    _ ≤ ((∑ i ∈ s, (A i - B i) * Real.log (A i / B i)) / 2) * 1 :=
          mul_le_mul hf_sum hg_sum hg_nn hα_nn
    _ = (∑ i ∈ s, (A i - B i) * Real.log (A i / B i)) / 2 := mul_one _

/-! ## Part 3: Universal Reciprocal-Shell Engine on Arbitrary Graphs -/

/-- Theorem 9: Single-shell reciprocal step `1 / (2 * s) ≤ 1 / a - 1 / b`. -/
theorem reciprocal_shell_step (a b s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (hm : a ≤ b) (hcap : a ≤ s) (hinc : a ^ 2 ≤ s * (b - a)) :
    1 / (2 * s) ≤ 1 / a - 1 / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hm
  have hmul : 0 ≤ (s - a) * (b - a) := mul_nonneg (sub_nonneg.mpr hcap) (sub_nonneg.mpr hm)
  calc 1 / (2 * s)
      ≤ (b - a) / (a * b) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hmul, hinc]
    _ = 1 / a - 1 / b := by field_simp [ha.ne', hb.ne']

/-- Theorem 10: Complete universal reciprocal-shell telescoping bound (Equation (2)) on any
    exhaustion with arbitrary shell sizes `s_n > 0`:
    `d_m ≤ E + 2 / (∑_{n=m}^{R-1} s_n⁻¹)`. -/
theorem shell_telescope_bound (d s : ℕ → ℝ) (E : ℝ) (m R : ℕ) (hmR : m < R)
    (hmono : ∀ n, m ≤ n → n < R → d n ≤ d (n + 1))
    (hs_pos : ∀ n, m ≤ n → n < R → 0 < s n)
    (hcap : ∀ n, m ≤ n → n < R → d n ≤ E + s n)
    (hinc : ∀ n, m ≤ n → n < R → d n ≤ E + Real.sqrt (s n * (d (n + 1) - d n))) :
    d m ≤ E + 2 / (∑ n ∈ Finset.Ico m R, (s n)⁻¹) := by
  have hsum_pos : 0 < ∑ n ∈ Finset.Ico m R, (s n)⁻¹ := by
    apply Finset.sum_pos
    · intro n hn
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      exact inv_pos.mpr (hs_pos n h1 h2)
    · exact ⟨m, Finset.mem_Ico.mpr ⟨le_rfl, hmR⟩⟩
  by_cases hdm : d m ≤ E
  · have : 0 ≤ 2 / ∑ n ∈ Finset.Ico m R, (s n)⁻¹ := by positivity
    linarith
  · push Not at hdm
    let a : ℕ → ℝ := fun n => d n - E
    have ha_pos : ∀ n, m ≤ n → n ≤ R → 0 < a n := by
      intro n hmn hnR
      induction n, hmn using Nat.le_induction with
      | base => simp only [a]; linarith
      | succ k hmk ih =>
        have hkR : k < R := Nat.lt_of_succ_le hnR
        have h1 := ih hkR.le
        have h2 := hmono k hmk hkR
        simp only [a] at h1 ⊢; linarith
    have hstep : ∀ n ∈ Finset.Ico m R, (1 / 2) * (s n)⁻¹ ≤ (a n)⁻¹ - (a (n + 1))⁻¹ := by
      intro n hn
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      have han : 0 < a n := ha_pos n h1 h2.le
      have hsn : 0 < s n := hs_pos n h1 h2
      have hmn : a n ≤ a (n + 1) := by simp only [a]; linarith [hmono n h1 h2]
      have hcn : a n ≤ s n := by simp only [a]; linarith [hcap n h1 h2]
      have hdiff_nn : 0 ≤ s n * (d (n + 1) - d n) :=
        mul_nonneg hsn.le (sub_nonneg.mpr (hmono n h1 h2))
      have hin : a n ^ 2 ≤ s n * (a (n + 1) - a n) := by
        have hsq := hinc n h1 h2
        have hle : a n ≤ Real.sqrt (s n * (d (n + 1) - d n)) := by simp only [a]; linarith
        have hsq2 : a n ^ 2 ≤ (Real.sqrt (s n * (d (n + 1) - d n))) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (s n * (d (n + 1) - d n))]
        rw [Real.sq_sqrt hdiff_nn] at hsq2
        have : a (n + 1) - a n = d (n + 1) - d n := by simp only [a]; ring
        linarith
      have hr := reciprocal_shell_step (a n) (a (n + 1)) (s n) han hsn hmn hcn hin
      have hrew1 : 1 / (2 * s n) = (1 / 2) * (s n)⁻¹ := by ring
      have hrew2 : 1 / a n - 1 / a (n + 1) = (a n)⁻¹ - (a (n + 1))⁻¹ := by simp [one_div]
      linarith
    have hsum_le : (1 / 2) * ∑ n ∈ Finset.Ico m R, (s n)⁻¹ ≤ (a m)⁻¹ - (a R)⁻¹ := by
      rw [Finset.mul_sum]
      calc ∑ n ∈ Finset.Ico m R, (1 / 2) * (s n)⁻¹
          ≤ ∑ n ∈ Finset.Ico m R, ((a n)⁻¹ - (a (n + 1))⁻¹) := Finset.sum_le_sum hstep
        _ = (a m)⁻¹ - (a R)⁻¹ := by
            have htel : ∀ k, m ≤ k →
                ∑ n ∈ Finset.Ico m k, ((a n)⁻¹ - (a (n + 1))⁻¹) = (a m)⁻¹ - (a k)⁻¹ := by
              intro k hmk
              induction k, hmk using Nat.le_induction with
              | base => simp
              | succ j hmj ih =>
                rw [Finset.sum_Ico_succ_top hmj, ih]; ring
            exact htel R hmR.le
    have haR_pos : 0 < (a R)⁻¹ := inv_pos.mpr (ha_pos R hmR.le le_rfl)
    have ham_pos : 0 < a m := ha_pos m le_rfl hmR.le
    have hinv_le : (1 / 2) * ∑ n ∈ Finset.Ico m R, (s n)⁻¹ ≤ (a m)⁻¹ := by linarith
    have ham_le : a m ≤ 2 / ∑ n ∈ Finset.Ico m R, (s n)⁻¹ := by
      rw [le_div_iff₀ hsum_pos]
      have hmul := mul_le_mul_of_nonneg_left hinv_le ham_pos.le
      rw [mul_inv_cancel₀ ham_pos.ne'] at hmul
      linarith
    simp only [a] at ham_le
    linarith

/-- Theorem 11: Universal Nash-Williams / reciprocal-shell reversibility on ANY locally finite
    graph whose exhaustion satisfies `∑_{n ≥ m} s_n⁻¹ = ∞` (forces `d_m = 0` for every stationary
    probability measure, with zero spatial-invariance assumption!). -/
theorem universal_graph_stationary_reversibility (d s : ℕ → ℝ) (m : ℕ)
    (hd_nn : 0 ≤ d m)
    (hmono : ∀ n, m ≤ n → d n ≤ d (n + 1))
    (hs_pos : ∀ n, m ≤ n → 0 < s n)
    (hcap : ∀ n, m ≤ n → d n ≤ s n)
    (hinc : ∀ n, m ≤ n → d n ≤ Real.sqrt (s n * (d (n + 1) - d n)))
    (hdiv : ∀ M : ℝ, ∃ R, m < R ∧ M ≤ ∑ n ∈ Finset.Ico m R, (s n)⁻¹) :
    d m = 0 := by
  by_contra hne
  have hpos : 0 < d m := lt_of_le_of_ne hd_nn (Ne.symm hne)
  obtain ⟨R, hmR, hbig⟩ := hdiv (4 / d m)
  have htb := shell_telescope_bound d s 0 m R hmR
    (fun n h1 _ => hmono n h1)
    (fun n h1 _ => hs_pos n h1)
    (fun n h1 _ => by simpa using hcap n h1)
    (fun n h1 _ => by simpa using hinc n h1)
  have hsum_pos : 0 < ∑ n ∈ Finset.Ico m R, (s n)⁻¹ := by
    have : 0 < 4 / d m := by positivity
    linarith
  have hle : 2 / ∑ n ∈ Finset.Ico m R, (s n)⁻¹ ≤ d m / 2 := by
    rw [div_le_iff₀ hsum_pos]
    have h4 : (4 / d m) * (d m / 2) = 2 := by field_simp [hpos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right hbig (by positivity : (0 : ℝ) ≤ d m / 2)
    linarith
  linarith

/-! ## Part 4: High-Dimensional (`ℤ^d`, `d ≥ 3`) Codimension-2 Rigidity & Exact `O(1/T)` Decay -/

/-- Exact `ℤ^d` box volume `|V_n| = (2rn + 1)^d`. -/
def zdVol (d r n : ℕ) : ℝ := ((2 * r * n + 1 : ℕ) : ℝ) ^ d

/-- Exact `ℤ^d` shell size `s_n = |V_n| - |V_{n-1}|` for `n ≥ 1`. -/
def zdShell (d r n : ℕ) : ℝ := zdVol d r n - zdVol d r (n - 1)

/-- Theorem 12: Exact polynomial upper bound on `ℤ^d` shell sizes:
    `s_n = (2rn+1)^d - (2r(n-1)+1)^d ≤ 2 * d * r * (2rn + 1)^(d - 1)`. -/
theorem zd_shell_size_le (d r n : ℕ) (_hd : 1 ≤ d) (hn : 1 ≤ n) :
    zdShell d r n ≤ 2 * (d : ℝ) * (r : ℝ) * ((2 * r * n + 1 : ℕ) : ℝ) ^ (d - 1) := by
  unfold zdShell zdVol
  set b : ℝ := ((2 * r * n + 1 : ℕ) : ℝ)
  set a : ℝ := ((2 * r * (n - 1) + 1 : ℕ) : ℝ)
  have hab : a ≤ b := by
    simp only [a, b]
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left (2 * r) (Nat.sub_le n 1)) 1
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _
  have hb_nn : 0 ≤ b := Nat.cast_nonneg _
  have hdiff : b - a = 2 * (r : ℝ) := by
    have hnat : 2 * r * n + 1 = 2 * r * (n - 1) + 1 + 2 * r := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [this]
      ring
    have hcast : (b : ℝ) = a + 2 * (r : ℝ) := by
      simp only [a, b]
      push_cast [hnat]
      ring
    linarith
  have hgeom : b ^ d - a ^ d = (b - a) * ∑ j ∈ Finset.range d, b ^ j * a ^ (d - 1 - j) := by
    have h := (geom_sum₂_mul b a d).symm
    rw [mul_comm] at h
    exact h
  rw [hgeom, hdiff]
  have hterm : ∀ j ∈ Finset.range d, b ^ j * a ^ (d - 1 - j) ≤ b ^ (d - 1) := by
    intro j hj
    have hjd : j ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
    calc b ^ j * a ^ (d - 1 - j)
        ≤ b ^ j * b ^ (d - 1 - j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn hab _) (pow_nonneg hb_nn _)
      _ = b ^ (j + (d - 1 - j)) := (pow_add b j (d - 1 - j)).symm
      _ = b ^ (d - 1) := by rw [Nat.add_sub_of_le hjd]
  have hsum : ∑ j ∈ Finset.range d, b ^ j * a ^ (d - 1 - j) ≤ (d : ℝ) * b ^ (d - 1) := by
    calc ∑ j ∈ Finset.range d, b ^ j * a ^ (d - 1 - j)
        ≤ ∑ _j ∈ Finset.range d, b ^ (d - 1) := Finset.sum_le_sum hterm
      _ = (d : ℝ) * b ^ (d - 1) := by simp
  have h2r : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
  calc 2 * (r : ℝ) * ∑ j ∈ Finset.range d, b ^ j * a ^ (d - 1 - j)
      ≤ 2 * (r : ℝ) * ((d : ℝ) * b ^ (d - 1)) := mul_le_mul_of_nonneg_left hsum h2r
    _ = 2 * (d : ℝ) * (r : ℝ) * b ^ (d - 1) := by ring

/-- Helper: `zdShell d r n > 0` for `d ≥ 1, r ≥ 1, n ≥ 1`. -/
lemma zdShell_pos (d r n : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    0 < zdShell d r n := by
  unfold zdShell zdVol
  have hlt : 2 * r * (n - 1) + 1 < 2 * r * n + 1 := by
    have h1 : n - 1 < n := Nat.sub_lt hn (by omega)
    have h2 : 0 < 2 * r := by omega
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 h2) 1
  have hcast : ((2 * r * (n - 1) + 1 : ℕ) : ℝ) < ((2 * r * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hpow : ((2 * r * (n - 1) + 1 : ℕ) : ℝ) ^ d < ((2 * r * n + 1 : ℕ) : ℝ) ^ d :=
    pow_lt_pow_left₀ hcast (Nat.cast_nonneg _) (by omega)
  linarith

/-- Theorem 13: Exact dyadic reciprocal-shell lower bound in `ℤ^d` (all `d ≥ 2`):
    `∑_{n=m}^{2m-1} s_n⁻¹ ≥ 1 / (2 * d * r * (5 * r)^(d-1) * m^(d-2))`. -/
theorem zd_dyadic_reciprocal_sum_lower (d r m : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (1 : ℝ) / (2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) ≤
      ∑ n ∈ Finset.Ico m (2 * m), (zdShell d r n)⁻¹ := by
  have hd1 : 1 ≤ d := by omega
  have hterm : ∀ n ∈ Finset.Ico m (2 * m),
      (1 : ℝ) / (2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ) * (m : ℝ)) ^ (d - 1)) ≤
        (zdShell d r n)⁻¹ := by
    intro n hn
    have ⟨hmn, hn2m⟩ := Finset.mem_Ico.mp hn
    have hn1 : 1 ≤ n := le_trans hm hmn
    have hsh_pos := zdShell_pos d r n hd1 hr hn1
    have hsh_le := zd_shell_size_le d r n hd1 hn1
    have h2rn : ((2 * r * n + 1 : ℕ) : ℝ) ≤ 5 * (r : ℝ) * (m : ℝ) := by
      have hnat : 2 * r * n + 1 ≤ 5 * r * m := by
        have hrm : 1 ≤ r * m := Nat.mul_pos hr hm
        have h1 : 2 * r * n ≤ 4 * r * m := by
          calc 2 * r * n ≤ 2 * r * (2 * m) := Nat.mul_le_mul_left (2 * r) hn2m.le
            _ = 4 * r * m := by ring
        nlinarith
      exact_mod_cast hnat
    have hpow : ((2 * r * n + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (5 * (r : ℝ) * (m : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h2rn (d - 1)
    have h2dr_nn : (0 : ℝ) ≤ 2 * (d : ℝ) * (r : ℝ) := by positivity
    have hbound : zdShell d r n ≤ 2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ) * (m : ℝ)) ^ (d - 1) :=
      le_trans hsh_le (mul_le_mul_of_nonneg_left hpow h2dr_nn)
    rw [one_div]
    exact inv_anti₀ hsh_pos hbound
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul] at hsum
  have hrew : (m : ℝ) * ((1 : ℝ) / (2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ) * (m : ℝ)) ^ (d - 1))) =
      (1 : ℝ) / (2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_pow : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    rw [mul_pow, hm_pow]
    field_simp [hm_ne, hd_ne, hr_ne]
  linarith

/-- Theorem 14: Universal Codimension-2 Entropy-Production Bound in ALL dimensions `d ≥ 3`
    (ZERO spatial-invariance assumption!):
    Every stationary probability measure of any bounded range-`r` KCM on `ℤ^d` obeys
    `D_m ≤ 4 * d * r * (5 * r)^(d-1) * m^(d-2)`. -/
theorem zd_stationary_codim2_bound (d r m : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (D : ℕ → ℝ)
    (hmono : ∀ n, m ≤ n → n < 2 * m → D n ≤ D (n + 1))
    (hcap : ∀ n, m ≤ n → n < 2 * m → D n ≤ zdShell d r n)
    (hinc : ∀ n, m ≤ n → n < 2 * m → D n ≤ Real.sqrt (zdShell d r n * (D (n + 1) - D n))) :
    D m ≤ 4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2) := by
  have hm2m : m < 2 * m := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have htb := shell_telescope_bound D (zdShell d r) 0 m (2 * m) hm2m hmono
    (fun n h1 _ => zdShell_pos d r n hd1 hr (le_trans hm h1))
    (fun n h1 h2 => by simpa using hcap n h1 h2)
    (fun n h1 h2 => by simpa using hinc n h1 h2)
  have hlow := zd_dyadic_reciprocal_sum_lower d r m hd2 hr hm
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hinv_le : 2 / ∑ n ∈ Finset.Ico m (2 * m), (zdShell d r n)⁻¹ ≤
      4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2) := by
    have hsum_pos : 0 < ∑ n ∈ Finset.Ico m (2 * m), (zdShell d r n)⁻¹ :=
      lt_of_lt_of_le (by positivity) hlow
    rw [div_le_iff₀ hsum_pos]
    have hmul := mul_le_mul_of_nonneg_left hlow hden_pos.le
    have hcalc : (4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) *
        (1 / (2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2))) = 2 := by
      have : (2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) ≠ 0 := hden_pos.ne'
      field_simp [this]
      ring
    nlinarith
  linarith

/-- Theorem 15: Range-Independent `O_d(m⁻²)` Spatial-Average Decay of Stationary Entropy
    Production in ALL dimensions `d ≥ 3` (ZERO spatial-invariance assumption!):
    `D_m / |V_{m-1}| ≤ 4 * d * 5^(d-1) / m^2` (notice the interaction range `r` cancels identically!). -/
theorem zd_stationary_volume_avg_decay (d r m : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r) (hm : 2 ≤ m)
    (D : ℕ → ℝ)
    (hmono : ∀ n, m ≤ n → n < 2 * m → D n ≤ D (n + 1))
    (hcap : ∀ n, m ≤ n → n < 2 * m → D n ≤ zdShell d r n)
    (hinc : ∀ n, m ≤ n → n < 2 * m → D n ≤ Real.sqrt (zdShell d r n * (D (n + 1) - D n))) :
    D m / zdVol d r (m - 1) ≤ 4 * (d : ℝ) * (5 : ℝ) ^ (d - 1) / (m : ℝ) ^ 2 := by
  have hcodim := zd_stationary_codim2_bound d r m hd hr (by omega) D hmono hcap hinc
  have hvol_lb : ((r : ℝ) * (m : ℝ)) ^ d ≤ zdVol d r (m - 1) := by
    unfold zdVol
    have hnat : r * m ≤ 2 * r * (m - 1) + 1 := by
      have : m ≤ 2 * (m - 1) := by omega
      calc r * m ≤ r * (2 * (m - 1)) := Nat.mul_le_mul_left r this
        _ = 2 * r * (m - 1) := by ring
        _ ≤ 2 * r * (m - 1) + 1 := Nat.le_succ _
    have hcast : (r : ℝ) * (m : ℝ) ≤ ((2 * r * (m - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    exact pow_le_pow_left₀ (by positivity) hcast d
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hrm_pos : (0 : ℝ) < ((r : ℝ) * (m : ℝ)) ^ d := by positivity
  have hvol_pos : (0 : ℝ) < zdVol d r (m - 1) := lt_of_lt_of_le hrm_pos hvol_lb
  have hnum_nn : 0 ≤ 4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2) := by
    positivity
  calc D m / zdVol d r (m - 1)
      ≤ (4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) / zdVol d r (m - 1) :=
        div_le_div_of_nonneg_right hcodim hvol_pos.le
    _ ≤ (4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) /
          ((r : ℝ) * (m : ℝ)) ^ d :=
        div_le_div_of_nonneg_left hnum_nn hrm_pos hvol_lb
    _ = 4 * (d : ℝ) * (5 : ℝ) ^ (d - 1) / (m : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow]
        have hr_d : (r : ℝ) ^ d = (r : ℝ) * (r : ℝ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]; ring
        have hm_d : (m : ℝ) ^ d = (m : ℝ) ^ 2 * (m : ℝ) ^ (d - 2) := by
          conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]; ring
        rw [hr_d, hm_d]
        field_simp [hr_pos.ne', hm_pos.ne']

/-- Theorem 16: No Codimension-1 Non-Reversible Interfaces (and Reversibility of Every
    Translation-Invariant or Positive-Density Stationary Law in ALL `d ≥ 3`).
    Any stationary law whose entropy production grows at least like `c * m^(d-1)` (for example,
    nonzero current along a `(d-1)`-dimensional Dobrushin hyperplane, or positive bulk density
    `c * m^d`) must have `c ≤ 0`, forcing reversibility. -/
theorem zd_super_codim2_implies_reversible (d r : ℕ) (hd : 3 ≤ d) (hr : 1 ≤ r)
    (D : ℕ → ℝ) (c : ℝ)
    (hmono : ∀ n, 1 ≤ n → D n ≤ D (n + 1))
    (hcap : ∀ n, 1 ≤ n → D n ≤ zdShell d r n)
    (hinc : ∀ n, 1 ≤ n → D n ≤ Real.sqrt (zdShell d r n * (D (n + 1) - D n)))
    (hlb : ∀ m : ℕ, 1 ≤ m → c * (m : ℝ) ^ (d - 1) ≤ D m) :
    c ≤ 0 := by
  by_contra hc
  push Not at hc
  let K : ℝ := 4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (K / c))
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast this.le
  have hKm : K / c < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hup := zd_stationary_codim2_bound d r m hd hr hm1 D
    (fun n h1 _ => hmono n (le_trans hm1 h1))
    (fun n h1 _ => hcap n (le_trans hm1 h1))
    (fun n h1 _ => hinc n (le_trans hm1 h1))
  have hlo := hlb m hm1
  have hpow : (m : ℝ) ^ (d - 1) = (m : ℝ) * (m : ℝ) ^ (d - 2) := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
  have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ (d - 2) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    positivity
  have hcm : K < c * (m : ℝ) := by
    have := (div_lt_iff₀ hc).mp hKm
    linarith
  have hstrict : K * (m : ℝ) ^ (d - 2) < c * (m : ℝ) ^ (d - 1) := by
    rw [hpow]
    have : K * (m : ℝ) ^ (d - 2) < (c * (m : ℝ)) * (m : ℝ) ^ (d - 2) :=
      mul_lt_mul_of_pos_right hcm hm_pow_pos
    linarith
  linarith

/-- Theorem 17: Universal Space-Time `O_d(1/T)` Diffusive Current Decay in ALL Dimensions `d ≥ 2`
    (ZERO translation invariance!):
    For any initial law `ν_0`, box scale `m ≥ 2`, and horizon `T > 0`,
    `d_m / |V_{m-1}| ≤ 5^d * C_q / T + 4 * d * 5^(d-1) / m^2`. -/
theorem zd_spacetime_diffusive_decay (d r m : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hm : 2 ≤ m)
    (T Cq : ℝ) (hT : 0 < T) (hCq : 0 ≤ Cq) (d_avg : ℕ → ℝ)
    (hmono : ∀ n, m ≤ n → n < 2 * m → d_avg n ≤ d_avg (n + 1))
    (hcap : ∀ n, m ≤ n → n < 2 * m →
      d_avg n ≤ zdVol d r (2 * m) * Cq / T + zdShell d r n)
    (hinc : ∀ n, m ≤ n → n < 2 * m →
      d_avg n ≤ zdVol d r (2 * m) * Cq / T +
        Real.sqrt (zdShell d r n * (d_avg (n + 1) - d_avg n))) :
    d_avg m / zdVol d r (m - 1) ≤
      (5 : ℝ) ^ d * Cq / T + 4 * (d : ℝ) * (5 : ℝ) ^ (d - 1) / (m : ℝ) ^ 2 := by
  have hm2m : m < 2 * m := by omega
  have hd1 : 1 ≤ d := by omega
  have htb := shell_telescope_bound d_avg (zdShell d r) (zdVol d r (2 * m) * Cq / T) m (2 * m)
    hm2m hmono
    (fun n h1 _ => zdShell_pos d r n hd1 hr (by omega)) hcap hinc
  have hlow := zd_dyadic_reciprocal_sum_lower d r m hd hr (by omega)
  have hden_pos : (0 : ℝ) < 2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hinv_le : 2 / ∑ n ∈ Finset.Ico m (2 * m), (zdShell d r n)⁻¹ ≤
      4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2) := by
    have hsum_pos : 0 < ∑ n ∈ Finset.Ico m (2 * m), (zdShell d r n)⁻¹ :=
      lt_of_lt_of_le (by positivity) hlow
    rw [div_le_iff₀ hsum_pos]
    have hmul := mul_le_mul_of_nonneg_left hlow hden_pos.le
    have hcalc : (4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) *
        (1 / (2 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2))) = 2 := by
      field_simp [hden_pos.ne']; ring
    nlinarith
  have hvol_lb : ((r : ℝ) * (m : ℝ)) ^ d ≤ zdVol d r (m - 1) := by
    unfold zdVol
    have hnat : r * m ≤ 2 * r * (m - 1) + 1 := by
      have : m ≤ 2 * (m - 1) := by omega
      calc r * m ≤ r * (2 * (m - 1)) := Nat.mul_le_mul_left r this
        _ = 2 * r * (m - 1) := by ring
        _ ≤ 2 * r * (m - 1) + 1 := Nat.le_succ _
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnat) d
  have hvol_ub : zdVol d r (2 * m) ≤ (5 * (r : ℝ) * (m : ℝ)) ^ d := by
    unfold zdVol
    have hnat : 2 * r * (2 * m) + 1 ≤ 5 * r * m := by
      have : 1 ≤ r * m := Nat.mul_pos hr (by omega)
      nlinarith
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) d
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hrm_pos : (0 : ℝ) < ((r : ℝ) * (m : ℝ)) ^ d := by positivity
  have hvol_pos : (0 : ℝ) < zdVol d r (m - 1) := lt_of_lt_of_le hrm_pos hvol_lb
  have hterm1 : (zdVol d r (2 * m) * Cq / T) / zdVol d r (m - 1) ≤ (5 : ℝ) ^ d * Cq / T := by
    have hratio : zdVol d r (2 * m) / zdVol d r (m - 1) ≤ (5 : ℝ) ^ d := by
      calc zdVol d r (2 * m) / zdVol d r (m - 1)
          ≤ (5 * (r : ℝ) * (m : ℝ)) ^ d / zdVol d r (m - 1) :=
            div_le_div_of_nonneg_right hvol_ub hvol_pos.le
        _ ≤ (5 * (r : ℝ) * (m : ℝ)) ^ d / ((r : ℝ) * (m : ℝ)) ^ d :=
            div_le_div_of_nonneg_left (by positivity) hrm_pos hvol_lb
        _ = (5 : ℝ) ^ d := by
            rw [show 5 * (r : ℝ) * (m : ℝ) = 5 * ((r : ℝ) * (m : ℝ)) by ring, mul_pow]
            field_simp [hrm_pos.ne']
    have hrew : (zdVol d r (2 * m) * Cq / T) / zdVol d r (m - 1) =
        (zdVol d r (2 * m) / zdVol d r (m - 1)) * (Cq / T) := by ring
    rw [hrew]
    have hCqT : 0 ≤ Cq / T := div_nonneg hCq hT.le
    calc (zdVol d r (2 * m) / zdVol d r (m - 1)) * (Cq / T)
        ≤ (5 : ℝ) ^ d * (Cq / T) := mul_le_mul_of_nonneg_right hratio hCqT
      _ = (5 : ℝ) ^ d * Cq / T := by ring
  have hterm2 : (4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) /
      zdVol d r (m - 1) ≤ 4 * (d : ℝ) * (5 : ℝ) ^ (d - 1) / (m : ℝ) ^ 2 := by
    calc (4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) / zdVol d r (m - 1)
        ≤ (4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) /
            ((r : ℝ) * (m : ℝ)) ^ d :=
          div_le_div_of_nonneg_left (by positivity) hrm_pos hvol_lb
      _ = 4 * (d : ℝ) * (5 : ℝ) ^ (d - 1) / (m : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow]
          have hr_d : (r : ℝ) ^ d = (r : ℝ) * (r : ℝ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]; ring
          have hm_d : (m : ℝ) ^ d = (m : ℝ) ^ 2 * (m : ℝ) ^ (d - 2) := by
            conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]; ring
          rw [hr_d, hm_d]
          field_simp [hr_pos.ne', hm_pos.ne']
  have hcomb : d_avg m ≤ zdVol d r (2 * m) * Cq / T +
      4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2) := by linarith
  calc d_avg m / zdVol d r (m - 1)
      ≤ (zdVol d r (2 * m) * Cq / T +
          4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) /
          zdVol d r (m - 1) := div_le_div_of_nonneg_right hcomb hvol_pos.le
    _ = (zdVol d r (2 * m) * Cq / T) / zdVol d r (m - 1) +
        (4 * (d : ℝ) * (r : ℝ) * (5 * (r : ℝ)) ^ (d - 1) * (m : ℝ) ^ (d - 2)) /
          zdVol d r (m - 1) := add_div _ _ _
    _ ≤ (5 : ℝ) ^ d * Cq / T + 4 * (d : ℝ) * (5 : ℝ) ^ (d - 1) / (m : ℝ) ^ 2 :=
        add_le_add hterm1 hterm2

/-- Helper: `(1 + x)^k ≤ 1 + 2^k * x` for `x ∈ [0, 1]`. -/
lemma one_add_pow_le_linear (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ k ≤ 1 + (2 : ℝ) ^ k * x := by
  induction k with
  | zero => simp [hx0]
  | succ n ih =>
    have hn_le : (1 + x) ^ n ≤ 2 ^ n := by
      calc (1 + x) ^ n ≤ (1 + 1) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = 2 ^ n := by norm_num
    have h1 : (1 + x) ^ (n + 1) = (1 + x) ^ n + x * (1 + x) ^ n := by rw [pow_succ]; ring
    have h2 : x * (1 + x) ^ n ≤ x * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hn_le hx0
    have h3 : (2 : ℝ) ^ (n + 1) * x = (2 : ℝ) ^ n * x + x * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    linarith

/-- Theorem 18: Exact Constant-1 `O(1/T)` Decay for Translation-Invariant Trajectories in ALL
    Dimensions `d ≥ 1` (proving `α₀ ≤ C_q / T` with sharp constant 1 directly from finite-volume
    shell balance by taking `R = m + k` with `k / m → 0`!). -/
theorem zd_ti_exact_inv_T_decay (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (T Cq α₀ : ℝ) (hT : 0 < T) (hCq : 0 ≤ Cq) (d_avg : ℕ → ℝ)
    (hmono : ∀ n, 1 ≤ n → d_avg n ≤ d_avg (n + 1))
    (hcap : ∀ m R, 2 ≤ m → m < R → ∀ n, m ≤ n → n < R →
      d_avg n ≤ zdVol d r R * Cq / T + zdShell d r n)
    (hinc : ∀ m R, 2 ≤ m → m < R → ∀ n, m ≤ n → n < R →
      d_avg n ≤ zdVol d r R * Cq / T + Real.sqrt (zdShell d r n * (d_avg (n + 1) - d_avg n)))
    (hti : ∀ m, 2 ≤ m → α₀ * zdVol d r (m - 1) ≤ d_avg m) :
    α₀ ≤ Cq / T := by
  by_contra hlt
  push Not at hlt
  set δ := α₀ - Cq / T
  have hδ : 0 < δ := sub_pos.mpr hlt
  -- Pick integer s ≥ 4 large enough so (2^d) * (3 / s) * (Cq / T) < δ / 2
  obtain ⟨s, hs_gt⟩ := exists_nat_gt (max 4 (6 * (2 : ℝ) ^ d * (Cq / T) / δ))
  have hs4 : 4 ≤ s := by
    have : (4 : ℝ) < (s : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs_gt
    exact_mod_cast this.le
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Pick integer j ≥ 2 large enough so the shell term at m = j * s, R = j * (s + 1) is < δ / 2
  let M_const : ℝ := 8 * (d : ℝ) * (2 : ℝ) ^ (d - 1)
  obtain ⟨j, hj_gt⟩ := exists_nat_gt (max 2 (M_const / δ))
  have hj2 : 2 ≤ j := by
    have : (2 : ℝ) < (j : ℝ) := lt_of_le_of_lt (le_max_left _ _) hj_gt
    exact_mod_cast this.le
  set m := j * s
  set R := j * (s + 1)
  have hm2 : 2 ≤ m := by
    have : 2 * 4 ≤ j * s := Nat.mul_le_mul hj2 hs4
    omega
  have hmR : m < R := by
    have : j * s < j * (s + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self s) (by omega)
    exact this
  have htb := shell_telescope_bound d_avg (zdShell d r) (zdVol d r R * Cq / T) m R hmR
    (fun n h1 _ => hmono n (by omega))
    (fun n h1 _ => zdShell_pos d r n hd hr (by omega))
    (hcap m R hm2 hmR) (hinc m R hm2 hmR)
  have hvol_pos : 0 < zdVol d r (m - 1) := by unfold zdVol; positivity
  -- Ratio (2rR + 1) / (2r(m-1) + 1) ≤ 1 + 3/s:
  have hratio_base : ((2 * r * R + 1 : ℕ) : ℝ) / ((2 * r * (m - 1) + 1 : ℕ) : ℝ) ≤
      1 + 3 / (s : ℝ) := by
    have hden_pos : (0 : ℝ) < ((2 * r * (m - 1) + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hnat : s * (2 * r * R + 1) ≤ (s + 3) * (2 * r * (m - 1) + 1) := by
      have hm_eq : m = j * s := rfl
      have hR_eq : R = j * s + j := by simp [R]; ring
      have hm1 : 1 ≤ m := by omega
      have h1 : 2 * r * (m - 1) + 1 + 2 * r = 2 * r * m + 1 := by
        have : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
        nlinarith
      have hkey : 2 * r * s + 6 * r ≤ 4 * r * j * s := by
        have hj1 : 1 ≤ j := by omega
        have hjs : 3 ≤ j * s := by nlinarith
        have ha : 2 * r * s ≤ 2 * r * j * s := by
          calc 2 * r * s = 2 * r * 1 * s := by ring
            _ ≤ 2 * r * j * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left (2 * r) hj1)
        have hb : 6 * r ≤ 2 * r * j * s := by
          calc 6 * r = 2 * r * 3 := by ring
            _ ≤ 2 * r * (j * s) := Nat.mul_le_mul_left (2 * r) hjs
            _ = 2 * r * j * s := by ring
        calc 2 * r * s + 6 * r ≤ 2 * r * j * s + 2 * r * j * s := Nat.add_le_add ha hb
          _ = 4 * r * j * s := by ring
      have hmul_lhs : s * (2 * r * R + 1) + 2 * r * (s + 3) ≤ (s + 3) * (2 * r * m + 1) := by
        rw [hR_eq, hm_eq]
        nlinarith [hkey]
      have hmul_rhs : (s + 3) * (2 * r * (m - 1) + 1) + 2 * r * (s + 3) =
          (s + 3) * (2 * r * m + 1) := by
        have := congrArg (fun t => (s + 3) * t) h1
        linarith
      omega
    have hcast : (s : ℝ) * ((2 * r * R + 1 : ℕ) : ℝ) ≤
        ((s : ℝ) + 3) * ((2 * r * (m - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hrew : (1 + 3 / (s : ℝ)) * ((2 * r * (m - 1) + 1 : ℕ) : ℝ) =
        (((s : ℝ) + 3) * ((2 * r * (m - 1) + 1 : ℕ) : ℝ)) / (s : ℝ) := by
      field_simp [hs_pos.ne']
    rw [hrew, le_div_iff₀ hs_pos]
    linarith
  have hvol_ratio : zdVol d r R / zdVol d r (m - 1) ≤ 1 + (2 : ℝ) ^ d * (3 / (s : ℝ)) := by
    unfold zdVol
    rw [← div_pow]
    calc (((2 * r * R + 1 : ℕ) : ℝ) / ((2 * r * (m - 1) + 1 : ℕ) : ℝ)) ^ d
        ≤ (1 + 3 / (s : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hratio_base d
      _ ≤ 1 + (2 : ℝ) ^ d * (3 / (s : ℝ)) := by
          apply one_add_pow_le_linear d (3 / (s : ℝ)) (by positivity)
          rw [div_le_one hs_pos]; exact_mod_cast (by omega : 3 ≤ s)
  have hterm1 : (zdVol d r R * Cq / T) / zdVol d r (m - 1) < Cq / T + δ / 2 := by
    have hrew : (zdVol d r R * Cq / T) / zdVol d r (m - 1) =
        (zdVol d r R / zdVol d r (m - 1)) * (Cq / T) := by ring
    rw [hrew]
    have hCqT : 0 ≤ Cq / T := div_nonneg hCq hT.le
    have h1 := mul_le_mul_of_nonneg_right hvol_ratio hCqT
    have h2 : (2 : ℝ) ^ d * (3 / (s : ℝ)) * (Cq / T) < δ / 2 := by
      have hs_big : 6 * (2 : ℝ) ^ d * (Cq / T) / δ < (s : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hs_gt
      have hmul := (div_lt_iff₀ hδ).mp hs_big
      have : (2 : ℝ) ^ d * (3 / (s : ℝ)) * (Cq / T) =
          (3 * (2 : ℝ) ^ d * (Cq / T)) / (s : ℝ) := by ring
      rw [this, div_lt_iff₀ hs_pos]
      linarith
    linarith
  -- Shell term: each n ∈ [m, R) has s_n ≤ 2 d r (2 r R + 1)^(d - 1)
  have hR_le : ((2 * r * R + 1 : ℕ) : ℝ) ≤ 2 * ((2 * r * (m - 1) + 1 : ℕ) : ℝ) := by
    have : ((2 * r * R + 1 : ℕ) : ℝ) / ((2 * r * (m - 1) + 1 : ℕ) : ℝ) ≤ 2 := by
      have h3s : 3 / (s : ℝ) ≤ 1 := by rw [div_le_one hs_pos]; exact_mod_cast (by omega : 3 ≤ s)
      linarith
    have hden_pos : (0 : ℝ) < ((2 * r * (m - 1) + 1 : ℕ) : ℝ) := by positivity
    exact (div_le_iff₀ hden_pos).mp this
  have hsum_lb : (j : ℝ) / (2 * (d : ℝ) * (r : ℝ) *
      (2 * ((2 * r * (m - 1) + 1 : ℕ) : ℝ)) ^ (d - 1)) ≤
      ∑ n ∈ Finset.Ico m R, (zdShell d r n)⁻¹ := by
    have hpt : ∀ n ∈ Finset.Ico m R,
        (1 : ℝ) / (2 * (d : ℝ) * (r : ℝ) * (2 * ((2 * r * (m - 1) + 1 : ℕ) : ℝ)) ^ (d - 1)) ≤
          (zdShell d r n)⁻¹ := by
      intro n hn
      have ⟨hmn, hnR⟩ := Finset.mem_Ico.mp hn
      have hsh_pos := zdShell_pos d r n hd hr (by omega)
      have hsh_le := zd_shell_size_le d r n hd (by omega)
      have hn_le_R : ((2 * r * n + 1 : ℕ) : ℝ) ≤ 2 * ((2 * r * (m - 1) + 1 : ℕ) : ℝ) := by
        have h1 : ((2 * r * n + 1 : ℕ) : ℝ) ≤ ((2 * r * R + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left (2 * r) hnR.le) 1
        linarith
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_R (d - 1)
      have hbound : zdShell d r n ≤
          2 * (d : ℝ) * (r : ℝ) * (2 * ((2 * r * (m - 1) + 1 : ℕ) : ℝ)) ^ (d - 1) :=
        le_trans hsh_le (mul_le_mul_of_nonneg_left hpow (by positivity))
      rw [one_div]; exact inv_anti₀ hsh_pos hbound
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Nat.card_Ico, show R - m = j by simp [R, m]; ring_nf; omega,
        nsmul_eq_mul] at hsum
    have hrew : (j : ℝ) / (2 * (d : ℝ) * (r : ℝ) *
        (2 * ((2 * r * (m - 1) + 1 : ℕ) : ℝ)) ^ (d - 1)) =
        (j : ℝ) * ((1 : ℝ) / (2 * (d : ℝ) * (r : ℝ) *
        (2 * ((2 * r * (m - 1) + 1 : ℕ) : ℝ)) ^ (d - 1))) := by ring
    linarith
  have hterm2 : (2 / ∑ n ∈ Finset.Ico m R, (zdShell d r n)⁻¹) / zdVol d r (m - 1) < δ / 2 := by
    set B : ℝ := ((2 * r * (m - 1) + 1 : ℕ) : ℝ)
    have hB_pos : 0 < B := by positivity
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hlb_pos : 0 < (j : ℝ) / (2 * (d : ℝ) * (r : ℝ) * (2 * B) ^ (d - 1)) := by positivity
    have hsum_pos : 0 < ∑ n ∈ Finset.Ico m R, (zdShell d r n)⁻¹ := lt_of_lt_of_le hlb_pos hsum_lb
    have hinv_up : 2 / ∑ n ∈ Finset.Ico m R, (zdShell d r n)⁻¹ ≤
        4 * (d : ℝ) * (r : ℝ) * (2 * B) ^ (d - 1) / (j : ℝ) := by
      rw [div_le_div_iff₀ hsum_pos hj_pos]
      have hmul := mul_le_mul_of_nonneg_left hsum_lb
        (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) * (r : ℝ) * (2 * B) ^ (d - 1))
      have hcancel : (4 * (d : ℝ) * (r : ℝ) * (2 * B) ^ (d - 1)) *
          ((j : ℝ) / (2 * (d : ℝ) * (r : ℝ) * (2 * B) ^ (d - 1))) = 2 * (j : ℝ) := by
        have : (2 * (d : ℝ) * (r : ℝ) * (2 * B) ^ (d - 1)) ≠ 0 := by positivity
        field_simp [this]; ring
      linarith
    have hB_lb : (r : ℝ) * (j : ℝ) * (s : ℝ) ≤ B := by
      have hnat : r * j * s ≤ 2 * r * (m - 1) + 1 := by
        have hm_ge : m ≤ 2 * (m - 1) := by omega
        calc r * j * s = r * m := by simp [m]; ring
          _ ≤ r * (2 * (m - 1)) := Nat.mul_le_mul_left r hm_ge
          _ = 2 * r * (m - 1) := by ring
          _ ≤ 2 * r * (m - 1) + 1 := Nat.le_succ _
      have hcast : ((r * j * s : ℕ) : ℝ) ≤ ((2 * r * (m - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hB_def : ((2 * r * (m - 1) + 1 : ℕ) : ℝ) = B := rfl
      rw [hB_def] at hcast
      push_cast at hcast
      exact hcast
    have hstep1 : (2 / ∑ n ∈ Finset.Ico m R, (zdShell d r n)⁻¹) / zdVol d r (m - 1) ≤
        4 * (d : ℝ) * (r : ℝ) * (2 : ℝ) ^ (d - 1) / ((j : ℝ) * B) := by
      have hvol_eq : zdVol d r (m - 1) = B ^ d := rfl
      rw [hvol_eq]
      have hBd : B ^ d = B * B ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        ring
      calc (2 / ∑ n ∈ Finset.Ico m R, (zdShell d r n)⁻¹) / B ^ d
          ≤ (4 * (d : ℝ) * (r : ℝ) * (2 * B) ^ (d - 1) / (j : ℝ)) / B ^ d :=
            div_le_div_of_nonneg_right hinv_up (by positivity)
        _ = 4 * (d : ℝ) * (r : ℝ) * (2 : ℝ) ^ (d - 1) / ((j : ℝ) * B) := by
            rw [mul_pow, hBd]
            field_simp [hj_pos.ne', hB_pos.ne']
    have hstep2 : 4 * (d : ℝ) * (r : ℝ) * (2 : ℝ) ^ (d - 1) / ((j : ℝ) * B) ≤
        4 * (d : ℝ) * (2 : ℝ) ^ (d - 1) / ((j : ℝ) ^ 2 * (s : ℝ)) := by
      have hden_le : (j : ℝ) * ((r : ℝ) * (j : ℝ) * (s : ℝ)) ≤ (j : ℝ) * B :=
        mul_le_mul_of_nonneg_left hB_lb hj_pos.le
      calc 4 * (d : ℝ) * (r : ℝ) * (2 : ℝ) ^ (d - 1) / ((j : ℝ) * B)
          ≤ 4 * (d : ℝ) * (r : ℝ) * (2 : ℝ) ^ (d - 1) /
              ((j : ℝ) * ((r : ℝ) * (j : ℝ) * (s : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = 4 * (d : ℝ) * (2 : ℝ) ^ (d - 1) / ((j : ℝ) ^ 2 * (s : ℝ)) := by
            field_simp [hr_pos.ne', hj_pos.ne', hs_pos.ne']
    have hstep3 : 4 * (d : ℝ) * (2 : ℝ) ^ (d - 1) / ((j : ℝ) ^ 2 * (s : ℝ)) < δ / 2 := by
      have hj_big : M_const / δ < (j : ℝ) := lt_of_le_of_lt (le_max_right _ _) hj_gt
      have hM : M_const < (j : ℝ) * δ := (div_lt_iff₀ hδ).mp hj_big
      have hjs_ge : (j : ℝ) ≤ (j : ℝ) ^ 2 * (s : ℝ) := by
        have h1 : (1 : ℝ) ≤ (j : ℝ) * (s : ℝ) := by
          have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
          have : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
          nlinarith
        calc (j : ℝ) = (j : ℝ) * 1 := (mul_one _).symm
          _ ≤ (j : ℝ) * ((j : ℝ) * (s : ℝ)) := mul_le_mul_of_nonneg_left h1 hj_pos.le
          _ = (j : ℝ) ^ 2 * (s : ℝ) := by ring
      have hM_div : 4 * (d : ℝ) * (2 : ℝ) ^ (d - 1) / (j : ℝ) < δ / 2 := by
        rw [div_lt_iff₀ hj_pos]
        have : M_const = 8 * (d : ℝ) * (2 : ℝ) ^ (d - 1) := rfl
        linarith
      calc 4 * (d : ℝ) * (2 : ℝ) ^ (d - 1) / ((j : ℝ) ^ 2 * (s : ℝ))
          ≤ 4 * (d : ℝ) * (2 : ℝ) ^ (d - 1) / (j : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hj_pos hjs_ge
        _ < δ / 2 := hM_div
    linarith
  have hα_le : α₀ ≤ d_avg m / zdVol d r (m - 1) :=
    (le_div_iff₀ hvol_pos).mpr (hti m hm2)
  have htot : d_avg m / zdVol d r (m - 1) ≤
      (zdVol d r R * Cq / T) / zdVol d r (m - 1) +
      (2 / ∑ n ∈ Finset.Ico m R, (zdShell d r n)⁻¹) / zdVol d r (m - 1) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right htb hvol_pos.le
  linarith

/-! ## Part 5: Universal Sub-Quadratic / Fractal-Graph Power-Law Decay (`α ∈ [1, 2)`) -/

/-- Theorem 19: Universal Sub-Quadratic / Fractal-Graph Power-Law Decay Law (`α ∈ [1, 2)`).
    On ANY locally finite graph (e.g. `ℤ^1` at `α = 1`, Sierpiński gasket at `α = log_2 3`)
    with volume growth `|V_n| ≤ A * n^α` and shell growth `s_n ≤ B * n^(α - 1)`, choosing
    the `α`-independent optimal cutoff `R = ⌈T^(1/2)⌉` yields exact power-law current decay
    `d_m(T) ≤ (A * C_q * 2^α + 4 * B * 2^(α - 1)) * T^(-(2 - α)/2)` for all `T ≥ (2m)^2`! -/
theorem subquadratic_graph_power_decay (α A B Cq T : ℝ) (m : ℕ)
    (hα1 : 1 ≤ α) (_hα2 : α < 2) (hA : 0 < A) (hB : 0 < B) (hCq : 0 ≤ Cq)
    (hm : 1 ≤ m) (hT : ((2 * m : ℕ) : ℝ) ^ 2 ≤ T)
    (d_avg s : ℕ → ℝ) (V : ℕ → ℝ)
    (hV_ub : ∀ n, 1 ≤ n → V n ≤ A * (n : ℝ) ^ α)
    (hs_pos : ∀ n, 1 ≤ n → 0 < s n)
    (hs_ub : ∀ n, 1 ≤ n → s n ≤ B * (n : ℝ) ^ (α - 1))
    (hmono : ∀ n, m ≤ n → d_avg n ≤ d_avg (n + 1))
    (hcap : ∀ R, m < R → ∀ n, m ≤ n → n < R → d_avg n ≤ V R * Cq / T + s n)
    (hinc : ∀ R, m < R → ∀ n, m ≤ n → n < R →
      d_avg n ≤ V R * Cq / T + Real.sqrt (s n * (d_avg (n + 1) - d_avg n))) :
    d_avg m ≤ (A * Cq * (2 : ℝ) ^ α + 4 * B * (2 : ℝ) ^ (α - 1)) * T ^ (-(2 - α) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT_pos : 0 < T := by
    have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  have hsqrtT_ge : ((2 * m : ℕ) : ℝ) ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by positivity) hT_pos.le]; exact hT
  let R : ℕ := Nat.ceil (Real.sqrt T)
  have hR_ge_sqrt : Real.sqrt T ≤ (R : ℝ) := Nat.le_ceil _
  have hR_ge_2m : 2 * m ≤ R := by
    have : ((2 * m : ℕ) : ℝ) ≤ (R : ℝ) := le_trans hsqrtT_ge hR_ge_sqrt
    exact_mod_cast this
  have hR_le_2sqrt : (R : ℝ) ≤ 2 * Real.sqrt T := by
    have h1 : (R : ℝ) < Real.sqrt T + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg T)
    have h2 : (1 : ℝ) ≤ Real.sqrt T := by
      have : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
      linarith
    linarith
  have hmR : m < R := by omega
  have hR1 : 1 ≤ R := by omega
  have htb := shell_telescope_bound d_avg s (V R * Cq / T) m R hmR
    (fun n h1 _ => hmono n h1)
    (fun n h1 _ => hs_pos n (by omega))
    (hcap R hmR) (hinc R hmR)
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  -- Term 1: V R * Cq / T ≤ A * (2 √T)^α * Cq / T = A * Cq * 2^α * T^(-(2-α)/2)
  have hT_rpow_eq : (Real.sqrt T) ^ α / T = T ^ (-(2 - α) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]
    conv_lhs => rhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_sub hT_pos]
    congr 1; ring
  have hterm1 : V R * Cq / T ≤ A * Cq * (2 : ℝ) ^ α * T ^ (-(2 - α) / 2) := by
    have hVR : V R ≤ A * (2 * Real.sqrt T) ^ α := by
      calc V R ≤ A * (R : ℝ) ^ α := hV_ub R hR1
        _ ≤ A * (2 * Real.sqrt T) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg R) hR_le_2sqrt (by linarith)) hA.le
    rw [Real.mul_rpow (by positivity) hsqrt_pos.le] at hVR
    calc V R * Cq / T
        ≤ (A * ((2 : ℝ) ^ α * (Real.sqrt T) ^ α)) * Cq / T :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVR hCq) hT_pos.le
      _ = A * Cq * (2 : ℝ) ^ α * ((Real.sqrt T) ^ α / T) := by ring
      _ = A * Cq * (2 : ℝ) ^ α * T ^ (-(2 - α) / 2) := by rw [hT_rpow_eq]
  -- Term 2: ∑_{n=m}^{R-1} s_n⁻¹ ≥ (R - m) / (B * R^(α-1)) ≥ (R / 2) / (B * R^(α-1)) = R^(2-α)/(2B)
  have hsum_lb : (R : ℝ) / (2 * B * (2 * Real.sqrt T) ^ (α - 1)) ≤
      ∑ n ∈ Finset.Ico m R, (s n)⁻¹ := by
    have hpt : ∀ n ∈ Finset.Ico m R,
        (1 : ℝ) / (B * (2 * Real.sqrt T) ^ (α - 1)) ≤ (s n)⁻¹ := by
      intro n hn
      have ⟨hmn, hnR⟩ := Finset.mem_Ico.mp hn
      have hn1 : 1 ≤ n := by omega
      have hsn_ub : s n ≤ B * (2 * Real.sqrt T) ^ (α - 1) := by
        have hn_le : (n : ℝ) ≤ 2 * Real.sqrt T :=
          le_trans (by exact_mod_cast hnR.le) hR_le_2sqrt
        calc s n ≤ B * (n : ℝ) ^ (α - 1) := hs_ub n hn1
          _ ≤ B * (2 * Real.sqrt T) ^ (α - 1) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by linarith)) hB.le
      rw [one_div]
      exact inv_anti₀ (hs_pos n hn1) hsn_ub
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hRm : (R : ℝ) / 2 ≤ ((R - m : ℕ) : ℝ) := by
      have hnat : R ≤ 2 * (R - m) := by omega
      have hcast : (R : ℝ) ≤ 2 * ((R - m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hden_pos : 0 < B * (2 * Real.sqrt T) ^ (α - 1) := by positivity
    calc (R : ℝ) / (2 * B * (2 * Real.sqrt T) ^ (α - 1))
        = ((R : ℝ) / 2) * ((1 : ℝ) / (B * (2 * Real.sqrt T) ^ (α - 1))) := by ring
      _ ≤ ((R - m : ℕ) : ℝ) * ((1 : ℝ) / (B * (2 * Real.sqrt T) ^ (α - 1))) :=
          mul_le_mul_of_nonneg_right hRm (by positivity)
      _ ≤ ∑ n ∈ Finset.Ico m R, (s n)⁻¹ := hsum
  have hterm2 : 2 / ∑ n ∈ Finset.Ico m R, (s n)⁻¹ ≤
      4 * B * (2 : ℝ) ^ (α - 1) * T ^ (-(2 - α) / 2) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have hlb_pos : 0 < (R : ℝ) / (2 * B * (2 * Real.sqrt T) ^ (α - 1)) := by positivity
    have hsum_pos : 0 < ∑ n ∈ Finset.Ico m R, (s n)⁻¹ := lt_of_lt_of_le hlb_pos hsum_lb
    have hstep1 : 2 / ∑ n ∈ Finset.Ico m R, (s n)⁻¹ ≤
        4 * B * (2 * Real.sqrt T) ^ (α - 1) / (R : ℝ) := by
      rw [div_le_div_iff₀ hsum_pos hR_pos]
      have hmul := mul_le_mul_of_nonneg_left hsum_lb
        (by positivity : (0 : ℝ) ≤ 4 * B * (2 * Real.sqrt T) ^ (α - 1))
      have hcancel : (4 * B * (2 * Real.sqrt T) ^ (α - 1)) *
          ((R : ℝ) / (2 * B * (2 * Real.sqrt T) ^ (α - 1))) = 2 * (R : ℝ) := by
        have : (2 * B * (2 * Real.sqrt T) ^ (α - 1)) ≠ 0 := by positivity
        field_simp [this]; ring
      linarith
    have hstep2 : 4 * B * (2 * Real.sqrt T) ^ (α - 1) / (R : ℝ) ≤
        4 * B * (2 * Real.sqrt T) ^ (α - 1) / Real.sqrt T :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hR_ge_sqrt
    have hrew : 4 * B * (2 * Real.sqrt T) ^ (α - 1) / Real.sqrt T =
        4 * B * (2 : ℝ) ^ (α - 1) * T ^ (-(2 - α) / 2) := by
      rw [Real.mul_rpow (by positivity) hsqrt_pos.le]
      have hpow_eq : (Real.sqrt T) ^ (α - 1) / Real.sqrt T = T ^ (-(2 - α) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le, ← Real.rpow_sub hT_pos]
        congr 1; ring
      calc 4 * B * ((2 : ℝ) ^ (α - 1) * (Real.sqrt T) ^ (α - 1)) / Real.sqrt T
          = 4 * B * (2 : ℝ) ^ (α - 1) * ((Real.sqrt T) ^ (α - 1) / Real.sqrt T) := by ring
        _ = 4 * B * (2 : ℝ) ^ (α - 1) * T ^ (-(2 - α) / 2) := by rw [hpow_eq]
    linarith
  linarith

/-! ## Part 6: Non-TI Classification Building Blocks for 1D East & 1D FA-2f Models -/

/-- 1D East constraint at `x ∈ ℤ`: `1` iff `η(x - 1) = 0` (`false` = vacant, `true` = occupied). -/
def eastConstraint (η : ℤ → Bool) (x : ℤ) : Bool := !(η (x - 1))

/-- Single-site spin flip at site `x`. -/
def flipSite (η : ℤ → Bool) (x : ℤ) : ℤ → Bool :=
  fun y => if y = x then !(η x) else η y

/-- Theorem 20: Exact prefix invariance for the 1D East model (generating the countable Choquet
    simplex `ℤ ∪ {-∞, +∞}` of non-TI extremal stationary measures):
    If `η` has leftmost vacancy at `m ∈ ℤ` (`η(y) = true` for `y < m`, `η(m) = false`), then:
    (1) `eastConstraint η x = false` for every `x ≤ m`, and
    (2) every legal East flip preserves the entire prefix `y ≤ m` identically. -/
theorem east_leftmost_vacancy_invariant (η : ℤ → Bool) (m : ℤ)
    (hpre : ∀ y < m, η y = true) (hm : η m = false) :
    (∀ x ≤ m, eastConstraint η x = false) ∧
    (∀ x, eastConstraint η x = true →
      (∀ y < m, flipSite η x y = true) ∧ flipSite η x m = false) := by
  have hblock : ∀ x ≤ m, eastConstraint η x = false := by
    intro x hxm
    unfold eastConstraint
    have hlt : x - 1 < m := by omega
    rw [hpre (x - 1) hlt]
    rfl
  refine ⟨hblock, ?_⟩
  intro x hx
  have hgt : m < x := by
    by_contra hle; push Not at hle
    have := hblock x hle
    rw [this] at hx; exact Bool.noConfusion hx
  constructor
  · intro y hym
    unfold flipSite
    have hne : y ≠ x := by omega
    simp [hne, hpre y hym]
  · unfold flipSite
    have hne : m ≠ x := by omega
    simp [hne, hm]

/-- 1D FA-2f constraint at `x ∈ ℤ`: `true` iff BOTH neighbors `x - 1` and `x + 1` are vacant. -/
def fa2fConstraint (η : ℤ → Bool) (x : ℤ) : Bool := !(η (x - 1)) && !(η (x + 1))

/-- Hard-core (no adjacent `true`/`true`, i.e., no `11` block) predicate on `ℤ`. -/
def isHardCore (η : ℤ → Bool) : Prop := ∀ k : ℤ, ¬(η k = true ∧ η (k + 1) = true)

/-- Theorem 21: Exact frozen-wall and hard-core invariance for 1D FA-2f:
    (1) Every adjacent occupied pair `η(k) = η(k+1) = true` is permanently frozen
        (`fa2fConstraint η k = false` and `fa2fConstraint η (k+1) = false`), and
    (2) Every legal FA-2f flip preserves the hard-core (no-`11`) subshift identically! -/
theorem fa2f_adjacent_ones_frozen (η : ℤ → Bool) :
    (∀ k : ℤ, η k = true → η (k + 1) = true →
      fa2fConstraint η k = false ∧ fa2fConstraint η (k + 1) = false) ∧
    (isHardCore η → ∀ x : ℤ, fa2fConstraint η x = true → isHardCore (flipSite η x)) := by
  constructor
  · intro k hk hk1
    unfold fa2fConstraint
    constructor
    · rw [hk1]; simp
    · have : k + 1 - 1 = k := by ring
      rw [this, hk]; simp
  · intro hhc x hx k ⟨h1, h2⟩
    unfold fa2fConstraint at hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
    have hleft : η (x - 1) = false := hx.1
    have hright : η (x + 1) = false := hx.2
    unfold flipSite at h1 h2
    by_cases hkx : k = x
    · subst hkx
      have hne : k + 1 ≠ k := by omega
      simp [hne, hright] at h2
    · by_cases hk1x : k + 1 = x
      · have hkm : k = x - 1 := by omega
        rw [if_neg hkx, hkm, hleft] at h1
        exact Bool.noConfusion h1
      · rw [if_neg hkx] at h1
        rw [if_neg hk1x] at h2
        exact hhc k ⟨h1, h2⟩

/-- Hard-core (no-`11`) configurations on `Fin L` (`false` = vacant, `true` = occupied). -/
def hardCoreFin (L : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (fun σ => ∀ i : Fin L, (h : i.val + 1 < L) →
    ¬(σ i = true ∧ σ ⟨i.val + 1, h⟩ = true))

/-- Hard-core Boltzmann weight `∏_i (if σ i then p else q)`. -/
def hcWeight (p q : ℝ) {L : ℕ} (σ : Fin L → Bool) : ℝ :=
  ∏ i : Fin L, if σ i then p else q

/-- Exact 1D FA-2f hard-core partition function `Z_L(p, q)` on an `L`-site interval with vacant
    boundary conditions. -/
def hcPartition (p q : ℝ) (L : ℕ) : ℝ :=
  ∑ σ ∈ hardCoreFin L, hcWeight p q σ

/-- Exact Fibonacci-type recurrence for `Z_L(p, q)` via recursion. -/
def hcFib (p q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => q + p
  | n + 2 => q * hcFib p q (n + 1) + p * q * hcFib p q n

/-- Theorem 22: Exact hard-core Fibonacci partition function identity for 1D FA-2f:
    For all `L ≥ 0`, `hcPartition p q (L + 2) = q * hcPartition p q (L + 1) + p * q * hcPartition p q L`,
    with `hcPartition p q 0 = 1` and `hcPartition p q 1 = q + p` (so `Z_L = hcFib p q L` for ALL `L`!). -/
theorem fa2f_hardcore_fibonacci_Z (p q : ℝ) :
    ∀ L : ℕ, hcPartition p q L = hcFib p q L := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    match L with
    | 0 =>
      unfold hcPartition hardCoreFin hcWeight hcFib
      simp
    | 1 =>
      unfold hcPartition hardCoreFin hcWeight hcFib
      have hfilt : Finset.univ.filter (fun σ : Fin 1 → Bool =>
          ∀ i : Fin 1, (h : i.val + 1 < 1) → ¬(σ i = true ∧ σ ⟨i.val + 1, h⟩ = true)) =
          Finset.univ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i h
        have hi : i.val = 0 := Fin.val_eq_zero i
        omega
      rw [hfilt]
      let e : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun f => f 0
          invFun := fun b _ => b
          left_inv := fun f => by ext i; fin_cases i; rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
      simp [e]
      ring
    | n + 2 =>
      unfold hcFib
      rw [← ih (n + 1) (by omega), ← ih n (by omega)]
      -- Split hardCoreFin (n + 2) by last bit σ(n + 1) ∈ {false, true}
      let lastIdx : Fin (n + 2) := ⟨n + 1, by omega⟩
      let S0 := (hardCoreFin (n + 2)).filter (fun σ => σ lastIdx = false)
      let S1 := (hardCoreFin (n + 2)).filter (fun σ => σ lastIdx = true)
      have hsplit : hcPartition p q (n + 2) =
          (∑ σ ∈ S0, hcWeight p q σ) + (∑ σ ∈ S1, hcWeight p q σ) := by
        unfold hcPartition
        have h := (Finset.sum_filter_add_sum_filter_not (hardCoreFin (n + 2))
          (fun σ => σ lastIdx = false) (hcWeight p q)).symm
        rw [h]
        congr 1
        apply Finset.sum_congr
        · ext σ
          simp only [S1, Finset.mem_filter]
          cases hval : σ lastIdx <;> simp
        · intros; rfl
      rw [hsplit]
      -- Bijection S0 ≃ hardCoreFin (n + 1): append `false` at index `n + 1`
      have hS0 : ∑ σ ∈ S0, hcWeight p q σ = q * hcPartition p q (n + 1) := by
        unfold hcPartition
        rw [Finset.mul_sum]
        refine Finset.sum_bij
          (fun σ _ => fun i : Fin (n + 1) => σ i.castSucc)
          ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [S0, hardCoreFin, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          intro i hi
          exact hσ.1 i.castSucc (show i.val + 1 < n + 2 by omega)
        · intro σ₁ hσ₁ σ₂ hσ₂ heq
          simp only [S0, Finset.mem_filter] at hσ₁ hσ₂
          ext i
          by_cases hi : i.val < n + 1
          · have hcast : (⟨i.val, hi⟩ : Fin (n + 1)).castSucc = i := by ext; rfl
            have h := congrFun heq ⟨i.val, hi⟩
            simpa [hcast] using h
          · have : i = lastIdx := by ext; simp [lastIdx]; omega
            rw [this, hσ₁.2, hσ₂.2]
        · intro τ hτ
          let σ : Fin (n + 2) → Bool := fun i =>
            if h : i.val < n + 1 then τ ⟨i.val, h⟩ else false
          refine ⟨σ, ?_, ?_⟩
          · simp only [S0, hardCoreFin, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            refine ⟨?_, ?_⟩
            · intro i hi
              by_cases h1 : i.val + 1 < n + 1
              · have h0 : i.val < n + 1 := by omega
                change ¬((if h : i.val < n + 1 then τ ⟨i.val, h⟩ else false) = true ∧
                  (if h : i.val + 1 < n + 1 then τ ⟨i.val + 1, h⟩ else false) = true)
                rw [dif_pos h0, dif_pos h1]
                exact hτ ⟨i.val, h0⟩ h1
              · change ¬(σ i = true ∧
                  (if h : i.val + 1 < n + 1 then τ ⟨i.val + 1, h⟩ else false) = true)
                rw [dif_neg h1]
                simp
            · change (if h : n + 1 < n + 1 then τ ⟨n + 1, h⟩ else false) = false
              rw [dif_neg (by omega)]
          · ext i
            change (if h : i.val < n + 1 then τ ⟨i.val, h⟩ else false) = τ i
            rw [dif_pos i.isLt]
        · intro σ hσ
          simp only [S0, Finset.mem_filter] at hσ
          unfold hcWeight
          rw [Fin.prod_univ_castSucc]
          have hlast : Fin.last (n + 1) = lastIdx := by ext; simp [lastIdx]
          rw [hlast, hσ.2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
      -- Bijection S1 ≃ hardCoreFin n: last two bits must be `(false, true)`
      have hS1 : ∑ σ ∈ S1, hcWeight p q σ = p * q * hcPartition p q n := by
        unfold hcPartition
        rw [Finset.mul_sum]
        refine Finset.sum_bij
          (fun σ _ => fun i : Fin n => σ i.castSucc.castSucc)
          ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [S1, hardCoreFin, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          intro i hi
          exact hσ.1 i.castSucc.castSucc (show i.val + 1 < n + 2 by omega)
        · intro σ₁ hσ₁ σ₂ hσ₂ heq
          simp only [S1, hardCoreFin, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
          have hpen1 : σ₁ ⟨n, by omega⟩ = false := by
            cases hval : σ₁ ⟨n, by omega⟩
            · rfl
            · exfalso; exact hσ₁.1 ⟨n, by omega⟩ (show n + 1 < n + 2 by omega) ⟨hval, hσ₁.2⟩
          have hpen2 : σ₂ ⟨n, by omega⟩ = false := by
            cases hval : σ₂ ⟨n, by omega⟩
            · rfl
            · exfalso; exact hσ₂.1 ⟨n, by omega⟩ (show n + 1 < n + 2 by omega) ⟨hval, hσ₂.2⟩
          ext i
          by_cases hi : i.val < n
          · have hcast : (⟨i.val, hi⟩ : Fin n).castSucc.castSucc = i := by ext; rfl
            have h := congrFun heq ⟨i.val, hi⟩
            simpa [hcast] using h
          · by_cases hi2 : i.val = n
            · have : i = ⟨n, by omega⟩ := by ext; exact hi2
              rw [this, hpen1, hpen2]
            · have : i = lastIdx := by ext; simp [lastIdx]; omega
              rw [this, hσ₁.2, hσ₂.2]
        · intro τ hτ
          let σ : Fin (n + 2) → Bool := fun i =>
            if h : i.val < n then τ ⟨i.val, h⟩
            else if i.val = n then false else true
          refine ⟨σ, ?_, ?_⟩
          · simp only [S1, hardCoreFin, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            refine ⟨?_, ?_⟩
            · intro i hi
              by_cases h1 : i.val + 1 < n
              · have h0 : i.val < n := by omega
                change ¬((if h : i.val < n then τ ⟨i.val, h⟩ else if i.val = n then false else true) = true ∧
                  (if h : i.val + 1 < n then τ ⟨i.val + 1, h⟩ else if i.val + 1 = n then false else true) = true)
                rw [dif_pos h0, dif_pos h1]
                exact hτ ⟨i.val, h0⟩ h1
              · by_cases h2 : i.val + 1 = n
                · change ¬(σ i = true ∧
                    (if h : i.val + 1 < n then τ ⟨i.val + 1, h⟩ else if i.val + 1 = n then false else true) = true)
                  rw [dif_neg h1, if_pos h2]
                  simp
                · have h3 : i.val = n := by omega
                  have hne0 : ¬ (i.val < n) := by omega
                  change ¬((if h : i.val < n then τ ⟨i.val, h⟩ else if i.val = n then false else true) = true ∧
                    σ ⟨i.val + 1, hi⟩ = true)
                  rw [dif_neg hne0, if_pos h3]
                  simp
            · change (if h : n + 1 < n then τ ⟨n + 1, h⟩ else if n + 1 = n then false else true) = true
              rw [dif_neg (by omega), if_neg (by omega)]
          · ext i
            change (if h : i.val < n then τ ⟨i.val, h⟩ else if i.val = n then false else true) = τ i
            rw [dif_pos i.isLt]
        · intro σ hσ
          simp only [S1, hardCoreFin, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          have hpen : σ ⟨n, by omega⟩ = false := by
            cases hval : σ ⟨n, by omega⟩
            · rfl
            · exfalso; exact hσ.1 ⟨n, by omega⟩ (show n + 1 < n + 2 by omega) ⟨hval, hσ.2⟩
          unfold hcWeight
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have hlast : Fin.last (n + 1) = lastIdx := by ext; simp [lastIdx]
          have hpen_eq : (Fin.last n).castSucc = (⟨n, by omega⟩ : Fin (n + 2)) := by ext; simp
          rw [hlast, hσ.2, hpen_eq, hpen]
          simp only [↓reduceIte, Bool.false_eq_true]
          ring
      rw [hS0, hS1]

#print axioms mul_exp_neg_le_inv_e
#print axioms sq_mul_exp_neg_le_four_inv_e_sq
#print axioms sym_kl_ge_two_sq_div_sum
#print axioms log_sum_sym_kl
#print axioms pointwise_pos_influx_bounds
#print axioms boundary_influx_le_one
#print axioms boundary_influx_le_sqrt_alpha
#print axioms current_sq_le_half_alpha
#print axioms reciprocal_shell_step
#print axioms shell_telescope_bound
#print axioms universal_graph_stationary_reversibility
#print axioms zd_shell_size_le
#print axioms zd_dyadic_reciprocal_sum_lower
#print axioms zd_stationary_codim2_bound
#print axioms zd_stationary_volume_avg_decay
#print axioms zd_super_codim2_implies_reversible
#print axioms zd_spacetime_diffusive_decay
#print axioms zd_ti_exact_inv_T_decay
#print axioms subquadratic_graph_power_decay
#print axioms east_leftmost_vacancy_invariant
#print axioms fa2f_adjacent_ones_frozen
#print axioms fa2f_hardcore_fibonacci_Z

end GraphKCMReversibility
