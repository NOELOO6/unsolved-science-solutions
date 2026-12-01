import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PlanarSpinBalance

theorem favorable_flow (a b u v : ℝ) (ha : a ≤ u) (hb : b ≤ v)
    (sign : (u ≤ v ∧ b ≤ a) ∨ (v ≤ u ∧ a ≤ b)) :
    a + b ≤ 2 * min u v := by
  rcases sign with ⟨hu,h⟩ | ⟨hv,h⟩
  · rw [min_eq_left hu]; linarith
  · rw [min_eq_right hv]; linarith

theorem reciprocal_shell (a b s : ℝ) (ha : 0 < a) (hs : 0 < s)
    (hm : a ≤ b) (hcap : a ≤ s) (hinc : a^2 ≤ s*(b-a)) :
    1/(2*s) ≤ 1/a - 1/b := by
  have hb : 0 < b := lt_of_lt_of_le ha hm
  have hmul := mul_nonneg (sub_nonneg.mpr hcap) (sub_nonneg.mpr hm)
  calc
    1/(2*s) ≤ (b-a)/(a*b) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [hmul]
    _ = 1/a - 1/b := by field_simp <;> ring

/-- Summing reciprocals, with no regularity assumption on successive shell sizes. -/
theorem sum_shells (a s : ℕ → ℝ) (k : ℕ)
    (step : ∀ i, 1/(2*s i) ≤ a i - a (i+1)) :
    ∑ i ∈ Finset.range k, 1/(2*s i) ≤ a 0 - a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [step k]

theorem finite_weight_ratio (w z norm : ℝ) (hn : norm ≠ 0) (hz : z ≠ 0) :
    (w/norm)/(z/norm)=w/z := by field_simp <;> ring

end PlanarSpinBalance
