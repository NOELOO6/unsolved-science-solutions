import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ExecutorTransfer

/-- On an odd binary ballot, opposite outputs require a changed coordinate;
equal outputs require an unchanged coordinate. Summing these row-level
bounds gives both endpoints for arbitrary error rates. -/
theorem integrate_flip_bounds {ι : Type*} (rows : Finset ι) (n : ℝ)
    (w diff flips : ι → ℝ) (hw : ∀ i ∈ rows, 0 ≤ w i)
    (hlo : ∀ i ∈ rows, diff i ≤ flips i)
    (hhi : ∀ i ∈ rows, flips i ≤ n-1+diff i)
    (hm : ∑ i ∈ rows, w i = 1) :
    (∑ i ∈ rows, w i*diff i) ≤ ∑ i ∈ rows, w i*flips i ∧
    (∑ i ∈ rows, w i*flips i)-(n-1) ≤ ∑ i ∈ rows, w i*diff i := by
  constructor
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlo i hi) (hw i hi)
  · have h := Finset.sum_le_sum (s := rows) fun i hi =>
      mul_le_mul_of_nonneg_left (hhi i hi) (hw i hi)
    simp_rw [mul_add] at h
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hm, one_mul] at h
    linarith

/-- Baseline/transfer sums when the votes in the changed set have imbalance
f and those outside it have imbalance g. -/
theorem force_opposite (f g : ℤ) (hg : -f < g) (hf : g < f) :
    0 < f+g ∧ -f+g < 0 := by constructor <;> omega

theorem force_same (f g : ℤ) (hp : -g < f) (hm : f < g) :
    0 < f+g ∧ 0 < -f+g := by constructor <;> omega

end ExecutorTransfer
