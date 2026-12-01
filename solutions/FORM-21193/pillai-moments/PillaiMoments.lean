import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace PillaiMoments

/-- Pillai's gcd sum: the endpoint gcd(n,n)=n, then the terms 1 to n−1. -/
def pillai (n : ℕ) : ℕ := n + ∑ j ∈ Finset.range (n-1), Nat.gcd (j+1) n

theorem lower (n : ℕ) : n ≤ pillai n := by simp [pillai]

/-- Every dyadic block of raw kth moments already has scale m^(k+1). -/
theorem dyadicBlock (m k : ℕ) :
    m^(k+1) ≤ ∑ j ∈ Finset.range m, (pillai (m+j+1))^k := by
  calc
    m^(k+1) = ∑ _j ∈ Finset.range m, m^k := by simp [pow_succ,Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have h : m ≤ m+j+1 := by omega
      exact Nat.pow_le_pow_left (h.trans (lower (m+j+1))) k

/-- The weighted partial summation step, for arbitrary prefix values and
weights, with both boundary terms retained. -/
theorem abel (v w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, w i*(v (i+1)-v i)) +
    (∑ i ∈ Finset.range N, v (i+1)*(w (i+1)-w i)) =
      v N*w N - v 0*w 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linear_combination ih

end PillaiMoments
