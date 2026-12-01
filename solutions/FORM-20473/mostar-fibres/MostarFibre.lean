import Mathlib.Data.Int.Basic

namespace MostarFibre

/-- On an integer interval each endpoint distance is a two-sided tent.
The positive-slope piece wins ties. The two disjoint branches below are
initial and final intervals and can be counted by their endpoints. -/
theorem tentCloser (a b c d z : ℤ) :
    min (a+z) (b-z) < min (c+z) (d-z) ↔
      (2*z ≤ b-a ∧ a<c ∧ 2*z < d-a) ∨
      (b-a < 2*z ∧ b<d ∧ b-c < 2*z) := by
  by_cases h : a+z ≤ b-z
  · rw [min_eq_left h,lt_min_iff]
    omega
  · rw [min_eq_right (by omega : b-z ≤ a+z),lt_min_iff]
    omega

theorem leafBound (n m : ℕ) (h : n-2 ≤ m) : n ≤ m+2 := by omega

/-- The suppressed core has minimum degree three and cycle rank c. -/
theorem coreBounds (b e c : ℕ) (rank : e+1=b+c) (degree : 3*b≤2*e) :
    b+2≤2*c ∧ e+3≤3*c := by omega

end MostarFibre
