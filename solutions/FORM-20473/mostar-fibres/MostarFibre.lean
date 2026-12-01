import Mathlib.Data.Int.Basic

namespace MostarFibre

/-- On an integer interval each endpoint distance is a two-sided tent.
The positive-slope piece wins ties. The two disjoint branches below are
initial and final intervals and can be counted by their endpoints. -/
theorem tentCloser (a b c d z : ℤ) :
    min (a+z) (b-z) < min (c+z) (d-z) ↔
      (2*z ≤ b-a ∧ a<c ∧ 2*z < d-a) ∨
      (b-a < 2*z ∧ b<d ∧ b-c < 2*z) := by
  constructor
  · intro hn
    by_cases h : 2*z ≤ b-a
    · exact Or.inl ⟨h, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (⟨h, i, j⟩ | ⟨h, i, j⟩) <;> omega

theorem leafBound (n m : ℕ) (h : n-2 ≤ m) : n ≤ m+2 := by omega

/-- The suppressed core has minimum degree three and cycle rank c. -/
theorem coreBounds (b e c : ℕ) (rank : e+1=b+c) (degree : 3*b≤2*e) :
    b+2≤2*c ∧ e+3≤3*c := by omega

end MostarFibre
