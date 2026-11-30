import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ParityTrade

/-- A Boolean-valued affine function on a square has at most one nonzero slope.
This is the rigidity step used to classify every minimum collision. -/
theorem boolean_square (a u v : ℝ) (h₀ : a*a=a)
    (h₁ : (a+u)*(a+u)=a+u) (h₂ : (a+v)*(a+v)=a+v)
    (h₃ : (a+u+v)*(a+u+v)=a+u+v) : u*v=0 := by
  nlinarith [h₀,h₁,h₂,h₃]

/-- A constant nonzero imbalance in every positive cell costs at least one
sample per cell, including cells with common observations on both sides. -/
theorem positive_fiber_budget {α : Type*} (s : Finset α) (p q : α → ℕ)
    (d : ℕ) (hd : 0 < d) (h : ∀ i ∈ s, p i=q i+d) :
    s.card ≤ ∑ i ∈ s, p i := by
  classical
  calc
    s.card = ∑ _i ∈ s, 1 := by simp
    _ ≤ ∑ i ∈ s, p i := Finset.sum_le_sum (by
      intro i hi
      have he := h i hi
      omega)

/-- Inclusion-exclusion's two possible states update by one additional
row, according as that row uses an old symbol or introduces a new one. -/
theorem onto_update (s old smaller : ℕ) :
    (s+1)*old+s*smaller=old+s*(old+smaller) := by ring

end ParityTrade
