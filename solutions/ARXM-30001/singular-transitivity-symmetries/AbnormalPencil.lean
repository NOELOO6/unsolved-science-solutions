import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbnormalPencil

/-- A nonzero central covector cannot kill any two of the three bracket directions. -/
theorem one_factor (p q : ℝ) (nz : p ≠ 0 ∨ q ≠ 0) :
    ¬ (p=0 ∧ q=0) ∧ ¬ (p=0 ∧ p+q=0) ∧ ¬ (q=0 ∧ p+q=0) := by
  rcases nz with h | h <;> constructor
  · intro j; exact h j.1
  · constructor
    · intro j; exact h j.1
    · intro j; apply h; linarith [j.1,j.2]
  · intro j; exact h j.2
  · constructor
    · intro j; apply h; linarith [j.1,j.2]
    · intro j; exact h j.1

/-- In a two-dimensional horizontal block the scalar Levi form has no kernel
when the covector is nonzero on the center line. -/
theorem symplectic_block (c x y : ℝ) (hc : c ≠ 0)
    (radical : ∀ a b : ℝ, c*(x*b-y*a)=0) : x=0 ∧ y=0 := by
  have hx := (mul_eq_zero.mp (radical 0 1)).resolve_left hc
  have hy := (mul_eq_zero.mp (radical 1 0)).resolve_left hc
  constructor <;> linarith

/-- Scalar factors on the three center lines agree. -/
theorem common_jacobian (a b c : ℝ) (line : (a,b) = (c,c)) : a=c ∧ b=c := by
  exact ⟨congrArg Prod.fst line, congrArg Prod.snd line⟩

end AbnormalPencil
