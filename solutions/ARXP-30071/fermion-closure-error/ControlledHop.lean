import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermionClosure

/-- The occupation commutator is multiplied by the commuting spectator hop. -/
theorem controlled_commutator {A : Type*} [Ring A] (n X O D : A)
    (commute : X * O = O * X) (occupation : n * O - O * n = D) :
    (n * X) * O - O * (n * X) = D * X := by
  rw [← occupation, sub_mul, mul_assoc n X O, commute,
    mul_assoc n O X, mul_assoc O n X]

/-- At least one of the conjugate endpoints is this far from any complex center. -/
theorem conjugate_radius (c s x y : ℝ) :
    s^2 ≤ max ((c-x)^2+(s-y)^2) ((c-x)^2+(-s-y)^2) := by
  have hp := le_max_left ((c-x)^2+(s-y)^2) ((c-x)^2+(-s-y)^2)
  have hm := le_max_right ((c-x)^2+(s-y)^2) ((c-x)^2+(-s-y)^2)
  nlinarith [sq_nonneg (c-x), sq_nonneg y]

theorem positive_half (c s : ℝ) (circle : c^2+s^2=1)
    (hc : 0 ≤ c) (hu : c ≤ 1) : (1-c)^2 ≤ s^2 := by
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hu)]

/-- No disk centered on the real axis with radius below one covers the three points. -/
theorem negative_half (c s x : ℝ) (circle : c^2+s^2=1) (hc : c ≤ 0) :
    1 ≤ max ((1-x)^2) ((c-x)^2+s^2) := by
  by_cases hx : x ≤ 0
  · apply le_trans _ (le_max_left _ _)
    nlinarith [sq_nonneg x]
  · apply le_trans _ (le_max_right _ _)
    have h := mul_nonpos_of_nonpos_of_nonneg hc (le_of_not_ge hx)
    nlinarith [sq_nonneg x]

end FermionClosure
