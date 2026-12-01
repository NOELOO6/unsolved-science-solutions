import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LandmarkErasure

/-- After conditioning on the other legs, only cases with zero or one
    empty leg can contribute to local resolution. -/
def success (zero one a b : ℝ) : ℝ :=
  zero*(a+b)+(one-zero)*a*b

/-- The nonnegative cross-product certifies diminishing multiplicative
    returns when a different leg is improved. -/
theorem rayleigh (zero one a b da db : ℝ) :
    success zero one (a+da) b * success zero one a (b+db) -
      success zero one a b * success zero one (a+da) (b+db)
      = zero^2*da*db := by
  unfold success
  ring

/-- If the short leg fails with probability v and the long leg with
    probability q^2*u, balancing transfers one sensor from long to short. -/
theorem balance_gain (q u v p0 p1 : ℝ) :
    success p0 p1 (1-q*u) (1-q*v) -
      success p0 p1 (1-q^2*u) (1-v) = p1*(1-q)*(v-q*u) := by
  unfold success
  ring

theorem balance_nonnegative (q u v p0 p1 : ℝ)
    (hq : q ≤ 1) (h : q*u ≤ v) (hp : 0 ≤ p1) :
    success p0 p1 (1-q^2*u) (1-v) ≤ success p0 p1 (1-q*u) (1-q*v) := by
  have hn := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sub_nonneg.mpr h)
  linarith [balance_gain q u v p0 p1]

/-- At the integral midpoint level of a clipped Manhattan bisector, a
    lattice point lies on opposite sides of the two coordinate cuts. -/
theorem opposite_quadrants (x y i j : ℤ) (h : x+y = i+j+1) :
    (x ≤ i ∧ j+1 ≤ y) ∨ (i+1 ≤ x ∧ y ≤ j) := by
  omega

end LandmarkErasure
