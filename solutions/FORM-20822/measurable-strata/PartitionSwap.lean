import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PartitionSwap

/-- Expected conditional loss from two independent Bernoulli coordinates,
    when the remaining count is fixed. -/
def loss (a b c x y : ℝ) : ℝ :=
  a*(1-x)*(1-y) + b*(x*(1-y)+(1-x)*y) + c*x*y

/-- Midpoint curvature for exchanging equal masses between two strata.
    The increment t may have either sign, and depends on the anchor box. -/
theorem midpoint (a b c x y t : ℝ) :
    2*loss a b c x y -
      (loss a b c (x+t) (y-t) + loss a b c (x-t) (y+t)) =
      2*(a-2*b+c)*t^2 := by
  unfold loss
  ring

theorem strict_improvement (a b c x y t : ℝ)
    (h : 2*b < a+c) (ht : t ≠ 0) :
    loss a b c (x+t) (y-t) + loss a b c (x-t) (y+t) <
      2*loss a b c x y := by
  have hc : 0 < 2*(a-2*b+c) := by linarith
  have hp := mul_pos hc (sq_pos_of_ne_zero ht)
  linarith [midpoint a b c x y t]

/-- Difference of squared CDFs in a two-stratum swap. -/
theorem quadratic_gain (x y t : ℝ) :
    (x+t)^2 + (y-t)^2 - (x^2+y^2) = 2*t*(x-y)+2*t^2 := by ring

/-- The box variance is one-Lipschitz on the probability interval. -/
theorem variance_control (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    -(q-p) ≤ q*(1-q)-p*(1-p) ∧ q*(1-q)-p*(1-p) ≤ q-p := by
  have h1 := mul_nonneg (sub_nonneg.mpr hpq) (show 0 ≤ 2-q-p by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hpq) (show 0 ≤ p+q by linarith)
  constructor <;> nlinarith

theorem triangle_margin :
    (2:ℝ)*(1/64)^2*(567/16384-1/32) = 55/33554432 := by norm_num

end PartitionSwap
