import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GibbsVariance

theorem fiber_budget (u z : ℝ) : -z^2 / 4 ≤ u^2-u*z := by
  nlinarith [sq_nonneg (u-z/2)]

theorem budget_equality (z : ℝ) : (z/2)^2-(z/2)*z = -z^2/4 := by ring

theorem contraction_multiplier {t : ℝ} (ht : 0 ≤ t) :
    1-t^2+t^2*(1-t) ≤ 3*(1-t) := by
  have hp : 0 ≤ (1-t)^2*(2+t) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

theorem stationary_sum_split (mart edge cross : ℝ) :
    mart+2*cross+edge-mart-edge = 2*cross := by ring

end GibbsVariance
