import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BootstrapWeights

/-- Positive and negative directional scores bound any admissible weight contrast. -/
theorem directional_certificate (p n wp wn K : ℝ)
    (pmin : p ≤ wp) (nmax : wn ≤ K*n) (balance : wp-wn=0) :
    p ≤ K*n := by linarith

theorem binomial_defect (t : ℝ) (ht : 0 ≤ t) :
    2*(t*(t+2)/(2*(t^2+t+1)))-1 = (t-1)/(t^2+t+1) := by
  have hd : 0 < t^2+t+1 := by nlinarith [sq_nonneg t]
  field_simp [hd.ne']
  <;> ring

/-- Numerator and denominator of the two-grid rate after constant reproduction. -/
theorem exact_reproduction_factor (z : ℝ) (hz : z < 1) :
    (1+(3-6*1+(1:ℝ)^2)*z+(3*1^2-2*1)*z^2) /
      (4*(1+(1^2-2*1)*z)) = (1-z)/4 := by
  have hd : 4*(1+((1:ℝ)^2-2*1)*z) ≠ 0 := by
    intro h
    nlinarith
  apply (div_eq_div_iff hd (by norm_num : (4:ℝ) ≠ 0)).2
  ring

end BootstrapWeights
