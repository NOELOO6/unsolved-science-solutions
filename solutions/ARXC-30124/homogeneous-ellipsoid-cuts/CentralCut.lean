import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HomogeneousCuts

/-- After clearing the common squared denominator, every point of the
retained Euclidean half ball satisfies the next ellipsoid inequality. -/
theorem half_ball_cut {m t q : ℝ} (hm : 1 ≤ m) (ht : -1 ≤ t)
    (ht' : t ≤ 0) (hq : q ≤ 1 - t^2) :
    ((m+1)*t+1)^2 + (m^2-1)*q ≤ m^2 := by
  have hm' : 0 ≤ m^2-1 := by nlinarith [sq_nonneg (m-1)]
  have hq' := mul_le_mul_of_nonneg_left hq hm'
  have ht'' : t*(t+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht' (by linarith)
  have he := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(m+1) by linarith) ht''
  nlinarith

/-- An eigenvector at the lifted center kills the tangent objective trace. -/
theorem eigen_tangent_cut (lambda ug gu : ℝ) (orth : ug+gu=0) :
    (lambda*ug+lambda*gu)/2 = 0 := by
  rw [← mul_add, orth]
  ring

end HomogeneousCuts
