import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace FiniteDilation

/-- On a cyclic model all discrepancies come from wrapped indices. -/
theorem wrapping_error (total wraps target error : ℝ)
    (ht : 0 < total) :
    ((total-wraps)*target+wraps*error)/total-target =
    wraps*(error-target)/total := by
  field_simp [ne_of_gt ht]
  <;> ring

/-- Weak averages at two times have only their two endpoints as errors. -/
theorem shifted_average (a b common : ℝ) :
    (common+a)-(common+b)=a-b := by ring

/-- The oblique involution metric satisfies the scalar norm-ratio identity. -/
theorem metric_ratio (r : ℝ) (hr : 0 < r) :
    (1+r^2)=r^2*(1+1/r^2) := by
  field_simp [ne_of_gt hr]
  <;> ring
end FiniteDilation
