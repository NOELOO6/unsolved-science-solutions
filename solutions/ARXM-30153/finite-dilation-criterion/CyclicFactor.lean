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
/-- The dissipativity determinant in Schur coordinates, including frequency splitting. -/
theorem schur_lyapunov (a b m x y w delta : ℝ) :
    (2*a*(1+x))*(2*b*(1-x)+2*m*y) -
      (m*(1+x)+(a+b)*y-delta*w)^2 - ((a+b)*w+delta*y)^2 =
    4*a*b*(1-x^2-y^2-w^2) -
      (m*(1+x)+(b-a)*y-delta*w)^2 - ((b-a)*w+delta*y)^2 := by ring

/-- Rationalization of the smaller root in the optimal metric radius formula. -/
theorem radius_discriminant (a b m d omega : ℝ)
    (hd : d^2=m^2+(b-a)^2+omega^2) :
    (m*d)^2-(m^2-4*a*b)*(d^2+4*a*b) = 4*a*b*((a+b)^2+omega^2) := by
  calc
    _ = 4*a*b*(d^2-m^2+4*a*b) := by ring
    _ = _ := by rw [hd]; ring

end FiniteDilation
