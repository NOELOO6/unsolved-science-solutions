import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FixedBudgetRigidity

theorem allocation_defect (s t w : ℝ) :
    (1-w)*s^2+w*t^2-w*(1-w)*(s+t)^2 = (w*(s+t)-s)^2 := by ring

/-- An uncancelled completion of the square for the local information cost. -/
theorem local_quadratic (a b w v x y : ℝ) :
    (w*x^2*b^2+v*y^2*a^2)*(v*a^2+w*b^2)-w*v*a^2*b^2*(x-y)^2 =
       (w*b^2*x+v*a^2*y)^2 := by ring

theorem half_interval (c w : ℝ) (hc : 0 < c) :
    c*(2*w-1)^2 ≤ 4*(1-c)*w*(1-w) ↔ (2*w-1)^2 ≤ 1-c := by
  constructor <;> intro H <;> nlinarith

theorem moment_rigidity (s t ds dt dds ddt : ℝ) (hs : 0 < s) (ht : 0 < t)
    (third : ds+dt=0) (third_derivative : dds+ddt=0)
    (fourth : 6*ds^2+2*s*dds=6*dt^2+2*t*ddt) : dds=0 := by
  have hdt : dt = -ds := by linarith
  have hddt : ddt = -dds := by linarith
  rw [hdt,hddt] at fourth
  have h : (s+t)*dds=0 := by nlinarith [fourth]
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (add_pos hs ht))

theorem common_variance_midpoint_defect (d k : ℝ) :
    k*d^3 - k*(-d)^3=2*k*d^3 := by ring

end FixedBudgetRigidity
