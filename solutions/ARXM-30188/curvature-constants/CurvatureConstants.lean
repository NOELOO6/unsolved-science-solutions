import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CurvatureConstants

theorem simpson_defect (u : ℝ) :
    4/2187 - u^2*(2-3*u)/72 = (u-4/9)^2*(3*u+2/3)/72 := by ring

theorem simpson_upper (u : ℝ) (hu : 0 ≤ u) :
    u^2*(2-3*u)/72 ≤ 4/2187 := by
  have hp : 0 ≤ (u-4/9)^2*(3*u+2/3)/72 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  linarith [simpson_defect u]

theorem simpson_witness : (4/9:ℝ)^2*(2-3*(4/9))/72 = 4/2187 := by norm_num

theorem concave_stationary (h q : ℝ) (root : 8-9*h+q*h^3=0) :
    4*(4-q*h^3) = 3*h*(6-2*q*h^2) := by nlinarith [root]

theorem convex_stationary (h k : ℝ) (root : 8-9*h-k*h^3=0) :
    4*(4+k*h^3) = 3*h*(6+2*k*h^2) := by nlinarith [root]

theorem concave_slope (h q : ℝ) :
    (-3*q*h^2)*(6-2*q*h^2)-(4-q*h^3)*(-4*q*h) =
      2*q*h*(8-9*h+q*h^3) := by ring

theorem convex_slope (h k : ℝ) :
    (3*k*h^2)*(6+2*k*h^2)-(4+k*h^3)*(4*k*h) =
      2*k*h*(9*h-8+k*h^3) := by ring

theorem quartic_polynomial_example :
    ((1/3-1/30)/(1/2-1/12)/4:ℝ) = 9/50 := by norm_num

end CurvatureConstants
