import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SymmetryNumbers

/-- Parametrizing a pair by its center converts reflection into a square,
even in a noncommutative group. -/
theorem centered_square {G : Type*} [Group G] (x h : G) :
    (x*h)*x⁻¹*(x*h) = x*(h*h) := by simp [mul_assoc]

theorem reflection_involutive {G : Type*} [Group G] (g x : G) :
    g * (g*x⁻¹*g)⁻¹ * g = x := by simp [mul_assoc]

/-- The Frobenius-Schur spectral estimate at density at least one half. -/
theorem two_color_bound (p overlap : ℝ) (hp : 1/2 ≤ p)
    (hs : p^2 - (p-p^2)/2 ≤ overlap) : 1/8 ≤ overlap := by
  nlinarith [sq_nonneg (p-1/2)]

/-- Uniformly negative autocorrelation survives bounded rounding error. -/
theorem rounding_gap (p c q t err : ℝ) (hq : q ≤ -t/4)
    (he : err ≤ c^2*t/8) :
    p^2+c^2*q+err ≤ p^2-c^2*t/8 := by
  nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hq)]

/-- Generating-function cancellation for the codimension-two half turn. -/
theorem half_turn_factor (t : ℝ) : (1-t)*(1+t)=1-t^2 := by ring

/-- The rational part of the Gaussian Chernoff exponent. -/
theorem exponential_rate (a d t : ℝ) (h : 8*d*a=t) :
    -a*t/2 + 2*d*a^2 = -(a*t)/4 := by
  rw [← h]
  ring

end SymmetryNumbers
