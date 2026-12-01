import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BistochasticLimits

/-- A support functional at its maximum on a two-sided line is constant there. -/
theorem block_conservation (width remainder top : ℝ) (hw : 0 < width)
    (plus : top+width*remainder ≤ top) (minus : top-width*remainder ≤ top) :
    remainder = 0 := by
  have hz : width*remainder = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left hw.ne'

/-- Interpolate the quadratic radial displacement between its tangent and boundary values. -/
theorem radial_interpolation (s linear nonlinear : ℝ) (hs : s ≠ 0) :
    (1-1/s)*linear + (1/s)*(linear+s*nonlinear) = linear+nonlinear := by
  field_simp
  <;> ring

/-- A common quadratic-energy contribution cancels when comparing residuals. -/
theorem residual_bound (a b mass : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (contract : a^2+mass ≤ b^2+mass) : a ≤ b := by nlinarith

theorem cycle_contraction (w sigma err normMix normRest : ℝ)
    (hw : 0 ≤ w) (h1 : w ≤ 1) (hm : normMix ≤ sigma*err) (hr : normRest ≤ err) :
    w*normMix+(1-w)*normRest ≤ (1-w*(1-sigma))*err := by
  have left := mul_le_mul_of_nonneg_left hm hw
  have right := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h1)
  nlinarith

theorem contraction_strict (w sigma : ℝ) (hw : 0 < w) (hs : sigma < 1) :
    1-w*(1-sigma) < 1 := by nlinarith [mul_pos hw (sub_pos.mpr hs)]

end BistochasticLimits
