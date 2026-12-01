import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SheetSlices

/-- Pair covariance determinant decomposed into common and exclusive white-noise area. -/
theorem rectangle_det (overlap left right : ℝ) :
    (overlap + left) * (overlap + right) - overlap ^ 2 =
      overlap * (left + right) + left * right := by ring

/-- Uniform joint-density input for the critical block argument. -/
theorem rectangle_lower (overlap left right lo separation : ℝ)
    (hlo : 0 ≤ lo) (hl : 0 ≤ left) (hr : 0 ≤ right) (ho : lo ≤ overlap)
    (sep : separation ≤ left + right) :
    lo * separation ≤ (overlap + left) * (overlap + right) - overlap^2 := by
  rw [rectangle_det]
  have first := mul_le_mul_of_nonneg_left sep hlo
  have second := mul_le_mul_of_nonneg_right ho (add_nonneg hl hr)
  linarith [mul_nonneg hl hr]

/-- Difference of the two s-widths is controlled even when the time intervals differ. -/
theorem symmetric_strips (width common len tim lo : ℝ)
    (hw : 0 ≤ width) (ht : 0 ≤ tim) (h1 : 1 ≤ len) (h2 : lo ≤ common) :
    width + lo*tim ≤ width*len + common*tim := by
  have hw' := mul_le_mul_of_nonneg_left h1 hw
  have ht' := mul_le_mul_of_nonneg_right h2 ht
  linarith

theorem independent_pair_budget (k : ℕ) :
    (1 : ℝ) + 2 * k - 4 * (k : ℝ) / 2 = 1 := by ring

theorem subcritical_patterns :
    (1 : ℝ)+3-3*3/2 < 0 ∧ (1 : ℝ)+3-5*2/2 < 0 ∧
    (1 : ℝ)+6-5*3/2 < 0 ∧ (1 : ℝ)+4-4*3/2 < 0 := by
  norm_num

end SheetSlices
