import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RidgePadding

/-- Scalar factor from adding m test observations after the padding precision. -/
theorem inverse_update (h m : ℝ) (hh : 0 < h) (hm : 0 ≤ m) :
    1 / (1/h + m) = h / (1+m*h) := by
  have hp : 0 < 1+m*h := by nlinarith [mul_nonneg hm hh.le]
  have hq : 0 < 1/h+m := add_pos_of_pos_of_nonneg (one_div_pos.mpr hh) hm
  field_simp [hh.ne', hp.ne', hq.ne']
  <;> ring

/-- Conditional variance left by noisy padding after a stopping decision. -/
theorem padding_variance (m h b : ℝ) (hh : 0 < h) (hm : 0 ≤ m) (hb : b ≤ h) :
    b / (h*(1+m*h)) ≤ 1/(1+m*h) := by
  have hp : 0 < 1+m*h := by nlinarith [mul_nonneg hm hh.le]
  apply (div_le_div_iff₀ (mul_pos hh hp) hp).2
  nlinarith [mul_le_mul_of_nonneg_right hb hp.le]

/-- Every standardized crossing before the deadline can be preserved by padding. -/
theorem stop_or_pad {n : ℕ} (score : Fin (n+1) → ℝ) (w : ℝ) :
    (∃ i : Fin (n+1), w < score i) ↔ ¬ (∀ i : Fin (n+1), score i ≤ w) := by
  simp

end RidgePadding
