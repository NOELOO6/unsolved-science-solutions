import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CauchyJump

theorem jump_coordinate (theta defect interior exterior second : ℂ)
    (ht : theta ≠ 0) (trace : theta * exterior = theta * interior + defect * second) :
    exterior - interior = defect * second / theta := by
  apply (eq_div_iff ht).2
  calc
    (exterior - interior) * theta = theta * exterior - theta * interior := by ring
    _ = defect * second := by rw [trace]; ring

/-- An abstract multiplier test. A compact perturbation is allowed a vanishing
error on the trial vectors. The output may approximate the trial norm only from below. -/
theorem compact_transfer {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (T Q : X → Y) (target input bound : ℝ) (hb : 0 ≤ bound)
    (estimate : ∀ x, ‖T x - Q x‖ ≤ bound * ‖x‖)
    (test : ∀ e : ℝ, 0 < e → ∃ x, ‖x‖ ≤ input ∧ ‖Q x‖ ≤ e ∧ target ≤ ‖T x‖ + e) :
    target ≤ bound * input := by
  by_contra! h
  obtain ⟨x, hx, hq, ht⟩ := test ((target - bound * input) / 3) (by linarith)
  have htriangle : ‖T x‖ ≤ ‖T x - Q x‖ + ‖Q x‖ := by
    calc
      ‖T x‖ = ‖(T x - Q x) + Q x‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hx' := mul_le_mul_of_nonneg_left hx hb
  linarith [estimate x]

theorem unweighted_hilbert_criterion (r bound : ℝ) (hr : 0 < r) :
    (1 - r^2) / r^2 ≤ bound^2 ↔ 1 ≤ (1 + bound^2) * r^2 := by
  rw [div_le_iff₀ (sq_pos_of_pos hr)]
  constructor <;> intro h <;> nlinarith

theorem canonical_weight (theta2 defect2 : ℝ) (ht : theta2 ≠ 0) (hd : defect2 ≠ 0) :
    (theta2 / defect2) * (defect2 / theta2) = 1 := by
  field_simp

end CauchyJump
