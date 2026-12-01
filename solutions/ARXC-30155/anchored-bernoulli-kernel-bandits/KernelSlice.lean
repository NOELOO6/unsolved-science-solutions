import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BernoulliKernelSlice

/-- The determinant form of the two-coordinate Gram ellipsoid. -/
theorem schur_completion (s k c u v budget : ℝ) :
    s*(k*u^2-2*c*u*v+s*v^2-budget*(s*k-c^2)) =
      (s*v-c*u)^2-(s*budget-u^2)*(s*k-c^2) := by ring

/-- A known feasible point below the best mean allows clipping the interval at 1. -/
theorem strict_alternative (m rad u observed : ℝ) (hr : 0 ≤ rad)
    (ho : 0 ≤ observed) (hu : observed < u) (h1 : u ≤ 1)
    (hobs : m-rad ≤ observed ∧ observed ≤ m+rad) :
    (∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ m-rad ≤ v ∧ v ≤ m+rad ∧ u < v) ↔
    u < min 1 (m+rad) := by
  constructor
  · rintro ⟨v, _, hbox, _, hi, hv⟩
    exact lt_min (hv.trans_le hbox) (hv.trans_le hi)
  · intro h
    refine ⟨min 1 (m+rad), ?_, min_le_left _ _, ?_, min_le_right _ _, h⟩
    · linarith
    · linarith [hobs.1]

theorem example_challenger (j : ℝ) :
    3*((1:ℝ)/2+j)/5 ≤ j ↔ (3:ℝ)/4 ≤ j := by constructor <;> intro h <;> linarith

theorem tangent_budget (v : ℝ) (hv : (1:ℝ)/2 < v) :
    (1:ℝ)/2 < ((1:ℝ)/2)^2+v^2 := by nlinarith [sq_nonneg (v-1/2)]

noncomputable def likelihood {I : Type*} (p : I → ℝ) : List I → ℝ
  | [] => 1
  | i :: rest => p i * likelihood p rest

theorem likelihood_nonneg {I : Type*} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (S : List I) :
    0 ≤ likelihood p S := by
  induction S with
  | nil => exact zero_le_one
  | cons i S ih => exact mul_nonneg (hp i) ih

/-- Each Bernoulli observation contributes a nonnegative affine factor. -/
theorem homothetic_likelihood {I : Type*} (p w : I → ℝ) (l : ℝ) (S : List I)
    (hl : 0 ≤ l) (hu : l ≤ 1) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) :
    (1-l)^S.length * likelihood p S ≤ likelihood (fun i => (1-l)*p i+l*w i) S := by
  induction S with
  | nil => simp [likelihood]
  | cons i S ih =>
    simp only [List.length_cons, likelihood, pow_succ]
    have he : 0 ≤ (1-l)*p i := mul_nonneg (sub_nonneg.mpr hu) (hp i)
    have hw' : 0 ≤ l*w i := mul_nonneg hl (hw i)
    have hr := likelihood_nonneg (fun j => (1-l)*p j+l*w j)
      (fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hp j)) (mul_nonneg hl (hw j))) S
    calc
      _ = ((1-l)*p i)*((1-l)^S.length*likelihood p S) := by ring
      _ ≤ ((1-l)*p i)*likelihood (fun j => (1-l)*p j+l*w j) S := mul_le_mul_of_nonneg_left ih he
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr

end BernoulliKernelSlice
