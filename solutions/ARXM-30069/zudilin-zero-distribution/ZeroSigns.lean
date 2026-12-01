import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ZudilinZeros

/-- The factor beside the previous polynomial reverses the sign at a root. -/
theorem sign_at_root {q m x a prior current next : ℝ} (hm : 0 < m)
    (hx : x < a) (hc : current = 0) (hp : prior ≠ 0)
    (step : next = q * current + m * (x-a) * prior) : next * prior < 0 := by
  rw [hc, mul_zero, zero_add] at step
  rw [step, mul_assoc]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm (sub_neg.mpr hx))
    (mul_self_pos.mpr hp)

/-- The last factors in each of the two real rising factorials. -/
theorem real_factors {a n t k i : ℝ} (left : n+a ≤ t) (right : t < 0)
    (hk : 0 ≤ k) (hi : k+i ≤ n) : a+t+i ≤ 0 ∧ a-t+k+i ≤ 0 := by
  constructor <;> linarith

noncomputable def oddFactor (a k : ℝ) : ℝ := (2*k+1)*((a+k)^2+k*(3*k+2)/5)

theorem leading_step (a k : ℝ) :
    (2*k-1)*oddFactor a k =
      (a^2+6*k*a+8*k^2-2*k)*(2*k-1)+2*k*oddFactor a (k-1) := by
  unfold oddFactor
  ring

theorem leading_positive (a k : ℝ) (hk : 0 < k) : 0 < oddFactor a k := by
  unfold oddFactor
  positivity

theorem second_polynomial (a x : ℝ) :
    (a^2+3*a+1)*a^2+(x-a^3) = x+a^2*(a+1)^2 := by ring

end ZudilinZeros
