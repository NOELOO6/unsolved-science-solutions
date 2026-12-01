import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MubDegree

/-- A nonzero charge sector on both sides cannot involve both distinguished
bases before and after the shift unless its degree exceeds two. -/
theorem shifted_charge (a : ℤ)
    (hin : a = -1 ∨ a = 1) (hout : a-1 = -1 ∨ a-1 = 1) : False := by
  rcases hin with h|h <;> rcases hout with k|k <;> omega

theorem single_channel (d : ℝ) (hd : 2 ≤ d) :
    1/(d^2-1) ≤ 1/d := by
  have hp : 0 < d := by linarith
  have hn : d ≤ d^2-1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ d-2) hp.le]
  exact one_div_le_one_div_of_le hp hn

theorem common_channel (d : ℝ) (hd : 2 ≤ d) :
    2/(d*(d+1)) ≤ 1/d := by
  have hp : 0 < d := by linarith
  have hq : 0 < d+1 := by linarith
  apply (div_le_div_iff₀ (mul_pos hp hq) hp).mpr
  nlinarith [mul_nonneg hp.le (by linarith : 0 ≤ d-1)]

theorem frame_defect (m d : ℝ) :
    d*(d+1)/2*(m*d+m*(m-1))-(m*d)^2 =
      m*d*(d-1)*(d+1-m)/2 := by ring

theorem overcomplete_negative (m d : ℝ) (hd : 2 ≤ d) (hm : d+1 < m) :
    m*d*(d-1)*(d+1-m)/2 < 0 := by
  have v : 0 < m*d*(d-1) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg v (by linarith)) (by norm_num)

/-- Entries of H(c)(tau,-conj c), in real and imaginary parts. -/
theorem localizer_kernel (t x y : ℝ) :
    (t*t + x*(-x)-y*y, x*y+y*(-x), x*t+t*(-x), -y*t+t*y) =
      (t^2-(x^2+y^2),0,0,0) := by
  congr 1 <;> ring_nf

end MubDegree
