import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ScalarCycleOrders

def force (prev curr next : ℝ) : ℝ := 199*curr - 100*next - 99*prev

/-- Gradient increment on any ordered pair in the given smooth convex sector. -/
def sector (x y gx gy : ℝ) : Prop := 350*(y-x) ≤ gy-gx ∧ gy-gx ≤ 375*(y-x)

theorem exact_cycle_secants :
    sector (-8) (-5) (force 8 (-8) 5) (force 0 (-5) 8) ∧
    sector (-5) 0 (force 0 (-5) 8) (force 5 0 (-5)) ∧
    sector 0 5 (force 5 0 (-5)) (force (-8) 5 0) ∧
    sector 5 8 (force (-8) 5 0) (force (-5) 8 (-8)) := by
  norm_num [sector, force]

theorem exclude_01234 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x1)
    (h1 : x1 ≤ x2)
    (h2 : x2 ≤ x3)
    (h3 : x3 ≤ x4)
    (s0 : 350*(x1-x0) ≤ force x0 x1 x2 - force x4 x0 x1)
    (s1 : 350*(x2-x1) ≤ force x1 x2 x3 - force x0 x1 x2)
    (s2 : 350*(x3-x2) ≤ force x2 x3 x4 - force x1 x2 x3)
    (s3 : 350*(x4-x3) ≤ force x3 x4 x0 - force x2 x3 x4)
    : x4 = x0 := by
  unfold force at *
  linarith

theorem exclude_01243 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x1)
    (h1 : x1 ≤ x2)
    (h2 : x2 ≤ x4)
    (h3 : x4 ≤ x3)
    (s0 : 350*(x1-x0) ≤ force x0 x1 x2 - force x4 x0 x1)
    (s1 : 350*(x2-x1) ≤ force x1 x2 x3 - force x0 x1 x2)
    (s2 : 350*(x4-x2) ≤ force x3 x4 x0 - force x1 x2 x3)
    (s3 : 350*(x3-x4) ≤ force x2 x3 x4 - force x3 x4 x0)
    : x3 = x0 := by
  unfold force at *
  linarith

theorem exclude_01324 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x1)
    (h1 : x1 ≤ x3)
    (h2 : x3 ≤ x2)
    (h3 : x2 ≤ x4)
    (s0 : 350*(x1-x0) ≤ force x0 x1 x2 - force x4 x0 x1)
    (s1 : 350*(x3-x1) ≤ force x2 x3 x4 - force x0 x1 x2)
    (s2 : 350*(x2-x3) ≤ force x1 x2 x3 - force x2 x3 x4)
    (s3 : 350*(x4-x2) ≤ force x3 x4 x0 - force x1 x2 x3)
    : x4 = x0 := by
  unfold force at *
  linarith

theorem exclude_01342 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x1)
    (h1 : x1 ≤ x3)
    (h2 : x3 ≤ x4)
    (h3 : x4 ≤ x2)
    (s0 : 350*(x1-x0) ≤ force x0 x1 x2 - force x4 x0 x1)
    (s1 : 350*(x3-x1) ≤ force x2 x3 x4 - force x0 x1 x2)
    (s2 : 350*(x4-x3) ≤ force x3 x4 x0 - force x2 x3 x4)
    (s3 : 350*(x2-x4) ≤ force x1 x2 x3 - force x3 x4 x0)
    : x2 = x0 := by
  unfold force at *
  linarith

theorem exclude_01423 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x1)
    (h1 : x1 ≤ x4)
    (h2 : x4 ≤ x2)
    (h3 : x2 ≤ x3)
    (s0 : 350*(x1-x0) ≤ force x0 x1 x2 - force x4 x0 x1)
    (s1 : 350*(x4-x1) ≤ force x3 x4 x0 - force x0 x1 x2)
    (s2 : 350*(x2-x4) ≤ force x1 x2 x3 - force x3 x4 x0)
    (s3 : 350*(x3-x2) ≤ force x2 x3 x4 - force x1 x2 x3)
    : x3 = x0 := by
  unfold force at *
  linarith

theorem exclude_01432 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x1)
    (h1 : x1 ≤ x4)
    (h2 : x4 ≤ x3)
    (h3 : x3 ≤ x2)
    (s0 : 350*(x1-x0) ≤ force x0 x1 x2 - force x4 x0 x1)
    (s1 : 350*(x4-x1) ≤ force x3 x4 x0 - force x0 x1 x2)
    (s2 : 350*(x3-x4) ≤ force x2 x3 x4 - force x3 x4 x0)
    (s3 : 350*(x2-x3) ≤ force x1 x2 x3 - force x2 x3 x4)
    : x2 = x0 := by
  unfold force at *
  linarith

theorem exclude_04123 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x4)
    (h1 : x4 ≤ x1)
    (h2 : x1 ≤ x2)
    (h3 : x2 ≤ x3)
    (s0 : 350*(x4-x0) ≤ force x3 x4 x0 - force x4 x0 x1)
    (s1 : 350*(x1-x4) ≤ force x0 x1 x2 - force x3 x4 x0)
    (s2 : 350*(x2-x1) ≤ force x1 x2 x3 - force x0 x1 x2)
    (s3 : 350*(x3-x2) ≤ force x2 x3 x4 - force x1 x2 x3)
    : x3 = x0 := by
  unfold force at *
  linarith

theorem exclude_04132 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x4)
    (h1 : x4 ≤ x1)
    (h2 : x1 ≤ x3)
    (h3 : x3 ≤ x2)
    (s0 : 350*(x4-x0) ≤ force x3 x4 x0 - force x4 x0 x1)
    (s1 : 350*(x1-x4) ≤ force x0 x1 x2 - force x3 x4 x0)
    (s2 : 350*(x3-x1) ≤ force x2 x3 x4 - force x0 x1 x2)
    (s3 : 350*(x2-x3) ≤ force x1 x2 x3 - force x2 x3 x4)
    : x2 = x0 := by
  unfold force at *
  linarith

theorem exclude_04213 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x4)
    (h1 : x4 ≤ x2)
    (h2 : x2 ≤ x1)
    (h3 : x1 ≤ x3)
    (s0 : 350*(x4-x0) ≤ force x3 x4 x0 - force x4 x0 x1)
    (s1 : 350*(x2-x4) ≤ force x1 x2 x3 - force x3 x4 x0)
    (s2 : 350*(x1-x2) ≤ force x0 x1 x2 - force x1 x2 x3)
    (s3 : 350*(x3-x1) ≤ force x2 x3 x4 - force x0 x1 x2)
    : x3 = x0 := by
  unfold force at *
  linarith

theorem exclude_04231 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x4)
    (h1 : x4 ≤ x2)
    (h2 : x2 ≤ x3)
    (h3 : x3 ≤ x1)
    (s0 : 350*(x4-x0) ≤ force x3 x4 x0 - force x4 x0 x1)
    (s1 : 350*(x2-x4) ≤ force x1 x2 x3 - force x3 x4 x0)
    (s2 : 350*(x3-x2) ≤ force x2 x3 x4 - force x1 x2 x3)
    (s3 : 350*(x1-x3) ≤ force x0 x1 x2 - force x2 x3 x4)
    : x1 = x0 := by
  unfold force at *
  linarith

theorem exclude_04312 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x4)
    (h1 : x4 ≤ x3)
    (h2 : x3 ≤ x1)
    (h3 : x1 ≤ x2)
    (s0 : 350*(x4-x0) ≤ force x3 x4 x0 - force x4 x0 x1)
    (s1 : 350*(x3-x4) ≤ force x2 x3 x4 - force x3 x4 x0)
    (s2 : 350*(x1-x3) ≤ force x0 x1 x2 - force x2 x3 x4)
    (s3 : 350*(x2-x1) ≤ force x1 x2 x3 - force x0 x1 x2)
    : x2 = x0 := by
  unfold force at *
  linarith

theorem exclude_04321 (x0 x1 x2 x3 x4 : ℝ)
    (h0 : x0 ≤ x4)
    (h1 : x4 ≤ x3)
    (h2 : x3 ≤ x2)
    (h3 : x2 ≤ x1)
    (s0 : 350*(x4-x0) ≤ force x3 x4 x0 - force x4 x0 x1)
    (s1 : 350*(x3-x4) ≤ force x2 x3 x4 - force x3 x4 x0)
    (s2 : 350*(x2-x3) ≤ force x1 x2 x3 - force x2 x3 x4)
    (s3 : 350*(x1-x2) ≤ force x0 x1 x2 - force x1 x2 x3)
    : x1 = x0 := by
  unfold force at *
  linarith

theorem secant_velocity (vnext vcur vprev gnext gprev beta gamma slope : ℝ)
    (hb : vnext = beta*vcur - gamma*gnext)
    (hp : vcur = beta*vprev - gamma*gprev)
    (hs : gnext-gprev = slope*vcur) :
    vnext = (1+beta-gamma*slope)*vcur - beta*vprev := by
  linear_combination hb - hp - gamma*hs

theorem zeros_switch_sign (b u v : ℝ) (hb : 0 < b) (hu : 0 < u)
    (h : v = -b*u) : v < 0 := by
  rw [h]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hu

/-- The selected discrete frequency satisfies the sufficient cycle inequality. -/
theorem mesh_cycle (h d q e : ℝ) (hh : 0 ≤ h)
    (mesh : 4*e^2 ≤ 9/32*h^3)
    (small : d ≤ h*(1/8 - q/2 - 9*h/64)) :
    4*e^2 - h^2/4 + 2*h*d + q*h^2 ≤ 0 := by
  nlinarith [mul_nonneg hh (sub_nonneg.mpr small)]

theorem large_step_discriminant (d u : ℝ) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (h : 400*u ≤ 81*d^2) :
    (2*d/5)^2 ≤ (d+u)^2-4*u := by
  nlinarith [mul_nonneg hd hu, sq_nonneg u, sq_nonneg d]

theorem uniform_denominator (h q : ℝ) (hbound : h ≤ 400*q)
    (hq : q ≤ 1/1024) : 0 < 1-454*q ∧ 1-454*q ≤ 1-4*q-9*h/8 := by
  constructor <;> linarith

end ScalarCycleOrders
