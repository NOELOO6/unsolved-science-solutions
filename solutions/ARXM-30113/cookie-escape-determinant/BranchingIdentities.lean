import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CookieReturn

theorem iterate_step (t : ℝ) (ht : 0 < t) :
    1/(2-(1-1/t))=1-1/(t+1) := by
  have hp : 0 < 1/t := one_div_pos.mpr ht
  apply (div_eq_iff (show 2-(1-1/t) ≠ 0 by linarith)).2
  field_simp [ne_of_gt ht, show t+1 ≠ 0 by linarith] <;> ring

theorem summed_geometric_coordinate (t : ℝ) (ht : 0 < t) :
    (1-1/t)/(1-(1-1/t))=t-1 := by
  field_simp <;> ring

theorem finite_green (A : ℕ → ℝ) (K : ℕ) :
    (∑ i ∈ Finset.range K, (A i - A (i+1))) = A 0 - A K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- At a positive maximum, a positive probability of entering state zero
gives a strict contradiction to harmonicity. -/
theorem boundary_maximum (p U : ℝ) (hp : 0 < p) (hU : 0 < U)
    (h : U ≤ (1-p)*U) : False := by
  nlinarith [mul_pos hp hU]

theorem two_cookie_normalization (a b : ℝ) :
    (1-a)*(3-2*b)+(2*a+2*b-3)=a*(2*b-1) := by ring

end CookieReturn
