import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HeisenbergFields

/-- Two full-support configurations separated by a unit transfer force
equality of the corresponding longitudinal fields. -/
theorem equal_fields_of_transfer (base a b : ℝ) (same : base+a=base+b) : a=b := by
  linarith

/-- Positivity of the dimer Schur block after the sum/difference basis change. -/
theorem schur_positive {u v z s t : ℝ} (hu : 0 < u) (det : 0 < u*v-z^2)
    (hne : s ≠ 0 ∨ t ≠ 0) : 0 < u*s^2-2*z*s*t+v*t^2 := by
  by_cases ht : t = 0
  · subst t
    have hs : s ≠ 0 := hne.resolve_right (by simp)
    simpa using mul_pos hu (sq_pos_of_ne_zero hs)
  · have hpos := mul_pos det (sq_pos_of_ne_zero ht)
    have hscaled : 0 < u*(u*s^2-2*z*s*t+v*t^2) := by
      nlinarith only [hpos, sq_nonneg (u*s-z*t)]
    exact pos_of_mul_pos_right hscaled (le_of_lt hu)

/-- Clearing the trace equation used for unequal noncollinear dimer densities. -/
theorem trace_elimination (d u l h : ℝ) :
    d^2*u^2+(l-u)^2*(h^2+u^2)+u^2*(l-u)^2+2*u*(l-u)*(h^2+u^2)
     = d^2*u^2+(l-u)^2*u^2+(l^2-u^2)*(h^2+u^2) := by ring

end HeisenbergFields
