import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PollingLimits

/-- Serving all of the initial work in a homogeneous fluid cycle contracts
the nonnegative mass by at least a factor of the load. -/
theorem cycle_contraction (ρ w served : ℝ) (stable : ρ ≤ 1) (clears : w ≤ served) :
    w - (1-ρ)*served ≤ ρ*w := by
  have h := mul_nonneg (sub_nonneg.mpr stable) (sub_nonneg.mpr clears)
  linarith

/-- A one-step stationary perturbation of a contraction controls the
distance to the fluid orbit. -/
theorem stationary_error (ρ e noise : ℝ) (stable : ρ < 1)
    (step : e ≤ ρ*e + noise) : e ≤ noise/(1-ρ) := by
  apply (le_div_iff₀ (sub_pos.mpr stable)).2
  linarith

/-- The expected drift in the one-limited queue after cancelling the
gated queue's phase in the linear Lyapunov function. -/
theorem limited_drift (l b2 s1 s2 r : ℝ) (hr : 1-r ≠ 0) :
    (l*r/(1-r))*(r*(b2+s2)+s1)
      + l*((1+r)*(b2+s2)+s1) - 1 =
      l*(b2+s2+s1)/(1-r) - 1 := by
  field_simp
  ring

/-- The fluid delay for an arrival at fraction u of a cohort. -/
theorem waiting_endpoints (r c phi u : ℝ) (hphi : phi ≠ 0) :
    (1-r)*c/phi - (1-r)*c*u =
    (1-r)*c*((1-u)/phi + u*((1-phi)/phi)) := by
  field_simp
  ring

/-- Nonnegative reward and mass truncations yield a certified ratio interval. -/
theorem normalized_interval {a b x y ε : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (ax : a ≤ x) (xb : x ≤ a+ε) (by' : b ≤ y) (yb : y ≤ b+ε) :
    a/(b+ε) ≤ x/y ∧ x/y ≤ (a+ε)/b := by
  have hy : 0 < y := lt_of_lt_of_le hb by'
  have hden : 0 < b+ε := lt_of_lt_of_le hy yb
  constructor
  · apply (div_le_div_iff₀ hden hy).2
    calc
      a*y ≤ a*(b+ε) := mul_le_mul_of_nonneg_left yb ha
      _ ≤ x*(b+ε) := mul_le_mul_of_nonneg_right ax hden.le
  · apply (div_le_div_iff₀ hy hb).2
    calc
      x*b ≤ (a+ε)*b := mul_le_mul_of_nonneg_right xb hb.le
      _ ≤ (a+ε)*y := mul_le_mul_of_nonneg_left by' (le_trans ha (le_trans ax xb))

end PollingLimits
