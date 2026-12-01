import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace HeatStencilRates

/-- Truncated logarithm of a symbol with constant term one, through degree three. -/
def logCoefficients (a b c : ℚ) : ℚ × ℚ × ℚ :=
  (a, b-a^2/2, c-a*b+a^3/3)

/-- For a symmetric three-point walk with weights w on each outer point
    and squared spacing d in units of t, the cosine coefficients are exact. -/
def stencil (w d : ℚ) : ℚ × ℚ × ℚ :=
  logCoefficients (-w*d) (w*d^2/12) (-w*d^3/360)

theorem first_stencil : stencil (1/4) 4 = (-1,-1/6,-2/45) := by
  norm_num [stencil, logCoefficients]

theorem second_stencil : stencil (1/6) 6 = (-1,0,1/15) := by
  norm_num [stencil, logCoefficients]

/-- Matching the heat symbol through degree two forces the second stencil. -/
theorem unique_second_order (w d : ℚ) (h1 : w*d=1) (h2 : w*d^2/12=1/2) :
    d=6 ∧ w=1/6 := by
  have hh : w*d^2=(w*d)*d := by ring
  rw [h1, one_mul] at hh
  have hd : d=6 := by linarith
  rw [hd] at h1
  exact ⟨hd, by linarith⟩

/-- The powers of a translation stencil multiply a Fourier eigenvalue exactly. -/
theorem iterate_mode {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) (f : E) (m : ℝ) (hf : T f = m • f) (n : ℕ) :
    (T^[n]) f = m^n • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, hf, smul_smul, pow_succ]

/-- A common finite error bound for every vector in a real linear space
    forces a linear error operator to vanish. -/
theorem uniform_error_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ[ℝ] F)
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ f, ‖A f‖ ≤ M) (f : E) : A f = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let c : ℝ := (M+1)/‖A f‖
  have hc : 0 ≤ c := div_nonneg (by linarith) hp.le
  have hm := h (c • f)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at hm
  have he : c*‖A f‖=M+1 := div_mul_cancel₀ _ (ne_of_gt hp)
  linarith

end HeatStencilRates
