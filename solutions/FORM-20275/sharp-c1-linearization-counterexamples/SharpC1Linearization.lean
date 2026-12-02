import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sharp Counterexamples for `C¹` Linearization in Hilbert Spaces (`FORM-20275`)

Complete formal resolution of **Problem 1** (both parts) and the sharp `r = 0` refinement
of **Problem 4 / Theorem 9** from:

> H. M. Rodrigues and J. Solà-Morales, *Known Results and Open Problems on `C¹` linearization
> in Banach Spaces*, São Paulo J. Math. Sci. **6**(2) (2012), 375–384.
> DOI: `10.11606/issn.2316-9028.v6i2p375-384`.

## Main Results Formalized (Zero `sorry`, Zero Axioms)

For any parameters `0 < c < b < 1`, let `ρ = c / b ∈ (0, 1)`, `α = arccos ρ ∈ (0, π/2)`,
and let `Ω = {w ∈ ℂ | ‖w‖ < b ∧ c < w.re}` be the circular segment bounded by the outer
circular arc `{b e^{iθ} | |θ| ≤ α}` and the vertical chord `{c + i y | |y| ≤ b sin α}`.

1. **Explicit real-symmetric conformal map `gDisk : ℂ → ℂ` and boundary symbol `gBdry : ℝ → ℂ`:**
   - `gDisk` maps the open unit disk `𝔻` bijectively onto `Ω`, is holomorphic on `𝔻`,
     satisfies `gDisk (conj z) = conj (gDisk z)` (hence real Fourier/Taylor coefficients),
     and extends radially a.e. to `gBdry` with `‖gBdry θ‖ = b` identically on the right
     semicircle `(-π/2, π/2)` and `(gBdry θ).re = c` identically on the left semicircle
     `(π/2, 3π/2)`.
   - `gBdry` satisfies the explicit Lipschitz bound `‖gBdry (π + s) - c‖ ≤ 2 b s` for
     `s ∈ [0, 1/2]`, proving `1 ∉ Ran(T_g - c I)` in Hardy space `H²`.
   - The analytic Toeplitz operator `M = T_g` on complex Hardy space `H²` (and its real
     restriction `MR` on real Hardy space `H²_ℝ ≅ ℓ²(ℕ, ℝ)`) satisfies `‖M‖ ≤ b`,
     exact spectrum `σ(M) = {w ∈ ℂ | ‖w‖ ≤ b ∧ c ≤ w.re}`, and exact spectral modulus set
     `|σ(M)| = [c, b]` (zero overshoot `r = 0`).

2. **Elementary 3-line Hardy uniqueness (`hardy_eq_zero_of_ae_zero_right`):**
   If `H ∈ H²` vanishes a.e. on the right semicircle `(-π/2, π/2)`, then `H(θ) H(θ + π) = 0`
   a.e. on `AddCircle (2π)`; Parseval convolution yields `∑_{k=0}^N (-1)^k Ĥ(N-k) Ĥ(k) = 0`,
   forcing `H = 0` by strong induction without needing Jensen's formula or F. & M. Riesz.

3. **Theorem 1 (`problem1_part_a_sharp_r0` — Problem 1 Part (a), Theorem 6 with `r = 0`):**
   For every `0 < b < 1`, setting `c = b^2`, the invertible contraction
   `A₁(y, f) = (b y, MR f)` on `ℝ × H²_ℝ` has exact complexified spectral modulus set
   `|σ(A₁)| = [b^2, b]` (`r = 0`), and the analytic quadratic map
   `T₁(y, f) = (b y, MR f + y^2 • 1)` admits **no** local conjugacy `S` around `0` with
   `S 0 = 0`, Fréchet differentiable at `0` with invertible derivative `DS(0)`, satisfying
   `T₁ ∘ S = S ∘ A₁` near `0`.

4. **Theorem 2 (`problem1_part_a_higher_order_r0` — Problem 4 / Theorem 9 with `r = 0`):**
   For every `0 < b < 1` and `η > 0`, setting `c = b^(1 + η)`, `|σ(A)| = [b^(1+η), b]` (`r = 0`)
   and `T(y, f) = (b y, MR f + |y|^(1+η) • 1)` admits no local conjugacy differentiable at `0`
   with invertible derivative.

5. **Theorem 3 (`problem1_part_b_two_band` — Problem 1 Part (b), `|σ(A)| = [ab, b] ∪ {a}`):**
   For every `0 < b < a < 1`, setting `c = a * b`, the invertible contraction
   `A₂(y, w, f) = (a y, b w, MR f)` on `ℝ × ℝ × H²_ℝ` has exact complexified spectral modulus
   set `|σ(A₂)| = [ab, b] ∪ {a}`, and the analytic quadratic map
   `T₂(y, w, f) = (a y, b w, MR f + (y * w) • 1)` admits **no** local `C¹` conjugacy `S`
   around `0` with `S 0 = 0` and invertible `DS(0)` satisfying `T₂ ∘ S = S ∘ A₂` near `0`.
-/

noncomputable section

open scoped Real ComplexConjugate ENNReal Topology Interval
open Complex MeasureTheory Filter Set Metric AddCircle

namespace SharpC1Linearization

/-! ## Section 1: Explicit Conformal Map to the Circular Segment `Ω = {‖w‖ < b, Re w > c}` -/

/-- Auxiliary angle `α = arccos (c / b) ∈ (0, π / 2)` for `0 < c < b`. -/
def segAngle (b c : ℝ) : ℝ := Real.arccos (c / b)

/-- Fractional exponent `κ = α / π ∈ (0, 1 / 2)`. -/
def segKappa (b c : ℝ) : ℝ := segAngle b c / Real.pi

lemma segAngle_pos {b c : ℝ} (hc : 0 < c) (hcb : c < b) : 0 < segAngle b c := by
  have hb : 0 < b := lt_trans hc hcb
  have hlt : c / b < 1 := (div_lt_one hb).2 hcb
  unfold segAngle
  rw [← Real.arccos_one]
  exact Real.arccos_lt_arccos (by linarith [div_pos hc hb]) hlt le_rfl

lemma segAngle_lt_pi_div_two {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    segAngle b c < Real.pi / 2 := by
  have hb : 0 < b := lt_trans hc hcb
  have hpos : 0 < c / b := div_pos hc hb
  have hle : c / b ≤ 1 := (div_le_one hb).2 (le_of_lt hcb)
  unfold segAngle
  rw [← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by norm_num) hpos hle

lemma cos_segAngle {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    Real.cos (segAngle b c) = c / b := by
  have hb : 0 < b := lt_trans hc hcb
  exact Real.cos_arccos (by linarith [div_pos hc hb]) ((div_le_one hb).2 (le_of_lt hcb))

lemma sin_segAngle_pos {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    0 < Real.sin (segAngle b c) :=
  Real.sin_pos_of_pos_of_lt_pi (segAngle_pos hc hcb)
    (lt_trans (segAngle_lt_pi_div_two hc hcb) (by linarith [Real.pi_pos]))

lemma segKappa_pos {b c : ℝ} (hc : 0 < c) (hcb : c < b) : 0 < segKappa b c :=
  div_pos (segAngle_pos hc hcb) Real.pi_pos

lemma segKappa_lt_half {b c : ℝ} (hc : 0 < c) (hcb : c < b) : segKappa b c < 1 / 2 := by
  unfold segKappa
  rw [div_lt_iff₀ Real.pi_pos]
  linarith [segAngle_lt_pi_div_two hc hcb]

/-- Cayley transform `u(z) = (1 - i z) / (1 + i z)` sending `𝔻` onto `{Re u > 0}`. -/
def uDisk (z : ℂ) : ℂ := (1 - I * z) / (1 + I * z)

/-- Fractional power `v(z) = u(z)^(α / π)` sending `𝔻` onto the sector `{|arg v| < α / 2}`. -/
def vDisk (b c : ℝ) (z : ℂ) : ℂ := (uDisk z) ^ (segKappa b c : ℂ)

/-- Möbius map `w(v) = b * (e^{-iα} + e^{iα/2} v) / (1 + e^{-iα/2} v)` from the sector to `Ω`. -/
def wMob (b c : ℝ) (v : ℂ) : ℂ :=
  (b : ℂ) * (Complex.exp (-I * (segAngle b c : ℂ)) +
    Complex.exp (I * ((segAngle b c / 2 : ℝ) : ℂ)) * v) /
    (1 + Complex.exp (-I * ((segAngle b c / 2 : ℝ) : ℂ)) * v)

/-- Explicit conformal map `gDisk : 𝔻 → Ω`. -/
def gDisk (b c : ℝ) (z : ℂ) : ℂ := wMob b c (vDisk b c z)

/-- Explicit inverse `gInv : Ω → 𝔻` of `gDisk`. -/
def gInv (b c : ℝ) (w : ℂ) : ℂ :=
  let α := segAngle b c
  let v := Complex.exp (I * ((α / 2 : ℝ) : ℂ)) *
    (w - (b : ℂ) * Complex.exp (-I * (α : ℂ))) /
    ((b : ℂ) * Complex.exp (I * (α : ℂ)) - w)
  let u := v ^ ((Real.pi / α : ℝ) : ℂ)
  I * (u - 1) / (u + 1)

lemma one_add_I_mul_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 + I * z ≠ 0 := by
  intro h
  have h1 : I * z = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : ‖I * z‖ = ‖(-1 : ℂ)‖ := congrArg norm h1
  simp only [norm_mul, norm_I, one_mul, norm_neg, norm_one] at h2
  linarith

lemma uDisk_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (uDisk z).re := by
  have hden : 1 + I * z ≠ 0 := one_add_I_mul_ne_zero hz
  have hden_pos : 0 < Complex.normSq (1 + I * z) := Complex.normSq_pos.2 hden
  unfold uDisk
  rw [Complex.div_re]
  have hnum : (1 - I * z).re * (1 + I * z).re + (1 - I * z).im * (1 + I * z).im =
      1 - ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
      add_re, sub_im, one_im, mul_im, add_im, zero_add]
    ring
  rw [← add_div, hnum]
  exact div_pos (by nlinarith [norm_nonneg z]) hden_pos

lemma uDisk_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : uDisk z ∈ Complex.slitPlane :=
  Or.inl (uDisk_re_pos hz)

lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_neg_I_mul_real (t : ℝ) : ‖Complex.exp (-I * (t : ℂ))‖ = 1 := by
  have h : -I * (t : ℂ) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Fundamental sector denominator lower bound: for `v = r e^{iφ}` with `r ≥ 0` and
`φ ∈ [-α/2, α/2]` (`α ∈ (0, π/2)`), `Re(e^{-iα/2} v) ≥ 0`, hence `‖1 + e^{-iα/2} v‖ ≥ 1`. -/
lemma wMob_den_re_ge_one {α r φ : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi / 2)
    (hr : 0 ≤ r) (hφ1 : -(α / 2) ≤ φ) (hφ2 : φ ≤ α / 2) :
    1 ≤ (1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ)))).re := by
  have hexp : Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ))) =
      (r : ℂ) * Complex.exp (((φ - α / 2 : ℝ) : ℂ) * I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hexp, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  have hcos : 0 ≤ Real.cos (φ - α / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  nlinarith

lemma wMob_den_norm_ge_one {α r φ : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi / 2)
    (hr : 0 ≤ r) (hφ1 : -(α / 2) ≤ φ) (hφ2 : φ ≤ α / 2) :
    1 ≤ ‖1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ)))‖ := by
  exact le_trans (wMob_den_re_ge_one hα0 hα1 hr hφ1 hφ2) (Complex.re_le_norm _)

/-- Exact trigonometric identity for the modulus of `wMob` on the sector `{|arg v| ≤ α/2}`:
`‖1 + e^{-iα/2} v‖^2 - ‖e^{-iα} + e^{iα/2} v‖^2 = 4 r sin(φ + α/2) sin α`. -/
lemma wMob_normSq_diff (α r φ : ℝ) :
    Complex.normSq (1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ)))) -
    Complex.normSq (Complex.exp (-I * (α : ℂ)) +
      Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ)))) =
    4 * r * Real.sin (φ + α / 2) * Real.sin α := by
  have h1 : Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ))) =
      (r : ℂ) * Complex.exp (((φ - α / 2 : ℝ) : ℂ) * I) := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have h2 : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ))) =
      (r : ℂ) * Complex.exp (((φ + α / 2 : ℝ) : ℂ) * I) := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have h3 : Complex.exp (-I * (α : ℂ)) = Complex.exp (((-α : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [h1, h2, h3, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_im, one_im, mul_im, add_zero, zero_add,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]
  have hsc1 : Real.cos (φ - α / 2) ^ 2 + Real.sin (φ - α / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hsc2 : Real.cos (φ + α / 2) ^ 2 + Real.sin (φ + α / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hsc3 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hadd : Real.cos (φ + α / 2 + α) =
      Real.cos (φ + α / 2) * Real.cos α - Real.sin (φ + α / 2) * Real.sin α :=
    Real.cos_add _ _
  have hsub : Real.cos (φ + α / 2 - α) =
      Real.cos (φ + α / 2) * Real.cos α + Real.sin (φ + α / 2) * Real.sin α :=
    Real.cos_sub _ _
  have harg : φ + α / 2 - α = φ - α / 2 := by ring
  rw [harg] at hsub
  linear_combination r ^ 2 * hsc1 - r ^ 2 * hsc2 - hsc3 + 2 * r * hsub

/-- Exact trigonometric identity for `Re(wMob) - b cos α` on the sector `{|arg v| ≤ α/2}`. -/
lemma wMob_re_sub_cos {b c r φ : ℝ} (hc : 0 < c) (hcb : c < b)
    (hr : 0 ≤ r) (hφ1 : -(segAngle b c / 2) ≤ φ) (hφ2 : φ ≤ segAngle b c / 2) :
    (wMob b c ((r : ℂ) * Complex.exp (I * (φ : ℂ)))).re - c =
    b * Real.sin (segAngle b c) * (2 * r * Real.sin (segAngle b c / 2 - φ)) /
      Complex.normSq (1 + Complex.exp (-I * ((segAngle b c / 2 : ℝ) : ℂ)) *
        ((r : ℂ) * Complex.exp (I * (φ : ℂ)))) := by
  set α := segAngle b c
  have hb : 0 < b := lt_trans hc hcb
  have hα0 : 0 < α := segAngle_pos hc hcb
  have hα1 : α < Real.pi / 2 := segAngle_lt_pi_div_two hc hcb
  have hcos : Real.cos α = c / b := cos_segAngle hc hcb
  have hc_eq : c = b * Real.cos α := by rw [hcos]; field_simp [hb.ne']
  set v : ℂ := (r : ℂ) * Complex.exp (I * (φ : ℂ))
  set z : ℂ := Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * v
  have hz_eq : z = (r : ℂ) * Complex.exp (((φ - α / 2 : ℝ) : ℂ) * I) := by
    dsimp [z, v]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hden_ne : 1 + z ≠ 0 := by
    have hge := wMob_den_norm_ge_one hα0 hα1 hr hφ1 hφ2
    intro h0; rw [h0, norm_zero] at hge; linarith
  have hnum_id : (b : ℂ) * (Complex.exp (-I * (α : ℂ)) +
      Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v) - (c : ℂ) * (1 + z) =
      (b : ℂ) * (I * (Real.sin α : ℂ)) * (z - 1) := by
    have h1 : Complex.exp (-I * (α : ℂ)) = (Real.cos α : ℂ) - I * (Real.sin α : ℂ) := by
      have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I]
      simp [Real.cos_neg, Real.sin_neg]; ring
    have h2 : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v = Complex.exp (I * (α : ℂ)) * z := by
      rw [show z = Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * v from rfl,
        ← mul_assoc (Complex.exp (I * (α : ℂ))), ← Complex.exp_add]
      congr 2; push_cast; ring
    have h3 : Complex.exp (I * (α : ℂ)) = (Real.cos α : ℂ) + I * (Real.sin α : ℂ) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I]; ring
    rw [hc_eq, h2, h1, h3]
    push_cast; ring
  have hsub : wMob b c v - (c : ℂ) = (b : ℂ) * (I * (Real.sin α : ℂ)) * ((z - 1) / (1 + z)) := by
    unfold wMob
    change (b : ℂ) * (Complex.exp (-I * (α : ℂ)) +
      Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v) / (1 + z) - (c : ℂ) = _
    rw [div_sub' hden_ne, mul_comm (1 + z) (c : ℂ), hnum_id, mul_div_assoc]
  have hre_sub : (wMob b c v).re - c = (wMob b c v - (c : ℂ)).re := by simp
  rw [hre_sub, hsub]
  have hdiv_im : ((z - 1) / (1 + z)).im = 2 * z.im / Complex.normSq (1 + z) := by
    rw [Complex.div_im]
    simp only [sub_im, one_im, sub_zero, add_re, one_re, sub_re, add_im]
    ring
  have hzim : z.im = r * Real.sin (φ - α / 2) := by
    rw [hz_eq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have hsin_neg : Real.sin (φ - α / 2) = -Real.sin (α / 2 - φ) := by
    rw [← Real.sin_neg]; congr 1; ring
  have hmul : ((b : ℂ) * (I * (Real.sin α : ℂ)) * ((z - 1) / (1 + z))).re =
      -(b * Real.sin α) * ((z - 1) / (1 + z)).im := by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [hmul, hdiv_im, hzim, hsin_neg]
  ring

/-- Polar representation of `vDisk b c z` on `𝔻`: `vDisk b c z = r * exp (I * φ)` with
`r > 0` and `φ ∈ (-α/2, α/2)`. -/
lemma vDisk_polar {b c : ℝ} (hc : 0 < c) (hcb : c < b) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ r φ : ℝ, 0 < r ∧ -(segAngle b c / 2) < φ ∧ φ < segAngle b c / 2 ∧
      vDisk b c z = (r : ℂ) * Complex.exp (I * (φ : ℂ)) := by
  have hu_re : 0 < (uDisk z).re := uDisk_re_pos hz
  have hu_ne : uDisk z ≠ 0 := by intro h; rw [h, zero_re] at hu_re; linarith
  have harg : |Complex.arg (uDisk z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hu_re)
  have hκ_pos : 0 < segKappa b c := segKappa_pos hc hcb
  refine ⟨‖uDisk z‖ ^ segKappa b c, segKappa b c * Complex.arg (uDisk z),
    Real.rpow_pos_of_pos (norm_pos_iff.2 hu_ne) _, ?_, ?_, ?_⟩
  · have h1 := (abs_lt.1 harg).1
    have h2 : segKappa b c * (Real.pi / 2) = segAngle b c / 2 := by
      unfold segKappa; field_simp [Real.pi_ne_zero]
    nlinarith
  · have h1 := (abs_lt.1 harg).2
    have h2 : segKappa b c * (Real.pi / 2) = segAngle b c / 2 := by
      unfold segKappa; field_simp [Real.pi_ne_zero]
    nlinarith
  · unfold vDisk
    rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.log]
    have hnorm_pos : 0 < ‖uDisk z‖ := norm_pos_iff.2 hu_ne
    have hsplit : (↑(Real.log ‖uDisk z‖) + ↑(Complex.arg (uDisk z)) * I) * ↑(segKappa b c) =
        ↑(Real.log ‖uDisk z‖ * segKappa b c) + I * ↑(segKappa b c * Complex.arg (uDisk z)) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hnorm_pos]

/-- Interior bounds: for `z ∈ 𝔻`, `‖gDisk b c z‖ < b` and `c < (gDisk b c z).re`. -/
lemma gDisk_mem_Omega {b c : ℝ} (hc : 0 < c) (hcb : c < b) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖gDisk b c z‖ < b ∧ c < (gDisk b c z).re := by
  have hb : 0 < b := lt_trans hc hcb
  have hα0 : 0 < segAngle b c := segAngle_pos hc hcb
  have hα1 : segAngle b c < Real.pi / 2 := segAngle_lt_pi_div_two hc hcb
  rcases vDisk_polar hc hcb hz with ⟨r, φ, hr, hφ1, hφ2, hv⟩
  unfold gDisk
  rw [hv]
  constructor
  · have hdiff := wMob_normSq_diff (segAngle b c) r φ
    have hsin1 : 0 < Real.sin (φ + segAngle b c / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin2 : 0 < Real.sin (segAngle b c) := sin_segAngle_pos hc hcb
    have hpos : 0 < 4 * r * Real.sin (φ + segAngle b c / 2) * Real.sin (segAngle b c) := by
      positivity
    have hsq_lt : Complex.normSq (Complex.exp (-I * (segAngle b c : ℂ)) +
        Complex.exp (I * ((segAngle b c / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ)))) <
        Complex.normSq (1 + Complex.exp (-I * ((segAngle b c / 2 : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (I * (φ : ℂ)))) := by linarith
    have hden_ge := wMob_den_norm_ge_one hα0 hα1 (le_of_lt hr) (le_of_lt hφ1) (le_of_lt hφ2)
    have hden_pos : 0 < ‖1 + Complex.exp (-I * ((segAngle b c / 2 : ℝ) : ℂ)) *
        ((r : ℂ) * Complex.exp (I * (φ : ℂ)))‖ := by linarith
    have hnorm_lt : ‖Complex.exp (-I * (segAngle b c : ℂ)) +
        Complex.exp (I * ((segAngle b c / 2 : ℝ) : ℂ)) * ((r : ℂ) * Complex.exp (I * (φ : ℂ)))‖ <
        ‖1 + Complex.exp (-I * ((segAngle b c / 2 : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (I * (φ : ℂ)))‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      exact hsq_lt
    unfold wMob
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb)]
    rw [div_lt_iff₀ hden_pos]
    exact mul_lt_mul_of_pos_left hnorm_lt hb
  · have hre := wMob_re_sub_cos hc hcb (le_of_lt hr) (le_of_lt hφ1) (le_of_lt hφ2)
    have hsin1 : 0 < Real.sin (segAngle b c / 2 - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin2 : 0 < Real.sin (segAngle b c) := sin_segAngle_pos hc hcb
    have hden_ge := wMob_den_norm_ge_one hα0 hα1 (le_of_lt hr) (le_of_lt hφ1) (le_of_lt hφ2)
    have hden_sq_pos : 0 < Complex.normSq (1 + Complex.exp (-I * ((segAngle b c / 2 : ℝ) : ℂ)) *
        ((r : ℂ) * Complex.exp (I * (φ : ℂ)))) := by
      rw [← Complex.sq_norm]; nlinarith
    have hpos : 0 < b * Real.sin (segAngle b c) * (2 * r * Real.sin (segAngle b c / 2 - φ)) /
        Complex.normSq (1 + Complex.exp (-I * ((segAngle b c / 2 : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (I * (φ : ℂ)))) := by positivity
    linarith

/-- Holomorphicity of `gDisk` on the open unit disk `𝔻`. -/
lemma differentiableAt_gDisk {b c : ℝ} (hc : 0 < c) (hcb : c < b) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (gDisk b c) z := by
  have hden_u : 1 + I * z ≠ 0 := one_add_I_mul_ne_zero hz
  have hu_diff : DifferentiableAt ℂ uDisk z :=
    ((differentiableAt_const 1).sub ((differentiableAt_const I).mul differentiableAt_id)).div
      ((differentiableAt_const 1).add ((differentiableAt_const I).mul differentiableAt_id)) hden_u
  have hv_diff : DifferentiableAt ℂ (vDisk b c) z :=
    hu_diff.cpow_const (uDisk_mem_slitPlane hz)
  have hα0 : 0 < segAngle b c := segAngle_pos hc hcb
  have hα1 : segAngle b c < Real.pi / 2 := segAngle_lt_pi_div_two hc hcb
  rcases vDisk_polar hc hcb hz with ⟨r, φ, hr, hφ1, hφ2, hv⟩
  have hden_w : 1 + Complex.exp (-I * ((segAngle b c / 2 : ℝ) : ℂ)) * vDisk b c z ≠ 0 := by
    rw [hv]
    have hge := wMob_den_norm_ge_one hα0 hα1 (le_of_lt hr) (le_of_lt hφ1) (le_of_lt hφ2)
    intro h0; rw [h0, norm_zero] at hge; linarith
  unfold gDisk wMob
  exact ((differentiableAt_const _).mul
    ((differentiableAt_const _).add ((differentiableAt_const _).mul hv_diff))).div
    ((differentiableAt_const 1).add ((differentiableAt_const _).mul hv_diff)) hden_w

/-- Exact right-inverse / surjectivity of `gDisk` onto `Ω`: for every `w ∈ Ω`,
`‖gInv b c w‖ < 1` and `gDisk b c (gInv b c w) = w`. -/
lemma gInv_mem_ball_and_right_inv {b c : ℝ} (hc : 0 < c) (hcb : c < b)
    {w : ℂ} (hw1 : ‖w‖ < b) (hw2 : c < w.re) :
    ‖gInv b c w‖ < 1 ∧ gDisk b c (gInv b c w) = w := by
  set α := segAngle b c
  have hb : 0 < b := lt_trans hc hcb
  have hα0 : 0 < α := segAngle_pos hc hcb
  have hα1 : α < Real.pi / 2 := segAngle_lt_pi_div_two hc hcb
  have hcos : Real.cos α = c / b := cos_segAngle hc hcb
  have hsin : 0 < Real.sin α := sin_segAngle_pos hc hcb
  have hc_eq : c = b * Real.cos α := by rw [hcos]; field_simp [hb.ne']
  -- Denote `w₊ = b e^{iα}`, `w₋ = b e^{-iα}`. Since `‖w‖ < b = ‖w±‖`, `w₊ - w ≠ 0` and `w - w₋ ≠ 0`.
  set wp : ℂ := (b : ℂ) * Complex.exp (I * (α : ℂ))
  set wm : ℂ := (b : ℂ) * Complex.exp (-I * (α : ℂ))
  have hwp_norm : ‖wp‖ = b := by
    dsimp [wp]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, norm_exp_I_mul_real, mul_one]
  have hwm_norm : ‖wm‖ = b := by
    dsimp [wm]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, norm_exp_neg_I_mul_real, mul_one]
  have hwp_ne : wp - w ≠ 0 := by
    intro h; have := sub_eq_zero.1 h; rw [← this, hwp_norm] at hw1; linarith
  have hwm_ne : w - wm ≠ 0 := by
    intro h; have := sub_eq_zero.1 h; rw [this, hwm_norm] at hw1; linarith
  set v : ℂ := Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * (w - wm) / (wp - w)
  have hv_ne : v ≠ 0 := by
    dsimp [v]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hwm_ne) hwp_ne
  -- Key geometric angle inequalities for `v`:
  -- (1) `e^{-iα/2} v = (w - wm) / (wp - w)` has `Im < 0` because `Re w > b cos α`!
  -- (2) `e^{+iα/2} v = e^{iα} (w - wm) / (wp - w)` has `Im > 0` because `‖w‖ < b`!
  have h_im_neg : (Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * v).im < 0 := by
    have hsimp : Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * v = (w - wm) / (wp - w) := by
      dsimp [v]
      rw [← mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
      have h0 : -I * ((α / 2 : ℝ) : ℂ) + I * ((α / 2 : ℝ) : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    rw [hsimp, Complex.div_im]
    have hden_pos : 0 < Complex.normSq (wp - w) := Complex.normSq_pos.2 hwp_ne
    have hnum : (w - wm).im * (wp - w).re - (w - wm).re * (wp - w).im =
        -2 * b * Real.sin α * (w.re - b * Real.cos α) := by
      have hwp_re : wp.re = b * Real.cos α := by
        dsimp [wp]; rw [mul_comm I (α : ℂ), mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
      have hwp_im : wp.im = b * Real.sin α := by
        dsimp [wp]; rw [mul_comm I (α : ℂ), mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
      have hwm_re : wm.re = b * Real.cos α := by
        dsimp [wm]
        have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hwm_im : wm.im = -(b * Real.sin α) := by
        dsimp [wm]
        have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
      simp only [sub_re, sub_im, hwp_re, hwp_im, hwm_re, hwm_im]
      ring
    rw [← sub_div, hnum]
    have hre_gt : 0 < w.re - b * Real.cos α := by linarith
    have h2bs : 0 < 2 * b * Real.sin α := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
  have h_im_pos : 0 < (Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v).im := by
    have hsimp : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v =
        Complex.exp (I * (α : ℂ)) * (w - wm) / (wp - w) := by
      dsimp [v]
      rw [← mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hsimp, Complex.div_im]
    have hden_pos : 0 < Complex.normSq (wp - w) := Complex.normSq_pos.2 hwp_ne
    have hnum : (Complex.exp (I * (α : ℂ)) * (w - wm)).im * (wp - w).re -
        (Complex.exp (I * (α : ℂ)) * (w - wm)).re * (wp - w).im =
        Real.sin α * (b ^ 2 - (w.re ^ 2 + w.im ^ 2)) := by
      have hwp_re : wp.re = b * Real.cos α := by
        dsimp [wp]; rw [mul_comm I (α : ℂ), mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
      have hwp_im : wp.im = b * Real.sin α := by
        dsimp [wp]; rw [mul_comm I (α : ℂ), mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
      have hwm_re : wm.re = b * Real.cos α := by
        dsimp [wm]
        have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hwm_im : wm.im = -(b * Real.sin α) := by
        dsimp [wm]
        have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
      have he_re : (Complex.exp (I * (α : ℂ))).re = Real.cos α := by
        rw [mul_comm I (α : ℂ), Complex.exp_ofReal_mul_I_re]
      have he_im : (Complex.exp (I * (α : ℂ))).im = Real.sin α := by
        rw [mul_comm I (α : ℂ), Complex.exp_ofReal_mul_I_im]
      simp only [mul_re, mul_im, sub_re, sub_im, he_re, he_im, hwp_re, hwp_im, hwm_re, hwm_im]
      have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      linear_combination b ^ 2 * Real.sin α * hsc
    have hw_sq : w.re ^ 2 + w.im ^ 2 < b ^ 2 := by
      have hsq : ‖w‖ ^ 2 < b ^ 2 := by nlinarith [norm_nonneg w]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    rw [← sub_div, hnum]
    exact div_pos (mul_pos hsin (by linarith)) hden_pos
  -- Deduce `-(α / 2) < Complex.arg v < α / 2`!
  have hv_re_pos : 0 < v.re := by
    -- `v = (e^{iα/2} v + e^{-iα/2} v) / (2 cos (α/2))`? Better: write `v = (x, y)` directly!
    have h1 : (Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * v).im =
        Real.cos (α / 2) * v.im - Real.sin (α / 2) * v.re := by
      have : -I * ((α / 2 : ℝ) : ℂ) = ((-(α / 2) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg]; ring
    have h2 : (Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v).im =
        Real.cos (α / 2) * v.im + Real.sin (α / 2) * v.re := by
      rw [mul_comm I ((α / 2 : ℝ) : ℂ), mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    have hs : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    nlinarith [h1, h2, h_im_neg, h_im_pos]
  have hv_arg_bounds : -(α / 2) < Complex.arg v ∧ Complex.arg v < α / 2 := by
    have h_abs : |Complex.arg v| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hv_re_pos)
    have h_vpolar : v = (‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * I) :=
      (Complex.norm_mul_exp_arg_mul_I v).symm
    have h1 : (Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * v).im =
        ‖v‖ * Real.sin (Complex.arg v - α / 2) := by
      conv_lhs => rw [h_vpolar]
      have hmul : Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * ((‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * I)) =
          (‖v‖ : ℂ) * Complex.exp (((Complex.arg v - α / 2 : ℝ) : ℂ) * I) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hmul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have h2 : (Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v).im =
        ‖v‖ * Real.sin (Complex.arg v + α / 2) := by
      conv_lhs => rw [h_vpolar]
      have hmul : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * ((‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * I)) =
          (‖v‖ : ℂ) * Complex.exp (((Complex.arg v + α / 2 : ℝ) : ℂ) * I) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hmul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    have hsin_neg : Real.sin (Complex.arg v - α / 2) < 0 := by nlinarith [h1, h_im_neg]
    have hsin_pos : 0 < Real.sin (Complex.arg v + α / 2) := by nlinarith [h2, h_im_pos]
    have hlt1 := (abs_lt.1 h_abs).1
    have hlt2 := (abs_lt.1 h_abs).2
    constructor
    · by_contra hle; push Not at hle
      have hnonpos : Real.sin (Complex.arg v + α / 2) ≤ 0 := by
        have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(Complex.arg v + α / 2))
          (by linarith) (by linarith)
        rw [Real.sin_neg] at h; linarith
      linarith
    · by_contra hge; push Not at hge
      have hnonneg : 0 ≤ Real.sin (Complex.arg v - α / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
  -- Now set `u = v^(π / α)`. Its argument is `(π / α) * arg v ∈ (-π / 2, π / 2)`, so `Re u > 0`!
  set u : ℂ := v ^ ((Real.pi / α : ℝ) : ℂ)
  have hu_polar : u = ((‖v‖ ^ (Real.pi / α) : ℝ) : ℂ) *
      Complex.exp (((Real.pi / α * Complex.arg v : ℝ) : ℂ) * I) := by
    dsimp [u]
    rw [Complex.cpow_def_of_ne_zero hv_ne, Complex.log]
    have hsplit : (↑(Real.log ‖v‖) + ↑(Complex.arg v) * I) * ↑(Real.pi / α) =
        ↑(Real.log ‖v‖ * (Real.pi / α)) + ↑(Real.pi / α * Complex.arg v) * I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (norm_pos_iff.2 hv_ne)]
  have hu_arg_lt : -(Real.pi / 2) < Real.pi / α * Complex.arg v ∧
      Real.pi / α * Complex.arg v < Real.pi / 2 := by
    have hpa : 0 < Real.pi / α := div_pos Real.pi_pos hα0
    have hmul : Real.pi / α * (α / 2) = Real.pi / 2 := by field_simp [hα0.ne']
    constructor
    · have := mul_lt_mul_of_pos_left hv_arg_bounds.1 hpa; linarith
    · have := mul_lt_mul_of_pos_left hv_arg_bounds.2 hpa; linarith
  have hu_re_pos : 0 < u.re := by
    rw [hu_polar, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hv_ne) _)
      (Real.cos_pos_of_mem_Ioo ⟨hu_arg_lt.1, hu_arg_lt.2⟩)
  have hu_add_ne : u + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set z : ℂ := I * (u - 1) / (u + 1)
  have hz_eq : gInv b c w = z := rfl
  rw [hz_eq]
  have hz_norm : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_div, norm_mul, norm_I, one_mul, div_lt_one (norm_pos_iff.2 hu_add_ne)]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
    linarith
  refine ⟨hz_norm, ?_⟩
  -- Compute `uDisk z = u`, then `vDisk b c z = v`, then `wMob b c v = w`!
  have huDisk_z : uDisk z = u := by
    unfold uDisk
    dsimp [z]
    have h1 : 1 - I * (I * (u - 1) / (u + 1)) = 2 * u / (u + 1) := by
      field_simp [hu_add_ne]
      have : I * I = -1 := I_mul_I
      linear_combination (u - 1) * (-this)
    have h2 : 1 + I * (I * (u - 1) / (u + 1)) = 2 / (u + 1) := by
      field_simp [hu_add_ne]
      have : I * I = -1 := I_mul_I
      linear_combination (u - 1) * this
    rw [h1, h2]
    field_simp [hu_add_ne]
  have hvDisk_z : vDisk b c z = v := by
    unfold vDisk
    rw [huDisk_z]
    have hu_ne : u ≠ 0 := by intro h; rw [h, zero_re] at hu_re_pos; linarith
    have hu_norm : ‖u‖ = ‖v‖ ^ (Real.pi / α) := by
      rw [hu_polar, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hu_arg : Complex.arg u = Real.pi / α * Complex.arg v := by
      rw [hu_polar, Complex.arg_real_mul _ (Real.rpow_pos_of_pos (norm_pos_iff.2 hv_ne) _),
        Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.log, hu_norm, hu_arg]
    have hlog : Real.log (‖v‖ ^ (Real.pi / α)) = (Real.pi / α) * Real.log ‖v‖ :=
      Real.log_rpow (norm_pos_iff.2 hv_ne) _
    rw [hlog]
    have hcancel : (Real.pi / α) * segKappa b c = 1 := by
      have hαne : segAngle b c ≠ 0 := hα0.ne'
      dsimp [segKappa, α]; field_simp [Real.pi_ne_zero, hαne]
    have h1 : (Real.pi / α * Real.log ‖v‖) * segKappa b c = Real.log ‖v‖ := by
      calc (Real.pi / α * Real.log ‖v‖) * segKappa b c
          = ((Real.pi / α) * segKappa b c) * Real.log ‖v‖ := by ring
        _ = Real.log ‖v‖ := by rw [hcancel, one_mul]
    have h2 : (Real.pi / α * Complex.arg v) * segKappa b c = Complex.arg v := by
      calc (Real.pi / α * Complex.arg v) * segKappa b c
          = ((Real.pi / α) * segKappa b c) * Complex.arg v := by ring
        _ = Complex.arg v := by rw [hcancel, one_mul]
    have harg_eq : (↑(Real.pi / α * Real.log ‖v‖) + ↑(Real.pi / α * Complex.arg v) * I) *
        ↑(segKappa b c) = ↑(Real.log ‖v‖) + ↑(Complex.arg v) * I := by
      calc (↑(Real.pi / α * Real.log ‖v‖) + ↑(Real.pi / α * Complex.arg v) * I) * ↑(segKappa b c)
          = ↑((Real.pi / α * Real.log ‖v‖) * segKappa b c) +
            ↑((Real.pi / α * Complex.arg v) * segKappa b c) * I := by
              simp only [Complex.ofReal_mul]; ring
        _ = ↑(Real.log ‖v‖) + ↑(Complex.arg v) * I := by rw [h1, h2]
    rw [harg_eq, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 hv_ne), Complex.norm_mul_exp_arg_mul_I]
  unfold gDisk
  rw [hvDisk_z]
  unfold wMob
  have h1 : Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * v = (w - wm) / (wp - w) := by
    have hvdef : v = Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * (w - wm) / (wp - w) := rfl
    rw [hvdef, ← mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
    have : -I * ((α / 2 : ℝ) : ℂ) + I * ((α / 2 : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  have h2 : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v =
      Complex.exp (I * (α : ℂ)) * (w - wm) / (wp - w) := by
    have hvdef : v = Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * (w - wm) / (wp - w) := rfl
    rw [hvdef, ← mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hdiff_ne : wp - wm ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hwp_im : wp.im = b * Real.sin α := by
      dsimp [wp]; rw [mul_comm I (α : ℂ), mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have hwm_im : wm.im = -(b * Real.sin α) := by
      dsimp [wm]
      have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
    simp only [sub_im, zero_im, hwp_im, hwm_im] at him
    nlinarith
  change (b : ℂ) * (Complex.exp (-I * (α : ℂ)) + Complex.exp (I * ((α / 2 : ℝ) : ℂ)) * v) /
    (1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) * v) = w
  rw [h1, h2]
  have hden1 : 1 + (w - wm) / (wp - w) = (wp - wm) / (wp - w) := by
    rw [one_add_div hwp_ne]; congr 1; ring
  have hnum1 : (b : ℂ) * (Complex.exp (-I * (α : ℂ)) +
      Complex.exp (I * (α : ℂ)) * (w - wm) / (wp - w)) = (wp - wm) * w / (wp - w) := by
    rw [mul_add, mul_div_assoc', ← mul_assoc]
    change wm + wp * (w - wm) / (wp - w) = (wp - wm) * w / (wp - w)
    calc wm + wp * (w - wm) / (wp - w)
        = wm * (wp - w) / (wp - w) + wp * (w - wm) / (wp - w) := by
          rw [mul_div_cancel_right₀ wm hwp_ne]
      _ = (wp - wm) * w / (wp - w) := by
          rw [← add_div]; congr 1; ring
  rw [hden1, hnum1, div_div_div_cancel_right₀ hwp_ne, mul_div_cancel_left₀ w hdiff_ne]

/-! ## Section 2: Boundary Function `gBdry`, Radial Limits, and Singularity Bound -/

/-- Explicit `2π`-periodic boundary values of `gDisk b c` on `ℝ`. -/
def gBdry (b c : ℝ) (θ : ℝ) : ℂ :=
  let α := segAngle b c
  let κ := segKappa b c
  if 0 < Real.cos θ then
    let R := Real.cos θ / (1 - Real.sin θ)
    (b : ℂ) * (Complex.exp (-I * (α : ℂ)) + ((R ^ κ : ℝ) : ℂ)) /
      (1 + ((R ^ κ : ℝ) : ℂ) * Complex.exp (-I * (α : ℂ)))
  else if Real.cos θ < 0 then
    let S := (-Real.cos θ) / (1 - Real.sin θ)
    (c : ℂ) + I * (((b * Real.sin α * (S ^ κ - 1) / (S ^ κ + 1) : ℝ)) : ℂ)
  else if 0 < Real.sin θ then
    (b : ℂ) * Complex.exp (I * (α : ℂ))
  else
    (b : ℂ) * Complex.exp (-I * (α : ℂ))

lemma gBdry_periodic (b c : ℝ) : Function.Periodic (gBdry b c) (2 * Real.pi) := by
  intro θ
  unfold gBdry
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Real symmetry on the boundary: `gBdry b c (-θ) = conj (gBdry b c θ)` for all `θ`. -/
lemma gBdry_neg {b c : ℝ} (hc : 0 < c) (hcb : c < b) (θ : ℝ) :
    gBdry b c (-θ) = conj (gBdry b c θ) := by
  set α := segAngle b c
  set κ := segKappa b c
  unfold gBdry
  rw [Real.cos_neg, Real.sin_neg, sub_neg_eq_add]
  by_cases hpos : 0 < Real.cos θ
  · simp only [hpos, ↓reduceIte]
    have h1ms : 0 < 1 - Real.sin θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have h1ps : 0 < 1 + Real.sin θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hinv : Real.cos θ / (1 + Real.sin θ) = (Real.cos θ / (1 - Real.sin θ))⁻¹ := by
      field_simp [h1ms.ne', h1ps.ne', hpos.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    set R := Real.cos θ / (1 - Real.sin θ)
    have hR : 0 < R := div_pos hpos h1ms
    have hRk_pos : 0 < R ^ κ := Real.rpow_pos_of_pos hR _
    have hpow : (Real.cos θ / (1 + Real.sin θ)) ^ κ = (R ^ κ)⁻¹ := by
      rw [hinv, Real.inv_rpow hR.le]
    have hconje : conj (Complex.exp (-I * (α : ℂ))) = Complex.exp (I * (α : ℂ)) := by
      rw [← Complex.exp_conj]; simp
    have hprod : Complex.exp (I * (α : ℂ)) * Complex.exp (-I * (α : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hne_r : ((R ^ κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hRk_pos.ne'
    have hden_ne : (1 : ℂ) + ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)) ≠ 0 := by
      intro h0
      have hsub : ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)) = -1 := eq_neg_of_add_eq_zero_right h0
      have hre := congrArg Complex.re hsub
      rw [mul_comm I (α : ℂ), mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, neg_re, one_re] at hre
      have hcos_pos : 0 < Real.cos α := by rw [cos_segAngle hc hcb]; exact div_pos hc (lt_trans hc hcb)
      nlinarith
    have hden_ne2 : (1 : ℂ) + ((R ^ κ : ℝ) : ℂ)⁻¹ * Complex.exp (-I * (α : ℂ)) ≠ 0 := by
      intro h0
      have hmul := congrArg (fun x => ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)) * x) h0
      simp only [mul_zero] at hmul
      have hsimp : ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)) *
          (1 + ((R ^ κ : ℝ) : ℂ)⁻¹ * Complex.exp (-I * (α : ℂ))) =
          1 + ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)) := by
        calc _ = ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)) +
              (((R ^ κ : ℝ) : ℂ) * ((R ^ κ : ℝ) : ℂ)⁻¹) *
                (Complex.exp (I * (α : ℂ)) * Complex.exp (-I * (α : ℂ))) := by ring
          _ = 1 + ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)) := by
              rw [mul_inv_cancel₀ hne_r, hprod]; ring
      rw [hsimp] at hmul
      exact hden_ne hmul
    change (b : ℂ) * (Complex.exp (-I * (α : ℂ)) + (((Real.cos θ / (1 + Real.sin θ)) ^ κ : ℝ) : ℂ)) /
        (1 + (((Real.cos θ / (1 + Real.sin θ)) ^ κ : ℝ) : ℂ) * Complex.exp (-I * (α : ℂ))) =
      conj ((b : ℂ) * (Complex.exp (-I * (α : ℂ)) + ((R ^ κ : ℝ) : ℂ)) /
        (1 + ((R ^ κ : ℝ) : ℂ) * Complex.exp (-I * (α : ℂ))))
    rw [hpow, Complex.ofReal_inv]
    simp only [map_div₀, map_mul, map_add, map_one, Complex.conj_ofReal, hconje]
    rw [div_eq_div_iff hden_ne2 hden_ne]
    calc (b : ℂ) * (Complex.exp (-I * (α : ℂ)) + ((R ^ κ : ℝ) : ℂ)⁻¹) *
          (1 + ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)))
        = (b : ℂ) * (Complex.exp (-I * (α : ℂ)) + ((R ^ κ : ℝ) : ℂ)⁻¹ +
            ((R ^ κ : ℝ) : ℂ) * (Complex.exp (I * (α : ℂ)) * Complex.exp (-I * (α : ℂ))) +
            (((R ^ κ : ℝ) : ℂ)⁻¹ * ((R ^ κ : ℝ) : ℂ)) * Complex.exp (I * (α : ℂ))) := by ring
      _ = (b : ℂ) * (Complex.exp (-I * (α : ℂ)) + ((R ^ κ : ℝ) : ℂ)⁻¹ +
            ((R ^ κ : ℝ) : ℂ) + Complex.exp (I * (α : ℂ))) := by
          rw [hprod, inv_mul_cancel₀ hne_r]; ring
      _ = (b : ℂ) * (Complex.exp (I * (α : ℂ)) + ((R ^ κ : ℝ) : ℂ)) *
            (1 + ((R ^ κ : ℝ) : ℂ)⁻¹ * Complex.exp (-I * (α : ℂ))) := by
          calc _ = (b : ℂ) * (Complex.exp (I * (α : ℂ)) + ((R ^ κ : ℝ) : ℂ) +
                ((R ^ κ : ℝ) : ℂ)⁻¹ * (Complex.exp (I * (α : ℂ)) * Complex.exp (-I * (α : ℂ))) +
                (((R ^ κ : ℝ) : ℂ) * ((R ^ κ : ℝ) : ℂ)⁻¹) * Complex.exp (-I * (α : ℂ))) := by
                  rw [hprod, mul_inv_cancel₀ hne_r]; ring
            _ = _ := by ring
  · by_cases hneg : Real.cos θ < 0
    · simp only [hpos, hneg, ↓reduceIte]
      have h1ms : 0 < 1 - Real.sin θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
      have h1ps : 0 < 1 + Real.sin θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
      have hinv : (-Real.cos θ) / (1 + Real.sin θ) = ((-Real.cos θ) / (1 - Real.sin θ))⁻¹ := by
        rw [inv_div, div_eq_div_iff h1ps.ne' (neg_pos.2 hneg).ne']
        nlinarith [Real.sin_sq_add_cos_sq θ]
      set S := (-Real.cos θ) / (1 - Real.sin θ)
      have hS : 0 < S := div_pos (neg_pos.2 hneg) h1ms
      have hSk : 0 < S ^ κ := Real.rpow_pos_of_pos hS _
      have hpow : ((-Real.cos θ) / (1 + Real.sin θ)) ^ κ = (S ^ κ)⁻¹ := by
        rw [hinv, Real.inv_rpow hS.le]
      have hfrac : ((S ^ κ)⁻¹ - 1) / ((S ^ κ)⁻¹ + 1) = -((S ^ κ - 1) / (S ^ κ + 1)) := by
        field_simp [hSk.ne', (show S ^ κ + 1 ≠ 0 by linarith)]; ring
      change (c : ℂ) + I * (((b * Real.sin α * (((-Real.cos θ) / (1 + Real.sin θ)) ^ κ - 1) /
          (((-Real.cos θ) / (1 + Real.sin θ)) ^ κ + 1) : ℝ)) : ℂ) =
        conj ((c : ℂ) + I * (((b * Real.sin α * (S ^ κ - 1) / (S ^ κ + 1) : ℝ)) : ℂ))
      rw [hpow]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [show b * Real.sin α * ((S ^ κ)⁻¹ - 1) / ((S ^ κ)⁻¹ + 1) =
          -(b * Real.sin α * (S ^ κ - 1) / (S ^ κ + 1)) by
        have : b * Real.sin α * ((S ^ κ)⁻¹ - 1) / ((S ^ κ)⁻¹ + 1) =
            b * Real.sin α * (((S ^ κ)⁻¹ - 1) / ((S ^ κ)⁻¹ + 1)) := by ring
        rw [this, hfrac]; ring]
      push_cast; ring
    · have hcos0 : Real.cos θ = 0 := le_antisymm (not_lt.1 hpos) (not_lt.1 hneg)
      have hsq : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      by_cases hsin : 0 < Real.sin θ
      · have hnsin : ¬ (0 < -Real.sin θ) := by linarith
        simp only [hpos, hneg, hsin, hnsin, ↓reduceIte, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp
      · have hsin_neg : 0 < -Real.sin θ := by nlinarith
        simp only [hpos, hneg, hsin, hsin_neg, ↓reduceIte, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp

/-- On the right semicircle (`cos θ > 0`), `‖gBdry b c θ‖ = b` identically! -/
lemma gBdry_norm_eq_of_cos_pos {b c : ℝ} (hc : 0 < c) (hcb : c < b) {θ : ℝ}
    (hcos : 0 < Real.cos θ) : ‖gBdry b c θ‖ = b := by
  have hb : 0 < b := lt_trans hc hcb
  unfold gBdry
  simp only [hcos, ↓reduceIte]
  set α := segAngle b c
  set r := (Real.cos θ / (1 - Real.sin θ)) ^ segKappa b c
  have h1ms : 0 < 1 - Real.sin θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hcos h1ms) _
  have hnum_eq : ‖Complex.exp (-I * (α : ℂ)) + (r : ℂ)‖ =
      ‖(1 : ℂ) + (r : ℂ) * Complex.exp (-I * (α : ℂ))‖ := by
    have hmul : (1 : ℂ) + (r : ℂ) * Complex.exp (-I * (α : ℂ)) =
        Complex.exp (-I * (α : ℂ)) * (Complex.exp (I * (α : ℂ)) + (r : ℂ)) := by
      rw [mul_add, ← Complex.exp_add]; simp [mul_comm]
    rw [hmul, norm_mul, norm_exp_neg_I_mul_real, one_mul]
    have hconj : Complex.exp (I * (α : ℂ)) + (r : ℂ) = conj (Complex.exp (-I * (α : ℂ)) + (r : ℂ)) := by
      simp [← Complex.exp_conj]
    rw [hconj, RCLike.norm_conj]
  have hden_pos : 0 < ‖(1 : ℂ) + (r : ℂ) * Complex.exp (-I * (α : ℂ))‖ := by
    have hcos_pos : 0 < Real.cos α := by rw [cos_segAngle hc hcb]; exact div_pos hc hb
    have hre : 1 ≤ ((1 : ℂ) + (r : ℂ) * Complex.exp (-I * (α : ℂ))).re := by
      have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      nlinarith
    exact lt_of_lt_of_le zero_lt_one (le_trans hre (Complex.re_le_norm _))
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, hnum_eq,
    mul_div_cancel_right₀ _ hden_pos.ne']

/-- Global boundary norm and real-part bounds: `‖gBdry b c θ‖ ≤ b` and `c ≤ (gBdry b c θ).re`. -/
lemma gBdry_bounds {b c : ℝ} (hc : 0 < c) (hcb : c < b) (θ : ℝ) :
    ‖gBdry b c θ‖ ≤ b ∧ c ≤ (gBdry b c θ).re := by
  have hb : 0 < b := lt_trans hc hcb
  set α := segAngle b c
  have hcos : Real.cos α = c / b := cos_segAngle hc hcb
  have hc_eq : c = b * Real.cos α := by rw [hcos]; field_simp [hb.ne']
  by_cases hpos : 0 < Real.cos θ
  · refine ⟨le_of_eq (gBdry_norm_eq_of_cos_pos hc hcb hpos), ?_⟩
    have h1ms : 0 < 1 - Real.sin θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
    set R := Real.cos θ / (1 - Real.sin θ)
    set r := R ^ segKappa b c
    have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hpos h1ms) _
    -- Recognize `gBdry b c θ = wMob b c (r * exp (-I * α/2))`!
    have hval : gBdry b c θ = wMob b c ((r : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ))) := by
      unfold gBdry wMob
      simp only [hpos, ↓reduceIte]
      have h1 : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ))) = (r : ℂ) := by
        rw [mul_left_comm, ← Complex.exp_add]
        have : I * ((α / 2 : ℝ) : ℂ) + I * ((-(α / 2) : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, mul_one]
      have h2 : Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ))) =
          (r : ℂ) * Complex.exp (-I * (α : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [h1, h2]
    rw [hval]
    have hre := wMob_re_sub_cos hc hcb hr.le le_rfl (by linarith [segAngle_pos hc hcb])
    have hsin : 0 < Real.sin α := sin_segAngle_pos hc hcb
    have hsin2 : 0 ≤ Real.sin (α / 2 - -(α / 2)) := by
      have : α / 2 - -(α / 2) = α := by ring
      rw [this]; exact hsin.le
    have hden_nn : 0 ≤ Complex.normSq (1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) *
        ((r : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ)))) := Complex.normSq_nonneg _
    have hnn : 0 ≤ b * Real.sin α * (2 * r * Real.sin (α / 2 - -(α / 2))) /
        Complex.normSq (1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ)))) := by positivity
    linarith
  · by_cases hneg : Real.cos θ < 0
    · unfold gBdry
      simp only [hpos, hneg, ↓reduceIte]
      have h1ms : 0 < 1 - Real.sin θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
      set S := (-Real.cos θ) / (1 - Real.sin θ)
      set s := S ^ segKappa b c
      have hs : 0 < s := Real.rpow_pos_of_pos (div_pos (neg_pos.2 hneg) h1ms) _
      have hfrac_le : |(s - 1) / (s + 1)| ≤ 1 := by
        rw [abs_le]
        have hsp : 0 < s + 1 := by linarith
        constructor
        · rw [le_div_iff₀ hsp]; linarith
        · rw [div_le_iff₀ hsp]; linarith
      constructor
      · rw [← sq_le_sq₀ (norm_nonneg _) hb.le, Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
          add_zero, add_im, mul_im, one_mul, zero_add]
        have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
        have hsq : ((s - 1) / (s + 1)) ^ 2 ≤ 1 := by nlinarith [abs_le.1 hfrac_le]
        have h2 : (b * Real.sin α * (s - 1) / (s + 1)) ^ 2 =
            (b * Real.sin α) ^ 2 * ((s - 1) / (s + 1)) ^ 2 := by ring
        rw [← sq, ← sq, h2]
        nlinarith [hc_eq, hsc, hsq, sq_nonneg (b * Real.sin α)]
      · simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
          add_zero, le_refl]
    · unfold gBdry
      simp only [hpos, hneg, ↓reduceIte]
      split_ifs
      · constructor
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, norm_exp_I_mul_real, mul_one]
        · rw [mul_comm I (α : ℂ), mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re, hc_eq]
      · constructor
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le, norm_exp_neg_I_mul_real, mul_one]
        · have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
          rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re, Real.cos_neg, hc_eq]

/-- Radial limit: for every `θ` with `cos θ ≠ 0`, `gDisk b c (r e^{iθ}) → gBdry b c θ` as `r → 1⁻`. -/
lemma tendsto_gDisk_radial {b c : ℝ} (hc : 0 < c) (hcb : c < b) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    Tendsto (fun r : ℝ => gDisk b c ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1)
      (𝓝 (gBdry b c θ)) := by
  set α := segAngle b c
  set κ := segKappa b c
  have h1ms : 0 < 1 - Real.sin θ := by
    have hsq := Real.sin_sq_add_cos_sq θ
    have hpos : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
    nlinarith
  -- Step 1: `uDisk (r e^{iθ}) → -I * (cos θ / (1 - sin θ))` as `r → 1`!
  have hden_ne : (1 : ℂ) + I * Complex.exp ((θ : ℂ) * I) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre
    linarith
  have hu_lim_val : (1 - I * Complex.exp ((θ : ℂ) * I)) / (1 + I * Complex.exp ((θ : ℂ) * I)) =
      -I * ((Real.cos θ / (1 - Real.sin θ) : ℝ) : ℂ) := by
    rw [div_eq_iff hden_ne]
    apply Complex.ext
    · simp only [sub_re, one_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
        Complex.exp_ofReal_mul_I_im, neg_re, neg_im, ofReal_re, ofReal_im, add_re,
        Complex.exp_ofReal_mul_I_re, add_im, one_im, mul_im, zero_add]
      field_simp [h1ms.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    · simp only [sub_im, one_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
        Complex.exp_ofReal_mul_I_re, neg_im, neg_re, ofReal_re, ofReal_im, add_re,
        Complex.exp_ofReal_mul_I_im, add_im, mul_re, one_re, zero_sub]
      field_simp [h1ms.ne']
      ring
  have hu_tend : Tendsto (fun r : ℝ => uDisk ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1)
      (𝓝 (-I * ((Real.cos θ / (1 - Real.sin θ) : ℝ) : ℂ))) := by
    rw [← hu_lim_val]
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * I)) (𝓝[<] 1)
        (𝓝 (Complex.exp ((θ : ℂ) * I))) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const
        (Complex.exp ((θ : ℂ) * I))
    have hnum : Tendsto (fun r : ℝ => 1 - I * ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1)
        (𝓝 (1 - I * Complex.exp ((θ : ℂ) * I))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
    have hden : Tendsto (fun r : ℝ => 1 + I * ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1)
        (𝓝 (1 + I * Complex.exp ((θ : ℂ) * I))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    exact hnum.div hden hden_ne
  -- Key observation: `-I * (cos θ / (1 - sin θ))` has nonzero imaginary part, so lies in `slitPlane`!
  have hu_slit : -I * ((Real.cos θ / (1 - Real.sin θ) : ℝ) : ℂ) ∈ Complex.slitPlane := by
    refine Or.inr ?_
    simp only [mul_im, I_re, zero_mul, neg_im, I_im, ofReal_re, ofReal_im,
      neg_mul, one_mul, zero_add]
    exact neg_ne_zero.2 (div_ne_zero hcos h1ms.ne')
  have hv_tend : Tendsto (fun r : ℝ => vDisk b c ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1)
      (𝓝 ((-I * ((Real.cos θ / (1 - Real.sin θ) : ℝ) : ℂ)) ^ (κ : ℂ))) :=
    ((differentiableAt_id.cpow_const hu_slit).continuousAt).tendsto.comp hu_tend
  -- Evaluate the limit `(-I * t)^κ` depending on the sign of `cos θ`!
  rcases lt_or_gt_of_ne hcos with hneg | hpos
  · -- `cos θ < 0`: `-I * (cos θ / (1 - sin θ)) = S * I` with `S > 0`, so `arg = π / 2`!
    set S := (-Real.cos θ) / (1 - Real.sin θ)
    have hS : 0 < S := div_pos (neg_pos.2 hneg) h1ms
    have hlim_u : -I * ((Real.cos θ / (1 - Real.sin θ) : ℝ) : ℂ) = (S : ℂ) * I := by
      dsimp [S]; push_cast; ring
    have hv_val : ((S : ℂ) * I) ^ (κ : ℂ) =
        ((S ^ κ : ℝ) : ℂ) * Complex.exp (I * ((α / 2 : ℝ) : ℂ)) := by
      have hne : (S : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hS.ne') I_ne_zero
      rw [Complex.cpow_def_of_ne_zero hne, Complex.log]
      have hnorm : ‖(S : ℂ) * I‖ = S := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.le, norm_I, mul_one]
      have harg : Complex.arg ((S : ℂ) * I) = Real.pi / 2 := by
        rw [Complex.arg_real_mul _ hS, Complex.arg_I]
      rw [hnorm, harg]
      have hprod : Real.pi / 2 * κ = α / 2 := by dsimp [κ, α, segKappa]; field_simp [Real.pi_ne_zero]
      have hsplit : (↑(Real.log S) + ↑(Real.pi / 2) * I) * (κ : ℂ) =
          ↑(Real.log S * κ) + I * ((α / 2 : ℝ) : ℂ) := by
        rw [← hprod]; push_cast; ring
      rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hS]
    rw [hlim_u, hv_val] at hv_tend
    have hden_w_ne : 1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) *
        (((S ^ κ : ℝ) : ℂ) * Complex.exp (I * ((α / 2 : ℝ) : ℂ))) ≠ 0 := by
      have hge := wMob_den_norm_ge_one (r := S ^ κ) (segAngle_pos hc hcb)
        (segAngle_lt_pi_div_two hc hcb) (Real.rpow_nonneg hS.le _)
        (by linarith [segAngle_pos hc hcb]) le_rfl
      intro h0; rw [h0, norm_zero] at hge; linarith
    have hw_tend : Tendsto (fun r : ℝ => gDisk b c ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1)
        (𝓝 (wMob b c (((S ^ κ : ℝ) : ℂ) * Complex.exp (I * ((α / 2 : ℝ) : ℂ))))) := by
      unfold gDisk wMob
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hv_tend))).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hv_tend)) hden_w_ne
    have hmatch : wMob b c (((S ^ κ : ℝ) : ℂ) * Complex.exp (I * ((α / 2 : ℝ) : ℂ))) =
        gBdry b c θ := by
      unfold gBdry wMob
      have hnpos : ¬ (0 < Real.cos θ) := not_lt.2 hneg.le
      simp only [hnpos, hneg, ↓reduceIte]
      have h1 : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) *
          (((S ^ κ : ℝ) : ℂ) * Complex.exp (I * ((α / 2 : ℝ) : ℂ))) =
          ((S ^ κ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      have h2 : Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) *
          (((S ^ κ : ℝ) : ℂ) * Complex.exp (I * ((α / 2 : ℝ) : ℂ))) = ((S ^ κ : ℝ) : ℂ) := by
        rw [mul_left_comm, ← Complex.exp_add]
        have : -I * ((α / 2 : ℝ) : ℂ) + I * ((α / 2 : ℝ) : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, mul_one]
      change (b : ℂ) * (Complex.exp (-I * (α : ℂ)) + Complex.exp (I * ((α / 2 : ℝ) : ℂ)) *
          (((S ^ κ : ℝ) : ℂ) * Complex.exp (I * ((α / 2 : ℝ) : ℂ)))) /
        (1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) *
          (((S ^ κ : ℝ) : ℂ) * Complex.exp (I * ((α / 2 : ℝ) : ℂ)))) =
        (c : ℂ) + I * (((b * Real.sin α * (S ^ κ - 1) / (S ^ κ + 1) : ℝ)) : ℂ)
      rw [h1, h2]
      have hSkp : 0 < S ^ κ + 1 := by linarith [Real.rpow_pos_of_pos hS κ]
      have hden_ne : (1 : ℂ) + ((S ^ κ : ℝ) : ℂ) ≠ 0 := by
        have : (1 + S ^ κ : ℝ) ≠ 0 := by linarith
        exact_mod_cast this
      have hcos_eq : Real.cos α = c / b := cos_segAngle hc hcb
      have hb : 0 < b := lt_trans hc hcb
      have hc_eq : (c : ℂ) = (b : ℂ) * (Real.cos α : ℂ) := by
        have : c = b * Real.cos α := by rw [hcos_eq]; field_simp [hb.ne']
        exact_mod_cast this
      have he1 : Complex.exp (I * (α : ℂ)) = (Real.cos α : ℂ) + I * (Real.sin α : ℂ) := by
        rw [mul_comm, Complex.exp_ofReal_mul_I]; ring
      have he2 : Complex.exp (-I * (α : ℂ)) = (Real.cos α : ℂ) - I * (Real.sin α : ℂ) := by
        have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.exp_ofReal_mul_I]; simp [Real.cos_neg, Real.sin_neg]; ring
      rw [he1, he2, hc_eq, div_eq_iff hden_ne]
      have hSkpC : ((S ^ κ : ℝ) : ℂ) + 1 ≠ 0 := by exact_mod_cast hSkp.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_one]
      field_simp [hSkpC]
      ring
    rwa [hmatch] at hw_tend
  · -- `cos θ > 0`: `-I * (cos θ / (1 - sin θ)) = R * (-I)` with `R > 0`, so `arg = -π / 2`!
    set R := Real.cos θ / (1 - Real.sin θ)
    have hR : 0 < R := div_pos hpos h1ms
    have hlim_u : -I * ((Real.cos θ / (1 - Real.sin θ) : ℝ) : ℂ) = (R : ℂ) * (-I) := by
      dsimp [R]; ring
    have hv_val : ((R : ℂ) * (-I)) ^ (κ : ℂ) =
        ((R ^ κ : ℝ) : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ)) := by
      have hne : (R : ℂ) * (-I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (neg_ne_zero.2 I_ne_zero)
      rw [Complex.cpow_def_of_ne_zero hne, Complex.log]
      have hnorm : ‖(R : ℂ) * (-I)‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_neg, norm_I, mul_one]
      have harg : Complex.arg ((R : ℂ) * (-I)) = -(Real.pi / 2) := by
        rw [Complex.arg_real_mul _ hR, Complex.arg_neg_I]
      rw [hnorm, harg]
      have hprod : Real.pi / 2 * κ = α / 2 := by dsimp [κ, α, segKappa]; field_simp [Real.pi_ne_zero]
      have hsplit : (↑(Real.log R) + ↑(-(Real.pi / 2)) * I) * (κ : ℂ) =
          ↑(Real.log R * κ) + I * ((-(α / 2) : ℝ) : ℂ) := by
        rw [← hprod]; push_cast; ring
      rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hR]
    rw [hlim_u, hv_val] at hv_tend
    have hden_w_ne : 1 + Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) *
        (((R ^ κ : ℝ) : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ))) ≠ 0 := by
      have hge := wMob_den_norm_ge_one (r := R ^ κ) (segAngle_pos hc hcb)
        (segAngle_lt_pi_div_two hc hcb) (Real.rpow_nonneg hR.le _)
        le_rfl (by linarith [segAngle_pos hc hcb])
      intro h0; rw [h0, norm_zero] at hge; linarith
    have hw_tend : Tendsto (fun r : ℝ => gDisk b c ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1)
        (𝓝 (wMob b c (((R ^ κ : ℝ) : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ))))) := by
      unfold gDisk wMob
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hv_tend))).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hv_tend)) hden_w_ne
    have hmatch : wMob b c (((R ^ κ : ℝ) : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ))) =
        gBdry b c θ := by
      unfold gBdry wMob
      simp only [hpos, ↓reduceIte]
      have h1 : Complex.exp (I * ((α / 2 : ℝ) : ℂ)) *
          (((R ^ κ : ℝ) : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ))) = ((R ^ κ : ℝ) : ℂ) := by
        rw [mul_left_comm, ← Complex.exp_add]
        have : I * ((α / 2 : ℝ) : ℂ) + I * ((-(α / 2) : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, mul_one]
      have h2 : Complex.exp (-I * ((α / 2 : ℝ) : ℂ)) *
          (((R ^ κ : ℝ) : ℂ) * Complex.exp (I * ((-(α / 2) : ℝ) : ℂ))) =
          ((R ^ κ : ℝ) : ℂ) * Complex.exp (-I * (α : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [h1, h2]
    rwa [hmatch] at hw_tend

/-- Elementary Lipschitz bound near `θ = π`: for `s ∈ [0, 1 / 2]`,
`‖gBdry b c (π + s) - c‖ ≤ 2 * b * s`. -/
lemma gBdry_sub_c_le_at_pi {b c : ℝ} (hc : 0 < c) (hcb : c < b) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    ‖gBdry b c (Real.pi + s) - (c : ℂ)‖ ≤ 2 * b * s := by
  have hb : 0 < b := lt_trans hc hcb
  have hcos_s_pos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
  have hcos_neg : Real.cos (Real.pi + s) < 0 := by
    rw [add_comm Real.pi s, Real.cos_add_pi]; linarith
  have hsin_nn : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin s ≤ s := Real.sin_le hs0
  have hcos_ge : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos
  have hcos_le : Real.cos s ≤ 1 := Real.cos_le_one s
  have h1ps : 1 ≤ 1 + Real.sin s := by linarith
  set S := (-Real.cos (Real.pi + s)) / (1 - Real.sin (Real.pi + s))
  have hS_eq : S = Real.cos s / (1 + Real.sin s) := by
    dsimp [S]; rw [add_comm Real.pi s, Real.cos_add_pi, Real.sin_add_pi]; ring
  have hS_pos : 0 < S := by rw [hS_eq]; exact div_pos hcos_s_pos (by linarith)
  have hS_le1 : S ≤ 1 := by
    rw [hS_eq, div_le_one (by linarith)]; linarith
  have hκ0 : 0 < segKappa b c := segKappa_pos hc hcb
  have hκ1 : segKappa b c ≤ 1 := by linarith [segKappa_lt_half hc hcb]
  -- Since `0 < S ≤ 1` and `0 < κ ≤ 1`, `S ≤ S^κ ≤ 1`!
  have hS_le_Sk : S ≤ S ^ segKappa b c := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hS_pos hS_le1 hκ1
  have hSk_le1 : S ^ segKappa b c ≤ 1 := Real.rpow_le_one hS_pos.le hS_le1 hκ0.le
  have h1_sub_S : 1 - S ≤ 2 * s := by
    rw [hS_eq]
    have h1 : 1 - Real.cos s / (1 + Real.sin s) = (1 + Real.sin s - Real.cos s) / (1 + Real.sin s) := by
      field_simp [(by linarith : (1 + Real.sin s) ≠ 0)]
    rw [h1, div_le_iff₀ (by linarith)]
    nlinarith [hsin_nn, hsin_le, hcos_ge]
  unfold gBdry
  have hnpos : ¬ (0 < Real.cos (Real.pi + s)) := not_lt.2 hcos_neg.le
  simp only [hnpos, hcos_neg, ↓reduceIte, add_sub_cancel_left, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hSk_pos : 0 < S ^ segKappa b c := Real.rpow_pos_of_pos hS_pos _
  have hsin_le1 : Real.sin (segAngle b c) ≤ 1 := Real.sin_le_one _
  have hsin_pos : 0 < Real.sin (segAngle b c) := sin_segAngle_pos hc hcb
  have hden_ge1 : 1 ≤ S ^ segKappa b c + 1 := by linarith
  have habs : |b * Real.sin (segAngle b c) * (S ^ segKappa b c - 1) / (S ^ segKappa b c + 1)| =
      b * Real.sin (segAngle b c) * (1 - S ^ segKappa b c) / (S ^ segKappa b c + 1) := by
    rw [abs_of_nonpos]
    · ring
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le hsin_pos.le) (by linarith))
        (by linarith)
  rw [habs, div_le_iff₀ (by linarith)]
  have hstep1 : b * Real.sin (segAngle b c) * (1 - S ^ segKappa b c) ≤ b * (2 * s) := by
    have hsin_mul : b * Real.sin (segAngle b c) ≤ b := by nlinarith
    have hdiff_le : 1 - S ^ segKappa b c ≤ 2 * s := by linarith
    nlinarith [hSk_le1, hsin_pos]
  nlinarith [hden_ge1, mul_nonneg hb.le hs0]

/-- `gBdry b c θ = b` holds ONLY when `cos θ = 1` (i.e. `θ ∈ 2π ℤ`). -/
lemma gBdry_ne_b_of_cos_ne_one {b c : ℝ} (hc : 0 < c) (hcb : c < b) {θ : ℝ}
    (h1 : Real.cos θ ≠ 1) : gBdry b c θ ≠ (b : ℂ) := by
  have hb : 0 < b := lt_trans hc hcb
  set α := segAngle b c
  have hα0 : 0 < α := segAngle_pos hc hcb
  have hα1 : α < Real.pi / 2 := segAngle_lt_pi_div_two hc hcb
  by_cases hpos : 0 < Real.cos θ
  · intro heq
    unfold gBdry at heq
    simp only [hpos, ↓reduceIte] at heq
    have h1ms : 0 < 1 - Real.sin θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
    set R := Real.cos θ / (1 - Real.sin θ)
    set r := R ^ segKappa b c
    have hR : 0 < R := div_pos hpos h1ms
    have hr : 0 < r := Real.rpow_pos_of_pos hR _
    have hden_ne : (1 : ℂ) + (r : ℂ) * Complex.exp (-I * (α : ℂ)) ≠ 0 := by
      have hcos_pos : 0 < Real.cos α := by rw [cos_segAngle hc hcb]; exact div_pos hc hb
      have hre : 1 ≤ ((1 : ℂ) + (r : ℂ) * Complex.exp (-I * (α : ℂ))).re := by
        have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]; nlinarith
      intro h0; rw [h0, zero_re] at hre; linarith
    rw [div_eq_iff hden_ne] at heq
    have hcancel : Complex.exp (-I * (α : ℂ)) + (r : ℂ) =
        1 + (r : ℂ) * Complex.exp (-I * (α : ℂ)) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hb.ne') (by linear_combination heq)
    have hfac : (1 - (r : ℂ)) * (1 - Complex.exp (-I * (α : ℂ))) = 0 := by
      linear_combination -hcancel
    have he_ne : (1 : ℂ) - Complex.exp (-I * (α : ℂ)) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, sub_im, one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_im] at him
      linarith [sin_segAngle_pos hc hcb]
    have hr1 : r = 1 := by
      rcases mul_eq_zero.1 hfac with h | h
      · have := congrArg Complex.re h; simp at this; linarith
      · exact absurd h he_ne
    have hR1 : R = 1 := by
      by_contra hRne
      rcases lt_or_gt_of_ne hRne with hlt | hgt
      · have := Real.rpow_lt_one hR.le hlt (segKappa_pos hc hcb); linarith
      · have := Real.one_lt_rpow hgt (segKappa_pos hc hcb); linarith
    have hsin0 : Real.sin θ = 0 := by
      have hcr : Real.cos θ = 1 - Real.sin θ := (div_eq_one_iff_eq h1ms.ne').1 hR1
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hcos_eq1 : Real.cos θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    exact h1 hcos_eq1
  · intro heq
    have hre := congrArg Complex.re heq
    rw [ofReal_re] at hre
    unfold gBdry at hre
    by_cases hneg : Real.cos θ < 0
    · simp only [hpos, hneg, ↓reduceIte, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
        ofReal_im, mul_zero, sub_zero, add_zero] at hre
      linarith
    · simp only [hpos, hneg, ↓reduceIte] at hre
      have hcos_eq : Real.cos α = c / b := cos_segAngle hc hcb
      have hc_eq : c = b * Real.cos α := by rw [hcos_eq]; field_simp [hb.ne']
      split_ifs at hre
      · rw [mul_comm I (α : ℂ), mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re] at hre
        linarith
      · have : -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg] at hre
        linarith

/-! ## Section 3: Complex and Real Hardy Spaces `H²`, `H²_ℝ` on `AddCircle (2π)` -/

/-- Circle period `T = 2π`. -/
abbrev T2π : ℝ := 2 * Real.pi

instance fact_T2π_pos : Fact (0 < T2π) := ⟨Real.two_pi_pos⟩

/-- Normalized Haar probability measure on `AddCircle (2π)`. -/
abbrev μT : Measure (AddCircle T2π) := @AddCircle.haarAddCircle T2π fact_T2π_pos

/-- `L²` space on the circle `AddCircle (2π)` with normalized Haar measure. -/
abbrev L2T := Lp ℂ 2 μT

/-- Lift of `gBdry b c` to `AddCircle (2π)` via `Function.Periodic.lift`. -/
def gCircle (b c : ℝ) : AddCircle T2π → ℂ := (gBdry_periodic b c).lift

@[simp]
lemma gCircle_coe (b c : ℝ) (θ : ℝ) : gCircle b c (θ : AddCircle T2π) = gBdry b c θ := rfl

lemma fourier_T2π_coe (n : ℤ) (θ : ℝ) :
    @fourier T2π n (θ : AddCircle T2π) = Complex.exp (I * (n : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Measurability of `gBdry b c` on `ℝ`. -/
lemma measurable_gBdry (b c : ℝ) : Measurable (gBdry b c) := by
  unfold gBdry
  refine Measurable.ite (measurableSet_lt measurable_const Real.measurable_cos) ?_ ?_
  · have hR : Measurable (fun θ : ℝ => Real.cos θ / (1 - Real.sin θ)) :=
      Real.measurable_cos.div (measurable_const.sub Real.measurable_sin)
    have hRk : Measurable (fun θ : ℝ => (((Real.cos θ / (1 - Real.sin θ)) ^ segKappa b c : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp (hR.pow_const _)
    exact (measurable_const.mul (measurable_const.add hRk)).div
      (measurable_const.add (hRk.mul measurable_const))
  · refine Measurable.ite (measurableSet_lt Real.measurable_cos measurable_const) ?_ ?_
    · have hS : Measurable (fun θ : ℝ => (-Real.cos θ) / (1 - Real.sin θ)) :=
        Real.measurable_cos.neg.div (measurable_const.sub Real.measurable_sin)
      have hSk : Measurable (fun θ : ℝ => ((-Real.cos θ) / (1 - Real.sin θ)) ^ segKappa b c) :=
        hS.pow_const _
      exact measurable_const.add (measurable_const.mul
        (Complex.measurable_ofReal.comp
          ((measurable_const.mul (hSk.sub measurable_const)).div (hSk.add measurable_const))))
    · exact Measurable.ite (measurableSet_lt measurable_const Real.measurable_sin)
        measurable_const measurable_const

lemma measurable_periodic_lift {f : ℝ → ℂ} (hper : Function.Periodic f T2π) (hmeas : Measurable f) :
    Measurable hper.lift := by
  have heq : hper.lift = f ∘ Subtype.val ∘ (AddCircle.measurableEquivIoc T2π 0) := by
    ext t
    simp only [Function.comp_apply]
    have hcoe : (((AddCircle.measurableEquivIoc T2π 0 t : Set.Ioc (0 : ℝ) (0 + T2π)) : ℝ) : AddCircle T2π) = t :=
      (AddCircle.measurableEquivIoc T2π 0).symm_apply_apply t
    conv_lhs => rw [← hcoe]
    rfl
  rw [heq]
  exact hmeas.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc T2π 0).measurable)

lemma measurable_gCircle (b c : ℝ) : Measurable (gCircle b c) :=
  measurable_periodic_lift (gBdry_periodic b c) (measurable_gBdry b c)

lemma gCircle_norm_le {b c : ℝ} (hc : 0 < c) (hcb : c < b) (t : AddCircle T2π) :
    ‖gCircle b c t‖ ≤ b := by
  induction t using QuotientAddGroup.induction_on with
  | H θ => exact (gBdry_bounds hc hcb θ).1

lemma gCircle_re_ge {b c : ℝ} (hc : 0 < c) (hcb : c < b) (t : AddCircle T2π) :
    c ≤ (gCircle b c t).re := by
  induction t using QuotientAddGroup.induction_on with
  | H θ => exact (gBdry_bounds hc hcb θ).2

/-- **Key Cauchy-Integral + DCT Lemma:** If `F : ℂ → ℂ` is holomorphic on `𝔻`, uniformly bounded
by `M` on `𝔻`, and has radial limits `F (r e^{iθ}) → fBdry θ` as `r → 1⁻` for all `θ` with
`cos θ ≠ 0`, where `fBdry` is `2π`-periodic and measurable, then ALL negative Fourier
coefficients of `fBdry` vanish (`fourierCoeff fCircle (-k) = 0` for all `k ≥ 1`)! -/
lemma fourierCoeff_neg_eq_zero_of_holomorphic_disk
    {F : ℂ → ℂ} {fBdry : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hper : Function.Periodic fBdry T2π)
    (hmeas : Measurable fBdry)
    (hdiff : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ F z)
    (hbound : ∀ z : ℂ, ‖z‖ < 1 → ‖F z‖ ≤ M)
    (htend : ∀ θ : ℝ, Real.cos θ ≠ 0 →
      Tendsto (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1) (𝓝 (fBdry θ)))
    (k : ℕ) (hk : 1 ≤ k) :
    fourierCoeff (T := T2π) hper.lift (-(k : ℤ)) = 0 := by
  rw [fourierCoeff_eq_intervalIntegral (hper.lift) (-(k : ℤ)) 0, zero_add]
  -- Suffices to show `∫ θ in 0..2π, exp (I * k * θ) * fBdry θ = 0`.
  suffices hint : ∫ θ in (0 : ℝ)..T2π, Complex.exp (I * (k : ℂ) * (θ : ℂ)) * fBdry θ = 0 by
    have hcongr : ∫ θ in (0 : ℝ)..T2π, @fourier T2π (-(-(k : ℤ))) θ • hper.lift θ =
        ∫ θ in (0 : ℝ)..T2π, Complex.exp (I * (k : ℂ) * (θ : ℂ)) * fBdry θ := by
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      rw [neg_neg, fourier_T2π_coe, smul_eq_mul]
      rfl
    rw [hcongr, hint, smul_zero]
  -- Define sequence of radii `r_n = 1 - 1 / (n + 2) ∈ (0, 1)` tending to `1⁻`.
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n => by
    dsimp [rn]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hrn_lt1 : ∀ n : ℕ, rn n < 1 := fun n => by
    dsimp [rn]; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hrn_tend : Tendsto rn atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall (fun n => hrn_lt1 n)⟩
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rn] using tendsto_const_nhds.sub h0
  -- For each `n`, Cauchy's integral theorem on `closedBall 0 1` gives `∫ 0..2π = 0`!
  have hzero_n : ∀ n : ℕ,
      ∫ θ in (0 : ℝ)..T2π, Complex.exp (I * (k : ℂ) * (θ : ℂ)) *
        F ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) = 0 := by
    intro n
    let Hn : ℂ → ℂ := fun z => F ((rn n : ℂ) * z) * z ^ (k - 1)
    have hHn_diff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ Hn z := by
      intro z hz
      have hnorm_rz : ‖(rn n : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_pos n).le]
        have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        nlinarith [hrn_pos n, hrn_lt1 n]
      have hF : DifferentiableAt ℂ (fun w => F ((rn n : ℂ) * w)) z :=
        (hdiff _ hnorm_rz).comp z ((differentiableAt_const _).mul differentiableAt_id)
      exact hF.mul (differentiableAt_id.pow (k - 1))
    have hci : (∮ z in C((0 : ℂ), (1 : ℝ)), Hn z) = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
        Set.countable_empty
        (fun z hz => (hHn_diff z hz).continuousAt.continuousWithinAt)
        (fun z hz => hHn_diff z (Metric.ball_subset_closedBall hz.1))
    -- Unfold `circleIntegral`: `∮ z in C(0, 1), Hn z = I * ∫ θ in 0..2π, exp(I*k*θ) * F(rn n * e^{iθ})`!
    have hci_eq : (∮ z in C((0 : ℂ), (1 : ℝ)), Hn z) =
        I * ∫ θ in (0 : ℝ)..T2π, Complex.exp (I * (k : ℂ) * (θ : ℂ)) *
          F ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      simp only [deriv_circleMap, circleMap, zero_add, ofReal_one, one_mul, smul_eq_mul, Hn]
      have hexp : Complex.exp ((θ : ℂ) * I) * (Complex.exp ((θ : ℂ) * I)) ^ (k - 1) =
          Complex.exp (I * (k : ℂ) * (θ : ℂ)) := by
        rw [← pow_succ', show (k - 1) + 1 = k by omega, ← Complex.exp_nat_mul]
        congr 1; ring
      calc Complex.exp ((θ : ℂ) * I) * I * (F ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) *
              Complex.exp ((θ : ℂ) * I) ^ (k - 1))
          = I * ((Complex.exp ((θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) ^ (k - 1)) *
              F ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I))) := by ring
        _ = I * (Complex.exp (I * (k : ℂ) * (θ : ℂ)) *
              F ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I))) := by rw [hexp]
    rw [hci_eq] at hci
    exact mul_left_cancel₀ I_ne_zero (by simpa using hci)
  -- Apply Dominated Convergence on `volume.restrict (Ioc 0 (2π))` as `n → ∞`!
  have hcos_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) T2π)), Real.cos θ ≠ 0 := by
    have hsub : {θ : ℝ | Real.cos θ = 0} ∩ Ioc (0 : ℝ) T2π ⊆ {Real.pi / 2, 3 * Real.pi / 2} := by
      rintro θ ⟨hcos0, h0, h2pi⟩
      simp only [Set.mem_setOf_eq] at hcos0
      by_cases h1 : θ = Real.pi / 2
      · exact Or.inl h1
      by_cases h2 : θ = 3 * Real.pi / 2
      · exact Or.inr h2
      exfalso
      rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
      · have hpos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt1⟩
        linarith
      · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
        · have hneg : Real.cos θ < 0 := by
            have h := Real.cos_pos_of_mem_Ioo (x := θ - Real.pi) ⟨by linarith, by linarith⟩
            rw [Real.cos_sub_pi] at h
            linarith
          linarith
        · have hpos : 0 < Real.cos θ := by
            have h := Real.cos_pos_of_mem_Ioo (x := θ - 2 * Real.pi)
              ⟨by linarith, by dsimp [T2π] at h2pi; linarith [Real.pi_pos]⟩
            rwa [Real.cos_sub_two_pi] at h
          linarith
    have hnull : (volume : Measure ℝ) ({θ : ℝ | Real.cos θ = 0} ∩ Ioc (0 : ℝ) T2π) = 0 :=
      measure_mono_null hsub ((Set.toFinite ({Real.pi / 2, 3 * Real.pi / 2} : Set ℝ)).measure_zero volume)
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    simpa [Set.compl_def, Set.inter_comm] using hnull
  have htend_int : Tendsto
      (fun n : ℕ => ∫ θ in Ioc (0 : ℝ) T2π, Complex.exp (I * (k : ℂ) * (θ : ℂ)) *
        F ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)))
      atTop
      (𝓝 (∫ θ in Ioc (0 : ℝ) T2π, Complex.exp (I * (k : ℂ) * (θ : ℂ)) * fBdry θ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
    · intro n
      refine Continuous.aestronglyMeasurable ?_
      have hFc : Continuous (fun θ : ℝ => F ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I))) := by
        refine continuous_iff_continuousAt.2 (fun θ => ?_)
        have hnorm : ‖(rn n : ℂ) * Complex.exp ((θ : ℂ) * I)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_pos n).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hrn_lt1 n
        have hinner : Continuous (fun t : ℝ => (rn n : ℂ) * Complex.exp ((t : ℂ) * I)) :=
          continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
        exact ContinuousAt.comp (g := F)
          (f := fun t : ℝ => (rn n : ℂ) * Complex.exp ((t : ℂ) * I))
          (hdiff _ hnorm).continuousAt hinner.continuousAt
      exact ((continuous_const.mul Complex.continuous_ofReal).cexp).mul hFc
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · intro n
      refine ae_of_all _ (fun θ => ?_)
      have hexp1 : ‖Complex.exp (I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
        have : I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hnorm : ‖(rn n : ℂ) * Complex.exp ((θ : ℂ) * I)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_pos n).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hrn_lt1 n
      rw [norm_mul, hexp1, one_mul]
      exact hbound _ hnorm
    · filter_upwards [hcos_ae] with θ hcos
      exact tendsto_const_nhds.mul ((htend θ hcos).comp hrn_tend)
  have hzero_set : ∀ n : ℕ,
      ∫ θ in Ioc (0 : ℝ) T2π, Complex.exp (I * (k : ℂ) * (θ : ℂ)) *
        F ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) = 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact hzero_n n
  have hlim0 : ∫ θ in Ioc (0 : ℝ) T2π, Complex.exp (I * (k : ℂ) * (θ : ℂ)) * fBdry θ = 0 :=
    tendsto_nhds_unique htend_int (by simp [hzero_set])
  rwa [intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- All negative Fourier coefficients of `gCircle b c` vanish! -/
lemma fourierCoeff_gCircle_neg_eq_zero {b c : ℝ} (hc : 0 < c) (hcb : c < b)
    (n : ℤ) (hn : n < 0) :
    fourierCoeff (T := T2π) (gCircle b c) n = 0 := by
  have hpos : 1 ≤ (-n).toNat := by omega
  have hcast : -(((-n).toNat : ℕ) : ℤ) = n := by omega
  rw [← hcast]
  exact fourierCoeff_neg_eq_zero_of_holomorphic_disk (lt_trans hc hcb).le
    (gBdry_periodic b c) (measurable_gBdry b c)
    (fun z hz => differentiableAt_gDisk hc hcb hz)
    (fun z hz => (gDisk_mem_Omega hc hcb hz).1.le)
    (fun θ hcos => tendsto_gDisk_radial hc hcb hcos)
    (-n).toNat hpos

/-- All Fourier coefficients of `gCircle b c` are REAL (because `gBdry (-θ) = conj (gBdry θ)`). -/
lemma fourierCoeff_gCircle_im_eq_zero {b c : ℝ} (hc : 0 < c) (hcb : c < b) (n : ℤ) :
    (fourierCoeff (T := T2π) (gCircle b c) n).im = 0 := by
  rw [fourierCoeff_eq_intervalIntegral (gCircle b c) n (-Real.pi)]
  have hpi2 : -Real.pi + T2π = Real.pi := by dsimp [T2π]; ring
  rw [hpi2]
  -- Show the integral equals its own complex conjugate via `θ ↦ -θ`!
  set J : ℂ := ∫ θ in (-Real.pi)..Real.pi, @fourier T2π (-n) θ • gCircle b c θ
  have hconj_eq : conj J = J := by
    have hpt : ∀ θ : ℝ,
        conj (@fourier T2π (-n) θ • gCircle b c θ) =
        @fourier T2π (-n) (-θ : ℝ) • gCircle b c (-θ : ℝ) := by
      intro θ
      simp only [smul_eq_mul, gCircle_coe, fourier_T2π_coe, map_mul, ← Complex.exp_conj,
        gBdry_neg hc hcb]
      congr 2
      simp only [map_mul, Complex.conj_I, map_neg, map_intCast, Complex.conj_ofReal,
        Complex.ofReal_neg]
      ring
    have h1 : conj J = ∫ θ in (-Real.pi)..Real.pi, conj (@fourier T2π (-n) θ • gCircle b c θ) := by
      dsimp [J]
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_conj,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have h2 : ∫ θ in (-Real.pi)..Real.pi, conj (@fourier T2π (-n) θ • gCircle b c θ) =
        ∫ θ in (-Real.pi)..Real.pi, @fourier T2π (-n) (-θ : ℝ) • gCircle b c (-θ : ℝ) :=
      intervalIntegral.integral_congr fun θ _ => hpt θ
    have h3 := intervalIntegral.integral_comp_neg
      (f := fun θ : ℝ => @fourier T2π (-n) θ • gCircle b c θ) (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at h3
    exact h1.trans (h2.trans h3)
  have himJ : J.im = 0 := by
    have := congrArg Complex.im hconj_eq
    simp at this
    linarith
  simp only [real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, himJ, mul_zero]

lemma fourierCoeff_L2T_eq_inner (f : L2T) (n : ℤ) :
    fourierCoeff (T := T2π) f n = inner ℂ (@fourierLp T2π fact_T2π_pos 2 _ n) f := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]

/-- Complex Hardy space `H² ⊂ L²(AddCircle 2π)`: functions with zero negative Fourier coeffs. -/
def H2 : Submodule ℂ L2T where
  carrier := {f : L2T | ∀ n : ℤ, n < 0 → fourierCoeff (T := T2π) f n = 0}
  add_mem' := by
    intro f g hf hg n hn
    rw [fourierCoeff_L2T_eq_inner, inner_add_right, ← fourierCoeff_L2T_eq_inner,
      ← fourierCoeff_L2T_eq_inner, hf n hn, hg n hn, add_zero]
  zero_mem' := by
    intro n _
    rw [fourierCoeff_L2T_eq_inner, inner_zero_right]
  smul_mem' := by
    intro c f hf n hn
    rw [fourierCoeff_L2T_eq_inner, inner_smul_right, ← fourierCoeff_L2T_eq_inner,
      hf n hn, mul_zero]

/-- Real Hardy space `H²_ℝ ⊂ L²(AddCircle 2π)`: `H²` functions with real Fourier coefficients. -/
def H2R : Submodule ℝ L2T where
  carrier := {f : L2T | (∀ n : ℤ, n < 0 → fourierCoeff (T := T2π) f n = 0) ∧
    (∀ n : ℤ, (fourierCoeff (T := T2π) f n).im = 0)}
  add_mem' := by
    intro f g hf hg
    refine ⟨fun n hn => ?_, fun n => ?_⟩
    · rw [fourierCoeff_L2T_eq_inner, inner_add_right, ← fourierCoeff_L2T_eq_inner,
        ← fourierCoeff_L2T_eq_inner, hf.1 n hn, hg.1 n hn, add_zero]
    · rw [fourierCoeff_L2T_eq_inner, inner_add_right, ← fourierCoeff_L2T_eq_inner,
        ← fourierCoeff_L2T_eq_inner, add_im, hf.2 n, hg.2 n, add_zero]
  zero_mem' := by
    refine ⟨fun n _ => ?_, fun n => ?_⟩
    · rw [fourierCoeff_L2T_eq_inner, inner_zero_right]
    · rw [fourierCoeff_L2T_eq_inner, inner_zero_right, zero_im]
  smul_mem' := by
    intro r f hf
    have hsmul : (r • f : L2T) = ((r : ℂ) • f : L2T) := rfl
    refine ⟨fun n hn => ?_, fun n => ?_⟩
    · rw [hsmul, fourierCoeff_L2T_eq_inner, inner_smul_right, ← fourierCoeff_L2T_eq_inner,
        hf.1 n hn, mul_zero]
    · rw [hsmul, fourierCoeff_L2T_eq_inner, inner_smul_right, ← fourierCoeff_L2T_eq_inner,
        mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hf.2 n, mul_zero]

/-- Direct continuity of `f ↦ fourierCoeff f n` via inner product with `fourierLp 2 n`. -/
lemma continuous_fourierCoeff_L2T' (n : ℤ) :
    Continuous (fun f : L2T => fourierCoeff (T := T2π) f n) := by
  have heq : (fun f : L2T => fourierCoeff (T := T2π) f n) =
      fun f : L2T => inner ℂ (@fourierLp T2π fact_T2π_pos 2 _ n) f :=
    funext fun f => fourierCoeff_L2T_eq_inner f n
  rw [heq]
  exact continuous_const.inner continuous_id

lemma isClosed_H2 : IsClosed (H2 : Set L2T) := by
  have h : (H2 : Set L2T) = ⋂ (n : ℤ) (_ : n < 0),
      (fun f : L2T => fourierCoeff (T := T2π) f n) ⁻¹' {0} := by
    ext f; simp [H2]
  rw [h]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_fourierCoeff_L2T' n)

lemma isClosed_H2R : IsClosed (H2R : Set L2T) := by
  have h : (H2R : Set L2T) = (H2 : Set L2T) ∩
      ⋂ (n : ℤ), (fun f : L2T => (fourierCoeff (T := T2π) f n).im) ⁻¹' {0} := by
    ext f; simp [H2R, H2]
  rw [h]
  exact isClosed_H2.inter (isClosed_iInter fun n =>
    isClosed_singleton.preimage (Complex.continuous_im.comp (continuous_fourierCoeff_L2T' n)))

instance : CompleteSpace H2 := isClosed_H2.completeSpace_coe
instance : CompleteSpace H2R := isClosed_H2R.completeSpace_coe

/-- Constant function `1` in `L2T`, `H2`, and `H2R`. -/
def oneL2 : L2T := @fourierLp T2π fact_T2π_pos 2 _ 0

lemma coeFn_oneL2 : (oneL2 : AddCircle T2π → ℂ) =ᵐ[μT] fun _ => 1 := by
  filter_upwards [coeFn_fourierLp (T := T2π) 2 0] with t ht
  exact ht.trans (by simp)

lemma fourierCoeff_oneL2 (n : ℤ) :
    fourierCoeff (T := T2π) oneL2 n = if n = 0 then 1 else 0 := by
  rw [fourierCoeff_congr_ae coeFn_oneL2, fourierCoeff_const]
  simp [Pi.single_apply]

def oneH2 : H2 := ⟨oneL2, fun n hn => by rw [fourierCoeff_oneL2]; simp [ne_of_lt hn]⟩

def oneH2R : H2R := ⟨oneL2,
  ⟨fun n hn => by rw [fourierCoeff_oneL2]; simp [ne_of_lt hn],
   fun n => by rw [fourierCoeff_oneL2]; split_ifs <;> simp⟩⟩

/-- Canonical real-linear isometric embedding `H2R → H2`. -/
def toH2 (f : H2R) : H2 := ⟨f.1, f.2.1⟩

lemma toH2_norm (f : H2R) : ‖toH2 f‖ = ‖f‖ := rfl

/-! ## Section 4: Parseval Convolution & Elementary 3-Line Hardy Uniqueness -/

lemma L2T_norm_sq_eq_integral (f : L2T) :
    ‖f‖ ^ 2 = ∫ t : AddCircle T2π, ‖f t‖ ^ 2 ∂μT := by
  have H := congrArg RCLike.re (@L2.inner_def (AddCircle T2π) ℂ ℂ _ _ _ _ _ f f)
  rw [← integral_re (L2.integrable_inner f f)] at H
  simp only [← norm_sq_eq_re_inner] at H
  exact H

lemma memLp_conj {f : AddCircle T2π → ℂ} (hf : MemLp f 2 μT) :
    MemLp (fun t => conj (f t)) 2 μT :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun t => by simp)

lemma memLp_mul_bdd {φ f : AddCircle T2π → ℂ} (hf : MemLp f 2 μT)
    (hφm : AEStronglyMeasurable φ μT) {B : ℝ} (hB : 0 ≤ B) (hφb : ∀ t, ‖φ t‖ ≤ B) :
    MemLp (fun t => φ t * f t) 2 μT :=
  (hf.const_mul (B : ℂ)).mono (hφm.mul hf.aestronglyMeasurable) (ae_of_all _ fun t => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hφb t) (norm_nonneg _))

/-- Pointwise norm of `@fourier T2π n t` equals `1`. -/
lemma fourier_apply_norm (n : ℤ) (t : AddCircle T2π) : ‖@fourier T2π n t‖ = 1 := by
  induction t using QuotientAddGroup.induction_on with
  | H θ =>
    rw [fourier_T2π_coe]
    have : I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

/-- **Parseval Convolution Identity for `L²` products:**
For any `f₁, f₂ ∈ L2T` and `N : ℤ`, the `N`-th Fourier coefficient of `f₁ * f₂ ∈ L¹` equals
`∑' k : ℤ, fourierCoeff f₁ (N - k) * fourierCoeff f₂ k`. -/
lemma hasSum_fourierCoeff_mul (f₁ f₂ : L2T) (N : ℤ) :
    HasSum (fun k : ℤ => fourierCoeff (T := T2π) f₁ (N - k) * fourierCoeff (T := T2π) f₂ k)
      (fourierCoeff (T := T2π) (fun t => f₁ t * f₂ t) N) := by
  -- Define `h(t) := fourier N t * conj (f₁ t) ∈ L2T`.
  have hmem : MemLp (fun t : AddCircle T2π => @fourier T2π N t * conj (f₁ t)) 2 μT :=
    memLp_mul_bdd (memLp_conj (Lp.memLp f₁)) ((@fourier T2π N).continuous.aestronglyMeasurable)
      zero_le_one (fun t => by simp [fourier_norm])
  set h : L2T := hmem.toLp _
  -- Step 1: `inner ℂ h f₂ = fourierCoeff (f₁ * f₂) N`!
  have hinner : inner ℂ h f₂ = fourierCoeff (T := T2π) (fun t => f₁ t * f₂ t) N := by
    rw [MeasureTheory.L2.inner_def, fourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply', smul_eq_mul]
    simp only [map_mul, Complex.conj_conj, ← fourier_neg]
    ring
  -- Step 2: `conj (fourierCoeff h k) = fourierCoeff f₁ (N - k)` for every `k : ℤ`!
  have hcoeff : ∀ k : ℤ, conj (fourierCoeff (T := T2π) h k) = fourierCoeff (T := T2π) f₁ (N - k) := by
    intro k
    rw [fourierCoeff, fourierCoeff, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with t ht
    rw [ht, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Complex.conj_conj]
    have hfour : conj (@fourier T2π (-k) t) * conj (@fourier T2π N t) =
        @fourier T2π (-(N - k)) t := by
      rw [← fourier_neg, ← fourier_neg, neg_neg, ← fourier_add]
      congr 1; ring
    calc conj (@fourier T2π (-k) t) * (conj (@fourier T2π N t) * f₁ t)
        = (conj (@fourier T2π (-k) t) * conj (@fourier T2π N t)) * f₁ t := by ring
      _ = @fourier T2π (-(N - k)) t * f₁ t := by rw [hfour]
  -- Step 3: Apply `hasSum_inner` from `fourierBasis.hasSum_repr`!
  have hsum : HasSum (fun k : ℤ => inner ℂ h (fourierCoeff (T := T2π) f₂ k •
      @fourierLp T2π fact_T2π_pos 2 _ k)) (inner ℂ h f₂) :=
    (hasSum_fourier_series_L2 f₂).mapL (innerSL ℂ h)
  rw [hinner] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [inner_smul_right, ← hcoeff k]
  have hrep : inner ℂ h (@fourierLp T2π fact_T2π_pos 2 _ k) =
      conj (fourierCoeff (T := T2π) h k) := by
    rw [← inner_conj_symm, ← coe_fourierBasis, ← HilbertBasis.repr_apply_apply,
      fourierBasis_repr]
  rw [hrep, mul_comm]

/-- For `f₁, f₂ ∈ H2`: negative Fourier coefficients of `f₁ * f₂` vanish, and the `N`-th
coefficient (`N : ℕ`) is the finite Cauchy convolution `∑ k ∈ range (N+1), f̂₁(N-k) f̂₂(k)`. -/
lemma fourierCoeff_mul_H2_neg {f₁ f₂ : L2T} (h₁ : f₁ ∈ H2) (h₂ : f₂ ∈ H2)
    {N : ℤ} (hN : N < 0) :
    fourierCoeff (T := T2π) (fun t => f₁ t * f₂ t) N = 0 := by
  have hs := hasSum_fourierCoeff_mul f₁ f₂ N
  have hzero : ∀ k : ℤ, fourierCoeff (T := T2π) f₁ (N - k) * fourierCoeff (T := T2π) f₂ k = 0 := by
    intro k
    rcases lt_or_ge k 0 with hk | hk
    · rw [h₂ k hk, mul_zero]
    · rw [h₁ (N - k) (by omega), zero_mul]
  exact hs.unique (by simpa [hzero] using hasSum_zero)

lemma fourierCoeff_mul_H2_nat {f₁ f₂ : L2T} (h₁ : f₁ ∈ H2) (h₂ : f₂ ∈ H2) (N : ℕ) :
    fourierCoeff (T := T2π) (fun t => f₁ t * f₂ t) (N : ℤ) =
    ∑ k ∈ Finset.range (N + 1),
      fourierCoeff (T := T2π) f₁ ((N : ℤ) - (k : ℤ)) * fourierCoeff (T := T2π) f₂ (k : ℤ) := by
  have hs := hasSum_fourierCoeff_mul f₁ f₂ (N : ℤ)
  let S : Finset ℤ := (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ))
  have hsupp : ∀ k : ℤ, k ∉ S →
      fourierCoeff (T := T2π) f₁ ((N : ℤ) - k) * fourierCoeff (T := T2π) f₂ k = 0 := by
    intro k hk
    rcases lt_or_ge k 0 with hk0 | hk0
    · rw [h₂ k hk0, mul_zero]
    · have hkgt : (N : ℤ) < k := by
        by_contra hle; push Not at hle
        apply hk
        rw [Finset.mem_image]
        exact ⟨k.toNat, Finset.mem_range.2 (by omega), by omega⟩
      rw [h₁ ((N : ℤ) - k) (by omega), zero_mul]
  have hfin : HasSum
      (fun k : ℤ => fourierCoeff (T := T2π) f₁ ((N : ℤ) - k) * fourierCoeff (T := T2π) f₂ k)
      (∑ k ∈ S, fourierCoeff (T := T2π) f₁ ((N : ℤ) - k) * fourierCoeff (T := T2π) f₂ k) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have heq := hs.unique hfin
  rw [heq, Finset.sum_image]
  intro a _ b _ hab; exact Int.ofNat.inj hab

/-- **Elementary 3-Line Hardy Uniqueness Theorem:**
If `f ∈ H2` vanishes a.e. on the right semicircle `(-π/2, π/2)`, then `f = 0`!
Proof: `f(θ) * f(θ + π) = 0` a.e. on `AddCircle (2π)`; Parseval convolution gives
`∑_{k=0}^N (-1)^k f̂(N-k) f̂(k) = 0`, so minimal nonzero `m` yields `(-1)^m f̂(m)^2 = 0`. -/
theorem hardy_eq_zero_of_ae_zero_right {f : H2}
    (hzero : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))),
      (f.1 : AddCircle T2π → ℂ) (θ : AddCircle T2π) = 0) :
    f = 0 := by
  -- Construct the π-rotated function `f_rot(t) := f(t + π) ∈ L2T`.
  let shift : AddCircle T2π := (Real.pi : AddCircle T2π)
  have hshift2 : shift + shift = 0 := by
    dsimp [shift]
    rw [← QuotientAddGroup.mk_add]
    have : Real.pi + Real.pi = T2π := by dsimp [T2π]; ring
    rw [this, AddCircle.coe_period]
  have hmeas_shift : MeasurePreserving (fun t : AddCircle T2π => t + shift) μT μT :=
    measurePreserving_add_right μT shift
  have hmem_rot : MemLp (fun t : AddCircle T2π => (f.1 : AddCircle T2π → ℂ) (t + shift)) 2 μT :=
    (Lp.memLp f.1).comp_measurePreserving hmeas_shift
  set fRot : L2T := hmem_rot.toLp _
  -- Compute Fourier coefficients of `fRot`: `fourierCoeff fRot n = (-1)^n * fourierCoeff f n`!
  have hrot_coeff : ∀ n : ℤ, fourierCoeff (T := T2π) fRot n =
      ((-1 : ℂ) ^ n) * fourierCoeff (T := T2π) f.1 n := by
    intro n
    rw [fourierCoeff_congr_ae hmem_rot.coeFn_toLp, fourierCoeff, fourierCoeff]
    have hfour_shift : ∀ t : AddCircle T2π,
        @fourier T2π (-n) t = ((-1 : ℂ) ^ n) * @fourier T2π (-n) (t + shift) := by
      intro t
      induction t using QuotientAddGroup.induction_on with
      | H θ =>
        have hadd : (θ : AddCircle T2π) + shift = ((θ + Real.pi : ℝ) : AddCircle T2π) := rfl
        rw [hadd, fourier_T2π_coe, fourier_T2π_coe]
        have h1 : I * ((-n : ℤ) : ℂ) * ((θ + Real.pi : ℝ) : ℂ) =
            I * ((-n : ℤ) : ℂ) * (θ : ℂ) + ((-n : ℤ) : ℂ) * ((Real.pi : ℂ) * I) := by
          push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
        have hpow : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ (-n)) = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero]
        calc Complex.exp (I * ((-n : ℤ) : ℂ) * (θ : ℂ))
            = 1 * Complex.exp (I * ((-n : ℤ) : ℂ) * (θ : ℂ)) := (one_mul _).symm
          _ = ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ (-n)) * Complex.exp (I * ((-n : ℤ) : ℂ) * (θ : ℂ)) := by rw [hpow]
          _ = ((-1 : ℂ) ^ n) * (Complex.exp (I * ((-n : ℤ) : ℂ) * (θ : ℂ)) * (-1 : ℂ) ^ (-n)) := by ring
    have hcongr : ∫ t : AddCircle T2π, @fourier T2π (-n) t • f.1 (t + shift) ∂μT =
        ∫ t : AddCircle T2π, ((-1 : ℂ) ^ n) * (@fourier T2π (-n) (t + shift) * f.1 (t + shift)) ∂μT := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [smul_eq_mul, hfour_shift t, mul_assoc]
    rw [hcongr, integral_const_mul]
    congr 1
    have hcomp := hmeas_shift.integral_comp (MeasurableEquiv.addRight shift).measurableEmbedding
      (fun u : AddCircle T2π => @fourier T2π (-n) u * f.1 u)
    rw [hcomp]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [smul_eq_mul]
  have hfRot_H2 : fRot ∈ H2 := by
    intro n hn
    rw [hrot_coeff n, f.2 n hn, mul_zero]
  -- Show `f(t) * fRot(t) = 0` a.e. on `AddCircle (2π)`!
  have hprod_zero_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + T2π))),
      (f.1 : AddCircle T2π → ℂ) (θ : AddCircle T2π) *
        (f.1 : AddCircle T2π → ℂ) ((θ : AddCircle T2π) + shift) = 0 := by
    -- Split `Ioc (-π/2) (3π/2)` into `(-π/2, π/2)` (where `f = 0`), `{π/2, 3π/2}` (null),
    -- and `(π/2, 3π/2)` (where `θ - π ∈ (-π/2, π/2)` so `f(θ + π) = f(θ - π) = 0`)!
    have hzero_left : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (Real.pi / 2) (3 * Real.pi / 2))),
        (f.1 : AddCircle T2π → ℂ) ((θ : AddCircle T2π) + shift) = 0 := by
      have hmp : MeasurePreserving (fun θ : ℝ => θ - Real.pi) (volume : Measure ℝ) (volume : Measure ℝ) :=
        measurePreserving_sub_right (volume : Measure ℝ) Real.pi
      have himg : (fun θ : ℝ => θ - Real.pi) ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) =
          Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
        ext θ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hzero' : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (Real.pi / 2) (3 * Real.pi / 2))),
          (f.1 : AddCircle T2π → ℂ) (((θ - Real.pi : ℝ) : AddCircle T2π)) = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioo] at hzero ⊢
        have hcomp := hmp.quasiMeasurePreserving.ae hzero
        filter_upwards [hcomp] with θ hθ hmem
        exact hθ (by rw [← himg] at hmem; exact hmem)
      filter_upwards [hzero'] with θ hθ
      have heq : (θ : AddCircle T2π) + shift = ((θ - Real.pi : ℝ) : AddCircle T2π) := by
        calc (θ : AddCircle T2π) + shift
            = ((θ + Real.pi : ℝ) : AddCircle T2π) := rfl
          _ = (((θ - Real.pi) + T2π : ℝ) : AddCircle T2π) := by
              congr 1; dsimp [T2π]; ring
          _ = ((θ - Real.pi : ℝ) : AddCircle T2π) + (T2π : AddCircle T2π) := rfl
          _ = ((θ - Real.pi : ℝ) : AddCircle T2π) := by rw [AddCircle.coe_period, add_zero]
      rwa [heq]
    rw [ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Ioo] at hzero hzero_left
    have hpt : ∀ᵐ (θ : ℝ) ∂(volume : Measure ℝ), θ ≠ Real.pi / 2 ∧ θ ≠ 3 * Real.pi / 2 := by
      rw [ae_iff]
      have hsub : {θ : ℝ | ¬ (θ ≠ Real.pi / 2 ∧ θ ≠ 3 * Real.pi / 2)} ⊆
          {Real.pi / 2, 3 * Real.pi / 2} := by
        intro θ h; simp only [Set.mem_setOf_eq, not_and_or, not_not] at h; simpa using h
      exact measure_mono_null hsub ((Set.toFinite _).measure_zero (volume : Measure ℝ))
    filter_upwards [hzero, hzero_left, hpt] with θ hR hL ⟨hne1, hne2⟩ ⟨ha, hb⟩
    have hb' : θ ≤ 3 * Real.pi / 2 := by dsimp [T2π] at hb; linarith
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · rw [hR ⟨ha, hlt⟩, zero_mul]
    · have hlt2 : θ < 3 * Real.pi / 2 := lt_of_le_of_ne hb' hne2
      rw [hL ⟨hgt, hlt2⟩, mul_zero]
  -- Deduce `fourierCoeff (f * fRot) N = 0` for EVERY `N : ℕ`!
  have hconv_zero : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + 1),
        fourierCoeff (T := T2π) f.1 ((N : ℤ) - (k : ℤ)) *
        (((-1 : ℂ) ^ (k : ℤ)) * fourierCoeff (T := T2π) f.1 (k : ℤ)) = 0 := by
    intro N
    have h1 := fourierCoeff_mul_H2_nat f.2 hfRot_H2 N
    simp_rw [hrot_coeff] at h1
    rw [← h1]
    have hae_rot : (fun t => f.1 t * fRot t) =ᵐ[μT]
        (fun t => f.1 t * (f.1 : AddCircle T2π → ℂ) (t + shift)) := by
      filter_upwards [hmem_rot.coeFn_toLp] with t ht; rw [ht]
    rw [fourierCoeff_congr_ae hae_rot, fourierCoeff_eq_intervalIntegral _ (N : ℤ) (-(Real.pi / 2))]
    have hint0 : ∫ θ in (-(Real.pi / 2))..(-(Real.pi / 2) + T2π),
        @fourier T2π (-(N : ℤ)) θ •
          (f.1 (θ : AddCircle T2π) * f.1 ((θ : AddCircle T2π) + shift)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos])]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hprod_zero_ae] with θ hθ
      change @fourier T2π (-(N : ℤ)) θ •
        (f.1 (θ : AddCircle T2π) * f.1 ((θ : AddCircle T2π) + shift)) = 0
      rw [hθ, smul_zero]
    rw [hint0, smul_zero]
  -- Strong induction: `fourierCoeff f.1 m = 0` for all `m : ℕ`!
  have hall_nat : ∀ m : ℕ, fourierCoeff (T := T2π) f.1 (m : ℤ) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hsum0 := hconv_zero (2 * m)
      have hm_mem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.2 (by omega)
      have hterm : ∑ k ∈ Finset.range (2 * m + 1),
          fourierCoeff (T := T2π) f.1 (((2 * m : ℕ) : ℤ) - (k : ℤ)) *
          (((-1 : ℂ) ^ (k : ℤ)) * fourierCoeff (T := T2π) f.1 (k : ℤ)) =
          fourierCoeff (T := T2π) f.1 (((2 * m : ℕ) : ℤ) - (m : ℤ)) *
          (((-1 : ℂ) ^ (m : ℤ)) * fourierCoeff (T := T2π) f.1 (m : ℤ)) := by
        refine Finset.sum_eq_single m ?_ (fun h => absurd hm_mem h)
        intro k hk hkm
        have hk_lt : k < 2 * m + 1 := Finset.mem_range.1 hk
        rcases lt_or_gt_of_ne hkm with hlt | hgt
        · rw [ih k hlt, mul_zero, mul_zero]
        · have hsub : 2 * m - k < m := by omega
          have hcast : ((2 * m : ℕ) : ℤ) - (k : ℤ) = ((2 * m - k : ℕ) : ℤ) := by omega
          rw [hcast, ih (2 * m - k) hsub, zero_mul]
      rw [hterm, show ((2 * m : ℕ) : ℤ) - (m : ℤ) = (m : ℤ) by omega] at hsum0
      have hne : ((-1 : ℂ) ^ (m : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
      have hsq : fourierCoeff (T := T2π) f.1 (m : ℤ) * fourierCoeff (T := T2π) f.1 (m : ℤ) = 0 := by
        apply mul_left_cancel₀ hne
        linear_combination hsum0
      exact mul_self_eq_zero.1 hsq
  -- Hence ALL Fourier coefficients of `f.1` vanish, so `f = 0`!
  apply Subtype.ext
  apply (@fourierBasis T2π fact_T2π_pos).repr.injective
  ext n
  change (@fourierBasis T2π fact_T2π_pos).repr f.1 n = (@fourierBasis T2π fact_T2π_pos).repr 0 n
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_L2T_eq_inner 0 n, inner_zero_right]
  rcases lt_or_ge n 0 with hn | hn
  · exact f.2 n hn
  · have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← hcast]
    exact hall_nat n.toNat

/-! ## Section 5: Toeplitz Operator `M = T_g` on `H²` and `H²_ℝ`, Exact Spectrum, and Non-Surjectivity -/

/-- Pointwise multiplication operator by a bounded measurable function `φ : AddCircle T2π → ℂ`
on `L2T`, with operator norm `≤ B`. -/
def mulL2 (φ : AddCircle T2π → ℂ) (hmeas : Measurable φ) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ t, ‖φ t‖ ≤ B) : L2T →L[ℂ] L2T :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (memLp_mul_bdd (Lp.memLp f) hmeas.aestronglyMeasurable hB hbdd).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        have hfg := memLp_mul_bdd (Lp.memLp (f + g)) hmeas.aestronglyMeasurable hB hbdd
        have hf := memLp_mul_bdd (Lp.memLp f) hmeas.aestronglyMeasurable hB hbdd
        have hg := memLp_mul_bdd (Lp.memLp g) hmeas.aestronglyMeasurable hB hbdd
        filter_upwards [hfg.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add (hf.toLp _) (hg.toLp _)] with t h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have hcf := memLp_mul_bdd (Lp.memLp (c • f)) hmeas.aestronglyMeasurable hB hbdd
        have hf := memLp_mul_bdd (Lp.memLp f) hmeas.aestronglyMeasurable hB hbdd
        filter_upwards [hcf.coeFn_toLp, hf.coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (hf.toLp _)] with t h1 h2 h3 h4
        rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2]
        ring }
    B
    (fun f => by
      have hf := memLp_mul_bdd (Lp.memLp f) hmeas.aestronglyMeasurable hB hbdd
      set g : L2T := hf.toLp _
      change ‖g‖ ≤ B * ‖f‖
      have hsq : ‖g‖ ^ 2 ≤ (B * ‖f‖) ^ 2 := by
        rw [L2T_norm_sq_eq_integral g, mul_pow, L2T_norm_sq_eq_integral f, ← integral_const_mul]
        refine integral_mono_ae ((Lp.memLp g).integrable_norm_pow (by norm_num))
          (((Lp.memLp f).integrable_norm_pow (by norm_num)).const_mul (B ^ 2)) ?_
        filter_upwards [hf.coeFn_toLp] with t ht
        rw [ht, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbdd t) 2) (sq_nonneg _)
      nlinarith [norm_nonneg g, mul_nonneg hB (norm_nonneg f)])

lemma mulL2_norm_le (φ : AddCircle T2π → ℂ) (hmeas : Measurable φ) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ t, ‖φ t‖ ≤ B) : ‖mulL2 φ hmeas hB hbdd‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

lemma mulL2_apply_norm_le (φ : AddCircle T2π → ℂ) (hmeas : Measurable φ) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ t, ‖φ t‖ ≤ B) (f : L2T) : ‖mulL2 φ hmeas hB hbdd f‖ ≤ B * ‖f‖ :=
  le_trans (ContinuousLinearMap.le_opNorm _ f)
    (mul_le_mul_of_nonneg_right (mulL2_norm_le φ hmeas hB hbdd) (norm_nonneg f))

lemma mulL2_coeFn {φ : AddCircle T2π → ℂ} {hmeas : Measurable φ} {B : ℝ} {hB : 0 ≤ B}
    {hbdd : ∀ t, ‖φ t‖ ≤ B} (f : L2T) :
    (mulL2 φ hmeas hB hbdd f : AddCircle T2π → ℂ) =ᵐ[μT] fun t => φ t * f t :=
  (memLp_mul_bdd (Lp.memLp f) hmeas.aestronglyMeasurable hB hbdd).coeFn_toLp

/-- If `φ` is bounded, measurable, and has `fourierCoeff φ n = 0` for all `n < 0`, then
`mulL2 φ` leaves `H2` invariant! -/
lemma mulL2_mem_H2 {φ : AddCircle T2π → ℂ} {hmeas : Measurable φ} {B : ℝ} {hB : 0 ≤ B}
    {hbdd : ∀ t, ‖φ t‖ ≤ B} (hneg : ∀ n : ℤ, n < 0 → fourierCoeff (T := T2π) φ n = 0)
    {f : L2T} (hf : f ∈ H2) :
    mulL2 φ hmeas hB hbdd f ∈ H2 := by
  have hφ_mem : MemLp φ 2 μT := MemLp.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ hbdd)
  set φLp : L2T := hφ_mem.toLp φ
  have hφ_H2 : φLp ∈ H2 := by
    intro n hn
    rw [fourierCoeff_congr_ae hφ_mem.coeFn_toLp]
    exact hneg n hn
  intro N hN
  have hae : (mulL2 φ hmeas hB hbdd f : AddCircle T2π → ℂ) =ᵐ[μT] fun t => φLp t * f t := by
    filter_upwards [mulL2_coeFn f, hφ_mem.coeFn_toLp] with t h1 h2
    rw [h1, h2]
  rw [fourierCoeff_congr_ae hae]
  exact fourierCoeff_mul_H2_neg hφ_H2 hf hN

/-- If `φ` additionally has real Fourier coefficients, `mulL2 φ` leaves `H2R` invariant! -/
lemma mulL2_mem_H2R {φ : AddCircle T2π → ℂ} {hmeas : Measurable φ} {B : ℝ} {hB : 0 ≤ B}
    {hbdd : ∀ t, ‖φ t‖ ≤ B}
    (hneg : ∀ n : ℤ, n < 0 → fourierCoeff (T := T2π) φ n = 0)
    (hreal : ∀ n : ℤ, (fourierCoeff (T := T2π) φ n).im = 0)
    {f : L2T} (hf : f ∈ H2R) :
    mulL2 φ hmeas hB hbdd f ∈ H2R := by
  have hH2 : mulL2 φ hmeas hB hbdd f ∈ H2 := mulL2_mem_H2 hneg hf.1
  refine ⟨hH2, fun N => ?_⟩
  rcases lt_or_ge N 0 with hN | hN
  · rw [hH2 N hN, zero_im]
  · have hφ_mem : MemLp φ 2 μT := MemLp.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ hbdd)
    set φLp : L2T := hφ_mem.toLp φ
    have hφ_H2 : φLp ∈ H2 := fun n hn => by
      rw [fourierCoeff_congr_ae hφ_mem.coeFn_toLp]; exact hneg n hn
    have hae : (mulL2 φ hmeas hB hbdd f : AddCircle T2π → ℂ) =ᵐ[μT] fun t => φLp t * f t := by
      filter_upwards [mulL2_coeFn f, hφ_mem.coeFn_toLp] with t h1 h2; rw [h1, h2]
    have hcast : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN
    rw [fourierCoeff_congr_ae hae, ← hcast, fourierCoeff_mul_H2_nat hφ_H2 hf.1 N.toNat,
      Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_im, fourierCoeff_congr_ae hφ_mem.coeFn_toLp, hreal _, hf.2 _, mul_zero, zero_mul, add_zero]

/-- Complex Toeplitz operator `M_g : H2 →L[ℂ] H2` for `0 < c < b`. -/
def toeplitzH2 {b c : ℝ} (hc : 0 < c) (hcb : c < b) : H2 →L[ℂ] H2 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨mulL2 (gCircle b c) (measurable_gCircle b c) (lt_trans hc hcb).le
          (gCircle_norm_le hc hcb) f.1,
         mulL2_mem_H2 (fourierCoeff_gCircle_neg_eq_zero hc hcb) f.2⟩
      map_add' := fun f g => Subtype.ext (map_add _ f.1 g.1)
      map_smul' := fun r f => Subtype.ext (map_smul _ r f.1) }
    b
    (fun f => mulL2_apply_norm_le (gCircle b c) (measurable_gCircle b c) (lt_trans hc hcb).le
      (gCircle_norm_le hc hcb) f.1)

/-- Real Toeplitz operator `MR_g : H2R →L[ℝ] H2R` for `0 < c < b`. -/
def toeplitzH2R {b c : ℝ} (hc : 0 < c) (hcb : c < b) : H2R →L[ℝ] H2R :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨mulL2 (gCircle b c) (measurable_gCircle b c) (lt_trans hc hcb).le
          (gCircle_norm_le hc hcb) f.1,
         mulL2_mem_H2R (fourierCoeff_gCircle_neg_eq_zero hc hcb)
           (fourierCoeff_gCircle_im_eq_zero hc hcb) f.2⟩
      map_add' := fun f g => Subtype.ext (map_add _ f.1 g.1)
      map_smul' := fun r f => Subtype.ext (by
        have h : (r • f.1 : L2T) = ((r : ℂ) • f.1 : L2T) := rfl
        exact map_smul _ (r : ℂ) f.1) }
    b
    (fun f => mulL2_apply_norm_le (gCircle b c) (measurable_gCircle b c) (lt_trans hc hcb).le
      (gCircle_norm_le hc hcb) f.1)

lemma toH2_toeplitzH2R {b c : ℝ} (hc : 0 < c) (hcb : c < b) (f : H2R) :
    toH2 (toeplitzH2R hc hcb f) = toeplitzH2 hc hcb (toH2 f) := rfl

lemma toeplitzH2_norm_le {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    ‖toeplitzH2 hc hcb‖ ≤ b :=
  LinearMap.mkContinuous_norm_le _ (lt_trans hc hcb).le _

lemma toeplitzH2R_norm_le {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    ‖toeplitzH2R hc hcb‖ ≤ b :=
  LinearMap.mkContinuous_norm_le _ (lt_trans hc hcb).le _

lemma toeplitzH2_coeFn {b c : ℝ} (hc : 0 < c) (hcb : c < b) (f : H2) :
    ((toeplitzH2 hc hcb f).1 : AddCircle T2π → ℂ) =ᵐ[μT] fun t => gCircle b c t * f.1 t :=
  mulL2_coeFn f.1

/-- Direction 1 of the Exact Spectrum Theorem: `spectrum ℂ (toeplitzH2 hc hcb) ⊆ {w | ‖w‖ ≤ b ∧ c ≤ w.re}`. -/
private lemma spectrum_toeplitzH2_subset {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    spectrum ℂ (toeplitzH2 hc hcb) ⊆ {w : ℂ | ‖w‖ ≤ b ∧ c ≤ w.re} := by
  set M := toeplitzH2 hc hcb
  set K : Set ℂ := {w : ℂ | ‖w‖ ≤ b ∧ c ≤ w.re}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  intro lam hlam
  by_contra hnotK
  -- Distance from `lam` to the compact set `K` is strictly positive!
  have hK_compact : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hK_closed ?_
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := b)).subset (fun w hw => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw.1)
  have hK_nonempty : K.Nonempty := ⟨(b : ℂ), by
    simp [K, Complex.norm_real, Real.norm_of_nonneg (lt_trans hc hcb).le, hcb.le]⟩
  have hδ_pos : 0 < Metric.infDist lam K :=
    (hK_closed.notMem_iff_infDist_pos hK_nonempty).1 hnotK
  set δ := Metric.infDist lam K
  have hdist_ge : ∀ w ∈ K, δ ≤ ‖lam - w‖ := fun w hw => by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hw
  -- Construct the inverse symbol `hDisk z = (lam - gDisk b c z)⁻¹`, `hBdry θ = (lam - gBdry b c θ)⁻¹`!
  let hDisk : ℂ → ℂ := fun z => (lam - gDisk b c z)⁻¹
  let hBdry : ℝ → ℂ := fun θ => (lam - gBdry b c θ)⁻¹
  have hper : Function.Periodic hBdry T2π := fun θ => by
    dsimp [hBdry]; rw [gBdry_periodic b c θ]
  have hmeas : Measurable hBdry := (measurable_const.sub (measurable_gBdry b c)).inv
  have hbdd_disk : ∀ z : ℂ, ‖z‖ < 1 → ‖hDisk z‖ ≤ δ⁻¹ := by
    intro z hz
    have hmem : gDisk b c z ∈ K := by
      have h := gDisk_mem_Omega hc hcb hz
      exact ⟨h.1.le, h.2.le⟩
    have hge := hdist_ge _ hmem
    dsimp [hDisk]
    rw [norm_inv]
    exact inv_anti₀ hδ_pos hge
  have hbdd_bdry : ∀ t : AddCircle T2π, ‖hper.lift t‖ ≤ δ⁻¹ := by
    intro t
    induction t using QuotientAddGroup.induction_on with
    | H θ =>
      have hmem : gBdry b c θ ∈ K := gBdry_bounds hc hcb θ
      have hge := hdist_ge _ hmem
      change ‖(lam - gBdry b c θ)⁻¹‖ ≤ δ⁻¹
      rw [norm_inv]
      exact inv_anti₀ hδ_pos hge
  have hdiff_h : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ hDisk z := by
    intro z hz
    have hmem : gDisk b c z ∈ K := by
      have h := gDisk_mem_Omega hc hcb hz; exact ⟨h.1.le, h.2.le⟩
    have hne : lam - gDisk b c z ≠ 0 := by
      intro h0; have := hdist_ge _ hmem; rw [h0, norm_zero] at this; linarith
    exact ((differentiableAt_const lam).sub (differentiableAt_gDisk hc hcb hz)).inv hne
  have htend_h : ∀ θ : ℝ, Real.cos θ ≠ 0 →
      Tendsto (fun r : ℝ => hDisk ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) (𝓝[<] 1) (𝓝 (hBdry θ)) := by
    intro θ hcos
    have hne : lam - gBdry b c θ ≠ 0 := by
      intro h0; have := hdist_ge _ (gBdry_bounds hc hcb θ); rw [h0, norm_zero] at this; linarith
    exact (tendsto_const_nhds.sub (tendsto_gDisk_radial hc hcb hcos)).inv₀ hne
  have hneg_h : ∀ n : ℤ, n < 0 → fourierCoeff (T := T2π) hper.lift n = 0 := by
    intro n hn
    have hpos : 1 ≤ (-n).toNat := by omega
    have hcast : -(((-n).toNat : ℕ) : ℤ) = n := by omega
    rw [← hcast]
    exact fourierCoeff_neg_eq_zero_of_holomorphic_disk (inv_nonneg.2 hδ_pos.le)
      hper hmeas hdiff_h hbdd_disk htend_h (-n).toNat hpos
  -- Define bounded operator `B : H2 →L[ℂ] H2` (multiplication by `hper.lift`)!
  let B : H2 →L[ℂ] H2 := LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨mulL2 hper.lift (measurable_periodic_lift hper hmeas) (inv_nonneg.2 hδ_pos.le) hbdd_bdry f.1,
         mulL2_mem_H2 hneg_h f.2⟩
      map_add' := fun f g => Subtype.ext (map_add _ f.1 g.1)
      map_smul' := fun r f => Subtype.ext (map_smul _ r f.1) }
    δ⁻¹
    (fun f => mulL2_apply_norm_le hper.lift (measurable_periodic_lift hper hmeas)
      (inv_nonneg.2 hδ_pos.le) hbdd_bdry f.1)
  -- Verify `(lam • id - M) ∘ B = id` and `B ∘ (lam • id - M) = id`!
  have hne_all : ∀ t : AddCircle T2π, lam - gCircle b c t ≠ 0 := by
    intro t
    induction t using QuotientAddGroup.induction_on with
    | H θ =>
      intro h0
      rw [gCircle_coe] at h0
      have := hdist_ge _ (gBdry_bounds hc hcb θ)
      rw [h0, norm_zero] at this
      linarith
  have hmul_val : ∀ t : AddCircle T2π, (lam - gCircle b c t) * hper.lift t = 1 := by
    intro t
    induction t using QuotientAddGroup.induction_on with
    | H θ =>
      change (lam - gBdry b c θ) * (lam - gBdry b c θ)⁻¹ = 1
      exact mul_inv_cancel₀ (hne_all (θ : AddCircle T2π))
  have hcomp1 : (lam • (1 : H2 →L[ℂ] H2) - M) * B = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    apply Lp.ext
    change ((lam • (B f).1 - (M (B f)).1 : L2T) : AddCircle T2π → ℂ) =ᵐ[μT] (f.1 : AddCircle T2π → ℂ)
    have hB_ae : ((B f).1 : AddCircle T2π → ℂ) =ᵐ[μT] fun t => hper.lift t * f.1 t :=
      mulL2_coeFn (φ := hper.lift) (hmeas := measurable_periodic_lift hper hmeas)
        (hB := inv_nonneg.2 hδ_pos.le) (hbdd := hbdd_bdry) f.1
    filter_upwards [Lp.coeFn_sub (lam • (B f).1) (M (B f)).1, Lp.coeFn_smul lam (B f).1,
      toeplitzH2_coeFn hc hcb (B f), hB_ae] with t hsub hsmul hM hB
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM, hB]
    calc lam * (hper.lift t * f.1 t) - gCircle b c t * (hper.lift t * f.1 t)
        = ((lam - gCircle b c t) * hper.lift t) * f.1 t := by ring
      _ = f.1 t := by rw [hmul_val t, one_mul]
  have hcomp2 : B * (lam • (1 : H2 →L[ℂ] H2) - M) = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    apply Lp.ext
    change ((B (lam • f - M f)).1 : AddCircle T2π → ℂ) =ᵐ[μT] (f.1 : AddCircle T2π → ℂ)
    have hB_ae : ((B (lam • f - M f)).1 : AddCircle T2π → ℂ) =ᵐ[μT]
        fun t => hper.lift t * (lam • f - M f).1 t :=
      mulL2_coeFn (φ := hper.lift) (hmeas := measurable_periodic_lift hper hmeas)
        (hB := inv_nonneg.2 hδ_pos.le) (hbdd := hbdd_bdry) (lam • f - M f).1
    filter_upwards [hB_ae, Lp.coeFn_sub (lam • f.1) (M f).1,
      Lp.coeFn_smul lam f.1, toeplitzH2_coeFn hc hcb f] with t hB hsub hsmul hM
    rw [hB]
    change hper.lift t * (lam • f.1 - (M f).1) t = f.1 t
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM]
    calc hper.lift t * (lam * f.1 t - gCircle b c t * f.1 t)
        = ((lam - gCircle b c t) * hper.lift t) * f.1 t := by ring
      _ = f.1 t := by rw [hmul_val t, one_mul]
  have hunit : IsUnit (lam • (1 : H2 →L[ℂ] H2) - M) :=
    ⟨⟨lam • (1 : H2 →L[ℂ] H2) - M, B, hcomp1, hcomp2⟩, rfl⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam
  exact hlam hunit

/-- Cauchy-integral step for `szego_inner_monomial_zero`: for any radius `r ∈ (‖gInv b c lam‖, 1)`,
the circle integral of `e^{iθ} (gDisk (r e^{iθ}) - lam) / (r e^{iθ} - ζ₀) * e^{ikθ}` vanishes. -/
private lemma szego_circle_integral_zero {b c r : ℝ} (hc : 0 < c) (hcb : c < b)
    {lam : ℂ} (hlam1 : ‖lam‖ < b) (hlam2 : c < lam.re) (k : ℕ)
    (hr_gt : ‖gInv b c lam‖ < r) (hr_lt1 : r < 1) :
    ∫ θ in (0 : ℝ)..T2π,
      Complex.exp ((θ : ℂ) * I) * (gDisk b c ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - lam) /
      ((r : ℂ) * Complex.exp ((θ : ℂ) * I) - gInv b c lam) *
      Complex.exp (I * (k : ℂ) * (θ : ℂ)) = 0 := by
  rcases gInv_mem_ball_and_right_inv hc hcb hlam1 hlam2 with ⟨hζ_lt1, hgζ⟩
  set ζ₀ := gInv b c lam
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr_gt
  let qDisk : ℂ → ℂ := dslope (gDisk b c) ζ₀
  have hq_diff : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ qDisk z := by
    intro z hz
    by_cases hne : z = ζ₀
    · subst hne
      have hana : AnalyticAt ℂ (gDisk b c) ζ₀ := by
        have hdo : DifferentiableOn ℂ (gDisk b c) (Metric.ball 0 1) :=
          fun w hw => (differentiableAt_gDisk hc hcb (by simpa [Metric.mem_ball] using hw)).differentiableWithinAt
        exact hdo.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hζ_lt1))
      exact (hana.dslope ζ₀).differentiableAt
    · exact (differentiableAt_dslope_of_ne hne).2 (differentiableAt_gDisk hc hcb hz)
  let Hn : ℂ → ℂ := fun z => qDisk ((r : ℂ) * z) * z ^ k
  have hHn_diff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ Hn z := by
    intro z hz
    have hnorm_rz : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      nlinarith
    exact ((hq_diff _ hnorm_rz).comp z ((differentiableAt_const _).mul differentiableAt_id)).mul
      (differentiableAt_id.pow k)
  have hci : (∮ z in C((0 : ℂ), (1 : ℝ)), Hn z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      Set.countable_empty
      (fun z hz => (hHn_diff z hz).continuousAt.continuousWithinAt)
      (fun z hz => hHn_diff z (Metric.ball_subset_closedBall hz.1))
  have hci_eq : (∮ z in C((0 : ℂ), (1 : ℝ)), Hn z) =
      I * ∫ θ in (0 : ℝ)..T2π,
        Complex.exp ((θ : ℂ) * I) * (gDisk b c ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - lam) /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I) - ζ₀) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, circleMap, zero_add, ofReal_one, one_mul, smul_eq_mul, Hn]
    have hne_ζ : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ ζ₀ := by
      intro heq
      have hn1 : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [heq] at hn1
      linarith
    have hq_val : qDisk ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        (gDisk b c ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - lam) /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I) - ζ₀) := by
      dsimp [qDisk]
      rw [dslope_of_ne _ hne_ζ, slope_def_field, hgζ]
    have hexp_k : Complex.exp ((θ : ℂ) * I) ^ k = Complex.exp (I * (k : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hq_val, hexp_k]; ring
  rw [hci_eq] at hci
  exact mul_left_cancel₀ I_ne_zero (by simpa using hci)

/-- Continuity of `θ ↦ gDisk b c (r e^{iθ})` for `0 < r < 1`. -/
private lemma continuous_gDisk_circle {b c r : ℝ} (hc : 0 < c) (hcb : c < b)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ => gDisk b c ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) := by
  have hg_cont : ContinuousOn (gDisk b c) (Metric.ball (0 : ℂ) 1) :=
    fun z hz => (differentiableAt_gDisk hc hcb (by simpa [Metric.mem_ball] using hz)).continuousAt.continuousWithinAt
  have hc_cont : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * I)) :=
    continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
  exact hg_cont.comp_continuous hc_cont fun θ => by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1

/-- Helper for Direction 2 of `spectrum_toeplitzH2`: the Szegő kernel at `ζ₀ = gInv b c lam`
is orthogonal to `(lam - gCircle b c) * e^{ikθ}` for every `k : ℕ`. -/
private lemma szego_inner_monomial_zero {b c : ℝ} (hc : 0 < c) (hcb : c < b)
    {lam : ℂ} (hlam1 : ‖lam‖ < b) (hlam2 : c < lam.re) (k : ℕ) :
    ∫ t : AddCircle T2π,
      conj ((1 - conj (gInv b c lam) * @fourier T2π 1 t)⁻¹) *
        ((lam - gCircle b c t) * @fourier T2π (k : ℤ) t) ∂μT = 0 := by
  rcases gInv_mem_ball_and_right_inv hc hcb hlam1 hlam2 with ⟨hζ_lt1, _⟩
  set ζ₀ := gInv b c lam
  let Kζ_fn : AddCircle T2π → ℂ := fun t => (1 - conj ζ₀ * @fourier T2π 1 t)⁻¹
  have h_int : ∫ t : AddCircle T2π, conj (Kζ_fn t) * ((lam - gCircle b c t) * @fourier T2π (k : ℤ) t) ∂μT =
      (1 / T2π) • ∫ θ in (0 : ℝ)..T2π,
        conj (Kζ_fn (θ : AddCircle T2π)) * ((lam - gBdry b c θ) * Complex.exp (I * (k : ℂ) * (θ : ℂ))) := by
    have h := fourierCoeff_eq_intervalIntegral
      (fun t : AddCircle T2π => conj (Kζ_fn t) * ((lam - gCircle b c t) * @fourier T2π (k : ℤ) t)) 0 0
    simp only [fourierCoeff, neg_zero, fourier_zero, ContinuousMap.one_apply, one_smul, zero_add] at h
    rw [h]
    exact congrArg ((1 / T2π) • ·) (intervalIntegral.integral_congr fun θ _ => by
      rw [fourier_T2π_coe, gCircle_coe, Int.cast_natCast])
  rw [h_int]
  suffices h0 : ∫ θ in (0 : ℝ)..T2π,
      conj (Kζ_fn (θ : AddCircle T2π)) * ((lam - gBdry b c θ) * Complex.exp (I * (k : ℂ) * (θ : ℂ))) = 0 by
    rw [h0, smul_zero]
  let r0 : ℝ := (1 + ‖ζ₀‖) / 2
  have hr0_gt : ‖ζ₀‖ < r0 := by dsimp [r0]; linarith
  have hr0_lt : r0 < 1 := by dsimp [r0]; linarith
  let rn : ℕ → ℝ := fun n => 1 - (1 - r0) / ((n : ℝ) + 2)
  have hrn_gt : ∀ n : ℕ, r0 < rn n := fun n => by
    dsimp [rn]
    have h1 : (1 - r0) / ((n : ℝ) + 2) < 1 - r0 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n => lt_trans (lt_of_le_of_lt (norm_nonneg _) hr0_gt) (hrn_gt n)
  have hrn_lt1 : ∀ n : ℕ, rn n < 1 := fun n => by
    dsimp [rn]; have : 0 < (1 - r0) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity); linarith
  have hrn_tend : Tendsto rn atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hrn_lt1⟩
    have h0' : Tendsto (fun n : ℕ => (1 - r0) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rn] using tendsto_const_nhds.sub h0'
  have hzero_n : ∀ n : ℕ,
      ∫ θ in (0 : ℝ)..T2π,
        Complex.exp ((θ : ℂ) * I) * (gDisk b c ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) - lam) /
        ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I) - ζ₀) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ)) = 0 := fun n =>
    szego_circle_integral_zero hc hcb hlam1 hlam2 k (lt_trans hr0_gt (hrn_gt n)) (hrn_lt1 n)
  have hcos_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) T2π)), Real.cos θ ≠ 0 := by
    have hsub : {θ : ℝ | Real.cos θ = 0} ∩ Ioc (0 : ℝ) T2π ⊆ {Real.pi / 2, 3 * Real.pi / 2} := by
      rintro θ ⟨hcos0, h0, h2pi⟩
      simp only [Set.mem_setOf_eq] at hcos0
      simp only [mem_insert_iff, mem_singleton_iff]
      by_contra hne; push Not at hne
      rcases lt_or_gt_of_ne hne.1 with hlt1 | hgt1
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt1⟩).ne' hcos0
      · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
        · have hneg : Real.cos θ < 0 := by
            have h := Real.cos_pos_of_mem_Ioo (x := θ - Real.pi) ⟨by linarith, by linarith⟩
            rw [Real.cos_sub_pi] at h; linarith
          exact hneg.ne hcos0
        · have hpos : 0 < Real.cos θ := by
            have h := Real.cos_pos_of_mem_Ioo (x := θ - 2 * Real.pi)
              ⟨by linarith, by dsimp [T2π] at h2pi; linarith [Real.pi_pos]⟩
            rwa [Real.cos_sub_two_pi] at h
          exact hpos.ne' hcos0
    have hnull : (volume : Measure ℝ) ({θ : ℝ | Real.cos θ = 0} ∩ Ioc (0 : ℝ) T2π) = 0 :=
      measure_mono_null hsub ((Set.toFinite _).measure_zero (volume : Measure ℝ))
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    simpa [Set.compl_def, Set.inter_comm] using hnull
  have hlim : Tendsto
      (fun n : ℕ => ∫ θ in Ioc (0 : ℝ) T2π,
        Complex.exp ((θ : ℂ) * I) * (gDisk b c ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) - lam) /
        ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I) - ζ₀) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ)))
      atTop
      (𝓝 (∫ θ in Ioc (0 : ℝ) T2π,
        Complex.exp ((θ : ℂ) * I) * (gBdry b c θ - lam) /
        (Complex.exp ((θ : ℂ) * I) - ζ₀) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ)))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => (b + ‖lam‖) / (r0 - ‖ζ₀‖)) ?_ ?_ ?_ ?_
    · intro n
      refine Continuous.aestronglyMeasurable ?_
      have hFc : Continuous (fun θ : ℝ => gDisk b c ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I))) :=
        continuous_gDisk_circle hc hcb (hrn_pos n) (hrn_lt1 n)
      have hdne : ∀ θ : ℝ, (rn n : ℂ) * Complex.exp ((θ : ℂ) * I) - ζ₀ ≠ 0 := by
        intro θ h0
        have heq := sub_eq_zero.1 h0
        have hn1 : ‖(rn n : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = rn n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_pos n).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [heq] at hn1; linarith [hrn_gt n]
      exact (((Complex.continuous_ofReal.mul continuous_const).cexp.mul
        (hFc.sub continuous_const)).div
        ((continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp).sub continuous_const)
        hdne).mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · intro n
      refine ae_of_all _ fun θ => ?_
      have hn : ‖(rn n : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = rn n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_pos n).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hlt1 : ‖(rn n : ℂ) * Complex.exp ((θ : ℂ) * I)‖ < 1 := by rw [hn]; exact hrn_lt1 n
      have hnum_le : ‖gDisk b c ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) - lam‖ ≤ b + ‖lam‖ :=
        le_trans (norm_sub_le _ _) (by linarith [(gDisk_mem_Omega hc hcb hlt1).1])
      have hden_ge : r0 - ‖ζ₀‖ ≤ ‖(rn n : ℂ) * Complex.exp ((θ : ℂ) * I) - ζ₀‖ := by
        have htri := norm_sub_norm_le ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) ζ₀
        rw [hn] at htri; linarith [hrn_gt n]
      have hexp1 : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hexp2 : ‖Complex.exp (I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
        have : I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_div, norm_mul, hexp1, hexp2, one_mul, mul_one]
      exact div_le_div₀ (by linarith [lt_trans hc hcb, norm_nonneg lam]) hnum_le (by linarith) hden_ge
    · filter_upwards [hcos_ae] with θ hcos
      have hdne : Complex.exp ((θ : ℂ) * I) - ζ₀ ≠ 0 := by
        intro h0; have heq := sub_eq_zero.1 h0
        have := congrArg norm heq; rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
      have hr_e : Tendsto (fun n : ℕ => (rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) atTop
          (𝓝 (Complex.exp ((θ : ℂ) * I))) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp
          (hrn_tend.mono_right nhdsWithin_le_nhds)).mul_const (Complex.exp ((θ : ℂ) * I))
      exact ((tendsto_const_nhds.mul
        (((tendsto_gDisk_radial hc hcb hcos).comp hrn_tend).sub tendsto_const_nhds)).div
        (hr_e.sub tendsto_const_nhds) hdne).mul tendsto_const_nhds
  have hlim0 : ∫ θ in Ioc (0 : ℝ) T2π,
      Complex.exp ((θ : ℂ) * I) * (gBdry b c θ - lam) /
      (Complex.exp ((θ : ℂ) * I) - ζ₀) *
      Complex.exp (I * (k : ℂ) * (θ : ℂ)) = 0 := by
    refine tendsto_nhds_unique hlim ?_
    have hzs : ∀ n : ℕ, ∫ θ in Ioc (0 : ℝ) T2π,
        Complex.exp ((θ : ℂ) * I) * (gDisk b c ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I)) - lam) /
        ((rn n : ℂ) * Complex.exp ((θ : ℂ) * I) - ζ₀) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ)) = 0 := fun n => by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]; exact hzero_n n
    simpa [hzs] using tendsto_const_nhds
  have hneg_eq : ∫ θ in (0 : ℝ)..T2π,
      conj (Kζ_fn (θ : AddCircle T2π)) * ((lam - gBdry b c θ) * Complex.exp (I * (k : ℂ) * (θ : ℂ))) =
      -(∫ θ in (0 : ℝ)..T2π,
        Complex.exp ((θ : ℂ) * I) * (gBdry b c θ - lam) /
        (Complex.exp ((θ : ℂ) * I) - ζ₀) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hK_conj : conj (Kζ_fn (θ : AddCircle T2π)) =
        Complex.exp ((θ : ℂ) * I) / (Complex.exp ((θ : ℂ) * I) - ζ₀) := by
      have hf1 : @fourier T2π 1 (θ : AddCircle T2π) = Complex.exp ((θ : ℂ) * I) := by
        rw [fourier_T2π_coe 1 θ]
        congr 1; simp; ring
      change conj ((1 - conj ζ₀ * @fourier T2π 1 (θ : AddCircle T2π))⁻¹) = _
      rw [hf1, map_inv₀, map_sub, map_one, map_mul, Complex.conj_conj]
      have he1 : conj (Complex.exp ((θ : ℂ) * I)) = (Complex.exp ((θ : ℂ) * I))⁻¹ := by
        rw [← Complex.exp_conj, ← Complex.exp_neg]
        congr 1; simp
      rw [he1]
      have he_ne : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      have hd_ne : Complex.exp ((θ : ℂ) * I) - ζ₀ ≠ 0 := by
        intro h0; have := congrArg norm (sub_eq_zero.1 h0)
        rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
      field_simp [he_ne, hd_ne]
    rw [hK_conj]; ring
  rw [hneg_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le, hlim0, neg_zero]

/-- Direction 2 (interior) of the Exact Spectrum Theorem: `{w | ‖w‖ < b ∧ c < w.re} ⊆ spectrum ℂ (toeplitzH2 hc hcb)`. -/
private lemma spectrum_toeplitzH2_interior {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    {w : ℂ | ‖w‖ < b ∧ c < w.re} ⊆ spectrum ℂ (toeplitzH2 hc hcb) := by
  set M := toeplitzH2 hc hcb
  intro lam ⟨hlam1, hlam2⟩
  rcases gInv_mem_ball_and_right_inv hc hcb hlam1 hlam2 with ⟨hζ_lt1, _⟩
  set ζ₀ := gInv b c lam
  have hK_den_ne : ∀ t : AddCircle T2π, 1 - conj ζ₀ * @fourier T2π 1 t ≠ 0 := by
    intro t
    have hlt : ‖conj ζ₀ * @fourier T2π 1 t‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj, fourier_apply_norm, mul_one]; exact hζ_lt1
    intro h0
    have heq : conj ζ₀ * @fourier T2π 1 t = 1 := (sub_eq_zero.1 h0).symm
    rw [heq, norm_one] at hlt; linarith
  let Kζ_fn : AddCircle T2π → ℂ := fun t => (1 - conj ζ₀ * @fourier T2π 1 t)⁻¹
  have hKζ_cont : Continuous Kζ_fn :=
    (continuous_const.sub (continuous_const.mul (@fourier T2π 1).continuous)).inv₀ hK_den_ne
  have hKζ_bdd : ∀ t : AddCircle T2π, ‖Kζ_fn t‖ ≤ (1 - ‖ζ₀‖)⁻¹ := by
    intro t
    dsimp [Kζ_fn]
    rw [norm_inv]
    refine inv_anti₀ (by linarith) ?_
    have h1 := norm_sub_norm_le (1 : ℂ) (conj ζ₀ * @fourier T2π 1 t)
    rw [norm_one, norm_mul, RCLike.norm_conj, fourier_apply_norm, mul_one] at h1
    exact h1
  have hKζ_mem : MemLp Kζ_fn 2 μT :=
    MemLp.of_bound hKζ_cont.aestronglyMeasurable (1 - ‖ζ₀‖)⁻¹ (ae_of_all _ hKζ_bdd)
  set Kζ : L2T := hKζ_mem.toLp Kζ_fn
  -- Fact A: `inner ℂ Kζ oneL2 = 1`!
  have hinner_one : inner ℂ Kζ oneL2 = 1 := by
    have hsum_K : ∀ t : AddCircle T2π,
        HasSum (fun i : ℤ => @fourier T2π i t • (if 0 ≤ i then (conj ζ₀) ^ i.toNat else 0)) (Kζ_fn t) := by
      intro t
      have hnorm_lt : ‖conj ζ₀ * @fourier T2π 1 t‖ < 1 := by
        rw [norm_mul, RCLike.norm_conj, fourier_apply_norm, mul_one]; exact hζ_lt1
      have hgeom := hasSum_geometric_of_norm_lt_one hnorm_lt
      have hnat : HasSum (fun n : ℕ => @fourier T2π (n : ℤ) t • (conj ζ₀) ^ n) (Kζ_fn t) := by
        refine hgeom.congr_fun fun n => ?_
        rw [mul_pow, smul_eq_mul, mul_comm]
        congr 1
        induction t using QuotientAddGroup.induction_on with
        | H θ =>
          rw [fourier_T2π_coe, fourier_T2π_coe, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
      have hcast : HasSum (fun i : ℤ => if 0 ≤ i then @fourier T2π i t • (conj ζ₀) ^ i.toNat else 0) (Kζ_fn t) := by
        rw [← hasSum_subtype_iff_of_support_subset (s := {i : ℤ | 0 ≤ i})
          (by intro i hi; simp at hi; exact hi.1)]
        let e : ℕ ≃ {i : ℤ | 0 ≤ i} :=
          { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
            invFun := fun x => x.1.toNat
            left_inv := fun n => Int.toNat_natCast n
            right_inv := fun x => Subtype.ext (Int.toNat_of_nonneg x.2) }
        rw [← e.hasSum_iff]
        refine hnat.congr_fun fun n => ?_
        simp [e]
      refine hcast.congr_fun fun i => ?_
      split_ifs <;> simp
    have hnorm_sum : Summable (fun i : ℤ => ‖if 0 ≤ i then (conj ζ₀) ^ i.toNat else (0 : ℂ)‖) := by
      have hnat : HasSum (fun n : ℕ => ‖(conj ζ₀) ^ n‖) (1 - ‖ζ₀‖)⁻¹ := by
        simp_rw [norm_pow, RCLike.norm_conj]
        exact hasSum_geometric_of_lt_one (norm_nonneg _) hζ_lt1
      have hcast : HasSum (fun i : ℤ => ‖if 0 ≤ i then (conj ζ₀) ^ i.toNat else (0 : ℂ)‖) (1 - ‖ζ₀‖)⁻¹ := by
        rw [← hasSum_subtype_iff_of_support_subset (s := {i : ℤ | 0 ≤ i})
          (by intro i hi; simp at hi; exact hi.1)]
        let e : ℕ ≃ {i : ℤ | 0 ≤ i} :=
          { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
            invFun := fun x => x.1.toNat
            left_inv := fun n => Int.toNat_natCast n
            right_inv := fun x => Subtype.ext (Int.toNat_of_nonneg x.2) }
        rw [← e.hasSum_iff]
        refine hnat.congr_fun fun n => ?_
        simp [e]
      exact hcast.summable
    have hfc0 : fourierCoeff (T := T2π) Kζ_fn 0 = 1 := by
      have h := fourierCoeff_eq_of_hasSum_of_summable_norm hsum_K hnorm_sum
      simpa using congrFun h 0
    rw [MeasureTheory.L2.inner_def]
    have heq : ∫ t : AddCircle T2π, inner ℂ (Kζ t) (oneL2 t) ∂μT =
        conj (fourierCoeff (T := T2π) Kζ_fn 0) := by
      rw [fourierCoeff, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hKζ_mem.coeFn_toLp, coeFn_oneL2] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply', smul_eq_mul]
      simp
    rw [heq, hfc0, map_one]
  -- Fact C: For ALL `f ∈ H2`, `inner ℂ Kζ ((lam • id - M) f).1 = 0`!
  have hinner_all : ∀ f : H2, inner ℂ Kζ ((lam • (1 : H2 →L[ℂ] H2) - M) f).1 = 0 := by
    intro f
    let Tlam : L2T →L[ℂ] L2T :=
      lam • ContinuousLinearMap.id ℂ L2T -
        mulL2 (gCircle b c) (measurable_gCircle b c) (lt_trans hc hcb).le (gCircle_norm_le hc hcb)
    let φ : L2T →L[ℂ] ℂ := (innerSL ℂ Kζ).comp Tlam
    have hsum := (hasSum_fourier_series_L2 f.1).mapL φ
    have hterms : ∀ n : ℤ,
        φ (fourierCoeff (T := T2π) f.1 n • @fourierLp T2π fact_T2π_pos 2 _ n) = 0 := by
      intro n
      rcases lt_or_ge n 0 with hn | hn
      · rw [f.2 n hn, zero_smul, map_zero]
      · rw [map_smul, smul_eq_mul]
        suffices h0 : φ (@fourierLp T2π fact_T2π_pos 2 _ n) = 0 by rw [h0, mul_zero]
        simp only [φ, Tlam, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
        rw [MeasureTheory.L2.inner_def]
        have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
        have heq : ∫ t : AddCircle T2π,
            inner ℂ (Kζ t) ((lam • @fourierLp T2π fact_T2π_pos 2 _ n -
              mulL2 (gCircle b c) (measurable_gCircle b c) (lt_trans hc hcb).le
                (gCircle_norm_le hc hcb) (@fourierLp T2π fact_T2π_pos 2 _ n)) t) ∂μT =
            ∫ t : AddCircle T2π,
              conj (Kζ_fn t) * ((lam - gCircle b c t) * @fourier T2π (n.toNat : ℤ) t) ∂μT := by
          set fn : L2T := @fourierLp T2π fact_T2π_pos 2 _ n
          set Mfn : L2T := mulL2 (gCircle b c) (measurable_gCircle b c) (lt_trans hc hcb).le
            (gCircle_norm_le hc hcb) fn
          refine integral_congr_ae ?_
          filter_upwards [hKζ_mem.coeFn_toLp, Lp.coeFn_sub (lam • fn) Mfn, Lp.coeFn_smul lam fn,
            mulL2_coeFn (φ := gCircle b c) (hmeas := measurable_gCircle b c)
              (hB := (lt_trans hc hcb).le) (hbdd := gCircle_norm_le hc hcb) fn,
            coeFn_fourierLp (T := T2π) 2 n] with t hK hsub hsmul hM hfn
          change inner ℂ (Kζ t) ((lam • fn - Mfn : L2T) t) = _
          rw [hK, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM, hfn, hcast,
            RCLike.inner_apply']
          ring
        rw [heq]
        exact szego_inner_monomial_zero hc hcb hlam1 hlam2 n.toNat
    exact hsum.unique (by simpa [hterms] using hasSum_zero)
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  rcases hunit with ⟨u, hu⟩
  have h1 : (lam • (1 : H2 →L[ℂ] H2) - M) (u.inv oneH2) = oneH2 := by
    rw [← hu]; exact congrArg (fun T : H2 →L[ℂ] H2 => T oneH2) u.val_inv
  have h0 := hinner_all (u.inv oneH2)
  rw [h1] at h0
  exact one_ne_zero (hinner_one.symm.trans h0)

/-- **Exact Spectrum Theorem:** `spectrum ℂ (toeplitzH2 hc hcb) = {w : ℂ | ‖w‖ ≤ b ∧ c ≤ w.re}`. -/
theorem spectrum_toeplitzH2 {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    spectrum ℂ (toeplitzH2 hc hcb) = {w : ℂ | ‖w‖ ≤ b ∧ c ≤ w.re} := by
  set M := toeplitzH2 hc hcb
  set K : Set ℂ := {w : ℂ | ‖w‖ ≤ b ∧ c ≤ w.re}
  set Ω : Set ℂ := {w : ℂ | ‖w‖ < b ∧ c < w.re}
  apply Set.Subset.antisymm (spectrum_toeplitzH2_subset hc hcb)
  have hK_sub_cl : K ⊆ closure Ω := by
    intro w ⟨hw1, hw2⟩
    set w₀ : ℂ := (((b + c) / 2 : ℝ) : ℂ)
    have hw₀_re : c < w₀.re := by dsimp [w₀]; linarith
    have hw₀_norm : ‖w₀‖ < b := by
      dsimp [w₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (‖w - w₀‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨((1 - t : ℝ) : ℂ) * w + (t : ℂ) * w₀, ?_, ?_⟩
    · constructor
      · calc ‖((1 - t : ℝ) : ℂ) * w + (t : ℂ) * w₀‖
            ≤ ‖((1 - t : ℝ) : ℂ) * w‖ + ‖(t : ℂ) * w₀‖ := norm_add_le _ _
          _ = (1 - t) * ‖w‖ + t * ‖w₀‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
          _ < (1 - t) * b + t * b := by nlinarith
          _ = b := by ring
      · simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith
    · rw [dist_eq_norm]
      have hdiff : w - (((1 - t : ℝ) : ℂ) * w + (t : ℂ) * w₀) = (t : ℂ) * (w - w₀) := by
        push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have htle : t ≤ ε / (2 * (‖w - w₀‖ + 1)) := min_le_right _ _
      have hbound : ε / (2 * (‖w - w₀‖ + 1)) * ‖w - w₀‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (w - w₀)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right htle (norm_nonneg _)) hbound
  have hM_closed : IsClosed (spectrum ℂ M) := spectrum.isClosed (𝕜 := ℂ) (a := M)
  exact hK_sub_cl.trans (closure_minimal (spectrum_toeplitzH2_interior hc hcb) hM_closed)

/-- **Exact spectral modulus set of `M = T_g`:** `|σ(M)| = [c, b]` (zero overshoot `r = 0`). -/
theorem spectrum_moduli_toeplitzH2 {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    (fun w : ℂ => ‖w‖) '' spectrum ℂ (toeplitzH2 hc hcb) = Set.Icc c b := by
  rw [spectrum_toeplitzH2 hc hcb]
  ext r
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨le_trans hw2 (Complex.re_le_norm w), hw1⟩
  · rintro ⟨hr1, hr2⟩
    refine ⟨(r : ℂ), ⟨?_, by simp [hr1]⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (le_trans hc.le hr1)]; exact hr2
    · dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (le_trans hc.le hr1)]

/-- **Non-surjectivity at the inner boundary `c`:** `oneH2 ∉ Ran(c • id - toeplitzH2)`! -/
theorem oneH2_not_mem_range_c_sub_toeplitzH2 {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    ∀ h : H2, ((c : ℂ) • h - toeplitzH2 hc hcb h) ≠ oneH2 := by
  intro h heq
  have hb : 0 < b := lt_trans hc hcb
  -- Pointwise a.e. on `AddCircle (2π)`: `(c - gCircle b c t) * h.1 t = 1`!
  have hae : ∀ᵐ t ∂μT, ((c : ℂ) - gCircle b c t) * h.1 t = 1 := by
    have h1 := congrArg Subtype.val heq
    have h2 : ((c : ℂ) • h.1 - (toeplitzH2 hc hcb h).1 : L2T) =ᵐ[μT] (oneL2 : AddCircle T2π → ℂ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun x : L2T => (x : AddCircle T2π → ℂ)) h1)
    filter_upwards [h2, Lp.coeFn_sub ((c : ℂ) • h.1) (toeplitzH2 hc hcb h).1,
      Lp.coeFn_smul (c : ℂ) h.1, toeplitzH2_coeFn hc hcb h, coeFn_oneL2] with t ht hsub hsmul hM hone
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM, hone] at ht
    linear_combination ht
  -- Pull back to `Ioc π (π + 2π)` via `AddCircle.measurePreserving_mk T2π Real.pi`!
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle T2π)
      ((volume : Measure ℝ).restrict (Ioc Real.pi (Real.pi + T2π)))
      (volume : Measure (AddCircle T2π)) :=
    AddCircle.measurePreserving_mk T2π Real.pi
  have hnorm_sq : Integrable (fun t : AddCircle T2π => ‖h.1 t‖ ^ 2) μT :=
    (Lp.memLp h.1).integrable_norm_pow (by norm_num)
  have hM_int : ∫ θ in (Real.pi)..(Real.pi + T2π), ‖h.1 (θ : AddCircle T2π)‖ ^ 2 =
      T2π * ∫ t : AddCircle T2π, ‖h.1 t‖ ^ 2 ∂μT := by
    have h1 := AddCircle.intervalIntegral_preimage T2π Real.pi (fun t : AddCircle T2π => ‖h.1 t‖ ^ 2)
    rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul] at h1
    exact h1
  set Ival : ℝ := T2π * ∫ t : AddCircle T2π, ‖h.1 t‖ ^ 2 ∂μT
  have hIval_nn : 0 ≤ Ival := mul_nonneg Real.two_pi_pos.le (integral_nonneg fun _ => sq_nonneg _)
  have hae_vol : ∀ᵐ t ∂(volume : Measure (AddCircle T2π)),
      ((c : ℂ) - gCircle b c t) * h.1 t = 1 := by
    rw [ae_iff, AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul]
    rw [ae_iff] at hae
    rw [hae, mul_zero]
  have hae_int : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioc Real.pi (Real.pi + T2π))),
      ((c : ℂ) - gBdry b c θ) * h.1 (θ : AddCircle T2π) = 1 := by
    simpa only [gCircle_coe] using hmp.quasiMeasurePreserving.ae hae_vol
  -- Pick `δ ∈ (0, 1/2)` small enough that `(1 / (4 b^2)) * (1/δ - 2) > Ival`!
  let δ : ℝ := 1 / (4 * b ^ 2 * Ival + 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg b, hIval_nn]
  -- Lower bound `∫ θ in (π + δ)..(π + 1/2), ‖h(θ)‖^2 ≥ ∫ s in δ..(1/2), 1 / (4 b^2 s^2) = (1/δ - 2)/(4 b^2) > Ival`!
  have hsub_int : Ioc (Real.pi + δ) (Real.pi + 1 / 2) ⊆ Ioc Real.pi (Real.pi + T2π) := by
    intro θ ⟨h1, h2⟩
    exact ⟨by linarith, by dsimp [T2π]; linarith [Real.two_le_pi]⟩
  have hint_sq_big : IntegrableOn (fun θ : ℝ => ‖h.1 (θ : AddCircle T2π)‖ ^ 2)
      (Ioc Real.pi (Real.pi + T2π)) (volume : Measure ℝ) := by
    have hvol : Integrable (fun t : AddCircle T2π => ‖h.1 t‖ ^ 2) (volume : Measure (AddCircle T2π)) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact hnorm_sq.smul_measure (by finiteness)
    exact memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hvol).comp_measurePreserving hmp)
  have hge_Ival : ∫ θ in Ioc (Real.pi + δ) (Real.pi + 1 / 2), ‖h.1 (θ : AddCircle T2π)‖ ^ 2 ≤ Ival := by
    rw [← hM_int, intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos])]
    exact setIntegral_mono_set hint_sq_big (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall hsub_int)
  have hlower_ae : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioc (Real.pi + δ) (Real.pi + 1 / 2))),
      1 / (4 * b ^ 2 * (θ - Real.pi) ^ 2) ≤ ‖h.1 (θ : AddCircle T2π)‖ ^ 2 := by
    have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_int hae_int
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioc] with θ hθ ⟨h1, h2⟩
    have hs0 : 0 < θ - Real.pi := by linarith
    have hs1 : θ - Real.pi ≤ 1 / 2 := by linarith
    have hlip := gBdry_sub_c_le_at_pi hc hcb hs0.le hs1
    rw [show Real.pi + (θ - Real.pi) = θ by ring] at hlip
    have hnorm_prod : ‖(c : ℂ) - gBdry b c θ‖ * ‖h.1 (θ : AddCircle T2π)‖ = 1 := by
      rw [← norm_mul, hθ, norm_one]
    rw [norm_sub_rev] at hnorm_prod
    have hge1 : 1 ≤ (2 * b * (θ - Real.pi)) * ‖h.1 (θ : AddCircle T2π)‖ := by
      nlinarith [norm_nonneg (h.1 (θ : AddCircle T2π))]
    have hpos_d : 0 < 2 * b * (θ - Real.pi) := by positivity
    have hdiv : 1 / (2 * b * (θ - Real.pi)) ≤ ‖h.1 (θ : AddCircle T2π)‖ := by
      rw [div_le_iff₀ hpos_d]; linarith
    have hsq : (1 / (2 * b * (θ - Real.pi))) ^ 2 ≤ ‖h.1 (θ : AddCircle T2π)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    have heq_sq : (1 / (2 * b * (θ - Real.pi))) ^ 2 = 1 / (4 * b ^ 2 * (θ - Real.pi) ^ 2) := by
      field_simp [hb.ne', hs0.ne']; ring
    rwa [heq_sq] at hsq
  have hinv_int : IntegrableOn (fun θ : ℝ => 1 / (4 * b ^ 2 * (θ - Real.pi) ^ 2))
      (Ioc (Real.pi + δ) (Real.pi + 1 / 2)) (volume : Measure ℝ) := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    refine continuousOn_const.div (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)) ?_
    intro θ ⟨h1, _⟩
    have hpos : 0 < θ - Real.pi := by linarith
    exact (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hb)) (sq_pos_of_pos hpos)).ne'
  have hle_int : ∫ θ in Ioc (Real.pi + δ) (Real.pi + 1 / 2), 1 / (4 * b ^ 2 * (θ - Real.pi) ^ 2) ≤
      ∫ θ in Ioc (Real.pi + δ) (Real.pi + 1 / 2), ‖h.1 (θ : AddCircle T2π)‖ ^ 2 :=
    integral_mono_ae hinv_int (hint_sq_big.mono_set hsub_int) hlower_ae
  -- Compute exact integral `∫ (π+δ)..(π+1/2) 1 / (4 b^2 (θ - π)^2) = (1/δ - 2) / (4 b^2)` via FTC!
  have hftc : ∫ θ in (Real.pi + δ)..(Real.pi + 1 / 2), 1 / (4 * b ^ 2 * (θ - Real.pi) ^ 2) =
      (1 / δ - 2) / (4 * b ^ 2) := by
    have hderiv : ∀ θ ∈ Set.uIcc (Real.pi + δ) (Real.pi + 1 / 2),
        HasDerivAt (fun x : ℝ => -(1 / (4 * b ^ 2 * (x - Real.pi))))
          (1 / (4 * b ^ 2 * (θ - Real.pi) ^ 2)) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have hpos : 0 < θ - Real.pi := by linarith [hθ.1]
      have hd1 : HasDerivAt (fun x : ℝ => 4 * b ^ 2 * (x - Real.pi)) (4 * b ^ 2) θ := by
        simpa using ((hasDerivAt_id θ).sub_const Real.pi).const_mul (4 * b ^ 2)
      have hden_ne : 4 * b ^ 2 * (θ - Real.pi) ≠ 0 := by positivity
      have hd2 := (hd1.inv hden_ne).neg
      convert hd2 using 1
      · ext x; simp [one_div]
      · field_simp [hb.ne', hpos.ne']
    have hint_iv : IntervalIntegrable (fun θ : ℝ => 1 / (4 * b ^ 2 * (θ - Real.pi) ^ 2))
        (volume : Measure ℝ) (Real.pi + δ) (Real.pi + 1 / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact hinv_int
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    have h1 : Real.pi + 1 / 2 - Real.pi = 1 / 2 := by ring
    have h2 : Real.pi + δ - Real.pi = δ := by ring
    rw [h1, h2]
    field_simp [hb.ne', hδ_pos.ne']
    ring
  rw [← intervalIntegral.integral_of_le (by linarith)] at hle_int
  rw [hftc] at hle_int
  have hgt : Ival < (1 / δ - 2) / (4 * b ^ 2) := by
    dsimp [δ]
    have h1 : 1 / (1 / (4 * b ^ 2 * Ival + 4)) - 2 = 4 * b ^ 2 * Ival + 2 := by
      field_simp; ring
    rw [h1, lt_div_iff₀ (by positivity)]
    linarith
  linarith

/-! ## Section 6: Unified Algebraic-Analytic Contradiction Engine -/

/-- **Unified Core Obstruction Theorem (Zero Division Needed!):**
Let `0 < c < b < 1`, `K : ℂ` with `K ≠ 0`, `M = toeplitzH2 hc hcb`, and suppose a sequence
`h : ℕ → H2` satisfies:
- `scale • h (k + 1) = M (h k) + ((q ^ k : ℝ) • (K • oneH2))` for all `k : ℕ`, where
  `scale > 0`, `0 < q < 1`, and `scale * q = c`;
- `(scale / b) ^ k • h k → 0` in `H2` as `k → ∞` (note: for Part (a), `scale = 1, q = c`, so
  `b⁻¹ ^ k • h k → 0`; for Part (b), `scale = b, q = a`, so `h k → 0`!).
Then we obtain `False`! -/
theorem core_recurrence_contradiction {b c scale q : ℝ}
    (hc : 0 < c) (hcb : c < b) (hscale : 0 < scale) (hq0 : 0 < q) (hq1 : q < 1)
    (hsq : scale * q = c) {K : ℂ} (hK : K ≠ 0) {h : ℕ → H2}
    (hrec : ∀ k : ℕ, (scale : ℂ) • h (k + 1) =
      toeplitzH2 hc hcb (h k) + (((q ^ k : ℝ) : ℂ) * K) • oneH2)
    (hvanish : Tendsto (fun k : ℕ => (scale / b) ^ k * ‖h k‖) atTop (𝓝 0)) :
    False := by
  set M := toeplitzH2 hc hcb
  have hb : 0 < b := lt_trans hc hcb
  -- Define `D k := (c • id - M) (h k) - (q^k * K) • oneH2 ∈ H2`!
  let D : ℕ → H2 := fun k => (c : ℂ) • h k - M (h k) - (((q ^ k : ℝ) : ℂ) * K) • oneH2
  -- Key algebraic identity: `scale • D (k + 1) = M (D k)` for every `k : ℕ`!
  have hD_rec : ∀ k : ℕ, (scale : ℂ) • D (k + 1) = M (D k) := by
    intro k
    dsimp [D]
    have hM_one : M oneH2 = M oneH2 := rfl
    have hcomm : M ((scale : ℂ) • h (k + 1)) = (scale : ℂ) • M (h (k + 1)) := map_smul M _ _
    have h1 : (scale : ℂ) • ((c : ℂ) • h (k + 1) - M (h (k + 1)) - (((q ^ (k + 1) : ℝ) : ℂ) * K) • oneH2) =
        (c : ℂ) • ((scale : ℂ) • h (k + 1)) - M ((scale : ℂ) • h (k + 1)) -
          ((scale : ℂ) * (((q ^ (k + 1) : ℝ) : ℂ) * K)) • oneH2 := by
      rw [smul_sub, smul_sub, smul_comm (scale : ℂ) (c : ℂ), ← hcomm]
      congr 1
      rw [smul_smul]
    rw [h1, hrec k, smul_add, map_add, map_smul, map_sub, map_sub, map_smul, map_smul]
    have hscq : (scale : ℂ) * (((q ^ (k + 1) : ℝ) : ℂ) * K) =
        (c : ℂ) * (((q ^ k : ℝ) : ℂ) * K) := by
      rw [pow_succ', ← hsq]; push_cast; ring
    have h2 : (c : ℂ) • ((((q ^ k : ℝ) : ℂ) * K) • oneH2) =
        ((scale : ℂ) * (((q ^ (k + 1) : ℝ) : ℂ) * K)) • oneH2 := by
      rw [smul_smul, ← hscq]
    rw [h2]
    abel
  -- By induction: `(scale^k) • D k = M^[k] (D 0)`, so a.e. `(scale^k) * D k t = (gCircle t)^k * D 0 t`!
  have hD_ae : ∀ k : ℕ, ∀ᵐ t ∂μT,
      ((scale : ℂ) ^ k) * (D k).1 t = (gCircle b c t) ^ k * (D 0).1 t := by
    intro k
    induction k with
    | zero => exact ae_of_all _ fun t => by simp
    | succ k ih =>
      have hstep : ((scale : ℂ) • (D (k + 1)).1 : L2T) =ᵐ[μT] ((M (D k)).1 : L2T) :=
        Filter.EventuallyEq.of_eq (congrArg (fun x : H2 => (x.1 : AddCircle T2π → ℂ)) (hD_rec k))
      filter_upwards [ih, hstep, Lp.coeFn_smul (scale : ℂ) (D (k + 1)).1,
        toeplitzH2_coeFn hc hcb (D k)] with t ht hst hsmul hM
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hM] at hst
      rw [pow_succ', pow_succ']
      calc (scale : ℂ) * (scale : ℂ) ^ k * (D (k + 1)).1 t
          = (scale : ℂ) ^ k * ((scale : ℂ) * (D (k + 1)).1 t) := by ring
        _ = (scale : ℂ) ^ k * (gCircle b c t * (D k).1 t) := by rw [hst]
        _ = gCircle b c t * ((scale : ℂ) ^ k * (D k).1 t) := by ring
        _ = gCircle b c t * gCircle b c t ^ k * (D 0).1 t := by rw [ht]; ring
  -- On the right semicircle `(-π/2, π/2)` where `‖gCircle‖ = b`, `‖D 0 t‖ = (scale/b)^k * ‖D k t‖`!
  let Iright : Set (AddCircle T2π) := ((↑) : ℝ → AddCircle T2π) '' Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hIright_meas : MeasurableSet Iright :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  have hnorm_on_right : ∀ t ∈ Iright, ‖gCircle b c t‖ = b := by
    rintro _ ⟨θ, ⟨h1, h2⟩, rfl⟩
    exact gBdry_norm_eq_of_cos_pos hc hcb (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)
  -- For every `k : ℕ`, `∫ t in Iright, ‖D 0 t‖^2 ∂μT ≤ ((scale / b)^k * ‖D k‖)^2`!
  have hbound_int : ∀ k : ℕ,
      ∫ t in Iright, ‖(D 0).1 t‖ ^ 2 ∂μT ≤ ((scale / b) ^ k * ‖D k‖) ^ 2 := by
    intro k
    have hae_eq : ∀ᵐ t ∂(μT.restrict Iright),
        ‖(D 0).1 t‖ ^ 2 = ((scale / b) ^ k) ^ 2 * ‖(D k).1 t‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae (hD_ae k), ae_restrict_mem hIright_meas] with t ht hmem
      have hnorm := congrArg norm ht
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hscale.le,
        hnorm_on_right t hmem] at hnorm
      have hb_pow : 0 < b ^ k := pow_pos hb k
      have hval : ‖(D 0).1 t‖ = (scale / b) ^ k * ‖(D k).1 t‖ := by
        rw [div_pow, div_mul_eq_mul_div, eq_div_iff hb_pow.ne']
        linarith
      rw [hval, mul_pow]
    calc ∫ t in Iright, ‖(D 0).1 t‖ ^ 2 ∂μT
        = ∫ t in Iright, ((scale / b) ^ k) ^ 2 * ‖(D k).1 t‖ ^ 2 ∂μT := integral_congr_ae hae_eq
      _ = ((scale / b) ^ k) ^ 2 * ∫ t in Iright, ‖(D k).1 t‖ ^ 2 ∂μT := integral_const_mul _ _
      _ ≤ ((scale / b) ^ k) ^ 2 * ∫ t : AddCircle T2π, ‖(D k).1 t‖ ^ 2 ∂μT := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact setIntegral_le_integral ((Lp.memLp (D k).1).integrable_norm_pow (by norm_num))
            (ae_of_all _ fun _ => sq_nonneg _)
      _ = ((scale / b) ^ k) ^ 2 * ‖(D k).1‖ ^ 2 := by
          congr 1; exact (L2T_norm_sq_eq_integral (D k).1).symm
      _ = ((scale / b) ^ k * ‖D k‖) ^ 2 := by rw [mul_pow]; rfl
  -- Show `(scale / b)^k * ‖D k‖ → 0` as `k → ∞`!
  have hD_tend : Tendsto (fun k : ℕ => (scale / b) ^ k * ‖D k‖) atTop (𝓝 0) := by
    have hDk_le : ∀ k : ℕ, ‖D k‖ ≤ (c + b) * ‖h k‖ + q ^ k * ‖K‖ := by
      intro k
      dsimp [D]
      have h1 : ‖(c : ℂ) • h k - M (h k)‖ ≤ (c + b) * ‖h k‖ := by
        calc ‖(c : ℂ) • h k - M (h k)‖ ≤ ‖(c : ℂ) • h k‖ + ‖M (h k)‖ := norm_sub_le _ _
          _ ≤ c * ‖h k‖ + b * ‖h k‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
              have hMle := ContinuousLinearMap.le_opNorm M (h k)
              have hMb := toeplitzH2_norm_le hc hcb
              nlinarith [norm_nonneg (h k)]
          _ = (c + b) * ‖h k‖ := by ring
      have hone_norm : ‖oneH2‖ = 1 := by
        change ‖@fourierLp T2π fact_T2π_pos 2 _ 0‖ = 1
        exact (orthonormal_fourier (T := T2π)).1 0
      calc ‖(c : ℂ) • h k - M (h k) - (((q ^ k : ℝ) : ℂ) * K) • oneH2‖
          ≤ ‖(c : ℂ) • h k - M (h k)‖ + ‖(((q ^ k : ℝ) : ℂ) * K) • oneH2‖ := norm_sub_le _ _
        _ ≤ (c + b) * ‖h k‖ + q ^ k * ‖K‖ := by
            rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hq0.le _),
              hone_norm, mul_one]
            linarith
    have hupper : Tendsto (fun k : ℕ => (c + b) * ((scale / b) ^ k * ‖h k‖) + (c / b) ^ k * ‖K‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (c + b) * ((scale / b) ^ k * ‖h k‖)) atTop (𝓝 0) := by
        simpa using hvanish.const_mul (c + b)
      have h2 : Tendsto (fun k : ℕ => (c / b) ^ k * ‖K‖) atTop (𝓝 0) := by
        have hcb_lt : c / b < 1 := (div_lt_one hb).2 hcb
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc.le hb.le) hcb_lt).mul_const ‖K‖
      simpa using h1.add h2
    refine squeeze_zero (fun k => mul_nonneg (pow_nonneg (div_nonneg hscale.le hb.le) _) (norm_nonneg _))
      (fun k => ?_) hupper
    have hmul : (scale / b) ^ k * q ^ k = (c / b) ^ k := by
      rw [← mul_pow, div_mul_eq_mul_div, hsq]
    calc (scale / b) ^ k * ‖D k‖
        ≤ (scale / b) ^ k * ((c + b) * ‖h k‖ + q ^ k * ‖K‖) :=
          mul_le_mul_of_nonneg_left (hDk_le k) (pow_nonneg (div_nonneg hscale.le hb.le) _)
      _ = (c + b) * ((scale / b) ^ k * ‖h k‖) + ((scale / b) ^ k * q ^ k) * ‖K‖ := by ring
      _ = (c + b) * ((scale / b) ^ k * ‖h k‖) + (c / b) ^ k * ‖K‖ := by rw [hmul]
  -- Deduce `∫ t in Iright, ‖D 0 t‖^2 ∂μT = 0`, hence `D 0 = 0` a.e. on `(-π/2, π/2)`!
  have hint_zero : ∫ t in Iright, ‖(D 0).1 t‖ ^ 2 ∂μT = 0 := by
    have hle0 : ∫ t in Iright, ‖(D 0).1 t‖ ^ 2 ∂μT ≤ 0 := by
      have hsq_tend : Tendsto (fun k : ℕ => ((scale / b) ^ k * ‖D k‖) ^ 2) atTop (𝓝 0) := by
        simpa using hD_tend.pow 2
      exact ge_of_tendsto' hsq_tend hbound_int
    exact le_antisymm hle0 (integral_nonneg fun _ => sq_nonneg _)
  have hae_right : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))),
      ((D 0).1 : AddCircle T2π → ℂ) (θ : AddCircle T2π) = 0 := by
    have hzero_Iright : ∀ᵐ t ∂(μT.restrict Iright), ‖(D 0).1 t‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        (((Lp.memLp (D 0).1).integrable_norm_pow (by norm_num)).integrableOn)).1 hint_zero
    rw [ae_restrict_iff' hIright_meas] at hzero_Iright
    have hzero_vol : ∀ᵐ t ∂(volume : Measure (AddCircle T2π)), t ∈ Iright → ‖(D 0).1 t‖ ^ 2 = 0 := by
      rw [ae_iff, AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul]
      rw [ae_iff] at hzero_Iright
      rw [hzero_Iright, mul_zero]
    have hmp : MeasurePreserving ((↑) : ℝ → AddCircle T2π)
        ((volume : Measure ℝ).restrict (Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + T2π)))
        (volume : Measure (AddCircle T2π)) :=
      AddCircle.measurePreserving_mk T2π (-(Real.pi / 2))
    have hpull := hmp.quasiMeasurePreserving.ae hzero_vol
    have hsub_oo : Ioo (-(Real.pi / 2)) (Real.pi / 2) ⊆
        Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + T2π) := by
      intro θ ⟨h1, h2⟩; exact ⟨h1, by dsimp [T2π]; linarith [Real.pi_pos]⟩
    have hpull_oo := ae_restrict_of_ae_restrict_of_subset hsub_oo hpull
    filter_upwards [hpull_oo, ae_restrict_mem measurableSet_Ioo] with θ hθ hmem
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hθ ⟨θ, hmem, rfl⟩))
  -- Apply our 3-line Hardy Uniqueness Theorem to `D 0 ∈ H2`!
  have hD0_zero : D 0 = 0 := hardy_eq_zero_of_ae_zero_right hae_right
  -- Contradiction: `(c • id - M) (K⁻¹ • h 0) = oneH2`!
  dsimp [D] at hD0_zero
  rw [pow_zero, Complex.ofReal_one, one_mul] at hD0_zero
  have heq_K : (c : ℂ) • h 0 - M (h 0) = K • oneH2 := sub_eq_zero.1 hD0_zero
  have hsol : (c : ℂ) • (K⁻¹ • h 0) - M (K⁻¹ • h 0) = oneH2 := by
    rw [map_smul, smul_comm (c : ℂ) K⁻¹, ← smul_sub K⁻¹ ((c : ℂ) • h 0) (M (h 0)),
      heq_K, smul_smul, inv_mul_cancel₀ hK, one_smul]
  exact oneH2_not_mem_range_c_sub_toeplitzH2 hc hcb (K⁻¹ • h 0) hsol

/-! ## Section 7: Spectrum of Block-Diagonal Complexifications & Eigenvalue Absence of `MR` -/

/-- `toeplitzH2R` has no eigenvalue `≥ b` (in particular neither `b` nor any `a > b`)! -/
lemma toeplitzH2R_no_eigenvalue_ge_b {b c lam : ℝ} (hc : 0 < c) (hcb : c < b)
    (hlam : b ≤ lam) {f : H2R} (hf : toeplitzH2R hc hcb f = lam • f) : f = 0 := by
  have hb : 0 < b := lt_trans hc hcb
  -- Pull back to `Ioc (-π) π`: `(gBdry θ - lam) * f(θ) = 0` a.e., and `gBdry θ ≠ lam` for all `θ ≠ 0`!
  have hae : ∀ᵐ t ∂μT, (gCircle b c t - (lam : ℂ)) * f.1 t = 0 := by
    have h1 := congrArg Subtype.val hf
    have h2 : ((toeplitzH2R hc hcb f).1 : AddCircle T2π → ℂ) =ᵐ[μT] ((lam • f.1 : L2T) : AddCircle T2π → ℂ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun x : L2T => (x : AddCircle T2π → ℂ)) h1)
    filter_upwards [h2, mulL2_coeFn (φ := gCircle b c) (hmeas := measurable_gCircle b c)
      (hB := hb.le) (hbdd := gCircle_norm_le hc hcb) f.1, Lp.coeFn_smul (lam : ℂ) f.1] with t ht hM hsmul
    change (gCircle b c t - (lam : ℂ)) * f.1 t = 0
    have hsm : (lam • f.1 : L2T) t = (lam : ℂ) * f.1 t := hsmul
    change ((mulL2 (gCircle b c) (measurable_gCircle b c) hb.le (gCircle_norm_le hc hcb) f.1 : L2T) :
      AddCircle T2π → ℂ) t = (lam • f.1 : L2T) t at ht
    rw [hM, hsm] at ht
    linear_combination ht
  have hne_ae : ∀ᵐ t ∂μT, gCircle b c t - (lam : ℂ) ≠ 0 := by
    -- Only possible zero on `AddCircle (2π)` is `t = 0` (when `lam = b`), which has Haar measure `0`!
    have hsub : {t : AddCircle T2π | gCircle b c t - (lam : ℂ) = 0} ⊆ {0} := by
      intro t ht
      simp only [Set.mem_setOf_eq, mem_singleton_iff] at ht ⊢
      induction t using QuotientAddGroup.induction_on with
      | H θ =>
        have heq : gBdry b c θ = (lam : ℂ) := sub_eq_zero.1 ht
        rcases eq_or_lt_of_le hlam with rfl | hgt
        · -- `lam = b`: `gBdry b c θ = b` forces `cos θ = 1`, hence `θ ∈ 2π ℤ`, so `(θ : AddCircle T2π) = 0`!
          have hcos1 : Real.cos θ = 1 := by
            by_contra hne
            exact gBdry_ne_b_of_cos_ne_one hc hcb hne heq
          rw [Real.cos_eq_one_iff] at hcos1
          rcases hcos1 with ⟨k, hk⟩
          have hθ : θ = k * T2π := by dsimp [T2π]; linarith
          rw [hθ, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]
        · -- `lam > b`: impossible since `‖gBdry b c θ‖ ≤ b < lam`!
          have hle := (gBdry_bounds hc hcb θ).1
          rw [heq, Complex.norm_real, Real.norm_of_nonneg (lt_trans hb hgt).le] at hle
          linarith
    rw [ae_iff]
    refine measure_mono_null (fun t ht => hsub (by simpa using ht)) (measure_singleton 0)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hae, hne_ae, Lp.coeFn_zero ℂ 2 μT] with t hmul hne hz
  change (f.1 : AddCircle T2π → ℂ) t = (0 : L2T) t
  rw [hz, Pi.zero_apply]
  exact (mul_eq_zero.1 hmul).resolve_left hne

/-- Spectrum of a block-diagonal operator `(α • id).prodMap M` on `ℂ × E` equals
`insert α (spectrum ℂ M)` for any complex normed space `E`! -/
lemma spectrum_prodMap_scalar_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℂ) (M : E →L[ℂ] E) :
    spectrum ℂ ((α • ContinuousLinearMap.id ℂ ℂ).prodMap M) = insert α (spectrum ℂ M) := by
  set A : (ℂ × E) →L[ℂ] (ℂ × E) := (α • ContinuousLinearMap.id ℂ ℂ).prodMap M
  ext lam
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_insert_iff]
  have hunit_iff : IsUnit (lam • (1 : (ℂ × E) →L[ℂ] (ℂ × E)) - A) ↔
      (lam ≠ α ∧ IsUnit (lam • (1 : E →L[ℂ] E) - M)) := by
    constructor
    · rintro ⟨u, hu⟩
      have h1 : ∀ p : ℂ × E, (lam • (1 : (ℂ × E) →L[ℂ] (ℂ × E)) - A) (u.inv p) = p :=
        fun p => by rw [← hu]; exact congrArg (fun T : (ℂ × E) →L[ℂ] (ℂ × E) => T p) u.val_inv
      have h2 : ∀ p : ℂ × E, u.inv ((lam • (1 : (ℂ × E) →L[ℂ] (ℂ × E)) - A) p) = p :=
        fun p => by rw [← hu]; exact congrArg (fun T : (ℂ × E) →L[ℂ] (ℂ × E) => T p) u.inv_val
      have hne : lam ≠ α := by
        intro rfl
        have h := congrArg Prod.fst (h1 (1, 0))
        simp [A] at h
      refine ⟨hne, ?_⟩
      let B : E →L[ℂ] E := (ContinuousLinearMap.snd ℂ ℂ E).comp
        (u.inv.comp (ContinuousLinearMap.inr ℂ ℂ E))
      have hB1 : (lam • (1 : E →L[ℂ] E) - M) * B = 1 := by
        ext1 f
        have h := congrArg Prod.snd (h1 (0, f))
        simpa [A, B] using h
      have hB2 : B * (lam • (1 : E →L[ℂ] E) - M) = 1 := by
        ext1 f
        have h := congrArg Prod.snd (h2 (0, f))
        simpa [A, B] using h
      exact ⟨⟨lam • (1 : E →L[ℂ] E) - M, B, hB1, hB2⟩, rfl⟩
    · rintro ⟨hne, ⟨v, hv⟩⟩
      let B : (ℂ × E) →L[ℂ] (ℂ × E) := ((lam - α)⁻¹ • ContinuousLinearMap.id ℂ ℂ).prodMap v.inv
      have hsub_ne : lam - α ≠ 0 := sub_ne_zero.2 hne
      have hB1 : (lam • (1 : (ℂ × E) →L[ℂ] (ℂ × E)) - A) * B = 1 := by
        apply ContinuousLinearMap.ext
        rintro ⟨z, f⟩
        apply Prod.ext
        · simp [A, B]
          have : lam * ((lam - α)⁻¹ * z) - α * ((lam - α)⁻¹ * z) = ((lam - α) * (lam - α)⁻¹) * z := by ring
          rw [this, mul_inv_cancel₀ hsub_ne, one_mul]
        · have hv1 := congrArg (fun T : E →L[ℂ] E => T f) v.val_inv
          rw [hv] at hv1
          simpa [A, B] using hv1
      have hB2 : B * (lam • (1 : (ℂ × E) →L[ℂ] (ℂ × E)) - A) = 1 := by
        apply ContinuousLinearMap.ext
        rintro ⟨z, f⟩
        apply Prod.ext
        · simp [A, B]
          have : (lam - α)⁻¹ * (lam * z - α * z) = ((lam - α)⁻¹ * (lam - α)) * z := by ring
          rw [this, inv_mul_cancel₀ hsub_ne, one_mul]
        · have hv2 := congrArg (fun T : E →L[ℂ] E => T f) v.inv_val
          rw [hv] at hv2
          simpa [A, B] using hv2
      exact ⟨⟨lam • (1 : (ℂ × E) →L[ℂ] (ℂ × E)) - A, B, hB1, hB2⟩, rfl⟩
  rw [hunit_iff]
  tauto

/-- Spectrum of a block-diagonal operator `(α • id).prodMap M` on `ℂ × H2` equals
`insert α (spectrum ℂ M)`! -/
lemma spectrum_prodMap_scalar (α : ℂ) (M : H2 →L[ℂ] H2) :
    spectrum ℂ ((α • ContinuousLinearMap.id ℂ ℂ).prodMap M) = insert α (spectrum ℂ M) :=
  spectrum_prodMap_scalar_general α M

/-- Spectrum of a 3-block diagonal operator `(α • id).prodMap ((β • id).prodMap M)` on `ℂ × ℂ × H2`. -/
lemma spectrum_prodMap_two_scalars (α β : ℂ) (M : H2 →L[ℂ] H2) :
    spectrum ℂ ((α • ContinuousLinearMap.id ℂ ℂ).prodMap
      ((β • ContinuousLinearMap.id ℂ ℂ).prodMap M)) =
    insert α (insert β (spectrum ℂ M)) := by
  rw [spectrum_prodMap_scalar_general, spectrum_prodMap_scalar_general]

/-! ## Section 8: Main Theorems Resolving Problem 1 (Parts (a) & (b)) and Problem 4 (`r = 0`) -/

private lemma rpow_one_add_lt_self {b η : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hη : 0 < η) :
    b ^ (1 + η) < b := by
  simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hb0 hb1 (by linarith : (1 : ℝ) < 1 + η)

private lemma sq_lt_self_of_lt_one {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : b ^ 2 < b := by
  nlinarith

private lemma mul_lt_right_of_lt_one {a b : ℝ} (hb0 : 0 < b) (ha1 : a < 1) : a * b < b := by
  nlinarith

private lemma contDiffAt_one_eventually_diff_and_cont_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E → F} {x₀ : E}
    (hSC1 : ContDiffAt ℝ 1 S x₀) :
    ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ S x ∧ ContinuousAt (fderiv ℝ S) x := by
  rcases hSC1.contDiffOn (m := 1) le_rfl (by simp) with ⟨u, hu, hCu⟩
  rcases _root_.mem_nhds_iff.1 hu with ⟨v, hv_sub, hv_open, hv0⟩
  refine Filter.mem_of_superset (hv_open.mem_nhds hv0) fun x hx => ?_
  have hCx : ContDiffAt ℝ 1 S x := (hCu.mono hv_sub).contDiffAt (hv_open.mem_nhds hx)
  exact ⟨hCx.differentiableAt (by norm_num), hCx.continuousAt_fderiv (by norm_num)⟩

/-- Helper parameterized by explicit `(c, hc, hcb)` with `c = b ^ (1 + η)`, so both
`problem1_part_a_higher_order_r0` and `problem1_part_a_sharp_r0` instantiate it without
dependent-type rewriting! -/
private theorem problem1_part_a_higher_order_r0_aux {b c η : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hη : 0 < η)
    (hc_eq : c = b ^ (1 + η)) (hc : 0 < c) (hcb : c < b) :
    let A₁ : (ℝ × H2R) →L[ℝ] (ℝ × H2R) := (b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb)
    let A₁C : (ℂ × H2) →L[ℂ] (ℂ × H2) := ((b : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap (toeplitzH2 hc hcb)
    let T₁ : (ℝ × H2R) → (ℝ × H2R) := fun p =>
      (b * p.1, toeplitzH2R hc hcb p.2 + (|p.1| ^ (1 + η)) • oneH2R)
    ‖A₁‖ ≤ b ∧
    ((fun w : ℂ => ‖w‖) '' spectrum ℂ A₁C = Set.Icc c b) ∧
    HasFDerivAt T₁ A₁ 0 ∧
    (¬ ∃ (S : (ℝ × H2R) → (ℝ × H2R)) (L : (ℝ × H2R) ≃L[ℝ] (ℝ × H2R)),
      S 0 = 0 ∧ HasFDerivAt S L.toContinuousLinearMap 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ × H2R), T₁ (S x) = S (A₁ x)) := by
  intro A₁ A₁C T₁
  have hc1 : c < 1 := lt_trans hcb hb1
  -- (1) Operator norm `‖A₁‖ ≤ b`:
  have hA1_norm : ‖A₁‖ ≤ b := by
    refine ContinuousLinearMap.opNorm_le_bound _ hb0.le fun p => ?_
    rw [Prod.norm_def]
    have h1 : ‖b * p.1‖ ≤ b * ‖p‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb0]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hb0.le
    have h2 : ‖toeplitzH2R hc hcb p.2‖ ≤ b * ‖p‖ := by
      calc ‖toeplitzH2R hc hcb p.2‖ ≤ ‖toeplitzH2R hc hcb‖ * ‖p.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ b * ‖p.2‖ := mul_le_mul_of_nonneg_right (toeplitzH2R_norm_le hc hcb) (norm_nonneg _)
        _ ≤ b * ‖p‖ := mul_le_mul_of_nonneg_left (le_max_right _ _) hb0.le
    exact max_le h1 h2
  -- (2) Exact spectral modulus set `|σ(A₁C)| = [c, b]`:
  have hspec : (fun w : ℂ => ‖w‖) '' spectrum ℂ A₁C = Set.Icc c b := by
    rw [spectrum_prodMap_scalar, Set.image_insert_eq, spectrum_moduli_toeplitzH2 hc hcb]
    rw [Complex.norm_real, Real.norm_of_nonneg hb0.le]
    exact Set.insert_eq_of_mem ⟨hcb.le, le_rfl⟩
  -- (3) `HasFDerivAt T₁ A₁ 0`:
  have hT1_deriv : HasFDerivAt T₁ A₁ 0 := by
    have hX_deriv : HasFDerivAt (fun p : ℝ × H2R => ((0 : ℝ), (|p.1| ^ (1 + η)) • oneH2R))
        (0 : (ℝ × H2R) →L[ℝ] (ℝ × H2R)) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, Prod.fst_zero, abs_zero, Real.zero_rpow (by linarith : (1 + η) ≠ 0),
        zero_smul, zero_apply, sub_zero]
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      let δ : ℝ := min 1 ((ε / (‖oneH2R‖ + 1)) ^ (1 / η))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
      refine Metric.eventually_nhds_iff.2 ⟨δ, hδ_pos, fun p hp => ?_⟩
      rw [dist_zero_right] at hp
      rw [show ((0 : ℝ), (0 : H2R)) = 0 from rfl, sub_zero]
      have hp_norm : ‖((0 : ℝ), (|p.1| ^ (1 + η)) • oneH2R)‖ = |p.1| ^ (1 + η) * ‖oneH2R‖ := by
        rw [Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact max_eq_right (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _))
      rw [hp_norm]
      by_cases hp1 : p.1 = 0
      · rw [hp1, abs_zero, Real.zero_rpow (by linarith : 1 + η ≠ 0), zero_mul]
        exact mul_nonneg hε.le (norm_nonneg _)
      · have hpos1 : 0 < |p.1| := abs_pos.2 hp1
        have hle_p : |p.1| ≤ ‖p‖ := le_max_left _ _
        have hlt_δ : |p.1| < δ := lt_of_le_of_lt hle_p hp
        have hpow_split : |p.1| ^ (1 + η) = |p.1| * |p.1| ^ η := by
          rw [Real.rpow_add hpos1, Real.rpow_one]
        have hpow_le : |p.1| ^ η ≤ ε / (‖oneH2R‖ + 1) := by
          have h1 : |p.1| ≤ (ε / (‖oneH2R‖ + 1)) ^ (1 / η) := le_trans hlt_δ.le (min_le_right _ _)
          calc |p.1| ^ η ≤ ((ε / (‖oneH2R‖ + 1)) ^ (1 / η)) ^ η :=
                Real.rpow_le_rpow hpos1.le h1 hη.le
            _ = (ε / (‖oneH2R‖ + 1)) ^ ((1 / η) * η) := (Real.rpow_mul (div_pos hε (by positivity)).le _ _).symm
            _ = ε / (‖oneH2R‖ + 1) := by rw [one_div_mul_cancel hη.ne', Real.rpow_one]
        rw [hpow_split]
        have hmul1 : |p.1| * |p.1| ^ η * ‖oneH2R‖ ≤ ‖p‖ * (ε / (‖oneH2R‖ + 1)) * ‖oneH2R‖ := by
          have := mul_le_mul hle_p hpow_le (Real.rpow_nonneg hpos1.le _) (norm_nonneg p)
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have hmul2 : ε / (‖oneH2R‖ + 1) * ‖oneH2R‖ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg oneH2R]
        nlinarith [norm_nonneg p]
    have hsum := A₁.hasFDerivAt (x := (0 : ℝ × H2R)) |>.add hX_deriv
    convert hsum using 1
    · ext1 p; apply Prod.ext <;> simp [T₁, A₁]
    · simp
  refine ⟨hA1_norm, hspec, hT1_deriv, ?_⟩
  -- (4) Proof by contradiction of non-linearizability:
  rintro ⟨S, L, hS0, hSL, hconj⟩
  -- Step 1: `A₁ ∘ L = L ∘ A₁` by differentiating `T₁ ∘ S =ᶠ[𝓝 0] S ∘ A₁` at `0`!
  have hcomm : A₁.comp L.toContinuousLinearMap = L.toContinuousLinearMap.comp A₁ := by
    have hL1 : HasFDerivAt (T₁ ∘ S) (A₁.comp L.toContinuousLinearMap) 0 := by
      have h := hT1_deriv; rw [← hS0] at h; exact h.comp 0 hSL
    have hL2 : HasFDerivAt (S ∘ A₁) (L.toContinuousLinearMap.comp A₁) 0 := by
      have h := hSL; rw [← map_zero A₁] at h; exact h.comp 0 A₁.hasFDerivAt
    have hL2' : HasFDerivAt (T₁ ∘ S) (L.toContinuousLinearMap.comp A₁) 0 :=
      hL2.congr_of_eventuallyEq hconj
    exact hL1.unique hL2'
  -- Step 2: `L (1, 0) = (c₁, 0)` with `c₁ ≠ 0` (since `toeplitzH2R` has no eigenvalue `b`)!
  set e_y : ℝ × H2R := (1, 0)
  have hA1_ey : A₁ e_y = b • e_y := by ext <;> simp [A₁, e_y]
  have heig : A₁ (L e_y) = b • L e_y := by
    have := congrArg (fun T : (ℝ × H2R) →L[ℝ] (ℝ × H2R) => T e_y) hcomm
    simp only [ContinuousLinearMap.comp_apply, hA1_ey, map_smul] at this
    exact this
  have hLf0 : (L e_y).2 = 0 := by
    have h2 : toeplitzH2R hc hcb (L e_y).2 = b • (L e_y).2 := congrArg Prod.snd heig
    exact toeplitzH2R_no_eigenvalue_ge_b hc hcb le_rfl h2
  set c₁ : ℝ := (L e_y).1
  have hc1_ne : c₁ ≠ 0 := by
    intro h0
    have hLe : L e_y = 0 := Prod.ext h0 hLf0
    have he0 : e_y = 0 := L.injective (hLe.trans (map_zero L).symm)
    have : (1 : ℝ) = 0 := congrArg Prod.fst he0
    norm_num at this
  -- Step 3: Pick `δ > 0` so `T₁ (S x) = S (A₁ x)` on `Metric.ball 0 δ`; pick `y₀ = δ / 2 > 0`.
  rcases Metric.eventually_nhds_iff.1 hconj with ⟨δ, hδ_pos, hconj_ball⟩
  set y₀ : ℝ := δ / 2
  have hy₀_pos : 0 < y₀ := by dsimp [y₀]; linarith
  have hmem_k : ∀ k : ℕ, (b ^ k * y₀, (0 : H2R)) ∈ Metric.ball (0 : ℝ × H2R) δ := by
    intro k
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), Real.norm_of_nonneg (mul_nonneg (pow_nonneg hb0.le _) hy₀_pos.le)]
    have hpow_le1 : b ^ k ≤ 1 := pow_le_one₀ hb0.le hb1.le
    dsimp [y₀]; nlinarith
  -- Define `u k = (S (b^k y₀, 0)).1` and `h k = toH2 (S (b^k y₀, 0)).2`!
  let u : ℕ → ℝ := fun k => (S (b ^ k * y₀, 0)).1
  let h : ℕ → H2 := fun k => toH2 (S (b ^ k * y₀, 0)).2
  -- Recurrences from `T₁ (S (b^k y₀, 0)) = S (A₁ (b^k y₀, 0)) = S (b^(k+1) y₀, 0)`!
  have hstep_k : ∀ k : ℕ, T₁ (S (b ^ k * y₀, 0)) = S (b ^ (k + 1) * y₀, 0) := by
    intro k
    have h1 := hconj_ball (hmem_k k)
    have hA : A₁ (b ^ k * y₀, 0) = (b ^ (k + 1) * y₀, 0) := by
      apply Prod.ext
      · change b * (b ^ k * y₀) = b ^ (k + 1) * y₀; rw [pow_succ']; ring
      · change toeplitzH2R hc hcb 0 = 0; exact map_zero _
    rwa [hA] at h1
  have hu_rec : ∀ k : ℕ, u (k + 1) = b * u k := fun k =>
    (congrArg Prod.fst (hstep_k k)).symm
  have hu_pow : ∀ k : ℕ, u k = b ^ k * u 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [hu_rec k, ih, pow_succ']; ring
  -- From `HasFDerivAt S L 0`, `‖S (b^k y₀, 0) - L (b^k y₀, 0)‖ / (b^k y₀) → 0`!
  have ho_tend' : Tendsto (fun k : ℕ => b⁻¹ ^ k * ‖S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)‖) atTop (𝓝 0) := by
    have hlit := hSL.isLittleO
    simp only [hS0, sub_zero] at hlit
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hball := (Asymptotics.isLittleO_iff.1 hlit) (show 0 < ε / (2 * y₀) from div_pos hε (by positivity))
    rcases Metric.eventually_nhds_iff.1 hball with ⟨ρ, hρ_pos, hρ⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hρ_pos hy₀_pos) hb1
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 hb0.le) _) (norm_nonneg _))]
    have hbk_lt : b ^ k * y₀ < ρ := by
      have h1 : b ^ k ≤ b ^ N := pow_le_pow_of_le_one hb0.le hb1.le hk
      have h2 : b ^ N * y₀ < ρ := (lt_div_iff₀ hy₀_pos).1 hN
      nlinarith
    have hx_mem : dist (b ^ k * y₀, (0 : H2R)) 0 < ρ := by
      rw [dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg hb0.le _) hy₀_pos.le)]
      exact hbk_lt
    have hbd := hρ hx_mem
    have hnorm_x : ‖(b ^ k * y₀, (0 : H2R))‖ = b ^ k * y₀ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg hb0.le _) hy₀_pos.le)]
    rw [hnorm_x] at hbd
    have hinv_cancel : b⁻¹ ^ k * (b ^ k * y₀) = y₀ := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, one_mul]
    have hle : b⁻¹ ^ k * ‖S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)‖ ≤ ε / 2 := by
      calc b⁻¹ ^ k * ‖S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)‖
          ≤ b⁻¹ ^ k * (ε / (2 * y₀) * (b ^ k * y₀)) :=
            mul_le_mul_of_nonneg_left hbd (pow_nonneg (inv_nonneg.2 hb0.le) _)
        _ = ε / (2 * y₀) * (b⁻¹ ^ k * (b ^ k * y₀)) := by ring
        _ = ε / 2 := by rw [hinv_cancel]; field_simp [hy₀_pos.ne']
    linarith
  have hL_eval : ∀ k : ℕ, L (b ^ k * y₀, 0) = (b ^ k * y₀ * c₁, 0) := by
    intro k
    have hsm : (b ^ k * y₀, (0 : H2R)) = (b ^ k * y₀) • e_y := by ext <;> simp [e_y]
    rw [hsm, map_smul]
    apply Prod.ext
    · change (b ^ k * y₀) * c₁ = b ^ k * y₀ * c₁; rfl
    · change (b ^ k * y₀) • (L e_y).2 = 0; rw [hLf0, smul_zero]
  have hu0_eq : u 0 = c₁ * y₀ := by
    have hle_const : ∀ k : ℕ, |u 0 - c₁ * y₀| ≤
        b⁻¹ ^ k * ‖S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)‖ := by
      intro k
      have hfst : |u k - b ^ k * y₀ * c₁| ≤ ‖S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)‖ := by
        have := le_max_left ‖(S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)).1‖
          ‖(S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)).2‖
        rw [← Prod.norm_def] at this
        simpa [u, hL_eval k, Real.norm_eq_abs] using this
      have hfactor : |u k - b ^ k * y₀ * c₁| = b ^ k * |u 0 - c₁ * y₀| := by
        rw [hu_pow k, show b ^ k * u 0 - b ^ k * y₀ * c₁ = b ^ k * (u 0 - c₁ * y₀) by ring,
          abs_mul, abs_of_pos (pow_pos hb0 k)]
      have hinv : b⁻¹ ^ k * (b ^ k * |u 0 - c₁ * y₀|) = |u 0 - c₁ * y₀| := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, one_mul]
      calc |u 0 - c₁ * y₀| = b⁻¹ ^ k * |u k - b ^ k * y₀ * c₁| := by rw [hfactor, hinv]
        _ ≤ b⁻¹ ^ k * ‖S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)‖ :=
          mul_le_mul_of_nonneg_left hfst (pow_nonneg (inv_nonneg.2 hb0.le) _)
    have hle0 : |u 0 - c₁ * y₀| ≤ 0 := ge_of_tendsto' ho_tend' hle_const
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle0 (abs_nonneg _)))
  have hh_vanish : Tendsto (fun k : ℕ => (1 / b) ^ k * ‖h k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _))
      (fun k => ?_) ho_tend'
    rw [one_div]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.2 hb0.le) _)
    have hsnd : ‖(S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)).2‖ ≤
        ‖S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    have h2eq : (S (b ^ k * y₀, 0) - L (b ^ k * y₀, 0)).2 = (S (b ^ k * y₀, 0)).2 := by
      rw [Prod.snd_sub, hL_eval k, sub_zero]
    rw [h2eq] at hsnd
    change ‖toH2 (S (b ^ k * y₀, 0)).2‖ ≤ _
    rw [toH2_norm]
    exact hsnd
  -- Check exact recurrence for `h`: `h (k + 1) = toeplitzH2 (h k) + (c^k * |u 0|^(1+η)) • oneH2`!
  set K : ℂ := ((|u 0| ^ (1 + η) : ℝ) : ℂ)
  have hK_ne : K ≠ 0 := by
    have hu0_ne : u 0 ≠ 0 := by rw [hu0_eq]; exact mul_ne_zero hc1_ne hy₀_pos.ne'
    exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (abs_pos.2 hu0_ne) _).ne'
  have hh_rec : ∀ k : ℕ, ((1 : ℝ) : ℂ) • h (k + 1) =
      toeplitzH2 hc hcb (h k) + (((c ^ k : ℝ) : ℂ) * K) • oneH2 := by
    intro k
    rw [Complex.ofReal_one, one_smul]
    have hsnd := congrArg Prod.snd (hstep_k k)
    have hpow_c : |u k| ^ (1 + η) = c ^ k * |u 0| ^ (1 + η) := by
      rw [hu_pow k, abs_mul, abs_of_pos (pow_pos hb0 k),
        Real.mul_rpow (pow_nonneg hb0.le k) (abs_nonneg _)]
      congr 1
      rw [hc_eq, ← Real.rpow_natCast b k, ← Real.rpow_mul hb0.le, ← Real.rpow_natCast (b ^ (1 + η)) k,
        ← Real.rpow_mul hb0.le, mul_comm]
    apply Subtype.ext
    have hval := congrArg Subtype.val hsnd.symm
    change (S (b ^ (k + 1) * y₀, 0)).2.1 =
      (toeplitzH2 hc hcb (h k)).1 + ((((c ^ k : ℝ) : ℂ) * K) • oneH2).1
    rw [hval]
    change (toeplitzH2R hc hcb (S (b ^ k * y₀, 0)).2).1 + (|u k| ^ (1 + η)) • oneL2 =
      (toeplitzH2 hc hcb (h k)).1 + ((((c ^ k : ℝ) : ℂ) * K) • oneH2).1
    rw [hpow_c]
    congr 1
    change (c ^ k * |u 0| ^ (1 + η)) • oneL2 = (((c ^ k : ℝ) : ℂ) * ((|u 0| ^ (1 + η) : ℝ) : ℂ)) • oneL2
    rw [← Complex.ofReal_mul, ← algebraMap_smul ℂ]
    rfl
  exact core_recurrence_contradiction hc hcb zero_lt_one hc hc1 (one_mul c) hK_ne hh_rec hh_vanish

/-- **General Theorem A (Covers BOTH Problem 1 Part (a) at `η = 1` AND Problem 4 / Theorem 9 with `r = 0` for all `η > 0`):**
For any `0 < b < 1` and `η > 0`, let `c = b ^ (1 + η) ∈ (0, b)`. On the real Hilbert space
`E₁ := ℝ × H2R`:
1. The linear contraction `A₁(y, f) = (b * y, toeplitzH2R hc hcb f)` is an invertible contraction
   (`‖A₁‖ ≤ b < 1`) whose complexification `A₁C` has **exact spectral modulus set**
   `|σ(A₁C)| = [b ^ (1 + η), b]` (**zero overshoot `r = 0`**!).
2. The `C^{1,η}` map `T₁(y, f) = (b * y, toeplitzH2R hc hcb f + (|y| ^ (1 + η)) • oneH2R)`
   satisfies `T₁ 0 = 0` and `HasFDerivAt T₁ A₁ 0`.
3. There exists **NO** local conjugacy `S : E₁ → E₁` with `S 0 = 0`, `HasFDerivAt S L 0` for an
   invertible continuous linear map `L : E₁ ≃L[ℝ] E₁`, and `∀ᶠ x in 𝓝 0, T₁ (S x) = S (A₁ x)`. -/
theorem problem1_part_a_higher_order_r0 {b η : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hη : 0 < η) :
    let c : ℝ := b ^ (1 + η)
    have hc : 0 < c := Real.rpow_pos_of_pos hb0 _
    have hcb : c < b := rpow_one_add_lt_self hb0 hb1 hη
    let A₁ : (ℝ × H2R) →L[ℝ] (ℝ × H2R) := (b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb)
    let A₁C : (ℂ × H2) →L[ℂ] (ℂ × H2) := ((b : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap (toeplitzH2 hc hcb)
    let T₁ : (ℝ × H2R) → (ℝ × H2R) := fun p =>
      (b * p.1, toeplitzH2R hc hcb p.2 + (|p.1| ^ (1 + η)) • oneH2R)
    ‖A₁‖ ≤ b ∧
    ((fun w : ℂ => ‖w‖) '' spectrum ℂ A₁C = Set.Icc (b ^ (1 + η)) b) ∧
    HasFDerivAt T₁ A₁ 0 ∧
    (¬ ∃ (S : (ℝ × H2R) → (ℝ × H2R)) (L : (ℝ × H2R) ≃L[ℝ] (ℝ × H2R)),
      S 0 = 0 ∧ HasFDerivAt S L.toContinuousLinearMap 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ × H2R), T₁ (S x) = S (A₁ x)) :=
  problem1_part_a_higher_order_r0_aux hb0 hb1 hη rfl
    (Real.rpow_pos_of_pos hb0 _) (rpow_one_add_lt_self hb0 hb1 hη)

/-- **Theorem 1 (Complete Resolution of Problem 1, Part (a) of Rodrigues & Solà-Morales 2012):**
Theorem 6 of Rodrigues & Solà-Morales holds with **exact `r = 0`** (`|σ(A)| = [b^2, b]`) for
every `0 < b < 1`, using the analytic quadratic map `T(y, f) = (b y, MR f + y^2 • 1)` on the
real Hilbert space `ℝ × H²_ℝ ≅ ℓ²(ℕ, ℝ)`! -/
theorem problem1_part_a_sharp_r0 {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    let c : ℝ := b ^ 2
    have hc : 0 < c := sq_pos_of_pos hb0
    have hcb : c < b := sq_lt_self_of_lt_one hb0 hb1
    let A₁ : (ℝ × H2R) →L[ℝ] (ℝ × H2R) := (b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb)
    let A₁C : (ℂ × H2) →L[ℂ] (ℂ × H2) := ((b : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap (toeplitzH2 hc hcb)
    let T₁ : (ℝ × H2R) → (ℝ × H2R) := fun p =>
      (b * p.1, toeplitzH2R hc hcb p.2 + (p.1 ^ 2) • oneH2R)
    ‖A₁‖ ≤ b ∧
    ((fun w : ℂ => ‖w‖) '' spectrum ℂ A₁C = Set.Icc (b ^ 2) b) ∧
    HasFDerivAt T₁ A₁ 0 ∧
    (¬ ∃ (S : (ℝ × H2R) → (ℝ × H2R)) (L : (ℝ × H2R) ≃L[ℝ] (ℝ × H2R)),
      S 0 = 0 ∧ HasFDerivAt S L.toContinuousLinearMap 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ × H2R), T₁ (S x) = S (A₁ x)) := by
  have hc_eq : b ^ 2 = b ^ ((1 : ℝ) + 1) := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have h := problem1_part_a_higher_order_r0_aux hb0 hb1 zero_lt_one hc_eq
    (sq_pos_of_pos hb0) (sq_lt_self_of_lt_one hb0 hb1)
  have habs_sq : ∀ x : ℝ, |x| ^ ((1 : ℝ) + 1) = x ^ 2 := fun x => by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  simpa only [habs_sq] using h

/-- Helper (Step 4 of Theorem 3): on `Metric.ball 0 δ`, `(S (y, w, 0)).1 = c₁ * y`. -/
private lemma problem1_part_b_hu_exact {a b δ c₁ : ℝ} (hb0 : 0 < b) (hba : b < a) (ha1 : a < 1)
    {hc : 0 < a * b} {hcb : a * b < b}
    {S : (ℝ × ℝ × H2R) → (ℝ × ℝ × H2R)} {L : (ℝ × ℝ × H2R) ≃L[ℝ] (ℝ × ℝ × H2R)}
    (hS0 : S 0 = 0) (hSL : HasFDerivAt S L.toContinuousLinearMap 0)
    (hLy1 : (L (1, 0, 0)).1 = c₁) (hLw1 : (L (0, 1, 0)).1 = 0)
    (hconj_ball : ∀ ⦃x : ℝ × ℝ × H2R⦄, x ∈ Metric.ball 0 δ →
      (a * (S x).1, b * (S x).2.1, toeplitzH2R hc hcb (S x).2.2 + ((S x).1 * (S x).2.1) • oneH2R) =
        S (a * x.1, b * x.2.1, toeplitzH2R hc hcb x.2.2))
    {y w : ℝ} (hnorm_yw : ‖(y, w, (0 : H2R))‖ < δ) :
    (S (y, w, 0)).1 = c₁ * y := by
  have ha0 : 0 < a := lt_trans hb0 hba
  have hnorm_k_le : ∀ k : ℕ, ‖(a ^ k * y, b ^ k * w, (0 : H2R))‖ ≤ a ^ k * ‖(y, w, (0 : H2R))‖ := by
    intro k
    have h1 : ‖a ^ k * y‖ ≤ a ^ k * ‖(y, w, (0 : H2R))‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ha0 k)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg ha0.le k)
    have h2 : ‖b ^ k * w‖ ≤ a ^ k * ‖(y, w, (0 : H2R))‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hb0 k)]
      have hba_pow : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb0.le hba.le k
      have hw_le : |w| ≤ ‖(y, w, (0 : H2R))‖ := by
        rw [← Real.norm_eq_abs]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      exact mul_le_mul hba_pow hw_le (abs_nonneg w) (pow_nonneg ha0.le k)
    rw [Prod.norm_def, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact max_le h1 h2
  have hmem_k : ∀ k : ℕ, (a ^ k * y, b ^ k * w, (0 : H2R)) ∈ Metric.ball (0 : ℝ × ℝ × H2R) δ := by
    intro k
    rw [Metric.mem_ball, dist_zero_right]
    have ha_pow_le1 : a ^ k ≤ 1 := pow_le_one₀ ha0.le ha1.le
    have hle := hnorm_k_le k
    nlinarith [norm_nonneg (y, w, (0 : H2R))]
  have hu_pow : ∀ k : ℕ, (S (a ^ k * y, b ^ k * w, 0)).1 = a ^ k * (S (y, w, 0)).1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hconj_ball (hmem_k k)
      have hA : (a * (a ^ k * y), b * (b ^ k * w), toeplitzH2R hc hcb 0) =
          (a ^ (k + 1) * y, b ^ (k + 1) * w, (0 : H2R)) := by
        apply Prod.ext
        · rw [pow_succ']; ring
        apply Prod.ext
        · rw [pow_succ']; ring
        · exact map_zero _
      rw [hA] at hstep
      have hfst := congrArg Prod.fst hstep.symm
      dsimp only at hfst
      rw [hfst, ih, pow_succ']; ring
  have hL_eval : ∀ k : ℕ, (L (a ^ k * y, b ^ k * w, 0)).1 = a ^ k * (c₁ * y) := by
    intro k
    have hdecomp : (a ^ k * y, b ^ k * w, (0 : H2R)) =
        (a ^ k * y) • ((1 : ℝ), (0 : ℝ), (0 : H2R)) + (b ^ k * w) • ((0 : ℝ), (1 : ℝ), (0 : H2R)) := by
      apply Prod.ext; · simp
      apply Prod.ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul]
    change (a ^ k * y) * (L (1, 0, 0)).1 + (b ^ k * w) * (L (0, 1, 0)).1 = a ^ k * (c₁ * y)
    rw [hLy1, hLw1, mul_zero, add_zero]; ring
  by_contra hne
  have hpos : 0 < |(S (y, w, 0)).1 - c₁ * y| := abs_pos.2 (sub_ne_zero.2 hne)
  let R : ℝ := ‖(y, w, (0 : H2R))‖ + 1
  have hR_pos : 0 < R := by positivity
  have hlit := hSL.isLittleO
  simp only [hS0, sub_zero] at hlit
  have hball_o := (Asymptotics.isLittleO_iff.1 hlit)
    (show 0 < |(S (y, w, 0)).1 - c₁ * y| / (2 * R) from div_pos hpos (by positivity))
  rcases Metric.eventually_nhds_iff.1 hball_o with ⟨ρ, hρ_pos, hρ⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hρ_pos hR_pos) ha1
  have hlt_ρ : dist (a ^ k * y, b ^ k * w, (0 : H2R)) 0 < ρ := by
    rw [dist_zero_right]
    have h1 : a ^ k * R < ρ := (lt_div_iff₀ hR_pos).1 hk
    have h2 : ‖(y, w, (0 : H2R))‖ < R := by dsimp [R]; linarith
    have hle := hnorm_k_le k
    nlinarith [pow_pos ha0 k]
  have hbd := hρ hlt_ρ
  have hfst_le : |(S (a ^ k * y, b ^ k * w, 0)).1 - (L (a ^ k * y, b ^ k * w, 0)).1| ≤
      ‖S (a ^ k * y, b ^ k * w, 0) - L (a ^ k * y, b ^ k * w, 0)‖ := by
    have h := le_max_left
      ‖(S (a ^ k * y, b ^ k * w, 0) - L (a ^ k * y, b ^ k * w, 0)).1‖
      ‖(S (a ^ k * y, b ^ k * w, 0) - L (a ^ k * y, b ^ k * w, 0)).2‖
    rw [← Prod.norm_def] at h
    simpa [Real.norm_eq_abs] using h
  rw [hu_pow k, hL_eval k, show a ^ k * (S (y, w, 0)).1 - a ^ k * (c₁ * y) =
    a ^ k * ((S (y, w, 0)).1 - c₁ * y) by ring, abs_mul, abs_of_pos (pow_pos ha0 k)] at hfst_le
  have hchain : a ^ k * |(S (y, w, 0)).1 - c₁ * y| ≤
      |(S (y, w, 0)).1 - c₁ * y| / (2 * R) * (a ^ k * ‖(y, w, (0 : H2R))‖) := by
    calc a ^ k * |(S (y, w, 0)).1 - c₁ * y|
        ≤ |(S (y, w, 0)).1 - c₁ * y| / (2 * R) * ‖(a ^ k * y, b ^ k * w, (0 : H2R))‖ :=
          le_trans hfst_le hbd
      _ ≤ |(S (y, w, 0)).1 - c₁ * y| / (2 * R) * (a ^ k * ‖(y, w, (0 : H2R))‖) :=
          mul_le_mul_of_nonneg_left (hnorm_k_le k) (by positivity)
  have hlt_strict : |(S (y, w, 0)).1 - c₁ * y| / (2 * R) * (a ^ k * ‖(y, w, (0 : H2R))‖) <
      a ^ k * |(S (y, w, 0)).1 - c₁ * y| := by
    have hltR : ‖(y, w, (0 : H2R))‖ < R := by dsimp [R]; linarith
    have h1 : ‖(y, w, (0 : H2R))‖ < 2 * R := by linarith
    have h2 : |(S (y, w, 0)).1 - c₁ * y| / (2 * R) * (a ^ k * ‖(y, w, (0 : H2R))‖) =
        a ^ k * |(S (y, w, 0)).1 - c₁ * y| * (‖(y, w, (0 : H2R))‖ / (2 * R)) := by ring
    rw [h2]
    have hrat : ‖(y, w, (0 : H2R))‖ / (2 * R) < 1 := (div_lt_one (by positivity)).2 h1
    nlinarith [mul_pos (pow_pos ha0 k) hpos]
  linarith

/-- Helper (Step 5 of Theorem 3): differentiating `w ↦ T₂ (S (y, w, 0)) = S (a * y, b * w, 0)` at `w = 0`. -/
private lemma problem1_part_b_deriv_w {a b δ c₁ : ℝ} (hb0 : 0 < b) (hba : b < a) (ha1 : a < 1)
    {hc : 0 < a * b} {hcb : a * b < b}
    {S : (ℝ × ℝ × H2R) → (ℝ × ℝ × H2R)}
    (hball : ∀ ⦃x : ℝ × ℝ × H2R⦄, x ∈ Metric.ball 0 δ →
      ((a * (S x).1, b * (S x).2.1, toeplitzH2R hc hcb (S x).2.2 + ((S x).1 * (S x).2.1) • oneH2R) =
        S (a * x.1, b * x.2.1, toeplitzH2R hc hcb x.2.2)) ∧
      DifferentiableAt ℝ S x ∧ ContinuousAt (fderiv ℝ S) x)
    (hu_exact : ∀ y w : ℝ, ‖(y, w, (0 : H2R))‖ < δ → (S (y, w, 0)).1 = c₁ * y)
    {y : ℝ} (hy : |y| < δ) :
    let e_w : ℝ × ℝ × H2R := (0, 1, 0)
    let pv : ℝ → ℝ := fun t => (fderiv ℝ S (t, 0, 0) e_w).2.1
    let Ψ : ℝ → H2R := fun t => (fderiv ℝ S (t, 0, 0) e_w).2.2
    b * pv (a * y) = b * pv y ∧
    b • Ψ (a * y) = toeplitzH2R hc hcb (Ψ y) + (c₁ * y * pv y) • oneH2R := by
  intro e_w pv Ψ
  have ha0 : 0 < a := lt_trans hb0 hba
  have hy_mem : (y, (0 : ℝ), (0 : H2R)) ∈ Metric.ball (0 : ℝ × ℝ × H2R) δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
      max_self, max_eq_left (norm_nonneg _), Real.norm_eq_abs]; exact hy
  have hay_mem : (a * y, (0 : ℝ), (0 : H2R)) ∈ Metric.ball (0 : ℝ × ℝ × H2R) δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
      max_self, max_eq_left (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
    nlinarith [abs_nonneg y]
  have hSy_diff : HasFDerivAt S (fderiv ℝ S (y, 0, 0)) (y, 0, 0) := (hball hy_mem).2.1.hasFDerivAt
  have hSay_diff : HasFDerivAt S (fderiv ℝ S (a * y, 0, 0)) (a * y, 0, 0) := (hball hay_mem).2.1.hasFDerivAt
  have hγ1 : HasDerivAt (fun w : ℝ => (y, w, (0 : H2R))) e_w 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) y).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : H2R)))
    simpa [e_w] using h1
  have hγ2 : HasDerivAt (fun w : ℝ => (a * y, b * w, (0 : H2R))) (b • e_w) 0 := by
    have h2 := (hasDerivAt_const (0 : ℝ) (a * y)).prodMk
      (((hasDerivAt_id (0 : ℝ)).const_mul b).prodMk (hasDerivAt_const (0 : ℝ) (0 : H2R)))
    simpa [e_w, mul_one] using h2
  have hSγ1 : HasDerivAt (fun w : ℝ => S (y, w, 0)) (fderiv ℝ S (y, 0, 0) e_w) 0 :=
    hSy_diff.comp_hasDerivAt 0 hγ1
  have hSγ2 : HasDerivAt (fun w : ℝ => S (a * y, b * w, 0)) (b • fderiv ℝ S (a * y, 0, 0) e_w) 0 := by
    have hSay_diff' : HasFDerivAt S (fderiv ℝ S (a * y, 0, 0)) (a * y, b * 0, (0 : H2R)) := by
      rwa [mul_zero]
    have h := hSay_diff'.comp_hasDerivAt 0 hγ2
    rwa [map_smul] at h
  have hev_w : ∀ᶠ w in 𝓝 (0 : ℝ),
      (S (a * y, b * w, 0)).2.1 = b * (S (y, w, 0)).2.1 ∧
      (S (a * y, b * w, 0)).2.2 =
        toeplitzH2R hc hcb (S (y, w, 0)).2.2 + (c₁ * y * (S (y, w, 0)).2.1) • oneH2R := by
    refine Metric.eventually_nhds_iff.2 ⟨δ - |y|, by linarith, fun w hw => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hw
    have hnorm_yw : ‖(y, w, (0 : H2R))‖ < δ := by
      rw [Prod.norm_def, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt hy (by linarith [abs_nonneg y])
    have hmem_yw : (y, w, (0 : H2R)) ∈ Metric.ball (0 : ℝ × ℝ × H2R) δ := by
      simpa [Metric.mem_ball, dist_zero_right] using hnorm_yw
    have hconj_yw := (hball hmem_yw).1
    rw [map_zero] at hconj_yw
    have hu_yw := hu_exact y w hnorm_yw
    refine ⟨(congrArg (fun p : ℝ × ℝ × H2R => p.2.1) hconj_yw).symm, ?_⟩
    have hsnd2 := (congrArg (fun p : ℝ × ℝ × H2R => p.2.2) hconj_yw).symm
    simpa [hu_yw] using hsnd2
  have hv_deriv_L : HasDerivAt (fun w : ℝ => (S (a * y, b * w, 0)).2.1) (b * pv y) 0 := by
    have hcomp := ((ContinuousLinearMap.fst ℝ ℝ H2R).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × H2R))).hasFDerivAt.comp_hasDerivAt 0 hSγ1
    exact (hcomp.const_mul b).congr_of_eventuallyEq (hev_w.mono fun w hw => hw.1)
  have hv_deriv_R : HasDerivAt (fun w : ℝ => (S (a * y, b * w, 0)).2.1) (b * pv (a * y)) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ H2R).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × H2R))).hasFDerivAt.comp_hasDerivAt 0 hSγ2
  have hpv_eq : b * pv (a * y) = b * pv y := hv_deriv_R.unique hv_deriv_L
  have hΦ_deriv_L : HasDerivAt (fun w : ℝ => (S (a * y, b * w, 0)).2.2)
      (toeplitzH2R hc hcb (Ψ y) + (c₁ * y * pv y) • oneH2R) 0 := by
    have hv_d : HasDerivAt (fun w : ℝ => (S (y, w, 0)).2.1) (pv y) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ H2R).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × H2R))).hasFDerivAt.comp_hasDerivAt 0 hSγ1
    have hΦ_d : HasDerivAt (fun w : ℝ => (S (y, w, 0)).2.2) (Ψ y) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ H2R).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × H2R))).hasFDerivAt.comp_hasDerivAt 0 hSγ1
    have hterm1 : HasDerivAt (fun w : ℝ => toeplitzH2R hc hcb (S (y, w, 0)).2.2)
        (toeplitzH2R hc hcb (Ψ y)) 0 :=
      (toeplitzH2R hc hcb).hasFDerivAt.comp_hasDerivAt 0 hΦ_d
    have hterm2 : HasDerivAt (fun w : ℝ => (c₁ * y * (S (y, w, 0)).2.1) • oneH2R)
        ((c₁ * y * pv y) • oneH2R) 0 :=
      (hv_d.const_mul (c₁ * y)).smul_const oneH2R
    exact (hterm1.add hterm2).congr_of_eventuallyEq (hev_w.mono fun w hw => hw.2)
  have hΦ_deriv_R : HasDerivAt (fun w : ℝ => (S (a * y, b * w, 0)).2.2) (b • Ψ (a * y)) 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ H2R).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × H2R))).hasFDerivAt.comp_hasDerivAt 0 hSγ2
  exact ⟨hpv_eq, hΦ_deriv_R.unique hΦ_deriv_L⟩

private lemma continuousAt_fderiv_axis_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : (ℝ × ℝ × E) → (ℝ × ℝ × E)} (hcont : ContinuousAt (fderiv ℝ S) 0) (v : ℝ × ℝ × E) :
    ContinuousAt (fun y : ℝ => (fderiv ℝ S (y, (0 : ℝ), (0 : E)) v).2.1) 0 ∧
    ContinuousAt (fun y : ℝ => (fderiv ℝ S (y, (0 : ℝ), (0 : E)) v).2.2) 0 := by
  have hcurve : ContinuousAt (fun y : ℝ => (y, (0 : ℝ), (0 : E))) 0 :=
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousAt
  have h1 : ContinuousAt (fun y : ℝ => fderiv ℝ S (y, (0 : ℝ), (0 : E))) 0 :=
    hcont.comp_of_eq hcurve rfl
  have h2 : ContinuousAt (fun y : ℝ => fderiv ℝ S (y, (0 : ℝ), (0 : E)) v) 0 :=
    h1.clm_apply continuousAt_const
  exact ⟨(continuous_fst.comp continuous_snd).continuousAt.comp_of_eq h2 rfl,
    (continuous_snd.comp continuous_snd).continuousAt.comp_of_eq h2 rfl⟩

/-- Helper (Steps 1–2 of Theorem 3): eigenvectors of `L = DS(0)` commuting with `A₂`. -/
private lemma problem1_part_b_eigen {a b : ℝ} (hb0 : 0 < b) (hba : b < a)
    {hc : 0 < a * b} {hcb : a * b < b}
    {S : (ℝ × ℝ × H2R) → (ℝ × ℝ × H2R)} {L : (ℝ × ℝ × H2R) ≃L[ℝ] (ℝ × ℝ × H2R)}
    (hT2_deriv : HasFDerivAt
      (fun p : ℝ × ℝ × H2R => (a * p.1, b * p.2.1, toeplitzH2R hc hcb p.2.2 + (p.1 * p.2.1) • oneH2R))
      ((a • ContinuousLinearMap.id ℝ ℝ).prodMap
        ((b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb))) 0)
    (hS0 : S 0 = 0) (hSL : HasFDerivAt S L.toContinuousLinearMap 0)
    (hconj : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × H2R),
      (a * (S x).1, b * (S x).2.1, toeplitzH2R hc hcb (S x).2.2 + ((S x).1 * (S x).2.1) • oneH2R) =
        S (((a • ContinuousLinearMap.id ℝ ℝ).prodMap
          ((b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb))) x)) :
    (L (1, 0, 0)).1 ≠ 0 ∧ (L (0, 1, 0)).1 = 0 ∧ (L (0, 1, 0)).2.1 ≠ 0 ∧ (L (0, 1, 0)).2.2 = 0 := by
  set A₂ : (ℝ × ℝ × H2R) →L[ℝ] (ℝ × ℝ × H2R) :=
    (a • ContinuousLinearMap.id ℝ ℝ).prodMap
      ((b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb))
  set T₂ : (ℝ × ℝ × H2R) → (ℝ × ℝ × H2R) := fun p =>
    (a * p.1, b * p.2.1, toeplitzH2R hc hcb p.2.2 + (p.1 * p.2.1) • oneH2R)
  have hcomm : A₂.comp L.toContinuousLinearMap = L.toContinuousLinearMap.comp A₂ := by
    have hL1 : HasFDerivAt (T₂ ∘ S) (A₂.comp L.toContinuousLinearMap) 0 := by
      have h := hT2_deriv; rw [← hS0] at h; exact h.comp 0 hSL
    have hL2 : HasFDerivAt (S ∘ A₂) (L.toContinuousLinearMap.comp A₂) 0 := by
      have h := hSL; rw [← map_zero A₂] at h; exact h.comp 0 A₂.hasFDerivAt
    exact hL1.unique (hL2.congr_of_eventuallyEq hconj)
  set e_y : ℝ × ℝ × H2R := (1, 0, 0)
  set e_w : ℝ × ℝ × H2R := (0, 1, 0)
  have hA2_ey : A₂ e_y = a • e_y := by
    apply Prod.ext; · simp [A₂, e_y]
    apply Prod.ext <;> simp [A₂, e_y]
  have hA2_ew : A₂ e_w = b • e_w := by
    apply Prod.ext; · simp [A₂, e_w]
    apply Prod.ext <;> simp [A₂, e_w]
  have heig_y : A₂ (L e_y) = a • L e_y := by
    have := congrArg (fun T : (ℝ × ℝ × H2R) →L[ℝ] (ℝ × ℝ × H2R) => T e_y) hcomm
    simp only [ContinuousLinearMap.comp_apply, hA2_ey, map_smul] at this
    exact this
  have heig_w : A₂ (L e_w) = b • L e_w := by
    have := congrArg (fun T : (ℝ × ℝ × H2R) →L[ℝ] (ℝ × ℝ × H2R) => T e_w) hcomm
    simp only [ContinuousLinearMap.comp_apply, hA2_ew, map_smul] at this
    exact this
  have hLy_snd1 : (L e_y).2.1 = 0 := by
    have h := congrArg (fun p : ℝ × ℝ × H2R => p.2.1) heig_y
    change b * (L e_y).2.1 = a * (L e_y).2.1 at h
    nlinarith
  have hLy_snd2 : (L e_y).2.2 = 0 :=
    toeplitzH2R_no_eigenvalue_ge_b hc hcb hba.le (congrArg (fun p : ℝ × ℝ × H2R => p.2.2) heig_y)
  have hc1_ne : (L e_y).1 ≠ 0 := by
    intro h0
    have hLe : L e_y = 0 := Prod.ext h0 (Prod.ext hLy_snd1 hLy_snd2)
    have he0 : e_y = 0 := L.injective (hLe.trans (map_zero L).symm)
    have : (1 : ℝ) = 0 := congrArg Prod.fst he0
    norm_num at this
  have hLw_fst : (L e_w).1 = 0 := by
    have h := congrArg Prod.fst heig_w
    change a * (L e_w).1 = b * (L e_w).1 at h
    nlinarith
  have hLw_snd2 : (L e_w).2.2 = 0 :=
    toeplitzH2R_no_eigenvalue_ge_b hc hcb le_rfl (congrArg (fun p : ℝ × ℝ × H2R => p.2.2) heig_w)
  have hd2_ne : (L e_w).2.1 ≠ 0 := by
    intro h0
    have hLe : L e_w = 0 := Prod.ext hLw_fst (Prod.ext h0 hLw_snd2)
    have he0 : e_w = 0 := L.injective (hLe.trans (map_zero L).symm)
    have : (1 : ℝ) = 0 := congrArg (fun p : ℝ × ℝ × H2R => p.2.1) he0
    norm_num at this
  exact ⟨hc1_ne, hLw_fst, hd2_ne, hLw_snd2⟩

/-- Helper (Part 4 of Theorem 3): non-existence of any local `C¹` linearizing conjugacy for `T₂`. -/
private lemma problem1_part_b_no_conj {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha1 : a < 1)
    {hc : 0 < a * b} {hcb : a * b < b}
    (hT2_deriv : HasFDerivAt
      (fun p : ℝ × ℝ × H2R => (a * p.1, b * p.2.1, toeplitzH2R hc hcb p.2.2 + (p.1 * p.2.1) • oneH2R))
      ((a • ContinuousLinearMap.id ℝ ℝ).prodMap
        ((b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb))) 0) :
    ¬ ∃ (S : (ℝ × ℝ × H2R) → (ℝ × ℝ × H2R)) (L : (ℝ × ℝ × H2R) ≃L[ℝ] (ℝ × ℝ × H2R)),
      S 0 = 0 ∧ ContDiffAt ℝ 1 S 0 ∧ HasFDerivAt S L.toContinuousLinearMap 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × H2R),
        (a * (S x).1, b * (S x).2.1, toeplitzH2R hc hcb (S x).2.2 + ((S x).1 * (S x).2.1) • oneH2R) =
          S (((a • ContinuousLinearMap.id ℝ ℝ).prodMap
            ((b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb))) x) := by
  have ha0 : 0 < a := lt_trans hb0 hba
  rintro ⟨S, L, hS0, hSC1, hSL, hconj⟩
  rcases problem1_part_b_eigen hb0 hba hT2_deriv hS0 hSL hconj with
    ⟨hc1_ne, hLw_fst, hd2_ne, hLw_snd2⟩
  set c₁ : ℝ := (L (1, 0, 0)).1
  set d₂ : ℝ := (L (0, 1, 0)).2.1
  set e_w : ℝ × ℝ × H2R := (0, 1, 0)
  -- Step 3: Extract an open ball `Metric.ball 0 δ` where `S` is `C¹` and `T₂ ∘ S = S ∘ A₂`!
  have hdiff_ev : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × H2R),
      DifferentiableAt ℝ S x ∧ ContinuousAt (fderiv ℝ S) x :=
    contDiffAt_one_eventually_diff_and_cont_fderiv hSC1
  rcases Metric.eventually_nhds_iff.1 (hconj.and hdiff_ev) with ⟨δ, hδ_pos, hball⟩
  -- Step 4: On `Metric.ball 0 δ`, prove `(S (y, w, 0)).1 = c₁ * y`!
  have hu_exact : ∀ y w : ℝ, ‖(y, w, (0 : H2R))‖ < δ → (S (y, w, 0)).1 = c₁ * y := fun y w hnorm_yw =>
    problem1_part_b_hu_exact hb0 hba ha1 hS0 hSL rfl hLw_fst (fun x hx => (hball hx).1) hnorm_yw
  -- Step 5: Differentiate `w ↦ T₂ (S (y, w, 0)) = S (a * y, b * w, 0)` w.r.t. `w` at `w = 0` for `|y| < δ`!
  let pv : ℝ → ℝ := fun y => (fderiv ℝ S (y, 0, 0) e_w).2.1
  let Ψ : ℝ → H2R := fun y => (fderiv ℝ S (y, 0, 0) e_w).2.2
  have hderiv_w : ∀ y : ℝ, |y| < δ →
      b * pv (a * y) = b * pv y ∧
      b • Ψ (a * y) = toeplitzH2R hc hcb (Ψ y) + (c₁ * y * pv y) • oneH2R := fun y hy =>
    problem1_part_b_deriv_w hb0 hba ha1 hball hu_exact hy
  -- Step 6: Continuity of `pv` and `Ψ` at `0`: `pv(0) = d₂`, `Ψ(0) = 0`, and `pv(y) = d₂` for `|y| < δ`!
  have hcont_fderiv0 : ContinuousAt (fderiv ℝ S) 0 :=
    (hball (by rw [dist_self]; exact hδ_pos)).2.2
  have hfderiv0_eq : fderiv ℝ S 0 = L.toContinuousLinearMap := hSL.fderiv
  rcases continuousAt_fderiv_axis_eval hcont_fderiv0 e_w with ⟨hpv_cont0, hΨ_cont0⟩
  have hpv_const : ∀ y : ℝ, |y| < δ → pv y = d₂ := by
    intro y hy
    have hiter : ∀ k : ℕ, pv (a ^ k * y) = pv y := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hlt : |a ^ k * y| < δ := by
          rw [abs_mul, abs_of_pos (pow_pos ha0 k)]
          have : a ^ k ≤ 1 := pow_le_one₀ ha0.le ha1.le
          nlinarith [abs_nonneg y]
        have hstep := (hderiv_w (a ^ k * y) hlt).1
        have hcancel : pv (a * (a ^ k * y)) = pv (a ^ k * y) := mul_left_cancel₀ hb0.ne' hstep
        rw [show a ^ (k + 1) * y = a * (a ^ k * y) by rw [pow_succ']; ring, hcancel, ih]
    have htend_y : Tendsto (fun k : ℕ => a ^ k * y) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).mul_const y
    have htend_pv : Tendsto (fun k : ℕ => pv (a ^ k * y)) atTop (𝓝 (pv 0)) :=
      hpv_cont0.tendsto.comp htend_y
    have htend_const : Tendsto (fun k : ℕ => pv (a ^ k * y)) atTop (𝓝 (pv y)) := by
      simpa [hiter] using tendsto_const_nhds
    have heq := tendsto_nhds_unique htend_const htend_pv
    rw [heq]
    dsimp [pv]
    rw [show ((0 : ℝ), (0 : ℝ), (0 : H2R)) = 0 from rfl, hfderiv0_eq]
    rfl
  -- Step 7: Feed `h k := toH2 (Ψ (a^k * y₀))` into `core_recurrence_contradiction` with `scale = b, q = a`!
  set y₀ : ℝ := δ / 2
  have hy₀_pos : 0 < y₀ := by dsimp [y₀]; linarith
  let h : ℕ → H2 := fun k => toH2 (Ψ (a ^ k * y₀))
  set K : ℂ := ((c₁ * d₂ * y₀ : ℝ) : ℂ)
  have hK_ne : K ≠ 0 := Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero hc1_ne hd2_ne) hy₀_pos.ne')
  have hh_rec : ∀ k : ℕ, (b : ℂ) • h (k + 1) =
      toeplitzH2 hc hcb (h k) + (((a ^ k : ℝ) : ℂ) * K) • oneH2 := by
    intro k
    have hlt : |a ^ k * y₀| < δ := by
      rw [abs_of_pos (mul_pos (pow_pos ha0 k) hy₀_pos)]
      have : a ^ k ≤ 1 := pow_le_one₀ ha0.le ha1.le
      dsimp [y₀]; nlinarith
    have hstep := (hderiv_w (a ^ k * y₀) hlt).2
    rw [hpv_const (a ^ k * y₀) hlt] at hstep
    rw [show a * (a ^ k * y₀) = a ^ (k + 1) * y₀ by rw [pow_succ']; ring] at hstep
    apply Subtype.ext
    have hval := congrArg Subtype.val hstep
    change ((b : ℂ) • (h (k + 1)).1 : L2T) =
      (toeplitzH2 hc hcb (h k)).1 + ((((a ^ k : ℝ) : ℂ) * K) • oneH2).1
    have h1 : ((b : ℂ) • (h (k + 1)).1 : L2T) = (b • Ψ (a ^ (k + 1) * y₀)).1 := rfl
    rw [h1, hval]
    change (toeplitzH2R hc hcb (Ψ (a ^ k * y₀))).1 + (c₁ * (a ^ k * y₀) * d₂) • oneL2 =
      (toeplitzH2 hc hcb (h k)).1 + ((((a ^ k : ℝ) : ℂ) * K) • oneH2).1
    have hcoeff : (c₁ * (a ^ k * y₀) * d₂ : ℝ) = a ^ k * (c₁ * d₂ * y₀) := by ring
    rw [hcoeff]
    congr 1
    change (a ^ k * (c₁ * d₂ * y₀)) • oneL2 =
      (((a ^ k : ℝ) : ℂ) * ((c₁ * d₂ * y₀ : ℝ) : ℂ)) • oneL2
    rw [← Complex.ofReal_mul, ← algebraMap_smul ℂ]
    rfl
  have hh_vanish : Tendsto (fun k : ℕ => (b / b) ^ k * ‖h k‖) atTop (𝓝 0) := by
    have hbb : ∀ k : ℕ, (b / b) ^ k * ‖h k‖ = ‖Ψ (a ^ k * y₀)‖ := fun k => by
      rw [div_self hb0.ne', one_pow, one_mul]; rfl
    simp_rw [hbb]
    have htend_y : Tendsto (fun k : ℕ => a ^ k * y₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).mul_const y₀
    have hΨ0 : Ψ 0 = 0 := by
      dsimp [Ψ]
      rw [show ((0 : ℝ), (0 : ℝ), (0 : H2R)) = 0 from rfl, hfderiv0_eq]
      exact hLw_snd2
    have htend_Ψ : Tendsto (fun k : ℕ => Ψ (a ^ k * y₀)) atTop (𝓝 0) := by
      rw [← hΨ0]; exact hΨ_cont0.tendsto.comp htend_y
    simpa using htend_Ψ.norm
  exact core_recurrence_contradiction hc hcb hb0 ha0 ha1 (mul_comm b a) hK_ne hh_rec hh_vanish

/-- **Theorem 3 (Complete Resolution of Problem 1, Part (b) of Rodrigues & Solà-Morales 2012):**
For EVERY `0 < b < a < 1`, setting `c = a * b`, on the real Hilbert space
`E₂ := ℝ × ℝ × H²_ℝ ≅ ℓ²(ℕ, ℝ)`:
1. The invertible linear contraction `A₂(y, w, f) = (a y, b w, MR f)` satisfies `‖A₂‖ ≤ a < 1`
   and its complexification `A₂C` has **exact spectral modulus set**
   `|σ(A₂C)| = [a * b, b] ∪ {a}`!
2. The analytic quadratic map `T₂(y, w, f) = (a y, b w, MR f + (y * w) • 1)` satisfies
   `T₂ 0 = 0` and `HasFDerivAt T₂ A₂ 0`.
3. There exists **NO** local `C¹` conjugacy `S : E₂ → E₂` around `0` (`S 0 = 0`, `ContDiffAt ℝ 1 S 0`,
   `HasFDerivAt S L 0` with `L : E₂ ≃L[ℝ] E₂` invertible) satisfying `T₂ (S x) = S (A₂ x)` near `0`. -/
theorem problem1_part_b_two_band {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha1 : a < 1) :
    let c : ℝ := a * b
    have hc : 0 < c := mul_pos (lt_trans hb0 hba) hb0
    have hcb : c < b := mul_lt_right_of_lt_one hb0 ha1
    let A₂ : (ℝ × ℝ × H2R) →L[ℝ] (ℝ × ℝ × H2R) :=
      (a • ContinuousLinearMap.id ℝ ℝ).prodMap
        ((b • ContinuousLinearMap.id ℝ ℝ).prodMap (toeplitzH2R hc hcb))
    let A₂C : (ℂ × ℂ × H2) →L[ℂ] (ℂ × ℂ × H2) :=
      ((a : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap
        (((b : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap (toeplitzH2 hc hcb))
    let T₂ : (ℝ × ℝ × H2R) → (ℝ × ℝ × H2R) := fun p =>
      (a * p.1, b * p.2.1, toeplitzH2R hc hcb p.2.2 + (p.1 * p.2.1) • oneH2R)
    ‖A₂‖ ≤ a ∧
    ((fun w : ℂ => ‖w‖) '' spectrum ℂ A₂C = Set.Icc (a * b) b ∪ {a}) ∧
    HasFDerivAt T₂ A₂ 0 ∧
    (¬ ∃ (S : (ℝ × ℝ × H2R) → (ℝ × ℝ × H2R)) (L : (ℝ × ℝ × H2R) ≃L[ℝ] (ℝ × ℝ × H2R)),
      S 0 = 0 ∧ ContDiffAt ℝ 1 S 0 ∧ HasFDerivAt S L.toContinuousLinearMap 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × H2R), T₂ (S x) = S (A₂ x)) := by
  intro c hc hcb A₂ A₂C T₂
  have ha0 : 0 < a := lt_trans hb0 hba
  have hb1 : b < 1 := lt_trans hba ha1
  -- (1) Operator norm `‖A₂‖ ≤ a`:
  have hA2_norm : ‖A₂‖ ≤ a := by
    refine ContinuousLinearMap.opNorm_le_bound _ ha0.le fun p => ?_
    rw [Prod.norm_def, Prod.norm_def]
    have h1 : ‖a * p.1‖ ≤ a * ‖p‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) ha0.le
    have h2 : ‖b * p.2.1‖ ≤ a * ‖p‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb0]
      have hp2 : |p.2.1| ≤ ‖p‖ := by
        rw [← Real.norm_eq_abs]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      nlinarith [abs_nonneg p.2.1]
    have h3 : ‖toeplitzH2R hc hcb p.2.2‖ ≤ a * ‖p‖ := by
      have hp3 : ‖p.2.2‖ ≤ ‖p‖ := le_trans (le_max_right _ _) (le_max_right _ _)
      calc ‖toeplitzH2R hc hcb p.2.2‖ ≤ ‖toeplitzH2R hc hcb‖ * ‖p.2.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ b * ‖p.2.2‖ := mul_le_mul_of_nonneg_right (toeplitzH2R_norm_le hc hcb) (norm_nonneg _)
        _ ≤ a * ‖p‖ := by nlinarith [norm_nonneg p.2.2]
    exact max_le h1 (max_le h2 h3)
  -- (2) Exact spectral modulus set `|σ(A₂C)| = [a * b, b] ∪ {a}`:
  have hspec : (fun w : ℂ => ‖w‖) '' spectrum ℂ A₂C = Set.Icc (a * b) b ∪ {a} := by
    rw [spectrum_prodMap_two_scalars, Set.image_insert_eq, Set.image_insert_eq,
      spectrum_moduli_toeplitzH2 hc hcb]
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le, Complex.norm_real, Real.norm_of_nonneg hb0.le]
    rw [Set.insert_eq_of_mem (show b ∈ Set.Icc (a * b) b from ⟨hcb.le, le_rfl⟩)]
    ext x; simp [or_comm]
  -- (3) `HasFDerivAt T₂ A₂ 0`:
  have hT2_deriv : HasFDerivAt T₂ A₂ 0 := by
    have hX_deriv : HasFDerivAt (fun p : ℝ × ℝ × H2R => ((0 : ℝ), (0 : ℝ), (p.1 * p.2.1) • oneH2R))
        (0 : (ℝ × ℝ × H2R) →L[ℝ] (ℝ × ℝ × H2R)) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_smul,
        zero_apply, sub_zero]
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      let δ : ℝ := ε / (‖oneH2R‖ + 1)
      refine Metric.eventually_nhds_iff.2 ⟨δ, div_pos hε (by positivity), fun p hp => ?_⟩
      rw [dist_zero_right] at hp
      rw [show ((0 : ℝ), (0 : ℝ), (0 : H2R)) = 0 from rfl, sub_zero]
      have hp_norm : ‖((0 : ℝ), (0 : ℝ), (p.1 * p.2.1) • oneH2R)‖ = |p.1 * p.2.1| * ‖oneH2R‖ := by
        simp only [Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
          max_eq_right (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      rw [hp_norm, abs_mul]
      have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _
      have h2 : |p.2.1| ≤ ‖p‖ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hprod : |p.1| * |p.2.1| ≤ ‖p‖ * ‖p‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg p)
      have hbound : ‖p‖ * ‖oneH2R‖ ≤ ε := by
        have hlt : ‖p‖ * ‖oneH2R‖ ≤ δ * ‖oneH2R‖ := mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)
        have h2' : δ * ‖oneH2R‖ ≤ ε := by
          dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg oneH2R]
        linarith
      nlinarith [norm_nonneg p, norm_nonneg oneH2R]
    have hsum := A₂.hasFDerivAt (x := (0 : ℝ × ℝ × H2R)) |>.add hX_deriv
    convert hsum using 1
    · ext1 p; apply Prod.ext; · simp [T₂, A₂]
      apply Prod.ext <;> simp [T₂, A₂]
    · simp
  exact ⟨hA2_norm, hspec, hT2_deriv, problem1_part_b_no_conj hb0 hba ha1 hT2_deriv⟩

end SharpC1Linearization

end
