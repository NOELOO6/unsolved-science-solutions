import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.GCD.Basic

/-!
# Negative Resolution of Shaikhet's Multi-Delay Integral Problem (`PHYS-20897`)

This file formalizes a complete negative resolution of Problem 1 from:
Leonid Shaikhet, *"Two unsolved problems in the stability theory of stochastic
differential equations with delay"*, Applied Mathematics Letters 25(3), 636–637 (2012),
`doi:10.1016/j.aml.2011.10.002`.

For `m ≥ 2`, real drift `A < 0`, delay weights `B : Fin m → ℝ` with `∑ i, |B i| < -A`,
and delays `τ : Fin m → ℝ`, Shaikhet's spectral stability integral is
$$G(A, B, \tau) = \frac{2}{\pi} \int_0^\infty
  \frac{dt}{\left(A + \sum_{i=1}^m B_i \cos(\tau_i t)\right)^2
          + \left(t + \sum_{i=1}^m B_i \sin(\tau_i t)\right)^2}.$$

We prove unconditionally that for `m = 2` (and for every `m ≥ 2`), whenever `B₀ ≠ 0`
and `B₁ ≠ 0`, the map `τ₀ ↦ G(A, B, τ)` fails to be `C^{p+q+1}` at every rational
resonance `τ₀ = (p / q) * τ₁` (`gcd p q = 1`, `p, q ≥ 1`) avoiding finitely many other
delay resonances, with an explicit nonzero `(p+q+1)`-st derivative jump
`4 * (-1)^(q+1) * q^(p+q+1) * B₀^q * B₁^p`.

Consequently, `G` is not `C^∞` on any nonempty open subset of the stability domain,
ruling out any elementary, real-analytic, finite piecewise-elementary, or locally
`C^∞` closed-form representation for any `m ≥ 2`.
-/

open MeasureTheory Complex Real Filter Topology Set
open scoped BigOperators FourierTransform

namespace ShaikhetIntegral

/-! ## Section 1: Exact Problem Definitions -/

/-- Shaikhet's `m`-delay spectral integrand. -/
noncomputable def shaikhetIntegrand {m : ℕ} (A : ℝ) (B τ : Fin m → ℝ) (t : ℝ) : ℝ :=
  1 / ((A + ∑ i : Fin m, B i * Real.cos (τ i * t)) ^ 2 +
       (t + ∑ i : Fin m, B i * Real.sin (τ i * t)) ^ 2)

/-- Shaikhet's `m`-delay stability integral over `(0, ∞)`. -/
noncomputable def shaikhetG {m : ℕ} (A : ℝ) (B τ : Fin m → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), shaikhetIntegrand A B τ t

/-- Two-delay specialization `G₂(A, B₁, B₂, τ₁, τ₂)`. -/
noncomputable def shaikhetG2 (A B₁ B₂ τ₁ τ₂ : ℝ) : ℝ :=
  shaikhetG A ![B₁, B₂] ![τ₁, τ₂]

lemma shaikhetIntegrand_even {m : ℕ} (A : ℝ) (B τ : Fin m → ℝ) (t : ℝ) :
    shaikhetIntegrand A B τ (-t) = shaikhetIntegrand A B τ t := by
  unfold shaikhetIntegrand
  have hcos : ∑ i : Fin m, B i * Real.cos (τ i * -t) = ∑ i : Fin m, B i * Real.cos (τ i * t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, Real.cos_neg]
  have hsin : ∑ i : Fin m, B i * Real.sin (τ i * -t) = -(∑ i : Fin m, B i * Real.sin (τ i * t)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, Real.sin_neg, mul_neg]
  rw [hcos, hsin]
  congr 1
  ring

lemma integral_even_Ioi {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t) (hf : Integrable f) :
    2 * ∫ t in Set.Ioi (0 : ℝ), f t = ∫ t : ℝ, f t := by
  have h1 : ∫ t : ℝ, f t = (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in Set.Ioi (0 : ℝ), f t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have h2 : ∫ t in Set.Iic (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
    have hset : (fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
      ext x; simp
    have hcomp : ∫ t in Set.Iic (0 : ℝ), f t = ∫ t in Set.Ici (0 : ℝ), f (-t) := by
      rw [← hset]
      exact ((Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding f (Set.Iic 0)).symm
    rw [hcomp]
    simp_rw [heven]
    exact MeasureTheory.integral_Ici_eq_integral_Ioi
  linarith

/-! ## Section 2: Complex Factorization & Finite Geometric Identity -/

/-- Upper-half factor `a + i t`. -/
noncomputable def zP (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * Complex.I

/-- Lower-half factor `a - i t`. -/
noncomputable def zM (a t : ℝ) : ℂ := (a : ℂ) - (t : ℂ) * Complex.I

lemma continuous_zP (a : ℝ) : Continuous (zP a) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

lemma continuous_zM (a : ℝ) : Continuous (zM a) :=
  continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)

/-- Positive-frequency delay polynomial `∑ Bᵢ exp(-i τᵢ t)`. -/
noncomputable def wP {m : ℕ} (B τ : Fin m → ℝ) (t : ℝ) : ℂ :=
  ∑ i : Fin m, (B i : ℂ) * Complex.exp (-((τ i * t : ℝ) : ℂ) * Complex.I)

/-- Negative-frequency delay polynomial `∑ Bᵢ exp(+i τᵢ t)`. -/
noncomputable def wM {m : ℕ} (B τ : Fin m → ℝ) (t : ℝ) : ℂ :=
  ∑ i : Fin m, (B i : ℂ) * Complex.exp (((τ i * t : ℝ) : ℂ) * Complex.I)

lemma zP_mul_zM (a t : ℝ) : zP a t * zM a t = ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by
  simp only [zP, zM]
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma norm_zP_sq (a t : ℝ) : ‖zP a t‖ ^ 2 = a ^ 2 + t ^ 2 := by
  have h : zP a t = ⟨a, t⟩ := by
    apply Complex.ext <;> simp [zP]
  rw [h, Complex.sq_norm, Complex.normSq_mk]
  ring

lemma norm_zM_sq (a t : ℝ) : ‖zM a t‖ ^ 2 = a ^ 2 + t ^ 2 := by
  have h : zM a t = ⟨a, -t⟩ := by
    apply Complex.ext <;> simp [zM]
  rw [h, Complex.sq_norm, Complex.normSq_mk]
  ring

lemma norm_zP (a t : ℝ) : ‖zP a t‖ = Real.sqrt (a ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_zP_sq]

lemma norm_zM (a t : ℝ) : ‖zM a t‖ = Real.sqrt (a ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_zM_sq]

lemma zP_ne_zero {a : ℝ} (ha : 0 < a) (t : ℝ) : zP a t ≠ 0 := by
  intro h
  have h1 := congr_arg Complex.re h
  simp [zP] at h1
  linarith

lemma zM_ne_zero {a : ℝ} (ha : 0 < a) (t : ℝ) : zM a t ≠ 0 := by
  intro h
  have h1 := congr_arg Complex.re h
  simp [zM] at h1
  linarith

lemma norm_wP_le {m : ℕ} (B τ : Fin m → ℝ) (t : ℝ) :
    ‖wP B τ t‖ ≤ ∑ i : Fin m, |B i| := by
  unfold wP
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-((τ i * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    rw [show -((τ i * t : ℝ) : ℂ) * Complex.I = ((-(τ i * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, mul_one]

lemma norm_wM_le {m : ℕ} (B τ : Fin m → ℝ) (t : ℝ) :
    ‖wM B τ t‖ ≤ ∑ i : Fin m, |B i| := by
  unfold wM
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_zP_sub_wP_ge {m : ℕ} {a : ℝ} {B τ : Fin m → ℝ}
    (ha : 0 < a) (t : ℝ) :
    (1 - (∑ i : Fin m, |B i|) / a) * ‖zP a t‖ ≤ ‖zP a t - wP B τ t‖ := by
  have hz : a ≤ ‖zP a t‖ := by
    rw [norm_zP]
    exact le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
  have h1 : ‖zP a t‖ - ‖wP B τ t‖ ≤ ‖zP a t - wP B τ t‖ := norm_sub_norm_le _ _
  have h2 : ‖wP B τ t‖ ≤ ((∑ i : Fin m, |B i|) / a) * ‖zP a t‖ := by
    calc ‖wP B τ t‖ ≤ ∑ i : Fin m, |B i| := norm_wP_le B τ t
      _ = ((∑ i : Fin m, |B i|) / a) * a := by field_simp
      _ ≤ ((∑ i : Fin m, |B i|) / a) * ‖zP a t‖ := by
        apply mul_le_mul_of_nonneg_left hz
        exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) ha.le
  linarith

lemma norm_zM_sub_wM_ge {m : ℕ} {a : ℝ} {B τ : Fin m → ℝ}
    (ha : 0 < a) (t : ℝ) :
    (1 - (∑ i : Fin m, |B i|) / a) * ‖zM a t‖ ≤ ‖zM a t - wM B τ t‖ := by
  have hz : a ≤ ‖zM a t‖ := by
    rw [norm_zM]
    exact le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
  have h1 : ‖zM a t‖ - ‖wM B τ t‖ ≤ ‖zM a t - wM B τ t‖ := norm_sub_norm_le _ _
  have h2 : ‖wM B τ t‖ ≤ ((∑ i : Fin m, |B i|) / a) * ‖zM a t‖ := by
    calc ‖wM B τ t‖ ≤ ∑ i : Fin m, |B i| := norm_wM_le B τ t
      _ = ((∑ i : Fin m, |B i|) / a) * a := by field_simp
      _ ≤ ((∑ i : Fin m, |B i|) / a) * ‖zM a t‖ := by
        apply mul_le_mul_of_nonneg_left hz
        exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) ha.le
  linarith

lemma zP_sub_wP_ne_zero {m : ℕ} {a : ℝ} {B τ : Fin m → ℝ}
    (ha : 0 < a) (hB : ∑ i : Fin m, |B i| < a) (t : ℝ) :
    zP a t - wP B τ t ≠ 0 := by
  have hpos : 0 < (1 - (∑ i : Fin m, |B i|) / a) * ‖zP a t‖ := by
    apply mul_pos
    · rw [sub_pos, div_lt_one ha]; exact hB
    · exact norm_pos_iff.mpr (zP_ne_zero ha t)
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos (norm_zP_sub_wP_ge ha t))

lemma zM_sub_wM_ne_zero {m : ℕ} {a : ℝ} {B τ : Fin m → ℝ}
    (ha : 0 < a) (hB : ∑ i : Fin m, |B i| < a) (t : ℝ) :
    zM a t - wM B τ t ≠ 0 := by
  have hpos : 0 < (1 - (∑ i : Fin m, |B i|) / a) * ‖zM a t‖ := by
    apply mul_pos
    · rw [sub_pos, div_lt_one ha]; exact hB
    · exact norm_pos_iff.mpr (zM_ne_zero ha t)
  exact norm_pos_iff.mp (lt_of_lt_of_le hpos (norm_zM_sub_wM_ge ha t))

lemma shaikhetIntegrand_eq_complex {m : ℕ} (A : ℝ) (B τ : Fin m → ℝ) (t : ℝ) :
    ((shaikhetIntegrand A B τ t : ℝ) : ℂ) =
      ((zP (-A) t - wP B τ t) * (zM (-A) t - wM B τ t))⁻¹ := by
  unfold shaikhetIntegrand zP zM wP wM
  have hexp_neg : ∀ x : ℝ, Complex.exp (-(x : ℂ) * Complex.I) =
      ((Real.cos x : ℝ) : ℂ) - ((Real.sin x : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_pos : ∀ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) =
      ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hP : ((-A : ℝ) : ℂ) + (t : ℂ) * Complex.I -
      ∑ i : Fin m, (B i : ℂ) * Complex.exp (-((τ i * t : ℝ) : ℂ) * Complex.I) =
      ((-(A + ∑ i : Fin m, B i * Real.cos (τ i * t)) : ℝ) : ℂ) +
      ((t + ∑ i : Fin m, B i * Real.sin (τ i * t) : ℝ) : ℂ) * Complex.I := by
    have hsumP : ∑ i : Fin m, (B i : ℂ) * Complex.exp (-((τ i * t : ℝ) : ℂ) * Complex.I) =
        ((∑ i : Fin m, B i * Real.cos (τ i * t) : ℝ) : ℂ) -
        ((∑ i : Fin m, B i * Real.sin (τ i * t) : ℝ) : ℂ) * Complex.I := by
      have hterm : ∀ i : Fin m, (B i : ℂ) * Complex.exp (-((τ i * t : ℝ) : ℂ) * Complex.I) =
          ((B i * Real.cos (τ i * t) : ℝ) : ℂ) - ((B i * Real.sin (τ i * t) : ℝ) : ℂ) * Complex.I := by
        intro i; rw [hexp_neg]; push_cast; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.ofReal_sum]
    rw [hsumP]; push_cast; ring
  have hM : ((-A : ℝ) : ℂ) - (t : ℂ) * Complex.I -
      ∑ i : Fin m, (B i : ℂ) * Complex.exp (((τ i * t : ℝ) : ℂ) * Complex.I) =
      ((-(A + ∑ i : Fin m, B i * Real.cos (τ i * t)) : ℝ) : ℂ) -
      ((t + ∑ i : Fin m, B i * Real.sin (τ i * t) : ℝ) : ℂ) * Complex.I := by
    have hsumM : ∑ i : Fin m, (B i : ℂ) * Complex.exp (((τ i * t : ℝ) : ℂ) * Complex.I) =
        ((∑ i : Fin m, B i * Real.cos (τ i * t) : ℝ) : ℂ) +
        ((∑ i : Fin m, B i * Real.sin (τ i * t) : ℝ) : ℂ) * Complex.I := by
      have hterm : ∀ i : Fin m, (B i : ℂ) * Complex.exp (((τ i * t : ℝ) : ℂ) * Complex.I) =
          ((B i * Real.cos (τ i * t) : ℝ) : ℂ) + ((B i * Real.sin (τ i * t) : ℝ) : ℂ) * Complex.I := by
        intro i; rw [hexp_pos]; push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Complex.ofReal_sum]
    rw [hsumM]; push_cast; ring
  rw [hP, hM]
  set X : ℝ := A + ∑ i : Fin m, B i * Real.cos (τ i * t)
  set Y : ℝ := t + ∑ i : Fin m, B i * Real.sin (τ i * t)
  have hprod : (((-X : ℝ) : ℂ) + (Y : ℂ) * Complex.I) * (((-X : ℝ) : ℂ) - (Y : ℂ) * Complex.I) =
      ((X ^ 2 + Y ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [hprod]
  simp [one_div]

/-- Exact finite geometric truncation identity in `ℂ`:
    `(z - w)⁻¹ = ∑_{n < N} w^n / z^{n+1} + w^N / (z^N * (z - w))`. -/
lemma inv_sub_eq_geom_sum_add_rem {z w : ℂ} (hz : z ≠ 0) (hzw : z - w ≠ 0) (N : ℕ) :
    (z - w)⁻¹ = (∑ n ∈ Finset.range N, w ^ n / z ^ (n + 1)) + w ^ N / (z ^ N * (z - w)) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    rw [ih]
    congr 1
    have hzn : z ^ N ≠ 0 := pow_ne_zero N hz
    field_simp [hz, hzw, hzn]
    ring

/-- Exact finite bivariate geometric truncation identity in `ℂ` of total degree `< N`. -/
lemma inv_mul_sub_eq_fin_sum_add_rem {z₁ z₂ w₁ w₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hzw₁ : z₁ - w₁ ≠ 0) (hzw₂ : z₂ - w₂ ≠ 0) (N : ℕ) :
    ((z₁ - w₁) * (z₂ - w₂))⁻¹ =
      (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        w₁ ^ n₁ * w₂ ^ n₂ / (z₁ ^ (n₁ + 1) * z₂ ^ (n₂ + 1))) +
      (w₁ ^ N / (z₁ ^ N * (z₁ - w₁) * (z₂ - w₂)) +
       ∑ n₁ ∈ Finset.range N,
         w₁ ^ n₁ * w₂ ^ (N - n₁) / (z₁ ^ (n₁ + 1) * z₂ ^ (N - n₁) * (z₂ - w₂))) := by
  rw [mul_inv, inv_sub_eq_geom_sum_add_rem hz₁ hzw₁ N, add_mul, Finset.sum_mul]
  have hsum : ∑ n₁ ∈ Finset.range N, w₁ ^ n₁ / z₁ ^ (n₁ + 1) * (z₂ - w₂)⁻¹ =
      (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        w₁ ^ n₁ * w₂ ^ n₂ / (z₁ ^ (n₁ + 1) * z₂ ^ (n₂ + 1))) +
      ∑ n₁ ∈ Finset.range N,
        w₁ ^ n₁ * w₂ ^ (N - n₁) / (z₁ ^ (n₁ + 1) * z₂ ^ (N - n₁) * (z₂ - w₂)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [inv_sub_eq_geom_sum_add_rem hz₂ hzw₂ (N - n₁), mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n₂ _ => ?_
      have h1 : z₁ ^ (n₁ + 1) ≠ 0 := pow_ne_zero _ hz₁
      have h2 : z₂ ^ (n₂ + 1) ≠ 0 := pow_ne_zero _ hz₂
      field_simp [h1, h2]
    · have h1 : z₁ ^ (n₁ + 1) ≠ 0 := pow_ne_zero _ hz₁
      have h2 : z₂ ^ (N - n₁) ≠ 0 := pow_ne_zero _ hz₂
      field_simp [h1, h2, hzw₂]
  rw [hsum]
  have hrem : w₁ ^ N / (z₁ ^ N * (z₁ - w₁)) * (z₂ - w₂)⁻¹ =
      w₁ ^ N / (z₁ ^ N * (z₁ - w₁) * (z₂ - w₂)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv]
  rw [hrem]
  ring

/-! ## Section 3: Exact Fourier Inversion of Rational Kernels -/

/-- Exact Laplace/Gamma integral `∫_0^∞ x^k exp(-c x) dx = k! / c^(k+1)` for `Re(c) > 0`. -/
lemma integral_Ioi_pow_mul_exp_neg {c : ℂ} (hc : 0 < c.re) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ)) =
      (k.factorial : ℂ) / c ^ (k + 1) := by
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc; simp at hc
  have hof_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := fun x =>
    (hasDerivAt_id (x : ℂ)).comp_ofReal
  induction k with
  | zero =>
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(Complex.exp (-c * (t : ℂ)) / c))
          (Complex.exp (-c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun z : ℂ => -c * z) (-c) (x : ℂ) := by
        simpa using (hasDerivAt_id (x : ℂ)).const_mul (-c)
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-c * (t : ℂ)))
          (Complex.exp (-c * (x : ℂ)) * (-c)) x := h1.cexp.comp_ofReal
      have h3 := (h2.div_const c).neg
      convert h3 using 1
      field_simp [hc0]
    have htend : Tendsto (fun t : ℝ => -(Complex.exp (-c * (t : ℂ)) / c)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ t : ℝ, ‖-(Complex.exp (-c * (t : ℂ)) / c)‖ = Real.exp (-c.re * t) / ‖c‖ := by
        intro t
        rw [norm_neg, norm_div, Complex.norm_exp]
        congr 1; simp [mul_comm]
      simp_rw [hnorm]
      have h0 : Tendsto (fun t : ℝ => Real.exp (-c.re * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)
      simpa using h0.div_const ‖c‖
    have hint : IntegrableOn (fun x : ℝ => Complex.exp (-c * (x : ℂ))) (Set.Ioi 0) := by
      have hnorm : ∀ x : ℝ, ‖Complex.exp (-c * (x : ℂ))‖ = Real.exp (-c.re * x) := by
        intro x; rw [Complex.norm_exp]; congr 1; simp [mul_comm]
      refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0) ?_ ?_
      · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      · exact ae_of_all _ fun x => by rw [hnorm]
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (by fun_prop : ContinuousWithinAt (fun t : ℝ => -(Complex.exp (-c * (t : ℂ)) / c)) (Set.Ici 0) 0)
      hderiv hint htend
    simpa [Nat.factorial] using hval
  | succ k ih =>
    have hint_k : ∀ n : ℕ, IntegrableOn (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-c * (x : ℂ))) (Set.Ioi 0) := by
      intro n
      have hdom : IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-c.re * x)) (Set.Ioi 0) := by
        have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), ‖x ^ n * Real.exp (-c.re * x)‖ ≤
            ((n.factorial : ℝ) / (c.re / 2) ^ n) * Real.exp (-(c.re / 2) * x) := by
          intro x hx
          have hx0 : 0 < x := mem_Ioi.mp hx
          have hc2 : 0 < c.re / 2 := half_pos hc
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le n) (Real.exp_pos _).le)]
          have hpow : (c.re / 2 * x) ^ n / (n.factorial : ℝ) ≤ Real.exp (c.re / 2 * x) :=
            Real.pow_div_factorial_le_exp (c.re / 2 * x) (mul_nonneg hc2.le hx0.le) n
          have hpow' : x ^ n ≤ (n.factorial : ℝ) / (c.re / 2) ^ n * Real.exp (c.re / 2 * x) := by
            rw [mul_pow] at hpow
            have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
            have hcp : (0 : ℝ) < (c.re / 2) ^ n := pow_pos hc2 n
            rw [div_le_iff₀ hfac] at hpow
            rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
            linarith
          calc x ^ n * Real.exp (-c.re * x)
              ≤ ((n.factorial : ℝ) / (c.re / 2) ^ n * Real.exp (c.re / 2 * x)) * Real.exp (-c.re * x) :=
                mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
            _ = (n.factorial : ℝ) / (c.re / 2) ^ n * Real.exp (-(c.re / 2) * x) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hdom_exp : IntegrableOn (fun x : ℝ => ((n.factorial : ℝ) / (c.re / 2) ^ n) * Real.exp (-(c.re / 2) * x))
            (Set.Ioi 0) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0).const_mul ((n.factorial : ℝ) / (c.re / 2) ^ n)
        refine Integrable.mono' hdom_exp ?_ ?_
        · exact ((continuous_pow n).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ h1)
      refine Integrable.mono' hdom ?_ ?_
      · exact (((Complex.continuous_ofReal.pow n).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mem_Ioi.mp hx),
            Complex.norm_exp]
          have : (-c * (x : ℂ)).re = -c.re * x := by simp [mul_comm]
          rw [this])
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1) * Complex.exp (-c * (t : ℂ)))
          (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ)) -
           c * ((x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) x := by
        simpa using (hasDerivAt_pow (k + 1) (x : ℂ)).comp_ofReal
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-c * (t : ℂ)))
          (Complex.exp (-c * (x : ℂ)) * (-c)) x := by
        have hlin : HasDerivAt (fun z : ℂ => -c * z) (-c) (x : ℂ) := by
          simpa using (hasDerivAt_id (x : ℂ)).const_mul (-c)
        exact hlin.cexp.comp_ofReal
      convert h1.mul h2 using 1
      ring
    have htend : Tendsto (fun t : ℝ => (t : ℂ) ^ (k + 1) * Complex.exp (-c * (t : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ t : ℝ in atTop,
          ‖(t : ℂ) ^ (k + 1) * Complex.exp (-c * (t : ℂ))‖ ≤
            (((k + 1).factorial : ℝ) / (c.re / 2) ^ (k + 1)) * Real.exp (-(c.re / 2) * t) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp]
        have hre : (-c * (t : ℂ)).re = -c.re * t := by simp [mul_comm]
        rw [hre]
        have hc2 : 0 < c.re / 2 := half_pos hc
        have hpow : (c.re / 2 * t) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (c.re / 2 * t) :=
          Real.pow_div_factorial_le_exp _ (mul_nonneg hc2.le ht.le) (k + 1)
        have hpow' : t ^ (k + 1) ≤ ((k + 1).factorial : ℝ) / (c.re / 2) ^ (k + 1) * Real.exp (c.re / 2 * t) := by
          rw [mul_pow] at hpow
          have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hcp : (0 : ℝ) < (c.re / 2) ^ (k + 1) := pow_pos hc2 _
          rw [div_le_iff₀ hfac] at hpow
          rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
          linarith
        calc t ^ (k + 1) * Real.exp (-c.re * t)
            ≤ (((k + 1).factorial : ℝ) / (c.re / 2) ^ (k + 1) * Real.exp (c.re / 2 * t)) * Real.exp (-c.re * t) :=
              mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
          _ = ((k + 1).factorial : ℝ) / (c.re / 2) ^ (k + 1) * Real.exp (-(c.re / 2) * t) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
      have h0 : Tendsto (fun t : ℝ => Real.exp (-(c.re / 2) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hc)) tendsto_id)
      simpa using h0.const_mul (((k + 1).factorial : ℝ) / (c.re / 2) ^ (k + 1))
    have h1_int : IntegrableOn (fun x : ℝ => ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ))) (Set.Ioi 0) := by
      refine ((hint_k k).const_mul ((k + 1 : ℕ) : ℂ)).congr (ae_of_all _ fun x => ?_)
      ring
    have h2_int : IntegrableOn (fun x : ℝ => c * ((x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)))) (Set.Ioi 0) :=
      (hint_k (k + 1)).const_mul c
    have hint_diff : IntegrableOn (fun x : ℝ =>
        ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ)) -
        c * ((x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)))) (Set.Ioi 0) :=
      h1_int.sub h2_int
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (by fun_prop : ContinuousWithinAt (fun t : ℝ => (t : ℂ) ^ (k + 1) * Complex.exp (-c * (t : ℂ))) (Set.Ici 0) 0)
      hderiv hint_diff htend
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero] at hftc
    rw [integral_sub h1_int h2_int] at hftc
    have hpull1 : ∫ x in Set.Ioi (0 : ℝ), ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ)) =
        ((k + 1 : ℕ) : ℂ) * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ k * Complex.exp (-c * (x : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    rw [hpull1, integral_const_mul, ih] at hftc
    have heq : c * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)) =
        ((k + 1 : ℕ) : ℂ) * ((k.factorial : ℂ) / c ^ (k + 1)) := (sub_eq_zero.mp hftc).symm
    have hfinal : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (k + 1) * Complex.exp (-c * (x : ℂ)) =
        ((k + 1 : ℕ) : ℂ) * ((k.factorial : ℂ) / c ^ (k + 1)) / c := by
      rw [eq_div_iff hc0, mul_comm]; exact heq
    rw [hfinal, Nat.factorial_succ]
    push_cast
    field_simp [hc0]
    ring

/-- Integrability of `1 / (a^2 + t^2)` on `ℝ` for `a > 0`. -/
lemma integrable_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => 1 / (a ^ 2 + t ^ 2)) := by
  have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 := h1.comp_div ha.ne'
  have h3 := h2.const_mul (a ^ 2)⁻¹
  refine h3.congr (ae_of_all _ fun t => ?_)
  field_simp [ha.ne']

/-- Exact Lorentzian Fourier integral: `(1/π) ∫ exp(-i t Δ) / (a^2 + t^2) dt = (1/a) exp(-a |Δ|)`. -/
lemma fourier_lorentzian {a : ℝ} (ha : 0 < a) (Δ : ℝ) :
    (1 / (Real.pi : ℂ)) * ∫ t : ℝ, Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
        ((a : ℂ) ^ 2 + (t : ℂ) ^ 2) =
      (1 / (a : ℂ)) * Complex.exp (-((a * |Δ| : ℝ) : ℂ)) := by
  set f : ℝ → ℂ := fun x => Complex.exp (-((a * |x| : ℝ) : ℂ))
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_abs)).neg)
  have hf_int : Integrable f := by
    have hpos : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
    have hreal : Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      constructor
      · have hcomp : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Set.Iic 0) ↔
            IntegrableOn (fun x : ℝ => Real.exp (-a * |-x|)) (Set.Ici 0) := by
          have hset : (fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by ext x; simp
          rw [← hset]
          exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
            (Homeomorph.neg ℝ).measurableEmbedding).symm
        rw [hcomp, integrableOn_Ici_iff_integrableOn_Ioi]
        refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
        simp [abs_of_pos (mem_Ioi.mp hx)]
      · refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
        simp [abs_of_pos (mem_Ioi.mp hx)]
    refine Integrable.mono' hreal hf_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖Complex.exp (-((a * |x| : ℝ) : ℂ))‖ ≤ Real.exp (-a * |x|)
    rw [Complex.norm_exp]; simp [neg_mul]
  have hf_four : ∀ ξ : ℝ, 𝓕 f ξ = (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    have hsplit : ∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x =
        (∫ x in Set.Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x) +
        (∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x) := by
      have hint_all : Integrable (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x) := by
        have hcont : Continuous (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x) :=
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const)).mul hf_cont
        refine Integrable.mono' hf_int.norm hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    rw [hsplit]
    have hIoi : ∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x =
        1 / ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
      have hcongr : EqOn (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x)
          (fun x : ℝ => (x : ℂ) ^ 0 * Complex.exp (-((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (x : ℂ)))
          (Set.Ioi 0) := by
        intro x hx
        simp only [f, pow_zero, one_mul, ← Complex.exp_add, abs_of_pos (mem_Ioi.mp hx)]
        congr 1; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      have hre : 0 < ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by simp [ha]
      simpa [Nat.factorial] using integral_Ioi_pow_mul_exp_neg hre 0
    have hIic : ∫ x in Set.Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x =
        1 / ((a : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
      have hcomp : ∫ x in Set.Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x =
          ∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * (-x) * ξ : ℝ) : ℂ) * Complex.I) * f (-x) := by
        have hset : (fun x : ℝ => -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by ext x; simp
        rw [← MeasureTheory.integral_Ici_eq_integral_Ioi, ← hset]
        exact ((Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding _ (Set.Iic 0)).symm
      rw [hcomp]
      have hcongr : EqOn (fun x : ℝ => Complex.exp (((-2 * Real.pi * (-x) * ξ : ℝ) : ℂ) * Complex.I) * f (-x))
          (fun x : ℝ => (x : ℂ) ^ 0 * Complex.exp (-((a : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (x : ℂ)))
          (Set.Ioi 0) := by
        intro x hx
        simp only [f, pow_zero, one_mul, ← Complex.exp_add, abs_neg, abs_of_pos (mem_Ioi.mp hx)]
        congr 1; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      have hre : 0 < ((a : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by simp [ha]
      simpa [Nat.factorial] using integral_Ioi_pow_mul_exp_neg hre 0
    rw [hIic, hIoi]
    have hne1 : (a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I ≠ 0 := zP_ne_zero ha _
    have hne2 : (a : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I ≠ 0 := zM_ne_zero ha _
    have hne3 : (a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 ≠ 0 := by
      have hmul := zP_mul_zM a (2 * Real.pi * ξ)
      rw [show ((a ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) = (a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 by
        push_cast; ring] at hmul
      rw [← hmul]; exact mul_ne_zero hne1 hne2
    field_simp [hne1, hne2, hne3]
    ring_nf
    simp [Complex.I_sq]
  have hf_four_int : Integrable (𝓕 f) := by
    have heq : 𝓕 f = fun ξ : ℝ => (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) :=
      funext hf_four
    rw [heq]
    have hreal : Integrable (fun ξ : ℝ => (2 * a) * (1 / (a ^ 2 + (2 * Real.pi * ξ) ^ 2))) :=
      ((integrable_inv_sq_add_sq ha).comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)).const_mul (2 * a)
    have hden_cont : Continuous (fun ξ : ℝ => (a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow 2)
    have hden_ne : ∀ ξ : ℝ, (a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 ≠ 0 := by
      intro ξ
      have h1 := zP_mul_zM a (2 * Real.pi * ξ)
      rw [show ((a ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) = (a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 by
        push_cast; ring] at h1
      rw [← h1]; exact mul_ne_zero (zP_ne_zero ha _) (zM_ne_zero ha _)
    have hcont_four : Continuous (fun ξ : ℝ => (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2)) := by
      simp_rw [div_eq_mul_inv]
      exact continuous_const.mul (hden_cont.inv₀ hden_ne)
    refine Integrable.mono' hreal hcont_four.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    rw [show (a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 = ((a ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) by
      push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_of_eq (by rw [mul_one_div])
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hf_four_int) (-Δ)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [smul_eq_mul, hf_four] at hinv
  set I0 : ℂ := ∫ t : ℝ, Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
    ((a : ℂ) ^ 2 + (t : ℂ) ^ 2)
  have hsub : ∫ ξ : ℝ, Complex.exp (((-2 * Real.pi * ξ * Δ : ℝ) : ℂ) * Complex.I) *
        ((2 * (a : ℂ)) / ((a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2)) =
      ((a : ℂ) / (Real.pi : ℂ)) * I0 := by
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / ((a : ℂ) ^ 2 + (t : ℂ) ^ 2))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos))] at hcomp
    have h1 : ∫ ξ : ℝ, Complex.exp (((-2 * Real.pi * ξ * Δ : ℝ) : ℂ) * Complex.I) *
          ((2 * (a : ℂ)) / ((a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2)) =
        (2 * (a : ℂ)) * ∫ ξ : ℝ, Complex.exp (-(((2 * Real.pi * ξ) * Δ : ℝ) : ℂ) * Complex.I) /
          ((a : ℂ) ^ 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      have hexp : (((-2 * Real.pi * ξ * Δ : ℝ) : ℂ) * Complex.I) =
          -(((2 * Real.pi * ξ) * Δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp]; ring
    rw [h1, hcomp]
    change (2 * (a : ℂ)) * ((2 * Real.pi)⁻¹ • I0) = ((a : ℂ) / (Real.pi : ℂ)) * I0
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hsub] at hinv
  have hfa : f (-Δ) = Complex.exp (-((a * |Δ| : ℝ) : ℂ)) := by simp [f, abs_neg]
  rw [hfa] at hinv
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change (1 / (Real.pi : ℂ)) * I0 = (1 / (a : ℂ)) * Complex.exp (-((a * |Δ| : ℝ) : ℂ))
  calc (1 / (Real.pi : ℂ)) * I0
      = (1 / (a : ℂ)) * (((a : ℂ) / (Real.pi : ℂ)) * I0) := by field_simp [haC, hpiC]
    _ = (1 / (a : ℂ)) * Complex.exp (-((a * |Δ| : ℝ) : ℂ)) := by rw [hinv]

/-- Causal kernel `g_r(x) = 1_{x ≥ 0} (x^{r-1} / (r-1)!) exp(-a x)` for `r ≥ 2`. -/
noncomputable def causalKernel (a : ℝ) (r : ℕ) (x : ℝ) : ℂ :=
  if 0 ≤ x then
    ((x : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * Complex.exp (-((a * x : ℝ) : ℂ))
  else 0

lemma continuous_causalKernel (a : ℝ) {r : ℕ} (hr : 2 ≤ r) :
    Continuous (causalKernel a r) := by
  unfold causalKernel
  have hr1 : r - 1 ≠ 0 := by omega
  have hcont_pos : Continuous (fun x : ℝ =>
      ((x : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * Complex.exp (-((a * x : ℝ) : ℂ))) :=
    ((Complex.continuous_ofReal.pow (r - 1)).div_const _).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg))
  refine Continuous.if_le hcont_pos continuous_const continuous_const continuous_id ?_
  intro x hx
  simp [← hx, zero_pow hr1]

/-- Exact Fourier inversion of `zP a t ^ (-r)` for `r ≥ 2`. -/
lemma fourier_pole_pos {a : ℝ} (ha : 0 < a) {r : ℕ} (hr : 2 ≤ r) (Δ : ℝ) :
    (1 / (Real.pi : ℂ)) * ∫ t : ℝ, Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
        zP a t ^ r =
      2 * causalKernel a r (-Δ) := by
  set f : ℝ → ℂ := causalKernel a r
  have hf_cont : Continuous f := continuous_causalKernel a hr
  have hf_int : Integrable f := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (r - 1) * Real.exp (-a * x)) (Set.Ioi 0) := by
      have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), ‖x ^ (r - 1) * Real.exp (-a * x)‖ ≤
          (((r - 1).factorial : ℝ) / (a / 2) ^ (r - 1)) * Real.exp (-(a / 2) * x) := by
        intro x hx
        have hx0 : 0 < x := mem_Ioi.mp hx
        have ha2 : 0 < a / 2 := half_pos ha
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le _) (Real.exp_pos _).le)]
        have hpow := Real.pow_div_factorial_le_exp (a / 2 * x) (mul_nonneg ha2.le hx0.le) (r - 1)
        have hpow' : x ^ (r - 1) ≤ ((r - 1).factorial : ℝ) / (a / 2) ^ (r - 1) * Real.exp (a / 2 * x) := by
          rw [mul_pow] at hpow
          have hfac : (0 : ℝ) < ((r - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hap : (0 : ℝ) < (a / 2) ^ (r - 1) := pow_pos ha2 _
          rw [div_le_iff₀ hfac] at hpow
          rw [div_mul_eq_mul_div, le_div_iff₀ hap]
          linarith
        calc x ^ (r - 1) * Real.exp (-a * x)
            ≤ (((r - 1).factorial : ℝ) / (a / 2) ^ (r - 1) * Real.exp (a / 2 * x)) * Real.exp (-a * x) :=
              mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
          _ = ((r - 1).factorial : ℝ) / (a / 2) ^ (r - 1) * Real.exp (-(a / 2) * x) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hdom_exp : IntegrableOn (fun x : ℝ => (((r - 1).factorial : ℝ) / (a / 2) ^ (r - 1)) * Real.exp (-(a / 2) * x))
          (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos ha)) 0).const_mul _
      refine Integrable.mono' hdom_exp
        ((continuous_pow (r - 1)).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ h1))
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_zero (μ := volume) (s := Set.Iic (0 : ℝ))).congr ?_
      have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iic]
      filter_upwards [hne] with x hx0 hle
      have hlt : ¬ (0 ≤ x) := not_le.mpr (lt_of_le_of_ne (mem_Iic.mp hle) hx0)
      simp [f, causalKernel, hlt]
    · refine Integrable.mono' (hdom.const_mul (1 / ((r - 1).factorial : ℝ)))
        hf_cont.aestronglyMeasurable.restrict ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hfx : f x = ((x : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * Complex.exp (-((a * x : ℝ) : ℂ)) :=
        ite_eq_left_iff.mpr fun h => absurd hx0.le h
      rw [hfx, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
        Complex.norm_natCast, Complex.norm_exp]
      have hre : (-((a * x : ℝ) : ℂ)).re = -a * x := by simp
      rw [hre]
      exact le_of_eq (by ring)
  have hf_four : ∀ ξ : ℝ, 𝓕 f ξ = 1 / zP a (2 * Real.pi * ξ) ^ r := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    have hint_all : Integrable (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x) := by
      have hcont : Continuous (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const)).mul hf_cont
      refine Integrable.mono' hf_int.norm hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn]
    have hzero : ∫ x in Set.Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iic]
      filter_upwards [hne] with x hx0 hle
      have hlt : ¬ (0 ≤ x) := not_le.mpr (lt_of_le_of_ne (mem_Iic.mp hle) hx0)
      simp [f, causalKernel, hlt]
    rw [hzero, zero_add]
    have hcongr : EqOn (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * f x)
        (fun x : ℝ => (1 / ((r - 1).factorial : ℂ)) *
          ((x : ℂ) ^ (r - 1) * Complex.exp (-zP a (2 * Real.pi * ξ) * (x : ℂ))))
        (Set.Ioi 0) := by
      intro x hx
      dsimp only
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hfx : f x = ((x : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * Complex.exp (-((a * x : ℝ) : ℂ)) :=
        ite_eq_left_iff.mpr fun h => absurd hx0.le h
      rw [hfx]
      rw [show Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) *
          (((x : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * Complex.exp (-((a * x : ℝ) : ℂ))) =
          (1 / ((r - 1).factorial : ℂ)) * ((x : ℂ) ^ (r - 1) *
            (Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * Complex.exp (-((a * x : ℝ) : ℂ)))) by ring]
      rw [← Complex.exp_add]
      congr 3; simp only [zP]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hre : 0 < (zP a (2 * Real.pi * ξ)).re := by simp [zP, ha]
    rw [integral_Ioi_pow_mul_exp_neg hre (r - 1)]
    have hfac : ((r - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hr_eq : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    rw [hr_eq]
    field_simp [hfac]
  have hf_four_int : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun ξ : ℝ => 1 / zP a (2 * Real.pi * ξ) ^ r from funext hf_four]
    have hreal : Integrable (fun ξ : ℝ => (a ^ (r - 2))⁻¹ * (1 / (a ^ 2 + (2 * Real.pi * ξ) ^ 2))) :=
      ((integrable_inv_sq_add_sq ha).comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)).const_mul _
    refine Integrable.mono' hreal ?_ (ae_of_all _ fun ξ => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact continuous_const.div (((continuous_zP a).comp (continuous_const.mul continuous_id)).pow r)
        (fun ξ => pow_ne_zero r (zP_ne_zero ha _))
    · rw [norm_div, norm_one, norm_pow]
      have hz_ge : a ≤ ‖zP a (2 * Real.pi * ξ)‖ := by
        rw [norm_zP]
        exact le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
      have hz_sq : ‖zP a (2 * Real.pi * ξ)‖ ^ 2 = a ^ 2 + (2 * Real.pi * ξ) ^ 2 := norm_zP_sq _ _
      have hr_split : r = (r - 2) + 2 := by omega
      have hpow_le : a ^ (r - 2) ≤ ‖zP a (2 * Real.pi * ξ)‖ ^ (r - 2) :=
        pow_le_pow_left₀ ha.le hz_ge (r - 2)
      have hden_pos : 0 < a ^ (r - 2) * (a ^ 2 + (2 * Real.pi * ξ) ^ 2) := by positivity
      have hden_pos' : 0 < ‖zP a (2 * Real.pi * ξ)‖ ^ (r - 2) * (a ^ 2 + (2 * Real.pi * ξ) ^ 2) :=
        mul_pos (pow_pos (norm_pos_iff.mpr (zP_ne_zero ha _)) _) (by positivity)
      calc 1 / ‖zP a (2 * Real.pi * ξ)‖ ^ r
          = (‖zP a (2 * Real.pi * ξ)‖ ^ (r - 2) * (a ^ 2 + (2 * Real.pi * ξ) ^ 2))⁻¹ := by
              conv_lhs => rw [hr_split, pow_add, hz_sq, one_div]
        _ ≤ (a ^ (r - 2) * (a ^ 2 + (2 * Real.pi * ξ) ^ 2))⁻¹ := by
              rw [inv_le_inv₀ hden_pos' hden_pos]
              exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = (a ^ (r - 2))⁻¹ * (1 / (a ^ 2 + (2 * Real.pi * ξ) ^ 2)) := by
              rw [mul_inv, one_div, mul_comm]
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hf_four_int) (-Δ)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [smul_eq_mul, hf_four] at hinv
  have hcomp := Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / zP a t ^ r)
    (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos))] at hcomp
  have h1 : ∫ ξ : ℝ, Complex.exp (((-2 * Real.pi * ξ * Δ : ℝ) : ℂ) * Complex.I) *
        (1 / zP a (2 * Real.pi * ξ) ^ r) =
      ∫ ξ : ℝ, Complex.exp (-(((2 * Real.pi * ξ) * Δ : ℝ) : ℂ) * Complex.I) /
        zP a (2 * Real.pi * ξ) ^ r := by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hexp : (((-2 * Real.pi * ξ * Δ : ℝ) : ℂ) * Complex.I) =
        -(((2 * Real.pi * ξ) * Δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, mul_one_div]
  rw [h1, hcomp] at hinv
  simp only [Complex.real_smul, Complex.ofReal_inv] at hinv
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoef : (1 / (Real.pi : ℂ)) = 2 * ((2 * (Real.pi : ℂ))⁻¹) := by field_simp [hpiC]
  calc (1 / (Real.pi : ℂ)) * ∫ t : ℝ, Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / zP a t ^ r
      = 2 * (((((2 * Real.pi : ℝ) : ℂ))⁻¹) *
          ∫ t : ℝ, Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / zP a t ^ r) := by
          rw [hcoef, mul_assoc]; push_cast; rfl
    _ = 2 * causalKernel a r (-Δ) := by rw [hinv]

lemma integral_comp_neg_complex (f : ℝ → ℂ) : ∫ t : ℝ, f (-t) = ∫ t : ℝ, f t := by
  have h := Measure.integral_comp_mul_left f (-1 : ℝ)
  simpa using h

/-- Exact Fourier inversion of `zM a t ^ (-s)` for `s ≥ 2`. -/
lemma fourier_pole_neg {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 2 ≤ s) (Δ : ℝ) :
    (1 / (Real.pi : ℂ)) * ∫ t : ℝ, Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
        zM a t ^ s =
      2 * causalKernel a s Δ := by
  have hneg := fourier_pole_pos ha hs (-Δ)
  rw [neg_neg] at hneg
  rw [← hneg]
  apply congr_arg ((1 / (Real.pi : ℂ)) * ·)
  rw [← integral_comp_neg_complex (fun t : ℝ => Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / zM a t ^ s)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have h1 : -(((-t) * Δ : ℝ) : ℂ) * Complex.I = -((t * (-Δ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : zM a (-t) = zP a t := by simp [zP, zM]
  rw [h1, h2]

/-! ## Section 4: Off-Zero Smoothness of Elementary Spectral Integrals `J` -/

/-- Basic spectral integral `J a n₁ n₂ Δ = (1/π) ∫ exp(-i t Δ) / ((a+it)^{n₁+1}(a-it)^{n₂+1}) dt`. -/
noncomputable def J (a : ℝ) (n₁ n₂ : ℕ) (Δ : ℝ) : ℂ :=
  (1 / (Real.pi : ℂ)) * ∫ t : ℝ,
    Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
      (zP a t ^ (n₁ + 1) * zM a t ^ (n₂ + 1))

lemma integrable_J_integrand {a : ℝ} (ha : 0 < a) (n₁ n₂ : ℕ) (Δ : ℝ) :
    Integrable (fun t : ℝ =>
      Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
        (zP a t ^ (n₁ + 1) * zM a t ^ (n₂ + 1))) := by
  have hdom : Integrable (fun t : ℝ => (a ^ (n₁ + n₂))⁻¹ * (1 / (a ^ 2 + t ^ 2))) :=
    (integrable_inv_sq_add_sq ha).const_mul _
  refine Integrable.mono' hdom ?_ (ae_of_all _ fun t => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const)).div
      (((continuous_zP a).pow _).mul ((continuous_zM a).pow _))
      (fun t => mul_ne_zero (pow_ne_zero _ (zP_ne_zero ha t)) (pow_ne_zero _ (zM_ne_zero ha t)))
  · rw [norm_div, norm_mul, norm_pow, norm_pow]
    have hexp : ‖Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show -((t * Δ : ℝ) : ℂ) * Complex.I = ((-(t * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp, norm_zP, norm_zM, ← pow_add]
    have hge : a ≤ Real.sqrt (a ^ 2 + t ^ 2) :=
      le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
    have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hsplit : n₁ + 1 + (n₂ + 1) = (n₁ + n₂) + 2 := by omega
    have hpow_le : a ^ (n₁ + n₂) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (n₁ + n₂) :=
      pow_le_pow_left₀ ha.le hge _
    calc 1 / Real.sqrt (a ^ 2 + t ^ 2) ^ (n₁ + 1 + (n₂ + 1))
        = (Real.sqrt (a ^ 2 + t ^ 2) ^ (n₁ + n₂) * (a ^ 2 + t ^ 2))⁻¹ := by
            conv_lhs => rw [hsplit, pow_add, hsq, one_div]
      _ ≤ (a ^ (n₁ + n₂) * (a ^ 2 + t ^ 2))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (a ^ (n₁ + n₂))⁻¹ * (1 / (a ^ 2 + t ^ 2)) := by
            rw [mul_inv, one_div, mul_comm]

lemma integrable_pole_pos {a : ℝ} (ha : 0 < a) {r : ℕ} (hr : 2 ≤ r) (Δ : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / zP a t ^ r) := by
  have hdom : Integrable (fun t : ℝ => (a ^ (r - 2))⁻¹ * (1 / (a ^ 2 + t ^ 2))) :=
    (integrable_inv_sq_add_sq ha).const_mul _
  refine Integrable.mono' hdom ?_ (ae_of_all _ fun t => ?_)
  · exact ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const)).div
      ((continuous_zP a).pow r) (fun t => pow_ne_zero _ (zP_ne_zero ha t))).aestronglyMeasurable
  · rw [norm_div, norm_pow, norm_zP]
    have hexp : ‖Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show -((t * Δ : ℝ) : ℂ) * Complex.I = ((-(t * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp]
    have hge : a ≤ Real.sqrt (a ^ 2 + t ^ 2) :=
      le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
    have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hsplit : r = (r - 2) + 2 := by omega
    have hpow_le : a ^ (r - 2) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (r - 2) :=
      pow_le_pow_left₀ ha.le hge _
    calc 1 / Real.sqrt (a ^ 2 + t ^ 2) ^ r
        = (Real.sqrt (a ^ 2 + t ^ 2) ^ (r - 2) * (a ^ 2 + t ^ 2))⁻¹ := by
            conv_lhs => rw [hsplit, pow_add, hsq, one_div]
      _ ≤ (a ^ (r - 2) * (a ^ 2 + t ^ 2))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (a ^ (r - 2))⁻¹ * (1 / (a ^ 2 + t ^ 2)) := by
            rw [mul_inv, one_div, mul_comm]

lemma integrable_pole_neg {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 2 ≤ s) (Δ : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / zM a t ^ s) := by
  have hdom : Integrable (fun t : ℝ => (a ^ (s - 2))⁻¹ * (1 / (a ^ 2 + t ^ 2))) :=
    (integrable_inv_sq_add_sq ha).const_mul _
  refine Integrable.mono' hdom ?_ (ae_of_all _ fun t => ?_)
  · exact ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const)).div
      ((continuous_zM a).pow s) (fun t => pow_ne_zero _ (zM_ne_zero ha t))).aestronglyMeasurable
  · rw [norm_div, norm_pow, norm_zM]
    have hexp : ‖Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      rw [show -((t * Δ : ℝ) : ℂ) * Complex.I = ((-(t * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp]
    have hge : a ≤ Real.sqrt (a ^ 2 + t ^ 2) :=
      le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
    have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hsplit : s = (s - 2) + 2 := by omega
    have hpow_le : a ^ (s - 2) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (s - 2) :=
      pow_le_pow_left₀ ha.le hge _
    calc 1 / Real.sqrt (a ^ 2 + t ^ 2) ^ s
        = (Real.sqrt (a ^ 2 + t ^ 2) ^ (s - 2) * (a ^ 2 + t ^ 2))⁻¹ := by
            conv_lhs => rw [hsplit, pow_add, hsq, one_div]
      _ ≤ (a ^ (s - 2) * (a ^ 2 + t ^ 2))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (a ^ (s - 2))⁻¹ * (1 / (a ^ 2 + t ^ 2)) := by
            rw [mul_inv, one_div, mul_comm]

lemma contDiff_cexp_real : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
  (Complex.contDiff_exp (n := (⊤ : ℕ∞))).restrict_scalars (𝕜' := ℂ) ℝ

lemma contDiffAt_causalKernel_of_ne_zero (a : ℝ) (r : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (causalKernel a r) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hlt
    have heq : causalKernel a r =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hmem] with y hy
      exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr (mem_Iio.mp hy))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq heq
  · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hgt
    have heq : causalKernel a r =ᶠ[𝓝 x] fun y : ℝ =>
        ((y : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * Complex.exp (-((a * y : ℝ) : ℂ)) := by
      filter_upwards [hmem] with y hy
      exact ite_eq_left_iff.mpr fun h => absurd (le_of_lt (mem_Ioi.mp hy)) h
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ =>
        ((y : ℂ) ^ (r - 1) / ((r - 1).factorial : ℂ)) * Complex.exp (-((a * y : ℝ) : ℂ))) := by
      have hof : ContDiff ℝ (⊤ : ℕ∞) Complex.ofRealCLM := Complex.ofRealCLM.contDiff
      have ha_mul : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => -((a * y : ℝ) : ℂ)) := by
        simpa using (hof.comp (contDiff_const.mul contDiff_id)).neg
      exact ((hof.pow (r - 1)).div_const _).mul (contDiff_cexp_real.comp ha_mul)
    exact h1.contDiffAt

/-- Symmetry `J a n₂ n₁ (-Δ) = J a n₁ n₂ Δ`. -/
lemma J_swap (a : ℝ) (n₁ n₂ : ℕ) (Δ : ℝ) : J a n₂ n₁ (-Δ) = J a n₁ n₂ Δ := by
  unfold J
  apply congr_arg ((1 / (Real.pi : ℂ)) * ·)
  rw [← integral_comp_neg_complex (fun t : ℝ =>
    Complex.exp (-((t * (-Δ) : ℝ) : ℂ) * Complex.I) / (zP a t ^ (n₂ + 1) * zM a t ^ (n₁ + 1)))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have h1 : -(((-t) * (-Δ) : ℝ) : ℂ) * Complex.I = -((t * Δ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : zP a (-t) = zM a t := by simp [zP, zM]; ring
  have h3 : zM a (-t) = zP a t := by simp [zP, zM]
  rw [h1, h2, h3, mul_comm (zM a t ^ _)]

/-- Pascal partial-fraction recurrence for `J`: every `J a n₁ n₂` is `C^∞` at every `Δ ≠ 0`. -/
lemma J_contDiffAt_of_ne_zero {a : ℝ} (ha : 0 < a) :
    ∀ k : ℕ, ∀ n₁ n₂ : ℕ, n₁ + n₂ = k → ∀ {Δ : ℝ}, Δ ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) (J a n₁ n₂) Δ := by
  intro k
  induction k with
  | zero =>
    intro n₁ n₂ hsum Δ hΔ
    have hn1 : n₁ = 0 := by omega
    have hn2 : n₂ = 0 := by omega
    subst hn1; subst hn2
    have hfun : J a 0 0 = fun x : ℝ => (1 / (a : ℂ)) * Complex.exp (-((a * |x| : ℝ) : ℂ)) := by
      ext x
      unfold J
      simp only [zero_add, pow_one, zP_mul_zM]
      have hcast : ∀ t : ℝ, ((a ^ 2 + t ^ 2 : ℝ) : ℂ) = (a : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
        intro t; push_cast; ring
      simp_rw [hcast]
      exact fourier_lorentzian ha x
    rw [hfun]
    rcases lt_or_gt_of_ne hΔ with hlt | hgt
    · have heq : (fun x : ℝ => (1 / (a : ℂ)) * Complex.exp (-((a * |x| : ℝ) : ℂ))) =ᶠ[𝓝 Δ]
          fun x : ℝ => (1 / (a : ℂ)) * Complex.exp (((a * x : ℝ) : ℂ)) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        rw [abs_of_neg (mem_Iio.mp hy)]
        congr 2; push_cast; ring
      refine ContDiffAt.congr_of_eventuallyEq ?_ heq
      have hof : ContDiff ℝ (⊤ : ℕ∞) Complex.ofRealCLM := Complex.ofRealCLM.contDiff
      exact (contDiff_const.mul (contDiff_cexp_real.comp
        (hof.comp (contDiff_const.mul contDiff_id)))).contDiffAt
    · have heq : (fun x : ℝ => (1 / (a : ℂ)) * Complex.exp (-((a * |x| : ℝ) : ℂ))) =ᶠ[𝓝 Δ]
          fun x : ℝ => (1 / (a : ℂ)) * Complex.exp (-((a * x : ℝ) : ℂ)) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        rw [abs_of_pos (mem_Ioi.mp hy)]
      refine ContDiffAt.congr_of_eventuallyEq ?_ heq
      have hof : ContDiff ℝ (⊤ : ℕ∞) Complex.ofRealCLM := Complex.ofRealCLM.contDiff
      exact (contDiff_const.mul (contDiff_cexp_real.comp
        (hof.comp (contDiff_const.mul contDiff_id)).neg)).contDiffAt
  | succ k ih =>
    intro n₁ n₂ hsum Δ hΔ
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have h2a : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero haC
    cases n₁ with
    | zero =>
      cases n₂ with
      | zero => omega
      | succ m₂ =>
        have hstep : J a 0 (m₂ + 1) = fun x : ℝ =>
            (1 / (2 * (a : ℂ))) * (J a 0 m₂ x + 2 * causalKernel a (m₂ + 2) x) := by
          ext x
          rw [← fourier_pole_neg ha (by omega : 2 ≤ m₂ + 2) x]
          unfold J
          rw [← mul_add, ← mul_assoc, mul_comm (1 / (2 * (a : ℂ))), mul_assoc]
          congr 1
          rw [← integral_add (integrable_J_integrand ha 0 m₂ x)
            (integrable_pole_neg ha (by omega : 2 ≤ m₂ + 2) x), ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          dsimp only
          have hzP : zP a t ≠ 0 := zP_ne_zero ha t
          have hzM : zM a t ≠ 0 := zM_ne_zero ha t
          have hadd : zP a t + zM a t = 2 * (a : ℂ) := by simp [zP, zM]; ring
          have hpow : zM a t ^ (m₂ + 1 + 1) = zM a t ^ (m₂ + 1) * zM a t := pow_succ _ _
          have hne_pow : zM a t ^ (m₂ + 1) ≠ 0 := pow_ne_zero _ hzM
          have hm2 : m₂ + 2 = m₂ + 1 + 1 := by omega
          rw [hm2, zero_add, pow_one, hpow]
          field_simp [haC, h2a, hzP, hzM, hne_pow]
          rw [← hadd]; ring
        rw [hstep]
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (J a 0 m₂) Δ := ih 0 m₂ (by omega) hΔ
        have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => 2 * causalKernel a (m₂ + 2) x) Δ :=
          contDiffAt_const.mul (contDiffAt_causalKernel_of_ne_zero a (m₂ + 2) hΔ)
        exact contDiffAt_const.mul (h1.add h2)
    | succ m₁ =>
      cases n₂ with
      | zero =>
        have hstep : J a (m₁ + 1) 0 = fun x : ℝ =>
            (1 / (2 * (a : ℂ))) * (J a m₁ 0 x + 2 * causalKernel a (m₁ + 2) (-x)) := by
          ext x
          rw [← fourier_pole_pos ha (by omega : 2 ≤ m₁ + 2) x]
          unfold J
          rw [← mul_add, ← mul_assoc, mul_comm (1 / (2 * (a : ℂ))), mul_assoc]
          congr 1
          rw [← integral_add (integrable_J_integrand ha m₁ 0 x)
            (integrable_pole_pos ha (by omega : 2 ≤ m₁ + 2) x), ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          dsimp only
          have hzP : zP a t ≠ 0 := zP_ne_zero ha t
          have hzM : zM a t ≠ 0 := zM_ne_zero ha t
          have hadd : zP a t + zM a t = 2 * (a : ℂ) := by simp [zP, zM]; ring
          have hpow : zP a t ^ (m₁ + 1 + 1) = zP a t ^ (m₁ + 1) * zP a t := pow_succ _ _
          have hne_pow : zP a t ^ (m₁ + 1) ≠ 0 := pow_ne_zero _ hzP
          have hm1 : m₁ + 2 = m₁ + 1 + 1 := by omega
          rw [hm1, zero_add, pow_one, hpow]
          field_simp [haC, h2a, hzP, hzM, hne_pow]
          rw [← hadd]
        rw [hstep]
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (J a m₁ 0) Δ := ih m₁ 0 (by omega) hΔ
        have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => 2 * causalKernel a (m₁ + 2) (-x)) Δ :=
          contDiffAt_const.mul ((contDiffAt_causalKernel_of_ne_zero a (m₁ + 2) (neg_ne_zero.mpr hΔ)).comp Δ contDiffAt_id.neg)
        exact contDiffAt_const.mul (h1.add h2)
      | succ m₂ =>
        have hstep : J a (m₁ + 1) (m₂ + 1) = fun x : ℝ =>
            (1 / (2 * (a : ℂ))) * (J a (m₁ + 1) m₂ x + J a m₁ (m₂ + 1) x) := by
          ext x
          unfold J
          rw [← mul_add, ← mul_assoc, mul_comm (1 / (2 * (a : ℂ))), mul_assoc]
          congr 1
          rw [← integral_add
            (integrable_J_integrand ha (m₁ + 1) m₂ x)
            (integrable_J_integrand ha m₁ (m₂ + 1) x), ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          dsimp only
          have hzP : zP a t ≠ 0 := zP_ne_zero ha t
          have hzM : zM a t ≠ 0 := zM_ne_zero ha t
          have hadd : zP a t + zM a t = 2 * (a : ℂ) := by simp [zP, zM]; ring
          have hp1 : zP a t ^ (m₁ + 1 + 1) = zP a t ^ (m₁ + 1) * zP a t := pow_succ _ _
          have hp2 : zM a t ^ (m₂ + 1 + 1) = zM a t ^ (m₂ + 1) * zM a t := pow_succ _ _
          have hne1 : zP a t ^ (m₁ + 1) ≠ 0 := pow_ne_zero _ hzP
          have hne2 : zM a t ^ (m₂ + 1) ≠ 0 := pow_ne_zero _ hzM
          rw [hp1, hp2]
          field_simp [haC, h2a, hzP, hzM, hne1, hne2]
          rw [← hadd]; ring
        rw [hstep]
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (J a (m₁ + 1) m₂) Δ := ih (m₁ + 1) m₂ (by omega) hΔ
        have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (J a m₁ (m₂ + 1)) Δ := ih m₁ (m₂ + 1) (by omega) hΔ
        exact contDiffAt_const.mul (h1.add h2)

/-! ## Section 5: Smoothness of the Finite Remainder Integral via `HasPolyDerivBound` -/

lemma cont_finset_sum {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (S : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuous_const (y := (0 : E)))
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x => ∑ i ∈ insert a S, f i x) = fun x => f a x + ∑ i ∈ S, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

lemma iteratedDeriv_const_succ (c : ℂ) (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (fun _ : ℝ => c) x = 0 := by
  rw [iteratedDeriv_const]; simp

lemma contDiff_top_diff_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k f) :=
  hf.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)

lemma integrable_inv_one_add_abs_sq :
    Integrable (fun t : ℝ => (1 : ℝ) / (1 + |t|) ^ 2) := by
  refine Integrable.mono' integrable_inv_one_add_sq ?_ (ae_of_all _ fun t => ?_)
  · exact (continuous_const.div ((continuous_const.add continuous_abs).pow 2)
      (fun t => pow_ne_zero 2 (show (1 : ℝ) + |t| ≠ 0 by linarith [abs_nonneg t]))).aestronglyMeasurable
  · have hpos1 : (0 : ℝ) < 1 + |t| := by linarith [abs_nonneg t]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div,
      inv_le_inv₀ (pow_pos hpos1 2) (by positivity)]
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [abs_nonneg t]

lemma iteratedDeriv_add_of_contDiff {f g : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ k : ℕ, ∀ x : ℝ, iteratedDeriv k (fun s => f s + g s) x =
      iteratedDeriv k f x + iteratedDeriv k g x := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s => f s + g s) = fun s => iteratedDeriv k f s + iteratedDeriv k g s :=
      funext ih
    rw [hfun]
    have hdf : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      contDiff_top_diff_iteratedDeriv hf k x
    have hdg : DifferentiableAt ℝ (iteratedDeriv k g) x :=
      contDiff_top_diff_iteratedDeriv hg k x
    exact deriv_add hdf hdg

lemma iteratedDeriv_mul_of_contDiff {f g : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ k : ℕ, ∀ x : ℝ, iteratedDeriv k (fun s => f s * g s) x =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f x * iteratedDeriv (k - j) g x := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s => f s * g s) =
        fun s => ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f s * iteratedDeriv (k - j) g s :=
      funext ih
    rw [hfun]
    have hdiff_term : ∀ j ∈ Finset.range (k + 1),
        HasDerivAt (fun s => ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f s * iteratedDeriv (k - j) g s)
          (((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x +
           ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f x * iteratedDeriv (k - j + 1) g x) x := by
      intro j _
      have hdf : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact (contDiff_top_diff_iteratedDeriv hf j x).hasDerivAt
      have hdg : HasDerivAt (iteratedDeriv (k - j) g) (iteratedDeriv (k - j + 1) g x) x := by
        rw [iteratedDeriv_succ]
        exact (contDiff_top_diff_iteratedDeriv hg (k - j) x).hasDerivAt
      have h1 := (hdf.const_mul ((Nat.choose k j : ℕ) : ℂ)).mul hdg
      convert h1 using 1
    have hsum_deriv : HasDerivAt
        (fun s => ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f s * iteratedDeriv (k - j) g s)
        (∑ j ∈ Finset.range (k + 1),
          (((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x +
           ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f x * iteratedDeriv (k - j + 1) g x)) x := by
      have hsum_eq : (∑ i ∈ Finset.range (k + 1),
            fun s => ((Nat.choose k i : ℕ) : ℂ) * iteratedDeriv i f s * iteratedDeriv (k - i) g s) =
          fun s => ∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f s * iteratedDeriv (k - j) g s := by
        ext s; simp [Finset.sum_apply]
      rw [← hsum_eq]
      exact HasDerivAt.sum hdiff_term
    rw [hsum_deriv.deriv, Finset.sum_add_distrib]
    -- Pascal identity shift
    have hshift :
        (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x) +
        (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f x * iteratedDeriv (k - j + 1) g x) =
        ∑ j ∈ Finset.range (k + 2),
          ((Nat.choose (k + 1) j : ℕ) : ℂ) * iteratedDeriv j f x * iteratedDeriv (k + 1 - j) g x := by
      rw [Finset.sum_range_succ' _ (k + 1)]
      have hA : ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x =
          (∑ j ∈ Finset.range k,
            ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x) +
          iteratedDeriv (k + 1) f x * iteratedDeriv 0 g x := by
        rw [Finset.sum_range_succ]; simp
      have hB : ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j f x * iteratedDeriv (k - j + 1) g x =
          (∑ j ∈ Finset.range k,
            ((Nat.choose k (j + 1) : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x) +
          iteratedDeriv 0 f x * iteratedDeriv (k + 1) g x := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have heq : k - (j + 1) + 1 = k - j := by omega
        rw [heq]
      rw [hA, hB]
      have hRHS : ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose (k + 1) (j + 1) : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k + 1 - (j + 1)) g x =
          (∑ j ∈ Finset.range k,
            ((Nat.choose (k + 1) (j + 1) : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x) +
          iteratedDeriv (k + 1) f x * iteratedDeriv 0 g x := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.add_sub_add_right]
      rw [hRHS]
      have hcomb : (∑ j ∈ Finset.range k,
            ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x) +
          (∑ j ∈ Finset.range k,
            ((Nat.choose k (j + 1) : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x) =
          ∑ j ∈ Finset.range k,
            ((Nat.choose (k + 1) (j + 1) : ℕ) : ℂ) * iteratedDeriv (j + 1) f x * iteratedDeriv (k - j) g x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ]
        push_cast; ring
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      linear_combination hcomb
    exact hshift

/-- Uniform polynomial growth-in-`t` derivative bounds of decay order `d`:
    `‖∂_s^k F(s, t)‖ ≤ C_k (1 + |t|)^k / (1 + |t|)^d`. -/
def HasPolyDerivBound (F : ℝ → ℝ → ℂ) (d : ℕ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun s => F s t)) ∧
  (∀ k : ℕ, Continuous (fun p : ℝ × ℝ => iteratedDeriv k (fun s => F s p.2) p.1)) ∧
  (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
    ‖iteratedDeriv k (fun u => F u t) s‖ ≤ C * (1 + |t|) ^ k / (1 + |t|) ^ d)

lemma HasPolyDerivBound.weaken {F : ℝ → ℝ → ℂ} {d d' : ℕ}
    (hF : HasPolyDerivBound F d) (hd : d' ≤ d) : HasPolyDerivBound F d' := by
  refine ⟨hF.1, hF.2.1, fun k => ?_⟩
  rcases hF.2.2 k with ⟨C, hC, hb⟩
  refine ⟨C, hC, fun s t => (hb s t).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hpow : (1 + |t|) ^ d' ≤ (1 + |t|) ^ d := pow_le_pow_right₀ h1 hd
  exact div_le_div_of_nonneg_left (mul_nonneg hC (pow_nonneg (by positivity) k)) (by positivity) hpow

lemma HasPolyDerivBound.zero (d : ℕ) : HasPolyDerivBound (fun _ _ => (0 : ℂ)) d := by
  refine ⟨fun _ => contDiff_const, fun k => ?_, fun k => ⟨0, le_rfl, fun s t => ?_⟩⟩
  · have : (fun p : ℝ × ℝ => iteratedDeriv k (fun _ : ℝ => (0 : ℂ)) p.1) = fun _ => 0 := by
      ext p; simp
    rw [this]; exact continuous_const
  · simp

lemma HasPolyDerivBound.one : HasPolyDerivBound (fun _ _ => (1 : ℂ)) 0 := by
  refine ⟨fun _ => contDiff_const, fun k => ?_, fun k => ⟨1, zero_le_one, fun s t => ?_⟩⟩
  · cases k with
    | zero => simpa using (continuous_const (y := (1 : ℂ)))
    | succ k =>
      have : (fun p : ℝ × ℝ => iteratedDeriv (k + 1) (fun _ : ℝ => (1 : ℂ)) p.1) = fun _ => 0 := by
        ext p; exact iteratedDeriv_const_succ 1 k p.1
      rw [this]; exact continuous_const
  · cases k with
    | zero => simp
    | succ k =>
      rw [iteratedDeriv_const_succ, norm_zero]
      positivity

lemma HasPolyDerivBound.add {F G : ℝ → ℝ → ℂ} {d : ℕ}
    (hF : HasPolyDerivBound F d) (hG : HasPolyDerivBound G d) :
    HasPolyDerivBound (fun s t => F s t + G s t) d := by
  refine ⟨fun t => (hF.1 t).add (hG.1 t), fun k => ?_, fun k => ?_⟩
  · have heq : (fun p : ℝ × ℝ => iteratedDeriv k (fun s => F s p.2 + G s p.2) p.1) =
        fun p : ℝ × ℝ => iteratedDeriv k (fun s => F s p.2) p.1 + iteratedDeriv k (fun s => G s p.2) p.1 := by
      ext p; exact iteratedDeriv_add_of_contDiff (hF.1 p.2) (hG.1 p.2) k p.1
    rw [heq]; exact (hF.2.1 k).add (hG.2.1 k)
  · rcases hF.2.2 k with ⟨C₁, hC₁, hb₁⟩
    rcases hG.2.2 k with ⟨C₂, hC₂, hb₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun s t => ?_⟩
    rw [iteratedDeriv_add_of_contDiff (hF.1 t) (hG.1 t) k s]
    calc ‖iteratedDeriv k (fun u => F u t) s + iteratedDeriv k (fun u => G u t) s‖
        ≤ ‖iteratedDeriv k (fun u => F u t) s‖ + ‖iteratedDeriv k (fun u => G u t) s‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + |t|) ^ k / (1 + |t|) ^ d + C₂ * (1 + |t|) ^ k / (1 + |t|) ^ d := add_le_add (hb₁ s t) (hb₂ s t)
      _ = (C₁ + C₂) * (1 + |t|) ^ k / (1 + |t|) ^ d := by ring

lemma HasPolyDerivBound.sum {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ → ℂ} {d : ℕ}
    (hF : ∀ i ∈ S, HasPolyDerivBound (F i) d) :
    HasPolyDerivBound (fun s t => ∑ i ∈ S, F i s t) d := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasPolyDerivBound.zero d
  | @insert a S ha ih =>
    have h1 := hF a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hsum := h1.add h2
    have heq : (fun s t => ∑ i ∈ insert a S, F i s t) = fun s t => F a s t + ∑ i ∈ S, F i s t := by
      ext s t; exact Finset.sum_insert ha
    rw [heq]
    exact hsum

lemma HasPolyDerivBound.mul {F G : ℝ → ℝ → ℂ} {d₁ d₂ : ℕ}
    (hF : HasPolyDerivBound F d₁) (hG : HasPolyDerivBound G d₂) :
    HasPolyDerivBound (fun s t => F s t * G s t) (d₁ + d₂) := by
  refine ⟨fun t => (hF.1 t).mul (hG.1 t), fun k => ?_, fun k => ?_⟩
  · have heq : (fun p : ℝ × ℝ => iteratedDeriv k (fun s => F s p.2 * G s p.2) p.1) =
        fun p : ℝ × ℝ => ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j (fun s => F s p.2) p.1 *
            iteratedDeriv (k - j) (fun s => G s p.2) p.1 := by
      ext p; exact iteratedDeriv_mul_of_contDiff (hF.1 p.2) (hG.1 p.2) k p.1
    rw [heq]
    exact cont_finset_sum _ fun j _ => (continuous_const.mul (hF.2.1 j)).mul (hG.2.1 (k - j))
  · choose CF hCF hbF using hF.2.2
    choose CG hCG hbG using hG.2.2
    refine ⟨∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * CF j * CG (k - j),
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCF j)) (hCG (k - j)), fun s t => ?_⟩
    rw [iteratedDeriv_mul_of_contDiff (hF.1 t) (hG.1 t) k s]
    calc ‖∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j (fun u => F u t) s *
              iteratedDeriv (k - j) (fun u => G u t) s‖
        ≤ ∑ j ∈ Finset.range (k + 1),
            ‖((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j (fun u => F u t) s *
              iteratedDeriv (k - j) (fun u => G u t) s‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ) * CF j * CG (k - j)) * (1 + |t|) ^ k / (1 + |t|) ^ (d₁ + d₂) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          have hmul := mul_le_mul (hbF j s t) (hbG (k - j) s t) (norm_nonneg _)
            (div_nonneg (mul_nonneg (hCF j) (pow_nonneg (by positivity) j)) (by positivity))
          have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose k j))
          refine hmul'.trans_eq ?_
          have hpowk : (1 + |t|) ^ j * (1 + |t|) ^ (k - j) = (1 + |t|) ^ k := by
            rw [← pow_add, Nat.add_sub_cancel' hjk]
          rw [pow_add]
          have hpos1 : (1 + |t|) ^ d₁ ≠ 0 := pow_ne_zero _ (by positivity)
          have hpos2 : (1 + |t|) ^ d₂ ≠ 0 := pow_ne_zero _ (by positivity)
          field_simp [hpos1, hpos2]
          rw [← hpowk]; ring
      _ = (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * CF j * CG (k - j)) *
            (1 + |t|) ^ k / (1 + |t|) ^ (d₁ + d₂) := by
          rw [← Finset.sum_div, ← Finset.sum_mul]

lemma HasPolyDerivBound.pow {F : ℝ → ℝ → ℂ} {d : ℕ}
    (hF : HasPolyDerivBound F d) (n : ℕ) :
    HasPolyDerivBound (fun s t => F s t ^ n) (n * d) := by
  induction n with
  | zero => simpa using HasPolyDerivBound.one
  | succ n ih =>
    have h := ih.mul hF
    have heq : (fun s t => F s t ^ (n + 1)) = fun s t => F s t ^ n * F s t := by
      ext s t; exact pow_succ (F s t) n
    have hd : (n + 1) * d = n * d + d := by ring
    rw [heq, hd]
    exact h

lemma HasPolyDerivBound.deriv_s {F : ℝ → ℝ → ℂ} {d : ℕ}
    (hF : HasPolyDerivBound F (d + 1)) :
    HasPolyDerivBound (fun s t => deriv (fun u => F u t) s) d := by
  refine ⟨fun t => ?_, fun k => ?_, fun k => ?_⟩
  · refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
    rw [← iteratedDeriv_succ']
    exact contDiff_top_diff_iteratedDeriv (hF.1 t) (m + 1)
  · have heq : (fun p : ℝ × ℝ => iteratedDeriv k (fun s => deriv (fun u => F u p.2) s) p.1) =
        fun p : ℝ × ℝ => iteratedDeriv (k + 1) (fun s => F s p.2) p.1 := by
      ext p; rw [← iteratedDeriv_succ']
    rw [heq]; exact hF.2.1 (k + 1)
  · rcases hF.2.2 (k + 1) with ⟨C, hC, hb⟩
    refine ⟨C, hC, fun s t => ?_⟩
    rw [← iteratedDeriv_succ']
    refine (hb s t).trans_eq ?_
    have hpos : (1 + |t| : ℝ) ≠ 0 := by positivity
    rw [pow_succ, pow_succ]
    field_simp [hpos]

lemma HasPolyDerivBound.const_mul_left {F : ℝ → ℝ → ℂ} {d : ℕ} (c : ℂ)
    (hF : HasPolyDerivBound F d) : HasPolyDerivBound (fun s t => c * F s t) d := by
  have hc : HasPolyDerivBound (fun _ _ => c) 0 := by
    refine ⟨fun _ => contDiff_const, fun k => ?_, fun k => ⟨‖c‖, norm_nonneg c, fun s t => ?_⟩⟩
    · cases k with
      | zero => simpa using (continuous_const (y := c))
      | succ k =>
        have : (fun p : ℝ × ℝ => iteratedDeriv (k + 1) (fun _ : ℝ => c) p.1) = fun _ => 0 := by
          ext p; exact iteratedDeriv_const_succ c k p.1
        rw [this]; exact continuous_const
    · cases k with
      | zero => simp
      | succ k => rw [iteratedDeriv_const_succ, norm_zero]; positivity
  simpa using hc.mul hF

/-- Parametric integral smoothness: if `F` has `HasPolyDerivBound F (N + 2)`, then
    `s ↦ ∫ t, F s t` is `C^N` on all of `ℝ`. -/
lemma contDiff_integral_of_hasPolyDerivBound :
    ∀ N : ℕ, ∀ {F : ℝ → ℝ → ℂ}, HasPolyDerivBound F (N + 2) →
      ContDiff ℝ (N : ℕ∞) (fun s => ∫ t : ℝ, F s t) := by
  intro N
  induction N with
  | zero =>
    intro F hF
    rw [Nat.cast_zero, WithTop.coe_zero, contDiff_zero]
    rcases hF.2.2 0 with ⟨C, hC, hb⟩
    refine MeasureTheory.continuous_of_dominated
      (bound := fun t : ℝ => C * (1 / (1 + |t|) ^ 2)) ?_ ?_
      (integrable_inv_one_add_abs_sq.const_mul C) ?_
    · intro s
      have h0 : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
        simpa only [iteratedDeriv_zero] using hF.2.1 0
      have hcont : Continuous (fun t : ℝ => F s t) :=
        h0.comp (continuous_const.prodMk continuous_id)
      exact hcont.aestronglyMeasurable
    · intro s
      refine ae_of_all _ fun t => ?_
      have h0 := hb s t
      simp only [iteratedDeriv_zero, pow_zero, mul_one, zero_add] at h0
      exact h0.trans_eq (by ring)
    · refine ae_of_all _ fun t => (hF.1 t).continuous
  | succ N ih =>
    intro F hF
    have hderiv_all : ∀ s₀ : ℝ, HasDerivAt (fun s => ∫ t : ℝ, F s t)
        (∫ t : ℝ, deriv (fun u => F u t) s₀) s₀ := by
      intro s₀
      rcases hF.2.2 0 with ⟨C₀, hC₀, hb₀⟩
      rcases hF.2.2 1 with ⟨C₁, hC₁, hb₁⟩
      have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume :=
        Filter.Eventually.of_forall fun s =>
          ((hF.2.1 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hF_int : Integrable (F s₀) volume := by
        refine Integrable.mono' (integrable_inv_one_add_abs_sq.const_mul C₀)
          ((hF.2.1 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun t => ?_)
        have hb := hb₀ s₀ t
        simp only [iteratedDeriv_zero, pow_zero, mul_one] at hb
        have hpow : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ (N + 1 + 2) :=
          pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg t)) (by omega)
        calc ‖F s₀ t‖ ≤ C₀ / (1 + |t|) ^ (N + 1 + 2) := hb
          _ ≤ C₀ / (1 + |t|) ^ 2 := div_le_div_of_nonneg_left hC₀ (by positivity) hpow
          _ = C₀ * (1 / (1 + |t|) ^ 2) := by ring
      have hF'_meas : AEStronglyMeasurable (fun t => deriv (fun u => F u t) s₀) volume := by
        have hcont : Continuous (fun t => iteratedDeriv 1 (fun u => F u t) s₀) :=
          (hF.2.1 1).comp (continuous_const.prodMk continuous_id)
        simpa [iteratedDeriv_one] using hcont.aestronglyMeasurable
      have hbound : ∀ᵐ t ∂volume, ∀ s ∈ (Set.univ : Set ℝ),
          ‖deriv (fun u => F u t) s‖ ≤ C₁ * (1 / (1 + |t|) ^ 2) := by
        refine ae_of_all _ fun t s _ => ?_
        have h1 := hb₁ s t
        simp only [iteratedDeriv_one, pow_one] at h1
        have hpos : (0 : ℝ) < 1 + |t| := by positivity
        have hpow : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ (N + 2) :=
          pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg t)) (by omega)
        have hsplit : (1 + |t|) ^ (N + 1 + 2) = (1 + |t|) * (1 + |t|) ^ (N + 2) := by
          rw [show N + 1 + 2 = (N + 2) + 1 by omega, pow_succ, mul_comm]
        calc ‖deriv (fun u => F u t) s‖
            ≤ C₁ * (1 + |t|) / (1 + |t|) ^ (N + 1 + 2) := h1
          _ = C₁ / (1 + |t|) ^ (N + 2) := by rw [hsplit]; field_simp [hpos.ne']
          _ ≤ C₁ / (1 + |t|) ^ 2 := div_le_div_of_nonneg_left hC₁ (by positivity) hpow
          _ = C₁ * (1 / (1 + |t|) ^ 2) := by ring
      have hdiff : ∀ᵐ t ∂volume, ∀ s ∈ (Set.univ : Set ℝ),
          HasDerivAt (fun u => F u t) (deriv (fun u => F u t) s) s :=
        ae_of_all _ fun t s _ => ((hF.1 t).differentiable (by simp)) s |>.hasDerivAt
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := fun s t => deriv (fun u => F u t) s) (s := Set.univ) Filter.univ_mem
        hF_meas hF_int hF'_meas hbound (integrable_inv_one_add_abs_sq.const_mul C₁) hdiff).2
    have hdiff_g : Differentiable ℝ (fun s => ∫ t : ℝ, F s t) := fun s => (hderiv_all s).differentiableAt
    have hderiv_eq : deriv (fun s => ∫ t : ℝ, F s t) = fun s => ∫ t : ℝ, deriv (fun u => F u t) s :=
      funext fun s => (hderiv_all s).deriv
    have hF' : HasPolyDerivBound (fun s t => deriv (fun u => F u t) s) (N + 2) := by
      have hF_d : HasPolyDerivBound F ((N + 2) + 1) := by
        convert hF using 1
      exact hF_d.deriv_s
    have hcd_deriv : ContDiff ℝ (N : ℕ∞) (deriv (fun s => ∫ t : ℝ, F s t)) := by
      rw [hderiv_eq]; exact ih hF'
    rw [show (((N + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((N : ℕ∞) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    exact ⟨hdiff_g, fun h => by simp at h, hcd_deriv⟩

/-! ### Building-block `HasPolyDerivBound` lemmas for Shaikhet's remainder -/

lemma norm_zP_ge_one_add_abs {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (min a 1 / Real.sqrt 2) * (1 + |t|) ≤ ‖zP a t‖ := by
  have hmin : 0 < min a 1 := lt_min ha zero_lt_one
  have h1 : (min a 1) ^ 2 * (1 + |t|) ^ 2 ≤ 2 * (a ^ 2 + t ^ 2) := by
    have hma : min a 1 ≤ a := min_le_left a 1
    have hm1 : min a 1 ≤ 1 := min_le_right a 1
    have ha2 : (min a 1) ^ 2 ≤ a ^ 2 := by nlinarith
    have h12 : (min a 1) ^ 2 ≤ 1 := by nlinarith
    have hsq : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
      have : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (1 - |t|)]
    calc (min a 1) ^ 2 * (1 + |t|) ^ 2
        ≤ (min a 1) ^ 2 * (2 * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 2 * ((min a 1) ^ 2 * 1 + (min a 1) ^ 2 * t ^ 2) := by ring
      _ ≤ 2 * (a ^ 2 + 1 * t ^ 2) := by nlinarith [sq_nonneg t]
      _ = 2 * (a ^ 2 + t ^ 2) := by ring
  rw [norm_zP]
  have hsq_le : ((min a 1 / Real.sqrt 2) * (1 + |t|)) ^ 2 ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact le_of_sq_le_sq hsq_le (Real.sqrt_nonneg _)

lemma hasPolyDerivBound_inv_zP {a : ℝ} (ha : 0 < a) :
    HasPolyDerivBound (fun _ t => (zP a t)⁻¹) 1 := by
  refine ⟨fun _ => contDiff_const, fun k => ?_, fun k => ?_⟩
  · cases k with
    | zero =>
      simp only [iteratedDeriv_zero]
      have hcont : Continuous (fun t : ℝ => (zP a t)⁻¹) :=
        (continuous_zP a).inv₀ (fun t => zP_ne_zero ha t)
      exact hcont.comp continuous_snd
    | succ k =>
      have : (fun p : ℝ × ℝ => iteratedDeriv (k + 1) (fun _ : ℝ => (zP a p.2)⁻¹) p.1) = fun _ => 0 := by
        ext p; exact iteratedDeriv_const_succ _ k p.1
      rw [this]; exact continuous_const
  · cases k with
    | zero =>
      refine ⟨Real.sqrt 2 / min a 1, by positivity, fun s t => ?_⟩
      simp only [iteratedDeriv_zero, pow_zero, mul_one, pow_one, norm_inv]
      have hge := norm_zP_ge_one_add_abs ha t
      have hmin : 0 < min a 1 := lt_min ha zero_lt_one
      have hpos1 : 0 < (min a 1 / Real.sqrt 2) * (1 + |t|) := by positivity
      have hinv := inv_anti₀ hpos1 hge
      refine hinv.trans_eq ?_
      field_simp [hmin.ne', (Real.sqrt_pos.mpr two_pos).ne']
    | succ k =>
      refine ⟨0, le_rfl, fun s t => ?_⟩
      rw [iteratedDeriv_const_succ, norm_zero]; positivity

lemma hasPolyDerivBound_inv_zM {a : ℝ} (ha : 0 < a) :
    HasPolyDerivBound (fun _ t => (zM a t)⁻¹) 1 := by
  refine ⟨fun _ => contDiff_const, fun k => ?_, fun k => ?_⟩
  · cases k with
    | zero =>
      simp only [iteratedDeriv_zero]
      have hcont : Continuous (fun t : ℝ => (zM a t)⁻¹) :=
        (continuous_zM a).inv₀ (fun t => zM_ne_zero ha t)
      exact hcont.comp continuous_snd
    | succ k =>
      have : (fun p : ℝ × ℝ => iteratedDeriv (k + 1) (fun _ : ℝ => (zM a p.2)⁻¹) p.1) = fun _ => 0 := by
        ext p; exact iteratedDeriv_const_succ _ k p.1
      rw [this]; exact continuous_const
  · cases k with
    | zero =>
      refine ⟨Real.sqrt 2 / min a 1, by positivity, fun s t => ?_⟩
      simp only [iteratedDeriv_zero, pow_zero, mul_one, pow_one, norm_inv]
      have hge : (min a 1 / Real.sqrt 2) * (1 + |t|) ≤ ‖zM a t‖ := by
        rw [norm_zM, ← norm_zP]; exact norm_zP_ge_one_add_abs ha t
      have hmin : 0 < min a 1 := lt_min ha zero_lt_one
      have hpos1 : 0 < (min a 1 / Real.sqrt 2) * (1 + |t|) := by positivity
      have hinv := inv_anti₀ hpos1 hge
      refine hinv.trans_eq ?_
      field_simp [hmin.ne', (Real.sqrt_pos.mpr two_pos).ne']
    | succ k =>
      refine ⟨0, le_rfl, fun s t => ?_⟩
      rw [iteratedDeriv_const_succ, norm_zero]; positivity

lemma iteratedDeriv_exp_mul_const (c : ℂ) :
    ∀ k : ℕ, ∀ s : ℝ, iteratedDeriv k (fun u : ℝ => Complex.exp (c * (u : ℂ))) s =
      c ^ k * Complex.exp (c * (s : ℂ)) := by
  intro k
  induction k with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun u : ℝ => Complex.exp (c * (u : ℂ))) =
      fun u : ℝ => c ^ k * Complex.exp (c * (u : ℂ)) from funext ih]
    have h1 : HasDerivAt (fun z : ℂ => c * z) c (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).const_mul c
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ))) (Complex.exp (c * (s : ℂ)) * c) s :=
      h1.cexp.comp_ofReal
    rw [(h2.const_mul (c ^ k)).deriv, pow_succ]
    ring

lemma hasPolyDerivBound_exp_linear (c : ℝ) :
    HasPolyDerivBound (fun s t => Complex.exp (((c * s * t : ℝ) : ℂ) * Complex.I)) 0 := by
  have hrewrite : ∀ s t : ℝ, Complex.exp (((c * s * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((c * t : ℝ) : ℂ) * Complex.I) * (s : ℂ)) := fun s t => by
    congr 1; push_cast; ring
  have hcd : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Complex.exp (((c * s * t : ℝ) : ℂ) * Complex.I)) := by
    intro t
    have hof : ContDiff ℝ (⊤ : ℕ∞) Complex.ofRealCLM := Complex.ofRealCLM.contDiff
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ((c * s * t : ℝ) : ℂ) * Complex.I) :=
      (hof.comp ((contDiff_const.mul contDiff_id).mul contDiff_const)).mul contDiff_const
    exact contDiff_cexp_real.comp hlin
  refine ⟨hcd, fun k => ?_, fun k => ⟨|c| ^ k, pow_nonneg (abs_nonneg c) k, fun s t => ?_⟩⟩
  · have heq : (fun p : ℝ × ℝ => iteratedDeriv k (fun s => Complex.exp (((c * s * p.2 : ℝ) : ℂ) * Complex.I)) p.1) =
        fun p : ℝ × ℝ => ((((c * p.2 : ℝ) : ℂ) * Complex.I) ^ k) *
          Complex.exp (((c * p.1 * p.2 : ℝ) : ℂ) * Complex.I) := by
      ext p
      simp_rw [hrewrite]
      exact iteratedDeriv_exp_mul_const (((c * p.2 : ℝ) : ℂ) * Complex.I) k p.1
    rw [heq]
    refine (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul continuous_const).pow k).mul ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul continuous_snd)).mul continuous_const)
  · simp_rw [hrewrite]
    rw [iteratedDeriv_exp_mul_const, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one,
      show (((c * t : ℝ) : ℂ) * Complex.I) * (s : ℂ) = ((c * t * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_mul, mul_pow, pow_zero, div_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) (by linarith) k) (pow_nonneg (abs_nonneg c) k)

lemma hasPolyDerivBound_wP_var {m : ℕ} (B τ : Fin m → ℝ) (hm : 0 < m) :
    HasPolyDerivBound (fun s t => wP B (Function.update τ ⟨0, hm⟩ s) t) 0 := by
  unfold wP
  refine HasPolyDerivBound.sum Finset.univ fun i _ => ?_
  by_cases hi : i = ⟨0, hm⟩
  · subst hi
    have hrew : (fun s t => (B ⟨0, hm⟩ : ℂ) *
        Complex.exp (-((Function.update τ ⟨0, hm⟩ s ⟨0, hm⟩ * t : ℝ) : ℂ) * Complex.I)) =
        fun s t => (B ⟨0, hm⟩ : ℂ) * Complex.exp ((((-1 : ℝ) * s * t : ℝ) : ℂ) * Complex.I) := by
      ext s t; simp [Function.update_self]
    rw [hrew]
    exact (hasPolyDerivBound_exp_linear (-1)).const_mul_left _
  · have hrew : (fun s t => (B i : ℂ) *
        Complex.exp (-((Function.update τ ⟨0, hm⟩ s i * t : ℝ) : ℂ) * Complex.I)) =
        fun _ t => (B i : ℂ) * Complex.exp (-((τ i * t : ℝ) : ℂ) * Complex.I) := by
      ext s t; simp [Function.update_of_ne hi]
    rw [hrew]
    refine ⟨fun _ => contDiff_const, fun k => ?_, fun k => ⟨|B i|, abs_nonneg _, fun s t => ?_⟩⟩
    · cases k with
      | zero =>
        simp only [iteratedDeriv_zero]
        have hcont : Continuous (fun t : ℝ => (B i : ℂ) * Complex.exp (-((τ i * t : ℝ) : ℂ) * Complex.I)) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul continuous_const))
        exact hcont.comp continuous_snd
      | succ k =>
        have : (fun p : ℝ × ℝ => iteratedDeriv (k + 1)
            (fun _ : ℝ => (B i : ℂ) * Complex.exp (-((τ i * p.2 : ℝ) : ℂ) * Complex.I)) p.1) = fun _ => 0 := by
          ext p; exact iteratedDeriv_const_succ _ k p.1
        rw [this]; exact continuous_const
    · cases k with
      | zero =>
        simp only [iteratedDeriv_zero, pow_zero, mul_one, div_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [show -((τ i * t : ℝ) : ℂ) * Complex.I = ((-(τ i * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      | succ k =>
        rw [iteratedDeriv_const_succ, norm_zero]; positivity

lemma hasPolyDerivBound_wM_var {m : ℕ} (B τ : Fin m → ℝ) (hm : 0 < m) :
    HasPolyDerivBound (fun s t => wM B (Function.update τ ⟨0, hm⟩ s) t) 0 := by
  unfold wM
  refine HasPolyDerivBound.sum Finset.univ fun i _ => ?_
  by_cases hi : i = ⟨0, hm⟩
  · subst hi
    have hrew : (fun s t => (B ⟨0, hm⟩ : ℂ) *
        Complex.exp (((Function.update τ ⟨0, hm⟩ s ⟨0, hm⟩ * t : ℝ) : ℂ) * Complex.I)) =
        fun s t => (B ⟨0, hm⟩ : ℂ) * Complex.exp ((((1 : ℝ) * s * t : ℝ) : ℂ) * Complex.I) := by
      ext s t; simp [Function.update_self]
    rw [hrew]
    exact (hasPolyDerivBound_exp_linear 1).const_mul_left _
  · have hrew : (fun s t => (B i : ℂ) *
        Complex.exp (((Function.update τ ⟨0, hm⟩ s i * t : ℝ) : ℂ) * Complex.I)) =
        fun _ t => (B i : ℂ) * Complex.exp (((τ i * t : ℝ) : ℂ) * Complex.I) := by
      ext s t; simp [Function.update_of_ne hi]
    rw [hrew]
    refine ⟨fun _ => contDiff_const, fun k => ?_, fun k => ⟨|B i|, abs_nonneg _, fun s t => ?_⟩⟩
    · cases k with
      | zero =>
        simp only [iteratedDeriv_zero]
        have hcont : Continuous (fun t : ℝ => (B i : ℂ) * Complex.exp (((τ i * t : ℝ) : ℂ) * Complex.I)) :=
          continuous_const.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
        exact hcont.comp continuous_snd
      | succ k =>
        have : (fun p : ℝ × ℝ => iteratedDeriv (k + 1)
            (fun _ : ℝ => (B i : ℂ) * Complex.exp (((τ i * p.2 : ℝ) : ℂ) * Complex.I)) p.1) = fun _ => 0 := by
          ext p; exact iteratedDeriv_const_succ _ k p.1
        rw [this]; exact continuous_const
    · cases k with
      | zero =>
        simp only [iteratedDeriv_zero, pow_zero, mul_one, div_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact le_rfl
      | succ k =>
        rw [iteratedDeriv_const_succ, norm_zero]; positivity

/-- General reciprocal `HasPolyDerivBound`: if `H(s, t) = (Z(t) - W(s, t))⁻¹` with
    `HasPolyDerivBound W 0` and uniform bound `‖H(s, t)‖ ≤ C₀ / (1 + |t|)`,
    then `HasPolyDerivBound H 1`. -/
lemma hasPolyDerivBound_inv_sub {Z : ℝ → ℂ} {W : ℝ → ℝ → ℂ}
    (hZcont : Continuous Z) (hW : HasPolyDerivBound W 0)
    (hne : ∀ s t : ℝ, Z t - W s t ≠ 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hbound0 : ∀ s t : ℝ, ‖(Z t - W s t)⁻¹‖ ≤ C₀ / (1 + |t|)) :
    HasPolyDerivBound (fun s t => (Z t - W s t)⁻¹) 1 := by
  set H : ℝ → ℝ → ℂ := fun s t => (Z t - W s t)⁻¹
  have hH_cd : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun s => H s t) := fun t =>
    (contDiff_const.sub (hW.1 t)).inv (fun s => hne s t)
  have hH_deriv : ∀ s t : ℝ, deriv (fun u => H u t) s = H s t * H s t * deriv (fun u => W u t) s := by
    intro s t
    have hdW : HasDerivAt (fun u => W u t) (deriv (fun u => W u t) s) s :=
      ((hW.1 t).differentiable (by simp)) s |>.hasDerivAt
    have hdSub : HasDerivAt (fun u => Z t - W u t) (-(deriv (fun u => W u t) s)) s := by
      have h := (hasDerivAt_const s (Z t)).sub hdW
      rwa [zero_sub] at h
    have hdInv : HasDerivAt (fun u => H u t) (-(-(deriv (fun u => W u t) s)) / (Z t - W s t) ^ 2) s :=
      hdSub.inv (hne s t)
    rw [hdInv.deriv]
    simp only [H]
    have h0 := hne s t
    field_simp [h0]
  -- Prove joint continuity AND norm bound simultaneously by strong induction on `k`!
  have hmain : ∀ k : ℕ,
      Continuous (fun p : ℝ × ℝ => iteratedDeriv k (fun s => H s p.2) p.1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
        ‖iteratedDeriv k (fun u => H u t) s‖ ≤ C * (1 + |t|) ^ k / (1 + |t|) ^ 1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero =>
        refine ⟨?_, C₀, hC₀, fun s t => ?_⟩
        · simp only [iteratedDeriv_zero]
          have hcontW : Continuous (fun p : ℝ × ℝ => W p.1 p.2) := by
            simpa only [iteratedDeriv_zero] using hW.2.1 0
          have hcontSub : Continuous (fun p : ℝ × ℝ => Z p.2 - W p.1 p.2) :=
            (hZcont.comp continuous_snd).sub hcontW
          exact hcontSub.inv₀ (fun p => hne p.1 p.2)
        · simp only [iteratedDeriv_zero, pow_zero, mul_one, pow_one]
          exact hbound0 s t
      | succ k =>
        -- iteratedDeriv (k+1) H = iteratedDeriv k (H * H * deriv W)
        have hstep : ∀ s t : ℝ, iteratedDeriv (k + 1) (fun u => H u t) s =
            iteratedDeriv k (fun u => (H u t * H u t) * deriv (fun v => W v t) u) s := by
          intro s t
          rw [iteratedDeriv_succ']
          congr 1; ext u; exact hH_deriv u t
        -- First expand `iteratedDeriv j (H * H)` for `j ≤ k` using `ih`
        have hHH : ∀ j : ℕ, j ≤ k →
            Continuous (fun p : ℝ × ℝ => iteratedDeriv j (fun s => H s p.2 * H s p.2) p.1) ∧
            ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
              ‖iteratedDeriv j (fun u => H u t * H u t) s‖ ≤ C * (1 + |t|) ^ j / (1 + |t|) ^ 2 := by
          intro j hjk
          have heq : ∀ s t : ℝ, iteratedDeriv j (fun u => H u t * H u t) s =
              ∑ r ∈ Finset.range (j + 1),
                ((Nat.choose j r : ℕ) : ℂ) * iteratedDeriv r (fun u => H u t) s *
                  iteratedDeriv (j - r) (fun u => H u t) s :=
            fun s t => iteratedDeriv_mul_of_contDiff (hH_cd t) (hH_cd t) j s
          constructor
          · simp_rw [heq]
            refine cont_finset_sum _ fun r hr => ?_
            have hrk : r < k + 1 := by
              have := Finset.mem_range.mp hr; omega
            have hsrk : j - r < k + 1 := by omega
            exact (continuous_const.mul (ih r hrk).1).mul (ih (j - r) hsrk).1
          · choose CH hCH hbH using fun (r : ℕ) (hr : r < k + 1) => (ih r hr).2
            refine ⟨∑ r ∈ Finset.range (j + 1),
              if hr : r < k + 1 then
                (Nat.choose j r : ℝ) * CH r hr * CH (j - r) (by omega)
              else 0,
              Finset.sum_nonneg fun r _ => by
                split_ifs with hr
                · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCH r hr)) (hCH (j - r) (by omega))
                · exact le_rfl,
              fun s t => ?_⟩
            rw [heq s t]
            calc ‖∑ r ∈ Finset.range (j + 1),
                    ((Nat.choose j r : ℕ) : ℂ) * iteratedDeriv r (fun u => H u t) s *
                      iteratedDeriv (j - r) (fun u => H u t) s‖
                ≤ ∑ r ∈ Finset.range (j + 1),
                    ‖((Nat.choose j r : ℕ) : ℂ) * iteratedDeriv r (fun u => H u t) s *
                      iteratedDeriv (j - r) (fun u => H u t) s‖ := norm_sum_le _ _
              _ ≤ ∑ r ∈ Finset.range (j + 1),
                    (if hr : r < k + 1 then (Nat.choose j r : ℝ) * CH r hr * CH (j - r) (by omega) else 0) *
                      (1 + |t|) ^ j / (1 + |t|) ^ 2 := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                  have hrk : r < k + 1 := by omega
                  split_ifs
                  rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc (Nat.choose j r : ℝ)]
                  have h1 := hbH r hrk s t
                  have h2 := hbH (j - r) (by omega) s t
                  have hmul := mul_le_mul h1 h2 (norm_nonneg _)
                    (div_nonneg (mul_nonneg (hCH r hrk) (pow_nonneg (by positivity) r)) (by positivity))
                  have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose j r))
                  refine hmul'.trans_eq ?_
                  have hpowj : (1 + |t|) ^ r * (1 + |t|) ^ (j - r) = (1 + |t|) ^ j := by
                    rw [← pow_add, Nat.add_sub_cancel' hrj]
                  have hpos : (1 + |t| : ℝ) ≠ 0 := by positivity
                  field_simp [hpos]
                  rw [← hpowj]; ring
              _ = (∑ r ∈ Finset.range (j + 1),
                    if hr : r < k + 1 then (Nat.choose j r : ℝ) * CH r hr * CH (j - r) (by omega) else 0) *
                    (1 + |t|) ^ j / (1 + |t|) ^ 2 := by
                  rw [← Finset.sum_div, ← Finset.sum_mul]
        -- Now expand `iteratedDeriv k ((H * H) * deriv W)`
        have hdW_cd : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun u => deriv (fun v => W v t) u) := fun t => by
          refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
          rw [← iteratedDeriv_succ']
          exact contDiff_top_diff_iteratedDeriv (hW.1 t) (m + 1)
        have hexp_k : ∀ s t : ℝ, iteratedDeriv (k + 1) (fun u => H u t) s =
            ∑ j ∈ Finset.range (k + 1),
              ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j (fun u => H u t * H u t) s *
                iteratedDeriv (k - j + 1) (fun u => W u t) s := by
          intro s t
          rw [hstep s t, iteratedDeriv_mul_of_contDiff ((hH_cd t).mul (hH_cd t)) (hdW_cd t) k s]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← iteratedDeriv_succ']
        constructor
        · simp_rw [hexp_k]
          refine cont_finset_sum _ fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (continuous_const.mul (hHH j hjk).1).mul (hW.2.1 (k - j + 1))
        · choose CHH hCHH hbHH using fun (j : ℕ) (hj : j ≤ k) => (hHH j hj).2
          choose CW hCW hbW using hW.2.2
          refine ⟨∑ j ∈ Finset.range (k + 1),
            if hj : j ≤ k then (Nat.choose k j : ℝ) * CHH j hj * CW (k - j + 1) else 0,
            Finset.sum_nonneg fun j _ => by
              split_ifs with hj
              · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCHH j hj)) (hCW (k - j + 1))
              · exact le_rfl,
            fun s t => ?_⟩
          rw [hexp_k s t]
          calc ‖∑ j ∈ Finset.range (k + 1),
                  ((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j (fun u => H u t * H u t) s *
                    iteratedDeriv (k - j + 1) (fun u => W u t) s‖
              ≤ ∑ j ∈ Finset.range (k + 1),
                  ‖((Nat.choose k j : ℕ) : ℂ) * iteratedDeriv j (fun u => H u t * H u t) s *
                    iteratedDeriv (k - j + 1) (fun u => W u t) s‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range (k + 1),
                  (if hj : j ≤ k then (Nat.choose k j : ℝ) * CHH j hj * CW (k - j + 1) else 0) *
                    (1 + |t|) ^ (k + 1) / (1 + |t|) ^ 1 := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                split_ifs
                rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc (Nat.choose k j : ℝ)]
                have h1 := hbHH j hjk s t
                have h2 := hbW (k - j + 1) s t
                simp only [pow_zero, div_one] at h2
                have hmul := mul_le_mul h1 h2 (norm_nonneg _)
                  (div_nonneg (mul_nonneg (hCHH j hjk) (pow_nonneg (by positivity) j)) (by positivity))
                have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose k j))
                have hpowk : (1 + |t|) ^ j * (1 + |t|) ^ (k - j + 1) = (1 + |t|) ^ (k + 1) := by
                  rw [← pow_add]; congr 1; omega
                have h1ge : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
                have hpos : (0 : ℝ) < 1 + |t| := by positivity
                calc (Nat.choose k j : ℝ) * (‖iteratedDeriv j (fun u => H u t * H u t) s‖ *
                        ‖iteratedDeriv (k - j + 1) (fun u => W u t) s‖)
                    ≤ (Nat.choose k j : ℝ) *
                        ((CHH j hjk * (1 + |t|) ^ j / (1 + |t|) ^ 2) *
                         (CW (k - j + 1) * (1 + |t|) ^ (k - j + 1))) := hmul'
                  _ = ((Nat.choose k j : ℝ) * CHH j hjk * CW (k - j + 1)) *
                        (1 + |t|) ^ (k + 1) / (1 + |t|) ^ 2 := by
                      have hp2 : (1 + |t|) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
                      field_simp [hp2]; rw [← hpowk]; ring
                  _ ≤ ((Nat.choose k j : ℝ) * CHH j hjk * CW (k - j + 1)) *
                        (1 + |t|) ^ (k + 1) / (1 + |t|) ^ 1 := by
                      have hnn : 0 ≤ ((Nat.choose k j : ℝ) * CHH j hjk * CW (k - j + 1)) * (1 + |t|) ^ (k + 1) :=
                        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCHH j hjk)) (hCW _)) (by positivity)
                      exact div_le_div_of_nonneg_left hnn (by positivity) (pow_le_pow_right₀ h1ge (by omega))
            _ = (∑ j ∈ Finset.range (k + 1),
                  if hj : j ≤ k then (Nat.choose k j : ℝ) * CHH j hj * CW (k - j + 1) else 0) *
                  (1 + |t|) ^ (k + 1) / (1 + |t|) ^ 1 := by
                rw [← Finset.sum_div, ← Finset.sum_mul]
  exact ⟨hH_cd, fun k => (hmain k).1, fun k => (hmain k).2⟩

lemma hasPolyDerivBound_inv_zP_sub_wP {m : ℕ} {a : ℝ} {B τ : Fin m → ℝ}
    (ha : 0 < a) (hB : ∑ i : Fin m, |B i| < a) (hm : 0 < m) :
    HasPolyDerivBound (fun s t => (zP a t - wP B (Function.update τ ⟨0, hm⟩ s) t)⁻¹) 1 := by
  set ρ : ℝ := (∑ i : Fin m, |B i|) / a
  have h1ρ : 0 < 1 - ρ := by rw [sub_pos, div_lt_one ha]; exact hB
  have hmin : 0 < min a 1 := lt_min ha zero_lt_one
  refine hasPolyDerivBound_inv_sub (continuous_zP a) (hasPolyDerivBound_wP_var B τ hm)
    (fun s t => zP_sub_wP_ne_zero ha hB t)
    (C₀ := Real.sqrt 2 / ((1 - ρ) * min a 1)) (by positivity) (fun s t => ?_)
  rw [norm_inv]
  have hge1 := norm_zP_sub_wP_ge (B := B) (τ := Function.update τ ⟨0, hm⟩ s) ha t
  have hge2 := norm_zP_ge_one_add_abs ha t
  have hge : ((1 - ρ) * (min a 1 / Real.sqrt 2)) * (1 + |t|) ≤ ‖zP a t - wP B (Function.update τ ⟨0, hm⟩ s) t‖ := by
    calc ((1 - ρ) * (min a 1 / Real.sqrt 2)) * (1 + |t|)
        = (1 - ρ) * ((min a 1 / Real.sqrt 2) * (1 + |t|)) := by ring
      _ ≤ (1 - ρ) * ‖zP a t‖ := mul_le_mul_of_nonneg_left hge2 h1ρ.le
      _ ≤ ‖zP a t - wP B (Function.update τ ⟨0, hm⟩ s) t‖ := hge1
  have hinv := inv_anti₀ (by positivity) hge
  refine hinv.trans_eq ?_
  field_simp [h1ρ.ne', hmin.ne', (Real.sqrt_pos.mpr two_pos).ne']

lemma hasPolyDerivBound_inv_zM_sub_wM {m : ℕ} {a : ℝ} {B τ : Fin m → ℝ}
    (ha : 0 < a) (hB : ∑ i : Fin m, |B i| < a) (hm : 0 < m) :
    HasPolyDerivBound (fun s t => (zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t)⁻¹) 1 := by
  set ρ : ℝ := (∑ i : Fin m, |B i|) / a
  have h1ρ : 0 < 1 - ρ := by rw [sub_pos, div_lt_one ha]; exact hB
  have hmin : 0 < min a 1 := lt_min ha zero_lt_one
  refine hasPolyDerivBound_inv_sub (continuous_zM a) (hasPolyDerivBound_wM_var B τ hm)
    (fun s t => zM_sub_wM_ne_zero ha hB t)
    (C₀ := Real.sqrt 2 / ((1 - ρ) * min a 1)) (by positivity) (fun s t => ?_)
  rw [norm_inv]
  have hge1 := norm_zM_sub_wM_ge (B := B) (τ := Function.update τ ⟨0, hm⟩ s) ha t
  have hge2 : (min a 1 / Real.sqrt 2) * (1 + |t|) ≤ ‖zM a t‖ := by
    rw [norm_zM, ← norm_zP]; exact norm_zP_ge_one_add_abs ha t
  have hge : ((1 - ρ) * (min a 1 / Real.sqrt 2)) * (1 + |t|) ≤ ‖zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t‖ := by
    calc ((1 - ρ) * (min a 1 / Real.sqrt 2)) * (1 + |t|)
        = (1 - ρ) * ((min a 1 / Real.sqrt 2) * (1 + |t|)) := by ring
      _ ≤ (1 - ρ) * ‖zM a t‖ := mul_le_mul_of_nonneg_left hge2 h1ρ.le
      _ ≤ ‖zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t‖ := hge1
  have hinv := inv_anti₀ (by positivity) hge
  refine hinv.trans_eq ?_
  field_simp [h1ρ.ne', hmin.ne', (Real.sqrt_pos.mpr two_pos).ne']

/-- Exact finite-truncation remainder integrand of order `N`. -/
noncomputable def remIntegrand {m : ℕ} (a : ℝ) (B τ : Fin m → ℝ) (hm : 0 < m) (N : ℕ) (s t : ℝ) : ℂ :=
  let τ' := Function.update τ ⟨0, hm⟩ s
  wP B τ' t ^ N / (zP a t ^ N * (zP a t - wP B τ' t) * (zM a t - wM B τ' t)) +
  ∑ n₁ ∈ Finset.range N,
    wP B τ' t ^ n₁ * wM B τ' t ^ (N - n₁) /
      (zP a t ^ (n₁ + 1) * zM a t ^ (N - n₁) * (zM a t - wM B τ' t))

lemma hasPolyDerivBound_remIntegrand {m : ℕ} {a : ℝ} {B τ : Fin m → ℝ}
    (ha : 0 < a) (hB : ∑ i : Fin m, |B i| < a) (hm : 0 < m) (N : ℕ) :
    HasPolyDerivBound (remIntegrand a B τ hm N) (N + 2) := by
  have hzP := hasPolyDerivBound_inv_zP ha
  have hzM := hasPolyDerivBound_inv_zM ha
  have hwP := hasPolyDerivBound_wP_var B τ hm
  have hwM := hasPolyDerivBound_wM_var B τ hm
  have hiP := hasPolyDerivBound_inv_zP_sub_wP (τ := τ) ha hB hm
  have hiM := hasPolyDerivBound_inv_zM_sub_wM (τ := τ) ha hB hm
  have hterm1 : HasPolyDerivBound
      (fun s t => wP B (Function.update τ ⟨0, hm⟩ s) t ^ N /
        (zP a t ^ N * (zP a t - wP B (Function.update τ ⟨0, hm⟩ s) t) *
         (zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t))) (N + 2) := by
    have hprod := (((hwP.pow N).mul (hzP.pow N)).mul hiP).mul hiM
    have heq : (fun s t => wP B (Function.update τ ⟨0, hm⟩ s) t ^ N /
        (zP a t ^ N * (zP a t - wP B (Function.update τ ⟨0, hm⟩ s) t) *
         (zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t))) =
        fun s t => wP B (Function.update τ ⟨0, hm⟩ s) t ^ N * (zP a t)⁻¹ ^ N *
          (zP a t - wP B (Function.update τ ⟨0, hm⟩ s) t)⁻¹ *
          (zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t)⁻¹ := by
      ext s t; rw [div_eq_mul_inv, mul_inv, mul_inv, inv_pow]; ring
    have hd : N + 2 = N * 0 + N * 1 + 1 + 1 := by ring
    rw [heq, hd]; exact hprod
  have hterm2 : HasPolyDerivBound
      (fun s t => ∑ n₁ ∈ Finset.range N,
        wP B (Function.update τ ⟨0, hm⟩ s) t ^ n₁ * wM B (Function.update τ ⟨0, hm⟩ s) t ^ (N - n₁) /
          (zP a t ^ (n₁ + 1) * zM a t ^ (N - n₁) *
           (zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t))) (N + 2) := by
    refine HasPolyDerivBound.sum (Finset.range N) fun n₁ hn₁ => ?_
    have hn1N : n₁ ≤ N := le_of_lt (Finset.mem_range.mp hn₁)
    have hprod := ((((hwP.pow n₁).mul (hwM.pow (N - n₁))).mul (hzP.pow (n₁ + 1))).mul
      (hzM.pow (N - n₁))).mul hiM
    have heq : (fun s t => wP B (Function.update τ ⟨0, hm⟩ s) t ^ n₁ *
          wM B (Function.update τ ⟨0, hm⟩ s) t ^ (N - n₁) /
          (zP a t ^ (n₁ + 1) * zM a t ^ (N - n₁) *
           (zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t))) =
        fun s t => wP B (Function.update τ ⟨0, hm⟩ s) t ^ n₁ *
          wM B (Function.update τ ⟨0, hm⟩ s) t ^ (N - n₁) *
          (zP a t)⁻¹ ^ (n₁ + 1) * (zM a t)⁻¹ ^ (N - n₁) *
          (zM a t - wM B (Function.update τ ⟨0, hm⟩ s) t)⁻¹ := by
      ext s t; rw [div_eq_mul_inv, mul_inv, mul_inv, inv_pow, inv_pow]; ring
    have hd : N + 2 = n₁ * 0 + (N - n₁) * 0 + (n₁ + 1) * 1 + (N - n₁) * 1 + 1 := by omega
    rw [heq, hd]; exact hprod
  exact hterm1.add hterm2

/-- The finite-truncation remainder integral of order `N` is `C^N` on all of `ℝ`. -/
lemma contDiff_remIntegral {m : ℕ} {a : ℝ} {B τ : Fin m → ℝ}
    (ha : 0 < a) (hB : ∑ i : Fin m, |B i| < a) (hm : 0 < m) (N : ℕ) :
    ContDiff ℝ (N : ℕ∞) (fun s => (1 / (Real.pi : ℂ)) * ∫ t : ℝ, remIntegrand a B τ hm N s t) :=
  contDiff_const.mul (contDiff_integral_of_hasPolyDerivBound N (hasPolyDerivBound_remIntegrand ha hB hm N))

/-! ## Section 6: Exact `(p + q + 1)`-st Derivative Jump of `J a q p` at `Δ = 0` -/

lemma integrable_pow_mul_J_integrand {a : ℝ} (ha : 0 < a) {q p r : ℕ} (hr : r ≤ q + p) (Δ : ℝ) :
    Integrable (fun t : ℝ =>
      (-(t : ℂ) * Complex.I) ^ r * Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
        (zP a t ^ (q + 1) * zM a t ^ (p + 1))) := by
  have hdom : Integrable (fun t : ℝ => (a ^ (q + p - r))⁻¹ * (1 / (a ^ 2 + t ^ 2))) :=
    (integrable_inv_sq_add_sq ha).const_mul _
  refine Integrable.mono' hdom ?_ (ae_of_all _ fun t => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine (((Complex.continuous_ofReal.neg.mul continuous_const).pow r).mul
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const))).div
      (((continuous_zP a).pow _).mul ((continuous_zM a).pow _))
      (fun t => mul_ne_zero (pow_ne_zero _ (zP_ne_zero ha t)) (pow_ne_zero _ (zM_ne_zero ha t)))
  · rw [norm_div, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one,
      show -((t * Δ : ℝ) : ℂ) * Complex.I = ((-(t * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_pow, norm_pow, norm_zP, norm_zM, ← pow_add]
    have hge_a : a ≤ Real.sqrt (a ^ 2 + t ^ 2) :=
      le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
    have hge_t : |t| ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hsplit : q + 1 + (p + 1) = r + (q + p - r) + 2 := by omega
    have hrt : |t| ^ r ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ r := pow_le_pow_left₀ (abs_nonneg t) hge_t r
    have hra : a ^ (q + p - r) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - r) := pow_le_pow_left₀ ha.le hge_a _
    have hpos_s : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    calc |t| ^ r / Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1))
        ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ r /
            (Real.sqrt (a ^ 2 + t ^ 2) ^ r * Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - r) * (a ^ 2 + t ^ 2)) := by
          rw [hsplit, pow_add, pow_add, hsq]
          exact div_le_div_of_nonneg_right hrt (by positivity)
      _ = (Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - r) * (a ^ 2 + t ^ 2))⁻¹ := by
          field_simp [hpos_s.ne', (show a ^ 2 + t ^ 2 ≠ 0 by positivity)]
      _ ≤ (a ^ (q + p - r) * (a ^ 2 + t ^ 2))⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_right hra (by positivity)
      _ = (a ^ (q + p - r))⁻¹ * (1 / (a ^ 2 + t ^ 2)) := by
          rw [mul_inv, one_div, mul_comm]

/-- Exact `r`-th derivative formula for `J a q p` for every `r ≤ q + p`. -/
lemma iteratedDeriv_J {a : ℝ} (ha : 0 < a) (q p : ℕ) :
    ∀ r : ℕ, r ≤ q + p → ∀ Δ : ℝ,
      iteratedDeriv r (J a q p) Δ =
        (1 / (Real.pi : ℂ)) * ∫ t : ℝ,
          (-(t : ℂ) * Complex.I) ^ r * Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
            (zP a t ^ (q + 1) * zM a t ^ (p + 1)) := by
  intro r
  induction r with
  | zero => intro _ Δ; simp [J]
  | succ r ih =>
    intro hr Δ
    rw [iteratedDeriv_succ]
    have hprev : iteratedDeriv r (J a q p) = fun x : ℝ =>
        (1 / (Real.pi : ℂ)) * ∫ t : ℝ,
          (-(t : ℂ) * Complex.I) ^ r * Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) /
            (zP a t ^ (q + 1) * zM a t ^ (p + 1)) :=
      funext (ih (by omega))
    rw [hprev]
    have hderiv_int : HasDerivAt
        (fun x : ℝ => ∫ t : ℝ,
          (-(t : ℂ) * Complex.I) ^ r * Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) /
            (zP a t ^ (q + 1) * zM a t ^ (p + 1)))
        (∫ t : ℝ,
          (-(t : ℂ) * Complex.I) ^ (r + 1) * Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
            (zP a t ^ (q + 1) * zM a t ^ (p + 1))) Δ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun x t => (-(t : ℂ) * Complex.I) ^ r * Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) /
          (zP a t ^ (q + 1) * zM a t ^ (p + 1)))
        (F' := fun x t => (-(t : ℂ) * Complex.I) ^ (r + 1) * Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) /
          (zP a t ^ (q + 1) * zM a t ^ (p + 1)))
        (s := Set.univ) Filter.univ_mem
        (Filter.Eventually.of_forall fun x => (integrable_pow_mul_J_integrand ha (by omega : r ≤ q + p) x).aestronglyMeasurable)
        (integrable_pow_mul_J_integrand ha (by omega : r ≤ q + p) Δ)
        (integrable_pow_mul_J_integrand ha hr Δ).aestronglyMeasurable
        (bound := fun t : ℝ => (a ^ (q + p - (r + 1)))⁻¹ * (1 / (a ^ 2 + t ^ 2)))
        ?_ ((integrable_inv_sq_add_sq ha).const_mul _) ?_).2
      · refine ae_of_all _ fun t x _ => ?_
        rw [norm_div, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one,
          show -((t * x : ℝ) : ℂ) * Complex.I = ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_pow, norm_pow, norm_zP, norm_zM, ← pow_add]
        have hge_a : a ≤ Real.sqrt (a ^ 2 + t ^ 2) :=
          le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
        have hge_t : |t| ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
        have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
        have hsplit : q + 1 + (p + 1) = (r + 1) + (q + p - (r + 1)) + 2 := by omega
        have hrt : |t| ^ (r + 1) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (r + 1) := pow_le_pow_left₀ (abs_nonneg t) hge_t _
        have hra : a ^ (q + p - (r + 1)) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - (r + 1)) :=
          pow_le_pow_left₀ ha.le hge_a _
        have hpos_s : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hden : Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1)) =
            Real.sqrt (a ^ 2 + t ^ 2) ^ (r + 1) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - (r + 1)) * (a ^ 2 + t ^ 2) := by
          rw [hsplit, pow_add, pow_add, hsq]
        calc |t| ^ (r + 1) / Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1))
            ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (r + 1) /
                (Real.sqrt (a ^ 2 + t ^ 2) ^ (r + 1) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - (r + 1)) * (a ^ 2 + t ^ 2)) := by
              rw [hden]
              exact div_le_div_of_nonneg_right hrt (by positivity)
          _ = (Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - (r + 1)) * (a ^ 2 + t ^ 2))⁻¹ := by
              field_simp [hpos_s.ne', (show a ^ 2 + t ^ 2 ≠ 0 by positivity)]
          _ ≤ (a ^ (q + p - (r + 1)) * (a ^ 2 + t ^ 2))⁻¹ := by
              rw [inv_le_inv₀ (by positivity) (by positivity)]
              exact mul_le_mul_of_nonneg_right hra (by positivity)
          _ = (a ^ (q + p - (r + 1)))⁻¹ * (1 / (a ^ 2 + t ^ 2)) := by
              rw [mul_inv, one_div, mul_comm]
      · refine ae_of_all _ fun t x _ => ?_
        have hlin : HasDerivAt (fun z : ℂ => (-(t : ℂ) * Complex.I) * z) (-(t : ℂ) * Complex.I) (x : ℂ) := by
          simpa using (hasDerivAt_id (x : ℂ)).const_mul (-(t : ℂ) * Complex.I)
        have hexp : HasDerivAt (fun u : ℝ => Complex.exp (-((t * u : ℝ) : ℂ) * Complex.I))
            (Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) * (-(t : ℂ) * Complex.I)) x := by
          have h := hlin.cexp.comp_ofReal
          convert h using 1
          · ext u; congr 1; push_cast; ring
          · congr 2; push_cast; ring
        have hmul := (hexp.const_mul ((-(t : ℂ) * Complex.I) ^ r)).div_const (zP a t ^ (q + 1) * zM a t ^ (p + 1))
        convert hmul using 1
        rw [pow_succ]; ring
    exact (hderiv_int.const_mul (1 / (Real.pi : ℂ))).deriv

/-- Algebraic cancellation of the leading `t^{p+q}` term in `(-i t)^{p+q} - (-1)^q (a+it)^q (a-it)^p`. -/
lemma norm_leading_cancel {a : ℝ} (ha : 0 < a) (q p : ℕ) (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖(-(t : ℂ) * Complex.I) ^ (p + q) - (-1 : ℂ) ^ q * zP a t ^ q * zM a t ^ p‖ ≤
        C * Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1) := by
  have hpow_sub : ∀ (x y : ℂ) (n : ℕ), x ^ n - y ^ n = (x - y) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) := by
    intro x y n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hsub : ∑ j ∈ Finset.range n, x ^ j * y ^ (n - j) =
          y * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j < n := Finset.mem_range.mp hj
        have heq : n - j = (n - 1 - j) + 1 := by omega
        rw [heq, pow_succ]; ring
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      rw [hsub]
      calc x ^ (n + 1) - y ^ (n + 1)
          = y * (x ^ n - y ^ n) + (x - y) * x ^ n := by rw [pow_succ, pow_succ]; ring
        _ = y * ((x - y) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) + (x - y) * x ^ n := by rw [ih]
        _ = (x - y) * (y * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) + (x - y) * x ^ n := by ring
  refine ⟨a * ((q : ℝ) + (p : ℝ)), by positivity, fun t => ?_⟩
  have hid : (-(t : ℂ) * Complex.I) ^ (p + q) = (-1 : ℂ) ^ q * ((t : ℂ) * Complex.I) ^ q * (-(t : ℂ) * Complex.I) ^ p := by
    rw [add_comm p q, pow_add, ← mul_pow]; congr 2; ring
  have hsplit : (-(t : ℂ) * Complex.I) ^ (p + q) - (-1 : ℂ) ^ q * zP a t ^ q * zM a t ^ p =
      -((-1 : ℂ) ^ q * ((zP a t ^ q - ((t : ℂ) * Complex.I) ^ q) * zM a t ^ p +
         ((t : ℂ) * Complex.I) ^ q * (zM a t ^ p - (-(t : ℂ) * Complex.I) ^ p))) := by
    rw [hid]; ring
  rw [hsplit, norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hs_ge_t : |t| ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hnorm_tI : ‖(t : ℂ) * Complex.I‖ ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hs_ge_t
  have hnorm_ntI : ‖-(t : ℂ) * Complex.I‖ ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hs_ge_t
  have hb1 : ‖zP a t ^ q - ((t : ℂ) * Complex.I) ^ q‖ ≤ a * (q : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1) := by
    rw [hpow_sub, show zP a t - (t : ℂ) * Complex.I = (a : ℂ) by simp [zP], norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
    have hsum_le : ‖∑ j ∈ Finset.range q, zP a t ^ j * ((t : ℂ) * Complex.I) ^ (q - 1 - j)‖ ≤
        (q : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1) := by
      calc ‖∑ j ∈ Finset.range q, zP a t ^ j * ((t : ℂ) * Complex.I) ^ (q - 1 - j)‖
          ≤ ∑ j ∈ Finset.range q, ‖zP a t ^ j * ((t : ℂ) * Complex.I) ^ (q - 1 - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range q, Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjq : j ≤ q - 1 := by have := Finset.mem_range.mp hj; omega
            rw [norm_mul, norm_pow, norm_pow, norm_zP]
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_tI (q - 1 - j)
            refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.sqrt_nonneg _) j)).trans_eq ?_
            rw [← pow_add, Nat.add_sub_cancel' hjq]
        _ = (q : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1) := by simp
    calc a * ‖∑ j ∈ Finset.range q, zP a t ^ j * ((t : ℂ) * Complex.I) ^ (q - 1 - j)‖
        ≤ a * ((q : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1)) := mul_le_mul_of_nonneg_left hsum_le ha.le
      _ = a * (q : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1) := by ring
  have hb2 : ‖zM a t ^ p - (-(t : ℂ) * Complex.I) ^ p‖ ≤ a * (p : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1) := by
    rw [hpow_sub, show zM a t - (-(t : ℂ) * Complex.I) = (a : ℂ) by simp [zM], norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
    have hsum_le : ‖∑ j ∈ Finset.range p, zM a t ^ j * (-(t : ℂ) * Complex.I) ^ (p - 1 - j)‖ ≤
        (p : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1) := by
      calc ‖∑ j ∈ Finset.range p, zM a t ^ j * (-(t : ℂ) * Complex.I) ^ (p - 1 - j)‖
          ≤ ∑ j ∈ Finset.range p, ‖zM a t ^ j * (-(t : ℂ) * Complex.I) ^ (p - 1 - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range p, Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjp : j ≤ p - 1 := by have := Finset.mem_range.mp hj; omega
            rw [norm_mul, norm_pow, norm_pow, norm_zM]
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_ntI (p - 1 - j)
            refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.sqrt_nonneg _) j)).trans_eq ?_
            rw [← pow_add, Nat.add_sub_cancel' hjp]
        _ = (p : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1) := by simp
    calc a * ‖∑ j ∈ Finset.range p, zM a t ^ j * (-(t : ℂ) * Complex.I) ^ (p - 1 - j)‖
        ≤ a * ((p : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1)) := mul_le_mul_of_nonneg_left hsum_le ha.le
      _ = a * (p : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1) := by ring
  calc ‖(zP a t ^ q - ((t : ℂ) * Complex.I) ^ q) * zM a t ^ p +
          ((t : ℂ) * Complex.I) ^ q * (zM a t ^ p - (-(t : ℂ) * Complex.I) ^ p)‖
      ≤ ‖zP a t ^ q - ((t : ℂ) * Complex.I) ^ q‖ * ‖zM a t‖ ^ p +
        ‖(t : ℂ) * Complex.I‖ ^ q * ‖zM a t ^ p - (-(t : ℂ) * Complex.I) ^ p‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
    _ ≤ (a * (q : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1)) * Real.sqrt (a ^ 2 + t ^ 2) ^ p +
        Real.sqrt (a ^ 2 + t ^ 2) ^ q * (a * (p : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1)) := by
          rw [norm_zM]
          exact add_le_add
            (mul_le_mul_of_nonneg_right hb1 (pow_nonneg (Real.sqrt_nonneg _) p))
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_tI q) hb2 (norm_nonneg _)
              (pow_nonneg (Real.sqrt_nonneg _) q))
    _ = a * ((q : ℝ) + (p : ℝ)) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1) := by
          have he1 : (q - 1) + p = p + q - 1 := by omega
          have he2 : q + (p - 1) = p + q - 1 := by omega
          calc a * (q : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1) * Real.sqrt (a ^ 2 + t ^ 2) ^ p +
                Real.sqrt (a ^ 2 + t ^ 2) ^ q * (a * (p : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1))
              = a * (q : ℝ) * (Real.sqrt (a ^ 2 + t ^ 2) ^ (q - 1) * Real.sqrt (a ^ 2 + t ^ 2) ^ p) +
                a * (p : ℝ) * (Real.sqrt (a ^ 2 + t ^ 2) ^ q * Real.sqrt (a ^ 2 + t ^ 2) ^ (p - 1)) := by ring
            _ = a * (q : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1) +
                a * (p : ℝ) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1) := by
                  rw [← pow_add, he1, ← pow_add, he2]
            _ = a * ((q : ℝ) + (p : ℝ)) * Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1) := by ring

/-- Exact one-sided `(p+q+1)`-st derivatives and exact nonzero jump `2 * (-1)^(q+1)` of `J a q p` at `0`. -/
lemma J_iteratedDeriv_jump_zero {a : ℝ} (ha : 0 < a) {q p : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ∃ L : ℂ,
      HasDerivWithinAt (iteratedDeriv (p + q) (J a q p)) (L + (-1 : ℂ) ^ (q + 1)) (Set.Ioi 0) 0 ∧
      HasDerivWithinAt (iteratedDeriv (p + q) (J a q p)) (L - (-1 : ℂ) ^ (q + 1)) (Set.Iio 0) 0 := by
  set h : ℝ → ℂ := fun Δ => (1 / (a : ℂ)) * Complex.exp (-((a * |Δ| : ℝ) : ℂ))
  set R : ℝ → ℂ := fun Δ => iteratedDeriv (p + q) (J a q p) Δ - (-1 : ℂ) ^ q * h Δ
  -- Step 1: Express R(Δ) as a single integral with O(|t|^{-3}) kernel, hence differentiable at 0!
  set Q : ℝ → ℂ := fun t =>
    (-(t : ℂ) * Complex.I) ^ (p + q) / (zP a t ^ (q + 1) * zM a t ^ (p + 1)) -
    (-1 : ℂ) ^ q / (zP a t * zM a t)
  have hR_eq : ∀ Δ : ℝ, R Δ = (1 / (Real.pi : ℂ)) * ∫ t : ℝ, Q t * Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) := by
    intro Δ
    have hJpq := iteratedDeriv_J ha q p (p + q) (by omega) Δ
    have hJ00 : h Δ = (1 / (Real.pi : ℂ)) * ∫ t : ℝ,
        Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / (zP a t * zM a t) := by
      have hf := fourier_lorentzian ha Δ
      dsimp only [h]
      rw [← hf]
      apply congr_arg ((1 / (Real.pi : ℂ)) * ·)
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [zP_mul_zM]
      push_cast; rfl
    have hint1 := integrable_pow_mul_J_integrand ha (q := q) (p := p) (r := p + q) (by omega) Δ
    have hint2 : Integrable (fun t : ℝ => (-1 : ℂ) ^ q * (Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) / (zP a t * zM a t))) := by
      have h0 := integrable_J_integrand ha 0 0 Δ
      simp only [zero_add, pow_one] at h0
      exact h0.const_mul _
    simp only [R, hJpq, hJ00]
    rw [mul_left_comm ((-1 : ℂ) ^ q), ← mul_sub, ← integral_const_mul, ← integral_sub hint1 hint2]
    apply congr_arg ((1 / (Real.pi : ℂ)) * ·)
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [Q]; ring
  rcases norm_leading_cancel ha q p hq hp with ⟨C, hC, hcancel⟩
  have hQ_bound : ∀ t : ℝ, ‖Q t‖ ≤ C / (Real.sqrt (a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2)) := by
    intro t
    have hzP := zP_ne_zero ha t
    have hzM := zM_ne_zero ha t
    have hQ_rew : Q t = ((-(t : ℂ) * Complex.I) ^ (p + q) - (-1 : ℂ) ^ q * zP a t ^ q * zM a t ^ p) /
        (zP a t ^ (q + 1) * zM a t ^ (p + 1)) := by
      simp only [Q]
      rw [pow_succ (zP a t) q, pow_succ (zM a t) p]
      field_simp [hzP, hzM, pow_ne_zero q hzP, pow_ne_zero p hzM]
    rw [hQ_rew, norm_div, norm_mul, norm_pow, norm_pow, norm_zP, norm_zM, ← pow_add]
    have hsplit : q + 1 + (p + 1) = (p + q - 1) + 1 + 2 := by omega
    have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hpos_s : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hpow_den : Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1)) =
        Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1) * Real.sqrt (a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2) := by
      rw [hsplit, pow_add, pow_add, pow_one, hsq]
    calc ‖(-(t : ℂ) * Complex.I) ^ (p + q) - (-1 : ℂ) ^ q * zP a t ^ q * zM a t ^ p‖ /
            Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1))
        ≤ (C * Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1)) /
            (Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1) * Real.sqrt (a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2)) := by
          rw [hpow_den]
          exact div_le_div_of_nonneg_right (hcancel t) (by positivity)
      _ = C / (Real.sqrt (a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2)) := by
          have hpne : Real.sqrt (a ^ 2 + t ^ 2) ^ (p + q - 1) ≠ 0 := pow_ne_zero _ hpos_s.ne'
          field_simp [hpne, hpos_s.ne', (show a ^ 2 + t ^ 2 ≠ 0 by positivity)]
  have hQ_cont : Continuous Q := by
    have h1 : Continuous (fun t : ℝ => (-(t : ℂ) * Complex.I) ^ (p + q) * (zP a t ^ (q + 1) * zM a t ^ (p + 1))⁻¹) :=
      ((Complex.continuous_ofReal.neg.mul continuous_const).pow _).mul
        ((((continuous_zP a).pow _).mul ((continuous_zM a).pow _)).inv₀
          (fun t => mul_ne_zero (pow_ne_zero _ (zP_ne_zero ha t)) (pow_ne_zero _ (zM_ne_zero ha t))))
    have h2 : Continuous (fun t : ℝ => (-1 : ℂ) ^ q * (zP a t * zM a t)⁻¹) :=
      continuous_const.mul (((continuous_zP a).mul (continuous_zM a)).inv₀
        (fun t => mul_ne_zero (zP_ne_zero ha t) (zM_ne_zero ha t)))
    have hQeq : Q = fun t : ℝ => (-(t : ℂ) * Complex.I) ^ (p + q) * (zP a t ^ (q + 1) * zM a t ^ (p + 1))⁻¹ -
        (-1 : ℂ) ^ q * (zP a t * zM a t)⁻¹ := by
      ext t; simp only [Q, div_eq_mul_inv]
    rw [hQeq]
    exact h1.sub h2
  have hQ_int : ∀ Δ : ℝ, Integrable (fun t : ℝ => Q t * Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I)) := by
    intro Δ
    refine Integrable.mono' ((integrable_inv_sq_add_sq ha).const_mul (C / a))
      (hQ_cont.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [norm_mul, show -((t * Δ : ℝ) : ℂ) * Complex.I = ((-(t * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hge_a : a ≤ Real.sqrt (a ^ 2 + t ^ 2) :=
      le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
    calc ‖Q t‖ ≤ C / (Real.sqrt (a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2)) := hQ_bound t
      _ ≤ C / (a * (a ^ 2 + t ^ 2)) :=
          div_le_div_of_nonneg_left hC (by positivity) (mul_le_mul_of_nonneg_right hge_a (by positivity))
      _ = C / a * (1 / (a ^ 2 + t ^ 2)) := by
          field_simp [ha.ne', (show a ^ 2 + t ^ 2 ≠ 0 by positivity)]
  have hR_diff : DifferentiableAt ℝ R 0 := by
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x t => Q t * Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I))
      (F' := fun x t => Q t * (-(t : ℂ) * Complex.I) * Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I))
      (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (hQ_int x).aestronglyMeasurable)
      (hQ_int 0)
      (((hQ_cont.mul (Complex.continuous_ofReal.neg.mul continuous_const)).mul
        (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const))).aestronglyMeasurable)
      (bound := fun t : ℝ => C * (1 / (a ^ 2 + t ^ 2)))
      ?_ ((integrable_inv_sq_add_sq ha).const_mul C) ?_).2
    · have hR_fun : R = fun Δ => (1 / (Real.pi : ℂ)) * ∫ t : ℝ, Q t * Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) :=
        funext hR_eq
      rw [hR_fun]
      exact (hderiv_int.const_mul (1 / (Real.pi : ℂ))).differentiableAt
    · refine ae_of_all _ fun t x _ => ?_
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        show -((t * x : ℝ) : ℂ) * Complex.I = ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have hge_t : |t| ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hpos_s : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      calc ‖Q t‖ * |t|
          ≤ (C / (Real.sqrt (a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2))) * Real.sqrt (a ^ 2 + t ^ 2) :=
            mul_le_mul (hQ_bound t) hge_t (abs_nonneg t) (by positivity)
        _ = C * (1 / (a ^ 2 + t ^ 2)) := by field_simp [hpos_s.ne', (show a ^ 2 + t ^ 2 ≠ 0 by positivity)]
    · refine ae_of_all _ fun t x _ => ?_
      have hlin : HasDerivAt (fun z : ℂ => (-(t : ℂ) * Complex.I) * z) (-(t : ℂ) * Complex.I) (x : ℂ) := by
        simpa using (hasDerivAt_id (x : ℂ)).const_mul (-(t : ℂ) * Complex.I)
      have hexp : HasDerivAt (fun u : ℝ => Complex.exp (-((t * u : ℝ) : ℂ) * Complex.I))
          (Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) * (-(t : ℂ) * Complex.I)) x := by
        have hd := hlin.cexp.comp_ofReal
        convert hd using 1
        · ext u; congr 1; push_cast; ring
        · congr 2; push_cast; ring
      convert hexp.const_mul (Q t) using 1; ring
  -- Step 2: One-sided derivatives of `h(Δ) = (1/a) exp(-a |Δ|)` at `Δ = 0` are `-1` (right) and `+1` (left)!
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hh_right : HasDerivWithinAt h (-1 : ℂ) (Set.Ioi 0) 0 := by
    have hpos_deriv : HasDerivAt (fun x : ℝ => (1 / (a : ℂ)) * Complex.exp (-(a : ℂ) * (x : ℂ))) (-1 : ℂ) 0 := by
      have hlin : HasDerivAt (fun z : ℂ => -(a : ℂ) * z) (-(a : ℂ)) (0 : ℂ) := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(a : ℂ))
      have hd := (hlin.cexp.comp_ofReal).const_mul (1 / (a : ℂ))
      convert hd using 1
      simp; field_simp [haC]
    refine hpos_deriv.hasDerivWithinAt.congr ?_ ?_
    · intro x hx
      simp only [h, abs_of_pos (mem_Ioi.mp hx)]; congr 2; push_cast; ring
    · simp [h]
  have hh_left : HasDerivWithinAt h (1 : ℂ) (Set.Iio 0) 0 := by
    have hneg_deriv : HasDerivAt (fun x : ℝ => (1 / (a : ℂ)) * Complex.exp ((a : ℂ) * (x : ℂ))) (1 : ℂ) 0 := by
      have hlin : HasDerivAt (fun z : ℂ => (a : ℂ) * z) (a : ℂ) (0 : ℂ) := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)
      have hd := (hlin.cexp.comp_ofReal).const_mul (1 / (a : ℂ))
      convert hd using 1
      simp; field_simp [haC]
    refine hneg_deriv.hasDerivWithinAt.congr ?_ ?_
    · intro x hx
      simp only [h, abs_of_neg (mem_Iio.mp hx)]; congr 2; push_cast; ring
    · simp [h]
  refine ⟨deriv R 0, ?_, ?_⟩
  · have hsum := hR_diff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 0) |>.add (hh_right.const_mul ((-1 : ℂ) ^ q))
    convert hsum using 1
    · ext Δ; simp [R]
    · rw [pow_succ]
  · have hsum := hR_diff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0) |>.add (hh_left.const_mul ((-1 : ℂ) ^ q))
    convert hsum using 1
    · ext Δ; simp [R]
    · rw [pow_succ]; ring

/-! ## Section 7: Finite Expansion of `shaikhetG`, Unique Minimal Resonance & Main Theorems -/

lemma shaikhetIntegrand_integrable {m : ℕ} {A : ℝ} {B τ : Fin m → ℝ}
    (hA : A < 0) (hB : ∑ i : Fin m, |B i| < -A) :
    Integrable (shaikhetIntegrand A B τ) := by
  set a : ℝ := -A
  have ha : 0 < a := neg_pos.mpr hA
  set ρ : ℝ := (∑ i : Fin m, |B i|) / a
  have h1ρ : 0 < 1 - ρ := by rw [sub_pos, div_lt_one ha]; exact hB
  have hcont : Continuous (shaikhetIntegrand A B τ) := by
    have heq : shaikhetIntegrand A B τ =
        fun t => (((zP a t - wP B τ t) * (zM a t - wM B τ t))⁻¹).re := by
      ext t
      rw [← shaikhetIntegrand_eq_complex A B τ t, Complex.ofReal_re]
    rw [heq]
    have hwP_c : Continuous (wP B τ) := cont_finset_sum Finset.univ fun i _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul continuous_const))
    have hwM_c : Continuous (wM B τ) := cont_finset_sum Finset.univ fun i _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
    exact Complex.continuous_re.comp
      ((((continuous_zP a).sub hwP_c).mul ((continuous_zM a).sub hwM_c)).inv₀
        (fun t => mul_ne_zero (zP_sub_wP_ne_zero ha hB t) (zM_sub_wM_ne_zero ha hB t)))
  refine Integrable.mono' ((integrable_inv_sq_add_sq ha).const_mul ((1 - ρ) ^ 2)⁻¹)
    hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hnorm : ‖shaikhetIntegrand A B τ t‖ = ‖((zP a t - wP B τ t) * (zM a t - wM B τ t))⁻¹‖ := by
    rw [← Complex.norm_real, shaikhetIntegrand_eq_complex]
  rw [hnorm, norm_inv, norm_mul]
  have hP := norm_zP_sub_wP_ge (B := B) (τ := τ) ha t
  have hM := norm_zM_sub_wM_ge (B := B) (τ := τ) ha t
  have hmul := mul_le_mul hP hM (by positivity) (norm_nonneg _)
  have hsq : ‖zP a t‖ * ‖zM a t‖ = a ^ 2 + t ^ 2 := by
    rw [norm_zP, norm_zM, Real.mul_self_sqrt (by positivity)]
  have hge : (1 - ρ) ^ 2 * (a ^ 2 + t ^ 2) ≤ ‖zP a t - wP B τ t‖ * ‖zM a t - wM B τ t‖ := by
    calc (1 - ρ) ^ 2 * (a ^ 2 + t ^ 2)
        = (1 - ρ) * ‖zP a t‖ * ((1 - ρ) * ‖zM a t‖) := by rw [← hsq]; ring
      _ ≤ ‖zP a t - wP B τ t‖ * ‖zM a t - wM B τ t‖ := hmul
  have hinv := inv_anti₀ (by positivity) hge
  refine hinv.trans_eq ?_
  rw [mul_inv, one_div]

lemma my_integrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma my_integral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (my_integrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Exact finite expansion of `(shaikhetG A B τ : ℂ)` into elementary `J`-terms plus `remIntegrand`. -/
lemma shaikhetG_eq_fin_sum_add_rem {m : ℕ} {A : ℝ} {B τ : Fin m → ℝ}
    (hA : A < 0) (hB : ∑ i : Fin m, |B i| < -A) (hm : 0 < m) (N : ℕ) (s : ℝ) :
    ((shaikhetG A B (Function.update τ ⟨0, hm⟩ s) : ℝ) : ℂ) =
      (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
            J (-A) n₁ n₂ (∑ r : Fin n₁, Function.update τ ⟨0, hm⟩ s (f r) -
                          ∑ r : Fin n₂, Function.update τ ⟨0, hm⟩ s (g r))) +
      (1 / (Real.pi : ℂ)) * ∫ t : ℝ, remIntegrand (-A) B τ hm N s t := by
  set a : ℝ := -A
  have ha : 0 < a := neg_pos.mpr hA
  set τ' : Fin m → ℝ := Function.update τ ⟨0, hm⟩ s
  have hint_main : Integrable (shaikhetIntegrand A B τ') := shaikhetIntegrand_integrable hA hB
  have hG_full : shaikhetG A B τ' = (1 / Real.pi) * ∫ t : ℝ, shaikhetIntegrand A B τ' t := by
    unfold shaikhetG
    rw [← integral_even_Ioi (shaikhetIntegrand_even A B τ') hint_main]
    ring
  rw [hG_full]
  push_cast
  rw [← integral_complex_ofReal]
  -- Rewrite integrand pointwise using complex factorization + finite geometric truncation
  have hpt : ∀ t : ℝ, ((shaikhetIntegrand A B τ' t : ℝ) : ℂ) =
      (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
            (Complex.exp (-((t * (∑ r : Fin n₁, τ' (f r) - ∑ r : Fin n₂, τ' (g r)) : ℝ) : ℂ) * Complex.I) /
              (zP a t ^ (n₁ + 1) * zM a t ^ (n₂ + 1)))) +
      remIntegrand a B τ hm N s t := by
    intro t
    rw [shaikhetIntegrand_eq_complex,
      inv_mul_sub_eq_fin_sum_add_rem (zP_ne_zero ha t) (zM_ne_zero ha t)
        (zP_sub_wP_ne_zero ha hB t) (zM_sub_wM_ne_zero ha hB t) N]
    congr 1
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    have hwP_pow : wP B τ' t ^ n₁ = ∑ f : Fin n₁ → Fin m,
        (∏ r : Fin n₁, (B (f r) : ℂ)) *
          Complex.exp (-((t * ∑ r : Fin n₁, τ' (f r) : ℝ) : ℂ) * Complex.I) := by
      unfold wP
      rw [Fintype.sum_pow]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      have hexp_sum : -((t * ∑ r : Fin n₁, τ' (f r) : ℝ) : ℂ) * Complex.I =
          ∑ r : Fin n₁, -((τ' (f r) * t : ℝ) : ℂ) * Complex.I := by
        rw [Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        push_cast; ring
      exact congr_arg Complex.exp hexp_sum.symm
    have hwM_pow : wM B τ' t ^ n₂ = ∑ g : Fin n₂ → Fin m,
        (∏ r : Fin n₂, (B (g r) : ℂ)) *
          Complex.exp (((t * ∑ r : Fin n₂, τ' (g r) : ℝ) : ℂ) * Complex.I) := by
      unfold wM
      rw [Fintype.sum_pow]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      have hexp_sum : ((t * ∑ r : Fin n₂, τ' (g r) : ℝ) : ℂ) * Complex.I =
          ∑ r : Fin n₂, ((τ' (g r) * t : ℝ) : ℂ) * Complex.I := by
        rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        push_cast; ring
      exact congr_arg Complex.exp hexp_sum.symm
    rw [hwP_pow, hwM_pow, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hexp : Complex.exp (-((t * ∑ r : Fin n₁, τ' (f r) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t * ∑ r : Fin n₂, τ' (g r) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((t * (∑ r : Fin n₁, τ' (f r) - ∑ r : Fin n₂, τ' (g r)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((∏ r : Fin n₁, (B (f r) : ℂ)) * Complex.exp (-((t * ∑ r : Fin n₁, τ' (f r) : ℝ) : ℂ) * Complex.I)) *
          ((∏ r : Fin n₂, (B (g r) : ℂ)) * Complex.exp (((t * ∑ r : Fin n₂, τ' (g r) : ℝ) : ℂ) * Complex.I)) /
          (zP a t ^ (n₁ + 1) * zM a t ^ (n₂ + 1))
        = (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
            ((Complex.exp (-((t * ∑ r : Fin n₁, τ' (f r) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((t * ∑ r : Fin n₂, τ' (g r) : ℝ) : ℂ) * Complex.I)) /
              (zP a t ^ (n₁ + 1) * zM a t ^ (n₂ + 1))) := by ring
      _ = (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
            (Complex.exp (-((t * (∑ r : Fin n₁, τ' (f r) - ∑ r : Fin n₂, τ' (g r)) : ℝ) : ℂ) * Complex.I) /
              (zP a t ^ (n₁ + 1) * zM a t ^ (n₂ + 1))) := by rw [hexp]
  have hint_term : ∀ n₁ n₂ : ℕ, ∀ (f : Fin n₁ → Fin m) (g : Fin n₂ → Fin m),
      Integrable (fun t : ℝ =>
        (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
          (Complex.exp (-((t * (∑ r : Fin n₁, τ' (f r) - ∑ r : Fin n₂, τ' (g r)) : ℝ) : ℂ) * Complex.I) /
            (zP a t ^ (n₁ + 1) * zM a t ^ (n₂ + 1)))) :=
    fun n₁ n₂ f g => (integrable_J_integrand ha n₁ n₂ _).const_mul _
  have hint_rem : Integrable (fun t : ℝ => remIntegrand a B τ hm N s t) := by
    have hrem := hasPolyDerivBound_remIntegrand (τ := τ) ha hB hm N
    rcases hrem.2.2 0 with ⟨C, hC, hb⟩
    refine Integrable.mono' (integrable_inv_one_add_abs_sq.const_mul C)
      ((hrem.2.1 0).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    have h0 := hb s t
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h0
    have hpow : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ (N + 2) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg t)) (by omega)
    calc ‖remIntegrand a B τ hm N s t‖ ≤ C / (1 + |t|) ^ (N + 2) := h0
      _ ≤ C / (1 + |t|) ^ 2 := div_le_div_of_nonneg_left hC (by positivity) hpow
      _ = C * (1 / (1 + |t|) ^ 2) := by ring
  have hint_fin : Integrable (fun t : ℝ =>
      ∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
            (Complex.exp (-((t * (∑ r : Fin n₁, τ' (f r) - ∑ r : Fin n₂, τ' (g r)) : ℝ) : ℂ) * Complex.I) /
              (zP a t ^ (n₁ + 1) * zM a t ^ (n₂ + 1)))) :=
    my_integrable_finset_sum _ fun n₁ _ => my_integrable_finset_sum _ fun n₂ _ =>
      my_integrable_finset_sum _ fun f _ => my_integrable_finset_sum _ fun g _ => hint_term n₁ n₂ f g
  simp_rw [hpt]
  rw [integral_add hint_fin hint_rem, mul_add]
  congr 1
  rw [my_integral_finset_sum _ fun n₁ _ => my_integrable_finset_sum _ fun n₂ _ =>
    my_integrable_finset_sum _ fun f _ => my_integrable_finset_sum _ fun g _ => hint_term n₁ n₂ f g,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [my_integral_finset_sum _ fun n₂ _ => my_integrable_finset_sum _ fun f _ =>
    my_integrable_finset_sum _ fun g _ => hint_term n₁ n₂ f g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [my_integral_finset_sum _ fun f _ => my_integrable_finset_sum _ fun g _ => hint_term n₁ n₂ f g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [my_integral_finset_sum _ fun g _ => hint_term n₁ n₂ f g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_const_mul]
  unfold J; ring

/-- Linear scaling of `iteratedDeriv`: `(d/ds)^k F(c * s - d) = c^k * F^{(k)}(c * s - d)`. -/
lemma iteratedDeriv_comp_affine {F : ℝ → ℂ} {c d : ℝ} :
    ∀ k : ℕ, (∀ j < k, Differentiable ℝ (iteratedDeriv j F)) →
      ∀ s : ℝ, iteratedDeriv k (fun u : ℝ => F (c * u - d)) s =
        (c : ℂ) ^ k * iteratedDeriv k F (c * s - d) := by
  intro k
  induction k with
  | zero => intro _ s; simp
  | succ k ih =>
    intro hdiff s
    rw [iteratedDeriv_succ]
    have hprev : iteratedDeriv k (fun u : ℝ => F (c * u - d)) =
        fun u : ℝ => (c : ℂ) ^ k * iteratedDeriv k F (c * u - d) :=
      funext (ih (fun j hj => hdiff j (by omega)))
    rw [hprev]
    have hdF : HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F (c * s - d)) (c * s - d) := by
      rw [iteratedDeriv_succ]
      exact (hdiff k (Nat.lt_succ_self k) (c * s - d)).hasDerivAt
    have haff : HasDerivAt (fun u : ℝ => c * u - d) c s := by
      simpa using ((hasDerivAt_id s).const_mul c).sub_const d
    have hcomp : HasDerivAt (fun u : ℝ => iteratedDeriv k F (c * u - d))
        ((c : ℂ) * iteratedDeriv (k + 1) F (c * s - d)) s := by
      have h := hdF.scomp s haff
      simpa [Function.comp_def, Complex.real_smul] using h
    rw [(hcomp.const_mul ((c : ℂ) ^ k)).deriv, pow_succ]
    ring

/-- Multiplicity count of index `i` in `f : Fin n → Fin m`. -/
def mult {n m : ℕ} (f : Fin n → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun r : Fin n => f r = i).card

lemma sum_mult_eq {n m : ℕ} (f : Fin n → Fin m) : ∑ i : Fin m, mult f i = n := by
  classical
  unfold mult
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun i : Fin m => Finset.univ.filter fun r : Fin n => f r = i) = Finset.univ := by
      ext r; simp
    rw [huniv, Finset.card_fin]
  · intro i _ j _ hij
    change Disjoint (Finset.univ.filter fun r : Fin n => f r = i) (Finset.univ.filter fun r : Fin n => f r = j)
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 : f r = i := (Finset.mem_filter.mp hr1).2
    have h2 : f r = j := (Finset.mem_filter.mp hr2).2
    exact hij (h1.symm.trans h2)

lemma sum_comp_eq_sum_mult {n m : ℕ} (f : Fin n → Fin m) (τ : Fin m → ℝ) :
    ∑ r : Fin n, τ (f r) = ∑ i : Fin m, (mult f i : ℝ) * τ i := by
  classical
  unfold mult
  calc ∑ r : Fin n, τ (f r)
      = ∑ i : Fin m, ∑ r ∈ Finset.univ.filter (fun r : Fin n => f r = i), τ (f r) := by
        rw [← Finset.sum_biUnion]
        · have huniv : Finset.univ.biUnion (fun i : Fin m => Finset.univ.filter fun r : Fin n => f r = i) = Finset.univ := by
            ext r; simp
          rw [huniv]
        · intro i _ j _ hij
          change Disjoint (Finset.univ.filter fun r : Fin n => f r = i) (Finset.univ.filter fun r : Fin n => f r = j)
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          exact hij ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)
    _ = ∑ i : Fin m, (Finset.univ.filter (fun r : Fin n => f r = i)).card • τ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]), Finset.sum_const]
    _ = ∑ i : Fin m, ((Finset.univ.filter (fun r : Fin n => f r = i)).card : ℝ) * τ i := by
        simp [nsmul_eq_mul]

/-- Unique minimal resonance characterization:
    if `n₁ + n₂ ≤ p + q`, `gcd p q = 1`, `p, q ≥ 1`, and the signed multiplicity vector `v`
    satisfies `v_i = 0` for `i ≥ 2`, `p * v₀ + q * v₁ = 0`, and `v₀ ≠ 0`, then
    `(n₁, n₂, f, g)` is either `(q, p, const 0, const 1)` or `(p, q, const 1, const 0)`. -/
lemma unique_minimal_resonance {m : ℕ} (hm : 2 ≤ m) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    {n₁ n₂ : ℕ} (hdeg : n₁ + n₂ ≤ p + q)
    (f : Fin n₁ → Fin m) (g : Fin n₂ → Fin m)
    (_hother : ∀ i : Fin m, i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ →
      (mult f i : ℤ) - (mult g i : ℤ) = 0)
    (hres : (p : ℤ) * ((mult f ⟨0, by omega⟩ : ℤ) - (mult g ⟨0, by omega⟩ : ℤ)) +
            (q : ℤ) * ((mult f ⟨1, by omega⟩ : ℤ) - (mult g ⟨1, by omega⟩ : ℤ)) = 0)
    (hv0 : (mult f ⟨0, by omega⟩ : ℤ) - (mult g ⟨0, by omega⟩ : ℤ) ≠ 0) :
    (n₁ = q ∧ n₂ = p ∧ (∀ r, f r = ⟨0, by omega⟩) ∧ (∀ r, g r = ⟨1, by omega⟩)) ∨
    (n₁ = p ∧ n₂ = q ∧ (∀ r, f r = ⟨1, by omega⟩) ∧ (∀ r, g r = ⟨0, by omega⟩)) := by
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  set v0 : ℤ := (mult f i0 : ℤ) - (mult g i0 : ℤ)
  set v1 : ℤ := (mult f i1 : ℤ) - (mult g i1 : ℤ)
  have hq_dvd : (q : ℤ) ∣ v0 := by
    have h1 : (q : ℤ) ∣ (p : ℤ) * v0 := ⟨-v1, by linarith⟩
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hcop.symm)).dvd_of_dvd_mul_left h1
  have hp_dvd : (p : ℤ) ∣ v1 := by
    have h1 : (p : ℤ) ∣ (q : ℤ) * v1 := ⟨-v0, by linarith⟩
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hcop)).dvd_of_dvd_mul_left h1
  have hv1 : v1 ≠ 0 := by
    intro h; rw [h, mul_zero, add_zero] at hres
    exact hv0 ((mul_eq_zero.mp hres).resolve_left (by omega))
  have hv0_ge : (q : ℤ) ≤ |v0| := by
    have hd : (q : ℤ) ∣ |v0| := by
      rcases le_or_gt 0 v0 with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact hq_dvd.neg_right
    exact Int.le_of_dvd (abs_pos.mpr hv0) hd
  have hv1_ge : (p : ℤ) ≤ |v1| := by
    have hd : (p : ℤ) ∣ |v1| := by
      rcases le_or_gt 0 v1 with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact hp_dvd.neg_right
    exact Int.le_of_dvd (abs_pos.mpr hv1) hd
  have hsum_f : mult f i0 + mult f i1 ≤ n₁ := by
    have hsub : ({i0, i1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := mult f) hsub
    rw [Finset.sum_pair hi01, sum_mult_eq] at hle
    exact hle
  have hsum_g : mult g i0 + mult g i1 ≤ n₂ := by
    have hsub : ({i0, i1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := mult g) hsub
    rw [Finset.sum_pair hi01, sum_mult_eq] at hle
    exact hle
  have habs0 : |v0| ≤ (mult f i0 : ℤ) + (mult g i0 : ℤ) := by
    have := abs_sub (mult f i0 : ℤ) (mult g i0 : ℤ); simp at this; linarith
  have habs1 : |v1| ≤ (mult f i1 : ℤ) + (mult g i1 : ℤ) := by
    have := abs_sub (mult f i1 : ℤ) (mult g i1 : ℤ); simp at this; linarith
  -- Equality is forced everywhere!
  have heq0 : |v0| = (q : ℤ) := by omega
  have heq1 : |v1| = (p : ℤ) := by omega
  have htot0 : (mult f i0 : ℤ) + (mult g i0 : ℤ) = (q : ℤ) := by omega
  have htot1 : (mult f i1 : ℤ) + (mult g i1 : ℤ) = (p : ℤ) := by omega
  have hsf_eq : mult f i0 + mult f i1 = n₁ := by omega
  have hsg_eq : mult g i0 + mult g i1 = n₂ := by omega
  -- Helper: if mult h i = n then ∀ r, h r = i
  have hconst : ∀ {n : ℕ} (h : Fin n → Fin m) (i : Fin m), mult h i = n → ∀ r, h r = i := by
    intro n h i hcard r
    have hsub : Finset.univ.filter (fun r : Fin n => h r = i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [mult] using hcard)
    have hmem : r ∈ Finset.univ.filter (fun r : Fin n => h r = i) := by rw [hsub]; exact Finset.mem_univ r
    exact (Finset.mem_filter.mp hmem).2
  rcases le_or_gt 0 v0 with hv0_pos | hv0_neg
  · have hv0_val : v0 = (q : ℤ) := by rw [abs_of_nonneg hv0_pos] at heq0; exact heq0
    have hv1_val : v1 = -(p : ℤ) := by nlinarith
    have hfi0 : mult f i0 = q := by omega
    have hgi0 : mult g i0 = 0 := by omega
    have hfi1 : mult f i1 = 0 := by omega
    have hgi1 : mult g i1 = p := by omega
    left
    have hn1 : n₁ = q := by omega
    have hn2 : n₂ = p := by omega
    exact ⟨hn1, hn2, hconst f i0 (by omega), hconst g i1 (by omega)⟩
  · have hv0_val : v0 = -(q : ℤ) := by rw [abs_of_neg hv0_neg] at heq0; linarith
    have hv1_val : v1 = (p : ℤ) := by nlinarith
    have hfi0 : mult f i0 = 0 := by omega
    have hgi0 : mult g i0 = q := by omega
    have hfi1 : mult f i1 = p := by omega
    have hgi1 : mult g i1 = 0 := by omega
    right
    have hn1 : n₁ = p := by omega
    have hn2 : n₂ = q := by omega
    exact ⟨hn1, hn2, hconst f i1 (by omega), hconst g i0 (by omega)⟩

/-- If `f : ℝ → E` is `ContDiffAt ℝ (k + 1)` at `x`, then `iteratedDeriv k f` is differentiable at `x`. -/
lemma contDiffAt_iteratedDeriv_succ_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ {f : ℝ → E} {x : ℝ},
      ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) f x → DifferentiableAt ℝ (iteratedDeriv k f) x := by
  intro k
  induction k with
  | zero =>
    intro f x hf
    simpa using hf.differentiableAt (by simp)
  | succ k ih =>
    intro f x hf
    rw [iteratedDeriv_succ']
    have hf' : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) (deriv f) x := by
      have hsucc : ContDiffAt ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) f x := by
        simpa [Nat.cast_add, Nat.cast_one] using hf
      have h1 := (contDiffAt_succ_iff_hasFDerivAt (n := k + 1)).mp hsucc
      rcases h1 with ⟨f', ⟨u, hu, huf'⟩, hf'_cd⟩
      have hderiv_eq : deriv f =ᶠ[𝓝 x] fun y => f' y 1 := by
        filter_upwards [hu] with y hy
        exact (huf' y hy).hasDerivAt.deriv
      have hcd_ev : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) (fun y => f' y 1) x :=
        (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp x hf'_cd
      exact hcd_ev.congr_of_eventuallyEq hderiv_eq
    exact ih hf'

lemma contDiffAt_iteratedDeriv_succ_eventually_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (iteratedDeriv k f) y := by
  filter_upwards [hf.eventually (by simp)] with y hy
  exact contDiffAt_iteratedDeriv_succ_diff k hy

lemma J_iteratedDeriv_diff {a : ℝ} (ha : 0 < a) (q p : ℕ) :
    ∀ j < p + q, Differentiable ℝ (iteratedDeriv j (J a q p)) := by
  intro j hj x
  have hj' : j + 1 ≤ q + p := by omega
  have hprev : iteratedDeriv j (J a q p) = fun y : ℝ =>
      (1 / (Real.pi : ℂ)) * ∫ t : ℝ,
        (-(t : ℂ) * Complex.I) ^ j * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I) /
          (zP a t ^ (q + 1) * zM a t ^ (p + 1)) :=
    funext (iteratedDeriv_J ha q p j (by omega))
  rw [hprev]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => (-(t : ℂ) * Complex.I) ^ j * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I) /
      (zP a t ^ (q + 1) * zM a t ^ (p + 1)))
    (F' := fun y t => (-(t : ℂ) * Complex.I) ^ (j + 1) * Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I) /
      (zP a t ^ (q + 1) * zM a t ^ (p + 1)))
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (integrable_pow_mul_J_integrand ha (by omega : j ≤ q + p) y).aestronglyMeasurable)
    (integrable_pow_mul_J_integrand ha (by omega : j ≤ q + p) x)
    (integrable_pow_mul_J_integrand ha hj' x).aestronglyMeasurable
    (bound := fun t : ℝ => (a ^ (q + p - (j + 1)))⁻¹ * (1 / (a ^ 2 + t ^ 2)))
    (ae_of_all _ fun t y _ => by
      rw [norm_div, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one,
        show -((t * y : ℝ) : ℂ) * Complex.I = ((-(t * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_pow, norm_pow, norm_zP, norm_zM, ← pow_add]
      have hge_a : a ≤ Real.sqrt (a ^ 2 + t ^ 2) :=
        le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
      have hge_t : |t| ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hsplit : q + 1 + (p + 1) = (j + 1) + (q + p - (j + 1)) + 2 := by omega
      have hrt : |t| ^ (j + 1) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (j + 1) := pow_le_pow_left₀ (abs_nonneg t) hge_t _
      have hra : a ^ (q + p - (j + 1)) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - (j + 1)) :=
        pow_le_pow_left₀ ha.le hge_a _
      have hpos_s : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hden : Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1)) =
          Real.sqrt (a ^ 2 + t ^ 2) ^ (j + 1) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - (j + 1)) * (a ^ 2 + t ^ 2) := by
        rw [hsplit, pow_add, pow_add, hsq]
      calc |t| ^ (j + 1) / Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1))
          ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (j + 1) /
              (Real.sqrt (a ^ 2 + t ^ 2) ^ (j + 1) * Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - (j + 1)) * (a ^ 2 + t ^ 2)) := by
            rw [hden]
            exact div_le_div_of_nonneg_right hrt (by positivity)
        _ = (Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - (j + 1)) * (a ^ 2 + t ^ 2))⁻¹ := by
            field_simp [hpos_s.ne', (show a ^ 2 + t ^ 2 ≠ 0 by positivity)]
        _ ≤ (a ^ (q + p - (j + 1)) * (a ^ 2 + t ^ 2))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_right hra (by positivity)
        _ = (a ^ (q + p - (j + 1)))⁻¹ * (1 / (a ^ 2 + t ^ 2)) := by
            rw [mul_inv, one_div, mul_comm])
    ((integrable_inv_sq_add_sq ha).const_mul _)
    (ae_of_all _ fun t y _ => by
      have hlin : HasDerivAt (fun z : ℂ => (-(t : ℂ) * Complex.I) * z) (-(t : ℂ) * Complex.I) (y : ℂ) := by
        simpa using (hasDerivAt_id (y : ℂ)).const_mul (-(t : ℂ) * Complex.I)
      have hexp : HasDerivAt (fun u : ℝ => Complex.exp (-((t * u : ℝ) : ℂ) * Complex.I))
          (Complex.exp (-((t * y : ℝ) : ℂ) * Complex.I) * (-(t : ℂ) * Complex.I)) y := by
        have h := hlin.cexp.comp_ofReal
        convert h using 1
        · ext u; congr 1; push_cast; ring
        · congr 2; push_cast; ring
      have hmul := (hexp.const_mul ((-(t : ℂ) * Complex.I) ^ j)).div_const (zP a t ^ (q + 1) * zM a t ^ (p + 1))
      convert hmul using 1
      rw [pow_succ]; ring)).2
  exact (hd.const_mul (1 / (Real.pi : ℂ))).differentiableAt

lemma J_contDiff_pq {a : ℝ} (ha : 0 < a) (q p : ℕ) :
    ContDiff ℝ ((p + q : ℕ) : ℕ∞) (J a q p) := by
  have hJ_diff := J_iteratedDeriv_diff ha q p
  have hcd_all : ∀ d : ℕ, ∀ r : ℕ, r + d ≤ p + q → ContDiff ℝ (d : ℕ∞) (iteratedDeriv r (J a q p)) := by
    intro d
    induction d with
    | zero =>
      intro r hr
      rw [Nat.cast_zero, WithTop.coe_zero, contDiff_zero]
      rw [show iteratedDeriv r (J a q p) = fun Δ => (1 / (Real.pi : ℂ)) * ∫ t : ℝ,
          (-(t : ℂ) * Complex.I) ^ r * Complex.exp (-((t * Δ : ℝ) : ℂ) * Complex.I) /
            (zP a t ^ (q + 1) * zM a t ^ (p + 1)) from funext (iteratedDeriv_J ha q p r (by omega))]
      refine continuous_const.mul (MeasureTheory.continuous_of_dominated
        (bound := fun t : ℝ => (a ^ (q + p - r))⁻¹ * (1 / (a ^ 2 + t ^ 2)))
        (fun Δ => (integrable_pow_mul_J_integrand ha (by omega : r ≤ q + p) Δ).aestronglyMeasurable) ?_
        ((integrable_inv_sq_add_sq ha).const_mul _) ?_)
      · intro Δ; refine ae_of_all _ fun t => ?_
        rw [norm_div, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one,
          show -((t * Δ : ℝ) : ℂ) * Complex.I = ((-(t * Δ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_pow, norm_pow, norm_zP, norm_zM, ← pow_add]
        have hge_a : a ≤ Real.sqrt (a ^ 2 + t ^ 2) :=
          le_trans (le_of_eq (Real.sqrt_sq ha.le).symm) (Real.sqrt_le_sqrt (by nlinarith))
        have hge_t : |t| ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
        have hsq : Real.sqrt (a ^ 2 + t ^ 2) ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
        have hsplit : q + 1 + (p + 1) = r + (q + p - r) + 2 := by omega
        have hrt : |t| ^ r ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ r := pow_le_pow_left₀ (abs_nonneg t) hge_t r
        have hra : a ^ (q + p - r) ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - r) :=
          pow_le_pow_left₀ ha.le hge_a _
        have hpos_s : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hden : Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1)) =
            Real.sqrt (a ^ 2 + t ^ 2) ^ r * Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - r) * (a ^ 2 + t ^ 2) := by
          rw [hsplit, pow_add, pow_add, hsq]
        calc |t| ^ r / Real.sqrt (a ^ 2 + t ^ 2) ^ (q + 1 + (p + 1))
            ≤ Real.sqrt (a ^ 2 + t ^ 2) ^ r /
                (Real.sqrt (a ^ 2 + t ^ 2) ^ r * Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - r) * (a ^ 2 + t ^ 2)) := by
              rw [hden]
              exact div_le_div_of_nonneg_right hrt (by positivity)
          _ = (Real.sqrt (a ^ 2 + t ^ 2) ^ (q + p - r) * (a ^ 2 + t ^ 2))⁻¹ := by
              field_simp [hpos_s.ne', (show a ^ 2 + t ^ 2 ≠ 0 by positivity)]
          _ ≤ (a ^ (q + p - r) * (a ^ 2 + t ^ 2))⁻¹ := by
              rw [inv_le_inv₀ (by positivity) (by positivity)]
              exact mul_le_mul_of_nonneg_right hra (by positivity)
          _ = (a ^ (q + p - r))⁻¹ * (1 / (a ^ 2 + t ^ 2)) := by rw [mul_inv, one_div, mul_comm]
      · refine ae_of_all _ fun t => ?_
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul continuous_const))).div_const _
    | succ d ihd =>
      intro r hr
      rw [show (((d + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((d : ℕ∞) : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨hJ_diff r (by omega), fun h => by simp at h, ?_⟩
      rw [← iteratedDeriv_succ]
      exact ihd (r + 1) (by omega)
  simpa using hcd_all (p + q) 0 (by omega)

/-- Regularity of the non-singular part `G_C - S` at a non-colliding rational resonance `s₀`. -/
lemma shaikhetG_sub_singular_contDiffAt {m : ℕ} (hm : 2 ≤ m) {A : ℝ} {B τ : Fin m → ℝ}
    (hA : A < 0) (hB : ∑ i : Fin m, |B i| < -A)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hnoncoll : ∀ v : Fin m → ℤ, (∑ i : Fin m, |v i|) ≤ (p + q : ℤ) →
      (v ⟨0, by omega⟩ : ℝ) * (((p : ℝ) / (q : ℝ)) * τ ⟨1, by omega⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (v i : ℝ) * τ i = 0 →
      (∀ i : Fin m, i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ → v i = 0) ∧
      (p : ℤ) * v ⟨0, by omega⟩ + (q : ℤ) * v ⟨1, by omega⟩ = 0) :
    ContDiffAt ℝ ((p + q + 1 : ℕ) : ℕ∞)
      (fun s => ((shaikhetG A B (Function.update τ ⟨0, by omega⟩ s) : ℝ) : ℂ) -
        2 * (B ⟨0, by omega⟩ : ℂ) ^ q * (B ⟨1, by omega⟩ : ℂ) ^ p *
          J (-A) q p ((q : ℝ) * s - (p : ℝ) * τ ⟨1, by omega⟩))
      (((p : ℝ) / (q : ℝ)) * τ ⟨1, by omega⟩) := by
  set a : ℝ := -A
  have ha : 0 < a := neg_pos.mpr hA
  have hm0 : 0 < m := by omega
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  set s₀ : ℝ := ((p : ℝ) / (q : ℝ)) * τ i1
  set N : ℕ := p + q + 1
  set G_C : ℝ → ℂ := fun s => ((shaikhetG A B (Function.update τ i0 s) : ℝ) : ℂ)
  set S : ℝ → ℂ := fun s =>
    2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * J a q p ((q : ℝ) * s - (p : ℝ) * τ i1)
  show ContDiffAt ℝ (N : ℕ∞) (fun s => G_C s - S s) s₀
  -- Rewrite G_C using finite expansion of order N = p + q + 1
  have hG_exp : ∀ s : ℝ, G_C s =
      (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
            J a n₁ n₂ (∑ r : Fin n₁, Function.update τ i0 s (f r) -
                       ∑ r : Fin n₂, Function.update τ i0 s (g r))) +
      (1 / (Real.pi : ℂ)) * ∫ t : ℝ, remIntegrand a B τ hm0 N s t :=
    fun s => shaikhetG_eq_fin_sum_add_rem hA hB hm0 N s
  let T : (n₁ : ℕ) → (n₂ : ℕ) → (Fin n₁ → Fin m) → (Fin n₂ → Fin m) → ℝ → ℂ :=
    fun n₁ n₂ f g s =>
      (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
        J a n₁ n₂ (∑ r : Fin n₁, Function.update τ i0 s (f r) -
                   ∑ r : Fin n₂, Function.update τ i0 s (g r))
  let isRes : (n₁ : ℕ) → (n₂ : ℕ) → (Fin n₁ → Fin m) → (Fin n₂ → Fin m) → Prop :=
    fun n₁ n₂ f g =>
      (n₁ = q ∧ n₂ = p ∧ (∀ r, f r = i0) ∧ (∀ r, g r = i1)) ∨
      (n₁ = p ∧ n₂ = q ∧ (∀ r, f r = i1) ∧ (∀ r, g r = i0))
  classical
  have hnonres_cd : ∀ n₁ ∈ Finset.range N, ∀ n₂ ∈ Finset.range (N - n₁),
      ∀ (f : Fin n₁ → Fin m) (g : Fin n₂ → Fin m),
      ¬ isRes n₁ n₂ f g → ContDiffAt ℝ (⊤ : ℕ∞) (T n₁ n₂ f g) s₀ := by
    intro n₁ hn₁ n₂ hn₂ f g hnr
    have hdeg : n₁ + n₂ ≤ p + q := by
      have h1 := Finset.mem_range.mp hn₁
      have h2 := Finset.mem_range.mp hn₂
      omega
    let v : Fin m → ℤ := fun i => (mult f i : ℤ) - (mult g i : ℤ)
    have hΔ : ∀ s : ℝ, (∑ r : Fin n₁, Function.update τ i0 s (f r) -
        ∑ r : Fin n₂, Function.update τ i0 s (g r)) =
        (v i0 : ℝ) * s + ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ i := by
      intro s
      rw [sum_comp_eq_sum_mult, sum_comp_eq_sum_mult, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [Function.update_self, v, Int.cast_sub, Int.cast_natCast]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]; ring
    have hT_eq : T n₁ n₂ f g = fun s =>
        (∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ)) *
          J a n₁ n₂ ((v i0 : ℝ) * s + ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ i) :=
      funext fun s => by simp only [T, hΔ s]
    rw [hT_eq]
    by_cases hΔ0 : (v i0 : ℝ) * s₀ + ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ i = 0
    · have hv_sum : (∑ i : Fin m, |v i|) ≤ (p + q : ℤ) := by
        have hle : ∑ i : Fin m, |v i| ≤ ∑ i : Fin m, ((mult f i : ℤ) + (mult g i : ℤ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := abs_sub (mult f i : ℤ) (mult g i : ℤ); simp [v] at this ⊢; linarith
        have hsum_eq : ∑ i : Fin m, ((mult f i : ℤ) + (mult g i : ℤ)) = (n₁ : ℤ) + (n₂ : ℤ) := by
          rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_mult_eq, sum_mult_eq]
        omega
      have ⟨hother, hres_eq⟩ := hnoncoll v hv_sum hΔ0
      have hv0_eq : v i0 = 0 := by
        by_contra hv0_ne
        exact hnr (unique_minimal_resonance hm hp hq hcop hdeg f g hother hres_eq hv0_ne)
      simp only [hv0_eq, Int.cast_zero, zero_mul, zero_add]
      exact contDiffAt_const
    · have hJ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (J a n₁ n₂)
          ((v i0 : ℝ) * s₀ + ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ i) :=
        J_contDiffAt_of_ne_zero ha (n₁ + n₂) n₁ n₂ rfl hΔ0
      have hlin_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun s : ℝ => (v i0 : ℝ) * s + ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ i) s₀ :=
        (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
      have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun s : ℝ => J a n₁ n₂ ((v i0 : ℝ) * s + ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ i)) s₀ :=
        ContDiffAt.comp (g := J a n₁ n₂)
          (f := fun s : ℝ => (v i0 : ℝ) * s + ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ i)
          s₀ hJ_cd hlin_cd
      exact contDiffAt_const.mul hcomp
  have hres_sum : ∀ s : ℝ,
      (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          if isRes n₁ n₂ f g then T n₁ n₂ f g s else 0) = S s := by
    intro s
    have hterm_pos : T q p (fun _ => i0) (fun _ => i1) s =
        (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * J a q p ((q : ℝ) * s - (p : ℝ) * τ i1) := by
      simp only [T, Finset.prod_const, Finset.card_fin, Function.update_self,
        Function.update_of_ne (by intro h; simp [i0, i1, Fin.ext_iff] at h : i1 ≠ i0),
        Finset.sum_const, nsmul_eq_mul]
    have hterm_neg : T p q (fun _ => i1) (fun _ => i0) s =
        (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * J a q p ((q : ℝ) * s - (p : ℝ) * τ i1) := by
      simp only [T, Finset.prod_const, Finset.card_fin, Function.update_self,
        Function.update_of_ne (by intro h; simp [i0, i1, Fin.ext_iff] at h : i1 ≠ i0),
        Finset.sum_const, nsmul_eq_mul]
      rw [show (p : ℝ) * τ i1 - (q : ℝ) * s = -((q : ℝ) * s - (p : ℝ) * τ i1) by ring, J_swap]
      ring
    have hsplit_if : ∀ n₁ n₂ (f : Fin n₁ → Fin m) (g : Fin n₂ → Fin m),
        (if isRes n₁ n₂ f g then T n₁ n₂ f g s else 0) =
        (if n₁ = q ∧ n₂ = p ∧ (∀ r, f r = i0) ∧ (∀ r, g r = i1) then T n₁ n₂ f g s else 0) +
        (if n₁ = p ∧ n₂ = q ∧ (∀ r, f r = i1) ∧ (∀ r, g r = i0) then T n₁ n₂ f g s else 0) := by
      intro n₁ n₂ f g
      have hdisj : ¬ ((n₁ = q ∧ n₂ = p ∧ (∀ r, f r = i0) ∧ (∀ r, g r = i1)) ∧
                      (n₁ = p ∧ n₂ = q ∧ (∀ r, f r = i1) ∧ (∀ r, g r = i0))) := by
        rintro ⟨⟨hn1, _, hf0, _⟩, ⟨_, _, hf1, _⟩⟩
        have hr : 0 < n₁ := by omega
        have h01 := (hf0 ⟨0, hr⟩).symm.trans (hf1 ⟨0, hr⟩)
        simp [i0, i1, Fin.ext_iff] at h01
      have hite_or : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x : ℂ), ¬(P ∧ Q) →
          (if P ∨ Q then x else 0) = (if P then x else 0) + (if Q then x else 0) := by
        intro P Q _ _ x h; by_cases hP : P <;> by_cases hQ : Q <;> simp_all
      exact hite_or _ _ (T n₁ n₂ f g s) hdisj
    simp_rw [hsplit_if, Finset.sum_add_distrib]
    have hsum1 : (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          if n₁ = q ∧ n₂ = p ∧ (∀ r, f r = i0) ∧ (∀ r, g r = i1) then T n₁ n₂ f g s else 0) =
        T q p (fun _ => i0) (fun _ => i1) s := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single (fun _ : Fin q => i0)]
          · rw [Finset.sum_eq_single (fun _ : Fin p => i1)]
            · simp
            · intro g _ hne; exact ite_eq_right_iff.mpr fun h => absurd (funext h.2.2.2) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro f _ hne
            refine Finset.sum_eq_zero fun g _ => ite_eq_right_iff.mpr fun h => absurd (funext h.2.2.1) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro n₂ _ hne
          refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ite_eq_right_iff.mpr fun h => absurd h.2.1 hne
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro n₁ _ hne
        refine Finset.sum_eq_zero fun n₂ _ => Finset.sum_eq_zero fun f _ =>
          Finset.sum_eq_zero fun g _ => ite_eq_right_iff.mpr fun h => absurd h.1 hne
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hsum2 : (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          if n₁ = p ∧ n₂ = q ∧ (∀ r, f r = i1) ∧ (∀ r, g r = i0) then T n₁ n₂ f g s else 0) =
        T p q (fun _ => i1) (fun _ => i0) s := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single (fun _ : Fin p => i1)]
          · rw [Finset.sum_eq_single (fun _ : Fin q => i0)]
            · simp
            · intro g _ hne; exact ite_eq_right_iff.mpr fun h => absurd (funext h.2.2.2) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro f _ hne
            refine Finset.sum_eq_zero fun g _ => ite_eq_right_iff.mpr fun h => absurd (funext h.2.2.1) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro n₂ _ hne
          refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ite_eq_right_iff.mpr fun h => absurd h.2.1 hne
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro n₁ _ hne
        refine Finset.sum_eq_zero fun n₂ _ => Finset.sum_eq_zero fun f _ =>
          Finset.sum_eq_zero fun g _ => ite_eq_right_iff.mpr fun h => absurd h.1 hne
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hsum1, hsum2, hterm_pos, hterm_neg]
    simp only [S]; ring
  have hdiff_eq : (fun s => G_C s - S s) = fun s =>
      (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          if ¬ isRes n₁ n₂ f g then T n₁ n₂ f g s else 0) +
      (1 / (Real.pi : ℂ)) * ∫ t : ℝ, remIntegrand a B τ hm0 N s t := by
    ext s
    rw [hG_exp s, ← hres_sum s]
    have htot : ∀ n₁ n₂ (f : Fin n₁ → Fin m) (g : Fin n₂ → Fin m),
        T n₁ n₂ f g s = (if isRes n₁ n₂ f g then T n₁ n₂ f g s else 0) +
                        (if ¬ isRes n₁ n₂ f g then T n₁ n₂ f g s else 0) := by
      intro n₁ n₂ f g; by_cases h : isRes n₁ n₂ f g <;> simp [h]
    have hsum_split : (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
          ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m, T n₁ n₂ f g s) =
        (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
          ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m, if isRes n₁ n₂ f g then T n₁ n₂ f g s else 0) +
        (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
          ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m, if ¬ isRes n₁ n₂ f g then T n₁ n₂ f g s else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ =>
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => htot n₁ n₂ f g
    have hG_eq_T : (∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
          ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
            ((∏ r : Fin n₁, (B (f r) : ℂ)) * (∏ r : Fin n₂, (B (g r) : ℂ))) *
              J a n₁ n₂ (∑ r : Fin n₁, Function.update τ i0 s (f r) -
                         ∑ r : Fin n₂, Function.update τ i0 s (g r))) =
        ∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
          ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m, T n₁ n₂ f g s := rfl
    rw [hG_eq_T, hsum_split]; ring
  rw [hdiff_eq]
  have hsum_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s =>
      ∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range (N - n₁),
        ∑ f : Fin n₁ → Fin m, ∑ g : Fin n₂ → Fin m,
          if ¬ isRes n₁ n₂ f g then T n₁ n₂ f g s else 0) s₀ := by
    refine ContDiffAt.sum fun n₁ hn₁ => ContDiffAt.sum fun n₂ hn₂ =>
      ContDiffAt.sum fun f _ => ContDiffAt.sum fun g _ => ?_
    by_cases hnr : ¬ isRes n₁ n₂ f g
    · simp only [ite_eq_left_iff.mpr fun h => absurd hnr h]; exact hnonres_cd n₁ hn₁ n₂ hn₂ f g hnr
    · simp only [ite_eq_right_iff.mpr fun h => absurd h hnr]; exact contDiffAt_const
  exact (hsum_cd.of_le (WithTop.coe_le_coe.mpr le_top)).add (contDiff_remIntegral ha hB hm0 N).contDiffAt

lemma hasDerivWithinAt_comp_affine {F : ℝ → ℂ} {L : ℂ} {c d s₀ : ℝ} {s t : Set ℝ}
    (hF : HasDerivWithinAt F L t (c * s₀ - d))
    (hmaps : Set.MapsTo (fun u : ℝ => c * u - d) s t) :
    HasDerivWithinAt (fun u : ℝ => F (c * u - d)) ((c : ℂ) * L) s s₀ := by
  have haff : HasDerivWithinAt (fun u : ℝ => c * u - d) c s s₀ :=
    (by simpa using ((hasDerivAt_id s₀).const_mul c).sub_const d : HasDerivAt _ c s₀).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (F ∘ fun u : ℝ => c * u - d)
      ((ContinuousLinearMap.toSpanSingleton ℝ L) c) s s₀ :=
    HasFDerivWithinAt.comp_hasDerivWithinAt s₀ hF.hasFDerivWithinAt haff hmaps
  simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul] using hcomp

/-- **Exact Jump Theorem (general `m ≥ 2`)**:
    At any rational resonance `τ₀* = (p / q) * τ₁` (`gcd p q = 1`, `p, q ≥ 1`) avoiding the
    finitely many other degree `≤ p + q` delay hyperplanes, `s ↦ shaikhetG A B (update τ 0 s)`
    has exact right-minus-left `(p + q + 1)`-st derivative jump
    `4 * (-1)^(q+1) * q^(p+q+1) * B₀^q * B₁^p`. -/
theorem shaikhetG_exact_jump {m : ℕ} (hm : 2 ≤ m) {A : ℝ} {B τ : Fin m → ℝ}
    (hA : A < 0) (hB : ∑ i : Fin m, |B i| < -A)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hnoncoll : ∀ v : Fin m → ℤ, (∑ i : Fin m, |v i|) ≤ (p + q : ℤ) →
      (v ⟨0, by omega⟩ : ℝ) * (((p : ℝ) / (q : ℝ)) * τ ⟨1, by omega⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (v i : ℝ) * τ i = 0 →
      (∀ i : Fin m, i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ → v i = 0) ∧
      (p : ℤ) * v ⟨0, by omega⟩ + (q : ℤ) * v ⟨1, by omega⟩ = 0) :
    ∃ L : ℝ,
      let s₀ := ((p : ℝ) / (q : ℝ)) * τ ⟨1, by omega⟩
      let jump := 4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) *
        B ⟨0, by omega⟩ ^ q * B ⟨1, by omega⟩ ^ p
      HasDerivWithinAt (iteratedDeriv (p + q) (fun s => shaikhetG A B (Function.update τ ⟨0, by omega⟩ s)))
        (L + jump / 2) (Set.Ioi s₀) s₀ ∧
      HasDerivWithinAt (iteratedDeriv (p + q) (fun s => shaikhetG A B (Function.update τ ⟨0, by omega⟩ s)))
        (L - jump / 2) (Set.Iio s₀) s₀ := by
  set a : ℝ := -A
  have ha : 0 < a := neg_pos.mpr hA
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  set s₀ : ℝ := ((p : ℝ) / (q : ℝ)) * τ i1
  set N : ℕ := p + q + 1
  set G_C : ℝ → ℂ := fun s => ((shaikhetG A B (Function.update τ i0 s) : ℝ) : ℂ)
  set S : ℝ → ℂ := fun s =>
    2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * J a q p ((q : ℝ) * s - (p : ℝ) * τ i1)
  have hreg : ContDiffAt ℝ (N : ℕ∞) (fun s => G_C s - S s) s₀ :=
    shaikhetG_sub_singular_contDiffAt hm hA hB hp hq hcop hnoncoll
  -- Step 2: Differentiate `G_C - S` (p + q) times at `s₀`, getting a differentiable function at `s₀`!
  have hreg_iter_diff : DifferentiableAt ℝ (iteratedDeriv (p + q) (fun s => G_C s - S s)) s₀ :=
    contDiffAt_iteratedDeriv_succ_diff (p + q) hreg
  -- Step 3: Differentiate `S(s) = 2 B₀^q B₁^p J a q p (q * s - p * τ₁)` (p + q) times!
  have hJ_diff : ∀ j < p + q, Differentiable ℝ (iteratedDeriv j (J a q p)) :=
    J_iteratedDeriv_diff ha q p
  have hS_iter : ∀ s : ℝ, iteratedDeriv (p + q) S s =
      2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q) *
        iteratedDeriv (p + q) (J a q p) ((q : ℝ) * s - (p : ℝ) * τ i1) := by
    have hconst_mul : ∀ k : ℕ, ∀ (c : ℂ) (f : ℝ → ℂ),
        (∀ j < k, Differentiable ℝ (iteratedDeriv j f)) →
        ∀ s : ℝ, iteratedDeriv k (fun u => c * f u) s = c * iteratedDeriv k f s := by
      intro k
      induction k with
      | zero => intro c f _ s; simp
      | succ k ih =>
        intro c f hd s
        rw [iteratedDeriv_succ, iteratedDeriv_succ,
          show iteratedDeriv k (fun u => c * f u) = fun u => c * iteratedDeriv k f u from
            funext (ih c f (fun j hj => hd j (by omega)))]
        exact ((hd k (Nat.lt_succ_self k) s).hasDerivAt.const_mul c).deriv
    have haff_diff : ∀ j < p + q, Differentiable ℝ (iteratedDeriv j (fun u : ℝ => J a q p ((q : ℝ) * u - (p : ℝ) * τ i1))) := by
      intro j hj
      have hprev : iteratedDeriv j (fun u : ℝ => J a q p ((q : ℝ) * u - (p : ℝ) * τ i1)) =
          fun u : ℝ => ((q : ℝ) : ℂ) ^ j * iteratedDeriv j (J a q p) ((q : ℝ) * u - (p : ℝ) * τ i1) :=
        funext (iteratedDeriv_comp_affine j (fun r hr => hJ_diff r (by omega)))
      rw [hprev]
      exact ((hJ_diff j hj).comp ((differentiable_id.const_mul (q : ℝ)).sub_const ((p : ℝ) * τ i1))).const_mul (((q : ℝ) : ℂ) ^ j)
    intro s
    have hconst : iteratedDeriv (p + q) S s =
        (2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p) *
          iteratedDeriv (p + q) (fun u : ℝ => J a q p ((q : ℝ) * u - (p : ℝ) * τ i1)) s :=
      hconst_mul (p + q) (2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p)
        (fun u : ℝ => J a q p ((q : ℝ) * u - (p : ℝ) * τ i1)) haff_diff s
    rw [hconst, iteratedDeriv_comp_affine (p + q) hJ_diff s]
    ring
  -- Step 4: Combine one-sided derivatives of `S` and `G_C - S` at `s₀`!
  rcases J_iteratedDeriv_jump_zero ha hq hp with ⟨LJ, hJ_right, hJ_left⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have haff_zero : (q : ℝ) * s₀ - (p : ℝ) * τ i1 = 0 := by
    simp only [s₀]; field_simp [hq_pos.ne']; ring
  have hmaps_right : Set.MapsTo (fun s : ℝ => (q : ℝ) * s - (p : ℝ) * τ i1) (Set.Ioi s₀) (Set.Ioi 0) := by
    intro s hs; rw [Set.mem_Ioi]; rw [Set.mem_Ioi] at hs
    rw [← haff_zero]; nlinarith
  have hmaps_left : Set.MapsTo (fun s : ℝ => (q : ℝ) * s - (p : ℝ) * τ i1) (Set.Iio s₀) (Set.Iio 0) := by
    intro s hs; rw [Set.mem_Iio]; rw [Set.mem_Iio] at hs
    rw [← haff_zero]; nlinarith
  have hJ_right' : HasDerivWithinAt (iteratedDeriv (p + q) (J a q p)) (LJ + (-1 : ℂ) ^ (q + 1))
      (Set.Ioi 0) ((q : ℝ) * s₀ - (p : ℝ) * τ i1) :=
    Eq.subst (motive := fun x => HasDerivWithinAt (iteratedDeriv (p + q) (J a q p)) (LJ + (-1 : ℂ) ^ (q + 1)) (Set.Ioi 0) x)
      haff_zero.symm hJ_right
  have hJ_left' : HasDerivWithinAt (iteratedDeriv (p + q) (J a q p)) (LJ - (-1 : ℂ) ^ (q + 1))
      (Set.Iio 0) ((q : ℝ) * s₀ - (p : ℝ) * τ i1) :=
    Eq.subst (motive := fun x => HasDerivWithinAt (iteratedDeriv (p + q) (J a q p)) (LJ - (-1 : ℂ) ^ (q + 1)) (Set.Iio 0) x)
      haff_zero.symm hJ_left
  have hS_right : HasDerivWithinAt (iteratedDeriv (p + q) S)
      (2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q + 1) * (LJ + (-1 : ℂ) ^ (q + 1)))
      (Set.Ioi s₀) s₀ := by
    rw [show iteratedDeriv (p + q) S = fun s =>
        2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q) *
          iteratedDeriv (p + q) (J a q p) ((q : ℝ) * s - (p : ℝ) * τ i1) from funext hS_iter]
    have hcomp := hasDerivWithinAt_comp_affine hJ_right' hmaps_right
    have hmul := hcomp.const_mul (2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q))
    convert hmul using 1
    rw [pow_succ]; ring
  have hS_left : HasDerivWithinAt (iteratedDeriv (p + q) S)
      (2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q + 1) * (LJ - (-1 : ℂ) ^ (q + 1)))
      (Set.Iio s₀) s₀ := by
    rw [show iteratedDeriv (p + q) S = fun s =>
        2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q) *
          iteratedDeriv (p + q) (J a q p) ((q : ℝ) * s - (p : ℝ) * τ i1) from funext hS_iter]
    have hcomp := hasDerivWithinAt_comp_affine hJ_left' hmaps_left
    have hmul := hcomp.const_mul (2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q))
    convert hmul using 1
    rw [pow_succ]; ring
  -- Since G_C = (G_C - S) + S, locally iteratedDeriv (p+q) G_C = iteratedDeriv (p+q) (G_C - S) + iteratedDeriv (p+q) S!
  have hS_cd_pq : ContDiff ℝ ((p + q : ℕ) : ℕ∞) S :=
    contDiff_const.mul ((J_contDiff_pq ha q p).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  -- Locally near `s₀`, `G_C - S` is C^{p+q}, so `iteratedDeriv (p+q) G_C =ᶠ[𝓝 s₀] iteratedDeriv (p+q) (G_C - S) + iteratedDeriv (p+q) S`!
  have hiter_add_loc : iteratedDeriv (p + q) G_C =ᶠ[𝓝 s₀]
      fun s => iteratedDeriv (p + q) (fun u => G_C u - S u) s + iteratedDeriv (p + q) S s := by
    have hcd_sub : ContDiffAt ℝ ((p + q : ℕ) : ℕ∞) (fun u => G_C u - S u) s₀ :=
      hreg.of_le (by norm_cast; omega)
    have haux : ∀ k : ℕ, ∀ {f g : ℝ → ℂ},
        ContDiffAt ℝ (k : ℕ∞) f s₀ → ContDiffAt ℝ (k : ℕ∞) g s₀ →
        iteratedDeriv k (fun u => f u + g u) =ᶠ[𝓝 s₀] fun s => iteratedDeriv k f s + iteratedDeriv k g s := by
      intro k
      induction k with
      | zero => intro f g _ _; exact Filter.EventuallyEq.of_eq (by ext s; simp)
      | succ k ih =>
        intro f g hf hg
        have heq_k : iteratedDeriv k (fun u => f u + g u) =ᶠ[𝓝 s₀]
            fun s => iteratedDeriv k f s + iteratedDeriv k g s :=
          ih (hf.of_le (by norm_cast; omega)) (hg.of_le (by norm_cast; omega))
        have hf_ev : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ (iteratedDeriv k f) s :=
          contDiffAt_iteratedDeriv_succ_eventually_diff k hf
        have hg_ev : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ (iteratedDeriv k g) s :=
          contDiffAt_iteratedDeriv_succ_eventually_diff k hg
        filter_upwards [heq_k.eventuallyEq_nhds, hf_ev, hg_ev] with s hs hfs hgs
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, hs.deriv_eq]
        exact (hfs.hasDerivAt.add hgs.hasDerivAt).deriv
    have hEq := haux (p + q) hcd_sub hS_cd_pq.contDiffAt
    filter_upwards [hEq] with s hs
    have hrew : (fun u => G_C u - S u + S u) = G_C := by ext u; ring
    rw [hrew] at hs
    exact hs
  have hGC_right : HasDerivWithinAt (iteratedDeriv (p + q) G_C)
      (deriv (iteratedDeriv (p + q) (fun u => G_C u - S u)) s₀ +
       2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q + 1) * (LJ + (-1 : ℂ) ^ (q + 1)))
      (Set.Ioi s₀) s₀ :=
    ((hreg_iter_diff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi s₀)).add hS_right).congr_of_eventuallyEq
      (nhdsWithin_le_nhds hiter_add_loc) hiter_add_loc.self_of_nhds
  have hGC_left : HasDerivWithinAt (iteratedDeriv (p + q) G_C)
      (deriv (iteratedDeriv (p + q) (fun u => G_C u - S u)) s₀ +
       2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q + 1) * (LJ - (-1 : ℂ) ^ (q + 1)))
      (Set.Iio s₀) s₀ :=
    ((hreg_iter_diff.hasDerivAt.hasDerivWithinAt (s := Set.Iio s₀)).add hS_left).congr_of_eventuallyEq
      (nhdsWithin_le_nhds hiter_add_loc) hiter_add_loc.self_of_nhds
  -- Step 5: Project back to ℝ via `Complex.reCLM`!
  have hGC_cd_pq : ContDiffAt ℝ ((p + q : ℕ) : ℕ∞) G_C s₀ := by
    have h1 : ContDiffAt ℝ ((p + q : ℕ) : ℕ∞) (fun u => G_C u - S u + S u) s₀ :=
      (hreg.of_le (by norm_cast; omega)).add hS_cd_pq.contDiffAt
    simpa using h1
  have hre_loc : (fun s => (iteratedDeriv (p + q) G_C s).re) =ᶠ[𝓝 s₀]
      iteratedDeriv (p + q) (fun s => shaikhetG A B (Function.update τ i0 s)) := by
    have haux_re : ∀ k : ℕ, ∀ {f : ℝ → ℂ}, ContDiffAt ℝ (k : ℕ∞) f s₀ →
        (fun s => (iteratedDeriv k f s).re) =ᶠ[𝓝 s₀] iteratedDeriv k (fun s => (f s).re) := by
      intro k
      induction k with
      | zero => intro f _; exact Filter.EventuallyEq.of_eq (by ext s; simp)
      | succ k ih =>
        intro f hf
        have hk := ih (hf.of_le (by norm_cast; omega))
        have hd := contDiffAt_iteratedDeriv_succ_eventually_diff k hf
        filter_upwards [hk.eventuallyEq_nhds, hd] with s hs hds
        rw [iteratedDeriv_succ, iteratedDeriv_succ, ← hs.deriv_eq]
        exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hds.hasDerivAt).deriv).symm
    have h := haux_re (p + q) hGC_cd_pq
    simpa [G_C] using h
  set L_C : ℂ := deriv (iteratedDeriv (p + q) (fun u => G_C u - S u)) s₀ +
    2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q + 1) * LJ
  set J_R : ℝ := 4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) * B i0 ^ q * B i1 ^ p
  refine ⟨L_C.re, ?_, ?_⟩
  · have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s₀ hGC_right).congr_of_eventuallyEq
      (nhdsWithin_le_nhds hre_loc.symm) hre_loc.symm.self_of_nhds
    convert h using 1
    simp only [Complex.reCLM_apply]
    have hsplit : deriv (iteratedDeriv (p + q) (fun u => G_C u - S u)) s₀ +
        2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q + 1) * (LJ + (-1 : ℂ) ^ (q + 1)) =
        L_C + (((J_R / 2 : ℝ) : ℂ)) := by
      simp only [L_C, J_R]; push_cast; ring
    rw [hsplit, Complex.add_re L_C _, Complex.ofReal_re]
  · have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s₀ hGC_left).congr_of_eventuallyEq
      (nhdsWithin_le_nhds hre_loc.symm) hre_loc.symm.self_of_nhds
    convert h using 1
    simp only [Complex.reCLM_apply]
    have hsplit : deriv (iteratedDeriv (p + q) (fun u => G_C u - S u)) s₀ +
        2 * (B i0 : ℂ) ^ q * (B i1 : ℂ) ^ p * ((q : ℝ) : ℂ) ^ (p + q + 1) * (LJ - (-1 : ℂ) ^ (q + 1)) =
        L_C - (((J_R / 2 : ℝ) : ℂ)) := by
      simp only [L_C, J_R]; push_cast; ring
    rw [hsplit, Complex.sub_re, Complex.ofReal_re]

/-- If a function `g : ℝ → ℝ` has unequal right and left derivatives at `s₀`, it is not differentiable at `s₀`. -/
lemma not_differentiableAt_of_jump {g : ℝ → ℝ} {s₀ d₁ d₂ : ℝ}
    (h1 : HasDerivWithinAt g d₁ (Set.Ioi s₀) s₀)
    (h2 : HasDerivWithinAt g d₂ (Set.Iio s₀) s₀)
    (hne : d₁ ≠ d₂) : ¬ DifferentiableAt ℝ g s₀ := by
  intro hd
  have h1' := hd.hasDerivAt.hasDerivWithinAt (s := Set.Ioi s₀)
  have h2' := hd.hasDerivAt.hasDerivWithinAt (s := Set.Iio s₀)
  have e1 : d₁ = deriv g s₀ :=
    (HasDerivWithinAt.derivWithin h1 (uniqueDiffWithinAt_Ioi s₀)).symm.trans
      (HasDerivWithinAt.derivWithin h1' (uniqueDiffWithinAt_Ioi s₀))
  have e2 : d₂ = deriv g s₀ :=
    (HasDerivWithinAt.derivWithin h2 (uniqueDiffWithinAt_Iio s₀)).symm.trans
      (HasDerivWithinAt.derivWithin h2' (uniqueDiffWithinAt_Iio s₀))
  exact hne (e1.trans e2.symm)

/-! ## Section 8: Capstone Theorems for `m = 2` and General `m ≥ 2` -/

lemma shaikhetG2_update (A B₁ B₂ τ₁ τ₂ s : ℝ) :
    shaikhetG A ![B₁, B₂] (Function.update ![τ₁, τ₂] ⟨0, by omega⟩ s) = shaikhetG2 A B₁ B₂ s τ₂ := by
  unfold shaikhetG2
  congr 1
  ext i
  fin_cases i <;> simp

/-- **Theorem 1 (Exact Jump Formula for `m = 2`)**:
    For every `A < 0`, `|B₁| + |B₂| < -A`, `τ₂ > 0`, and coprime positive integers `p, q ≥ 1`,
    the `(p + q)`-th derivative of `τ₁ ↦ G₂(A, B₁, B₂, τ₁, τ₂)` has exact right-minus-left
    derivative jump `4 * (-1)^(q+1) * q^(p+q+1) * B₁^q * B₂^p` at `τ₁ = (p / q) * τ₂`. -/
theorem shaikhetG2_exact_jump {A B₁ B₂ τ₂ : ℝ}
    (hA : A < 0) (hB : |B₁| + |B₂| < -A) (hτ₂ : 0 < τ₂)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ∃ L : ℝ,
      let s₀ := ((p : ℝ) / (q : ℝ)) * τ₂
      let jump := 4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) * B₁ ^ q * B₂ ^ p
      HasDerivWithinAt (iteratedDeriv (p + q) (fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂))
        (L + jump / 2) (Set.Ioi s₀) s₀ ∧
      HasDerivWithinAt (iteratedDeriv (p + q) (fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂))
        (L - jump / 2) (Set.Iio s₀) s₀ := by
  have hBsum : ∑ i : Fin 2, |![B₁, B₂] i| < -A := by
    simpa [Fin.sum_univ_two] using hB
  have hnoncoll : ∀ v : Fin 2 → ℤ, (∑ i : Fin 2, |v i|) ≤ (p + q : ℤ) →
      (v ⟨0, by omega⟩ : ℝ) * (((p : ℝ) / (q : ℝ)) * ![0, τ₂] ⟨1, by omega⟩) +
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (v i : ℝ) * ![0, τ₂] i = 0 →
      (∀ i : Fin 2, i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ → v i = 0) ∧
      (p : ℤ) * v ⟨0, by omega⟩ + (q : ℤ) * v ⟨1, by omega⟩ = 0 := by
    intro v _ hzero
    refine ⟨fun i hi0 hi1 => by fin_cases i <;> contradiction, ?_⟩
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    change (v 0 : ℝ) * (((p : ℝ) / (q : ℝ)) * ![0, τ₂] 1) +
        ∑ i ∈ Finset.univ.erase (0 : Fin 2), (v i : ℝ) * ![0, τ₂] i = 0 at hzero
    rw [herase, Finset.sum_singleton] at hzero
    change (v 0 : ℝ) * (((p : ℝ) / (q : ℝ)) * τ₂) + (v 1 : ℝ) * τ₂ = 0 at hzero
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((p : ℝ) * (v 0 : ℝ) + (q : ℝ) * (v 1 : ℝ)) * τ₂ = 0 := by
      have h1 : ((v 0 : ℝ) * ((p : ℝ) / (q : ℝ)) + (v 1 : ℝ)) * τ₂ = 0 := by linarith
      have h2 := congr_arg (· * (q : ℝ)) h1
      simp only [zero_mul] at h2
      have h3 : ((v 0 : ℝ) * ((p : ℝ) / (q : ℝ)) + (v 1 : ℝ)) * τ₂ * (q : ℝ) =
          ((p : ℝ) * (v 0 : ℝ) + (q : ℝ) * (v 1 : ℝ)) * τ₂ := by field_simp [hq_ne]
      linarith
    have hreal : (p : ℝ) * (v 0 : ℝ) + (q : ℝ) * (v 1 : ℝ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hτ₂.ne'
    exact_mod_cast hreal
  rcases shaikhetG_exact_jump (m := 2) le_rfl (A := A) (B := ![B₁, B₂]) (τ := ![0, τ₂])
    hA hBsum hp hq hcop hnoncoll with ⟨L, hR, hL⟩
  have hfun : (fun s => shaikhetG A ![B₁, B₂] (Function.update ![0, τ₂] ⟨0, by omega⟩ s)) =
      fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂ := funext (shaikhetG2_update A B₁ B₂ 0 τ₂)
  rw [hfun] at hR hL
  exact ⟨L, hR, hL⟩

/-- **Theorem 2 (Failure of `C^{p+q+1}` Smoothness at Every Rational Resonance for `m = 2`)**:
    Whenever `B₁ ≠ 0` and `B₂ ≠ 0`, `τ₁ ↦ G₂(A, B₁, B₂, τ₁, τ₂)` is NOT `ContDiffAt ℝ (p + q + 1)`
    at `τ₁ = (p / q) * τ₂` (and hence NOT `C^∞` there). -/
theorem shaikhetG2_not_contDiffAt_rational {A B₁ B₂ τ₂ : ℝ}
    (hA : A < 0) (hB : |B₁| + |B₂| < -A) (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hτ₂ : 0 < τ₂)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ¬ ContDiffAt ℝ ((p + q + 1 : ℕ) : ℕ∞) (fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂) (((p : ℝ) / (q : ℝ)) * τ₂) := by
  intro hcd
  have hdiff : DifferentiableAt ℝ (iteratedDeriv (p + q) (fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂))
      (((p : ℝ) / (q : ℝ)) * τ₂) :=
    contDiffAt_iteratedDeriv_succ_diff (p + q) hcd
  rcases shaikhetG2_exact_jump hA hB hτ₂ hp hq hcop with ⟨L, hR, hL⟩
  have hjump_ne : 4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) * B₁ ^ q * B₂ ^ p ≠ 0 := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ hq0)) (pow_ne_zero _ hB₁)) (pow_ne_zero _ hB₂)
  have hne : L + (4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) * B₁ ^ q * B₂ ^ p) / 2 ≠
      L - (4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) * B₁ ^ q * B₂ ^ p) / 2 := by
    intro heq; apply hjump_ne; linarith
  exact not_differentiableAt_of_jump hR hL hne hdiff

/-- Existence of a coprime positive rational `p / q` in any nonempty open interval `(a, b) ⊂ (0, ∞)`. -/
lemma exists_coprime_rat_in_Ioo {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ u < (p : ℝ) / (q : ℝ) ∧ (p : ℝ) / (q : ℝ) < v := by
  rcases exists_rat_btwn huv with ⟨r, hur, hrv⟩
  have hr_pos : (0 : ℚ) < r := by
    have : ((0 : ℚ) : ℝ) < (r : ℝ) := by simpa using hu.trans hur
    exact_mod_cast this
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  refine ⟨r.num.toNat, r.den, by omega, r.den_pos, ?_, ?_, ?_⟩
  · have hEq : r.num.natAbs = r.num.toNat := by omega
    rw [← hEq]; exact r.reduced
  · have hcast : ((r.num.toNat : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      rw [Rat.cast_def]
      congr 1; exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    rw [hcast]; exact hur
  · have hcast : ((r.num.toNat : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      rw [Rat.cast_def]
      congr 1; exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    rw [hcast]; exact hrv

/-- **Theorem 3 (Nowhere Locally `C^∞` on `(0, ∞)` for `m = 2`)**:
    For every `A < 0`, `|B₁| + |B₂| < -A` with `B₁ ≠ 0`, `B₂ ≠ 0`, `τ₂ > 0`, and EVERY
    nonempty open interval `(u, v) ⊂ (0, ∞)`, `τ₁ ↦ G₂(A, B₁, B₂, τ₁, τ₂)` is NOT `C^∞` on `(u, v)`. -/
theorem shaikhetG2_not_contDiffOn_Ioo {A B₁ B₂ τ₂ u v : ℝ}
    (hA : A < 0) (hB : |B₁| + |B₂| < -A) (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hτ₂ : 0 < τ₂)
    (hu : 0 < u) (huv : u < v) :
    ¬ ContDiffOn ℝ (⊤ : ℕ∞) (fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂) (Set.Ioo u v) := by
  intro hcd
  have hdiv : u / τ₂ < v / τ₂ := div_lt_div_of_pos_right huv hτ₂
  rcases exists_coprime_rat_in_Ioo (div_pos hu hτ₂) hdiv with ⟨p, q, hp, hq, hcop, hlo, hhi⟩
  have hs_mem : ((p : ℝ) / (q : ℝ)) * τ₂ ∈ Set.Ioo u v :=
    ⟨(div_lt_iff₀ hτ₂).mp hlo, (lt_div_iff₀ hτ₂).mp hhi⟩
  have hcdAt : ContDiffAt ℝ (⊤ : ℕ∞) (fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂) (((p : ℝ) / (q : ℝ)) * τ₂) :=
    hcd.contDiffAt (isOpen_Ioo.mem_nhds hs_mem)
  exact shaikhetG2_not_contDiffAt_rational hA hB hB₁ hB₂ hτ₂ hp hq hcop (hcdAt.of_le (WithTop.coe_le_coe.mpr le_top))

/-- **Theorem 4 (Impossibility of Any Elementary / Analytic / Finite Piecewise-Smooth Formula)**:
    No function `F : ℝ → ℝ` that is `C^∞` on even a single nonempty open subinterval
    `(u', v') ⊆ (u, v)` can agree with `τ₁ ↦ G₂(A, B₁, B₂, τ₁, τ₂)` on `(u, v)`. -/
theorem shaikhetG2_no_locally_smooth_closed_form {A B₁ B₂ τ₂ u v u' v' : ℝ}
    (hA : A < 0) (hB : |B₁| + |B₂| < -A) (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hτ₂ : 0 < τ₂)
    (hu : 0 < u) (hsub : Set.Ioo u' v' ⊆ Set.Ioo u v) (huv' : u' < v')
    {F : ℝ → ℝ} (hagree : Set.EqOn F (fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂) (Set.Ioo u v)) :
    ¬ ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo u' v') := by
  intro hF
  have hu' : 0 < u' := by
    have hmid : (u' + v') / 2 ∈ Set.Ioo u' v' := ⟨by linarith, by linarith⟩
    have hle : u ≤ u' := by
      by_contra hlt; push Not at hlt
      -- u' < u, pick x in Ioo u' (min u v') ⊆ Ioo u' v' ⊆ Ioo u v
      have h1 : u' < min u v' := lt_min hlt huv'
      have hx : (u' + min u v') / 2 ∈ Set.Ioo u' v' :=
        ⟨by linarith, lt_of_lt_of_le (by linarith) (min_le_right u v')⟩
      have hx' := (hsub hx).1
      have : (u' + min u v') / 2 < u := lt_of_lt_of_le (by linarith) (min_le_left u v')
      linarith
    linarith
  have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ₁ => shaikhetG2 A B₁ B₂ τ₁ τ₂) (Set.Ioo u' v') :=
    hF.congr (fun x hx => (hagree (hsub hx)).symm)
  exact shaikhetG2_not_contDiffOn_Ioo hA hB hB₁ hB₂ hτ₂ hu' huv' hG_cd

/-- Avoiding finitely many proper linear hyperplanes in an open ball in `ℝ^k`. -/
lemma exists_point_avoiding_finset_hyperplanes {k : ℕ}
    (S : Finset (Fin k → ℝ)) (hS : ∀ w ∈ S, w ≠ 0)
    (x₀ : Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Metric.ball x₀ r, ∀ w ∈ S, (∑ i : Fin k, w i * x i) ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing x₀ r with
  | empty => exact ⟨x₀, Metric.mem_ball_self hr, by simp⟩
  | @insert w₀ S hw₀ ih =>
    have hw0_ne : w₀ ≠ 0 := hS w₀ (Finset.mem_insert_self w₀ S)
    have hS' : ∀ w ∈ S, w ≠ 0 := fun w hw => hS w (Finset.mem_insert_of_mem hw)
    rcases ih hS' x₀ hr with ⟨x₁, hx₁_ball, hx₁_avoid⟩
    by_cases hhit : (∑ i : Fin k, w₀ i * x₁ i) ≠ 0
    · refine ⟨x₁, hx₁_ball, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hmem
      · exact hhit
      · exact hx₁_avoid w hmem
    · push Not at hhit
      -- Pick a coordinate `j` where `w₀ j ≠ 0` and perturb `x₁` slightly along `e_j`!
      have hexj : ∃ j : Fin k, w₀ j ≠ 0 := by
        by_contra hall; push Not at hall; exact hw0_ne (funext hall)
      rcases hexj with ⟨j, hj⟩
      -- Since S is finite and x₁ avoids every hyperplane in S, there is a small radius δ > 0
      -- such that the ball B(x₁, δ) ⊆ B(x₀, r) still avoids every hyperplane in S!
      have hopen_S : IsOpen {x : Fin k → ℝ | ∀ w ∈ S, (∑ i : Fin k, w i * x i) ≠ 0} := by
        have : {x : Fin k → ℝ | ∀ w ∈ S, (∑ i : Fin k, w i * x i) ≠ 0} =
            ⋂ w ∈ S, (fun x : Fin k → ℝ => ∑ i : Fin k, w i * x i) ⁻¹' {0}ᶜ := by
          ext x; simp
        rw [this]
        refine isOpen_biInter_finset fun w _ => isOpen_compl_singleton.preimage ?_
        exact cont_finset_sum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
      have hopen_inter : IsOpen (Metric.ball x₀ r ∩ {x : Fin k → ℝ | ∀ w ∈ S, (∑ i : Fin k, w i * x i) ≠ 0}) :=
        Metric.isOpen_ball.inter hopen_S
      rcases Metric.isOpen_iff.mp hopen_inter x₁ ⟨hx₁_ball, hx₁_avoid⟩ with ⟨δ, hδ, hδ_sub⟩
      set x₂ : Fin k → ℝ := Function.update x₁ j (x₁ j + δ / 2)
      have hx₂_dist : dist x₂ x₁ < δ := by
        rw [dist_pi_lt_iff hδ]
        intro i
        by_cases hij : i = j
        · subst hij
          simp only [x₂, Function.update_self, Real.dist_eq]
          rw [show x₁ i + δ / 2 - x₁ i = δ / 2 by ring, abs_of_pos (half_pos hδ)]
          linarith
        · simp [x₂, Function.update_of_ne hij, hδ]
      have hx₂_mem := hδ_sub (Metric.mem_ball.mpr hx₂_dist)
      refine ⟨x₂, hx₂_mem.1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hmem
      · have hval : ∑ i : Fin k, w i * x₂ i = (∑ i : Fin k, w i * x₁ i) + w j * (δ / 2) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, w i * x₂ i =
              ∑ i ∈ Finset.univ.erase j, w i * x₁ i :=
            Finset.sum_congr rfl fun i hi => by simp [x₂, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hrest]; simp only [x₂, Function.update_self]; ring
        rw [hval, hhit, zero_add]
        exact mul_ne_zero hj (half_pos hδ).ne'
      · exact hx₂_mem.2 w hmem

/-- **Theorem 5 (Complete General-`m` Negative Resolution, all `m ≥ 2` and all nonzero `B`)**:
    For EVERY `m ≥ 2`, `A < 0`, `B : Fin m → ℝ` with `∑ |B i| < -A`, `B 0 ≠ 0`, `B 1 ≠ 0`,
    and EVERY nonempty open subset `U ⊆ (Fin m → ℝ)` containing at least one positive delay
    tuple `τ* ∈ U` (with `τ* 0 > 0`, `τ* 1 > 0`), `τ ↦ shaikhetG A B τ` is NOT `C^∞` on `U`. -/
theorem shaikhetG_multi_not_contDiffOn_open {m : ℕ} (hm : 2 ≤ m) {A : ℝ} {B : Fin m → ℝ}
    (hA : A < 0) (hB : ∑ i : Fin m, |B i| < -A)
    (hB0 : B ⟨0, by omega⟩ ≠ 0) (hB1 : B ⟨1, by omega⟩ ≠ 0)
    {U : Set (Fin m → ℝ)} (hUopen : IsOpen U) {τ_init : Fin m → ℝ}
    (hτ_mem : τ_init ∈ U) (hτ0 : 0 < τ_init ⟨0, by omega⟩) (hτ1 : 0 < τ_init ⟨1, by omega⟩) :
    ¬ ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => shaikhetG A B τ) U := by
  intro hcd
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  rcases Metric.isOpen_iff.mp hUopen τ_init hτ_mem with ⟨r, hr, hr_sub⟩
  -- Pick a coprime positive rational p / q such that (p / q) * τ_init i1 is within r / 2 of τ_init i0
  set ε : ℝ := min (r / 2) (τ_init i0 / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (half_pos hτ0)
  have hlo : 0 < (τ_init i0 - ε) / τ_init i1 := div_pos (by have := min_le_right (r / 2) (τ_init i0 / 2); linarith) hτ1
  have hlt : (τ_init i0 - ε) / τ_init i1 < (τ_init i0 + ε) / τ_init i1 :=
    div_lt_div_of_pos_right (by linarith) hτ1
  rcases exists_coprime_rat_in_Ioo hlo hlt with ⟨p, q, hp, hq, hcop, hplo, hphi⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs0_dist : |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0| < r / 2 := by
    have h1 : τ_init i0 - ε < ((p : ℝ) / (q : ℝ)) * τ_init i1 := (div_lt_iff₀ hτ1).mp hplo
    have h2 : ((p : ℝ) / (q : ℝ)) * τ_init i1 < τ_init i0 + ε := (lt_div_iff₀ hτ1).mp hphi
    rw [abs_lt]
    have hle : ε ≤ r / 2 := min_le_left _ _
    constructor <;> linarith
  -- Now perturb the remaining (m - 1) coordinates τ' = (τ₁, ..., τ_{m-1}) inside a small ball
  -- of radius δ > 0 around (τ_init 1, ..., τ_init (m-1)) so that:
  -- (a) the reconstructed tuple τ_res(τ') with τ₀ = (p/q) τ₁ lies in B(τ_init, r) ⊆ U, AND
  -- (b) τ_res(τ') avoids ALL finitely many non-proportional integer vectors v with ∑ |v i| ≤ p + q!
  set k : ℕ := m - 1
  have hk_eq : k + 1 = m := by omega
  let tailOf : (Fin m → ℝ) → (Fin k → ℝ) := fun τ j => τ ⟨j.1 + 1, by omega⟩
  let recon : (Fin k → ℝ) → (Fin m → ℝ) := fun y i =>
    if h0 : i.1 = 0 then ((p : ℝ) / (q : ℝ)) * y ⟨0, by omega⟩
    else y ⟨i.1 - 1, by omega⟩
  have hrecon_init_dist : ∀ y : Fin k → ℝ,
      dist y (tailOf τ_init) < min (r / 2) ((r / 2 - |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0|) / ((p : ℝ) / (q : ℝ))) →
      recon y ∈ Metric.ball τ_init r := by
    intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    have hδ1 : 0 < r / 2 := half_pos hr
    have hδ2 : 0 < (r / 2 - |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0|) / ((p : ℝ) / (q : ℝ)) :=
      div_pos (by linarith) (div_pos (Nat.cast_pos.mpr (by omega)) hq_pos)
    have hy1 : dist y (tailOf τ_init) < r / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : dist y (tailOf τ_init) <
        (r / 2 - |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0|) / ((p : ℝ) / (q : ℝ)) :=
      lt_of_lt_of_le hy (min_le_right _ _)
    intro i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = i0 := Fin.ext hi0
      subst hi_eq
      simp only [recon, Real.dist_eq]
      have hy0 : |y ⟨0, by omega⟩ - τ_init i1| <
          (r / 2 - |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0|) / ((p : ℝ) / (q : ℝ)) := by
        have := (dist_pi_lt_iff hδ2).mp hy2 ⟨0, by omega⟩
        simpa [tailOf, i1, Real.dist_eq] using this
      have hpq_pos : 0 < (p : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hq_pos
      have hmul_lt : ((p : ℝ) / (q : ℝ)) * |y ⟨0, by omega⟩ - τ_init i1| <
          r / 2 - |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0| := by
        rwa [lt_div_iff₀' hpq_pos] at hy0
      calc |((p : ℝ) / (q : ℝ)) * y ⟨0, by omega⟩ - τ_init i0|
          = |((p : ℝ) / (q : ℝ)) * (y ⟨0, by omega⟩ - τ_init i1) +
             (((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0)| := by congr 1; ring
        _ ≤ |((p : ℝ) / (q : ℝ)) * (y ⟨0, by omega⟩ - τ_init i1)| +
            |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0| := abs_add_le _ _
        _ = ((p : ℝ) / (q : ℝ)) * |y ⟨0, by omega⟩ - τ_init i1| +
            |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0| := by rw [abs_mul, abs_of_pos hpq_pos]
        _ < r / 2 := by linarith
        _ < r := by linarith
    · simp only [recon]
      split_ifs
      have := (dist_pi_lt_iff hδ1).mp hy1 ⟨i.1 - 1, by omega⟩
      have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      simp only [tailOf, hidx] at this
      linarith
  -- Construct the finite set of nonzero linear functionals on ℝ^k from integer vectors v with ∑ |v i| ≤ p + q
  -- that fail the condition `(∀ i ≥ 2, v i = 0) ∧ p * v 0 + q * v 1 = 0`.
  set B_int : Finset ℤ := Finset.Icc (-(p + q : ℤ)) (p + q : ℤ)
  set V_all : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ : Fin m => B_int)
  let redVec : (Fin m → ℤ) → (Fin k → ℝ) := fun v j =>
    if j.1 = 0 then (v i0 : ℝ) * ((p : ℝ) / (q : ℝ)) + (v i1 : ℝ)
    else (v ⟨j.1 + 1, by omega⟩ : ℝ)
  classical
  set S_bad : Finset (Fin k → ℝ) :=
    (V_all.filter fun v => ¬ ((∀ i : Fin m, i ≠ i0 → i ≠ i1 → v i = 0) ∧ (p : ℤ) * v i0 + (q : ℤ) * v i1 = 0)).image redVec
  have hS_ne : ∀ w ∈ S_bad, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv_mem, rfl⟩
    have hv_not := (Finset.mem_filter.mp hv_mem).2
    intro hzero
    apply hv_not
    constructor
    · intro i hi0 hi1
      have hi_ge : 1 ≤ i.1 - 1 := by
        have h0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        have h1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
        omega
      have hj0 : (⟨i.1 - 1, by omega⟩ : Fin k).1 ≠ 0 := by dsimp only; omega
      have hcoord := congr_fun hzero ⟨i.1 - 1, by omega⟩
      simp only [redVec, ite_eq_right_iff.mpr fun h => absurd h hj0, Pi.zero_apply] at hcoord
      have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      rw [hidx] at hcoord
      exact_mod_cast hcoord
    · have hcoord := congr_fun hzero ⟨0, by omega⟩
      simp only [redVec, ite_eq_left_iff.mpr fun h => absurd rfl h, Pi.zero_apply] at hcoord
      have hmul : (p : ℝ) * (v i0 : ℝ) + (q : ℝ) * (v i1 : ℝ) = 0 := by
        have h1 := congr_arg (· * (q : ℝ)) hcoord
        simp only [zero_mul] at h1
        have h2 : ((v i0 : ℝ) * ((p : ℝ) / (q : ℝ)) + (v i1 : ℝ)) * (q : ℝ) =
            (p : ℝ) * (v i0 : ℝ) + (q : ℝ) * (v i1 : ℝ) := by field_simp [hq_pos.ne']
        linarith
      exact_mod_cast hmul
  set r_y : ℝ := min (r / 2) ((r / 2 - |((p : ℝ) / (q : ℝ)) * τ_init i1 - τ_init i0|) / ((p : ℝ) / (q : ℝ)))
  have hr_y : 0 < r_y := lt_min (half_pos hr) (div_pos (by linarith) (div_pos (Nat.cast_pos.mpr (by omega)) hq_pos))
  rcases exists_point_avoiding_finset_hyperplanes S_bad hS_ne (tailOf τ_init) hr_y with ⟨y_star, hy_ball, hy_avoid⟩
  set τ_star : Fin m → ℝ := recon y_star
  have hτ_star_U : τ_star ∈ U := hr_sub (hrecon_init_dist y_star (Metric.mem_ball.mp hy_ball))
  -- Verify hnoncoll for τ_star!
  have hnoncoll : ∀ v : Fin m → ℤ, (∑ i : Fin m, |v i|) ≤ (p + q : ℤ) →
      (v i0 : ℝ) * (((p : ℝ) / (q : ℝ)) * τ_star i1) +
        ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ_star i = 0 →
      (∀ i : Fin m, i ≠ i0 → i ≠ i1 → v i = 0) ∧
      (p : ℤ) * v i0 + (q : ℤ) * v i1 = 0 := by
    intro v hv_sum hzero
    by_contra hbad
    have hv_in : v ∈ V_all := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hle : |v i| ≤ ∑ j : Fin m, |v j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
      have habs : |v i| ≤ (p + q : ℤ) := hle.trans hv_sum
      exact abs_le.mp habs
    have hw_in : redVec v ∈ S_bad := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_in, hbad⟩, rfl⟩
    have hdot_eq : (∑ j : Fin k, redVec v j * y_star j) =
        (v i0 : ℝ) * (((p : ℝ) / (q : ℝ)) * τ_star i1) +
          ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ_star i := by
      have hτ_i1 : τ_star i1 = y_star ⟨0, by omega⟩ := by
        simp [τ_star, recon, i1]
      rw [hτ_i1]
      -- Reindex `Finset.univ.erase i0` via `j : Fin k ↦ ⟨j.1 + 1, _⟩`
      have hreindex : ∑ i ∈ Finset.univ.erase i0, (v i : ℝ) * τ_star i =
          ∑ j : Fin k, (v ⟨j.1 + 1, by omega⟩ : ℝ) * y_star j := by
        refine (Finset.sum_bij (fun (j : Fin k) _ => (⟨j.1 + 1, by omega⟩ : Fin m))
          ?_ ?_ ?_ ?_).symm
        · intro j _; rw [Finset.mem_erase]; exact ⟨by intro h; simp [i0, Fin.ext_iff] at h, Finset.mem_univ _⟩
        · intro j₁ _ j₂ _ h; ext; simp [Fin.ext_iff] at h; omega
        · intro i hi
          have hi0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        · intro j _
          simp [τ_star, recon]
      rw [hreindex, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
      have hrest : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), redVec v j * y_star j =
          ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (v ⟨j.1 + 1, by omega⟩ : ℝ) * y_star j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j.1 ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
        simp [redVec, ite_eq_right_iff.mpr fun h => absurd h hj0]
      rw [hrest]
      simp only [redVec, ite_eq_left_iff.mpr fun h => absurd rfl h, i1]
      ring
    exact hy_avoid (redVec v) hw_in (hdot_eq.trans hzero)
  -- Since `shaikhetG A B` is C^∞ on open `U`, its 1D slice `s ↦ shaikhetG A B (update τ_star i0 s)` is C^∞ at `s₀ = τ_star i0`!
  set s₀ : ℝ := ((p : ℝ) / (q : ℝ)) * τ_star i1
  have hupd_s₀ : Function.update τ_star i0 s₀ = τ_star := by
    ext i
    by_cases hi : i = i0
    · subst hi; simp [s₀, τ_star, recon, i0, i1]
    · simp [Function.update_of_ne hi]
  have hslice_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => shaikhetG A B (Function.update τ_star i0 s)) s₀ := by
    have hupd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => Function.update τ_star i0 s) s₀ := by
      rw [contDiffAt_pi]
      intro i
      by_cases hi : i = i0
      · subst hi; simp_rw [Function.update_self]; exact contDiffAt_id
      · simp_rw [Function.update_of_ne hi]; exact contDiffAt_const
    have hU_nhds : U ∈ 𝓝 (Function.update τ_star i0 s₀) := by
      rw [hupd_s₀]; exact hUopen.mem_nhds hτ_star_U
    exact (hcd.contDiffAt hU_nhds).comp s₀ hupd_cd
  have hdiff : DifferentiableAt ℝ (iteratedDeriv (p + q) (fun s => shaikhetG A B (Function.update τ_star i0 s))) s₀ :=
    contDiffAt_iteratedDeriv_succ_diff (p + q) (hslice_cd.of_le (WithTop.coe_le_coe.mpr le_top))
  rcases shaikhetG_exact_jump hm hA hB hp hq hcop hnoncoll with ⟨L, hR, hL⟩
  have hjump_ne : 4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) * B i0 ^ q * B i1 ^ p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ hq_pos.ne')) (pow_ne_zero _ hB0)) (pow_ne_zero _ hB1)
  have hne : L + (4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) * B i0 ^ q * B i1 ^ p) / 2 ≠
      L - (4 * (-1 : ℝ) ^ (q + 1) * (q : ℝ) ^ (p + q + 1) * B i0 ^ q * B i1 ^ p) / 2 := by
    intro heq; apply hjump_ne; linarith
  exact not_differentiableAt_of_jump hR hL hne hdiff

end ShaikhetIntegral
