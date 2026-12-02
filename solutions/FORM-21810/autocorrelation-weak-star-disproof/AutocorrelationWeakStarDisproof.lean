import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Complete Disproof of Conjecture 4.1 (and Definition 4.2 Ill-Posedness + Besicovitch Repair) of Terauds (2013) (`FORM-21810`)

This file completely resolves **Conjecture 4.1** and **Definition 4.2** of:

> Venta Terauds,
> *The Inverse Problem of Pure Point Diffraction — Examples and Open Questions*,
> *Journal of Statistical Physics* **152** (2013), 954–968 (`arXiv:1303.3260v2`).

## Main Results

1. **`conjecture41_disproof_all_dimensions` (Disproof of Conjecture 4.1 in EVERY dimension $d \ge 1$):**
   On `E := EuclideanSpace ℝ (Fin d)` (for any $d \ge 1$) with standard Lebesgue measure `volume`
   and Euclidean closed balls `Metric.closedBall 0 R`, the sequence of strictly positive measures
   $$\mu_n := (1 + \mathbf{1}_{\|x\|_2 \ge n})\,\lambda_{\mathbb{R}^d}$$
   is uniformly translation bounded, converges weak-$\ast$ in $\mathcal{S}(\mathbb{R}^d)'$ to the
   translation-bounded measure $\mu = \lambda_{\mathbb{R}^d}$, and each $\mu_n$ possesses a unique
   natural autocorrelation $\gamma_n = \mu_n \circledast \widetilde{\mu_n} = 4\,\lambda_{\mathbb{R}^d}$,
   whereas $\gamma = \mu \circledast \widetilde{\mu} = \lambda_{\mathbb{R}^d}$. For an explicit
   nonnegative smooth compactly supported Schwartz function $\varphi \in \mathcal{S}(\mathbb{R}^d)$
   with $\int \varphi > 0$,
   $$\lim_{n \to \infty} (\mu_n \circledast \widetilde{\mu_n})(\varphi) = 4 \int \varphi \neq \int \varphi = (\mu \circledast \widetilde{\mu})(\varphi).$$

2. **`definition42_ill_defined_all_dimensions` (Ill-Posedness of Definition 4.2 in EVERY dimension $d \ge 1$):**
   Two uniformly translation-bounded sequences of strictly positive measures ($\mu_n$ and the constant
   sequence $\nu_n \equiv \lambda_{\mathbb{R}^d}$) converge weak-$\ast$ in $\mathcal{S}(\mathbb{R}^d)'$
   to the exact same limit $\lambda_{\mathbb{R}^d}$, yet their autocorrelation limits disagree
   ($4\,\lambda_{\mathbb{R}^d} \neq \lambda_{\mathbb{R}^d}$).

3. **`conjecture41_disproof_smooth_periodic_1d` (Strictly Positive $C^\infty$ Periodic Counterexample):**
   Even restricting to strictly positive, $C^\infty$, $2\pi(n+1)$-periodic, locally uniformly
   convergent, finite-Bragg-spectrum measures $\mu_n := \bigl(2 - \cos(x / (n + 1))\bigr)\,dx$ on $\mathbb{R}$
   (with zero defect pushed to spatial infinity), $\mu_n \to \lambda$ weak-$\ast$ in $\mathcal{S}(\mathbb{R})'$
   while $\gamma_n = \bigl(4 + \tfrac{1}{2}\cos(x / (n + 1))\bigr)\,dx \to \tfrac{9}{2}\lambda \neq \lambda = \gamma$.

4. **`conjecture41_disproof_delone_dirac_comb_1d` (Purely Atomic Unweighted Delone-Set Dirac Comb Counterexample):**
   Even restricting to purely atomic, positive, unweighted, pure-point-diffractive Dirac combs
   supported on Delone sets $\mu_n := \delta_{\mathbb{Z}} + \sum_{|k| \ge n} \delta_{k + 1/2}$ on $\mathbb{R}$,
   $\mu_n$ is uniformly translation bounded, $\mu_n \to \delta_{\mathbb{Z}}$ weak-$\ast$ in $\mathcal{S}(\mathbb{R})'$,
   $\mu_n \circledast \widetilde{\mu_n} = 2\,\delta_{\frac{1}{2}\mathbb{Z}}$ while
   $\delta_{\mathbb{Z}} \circledast \widetilde{\delta_{\mathbb{Z}}} = \delta_{\mathbb{Z}}$,
   and on a smooth bump $\varphi \in \mathcal{S}(\mathbb{R})$ supported in $(-1/4, 1/4)$ with $\varphi(0) = 1$,
   $$\lim_{n \to \infty} (\mu_n \circledast \widetilde{\mu_n})(\varphi) = 2 \neq 1 = (\delta_{\mathbb{Z}} \circledast \widetilde{\delta_{\mathbb{Z}}})(\varphi).$$

5. **`volumeAvgAutocorr_besicovitch_bound`, `besicovitch_autocorr_continuity_repair`, and
   `uniform_autocorr_continuity_repair` (Positive Repair Theorem in ALL dimensions $d \ge 1$):**
   We establish the quantitative stability bound
   $$\bigl|\mathrm{VolumeAvgAutocorr}(\mu_n, R, f) - \mathrm{VolumeAvgAutocorr}(\mu, R, f)\bigr|
     \le 2 M \|f\|_{L^1} \cdot \frac{1}{\lambda(B_R)} \int_{B_R} |g_n(x) - g(x)|\,dx$$
   and deduce that natural autocorrelation IS continuous under Besicovitch $B^1$ convergence
   (and in particular uniform $L^\infty$ convergence), pinpointing the exact topological obstruction
   behind Conjecture 4.1.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff SchwartzMap

namespace AutocorrelationWeakStarDisproof

/-! ## Section 1: Exact Formal Definitions (Terauds 2013, Section 4) -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]

/-- A (positive Borel) measure `μ` on `E` is **translation bounded** if for every compact
set `K ⊆ E`, `sup_{t ∈ E} μ(t + K) < ∞`. -/
def TranslationBounded (μ : Measure E) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : E, μ ((fun x => t + x) '' K) ≤ C

/-- A sequence `μ : ℕ → Measure E` is **uniformly translation bounded** if for every compact
set `K ⊆ E`, `sup_{n ∈ ℕ, t ∈ E} μ_n(t + K) < ∞`. -/
def UniformlyTranslationBounded (μ : ℕ → Measure E) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ, ∀ t : E, μ n ((fun x => t + x) '' K) ≤ C

/-- Finite-volume averaged autocorrelation evaluated on a test function `f : E → ℝ`:
`(λ(B_R))⁻¹ * (μ|_{B_R} * μ̃|_{B_R})(f) = (λ(B_R))⁻¹ ∫_{x ∈ B_R} ∫_{y ∈ B_R} f(x - y) dμ(y) dμ(x)`,
matching Terauds (2013, p. 13) literally with the closed ball `B_R = Metric.closedBall 0 R`. -/
noncomputable def volumeAvgAutocorr (μ : Measure E) (R : ℝ) (f : E → ℝ) : ℝ :=
  (volume.real (closedBall (0 : E) R))⁻¹ *
    ∫ x in closedBall (0 : E) R, ∫ y in closedBall (0 : E) R, f (x - y) ∂μ ∂μ

/-- `γ` is the **natural autocorrelation** of `μ` (`γ = μ ⊛ μ̃`) if `γ` is translation bounded
and `volumeAvgAutocorr μ R f → ∫ x, f x ∂γ` as `R → ∞` for every Schwartz function `f : 𝓢(E, ℝ)`. -/
def HasNaturalAutocorr (μ γ : Measure E) : Prop :=
  TranslationBounded γ ∧
    ∀ f : 𝓢(E, ℝ), Tendsto (fun R : ℝ => volumeAvgAutocorr μ R f) atTop (𝓝 (∫ x, f x ∂γ))

/-- **Weak-$\ast$ convergence in $\mathcal{S}(E)'$:** `μ_n(f) → μ(f)` for every `f : 𝓢(E, ℝ)`. -/
def WeakStarTendsto (μ : ℕ → Measure E) (μ₀ : Measure E) : Prop :=
  ∀ f : 𝓢(E, ℝ), Tendsto (fun n : ℕ => ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x ∂μ₀))

end Definitions

/-! ## Section 2: General Measure, Bump Witness, and Fubini-Shift Lemmas -/

section GeneralLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

private lemma volume_translate_eq (K : Set E) (t : E) :
    (volume : Measure E) ((fun x : E => t + x) '' K) = volume K := by
  have heq : (fun x : E => t + x) '' K = (fun x : E => -t + x) ⁻¹' K := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨-t + y, hy, by abel⟩
  rw [heq, measure_preimage_add]

/-- Standard Lebesgue measure `volume` on `E` is translation bounded. -/
lemma translationBounded_volume : TranslationBounded (volume : Measure E) := by
  intro K hK
  exact ⟨volume K, hK.measure_lt_top, fun t => (volume_translate_eq K t).le⟩

/-- Any measure `volume.withDensity (ofReal ∘ g)` with `g x ≤ M` is translation bounded. -/
lemma translationBounded_withDensity_le {g : E → ℝ} {M : ℝ}
    (hg_le : ∀ x, g x ≤ M) :
    TranslationBounded (volume.withDensity fun x => ENNReal.ofReal (g x)) := by
  intro K hK
  refine ⟨ENNReal.ofReal M * volume K,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top, fun t => ?_⟩
  have hle : volume.withDensity (fun x => ENNReal.ofReal (g x)) ((fun x => t + x) '' K) ≤
      volume.withDensity (fun _ => ENNReal.ofReal M) ((fun x => t + x) '' K) :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hg_le x)) _
  have hconst : volume.withDensity (fun _ : E => ENNReal.ofReal M) ((fun x => t + x) '' K) =
      ENNReal.ofReal M * volume ((fun x => t + x) '' K) := by
    rw [withDensity_const, smul_apply, smul_eq_mul]
  exact hle.trans (by rw [hconst, volume_translate_eq])

/-- A sequence of measures `volume.withDensity (ofReal ∘ g n)` with uniform bound `g n x ≤ M`
is uniformly translation bounded. -/
lemma uniformlyTranslationBounded_withDensity_le {g : ℕ → E → ℝ} {M : ℝ}
    (hg_le : ∀ n x, g n x ≤ M) :
    UniformlyTranslationBounded (fun n => volume.withDensity fun x => ENNReal.ofReal (g n x)) := by
  intro K hK
  refine ⟨ENNReal.ofReal M * volume K,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top, fun n t => ?_⟩
  have hle : volume.withDensity (fun x => ENNReal.ofReal (g n x)) ((fun x => t + x) '' K) ≤
      volume.withDensity (fun _ => ENNReal.ofReal M) ((fun x => t + x) '' K) :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hg_le n x)) _
  have hconst : volume.withDensity (fun _ : E => ENNReal.ofReal M) ((fun x => t + x) '' K) =
      ENNReal.ofReal M * volume ((fun x => t + x) '' K) := by
    rw [withDensity_const, smul_apply, smul_eq_mul]
  exact hle.trans (by rw [hconst, volume_translate_eq])

/-- Integral against `volume.withDensity (ofReal ∘ g)` equals `∫ x, g x * f x ∂volume`. -/
lemma integral_withDensity_ofReal {g : E → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (f : E → ℝ) :
    ∫ x, f x ∂(volume.withDensity fun x => ENNReal.ofReal (g x)) = ∫ x, g x * f x := by
  have h1 : Measurable (fun x => ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg_meas
  have h2 : ∀ᵐ x ∂(volume : Measure E), ENNReal.ofReal (g x) < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul]

/-- Restricted integral against `volume.withDensity (ofReal ∘ g)`. -/
lemma setIntegral_withDensity_ofReal {g : E → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {s : Set E} (hs : MeasurableSet s) (f : E → ℝ) :
    ∫ x in s, f x ∂(volume.withDensity fun x => ENNReal.ofReal (g x)) =
      ∫ x in s, g x * f x := by
  rw [restrict_withDensity hs]
  have h1 : Measurable (fun x => ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg_meas
  have h2 : ∀ᵐ x ∂((volume : Measure E).restrict s), ENNReal.ofReal (g x) < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul]

/-- Volume of the open unit ball in `E` is strictly positive. -/
lemma volume_real_unitBall_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (isOpen_ball.measure_ne_zero volume (nonempty_ball.2 zero_lt_one))
    (measure_ball_lt_top.ne)

/-- Volume of any positive-radius closed ball in `E` is strictly positive. -/
lemma volume_real_closedBall_pos {R : ℝ} (hR : 0 < R) :
    0 < (volume : Measure E).real (closedBall (0 : E) R) := by
  rw [Measure.addHaar_real_closedBall (volume : Measure E) 0 hR.le]
  exact mul_pos (pow_pos hR _) volume_real_unitBall_pos

/-- Explicit nonzero, nonnegative smooth compactly supported bump function `ContDiffBump (0 : E)`
with `rIn = 1/8` and `rOut = 1/4`. -/
noncomputable def witnessBump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiffBump (0 : E) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- `witnessBump E` promoted to a genuine Schwartz function in `𝓢(E, ℝ)`. -/
noncomputable def witnessSchwartz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : 𝓢(E, ℝ) :=
  (witnessBump E).hasCompactSupport.toSchwartzMap (witnessBump E).contDiff

lemma witnessSchwartz_nonneg (x : E) : 0 ≤ witnessSchwartz E x :=
  (witnessBump E).nonneg

lemma witnessSchwartz_apply_zero : witnessSchwartz E 0 = 1 :=
  (witnessBump E).one_of_mem_closedBall (mem_closedBall_self (witnessBump E).rIn_pos.le)

lemma witnessSchwartz_zero_of_le_norm {x : E} (hx : (1 / 4 : ℝ) ≤ ‖x‖) :
    witnessSchwartz E x = 0 :=
  (witnessBump E).zero_of_le_dist (by simpa [witnessBump, dist_zero_right] using hx)

lemma witnessSchwartz_integral_pos : 0 < ∫ x : E, witnessSchwartz E x := by
  have hint : Integrable (witnessSchwartz E) (volume : Measure E) :=
    (witnessBump E).continuous.integrable_of_hasCompactSupport (witnessBump E).hasCompactSupport
  have hball_meas : MeasurableSet (closedBall (0 : E) (1 / 8)) := measurableSet_closedBall
  have hball_pos : 0 < volume.real (closedBall (0 : E) (1 / 8)) :=
    volume_real_closedBall_pos (by norm_num)
  have hle : ∫ x in closedBall (0 : E) (1 / 8), (1 : ℝ) ≤ ∫ x : E, witnessSchwartz E x := by
    calc ∫ x in closedBall (0 : E) (1 / 8), (1 : ℝ)
        = ∫ x in closedBall (0 : E) (1 / 8), witnessSchwartz E x := by
          refine setIntegral_congr_fun hball_meas fun x hx => ?_
          exact ((witnessBump E).one_of_mem_closedBall hx).symm
      _ ≤ ∫ x : E, witnessSchwartz E x :=
          setIntegral_le_integral hint (ae_of_all _ witnessSchwartz_nonneg)
  have hval : ∫ x in closedBall (0 : E) (1 / 8), (1 : ℝ) = volume.real (closedBall (0 : E) (1 / 8)) := by
    simp
  linarith

/-- **Master Fubini-Shift Identity:** For any bounded nonnegative measurable density `g`
(`0 ≤ g x ≤ M`), any `R : ℝ`, and any continuous integrable `f : E → ℝ`,
`volumeAvgAutocorr (g · volume) R f` rewrites cleanly as an outer `z`-integral against `f z`
times the normalized `y`-autocorrelation kernel over `B_R ∩ (B_R - z)`. -/
lemma volumeAvgAutocorr_withDensity {g : E → ℝ} {M : ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ M)
    {R : ℝ} {f : E → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure E)) :
    volumeAvgAutocorr (volume.withDensity fun x => ENNReal.ofReal (g x)) R f =
      ∫ z : E, f z * ((volume.real (closedBall (0 : E) R))⁻¹ *
        ∫ y in closedBall (0 : E) R,
          (closedBall (0 : E) R).indicator (fun w => g w * g y) (z + y)) := by
  have hM : 0 ≤ M := le_trans (hg_nn 0) (hg_le 0)
  set μ := volume.withDensity fun x => ENNReal.ofReal (g x)
  set B := closedBall (0 : E) R
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_comp : IsCompact B := isCompact_closedBall (0 : E) R
  haveI : IsFiniteMeasure ((volume : Measure E).restrict B) :=
    ⟨by simpa using hB_comp.measure_lt_top⟩
  -- Step 1: Unfold the two `withDensity` integrals into Lebesgue integrals
  have h1 : ∫ x in B, ∫ y in B, f (x - y) ∂μ ∂μ =
      ∫ x in B, ∫ y in B, g x * (g y * f (x - y)) := by
    rw [setIntegral_withDensity_ofReal hg_meas hg_nn hB_meas]
    refine setIntegral_congr_fun hB_meas fun x _ => ?_
    rw [setIntegral_withDensity_ofReal hg_meas hg_nn hB_meas, ← integral_const_mul]
  -- Step 2: Swap `(x, y)` to `(y, x)` on `B × B` via boundedness on compact `B × B`
  have hprod_int_xy : Integrable (fun p : E × E => g p.1 * (g p.2 * f (p.1 - p.2)))
      (((volume : Measure E).restrict B).prod ((volume : Measure E).restrict B)) := by
    obtain ⟨Cf, hCf⟩ := (hB_comp.prod hB_comp).exists_bound_of_continuousOn
      (hf_cont.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hCf_nn : 0 ≤ max Cf 0 := le_max_right Cf 0
    have hmeas : AEStronglyMeasurable (fun p : E × E => g p.1 * (g p.2 * f (p.1 - p.2)))
        (((volume : Measure E).restrict B).prod ((volume : Measure E).restrict B)) :=
      ((hg_meas.comp measurable_fst).mul
        ((hg_meas.comp measurable_snd).mul
          (hf_cont.measurable.comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
    refine Integrable.mono' (integrable_const (M * (M * max Cf 0))) hmeas ?_
    have hae : ∀ᵐ p ∂(((volume : Measure E).restrict B).prod ((volume : Measure E).restrict B)),
        p ∈ B ×ˢ B := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (hB_meas.prod hB_meas)
    filter_upwards [hae] with p hp
    have hfp : ‖f (p.1 - p.2)‖ ≤ max Cf 0 := le_trans (hCf p hp) (le_max_left Cf 0)
    have hg1 : ‖g p.1‖ ≤ M := by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn _)]; exact hg_le _
    have hg2 : ‖g p.2‖ ≤ M := by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn _)]; exact hg_le _
    calc ‖g p.1 * (g p.2 * f (p.1 - p.2))‖
        = ‖g p.1‖ * (‖g p.2‖ * ‖f (p.1 - p.2)‖) := by simp [norm_mul]
      _ ≤ M * (M * max Cf 0) :=
          mul_le_mul hg1 (mul_le_mul hg2 hfp (norm_nonneg _) hM)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
  have h2 : ∫ x in B, ∫ y in B, g x * (g y * f (x - y)) =
      ∫ y in B, ∫ x in B, g x * (g y * f (x - y)) :=
    integral_integral_swap hprod_int_xy
  -- Step 3: For each `y`, shift `x = z + y` using translation invariance of `volume`
  have h3 : ∫ y in B, ∫ x in B, g x * (g y * f (x - y)) =
      ∫ y in B, ∫ z : E, B.indicator (fun w => g w * g y) (z + y) * f z := by
    refine setIntegral_congr_fun hB_meas fun y _ => ?_
    rw [← integral_indicator hB_meas, ← integral_add_right_eq_self _ y]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z + y ∈ B
    · simp only [indicator_of_mem hz, add_sub_cancel_right]; ring
    · simp [indicator_of_notMem hz]
  -- Step 4: Swap `(y, z)` to `(z, y)` on `B × E`
  have hprod_int_yz : Integrable
      (fun p : E × E => B.indicator (fun w => g w * g p.1) (p.2 + p.1) * f p.2)
      (((volume : Measure E).restrict B).prod (volume : Measure E)) := by
    have hmeas_ind : Measurable (fun p : E × E => B.indicator (fun w => g w * g p.1) (p.2 + p.1)) := by
      have hset : MeasurableSet {p : E × E | p.2 + p.1 ∈ B} :=
        hB_meas.preimage (measurable_snd.add measurable_fst)
      have hfun : Measurable (fun p : E × E => g (p.2 + p.1) * g p.1) :=
        (hg_meas.comp (measurable_snd.add measurable_fst)).mul (hg_meas.comp measurable_fst)
      have heq : (fun p : E × E => B.indicator (fun w => g w * g p.1) (p.2 + p.1)) =
          {p : E × E | p.2 + p.1 ∈ B}.indicator (fun p : E × E => g (p.2 + p.1) * g p.1) := by
        funext p
        by_cases hp : p.2 + p.1 ∈ B <;> simp [hp]
      rw [heq]
      exact hfun.indicator hset
    have hmeas : AEStronglyMeasurable
        (fun p : E × E => B.indicator (fun w => g w * g p.1) (p.2 + p.1) * f p.2)
        (((volume : Measure E).restrict B).prod (volume : Measure E)) :=
      (hmeas_ind.mul (hf_cont.measurable.comp measurable_snd)).aestronglyMeasurable
    have hdom : Integrable (fun p : E × E => (M * M) * ‖f p.2‖)
        (((volume : Measure E).restrict B).prod (volume : Measure E)) := by
      have hconst_int : Integrable (fun _ : E => M * M) ((volume : Measure E).restrict B) :=
        integrable_const (M * M)
      exact hconst_int.mul_prod hf_int.norm
    refine Integrable.mono' hdom hmeas (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hp : p.2 + p.1 ∈ B
    · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn _) (hg_nn _))]
      exact mul_le_mul (hg_le _) (hg_le _) (hg_nn _) hM
    · rw [indicator_of_notMem hp, norm_zero]
      exact mul_nonneg hM hM
  have h4 : ∫ y in B, ∫ z : E, B.indicator (fun w => g w * g y) (z + y) * f z =
      ∫ z : E, f z * ∫ y in B, B.indicator (fun w => g w * g y) (z + y) := by
    rw [integral_integral_swap hprod_int_yz]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hB_meas fun y _ => by ring
  -- Step 5: Combine and pull `(volume.real B)⁻¹` inside the outer `z`-integral
  dsimp [volumeAvgAutocorr]
  rw [h1, h2, h3, h4, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => by ring)

private lemma indicator_comp_add_eq {α β : Type*} [Add α] [Zero β] (s : Set α) (g : α → β) (z : α) :
    (fun y : α => s.indicator g (z + y)) = {y : α | z + y ∈ s}.indicator (fun y => g (z + y)) := by
  funext y
  by_cases hy : z + y ∈ s
  · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | z + y ∈ s} from hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y | z + y ∈ s} from hy)]

private lemma indicator_comp_prod_add_eq {α β : Type*} [Add α] [Zero β] (s : Set α) (g : α → α → β) :
    (fun p : α × α => s.indicator (fun w => g w p.2) (p.1 + p.2)) =
      {p : α × α | p.1 + p.2 ∈ s}.indicator (fun p => g (p.1 + p.2) p.2) := by
  funext p
  by_cases hp : p.1 + p.2 ∈ s
  · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ {p : α × α | p.1 + p.2 ∈ s} from hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ {p : α × α | p.1 + p.2 ∈ s} from hp)]

/-- For every fixed `z : E`, the volume ratio
`volume.real (B_R ∩ (B_R - z)) / volume.real (B_R)` tends to `1` as `R → ∞`! -/
lemma tendsto_volume_closedBall_inter_ratio (z : E) :
    Tendsto
      (fun R : ℝ => (volume.real (closedBall (0 : E) R))⁻¹ *
        ∫ y in closedBall (0 : E) R,
          (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y))
      atTop (𝓝 1) := by
  have hdim_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hlow : Tendsto (fun R : ℝ => (1 - ‖z‖ / R) ^ Module.finrank ℝ E) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun R : ℝ => ‖z‖ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub : Tendsto (fun R : ℝ => 1 - ‖z‖ / R) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    simpa using hsub.pow (Module.finrank ℝ E)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 ‖z‖)] with R hR
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
    have hRz : ‖z‖ ≤ R := le_trans (le_max_right _ _) hR
    have hR_pos : 0 < R := by linarith
    have hBR_pos : 0 < volume.real (closedBall (0 : E) R) := volume_real_closedBall_pos hR_pos
    have hsub_ball : closedBall (0 : E) (R - ‖z‖) ⊆
        closedBall (0 : E) R ∩ {y : E | z + y ∈ closedBall (0 : E) R} := by
      intro y hy
      rw [mem_closedBall_zero_iff] at hy
      refine ⟨mem_closedBall_zero_iff.2 (by linarith [norm_nonneg z]), ?_⟩
      change z + y ∈ closedBall (0 : E) R
      rw [mem_closedBall_zero_iff]
      exact le_trans (norm_add_le z y) (by linarith)
    have hset_meas : MeasurableSet {y : E | z + y ∈ closedBall (0 : E) R} :=
      measurableSet_closedBall.preimage (measurable_const.add measurable_id)
    have hint_eq : ∫ y in closedBall (0 : E) R,
        (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y) =
        volume.real (closedBall (0 : E) R ∩ {y : E | z + y ∈ closedBall (0 : E) R}) := by
      rw [indicator_comp_add_eq (closedBall (0 : E) R) (fun _ => (1 : ℝ)) z,
        setIntegral_indicator hset_meas]
      simp
    rw [hint_eq]
    have hvol_le : volume.real (closedBall (0 : E) (R - ‖z‖)) ≤
        volume.real (closedBall (0 : E) R ∩ {y : E | z + y ∈ closedBall (0 : E) R}) :=
      measureReal_mono hsub_ball (measure_mono Set.inter_subset_left |>.trans_lt
        (isCompact_closedBall (0 : E) R).measure_lt_top).ne
    have hratio : (1 - ‖z‖ / R) ^ Module.finrank ℝ E =
        (volume.real (closedBall (0 : E) R))⁻¹ * volume.real (closedBall (0 : E) (R - ‖z‖)) := by
      rw [Measure.addHaar_real_closedBall (volume : Measure E) 0 hR_pos.le,
          Measure.addHaar_real_closedBall (volume : Measure E) 0 (by linarith)]
      have hunit_ne : volume.real (ball (0 : E) 1) ≠ 0 := volume_real_unitBall_pos.ne'
      have hsub_eq : 1 - ‖z‖ / R = (R - ‖z‖) / R := by field_simp [hR_pos.ne']
      rw [hsub_eq, div_pow]
      field_simp [hR_pos.ne', hunit_ne]
    rw [hratio]
    exact mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.2 hBR_pos.le)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hBR_pos : 0 < volume.real (closedBall (0 : E) R) := volume_real_closedBall_pos hR
    have hle : ∫ y in closedBall (0 : E) R,
        (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y) ≤
        ∫ _ in closedBall (0 : E) R, (1 : ℝ) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_)
        (integrableOn_const (hs := (isCompact_closedBall (0 : E) R).measure_lt_top.ne))
        (ae_of_all _ fun y => ?_)
      · by_cases hy : z + y ∈ closedBall (0 : E) R <;> simp [hy]
      · by_cases hy : z + y ∈ closedBall (0 : E) R <;> simp [hy]
    have hval : ∫ _ in closedBall (0 : E) R, (1 : ℝ) = volume.real (closedBall (0 : E) R) := by simp
    calc (volume.real (closedBall (0 : E) R))⁻¹ *
          ∫ y in closedBall (0 : E) R,
            (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y)
        ≤ (volume.real (closedBall (0 : E) R))⁻¹ * volume.real (closedBall (0 : E) R) :=
          mul_le_mul_of_nonneg_left (hle.trans_eq hval) (inv_nonneg.2 hBR_pos.le)
      _ = 1 := inv_mul_cancel₀ hBR_pos.ne'

/-- Lebesgue measure `volume` on `E` has natural autocorrelation `volume` itself (`λ ⊛ λ̃ = λ`). -/
lemma hasNaturalAutocorr_volume : HasNaturalAutocorr (volume : Measure E) volume := by
  refine ⟨translationBounded_volume, fun f => ?_⟩
  have hf_int : Integrable f (volume : Measure E) := f.integrable
  have hwith : (volume : Measure E) = volume.withDensity (fun _ => ENNReal.ofReal (1 : ℝ)) := by
    simp
  have heq : ∀ R : ℝ, volumeAvgAutocorr (volume : Measure E) R f =
      ∫ z : E, f z * ((volume.real (closedBall (0 : E) R))⁻¹ *
        ∫ y in closedBall (0 : E) R,
          (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y)) := fun R => by
    conv_lhs => rw [hwith]
    simpa using volumeAvgAutocorr_withDensity (g := fun _ => (1 : ℝ)) (M := 1)
      measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) f.continuous hf_int
  simp_rw [heq]
  have hlim : Tendsto
      (fun R : ℝ => ∫ z : E, f z * ((volume.real (closedBall (0 : E) R))⁻¹ *
        ∫ y in closedBall (0 : E) R,
          (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y)))
      atTop (𝓝 (∫ z : E, f z * 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖) ?_ ?_ hf_int.norm ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
      have hmeas_k : Measurable (fun z : E =>
          ∫ y in closedBall (0 : E) R,
            (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y)) := by
        have h2 : Measurable (fun p : E × E =>
            (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (p.1 + p.2)) := by
          rw [indicator_comp_prod_add_eq (closedBall (0 : E) R) (fun _ _ => (1 : ℝ))]
          exact measurable_const.indicator (measurableSet_closedBall.preimage (measurable_fst.add measurable_snd))
        exact h2.stronglyMeasurable.integral_prod_right' |>.measurable
      exact (f.continuous.measurable.mul (measurable_const.mul hmeas_k)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine ae_of_all _ fun z => ?_
      have hBR_pos : 0 < volume.real (closedBall (0 : E) R) := volume_real_closedBall_pos hR
      have hnn : 0 ≤ ∫ y in closedBall (0 : E) R,
          (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y) :=
        integral_nonneg fun y => by by_cases hy : z + y ∈ closedBall (0 : E) R <;> simp [hy]
      have hle : ∫ y in closedBall (0 : E) R,
          (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y) ≤
          volume.real (closedBall (0 : E) R) := by
        calc ∫ y in closedBall (0 : E) R,
              (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y)
            ≤ ∫ _ in closedBall (0 : E) R, (1 : ℝ) :=
              integral_mono_of_nonneg (ae_of_all _ fun y => by
                  by_cases hy : z + y ∈ closedBall (0 : E) R <;> simp [hy])
                (integrableOn_const (hs := (isCompact_closedBall (0 : E) R).measure_lt_top.ne))
                (ae_of_all _ fun y => by by_cases hy : z + y ∈ closedBall (0 : E) R <;> simp [hy])
          _ = volume.real (closedBall (0 : E) R) := by simp
      have hratio_le : |(volume.real (closedBall (0 : E) R))⁻¹ *
          ∫ y in closedBall (0 : E) R,
            (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hBR_pos.le) hnn)]
        calc _ ≤ (volume.real (closedBall (0 : E) R))⁻¹ * volume.real (closedBall (0 : E) R) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hBR_pos.le)
          _ = 1 := inv_mul_cancel₀ hBR_pos.ne'
      rw [norm_mul, Real.norm_eq_abs (f z), Real.norm_eq_abs]
      calc |f z| * |(volume.real (closedBall (0 : E) R))⁻¹ *
              ∫ y in closedBall (0 : E) R,
                (closedBall (0 : E) R).indicator (fun _ => (1 : ℝ)) (z + y)|
          ≤ |f z| * 1 := mul_le_mul_of_nonneg_left hratio_le (abs_nonneg _)
        _ = ‖f z‖ := by rw [mul_one, Real.norm_eq_abs]
    · refine ae_of_all _ fun z => ?_
      exact tendsto_const_nhds.mul (tendsto_volume_closedBall_inter_ratio z)
  simpa using hlim

end GeneralLemmas

/-! ## Section 3: Main Theorem 1 & Corollary — Disproof of Conjecture 4.1 & Ill-Posedness of Definition 4.2 in ALL Dimensions `d ≥ 1` -/

section AllDimensionsDisproof

/-- Strictly positive step-density `g_n(x) = 1 + 1_{‖x‖ ≥ n}` (`1 ≤ g_n(x) ≤ 2`) on `ℝ^d`. -/
noncomputable def exteriorDensity (d : ℕ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖x‖ < (n : ℝ) then 1 else 2

/-- Strictly positive Radon measure `μ_n = (1 + 1_{‖x‖ ≥ n}) · volume` on `ℝ^d`. -/
noncomputable def exteriorMeasure (d : ℕ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x => ENNReal.ofReal (exteriorDensity d n x)

lemma measurable_exteriorDensity (d n : ℕ) : Measurable (exteriorDensity d n) :=
  Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    measurable_const measurable_const

lemma exteriorDensity_ge_one (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ exteriorDensity d n x := by
  dsimp [exteriorDensity]; split_ifs <;> linarith

lemma exteriorDensity_le_two (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    exteriorDensity d n x ≤ 2 := by
  dsimp [exteriorDensity]; split_ifs <;> linarith

/-- Lower bound on the `exteriorMeasure d n` kernel for fixed `z ∈ ℝ^d` and `R > 0`. -/
private lemma exterior_kernel_lower {d : ℕ} (hd : 0 < d) (n : ℕ) (z : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    4 * ((volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y)) -
    6 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) *
      (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ ≤
    (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hBR_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    volume_real_closedBall_pos hR
  have hBR_fin : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.ne
  have hBn_fin : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).measure_lt_top.ne
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (4 : ℝ)) (z + y) -
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y) ≤
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) y +
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) (z + y) := fun y => by
    by_cases hRzy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · simp only [indicator_of_mem hRzy]
      dsimp [exteriorDensity]
      by_cases h1 : ‖z + y‖ < (n : ℝ) <;> by_cases h2 : ‖y‖ < (n : ℝ)
      · have hm1 : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) := mem_closedBall_zero_iff.2 h1.le
        have hm2 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) := mem_closedBall_zero_iff.2 h2.le
        simp only [h1, h2, ↓reduceIte, indicator_of_mem hm1, indicator_of_mem hm2]
        norm_num
      · have hm1 : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) := mem_closedBall_zero_iff.2 h1.le
        have hnn2 : 0 ≤ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) y := by
          by_cases h : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [h]
        simp only [h1, h2, ↓reduceIte, indicator_of_mem hm1]
        linarith
      · have hm2 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) := mem_closedBall_zero_iff.2 h2.le
        have hnn1 : 0 ≤ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) (z + y) := by
          by_cases h : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [h]
        simp only [h1, h2, ↓reduceIte, indicator_of_mem hm2]
        linarith
      · have hnn1 : 0 ≤ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) (z + y) := by
          by_cases h : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [h]
        have hnn2 : 0 ≤ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) y := by
          by_cases h : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [h]
        simp only [h1, h2, ↓reduceIte]
        linarith
    · simp only [indicator_of_notMem hRzy, sub_self]
      have hnn1 : 0 ≤ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) (z + y) := by
        by_cases h : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [h]
      have hnn2 : 0 ≤ (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) y := by
        by_cases h : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [h]
      linarith
  have hint_a : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) => (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (4 : ℝ)) (z + y))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
    refine Integrable.mono' (integrableOn_const (C := 4) (hs := hBR_fin)) ?_ (ae_of_all _ fun y => ?_)
    · rw [indicator_comp_add_eq (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (fun _ => (4 : ℝ)) z]
      exact (measurable_const.indicator
        (measurableSet_closedBall.preimage (measurable_const.add measurable_id))).aestronglyMeasurable
    · by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R <;> simp [hy]
  have hint_b : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) => (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
    refine Integrable.mono' (integrableOn_const (C := 4) (hs := hBR_fin)) ?_ (ae_of_all _ fun y => ?_)
    · have heq' : (fun y : EuclideanSpace ℝ (Fin d) => (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y)) =
          {y | z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R}.indicator
            (fun y => exteriorDensity d n (z + y) * exteriorDensity d n y) := by
        funext y
        by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
        · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R} from hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y | z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R} from hy)]
      rw [heq']
      exact (((measurable_exteriorDensity d n).comp (measurable_const.add measurable_id)).mul
        (measurable_exteriorDensity d n) |>.indicator
        (measurableSet_closedBall.preimage (measurable_const.add measurable_id))).aestronglyMeasurable
    · by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (by linarith [exteriorDensity_ge_one d n (z + y)])
              (by linarith [exteriorDensity_ge_one d n y]))]
        calc exteriorDensity d n (z + y) * exteriorDensity d n y
            ≤ 2 * 2 := mul_le_mul (exteriorDensity_le_two d n (z + y))
                (exteriorDensity_le_two d n y)
                (by linarith [exteriorDensity_ge_one d n y]) (by norm_num)
          _ = 4 := by norm_num
      · simp [indicator_of_notMem hy]
  have hint_c1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) y) volume :=
    (integrableOn_const (C := 3) (hs := hBn_fin)).integrable_indicator measurableSet_closedBall
  have hint_c2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) (z + y)) volume := by
    simpa [add_comm] using hint_c1.comp_add_left z
  have hdiff_le : (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (4 : ℝ)) (z + y)) -
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y)) ≤
      6 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) := by
    rw [← integral_sub hint_a hint_b]
    calc ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ((closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (4 : ℝ)) (z + y) -
            (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
              (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y))
        ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ((closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) y +
              (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) (z + y)) :=
          integral_mono (hint_a.sub hint_b) (hint_c1.integrableOn.add hint_c2.integrableOn) hpt
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin d),
            ((closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) y +
              (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) (z + y)) :=
          setIntegral_le_integral (hint_c1.add hint_c2) (ae_of_all _ fun y => add_nonneg
            (by by_cases h : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [h])
            (by by_cases h : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) <;> simp [h]))
      _ = (∫ y : EuclideanSpace ℝ (Fin d),
            (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) y) +
          (∫ y : EuclideanSpace ℝ (Fin d),
            (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator (fun _ => (3 : ℝ)) (z + y)) :=
          integral_add hint_c1 hint_c2
      _ = 3 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) +
          3 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) := by
          rw [integral_add_left_eq_self _ z, integral_indicator measurableSet_closedBall]
          simp [mul_comm]
      _ = 6 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) := by ring
  have h4_ind : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (4 : ℝ)) (z + y) =
      4 * ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
    by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R <;> simp [hy]
  rw [h4_ind] at hdiff_le
  have hmul := mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.2 hBR_pos.le)
  rw [mul_sub] at hmul
  have hc1 : (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
      (4 * ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y)) =
      4 * ((volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y)) := by ring
  have hc2 : (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
      (6 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))) =
      6 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) *
        (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ := by ring
  linarith

/-- Upper bound on the `exteriorMeasure d n` kernel for fixed `z ∈ ℝ^d` and `R > 0`. -/
private lemma exterior_kernel_upper {d : ℕ} (hd : 0 < d) (n : ℕ) (z : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y) ≤
    4 * ((volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hBR_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    volume_real_closedBall_pos hR
  have hBR_fin : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.ne
  have hle : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y) ≤
      4 * ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) ?_ (ae_of_all _ fun y => ?_)
    · dsimp only
      by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [indicator_of_mem hy]
        exact mul_nonneg (by linarith [exteriorDensity_ge_one d n (z + y)])
          (by linarith [exteriorDensity_ge_one d n y])
      · rw [indicator_of_notMem hy]; exact le_rfl
    · refine Integrable.mono' (integrableOn_const (C := 4) (hs := hBR_fin)) ?_ (ae_of_all _ fun y => ?_)
      · have heq' : (fun y : EuclideanSpace ℝ (Fin d) =>
            4 * (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y)) =
            {y | z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R}.indicator (fun _ => (4 : ℝ)) := by
          funext y
          by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
          · rw [indicator_of_mem hy, mul_one, indicator_of_mem (show y ∈ {y | z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R} from hy)]
          · rw [indicator_of_notMem hy, mul_zero, indicator_of_notMem (show y ∉ {y | z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R} from hy)]
        rw [heq']
        exact (measurable_const.indicator
          (measurableSet_closedBall.preimage (measurable_const.add measurable_id))).aestronglyMeasurable
      · by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
        · rw [indicator_of_mem hy, mul_one, Real.norm_eq_abs]; norm_num
        · rw [indicator_of_notMem hy, mul_zero, norm_zero]; norm_num
    · dsimp only
      by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one]
        calc exteriorDensity d n (z + y) * exteriorDensity d n y
            ≤ 2 * 2 := mul_le_mul (exteriorDensity_le_two d n (z + y))
                (exteriorDensity_le_two d n y)
                (by linarith [exteriorDensity_ge_one d n y]) (by norm_num)
          _ = 4 := by norm_num
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hBR_pos.le)
  calc (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y)
      ≤ (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
        (4 * ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y)) := hmul
    _ = 4 * ((volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y)) := by ring

/-- Pointwise kernel convergence for `exteriorMeasure d n`: tends to `4` for every `z ∈ ℝ^d`. -/
private lemma exterior_kernel_tendsto {d : ℕ} (hd : 0 < d) (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun R : ℝ => (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y))
      atTop (𝓝 4) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have h4_ratio : Tendsto
      (fun R : ℝ => (4 : ℝ) * ((volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) (z + y)))
      atTop (𝓝 (4 * 1)) :=
    tendsto_const_nhds.mul (tendsto_volume_closedBall_inter_ratio z)
  rw [mul_one] at h4_ratio
  have herr_lim : Tendsto
      (fun R : ℝ => 6 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) *
        (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun R : ℝ => (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹)
        atTop (𝓝 0) := by
      have hvol_top : Tendsto (fun R : ℝ => volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
          atTop atTop := by
        have hpow : Tendsto (fun R : ℝ => R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) atTop atTop :=
          Tendsto.atTop_mul_const volume_real_unitBall_pos
            (tendsto_pow_atTop (Module.finrank_pos.ne'))
        refine hpow.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        exact (Measure.addHaar_real_closedBall (volume : Measure (EuclideanSpace ℝ (Fin d))) 0 hR).symm
      exact tendsto_inv_atTop_zero.comp hvol_top
    simpa using tendsto_const_nhds.mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h4_ratio.sub herr_lim) h4_ratio
    ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => exterior_kernel_lower hd n z hR)
    ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => exterior_kernel_upper hd n z hR)

/-- Every `exteriorMeasure d n` has exact natural autocorrelation `4 • volume`! -/
lemma hasNaturalAutocorr_exteriorMeasure {d : ℕ} (hd : 0 < d) (n : ℕ) :
    HasNaturalAutocorr (exteriorMeasure d n) ((4 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have h4_eq : ((4 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      volume.withDensity (fun _ => ENNReal.ofReal (4 : ℝ)) := by
    rw [withDensity_const]; norm_num
  refine ⟨by rw [h4_eq]; exact translationBounded_withDensity_le (fun _ => le_rfl), fun f => ?_⟩
  have hf_int : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin d))) := f.integrable
  have htarget : ∫ x, f x ∂((4 : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ z, f z * 4 := by
    rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [htarget]
  have hrew : ∀ R : ℝ, volumeAvgAutocorr (exteriorMeasure d n) R f =
      ∫ z : EuclideanSpace ℝ (Fin d), f z *
        ((volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
          ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
              (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y)) := fun R =>
    volumeAvgAutocorr_withDensity (measurable_exteriorDensity d n)
      (fun x => by linarith [exteriorDensity_ge_one d n x])
      (exteriorDensity_le_two d n) f.continuous hf_int
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => 4 * ‖f z‖) ?_ ?_ (hf_int.norm.const_mul 4) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    have hmeas_k : Measurable (fun z : EuclideanSpace ℝ (Fin d) =>
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y)) := by
      have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun w => exteriorDensity d n w * exteriorDensity d n p.2) (p.1 + p.2)) := by
        rw [indicator_comp_prod_add_eq (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
          (fun w y => exteriorDensity d n w * exteriorDensity d n y)]
        exact (((measurable_exteriorDensity d n).comp (measurable_fst.add measurable_snd)).mul
          ((measurable_exteriorDensity d n).comp measurable_snd)).indicator
          (measurableSet_closedBall.preimage (measurable_fst.add measurable_snd))
      exact h2.stronglyMeasurable.integral_prod_right' |>.measurable
    exact (f.continuous.measurable.mul (measurable_const.mul hmeas_k)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    refine ae_of_all _ fun z => ?_
    have hBR_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
      volume_real_closedBall_pos hR
    have hnn : 0 ≤ ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y) :=
      integral_nonneg fun y => by
        by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
        · rw [indicator_of_mem hy]
          exact mul_nonneg (by linarith [exteriorDensity_ge_one d n (z + y)])
            (by linarith [exteriorDensity_ge_one d n y])
        · simp [indicator_of_notMem hy]
    have hle : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y) ≤
        4 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
      calc _ ≤ ∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin d)) R, (4 : ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ fun y => by
                by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
                · rw [indicator_of_mem hy]
                  exact mul_nonneg (by linarith [exteriorDensity_ge_one d n (z + y)])
                    (by linarith [exteriorDensity_ge_one d n y])
                · simp [indicator_of_notMem hy])
              (integrableOn_const (hs := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.ne))
              (ae_of_all _ fun y => by
                by_cases hy : z + y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
                · rw [indicator_of_mem hy]
                  calc exteriorDensity d n (z + y) * exteriorDensity d n y
                      ≤ 2 * 2 := mul_le_mul (exteriorDensity_le_two d n (z + y))
                          (exteriorDensity_le_two d n y)
                          (by linarith [exteriorDensity_ge_one d n y]) (by norm_num)
                    _ = 4 := by norm_num
                · simp [indicator_of_notMem hy])
        _ = 4 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by simp [mul_comm]
    have hratio : |(volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
        ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y)| ≤ 4 := by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hBR_pos.le) hnn)]
      calc _ ≤ (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
            (4 * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hBR_pos.le)
        _ = 4 := by field_simp [hBR_pos.ne']
    rw [norm_mul, Real.norm_eq_abs (f z), Real.norm_eq_abs]
    calc |f z| * |(volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R))⁻¹ *
            ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
                (fun w => exteriorDensity d n w * exteriorDensity d n y) (z + y)|
        ≤ |f z| * 4 := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ = 4 * ‖f z‖ := by rw [mul_comm, Real.norm_eq_abs]
  · refine ae_of_all _ fun z => tendsto_const_nhds.mul (exterior_kernel_tendsto hd n z)

/-- **Weak-$\ast$ convergence in $\mathcal{S}(\mathbb{R}^d)'$:** `exteriorMeasure d n → volume`. -/
lemma weakStarTendsto_exteriorMeasure {d : ℕ} (hd : 0 < d) :
    WeakStarTendsto (exteriorMeasure d) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro f
  have hf_int : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin d))) := f.integrable
  have hrew : ∀ n : ℕ, ∫ x, f x ∂(exteriorMeasure d n) = ∫ x, exteriorDensity d n x * f x := fun n =>
    integral_withDensity_ofReal (measurable_exteriorDensity d n)
      (fun x => by linarith [exteriorDensity_ge_one d n x]) f
  simp_rw [hrew]
  have hlim : Tendsto (fun n : ℕ => ∫ x, exteriorDensity d n x * f x) atTop (𝓝 (∫ x, 1 * f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * ‖f x‖) ?_ (hf_int.norm.const_mul 2) ?_ ?_
    · intro n
      exact ((measurable_exteriorDensity d n).mul f.continuous.measurable).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith [exteriorDensity_ge_one d n x])]
      exact mul_le_mul_of_nonneg_right (exteriorDensity_le_two d n x) (norm_nonneg _)
    · refine ae_of_all _ fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : ‖x‖ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.2 hn)
      simp [exteriorDensity, hlt]
  simpa using hlim

/-- **Main Theorem 1 (Complete Disproof of Conjecture 4.1 of Terauds 2013 in EVERY dimension `d ≥ 1`):**
For every `d ≥ 1`, there exist a uniformly translation-bounded sequence of strictly positive
measures `μ_n` on `ℝ^d`, their exact natural autocorrelations `γ_n`, a translation-bounded limit
measure `μ` with exact natural autocorrelation `γ`, and a smooth compactly supported Schwartz test
function `φ ∈ 𝓢(ℝ^d, ℝ)` such that `μ_n → μ` weak-$\ast$ in `𝓢(ℝ^d)'`, yet
`lim_{n → ∞} γ_n(φ) ≠ γ(φ)` (explicitly `4 * ∫ φ ≠ ∫ φ`). -/
theorem conjecture41_disproof_all_dimensions {d : ℕ} (hd : 0 < d) :
    ∃ (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
      (γ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
      (μ₀ γ₀ : Measure (EuclideanSpace ℝ (Fin d)))
      (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)),
      UniformlyTranslationBounded μ ∧
      TranslationBounded μ₀ ∧
      WeakStarTendsto μ μ₀ ∧
      (∀ n : ℕ, HasNaturalAutocorr (μ n) (γ n)) ∧
      HasNaturalAutocorr μ₀ γ₀ ∧
      ¬ Tendsto (fun n : ℕ => ∫ x, φ x ∂(γ n)) atTop (𝓝 (∫ x, φ x ∂γ₀)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨exteriorMeasure d, fun _ => (4 : ℝ≥0∞) • volume, volume, volume,
    witnessSchwartz (EuclideanSpace ℝ (Fin d)),
    uniformlyTranslationBounded_withDensity_le (exteriorDensity_le_two d),
    translationBounded_volume,
    weakStarTendsto_exteriorMeasure hd,
    hasNaturalAutocorr_exteriorMeasure hd,
    hasNaturalAutocorr_volume,
    ?_⟩
  intro htend
  have hconst : Tendsto (fun _ : ℕ => ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x ∂((4 : ℝ≥0∞) • volume))
      atTop (𝓝 (4 * ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x ∂volume)) := by
    have heq : ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x ∂((4 : ℝ≥0∞) • volume) =
        4 * ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x ∂volume := by
      rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
    rw [heq]
    exact tendsto_const_nhds
  have heq_lim := tendsto_nhds_unique htend hconst
  have hpos := witnessSchwartz_integral_pos (E := EuclideanSpace ℝ (Fin d))
  linarith

/-- **Corollary (Ill-Posedness of Definition 4.2 of Terauds 2013 in EVERY dimension `d ≥ 1`):**
Two uniformly translation-bounded sequences `μ` and `ν` with the EXACT SAME weak-$\ast$ limit
`μ₀ = volume` in `𝓢(ℝ^d)'` have DIFFERENT autocorrelation limits (`4 * ∫ φ ≠ ∫ φ`). -/
theorem definition42_ill_defined_all_dimensions {d : ℕ} (hd : 0 < d) :
    ∃ (μ ν γμ γν : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
      (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
      (L₁ L₂ : ℝ),
      UniformlyTranslationBounded μ ∧
      UniformlyTranslationBounded ν ∧
      WeakStarTendsto μ μ₀ ∧
      WeakStarTendsto ν μ₀ ∧
      (∀ n : ℕ, HasNaturalAutocorr (μ n) (γμ n)) ∧
      (∀ n : ℕ, HasNaturalAutocorr (ν n) (γν n)) ∧
      Tendsto (fun n : ℕ => ∫ x, φ x ∂(γμ n)) atTop (𝓝 L₁) ∧
      Tendsto (fun n : ℕ => ∫ x, φ x ∂(γν n)) atTop (𝓝 L₂) ∧
      L₁ ≠ L₂ := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨exteriorMeasure d, fun _ => volume, fun _ => (4 : ℝ≥0∞) • volume, fun _ => volume,
    volume, witnessSchwartz (EuclideanSpace ℝ (Fin d)),
    4 * ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x ∂volume,
    ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x ∂volume,
    uniformlyTranslationBounded_withDensity_le (exteriorDensity_le_two d),
    fun K hK => by rcases translationBounded_volume K hK with ⟨C, hC, h⟩; exact ⟨C, hC, fun _ => h⟩,
    weakStarTendsto_exteriorMeasure hd,
    fun _ => tendsto_const_nhds,
    hasNaturalAutocorr_exteriorMeasure hd,
    fun _ => hasNaturalAutocorr_volume,
    ?_, tendsto_const_nhds, ?_⟩
  · have heq : ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x ∂((4 : ℝ≥0∞) • volume) =
        4 * ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x ∂volume := by
      rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
    simpa [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => 4 * ∫ x, witnessSchwartz (EuclideanSpace ℝ (Fin d)) x) atTop (𝓝 _))
  · have hpos := witnessSchwartz_integral_pos (E := EuclideanSpace ℝ (Fin d))
    linarith

end AllDimensionsDisproof

/-! ## Section 4: Main Theorem 2 — Strictly Positive `C^∞` Periodic Pure-Point-Diffractive Counterexample (`d = 1`) -/

section SmoothPeriodicDisproof

/-- Strictly positive, `C^∞`, `2π(n+1)`-periodic density `g_n(x) = 2 - cos(x / (n + 1))` on `ℝ`. -/
noncomputable def periodicDensity (n : ℕ) (x : ℝ) : ℝ :=
  2 - Real.cos (x / ((n : ℝ) + 1))

/-- Exact autocorrelation density `h_n(z) = 4 + (1/2) * cos(z / (n + 1))` of `periodicDensity n`. -/
noncomputable def periodicAutocorrDensity (n : ℕ) (z : ℝ) : ℝ :=
  4 + (1 / 2 : ℝ) * Real.cos (z / ((n : ℝ) + 1))

/-- Strictly positive `C^∞` periodic measure `μ_n = (2 - cos(x/(n+1))) dx` on `ℝ`. -/
noncomputable def periodicMeasure (n : ℕ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (periodicDensity n x)

/-- Autocorrelation measure `γ_n = (4 + (1/2) cos(z/(n+1))) dz` on `ℝ`. -/
noncomputable def periodicAutocorrMeasure (n : ℕ) : Measure ℝ :=
  volume.withDensity fun z => ENNReal.ofReal (periodicAutocorrDensity n z)

lemma periodicDensity_ge_one (n : ℕ) (x : ℝ) : 1 ≤ periodicDensity n x := by
  dsimp [periodicDensity]; linarith [Real.cos_le_one (x / ((n : ℝ) + 1))]

lemma periodicDensity_le_three (n : ℕ) (x : ℝ) : periodicDensity n x ≤ 3 := by
  dsimp [periodicDensity]; linarith [Real.neg_one_le_cos (x / ((n : ℝ) + 1))]

lemma periodicAutocorrDensity_pos (n : ℕ) (z : ℝ) : 0 < periodicAutocorrDensity n z := by
  dsimp [periodicAutocorrDensity]; linarith [Real.neg_one_le_cos (z / ((n : ℝ) + 1))]

lemma periodicAutocorrDensity_le (n : ℕ) (z : ℝ) : periodicAutocorrDensity n z ≤ 9 / 2 := by
  dsimp [periodicAutocorrDensity]; linarith [Real.cos_le_one (z / ((n : ℝ) + 1))]

lemma periodicDensity_periodic (n : ℕ) (x : ℝ) :
    periodicDensity n (x + 2 * Real.pi * ((n : ℝ) + 1)) = periodicDensity n x := by
  dsimp [periodicDensity]
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [show (x + 2 * Real.pi * ((n : ℝ) + 1)) / ((n : ℝ) + 1) = x / ((n : ℝ) + 1) + 2 * Real.pi by
    field_simp [hpos]]
  rw [Real.cos_add_two_pi]

lemma periodicDensity_contDiff (n : ℕ) : ContDiff ℝ ∞ (periodicDensity n) :=
  contDiff_const.sub (Real.contDiff_cos.comp (contDiff_id.div_const _))

/-- Elementary trigonometric integral bound: for `a, b` and `freq > 0`,
`|(∫ y in a..b, cos(freq * y + φ))| ≤ 2 / freq`. -/
private lemma abs_intervalIntegral_cos_le {freq φ a b : ℝ} (hfreq : 0 < freq) :
    |∫ y in a..b, Real.cos (freq * y + φ)| ≤ 2 / freq := by
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun t => Real.sin (freq * t + φ) / freq) (Real.cos (freq * y + φ)) y := fun y _ => by
    have h1 : HasDerivAt (fun t => freq * t + φ) freq y := by
      simpa using (hasDerivAt_id y |>.const_mul freq).add_const φ
    have h2 : HasDerivAt (fun t => Real.sin (freq * t + φ)) (Real.cos (freq * y + φ) * freq) y :=
      h1.sin
    simpa [mul_div_cancel_right₀ _ hfreq.ne'] using h2.div_const freq
  have hint : IntervalIntegrable (fun y => Real.cos (freq * y + φ)) volume a b :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : |Real.sin (freq * b + φ)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin (freq * a + φ)| ≤ 1 := Real.abs_sin_le_one _
  calc |Real.sin (freq * b + φ) / freq - Real.sin (freq * a + φ) / freq|
      = |(Real.sin (freq * b + φ) - Real.sin (freq * a + φ)) / freq| := by rw [sub_div]
    _ = |Real.sin (freq * b + φ) - Real.sin (freq * a + φ)| / freq := by
        rw [abs_div, abs_of_pos hfreq]
    _ ≤ (|Real.sin (freq * b + φ)| + |Real.sin (freq * a + φ)|) / freq :=
        div_le_div_of_nonneg_right (abs_sub _ _) hfreq.le
    _ ≤ (1 + 1) / freq := div_le_div_of_nonneg_right (by linarith) hfreq.le
    _ = 2 / freq := by ring

/-- Pointwise limit of the 1D autocorrelation kernel for `periodicDensity n`. -/
private lemma periodic_kernel_tendsto (n : ℕ) (z : ℝ) :
    Tendsto
      (fun R : ℝ => (volume.real (closedBall (0 : ℝ) R))⁻¹ *
        ∫ y in closedBall (0 : ℝ) R,
          (closedBall (0 : ℝ) R).indicator
            (fun w => periodicDensity n w * periodicDensity n y) (z + y))
      atTop (𝓝 (periodicAutocorrDensity n z)) := by
  set freq : ℝ := ((n : ℝ) + 1)⁻¹
  have hfreq : 0 < freq := inv_pos.2 (by positivity)
  have hbound : ∀ R : ℝ, |z| < R →
      |(volume.real (closedBall (0 : ℝ) R))⁻¹ *
        (∫ y in closedBall (0 : ℝ) R,
          (closedBall (0 : ℝ) R).indicator
            (fun w => periodicDensity n w * periodicDensity n y) (z + y)) -
        periodicAutocorrDensity n z| ≤
      (9 / 2 * |z| + 17 / (2 * freq)) / (2 * R) := by
    intro R hR_gt
    have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg z) hR_gt
    have hvol_eq : volume.real (closedBall (0 : ℝ) R) = 2 * R := by
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add, Real.volume_real_Icc_of_le (by linarith)]
      ring
    set a : ℝ := max (-R) (-R - z)
    set b : ℝ := min R (R - z)
    have hab_le : a ≤ b := by
      dsimp [a, b]
      rcases le_total z 0 with hz | hz
      · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        linarith [abs_of_nonpos hz]
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        linarith [abs_of_nonneg hz]
    have hba_eq : b - a = 2 * R - |z| := by
      dsimp [a, b]
      rcases le_total z 0 with hz | hz
      · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonpos hz]; ring
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg hz]; ring
    have hset_eq : closedBall (0 : ℝ) R ∩ {y : ℝ | z + y ∈ closedBall (0 : ℝ) R} = Icc a b := by
      ext y
      simp only [Real.closedBall_eq_Icc, zero_sub, zero_add, mem_inter_iff, mem_Icc, mem_setOf_eq,
        a, b, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, ⟨by linarith, by linarith⟩⟩
    have hint_eq : ∫ y in closedBall (0 : ℝ) R,
        (closedBall (0 : ℝ) R).indicator
          (fun w => periodicDensity n w * periodicDensity n y) (z + y) =
        ∫ y in a..b, periodicDensity n (z + y) * periodicDensity n y := by
      have hind : ∀ y : ℝ,
          (closedBall (0 : ℝ) R).indicator
            (fun w => periodicDensity n w * periodicDensity n y) (z + y) =
          {y : ℝ | z + y ∈ closedBall (0 : ℝ) R}.indicator
            (fun y => periodicDensity n (z + y) * periodicDensity n y) y := fun y => by
        by_cases hy : z + y ∈ closedBall (0 : ℝ) R
        · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | z + y ∈ closedBall (0 : ℝ) R} from hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y | z + y ∈ closedBall (0 : ℝ) R} from hy)]
      have hset_meas : MeasurableSet {y : ℝ | z + y ∈ closedBall (0 : ℝ) R} :=
        measurableSet_closedBall.preimage (measurable_const.add measurable_id)
      simp_rw [hind]
      rw [setIntegral_indicator hset_meas, hset_eq, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab_le]
    have hexpand : ∀ y : ℝ,
        periodicDensity n (z + y) * periodicDensity n y =
        periodicAutocorrDensity n z -
          2 * Real.cos (freq * y + freq * z) -
          2 * Real.cos (freq * y + 0) +
          (1 / 2 : ℝ) * Real.cos ((2 * freq) * y + freq * z) := fun y => by
      dsimp [periodicDensity, periodicAutocorrDensity, freq]
      set u : ℝ := ((n : ℝ) + 1)⁻¹ * y + ((n : ℝ) + 1)⁻¹ * z
      set v : ℝ := ((n : ℝ) + 1)⁻¹ * y
      have h1 : (z + y) / ((n : ℝ) + 1) = u := by dsimp [u]; ring
      have h2 : y / ((n : ℝ) + 1) = v := by dsimp [v]; ring
      have h3 : z / ((n : ℝ) + 1) = u - v := by dsimp [u, v]; ring
      have h4 : 2 * ((n : ℝ) + 1)⁻¹ * y + ((n : ℝ) + 1)⁻¹ * z = u + v := by dsimp [u, v]; ring
      have h5 : ((n : ℝ) + 1)⁻¹ * y + 0 = v := by dsimp [v]; ring
      rw [h1, h2, h3, h4, h5]
      have hadd := Real.cos_add u v
      have hsub := Real.cos_sub u v
      linarith
    have hi0 : IntervalIntegrable (fun _ : ℝ => periodicAutocorrDensity n z) volume a b :=
      intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun y => 2 * Real.cos (freq * y + freq * z)) volume a b :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun y => 2 * Real.cos (freq * y + 0)) volume a b :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun y => (1 / 2 : ℝ) * Real.cos ((2 * freq) * y + freq * z)) volume a b :=
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable a b
    rw [hvol_eq, hint_eq]
    have hsplit : ∫ y in a..b, periodicDensity n (z + y) * periodicDensity n y =
        (b - a) * periodicAutocorrDensity n z -
        2 * (∫ y in a..b, Real.cos (freq * y + freq * z)) -
        2 * (∫ y in a..b, Real.cos (freq * y + 0)) +
        (1 / 2 : ℝ) * (∫ y in a..b, Real.cos ((2 * freq) * y + freq * z)) := by
      simp_rw [hexpand]
      rw [intervalIntegral.integral_add ((hi0.sub hi1).sub hi2) hi3,
          intervalIntegral.integral_sub (hi0.sub hi1) hi2,
          intervalIntegral.integral_sub hi0 hi1,
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    rw [hsplit, hba_eq]
    have hident : (2 * R)⁻¹ *
        ((2 * R - |z|) * periodicAutocorrDensity n z -
          2 * (∫ y in a..b, Real.cos (freq * y + freq * z)) -
          2 * (∫ y in a..b, Real.cos (freq * y + 0)) +
          (1 / 2 : ℝ) * (∫ y in a..b, Real.cos ((2 * freq) * y + freq * z))) -
        periodicAutocorrDensity n z =
        (-(|z| * periodicAutocorrDensity n z) -
          2 * (∫ y in a..b, Real.cos (freq * y + freq * z)) -
          2 * (∫ y in a..b, Real.cos (freq * y + 0)) +
          (1 / 2 : ℝ) * (∫ y in a..b, Real.cos ((2 * freq) * y + freq * z))) / (2 * R) := by
      field_simp [hR_pos.ne']
      ring
    rw [hident, abs_div, abs_of_pos (by linarith : 0 < 2 * R)]
    refine div_le_div_of_nonneg_right ?_ (by linarith : 0 ≤ 2 * R)
    have hc1 := abs_intervalIntegral_cos_le (φ := freq * z) (a := a) (b := b) hfreq
    have hc2 := abs_intervalIntegral_cos_le (φ := 0) (a := a) (b := b) hfreq
    have hc3 := abs_intervalIntegral_cos_le (φ := freq * z) (a := a) (b := b) (by linarith : 0 < 2 * freq)
    have hp_abs : |periodicAutocorrDensity n z| ≤ 9 / 2 := by
      rw [abs_of_pos (periodicAutocorrDensity_pos n z)]
      exact periodicAutocorrDensity_le n z
    have hterm0 : |-(|z| * periodicAutocorrDensity n z)| ≤ 9 / 2 * |z| := by
      rw [abs_neg, abs_mul, abs_abs]
      nlinarith [abs_nonneg z]
    have htri : |-(|z| * periodicAutocorrDensity n z) -
          2 * (∫ y in a..b, Real.cos (freq * y + freq * z)) -
          2 * (∫ y in a..b, Real.cos (freq * y + 0)) +
          (1 / 2 : ℝ) * (∫ y in a..b, Real.cos ((2 * freq) * y + freq * z))| ≤
        |-(|z| * periodicAutocorrDensity n z)| +
          2 * |∫ y in a..b, Real.cos (freq * y + freq * z)| +
          2 * |∫ y in a..b, Real.cos (freq * y + 0)| +
          (1 / 2 : ℝ) * |∫ y in a..b, Real.cos ((2 * freq) * y + freq * z)| := by
      have h1 := abs_add_le
        (-(|z| * periodicAutocorrDensity n z) - 2 * (∫ y in a..b, Real.cos (freq * y + freq * z)) -
          2 * (∫ y in a..b, Real.cos (freq * y + 0)))
        ((1 / 2 : ℝ) * (∫ y in a..b, Real.cos ((2 * freq) * y + freq * z)))
      have h2 := abs_sub
        (-(|z| * periodicAutocorrDensity n z) - 2 * (∫ y in a..b, Real.cos (freq * y + freq * z)))
        (2 * (∫ y in a..b, Real.cos (freq * y + 0)))
      have h3 := abs_sub
        (-(|z| * periodicAutocorrDensity n z))
        (2 * (∫ y in a..b, Real.cos (freq * y + freq * z)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2 h3
      linarith
    have hsum_rhs : 9 / 2 * |z| + 2 * (2 / freq) + 2 * (2 / freq) + (1 / 2 : ℝ) * (2 / (2 * freq)) =
        9 / 2 * |z| + 17 / (2 * freq) := by
      field_simp [hfreq.ne']
      ring
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max (|z| + 1) ((9 / 2 * |z| + 17 / (2 * freq)) / (2 * ε) + 1), fun R hR => ?_⟩
  have hR1 : |z| < R := lt_of_lt_of_le (by linarith [le_max_left (|z| + 1) ((9 / 2 * |z| + 17 / (2 * freq)) / (2 * ε) + 1)]) hR
  have hR2 : (9 / 2 * |z| + 17 / (2 * freq)) / (2 * ε) < R :=
    lt_of_lt_of_le (by linarith [le_max_right (|z| + 1) ((9 / 2 * |z| + 17 / (2 * freq)) / (2 * ε) + 1)]) hR
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg z) hR1
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hbound R hR1) ?_
  rw [div_lt_iff₀ (by linarith : 0 < 2 * R)]
  have := (div_lt_iff₀ (by linarith : 0 < 2 * ε)).1 hR2
  linarith

/-- Exact natural autocorrelation of `periodicMeasure n` is `periodicAutocorrMeasure n`. -/
lemma hasNaturalAutocorr_periodicMeasure (n : ℕ) :
    HasNaturalAutocorr (periodicMeasure n) (periodicAutocorrMeasure n) := by
  refine ⟨translationBounded_withDensity_le (periodicAutocorrDensity_le n), fun f => ?_⟩
  have hf_int : Integrable f (volume : Measure ℝ) := f.integrable
  have hmeas_g : Measurable (periodicDensity n) := (periodicDensity_contDiff n).continuous.measurable
  have hmeas_h : Measurable (periodicAutocorrDensity n) :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_id.div_const _)))).measurable
  have htarget : ∫ z, f z ∂(periodicAutocorrMeasure n) =
      ∫ z, f z * periodicAutocorrDensity n z := by
    dsimp [periodicAutocorrMeasure]
    rw [integral_withDensity_ofReal hmeas_h (fun z => (periodicAutocorrDensity_pos n z).le)]
    refine integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [htarget]
  have hrew : ∀ R : ℝ, volumeAvgAutocorr (periodicMeasure n) R f =
      ∫ z : ℝ, f z * ((volume.real (closedBall (0 : ℝ) R))⁻¹ *
        ∫ y in closedBall (0 : ℝ) R,
          (closedBall (0 : ℝ) R).indicator
            (fun w => periodicDensity n w * periodicDensity n y) (z + y)) := fun R =>
    volumeAvgAutocorr_withDensity hmeas_g (fun x => by linarith [periodicDensity_ge_one n x])
      (periodicDensity_le_three n) f.continuous hf_int
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => 9 * ‖f z‖) ?_ ?_
    (hf_int.norm.const_mul 9) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
    have hmeas_k : Measurable (fun z : ℝ =>
        ∫ y in closedBall (0 : ℝ) R,
          (closedBall (0 : ℝ) R).indicator
            (fun w => periodicDensity n w * periodicDensity n y) (z + y)) := by
      have h2 : Measurable (fun p : ℝ × ℝ =>
          (closedBall (0 : ℝ) R).indicator
            (fun w => periodicDensity n w * periodicDensity n p.2) (p.1 + p.2)) := by
        rw [indicator_comp_prod_add_eq (closedBall (0 : ℝ) R)
          (fun w y => periodicDensity n w * periodicDensity n y)]
        exact ((hmeas_g.comp (measurable_fst.add measurable_snd)).mul
          (hmeas_g.comp measurable_snd)).indicator
          (measurableSet_closedBall.preimage (measurable_fst.add measurable_snd))
      exact h2.stronglyMeasurable.integral_prod_right' |>.measurable
    exact (f.continuous.measurable.mul (measurable_const.mul hmeas_k)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    refine ae_of_all _ fun z => ?_
    have hBR_pos : 0 < volume.real (closedBall (0 : ℝ) R) := volume_real_closedBall_pos hR
    have hnn : 0 ≤ ∫ y in closedBall (0 : ℝ) R,
        (closedBall (0 : ℝ) R).indicator
          (fun w => periodicDensity n w * periodicDensity n y) (z + y) :=
      integral_nonneg fun y => by
        by_cases hy : z + y ∈ closedBall (0 : ℝ) R
        · rw [indicator_of_mem hy]
          exact mul_nonneg (by linarith [periodicDensity_ge_one n (z + y)])
            (by linarith [periodicDensity_ge_one n y])
        · simp [indicator_of_notMem hy]
    have hle : ∫ y in closedBall (0 : ℝ) R,
        (closedBall (0 : ℝ) R).indicator
          (fun w => periodicDensity n w * periodicDensity n y) (z + y) ≤
        9 * volume.real (closedBall (0 : ℝ) R) := by
      calc _ ≤ ∫ _ in closedBall (0 : ℝ) R, (9 : ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ fun y => by
                by_cases hy : z + y ∈ closedBall (0 : ℝ) R
                · rw [indicator_of_mem hy]
                  exact mul_nonneg (by linarith [periodicDensity_ge_one n (z + y)])
                    (by linarith [periodicDensity_ge_one n y])
                · simp [indicator_of_notMem hy])
              (integrableOn_const (hs := (isCompact_closedBall (0 : ℝ) R).measure_lt_top.ne))
              (ae_of_all _ fun y => by
                by_cases hy : z + y ∈ closedBall (0 : ℝ) R
                · rw [indicator_of_mem hy]
                  calc periodicDensity n (z + y) * periodicDensity n y
                      ≤ 3 * 3 := mul_le_mul (periodicDensity_le_three n (z + y))
                          (periodicDensity_le_three n y)
                          (by linarith [periodicDensity_ge_one n y]) (by norm_num)
                    _ = 9 := by norm_num
                · simp [indicator_of_notMem hy])
        _ = 9 * volume.real (closedBall (0 : ℝ) R) := by simp [mul_comm]
    have hratio : |(volume.real (closedBall (0 : ℝ) R))⁻¹ *
        ∫ y in closedBall (0 : ℝ) R,
          (closedBall (0 : ℝ) R).indicator
            (fun w => periodicDensity n w * periodicDensity n y) (z + y)| ≤ 9 := by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hBR_pos.le) hnn)]
      calc _ ≤ (volume.real (closedBall (0 : ℝ) R))⁻¹ * (9 * volume.real (closedBall (0 : ℝ) R)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hBR_pos.le)
        _ = 9 := by field_simp [hBR_pos.ne']
    rw [norm_mul, Real.norm_eq_abs (f z), Real.norm_eq_abs]
    calc |f z| * |(volume.real (closedBall (0 : ℝ) R))⁻¹ *
            ∫ y in closedBall (0 : ℝ) R,
              (closedBall (0 : ℝ) R).indicator
                (fun w => periodicDensity n w * periodicDensity n y) (z + y)|
        ≤ |f z| * 9 := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
      _ = 9 * ‖f z‖ := by rw [mul_comm, Real.norm_eq_abs]
  · refine ae_of_all _ fun z => tendsto_const_nhds.mul (periodic_kernel_tendsto n z)

/-- **Main Theorem 2 (Strictly Positive `C^∞` Periodic Pure-Point-Diffractive Counterexample to Conjecture 4.1):**
Even restricting to strictly positive, `C^∞`, `2π(n+1)`-periodic measures `μ_n = (2 - cos(x/(n+1))) dx`
converging locally uniformly and weak-$\ast$ in `𝓢(ℝ)'` to `volume`, Conjecture 4.1 FAILS:
`γ_n(φ) → (9/2) * ∫ φ ≠ ∫ φ = (volume ⊛ volume)(φ)`. -/
theorem conjecture41_disproof_smooth_periodic_1d :
    UniformlyTranslationBounded periodicMeasure ∧
    (∀ n : ℕ, ContDiff ℝ ∞ (periodicDensity n) ∧
      (∀ x : ℝ, 1 ≤ periodicDensity n x) ∧
      (∀ x : ℝ, periodicDensity n (x + 2 * Real.pi * ((n : ℝ) + 1)) = periodicDensity n x)) ∧
    WeakStarTendsto periodicMeasure volume ∧
    (∀ n : ℕ, HasNaturalAutocorr (periodicMeasure n) (periodicAutocorrMeasure n)) ∧
    HasNaturalAutocorr (volume : Measure ℝ) volume ∧
    Tendsto (fun n : ℕ => ∫ x, witnessSchwartz ℝ x ∂(periodicAutocorrMeasure n))
      atTop (𝓝 ((9 / 2 : ℝ) * ∫ x, witnessSchwartz ℝ x ∂volume)) ∧
    (9 / 2 : ℝ) * ∫ x, witnessSchwartz ℝ x ∂volume ≠ ∫ x, witnessSchwartz ℝ x ∂volume := by
  have hweak : WeakStarTendsto periodicMeasure volume := fun f => by
    have hf_int : Integrable f (volume : Measure ℝ) := f.integrable
    have hrew : ∀ n : ℕ, ∫ x, f x ∂(periodicMeasure n) = ∫ x, periodicDensity n x * f x := fun n =>
      integral_withDensity_ofReal (periodicDensity_contDiff n).continuous.measurable
        (fun x => by linarith [periodicDensity_ge_one n x]) f
    simp_rw [hrew]
    have hlim : Tendsto (fun n : ℕ => ∫ x, periodicDensity n x * f x) atTop (𝓝 (∫ x, 1 * f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 3 * ‖f x‖) ?_
        (hf_int.norm.const_mul 3) ?_ ?_
      · intro n
        exact ((periodicDensity_contDiff n).continuous.measurable.mul
          f.continuous.measurable).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith [periodicDensity_ge_one n x])]
        exact mul_le_mul_of_nonneg_right (periodicDensity_le_three n x) (norm_nonneg _)
      · refine ae_of_all _ fun x => ?_
        have harg : Tendsto (fun n : ℕ => x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hcos : Tendsto (fun n : ℕ => Real.cos (x / ((n : ℝ) + 1))) atTop (𝓝 (Real.cos 0)) :=
          (Real.continuous_cos.tendsto 0).comp harg
        have hdens : Tendsto (fun n : ℕ => periodicDensity n x) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (2 : ℝ))).sub hcos
          norm_num at h
          exact h
        exact hdens.mul tendsto_const_nhds
    simpa using hlim
  have hgam_lim : Tendsto (fun n : ℕ => ∫ x, witnessSchwartz ℝ x ∂(periodicAutocorrMeasure n))
      atTop (𝓝 ((9 / 2 : ℝ) * ∫ x, witnessSchwartz ℝ x ∂volume)) := by
    have hφ_int : Integrable (witnessSchwartz ℝ) (volume : Measure ℝ) := (witnessSchwartz ℝ).integrable
    have hrew : ∀ n : ℕ, ∫ x, witnessSchwartz ℝ x ∂(periodicAutocorrMeasure n) =
        ∫ x, periodicAutocorrDensity n x * witnessSchwartz ℝ x := fun n =>
      integral_withDensity_ofReal
        (continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp (continuous_id.div_const _)))).measurable
        (fun x => (periodicAutocorrDensity_pos n x).le) _
    simp_rw [hrew]
    have hlim : Tendsto (fun n : ℕ => ∫ x, periodicAutocorrDensity n x * witnessSchwartz ℝ x)
        atTop (𝓝 (∫ x, (9 / 2 : ℝ) * witnessSchwartz ℝ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (9 / 2 : ℝ) * ‖witnessSchwartz ℝ x‖)
        ?_ (hφ_int.norm.const_mul (9 / 2)) ?_ ?_
      · intro n
        exact ((continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp (continuous_id.div_const _)))).measurable.mul
          (witnessSchwartz ℝ).continuous.measurable).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (periodicAutocorrDensity_pos n x).le]
        exact mul_le_mul_of_nonneg_right (periodicAutocorrDensity_le n x) (norm_nonneg _)
      · refine ae_of_all _ fun x => ?_
        have harg : Tendsto (fun n : ℕ => x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hcos : Tendsto (fun n : ℕ => Real.cos (x / ((n : ℝ) + 1))) atTop (𝓝 1) := by
          have h := (Real.continuous_cos.tendsto 0).comp harg
          simpa only [Function.comp_def, Real.cos_zero] using h
        have hdens : Tendsto (fun n : ℕ => periodicAutocorrDensity n x) atTop (𝓝 (9 / 2)) := by
          have h := (tendsto_const_nhds (x := (4 : ℝ))).add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hcos)
          norm_num at h
          exact h
        exact hdens.mul tendsto_const_nhds
    simpa [integral_const_mul] using hlim
  exact ⟨uniformlyTranslationBounded_withDensity_le periodicDensity_le_three,
    fun n => ⟨periodicDensity_contDiff n, periodicDensity_ge_one n, periodicDensity_periodic n⟩,
    hweak, hasNaturalAutocorr_periodicMeasure, hasNaturalAutocorr_volume, hgam_lim,
    by linarith [witnessSchwartz_integral_pos (E := ℝ)]⟩

end SmoothPeriodicDisproof

/-! ## Section 5: Main Theorem 3 — Purely Atomic Unweighted Delone-Set Dirac Comb Counterexample (`d = 1`) -/

section DeloneDiracCombDisproof

/-- Integer lattice Dirac comb `δ_ℤ = ∑_{k ∈ ℤ} δ_k`. -/
noncomputable def diracZ : Measure ℝ :=
  Measure.sum fun k : ℤ => (1 : ℝ≥0∞) • Measure.dirac (k : ℝ)

/-- Half-integer lattice Dirac comb `δ_{(1/2)ℤ} = ∑_{j ∈ ℤ} δ_{j/2}`. -/
noncomputable def diracHalfZ : Measure ℝ :=
  Measure.sum fun j : ℤ => (1 : ℝ≥0∞) • Measure.dirac ((j : ℝ) / 2)

/-- Weight function `c_n(j) ∈ {0, 1}` selecting `ℤ ∪ {k + 1/2 : |k| ≥ n}` inside `(1/2)ℤ`. -/
def deloneWeight (n : ℕ) (j : ℤ) : ℝ≥0∞ :=
  if Even j ∨ n ≤ (j / 2).natAbs then 1 else 0

/-- Purely atomic, positive, unweighted Delone-set Dirac comb
`μ_n = δ_ℤ + ∑_{|k| ≥ n} δ_{k + 1/2}` on `ℝ`. -/
noncomputable def deloneComb (n : ℕ) : Measure ℝ :=
  Measure.sum fun j : ℤ => deloneWeight n j • Measure.dirac ((j : ℝ) / 2)

/-- Helper: every Schwartz function `f : 𝓢(ℝ, ℝ)` is absolutely summable on `(1/2)ℤ` (and `ℤ`). -/
lemma summable_norm_schwartz_halfZ (f : 𝓢(ℝ, ℝ)) :
    Summable fun j : ℤ => ‖f ((j : ℝ) / 2)‖ := by
  obtain ⟨C₀, hC₀⟩ := f.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := f.decay' 2 0
  have hbound : ∀ j : ℤ, ‖f ((j : ℝ) / 2)‖ ≤ (max C₀ 0 + 4 * max C₂ 0) / (1 + (j : ℝ) ^ 2) := by
    intro j
    have h0 : ‖f ((j : ℝ) / 2)‖ ≤ max C₀ 0 := by
      have := hC₀ ((j : ℝ) / 2)
      simp only [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.norm_map] at this
      exact le_trans this (le_max_left _ _)
    have h2 : ((j : ℝ) / 2) ^ 2 * ‖f ((j : ℝ) / 2)‖ ≤ max C₂ 0 := by
      have := hC₂ ((j : ℝ) / 2)
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs] at this
      exact le_trans this (le_max_left _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (j : ℝ) ^ 2)]
    nlinarith
  have hsum_inv : Summable fun j : ℤ => (max C₀ 0 + 4 * max C₂ 0) / (1 + (j : ℝ) ^ 2) := by
    have hnat : Summable fun n : ℕ => ((1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
      have hp : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2) := by
        simpa using Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
      have h0s : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.1 hn])
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hp.add h0s)
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (1 : ℝ) / (1 + ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        simpa using h1
    have hint_base : Summable fun j : ℤ => (1 : ℝ) / (1 + (j : ℝ) ^ 2) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨by simpa using hnat, ?_⟩
      simpa [neg_sq] using hnat
    simpa [div_eq_mul_inv] using hint_base.mul_left (max C₀ 0 + 4 * max C₂ 0)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_inv

lemma summable_norm_schwartz_Z (f : 𝓢(ℝ, ℝ)) :
    Summable fun k : ℤ => ‖f (k : ℝ)‖ := by
  have h := (summable_norm_schwartz_halfZ f).comp_injective (fun a b (hab : 2 * a = 2 * b) => by omega)
  refine h.congr fun k => ?_
  dsimp [Function.comp]
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Counting bound: any interval `[t - C, t + C]` contains at most `⌈4*C⌉ + 2` half-integers `j / 2`. -/
private lemma diracHalfZ_translate_le (K : Set ℝ) (hK : IsCompact K) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t : ℝ, diracHalfZ ((fun x => t + x) '' K) ≤ M := by
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
  set C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  refine ⟨((Nat.ceil (4 * C₀) + 3 : ℕ) : ℝ≥0∞), ENNReal.natCast_lt_top _, fun t => ?_⟩
  set L : ℤ := Int.floor (2 * (t - C₀))
  set U : ℤ := Int.ceil (2 * (t + C₀))
  have hsub : (fun x => t + x) '' K ⊆ Icc (t - C₀) (t + C₀) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxC : |x| ≤ C₀ := le_trans (by simpa [mem_closedBall_zero_iff] using hC hx) (le_max_left _ _)
    rw [abs_le] at hxC
    exact ⟨by linarith, by linarith⟩
  calc diracHalfZ ((fun x => t + x) '' K)
      ≤ diracHalfZ (Icc (t - C₀) (t + C₀)) := measure_mono hsub
    _ = ∑' j : ℤ, if (j : ℝ) / 2 ∈ Icc (t - C₀) (t + C₀) then (1 : ℝ≥0∞) else 0 := by
        simp [diracHalfZ, Measure.sum_apply _ measurableSet_Icc, Measure.dirac_apply' _ measurableSet_Icc,
          Set.indicator]
    _ = ∑ j ∈ Finset.Icc L U, if (j : ℝ) / 2 ∈ Icc (t - C₀) (t + C₀) then (1 : ℝ≥0∞) else 0 := by
        refine tsum_eq_sum fun j hj => ?_
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
        have hnot : (j : ℝ) / 2 ∉ Icc (t - C₀) (t + C₀) := by
          intro hmem
          rcases hj with hlt | hgt
          · have h1 : (j : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (Int.add_one_le_iff.2 hlt)
            have h2 : (L : ℝ) ≤ 2 * (t - C₀) := Int.floor_le _
            linarith [hmem.1]
          · have h1 : (U : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Int.add_one_le_iff.2 hgt)
            have h2 : 2 * (t + C₀) ≤ (U : ℝ) := Int.le_ceil _
            linarith [hmem.2]
        simp [hnot]
    _ ≤ ∑ _ ∈ Finset.Icc L U, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => by split_ifs <;> simp
    _ = ((Finset.Icc L U).card : ℝ≥0∞) := by simp
    _ ≤ ((Nat.ceil (4 * C₀) + 3 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_le, Int.card_Icc]
        have hU_lt : (U : ℝ) < 2 * (t + C₀) + 1 := Int.ceil_lt_add_one _
        have hL_gt : 2 * (t - C₀) - 1 < (L : ℝ) := Int.sub_one_lt_floor _
        have hdiff : ((U - L : ℤ) : ℝ) < 4 * C₀ + 2 := by
          push_cast; linarith
        have hceil : 4 * C₀ ≤ (Nat.ceil (4 * C₀) : ℝ) := Nat.le_ceil _
        have hle_int : U + 1 - L ≤ (Nat.ceil (4 * C₀) + 3 : ℕ) := by
          have : ((U + 1 - L : ℤ) : ℝ) < ((Nat.ceil (4 * C₀) + 3 : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this.le
        omega

lemma translationBounded_diracHalfZ : TranslationBounded diracHalfZ :=
  diracHalfZ_translate_le

lemma translationBounded_diracZ : TranslationBounded diracZ := by
  intro K hK
  obtain ⟨M, hM, hle⟩ := diracHalfZ_translate_le K hK
  refine ⟨M, hM, fun t => le_trans ?_ (hle t)⟩
  have hle_m : diracZ ≤ diracHalfZ := Measure.le_iff.2 fun s hs => by
    simp only [diracZ, diracHalfZ, Measure.sum_apply _ hs]
    have hinj : Function.Injective (fun k : ℤ => 2 * k) := fun a b h => by dsimp at h; omega
    let g : ℤ → ℝ≥0∞ := fun j => ((1 : ℝ≥0∞) • Measure.dirac ((j : ℝ) / 2)) s
    calc ∑' k : ℤ, ((1 : ℝ≥0∞) • Measure.dirac (k : ℝ)) s
        = ∑' k : ℤ, g (2 * k) := by
          refine tsum_congr fun k => ?_
          dsimp [g]
          have hk : (k : ℝ) = ((2 * k : ℤ) : ℝ) / 2 := by push_cast; ring
          rw [← hk]
      _ ≤ ∑' j : ℤ, g j := ENNReal.tsum_comp_le_tsum_of_injective hinj g
  exact hle_m _

lemma uniformlyTranslationBounded_deloneComb : UniformlyTranslationBounded deloneComb := by
  intro K hK
  obtain ⟨M, hM, hle⟩ := diracHalfZ_translate_le K hK
  refine ⟨M, hM, fun n t => le_trans ?_ (hle t)⟩
  have hle_m : deloneComb n ≤ diracHalfZ := Measure.le_iff.2 fun s hs => by
    simp only [deloneComb, diracHalfZ, Measure.sum_apply _ hs]
    refine ENNReal.tsum_le_tsum fun j => ?_
    dsimp [deloneWeight]
    split_ifs <;> simp
  exact hle_m _

open Classical in
/-- Exact evaluation of `∫ x, f x ∂(Measure.sum (fun j => c j • δ_{a j}))` on `closedBall 0 R`. -/
private lemma setIntegral_sum_dirac_closedBall {c : ℤ → ℝ≥0∞} (hc : ∀ j, c j ≠ ⊤)
    (a : ℤ → ℝ) (R : ℝ) (f : ℝ → ℝ) :
    ∫ x in closedBall (0 : ℝ) R, f x ∂(Measure.sum fun j : ℤ => c j • Measure.dirac (a j)) =
      ∑' j : ℤ, (if a j ∈ closedBall (0 : ℝ) R then (c j).toReal else 0) * f (a j) := by
  have hrest : (Measure.sum fun j : ℤ => c j • Measure.dirac (a j)).restrict (closedBall (0 : ℝ) R) =
      Measure.sum fun j : ℤ => (if a j ∈ closedBall (0 : ℝ) R then c j else 0) • Measure.dirac (a j) := by
    rw [Measure.restrict_sum _ measurableSet_closedBall]
    congr 1
    funext j
    ext s hs
    rw [Measure.restrict_apply hs, smul_apply, smul_apply,
      Measure.dirac_apply' _ (hs.inter measurableSet_closedBall),
      Measure.dirac_apply' _ hs]
    by_cases hj : a j ∈ closedBall (0 : ℝ) R
    · by_cases hsj : a j ∈ s <;> simp [hj, hsj]
    · by_cases hsj : a j ∈ s <;> simp [hj, hsj]
  rw [hrest, integral_sum_dirac (fun j => by split_ifs <;> [exact hc j; simp])]
  refine tsum_congr fun j => ?_
  by_cases hj : a j ∈ closedBall (0 : ℝ) R <;> simp [hj]

/-- Exact finite-interval pair-difference count:
the number of pairs `(j, k) ∈ [-N, N]^2` with `j - k = m` is `max 0 (2 * N + 1 - |m|)`. -/
private lemma card_pair_diff_Icc (N : ℤ) (hN : 0 ≤ N) (m : ℤ) :
    (((Finset.Icc (-N) N).filter fun k : ℤ => k + m ∈ Finset.Icc (-N) N).card : ℝ) =
      max 0 ((2 * N + 1 - |m| : ℤ) : ℝ) := by
  have hfilter : (Finset.Icc (-N) N).filter (fun k : ℤ => k + m ∈ Finset.Icc (-N) N) =
      Finset.Icc (max (-N) (-N - m)) (min N (N - m)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff]
    omega
  rw [hfilter, Int.card_Icc]
  set lo : ℤ := max (-N) (-N - m)
  set hi : ℤ := min N (N - m)
  have hdiff : hi + 1 - lo = 2 * N + 1 - |m| := by
    dsimp [lo, hi]
    rcases le_total m 0 with hm | hm
    · rw [abs_of_nonpos hm, min_eq_left (by omega), max_eq_right (by omega)]; omega
    · rw [abs_of_nonneg hm, min_eq_right (by omega), max_eq_left (by omega)]; omega
  rw [hdiff]
  rcases le_or_gt (2 * N + 1 - |m|) 0 with hle | hgt
  · have h0 : (2 * N + 1 - |m|).toNat = 0 := Int.toNat_of_nonpos hle
    have hle_r : ((2 * N + 1 - |m| : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [h0, Nat.cast_zero, max_eq_left hle_r]
  · have hpos : ((2 * N + 1 - |m|).toNat : ℤ) = 2 * N + 1 - |m| := Int.toNat_of_nonneg hgt.le
    have hgt_r : (0 : ℝ) ≤ ((2 * N + 1 - |m| : ℤ) : ℝ) := by exact_mod_cast hgt.le
    rw [max_eq_right hgt_r]
    exact_mod_cast hpos

/-- Algebraic reindexing of the double sum over `[-N, N]^2` by difference `m = j - k`. -/
private lemma double_sum_Icc_reindex (N : ℤ) (hN : 0 ≤ N) (g : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (-N) N, ∑ k ∈ Finset.Icc (-N) N, g (j - k) =
      ∑ m ∈ Finset.Icc (-(2 * N)) (2 * N), max 0 ((2 * N + 1 - |m| : ℤ) : ℝ) * g m := by
  have hstep1 : ∑ j ∈ Finset.Icc (-N) N, ∑ k ∈ Finset.Icc (-N) N, g (j - k) =
      ∑ k ∈ Finset.Icc (-N) N, ∑ m ∈ Finset.Icc (-(2 * N)) (2 * N),
        if k + m ∈ Finset.Icc (-N) N then g m else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter]
    rw [Finset.mem_Icc] at hk
    refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      rw [Finset.mem_Icc] at hj
      exact ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      exact ⟨k + m, hm.2, by omega⟩
    · intro j _; rfl
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_pair_diff_Icc N hN m]

/-- General lattice autocorrelation limit: for scale `s > 0`, `δ_{s ℤ} ⊛ δ̃_{s ℤ} = s⁻¹ • δ_{s ℤ}`! -/
private lemma scaled_lattice_autocorr_tendsto {s : ℝ} (hs : 0 < s) (f : 𝓢(ℝ, ℝ))
    (hsum : Summable fun m : ℤ => ‖f ((m : ℝ) * s)‖) :
    Tendsto
      (fun R : ℝ => volumeAvgAutocorr
        (Measure.sum fun j : ℤ => (1 : ℝ≥0∞) • Measure.dirac ((j : ℝ) * s)) R f)
      atTop (𝓝 (s⁻¹ * ∑' m : ℤ, f ((m : ℝ) * s))) := by
  set μ := Measure.sum fun j : ℤ => (1 : ℝ≥0∞) • Measure.dirac ((j : ℝ) * s)
  have hval_R : ∀ R : ℝ, 0 < R →
      volumeAvgAutocorr μ R f =
      ∑' m : ℤ, (max 0 ((2 * ⌊R / s⌋ + 1 - |m| : ℤ) : ℝ) / (2 * R)) * f ((m : ℝ) * s) := by
    intro R hR
    set N : ℤ := ⌊R / s⌋
    have hN : 0 ≤ N := Int.floor_nonneg.2 (div_nonneg hR.le hs.le)
    have hmem : ∀ j : ℤ, (j : ℝ) * s ∈ closedBall (0 : ℝ) R ↔ j ∈ Finset.Icc (-N) N := fun j => by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hs, Finset.mem_Icc]
      constructor
      · intro h
        have h1 : |(j : ℝ)| ≤ R / s := (le_div_iff₀ hs).2 h
        rw [abs_le] at h1
        have hhi : j ≤ N := Int.le_floor.2 h1.2
        have hlo : -N ≤ j := by
          have : -j ≤ N := Int.le_floor.2 (by push_cast; linarith)
          omega
        exact ⟨hlo, hhi⟩
      · rintro ⟨hlo, hhi⟩
        have h1 : (j : ℝ) ≤ R / s := le_trans (by exact_mod_cast hhi) (Int.floor_le (R / s))
        have h2 : -(R / s) ≤ (j : ℝ) := by
          have : -(j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show -j ≤ N by omega)
          linarith [Int.floor_le (R / s)]
        exact (le_div_iff₀ hs).1 (abs_le.2 ⟨h2, h1⟩)
    have hvol : volume.real (closedBall (0 : ℝ) R) = 2 * R := by
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add, Real.volume_real_Icc_of_le (by linarith)]
      ring
    dsimp [volumeAvgAutocorr]
    rw [hvol]
    have houter : ∫ x in closedBall (0 : ℝ) R, (∫ y in closedBall (0 : ℝ) R, f (x - y) ∂μ) ∂μ =
        ∑ j ∈ Finset.Icc (-N) N, ∑ k ∈ Finset.Icc (-N) N, f (((j - k : ℤ) : ℝ) * s) := by
      rw [setIntegral_sum_dirac_closedBall (fun _ => ENNReal.one_ne_top)]
      simp only [ENNReal.toReal_one]
      rw [tsum_eq_sum (s := Finset.Icc (-N) N) (fun j hj => by
        have hnot : (j : ℝ) * s ∉ closedBall (0 : ℝ) R := fun h => hj ((hmem j).1 h)
        simp [hnot])]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos ((hmem j).2 hj), one_mul]
      rw [setIntegral_sum_dirac_closedBall (fun _ => ENNReal.one_ne_top)]
      simp only [ENNReal.toReal_one]
      rw [tsum_eq_sum (s := Finset.Icc (-N) N) (fun k hk => by
        have hnot : (k : ℝ) * s ∉ closedBall (0 : ℝ) R := fun h => hk ((hmem k).1 h)
        simp [hnot])]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos ((hmem k).2 hk), one_mul]
      congr 1; push_cast; ring
    rw [houter, double_sum_Icc_reindex N hN (fun m => f ((m : ℝ) * s)), Finset.mul_sum]
    rw [tsum_eq_sum (s := Finset.Icc (-(2 * N)) (2 * N))]
    · refine Finset.sum_congr rfl fun m _ => by ring
    · intro m hm
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      have hle : 2 * N + 1 - |m| ≤ 0 := by
        rcases hm with hlt | hgt
        · rw [abs_of_nonpos (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      have hle_r : ((2 * N + 1 - |m| : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
      rw [max_eq_left hle_r, zero_div, zero_mul]
  have hmain : Tendsto
      (fun R : ℝ => ∑' m : ℤ, (max 0 ((2 * ⌊R / s⌋ + 1 - |m| : ℤ) : ℝ) / (2 * R)) * f ((m : ℝ) * s))
      atTop (𝓝 (∑' m : ℤ, s⁻¹ * f ((m : ℝ) * s))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℤ => (s⁻¹ + 1) * ‖f ((m : ℝ) * s)‖)
      (hsum.mul_left _) ?_ ?_
    · intro m
      have hcoeff : Tendsto (fun R : ℝ => max 0 ((2 * ⌊R / s⌋ + 1 - |m| : ℤ) : ℝ) / (2 * R))
          atTop (𝓝 s⁻¹) := by
        have hlo : Tendsto (fun R : ℝ => (2 * (R / s - 1) + 1 - (|m| : ℝ)) / (2 * R)) atTop (𝓝 s⁻¹) := by
          have heq : ∀ R : ℝ, R ≠ 0 →
              (2 * (R / s - 1) + 1 - (|m| : ℝ)) / (2 * R) = s⁻¹ - (1 + (|m| : ℝ)) / (2 * R) := fun R hR => by
            field_simp [hR, hs.ne']; ring
          have hsub : Tendsto (fun R : ℝ => s⁻¹ - (1 + (|m| : ℝ)) / (2 * R)) atTop (𝓝 (s⁻¹ - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id))
          rw [sub_zero] at hsub
          exact hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => (heq R hR.ne').symm)
        have hhi : Tendsto (fun R : ℝ => (2 * (R / s) + 1) / (2 * R)) atTop (𝓝 s⁻¹) := by
          have heq : ∀ R : ℝ, R ≠ 0 → (2 * (R / s) + 1) / (2 * R) = s⁻¹ + 1 / (2 * R) := fun R hR => by
            field_simp [hR, hs.ne']
          have hadd : Tendsto (fun R : ℝ => s⁻¹ + 1 / (2 * R)) atTop (𝓝 (s⁻¹ + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id))
          rw [add_zero] at hadd
          exact hadd.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => (heq R hR.ne').symm)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          refine le_trans ?_ (le_max_right 0 _)
          push_cast
          have hfl : R / s - 1 < (⌊R / s⌋ : ℝ) := Int.sub_one_lt_floor (R / s)
          linarith
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          rw [max_le_iff]
          have hfl : (⌊R / s⌋ : ℝ) ≤ R / s := Int.floor_le (R / s)
          refine ⟨by positivity, ?_⟩
          push_cast
          linarith [abs_nonneg (m : ℝ)]
      exact hcoeff.mul tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      intro m
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hnn : 0 ≤ max 0 ((2 * ⌊R / s⌋ + 1 - |m| : ℤ) : ℝ) / (2 * R) :=
        div_nonneg (le_max_left _ _) (by linarith)
      rw [abs_of_nonneg hnn]
      have hfl : (⌊R / s⌋ : ℝ) ≤ R / s := Int.floor_le (R / s)
      have hnum : max 0 ((2 * ⌊R / s⌋ + 1 - |m| : ℤ) : ℝ) ≤ 2 * (R / s) + 1 := by
        rw [max_le_iff]; refine ⟨by positivity, ?_⟩; push_cast; linarith [abs_nonneg (m : ℝ)]
      calc max 0 ((2 * ⌊R / s⌋ + 1 - |m| : ℤ) : ℝ) / (2 * R)
          ≤ (2 * (R / s) + 1) / (2 * R) := div_le_div_of_nonneg_right hnum (by linarith)
        _ = s⁻¹ + 1 / (2 * R) := by field_simp [hs.ne', (by linarith : R ≠ 0)]
        _ ≤ s⁻¹ + 1 := by
            have : 1 / (2 * R) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
            linarith
  rw [← tsum_mul_left]
  exact hmain.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => (hval_R R hR).symm)

lemma hasNaturalAutocorr_diracZ : HasNaturalAutocorr diracZ diracZ := by
  refine ⟨translationBounded_diracZ, fun f => ?_⟩
  have h1 := scaled_lattice_autocorr_tendsto (s := 1) zero_lt_one f (by simpa using summable_norm_schwartz_Z f)
  have hdir : diracZ = Measure.sum fun j : ℤ => (1 : ℝ≥0∞) • Measure.dirac ((j : ℝ) * 1) := by
    simp [diracZ]
  have hint : ∫ x, f x ∂diracZ = ∑' m : ℤ, f (m : ℝ) := by
    dsimp [diracZ]
    rw [integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
    simp
  rw [hint, hdir]
  simpa using h1

lemma hasNaturalAutocorr_diracHalfZ :
    HasNaturalAutocorr diracHalfZ ((2 : ℝ≥0∞) • diracHalfZ) := by
  have htb : TranslationBounded ((2 : ℝ≥0∞) • diracHalfZ) := by
    intro K hK
    obtain ⟨M, hM, hle⟩ := translationBounded_diracHalfZ K hK
    refine ⟨2 * M, ENNReal.mul_lt_top (by simp) hM, fun t => ?_⟩
    rw [smul_apply, smul_eq_mul]
    gcongr
    exact hle t
  refine ⟨htb, fun f => ?_⟩
  have h1 := scaled_lattice_autocorr_tendsto (s := 1 / 2) (by norm_num) f
    (by simpa [div_eq_mul_inv] using summable_norm_schwartz_halfZ f)
  have hdir : diracHalfZ = Measure.sum fun j : ℤ => (1 : ℝ≥0∞) • Measure.dirac ((j : ℝ) * (1 / 2)) := by
    simp [diracHalfZ, div_eq_mul_inv]
  have hint : ∫ x, f x ∂((2 : ℝ≥0∞) • diracHalfZ) = 2 * ∑' m : ℤ, f ((m : ℝ) / 2) := by
    rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
    dsimp [diracHalfZ]
    rw [integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
    simp
  rw [hint, hdir]
  simpa [div_eq_mul_inv] using h1

/-- Every `deloneComb n` has the exact same natural autocorrelation `2 • diracHalfZ` as `diracHalfZ`! -/
lemma hasNaturalAutocorr_deloneComb (n : ℕ) :
    HasNaturalAutocorr (deloneComb n) ((2 : ℝ≥0∞) • diracHalfZ) := by
  refine ⟨hasNaturalAutocorr_diracHalfZ.1, fun f => ?_⟩
  have hbase := hasNaturalAutocorr_diracHalfZ.2 f
  have hsum := summable_norm_schwartz_halfZ f
  -- Show `volumeAvgAutocorr (deloneComb n) R f - volumeAvgAutocorr diracHalfZ R f → 0` as `R → ∞`!
  set bad : Finset ℤ := Finset.Icc (-(2 * (n : ℤ) + 2)) (2 * (n : ℤ) + 2)
  have hweight_one : ∀ j : ℤ, j ∉ bad → deloneWeight n j = 1 := fun j hj => by
    dsimp [deloneWeight]
    rw [if_pos]
    right
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    omega
  have hdiff_bound : ∀ R : ℝ, 0 < R →
      |volumeAvgAutocorr (deloneComb n) R f - volumeAvgAutocorr diracHalfZ R f| ≤
      (2 * (bad.card : ℝ) * ∑' m : ℤ, ‖f ((m : ℝ) / 2)‖) / (2 * R) := by
    intro R hR
    set M : ℤ := ⌊2 * R⌋
    have hM : 0 ≤ M := Int.floor_nonneg.2 (by linarith)
    have hmem : ∀ j : ℤ, (j : ℝ) / 2 ∈ closedBall (0 : ℝ) R ↔ j ∈ Finset.Icc (-M) M := fun j => by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        Finset.mem_Icc]
      constructor
      · intro h
        have h1 : |(j : ℝ)| ≤ 2 * R := by
          have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).1 h
          linarith
        rw [abs_le] at h1
        have hhi : j ≤ M := Int.le_floor.2 h1.2
        have hlo : -M ≤ j := by
          have : -j ≤ M := Int.le_floor.2 (by push_cast; linarith)
          omega
        exact ⟨hlo, hhi⟩
      · rintro ⟨hlo, hhi⟩
        have h1 : (j : ℝ) ≤ 2 * R := le_trans (by exact_mod_cast hhi) (Int.floor_le (2 * R))
        have h2 : -(2 * R) ≤ (j : ℝ) := by
          have : -(j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show -j ≤ M by omega)
          linarith [Int.floor_le (2 * R)]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have habs : |(j : ℝ)| ≤ 2 * R := abs_le.2 ⟨h2, h1⟩
        linarith
    have hvol : volume.real (closedBall (0 : ℝ) R) = 2 * R := by
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add, Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hdel : ∫ x in closedBall (0 : ℝ) R, (∫ y in closedBall (0 : ℝ) R, f (x - y) ∂(deloneComb n)) ∂(deloneComb n) =
        ∑ j ∈ Finset.Icc (-M) M, ∑ k ∈ Finset.Icc (-M) M,
          ((deloneWeight n j).toReal * (deloneWeight n k).toReal) * f (((j - k : ℤ) : ℝ) / 2) := by
      dsimp [deloneComb]
      rw [setIntegral_sum_dirac_closedBall (fun j => by dsimp [deloneWeight]; split_ifs <;> simp)]
      rw [tsum_eq_sum (s := Finset.Icc (-M) M) (fun j hj => by
        have hnot : (j : ℝ) / 2 ∉ closedBall (0 : ℝ) R := fun h => hj ((hmem j).1 h)
        simp [hnot])]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos ((hmem j).2 hj)]
      rw [setIntegral_sum_dirac_closedBall (fun k => by dsimp [deloneWeight]; split_ifs <;> simp)]
      rw [tsum_eq_sum (s := Finset.Icc (-M) M) (fun k hk => by
        have hnot : (k : ℝ) / 2 ∉ closedBall (0 : ℝ) R := fun h => hk ((hmem k).1 h)
        simp [hnot])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos ((hmem k).2 hk)]
      have hsub : (j : ℝ) / 2 - (k : ℝ) / 2 = ((j - k : ℤ) : ℝ) / 2 := by push_cast; ring
      rw [hsub]; ring
    have hhalf : ∫ x in closedBall (0 : ℝ) R, (∫ y in closedBall (0 : ℝ) R, f (x - y) ∂diracHalfZ) ∂diracHalfZ =
        ∑ j ∈ Finset.Icc (-M) M, ∑ k ∈ Finset.Icc (-M) M, f (((j - k : ℤ) : ℝ) / 2) := by
      dsimp [diracHalfZ]
      rw [setIntegral_sum_dirac_closedBall (fun _ => ENNReal.one_ne_top)]
      simp only [ENNReal.toReal_one]
      rw [tsum_eq_sum (s := Finset.Icc (-M) M) (fun j hj => by
        have hnot : (j : ℝ) / 2 ∉ closedBall (0 : ℝ) R := fun h => hj ((hmem j).1 h)
        simp [hnot])]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos ((hmem j).2 hj), one_mul]
      rw [setIntegral_sum_dirac_closedBall (fun _ => ENNReal.one_ne_top)]
      simp only [ENNReal.toReal_one]
      rw [tsum_eq_sum (s := Finset.Icc (-M) M) (fun k hk => by
        have hnot : (k : ℝ) / 2 ∉ closedBall (0 : ℝ) R := fun h => hk ((hmem k).1 h)
        simp [hnot])]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos ((hmem k).2 hk), one_mul]
      congr 1; push_cast; ring
    dsimp [volumeAvgAutocorr]
    rw [hvol, hdel, hhalf, ← mul_sub, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < 2 * R),
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j k : ℤ,
        |((deloneWeight n j).toReal * (deloneWeight n k).toReal) * f (((j - k : ℤ) : ℝ) / 2) -
          f (((j - k : ℤ) : ℝ) / 2)| ≤
        ((if j ∈ bad then (1 : ℝ) else 0) + (if k ∈ bad then (1 : ℝ) else 0)) *
          ‖f (((j - k : ℤ) : ℝ) / 2)‖ := fun j k => by
      have hfactor : ((deloneWeight n j).toReal * (deloneWeight n k).toReal) * f (((j - k : ℤ) : ℝ) / 2) -
          f (((j - k : ℤ) : ℝ) / 2) =
          ((deloneWeight n j).toReal * (deloneWeight n k).toReal - 1) * f (((j - k : ℤ) : ℝ) / 2) := by ring
      rw [hfactor, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hj : j ∈ bad
      · have hwj : (deloneWeight n j).toReal = 0 ∨ (deloneWeight n j).toReal = 1 := by
          dsimp [deloneWeight]; split_ifs <;> simp
        have hwk : (deloneWeight n k).toReal = 0 ∨ (deloneWeight n k).toReal = 1 := by
          dsimp [deloneWeight]; split_ifs <;> simp
        have hnn_k : 0 ≤ (if k ∈ bad then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        rw [if_pos hj]
        rcases hwj with h1 | h1 <;> rcases hwk with h2 | h2 <;> simp [h1, h2] <;> linarith
      · by_cases hk : k ∈ bad
        · have hwj : (deloneWeight n j).toReal = 1 := by rw [hweight_one j hj]; simp
          have hwk : (deloneWeight n k).toReal = 0 ∨ (deloneWeight n k).toReal = 1 := by
            dsimp [deloneWeight]; split_ifs <;> simp
          rw [if_neg hj, if_pos hk, zero_add]
          rcases hwk with h2 | h2 <;> simp [hwj, h2]
        · rw [hweight_one j hj, hweight_one k hk, if_neg hj, if_neg hk]
          simp
    have hrow : ∀ j : ℤ, ∑ k ∈ Finset.Icc (-M) M, ‖f (((j - k : ℤ) : ℝ) / 2)‖ ≤
        ∑' m : ℤ, ‖f ((m : ℝ) / 2)‖ := fun j => by
      have hinj : Function.Injective (fun k : ℤ => j - k) := fun a b h => by dsimp at h; omega
      have h1 : ∑ k ∈ Finset.Icc (-M) M, ‖f (((j - k : ℤ) : ℝ) / 2)‖ =
          ∑ m ∈ (Finset.Icc (-M) M).image (fun k => j - k), ‖f ((m : ℝ) / 2)‖ := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      rw [h1]
      exact hsum.sum_le_tsum _ (fun m _ => norm_nonneg _)
    have hcol : ∀ k : ℤ, ∑ j ∈ Finset.Icc (-M) M, ‖f (((j - k : ℤ) : ℝ) / 2)‖ ≤
        ∑' m : ℤ, ‖f ((m : ℝ) / 2)‖ := fun k => by
      have hinj : Function.Injective (fun j : ℤ => j - k) := fun a b h => by dsimp at h; omega
      have h1 : ∑ j ∈ Finset.Icc (-M) M, ‖f (((j - k : ℤ) : ℝ) / 2)‖ =
          ∑ m ∈ (Finset.Icc (-M) M).image (fun j => j - k), ‖f ((m : ℝ) / 2)‖ := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      rw [h1]
      exact hsum.sum_le_tsum _ (fun m _ => norm_nonneg _)
    calc |∑ j ∈ Finset.Icc (-M) M,
            ((∑ k ∈ Finset.Icc (-M) M, ((deloneWeight n j).toReal * (deloneWeight n k).toReal) *
                f (((j - k : ℤ) : ℝ) / 2)) -
              (∑ k ∈ Finset.Icc (-M) M, f (((j - k : ℤ) : ℝ) / 2)))|
        ≤ ∑ j ∈ Finset.Icc (-M) M,
            |(∑ k ∈ Finset.Icc (-M) M, ((deloneWeight n j).toReal * (deloneWeight n k).toReal) *
                f (((j - k : ℤ) : ℝ) / 2)) -
              (∑ k ∈ Finset.Icc (-M) M, f (((j - k : ℤ) : ℝ) / 2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc (-M) M, ∑ k ∈ Finset.Icc (-M) M,
            (((if j ∈ bad then (1 : ℝ) else 0) + (if k ∈ bad then (1 : ℝ) else 0)) *
              ‖f (((j - k : ℤ) : ℝ) / 2)‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun k _ => hpt j k)
      _ = (∑ j ∈ Finset.Icc (-M) M, (if j ∈ bad then (1 : ℝ) else 0) *
            ∑ k ∈ Finset.Icc (-M) M, ‖f (((j - k : ℤ) : ℝ) / 2)‖) +
          (∑ k ∈ Finset.Icc (-M) M, (if k ∈ bad then (1 : ℝ) else 0) *
            ∑ j ∈ Finset.Icc (-M) M, ‖f (((j - k : ℤ) : ℝ) / 2)‖) := by
          have h1 : ∀ j, ∑ k ∈ Finset.Icc (-M) M,
              (((if j ∈ bad then (1 : ℝ) else 0) + (if k ∈ bad then (1 : ℝ) else 0)) *
                ‖f (((j - k : ℤ) : ℝ) / 2)‖) =
              ((if j ∈ bad then (1 : ℝ) else 0) * ∑ k ∈ Finset.Icc (-M) M, ‖f (((j - k : ℤ) : ℝ) / 2)‖) +
              (∑ k ∈ Finset.Icc (-M) M, (if k ∈ bad then (1 : ℝ) else 0) * ‖f (((j - k : ℤ) : ℝ) / 2)‖) := by
            intro j
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          simp_rw [h1, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ j ∈ Finset.Icc (-M) M, (if j ∈ bad then (1 : ℝ) else 0) * ∑' m : ℤ, ‖f ((m : ℝ) / 2)‖) +
          (∑ k ∈ Finset.Icc (-M) M, (if k ∈ bad then (1 : ℝ) else 0) * ∑' m : ℤ, ‖f ((m : ℝ) / 2)‖) := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hrow j) (by split_ifs <;> norm_num)
          · refine Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hcol k) (by split_ifs <;> norm_num)
      _ ≤ (bad.card : ℝ) * (∑' m : ℤ, ‖f ((m : ℝ) / 2)‖) +
          (bad.card : ℝ) * (∑' m : ℤ, ‖f ((m : ℝ) / 2)‖) := by
          have hcard : ∑ j ∈ Finset.Icc (-M) M, (if j ∈ bad then (1 : ℝ) else 0) ≤ (bad.card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)
          have hts_nn : 0 ≤ ∑' m : ℤ, ‖f ((m : ℝ) / 2)‖ := tsum_nonneg fun _ => norm_nonneg _
          rw [← Finset.sum_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hcard hts_nn)
            (mul_le_mul_of_nonneg_right hcard hts_nn)
      _ = 2 * (bad.card : ℝ) * ∑' m : ℤ, ‖f ((m : ℝ) / 2)‖ := by ring
  have hdiff_zero : Tendsto
      (fun R : ℝ => volumeAvgAutocorr (deloneComb n) R f - volumeAvgAutocorr diracHalfZ R f)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun R : ℝ => (2 * (bad.card : ℝ) * ∑' m : ℤ, ‖f ((m : ℝ) / 2)‖) / (2 * R))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by simpa [Real.norm_eq_abs] using hdiff_bound R hR)
      hupper
  have hcomb := hdiff_zero.add hbase
  simpa [sub_add_cancel] using hcomb

/-- **Main Theorem 3 (Purely Atomic Unweighted Delone-Set Dirac Comb Counterexample to Conjecture 4.1):**
Even restricting to purely atomic, positive, unweighted Delone-set Dirac combs
`μ_n = δ_ℤ + ∑_{|k| ≥ n} δ_{k + 1/2}` on `ℝ`, `μ_n` is uniformly translation bounded,
`μ_n → δ_ℤ` weak-$\ast$ in `𝓢(ℝ)'`, `μ_n ⊛ μ̃_n = 2 • δ_{(1/2)ℤ}`, `δ_ℤ ⊛ δ̃_ℤ = δ_ℤ`,
and on the explicit smooth bump `φ = witnessSchwartz ℝ ∈ 𝓢(ℝ, ℝ)`:
`(μ_n ⊛ μ̃_n)(φ) = 2` for every `n`, while `(δ_ℤ ⊛ δ̃_ℤ)(φ) = 1`! -/
theorem conjecture41_disproof_delone_dirac_comb_1d :
    UniformlyTranslationBounded deloneComb ∧
    TranslationBounded diracZ ∧
    WeakStarTendsto deloneComb diracZ ∧
    (∀ n : ℕ, HasNaturalAutocorr (deloneComb n) ((2 : ℝ≥0∞) • diracHalfZ)) ∧
    HasNaturalAutocorr diracZ diracZ ∧
    (∀ n : ℕ, ∫ x, witnessSchwartz ℝ x ∂((2 : ℝ≥0∞) • diracHalfZ) = 2) ∧
    ∫ x, witnessSchwartz ℝ x ∂diracZ = 1 := by
  have hweak : WeakStarTendsto deloneComb diracZ := fun f => by
    have hsum := summable_norm_schwartz_halfZ f
    have hdel : ∀ n : ℕ, ∫ x, f x ∂(deloneComb n) =
        ∑' j : ℤ, (deloneWeight n j).toReal * f ((j : ℝ) / 2) := fun n => by
      dsimp [deloneComb]
      rw [integral_sum_dirac (fun j => by dsimp [deloneWeight]; split_ifs <;> simp)]
      simp [smul_eq_mul]
    have hZ : ∫ x, f x ∂diracZ =
        ∑' j : ℤ, (if Even j then (1 : ℝ) else 0) * f ((j : ℝ) / 2) := by
      dsimp [diracZ]
      rw [integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
      simp only [ENNReal.toReal_one, one_smul]
      have hts := tsum_eq_tsum_of_ne_zero_bij
        (f := fun j : ℤ => (if Even j then (1 : ℝ) else 0) * f ((j : ℝ) / 2))
        (g := fun k : ℤ => f (k : ℝ))
        (fun k => 2 * k.1)
        (fun a b h => Subtype.ext (by dsimp at h; omega))
        (fun j hj => by
          simp only [Function.mem_support, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero,
            imp_false, not_not, not_or] at hj
          rcases hj.1 with ⟨k, hk⟩
          have hfk : f (k : ℝ) ≠ 0 := by
            have hjk : ((j : ℝ) / 2) = (k : ℝ) := by rw [hk]; push_cast; ring
            simpa [hjk] using hj.2
          exact ⟨⟨k, hfk⟩, by dsimp; omega⟩)
        (fun k => by
          have hev : Even (2 * k.1) := ⟨k.1, by omega⟩
          rw [if_pos hev, one_mul]
          congr 1; push_cast; ring)
      exact hts.symm
    simp_rw [hdel]
    rw [hZ]
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℤ => ‖f ((j : ℝ) / 2)‖) hsum ?_ ?_
    · intro j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ((j / 2).natAbs + 1)] with n hn
      dsimp [deloneWeight]
      by_cases hev : Even j
      · simp [hev]
      · have hnot : ¬ n ≤ (j / 2).natAbs := by omega
        simp [hev, hnot]
    · exact Eventually.of_forall fun n j => by
        rw [norm_mul, Real.norm_eq_abs]
        have hw : |(deloneWeight n j).toReal| ≤ 1 := by
          dsimp [deloneWeight]; split_ifs <;> norm_num
        calc |(deloneWeight n j).toReal| * ‖f ((j : ℝ) / 2)‖
            ≤ 1 * ‖f ((j : ℝ) / 2)‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
          _ = ‖f ((j : ℝ) / 2)‖ := one_mul _
  have hval_half : ∫ x, witnessSchwartz ℝ x ∂((2 : ℝ≥0∞) • diracHalfZ) = 2 := by
    rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
    dsimp [diracHalfZ]
    rw [integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
    simp only [ENNReal.toReal_one, one_smul]
    rw [tsum_eq_single (0 : ℤ)]
    · simp [witnessSchwartz_apply_zero]
    · intro j hj
      have hge : (1 / 4 : ℝ) ≤ ‖(j : ℝ) / 2‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
        linarith
      exact witnessSchwartz_zero_of_le_norm hge
  have hval_Z : ∫ x, witnessSchwartz ℝ x ∂diracZ = 1 := by
    dsimp [diracZ]
    rw [integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
    simp only [ENNReal.toReal_one, one_smul]
    rw [tsum_eq_single (0 : ℤ)]
    · simp [witnessSchwartz_apply_zero]
    · intro k hk
      have hge : (1 / 4 : ℝ) ≤ ‖(k : ℝ)‖ := by
        rw [Real.norm_eq_abs]
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        linarith
      exact witnessSchwartz_zero_of_le_norm hge
  exact ⟨uniformlyTranslationBounded_deloneComb, translationBounded_diracZ, hweak,
    hasNaturalAutocorr_deloneComb, hasNaturalAutocorr_diracZ, fun _ => hval_half, hval_Z⟩

end DeloneDiracCombDisproof

/-! ## Section 6: Main Theorem 4 — Quantitative Positive Repair Under Besicovitch `B¹` & `L^∞` Convergence (ALL `d ≥ 1`) -/

section PositiveRepair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- **Quantitative Besicovitch $B^1$ Stability Inequality (All Dimensions):**
For any two nonnegative measurable densities `g₁, g₂ : E → ℝ` bounded by `M`, any `R > 0`, and any
continuous integrable `f : E → ℝ`:
`|volumeAvgAutocorr (g₁ · vol) R f - volumeAvgAutocorr (g₂ · vol) R f|`
`≤ 2 * M * (∫ z, ‖f z‖) * ((vol.real B_R)⁻¹ * ∫ x in B_R, |g₁ x - g₂ x|)`. -/
theorem volumeAvgAutocorr_besicovitch_bound {g₁ g₂ : E → ℝ} {M : ℝ}
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg₁_nn : ∀ x, 0 ≤ g₁ x) (hg₂_nn : ∀ x, 0 ≤ g₂ x)
    (hg₁_le : ∀ x, g₁ x ≤ M) (hg₂_le : ∀ x, g₂ x ≤ M)
    {R : ℝ} (hR : 0 < R) {f : E → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure E)) :
    |volumeAvgAutocorr (volume.withDensity fun x => ENNReal.ofReal (g₁ x)) R f -
     volumeAvgAutocorr (volume.withDensity fun x => ENNReal.ofReal (g₂ x)) R f| ≤
      2 * M * (∫ z : E, ‖f z‖) *
        ((volume.real (closedBall (0 : E) R))⁻¹ *
          ∫ x in closedBall (0 : E) R, |g₁ x - g₂ x|) := by
  have hM : 0 ≤ M := le_trans (hg₁_nn 0) (hg₁_le 0)
  set B := closedBall (0 : E) R
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_fin : volume B ≠ ⊤ := (isCompact_closedBall (0 : E) R).measure_lt_top.ne
  have hBR_pos : 0 < volume.real B := volume_real_closedBall_pos hR
  rw [volumeAvgAutocorr_withDensity hg₁_meas hg₁_nn hg₁_le hf_cont hf_int,
      volumeAvgAutocorr_withDensity hg₂_meas hg₂_nn hg₂_le hf_cont hf_int]
  set K₁ : E → ℝ := fun z => (volume.real B)⁻¹ * ∫ y in B, B.indicator (fun w => g₁ w * g₁ y) (z + y)
  set K₂ : E → ℝ := fun z => (volume.real B)⁻¹ * ∫ y in B, B.indicator (fun w => g₂ w * g₂ y) (z + y)
  have hdiff_int : Integrable (fun x : E => |g₁ x - g₂ x|) (volume.restrict B) := by
    refine Integrable.mono' (integrableOn_const (C := 2 * M) (hs := hB_fin))
      (continuous_abs.measurable.comp (hg₁_meas.sub hg₂_meas)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h1 : |g₁ x| ≤ M := by rw [abs_of_nonneg (hg₁_nn x)]; exact hg₁_le x
    have h2 : |g₂ x| ≤ M := by rw [abs_of_nonneg (hg₂_nn x)]; exact hg₂_le x
    linarith [abs_sub (g₁ x) (g₂ x)]
  -- Pointwise kernel bound: `|K₁ z - K₂ z| ≤ 2 * M * (volume.real B)⁻¹ * ∫ x in B, |g₁ x - g₂ x|`!
  have hK_bound : ∀ z : E, |K₁ z - K₂ z| ≤
      2 * M * ((volume.real B)⁻¹ * ∫ x in B, |g₁ x - g₂ x|) := fun z => by
    have hi₁ : IntegrableOn (fun y : E => B.indicator (fun w => g₁ w * g₁ y) (z + y)) B volume := by
      refine Integrable.mono' (integrableOn_const (C := M * M) (hs := hB_fin)) ?_ (ae_of_all _ fun y => ?_)
      · have heq' : (fun y : E => B.indicator (fun w => g₁ w * g₁ y) (z + y)) =
            {y : E | z + y ∈ B}.indicator (fun y => g₁ (z + y) * g₁ y) := by
          funext y; by_cases hy : z + y ∈ B <;> simp [hy]
        rw [heq']
        exact (((hg₁_meas.comp (measurable_const.add measurable_id)).mul hg₁_meas).indicator
          (hB_meas.preimage (measurable_const.add measurable_id))).aestronglyMeasurable
      · by_cases hy : z + y ∈ B
        · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg₁_nn _) (hg₁_nn _))]
          exact mul_le_mul (hg₁_le _) (hg₁_le _) (hg₁_nn _) hM
        · simp [indicator_of_notMem hy, mul_nonneg hM hM]
    have hi₂ : IntegrableOn (fun y : E => B.indicator (fun w => g₂ w * g₂ y) (z + y)) B volume := by
      refine Integrable.mono' (integrableOn_const (C := M * M) (hs := hB_fin)) ?_ (ae_of_all _ fun y => ?_)
      · have heq' : (fun y : E => B.indicator (fun w => g₂ w * g₂ y) (z + y)) =
            {y : E | z + y ∈ B}.indicator (fun y => g₂ (z + y) * g₂ y) := by
          funext y; by_cases hy : z + y ∈ B <;> simp [hy]
        rw [heq']
        exact (((hg₂_meas.comp (measurable_const.add measurable_id)).mul hg₂_meas).indicator
          (hB_meas.preimage (measurable_const.add measurable_id))).aestronglyMeasurable
      · by_cases hy : z + y ∈ B
        · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg₂_nn _) (hg₂_nn _))]
          exact mul_le_mul (hg₂_le _) (hg₂_le _) (hg₂_nn _) hM
        · simp [indicator_of_notMem hy, mul_nonneg hM hM]
    have hshift_int : Integrable (fun y : E => B.indicator (fun x => |g₁ x - g₂ x|) (z + y)) volume := by
      have h0 : Integrable (fun x : E => B.indicator (fun x => |g₁ x - g₂ x|) x) volume :=
        IntegrableOn.integrable_indicator hdiff_int hB_meas
      simpa [add_comm] using h0.comp_add_left z
    have hpt : ∀ y : E,
        ‖B.indicator (fun w => g₁ w * g₁ y) (z + y) - B.indicator (fun w => g₂ w * g₂ y) (z + y)‖ ≤
        M * B.indicator (fun x => |g₁ x - g₂ x|) (z + y) + M * |g₁ y - g₂ y| := fun y => by
      by_cases hy : z + y ∈ B
      · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy, Real.norm_eq_abs]
        have hdecomp : g₁ (z + y) * g₁ y - g₂ (z + y) * g₂ y =
            (g₁ (z + y) - g₂ (z + y)) * g₁ y + g₂ (z + y) * (g₁ y - g₂ y) := by ring
        rw [hdecomp]
        have h1 := abs_add_le ((g₁ (z + y) - g₂ (z + y)) * g₁ y) (g₂ (z + y) * (g₁ y - g₂ y))
        rw [abs_mul, abs_mul, abs_of_nonneg (hg₁_nn y), abs_of_nonneg (hg₂_nn (z + y))] at h1
        have h2 : |g₁ (z + y) - g₂ (z + y)| * g₁ y ≤ M * |g₁ (z + y) - g₂ (z + y)| := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hg₁_le y) (abs_nonneg _)
        have h3 : g₂ (z + y) * |g₁ y - g₂ y| ≤ M * |g₁ y - g₂ y| :=
          mul_le_mul_of_nonneg_right (hg₂_le (z + y)) (abs_nonneg _)
        linarith
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem hy, sub_self,
          norm_zero, mul_zero, zero_add]
        exact mul_nonneg hM (abs_nonneg _)
    have hinner : |∫ y in B, (B.indicator (fun w => g₁ w * g₁ y) (z + y) -
          B.indicator (fun w => g₂ w * g₂ y) (z + y))| ≤ 2 * M * ∫ x in B, |g₁ x - g₂ x| := by
      calc |∫ y in B, (B.indicator (fun w => g₁ w * g₁ y) (z + y) -
              B.indicator (fun w => g₂ w * g₂ y) (z + y))|
          ≤ ∫ y in B, ‖B.indicator (fun w => g₁ w * g₁ y) (z + y) -
              B.indicator (fun w => g₂ w * g₂ y) (z + y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in B, (M * B.indicator (fun x => |g₁ x - g₂ x|) (z + y) + M * |g₁ y - g₂ y|) :=
            integral_mono (hi₁.sub hi₂).norm
              ((hshift_int.integrableOn.const_mul M).add (hdiff_int.const_mul M)) hpt
        _ = M * (∫ y in B, B.indicator (fun x => |g₁ x - g₂ x|) (z + y)) +
            M * (∫ y in B, |g₁ y - g₂ y|) := by
            rw [integral_add (hshift_int.integrableOn.const_mul M) (hdiff_int.const_mul M),
                integral_const_mul, integral_const_mul]
        _ ≤ M * (∫ y : E, B.indicator (fun x => |g₁ x - g₂ x|) (z + y)) +
            M * (∫ y in B, |g₁ y - g₂ y|) := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ hM) le_rfl
            exact setIntegral_le_integral hshift_int (ae_of_all _ fun y => by
              by_cases hy : z + y ∈ B <;> simp [hy, abs_nonneg])
        _ = M * (∫ x in B, |g₁ x - g₂ x|) + M * (∫ x in B, |g₁ x - g₂ x|) := by
            rw [integral_add_left_eq_self _ z, integral_indicator hB_meas]
        _ = 2 * M * ∫ x in B, |g₁ x - g₂ x| := by ring
    dsimp [K₁, K₂]
    rw [← mul_sub, ← integral_sub hi₁ hi₂, abs_mul, abs_inv, abs_of_pos hBR_pos]
    calc (volume.real B)⁻¹ * |∫ y in B, (B.indicator (fun w => g₁ w * g₁ y) (z + y) -
            B.indicator (fun w => g₂ w * g₂ y) (z + y))|
        ≤ (volume.real B)⁻¹ * (2 * M * ∫ x in B, |g₁ x - g₂ x|) :=
          mul_le_mul_of_nonneg_left hinner (inv_nonneg.2 hBR_pos.le)
      _ = 2 * M * ((volume.real B)⁻¹ * ∫ x in B, |g₁ x - g₂ x|) := by ring
  -- Integrability of `f z * K₁ z` and `f z * K₂ z`:
  have hK_int : ∀ (g : E → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ M),
      Integrable (fun z : E => f z * ((volume.real B)⁻¹ *
        ∫ y in B, B.indicator (fun w => g w * g y) (z + y))) volume := by
    intro g hg_meas hg_nn hg_le
    have hmeas_k : Measurable (fun z : E => ∫ y in B, B.indicator (fun w => g w * g y) (z + y)) := by
      have h2 : Measurable (fun p : E × E => B.indicator (fun w => g w * g p.2) (p.1 + p.2)) := by
        have heq' : (fun p : E × E => B.indicator (fun w => g w * g p.2) (p.1 + p.2)) =
            {p : E × E | p.1 + p.2 ∈ B}.indicator (fun p => g (p.1 + p.2) * g p.2) := by
          funext p; by_cases hp : p.1 + p.2 ∈ B <;> simp [hp]
        rw [heq']
        exact ((hg_meas.comp (measurable_fst.add measurable_snd)).mul
          (hg_meas.comp measurable_snd)).indicator
          (hB_meas.preimage (measurable_fst.add measurable_snd))
      exact h2.stronglyMeasurable.integral_prod_right' |>.measurable
    refine Integrable.mono' (hf_int.norm.const_mul (M * M))
      (hf_cont.measurable.mul (measurable_const.mul hmeas_k)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hnn : 0 ≤ ∫ y in B, B.indicator (fun w => g w * g y) (z + y) :=
      integral_nonneg fun y => by
        by_cases hy : z + y ∈ B
        · rw [indicator_of_mem hy]; exact mul_nonneg (hg_nn _) (hg_nn _)
        · simp [indicator_of_notMem hy]
    have hle : ∫ y in B, B.indicator (fun w => g w * g y) (z + y) ≤ (M * M) * volume.real B := by
      calc _ ≤ ∫ _ in B, (M * M) :=
            integral_mono_of_nonneg (ae_of_all _ fun y => by
                by_cases hy : z + y ∈ B
                · rw [indicator_of_mem hy]; exact mul_nonneg (hg_nn _) (hg_nn _)
                · simp [indicator_of_notMem hy])
              (integrableOn_const (hs := hB_fin))
              (ae_of_all _ fun y => by
                by_cases hy : z + y ∈ B
                · rw [indicator_of_mem hy]; exact mul_le_mul (hg_le _) (hg_le _) (hg_nn _) hM
                · simp [indicator_of_notMem hy, mul_nonneg hM hM])
        _ = (M * M) * volume.real B := by simp [mul_comm]
    rw [norm_mul, Real.norm_eq_abs (f z), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 hBR_pos.le) hnn)]
    have hrat : (volume.real B)⁻¹ * ∫ y in B, B.indicator (fun w => g w * g y) (z + y) ≤ M * M := by
      calc _ ≤ (volume.real B)⁻¹ * ((M * M) * volume.real B) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hBR_pos.le)
        _ = M * M := by field_simp [hBR_pos.ne']
    calc |f z| * ((volume.real B)⁻¹ * ∫ y in B, B.indicator (fun w => g w * g y) (z + y))
        ≤ |f z| * (M * M) := mul_le_mul_of_nonneg_left hrat (abs_nonneg _)
      _ = (M * M) * ‖f z‖ := by rw [mul_comm, Real.norm_eq_abs]
  have h1 := hK_int g₁ hg₁_meas hg₁_nn hg₁_le
  have h2 := hK_int g₂ hg₂_meas hg₂_nn hg₂_le
  rw [← integral_sub h1 h2]
  set C : ℝ := 2 * M * ((volume.real B)⁻¹ * ∫ x in B, |g₁ x - g₂ x|)
  calc |∫ z : E, (f z * K₁ z - f z * K₂ z)|
      ≤ ∫ z : E, ‖f z * K₁ z - f z * K₂ z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : E, C * ‖f z‖ := by
        refine integral_mono (h1.sub h2).norm (hf_int.norm.const_mul C) fun z => ?_
        have hfac : f z * K₁ z - f z * K₂ z = f z * (K₁ z - K₂ z) := by ring
        rw [hfac, norm_mul, Real.norm_eq_abs (K₁ z - K₂ z), mul_comm]
        exact mul_le_mul_of_nonneg_right (hK_bound z) (norm_nonneg _)
    _ = C * ∫ z : E, ‖f z‖ := integral_const_mul C _
    _ = 2 * M * (∫ z : E, ‖f z‖) * ((volume.real B)⁻¹ * ∫ x in B, |g₁ x - g₂ x|) := by
        dsimp [C]; ring

/-- **Main Theorem 4 (Positive Repair Theorem — Continuity of Autocorrelation under Besicovitch `B¹` Convergence in ALL Dimensions):**
If uniformly bounded nonnegative measurable densities `g_n, g : E → ℝ` (`0 ≤ g_n, g ≤ M`) have
natural autocorrelations `γ_n, γ` and converge in the Besicovitch `B¹` seminorm
(`∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ᶠ R in atTop, (vol.real B_R)⁻¹ * ∫_{B_R} |g_n - g| ≤ ε`),
then `γ_n(f) → γ(f)` for EVERY Schwartz function `f : 𝓢(E, ℝ)`! -/
theorem besicovitch_autocorr_continuity_repair {g : ℕ → E → ℝ} {g₀ : E → ℝ} {M : ℝ}
    (hg_meas : ∀ n, Measurable (g n)) (hg₀_meas : Measurable g₀)
    (hg_nn : ∀ n x, 0 ≤ g n x) (hg₀_nn : ∀ x, 0 ≤ g₀ x)
    (hg_le : ∀ n x, g n x ≤ M) (hg₀_le : ∀ x, g₀ x ≤ M)
    {γ : ℕ → Measure E} {γ₀ : Measure E}
    (hγ : ∀ n, HasNaturalAutocorr (volume.withDensity fun x => ENNReal.ofReal (g n x)) (γ n))
    (hγ₀ : HasNaturalAutocorr (volume.withDensity fun x => ENNReal.ofReal (g₀ x)) γ₀)
    (hB1 : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ᶠ R : ℝ in atTop,
      (volume.real (closedBall (0 : E) R))⁻¹ *
        ∫ x in closedBall (0 : E) R, |g n x - g₀ x| ≤ ε) :
    WeakStarTendsto γ γ₀ := by
  have hM : 0 ≤ M := le_trans (hg₀_nn 0) (hg₀_le 0)
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L : ℝ := 2 * M * ∫ z : E, ‖f z‖
  have hL_nn : 0 ≤ L := mul_nonneg (by linarith) (integral_nonneg fun _ => norm_nonneg _)
  set δ : ℝ := ε / (L + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := hB1 δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hdiff_lim : Tendsto
      (fun R : ℝ => |volumeAvgAutocorr (volume.withDensity fun x => ENNReal.ofReal (g n x)) R f -
        volumeAvgAutocorr (volume.withDensity fun x => ENNReal.ofReal (g₀ x)) R f|)
      atTop (𝓝 |∫ x, f x ∂(γ n) - ∫ x, f x ∂γ₀|) :=
    ((hγ n).2 f).sub (hγ₀.2 f) |>.abs
  have hle_lim : |∫ x, f x ∂(γ n) - ∫ x, f x ∂γ₀| ≤ L * δ := by
    refine le_of_tendsto hdiff_lim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hN n hn] with R hR hB1_R
    calc _ ≤ L * ((volume.real (closedBall (0 : E) R))⁻¹ *
            ∫ x in closedBall (0 : E) R, |g n x - g₀ x|) :=
          volumeAvgAutocorr_besicovitch_bound (hg_meas n) hg₀_meas (hg_nn n) hg₀_nn
            (hg_le n) hg₀_le hR f.continuous f.integrable
      _ ≤ L * δ := mul_le_mul_of_nonneg_left hB1_R hL_nn
  rw [Real.dist_eq]
  have hLδ_lt : L * δ < ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  exact lt_of_le_of_lt hle_lim hLδ_lt

/-- **Corollary (Uniform `L^∞` Convergence Implies Continuity of Autocorrelation in ALL Dimensions):** -/
theorem uniform_autocorr_continuity_repair {g : ℕ → E → ℝ} {g₀ : E → ℝ} {M : ℝ}
    (hg_meas : ∀ n, Measurable (g n)) (hg₀_meas : Measurable g₀)
    (hg_nn : ∀ n x, 0 ≤ g n x) (hg₀_nn : ∀ x, 0 ≤ g₀ x)
    (hg_le : ∀ n x, g n x ≤ M) (hg₀_le : ∀ x, g₀ x ≤ M)
    {γ : ℕ → Measure E} {γ₀ : Measure E}
    (hγ : ∀ n, HasNaturalAutocorr (volume.withDensity fun x => ENNReal.ofReal (g n x)) (γ n))
    (hγ₀ : HasNaturalAutocorr (volume.withDensity fun x => ENNReal.ofReal (g₀ x)) γ₀)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E, |g n x - g₀ x| ≤ ε) :
    WeakStarTendsto γ γ₀ := by
  refine besicovitch_autocorr_continuity_repair hg_meas hg₀_meas hg_nn hg₀_nn hg_le hg₀_le hγ hγ₀ ?_
  intro ε hε
  obtain ⟨N, hN⟩ := hunif ε hε
  refine ⟨N, fun n hn => ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hBR_pos : 0 < volume.real (closedBall (0 : E) R) := volume_real_closedBall_pos hR
  have hB_fin : volume (closedBall (0 : E) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : E) R).measure_lt_top.ne
  have hle : ∫ x in closedBall (0 : E) R, |g n x - g₀ x| ≤ ε * volume.real (closedBall (0 : E) R) := by
    calc ∫ x in closedBall (0 : E) R, |g n x - g₀ x|
        ≤ ∫ _ in closedBall (0 : E) R, ε :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (integrableOn_const (hs := hB_fin)) (ae_of_all _ (hN n hn))
      _ = ε * volume.real (closedBall (0 : E) R) := by simp [mul_comm]
  calc (volume.real (closedBall (0 : E) R))⁻¹ * ∫ x in closedBall (0 : E) R, |g n x - g₀ x|
      ≤ (volume.real (closedBall (0 : E) R))⁻¹ * (ε * volume.real (closedBall (0 : E) R)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hBR_pos.le)
    _ = ε := by field_simp [hBR_pos.ne']

end PositiveRepair

end AutocorrelationWeakStarDisproof

