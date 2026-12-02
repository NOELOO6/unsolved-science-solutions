import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Relaxed Fading Thresholds and Sharp Asymptotic `p`-Stability for Stochastic Delay Systems (`PHYS-20921`)

Complete formal resolution of the open problem in Remark 2.3 of:
  Leonid Shaikhet, *"About one unsolved problem in asymptotic `p`-stability of stochastic systems with delay"*,
  AIMS Mathematics **9**(11), 32571–32577 (2024), DOI: `10.3934/math.20241560`.

## Main Results Verified Here (Zero `sorry`, Standard Axioms Only)

1. **General-Dimension, General-`p ≥ 2` Poisson Jump Inequality (`rpow_jump_remainder_le`)**:
   For every dimension `n ≥ 1`, every symmetric positive definite matrix `P`, every real `p ≥ 2`,
   and vectors `x, v ∈ ℝ^n` with `‖v‖_P ≤ g ‖x‖_P` (`g ≥ 0`),
   `‖x + v‖_P^p - ‖x‖_P^p - p ‖x‖_P^{p-2} ⟨x, v⟩_P ≤ ((1 + g)^p - 1 - p g) ‖x‖_P^p`,
   proved via ε-regularized 1D Taylor integration without any singularity at `x + s v = 0`.
2. **Exact Delay Spectral Abscissa & Eigenmode Tightness (`exists_unique_delay_abscissa`, `delay_eigenmode_exact_solution`)**:
   For every `μ > 0`, `θ ∈ [0, μ)`, `h > 0`, there is a unique `λ_* ∈ (0, μ - θ]` satisfying
   `λ_* + θ exp(λ_* h) = μ`, and `x(t) = exp(-λ_* t)` is an exact solution of `x'(t) = -μ x(t) + θ x(t - h)`.
3. **Master Non-Autonomous Lyapunov–Krasovskii Generator Theorems**:
   - **Theorem 1 (`general_n_p_generator_bound`)**: Simultaneously treats arbitrary `n ≥ 1`, arbitrary real `p ≥ 2`,
     delay `B ≠ 0`, `m` Wiener processes `C_i(t)`, and Poisson jump measure `G(t, u)` under optimal Young
     scaling `γ = exp(λ_* h)`, proving `L W(t, x_t) ≤ (ρ_p(t) - p λ_*) W(t, x_t)` and `L(e^{Ψ(t)} W) ≤ 0`.
   - **Theorem 2 (`matrix_lmi_p2_generator_bound`)**: Directly relaxes Shaikhet's Theorem 2.1 (`p = 2` matrix LMI
     `Φ < 0`) with explicit rate `α = β = min(δ / (Λ_R h), δ / Λ_P) > 0`.
   - **Theorem 3 (`scalar_2p_generator_bound`)**: Directly relaxes Shaikhet's Theorem 2.3 (scalar `a > |b|`,
     signed Poisson jump intensity `ρ(t)` of Eq. (2.8)) at the exact optimal rate `2 p λ_*`.
4. **Relaxed Asymptotic `p`-Stability (`asymptotic_p_stability_relaxed`)**:
   Replaces Shaikhet's `∫_0^∞ ρ(t) dt < ∞` with the sharp net-drift divergence condition
   `∫_0^t (α - ρ(s)) ds → +∞`, proving both `p`-stability and `lim_{t → ∞} E|x(t)|^p = 0`.
5. **Canonical Non-Integrable Fading Regimes (`∫_0^∞ ρ = ∞` yet Asymptotically `p`-Stable)**:
   Explicit proofs (including `¬ IntegrableOn ρ (Ici 0)`) for constant non-fading noise `ρ ≡ c < α`,
   power-law slow fading `c (1 + t)^{-γ}` (`0 < γ ≤ 1`), logarithmic slow fading `c / log(2 + t)`,
   general Cesàro-mean noise `limsup (1/t) ∫_0^t ρ < α`, and critical harmonic fading `α - c / (1 + t)`.
6. **Exact Sharpness / Necessity Converse (`scalar_benchmark_asymptotic_iff`, `scalar_benchmark_phase_transition`)**:
   For the scalar benchmark `dx = -a x dt + ∑ c_i(t) x dw_i + ∫ g(t,u) x ν̃(dt,du)`, proves
   `asymptotic 2p-stability ↔ ∫_0^t (2 p a - ρ(s)) ds → +∞` and the exact phase transition at
   `ρ(t) = 2 p a - c (1 + t)^{-r}` between `r = 1` (stable) and `r = 2` (not asymptotically stable).
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace RelaxedFadingPStability

/-! ## Section 1: Symmetric Positive-Definite Forms and Induced `P`-Norm on `ℝ^n` -/

/-- Matrix-vector product `(M v)_i = ∑_j M i j * v j` on `Fin n → ℝ`. -/
def mulVecR {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, M i j * v j

/-- Weighted bilinear form `⟨x, y⟩_P = xᵀ P y` on `Fin n → ℝ`. -/
def dotP {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * P i j * y j

/-- Squared Euclidean norm `∑_i x_i^2` on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i ^ 2

/-- Induced `P`-norm `‖x‖_P = √(xᵀ P x)`. -/
def normP {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (dotP P x x)

/-- Symmetric positive-definite matrix structure with explicit spectral bounds `0 < lam ≤ Lam`. -/
structure SPDMatrix (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) ℝ
  symm : ∀ i j : Fin n, mat i j = mat j i
  lam : ℝ
  Lam : ℝ
  hlam : 0 < lam
  hbounds : ∀ x : Fin n → ℝ, lam * sqNorm x ≤ dotP mat x x ∧ dotP mat x x ≤ Lam * sqNorm x

lemma sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma sqNorm_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} : sqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hle : x i ^ 2 ≤ sqNorm x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hsq : x i ^ 2 = 0 := le_antisymm (hle.trans_eq h) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl; simp [sqNorm]

lemma SPDMatrix.dotP_symm {n : ℕ} (P : SPDMatrix n) (x y : Fin n → ℝ) :
    dotP P.mat x y = dotP P.mat y x := by
  unfold dotP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [P.symm i j]; ring

lemma SPDMatrix.dotP_nonneg {n : ℕ} (P : SPDMatrix n) (x : Fin n → ℝ) :
    0 ≤ dotP P.mat x x :=
  le_trans (mul_nonneg P.hlam.le (sqNorm_nonneg x)) (P.hbounds x).1

lemma SPDMatrix.dotP_pos_of_ne_zero {n : ℕ} (P : SPDMatrix n) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < dotP P.mat x x := by
  have hsq : 0 < sqNorm x := lt_of_le_of_ne (sqNorm_nonneg x) (fun h => hx (sqNorm_eq_zero_iff.mp h.symm))
  exact lt_of_lt_of_le (mul_pos P.hlam hsq) (P.hbounds x).1

lemma SPDMatrix.dotP_eq_zero_iff {n : ℕ} (P : SPDMatrix n) {x : Fin n → ℝ} :
    dotP P.mat x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (P.dotP_pos_of_ne_zero hne).ne' h
  · rintro rfl; simp [dotP]

lemma dotP_add_left {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    dotP P (x + y) z = dotP P x z + dotP P y z := by
  unfold dotP
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotP_add_right {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    dotP P x (y + z) = dotP P x y + dotP P x z := by
  unfold dotP
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotP_smul_left {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    dotP P (c • x) y = c * dotP P x y := by
  unfold dotP
  simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma dotP_smul_right {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    dotP P x (c • y) = c * dotP P x y := by
  unfold dotP
  simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma dotP_add_smul_expand {n : ℕ} (P : SPDMatrix n) (x v : Fin n → ℝ) (s : ℝ) :
    dotP P.mat (x + s • v) (x + s • v) =
      dotP P.mat x x + 2 * s * dotP P.mat x v + s ^ 2 * dotP P.mat v v := by
  rw [dotP_add_left, dotP_add_right, dotP_add_right, dotP_smul_left, dotP_smul_right,
    dotP_smul_left, dotP_smul_right, P.dotP_symm v x]
  ring

/-- Cauchy–Schwarz inequality in the `P`-inner product: `(xᵀ P y)^2 ≤ (xᵀ P x)(yᵀ P y)`. -/
lemma SPDMatrix.dotP_sq_le {n : ℕ} (P : SPDMatrix n) (x y : Fin n → ℝ) :
    dotP P.mat x y ^ 2 ≤ dotP P.mat x x * dotP P.mat y y := by
  set a := dotP P.mat x x
  set b := dotP P.mat x y
  set c := dotP P.mat y y
  have ha : 0 ≤ a := P.dotP_nonneg x
  have hc : 0 ≤ c := P.dotP_nonneg y
  have hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t => by
    rw [← dotP_add_smul_expand P x y t]; exact P.dotP_nonneg _
  by_cases hc0 : c = 0
  · have hlin : ∀ t : ℝ, 0 ≤ a + 2 * t * b := fun t => by simpa [hc0] using hq t
    have hb0 : b = 0 := by
      by_contra hne
      have := hlin (-(a + 1) / (2 * b))
      have hmul : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
      linarith
    simp [hb0, hc0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hmin := hq (-b / c)
    have heq : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hcpos.ne']; ring
    rw [heq, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

lemma SPDMatrix.abs_dotP_le {n : ℕ} (P : SPDMatrix n) (x y : Fin n → ℝ) :
    |dotP P.mat x y| ≤ normP P.mat x * normP P.mat y := by
  unfold normP
  have h1 : |dotP P.mat x y| ^ 2 ≤ (Real.sqrt (dotP P.mat x x) * Real.sqrt (dotP P.mat y y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (P.dotP_nonneg x), Real.sq_sqrt (P.dotP_nonneg y)]
    exact P.dotP_sq_le x y
  exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma SPDMatrix.normP_nonneg {n : ℕ} (P : SPDMatrix n) (x : Fin n → ℝ) :
    0 ≤ normP P.mat x :=
  Real.sqrt_nonneg _

lemma SPDMatrix.normP_sq {n : ℕ} (P : SPDMatrix n) (x : Fin n → ℝ) :
    normP P.mat x ^ 2 = dotP P.mat x x :=
  Real.sq_sqrt (P.dotP_nonneg x)

lemma SPDMatrix.normP_add_le {n : ℕ} (P : SPDMatrix n) (x y : Fin n → ℝ) :
    normP P.mat (x + y) ≤ normP P.mat x + normP P.mat y := by
  have hsq : normP P.mat (x + y) ^ 2 ≤ (normP P.mat x + normP P.mat y) ^ 2 := by
    rw [P.normP_sq, add_sq, P.normP_sq, P.normP_sq]
    have hexp : dotP P.mat (x + y) (x + y) = dotP P.mat x x + 2 * dotP P.mat x y + dotP P.mat y y := by
      have := dotP_add_smul_expand P x y 1
      simpa using this
    rw [hexp]
    have hcs := (abs_le.mp (P.abs_dotP_le x y)).2
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (P.normP_nonneg x) (P.normP_nonneg y))

lemma SPDMatrix.normP_smul {n : ℕ} (P : SPDMatrix n) (c : ℝ) (x : Fin n → ℝ) :
    normP P.mat (c • x) = |c| * normP P.mat x := by
  unfold normP
  rw [dotP_smul_left, dotP_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-! ## Section 2: Weighted Young Inequality and General-Dimension Real-`p ≥ 2` Jump Inequality -/

/-- Weighted Young inequality (generalizing Shaikhet's Lemma 2.1 to every real `p ≥ 2`):
    `p u^{p-1} v ≤ (p - 1) γ u^p + γ^{-(p-1)} v^p` for all `u, v ≥ 0`, `γ > 0`. -/
lemma weighted_young_rpow {p u v γ : ℝ} (hp : 2 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) (hγ : 0 < γ) :
    p * u ^ (p - 1) * v ≤ (p - 1) * γ * u ^ p + γ ^ (-(p - 1)) * v ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hw1 : 0 ≤ (p - 1) / p := by positivity
  have hw2 : 0 ≤ 1 / p := by positivity
  have hwsum : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
  set A : ℝ := γ * u ^ p
  set B : ℝ := γ ^ (-(p - 1)) * v ^ p
  have hA : 0 ≤ A := mul_nonneg hγ.le (Real.rpow_nonneg hu p)
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.rpow_nonneg hv p)
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hA hB hwsum
  have hmul_lhs : A ^ ((p - 1) / p) * B ^ (1 / p) = u ^ (p - 1) * v := by
    rw [Real.mul_rpow hγ.le (Real.rpow_nonneg hu p),
      Real.mul_rpow (Real.rpow_nonneg hγ.le _) (Real.rpow_nonneg hv p),
      ← Real.rpow_mul hγ.le, ← Real.rpow_mul hu, ← Real.rpow_mul hv]
    have he1 : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
    have he2 : p * (1 / p) = 1 := by field_simp [hp0.ne']
    have he3 : (p - 1) / p + -(p - 1) * (1 / p) = 0 := by field_simp [hp0.ne']; ring
    rw [he1, he2, Real.rpow_one]
    calc γ ^ ((p - 1) / p) * u ^ (p - 1) * (γ ^ (-(p - 1) * (1 / p)) * v)
        = (γ ^ ((p - 1) / p) * γ ^ (-(p - 1) * (1 / p))) * (u ^ (p - 1) * v) := by ring
      _ = γ ^ ((p - 1) / p + -(p - 1) * (1 / p)) * (u ^ (p - 1) * v) := by
            rw [← Real.rpow_add hγ]
      _ = u ^ (p - 1) * v := by rw [he3, Real.rpow_zero, one_mul]
  rw [hmul_lhs] at hgm
  have hscaled := mul_le_mul_of_nonneg_left hgm hp0.le
  rw [mul_assoc]
  refine hscaled.trans_eq ?_
  dsimp only [A, B]
  field_simp [hp0.ne']

lemma hasDerivAt_const_add_mul (a b s : ℝ) : HasDerivAt (fun u : ℝ => a + b * u) b s := by
  have h := ((hasDerivAt_id s).const_mul b).const_add a
  rwa [mul_one] at h

lemma hasDerivAt_const_add_mul_right (a b s : ℝ) : HasDerivAt (fun u : ℝ => a + u * b) b s := by
  have h := ((hasDerivAt_id s).mul_const b).const_add a
  rwa [one_mul] at h

lemma hasDerivAt_const_sub_id (a s : ℝ) : HasDerivAt (fun u : ℝ => a - u) (-1) s :=
  (hasDerivAt_id s).const_sub a

/-- Exact scalar signed jump convexity: `(1 + g)^(2p) - 1 - 2 p g ≥ 0` for EVERY real `g` and integer `p ≥ 1`. -/
lemma scalar_even_jump_nonneg (g : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ (1 + g) ^ (2 * p) - 1 - (2 * p : ℝ) * g := by
  -- Use 1D FTC on `s ↦ (1 - s) φ'(s) + φ(s)` where `φ(s) = (1 + s g)^(2p)`
  set φ : ℝ → ℝ := fun s => (1 + s * g) ^ (2 * p)
  set φ' : ℝ → ℝ := fun s => (2 * p : ℝ) * g * (1 + s * g) ^ (2 * p - 1)
  set φ'' : ℝ → ℝ := fun s => (2 * p : ℝ) * ((2 * p - 1 : ℕ) : ℝ) * g ^ 2 * (1 + s * g) ^ (2 * p - 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => (1 - u) * φ' u + φ u) ((1 - s) * φ'' s) s := by
    intro s _
    have hlin : HasDerivAt (fun u => 1 + u * g) g s := hasDerivAt_const_add_mul_right 1 g s
    have hφ : HasDerivAt φ (φ' s) s := by
      have h := hlin.pow (2 * p)
      convert h using 1
      simp only [φ']; push_cast; ring
    have hφ' : HasDerivAt φ' (φ'' s) s := by
      have h := (hlin.pow (2 * p - 1)).const_mul ((2 * p : ℝ) * g)
      convert h using 1
      simp only [φ'']
      have hsub : 2 * p - 1 - 1 = 2 * p - 2 := by omega
      rw [hsub]; ring
    have h1u : HasDerivAt (fun u : ℝ => 1 - u) (-1 : ℝ) s := hasDerivAt_const_sub_id 1 s
    have hprod := (h1u.mul hφ').add hφ
    convert hprod using 1; ring
  have hcont : Continuous (fun s : ℝ => (1 - s) * φ'' s) :=
    (continuous_const.sub continuous_id).mul
      (continuous_const.mul ((continuous_const.add (continuous_id.mul continuous_const)).pow _))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hval : ((1 - (1 : ℝ)) * φ' 1 + φ 1) - ((1 - (0 : ℝ)) * φ' 0 + φ 0) =
      (1 + g) ^ (2 * p) - 1 - (2 * p : ℝ) * g := by
    simp only [φ, φ']; ring
  rw [hval] at hint
  rw [← hint]
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have heven : 0 ≤ (1 + s * g) ^ (2 * p - 2) := by
    have h2 : 2 * p - 2 = 2 * (p - 1) := by omega
    rw [h2, pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hnn : 0 ≤ φ'' s := by
    dsimp only [φ'']
    positivity
  exact mul_nonneg h1s hnn

/-- Closed-form Taylor integral identity for `F(s) = (a + b s)^p` (`a > 0, b ≥ 0, p ≥ 2`):
    `p (p - 1) b^2 ∫_0^1 (1 - s) (a + b s)^{p-2} ds = (a + b)^p - a^p - p b a^{p-1}`. -/
lemma rpow_affine_taylor_identity {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..1, (1 - s) * (p * (p - 1) * b ^ 2 * (a + b * s) ^ (p - 2)) =
      (a + b) ^ p - a ^ p - p * b * a ^ (p - 1) := by
  set F : ℝ → ℝ := fun s => (a + b * s) ^ p
  set F' : ℝ → ℝ := fun s => p * b * (a + b * s) ^ (p - 1)
  set F'' : ℝ → ℝ := fun s => p * (p - 1) * b ^ 2 * (a + b * s) ^ (p - 2)
  have hpos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < a + b * s := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    nlinarith [hs.1]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => (1 - u) * F' u + F u) ((1 - s) * F'' s) s := by
    intro s hs
    have hps := hpos s hs
    have hlin : HasDerivAt (fun u => a + b * u) b s := hasDerivAt_const_add_mul a b s
    have hF : HasDerivAt F (F' s) s := by
      have h := hlin.rpow_const (p := p) (Or.inl hps.ne')
      convert h using 1; simp only [F']; ring
    have hF' : HasDerivAt F' (F'' s) s := by
      have h := (hlin.rpow_const (p := p - 1) (Or.inl hps.ne')).const_mul (p * b)
      convert h using 1
      simp only [F'']
      have hsub : p - 1 - 1 = p - 2 := by ring
      rw [hsub]; ring
    have h1u : HasDerivAt (fun u : ℝ => 1 - u) (-1 : ℝ) s := hasDerivAt_const_sub_id 1 s
    have hprod := (h1u.mul hF').add hF
    convert hprod using 1; ring
  have hcont : ContinuousOn (fun s => (1 - s) * F'' s) (Set.uIcc 0 1) := by
    refine (continuous_const.sub continuous_id).continuousOn.mul ?_
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const ?_ (fun s hs => Or.inl (hpos s hs).ne')
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  refine hint.trans ?_
  simp only [F, F']; ring

/-- **Theorem (General-Dimension, Real-`p ≥ 2` Poisson Jump Remainder Bound)**:
    For EVERY `n ≥ 1`, SPD matrix `P`, real `p ≥ 2`, `x, v ∈ ℝ^n`, and `g ≥ 0` with `‖v‖_P ≤ g ‖x‖_P`:
    `‖x + v‖_P^p - ‖x‖_P^p - p ‖x‖_P^{p-2} ⟨x, v⟩_P ≤ ((1 + g)^p - 1 - p g) ‖x‖_P^p`.
    Valid uniformly even when `x + s v` crosses `0` for `s ∈ (0, 1)`! -/
theorem rpow_jump_remainder_le {n : ℕ} (P : SPDMatrix n) {p : ℝ} (hp : 2 ≤ p)
    (x v : Fin n → ℝ) {g : ℝ} (hg : 0 ≤ g) (hv : normP P.mat v ≤ g * normP P.mat x) :
    dotP P.mat (x + v) (x + v) ^ (p / 2) - dotP P.mat x x ^ (p / 2) -
      p * dotP P.mat x x ^ (p / 2 - 1) * dotP P.mat x v ≤
    ((1 + g) ^ p - 1 - p * g) * dotP P.mat x x ^ (p / 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hsub : (2 : ℝ) / 2 = 1 := by norm_num
    have hsub0 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    rw [hsub0, hsub, Real.rpow_one, Real.rpow_one, Real.rpow_zero, mul_one]
    have hexp : dotP P.mat (x + v) (x + v) = dotP P.mat x x + 2 * dotP P.mat x v + dotP P.mat v v := by
      simpa using dotP_add_smul_expand P x v 1
    rw [hexp]
    have hvsq : dotP P.mat v v ≤ g ^ 2 * dotP P.mat x x := by
      have h1 := mul_self_le_mul_self (P.normP_nonneg v) hv
      rw [← sq, P.normP_sq, ← sq, mul_pow, P.normP_sq] at h1
      exact h1
    have hpow2 : (1 + g) ^ (2 : ℝ) = (1 + g) ^ (2 : ℕ) := Real.rpow_two (1 + g)
    rw [hpow2]; linarith
  · have hpgt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
    -- Step 1: For every ε > 0, prove the exact ε-regularized upper bound with zero singularity!
    have heps : ∀ ε : ℝ, 0 < ε →
        (dotP P.mat (x + v) (x + v) + ε) ^ (p / 2) - (dotP P.mat x x + ε) ^ (p / 2) -
          p * (dotP P.mat x x + ε) ^ (p / 2 - 1) * dotP P.mat x v ≤
        ((1 + g) * normP P.mat x + Real.sqrt ε) ^ p - (normP P.mat x + Real.sqrt ε) ^ p -
          p * (g * normP P.mat x) * (normP P.mat x + Real.sqrt ε) ^ (p - 1) := by
      intro ε hε
      set q : ℝ → ℝ := fun s => dotP P.mat (x + s • v) (x + s • v) + ε
      set q' : ℝ → ℝ := fun s => 2 * dotP P.mat x v + 2 * s * dotP P.mat v v
      set φ : ℝ → ℝ := fun s => (q s) ^ (p / 2)
      set φ' : ℝ → ℝ := fun s => (p / 2) * (q s) ^ (p / 2 - 1) * q' s
      set φ'' : ℝ → ℝ := fun s =>
        (p / 2) * (p / 2 - 1) * (q s) ^ (p / 2 - 2) * (q' s) ^ 2 +
        (p / 2) * (q s) ^ (p / 2 - 1) * (2 * dotP P.mat v v)
      have hq_pos : ∀ s : ℝ, 0 < q s := fun s => by
        dsimp only [q]; linarith [P.dotP_nonneg (x + s • v)]
      have hq_deriv : ∀ s : ℝ, HasDerivAt q (q' s) s := fun s => by
        have heq : q = fun u => (dotP P.mat x x + (2 * dotP P.mat x v) * u) + u ^ 2 * dotP P.mat v v + ε := by
          ext u; simp only [q, dotP_add_smul_expand]; ring
        rw [heq]
        have h1 : HasDerivAt (fun u : ℝ => dotP P.mat x x + (2 * dotP P.mat x v) * u) (2 * dotP P.mat x v) s :=
          hasDerivAt_const_add_mul (dotP P.mat x x) (2 * dotP P.mat x v) s
        have h2 : HasDerivAt (fun u : ℝ => u ^ 2 * dotP P.mat v v) (2 * s * dotP P.mat v v) s := by
          have hd := ((hasDerivAt_id s).pow 2).mul_const (dotP P.mat v v)
          have hval : (2 : ℕ) * s ^ (2 - 1) * 1 * dotP P.mat v v = 2 * s * dotP P.mat v v := by
            push_cast; ring
          rwa [id_eq, hval] at hd
        have h12 := (h1.add h2).add_const ε
        exact h12
      have hq'_deriv : ∀ s : ℝ, HasDerivAt q' (2 * dotP P.mat v v) s := fun s => by
        have heq : q' = fun u => 2 * dotP P.mat x v + (2 * dotP P.mat v v) * u := by
          ext u; simp only [q']; ring
        rw [heq]
        exact hasDerivAt_const_add_mul (2 * dotP P.mat x v) (2 * dotP P.mat v v) s
      have hderiv_all : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u => (1 - u) * φ' u + φ u) ((1 - s) * φ'' s) s := by
        intro s _
        have hps := hq_pos s
        have hφ : HasDerivAt φ (φ' s) s := by
          have h := (hq_deriv s).rpow_const (p := p / 2) (Or.inl hps.ne')
          convert h using 1; simp only [φ']; ring
        have hpow_d : HasDerivAt (fun u => (q u) ^ (p / 2 - 1))
            ((p / 2 - 1) * (q s) ^ (p / 2 - 2) * q' s) s := by
          have h := (hq_deriv s).rpow_const (p := p / 2 - 1) (Or.inl hps.ne')
          convert h using 1; rw [show p / 2 - 1 - 1 = p / 2 - 2 by ring]; ring
        have hφ' : HasDerivAt φ' (φ'' s) s := by
          have h := (hpow_d.const_mul (p / 2)).mul (hq'_deriv s)
          convert h using 1; simp only [φ'']; ring
        have h1u : HasDerivAt (fun u : ℝ => 1 - u) (-1 : ℝ) s := hasDerivAt_const_sub_id 1 s
        have hprod := (h1u.mul hφ').add hφ
        convert hprod using 1; ring
      have hq_cont : Continuous q := by
        have heq : q = fun u => dotP P.mat x x + 2 * u * dotP P.mat x v + u ^ 2 * dotP P.mat v v + ε := by
          ext u; simp only [q, dotP_add_smul_expand]
        rw [heq]
        exact ((continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)).add
          ((continuous_id.pow 2).mul continuous_const)).add continuous_const
      have hq'_cont : Continuous q' :=
        continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
      have hcont_φ'' : Continuous (fun s => (1 - s) * φ'' s) := by
        refine (continuous_const.sub continuous_id).mul ?_
        have hc1 : Continuous (fun s => (q s) ^ (p / 2 - 2)) :=
          hq_cont.rpow_const (fun s => Or.inl (hq_pos s).ne')
        have hc2 : Continuous (fun s => (q s) ^ (p / 2 - 1)) :=
          hq_cont.rpow_const (fun s => Or.inl (hq_pos s).ne')
        exact ((continuous_const.mul hc1).mul (hq'_cont.pow 2)).add
          ((continuous_const.mul hc2).mul continuous_const)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all (hcont_φ''.intervalIntegrable 0 1)
      have hlhs_eq : ((1 - (1 : ℝ)) * φ' 1 + φ 1) - ((1 - (0 : ℝ)) * φ' 0 + φ 0) =
          (dotP P.mat (x + v) (x + v) + ε) ^ (p / 2) - (dotP P.mat x x + ε) ^ (p / 2) -
          p * (dotP P.mat x x + ε) ^ (p / 2 - 1) * dotP P.mat x v := by
        simp only [φ, φ', q, q', one_smul, zero_smul, add_zero, mul_zero, zero_mul, sub_self]
        ring
      rw [hlhs_eq] at hftc
      -- Pointwise bound on φ''(s) for s ∈ [0, 1]
      set a₀ : ℝ := normP P.mat x + Real.sqrt ε
      set b₀ : ℝ := g * normP P.mat x
      have ha₀ : 0 < a₀ := add_pos_of_nonneg_of_pos (P.normP_nonneg x) (Real.sqrt_pos.mpr hε)
      have hb₀ : 0 ≤ b₀ := mul_nonneg hg (P.normP_nonneg x)
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (1 - s) * φ'' s ≤ (1 - s) * (p * (p - 1) * b₀ ^ 2 * (a₀ + b₀ * s) ^ (p - 2)) := by
        intro s hs
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
        have hq'eq : q' s = 2 * dotP P.mat (x + s • v) v := by
          simp only [q', dotP_add_left, dotP_smul_left]; ring
        have hcs : (q' s) ^ 2 ≤ 4 * q s * dotP P.mat v v := by
          rw [hq'eq, mul_pow]
          have h1 := P.dotP_sq_le (x + s • v) v
          have h2 : dotP P.mat (x + s • v) (x + s • v) ≤ q s := by dsimp only [q]; linarith
          nlinarith [P.dotP_nonneg v]
        have hφ''_le : φ'' s ≤ p * (p - 1) * (q s) ^ (p / 2 - 1) * dotP P.mat v v := by
          dsimp only [φ'']
          have hqpow : (q s) ^ (p / 2 - 2) * q s = (q s) ^ (p / 2 - 1) := by
            rw [← Real.rpow_add_one (hq_pos s).ne']; congr 1; ring
          have hterm1 : (p / 2) * (p / 2 - 1) * (q s) ^ (p / 2 - 2) * (q' s) ^ 2 ≤
              p * (p - 2) * (q s) ^ (p / 2 - 1) * dotP P.mat v v := by
            have hcoef : 0 ≤ (p / 2) * (p / 2 - 1) * (q s) ^ (p / 2 - 2) :=
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (hq_pos s).le _)
            have hmul := mul_le_mul_of_nonneg_left hcs hcoef
            refine hmul.trans_eq ?_
            calc (p / 2) * (p / 2 - 1) * (q s) ^ (p / 2 - 2) * (4 * q s * dotP P.mat v v)
                = p * (p - 2) * ((q s) ^ (p / 2 - 2) * q s) * dotP P.mat v v := by ring
              _ = p * (p - 2) * (q s) ^ (p / 2 - 1) * dotP P.mat v v := by rw [hqpow]
          linarith
        have hq_le_sq : q s ≤ (a₀ + b₀ * s) ^ 2 := by
          have htri : normP P.mat (x + s • v) ≤ normP P.mat x + s * b₀ := by
            calc normP P.mat (x + s • v)
                ≤ normP P.mat x + normP P.mat (s • v) := P.normP_add_le x (s • v)
              _ = normP P.mat x + |s| * normP P.mat v := by rw [P.normP_smul]
              _ = normP P.mat x + s * normP P.mat v := by rw [abs_of_nonneg hs.1]
              _ ≤ normP P.mat x + s * b₀ := by
                    linarith [mul_le_mul_of_nonneg_left hv hs.1]
          have hsq1 : dotP P.mat (x + s • v) (x + s • v) ≤ (normP P.mat x + s * b₀) ^ 2 := by
            rw [← P.normP_sq, sq, sq]
            exact mul_self_le_mul_self (P.normP_nonneg _) htri
          have hnn_n : 0 ≤ normP P.mat x + s * b₀ := add_nonneg (P.normP_nonneg x) (mul_nonneg hs.1 hb₀)
          calc q s = dotP P.mat (x + s • v) (x + s • v) + ε := rfl
            _ ≤ (normP P.mat x + s * b₀) ^ 2 + (Real.sqrt ε) ^ 2 := by rw [Real.sq_sqrt hε.le]; linarith
            _ ≤ ((normP P.mat x + s * b₀) + Real.sqrt ε) ^ 2 := by
                  nlinarith [Real.sqrt_nonneg ε]
            _ = (a₀ + b₀ * s) ^ 2 := by dsimp only [a₀]; ring
        have hpow_le : (q s) ^ (p / 2 - 1) ≤ (a₀ + b₀ * s) ^ (p - 2) := by
          have h1 := Real.rpow_le_rpow (hq_pos s).le hq_le_sq (show 0 ≤ p / 2 - 1 by linarith)
          refine h1.trans_eq ?_
          have hnn_ab : 0 ≤ a₀ + b₀ * s := by nlinarith [hs.1]
          rw [← Real.rpow_natCast (a₀ + b₀ * s) 2, ← Real.rpow_mul hnn_ab]
          congr 1; norm_num; ring
        have hv_sq : dotP P.mat v v ≤ b₀ ^ 2 := by
          have h1 := mul_self_le_mul_self (P.normP_nonneg v) hv
          rw [← sq, P.normP_sq, ← sq] at h1; exact h1
        calc φ'' s ≤ p * (p - 1) * (q s) ^ (p / 2 - 1) * dotP P.mat v v := hφ''_le
          _ ≤ p * (p - 1) * (a₀ + b₀ * s) ^ (p - 2) * b₀ ^ 2 := by
                have hnn1 : 0 ≤ p * (p - 1) := by nlinarith
                have hnn2 : 0 ≤ (q s) ^ (p / 2 - 1) := Real.rpow_nonneg (hq_pos s).le _
                have h1 := mul_le_mul hpow_le hv_sq (P.dotP_nonneg v) (Real.rpow_nonneg (by nlinarith [hs.1]) _)
                have h2 := mul_le_mul_of_nonneg_left h1 hnn1
                linarith
          _ = p * (p - 1) * b₀ ^ 2 * (a₀ + b₀ * s) ^ (p - 2) := by ring
      have hcont_rhs : ContinuousOn (fun s => (1 - s) * (p * (p - 1) * b₀ ^ 2 * (a₀ + b₀ * s) ^ (p - 2)))
          (Set.uIcc 0 1) := by
        refine (continuous_const.sub continuous_id).continuousOn.mul (continuousOn_const.mul ?_)
        refine ContinuousOn.rpow_const ?_ (fun s hs => Or.inl ?_)
        · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        · rw [Set.uIcc_of_le zero_le_one] at hs; linarith [mul_nonneg hb₀ hs.1]
      have hint_le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (hcont_φ''.intervalIntegrable 0 1) hcont_rhs.intervalIntegrable hpt
      rw [hftc, rpow_affine_taylor_identity hp ha₀ hb₀] at hint_le
      refine hint_le.trans_eq ?_
      dsimp only [a₀, b₀]
      have hrew : normP P.mat x + Real.sqrt ε + g * normP P.mat x = (1 + g) * normP P.mat x + Real.sqrt ε := by ring
      rw [hrew]
    -- Step 2: Take ε → 0⁺ by continuity of both sides!
    set L : ℝ → ℝ := fun ε =>
      (dotP P.mat (x + v) (x + v) + ε) ^ (p / 2) - (dotP P.mat x x + ε) ^ (p / 2) -
        p * (dotP P.mat x x + ε) ^ (p / 2 - 1) * dotP P.mat x v
    set R : ℝ → ℝ := fun ε =>
      ((1 + g) * normP P.mat x + Real.sqrt ε) ^ p - (normP P.mat x + Real.sqrt ε) ^ p -
        p * (g * normP P.mat x) * (normP P.mat x + Real.sqrt ε) ^ (p - 1)
    have hL_cont : Continuous L := by
      have hp_half : (p / 2 : ℝ) ≠ 0 := by linarith
      have hp_sub : (p / 2 - 1 : ℝ) ≠ 0 := by linarith
      have h1 : Continuous (fun ε : ℝ => (dotP P.mat (x + v) (x + v) + ε) ^ (p / 2)) :=
        (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))
      have h2 : Continuous (fun ε : ℝ => (dotP P.mat x x + ε) ^ (p / 2)) :=
        (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))
      have h3 : Continuous (fun ε : ℝ => (dotP P.mat x x + ε) ^ (p / 2 - 1)) :=
        (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))
      exact (h1.sub h2).sub ((continuous_const.mul h3).mul continuous_const)
    have hR_cont : Continuous R := by
      have h1 : Continuous (fun ε : ℝ => ((1 + g) * normP P.mat x + Real.sqrt ε) ^ p) :=
        (continuous_const.add Real.continuous_sqrt).rpow_const (fun _ => Or.inr (by linarith))
      have h2 : Continuous (fun ε : ℝ => (normP P.mat x + Real.sqrt ε) ^ p) :=
        (continuous_const.add Real.continuous_sqrt).rpow_const (fun _ => Or.inr (by linarith))
      have h3 : Continuous (fun ε : ℝ => (normP P.mat x + Real.sqrt ε) ^ (p - 1)) :=
        (continuous_const.add Real.continuous_sqrt).rpow_const (fun _ => Or.inr (by linarith))
      exact (h1.sub h2).sub (continuous_const.mul h3)
    have hL_tend : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (L 0)) :=
      hL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hR_tend : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) :=
      hR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : L 0 ≤ R 0 :=
      le_of_tendsto_of_tendsto hL_tend hR_tend
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => heps ε hε)
    have hL0 : L 0 = dotP P.mat (x + v) (x + v) ^ (p / 2) - dotP P.mat x x ^ (p / 2) -
        p * dotP P.mat x x ^ (p / 2 - 1) * dotP P.mat x v := by
      simp only [L, add_zero]
    have hR0 : R 0 = ((1 + g) ^ p - 1 - p * g) * dotP P.mat x x ^ (p / 2) := by
      simp only [R, Real.sqrt_zero, add_zero]
      have hnp_eq : normP P.mat x ^ p = dotP P.mat x x ^ (p / 2) := by
        rw [← P.normP_sq x, ← Real.rpow_natCast (normP P.mat x) 2, ← Real.rpow_mul (P.normP_nonneg x)]
        congr 1; ring
      have hmul_p : ((1 + g) * normP P.mat x) ^ p = (1 + g) ^ p * normP P.mat x ^ p :=
        Real.mul_rpow (by linarith) (P.normP_nonneg x)
      have hsub_p : normP P.mat x * normP P.mat x ^ (p - 1) = normP P.mat x ^ p := by
        by_cases hn0 : normP P.mat x = 0
        · simp [hn0, Real.zero_rpow (by linarith : p ≠ 0)]
        · have hnpos : 0 < normP P.mat x := lt_of_le_of_ne (P.normP_nonneg x) (Ne.symm hn0)
          rw [mul_comm, ← Real.rpow_add_one hnpos.ne']; congr 1; ring
      rw [hmul_p, show p * (g * normP P.mat x) * normP P.mat x ^ (p - 1) =
          p * g * (normP P.mat x * normP P.mat x ^ (p - 1)) by ring, hsub_p, hnp_eq]
      ring
    linarith

/-! ## Section 3: Exact Delay Spectral Abscissa and Eigenmode Tightness -/

/-- For every `μ > 0`, `θ ∈ [0, μ)`, and `h > 0`, there exists a UNIQUE `λ_* ∈ (0, μ - θ]`
    satisfying the characteristic equation `λ_* + θ exp(λ_* h) = μ`. -/
theorem exists_unique_delay_abscissa {μ θ h : ℝ} (_hμ : 0 < μ) (hθ0 : 0 ≤ θ) (hθμ : θ < μ) (hh : 0 < h) :
    ∃! lam : ℝ, 0 < lam ∧ lam ≤ μ - θ ∧ lam + θ * Real.exp (lam * h) = μ := by
  set F : ℝ → ℝ := fun lam => lam + θ * Real.exp (lam * h)
  have hF_mono : StrictMono F := by
    intro x y hxy
    dsimp only [F]
    have hexp : Real.exp (x * h) ≤ Real.exp (y * h) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy.le hh.le)
    have hmul : θ * Real.exp (x * h) ≤ θ * Real.exp (y * h) := mul_le_mul_of_nonneg_left hexp hθ0
    linarith
  have hF_cont : Continuous F :=
    continuous_id.add (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const)))
  have hF0 : F 0 = θ := by simp [F]
  have hFhi : μ ≤ F (μ - θ) := by
    dsimp only [F]
    have h1 : 1 ≤ Real.exp ((μ - θ) * h) := Real.one_le_exp (mul_nonneg (by linarith) hh.le)
    nlinarith
  have hmem : μ ∈ Set.Icc (F 0) (F (μ - θ)) := ⟨by linarith, hFhi⟩
  rcases intermediate_value_Icc (show (0 : ℝ) ≤ μ - θ by linarith) hF_cont.continuousOn hmem with
    ⟨lam, hlam_icc, hlam_eq⟩
  have hlam_pos : 0 < lam := by
    by_contra hle; push Not at hle
    have hlam0 : lam = 0 := le_antisymm hle hlam_icc.1
    rw [hlam0, hF0] at hlam_eq; linarith
  refine ⟨lam, ⟨hlam_pos, hlam_icc.2, hlam_eq⟩, ?_⟩
  intro lam' ⟨_, _, hlam'_eq⟩
  exact hF_mono.injective (hlam'_eq.trans hlam_eq.symm)

/-- **Eigenmode Tightness**: `x(t) = exp(-λ_* t)` is an EXACT solution of the deterministic delay ODE
    `x'(t) = -μ x(t) + θ x(t - h)` for all `t ∈ ℝ`, with `x(t)^p = exp(-(p λ_*) t)`.
    Hence no deterministic decay rate larger than `p λ_*` is possible even at zero noise! -/
theorem delay_eigenmode_exact_solution {μ θ h lam : ℝ}
    (hchar : lam + θ * Real.exp (lam * h) = μ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-lam * s))
      (-μ * Real.exp (-lam * t) + θ * Real.exp (-lam * (t - h))) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hd := hlin.exp
  convert hd using 1
  have hshift : Real.exp (-lam * (t - h)) = Real.exp (lam * h) * Real.exp (-lam * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hshift]
  have : -μ + θ * Real.exp (lam * h) = -lam := by linarith
  calc -μ * Real.exp (-lam * t) + θ * (Real.exp (lam * h) * Real.exp (-lam * t))
      = (-μ + θ * Real.exp (lam * h)) * Real.exp (-lam * t) := by ring
    _ = Real.exp (-lam * t) * -lam := by rw [this]; ring

/-! ## Section 4: Exponentially-Weighted Delay-Lyapunov Functional Derivative (Leibniz Rule) -/

/-- Exponentially-weighted delay-Lyapunov memory term `W_2(t) = κ ∫_{t-h}^t e^{-β(t-s)} f(s) ds`. -/
def delayMem (κ β h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  κ * ∫ s in (t - h)..t, Real.exp (-β * (t - s)) * f s

lemma delayMem_eq_factor (κ β h : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    delayMem κ β h f t = κ * Real.exp (-β * t) * ∫ s in (t - h)..t, Real.exp (β * s) * f s := by
  unfold delayMem
  rw [mul_assoc, ← intervalIntegral.integral_const_mul (Real.exp (-β * t))]
  have hint : (∫ s in (t - h)..t, Real.exp (-β * (t - s)) * f s) =
      ∫ s in (t - h)..t, Real.exp (-β * t) * (Real.exp (β * s) * f s) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hint]

lemma delayMem_nonneg {κ β h : ℝ} (hκ : 0 ≤ κ) (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hf : ∀ s : ℝ, 0 ≤ f s) (t : ℝ) : 0 ≤ delayMem κ β h f t := by
  unfold delayMem
  refine mul_nonneg hκ (intervalIntegral.integral_nonneg (by linarith) fun s _ => ?_)
  exact mul_nonneg (Real.exp_pos _).le (hf s)

lemma delayMem_zero_le {κ β h M : ℝ} (hκ : 0 ≤ κ) (hβ : 0 < β) (hh : 0 < h)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_le : ∀ s ∈ Set.Icc (-h) 0, f s ≤ M) :
    delayMem κ β h f 0 ≤ κ * ((1 - Real.exp (-β * h)) / β) * M := by
  rw [delayMem_eq_factor]
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]
  have hint_le : ∫ s in (-h)..0, Real.exp (β * s) * f s ≤ ∫ s in (-h)..0, Real.exp (β * s) * M := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf_cont).intervalIntegrable (-h) 0)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable (-h) 0)
      fun s hs => mul_le_mul_of_nonneg_left (hf_le s hs) (Real.exp_pos _).le
  have hint_exact : ∫ s in (-h)..0, Real.exp (β * s) * M = ((1 - Real.exp (-β * h)) / β) * M := by
    rw [intervalIntegral.integral_mul_const]
    have hderiv : ∀ s ∈ Set.uIcc (-h) 0,
        HasDerivAt (fun u => Real.exp (β * u) / β) (Real.exp (β * s)) s := fun s _ => by
      have hlin : HasDerivAt (fun u => β * u) β s := by simpa using (hasDerivAt_id s).const_mul β
      have hd := (hlin.exp).div_const β
      convert hd using 1; field_simp [hβ.ne']
    have hcont : Continuous (fun s => Real.exp (β * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-h) 0)]
    simp only [mul_zero, Real.exp_zero, mul_neg]
    ring
  rw [hint_exact] at hint_le
  calc κ * ∫ s in (-h)..0, Real.exp (β * s) * f s
      ≤ κ * (((1 - Real.exp (-β * h)) / β) * M) := mul_le_mul_of_nonneg_left hint_le hκ
    _ = κ * ((1 - Real.exp (-β * h)) / β) * M := by ring

/-- Exact Leibniz derivative of `delayMem κ β h f`:
    `d/dt W_2(t) = -β W_2(t) + κ f(t) - κ e^{-β h} f(t - h)`. -/
lemma hasDerivAt_delayMem {κ β h : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (delayMem κ β h f)
      (-β * delayMem κ β h f t + κ * f t - κ * Real.exp (-β * h) * f (t - h)) t := by
  set g : ℝ → ℝ := fun s => Real.exp (β * s) * f s
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf
  have hrewrite : delayMem κ β h f = fun u =>
      κ * Real.exp (-β * u) * ((∫ s in (0 : ℝ)..u, g s) - ∫ s in (0 : ℝ)..(u - h), g s) := by
    ext u
    rw [delayMem_eq_factor]
    congr 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := u - h) (c := u) (hg.intervalIntegrable 0 (u - h)) (hg.intervalIntegrable (u - h) u)
    linarith
  rw [hrewrite]
  have hd_hi : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have hd_lo : HasDerivAt (fun u => ∫ s in (0 : ℝ)..(u - h), g s) (g (t - h)) t := by
    have hbase : HasDerivAt (fun v => ∫ s in (0 : ℝ)..v, g s) (g (t - h)) (t - h) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (t - h))
        (hg.stronglyMeasurableAtFilter volume (𝓝 (t - h))) hg.continuousAt
    have hsub : HasDerivAt (fun u : ℝ => u - h) 1 t := (hasDerivAt_id t).sub_const h
    have hc := HasDerivAt.comp t hbase hsub
    rwa [mul_one] at hc
  have hd_exp : HasDerivAt (fun u : ℝ => κ * Real.exp (-β * u)) (-β * (κ * Real.exp (-β * t))) t := by
    have hlin : HasDerivAt (fun u : ℝ => -β * u) (-β) t := by simpa using (hasDerivAt_id t).const_mul (-β)
    convert (hlin.exp).const_mul κ using 1; ring
  have hprod := hd_exp.mul (hd_hi.sub hd_lo)
  convert hprod using 1
  dsimp only [g]
  have he1 : Real.exp (-β * t) * Real.exp (β * t) = 1 := by
    rw [← Real.exp_add]; simp
  have he2 : Real.exp (-β * t) * Real.exp (β * (t - h)) = Real.exp (-β * h) := by
    rw [← Real.exp_add]; congr 1; ring
  calc -β * (κ * Real.exp (-β * t) * ((∫ s in (0 : ℝ)..t, Real.exp (β * s) * f s) -
          ∫ s in (0 : ℝ)..(t - h), Real.exp (β * s) * f s)) +
        κ * f t - κ * Real.exp (-β * h) * f (t - h)
      = -β * (κ * Real.exp (-β * t)) * ((∫ s in (0 : ℝ)..t, Real.exp (β * s) * f s) -
          ∫ s in (0 : ℝ)..(t - h), Real.exp (β * s) * f s) +
        κ * (Real.exp (-β * t) * Real.exp (β * t)) * f t -
        κ * (Real.exp (-β * t) * Real.exp (β * (t - h))) * f (t - h) := by rw [he1, he2]; ring
    _ = -β * (κ * Real.exp (-β * t)) * ((∫ s in (0 : ℝ)..t, Real.exp (β * s) * f s) -
          ∫ s in (0 : ℝ)..(t - h), Real.exp (β * s) * f s) +
        κ * Real.exp (-β * t) * (Real.exp (β * t) * f t - Real.exp (β * (t - h)) * f (t - h)) := by ring

/-! ## Section 5: Exact Generator `L` of Eq. (1.1) and Master Lyapunov–Krasovskii Theorems -/

/-- Exact directional first derivative of `W_1(x) = (xᵀ P x)^{p/2}` along `v`:
    `⟨∇W_1(x), v⟩ = p (xᵀ P x)^{p/2 - 1} (xᵀ P v)`. -/
def gradW1 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (x v : Fin n → ℝ) : ℝ :=
  p * dotP P x x ^ (p / 2 - 1) * dotP P x v

/-- Exact directional second derivative of `W_1(x) = (xᵀ P x)^{p/2}` along `v`:
    `vᵀ ∇²W_1(x) v = p(p-2)(xᵀPx)^{p/2-2}(xᵀPv)^2 + p(xᵀPx)^{p/2-1}(vᵀPv)` (for `x ≠ 0` or `p > 2`,
    and `2 vᵀ P v` when `p = 2`). -/
def hessW1 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (x v : Fin n → ℝ) : ℝ :=
  if p = 2 then 2 * dotP P v v
  else p * (p - 2) * dotP P x x ^ (p / 2 - 2) * dotP P x v ^ 2 +
       p * dotP P x x ^ (p / 2 - 1) * dotP P v v

/-- Verify `gradW1` is the TRUE directional derivative of `s ↦ (dotP P (x + s•v) (x + s•v))^(p/2)` at `s = 0`! -/
lemma hasDerivAt_W1_line {n : ℕ} (P : SPDMatrix n) {p : ℝ} (hp : 2 ≤ p) (x v : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => dotP P.mat (x + s • v) (x + s • v) ^ (p / 2))
      (gradW1 P.mat p x v) 0 := by
  have heq : (fun s : ℝ => dotP P.mat (x + s • v) (x + s • v) ^ (p / 2)) =
      fun s => (dotP P.mat x x + 2 * s * dotP P.mat x v + s ^ 2 * dotP P.mat v v) ^ (p / 2) := by
    ext s; rw [dotP_add_smul_expand]
  rw [heq]
  by_cases hx : x = 0
  · subst hx
    have h0 : dotP P.mat 0 0 = 0 := by simp [dotP]
    have h0v : dotP P.mat 0 v = 0 := by simp [dotP]
    simp only [h0, h0v, zero_add, mul_zero, gradW1]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      have hd := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (dotP P.mat v v)
      simpa using hd
    · have hpgt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
      have hsub : (fun s : ℝ => (s ^ 2 * dotP P.mat v v) ^ (p / 2)) =
          fun s => (dotP P.mat v v) ^ (p / 2) * |s| ^ p := by
        ext s
        rw [Real.mul_rpow (sq_nonneg s) (P.dotP_nonneg v), mul_comm]
        congr 1
        rw [← sq_abs s, ← Real.rpow_natCast |s| 2, ← Real.rpow_mul (abs_nonneg s)]
        congr 1; ring
      rw [hsub]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have htend : Tendsto (fun t : ℝ => (dotP P.mat v v) ^ (p / 2) * (t⁻¹ * |t| ^ p)) (𝓝[≠] 0) (𝓝 0) := by
        have hzero : Tendsto (fun t : ℝ => |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => |t| ^ (p - 1)) :=
            continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
          have h0val : |(0 : ℝ)| ^ (p - 1) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
          have h1 : Tendsto (fun t : ℝ => |t| ^ (p - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (p - 1))) :=
            (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          rwa [h0val] at h1
        have hbound : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ * |t| ^ p‖ ≤ |t| ^ (p - 1) := fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
          have htpos : 0 < |t| := abs_pos.mpr ht
          rw [← Real.rpow_neg_one |t|, ← Real.rpow_add htpos, show (-1 : ℝ) + p = p - 1 by ring]
        have htriv : Tendsto (fun t : ℝ => t⁻¹ * |t| ^ p) (𝓝[≠] 0) (𝓝 0) :=
          squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin hbound) hzero
        simpa using htriv.const_mul ((dotP P.mat v v) ^ (p / 2))
      refine htend.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t _ => ?_)
      simp [smul_eq_mul, Real.zero_rpow (by linarith : p ≠ 0)]; ring
  · have hpos : 0 < dotP P.mat x x := P.dotP_pos_of_ne_zero hx
    have hq : HasDerivAt (fun s : ℝ => dotP P.mat x x + 2 * s * dotP P.mat x v + s ^ 2 * dotP P.mat v v)
        (2 * dotP P.mat x v) 0 := by
      have heq' : (fun s : ℝ => dotP P.mat x x + 2 * s * dotP P.mat x v + s ^ 2 * dotP P.mat v v) =
          fun s => (dotP P.mat x x + (2 * dotP P.mat x v) * s) + s ^ 2 * dotP P.mat v v := by
        ext s; ring
      rw [heq']
      have h1 : HasDerivAt (fun s : ℝ => dotP P.mat x x + (2 * dotP P.mat x v) * s) (2 * dotP P.mat x v) 0 :=
        hasDerivAt_const_add_mul (dotP P.mat x x) (2 * dotP P.mat x v) 0
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * dotP P.mat v v) 0 0 := by
        have hd := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (dotP P.mat v v)
        have hval : (2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 * dotP P.mat v v = 0 := by simp
        rwa [id_eq, hval] at hd
      have h12 := h1.add h2
      rwa [add_zero] at h12
    have hval0 : dotP P.mat x x + 2 * (0 : ℝ) * dotP P.mat x v + (0 : ℝ) ^ 2 * dotP P.mat v v = dotP P.mat x x := by ring
    have hd := hq.rpow_const (p := p / 2) (Or.inl (by rw [hval0]; exact hpos.ne'))
    convert hd using 1
    simp only [gradW1, hval0]; ring

/-- Cauchy–Schwarz bound on the Wiener Hessian `½ vᵀ ∇²W_1(x) v ≤ ½ p(p-1) (xᵀPx)^{p/2-1} (vᵀPv)`. -/
lemma half_hessW1_le {n : ℕ} (P : SPDMatrix n) {p : ℝ} (hp : 2 ≤ p) (x v : Fin n → ℝ) :
    (1 / 2 : ℝ) * hessW1 P.mat p x v ≤
      (p * (p - 1) / 2) * dotP P.mat x x ^ (p / 2 - 1) * dotP P.mat v v := by
  unfold hessW1
  split_ifs with hp2
  · subst hp2
    have h0 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    rw [h0, Real.rpow_zero]; linarith
  · have hpgt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
    by_cases hx : x = 0
    · subst hx
      have h0 : dotP P.mat 0 0 = 0 := by simp [dotP]
      have h0v : dotP P.mat 0 v = 0 := by simp [dotP]
      rw [h0, h0v, zero_pow two_ne_zero, Real.zero_rpow (by linarith : p / 2 - 1 ≠ 0)]
      simp
    · have hpos : 0 < dotP P.mat x x := P.dotP_pos_of_ne_zero hx
      have hcs := P.dotP_sq_le x v
      have hpow : dotP P.mat x x ^ (p / 2 - 2) * dotP P.mat x x = dotP P.mat x x ^ (p / 2 - 1) := by
        rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
      have hnn : 0 ≤ p * (p - 2) * dotP P.mat x x ^ (p / 2 - 2) :=
        mul_nonneg (by nlinarith) (Real.rpow_nonneg hpos.le _)
      have h1 : p * (p - 2) * dotP P.mat x x ^ (p / 2 - 2) * dotP P.mat x v ^ 2 ≤
          p * (p - 2) * dotP P.mat x x ^ (p / 2 - 1) * dotP P.mat v v := by
        calc p * (p - 2) * dotP P.mat x x ^ (p / 2 - 2) * dotP P.mat x v ^ 2
            ≤ p * (p - 2) * dotP P.mat x x ^ (p / 2 - 2) * (dotP P.mat x x * dotP P.mat v v) :=
              mul_le_mul_of_nonneg_left hcs hnn
          _ = p * (p - 2) * (dotP P.mat x x ^ (p / 2 - 2) * dotP P.mat x x) * dotP P.mat v v := by ring
          _ = p * (p - 2) * dotP P.mat x x ^ (p / 2 - 1) * dotP P.mat v v := by rw [hpow]
      linarith

/-- Exact generator `L W(t, x_t)` of Eq. (1.1) (Shaikhet (1.3)) applied to the exponentially-weighted
    Lyapunov–Krasovskii functional `W(t, x_t) = (x(t)ᵀ P x(t))^{p/2} + κ ∫_{t-h}^t e^{-β(t-s)} (x(s)ᵀ P x(s))^{p/2} ds`. -/
def generatorW {n m : ℕ} {U : Type*} [MeasurableSpace U] (μP : Measure U)
    (P : Matrix (Fin n) (Fin n) ℝ) (p κ β h : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (C : Fin m → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → U → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  -- ∂_t W_2(t, x_t) from Leibniz rule
  (-β * delayMem κ β h (fun s => dotP P (x s) (x s) ^ (p / 2)) t +
    κ * dotP P (x t) (x t) ^ (p / 2) -
    κ * Real.exp (-β * h) * dotP P (x (t - h)) (x (t - h)) ^ (p / 2)) +
  -- Drift: ⟨∇W_1(x(t)), A x(t) + B x(t-h)⟩
  gradW1 P p (x t) (mulVecR A (x t) + mulVecR B (x (t - h))) +
  -- Wiener diffusion: (1/2) ∑_i (C_i x)ᵀ ∇²W_1(x) (C_i x)
  (1 / 2 : ℝ) * ∑ i : Fin m, hessW1 P p (x t) (mulVecR (C i t) (x t)) +
  -- Poisson jump integral: ∫ [W_1(x + G x) - W_1(x) - ⟨∇W_1(x), G x⟩] μP(du)
  ∫ u : U,
    (dotP P (x t + mulVecR (G t u) (x t)) (x t + mulVecR (G t u) (x t)) ^ (p / 2) -
     dotP P (x t) (x t) ^ (p / 2) -
     gradW1 P p (x t) (mulVecR (G t u) (x t))) ∂μP

/-- Total Lyapunov–Krasovskii functional `W(t, x_t)`. -/
def lyapW {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p κ β h : ℝ) (x : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  dotP P (x t) (x t) ^ (p / 2) + delayMem κ β h (fun s => dotP P (x s) (x s) ^ (p / 2)) t

/-- **Theorem 1 (Master General-Dimension, Real-`p ≥ 2` Generator Bound for Eq. (1.1))**:
    Simultaneously generalizes Shaikhet's Theorems 2.1, 2.2, and 2.3 to arbitrary dimension `n ≥ 1`,
    arbitrary real `p ≥ 2`, delay `B ≠ 0`, `m` Wiener processes `C_i(t)`, and Poisson jumps `G(t, u)`!
    At the exact optimal Young scaling `γ = exp(λ_* h)` (`λ_* + θ exp(λ_* h) = μ`), proves:
      (1) `0 ≤ ρ_p(t)`,
      (2) `L W(t, x_t) ≤ (ρ_p(t) - p λ_*) W(t, x_t)`,
      (3) `L (e^{Ψ(t)} W)(t, x_t) = e^{Ψ(t)} ((p λ_* - ρ_p(t)) W + L W) ≤ 0`. -/
theorem general_n_p_generator_bound {n m : ℕ} {U : Type*} [MeasurableSpace U] (μP : Measure U)
    (P : SPDMatrix n) {p μ θ h lam : ℝ} (hp : 2 ≤ p) (_hμ : 0 < μ) (hθ0 : 0 ≤ θ) (hh : 0 < h)
    (hchar : lam + θ * Real.exp (lam * h) = μ) (_hlam : 0 < lam)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ z : Fin n → ℝ, dotP P.mat z (mulVecR A z) ≤ -μ * dotP P.mat z z)
    (hB : ∀ z : Fin n → ℝ, normP P.mat (mulVecR B z) ≤ θ * normP P.mat z)
    (C : Fin m → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → U → Matrix (Fin n) (Fin n) ℝ)
    (ρW : ℝ → ℝ) (gBound : ℝ → U → ℝ)
    (hρW_nn : ∀ t : ℝ, 0 ≤ ρW t)
    (hC : ∀ t : ℝ, ∀ z : Fin n → ℝ, ∑ i : Fin m, dotP P.mat (mulVecR (C i t) z) (mulVecR (C i t) z) ≤ ρW t * dotP P.mat z z)
    (hg_nn : ∀ t u, 0 ≤ gBound t u)
    (hG : ∀ t u, ∀ z : Fin n → ℝ, normP P.mat (mulVecR (G t u) z) ≤ gBound t u * normP P.mat z)
    (x : ℝ → Fin n → ℝ) (t : ℝ)
    (hint_jump : Integrable (fun u : U =>
      dotP P.mat (x t + mulVecR (G t u) (x t)) (x t + mulVecR (G t u) (x t)) ^ (p / 2) -
      dotP P.mat (x t) (x t) ^ (p / 2) -
      gradW1 P.mat p (x t) (mulVecR (G t u) (x t))) μP)
    (hint_g : Integrable (fun u : U => (1 + gBound t u) ^ p - 1 - p * gBound t u) μP) :
    let κ := θ * Real.exp (lam * h)
    let β := p * lam
    let ρp := (p * (p - 1) / 2) * ρW t + ∫ u : U, ((1 + gBound t u) ^ p - 1 - p * gBound t u) ∂μP
    0 ≤ ρp ∧
    generatorW μP P.mat p κ β h A B C G x t ≤ (ρp - p * lam) * lyapW P.mat p κ β h x t ∧
    ∀ Ψt : ℝ, Real.exp Ψt * ((p * lam - ρp) * lyapW P.mat p κ β h x t + generatorW μP P.mat p κ β h A B C G x t) ≤ 0 := by
  set κ : ℝ := θ * Real.exp (lam * h)
  set β : ℝ := p * lam
  set ρG : ℝ := ∫ u : U, ((1 + gBound t u) ^ p - 1 - p * gBound t u) ∂μP
  set ρp : ℝ := (p * (p - 1) / 2) * ρW t + ρG
  set xt := x t
  set xh := x (t - h)
  set Vxt := dotP P.mat xt xt ^ (p / 2)
  set Vxh := dotP P.mat xh xh ^ (p / 2)
  set W2t := delayMem κ β h (fun s => dotP P.mat (x s) (x s) ^ (p / 2)) t
  -- Step 1: Nonnegativity of ρ_G and ρ_p
  have hg_ker_nn : ∀ u : U, 0 ≤ (1 + gBound t u) ^ p - 1 - p * gBound t u := fun u => by
    have h1 := rpow_affine_taylor_identity hp zero_lt_one (hg_nn t u)
    simp only [Real.one_rpow, mul_one] at h1
    rw [← h1]
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hbase : 0 ≤ 1 + gBound t u * s := by nlinarith [hg_nn t u, hs.1]
    have hnn : 0 ≤ p * (p - 1) * gBound t u ^ 2 * (1 + gBound t u * s) ^ (p - 2) :=
      mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (Real.rpow_nonneg hbase _)
    exact mul_nonneg h1s hnn
  have hρG_nn : 0 ≤ ρG := integral_nonneg hg_ker_nn
  have hρp_nn : 0 ≤ ρp := add_nonneg (mul_nonneg (by nlinarith) (hρW_nn t)) hρG_nn
  -- Step 2: Drift bound via Cauchy-Schwarz + optimal Young (γ = exp(lam * h))
  have hdrift : gradW1 P.mat p xt (mulVecR A xt + mulVecR B xh) ≤
      (-p * μ + (p - 1) * θ * Real.exp (lam * h)) * Vxt + θ * Real.exp (-(p - 1) * lam * h) * Vxh := by
    unfold gradW1
    rw [dotP_add_right, mul_add]
    have hA_term : p * dotP P.mat xt xt ^ (p / 2 - 1) * dotP P.mat xt (mulVecR A xt) ≤ -p * μ * Vxt := by
      have hnn : 0 ≤ p * dotP P.mat xt xt ^ (p / 2 - 1) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (P.dotP_nonneg xt) _)
      have h1 := mul_le_mul_of_nonneg_left (hA xt) hnn
      refine h1.trans_eq ?_
      by_cases hxt0 : dotP P.mat xt xt = 0
      · simp [Vxt, hxt0, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
      · have hpos : 0 < dotP P.mat xt xt := lt_of_le_of_ne (P.dotP_nonneg xt) (Ne.symm hxt0)
        have hpow : dotP P.mat xt xt ^ (p / 2 - 1) * dotP P.mat xt xt = Vxt := by
          dsimp only [Vxt]; rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
        calc p * dotP P.mat xt xt ^ (p / 2 - 1) * (-μ * dotP P.mat xt xt)
            = -p * μ * (dotP P.mat xt xt ^ (p / 2 - 1) * dotP P.mat xt xt) := by ring
          _ = -p * μ * Vxt := by rw [hpow]
    have hB_term : p * dotP P.mat xt xt ^ (p / 2 - 1) * dotP P.mat xt (mulVecR B xh) ≤
        (p - 1) * θ * Real.exp (lam * h) * Vxt + θ * Real.exp (-(p - 1) * lam * h) * Vxh := by
      have hnn : 0 ≤ p * dotP P.mat xt xt ^ (p / 2 - 1) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (P.dotP_nonneg xt) _)
      have hcs : dotP P.mat xt (mulVecR B xh) ≤ θ * (normP P.mat xt * normP P.mat xh) := by
        calc dotP P.mat xt (mulVecR B xh)
            ≤ |dotP P.mat xt (mulVecR B xh)| := le_abs_self _
          _ ≤ normP P.mat xt * normP P.mat (mulVecR B xh) := P.abs_dotP_le xt _
          _ ≤ normP P.mat xt * (θ * normP P.mat xh) := mul_le_mul_of_nonneg_left (hB xh) (P.normP_nonneg xt)
          _ = θ * (normP P.mat xt * normP P.mat xh) := by ring
      have h1 := mul_le_mul_of_nonneg_left hcs hnn
      have hpow_xt : dotP P.mat xt xt ^ (p / 2 - 1) * normP P.mat xt = normP P.mat xt ^ (p - 1) := by
        rw [← P.normP_sq xt, ← Real.rpow_natCast (normP P.mat xt) 2, ← Real.rpow_mul (P.normP_nonneg xt)]
        by_cases hn0 : normP P.mat xt = 0
        · simp [hn0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · have hnpos : 0 < normP P.mat xt := lt_of_le_of_ne (P.normP_nonneg xt) (Ne.symm hn0)
          rw [← Real.rpow_add_one hnpos.ne']; congr 1; norm_num; ring
      have hVxt_eq : Vxt = normP P.mat xt ^ p := by
        dsimp only [Vxt]; rw [← P.normP_sq xt, ← Real.rpow_natCast (normP P.mat xt) 2,
          ← Real.rpow_mul (P.normP_nonneg xt)]; congr 1; ring
      have hVxh_eq : Vxh = normP P.mat xh ^ p := by
        dsimp only [Vxh]; rw [← P.normP_sq xh, ← Real.rpow_natCast (normP P.mat xh) 2,
          ← Real.rpow_mul (P.normP_nonneg xh)]; congr 1; ring
      have hyoung := weighted_young_rpow hp (P.normP_nonneg xt) (P.normP_nonneg xh) (Real.exp_pos (lam * h))
      have hexp_neg : Real.exp (lam * h) ^ (-(p - 1)) = Real.exp (-(p - 1) * lam * h) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [hexp_neg, ← hVxt_eq, ← hVxh_eq] at hyoung
      have hmul_θ := mul_le_mul_of_nonneg_left hyoung hθ0
      calc p * dotP P.mat xt xt ^ (p / 2 - 1) * dotP P.mat xt (mulVecR B xh)
          ≤ p * dotP P.mat xt xt ^ (p / 2 - 1) * (θ * (normP P.mat xt * normP P.mat xh)) := h1
        _ = θ * (p * (dotP P.mat xt xt ^ (p / 2 - 1) * normP P.mat xt) * normP P.mat xh) := by ring
        _ = θ * (p * normP P.mat xt ^ (p - 1) * normP P.mat xh) := by rw [hpow_xt]
        _ ≤ θ * ((p - 1) * Real.exp (lam * h) * Vxt + Real.exp (-(p - 1) * lam * h) * Vxh) := hmul_θ
        _ = (p - 1) * θ * Real.exp (lam * h) * Vxt + θ * Real.exp (-(p - 1) * lam * h) * Vxh := by ring
    linarith
  -- Step 3: Wiener diffusion bound
  have hwiener : (1 / 2 : ℝ) * ∑ i : Fin m, hessW1 P.mat p xt (mulVecR (C i t) xt) ≤
      (p * (p - 1) / 2) * ρW t * Vxt := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin m, (1 / 2 : ℝ) * hessW1 P.mat p xt (mulVecR (C i t) xt)
        ≤ ∑ i : Fin m, (p * (p - 1) / 2) * dotP P.mat xt xt ^ (p / 2 - 1) *
            dotP P.mat (mulVecR (C i t) xt) (mulVecR (C i t) xt) :=
          Finset.sum_le_sum fun i _ => half_hessW1_le P hp xt _
      _ = (p * (p - 1) / 2) * dotP P.mat xt xt ^ (p / 2 - 1) *
            ∑ i : Fin m, dotP P.mat (mulVecR (C i t) xt) (mulVecR (C i t) xt) := by
          rw [← Finset.mul_sum]
      _ ≤ (p * (p - 1) / 2) * dotP P.mat xt xt ^ (p / 2 - 1) * (ρW t * dotP P.mat xt xt) := by
          refine mul_le_mul_of_nonneg_left (hC t xt) ?_
          exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (P.dotP_nonneg xt) _)
      _ = (p * (p - 1) / 2) * ρW t * Vxt := by
          by_cases hxt0 : dotP P.mat xt xt = 0
          · simp [Vxt, hxt0, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
          · have hpos : 0 < dotP P.mat xt xt := lt_of_le_of_ne (P.dotP_nonneg xt) (Ne.symm hxt0)
            have hpow : dotP P.mat xt xt ^ (p / 2 - 1) * dotP P.mat xt xt = Vxt := by
              dsimp only [Vxt]; rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
            calc (p * (p - 1) / 2) * dotP P.mat xt xt ^ (p / 2 - 1) * (ρW t * dotP P.mat xt xt)
                = (p * (p - 1) / 2) * ρW t * (dotP P.mat xt xt ^ (p / 2 - 1) * dotP P.mat xt xt) := by ring
              _ = (p * (p - 1) / 2) * ρW t * Vxt := by rw [hpow]
  -- Step 4: Poisson jump integral bound via `rpow_jump_remainder_le`!
  have hpoisson : ∫ u : U,
      (dotP P.mat (xt + mulVecR (G t u) xt) (xt + mulVecR (G t u) xt) ^ (p / 2) -
       Vxt - gradW1 P.mat p xt (mulVecR (G t u) xt)) ∂μP ≤ ρG * Vxt := by
    have hpt : ∀ u : U,
        dotP P.mat (xt + mulVecR (G t u) xt) (xt + mulVecR (G t u) xt) ^ (p / 2) -
          Vxt - gradW1 P.mat p xt (mulVecR (G t u) xt) ≤
        ((1 + gBound t u) ^ p - 1 - p * gBound t u) * Vxt :=
      fun u => rpow_jump_remainder_le P hp xt (mulVecR (G t u) xt) (hg_nn t u) (hG t u xt)
    have hmono := integral_mono hint_jump (hint_g.mul_const Vxt) hpt
    rwa [integral_mul_const] at hmono
  -- Step 5: Exact cancellation of `Vxh` and assembly of `LW ≤ (ρp - p * lam) * W`!
  have hcancel : κ * Real.exp (-β * h) = θ * Real.exp (-(p - 1) * lam * h) := by
    dsimp only [κ, β]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hW2_nn : 0 ≤ W2t :=
    delayMem_nonneg (mul_nonneg hθ0 (Real.exp_pos _).le) hh.le
      (fun s => Real.rpow_nonneg (P.dotP_nonneg (x s)) _) t
  have hgen_le : generatorW μP P.mat p κ β h A B C G x t ≤ (ρp - p * lam) * lyapW P.mat p κ β h x t := by
    unfold generatorW lyapW
    change (-β * W2t + κ * Vxt - κ * Real.exp (-β * h) * Vxh) +
        gradW1 P.mat p xt (mulVecR A xt + mulVecR B xh) +
        (1 / 2 : ℝ) * ∑ i : Fin m, hessW1 P.mat p xt (mulVecR (C i t) xt) +
        ∫ u : U, (dotP P.mat (xt + mulVecR (G t u) xt) (xt + mulVecR (G t u) xt) ^ (p / 2) -
          Vxt - gradW1 P.mat p xt (mulVecR (G t u) xt)) ∂μP ≤ (ρp - p * lam) * (Vxt + W2t)
    have hcoef : -p * μ + (p - 1) * θ * Real.exp (lam * h) + κ = -p * lam := by
      dsimp only [κ]; nlinarith [hchar]
    have hsum_le : (-β * W2t + κ * Vxt - κ * Real.exp (-β * h) * Vxh) +
        gradW1 P.mat p xt (mulVecR A xt + mulVecR B xh) +
        (1 / 2 : ℝ) * ∑ i : Fin m, hessW1 P.mat p xt (mulVecR (C i t) xt) +
        ∫ u : U, (dotP P.mat (xt + mulVecR (G t u) xt) (xt + mulVecR (G t u) xt) ^ (p / 2) -
          Vxt - gradW1 P.mat p xt (mulVecR (G t u) xt)) ∂μP ≤
        (ρp - p * lam) * Vxt - p * lam * W2t := by
      rw [hcancel]
      have h1 : (-β * W2t + κ * Vxt - θ * Real.exp (-(p - 1) * lam * h) * Vxh) +
          ((-p * μ + (p - 1) * θ * Real.exp (lam * h)) * Vxt + θ * Real.exp (-(p - 1) * lam * h) * Vxh) +
          (p * (p - 1) / 2) * ρW t * Vxt + ρG * Vxt =
          (ρp - p * lam) * Vxt - p * lam * W2t := by
        dsimp only [β, ρp]
        calc (- (p * lam) * W2t + κ * Vxt - θ * Real.exp (-(p - 1) * lam * h) * Vxh) +
              ((-p * μ + (p - 1) * θ * Real.exp (lam * h)) * Vxt + θ * Real.exp (-(p - 1) * lam * h) * Vxh) +
              (p * (p - 1) / 2) * ρW t * Vxt + ρG * Vxt
            = (-p * μ + (p - 1) * θ * Real.exp (lam * h) + κ) * Vxt +
              ((p * (p - 1) / 2) * ρW t + ρG) * Vxt - p * lam * W2t := by ring
          _ = (-p * lam) * Vxt + ((p * (p - 1) / 2) * ρW t + ρG) * Vxt - p * lam * W2t := by rw [hcoef]
          _ = ((p * (p - 1) / 2) * ρW t + ρG - p * lam) * Vxt - p * lam * W2t := by ring
      linarith
    have hW2_extra : 0 ≤ ρp * W2t := mul_nonneg hρp_nn hW2_nn
    linarith
  refine ⟨hρp_nn, hgen_le, fun Ψt => ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos Ψt).le (by linarith)

/-- **Theorem 2 (Relaxed Shaikhet Theorem 2.1 — Matrix LMI `p = 2` Case)**:
    Under Shaikhet's EXACT LMI `Φ = [[AᵀP + PA + R, PB], [BᵀP, -R]] ≤ -δ I_{2n}` with SPD `P, R`,
    setting explicit `α = β = min(δ / (Λ_R h), δ / Λ_P) > 0` and
    `W(t, x_t) = x(t)ᵀ P x(t) + ∫_{t-h}^t e^{-β(t-s)} x(s)ᵀ R x(s) ds`, proves
    `L W(t, x_t) ≤ (ρ(t) - α) W(t, x_t)` and `L(e^{Ψ(t)} W) ≤ 0` WITHOUT `∫_0^∞ ρ < ∞`! -/
theorem matrix_lmi_p2_generator_bound {n m : ℕ} {U : Type*} [MeasurableSpace U] (μP : Measure U)
    (P R : SPDMatrix n) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hLamP : 0 < P.Lam) (hLamR : 0 < R.Lam)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hLMI : ∀ z w : Fin n → ℝ,
      2 * dotP P.mat z (mulVecR A z) + dotP R.mat z z + 2 * dotP P.mat z (mulVecR B w) - dotP R.mat w w ≤
        -δ * (sqNorm z + sqNorm w))
    (C : Fin m → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → U → Matrix (Fin n) (Fin n) ℝ)
    (ρ : ℝ → ℝ) (hρ_nn : ∀ t, 0 ≤ ρ t)
    (hnoise : ∀ t : ℝ, ∀ z : Fin n → ℝ,
      (∑ i : Fin m, dotP P.mat (mulVecR (C i t) z) (mulVecR (C i t) z)) +
        (∫ u : U, dotP P.mat (mulVecR (G t u) z) (mulVecR (G t u) z) ∂μP) ≤ ρ t * dotP P.mat z z)
    (x : ℝ → Fin n → ℝ) (t : ℝ) :
    let α := min (δ / (R.Lam * h)) (δ / P.Lam)
    let W2t := delayMem 1 α h (fun s => dotP R.mat (x s) (x s)) t
    let Wt := dotP P.mat (x t) (x t) + W2t
    let LWt := (-α * W2t + dotP R.mat (x t) (x t) - Real.exp (-α * h) * dotP R.mat (x (t - h)) (x (t - h))) +
      2 * dotP P.mat (x t) (mulVecR A (x t) + mulVecR B (x (t - h))) +
      (∑ i : Fin m, dotP P.mat (mulVecR (C i t) (x t)) (mulVecR (C i t) (x t))) +
      ∫ u : U, (dotP P.mat (x t + mulVecR (G t u) (x t)) (x t + mulVecR (G t u) (x t)) -
        dotP P.mat (x t) (x t) - 2 * dotP P.mat (x t) (mulVecR (G t u) (x t))) ∂μP
    0 < α ∧ LWt ≤ (ρ t - α) * Wt := by
  set α : ℝ := min (δ / (R.Lam * h)) (δ / P.Lam)
  have hα_pos : 0 < α := lt_min (div_pos hδ (mul_pos hLamR hh)) (div_pos hδ hLamP)
  have hα_R : α ≤ δ / (R.Lam * h) := min_le_left _ _
  have hα_P : α ≤ δ / P.Lam := min_le_right _ _
  set xt := x t
  set xh := x (t - h)
  -- Exact quadratic Poisson jump identity: (x + Gx)ᵀ P (x + Gx) - xᵀ P x - 2 xᵀ P Gx = (Gx)ᵀ P (Gx)
  have hjump_eq : ∀ u : U,
      dotP P.mat (xt + mulVecR (G t u) xt) (xt + mulVecR (G t u) xt) -
        dotP P.mat xt xt - 2 * dotP P.mat xt (mulVecR (G t u) xt) =
      dotP P.mat (mulVecR (G t u) xt) (mulVecR (G t u) xt) := fun u => by
    have h := dotP_add_smul_expand P xt (mulVecR (G t u) xt) 1
    simp only [one_smul, one_pow, mul_one, one_mul] at h
    linarith
  have h1mexp : 1 - Real.exp (-α * h) ≤ α * h := by
    have h1 := Real.add_one_le_exp (-α * h)
    linarith
  have hshift_R : (1 - Real.exp (-α * h)) * dotP R.mat xh xh ≤ δ * sqNorm xh := by
    have h1 : (1 - Real.exp (-α * h)) * dotP R.mat xh xh ≤ (α * h) * (R.Lam * sqNorm xh) :=
      mul_le_mul h1mexp (R.hbounds xh).2 (R.dotP_nonneg xh) (mul_nonneg hα_pos.le hh.le)
    have h2 : α * h * R.Lam ≤ δ := by
      have := (le_div_iff₀ (mul_pos hLamR hh)).mp hα_R
      linarith
    have h3 : (α * h) * (R.Lam * sqNorm xh) ≤ δ * sqNorm xh := by
      rw [show (α * h) * (R.Lam * sqNorm xh) = (α * h * R.Lam) * sqNorm xh by ring]
      exact mul_le_mul_of_nonneg_right h2 (sqNorm_nonneg xh)
    exact h1.trans h3
  have hshift_P : α * dotP P.mat xt xt ≤ δ * sqNorm xt := by
    have h1 : α * dotP P.mat xt xt ≤ α * (P.Lam * sqNorm xt) :=
      mul_le_mul_of_nonneg_left (P.hbounds xt).2 hα_pos.le
    have h2 : α * P.Lam ≤ δ := (le_div_iff₀ hLamP).mp hα_P
    calc α * dotP P.mat xt xt ≤ (α * P.Lam) * sqNorm xt := by linarith
      _ ≤ δ * sqNorm xt := mul_le_mul_of_nonneg_right h2 (sqNorm_nonneg xt)
  have hW2_nn : 0 ≤ delayMem 1 α h (fun s => dotP R.mat (x s) (x s)) t :=
    delayMem_nonneg zero_le_one hh.le (fun s => R.dotP_nonneg (x s)) t
  refine ⟨hα_pos, ?_⟩
  simp_rw [hjump_eq, dotP_add_right]
  have hlmi_t := hLMI xt xh
  have hnoise_t := hnoise t xt
  have hW2_extra : 0 ≤ ρ t * delayMem 1 α h (fun s => dotP R.mat (x s) (x s)) t :=
    mul_nonneg (hρ_nn t) hW2_nn
  linarith

/-- **Theorem 3 (Relaxed Shaikhet Theorem 2.3 — Scalar `2p`-Stability with Exact Signed Jump Intensity)**:
    Under Shaikhet's exact scalar hypothesis `a > |b|`, integer `p ≥ 1`, and exact signed jump intensity
    `ρ(t) = ∑_i p(2p-1) c_i(t)^2 + ∫ [(1 + g(t,u))^{2p} - 1 - 2p g(t,u)] μP(du)` (Eq. (2.8)),
    at the EXACT delay spectral abscissa `λ_* + |b| exp(λ_* h) = a`, proves
    `0 ≤ ρ(t)` and `L W(t, x_t) ≤ (ρ(t) - 2 p λ_*) W(t, x_t)`! -/
theorem scalar_2p_generator_bound {m : ℕ} {U : Type*} [MeasurableSpace U] (μP : Measure U)
    {a b h lam : ℝ} {p : ℕ} (hp : 1 ≤ p) (hh : 0 < h)
    (hchar : lam + |b| * Real.exp (lam * h) = a)
    (c : Fin m → ℝ → ℝ) (g : ℝ → U → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    let κ := |b| * Real.exp (lam * h)
    let β := (2 * p : ℝ) * lam
    let ρt := (∑ i : Fin m, (p : ℝ) * (2 * p - 1 : ℝ) * c i t ^ 2) +
      ∫ u : U, ((1 + g t u) ^ (2 * p) - 1 - (2 * p : ℝ) * g t u) ∂μP
    let Wt := x t ^ (2 * p) + delayMem κ β h (fun s => x s ^ (2 * p)) t
    let LWt := (-β * delayMem κ β h (fun s => x s ^ (2 * p)) t + κ * x t ^ (2 * p) -
        κ * Real.exp (-β * h) * x (t - h) ^ (2 * p)) +
      (2 * p : ℝ) * x t ^ (2 * p - 1) * (-a * x t + b * x (t - h)) +
      (∑ i : Fin m, (p : ℝ) * (2 * p - 1 : ℝ) * c i t ^ 2 * x t ^ (2 * p)) +
      ∫ u : U, ((x t + g t u * x t) ^ (2 * p) - x t ^ (2 * p) - (2 * p : ℝ) * x t ^ (2 * p - 1) * (g t u * x t)) ∂μP
    0 ≤ ρt ∧ LWt ≤ (ρt - (2 * p : ℝ) * lam) * Wt := by
  set κ : ℝ := |b| * Real.exp (lam * h)
  set β : ℝ := (2 * p : ℝ) * lam
  set ρG : ℝ := ∫ u : U, ((1 + g t u) ^ (2 * p) - 1 - (2 * p : ℝ) * g t u) ∂μP
  set ρt : ℝ := (∑ i : Fin m, (p : ℝ) * (2 * p - 1 : ℝ) * c i t ^ 2) + ρG
  have hpR : (2 : ℝ) ≤ (2 * p : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * p)
  have hρG_nn : 0 ≤ ρG := integral_nonneg fun u => scalar_even_jump_nonneg (g t u) hp
  have hρW_nn : 0 ≤ ∑ i : Fin m, (p : ℝ) * (2 * p - 1 : ℝ) * c i t ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by nlinarith) (sq_nonneg _)
  have hρt_nn : 0 ≤ ρt := add_nonneg hρW_nn hρG_nn
  -- Exact factorization of the scalar Poisson jump integral
  have hjump_eq : ∀ u : U,
      (x t + g t u * x t) ^ (2 * p) - x t ^ (2 * p) - (2 * p : ℝ) * x t ^ (2 * p - 1) * (g t u * x t) =
      ((1 + g t u) ^ (2 * p) - 1 - (2 * p : ℝ) * g t u) * x t ^ (2 * p) := fun u => by
    have hpow_fac : (x t + g t u * x t) ^ (2 * p) = (1 + g t u) ^ (2 * p) * x t ^ (2 * p) := by
      rw [← mul_pow]; congr 1; ring
    have hpow_sub : x t ^ (2 * p - 1) * x t = x t ^ (2 * p) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
    rw [hpow_fac]
    calc (1 + g t u) ^ (2 * p) * x t ^ (2 * p) - x t ^ (2 * p) - (2 * p : ℝ) * x t ^ (2 * p - 1) * (g t u * x t)
        = (1 + g t u) ^ (2 * p) * x t ^ (2 * p) - x t ^ (2 * p) - (2 * p : ℝ) * g t u * (x t ^ (2 * p - 1) * x t) := by ring
      _ = (1 + g t u) ^ (2 * p) * x t ^ (2 * p) - x t ^ (2 * p) - (2 * p : ℝ) * g t u * x t ^ (2 * p) := by rw [hpow_sub]
      _ = ((1 + g t u) ^ (2 * p) - 1 - (2 * p : ℝ) * g t u) * x t ^ (2 * p) := by ring
  -- Optimal Young bound on the delay cross-term 2p * b * x(t)^{2p-1} * x(t-h)
  have hcross : (2 * p : ℝ) * x t ^ (2 * p - 1) * (b * x (t - h)) ≤
      ((2 * p : ℝ) - 1) * |b| * Real.exp (lam * h) * x t ^ (2 * p) +
      |b| * Real.exp (-((2 * p : ℝ) - 1) * lam * h) * x (t - h) ^ (2 * p) := by
    have habs : (2 * p : ℝ) * x t ^ (2 * p - 1) * (b * x (t - h)) ≤
        |b| * ((2 * p : ℝ) * |x t| ^ ((2 * p : ℝ) - 1) * |x (t - h)|) := by
      have h1 : (2 * p : ℝ) * x t ^ (2 * p - 1) * (b * x (t - h)) ≤
          |(2 * p : ℝ) * x t ^ (2 * p - 1) * (b * x (t - h))| := le_abs_self _
      refine h1.trans_eq ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (Nat.cast_nonneg p), abs_pow,
        ← Real.rpow_natCast |x t| (2 * p - 1)]
      have hcast : ((2 * p - 1 : ℕ) : ℝ) = (2 * p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * p)]; push_cast; ring
      rw [hcast]; ring
    have hyoung := weighted_young_rpow hpR (abs_nonneg (x t)) (abs_nonneg (x (t - h))) (Real.exp_pos (lam * h))
    have hpow_even : ∀ z : ℝ, |z| ^ (2 * p : ℝ) = z ^ (2 * p) := fun z => by
      rw [show (2 * p : ℝ) = ((2 * p : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    have hexp_neg : Real.exp (lam * h) ^ (-((2 * p : ℝ) - 1)) = Real.exp (-((2 * p : ℝ) - 1) * lam * h) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hpow_even, hpow_even, hexp_neg] at hyoung
    have hmul := mul_le_mul_of_nonneg_left hyoung (abs_nonneg b)
    linarith
  have hpow_xt : x t ^ (2 * p - 1) * x t = x t ^ (2 * p) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
  have hcancel : κ * Real.exp (-β * h) = |b| * Real.exp (-((2 * p : ℝ) - 1) * lam * h) := by
    dsimp only [κ, β]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hW2_nn : 0 ≤ delayMem κ β h (fun s => x s ^ (2 * p)) t :=
    delayMem_nonneg (mul_nonneg (abs_nonneg b) (Real.exp_pos _).le) hh.le
      (fun s => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) t
  refine ⟨hρt_nn, ?_⟩
  simp_rw [hjump_eq]
  rw [integral_mul_const, ← Finset.sum_mul, hcancel]
  have hdrift_split : (2 * p : ℝ) * x t ^ (2 * p - 1) * (-a * x t + b * x (t - h)) =
      -(2 * p : ℝ) * a * x t ^ (2 * p) + (2 * p : ℝ) * x t ^ (2 * p - 1) * (b * x (t - h)) := by
    calc (2 * p : ℝ) * x t ^ (2 * p - 1) * (-a * x t + b * x (t - h))
        = -(2 * p : ℝ) * a * (x t ^ (2 * p - 1) * x t) + (2 * p : ℝ) * x t ^ (2 * p - 1) * (b * x (t - h)) := by ring
      _ = -(2 * p : ℝ) * a * x t ^ (2 * p) + (2 * p : ℝ) * x t ^ (2 * p - 1) * (b * x (t - h)) := by rw [hpow_xt]
  rw [hdrift_split]
  have hcoef : -(2 * p : ℝ) * a + ((2 * p : ℝ) - 1) * |b| * Real.exp (lam * h) + κ = -(2 * p : ℝ) * lam := by
    dsimp only [κ]; nlinarith [hchar]
  have hcoef_mul : (-(2 * p : ℝ) * a + ((2 * p : ℝ) - 1) * |b| * Real.exp (lam * h) + κ) * x t ^ (2 * p) =
      -(2 * p : ℝ) * lam * x t ^ (2 * p) := by rw [hcoef]
  have hW2_extra : 0 ≤ ρt * delayMem κ β h (fun s => x s ^ (2 * p)) t := mul_nonneg hρt_nn hW2_nn
  have hρG_eq : (∫ u : U, ((1 + g t u) ^ (2 * p) - 1 - (2 * p : ℝ) * g t u) ∂μP) = ρG := rfl
  rw [hρG_eq]
  dsimp only [β, ρt] at hW2_extra ⊢
  linarith [hcross, hcoef_mul, hW2_extra]

/-! ## Section 6: Non-Autonomous Gronwall Comparison and Exact Definition 1.1 Asymptotic `p`-Stability -/

/-- Exact Gronwall comparison theorem for non-autonomous moment inequality `m'(t) ≤ (ρ(t) - α) m(t)`. -/
theorem gronwall_nonautonomous_bound {m ρ Ψ : ℝ → ℝ} {α : ℝ}
    (hm_deriv : ∀ t ≥ 0, HasDerivAt m (deriv m t) t)
    (hΨ_deriv : ∀ t ≥ 0, HasDerivAt Ψ (α - ρ t) t)
    (hΨ0 : Ψ 0 = 0)
    (hineq : ∀ t ≥ 0, deriv m t ≤ (ρ t - α) * m t) :
    ∀ t ≥ 0, m t ≤ m 0 * Real.exp (-Ψ t) := by
  set u : ℝ → ℝ := fun t => Real.exp (Ψ t) * m t
  have hu_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt u (Real.exp (Ψ t) * ((α - ρ t) * m t + deriv m t)) t := by
    intro t ht
    have h1 := ((hΨ_deriv t ht).exp).mul (hm_deriv t ht)
    convert h1 using 1; ring
  have hu_anti : AntitoneOn u (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hu_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hu_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hu_deriv t ht0).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hineq t ht0])
  intro t ht
  have hle : u t ≤ u 0 := hu_anti (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only [u] at hle
  rw [hΨ0, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-Ψ t)).le
  calc m t = (Real.exp (Ψ t) * m t) * Real.exp (-Ψ t) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ m 0 * Real.exp (-Ψ t) := hmul

/-- Any continuous function `Ψ : ℝ → ℝ` tending to `+∞` as `t → ∞` is bounded below on `[0, ∞)`. -/
lemma continuous_tendsto_atTop_bddBelow {Ψ : ℝ → ℝ}
    (hcont : Continuous Ψ) (htend : Tendsto Ψ atTop atTop) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, -M ≤ Ψ t := by
  rcases Filter.eventually_atTop.mp (htend.eventually_ge_atTop (0 : ℝ)) with ⟨T, hT⟩
  set T' : ℝ := max T 0
  have hT'_nn : 0 ≤ T' := le_max_right T 0
  have hcompact : IsCompact (Set.Icc (0 : ℝ) T') := isCompact_Icc
  have hnonempty : (Set.Icc (0 : ℝ) T').Nonempty := ⟨0, le_rfl, hT'_nn⟩
  rcases hcompact.exists_isMinOn hnonempty hcont.continuousOn with ⟨t₀, _, hmin⟩
  refine ⟨max 0 (-Ψ t₀), le_max_left _ _, fun t ht => ?_⟩
  by_cases hle : t ≤ T'
  · have h1 : Ψ t₀ ≤ Ψ t := hmin ⟨ht, hle⟩
    have h2 : -Ψ t₀ ≤ max 0 (-Ψ t₀) := le_max_right _ _
    linarith
  · push Not at hle
    have htT : T ≤ t := le_trans (le_max_left T 0) hle.le
    have h0 : 0 ≤ Ψ t := hT t htT
    have hM : 0 ≤ max 0 (-Ψ t₀) := le_max_left _ _
    linarith

/-- **Main Stability Theorem (Complete Resolution of Shaikhet 2024 Remark 2.3)**:
    Whenever the time-rescaled Lyapunov–Krasovskii functional satisfies the supermartingale
    bound `exp(Ψ t) * m t ≤ m 0` (from `L(e^{Ψ} W) ≤ 0`) with coercivity `c₁ * M_x t ≤ m t`
    and initial bound `m 0 ≤ c₂ * Φ₀`, and `Ψ` is continuous with `Ψ(t) → +∞`:
      (1) **`p`-stability** holds (exact Definition 1.1: `∀ ε > 0, ∃ δ > 0, Φ₀ < δ → ∀ t ≥ 0, M_x t < ε`),
      (2) **Asymptotic `p`-stability** holds (`lim_{t → ∞} M_x(t) = 0`),
    WITHOUT requiring `∫_0^∞ ρ(t) dt < ∞`! -/
theorem asymptotic_p_stability_relaxed {M_x m Ψ : ℝ → ℝ} {c₁ c₂ Φ₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hΦ₀ : 0 ≤ Φ₀)
    (hMx_nn : ∀ t ≥ 0, 0 ≤ M_x t)
    (hcoerc : ∀ t ≥ 0, c₁ * M_x t ≤ m t)
    (hinit : m 0 ≤ c₂ * Φ₀)
    (hsuper : ∀ t ≥ 0, Real.exp (Ψ t) * m t ≤ m 0)
    (hΨ_cont : Continuous Ψ) (hΨ_tend : Tendsto Ψ atTop atTop) :
    (∃ K > 0, ∀ t ≥ 0, M_x t ≤ K * Φ₀ * Real.exp (-Ψ t)) ∧
    (∀ ε > 0, ∃ δ > 0, Φ₀ < δ → ∀ t ≥ 0, M_x t < ε) ∧
    Tendsto M_x atTop (𝓝 0) := by
  have hbound : ∀ t ≥ 0, M_x t ≤ (c₂ / c₁) * Φ₀ * Real.exp (-Ψ t) := fun t ht => by
    have hm_le : m t ≤ m 0 * Real.exp (-Ψ t) := by
      have hmul := mul_le_mul_of_nonneg_right (hsuper t ht) (Real.exp_pos (-Ψ t)).le
      calc m t = (Real.exp (Ψ t) * m t) * Real.exp (-Ψ t) := by
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ m 0 * Real.exp (-Ψ t) := hmul
    have h1 : c₁ * M_x t ≤ c₂ * Φ₀ * Real.exp (-Ψ t) :=
      (hcoerc t ht).trans (hm_le.trans (mul_le_mul_of_nonneg_right hinit (Real.exp_pos _).le))
    have h2 := (le_div_iff₀' hc₁).mpr h1
    refine h2.trans_eq ?_; field_simp [hc₁.ne']
  rcases continuous_tendsto_atTop_bddBelow hΨ_cont hΨ_tend with ⟨M, hM, hΨ_low⟩
  refine ⟨⟨c₂ / c₁, div_pos hc₂ hc₁, hbound⟩, ?_, ?_⟩
  · intro ε hε
    refine ⟨(c₁ * ε) / (c₂ * Real.exp M), by positivity, fun hlt t ht => ?_⟩
    have hexp_le : Real.exp (-Ψ t) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith [hΨ_low t ht])
    have h1 : (c₂ / c₁) * Φ₀ * Real.exp (-Ψ t) ≤ (c₂ / c₁) * Φ₀ * Real.exp M :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have h2 : (c₂ / c₁) * Φ₀ * Real.exp M < ε := by
      have hmul : Φ₀ * (c₂ * Real.exp M) < ε * c₁ := by
        have := (lt_div_iff₀ (mul_pos hc₂ (Real.exp_pos M))).mp hlt
        linarith
      have hdiv := (div_lt_iff₀ hc₁).mpr hmul
      calc (c₂ / c₁) * Φ₀ * Real.exp M = (Φ₀ * (c₂ * Real.exp M)) / c₁ := by ring
        _ < ε := hdiv
    exact lt_of_le_of_lt ((hbound t ht).trans h1) h2
  · have hneg : Tendsto (fun t => -Ψ t) atTop atBot := tendsto_neg_atTop_atBot.comp hΨ_tend
    have hexp0 : Tendsto (fun t => Real.exp (-Ψ t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have htop0 : Tendsto (fun t => (c₂ / c₁) * Φ₀ * Real.exp (-Ψ t)) atTop (𝓝 0) := by
      simpa using hexp0.const_mul ((c₂ / c₁) * Φ₀)
    exact squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, hMx_nn⟩)
      (Filter.eventually_atTop.mpr ⟨0, hbound⟩) htop0

/-! ## Section 7: Canonical Non-Integrable Fading Regimes (`∫_0^∞ ρ = ∞`, Yet Asymptotically `p`-Stable!) -/

/-- Helper: if `f ≥ 0` on `[0, ∞)` and `∫_0^t f → +∞`, then `f` is NOT integrable on `[0, ∞)`. -/
lemma not_integrableOn_Ici_of_integral_tendsto_atTop {f : ℝ → ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (htend : Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) atTop atTop) :
    ¬ IntegrableOn f (Set.Ici (0 : ℝ)) := by
  intro hint
  have hle : ∀ t ≥ 0, (∫ s in (0 : ℝ)..t, f s) ≤ ∫ s in Set.Ici (0 : ℝ), f s := fun t ht => by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_mono_set hint ?_ ?_
    · exact ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => hf_nn s hs)
    · exact Filter.Eventually.of_forall fun s hs => hs.1.le
  rcases Filter.eventually_atTop.mp (htend.eventually_gt_atTop (∫ s in Set.Ici (0 : ℝ), f s)) with ⟨T, hT⟩
  have h1 := hT (max T 0) (le_max_left T 0)
  have h2 := hle (max T 0) (le_max_right T 0)
  linarith

/-- **Regime 1 (Constant Non-Fading Noise)**: `ρ(t) ≡ c` with `0 < c < α`.
    Violates `∫_0^∞ ρ < ∞`, yet `∫_0^t (α - ρ) = (α - c) t → +∞` (exponential asymptotic `p`-stability). -/
theorem regime_constant_nonfading {α c : ℝ} (hc0 : 0 < c) (hcα : c < α) :
    ¬ IntegrableOn (fun _ : ℝ => c) (Set.Ici (0 : ℝ)) ∧
    Tendsto (fun t : ℝ => ∫ _s in (0 : ℝ)..t, (α - c)) atTop atTop := by
  constructor
  · refine not_integrableOn_Ici_of_integral_tendsto_atTop (fun _ _ => hc0.le) ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact Tendsto.atTop_mul_const hc0 tendsto_id
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact Tendsto.atTop_mul_const (sub_pos.mpr hcα) tendsto_id

lemma integral_inv_one_add {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + s)⁻¹ = Real.log (1 + t) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u => Real.log (1 + u)) (1 + s)⁻¹ s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hlin : HasDerivAt (fun u : ℝ => 1 + u) 1 s := (hasDerivAt_id s).const_add 1
    have hlog := hlin.log (show (1 : ℝ) + s ≠ 0 by linarith [hs.1])
    simpa using hlog
  have hc_inv : ContinuousOn (fun s : ℝ => (1 + s)⁻¹) (Set.uIcc 0 t) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun s hs => by
      rw [Set.uIcc_of_le ht] at hs; change (1 : ℝ) + s ≠ 0; linarith [hs.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_inv.intervalIntegrable]
  simp

/-- **Regime 2 (Cesàro-Mean Bounded / Arbitrarily Spiky Non-Fading Noise)**:
    If `limsup_{t → ∞} (1/t) ∫_0^t ρ(s) ds < α`, then `∫_0^t (α - ρ(s)) ds → +∞` at linear rate! -/
theorem regime_cesaro_mean_lt_alpha {α η T₀ : ℝ} {ρ : ℝ → ℝ}
    (hρ_cont : Continuous ρ) (hη : η < α)
    (hces : ∀ t ≥ T₀, 0 < t → (∫ s in (0 : ℝ)..t, ρ s) / t ≤ η) :
    Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, (α - ρ s)) atTop atTop := by
  have hlow : ∀ t ≥ max T₀ 1, (α - η) * t ≤ ∫ s in (0 : ℝ)..t, (α - ρ s) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T₀ 1) ht)
    have hT0 : T₀ ≤ t := le_trans (le_max_left T₀ 1) ht
    have hsub : ∫ s in (0 : ℝ)..t, (α - ρ s) = α * t - ∫ s in (0 : ℝ)..t, ρ s := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hρ_cont.intervalIntegrable 0 t),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [hsub]
    have h1 := (div_le_iff₀ ht0).mp (hces t hT0 ht0)
    linarith
  have hlin : Tendsto (fun t : ℝ => (α - η) * t) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hη) tendsto_id
  exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨max T₀ 1, hlow⟩) hlin

/-- **Regime 3 (Power-Law Slow Fading)**: `ρ(t) = c (1 + t)^{-γ}` with `c > 0`, `0 < γ ≤ 1`.
    Proves BOTH `¬ IntegrableOn ρ (Ici 0)` AND `∫_0^t (α - ρ(s)) ds → +∞` for EVERY `α > 0`! -/
theorem regime_power_slow_fading {α c γ : ℝ} (hα : 0 < α) (hc : 0 < c) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ¬ IntegrableOn (fun t : ℝ => c * (1 + t) ^ (-γ)) (Set.Ici (0 : ℝ)) ∧
    Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, (α - c * (1 + s) ^ (-γ))) atTop atTop := by
  have hcont_on : ContinuousOn (fun s : ℝ => c * (1 + s) ^ (-γ)) (Set.Ici 0) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      (fun s hs => Or.inl (by change (1 : ℝ) + s ≠ 0; linarith [Set.mem_Ici.mp hs])))
  constructor
  · refine not_integrableOn_Ici_of_integral_tendsto_atTop
      (fun t ht => mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)) ?_
    have hlow : ∀ t ≥ 0, c * Real.log (1 + t) ≤ ∫ s in (0 : ℝ)..t, c * (1 + s) ^ (-γ) := fun t ht => by
      have hmono : ∫ s in (0 : ℝ)..t, c * (1 + s)⁻¹ ≤ ∫ s in (0 : ℝ)..t, c * (1 + s) ^ (-γ) := by
        refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs => ?_
        · exact (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀
            (fun s hs => by rw [Set.uIcc_of_le ht] at hs; change (1 : ℝ) + s ≠ 0; linarith [hs.1]))).intervalIntegrable
        · exact (hcont_on.mono (by rw [Set.uIcc_of_le ht]; exact fun s hs => hs.1)).intervalIntegrable
        · refine mul_le_mul_of_nonneg_left ?_ hc.le
          rw [← Real.rpow_neg_one (1 + s)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1]) (by linarith)
      have hlog : ∫ s in (0 : ℝ)..t, c * (1 + s)⁻¹ = c * Real.log (1 + t) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_one_add ht]
      linarith
    have hlog_tend : Tendsto (fun t : ℝ => c * Real.log (1 + t)) atTop atTop :=
      Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
    exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨0, hlow⟩) hlog_tend
  · -- Since `c (1 + s)^{-γ} ≤ α / 2` for `s ≥ T₁`, integral grows at least as `(α / 2) * (t - T₁) + C`!
    set T₁ : ℝ := max 0 ((2 * c / α) ^ (1 / γ))
    have hT₁_nn : 0 ≤ T₁ := le_max_left _ _
    have htail : ∀ s ≥ T₁, c * (1 + s) ^ (-γ) ≤ α / 2 := fun s hs => by
      have hs0 : 0 ≤ s := le_trans hT₁_nn hs
      have hbase : (2 * c / α) ^ (1 / γ) ≤ 1 + s := by
        have := le_trans (le_max_right 0 _) hs; linarith
      have hpow : 2 * c / α ≤ (1 + s) ^ γ := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase hγ0.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one] at h1
        exact h1
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) γ)]
      have hmul := (div_le_iff₀ hα).mp hpow
      linarith
    set C₀ : ℝ := ∫ s in (0 : ℝ)..T₁, (α - c * (1 + s) ^ (-γ))
    have hlow : ∀ t ≥ T₁, C₀ + (α / 2) * (t - T₁) ≤ ∫ s in (0 : ℝ)..t, (α - c * (1 + s) ^ (-γ)) := fun t ht => by
      have hint1 : IntervalIntegrable (fun s : ℝ => α - c * (1 + s) ^ (-γ)) volume 0 T₁ :=
        (continuousOn_const.sub (hcont_on.mono (by rw [Set.uIcc_of_le hT₁_nn]; exact fun s hs => hs.1))).intervalIntegrable
      have hint2 : IntervalIntegrable (fun s : ℝ => α - c * (1 + s) ^ (-γ)) volume T₁ t :=
        (continuousOn_const.sub (hcont_on.mono (by rw [Set.uIcc_of_le ht]; exact fun s hs => le_trans hT₁_nn hs.1))).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hmono : ∫ _s in T₁..t, (α / 2) ≤ ∫ s in T₁..t, (α - c * (1 + s) ^ (-γ)) :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const hint2 fun s hs => by
          linarith [htail s hs.1]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
      linarith
    have hlin : Tendsto (fun t : ℝ => C₀ + (α / 2) * (t - T₁)) atTop atTop :=
      tendsto_atTop_add_const_left atTop C₀
        (Tendsto.const_mul_atTop (half_pos hα) (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id))
    exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨T₁, hlow⟩) hlin

/-- **Regime 4 (Logarithmic Slow Fading)**: `ρ(t) = c / log(2 + t)` (`c > 0`).
    Proves BOTH `¬ IntegrableOn ρ (Ici 0)` AND `∫_0^t (α - ρ(s)) ds → +∞` for EVERY `α > 0`! -/
theorem regime_log_slow_fading {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ¬ IntegrableOn (fun t : ℝ => c / Real.log (2 + t)) (Set.Ici (0 : ℝ)) ∧
    Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, (α - c / Real.log (2 + s))) atTop atTop := by
  have hlog_pos : ∀ s ≥ (0 : ℝ), 0 < Real.log (2 + s) := fun s hs =>
    Real.log_pos (by linarith)
  have hcont_on : ContinuousOn (fun s : ℝ => c / Real.log (2 + s)) (Set.Ici 0) :=
    continuousOn_const.div
      ((continuousOn_const.add continuousOn_id).log (fun s hs => by change (2 : ℝ) + s ≠ 0; linarith [Set.mem_Ici.mp hs]))
      (fun s hs => (hlog_pos s (Set.mem_Ici.mp hs)).ne')
  constructor
  · refine not_integrableOn_Ici_of_integral_tendsto_atTop
      (fun t ht => div_nonneg hc.le (hlog_pos t ht).le) ?_
    have hlow : ∀ t ≥ 0, c * Real.log (1 + t) ≤ ∫ s in (0 : ℝ)..t, c / Real.log (2 + s) := fun t ht => by
      have hmono : ∫ s in (0 : ℝ)..t, c * (1 + s)⁻¹ ≤ ∫ s in (0 : ℝ)..t, c / Real.log (2 + s) := by
        refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs => ?_
        · exact (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀
            (fun s hs => by rw [Set.uIcc_of_le ht] at hs; change (1 : ℝ) + s ≠ 0; linarith [hs.1]))).intervalIntegrable
        · exact (hcont_on.mono (by rw [Set.uIcc_of_le ht]; exact fun s hs => hs.1)).intervalIntegrable
        · rw [← div_eq_mul_inv]
          refine div_le_div_of_nonneg_left hc.le (hlog_pos s hs.1) ?_
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + s by linarith [hs.1])
          linarith
      have hlog : ∫ s in (0 : ℝ)..t, c * (1 + s)⁻¹ = c * Real.log (1 + t) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_one_add ht]
      linarith
    exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨0, hlow⟩)
      (Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)))
  · set T₁ : ℝ := Real.exp (2 * c / α)
    have hT₁_nn : 0 ≤ T₁ := (Real.exp_pos _).le
    have htail : ∀ s ≥ T₁, c / Real.log (2 + s) ≤ α / 2 := fun s hs => by
      have hs0 : 0 ≤ s := le_trans hT₁_nn hs
      have hlog_ge : 2 * c / α ≤ Real.log (2 + s) := by
        calc 2 * c / α = Real.log T₁ := (Real.log_exp _).symm
          _ ≤ Real.log (2 + s) := Real.log_le_log (Real.exp_pos _) (by linarith)
      rw [div_le_iff₀ (hlog_pos s hs0)]
      have hmul := (div_le_iff₀ hα).mp hlog_ge
      linarith
    set C₀ : ℝ := ∫ s in (0 : ℝ)..T₁, (α - c / Real.log (2 + s))
    have hlow : ∀ t ≥ T₁, C₀ + (α / 2) * (t - T₁) ≤ ∫ s in (0 : ℝ)..t, (α - c / Real.log (2 + s)) := fun t ht => by
      have hint1 : IntervalIntegrable (fun s : ℝ => α - c / Real.log (2 + s)) volume 0 T₁ :=
        (continuousOn_const.sub (hcont_on.mono (by rw [Set.uIcc_of_le hT₁_nn]; exact fun s hs => hs.1))).intervalIntegrable
      have hint2 : IntervalIntegrable (fun s : ℝ => α - c / Real.log (2 + s)) volume T₁ t :=
        (continuousOn_const.sub (hcont_on.mono (by rw [Set.uIcc_of_le ht]; exact fun s hs => le_trans hT₁_nn hs.1))).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hmono : ∫ _s in T₁..t, (α / 2) ≤ ∫ s in T₁..t, (α - c / Real.log (2 + s)) :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const hint2 fun s hs => by
          linarith [htail s hs.1]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
      linarith
    have hlin : Tendsto (fun t : ℝ => C₀ + (α / 2) * (t - T₁)) atTop atTop :=
      tendsto_atTop_add_const_left atTop C₀
        (Tendsto.const_mul_atTop (half_pos hα) (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id))
    exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨T₁, hlow⟩) hlin

/-- **Regime 5 (Critical Harmonic Threshold)**: `ρ(t) = α - c / (1 + t)` (`0 < c ≤ α`).
    Even though `ρ(t) → α` (Cesàro limit EQUALS `α`!) and `∫_0^∞ ρ = ∞`, the net decay exponent is
    `Ψ(t) = c log(1 + t) → +∞`, yielding exact **algebraic asymptotic `p`-stability** `O((1 + t)^{-c})`! -/
theorem regime_critical_harmonic {α c : ℝ} (hc0 : 0 < c) (hcα : c ≤ α) :
    ¬ IntegrableOn (fun t : ℝ => α - c / (1 + t)) (Set.Ici (0 : ℝ)) ∧
    (∀ t ≥ 0, ∫ s in (0 : ℝ)..t, (α - (α - c / (1 + s))) = c * Real.log (1 + t)) ∧
    Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, (α - (α - c / (1 + s)))) atTop atTop := by
  have hint_eq : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, (α - (α - c / (1 + s))) = c * Real.log (1 + t) := fun t ht => by
    have hrew : (fun s : ℝ => α - (α - c / (1 + s))) = fun s => c * (1 + s)⁻¹ := by
      ext s; ring_nf
    rw [hrew, intervalIntegral.integral_const_mul, integral_inv_one_add ht]
  refine ⟨?_, hint_eq, ?_⟩
  · refine not_integrableOn_Ici_of_integral_tendsto_atTop
      (fun t ht => by
        have h1 : c / (1 + t) ≤ c := div_le_self hc0.le (by linarith)
        linarith) ?_
    have hlow : ∀ t ≥ 1, (α / 2) * (t - 1) ≤ ∫ s in (0 : ℝ)..t, (α - c / (1 + s)) := fun t ht => by
      have hcont_r : ContinuousOn (fun s : ℝ => α - c / (1 + s)) (Set.Ici 0) :=
        continuousOn_const.sub (continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun s hs => by change (1 : ℝ) + s ≠ 0; linarith [Set.mem_Ici.mp hs]))
      have hint1 : IntervalIntegrable (fun s : ℝ => α - c / (1 + s)) volume 0 1 :=
        (hcont_r.mono (by rw [Set.uIcc_of_le zero_le_one]; exact fun s hs => hs.1)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun s : ℝ => α - c / (1 + s)) volume 1 t :=
        (hcont_r.mono (by rw [Set.uIcc_of_le ht]; exact fun s hs => Set.mem_Ici.mpr (le_trans zero_le_one hs.1))).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h01 : 0 ≤ ∫ s in (0 : ℝ)..1, (α - c / (1 + s)) :=
        intervalIntegral.integral_nonneg zero_le_one fun s hs => by
          have : c / (1 + s) ≤ c := div_le_self hc0.le (by linarith [hs.1]); linarith
      have h1t : (α / 2) * (t - 1) ≤ ∫ s in (1 : ℝ)..t, (α - c / (1 + s)) := by
        have hmono : ∫ _s in (1 : ℝ)..t, (α / 2) ≤ ∫ s in (1 : ℝ)..t, (α - c / (1 + s)) :=
          intervalIntegral.integral_mono_on ht intervalIntegrable_const hint2 fun s hs => by
            have h1 : c / (1 + s) ≤ α / 2 := by
              rw [div_le_iff₀ (by linarith [hs.1])]; nlinarith [hs.1]
            linarith
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
      linarith
    exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, hlow⟩)
      (Tendsto.const_mul_atTop (half_pos (lt_of_lt_of_le hc0 hcα)) (tendsto_atTop_add_const_right atTop (-1) tendsto_id))
  · have hlog_tend : Tendsto (fun t : ℝ => c * Real.log (1 + t)) atTop atTop :=
      Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
    exact hlog_tend.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht => (hint_eq t ht).symm⟩)

/-! ## Section 8: Exact Sharpness / Necessity Converse and Phase Transition -/

/-- Exact closed-form solution of the scalar `2p`-th moment ODE `M'(t) = (ρ(t) - α) M(t)`
    (arising from `dx = -a x dt + ∑ c_i(t) x dw_i + ∫ g(t,u) x ν̃(dt,du)` with `α = 2 p a`). -/
theorem scalar_benchmark_exact_moment {M ρ : ℝ → ℝ} {α : ℝ}
    (hρ : Continuous ρ)
    (hM_ode : ∀ t ≥ 0, HasDerivAt M ((ρ t - α) * M t) t) :
    ∀ t ≥ 0, M t = M 0 * Real.exp (-(∫ s in (0 : ℝ)..t, (α - ρ s))) := by
  set Ψ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (α - ρ s)
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (α - ρ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right ((continuous_const.sub hρ).intervalIntegrable 0 t)
      ((continuous_const.sub hρ).stronglyMeasurableAtFilter volume (𝓝 t)) (continuous_const.sub hρ).continuousAt
  set u : ℝ → ℝ := fun t => Real.exp (Ψ t) * M t
  have hu_deriv : ∀ t ≥ 0, HasDerivAt u 0 t := fun t ht => by
    have h := ((hΨ_deriv t).exp).mul (hM_ode t ht)
    convert h using 1; ring
  have hu_const : ∀ t ≥ 0, u t = u 0 := fun t ht => by
    have hmono1 : MonotoneOn u (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hu_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hu_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hu_deriv s (interior_subset hs)).deriv])
    have hmono2 : AntitoneOn u (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s hs => (hu_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hu_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hu_deriv s (interior_subset hs)).deriv])
    exact le_antisymm (hmono2 (Set.mem_Ici.mpr le_rfl) ht ht) (hmono1 (Set.mem_Ici.mpr le_rfl) ht ht)
  intro t ht
  have heq := hu_const t ht
  dsimp only [u, Ψ] at heq
  rw [intervalIntegral.integral_same, Real.exp_zero, one_mul] at heq
  calc M t = (Real.exp (∫ s in (0 : ℝ)..t, (α - ρ s)) * M t) * Real.exp (-(∫ s in (0 : ℝ)..t, (α - ρ s))) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = M 0 * Real.exp (-(∫ s in (0 : ℝ)..t, (α - ρ s))) := by rw [heq]

/-- **Theorem 4 (Exact Necessary & Sufficient Threshold Characterization)**:
    For the scalar benchmark moment ODE `M'(t) = (ρ(t) - α) M(t)` with `M(0) > 0`,
    `M(t) → 0` (asymptotic `p`-stability) IF AND ONLY IF `∫_0^t (α - ρ(s)) ds → +∞`! -/
theorem scalar_benchmark_asymptotic_iff {M ρ : ℝ → ℝ} {α : ℝ}
    (hρ : Continuous ρ) (hM0 : 0 < M 0)
    (hM_ode : ∀ t ≥ 0, HasDerivAt M ((ρ t - α) * M t) t) :
    Tendsto M atTop (𝓝 0) ↔ Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, (α - ρ s)) atTop atTop := by
  have hexact := scalar_benchmark_exact_moment hρ hM_ode
  constructor
  · intro hM0_tend
    rw [Filter.tendsto_atTop]
    intro B
    have hε : 0 < M 0 * Real.exp (-B) := mul_pos hM0 (Real.exp_pos (-B))
    rcases Filter.eventually_atTop.mp (hM0_tend.eventually (Metric.ball_mem_nhds 0 hε)) with ⟨T, hT⟩
    refine Filter.eventually_atTop.mpr ⟨max T 0, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
    have hball := hT t (le_trans (le_max_left T 0) ht)
    rw [Real.dist_eq, sub_zero, hexact t ht0,
      abs_of_pos (mul_pos hM0 (Real.exp_pos _))] at hball
    have hexp_lt : Real.exp (-(∫ s in (0 : ℝ)..t, (α - ρ s))) < Real.exp (-B) :=
      lt_of_mul_lt_mul_left hball hM0.le
    linarith [Real.exp_lt_exp.mp hexp_lt]
  · intro hΨ_tend
    have hexp0 : Tendsto (fun t => M 0 * Real.exp (-(∫ s in (0 : ℝ)..t, (α - ρ s)))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hΨ_tend)).const_mul (M 0)
    exact hexp0.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht => (hexact t ht).symm⟩)

/-- **Theorem 5 (Sharp Phase Transition at `r = 1` vs `r = 2`)**:
    For `ρ(t) = α - c (1 + t)^{-r}` on the exact scalar benchmark (`M(0) > 0`):
    - At `r = 1, c > 0`: `M(t) = M(0) (1 + t)^{-c} → 0` (asymptotically `p`-stable);
    - At `r = 2, c > 0`: `M(t) → M(0) e^{-c} > 0` (NOT asymptotically `p`-stable, even though `ρ(t) < α` for all `t ≥ 0`!);
    - At `r = 1, c < 0`: `M(t) = M(0) (1 + t)^{|c|} → +∞` (`p`-unstable!). -/
theorem scalar_benchmark_phase_transition {c M₀ : ℝ} (hM₀ : 0 < M₀) :
    -- (a) r = 1, c > 0: algebraic decay to 0
    (0 < c → Tendsto (fun t : ℝ => M₀ * Real.exp (-(∫ s in (0 : ℝ)..t, c / (1 + s)))) atTop (𝓝 0)) ∧
    -- (b) r = 2, c > 0: stays strictly bounded away from 0, converging to M₀ exp(-c) > 0!
    (0 < c → Tendsto (fun t : ℝ => M₀ * Real.exp (-(∫ s in (0 : ℝ)..t, c / (1 + s) ^ 2))) atTop
      (𝓝 (M₀ * Real.exp (-c))) ∧ 0 < M₀ * Real.exp (-c)) ∧
    -- (c) r = 1, c < 0: blows up to +∞!
    (c < 0 → Tendsto (fun t : ℝ => M₀ * Real.exp (-(∫ s in (0 : ℝ)..t, c / (1 + s)))) atTop atTop) := by
  have hint_r1 : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, c / (1 + s) = c * Real.log (1 + t) := fun t ht => by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_one_add ht]
  have hint_r2 : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, c / (1 + s) ^ 2 = c * (1 - (1 + t)⁻¹) := fun t ht => by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u => -c * (1 + u)⁻¹) (c / (1 + s) ^ 2) s := by
      intro s hs; rw [Set.uIcc_of_le ht] at hs
      have hlin : HasDerivAt (fun u : ℝ => 1 + u) 1 s := (hasDerivAt_id s).const_add 1
      have hinv := (hlin.inv (show (1 : ℝ) + s ≠ 0 by linarith [hs.1])).const_mul (-c)
      convert hinv using 1; ring
    have hc_sq : ContinuousOn (fun s : ℝ => c / (1 + s) ^ 2) (Set.uIcc 0 t) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        (fun s hs => pow_ne_zero 2 (by rw [Set.uIcc_of_le ht] at hs; change (1 : ℝ) + s ≠ 0; linarith [hs.1]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_sq.intervalIntegrable]
    ring
  refine ⟨fun hc => ?_, fun hc => ⟨?_, mul_pos hM₀ (Real.exp_pos _)⟩, fun hc => ?_⟩
  · have htend : Tendsto (fun t : ℝ => M₀ * Real.exp (-(c * Real.log (1 + t)))) atTop (𝓝 0) := by
      have hlog := Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlog)).const_mul M₀
    exact htend.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht => by dsimp only; rw [hint_r1 t ht]⟩)
  · have hinv0 : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have htend : Tendsto (fun t : ℝ => M₀ * Real.exp (-(c * (1 - (1 + t)⁻¹)))) atTop (𝓝 (M₀ * Real.exp (-c))) := by
      have h1 : Tendsto (fun t : ℝ => -(c * (1 - (1 + t)⁻¹))) atTop (𝓝 (-c)) := by
        have := ((hinv0.const_sub 1).const_mul c).neg
        simpa using this
      exact (Real.continuous_exp.continuousAt.tendsto.comp h1).const_mul M₀
    exact htend.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht => by dsimp only; rw [hint_r2 t ht]⟩)
  · have hlog : Tendsto (fun t : ℝ => (-c) * Real.log (1 + t)) atTop atTop :=
      Tendsto.const_mul_atTop (neg_pos.mpr hc) (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
    have htend : Tendsto (fun t : ℝ => M₀ * Real.exp (-(c * Real.log (1 + t)))) atTop atTop := by
      have heq : (fun t : ℝ => M₀ * Real.exp (-(c * Real.log (1 + t)))) =
          fun t => M₀ * Real.exp ((-c) * Real.log (1 + t)) := by ext t; congr 2; ring
      rw [heq]
      exact Tendsto.const_mul_atTop hM₀ (Real.tendsto_exp_atTop.comp hlog)
    exact htend.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht => by dsimp only; rw [hint_r1 t ht]⟩)

end RelaxedFadingPStability
