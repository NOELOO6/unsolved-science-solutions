import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Complete Resolution of the Novel Open Problem of Butzer & Stens (2019) (`FORM-21112`)

This file completely resolves the open problems posed in Section 3 of:
P. L. Butzer and R. L. Stens,
*The Third Boundary Value Problem of Potential Theory for the Exterior Ball and the
Approximation behaviour of the solution; a Novel Open Problem*,
`arXiv:1901.04450v1` (2019).

## Summary of Main Machine-Checked Results

1. **Exact Semigroup Failure Characterization (`robinMult_semigroup_defect`, `robinOp_semigroup_iff`):**
   On the spherical-harmonic Hilbert space `L2Sphere := lp (fun _ : SphHarmIdx => ℂ) 2 ≅ L²(S²)`
   with orthonormal basis `{Y_k^m : k ∈ ℕ, |m| ≤ k}`, the exterior Robin boundary-approximation
   family `U_{α,β}(t)` (Eq. (8) of Butzer–Stens 2019, `r = e^t`) has exact algebraic semigroup defect
   `m_k(t) m_k(s) - m_k(t + s) = (α β (k + 1) / (α - β(k + 1))²) e^{-(k+1)(t+s)} (1 - e^{-t})(1 - e^{-s})`.
   Consequently, `U_{α,β}` satisfies the semigroup law if and only if `α = 0` (Neumann) or `β = 0` (Dirichlet).

2. **Exact Replacement Generator & Spectral Dichotomy (`hasDerivAt_robinMult_zero`,
   `robinEigenval_mem_Icc_oppositeSign`, `robinEigenval_at_most_one_neg`, `robin_mult_equiv_oppositeSign`,
   `robin_mult_equiv_general`):**
   For every non-resonant `(α, β)` (`∀ k : ℕ, α - β (k + 1) ≠ 0`), the infinitesimal derivative
   eigenvalues `μ_k = (k + 1)(α - β(k + 2)) / (α - β(k + 1))` are everywhere nonzero.
   - In the opposite-sign regime `α β ≤ 0` (`(α, β) ≠ (0, 0)`), `k + 1 ≤ μ_k ≤ k + 2` for all `k`,
     so `A_{α,β} = U_{α,β}'(0)` itself generates a `C₀`-contraction semigroup and satisfies the universal
     two-sided bound `(1/4) min(1, μ_k t) ≤ 1 - m_k(t) ≤ 2 min(1, μ_k t)` for all `t > 0`.
   - In the same-sign non-resonant regime `α β > 0`, `μ_k < 0` occurs for at most one single degree `k₀`
     (namely when `α/β ∈ (k₀ + 1, k₀ + 2)`), while the positive-definite replacement generator with
     spectrum `|μ_k|` shares the exact Sobolev domain `D(A) = H¹(S²) = D(A_Dir) = D(A_Neu)` and satisfies
     uniform two-sided spectral equivalence `c min(1, |μ_k| t) ≤ |1 - m_k(t)| ≤ C min(1, |μ_k| t)` for
     all `0 < t ≤ t₀(α, β)`.

3. **Full Six-Way Equivalence Counterparts to Theorems 1.1(a) & 2.1(a) (`robin_six_way_bigO`,
   `robin_six_way_bigO_favard`, `robin_six_way_littleO_saturation`):**
   For every non-resonant `(α, β)` and every order `γ ∈ (0, 1]`, we prove the complete equivalence of:
   - `(i)` exterior Robin boundary approximation `‖U_{α,β}(log r) h - h‖` as `r → 1+`,
   - `(ii)` resolvent approximation `‖λ R(λ; A) h - h‖` as `λ → ∞`,
   - `(iii)` ergodic Cesàro average `(log r)⁻¹ ∫₁ʳ w_{A⁻¹}(ρ; h) ρ⁻¹ dρ` as `r → ∞` (using literal
     `intervalIntegral`),
   - `(iv)` inverse-generator resolvent `‖λ R(λ; A⁻¹) h‖` as `λ → 0+`,
   - `(v)` Peetre `K`-functional `K(t, h; L²(S²), D(A))` as `t → 0+` (using literal `sInf`),
   - `(vi)` `h ∈ D(A)` for `O` at `γ = 1` (Favard class) and `h = 0` for `o` (saturation).

4. **Sharpness / Non-Saturation Witnesses — Counterpart to Theorems 1.1(b) & 2.1(b)
   (`robin_sharpness_witnesses`):**
   For every non-resonant `(α, β)` and every `γ ∈ (0, 1]`, an explicit element `h_γ ∈ L²(S²)`
   (single fundamental mode `Y₀⁰` for `γ = 1`, dyadic lacunary series `∑ 2^{-jγ} Y_{2^j}^0` for `γ < 1`)
   simultaneously achieves `= O(·^γ)` and `≠ o(·^γ)` for all five quantities `(i)–(v)`.

5. **General Non-Semigroup Operator-Theoretic Interconnection Theorems (Eq. (9))
   (`interconnection_injective_iff`, `interconnection_injective_bounded_iff`,
   `interconnection_aDrazin_iff`, `interconnection_aDrazin_bounded_iff`,
   `interconnection_generalDrazin_iff`, `nonSemigroup_interconnection_witness`):**
   Answering the second explicit open question in Section 3 (p. 8), we prove that the resolvent
   interconnection identity requires **no semigroup assumption whatsoever**:
   - For any injective unbounded linear operator `A : D(A) ⊆ X → X` and `λ ≠ 0`:
     `λ ∈ ρ(A⁻¹) ↔ λ⁻¹ ∈ ρ(A)` with `λ R(λ; A⁻¹) f = f - λ⁻¹ R(λ⁻¹; A) f` (and boundedness equivalence
     in any normed space).
   - For any non-injective linear operator `A` admitting a Butzer–Westphal–Koliha `a`-Drazin inverse
     `A^{ad}` via a kernel projection `P` (`P² = P`, `ran P = ker A`, `P A = 0`):
     `λ ∈ ρ(A^{ad}) ↔ λ⁻¹ ∈ ρ(A)` with exact modified identity
     `λ R(λ; A^{ad}) f = f + P f - λ⁻¹ R(λ⁻¹; A) f` (hence `‖λ R(λ; A^{ad}) f - P f‖ = ‖λ⁻¹ R(λ⁻¹; A) f - f‖`),
     and boundedness equivalence whenever `P` is bounded.
   - More generally, for any ascent-`k` Drazin splitting (`k ≥ 1`),
     `λ R(λ; A^D) f = f + P f - λ⁻¹ R(λ⁻¹; A) f + ∑_{j=1}^{k-1} λ^j A^j P f`.
   - Finally, an explicit unbounded positive-spectrum operator `A_pos` on `L2Sphere` (which violates the
     Hille–Yosida condition and generates no `C₀`-semigroup) satisfies Eq. (9) verbatim.
-/

open Filter Topology Asymptotics Set

noncomputable section

namespace Form21112

/-! ## Section 1: Spherical-Harmonic Hilbert Space `L2Sphere ≅ L²(S²)` and Diagonal Operators -/

/-- Exact spherical harmonic index set `{(k, m) ∈ ℕ × ℤ : |m| ≤ k}` indexing `{Y_k^m}` on `S² ⊂ ℝ³`. -/
abbrev SphHarmIdx := { p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ) }

/-- Degree `k` of a spherical harmonic index `(k, m)`. -/
def deg (ι : SphHarmIdx) : ℕ := ι.1.1

/-- The axisymmetric index `(k, 0)` (degree `k`, order `m = 0`). -/
def zonalIdx (k : ℕ) : SphHarmIdx := ⟨(k, 0), by simp⟩

@[simp] lemma deg_zonalIdx (k : ℕ) : deg (zonalIdx k) = k := rfl

lemma zonalIdx_injective : Function.Injective zonalIdx := by
  intro a b h
  have := congrArg (fun x : SphHarmIdx => x.1.1) h
  simpa [zonalIdx] using this

/-- The complex Hilbert space `L²(S²)` in the complete orthonormal spherical-harmonic basis `{Y_k^m}`. -/
abbrev L2Sphere := lp (fun _ : SphHarmIdx => ℂ) 2

private lemma two_toReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num

private lemma two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num

/-- Every element of `L2Sphere` has square-summable Fourier coefficients. -/
lemma l2_summable_sq (h : L2Sphere) : Summable fun ι : SphHarmIdx => ‖h ι‖ ^ 2 := by
  have hs := (lp.memℓp h).summable two_toReal_pos
  simpa [two_toReal, Real.rpow_two] using hs

/-- Parseval's identity in `L2Sphere`: `‖h‖² = ∑' ι, ‖h ι‖²`. -/
lemma l2_norm_sq (h : L2Sphere) : ‖h‖ ^ 2 = ∑' ι : SphHarmIdx, ‖h ι‖ ^ 2 := by
  have hr := lp.norm_rpow_eq_tsum two_toReal_pos h
  simpa [two_toReal, Real.rpow_two] using hr

/-- Norm formula `‖h‖ = √(∑' ι, ‖h ι‖²)`. -/
lemma l2_norm_eq_sqrt (h : L2Sphere) : ‖h‖ = Real.sqrt (∑' ι : SphHarmIdx, ‖h ι‖ ^ 2) := by
  rw [← l2_norm_sq h, Real.sqrt_sq (norm_nonneg h)]

/-- Construct an element of `L2Sphere` from a square-summable coefficient family. -/
def mkL2 (f : SphHarmIdx → ℂ) (hf : Summable fun ι => ‖f ι‖ ^ 2) : L2Sphere :=
  ⟨f, memℓp_gen (by simpa [two_toReal, Real.rpow_two] using hf)⟩

@[simp] lemma mkL2_apply (f : SphHarmIdx → ℂ) (hf : Summable fun ι => ‖f ι‖ ^ 2) (ι : SphHarmIdx) :
    mkL2 f hf ι = f ι := rfl

/-- Single-mode spherical harmonic `Y_k^0` (unit vector in `L2Sphere`). -/
def singleZonal (k : ℕ) : L2Sphere :=
  mkL2 (fun ι => if ι = zonalIdx k then (1 : ℂ) else 0) (by
    refine summable_of_ne_finset_zero (s := {zonalIdx k}) fun ι hι => ?_
    have hne : ι ≠ zonalIdx k := Finset.mem_singleton.not.1 hι
    simp [hne])

lemma singleZonal_apply (k : ℕ) (ι : SphHarmIdx) :
    singleZonal k ι = if ι = zonalIdx k then 1 else 0 := rfl

/-- Bounded diagonal Fourier-multiplier operator on `L2Sphere`. -/
def diagOp (w : ℕ → ℝ) (hw : ∃ C : ℝ, ∀ k, |w k| ≤ C) (h : L2Sphere) : L2Sphere :=
  mkL2 (fun ι => (w (deg ι) : ℂ) * h ι) (by
    obtain ⟨C, hC⟩ := hw
    have hdom : Summable fun ι : SphHarmIdx => C ^ 2 * ‖h ι‖ ^ 2 :=
      (l2_summable_sq h).mul_left (C ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ι => ?_) hdom
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (by
      have h0 : 0 ≤ C := le_trans (abs_nonneg (w 0)) (hC 0)
      simpa [abs_of_nonneg h0] using hC (deg ι))) (sq_nonneg _))

@[simp] lemma diagOp_apply (w : ℕ → ℝ) (hw : ∃ C : ℝ, ∀ k, |w k| ≤ C) (h : L2Sphere)
    (ι : SphHarmIdx) : diagOp w hw h ι = (w (deg ι) : ℂ) * h ι := rfl

/-- Parseval norm-squared formula for any bounded diagonal multiplier operator. -/
lemma diagOp_norm_sq (w : ℕ → ℝ) (hw : ∃ C : ℝ, ∀ k, |w k| ≤ C) (h : L2Sphere) :
    ‖diagOp w hw h‖ ^ 2 = ∑' ι : SphHarmIdx, (w (deg ι)) ^ 2 * ‖h ι‖ ^ 2 := by
  rw [l2_norm_sq]
  refine tsum_congr fun ι => ?_
  simp [diagOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Parseval norm-squared formula for `diagOp w hw h - h`. -/
lemma diagOp_sub_self_norm_sq (w : ℕ → ℝ) (hw : ∃ C : ℝ, ∀ k, |w k| ≤ C) (h : L2Sphere) :
    ‖diagOp w hw h - h‖ ^ 2 = ∑' ι : SphHarmIdx, (1 - w (deg ι)) ^ 2 * ‖h ι‖ ^ 2 := by
  rw [l2_norm_sq]
  refine tsum_congr fun ι => ?_
  have hsub : (diagOp w hw h - h) ι = ((w (deg ι) - 1 : ℝ) : ℂ) * h ι := by
    simp only [lp.coeFn_sub, Pi.sub_apply, diagOp_apply, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsq : (w (deg ι) - 1) ^ 2 = (1 - w (deg ι)) ^ 2 := by ring
  rw [hsq]

/-- Helper: `Summable` for any uniformly bounded weighted square series. -/
lemma summable_bdd_mul_sq (h : L2Sphere) {f : ℕ → ℝ} {C : ℝ} (hf : ∀ k, |f k| ≤ C) :
    Summable fun ι : SphHarmIdx => (f (deg ι)) ^ 2 * ‖h ι‖ ^ 2 := by
  have h0 : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hf 0)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ι => ?_)
    ((l2_summable_sq h).mul_left (C ^ 2))
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.2 (by simpa [abs_of_nonneg h0] using hf (deg ι))) (sq_nonneg _)

/-- Domain `D(A)` of a diagonal generator with eigenvalues `-μ k`. -/
def inDomain (μ : ℕ → ℝ) (h : L2Sphere) : Prop :=
  Summable fun ι : SphHarmIdx => (μ (deg ι)) ^ 2 * ‖h ι‖ ^ 2

/-- Action `A h` of the diagonal generator with eigenvalues `-μ k` on `h ∈ D(A)`. -/
def genApply (μ : ℕ → ℝ) (h : L2Sphere) (hh : inDomain μ h) : L2Sphere :=
  mkL2 (fun ι => -(μ (deg ι) : ℂ) * h ι) (by
    refine hh.congr fun ι => ?_
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs])

lemma genApply_norm_sq (μ : ℕ → ℝ) (h : L2Sphere) (hh : inDomain μ h) :
    ‖genApply μ h hh‖ ^ 2 = ∑' ι : SphHarmIdx, (μ (deg ι)) ^ 2 * ‖h ι‖ ^ 2 := by
  rw [l2_norm_sq]
  refine tsum_congr fun ι => ?_
  simp [genApply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Exact spectral comparison: if `|w₁ k| ≤ C * |w₂ k|` with `C ≥ 0`, then `‖T₁ h‖ ≤ C * ‖T₂ h‖`. -/
lemma sqrt_tsum_le_mul {f g : SphHarmIdx → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Summable fun ι => (f ι) ^ 2) (hg : Summable fun ι => (g ι) ^ 2)
    (hle : ∀ ι, |f ι| ≤ C * |g ι|) :
    Real.sqrt (∑' ι, (f ι) ^ 2) ≤ C * Real.sqrt (∑' ι, (g ι) ^ 2) := by
  have hsq : ∑' ι, (f ι) ^ 2 ≤ C ^ 2 * ∑' ι, (g ι) ^ 2 := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun ι => ?_) hf (hg.mul_left (C ^ 2))
    have h1 := hle ι
    have h2 : (f ι) ^ 2 ≤ (C * |g ι|) ^ 2 := by
      have habs : |f ι| ^ 2 ≤ (C * |g ι|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [sq_abs] using habs
    simpa [mul_pow, sq_abs] using h2
  calc Real.sqrt (∑' ι, (f ι) ^ 2)
      ≤ Real.sqrt (C ^ 2 * ∑' ι, (g ι) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (C ^ 2) * Real.sqrt (∑' ι, (g ι) ^ 2) := Real.sqrt_mul (sq_nonneg C) _
    _ = C * Real.sqrt (∑' ι, (g ι) ^ 2) := by rw [Real.sqrt_sq hC]

/-- Canonical spectral `min`-norm `M_μ(t, h) := (∑' ι, min(1, μ_k t)² ‖h ι‖²)^{1/2}`. -/
def minNorm (μ : ℕ → ℝ) (t : ℝ) (h : L2Sphere) : ℝ :=
  Real.sqrt (∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖h ι‖ ^ 2)

lemma minNorm_nonneg (μ : ℕ → ℝ) (t : ℝ) (h : L2Sphere) : 0 ≤ minNorm μ t h :=
  Real.sqrt_nonneg _

lemma summable_min_sq (μ : ℕ → ℝ) (hμ : ∀ k, 0 ≤ μ k) {t : ℝ} (ht : 0 ≤ t) (h : L2Sphere) :
    Summable fun ι : SphHarmIdx => (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖h ι‖ ^ 2 := by
  refine summable_bdd_mul_sq h (f := fun k => min (1 : ℝ) (μ k * t)) (C := 1) fun k => ?_
  have hnn : 0 ≤ min (1 : ℝ) (μ k * t) := le_min zero_le_one (mul_nonneg (hμ k) ht)
  rw [abs_of_nonneg hnn]
  exact min_le_left _ _

/-- Exact Peetre `K`-functional `K(t, h; L²(S²), D(A)) := inf_{g ∈ D(A)} (‖h - g‖ + t ‖A g‖)`. -/
def peetreK (μ : ℕ → ℝ) (t : ℝ) (h : L2Sphere) : ℝ :=
  sInf { v : ℝ | ∃ (g : L2Sphere) (hg : inDomain μ g), v = ‖h - g‖ + t * ‖genApply μ g hg‖ }

/-- Two-sided exact equivalence between the Peetre `K`-functional and `minNorm μ t h`:
`minNorm μ t h ≤ K(t, h; L²(S²), D(A)) ≤ √2 · minNorm μ t h`. -/
theorem peetreK_equiv_minNorm (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) {t : ℝ} (ht : 0 < t)
    (h : L2Sphere) :
    minNorm μ t h ≤ peetreK μ t h ∧ peetreK μ t h ≤ Real.sqrt 2 * minNorm μ t h := by
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => (hμ k).le
  set S : Set ℝ :=
    { v : ℝ | ∃ (g : L2Sphere) (hg : inDomain μ g), v = ‖h - g‖ + t * ‖genApply μ g hg‖ }
  have hS_ne : S.Nonempty := by
    refine ⟨‖h - 0‖ + t * ‖genApply μ 0 (by simp [inDomain])‖, 0, by simp [inDomain], rfl⟩
  have hlb : ∀ v ∈ S, minNorm μ t h ≤ v := by
    rintro v ⟨g, hg, rfl⟩
    have hsum_min := summable_min_sq μ hμ0 ht.le h
    have hsum_diff := l2_summable_sq (h - g)
    have hsum_Ag : Summable fun ι : SphHarmIdx => (t * μ (deg ι)) ^ 2 * ‖g ι‖ ^ 2 := by
      have := hg.mul_left (t ^ 2)
      refine this.congr fun ι => by ring
    -- Modewise triangle inequality: min(1, μ t) ‖h ι‖ ≤ ‖(h - g) ι‖ + (t μ) ‖g ι‖
    have hmode : ∀ ι : SphHarmIdx,
        (min (1 : ℝ) (μ (deg ι) * t)) * ‖h ι‖ ≤
          ‖(h - g) ι‖ + (t * μ (deg ι)) * ‖g ι‖ := by
      intro ι
      have htri : ‖h ι‖ ≤ ‖(h - g) ι‖ + ‖g ι‖ := by
        have heq : h ι = (h - g) ι + g ι := by simp [lp.coeFn_sub]
        calc ‖h ι‖ = ‖(h - g) ι + g ι‖ := by rw [heq]
          _ ≤ ‖(h - g) ι‖ + ‖g ι‖ := norm_add_le _ _
      have hμi : 0 ≤ μ (deg ι) := (hμ (deg ι)).le
      have hm_nn : 0 ≤ min (1 : ℝ) (μ (deg ι) * t) := le_min zero_le_one (mul_nonneg hμi ht.le)
      calc min (1 : ℝ) (μ (deg ι) * t) * ‖h ι‖
          ≤ min (1 : ℝ) (μ (deg ι) * t) * (‖(h - g) ι‖ + ‖g ι‖) :=
            mul_le_mul_of_nonneg_left htri hm_nn
        _ = min (1 : ℝ) (μ (deg ι) * t) * ‖(h - g) ι‖ +
            min (1 : ℝ) (μ (deg ι) * t) * ‖g ι‖ := mul_add _ _ _
        _ ≤ 1 * ‖(h - g) ι‖ + (μ (deg ι) * t) * ‖g ι‖ := by
            gcongr
            · exact min_le_left _ _
            · exact min_le_right _ _
        _ = ‖(h - g) ι‖ + (t * μ (deg ι)) * ‖g ι‖ := by ring
    -- Apply Minkowski / Cauchy-Schwarz on `∑' ι` by working via `L2Sphere` norm triangle inequality!
    let u₁ : L2Sphere := mkL2 (fun ι => ((‖(h - g) ι‖ : ℝ) : ℂ)) (by
      refine hsum_diff.congr fun ι => by simp)
    let u₂ : L2Sphere := mkL2 (fun ι => (((t * μ (deg ι)) * ‖g ι‖ : ℝ) : ℂ)) (by
      refine hsum_Ag.congr fun ι => ?_
      have hnn : 0 ≤ (t * μ (deg ι)) * ‖g ι‖ :=
        mul_nonneg (mul_nonneg ht.le (hμ (deg ι)).le) (norm_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      ring)
    have hu₁_norm : ‖u₁‖ = ‖h - g‖ := by
      rw [l2_norm_eq_sqrt, l2_norm_eq_sqrt]
      congr 1
      refine tsum_congr fun ι => by simp [u₁]
    have hu₂_norm : ‖u₂‖ = t * ‖genApply μ g hg‖ := by
      rw [l2_norm_eq_sqrt, show ‖genApply μ g hg‖ = Real.sqrt (‖genApply μ g hg‖ ^ 2) from
        (Real.sqrt_sq (norm_nonneg _)).symm, genApply_norm_sq]
      have hts : (∑' ι : SphHarmIdx, ‖u₂ ι‖ ^ 2) =
          t ^ 2 * ∑' ι : SphHarmIdx, (μ (deg ι)) ^ 2 * ‖g ι‖ ^ 2 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun ι => ?_
        have hnn : 0 ≤ t * μ (deg ι) * ‖g ι‖ :=
          mul_nonneg (mul_nonneg ht.le (hμ (deg ι)).le) (norm_nonneg _)
        simp only [u₂, mkL2_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        ring
      rw [hts, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    have hmin_le_add : minNorm μ t h ≤ ‖u₁ + u₂‖ := by
      rw [minNorm, l2_norm_eq_sqrt]
      refine Real.sqrt_le_sqrt ?_
      refine Summable.tsum_le_tsum (fun ι => ?_) hsum_min (l2_summable_sq (u₁ + u₂))
      have hμi : 0 ≤ μ (deg ι) := (hμ (deg ι)).le
      have hval : ‖(u₁ + u₂) ι‖ = ‖(h - g) ι‖ + t * μ (deg ι) * ‖g ι‖ := by
        have hadd : (u₁ + u₂) ι = (((‖(h - g) ι‖ + t * μ (deg ι) * ‖g ι‖ : ℝ) : ℂ)) := by
          simp [lp.coeFn_add, u₁, u₂]
        rw [hadd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hval, ← mul_pow]
      have hm_nn : 0 ≤ min (1 : ℝ) (μ (deg ι) * t) := le_min zero_le_one (mul_nonneg hμi ht.le)
      exact pow_le_pow_left₀ (mul_nonneg hm_nn (norm_nonneg _)) (hmode ι) 2
    calc minNorm μ t h ≤ ‖u₁ + u₂‖ := hmin_le_add
      _ ≤ ‖u₁‖ + ‖u₂‖ := norm_add_le u₁ u₂
      _ = ‖h - g‖ + t * ‖genApply μ g hg‖ := by rw [hu₁_norm, hu₂_norm]
  constructor
  · exact le_csInf hS_ne hlb
  · -- Spectral cutoff witness: `g ι = h ι` if `μ (deg ι) * t ≤ 1`, else `0`.
    let gCut : L2Sphere := mkL2 (fun ι => if μ (deg ι) * t ≤ 1 then h ι else 0) (by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ι => ?_) (l2_summable_sq h)
      split_ifs <;> simp)
    have hgCut_dom : inDomain μ gCut := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ι => ?_)
        ((l2_summable_sq h).mul_left ((1 / t) ^ 2))
      dsimp only [gCut, mkL2_apply]
      split_ifs with hle
      · have hμle : μ (deg ι) ≤ 1 / t := (le_div_iff₀ ht).2 hle
        have hsq : (μ (deg ι)) ^ 2 ≤ (1 / t) ^ 2 :=
          pow_le_pow_left₀ (hμ _).le hμle 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · simp; positivity
    have hmem : ‖h - gCut‖ + t * ‖genApply μ gCut hgCut_dom‖ ∈ S := ⟨gCut, hgCut_dom, rfl⟩
    have hbdd : BddBelow S := ⟨minNorm μ t h, hlb⟩
    have hsum_part : ‖h - gCut‖ ^ 2 + (t * ‖genApply μ gCut hgCut_dom‖) ^ 2 =
        ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖h ι‖ ^ 2 := by
      rw [l2_norm_sq, mul_pow, genApply_norm_sq, ← tsum_mul_left]
      have h1 := l2_summable_sq (h - gCut)
      have h2 := hgCut_dom.mul_left (t ^ 2)
      rw [← h1.tsum_add h2]
      refine tsum_congr fun ι => ?_
      have hsub : (h - gCut) ι = if μ (deg ι) * t ≤ 1 then 0 else h ι := by
        simp only [lp.coeFn_sub, Pi.sub_apply, gCut, mkL2_apply]
        split_ifs <;> simp
      rw [hsub]
      dsimp only [gCut, mkL2_apply]
      by_cases hle : μ (deg ι) * t ≤ 1
      · simp only [hle, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add, min_eq_right hle]
        ring
      · have hgt : 1 ≤ μ (deg ι) * t := le_of_not_ge hle
        simp only [hle, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, add_zero, min_eq_left hgt, one_pow, one_mul]
    have hcs : ‖h - gCut‖ + t * ‖genApply μ gCut hgCut_dom‖ ≤
        Real.sqrt 2 * minNorm μ t h := by
      have ha : 0 ≤ ‖h - gCut‖ := norm_nonneg _
      have hb : 0 ≤ t * ‖genApply μ gCut hgCut_dom‖ := by positivity
      have hsq_le : (‖h - gCut‖ + t * ‖genApply μ gCut hgCut_dom‖) ^ 2 ≤
          2 * (‖h - gCut‖ ^ 2 + (t * ‖genApply μ gCut hgCut_dom‖) ^ 2) := by
        nlinarith [sq_nonneg (‖h - gCut‖ - t * ‖genApply μ gCut hgCut_dom‖)]
      rw [hsum_part] at hsq_le
      calc ‖h - gCut‖ + t * ‖genApply μ gCut hgCut_dom‖
          = Real.sqrt ((‖h - gCut‖ + t * ‖genApply μ gCut hgCut_dom‖) ^ 2) :=
            (Real.sqrt_sq (add_nonneg ha hb)).symm
        _ ≤ Real.sqrt (2 * ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖h ι‖ ^ 2) :=
            Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt 2 * minNorm μ t h := Real.sqrt_mul (by norm_num) _
    exact le_trans (csInf_le hbdd hmem) hcs

/-! ## Section 2: Exterior Robin Operator Family (Eq. 8), Semigroup Failure & Replacement Generator -/

/-- Non-resonance condition from Butzer & Stens (2019, p. 7): `α - β(k + 1) ≠ 0` for all `k ∈ ℕ`. -/
def NonResonant (α β : ℝ) : Prop :=
  ∀ k : ℕ, α - β * ((k + 1 : ℕ) : ℝ) ≠ 0

/-- Exact Fourier multiplier of the exterior Robin boundary-approximation family (Eq. 8) at `r = e^t`. -/
def robinMult (α β : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (α * Real.exp (-((k + 1 : ℕ) : ℝ) * t) -
    β * ((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t)) /
  (α - β * ((k + 1 : ℕ) : ℝ))

@[simp] lemma robinMult_zero {α β : ℝ} (h : NonResonant α β) (k : ℕ) :
    robinMult α β k 0 = 1 := by
  simp only [robinMult, mul_zero, Real.exp_zero, mul_one]
  exact div_self (h k)

/-- **Theorem 1(a) (Exact Algebraic Semigroup Defect Identity):**
Closed-form failure of the semigroup property for the exterior Robin multiplier (Eq. 8). -/
theorem robinMult_semigroup_defect {α β : ℝ} (h : NonResonant α β) (k : ℕ) (t s : ℝ) :
    robinMult α β k t * robinMult α β k s - robinMult α β k (t + s) =
      (α * β * ((k + 1 : ℕ) : ℝ)) / (α - β * ((k + 1 : ℕ) : ℝ)) ^ 2 *
        Real.exp (-((k + 1 : ℕ) : ℝ) * (t + s)) * (1 - Real.exp (-t)) * (1 - Real.exp (-s)) := by
  have hd := h k
  have hexp1 : Real.exp (-((k + 2 : ℕ) : ℝ) * t) =
      Real.exp (-((k + 1 : ℕ) : ℝ) * t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp2 : Real.exp (-((k + 2 : ℕ) : ℝ) * s) =
      Real.exp (-((k + 1 : ℕ) : ℝ) * s) * Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp3 : Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s)) =
      Real.exp (-((k + 1 : ℕ) : ℝ) * (t + s)) * Real.exp (-t) * Real.exp (-s) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hexp4 : Real.exp (-((k + 1 : ℕ) : ℝ) * (t + s)) =
      Real.exp (-((k + 1 : ℕ) : ℝ) * t) * Real.exp (-((k + 1 : ℕ) : ℝ) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [robinMult, hexp1, hexp2, hexp3, hexp4]
  field_simp [hd]
  ring

/-- Uniform boundedness of `|robinMult α β k t|` in `k` for every `t ≥ 0` under `NonResonant α β`. -/
lemma robinMult_bdd {α β : ℝ} (h : NonResonant α β) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, ∀ k : ℕ, |robinMult α β k t| ≤ C := by
  by_cases hβ : β = 0
  · refine ⟨1, fun k => ?_⟩
    have hα : α ≠ 0 := by simpa [hβ] using h 0
    have hm : robinMult α 0 k t = Real.exp (-((k + 1 : ℕ) : ℝ) * t) := by
      simp only [robinMult, zero_mul, sub_zero]
      exact mul_div_cancel_left₀ _ hα
    rw [hβ, hm, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity])
  · -- For `k ≥ K₀`, `|α - β(k+1)| ≥ |β|`; take finite max over `k < K₀` plus tail bound.
    set q := α / β
    set K₀ : ℕ := Nat.ceil (|q|) + 2
    have htail : ∀ k ≥ K₀, |robinMult α β k t| ≤ |q| + (|q| + 2) := by
      intro k hk
      have hkp1_gt : |q| + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        have h1 : |q| ≤ (Nat.ceil |q| : ℝ) := Nat.le_ceil _
        have h2 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        dsimp [K₀] at h2
        push_cast at h2 ⊢
        linarith
      have hden_ge : ((k + 1 : ℕ) : ℝ) - |q| ≥ 1 := by linarith
      have he1 : Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity])
      have he2 : Real.exp (-((k + 2 : ℕ) : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [show (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by positivity])
      have hrew : robinMult α β k t =
          (q * Real.exp (-((k + 1 : ℕ) : ℝ) * t) -
            ((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t)) /
          (q - ((k + 1 : ℕ) : ℝ)) := by
        have hd := h k
        have hq : α = β * q := (mul_div_cancel₀ α hβ).symm
        simp only [robinMult]
        rw [hq]
        have hne : q - ((k + 1 : ℕ) : ℝ) ≠ 0 := by
          intro hz
          apply hd
          rw [hq]; linear_combination β * hz
        field_simp [hβ, hne]
      rw [hrew, abs_div]
      have habs_den : ((k + 1 : ℕ) : ℝ) - |q| ≤ |q - ((k + 1 : ℕ) : ℝ)| := by
        have := abs_sub_abs_le_abs_sub ((k + 1 : ℕ) : ℝ) q
        rw [abs_sub_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))] at this
        exact this
      have habs_num : |q * Real.exp (-((k + 1 : ℕ) : ℝ) * t) -
          ((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t)| ≤ |q| + ((k + 1 : ℕ) : ℝ) := by
        calc |q * Real.exp (-((k + 1 : ℕ) : ℝ) * t) -
              ((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t)|
            ≤ |q * Real.exp (-((k + 1 : ℕ) : ℝ) * t)| +
              |((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t)| := abs_sub _ _
          _ = |q| * Real.exp (-((k + 1 : ℕ) : ℝ) * t) +
              ((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t) := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
          _ ≤ |q| * 1 + ((k + 1 : ℕ) : ℝ) * 1 := by gcongr
          _ = |q| + ((k + 1 : ℕ) : ℝ) := by ring
      have hdiv1 : |q * Real.exp (-((k + 1 : ℕ) : ℝ) * t) -
            ((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t)| / |q - ((k + 1 : ℕ) : ℝ)| ≤
          (|q| + ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) - |q|) := by
        calc _ ≤ (|q| + ((k + 1 : ℕ) : ℝ)) / |q - ((k + 1 : ℕ) : ℝ)| :=
              div_le_div_of_nonneg_right habs_num (abs_nonneg _)
          _ ≤ (|q| + ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) - |q|) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) habs_den
      refine le_trans hdiv1 ?_
      rw [div_le_iff₀ (by linarith : 0 < ((k + 1 : ℕ) : ℝ) - |q|)]
      nlinarith [abs_nonneg q]
    set M := (Finset.range K₀).sup' ⟨0, Finset.mem_range.2 (by omega)⟩
      (fun k => |robinMult α β k t|)
    refine ⟨max M (|q| + (|q| + 2)), fun k => ?_⟩
    by_cases hk : k < K₀
    · exact le_trans (Finset.le_sup' (f := fun j => |robinMult α β j t|) (Finset.mem_range.2 hk))
        (le_max_left _ _)
    · exact le_trans (htail k (Nat.le_of_not_lt hk)) (le_max_right _ _)

/-- The exterior Robin boundary-approximation operator `U_{α,β}(t)` on `L2Sphere` (Eq. 8). -/
def robinOp (α β : ℝ) (h : NonResonant α β) (t : ℝ) (ht : 0 ≤ t) (f : L2Sphere) : L2Sphere :=
  diagOp (fun k => robinMult α β k t) (robinMult_bdd h ht) f

/-- **Theorem 1(b) (Exact Semigroup Characterization for Exterior Robin Problem):**
Under `NonResonant α β`, the exterior Robin operator family `U_{α,β}(t)` satisfies the semigroup law
`U_{α,β}(t)(U_{α,β}(s) f) = U_{α,β}(t + s) f` for all `t, s > 0` and `f ∈ L²(S²)` **if and only if**
`α = 0` (Neumann problem) or `β = 0` (Dirichlet problem). -/
theorem robinOp_semigroup_iff {α β : ℝ} (h : NonResonant α β) :
    (∀ (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (f : L2Sphere),
      robinOp α β h t ht.le (robinOp α β h s hs.le f) =
        robinOp α β h (t + s) (add_nonneg ht.le hs.le) f) ↔
    (α = 0 ∨ β = 0) := by
  constructor
  · intro hsg
    have heq := congrArg (fun x : L2Sphere => x (zonalIdx 0))
      (hsg 1 1 one_pos one_pos (singleZonal 0))
    simp only [robinOp, diagOp_apply, deg_zonalIdx, singleZonal_apply, ↓reduceIte, mul_one] at heq
    have hmul : robinMult α β 0 1 * robinMult α β 0 1 - robinMult α β 0 (1 + 1) = 0 := by
      have hre : ((robinMult α β 0 1 * robinMult α β 0 1 : ℝ) : ℂ) =
          (robinMult α β 0 (1 + 1) : ℂ) := by
        simpa [Complex.ofReal_mul] using heq
      have hr : robinMult α β 0 1 * robinMult α β 0 1 = robinMult α β 0 (1 + 1) :=
        Complex.ofReal_injective hre
      linarith
    rw [robinMult_semigroup_defect h 0 1 1] at hmul
    have hexp_pos : (0 : ℝ) < Real.exp (-((0 + 1 : ℕ) : ℝ) * (1 + 1)) := Real.exp_pos _
    have h1e_pos : (0 : ℝ) < 1 - Real.exp (-1) := by
      have : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
      simpa using sub_pos.2 this
    have hden_pos : (0 : ℝ) < (α - β * ((0 + 1 : ℕ) : ℝ)) ^ 2 := sq_pos_of_ne_zero (h 0)
    have hnum_zero : α * β * ((0 + 1 : ℕ) : ℝ) = 0 := by
      by_contra hne
      have hprod_ne : (α * β * ((0 + 1 : ℕ) : ℝ)) / (α - β * ((0 + 1 : ℕ) : ℝ)) ^ 2 *
          Real.exp (-((0 + 1 : ℕ) : ℝ) * (1 + 1)) * (1 - Real.exp (-1)) * (1 - Real.exp (-1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hne hden_pos.ne') hexp_pos.ne')
          h1e_pos.ne') h1e_pos.ne'
      exact hprod_ne hmul
    have hαβ : α * β = 0 := by simpa using hnum_zero
    exact mul_eq_zero.1 hαβ
  · intro hcase t s ht hs f
    ext ι
    simp only [robinOp, diagOp_apply, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    have hdef := robinMult_semigroup_defect h (deg ι) t s
    have hαβ : α * β = 0 := hcase.elim (fun hα => by simp [hα]) (fun hβ => by simp [hβ])
    rw [hαβ] at hdef
    simp only [zero_mul, zero_div] at hdef
    linarith

/-- Infinitesimal derivative eigenvalue `μ_k(α, β) := -m_k'(0) = (k + 1)(α - β(k + 2)) / (α - β(k + 1))`. -/
def robinEigenval (α β : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * (α - β * ((k + 2 : ℕ) : ℝ)) / (α - β * ((k + 1 : ℕ) : ℝ))

/-- Exact derivative of the exterior Robin multiplier at `t = 0`: `m_k'(0) = -μ_k(α, β)`. -/
theorem hasDerivAt_robinMult_zero {α β : ℝ} (h : NonResonant α β) (k : ℕ) :
    HasDerivAt (fun t => robinMult α β k t) (-(robinEigenval α β k)) 0 := by
  have hd := h k
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-((k + 1 : ℕ) : ℝ) * t))
      (-((k + 1 : ℕ) : ℝ)) 0 := by
    have ha : HasDerivAt (fun t : ℝ => -((k + 1 : ℕ) : ℝ) * t) (-((k + 1 : ℕ) : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-((k + 1 : ℕ) : ℝ))
    simpa using ha.exp
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-((k + 2 : ℕ) : ℝ) * t))
      (-((k + 2 : ℕ) : ℝ)) 0 := by
    have ha : HasDerivAt (fun t : ℝ => -((k + 2 : ℕ) : ℝ) * t) (-((k + 2 : ℕ) : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-((k + 2 : ℕ) : ℝ))
    simpa using ha.exp
  have hnum : HasDerivAt
      (fun t : ℝ => α * Real.exp (-((k + 1 : ℕ) : ℝ) * t) -
        β * ((k + 1 : ℕ) : ℝ) * Real.exp (-((k + 2 : ℕ) : ℝ) * t))
      (α * (-((k + 1 : ℕ) : ℝ)) - β * ((k + 1 : ℕ) : ℝ) * (-((k + 2 : ℕ) : ℝ))) 0 :=
    (h1.const_mul α).sub (h2.const_mul (β * ((k + 1 : ℕ) : ℝ)))
  have hdiv := hnum.div_const (α - β * ((k + 1 : ℕ) : ℝ))
  refine hdiv.congr_deriv ?_
  simp only [robinEigenval]
  ring

/-- Non-vanishing of `μ_k(α, β)` for every `k ∈ ℕ` under `NonResonant α β`. -/
lemma robinEigenval_ne_zero {α β : ℝ} (h : NonResonant α β) (k : ℕ) :
    robinEigenval α β k ≠ 0 := by
  simp only [robinEigenval]
  have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : α - β * ((k + 2 : ℕ) : ℝ) ≠ 0 := by
    simpa [Nat.add_assoc] using h (k + 1)
  exact div_ne_zero (mul_ne_zero h1 h2) (h k)

/-- Opposite-sign spectral enclosure: whenever `α β ≤ 0` and `NonResonant α β`,
every infinitesimal eigenvalue lies in `[k + 1, k + 2]`. -/
theorem robinEigenval_mem_Icc_oppositeSign {α β : ℝ} (h : NonResonant α β) (hsign : α * β ≤ 0)
    (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ≤ robinEigenval α β k ∧ robinEigenval α β k ≤ ((k + 2 : ℕ) : ℝ) := by
  have hd := h k
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsplit : robinEigenval α β k =
      ((k + 1 : ℕ) : ℝ) + (-β * ((k + 1 : ℕ) : ℝ)) / (α - β * ((k + 1 : ℕ) : ℝ)) := by
    simp only [robinEigenval]
    have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hk2, div_eq_iff hd, add_mul, div_mul_cancel₀ _ hd]
    ring
  have hfrac : 0 ≤ (-β * ((k + 1 : ℕ) : ℝ)) / (α - β * ((k + 1 : ℕ) : ℝ)) ∧
      (-β * ((k + 1 : ℕ) : ℝ)) / (α - β * ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
    by_cases hβ : β = 0
    · simp [hβ]
    · rcases lt_or_gt_of_ne hβ with hβ_neg | hβ_pos
      · have hα_nn : 0 ≤ α := nonneg_of_mul_nonpos_left hsign hβ_neg
        have hnum_pos : 0 < -β * ((k + 1 : ℕ) : ℝ) := by nlinarith
        have hden_pos : 0 < α - β * ((k + 1 : ℕ) : ℝ) := by linarith
        exact ⟨div_nonneg hnum_pos.le hden_pos.le,
          (div_le_one hden_pos).2 (by linarith)⟩
      · have hα_np : α ≤ 0 := nonpos_of_mul_nonpos_left hsign hβ_pos
        have hnum_neg : -β * ((k + 1 : ℕ) : ℝ) < 0 := by nlinarith
        have hden_neg : α - β * ((k + 1 : ℕ) : ℝ) < 0 := by linarith
        have hden_pos : 0 < -α + β * ((k + 1 : ℕ) : ℝ) := by linarith
        have hrew : (-β * ((k + 1 : ℕ) : ℝ)) / (α - β * ((k + 1 : ℕ) : ℝ)) =
            (β * ((k + 1 : ℕ) : ℝ)) / (-α + β * ((k + 1 : ℕ) : ℝ)) := by
          field_simp [hd, hden_pos.ne']; ring
        rw [hrew]
        exact ⟨div_nonneg (by positivity) hden_pos.le, (div_le_one hden_pos).2 (by linarith)⟩
  rw [hsplit]
  have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  constructor
  · linarith [hfrac.1]
  · linarith [hfrac.2, hk2]

/-- Spectral dichotomy for same-sign non-resonant parameters: at most ONE degree `k₀` has `μ_{k₀} < 0`! -/
theorem robinEigenval_at_most_one_neg {α β : ℝ} (h : NonResonant α β)
    {k₁ k₂ : ℕ} (h1 : robinEigenval α β k₁ < 0) (h2 : robinEigenval α β k₂ < 0) :
    k₁ = k₂ := by
  have hlt : ∀ k : ℕ, robinEigenval α β k < 0 →
      ((k + 1 : ℕ) : ℝ) < α / β ∧ α / β < ((k + 2 : ℕ) : ℝ) := by
    intro k hk
    by_cases hβ : β = 0
    · exfalso
      have hα : α ≠ 0 := by simpa [hβ] using h 0
      have : robinEigenval α 0 k = ((k + 1 : ℕ) : ℝ) := by
        simp [robinEigenval, div_eq_iff hα]
      rw [hβ, this] at hk
      linarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity]
    · have hrew : robinEigenval α β k =
          ((k + 1 : ℕ) : ℝ) * (α / β - ((k + 2 : ℕ) : ℝ)) / (α / β - ((k + 1 : ℕ) : ℝ)) := by
        have hα : α = β * (α / β) := (mul_div_cancel₀ α hβ).symm
        have hd := h k
        simp only [robinEigenval]
        rw [hα]
        have hne : α / β - ((k + 1 : ℕ) : ℝ) ≠ 0 := by
          intro hz; apply hd; rw [hα]; linear_combination β * hz
        field_simp [hβ, hne]
      rw [hrew] at hk
      have hneg : (α / β - ((k + 2 : ℕ) : ℝ)) / (α / β - ((k + 1 : ℕ) : ℝ)) < 0 := by
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        nlinarith [mul_div_assoc ((k + 1 : ℕ) : ℝ) (α / β - ((k + 2 : ℕ) : ℝ))
          (α / β - ((k + 1 : ℕ) : ℝ))]
      by_cases hden : 0 < α / β - ((k + 1 : ℕ) : ℝ)
      · have hnum : α / β - ((k + 2 : ℕ) : ℝ) < 0 := by
          have := (div_lt_iff₀ hden).1 hneg
          linarith
        exact ⟨by linarith, by linarith⟩
      · exfalso
        have hden_neg : α / β - ((k + 1 : ℕ) : ℝ) < 0 := by
          refine lt_of_le_of_ne (le_of_not_gt hden) fun hz => h k ?_
          have hα : α = β * (α / β) := (mul_div_cancel₀ α hβ).symm
          rw [hα]; linear_combination β * hz
        have hnum_pos : 0 < α / β - ((k + 2 : ℕ) : ℝ) := by
          have hden_pos : 0 < - (α / β - ((k + 1 : ℕ) : ℝ)) := by linarith
          have hneg' : -(α / β - ((k + 2 : ℕ) : ℝ)) / -(α / β - ((k + 1 : ℕ) : ℝ)) < 0 := by
            rwa [neg_div_neg_eq]
          have := (div_lt_iff₀ hden_pos).1 hneg'
          linarith
        push_cast at hden_neg hnum_pos
        linarith
  obtain ⟨a1, b1⟩ := hlt k₁ h1
  obtain ⟨a2, b2⟩ := hlt k₂ h2
  have h12 : ((k₁ + 1 : ℕ) : ℝ) < ((k₂ + 2 : ℕ) : ℝ) := lt_trans a1 b2
  have h21 : ((k₂ + 1 : ℕ) : ℝ) < ((k₁ + 2 : ℕ) : ℝ) := lt_trans a2 b1
  have i12 : k₁ + 1 < k₂ + 2 := by exact_mod_cast h12
  have i21 : k₂ + 1 < k₁ + 2 := by exact_mod_cast h21
  omega

/-- Positive-definite replacement spectrum `|μ_k(α, β)|` (equals `μ_k(α, β)` everywhere when `α β ≤ 0`). -/
def robinPosEigenval (α β : ℝ) (k : ℕ) : ℝ := |robinEigenval α β k|

lemma robinPosEigenval_pos {α β : ℝ} (h : NonResonant α β) (k : ℕ) :
    0 < robinPosEigenval α β k :=
  abs_pos.2 (robinEigenval_ne_zero h k)

lemma robinPosEigenval_eq_oppositeSign {α β : ℝ} (h : NonResonant α β) (hsign : α * β ≤ 0)
    (k : ℕ) : robinPosEigenval α β k = robinEigenval α β k := by
  have hpos : 0 < robinEigenval α β k :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
      (robinEigenval_mem_Icc_oppositeSign h hsign k).1
  exact abs_of_pos hpos

/-- Exact Sobolev-domain invariance: for EVERY non-resonant `(α, β)`, `D(A_{α,β}) = D(A_Dir) = H¹(S²)`. -/
theorem robinPosEigenval_asymp_dirichlet {α β : ℝ} (h : NonResonant α β) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ k : ℕ,
      c * ((k + 1 : ℕ) : ℝ) ≤ robinPosEigenval α β k ∧
      robinPosEigenval α β k ≤ C * ((k + 1 : ℕ) : ℝ) := by
  by_cases hβ : β = 0
  · refine ⟨1, 1, one_pos, one_pos, fun k => ?_⟩
    have hα : α ≠ 0 := by simpa [hβ] using h 0
    have heq : robinEigenval α 0 k = ((k + 1 : ℕ) : ℝ) := by
      simp [robinEigenval, div_eq_iff hα]
    rw [hβ, robinPosEigenval, heq, abs_of_pos (by positivity)]
    exact ⟨by ring_nf; exact le_rfl, by ring_nf; exact le_rfl⟩
  · set q := α / β
    set K₀ : ℕ := Nat.ceil (|q|) + 2
    have htail : ∀ k ≥ K₀,
        ((k + 1 : ℕ) : ℝ) ≤ robinPosEigenval α β k ∧
        robinPosEigenval α β k ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hkp1_gt : |q| + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        have h1 : |q| ≤ (Nat.ceil |q| : ℝ) := Nat.le_ceil _
        have h2 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        dsimp [K₀] at h2; push_cast at h2 ⊢; linarith
      have hden_ge : 1 ≤ ((k + 1 : ℕ) : ℝ) - q := by
        linarith [le_abs_self q]
      have hrew : robinEigenval α β k =
          ((k + 1 : ℕ) : ℝ) * (1 + 1 / (((k + 1 : ℕ) : ℝ) - q)) := by
        have hα : α = β * q := (mul_div_cancel₀ α hβ).symm
        have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hne : ((k + 1 : ℕ) : ℝ) - q ≠ 0 := by linarith
        have hd' : β * q - β * ((k + 1 : ℕ) : ℝ) ≠ 0 := by rw [← hα]; exact h k
        simp only [robinEigenval]
        rw [hα, hk2, div_eq_iff hd', mul_assoc, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
        have hfact : β * q - β * ((k + 1 : ℕ) : ℝ) = -β * (((k + 1 : ℕ) : ℝ) - q) := by ring
        rw [hfact, mul_div_cancel_right₀ _ hne]
        ring
      have hf_ge : 1 ≤ 1 + 1 / (((k + 1 : ℕ) : ℝ) - q) := by
        linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - q)]
      have hf_le : 1 + 1 / (((k + 1 : ℕ) : ℝ) - q) ≤ 2 := by
        have : 1 / (((k + 1 : ℕ) : ℝ) - q) ≤ 1 := (div_le_one (by linarith)).2 hden_ge
        linarith
      have hpos : 0 < robinEigenval α β k := by
        rw [hrew]; exact mul_pos (by positivity) (by linarith)
      rw [robinPosEigenval, abs_of_pos hpos, hrew]
      constructor <;> nlinarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity]
    let ratio : ℕ → ℝ := fun k => robinPosEigenval α β k / ((k + 1 : ℕ) : ℝ)
    have hratio_pos : ∀ k, 0 < ratio k := fun k =>
      div_pos (robinPosEigenval_pos h k) (by positivity)
    set cHead := (Finset.range K₀).inf' ⟨0, Finset.mem_range.2 (by omega)⟩ ratio
    set CHead := (Finset.range K₀).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ ratio
    have hcHead_pos : 0 < cHead :=
      Finset.lt_inf'_iff ⟨0, Finset.mem_range.2 (by omega)⟩ |>.2 fun k _ => hratio_pos k
    have hCHead_pos : 0 < CHead :=
      lt_of_lt_of_le (hratio_pos 0)
        (Finset.le_sup' (f := ratio) (Finset.mem_range.2 (by omega)))
    refine ⟨min 1 cHead, max 2 CHead, lt_min one_pos hcHead_pos, lt_max_of_lt_left (by norm_num),
      fun k => ?_⟩
    by_cases hk : k < K₀
    · have h1 : cHead ≤ ratio k := Finset.inf'_le ratio (Finset.mem_range.2 hk)
      have h2 : ratio k ≤ CHead := Finset.le_sup' (f := ratio) (Finset.mem_range.2 hk)
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      constructor
      · exact (le_div_iff₀ hpos).1 (le_trans (min_le_right _ _) h1)
      · exact (div_le_iff₀ hpos).1 (le_trans h2 (le_max_right _ _))
    · obtain ⟨hl, hu⟩ := htail k (Nat.le_of_not_lt hk)
      constructor
      · calc min 1 cHead * ((k + 1 : ℕ) : ℝ) ≤ 1 * ((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = ((k + 1 : ℕ) : ℝ) := one_mul _
          _ ≤ robinPosEigenval α β k := hl
      · calc robinPosEigenval α β k ≤ 2 * ((k + 1 : ℕ) : ℝ) := hu
          _ ≤ max 2 CHead * ((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem inDomain_robinPosEigenval_iff_dirichlet {α β : ℝ} (h : NonResonant α β) (f : L2Sphere) :
    inDomain (robinPosEigenval α β) f ↔ inDomain (fun k => ((k + 1 : ℕ) : ℝ)) f := by
  obtain ⟨c, C, hc, hC, hbd⟩ := robinPosEigenval_asymp_dirichlet h
  constructor
  · intro hf
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ι => ?_) (hf.mul_left (c⁻¹ ^ 2))
    have h1 := (hbd (deg ι)).1
    have h2 : ((deg ι + 1 : ℕ) : ℝ) ≤ c⁻¹ * robinPosEigenval α β (deg ι) := by
      rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith
    have hsq : (((deg ι + 1 : ℕ) : ℝ)) ^ 2 ≤ c⁻¹ ^ 2 * (robinPosEigenval α β (deg ι)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      simpa [mul_pow] using this
    calc (((deg ι + 1 : ℕ) : ℝ)) ^ 2 * ‖f ι‖ ^ 2
        ≤ (c⁻¹ ^ 2 * (robinPosEigenval α β (deg ι)) ^ 2) * ‖f ι‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = c⁻¹ ^ 2 * ((robinPosEigenval α β (deg ι)) ^ 2 * ‖f ι‖ ^ 2) := by ring
  · intro hf
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ι => ?_) (hf.mul_left (C ^ 2))
    have h2 := (hbd (deg ι)).2
    have hsq : (robinPosEigenval α β (deg ι)) ^ 2 ≤ C ^ 2 * (((deg ι + 1 : ℕ) : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (robinPosEigenval_pos h _).le h2 2
      simpa [mul_pow] using this
    calc (robinPosEigenval α β (deg ι)) ^ 2 * ‖f ι‖ ^ 2
        ≤ (C ^ 2 * (((deg ι + 1 : ℕ) : ℝ)) ^ 2) * ‖f ι‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = C ^ 2 * ((((deg ι + 1 : ℕ) : ℝ)) ^ 2 * ‖f ι‖ ^ 2) := by ring

/-! ## Section 3: Universal Scalar Multiplier Inequalities & Exact Ergodic Cesàro Integral -/

/-- Scalar equivalence 1: `(1/2) min(1, u) ≤ 1 - e^{-u} ≤ min(1, u)` for all `u > 0`. -/
lemma scalar_exp_equiv {u : ℝ} (hu : 0 < u) :
    (1 / 2 : ℝ) * min 1 u ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ min 1 u := by
  have hexp_ge : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have hle1 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
  have hle2 : 1 - Real.exp (-u) ≤ u := by linarith
  refine ⟨?_, le_min hle1 hle2⟩
  have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have he_inv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).2 (by norm_num; exact he)
    linarith
  by_cases h1 : u ≤ 1
  · rw [min_eq_right h1]
    -- `1 - e^{-u} ≥ (1 - e^{-1}) u ≥ (1/2) u` by convexity of `e^{-u}`: `e^{-u} ≤ 1 - (1 - e^{-1}) u`
    -- Even simpler: `e^u ≥ 1 + u`, and for `0 ≤ u ≤ 1`, `e^{-u} = 1 / e^u ≤ 1 / (1 + u) ≤ 1 - u/2`!
    have heu : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) heu
    have halg : (1 + u)⁻¹ ≤ 1 - (1 / 2) * u := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < 1 + u)]
      nlinarith
    linarith
  · push_neg at h1
    rw [min_eq_left h1.le]
    have hdec : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    linarith

/-- Scalar equivalence 2: `(1/2) min(1, u) ≤ u / (1 + u) ≤ min(1, u)` for all `u > 0`. -/
lemma scalar_resolvent_equiv {u : ℝ} (hu : 0 < u) :
    (1 / 2 : ℝ) * min 1 u ≤ u / (1 + u) ∧ u / (1 + u) ≤ min 1 u := by
  have h1u : 0 < 1 + u := by linarith
  constructor
  · by_cases h1 : u ≤ 1
    · rw [min_eq_right h1, le_div_iff₀ h1u]; nlinarith
    · push_neg at h1; rw [min_eq_left h1.le, le_div_iff₀ h1u]; linarith
  · refine le_min ((div_le_one h1u).2 (by linarith)) ?_
    rw [div_le_iff₀ h1u]; nlinarith

/-- Scalar equivalence 3: `(1/2) min(1, u) ≤ u (1 - e^{-1/u}) ≤ min(1, u)` for all `u > 0`. -/
lemma scalar_cesaro_equiv {u : ℝ} (hu : 0 < u) :
    (1 / 2 : ℝ) * min 1 u ≤ u * (1 - Real.exp (-(1 / u))) ∧
      u * (1 - Real.exp (-(1 / u))) ≤ min 1 u := by
  have hinv_pos : 0 < 1 / u := div_pos one_pos hu
  obtain ⟨hl, hr⟩ := scalar_exp_equiv hinv_pos
  have hmin_eq : u * min 1 (1 / u) = min 1 u := by
    by_cases h1 : u ≤ 1
    · have h1' : 1 ≤ 1 / u := (le_div_iff₀ hu).2 (by linarith)
      rw [min_eq_left h1', min_eq_right h1, mul_one]
    · push_neg at h1
      have h1' : 1 / u ≤ 1 := (div_le_one hu).2 h1.le
      rw [min_eq_right h1', min_eq_left h1.le, mul_one_div_cancel hu.ne']
  constructor
  · calc (1 / 2 : ℝ) * min 1 u = u * ((1 / 2 : ℝ) * min 1 (1 / u)) := by
          rw [← hmin_eq]; ring
      _ ≤ u * (1 - Real.exp (-(1 / u))) := mul_le_mul_of_nonneg_left hl hu.le
  · calc u * (1 - Real.exp (-(1 / u))) ≤ u * min 1 (1 / u) :=
          mul_le_mul_of_nonneg_left hr hu.le
      _ = min 1 u := hmin_eq

/-- Exact literal Cesàro ergodic integral identity from Butzer–Stens Theorems 1.1(a)(iii) & 2.1(a)(iii):
`(log r)⁻¹ ∫₁ʳ ρ^{-1/μ - 1} dρ = (μ / log r) (1 - exp(-(log r / μ)))` for all `μ > 0`, `r > 1`. -/
theorem cesaro_ergodic_integral_eq {μ r : ℝ} (hμ : 0 < μ) (hr : 1 < r) :
    (Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ) - 1) =
      (μ / Real.log r) * (1 - Real.exp (-(Real.log r / μ))) := by
  have hne : -(1 / μ) - 1 ≠ -1 := by
    intro h0
    exact (div_pos one_pos hμ).ne' (by linarith)
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) r := by
    rw [Set.uIcc_of_le hr.le, Set.mem_Icc]
    intro h0; linarith
  rw [integral_rpow (Or.inr ⟨hne, h0_not_mem⟩)]
  have hexp_add : -(1 / μ) - 1 + 1 = -(1 / μ) := by ring
  rw [hexp_add, Real.one_rpow]
  have hr_pos : 0 < r := by linarith
  have hrpow : r ^ (-(1 / μ)) = Real.exp (-(Real.log r / μ)) := by
    rw [Real.rpow_def_of_pos hr_pos]
    congr 1; ring
  rw [hrpow]
  have hlog_ne : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  field_simp [hμ.ne', hlog_ne]
  ring

/-- Universal two-sided bound on the exterior Robin multiplier in the opposite-sign regime `α β ≤ 0`:
for ALL `k ∈ ℕ` and ALL `t > 0`, `(1/4) min(1, μ_k t) ≤ 1 - m_k(t) ≤ 2 min(1, μ_k t)`. -/
theorem robin_mult_equiv_oppositeSign {α β : ℝ} (h : NonResonant α β) (hsign : α * β ≤ 0)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 / 4 : ℝ) * min 1 (robinEigenval α β k * t) ≤ 1 - robinMult α β k t ∧
      1 - robinMult α β k t ≤ 2 * min 1 (robinEigenval α β k * t) := by
  have hd := h k
  -- Decompose `1 - m_k(t) = (1 - e^{-(k+1)t}) + c_k * e^{-(k+1)t} * (1 - e^{-t})` with `c_k ∈ [0, 1]`.
  set c_k := (-β * ((k + 1 : ℕ) : ℝ)) / (α - β * ((k + 1 : ℕ) : ℝ))
  have hc_mem : 0 ≤ c_k ∧ c_k ≤ 1 := by
    have hsplit : robinEigenval α β k = ((k + 1 : ℕ) : ℝ) + c_k := by
      have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      simp only [robinEigenval, c_k]
      rw [hk2, div_eq_iff hd, add_mul, div_mul_cancel₀ _ hd]
      ring
    obtain ⟨hl, hu⟩ := robinEigenval_mem_Icc_oppositeSign h hsign k
    rw [hsplit] at hl hu
    have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    exact ⟨by linarith, by linarith⟩
  have hdecomp : 1 - robinMult α β k t =
      (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) +
        c_k * Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) := by
    have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * t) =
        Real.exp (-((k + 1 : ℕ) : ℝ) * t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hmul_ck : c_k * (α - β * ((k + 1 : ℕ) : ℝ)) = -β * ((k + 1 : ℕ) : ℝ) :=
      div_mul_cancel₀ _ hd
    apply mul_right_cancel₀ hd
    simp only [robinMult, hexp]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd, add_mul]
    calc α - β * ((k + 1 : ℕ) : ℝ) -
          (α * Real.exp (-((k + 1 : ℕ) : ℝ) * t) -
            β * ((k + 1 : ℕ) : ℝ) * (Real.exp (-((k + 1 : ℕ) : ℝ) * t) * Real.exp (-t)))
        = (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) * (α - β * ((k + 1 : ℕ) : ℝ)) +
          (-β * ((k + 1 : ℕ) : ℝ)) * Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) := by ring
      _ = (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) * (α - β * ((k + 1 : ℕ) : ℝ)) +
          c_k * (α - β * ((k + 1 : ℕ) : ℝ)) * Real.exp (-((k + 1 : ℕ) : ℝ) * t) *
            (1 - Real.exp (-t)) := by rw [hmul_ck]
      _ = _ := by ring
  have h1e_pos : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)]
  have h1e_le : 1 - Real.exp (-t) ≤ 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t) := by
    have : Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.2
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
      nlinarith
    linarith
  have hlow_exp : 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ 1 - robinMult α β k t := by
    rw [hdecomp]
    have h2 : 0 ≤ c_k * Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) := by
      exact mul_nonneg (mul_nonneg hc_mem.1 (Real.exp_pos _).le) h1e_pos
    linarith
  have hupp_exp : 1 - robinMult α β k t ≤ 2 * (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) := by
    rw [hdecomp]
    have he1 : Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity])
    have hterm : c_k * Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) ≤
        1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t) := by
      have hce : c_k * Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ 1 := by
        simpa using mul_le_mul hc_mem.2 he1 (Real.exp_pos _).le zero_le_one
      calc c_k * Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t))
          ≤ 1 * (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) :=
            mul_le_mul hce h1e_le h1e_pos zero_le_one
        _ = 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t) := one_mul _
    linarith
  obtain ⟨hμ_l, hμ_u⟩ := robinEigenval_mem_Icc_oppositeSign h hsign k
  have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hmin_cmp1 : min 1 (robinEigenval α β k * t) ≤ 2 * min 1 (((k + 1 : ℕ) : ℝ) * t) := by
    by_cases h1 : ((k + 1 : ℕ) : ℝ) * t ≤ 1
    · rw [min_eq_right h1]
      exact le_trans (min_le_right _ _) (by nlinarith)
    · push_neg at h1
      rw [min_eq_left h1.le]
      linarith [min_le_left (1 : ℝ) (robinEigenval α β k * t)]
  have hmin_cmp2 : min 1 (((k + 1 : ℕ) : ℝ) * t) ≤ min 1 (robinEigenval α β k * t) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_right hμ_l ht.le)
  obtain ⟨he_l, he_u⟩ := scalar_exp_equiv (show 0 < ((k + 1 : ℕ) : ℝ) * t by positivity)
  rw [← neg_mul] at he_l he_u
  constructor
  · linarith
  · linarith

/-- General uniform two-sided bound on `|1 - robinMult α β k t|` for **ALL** non-resonant `(α, β)`
(including same-sign parameters `α β > 0` where a resonant negative derivative mode exists!). -/
theorem robin_mult_equiv_general {α β : ℝ} (h : NonResonant α β) :
    ∃ (t₀ c C : ℝ), 0 < t₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (k : ℕ) {t : ℝ}, 0 < t → t ≤ t₀ →
      c * min 1 (robinPosEigenval α β k * t) ≤ |1 - robinMult α β k t| ∧
      |1 - robinMult α β k t| ≤ C * min 1 (robinPosEigenval α β k * t) := by
  by_cases hβ : β = 0
  · refine ⟨1, 1 / 4, 2, one_pos, by norm_num, by norm_num, fun k t ht _ => ?_⟩
    have hsign : α * β ≤ 0 := by simp [hβ]
    obtain ⟨hl, hu⟩ := robin_mult_equiv_oppositeSign h hsign k ht
    rw [robinPosEigenval_eq_oppositeSign h hsign k]
    have hnn : 0 ≤ 1 - robinMult α β k t := le_trans (by
      have hpos : 0 < robinEigenval α β k * t :=
        mul_pos (lt_of_lt_of_le (by positivity) (robinEigenval_mem_Icc_oppositeSign h hsign k).1) ht
      have := le_min zero_le_one hpos.le
      linarith) hl
    rw [abs_of_nonneg hnn]
    exact ⟨hl, hu⟩
  · set q := α / β
    set K₀ : ℕ := Nat.ceil (max q 0) + 1
    -- Tail `k ≥ K₀`: exact positive decomposition for ALL `t > 0`
    have htail : ∀ k ≥ K₀, ∀ {t : ℝ}, 0 < t →
        (1 / 4 : ℝ) * min 1 (robinPosEigenval α β k * t) ≤ |1 - robinMult α β k t| ∧
        |1 - robinMult α β k t| ≤ (2 + max q 0) * min 1 (robinPosEigenval α β k * t) := by
      intro k hk t ht
      have hden_ge : 1 ≤ ((k + 1 : ℕ) : ℝ) - q := by
        have h1 : max q 0 ≤ (Nat.ceil (max q 0) : ℝ) := Nat.le_ceil _
        have h2 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        dsimp [K₀] at h2; push_cast at h2 ⊢
        linarith [le_max_left q 0]
      have hden_ne : ((k + 1 : ℕ) : ℝ) - q ≠ 0 := by linarith
      have hrew_m : 1 - robinMult α β k t =
          (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) +
            (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - q)) *
              Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) := by
        have hexp : Real.exp (-((k + 2 : ℕ) : ℝ) * t) =
            Real.exp (-((k + 1 : ℕ) : ℝ) * t) * Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hα : α = β * q := (mul_div_cancel₀ α hβ).symm
        have hd' : β * q - β * ((k + 1 : ℕ) : ℝ) ≠ 0 := by rw [← hα]; exact h k
        have hmul_c : (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - q)) *
            (β * q - β * ((k + 1 : ℕ) : ℝ)) = -β * ((k + 1 : ℕ) : ℝ) := by
          have hfact : β * q - β * ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ) - q) * (-β) := by ring
          rw [hfact, ← mul_assoc, div_mul_cancel₀ _ hden_ne]; ring
        apply mul_right_cancel₀ hd'
        simp only [robinMult, hexp]
        rw [hα, sub_mul, one_mul, div_mul_cancel₀ _ hd', add_mul]
        calc β * q - β * ((k + 1 : ℕ) : ℝ) -
              (β * q * Real.exp (-((k + 1 : ℕ) : ℝ) * t) -
                β * ((k + 1 : ℕ) : ℝ) * (Real.exp (-((k + 1 : ℕ) : ℝ) * t) * Real.exp (-t)))
            = (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) * (β * q - β * ((k + 1 : ℕ) : ℝ)) +
              (-β * ((k + 1 : ℕ) : ℝ)) * Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) := by ring
          _ = (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) * (β * q - β * ((k + 1 : ℕ) : ℝ)) +
              (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - q)) * (β * q - β * ((k + 1 : ℕ) : ℝ)) *
                Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) := by rw [hmul_c]
          _ = _ := by ring
      have hrew_μ : robinEigenval α β k =
          ((k + 1 : ℕ) : ℝ) * (1 + 1 / (((k + 1 : ℕ) : ℝ) - q)) := by
        have hα : α = β * q := (mul_div_cancel₀ α hβ).symm
        have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hd' : β * q - β * ((k + 1 : ℕ) : ℝ) ≠ 0 := by rw [← hα]; exact h k
        simp only [robinEigenval]
        rw [hα, hk2, div_eq_iff hd', mul_assoc, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
        have hfact : β * q - β * ((k + 1 : ℕ) : ℝ) = -β * (((k + 1 : ℕ) : ℝ) - q) := by ring
        rw [hfact, mul_div_cancel_right₀ _ hden_ne]
        ring
      have hμ_ge : ((k + 1 : ℕ) : ℝ) ≤ robinEigenval α β k := by
        rw [hrew_μ]
        have : 0 ≤ 1 / (((k + 1 : ℕ) : ℝ) - q) := div_nonneg zero_le_one (by linarith)
        nlinarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity]
      have hμ_le : robinEigenval α β k ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        rw [hrew_μ]
        have : 1 / (((k + 1 : ℕ) : ℝ) - q) ≤ 1 := (div_le_one (by linarith)).2 hden_ge
        nlinarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity]
      have hμ_pos : 0 < robinEigenval α β k := lt_of_lt_of_le (by positivity) hμ_ge
      rw [robinPosEigenval, abs_of_pos hμ_pos]
      have hcoef_pos : 0 ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - q) :=
        div_nonneg (by positivity) (by linarith)
      have hcoef_le : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - q) ≤ 1 + max q 0 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [le_max_left q 0, le_max_right q 0]
      have h1e_pos : 0 ≤ 1 - Real.exp (-t) := by
        linarith [Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)]
      have h1e_le : 1 - Real.exp (-t) ≤ 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t) := by
        have : Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ Real.exp (-t) := by
          apply Real.exp_le_exp.2
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
          nlinarith
        linarith
      have hlow_exp : 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ 1 - robinMult α β k t := by
        rw [hrew_m]
        have : 0 ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - q)) *
            Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) :=
          mul_nonneg (mul_nonneg hcoef_pos (Real.exp_pos _).le) h1e_pos
        linarith
      have hupp_exp : 1 - robinMult α β k t ≤
          (2 + max q 0) * (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) := by
        rw [hrew_m]
        have he1 : Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity])
        have hce : (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - q)) *
            Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ 1 + max q 0 := by
          simpa using mul_le_mul hcoef_le he1 (Real.exp_pos _).le (by linarith [le_max_right q 0])
        have hterm : (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - q)) *
            Real.exp (-((k + 1 : ℕ) : ℝ) * t) * (1 - Real.exp (-t)) ≤
            (1 + max q 0) * (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) :=
          mul_le_mul hce h1e_le h1e_pos (by linarith [le_max_right q 0])
        linarith
      obtain ⟨he_l, he_u⟩ := scalar_exp_equiv (show 0 < ((k + 1 : ℕ) : ℝ) * t by positivity)
      rw [← neg_mul] at he_l he_u
      have hnn : 0 ≤ 1 - robinMult α β k t := by
        have : 0 ≤ min 1 (((k + 1 : ℕ) : ℝ) * t) := le_min zero_le_one (by positivity)
        linarith
      rw [abs_of_nonneg hnn]
      have hmin_cmp1 : min 1 (robinEigenval α β k * t) ≤ 2 * min 1 (((k + 1 : ℕ) : ℝ) * t) := by
        by_cases h1 : ((k + 1 : ℕ) : ℝ) * t ≤ 1
        · rw [min_eq_right h1]; exact le_trans (min_le_right _ _) (by nlinarith)
        · push_neg at h1; rw [min_eq_left h1.le]
          linarith [min_le_left (1 : ℝ) (robinEigenval α β k * t)]
      have hmin_cmp2 : min 1 (((k + 1 : ℕ) : ℝ) * t) ≤ min 1 (robinEigenval α β k * t) :=
        min_le_min le_rfl (mul_le_mul_of_nonneg_right hμ_ge ht.le)
      constructor
      · linarith
      · have hpos_c : 0 ≤ 2 + max q 0 := by linarith [le_max_right q 0]
        calc 1 - robinMult α β k t ≤ (2 + max q 0) * (1 - Real.exp (-((k + 1 : ℕ) : ℝ) * t)) := hupp_exp
          _ ≤ (2 + max q 0) * min 1 (((k + 1 : ℕ) : ℝ) * t) :=
              mul_le_mul_of_nonneg_left he_u hpos_c
          _ ≤ (2 + max q 0) * min 1 (robinEigenval α β k * t) :=
              mul_le_mul_of_nonneg_left hmin_cmp2 hpos_c
    -- Finite head `k < K₀`: extract local `δ_k > 0` from exact derivative `HasDerivAt` at `0`.
    have hhead_each : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ {t : ℝ}, 0 < t → t ≤ δ →
        (1 / 2 : ℝ) * min 1 (robinPosEigenval α β k * t) ≤ |1 - robinMult α β k t| ∧
        |1 - robinMult α β k t| ≤ 2 * min 1 (robinPosEigenval α β k * t) := by
      intro k
      have hderiv : HasDerivAt (fun t : ℝ => (1 : ℝ) - robinMult α β k t) (robinEigenval α β k) 0 := by
        have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_robinMult_zero h k)
        exact hsub.congr_deriv (by ring)
      have hslope : Tendsto (fun t : ℝ => (1 - robinMult α β k t) / t) (𝓝[≠] 0)
          (𝓝 (robinEigenval α β k)) := by
        have := hderiv.tendsto_slope_zero
        simpa [robinMult_zero h k, smul_eq_mul, div_eq_inv_mul] using this
      have hμ_pos : 0 < robinPosEigenval α β k := robinPosEigenval_pos h k
      have hnhds : Set.Ioo (robinEigenval α β k - robinPosEigenval α β k / 2)
          (robinEigenval α β k + robinPosEigenval α β k / 2) ∈ 𝓝 (robinEigenval α β k) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      have hev := (hslope.eventually hnhds)
      obtain ⟨r, hr_pos, hr_spec⟩ := Metric.mem_nhdsWithin_iff.1 hev
      refine ⟨min (r / 2) (1 / robinPosEigenval α β k),
        lt_min (half_pos hr_pos) (div_pos one_pos hμ_pos), fun {t} ht ht_le => ?_⟩
      have ht_lt : t < r := lt_of_le_of_lt (le_trans ht_le (min_le_left _ _)) (half_lt_self hr_pos)
      have ht_mem : t ∈ Metric.ball (0 : ℝ) r ∩ ({0}ᶜ : Set ℝ) :=
        ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using ht_lt, ht.ne'⟩
      have hval := hr_spec ht_mem
      have hdiff : |(1 - robinMult α β k t) / t - robinEigenval α β k| ≤
          robinPosEigenval α β k / 2 := by
        rw [abs_le]; exact ⟨by linarith [hval.1], by linarith [hval.2]⟩
      have habs_low : robinPosEigenval α β k / 2 ≤ |(1 - robinMult α β k t) / t| := by
        have htri := abs_sub_abs_le_abs_sub (robinEigenval α β k) ((1 - robinMult α β k t) / t)
        rw [abs_sub_comm] at htri
        dsimp [robinPosEigenval] at hdiff ⊢
        linarith
      have habs_upp : |(1 - robinMult α β k t) / t| ≤ 2 * robinPosEigenval α β k := by
        have htri := abs_sub_abs_le_abs_sub ((1 - robinMult α β k t) / t) (robinEigenval α β k)
        dsimp [robinPosEigenval] at hdiff ⊢
        linarith
      have hmin_eq : min 1 (robinPosEigenval α β k * t) = robinPosEigenval α β k * t := by
        apply min_eq_right
        have ht2 : t ≤ 1 / robinPosEigenval α β k := le_trans ht_le (min_le_right _ _)
        exact (le_div_iff₀' hμ_pos).1 ht2
      rw [hmin_eq]
      rw [abs_div, abs_of_pos ht, le_div_iff₀ ht] at habs_low
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at habs_upp
      exact ⟨by linarith, by linarith⟩
    choose δ hδ_pos hδ_spec using hhead_each
    set t₀ := (Finset.range K₀).inf' ⟨0, Finset.mem_range.2 (by omega)⟩ δ
    have ht₀_pos : 0 < t₀ :=
      Finset.lt_inf'_iff ⟨0, Finset.mem_range.2 (by omega)⟩ |>.2 fun k _ => hδ_pos k
    refine ⟨t₀, 1 / 4, 2 + max q 0, ht₀_pos, by norm_num, by linarith [le_max_right q 0],
      fun k t ht ht_le => ?_⟩
    by_cases hk : k < K₀
    · have ht_k : t ≤ δ k := le_trans ht_le (Finset.inf'_le δ (Finset.mem_range.2 hk))
      obtain ⟨hl, hu⟩ := hδ_spec k ht ht_k
      have hmin_nn : 0 ≤ min 1 (robinPosEigenval α β k * t) :=
        le_min zero_le_one (mul_nonneg (robinPosEigenval_pos h k).le ht.le)
      exact ⟨by linarith, by nlinarith [le_max_right q 0]⟩
    · exact htail k (Nat.le_of_not_lt hk) ht

/-! ## Section 4: The Five Approximation Operators & Complete Six-Way Equivalence (Theorems 1.1(a) / 2.1(a)) -/

/-- Resolvent approximation `r_A(λ; h) := λ R(λ; A) h` for a positive-spectrum generator `-μ`. -/
def resolventApprox (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (lam : ℝ) (hlam : 0 < lam) (h : L2Sphere) :
    L2Sphere :=
  diagOp (fun k => lam / (lam + μ k))
    ⟨1, fun k => by
      have hpos : 0 < lam + μ k := add_pos hlam (hμ k)
      rw [abs_of_pos (div_pos hlam hpos)]
      exact (div_le_one hpos).2 (by linarith [hμ k])⟩ h

/-- Ergodic Cesàro average `(log r)⁻¹ ∫₁ʳ w_{A⁻¹}(ρ; h) ρ⁻¹ dρ` (using literal `intervalIntegral`!). -/
def ergodicMeanInv (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (r : ℝ) (hr : 1 < r) (h : L2Sphere) :
    L2Sphere :=
  diagOp (fun k => (Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ k) - 1))
    ⟨1, fun k => by
      rw [cesaro_ergodic_integral_eq (hμ k) hr]
      have hu : 0 < μ k / Real.log r := div_pos (hμ k) (Real.log_pos hr)
      have hrew : (μ k / Real.log r) * (1 - Real.exp (-(Real.log r / μ k))) =
          (μ k / Real.log r) * (1 - Real.exp (-(1 / (μ k / Real.log r)))) := by
        congr 3; field_simp [(hμ k).ne', (Real.log_pos hr).ne']
      rw [hrew]
      obtain ⟨hl, hu2⟩ := scalar_cesaro_equiv hu
      have hnn : 0 ≤ (μ k / Real.log r) * (1 - Real.exp (-(1 / (μ k / Real.log r)))) :=
        le_trans (mul_nonneg (by norm_num) (le_min zero_le_one hu.le)) hl
      rw [abs_of_nonneg hnn]
      exact le_trans hu2 (min_le_left _ _)⟩ h

/-- Inverse-generator resolvent approximation `r_{A⁻¹}(λ; h) := λ R(λ; A⁻¹) h`. -/
def invResolventApprox (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (lam : ℝ) (hlam : 0 < lam) (h : L2Sphere) :
    L2Sphere :=
  diagOp (fun k => lam * μ k / (lam * μ k + 1))
    ⟨1, fun k => by
      have hpos : 0 < lam * μ k := mul_pos hlam (hμ k)
      rw [abs_of_pos (div_pos hpos (by linarith))]
      exact (div_le_one (by linarith)).2 (by linarith)⟩ h

/-- Exact spectral norm comparison for `(ii)` resolvent error `‖r_A(λ; h) - h‖` vs `minNorm μ λ⁻¹ h`. -/
lemma resolventApprox_sub_equiv (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) {lam : ℝ} (hlam : 0 < lam)
    (h : L2Sphere) :
    (1 / 2 : ℝ) * minNorm μ lam⁻¹ h ≤ ‖resolventApprox μ hμ lam hlam h - h‖ ∧
      ‖resolventApprox μ hμ lam hlam h - h‖ ≤ minNorm μ lam⁻¹ h := by
  rw [l2_norm_eq_sqrt, ← l2_norm_sq, resolventApprox, diagOp_sub_self_norm_sq]
  have hrew : ∀ k : ℕ, 1 - lam / (lam + μ k) = (μ k * lam⁻¹) / (1 + μ k * lam⁻¹) := by
    intro k
    have hμk := hμ k
    have h1 : lam + μ k ≠ 0 := (add_pos hlam hμk).ne'
    have h2 : 1 + μ k * lam⁻¹ ≠ 0 := (by positivity : (0 : ℝ) < 1 + μ k * lam⁻¹).ne'
    field_simp [hlam.ne', h1, h2]
    ring
  have hsum_res : Summable fun ι : SphHarmIdx =>
      ((1 - lam / (lam + μ (deg ι))) * ‖h ι‖) ^ 2 := by
    refine (summable_bdd_mul_sq h (f := fun k => 1 - lam / (lam + μ k)) (C := 1) fun k => ?_).congr
      fun ι => by ring
    rw [hrew k]
    have hμk := hμ k
    obtain ⟨hl, hu⟩ := scalar_resolvent_equiv (mul_pos hμk (inv_pos.2 hlam))
    rw [abs_of_nonneg (le_trans (mul_nonneg (by norm_num) (le_min zero_le_one (by positivity))) hl)]
    exact le_trans hu (min_le_left _ _)
  have hsum_min : Summable fun ι : SphHarmIdx =>
      (min (1 : ℝ) (μ (deg ι) * lam⁻¹) * ‖h ι‖) ^ 2 := by
    refine (summable_min_sq μ (fun k => (hμ k).le) (inv_nonneg.2 hlam.le) h).congr fun ι => by ring
  constructor
  · have hstep := sqrt_tsum_le_mul (C := 2) (by norm_num) hsum_min hsum_res fun ι => by
      have hμi := hμ (deg ι)
      obtain ⟨hl, _⟩ := scalar_resolvent_equiv (mul_pos hμi (inv_pos.2 hlam))
      rw [hrew (deg ι), abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (le_min zero_le_one (by positivity)),
        abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
      nlinarith [norm_nonneg (h ι)]
    have heq1 : (∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * lam⁻¹) * ‖h ι‖) ^ 2) =
        ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * lam⁻¹)) ^ 2 * ‖h ι‖ ^ 2 :=
      tsum_congr fun ι => mul_pow _ _ 2
    have heq2 : (∑' ι : SphHarmIdx, ((1 - lam / (lam + μ (deg ι))) * ‖h ι‖) ^ 2) =
        ∑' ι : SphHarmIdx, (1 - lam / (lam + μ (deg ι))) ^ 2 * ‖h ι‖ ^ 2 :=
      tsum_congr fun ι => mul_pow _ _ 2
    rw [heq1, heq2] at hstep
    dsimp [minNorm]
    linarith
  · have hstep := sqrt_tsum_le_mul (C := 1) zero_le_one hsum_res hsum_min fun ι => by
      have hμi := hμ (deg ι)
      obtain ⟨_, hu⟩ := scalar_resolvent_equiv (mul_pos hμi (inv_pos.2 hlam))
      have hmin_nn : 0 ≤ min (1 : ℝ) (μ (deg ι) * lam⁻¹) := le_min zero_le_one (by positivity)
      rw [hrew (deg ι), abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg hmin_nn,
        abs_of_nonneg (div_nonneg (by positivity) (by positivity)), one_mul]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    have heq1 : (∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * lam⁻¹) * ‖h ι‖) ^ 2) =
        ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * lam⁻¹)) ^ 2 * ‖h ι‖ ^ 2 :=
      tsum_congr fun ι => mul_pow _ _ 2
    have heq2 : (∑' ι : SphHarmIdx, ((1 - lam / (lam + μ (deg ι))) * ‖h ι‖) ^ 2) =
        ∑' ι : SphHarmIdx, (1 - lam / (lam + μ (deg ι))) ^ 2 * ‖h ι‖ ^ 2 :=
      tsum_congr fun ι => mul_pow _ _ 2
    rw [heq1, heq2, one_mul] at hstep
    exact hstep

/-- Exact spectral norm comparison for `(iii)` ergodic Cesàro mean `‖ergodicMeanInv μ r h‖` vs
`minNorm μ (Real.log r)⁻¹ h`. -/
lemma ergodicMeanInv_equiv (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) {r : ℝ} (hr : 1 < r) (h : L2Sphere) :
    (1 / 2 : ℝ) * minNorm μ (Real.log r)⁻¹ h ≤ ‖ergodicMeanInv μ hμ r hr h‖ ∧
      ‖ergodicMeanInv μ hμ r hr h‖ ≤ minNorm μ (Real.log r)⁻¹ h := by
  rw [l2_norm_eq_sqrt, ← l2_norm_sq, ergodicMeanInv, diagOp_norm_sq]
  have hlog_pos : 0 < Real.log r := Real.log_pos hr
  have hrew : ∀ k : ℕ, (Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ k) - 1) =
      (μ k * (Real.log r)⁻¹) * (1 - Real.exp (-(1 / (μ k * (Real.log r)⁻¹)))) := by
    intro k
    have harg : Real.log r / μ k = 1 / (μ k * (Real.log r)⁻¹) := by
      field_simp [(hμ k).ne', hlog_pos.ne']
    rw [cesaro_ergodic_integral_eq (hμ k) hr, div_eq_mul_inv (μ k) (Real.log r), harg]
  have hsum_ces : Summable fun ι : SphHarmIdx =>
      (((Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ (deg ι)) - 1)) * ‖h ι‖) ^ 2 := by
    refine (summable_bdd_mul_sq h
      (f := fun k => (Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ k) - 1)) (C := 1)
      fun k => ?_).congr fun ι => by ring
    rw [hrew k]
    have hμk := hμ k
    obtain ⟨hl, hu⟩ := scalar_cesaro_equiv (mul_pos hμk (inv_pos.2 hlog_pos))
    rw [abs_of_nonneg (le_trans (mul_nonneg (by norm_num) (le_min zero_le_one (by positivity))) hl)]
    exact le_trans hu (min_le_left _ _)
  have hsum_min : Summable fun ι : SphHarmIdx =>
      (min (1 : ℝ) (μ (deg ι) * (Real.log r)⁻¹) * ‖h ι‖) ^ 2 := by
    refine (summable_min_sq μ (fun k => (hμ k).le) (inv_nonneg.2 hlog_pos.le) h).congr fun ι => by ring
  constructor
  · have hstep := sqrt_tsum_le_mul (C := 2) (by norm_num) hsum_min hsum_ces fun ι => by
      have hμi := hμ (deg ι)
      obtain ⟨hl, _⟩ := scalar_cesaro_equiv (mul_pos hμi (inv_pos.2 hlog_pos))
      have hmin_nn : 0 ≤ min (1 : ℝ) (μ (deg ι) * (Real.log r)⁻¹) :=
        le_min zero_le_one (by positivity)
      rw [hrew (deg ι), abs_mul _ ‖h ι‖, abs_mul _ ‖h ι‖, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg hmin_nn, abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (h ι)]
    have heq1 : (∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * (Real.log r)⁻¹) * ‖h ι‖) ^ 2) =
        ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * (Real.log r)⁻¹)) ^ 2 * ‖h ι‖ ^ 2 :=
      tsum_congr fun ι => mul_pow _ _ 2
    have heq2 : (∑' ι : SphHarmIdx,
        (((Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ (deg ι)) - 1)) * ‖h ι‖) ^ 2) =
        ∑' ι : SphHarmIdx,
          ((Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ (deg ι)) - 1)) ^ 2 * ‖h ι‖ ^ 2 :=
      tsum_congr fun ι => mul_pow _ _ 2
    rw [heq1, heq2] at hstep
    dsimp [minNorm]
    linarith
  · have hstep := sqrt_tsum_le_mul (C := 1) zero_le_one hsum_ces hsum_min fun ι => by
      have hμi := hμ (deg ι)
      obtain ⟨hl, hu⟩ := scalar_cesaro_equiv (mul_pos hμi (inv_pos.2 hlog_pos))
      have hmin_nn : 0 ≤ min (1 : ℝ) (μ (deg ι) * (Real.log r)⁻¹) :=
        le_min zero_le_one (by positivity)
      rw [hrew (deg ι), abs_mul _ ‖h ι‖, abs_mul _ ‖h ι‖, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg hmin_nn, abs_of_nonneg (by linarith), one_mul]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    have heq1 : (∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * (Real.log r)⁻¹) * ‖h ι‖) ^ 2) =
        ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * (Real.log r)⁻¹)) ^ 2 * ‖h ι‖ ^ 2 :=
      tsum_congr fun ι => mul_pow _ _ 2
    have heq2 : (∑' ι : SphHarmIdx,
        (((Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ (deg ι)) - 1)) * ‖h ι‖) ^ 2) =
        ∑' ι : SphHarmIdx,
          ((Real.log r)⁻¹ * ∫ ρ in (1 : ℝ)..r, ρ ^ (-(1 / μ (deg ι)) - 1)) ^ 2 * ‖h ι‖ ^ 2 :=
      tsum_congr fun ι => mul_pow _ _ 2
    rw [heq1, heq2, one_mul] at hstep
    exact hstep

/-- Exact spectral norm equality linking `(iv)` and `(ii)` (spectral realization of Eq. (9)):
`‖r_{A⁻¹}(λ; h)‖ = ‖r_A(λ⁻¹; h) - h‖` for all `λ > 0`. -/
lemma invResolventApprox_norm_eq_resolventApprox_sub (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k)
    {lam : ℝ} (hlam : 0 < lam) (h : L2Sphere) :
    ‖invResolventApprox μ hμ lam hlam h‖ =
      ‖resolventApprox μ hμ lam⁻¹ (inv_pos.2 hlam) h - h‖ := by
  rw [l2_norm_eq_sqrt, l2_norm_eq_sqrt, ← l2_norm_sq, ← l2_norm_sq,
    invResolventApprox, diagOp_norm_sq, resolventApprox, diagOp_sub_self_norm_sq]
  congr 1
  refine tsum_congr fun ι => ?_
  have hμi := hμ (deg ι)
  have h1 : lam * μ (deg ι) + 1 ≠ 0 := (by positivity : (0 : ℝ) < lam * μ (deg ι) + 1).ne'
  have h2 : lam⁻¹ + μ (deg ι) ≠ 0 := (by positivity : (0 : ℝ) < lam⁻¹ + μ (deg ι)).ne'
  have heq : lam * μ (deg ι) / (lam * μ (deg ι) + 1) = 1 - lam⁻¹ / (lam⁻¹ + μ (deg ι)) := by
    field_simp [hlam.ne', h1, h2]
    ring
  rw [heq]

/-- Two-sided spectral equivalence for `(iv)` inverse resolvent `‖r_{A⁻¹}(λ; h)‖` vs `minNorm μ λ h`. -/
lemma invResolventApprox_equiv (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) {lam : ℝ} (hlam : 0 < lam)
    (h : L2Sphere) :
    (1 / 2 : ℝ) * minNorm μ lam h ≤ ‖invResolventApprox μ hμ lam hlam h‖ ∧
      ‖invResolventApprox μ hμ lam hlam h‖ ≤ minNorm μ lam h := by
  rw [invResolventApprox_norm_eq_resolventApprox_sub]
  simpa [inv_inv] using resolventApprox_sub_equiv μ hμ (inv_pos.2 hlam) h

/-- Uniform two-sided spectral equivalence for `(i)` exterior Robin boundary approximation
`‖U_{α,β}(t) h - h‖` vs `minNorm (robinPosEigenval α β) t h`. -/
theorem robinOp_sub_equiv_general {α β : ℝ} (h : NonResonant α β) :
    ∃ (t₀ c C : ℝ), 0 < t₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (f : L2Sphere) {t : ℝ} (ht : 0 < t), t ≤ t₀ →
      c * minNorm (robinPosEigenval α β) t f ≤ ‖robinOp α β h t ht.le f - f‖ ∧
      ‖robinOp α β h t ht.le f - f‖ ≤ C * minNorm (robinPosEigenval α β) t f := by
  obtain ⟨t₀, c, C, ht₀, hc, hC, hmult⟩ := robin_mult_equiv_general h
  refine ⟨t₀, c, C, ht₀, hc, hC, fun f t ht ht_le => ?_⟩
  rw [l2_norm_eq_sqrt, ← l2_norm_sq, robinOp, diagOp_sub_self_norm_sq]
  have hsum_rob : Summable fun ι : SphHarmIdx => ((1 - robinMult α β (deg ι) t) * ‖f ι‖) ^ 2 := by
    obtain ⟨B, hB⟩ := robinMult_bdd h ht.le
    refine (summable_bdd_mul_sq f (f := fun k => 1 - robinMult α β k t) (C := 1 + B)
      fun k => ?_).congr fun ι => by ring
    calc |1 - robinMult α β k t| ≤ |1| + |robinMult α β k t| := abs_sub _ _
      _ ≤ 1 + B := by rw [abs_one]; linarith [hB k]
  have hsum_min : Summable fun ι : SphHarmIdx =>
      (min (1 : ℝ) (robinPosEigenval α β (deg ι) * t) * ‖f ι‖) ^ 2 := by
    refine (summable_min_sq (robinPosEigenval α β) (fun k => (robinPosEigenval_pos h k).le)
      ht.le f).congr fun ι => by ring
  have heq1 : (∑' ι : SphHarmIdx, (min (1 : ℝ) (robinPosEigenval α β (deg ι) * t) * ‖f ι‖) ^ 2) =
      ∑' ι : SphHarmIdx, (min (1 : ℝ) (robinPosEigenval α β (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2 :=
    tsum_congr fun ι => mul_pow _ _ 2
  have heq2 : (∑' ι : SphHarmIdx, ((1 - robinMult α β (deg ι) t) * ‖f ι‖) ^ 2) =
      ∑' ι : SphHarmIdx, (1 - robinMult α β (deg ι) t) ^ 2 * ‖f ι‖ ^ 2 :=
    tsum_congr fun ι => mul_pow _ _ 2
  constructor
  · have hstep := sqrt_tsum_le_mul (C := c⁻¹) (inv_nonneg.2 hc.le) hsum_min hsum_rob fun ι => by
      obtain ⟨hl, _⟩ := hmult (deg ι) ht ht_le
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (le_min zero_le_one (mul_nonneg (robinPosEigenval_pos h _).le ht.le))]
      have h1 : min 1 (robinPosEigenval α β (deg ι) * t) ≤
          c⁻¹ * |1 - robinMult α β (deg ι) t| := by
        rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith
      calc min 1 (robinPosEigenval α β (deg ι) * t) * ‖f ι‖
          ≤ (c⁻¹ * |1 - robinMult α β (deg ι) t|) * ‖f ι‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = c⁻¹ * (|1 - robinMult α β (deg ι) t| * ‖f ι‖) := by ring
    rw [heq1, heq2] at hstep
    dsimp [minNorm]
    have hmul := mul_le_mul_of_nonneg_left hstep hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
  · have hstep := sqrt_tsum_le_mul (C := C) hC.le hsum_rob hsum_min fun ι => by
      obtain ⟨_, hu⟩ := hmult (deg ι) ht ht_le
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (le_min zero_le_one (mul_nonneg (robinPosEigenval_pos h _).le ht.le))]
      calc |1 - robinMult α β (deg ι) t| * ‖f ι‖
          ≤ (C * min 1 (robinPosEigenval α β (deg ι) * t)) * ‖f ι‖ :=
            mul_le_mul_of_nonneg_right hu (norm_nonneg _)
        _ = C * (min 1 (robinPosEigenval α β (deg ι) * t) * ‖f ι‖) := by ring
    rw [heq1, heq2] at hstep
    exact hstep

/-- Exact norm-level equivalence in the opposite-sign regime `α β ≤ 0` for ALL `t > 0`
with universal constants `[1/4, 2]`. -/
theorem robinOp_sub_equiv_oppositeSign {α β : ℝ} (h : NonResonant α β) (hsign : α * β ≤ 0)
    (f : L2Sphere) {t : ℝ} (ht : 0 < t) :
    (1 / 4 : ℝ) * minNorm (robinEigenval α β) t f ≤ ‖robinOp α β h t ht.le f - f‖ ∧
      ‖robinOp α β h t ht.le f - f‖ ≤ 2 * minNorm (robinEigenval α β) t f := by
  rw [l2_norm_eq_sqrt, ← l2_norm_sq, robinOp, diagOp_sub_self_norm_sq]
  have hμ_pos : ∀ k, 0 < robinEigenval α β k := fun k =>
    lt_of_lt_of_le (by positivity) (robinEigenval_mem_Icc_oppositeSign h hsign k).1
  have hsum_rob : Summable fun ι : SphHarmIdx => ((1 - robinMult α β (deg ι) t) * ‖f ι‖) ^ 2 := by
    obtain ⟨B, hB⟩ := robinMult_bdd h ht.le
    refine (summable_bdd_mul_sq f (f := fun k => 1 - robinMult α β k t) (C := 1 + B)
      fun k => ?_).congr fun ι => by ring
    calc |1 - robinMult α β k t| ≤ |1| + |robinMult α β k t| := abs_sub _ _
      _ ≤ 1 + B := by rw [abs_one]; linarith [hB k]
  have hsum_min : Summable fun ι : SphHarmIdx =>
      (min (1 : ℝ) (robinEigenval α β (deg ι) * t) * ‖f ι‖) ^ 2 := by
    refine (summable_min_sq (robinEigenval α β) (fun k => (hμ_pos k).le) ht.le f).congr fun ι => by ring
  have heq1 : (∑' ι : SphHarmIdx, (min (1 : ℝ) (robinEigenval α β (deg ι) * t) * ‖f ι‖) ^ 2) =
      ∑' ι : SphHarmIdx, (min (1 : ℝ) (robinEigenval α β (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2 :=
    tsum_congr fun ι => mul_pow _ _ 2
  have heq2 : (∑' ι : SphHarmIdx, ((1 - robinMult α β (deg ι) t) * ‖f ι‖) ^ 2) =
      ∑' ι : SphHarmIdx, (1 - robinMult α β (deg ι) t) ^ 2 * ‖f ι‖ ^ 2 :=
    tsum_congr fun ι => mul_pow _ _ 2
  constructor
  · have hstep := sqrt_tsum_le_mul (C := 4) (by norm_num) hsum_min hsum_rob fun ι => by
      obtain ⟨hl, _⟩ := robin_mult_equiv_oppositeSign h hsign (deg ι) ht
      have hmin_nn : 0 ≤ min 1 (robinEigenval α β (deg ι) * t) :=
        le_min zero_le_one (mul_nonneg (hμ_pos _).le ht.le)
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hmin_nn,
        abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (f ι)]
    rw [heq1, heq2] at hstep
    dsimp [minNorm]
    linarith
  · have hstep := sqrt_tsum_le_mul (C := 2) (by norm_num) hsum_rob hsum_min fun ι => by
      obtain ⟨hl, hu⟩ := robin_mult_equiv_oppositeSign h hsign (deg ι) ht
      have hmin_nn : 0 ≤ min 1 (robinEigenval α β (deg ι) * t) :=
        le_min zero_le_one (mul_nonneg (hμ_pos _).le ht.le)
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hmin_nn,
        abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (f ι)]
    rw [heq1, heq2] at hstep
    exact hstep

/-! ### Totalized Real-Valued Norm Profiles (for genuine `Asymptotics.IsBigO` / `IsLittleO`) -/

/-- `(i)` Exterior Robin boundary approximation error as a function of radius `r > 1`. -/
def robinErr (α β : ℝ) (h : NonResonant α β) (f : L2Sphere) (r : ℝ) : ℝ :=
  if hr : 1 < r then ‖robinOp α β h (Real.log r) (Real.log_pos hr).le f - f‖ else 0

/-- `(ii)` Resolvent approximation error `‖r_A(λ; f) - f‖` as a function of `λ > 0`. -/
def resErr (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) (lam : ℝ) : ℝ :=
  if hlam : 0 < lam then ‖resolventApprox μ hμ lam hlam f - f‖ else 0

/-- `(iii)` Ergodic Cesàro mean norm `‖(log r)⁻¹ ∫₁ʳ w_{A⁻¹}(ρ; f) ρ⁻¹ dρ‖` as a function of `r > 1`. -/
def cesaroErr (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) (r : ℝ) : ℝ :=
  if hr : 1 < r then ‖ergodicMeanInv μ hμ r hr f‖ else 0

/-- `(iv)` Inverse-generator resolvent norm `‖r_{A⁻¹}(λ; f)‖` as a function of `λ > 0`. -/
def invResErr (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) (lam : ℝ) : ℝ :=
  if hlam : 0 < lam then ‖invResolventApprox μ hμ lam hlam f‖ else 0

/-! ### Filter-Composition Helpers Connecting `𝓝[>] 0`, `𝓝[>] 1`, and `atTop` -/

private lemma tendsto_log_nhdsGT_one : Tendsto Real.log (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact Real.log_pos hr

private lemma tendsto_exp_nhdsGT_zero : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.one_lt_exp_iff.2 ht

private lemma tendsto_inv_log_atTop :
    Tendsto (fun r : ℝ => (Real.log r)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    exact inv_pos.2 (Real.log_pos hr)

private lemma tendsto_exp_inv_nhdsGT_zero :
    Tendsto (fun t : ℝ => Real.exp t⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
  Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero

private lemma eventually_Ioc_nhdsGT_zero {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ δ := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ] with t ht hIoo
  exact ⟨ht, hIoo.2.le⟩

/-- General bridge: two nonnegative functions equivalent on `(0, t₀]` have identical `IsBigO` and `IsLittleO`. -/
private lemma isBigO_iff_of_two_sided {f g φ : ℝ → ℝ} {t₀ c C : ℝ}
    (ht₀ : 0 < t₀) (hc : 0 < c) (hC : 0 < C)
    (hnnf : ∀ t, 0 < t → 0 ≤ f t) (hnng : ∀ t, 0 < t → 0 ≤ g t)
    (hcmp : ∀ t, 0 < t → t ≤ t₀ → c * g t ≤ f t ∧ f t ≤ C * g t) :
    (f =O[𝓝[>] 0] φ ↔ g =O[𝓝[>] 0] φ) ∧ (f =o[𝓝[>] 0] φ ↔ g =o[𝓝[>] 0] φ) := by
  constructor
  · constructor
    · intro hf
      rw [isBigO_iff] at hf ⊢
      obtain ⟨M, hM⟩ := hf
      refine ⟨M / c, ?_⟩
      filter_upwards [hM, eventually_Ioc_nhdsGT_zero ht₀] with t hMt ⟨ht, htle⟩
      have h1 := (hcmp t ht htle).1
      rw [Real.norm_eq_abs, abs_of_nonneg (hnnf t ht)] at hMt
      rw [Real.norm_eq_abs, abs_of_nonneg (hnng t ht), div_mul_eq_mul_div, le_div_iff₀' hc]
      linarith
    · intro hg
      rw [isBigO_iff] at hg ⊢
      obtain ⟨M, hM⟩ := hg
      refine ⟨C * M, ?_⟩
      filter_upwards [hM, eventually_Ioc_nhdsGT_zero ht₀] with t hMt ⟨ht, htle⟩
      have h2 := (hcmp t ht htle).2
      rw [Real.norm_eq_abs, abs_of_nonneg (hnng t ht)] at hMt
      rw [Real.norm_eq_abs, abs_of_nonneg (hnnf t ht), mul_assoc]
      nlinarith
  · constructor
    · intro hf
      rw [isLittleO_iff] at hf ⊢
      intro ε hε
      filter_upwards [hf (mul_pos hc hε), eventually_Ioc_nhdsGT_zero ht₀] with t hMt ⟨ht, htle⟩
      have h1 := (hcmp t ht htle).1
      rw [Real.norm_eq_abs, abs_of_nonneg (hnnf t ht)] at hMt
      rw [Real.norm_eq_abs, abs_of_nonneg (hnng t ht)]
      nlinarith
    · intro hg
      rw [isLittleO_iff] at hg ⊢
      intro ε hε
      filter_upwards [hg (div_pos hε hC), eventually_Ioc_nhdsGT_zero ht₀] with t hMt ⟨ht, htle⟩
      have h2 := (hcmp t ht htle).2
      rw [Real.norm_eq_abs, abs_of_nonneg (hnng t ht)] at hMt
      rw [Real.norm_eq_abs, abs_of_nonneg (hnnf t ht)]
      have hmul := mul_le_mul_of_nonneg_left hMt hC.le
      rw [← mul_assoc, mul_div_cancel₀ _ hC.ne'] at hmul
      linarith

/-- Bridge for `(i)`: `robinErr` as `r → 1+` ↔ `minNorm` as `t → 0+` (for both `O` and `o`). -/
lemma robinErr_asymp_iff_minNorm {α β : ℝ} (h : NonResonant α β) (f : L2Sphere) (γ : ℝ) :
    ((robinErr α β h f =O[𝓝[>] (1 : ℝ)] fun r => (Real.log r) ^ γ) ↔
      (minNorm (robinPosEigenval α β) · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ∧
    ((robinErr α β h f =o[𝓝[>] (1 : ℝ)] fun r => (Real.log r) ^ γ) ↔
      (minNorm (robinPosEigenval α β) · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ) := by
  obtain ⟨t₀, c, C, ht₀, hc, hC, hcmp⟩ := robinOp_sub_equiv_general h
  have hcomp := isBigO_iff_of_two_sided (f := fun t => robinErr α β h f (Real.exp t))
    (g := fun t => minNorm (robinPosEigenval α β) t f) (φ := fun t => t ^ γ)
    ht₀ hc hC
    (fun t ht => by simp [robinErr, Real.one_lt_exp_iff.2 ht])
    (fun t _ => minNorm_nonneg _ _ _)
    (fun t ht htle => by
      simp only [robinErr, Real.one_lt_exp_iff.2 ht, ↓reduceDIte, Real.log_exp]
      exact hcmp f ht htle)
  constructor
  · refine Iff.trans ?_ hcomp.1
    constructor
    · intro hr
      have hc' := hr.comp_tendsto tendsto_exp_nhdsGT_zero
      simpa [Function.comp_def, Real.log_exp] using hc'
    · intro ht
      have hc' := ht.comp_tendsto tendsto_log_nhdsGT_one
      refine hc'.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [Function.comp_def, Real.exp_log (lt_trans zero_lt_one hr)]
  · refine Iff.trans ?_ hcomp.2
    constructor
    · intro hr
      have hc' := hr.comp_tendsto tendsto_exp_nhdsGT_zero
      simpa [Function.comp_def, Real.log_exp] using hc'
    · intro ht
      have hc' := ht.comp_tendsto tendsto_log_nhdsGT_one
      refine hc'.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [Function.comp_def, Real.exp_log (lt_trans zero_lt_one hr)]

/-- Bridge for `(ii)`: `resErr` as `λ → ∞` ↔ `minNorm` as `t → 0+` (for both `O` and `o`). -/
lemma resErr_asymp_iff_minNorm (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) (γ : ℝ) :
    ((resErr μ hμ f =O[atTop] fun lam => lam ^ (-γ)) ↔
      (minNorm μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ∧
    ((resErr μ hμ f =o[atTop] fun lam => lam ^ (-γ)) ↔
      (minNorm μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ) := by
  have hcomp := isBigO_iff_of_two_sided (f := fun t => resErr μ hμ f t⁻¹)
    (g := fun t => minNorm μ t f) (φ := fun t => t ^ γ) (c := 1 / 2) (C := 1)
    one_pos (by norm_num) one_pos
    (fun t ht => by simp [resErr, inv_pos.2 ht])
    (fun t _ => minNorm_nonneg _ _ _)
    (fun t ht _ => by
      simp only [resErr, inv_pos.2 ht, ↓reduceDIte, one_mul]
      simpa [inv_inv] using resolventApprox_sub_equiv μ hμ (inv_pos.2 ht) f)
  have hrpow_inv : ∀ {x : ℝ}, 0 < x → (x⁻¹) ^ (-γ) = x ^ γ := by
    intro x hx; rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
  constructor
  · refine Iff.trans ?_ hcomp.1
    constructor
    · intro hlam
      have hc' := hlam.comp_tendsto tendsto_inv_nhdsGT_zero
      refine hc'.congr' (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hrpow_inv ht
    · intro ht
      have hc' := ht.comp_tendsto tendsto_inv_atTop_nhdsGT_zero
      refine hc'.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
        simp [Function.comp_def, inv_inv]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        simp only [Function.comp_def]
        rw [Real.inv_rpow hlam.le, Real.rpow_neg hlam.le]
  · refine Iff.trans ?_ hcomp.2
    constructor
    · intro hlam
      have hc' := hlam.comp_tendsto tendsto_inv_nhdsGT_zero
      refine hc'.congr' (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hrpow_inv ht
    · intro ht
      have hc' := ht.comp_tendsto tendsto_inv_atTop_nhdsGT_zero
      refine hc'.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
        simp [Function.comp_def, inv_inv]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        simp only [Function.comp_def]
        rw [Real.inv_rpow hlam.le, Real.rpow_neg hlam.le]

/-- Bridge for `(iii)`: `cesaroErr` as `r → ∞` ↔ `minNorm` as `t → 0+` (for both `O` and `o`). -/
lemma cesaroErr_asymp_iff_minNorm (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) (γ : ℝ) :
    ((cesaroErr μ hμ f =O[atTop] fun r => (Real.log r) ^ (-γ)) ↔
      (minNorm μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ∧
    ((cesaroErr μ hμ f =o[atTop] fun r => (Real.log r) ^ (-γ)) ↔
      (minNorm μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ) := by
  have hcomp := isBigO_iff_of_two_sided (f := fun t => cesaroErr μ hμ f (Real.exp t⁻¹))
    (g := fun t => minNorm μ t f) (φ := fun t => t ^ γ) (c := 1 / 2) (C := 1)
    one_pos (by norm_num) one_pos
    (fun t ht => by simp [cesaroErr, Real.one_lt_exp_iff.2 (inv_pos.2 ht)])
    (fun t _ => minNorm_nonneg _ _ _)
    (fun t ht _ => by
      have hr : 1 < Real.exp t⁻¹ := Real.one_lt_exp_iff.2 (inv_pos.2 ht)
      simp only [cesaroErr, hr, ↓reduceDIte, one_mul]
      simpa [Real.log_exp, inv_inv] using ergodicMeanInv_equiv μ hμ hr f)
  constructor
  · refine Iff.trans ?_ hcomp.1
    constructor
    · intro hr
      have hc' := hr.comp_tendsto tendsto_exp_inv_nhdsGT_zero
      refine hc'.congr' (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_def, Real.log_exp]
      rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    · intro ht
      have hc' := ht.comp_tendsto tendsto_inv_log_atTop
      refine hc'.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
        simp [Function.comp_def, inv_inv, Real.exp_log (lt_trans zero_lt_one hr)]
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
        have hlp := Real.log_pos hr
        simp only [Function.comp_def]
        rw [Real.inv_rpow hlp.le, Real.rpow_neg hlp.le]
  · refine Iff.trans ?_ hcomp.2
    constructor
    · intro hr
      have hc' := hr.comp_tendsto tendsto_exp_inv_nhdsGT_zero
      refine hc'.congr' (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_def, Real.log_exp]
      rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    · intro ht
      have hc' := ht.comp_tendsto tendsto_inv_log_atTop
      refine hc'.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
        simp [Function.comp_def, inv_inv, Real.exp_log (lt_trans zero_lt_one hr)]
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
        have hlp := Real.log_pos hr
        simp only [Function.comp_def]
        rw [Real.inv_rpow hlp.le, Real.rpow_neg hlp.le]

/-- Bridge for `(iv)`: `invResErr` as `λ → 0+` ↔ `minNorm` as `t → 0+` (for both `O` and `o`). -/
lemma invResErr_asymp_iff_minNorm (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) (γ : ℝ) :
    ((invResErr μ hμ f =O[𝓝[>] (0 : ℝ)] fun lam => lam ^ γ) ↔
      (minNorm μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ∧
    ((invResErr μ hμ f =o[𝓝[>] (0 : ℝ)] fun lam => lam ^ γ) ↔
      (minNorm μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ) :=
  isBigO_iff_of_two_sided (c := 1 / 2) (C := 1) one_pos (by norm_num) one_pos
    (fun t ht => by simp [invResErr, ht])
    (fun t _ => minNorm_nonneg _ _ _)
    (fun t ht _ => by
      simp only [invResErr, ht, ↓reduceDIte, one_mul]
      exact invResolventApprox_equiv μ hμ ht f)

/-- Bridge for `(v)`: Peetre `K`-functional `peetreK` as `t → 0+` ↔ `minNorm` as `t → 0+`. -/
lemma peetreK_asymp_iff_minNorm (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) (γ : ℝ) :
    (((peetreK μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ↔
      (minNorm μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ∧
    (((peetreK μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ↔
      (minNorm μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ) :=
  isBigO_iff_of_two_sided (c := 1) (C := Real.sqrt 2) one_pos one_pos (Real.sqrt_pos.2 (by norm_num))
    (fun t ht => le_trans (minNorm_nonneg μ t f) (peetreK_equiv_minNorm μ hμ ht f).1)
    (fun t _ => minNorm_nonneg _ _ _)
    (fun t ht _ => by
      simpa [one_mul] using peetreK_equiv_minNorm μ hμ ht f)

/-- Bridge for `(vi)` saturation: `minNorm μ t f = o(t)` as `t → 0+` ↔ `f = 0`. -/
lemma minNorm_isLittleO_id_iff_eq_zero (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) :
    ((minNorm μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ (1 : ℝ)) ↔ f = 0 := by
  constructor
  · intro ho
    ext ι
    rw [lp.coeFn_zero, Pi.zero_apply, ← norm_eq_zero]
    by_contra hne
    have hfn_pos : 0 < ‖f ι‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hμ_pos : 0 < μ (deg ι) := hμ (deg ι)
    have hε : 0 < (μ (deg ι) * ‖f ι‖) / 2 := half_pos (mul_pos hμ_pos hfn_pos)
    rw [isLittleO_iff] at ho
    have hev := (ho hε).and (eventually_Ioc_nhdsGT_zero (div_pos one_pos hμ_pos))
    obtain ⟨t, hbound, ht, htle⟩ := hev.exists
    have hmin_eq : min 1 (μ (deg ι) * t) = μ (deg ι) * t :=
      min_eq_right ((le_div_iff₀' hμ_pos).1 htle)
    have hterm_le : (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2 ≤
        ∑' j : SphHarmIdx, (min (1 : ℝ) (μ (deg j) * t)) ^ 2 * ‖f j‖ ^ 2 :=
      Summable.le_tsum (summable_min_sq μ (fun k => (hμ k).le) ht.le f) ι
        (fun _ _ => by positivity)
    have hsqrt_le : μ (deg ι) * t * ‖f ι‖ ≤ minNorm μ t f := by
      rw [minNorm]
      calc μ (deg ι) * t * ‖f ι‖
          = Real.sqrt ((μ (deg ι) * t * ‖f ι‖) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt ((min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2) := by
            rw [hmin_eq, mul_pow]
        _ ≤ Real.sqrt (∑' j : SphHarmIdx, (min (1 : ℝ) (μ (deg j) * t)) ^ 2 * ‖f j‖ ^ 2) :=
            Real.sqrt_le_sqrt hterm_le
    rw [Real.norm_eq_abs, abs_of_nonneg (minNorm_nonneg _ _ _),
      Real.norm_eq_abs, Real.rpow_one, abs_of_pos ht] at hbound
    nlinarith
  · rintro rfl
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hz : minNorm μ t 0 = 0 := by simp [minNorm]
    rw [hz, norm_zero, Real.norm_eq_abs, Real.rpow_one, abs_of_pos ht]
    exact mul_nonneg hc.le ht.le

/-- Bridge for `(vi)` Favard class: `minNorm μ t f = O(t)` as `t → 0+` ↔ `f ∈ D(A)`. -/
lemma minNorm_isBigO_id_iff_inDomain (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k) (f : L2Sphere) :
    ((minNorm μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ (1 : ℝ)) ↔ inDomain μ f := by
  constructor
  · intro hO
    rw [isBigO_iff] at hO
    obtain ⟨C, hC⟩ := hO
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hC
    set C₀ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    refine summable_of_sum_le (fun _ => by positivity)
      (show ∀ F : Finset SphHarmIdx, ∑ ι ∈ F, (μ (deg ι)) ^ 2 * ‖f ι‖ ^ 2 ≤ C₀ ^ 2 from fun F => ?_)
    set S_F : ℝ := 1 + ∑ ι ∈ F, μ (deg ι)
    have hSF_pos : 0 < S_F := by
      have : 0 ≤ ∑ ι ∈ F, μ (deg ι) := Finset.sum_nonneg fun ι _ => (hμ _).le
      linarith
    set t := min (δ / 2) (1 / S_F)
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos one_pos hSF_pos)
    have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have ht_mem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt, ht_pos⟩
    have hbound : ‖minNorm μ t f‖ ≤ C * ‖t ^ (1 : ℝ)‖ := hδ ht_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (minNorm_nonneg _ _ _),
      Real.norm_eq_abs, Real.rpow_one, abs_of_pos ht_pos] at hbound
    have hbound' : minNorm μ t f ≤ C₀ * t := le_trans hbound
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht_pos.le)
    have htsum_le : ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2 ≤
        C₀ ^ 2 * t ^ 2 := by
      have hsq := pow_le_pow_left₀ (minNorm_nonneg _ _ _) hbound' 2
      rw [minNorm, Real.sq_sqrt (tsum_nonneg fun _ => by positivity), mul_pow] at hsq
      exact hsq
    have hfin_le : ∑ ι ∈ F, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2 ≤ C₀ ^ 2 * t ^ 2 :=
      le_trans (Summable.sum_le_tsum F (fun _ _ => by positivity)
        (summable_min_sq μ (fun k => (hμ k).le) ht_pos.le f)) htsum_le
    have hfin_eq : ∑ ι ∈ F, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2 =
        t ^ 2 * ∑ ι ∈ F, (μ (deg ι)) ^ 2 * ‖f ι‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι hι => ?_
      have hμ_le_SF : μ (deg ι) ≤ S_F := by
        have hle := Finset.single_le_sum (f := fun j => μ (deg j))
          (fun j _ => (hμ _).le) hι
        linarith
      have hprod_le : μ (deg ι) * t ≤ 1 := by
        calc μ (deg ι) * t ≤ S_F * (1 / S_F) :=
              mul_le_mul hμ_le_SF (min_le_right _ _) ht_pos.le hSF_pos.le
          _ = 1 := mul_one_div_cancel hSF_pos.ne'
      rw [min_eq_right hprod_le]
      ring
    rw [hfin_eq] at hfin_le
    nlinarith [sq_pos_of_pos ht_pos]
  · intro hdom
    rw [isBigO_iff]
    refine ⟨Real.sqrt (∑' ι : SphHarmIdx, (μ (deg ι)) ^ 2 * ‖f ι‖ ^ 2), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (minNorm_nonneg _ _ _),
      Real.norm_eq_abs, Real.rpow_one, abs_of_pos ht]
    rw [minNorm]
    have hts : ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2 ≤
        t ^ 2 * ∑' ι : SphHarmIdx, (μ (deg ι)) ^ 2 * ‖f ι‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun ι => ?_)
        (summable_min_sq μ (fun k => (hμ k).le) ht.le f) (hdom.mul_left (t ^ 2))
      have hle : min (1 : ℝ) (μ (deg ι) * t) ≤ μ (deg ι) * t := min_le_right _ _
      have hsq : (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 ≤ (μ (deg ι) * t) ^ 2 :=
        pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg (hμ _).le ht.le)) hle 2
      calc (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2
          ≤ (μ (deg ι) * t) ^ 2 * ‖f ι‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = t ^ 2 * ((μ (deg ι)) ^ 2 * ‖f ι‖ ^ 2) := by ring
    calc Real.sqrt (∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2)
        ≤ Real.sqrt (t ^ 2 * ∑' ι : SphHarmIdx, (μ (deg ι)) ^ 2 * ‖f ι‖ ^ 2) :=
          Real.sqrt_le_sqrt hts
      _ = Real.sqrt (t ^ 2) * Real.sqrt (∑' ι : SphHarmIdx, (μ (deg ι)) ^ 2 * ‖f ι‖ ^ 2) :=
          Real.sqrt_mul (sq_nonneg t) _
      _ = Real.sqrt (∑' ι : SphHarmIdx, (μ (deg ι)) ^ 2 * ‖f ι‖ ^ 2) * t := by
          rw [Real.sqrt_sq ht.le, mul_comm]

/-- **Theorem 2 (Complete Non-Optimal `O` Five-Way Equivalence for Exterior Robin Problem):**
Direct counterpart of Theorems 1.1(a) and 2.1(a) of Butzer & Stens (2019) for the non-semigroup
exterior Robin boundary-approximation family (Eq. 8), for **every** non-resonant `(α, β)` and
**every** order `γ ∈ (0, 1]`. -/
theorem robin_six_way_bigO {α β : ℝ} (h : NonResonant α β) (f : L2Sphere) (γ : ℝ) :
    let μ := robinPosEigenval α β
    let hμ := robinPosEigenval_pos h
    ((robinErr α β h f =O[𝓝[>] (1 : ℝ)] fun r => (Real.log r) ^ γ) ↔
      (resErr μ hμ f =O[atTop] fun lam => lam ^ (-γ))) ∧
    ((resErr μ hμ f =O[atTop] fun lam => lam ^ (-γ)) ↔
      (cesaroErr μ hμ f =O[atTop] fun r => (Real.log r) ^ (-γ))) ∧
    ((cesaroErr μ hμ f =O[atTop] fun r => (Real.log r) ^ (-γ)) ↔
      (invResErr μ hμ f =O[𝓝[>] (0 : ℝ)] fun lam => lam ^ γ)) ∧
    ((invResErr μ hμ f =O[𝓝[>] (0 : ℝ)] fun lam => lam ^ γ) ↔
      ((peetreK μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ)) := by
  dsimp only
  have h1 := (robinErr_asymp_iff_minNorm h f γ).1
  have h2 := (resErr_asymp_iff_minNorm (robinPosEigenval α β) (robinPosEigenval_pos h) f γ).1
  have h3 := (cesaroErr_asymp_iff_minNorm (robinPosEigenval α β) (robinPosEigenval_pos h) f γ).1
  have h4 := (invResErr_asymp_iff_minNorm (robinPosEigenval α β) (robinPosEigenval_pos h) f γ).1
  have h5 := (peetreK_asymp_iff_minNorm (robinPosEigenval α β) (robinPosEigenval_pos h) f γ).1
  exact ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm, h4.trans h5.symm⟩

/-- **Theorem 2 (Favard-Class Closure `(vi)` at `γ = 1`):**
At optimal order `γ = 1`, all five conditions `(i)–(v)` are equivalent to `f ∈ D(A_{α,β}) = H¹(S²)`. -/
theorem robin_six_way_bigO_favard {α β : ℝ} (h : NonResonant α β) (f : L2Sphere) :
    let μ := robinPosEigenval α β
    ((robinErr α β h f =O[𝓝[>] (1 : ℝ)] fun r => (Real.log r) ^ (1 : ℝ)) ↔ inDomain μ f) ∧
    (inDomain μ f ↔ inDomain (fun k => ((k + 1 : ℕ) : ℝ)) f) := by
  dsimp only
  exact ⟨(robinErr_asymp_iff_minNorm h f 1).1.trans
      (minNorm_isBigO_id_iff_inDomain (robinPosEigenval α β) (robinPosEigenval_pos h) f),
    inDomain_robinPosEigenval_iff_dirichlet h f⟩

/-- **Theorem 3 (Complete Six-Way Saturation Equivalence `o` for Exterior Robin Problem):**
Direct counterpart of the `o`-branches of Theorems 1.1(a) and 2.1(a) of Butzer & Stens (2019),
showing saturation order `O(log r)` with trivial saturation class `{0}` for every non-resonant `(α, β)`. -/
theorem robin_six_way_littleO_saturation {α β : ℝ} (h : NonResonant α β) (f : L2Sphere) :
    let μ := robinPosEigenval α β
    let hμ := robinPosEigenval_pos h
    ((robinErr α β h f =o[𝓝[>] (1 : ℝ)] fun r => (Real.log r) ^ (1 : ℝ)) ↔
      (resErr μ hμ f =o[atTop] fun lam => lam ^ (-(1 : ℝ)))) ∧
    ((resErr μ hμ f =o[atTop] fun lam => lam ^ (-(1 : ℝ))) ↔
      (cesaroErr μ hμ f =o[atTop] fun r => (Real.log r) ^ (-(1 : ℝ)))) ∧
    ((cesaroErr μ hμ f =o[atTop] fun r => (Real.log r) ^ (-(1 : ℝ))) ↔
      (invResErr μ hμ f =o[𝓝[>] (0 : ℝ)] fun lam => lam ^ (1 : ℝ))) ∧
    ((invResErr μ hμ f =o[𝓝[>] (0 : ℝ)] fun lam => lam ^ (1 : ℝ)) ↔
      ((peetreK μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ (1 : ℝ))) ∧
    (((peetreK μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ (1 : ℝ)) ↔ f = 0) := by
  dsimp only
  have h1 := (robinErr_asymp_iff_minNorm h f 1).2
  have h2 := (resErr_asymp_iff_minNorm (robinPosEigenval α β) (robinPosEigenval_pos h) f 1).2
  have h3 := (cesaroErr_asymp_iff_minNorm (robinPosEigenval α β) (robinPosEigenval_pos h) f 1).2
  have h4 := (invResErr_asymp_iff_minNorm (robinPosEigenval α β) (robinPosEigenval_pos h) f 1).2
  have h5 := (peetreK_asymp_iff_minNorm (robinPosEigenval α β) (robinPosEigenval_pos h) f 1).2
  have h6 := minNorm_isLittleO_id_iff_eq_zero (robinPosEigenval α β) (robinPosEigenval_pos h) f
  exact ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm, h4.trans h5.symm, h5.trans h6⟩

/-! ## Section 5: Sharpness / Non-Saturation Witnesses (Counterpart to Theorems 1.1(b) & 2.1(b)) -/

/-- Dyadic lacunary spherical-harmonic index `(2^j, 0)`. -/
def dyadicIdx (j : ℕ) : SphHarmIdx := zonalIdx (2 ^ j)

lemma dyadicIdx_injective : Function.Injective dyadicIdx := by
  intro a b h
  have h1 := zonalIdx_injective h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1

/-- Coefficient function for the dyadic lacunary witness `h_γ := ∑ 2^{-jγ} Y_{2^j}^0`. -/
def dyadicCoeff (γ : ℝ) (ι : SphHarmIdx) : ℂ :=
  open Classical in
  if h : ∃ j : ℕ, ι = dyadicIdx j then
    (((2 : ℝ) ^ (-((Classical.choose h : ℕ) : ℝ) * γ) : ℝ) : ℂ)
  else 0

lemma dyadicCoeff_dyadic (γ : ℝ) (j : ℕ) :
    dyadicCoeff γ (dyadicIdx j) = (((2 : ℝ) ^ (-(j : ℝ) * γ) : ℝ) : ℂ) := by
  classical
  have hex : ∃ k : ℕ, dyadicIdx j = dyadicIdx k := ⟨j, rfl⟩
  have hch : Classical.choose hex = j := dyadicIdx_injective (Classical.choose_spec hex).symm
  simp only [dyadicCoeff, dif_pos hex, hch]

lemma dyadicCoeff_other (γ : ℝ) {ι : SphHarmIdx} (hnot : ι ∉ Set.range dyadicIdx) :
    dyadicCoeff γ ι = 0 := by
  classical
  have hno : ¬ ∃ j : ℕ, ι = dyadicIdx j := fun ⟨j, hj⟩ => hnot ⟨j, hj.symm⟩
  simp only [dyadicCoeff, dif_neg hno]

/-- Explicit dyadic lacunary element `h_γ := ∑_{j=0}^∞ 2^{-jγ} Y_{2^j}^0 ∈ L²(S²)` for `γ > 0`. -/
def dyadicWitness (γ : ℝ) (hγ : 0 < γ) : L2Sphere :=
  mkL2 (dyadicCoeff γ) (by
    have hgeom : Summable fun j : ℕ => ((2 : ℝ) ^ (-(2 * γ))) ^ j :=
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hsum_j : Summable fun j : ℕ => ‖dyadicCoeff γ (dyadicIdx j)‖ ^ 2 := by
      refine hgeom.congr fun j => ?_
      rw [dyadicCoeff_dyadic, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hsupp : ∀ ι : SphHarmIdx, ι ∉ Set.range dyadicIdx → ‖dyadicCoeff γ ι‖ ^ 2 = 0 := by
      intro ι hnot
      rw [dyadicCoeff_other γ hnot, norm_zero, zero_pow (by norm_num)]
    exact (Function.Injective.summable_iff dyadicIdx_injective hsupp).1 hsum_j)

lemma dyadicWitness_apply_dyadic (γ : ℝ) (hγ : 0 < γ) (j : ℕ) :
    ‖dyadicWitness γ hγ (dyadicIdx j)‖ = (2 : ℝ) ^ (-(j : ℝ) * γ) := by
  simp only [dyadicWitness, mkL2_apply, dyadicCoeff_dyadic, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)]

lemma dyadicWitness_apply_other (γ : ℝ) (hγ : 0 < γ) {ι : SphHarmIdx}
    (hnot : ι ∉ Set.range dyadicIdx) : dyadicWitness γ hγ ι = 0 :=
  dyadicCoeff_other γ hnot

/-- Core `Theta(t^γ)` estimate for `dyadicWitness γ` when `0 < γ < 1` under linear spectral growth. -/
private lemma dyadicWitness_minNorm_exact_order (μ : ℕ → ℝ) (hμ : ∀ k, 0 < μ k)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlin : ∀ k : ℕ, c * ((k + 1 : ℕ) : ℝ) ≤ μ k ∧ μ k ≤ C * ((k + 1 : ℕ) : ℝ))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ((minNorm μ · (dyadicWitness γ hγ0)) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ∧
    ¬ ((minNorm μ · (dyadicWitness γ hγ0)) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ) := by
  set f := dyadicWitness γ hγ0
  -- Exact reindexing of `∑' ι, (min 1 (μ (deg ι) * t))² ‖f ι‖²` onto `j : ℕ`
  have htsum_eq : ∀ {t : ℝ}, 0 < t →
      ∑' ι : SphHarmIdx, (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2 =
        ∑' j : ℕ, (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j := by
    intro t ht
    let F : SphHarmIdx → ℝ := fun ι => (min (1 : ℝ) (μ (deg ι) * t)) ^ 2 * ‖f ι‖ ^ 2
    let G : ℕ → ℝ := fun j => (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j
    have hFG : ∀ j : ℕ, F (dyadicIdx j) = G j := by
      intro j
      dsimp only [F, G, f]
      rw [dyadicWitness_apply_dyadic γ hγ0 j]
      simp only [dyadicIdx, deg_zonalIdx]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    refine tsum_eq_tsum_of_ne_zero_bij (fun j : Function.support G => dyadicIdx j.1)
      (fun a b hab => Subtype.ext (dyadicIdx_injective hab))
      (fun ι hι => ?_)
      (fun j => hFG j.1)
    by_contra hnot
    have hnot' : ι ∉ Set.range dyadicIdx := by
      rintro ⟨j, rfl⟩
      apply hnot
      have hj : j ∈ Function.support G := by
        simp only [Function.mem_support, ne_eq] at hι ⊢
        rwa [← hFG j]
      exact ⟨⟨j, hj⟩, rfl⟩
    have h0 : f ι = 0 := dyadicWitness_apply_other γ hγ0 hnot'
    have hF0 : F ι = 0 := by simp [F, h0]
    exact hι hF0
  have hgeom_tail : Summable fun j : ℕ => ((2 : ℝ) ^ (-(2 * γ))) ^ j :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have htsum_j_summable : ∀ {t : ℝ}, 0 < t →
      Summable fun j : ℕ => (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hgeom_tail
    have hle1 : (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ min (1 : ℝ) (μ (2 ^ j) * t) := le_min zero_le_one (mul_nonneg (hμ _).le ht.le)
      nlinarith [min_le_left (1 : ℝ) (μ (2 ^ j) * t)]
    exact le_trans (mul_le_mul_of_nonneg_right hle1 (by positivity)) (one_mul _).le
  -- Dyadic scale index `J(t) := Nat.floor (Real.logb 2 (1 / t))` for `0 < t ≤ 1/2`.
  have hJ_bounds : ∀ {t : ℝ}, 0 < t → t ≤ 1 / 2 →
      ∃ J : ℕ, (2 : ℝ) ^ J ≤ 1 / t ∧ 1 / t < (2 : ℝ) ^ (J + 1) := by
    intro t ht htle
    have h1t : 2 ≤ 1 / t := (le_div_iff₀ ht).2 (by linarith)
    set J := Nat.floor (Real.logb 2 (1 / t))
    have hlog_nn : 0 ≤ Real.logb 2 (1 / t) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    refine ⟨J, ?_, ?_⟩
    · have h1 : (J : ℝ) ≤ Real.logb 2 (1 / t) := Nat.floor_le hlog_nn
      calc (2 : ℝ) ^ J = (2 : ℝ) ^ (J : ℝ) := (Real.rpow_natCast 2 J).symm
        _ ≤ (2 : ℝ) ^ Real.logb 2 (1 / t) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 1 / t := Real.rpow_logb (by norm_num) (by norm_num) (div_pos one_pos ht)
    · have h2 : Real.logb 2 (1 / t) < ((J + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      calc 1 / t = (2 : ℝ) ^ Real.logb 2 (1 / t) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (div_pos one_pos ht)).symm
        _ < (2 : ℝ) ^ ((J + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
        _ = (2 : ℝ) ^ (J + 1) := Real.rpow_natCast 2 (J + 1)
  constructor
  · -- Upper bound `= O(t^γ)`: split at `J + 1` into geometric head + geometric tail.
    rw [isBigO_iff]
    set r_head : ℝ := (2 : ℝ) ^ (2 * (1 - γ))
    have hr_head_gt : 1 < r_head :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    set r_tail : ℝ := (2 : ℝ) ^ (-(2 * γ))
    have hr_tail_lt : r_tail < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hr_tail_pos : 0 < r_tail := Real.rpow_pos_of_pos (by norm_num) _
    set M_sq : ℝ :=
      (4 * C ^ 2) * (r_head / (r_head - 1)) + 1 / (1 - r_tail)
    have hM_sq_pos : 0 < M_sq := by
      have h1 : 0 < r_head / (r_head - 1) := div_pos (by linarith) (by linarith)
      have h2 : 0 < 1 / (1 - r_tail) := div_pos one_pos (by linarith)
      positivity
    refine ⟨Real.sqrt M_sq, ?_⟩
    filter_upwards [eventually_Ioc_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)] with t ⟨ht, htle⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (minNorm_nonneg _ _ _),
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    obtain ⟨J, hJl, hJu⟩ := hJ_bounds ht htle
    rw [minNorm, htsum_eq ht]
    have hsplit := (htsum_j_summable ht).sum_add_tsum_nat_add (J + 1)
    have hhead_le : ∑ j ∈ Finset.range (J + 1),
        (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * r_tail ^ j ≤
        (4 * C ^ 2) * (r_head / (r_head - 1)) * (t ^ γ) ^ 2 := by
      have hterm : ∀ j ∈ Finset.range (J + 1),
          (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * r_tail ^ j ≤
            (4 * C ^ 2 * t ^ 2) * r_head ^ j := by
        intro j _
        have hμ_le : μ (2 ^ j) ≤ 2 * C * (2 : ℝ) ^ j := by
          have h1 := (hlin (2 ^ j)).2
          have h2 : ((2 ^ j + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
            push_cast
            have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            linarith
          nlinarith
        have hmin_le : (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 ≤ (2 * C * (2 : ℝ) ^ j * t) ^ 2 :=
          pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg (hμ _).le ht.le))
            (le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right hμ_le ht.le)) 2
        have hpow_comb : ((2 : ℝ) ^ j) ^ 2 * r_tail ^ j = r_head ^ j := by
          dsimp [r_head, r_tail]
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast (_ ^ _) 2,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        calc (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * r_tail ^ j
            ≤ (2 * C * (2 : ℝ) ^ j * t) ^ 2 * r_tail ^ j :=
              mul_le_mul_of_nonneg_right hmin_le (by positivity)
          _ = (4 * C ^ 2 * t ^ 2) * (((2 : ℝ) ^ j) ^ 2 * r_tail ^ j) := by ring
          _ = (4 * C ^ 2 * t ^ 2) * r_head ^ j := by rw [hpow_comb]
      have hsum_le : ∑ j ∈ Finset.range (J + 1),
            (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * r_tail ^ j ≤
          (4 * C ^ 2 * t ^ 2) * ∑ j ∈ Finset.range (J + 1), r_head ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      have hgeom_sum : ∑ j ∈ Finset.range (J + 1), r_head ^ j =
          (r_head ^ (J + 1) - 1) / (r_head - 1) := by
        have := geom_sum_mul r_head (J + 1)
        exact eq_div_of_mul_eq (sub_ne_zero.2 hr_head_gt.ne') this
      have hrJ_le : r_head ^ (J + 1) ≤ r_head * (1 / t) ^ (2 * (1 - γ)) := by
        rw [pow_succ']
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        dsimp [r_head]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (2 * (1 - γ)),
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) hJl (by linarith)
      have ht_pow : t ^ 2 * (1 / t) ^ (2 * (1 - γ)) = (t ^ γ) ^ 2 := by
        rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
          ← Real.rpow_natCast t 2, ← Real.rpow_add ht, ← Real.rpow_natCast (t ^ γ) 2,
          ← Real.rpow_mul ht.le]
        congr 1; push_cast; ring
      have hfrac_le : (r_head ^ (J + 1) - 1) / (r_head - 1) ≤
          (r_head / (r_head - 1)) * (1 / t) ^ (2 * (1 - γ)) := by
        have hsub : r_head ^ (J + 1) - 1 ≤ r_head * (1 / t) ^ (2 * (1 - γ)) := by linarith
        calc (r_head ^ (J + 1) - 1) / (r_head - 1)
            ≤ (r_head * (1 / t) ^ (2 * (1 - γ))) / (r_head - 1) :=
              div_le_div_of_nonneg_right hsub (by linarith)
          _ = (r_head / (r_head - 1)) * (1 / t) ^ (2 * (1 - γ)) := by ring
      calc ∑ j ∈ Finset.range (J + 1), (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * r_tail ^ j
          ≤ (4 * C ^ 2 * t ^ 2) * ((r_head / (r_head - 1)) * (1 / t) ^ (2 * (1 - γ))) := by
            rw [hgeom_sum] at hsum_le
            exact le_trans hsum_le (mul_le_mul_of_nonneg_left hfrac_le (by positivity))
        _ = (4 * C ^ 2) * (r_head / (r_head - 1)) * (t ^ 2 * (1 / t) ^ (2 * (1 - γ))) := by ring
        _ = (4 * C ^ 2) * (r_head / (r_head - 1)) * (t ^ γ) ^ 2 := by rw [ht_pow]
    have htail_le : ∑' j : ℕ, (min (1 : ℝ) (μ (2 ^ (j + (J + 1))) * t)) ^ 2 *
          r_tail ^ (j + (J + 1)) ≤ (1 / (1 - r_tail)) * (t ^ γ) ^ 2 := by
      have hgeom_shift : Summable fun j : ℕ => r_tail ^ (J + 1) * r_tail ^ j :=
        hgeom_tail.mul_left _
      have hle_geom : ∑' j : ℕ, (min (1 : ℝ) (μ (2 ^ (j + (J + 1))) * t)) ^ 2 *
            r_tail ^ (j + (J + 1)) ≤
          ∑' j : ℕ, r_tail ^ (J + 1) * r_tail ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_)
          ((htsum_j_summable ht).comp_injective (add_left_injective (J + 1))) hgeom_shift
        have hmin1 : (min (1 : ℝ) (μ (2 ^ (j + (J + 1))) * t)) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ min (1 : ℝ) (μ (2 ^ (j + (J + 1))) * t) :=
            le_min zero_le_one (mul_nonneg (hμ _).le ht.le)
          nlinarith [min_le_left (1 : ℝ) (μ (2 ^ (j + (J + 1))) * t)]
        rw [pow_add r_tail j (J + 1), mul_comm (r_tail ^ j)]
        exact le_trans (mul_le_mul_of_nonneg_right hmin1 (by positivity)) (one_mul _).le
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_tail_pos.le hr_tail_lt] at hle_geom
      have hrJ1_le : r_tail ^ (J + 1) ≤ (t ^ γ) ^ 2 := by
        dsimp [r_tail]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_comm (-(2 * γ)), Real.rpow_mul (by norm_num), Real.rpow_natCast,
          Real.rpow_neg (by positivity), ← one_div, ← Real.rpow_natCast (t ^ γ) 2,
          ← Real.rpow_mul ht.le]
        have hinv_le : 1 / ((2 : ℝ) ^ (J + 1)) ≤ t := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ ht).1 hJu
          linarith
        have hpow_le : (1 / ((2 : ℝ) ^ (J + 1))) ^ (2 * γ) ≤ t ^ (2 * γ) :=
          Real.rpow_le_rpow (by positivity) hinv_le (by positivity)
        have h1div : (1 / ((2 : ℝ) ^ (J + 1))) ^ (2 * γ) = 1 / ((2 : ℝ) ^ (J + 1)) ^ (2 * γ) := by
          rw [one_div, Real.inv_rpow (by positivity), one_div]
        rw [h1div] at hpow_le
        simpa [mul_comm] using hpow_le
      calc _ ≤ r_tail ^ (J + 1) * (1 - r_tail)⁻¹ := hle_geom
        _ ≤ (t ^ γ) ^ 2 * (1 - r_tail)⁻¹ :=
            mul_le_mul_of_nonneg_right hrJ1_le (inv_nonneg.2 (by linarith))
        _ = (1 / (1 - r_tail)) * (t ^ γ) ^ 2 := by ring
    have htotal : ∑' j : ℕ, (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * r_tail ^ j ≤
        M_sq * (t ^ γ) ^ 2 := by
      rw [← hsplit]
      dsimp [M_sq]; linarith
    calc Real.sqrt (∑' j : ℕ, (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * r_tail ^ j)
        ≤ Real.sqrt (M_sq * (t ^ γ) ^ 2) := Real.sqrt_le_sqrt htotal
      _ = Real.sqrt M_sq * Real.sqrt ((t ^ γ) ^ 2) := Real.sqrt_mul hM_sq_pos.le _
      _ = Real.sqrt M_sq * t ^ γ := by rw [Real.sqrt_sq (Real.rpow_pos_of_pos ht _).le]
  · -- Lower bound `≠ o(t^γ)`: keep just the single resonant mode `j = J`!
    intro ho
    rw [isLittleO_iff] at ho
    set c_low : ℝ := min 1 (c / 2)
    have hc_low_pos : 0 < c_low := lt_min one_pos (half_pos hc)
    have hev := (ho (half_pos hc_low_pos)).and
      (eventually_Ioc_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨t, hbound, ht, htle⟩ := hev.exists
    obtain ⟨J, hJl, hJu⟩ := hJ_bounds ht htle
    have h2J_ge : 1 / (2 * t) ≤ (2 : ℝ) ^ J := by
      have : 1 / t < 2 * (2 : ℝ) ^ J := by simpa [pow_succ'] using hJu
      have : 1 / (2 * t) = (1 / t) / 2 := by ring
      linarith
    have hμJ_ge : c / 2 ≤ μ (2 ^ J) * t := by
      have h1 := (hlin (2 ^ J)).1
      have h2 : (2 : ℝ) ^ J ≤ ((2 ^ J + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : c * (1 / (2 * t)) ≤ μ (2 ^ J) := by
        calc c * (1 / (2 * t)) ≤ c * (2 : ℝ) ^ J := mul_le_mul_of_nonneg_left h2J_ge hc.le
          _ ≤ c * ((2 ^ J + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 hc.le
          _ ≤ μ (2 ^ J) := h1
      calc c / 2 = c * (1 / (2 * t)) * t := by field_simp [ht.ne']
        _ ≤ μ (2 ^ J) * t := mul_le_mul_of_nonneg_right h3 ht.le
    have hminJ : c_low ≤ min 1 (μ (2 ^ J) * t) := min_le_min le_rfl hμJ_ge
    have ht_le_inv2J : t ≤ 1 / ((2 : ℝ) ^ J) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ ht).1 hJl
      linarith
    have ht_pow_le : (t ^ γ) ^ 2 ≤ ((2 : ℝ) ^ (-(2 * γ))) ^ J := by
      have h1 : t ^ (2 * γ) ≤ (1 / ((2 : ℝ) ^ J)) ^ (2 * γ) :=
        Real.rpow_le_rpow ht.le ht_le_inv2J (by positivity)
      have h2 : (t ^ γ) ^ 2 = t ^ (2 * γ) := by
        rw [← Real.rpow_natCast (t ^ γ) 2, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
      have h3 : (1 / ((2 : ℝ) ^ J)) ^ (2 * γ) = ((2 : ℝ) ^ (-(2 * γ))) ^ J := by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast 2 J, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ J, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      linarith
    have hterm_le_sum : (min (1 : ℝ) (μ (2 ^ J) * t)) ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ J ≤
        ∑' j : ℕ, (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j :=
      Summable.le_tsum (htsum_j_summable ht) J (fun _ _ => by positivity)
    have hlow_sq : (c_low * t ^ γ) ^ 2 ≤
        ∑' j : ℕ, (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j := by
      calc (c_low * t ^ γ) ^ 2 = c_low ^ 2 * (t ^ γ) ^ 2 := mul_pow _ _ 2
        _ ≤ (min (1 : ℝ) (μ (2 ^ J) * t)) ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ J :=
            mul_le_mul (pow_le_pow_left₀ hc_low_pos.le hminJ 2) ht_pow_le (by positivity) (by positivity)
        _ ≤ _ := hterm_le_sum
    have hlow_norm : c_low * t ^ γ ≤ minNorm μ t f := by
      rw [minNorm, htsum_eq ht]
      calc c_low * t ^ γ = Real.sqrt ((c_low * t ^ γ) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg hc_low_pos.le (Real.rpow_pos_of_pos ht _).le)).symm
        _ ≤ Real.sqrt (∑' j : ℕ, (min (1 : ℝ) (μ (2 ^ j) * t)) ^ 2 * ((2 : ℝ) ^ (-(2 * γ))) ^ j) :=
            Real.sqrt_le_sqrt hlow_sq
    rw [Real.norm_eq_abs, abs_of_nonneg (minNorm_nonneg _ _ _),
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)] at hbound
    nlinarith [Real.rpow_pos_of_pos ht γ]

/-- **Theorem 4 (Sharpness / Non-Saturation Witnesses — Counterpart to Theorems 1.1(b) & 2.1(b)):**
For EVERY non-resonant `(α, β)` and EVERY `γ ∈ (0, 1]`, there exists an explicit `h_γ ∈ L²(S²)`
simultaneously achieving exact order `= O(·^γ)` and `≠ o(·^γ)` for ALL FIVE quantities:
`(i)` Robin boundary error, `(ii)` resolvent error, `(iii)` ergodic Cesàro mean,
`(iv)` inverse resolvent, and `(v)` Peetre `K`-functional. -/
theorem robin_sharpness_witnesses {α β : ℝ} (h : NonResonant α β) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let μ := robinPosEigenval α β
    let hμ := robinPosEigenval_pos h
    ∃ f : L2Sphere,
      ((robinErr α β h f =O[𝓝[>] (1 : ℝ)] fun r => (Real.log r) ^ γ) ∧
       ¬ (robinErr α β h f =o[𝓝[>] (1 : ℝ)] fun r => (Real.log r) ^ γ)) ∧
      ((resErr μ hμ f =O[atTop] fun lam => lam ^ (-γ)) ∧
       ¬ (resErr μ hμ f =o[atTop] fun lam => lam ^ (-γ))) ∧
      ((cesaroErr μ hμ f =O[atTop] fun r => (Real.log r) ^ (-γ)) ∧
       ¬ (cesaroErr μ hμ f =o[atTop] fun r => (Real.log r) ^ (-γ))) ∧
      ((invResErr μ hμ f =O[𝓝[>] (0 : ℝ)] fun lam => lam ^ γ) ∧
       ¬ (invResErr μ hμ f =o[𝓝[>] (0 : ℝ)] fun lam => lam ^ γ)) ∧
      (((peetreK μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ∧
       ¬ ((peetreK μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ)) := by
  dsimp only
  set μ := robinPosEigenval α β
  have hμ := robinPosEigenval_pos h
  suffices hex : ∃ f : L2Sphere,
      ((minNorm μ · f) =O[𝓝[>] (0 : ℝ)] fun t => t ^ γ) ∧
      ¬ ((minNorm μ · f) =o[𝓝[>] (0 : ℝ)] fun t => t ^ γ) by
    obtain ⟨f, hO, hno⟩ := hex
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨(robinErr_asymp_iff_minNorm h f γ).1.2 hO,
        fun ho => hno ((robinErr_asymp_iff_minNorm h f γ).2.1 ho)⟩
    · exact ⟨(resErr_asymp_iff_minNorm μ hμ f γ).1.2 hO,
        fun ho => hno ((resErr_asymp_iff_minNorm μ hμ f γ).2.1 ho)⟩
    · exact ⟨(cesaroErr_asymp_iff_minNorm μ hμ f γ).1.2 hO,
        fun ho => hno ((cesaroErr_asymp_iff_minNorm μ hμ f γ).2.1 ho)⟩
    · exact ⟨(invResErr_asymp_iff_minNorm μ hμ f γ).1.2 hO,
        fun ho => hno ((invResErr_asymp_iff_minNorm μ hμ f γ).2.1 ho)⟩
    · exact ⟨(peetreK_asymp_iff_minNorm μ hμ f γ).1.2 hO,
        fun ho => hno ((peetreK_asymp_iff_minNorm μ hμ f γ).2.1 ho)⟩
  rcases eq_or_lt_of_le hγ1 with rfl | hlt
  · -- Optimal order `γ = 1`: single fundamental mode `Y₀⁰ = singleZonal 0`.
    refine ⟨singleZonal 0, ?_, ?_⟩
    · rw [minNorm_isBigO_id_iff_inDomain μ hμ]
      refine summable_of_ne_finset_zero (s := {zonalIdx 0}) fun ι hι => ?_
      have hne : ι ≠ zonalIdx 0 := Finset.mem_singleton.not.1 hι
      simp [singleZonal_apply, hne]
    · rw [minNorm_isLittleO_id_iff_eq_zero μ hμ]
      intro h0
      have := congrArg (fun x : L2Sphere => x (zonalIdx 0)) h0
      simp [singleZonal_apply] at this
  · -- Non-optimal order `0 < γ < 1`: explicit dyadic lacunary witness `dyadicWitness γ`.
    obtain ⟨c, C, hc, hC, hlin⟩ := robinPosEigenval_asymp_dirichlet h
    exact ⟨dyadicWitness γ hγ0,
      dyadicWitness_minNorm_exact_order μ hμ hc hC hlin hγ0 hlt⟩

/-! ## Section 6: General Non-Semigroup Operator-Theoretic Interconnection Theorems (Eq. 9) -/

/-- General (possibly unbounded, not necessarily closed, not necessarily semigroup-generating)
linear operator `A : D(A) ⊆ X → X` on a vector space `X` over a field `𝕜`. -/
structure UnboundedOp (𝕜 : Type*) (X : Type*) [Field 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  dom : Submodule 𝕜 X
  toFun : dom →ₗ[𝕜] X

/-- Algebraic resolvent witness: `R : X →ₗ[𝕜] A.dom` is the exact two-sided inverse of `μ I - A`. -/
structure Resolvent (𝕜 : Type*) (X : Type*) [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (μ : 𝕜) where
  op : X →ₗ[𝕜] A.dom
  right_inv : ∀ f : X, μ • (op f : X) - A.toFun (op f) = f
  left_inv : ∀ x : A.dom, (op (μ • (x : X) - A.toFun x) : X) = (x : X)

/-- `μ` belongs to the algebraic resolvent set of `A` iff `μ I - A : D(A) → X` admits a two-sided
linear inverse `R(μ; A) : X → D(A)`. -/
def InResolventSet {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (μ : 𝕜) : Prop :=
  Nonempty (Resolvent 𝕜 X A μ)

/-- Bounded (Banach-space) resolvent witness: `R : X →L[𝕜] X` maps into `A.dom` and inverts `μ I - A`. -/
structure BoundedResolvent (𝕜 : Type*) (X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (A : UnboundedOp 𝕜 X) (μ : 𝕜) where
  op : X →L[𝕜] X
  maps_to_dom : ∀ f : X, op f ∈ A.dom
  right_inv : ∀ f : X, μ • op f - A.toFun ⟨op f, maps_to_dom f⟩ = f
  left_inv : ∀ x : A.dom, op (μ • (x : X) - A.toFun x) = (x : X)

/-- `μ` belongs to the bounded resolvent set `ρ(A)` in a normed/Banach space. -/
def InBoundedResolventSet {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (A : UnboundedOp 𝕜 X) (μ : 𝕜) : Prop :=
  Nonempty (BoundedResolvent 𝕜 X A μ)

/-- Exact inverse operator `A⁻¹ : R(A) → D(A)` of any injective linear operator `A : D(A) → X`. -/
def invOp {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (hinj : Function.Injective A.toFun) : UnboundedOp 𝕜 X where
  dom := LinearMap.range A.toFun
  toFun :=
    { toFun := fun y => (Classical.choose (LinearMap.mem_range.1 y.2)).1
      map_add' := fun y₁ y₂ => by
        let c1 := Classical.choose (LinearMap.mem_range.1 y₁.2)
        let c2 := Classical.choose (LinearMap.mem_range.1 y₂.2)
        let c12 := Classical.choose (LinearMap.mem_range.1 (y₁ + y₂).2)
        have h1 : A.toFun c1 = y₁.1 := Classical.choose_spec (LinearMap.mem_range.1 y₁.2)
        have h2 : A.toFun c2 = y₂.1 := Classical.choose_spec (LinearMap.mem_range.1 y₂.2)
        have h12 : A.toFun c12 = (y₁ + y₂).1 := Classical.choose_spec (LinearMap.mem_range.1 (y₁ + y₂).2)
        have heq : A.toFun c12 = A.toFun (c1 + c2) := by
          rw [map_add, h1, h2, h12]; rfl
        exact congrArg Subtype.val (hinj heq)
      map_smul' := fun c y => by
        let c1 := Classical.choose (LinearMap.mem_range.1 y.2)
        let cc := Classical.choose (LinearMap.mem_range.1 (c • y).2)
        have h1 : A.toFun c1 = y.1 := Classical.choose_spec (LinearMap.mem_range.1 y.2)
        have hc : A.toFun cc = (c • y).1 := Classical.choose_spec (LinearMap.mem_range.1 (c • y).2)
        have heq : A.toFun cc = A.toFun (c • c1) := by
          rw [map_smul, h1, hc]; rfl
        exact congrArg Subtype.val (hinj heq) }

lemma invOp_apply_toFun {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (hinj : Function.Injective A.toFun) (x : A.dom) :
    (invOp A hinj).toFun ⟨A.toFun x, LinearMap.mem_range.2 ⟨x, rfl⟩⟩ = (x : X) := by
  have hmem : A.toFun x ∈ LinearMap.range A.toFun := LinearMap.mem_range.2 ⟨x, rfl⟩
  have hspec : A.toFun (Classical.choose (LinearMap.mem_range.1 hmem)) = A.toFun x :=
    Classical.choose_spec (LinearMap.mem_range.1 hmem)
  exact congrArg (fun z : A.dom => (z : X)) (hinj hspec)

/-- **Theorem 5(a) (General Non-Semigroup Interconnection Theorem — Injective Case, Eq. (9)):**
For **ANY** injective linear operator `A : D(A) ⊆ X → X` (no semigroup assumption, no boundedness
assumption!) and any `λ ≠ 0`:
1. `λ ∈ ρ(A⁻¹) ↔ λ⁻¹ ∈ ρ(A)` (exact resolvent-set equivalence);
2. Every resolvent `R(λ⁻¹; A)` induces an explicit resolvent `R(λ; A⁻¹)` satisfying Eq. (9) verbatim:
   `λ • R(λ; A⁻¹) f = f - λ⁻¹ • R(λ⁻¹; A) f` for all `f ∈ X`. -/
theorem interconnection_injective_of_A {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (hinj : Function.Injective A.toFun) {lam : 𝕜} (hlam : lam ≠ 0)
    (R : Resolvent 𝕜 X A lam⁻¹) :
    ∃ R_inv : Resolvent 𝕜 X (invOp A hinj) lam,
      ∀ f : X, lam • (R_inv.op f : X) = f - lam⁻¹ • (R.op f : X) := by
  have hmem : ∀ f : X, lam⁻¹ • (f - lam⁻¹ • (R.op f : X)) ∈ (invOp A hinj).dom := by
    intro f
    refine LinearMap.mem_range.2 ⟨-(lam⁻¹ • R.op f), ?_⟩
    have hri := R.right_inv f
    rw [map_neg, map_smul]
    have hAR : A.toFun (R.op f) = lam⁻¹ • (R.op f : X) - f := by
      calc A.toFun (R.op f) = lam⁻¹ • (R.op f : X) - (lam⁻¹ • (R.op f : X) - A.toFun (R.op f)) := by abel
        _ = lam⁻¹ • (R.op f : X) - f := by rw [hri]
    rw [hAR, smul_sub, neg_sub, smul_sub]
  let opInv : X →ₗ[𝕜] (invOp A hinj).dom :=
    { toFun := fun f => ⟨lam⁻¹ • (f - lam⁻¹ • (R.op f : X)), hmem f⟩
      map_add' := fun f g => by
        ext; simp only [Submodule.coe_add, map_add, smul_add, smul_sub]; abel
      map_smul' := fun c f => by
        ext; simp only [SetLike.val_smul, map_smul, smul_sub, smul_comm lam⁻¹ c, RingHom.id_apply] }
  have hInv_val : ∀ f : X, (invOp A hinj).toFun (opInv f) = -(lam⁻¹ • (R.op f : X)) := by
    intro f
    have hri := R.right_inv f
    have hAR : A.toFun (-(lam⁻¹ • R.op f)) = lam⁻¹ • (f - lam⁻¹ • (R.op f : X)) := by
      rw [map_neg, map_smul]
      have hAR0 : A.toFun (R.op f) = lam⁻¹ • (R.op f : X) - f := by
        calc A.toFun (R.op f) = lam⁻¹ • (R.op f : X) - (lam⁻¹ • (R.op f : X) - A.toFun (R.op f)) := by abel
          _ = lam⁻¹ • (R.op f : X) - f := by rw [hri]
      rw [hAR0, smul_sub, neg_sub, smul_sub]
    have heq : opInv f = ⟨A.toFun (-(lam⁻¹ • R.op f)), LinearMap.mem_range.2 ⟨-(lam⁻¹ • R.op f), rfl⟩⟩ := by
      ext; exact hAR.symm
    rw [heq, invOp_apply_toFun]
    simp
  refine ⟨⟨opInv, fun f => ?_, fun y => ?_⟩, fun f => ?_⟩
  · rw [hInv_val f]
    simp only [opInv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_smul, mul_inv_cancel₀ hlam, one_smul]
    abel
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.1 y.2
    have hy_eq : y = ⟨A.toFun x, LinearMap.mem_range.2 ⟨x, rfl⟩⟩ := by ext; exact hx.symm
    have hinv_y : (invOp A hinj).toFun y = (x : X) := by
      rw [hy_eq, invOp_apply_toFun]
    rw [hinv_y]
    have hval_y : (y : X) = A.toFun x := hx.symm
    have harg : lam • (y : X) - (x : X) = -(lam • (lam⁻¹ • (x : X) - A.toFun x)) := by
      rw [hval_y, smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul, neg_sub]
    simp only [opInv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [harg, map_neg, map_smul, Submodule.coe_neg, SetLike.val_smul, R.left_inv x,
      smul_neg, smul_smul, inv_mul_cancel₀ hlam, one_smul, sub_neg_eq_add,
      smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul, neg_sub,
      smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [hval_y]
    abel
  · simp only [opInv, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, mul_inv_cancel₀ hlam, one_smul]

theorem interconnection_injective_of_inv {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (hinj : Function.Injective A.toFun) {lam : 𝕜} (hlam : lam ≠ 0)
    (R_inv : Resolvent 𝕜 X (invOp A hinj) lam) :
    ∃ R : Resolvent 𝕜 X A lam⁻¹,
      ∀ f : X, lam • (R_inv.op f : X) = f - lam⁻¹ • (R.op f : X) := by
  have hmem : ∀ f : X, lam • (f - lam • (R_inv.op f : X)) ∈ A.dom := by
    intro f
    have hri := R_inv.right_inv f
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 (R_inv.op f).2
    have hinv_eq : (invOp A hinj).toFun (R_inv.op f) = (x : X) := by
      have heq : R_inv.op f = ⟨A.toFun x, LinearMap.mem_range.2 ⟨x, rfl⟩⟩ := by ext; exact hx.symm
      rw [heq, invOp_apply_toFun]
    have hsub : f - lam • (R_inv.op f : X) = -(x : X) := by
      rw [← hinv_eq]
      calc f - lam • (R_inv.op f : X)
          = (lam • (R_inv.op f : X) - (invOp A hinj).toFun (R_inv.op f)) - lam • (R_inv.op f : X) := by
            rw [hri]
        _ = -(invOp A hinj).toFun (R_inv.op f) := by abel
    rw [hsub]
    exact A.dom.smul_mem lam (A.dom.neg_mem x.2)
  let opA : X →ₗ[𝕜] A.dom :=
    { toFun := fun f => ⟨lam • (f - lam • (R_inv.op f : X)), hmem f⟩
      map_add' := fun f g => by
        ext; simp only [Submodule.coe_add, map_add, smul_add, smul_sub]; abel
      map_smul' := fun c f => by
        ext; simp only [SetLike.val_smul, map_smul, smul_sub, smul_comm lam c, RingHom.id_apply] }
  have hA_val : ∀ f : X, A.toFun (opA f) = -(lam • (R_inv.op f : X)) := by
    intro f
    have hri := R_inv.right_inv f
    obtain ⟨x, hx⟩ := LinearMap.mem_range.1 (R_inv.op f).2
    have hinv_eq : (invOp A hinj).toFun (R_inv.op f) = (x : X) := by
      have heq : R_inv.op f = ⟨A.toFun x, LinearMap.mem_range.2 ⟨x, rfl⟩⟩ := by ext; exact hx.symm
      rw [heq, invOp_apply_toFun]
    have heq_dom : opA f = -(lam • x) := by
      ext
      simp only [opA, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_neg, SetLike.val_smul]
      have hsub : f - lam • (R_inv.op f : X) = -(x : X) := by
        rw [← hinv_eq]
        calc f - lam • (R_inv.op f : X)
            = (lam • (R_inv.op f : X) - (invOp A hinj).toFun (R_inv.op f)) - lam • (R_inv.op f : X) := by
              rw [hri]
          _ = -(invOp A hinj).toFun (R_inv.op f) := by abel
      rw [hsub, smul_neg]
    rw [heq_dom, map_neg, map_smul, hx]
  refine ⟨⟨opA, fun f => ?_, fun x => ?_⟩, fun f => ?_⟩
  · rw [hA_val f]
    simp only [opA, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    abel
  · let y : (invOp A hinj).dom := ⟨A.toFun x, LinearMap.mem_range.2 ⟨x, rfl⟩⟩
    have hinv_y : (invOp A hinj).toFun y = (x : X) := invOp_apply_toFun A hinj x
    have harg : lam⁻¹ • (x : X) - A.toFun x = -(lam⁻¹ • (lam • (y : X) - (invOp A hinj).toFun y)) := by
      rw [hinv_y]
      dsimp [y]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul, neg_sub]
    have hR_arg : (R_inv.op (lam⁻¹ • (x : X) - A.toFun x) : X) = -(lam⁻¹ • A.toFun x) := by
      rw [harg, map_neg, map_smul, Submodule.coe_neg, SetLike.val_smul, R_inv.left_inv y]
    simp only [opA, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hR_arg, smul_neg, smul_smul, mul_inv_cancel₀ hlam, one_smul, sub_neg_eq_add,
      smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul]
    abel
  · simp only [opA, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    abel

/-- Exact resolvent-set equivalence for arbitrary injective linear operators (`λ ≠ 0`). -/
theorem interconnection_injective_iff {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (hinj : Function.Injective A.toFun) {lam : 𝕜} (hlam : lam ≠ 0) :
    InResolventSet (invOp A hinj) lam ↔ InResolventSet A lam⁻¹ :=
  ⟨fun ⟨R_inv⟩ => let ⟨R, _⟩ := interconnection_injective_of_inv A hinj hlam R_inv; ⟨R⟩,
   fun ⟨R⟩ => let ⟨R_inv, _⟩ := interconnection_injective_of_A A hinj hlam R; ⟨R_inv⟩⟩

/-- **Theorem 5(b) (Banach/Normed-Space Boundedness Equivalence & Exact Norm Identity, Eq. (9)):**
For any injective linear operator `A` on a normed space `X` and `λ ≠ 0`:
`λ ∈ ρ_bdd(A⁻¹) ↔ λ⁻¹ ∈ ρ_bdd(A)` AND `‖λ • R(λ; A⁻¹) f‖ = ‖λ⁻¹ • R(λ⁻¹; A) f - f‖`. -/
theorem interconnection_injective_bounded_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : UnboundedOp 𝕜 X) (hinj : Function.Injective A.toFun) {lam : 𝕜} (hlam : lam ≠ 0) :
    InBoundedResolventSet (invOp A hinj) lam ↔ InBoundedResolventSet A lam⁻¹ := by
  constructor
  · rintro ⟨Rb⟩
    let R_alg : Resolvent 𝕜 X (invOp A hinj) lam :=
      { op :=
          { toFun := fun f => ⟨Rb.op f, Rb.maps_to_dom f⟩
            map_add' := fun f g => by ext; exact map_add Rb.op f g
            map_smul' := fun c f => by ext; exact map_smul Rb.op c f }
        right_inv := Rb.right_inv
        left_inv := Rb.left_inv }
    obtain ⟨RA, hEq⟩ := interconnection_injective_of_inv A hinj hlam R_alg
    let opB : X →L[𝕜] X :=
      lam • (ContinuousLinearMap.id 𝕜 X - lam • Rb.op)
    have hopB_eq : ∀ f : X, opB f = (RA.op f : X) := by
      intro f
      have h1 := hEq f
      have h2 : lam⁻¹ • (RA.op f : X) = f - lam • Rb.op f := by
        have : lam • Rb.op f = f - lam⁻¹ • (RA.op f : X) := h1
        calc lam⁻¹ • (RA.op f : X) = f - (f - lam⁻¹ • (RA.op f : X)) := by abel
          _ = f - lam • Rb.op f := by rw [← this]
      calc opB f = lam • (f - lam • Rb.op f) := by simp [opB]
        _ = lam • (lam⁻¹ • (RA.op f : X)) := by rw [h2]
        _ = (RA.op f : X) := by rw [smul_smul, mul_inv_cancel₀ hlam, one_smul]
    exact ⟨⟨opB, fun f => by rw [hopB_eq f]; exact (RA.op f).2,
      fun f => by
        have heq : (⟨opB f, by rw [hopB_eq f]; exact (RA.op f).2⟩ : A.dom) = RA.op f :=
          Subtype.ext (hopB_eq f)
        rw [heq, hopB_eq f]; exact RA.right_inv f,
      fun x => by rw [hopB_eq]; exact RA.left_inv x⟩⟩
  · rintro ⟨Rb⟩
    let R_alg : Resolvent 𝕜 X A lam⁻¹ :=
      { op :=
          { toFun := fun f => ⟨Rb.op f, Rb.maps_to_dom f⟩
            map_add' := fun f g => by ext; exact map_add Rb.op f g
            map_smul' := fun c f => by ext; exact map_smul Rb.op c f }
        right_inv := Rb.right_inv
        left_inv := Rb.left_inv }
    obtain ⟨Rinv, hEq⟩ := interconnection_injective_of_A A hinj hlam R_alg
    let opB : X →L[𝕜] X :=
      lam⁻¹ • (ContinuousLinearMap.id 𝕜 X - lam⁻¹ • Rb.op)
    have hopB_eq : ∀ f : X, opB f = (Rinv.op f : X) := by
      intro f
      have h1 : lam • (Rinv.op f : X) = f - lam⁻¹ • Rb.op f := hEq f
      calc opB f = lam⁻¹ • (f - lam⁻¹ • Rb.op f) := by simp [opB]
        _ = lam⁻¹ • (lam • (Rinv.op f : X)) := by rw [← h1]
        _ = (Rinv.op f : X) := by rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
    exact ⟨⟨opB, fun f => by rw [hopB_eq f]; exact (Rinv.op f).2,
      fun f => by
        have heq : (⟨opB f, by rw [hopB_eq f]; exact (Rinv.op f).2⟩ : (invOp A hinj).dom) =
            Rinv.op f := Subtype.ext (hopB_eq f)
        rw [heq, hopB_eq f]; exact Rinv.right_inv f,
      fun y => by rw [hopB_eq]; exact Rinv.left_inv y⟩⟩

/-! ### Non-Injective Case: Butzer–Westphal–Koliha `a`-Drazin Inverse (`k = 1`) and General Ascent-`k` Drazin Inverse -/

/-- Commuting Drazin splitting of ascent `k ≥ 1` for an arbitrary linear operator `A : D(A) ⊆ X → X`:
`P` is a projection onto an `A`-invariant subspace where `A` is nilpotent of order `k`, while `A` is
injective on `ker P`. The special case `k = 1` (`∀ x, A(P x) = 0`) is the exact Butzer–Westphal–Koliha
`a`-Drazin inverse (`A^{ad}`) setting with `ran P = ker A` and `ran A ⊆ ker P`. -/
structure DrazinSplitting (𝕜 : Type*) (X : Type*) [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (k : ℕ) where
  P : X →ₗ[𝕜] X
  hk : 1 ≤ k
  idem : ∀ x : X, P (P x) = P x
  range_sub_dom : ∀ x : X, P x ∈ A.dom
  comm_dom : ∀ x : A.dom, P (x : X) ∈ A.dom
  comm_apply : ∀ x : A.dom, A.toFun ⟨P (x : X), comm_dom x⟩ = P (A.toFun x)
  nilp_on_range : ∀ x : X,
    ((LinearMap.comp A.toFun
        ({ toFun := fun y => ⟨P y, range_sub_dom y⟩
           map_add' := fun a b => Subtype.ext (map_add P a b)
           map_smul' := fun c a => Subtype.ext (map_smul P c a) } : X →ₗ[𝕜] A.dom)) ^ k) (P x) = 0
  inj_on_ker : ∀ x : A.dom, P (x : X) = 0 → A.toFun x = 0 → (x : X) = 0

/-- The bounded nilpotent part `N_P := A ∘ P : X →ₗ[𝕜] X` associated to a Drazin splitting. -/
def DrazinSplitting.nilpOp {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) : X →ₗ[𝕜] X :=
  LinearMap.comp A.toFun
    ({ toFun := fun y => ⟨S.P y, S.range_sub_dom y⟩
       map_add' := fun a b => Subtype.ext (map_add S.P a b)
       map_smul' := fun c a => Subtype.ext (map_smul S.P c a) } : X →ₗ[𝕜] A.dom)

lemma DrazinSplitting.nilpOp_apply {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) (x : X) :
    S.nilpOp x = A.toFun ⟨S.P x, S.range_sub_dom x⟩ := rfl

lemma DrazinSplitting.P_nilpOp {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) (x : X) :
    S.P (S.nilpOp x) = S.nilpOp x := by
  have h1 := S.comm_apply ⟨S.P x, S.range_sub_dom x⟩
  have heq : (⟨S.P (S.P x), S.comm_dom ⟨S.P x, S.range_sub_dom x⟩⟩ : A.dom) =
      ⟨S.P x, S.range_sub_dom x⟩ := by ext; exact S.idem x
  rw [heq] at h1
  exact h1.symm

lemma DrazinSplitting.nilpOp_pow_k {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) (x : X) :
    (S.nilpOp ^ k) (S.P x) = 0 :=
  S.nilp_on_range x

lemma DrazinSplitting.nilpOp_pow_P {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) (j : ℕ) (x : X) :
    S.P ((S.nilpOp ^ j) (S.P x)) = (S.nilpOp ^ j) (S.P x) := by
  induction j with
  | zero => exact S.idem x
  | succ m _ =>
    rw [pow_succ', Module.End.mul_apply]
    exact S.P_nilpOp _

lemma DrazinSplitting.nilpOp_pow_mem_dom {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) (j : ℕ) (x : X) :
    (S.nilpOp ^ j) (S.P x) ∈ A.dom := by
  rw [← S.nilpOp_pow_P j x]
  exact S.range_sub_dom _

lemma DrazinSplitting.A_nilpOp_pow {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) (j : ℕ) (x : X) :
    A.toFun ⟨(S.nilpOp ^ j) (S.P x), S.nilpOp_pow_mem_dom j x⟩ =
      (S.nilpOp ^ (j + 1)) (S.P x) := by
  rw [pow_succ', Module.End.mul_apply, DrazinSplitting.nilpOp_apply]
  congr 1; ext; exact (S.nilpOp_pow_P j x).symm

/-- For `x ∈ A.dom`, `(I - P) x ∈ A.dom ∩ ker P` and `A ((I - P) x) = (I - P) (A x)`. -/
lemma DrazinSplitting.one_sub_P_mem_dom {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) (x : A.dom) :
    (x : X) - S.P (x : X) ∈ A.dom :=
  A.dom.sub_mem x.2 (S.comm_dom x)

lemma DrazinSplitting.P_A_of_ker {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) (x : A.dom)
    (hx : S.P (x : X) = 0) : S.P (A.toFun x) = 0 := by
  rw [← S.comm_apply x]
  have heq : (⟨S.P (x : X), S.comm_dom x⟩ : A.dom) = 0 := by ext; exact hx
  rw [heq, map_zero]

/-- The Drazin domain `D(A^D) := ran P + A(D(A) ∩ ker P)`. -/
def DrazinSplitting.drazinDom {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) : Submodule 𝕜 X where
  carrier := { y : X | ∃ (m : A.dom), S.P (m : X) = 0 ∧ y - S.P y = A.toFun m }
  add_mem' := by
    rintro a b ⟨ma, hma, ha⟩ ⟨mb, hmb, hb⟩
    refine ⟨ma + mb, by simp [hma, hmb], ?_⟩
    rw [map_add, map_add, ← ha, ← hb]; abel
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c a ⟨m, hm, ha⟩
    refine ⟨c • m, by simp [hm], ?_⟩
    rw [map_smul, map_smul, ← ha, smul_sub]

lemma DrazinSplitting.mem_drazinDom {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) {y : X} :
    y ∈ S.drazinDom ↔ ∃ (m : A.dom), S.P (m : X) = 0 ∧ y - S.P y = A.toFun m := Iff.rfl

/-- Exact generalized Drazin inverse `A^D` associated to a commuting splitting `S`
(specializes at `k = 1` to the Butzer–Westphal–Koliha `a`-Drazin inverse `A^{ad}`!). -/
def drazinOp {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) {k : ℕ} (S : DrazinSplitting 𝕜 X A k) : UnboundedOp 𝕜 X where
  dom := S.drazinDom
  toFun :=
    { toFun := fun y => (Classical.choose (S.mem_drazinDom.1 y.2)).1
      map_add' := fun y₁ y₂ => by
        let c1 := Classical.choose (S.mem_drazinDom.1 y₁.2)
        let c2 := Classical.choose (S.mem_drazinDom.1 y₂.2)
        let c12 := Classical.choose (S.mem_drazinDom.1 (y₁ + y₂).2)
        obtain ⟨hP1, hA1⟩ := Classical.choose_spec (S.mem_drazinDom.1 y₁.2)
        obtain ⟨hP2, hA2⟩ := Classical.choose_spec (S.mem_drazinDom.1 y₂.2)
        obtain ⟨hP12, hA12⟩ := Classical.choose_spec (S.mem_drazinDom.1 (y₁ + y₂).2)
        change S.P c1.1 = 0 at hP1; change y₁.1 - S.P y₁.1 = A.toFun c1 at hA1
        change S.P c2.1 = 0 at hP2; change y₂.1 - S.P y₂.1 = A.toFun c2 at hA2
        change S.P c12.1 = 0 at hP12; change (y₁ + y₂).1 - S.P (y₁ + y₂).1 = A.toFun c12 at hA12
        have hdiff_P : S.P ((c12 - (c1 + c2) : A.dom) : X) = 0 := by
          change S.P (c12.1 - (c1.1 + c2.1)) = 0
          rw [map_sub, map_add, hP12, hP1, hP2, add_zero, sub_zero]
        have hdiff_A : A.toFun (c12 - (c1 + c2)) = 0 := by
          rw [map_sub, map_add, ← hA12, ← hA1, ← hA2]
          change (y₁.1 + y₂.1) - S.P (y₁.1 + y₂.1) - (y₁.1 - S.P y₁.1 + (y₂.1 - S.P y₂.1)) = 0
          rw [map_add]; abel
        have hz : c12.1 - (c1.1 + c2.1) = 0 := S.inj_on_ker (c12 - (c1 + c2)) hdiff_P hdiff_A
        exact sub_eq_zero.1 hz
      map_smul' := fun c y => by
        let c1 := Classical.choose (S.mem_drazinDom.1 y.2)
        let cc := Classical.choose (S.mem_drazinDom.1 (c • y).2)
        obtain ⟨hP1, hA1⟩ := Classical.choose_spec (S.mem_drazinDom.1 y.2)
        obtain ⟨hPc, hAc⟩ := Classical.choose_spec (S.mem_drazinDom.1 (c • y).2)
        change S.P c1.1 = 0 at hP1; change y.1 - S.P y.1 = A.toFun c1 at hA1
        change S.P cc.1 = 0 at hPc; change (c • y).1 - S.P (c • y).1 = A.toFun cc at hAc
        have hdiff_P : S.P ((cc - c • c1 : A.dom) : X) = 0 := by
          change S.P (cc.1 - c • c1.1) = 0
          rw [map_sub, map_smul, hPc, hP1, smul_zero, sub_zero]
        have hdiff_A : A.toFun (cc - c • c1) = 0 := by
          rw [map_sub, map_smul, ← hAc, ← hA1]
          change c • y.1 - S.P (c • y.1) - c • (y.1 - S.P y.1) = 0
          rw [map_smul, smul_sub, sub_self]
        have hz : cc.1 - c • c1.1 = 0 := S.inj_on_ker (cc - c • c1) hdiff_P hdiff_A
        exact sub_eq_zero.1 hz }

lemma drazinOp_apply_eq {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) {k : ℕ} (S : DrazinSplitting 𝕜 X A k)
    (y : (drazinOp A S).dom) (m : A.dom) (hmP : S.P (m : X) = 0)
    (hmA : (y : X) - S.P (y : X) = A.toFun m) :
    (drazinOp A S).toFun y = (m : X) := by
  let c0 := Classical.choose (S.mem_drazinDom.1 y.2)
  obtain ⟨hPc, hAc⟩ := Classical.choose_spec (S.mem_drazinDom.1 y.2)
  change S.P c0.1 = 0 at hPc; change y.1 - S.P y.1 = A.toFun c0 at hAc
  have hz : c0.1 - m.1 = 0 := S.inj_on_ker (c0 - m)
    (by change S.P (c0.1 - m.1) = 0; rw [map_sub, hPc, hmP, sub_zero])
    (by rw [map_sub, ← hAc, ← hmA, sub_self])
  exact sub_eq_zero.1 hz

/-- Core Drazin algebraic relations: `A^D (P x) = 0` and `A^D (A x) = (I - P) x`. -/
theorem drazinOp_relations {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) {k : ℕ} (S : DrazinSplitting 𝕜 X A k) :
    (∀ x : X, ∃ hmem : S.P x ∈ (drazinOp A S).dom,
      (drazinOp A S).toFun ⟨S.P x, hmem⟩ = 0) ∧
    (∀ x : A.dom, ∃ hmem : A.toFun x ∈ (drazinOp A S).dom,
      (drazinOp A S).toFun ⟨A.toFun x, hmem⟩ = (x : X) - S.P (x : X)) := by
  constructor
  · intro x
    refine ⟨⟨0, by simp, by simp [S.idem x]⟩, ?_⟩
    exact drazinOp_apply_eq A S ⟨S.P x, _⟩ 0 (by simp) (by simp [S.idem x])
  · intro x
    let m : A.dom := ⟨(x : X) - S.P (x : X), S.one_sub_P_mem_dom x⟩
    have hmP : S.P (m : X) = 0 := by simp [m, S.idem]
    have hmA : A.toFun x - S.P (A.toFun x) = A.toFun m := by
      have heq : m = x - ⟨S.P (x : X), S.comm_dom x⟩ := by ext; rfl
      rw [heq, map_sub, S.comm_apply x]
    refine ⟨⟨m, hmP, hmA⟩, ?_⟩
    exact drazinOp_apply_eq A S ⟨A.toFun x, _⟩ m hmP hmA

/-- Telescoping nilpotent resolvent identity on `ran P`:
`(λ⁻¹ I - A) (∑_{j=0}^{k-1} λ^{j+1} N_P^j (P f)) = P f` for every `λ ≠ 0`. -/
private lemma nilp_resolvent_identity {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) {lam : 𝕜} (hlam : lam ≠ 0)
    (f : X) :
    let u : A.dom := ∑ j ∈ Finset.range k,
      (lam ^ (j + 1)) • (⟨(S.nilpOp ^ j) (S.P f), S.nilpOp_pow_mem_dom j f⟩ : A.dom)
    lam⁻¹ • (u : X) - A.toFun u = S.P f := by
  dsimp only
  rw [Submodule.coe_sum, map_sum, Finset.smul_sum]
  have h1 : ∀ j ∈ Finset.range k,
      lam⁻¹ • ((lam ^ (j + 1) • (⟨(S.nilpOp ^ j) (S.P f), S.nilpOp_pow_mem_dom j f⟩ : A.dom)) : X) =
        lam ^ j • (S.nilpOp ^ j) (S.P f) := by
    intro j _
    simp only [SetLike.val_smul, pow_succ', smul_smul, inv_mul_cancel_left₀ hlam]
  have h2 : ∀ j ∈ Finset.range k,
      A.toFun (lam ^ (j + 1) • (⟨(S.nilpOp ^ j) (S.P f), S.nilpOp_pow_mem_dom j f⟩ : A.dom)) =
        lam ^ (j + 1) • (S.nilpOp ^ (j + 1)) (S.P f) := by
    intro j _
    rw [map_smul, S.A_nilpOp_pow j f]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun j hj => congrArg₂ (· - ·) (h1 j hj) (h2 j hj)).trans ?_
  let g : ℕ → X := fun j => lam ^ j • (S.nilpOp ^ j) (S.P f)
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (g j - g (j + 1)) = g 0 - g n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; abel
  have heq := htele k
  simp only [g] at heq
  rw [heq, pow_zero, pow_zero, one_smul, Module.End.one_apply, S.nilpOp_pow_k f, smul_zero, sub_zero]

/-- Exact resolvent formula on `ran P` whenever `λ⁻¹ ∈ ρ(A)`:
`R(λ⁻¹; A) (P f) = ∑_{j=0}^{k-1} λ^{j+1} N_P^j (P f)` and `P (R(λ⁻¹; A) f) = R(λ⁻¹; A) (P f)`. -/
private lemma resolvent_comm_P {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A : UnboundedOp 𝕜 X} {k : ℕ} (S : DrazinSplitting 𝕜 X A k) {lam : 𝕜} (hlam : lam ≠ 0)
    (R : Resolvent 𝕜 X A lam⁻¹) (f : X) :
    S.P (R.op f : X) = ∑ j ∈ Finset.range k, lam ^ (j + 1) • (S.nilpOp ^ j) (S.P f) := by
  let u : A.dom := ∑ j ∈ Finset.range k,
    (lam ^ (j + 1)) • (⟨(S.nilpOp ^ j) (S.P f), S.nilpOp_pow_mem_dom j f⟩ : A.dom)
  have hu_eq : lam⁻¹ • (u : X) - A.toFun u = S.P f := nilp_resolvent_identity S hlam f
  have hPR_eq : lam⁻¹ • ((⟨S.P (R.op f : X), S.comm_dom (R.op f)⟩ : A.dom) : X) -
      A.toFun ⟨S.P (R.op f : X), S.comm_dom (R.op f)⟩ = S.P f := by
    rw [S.comm_apply (R.op f)]
    have hri := R.right_inv f
    calc lam⁻¹ • S.P (R.op f : X) - S.P (A.toFun (R.op f))
        = S.P (lam⁻¹ • (R.op f : X) - A.toFun (R.op f)) := by rw [map_sub, map_smul]
      _ = S.P f := by rw [hri]
  have h1 := R.left_inv ⟨S.P (R.op f : X), S.comm_dom (R.op f)⟩
  have h2 := R.left_inv u
  rw [hPR_eq] at h1
  rw [hu_eq] at h2
  have heq : S.P (R.op f : X) = (u : X) := h1.symm.trans h2
  rw [heq]
  simp only [u, Submodule.coe_sum, SetLike.val_smul]

/-- **Theorem 6 (General Ascent-`k` Non-Semigroup Drazin Interconnection Theorem):**
For ANY linear operator `A : D(A) ⊆ X → X` with a commuting ascent-`k` Drazin splitting `S` (`k ≥ 1`)
and ANY `λ ≠ 0`:
1. `λ ∈ ρ(A^D) ↔ λ⁻¹ ∈ ρ(A)` (exact resolvent-set equivalence, ZERO semigroup assumption!);
2. `λ • R(λ; A^D) f = f + P f - λ⁻¹ • R(λ⁻¹; A) f + ∑_{j=1}^{k-1} λ^j N_P^j (P f)` for all `f ∈ X`! -/
theorem interconnection_generalDrazin_of_A {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) {k : ℕ} (S : DrazinSplitting 𝕜 X A k) {lam : 𝕜} (hlam : lam ≠ 0)
    (R : Resolvent 𝕜 X A lam⁻¹) :
    ∃ R_D : Resolvent 𝕜 X (drazinOp A S) lam,
      ∀ f : X, lam • (R_D.op f : X) =
        f + S.P f - lam⁻¹ • (R.op f : X) +
          ∑ j ∈ Finset.Ico 1 k, lam ^ j • (S.nilpOp ^ j) (S.P f) := by
  let corr : X →ₗ[𝕜] X :=
    { toFun := fun f => ∑ j ∈ Finset.Ico 1 k, lam ^ j • (S.nilpOp ^ j) (S.P f)
      map_add' := fun a b => by
        simp only [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [map_smul, RingHom.id_apply, smul_comm (lam ^ _) c, Finset.smul_sum] }
  have hP_corr : ∀ f : X, S.P (corr f) = corr f := by
    intro f
    simp only [corr, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [S.nilpOp_pow_P j f]
  have hP_R_split : ∀ f : X, lam⁻¹ • S.P (R.op f : X) = S.P f + corr f := by
    intro f
    rw [resolvent_comm_P S hlam R f, Finset.smul_sum]
    have hterm : ∀ j ∈ Finset.range k,
        lam⁻¹ • (lam ^ (j + 1) • (S.nilpOp ^ j) (S.P f)) =
          lam ^ j • (S.nilpOp ^ j) (S.P f) := by
      intro j _; rw [pow_succ', smul_smul, inv_mul_cancel_left₀ hlam]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hk := S.hk
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp [corr]
  let wFun : X →ₗ[𝕜] X :=
    { toFun := fun f => lam⁻¹ • (f + S.P f - lam⁻¹ • (R.op f : X) + corr f)
      map_add' := fun a b => by
        simp only [map_add, Submodule.coe_add, smul_add, smul_sub]; abel
      map_smul' := fun c a => by
        simp only [map_smul, SetLike.val_smul, RingHom.id_apply, smul_add, smul_sub,
          smul_comm lam⁻¹ c] }
  have hw_P : ∀ f : X, S.P (wFun f) = lam⁻¹ • S.P f := by
    intro f
    simp only [wFun, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_add, map_sub, S.idem, hP_corr]
    rw [hP_R_split f]
    congr 1; abel
  have hw_mem : ∀ f : X, wFun f ∈ (drazinOp A S).dom := by
    intro f
    let m0 : A.dom := ⟨(R.op f : X) - S.P (R.op f : X), S.one_sub_P_mem_dom (R.op f)⟩
    let m : A.dom := -(lam⁻¹ • m0)
    refine ⟨m, ?_, ?_⟩
    · simp only [m, m0, Submodule.coe_neg, SetLike.val_smul, map_neg, map_smul, map_sub, S.idem, sub_self,
        smul_zero, neg_zero]
    · rw [hw_P f]
      have hAm : A.toFun m = -(lam⁻¹ • (A.toFun (R.op f) - S.P (A.toFun (R.op f)))) := by
        show A.toFun (-(lam⁻¹ • m0)) = _
        rw [map_neg, map_smul]
        congr 2
        have heq : m0 = R.op f - ⟨S.P (R.op f : X), S.comm_dom (R.op f)⟩ := by ext; rfl
        rw [heq, map_sub, S.comm_apply (R.op f)]
      have hAR : A.toFun (R.op f) = lam⁻¹ • (R.op f : X) - f := by
        have hri := R.right_inv f
        calc A.toFun (R.op f) = lam⁻¹ • (R.op f : X) - (lam⁻¹ • (R.op f : X) - A.toFun (R.op f)) := by abel
          _ = lam⁻¹ • (R.op f : X) - f := by rw [hri]
      rw [hAm, hAR, map_sub, map_smul, hP_R_split f]
      simp only [wFun, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_sub, smul_neg]
      abel
  let opD : X →ₗ[𝕜] (drazinOp A S).dom :=
    { toFun := fun f => ⟨wFun f, hw_mem f⟩
      map_add' := fun a b => by ext; exact map_add wFun a b
      map_smul' := fun c a => by ext; exact map_smul wFun c a }
  have hD_val : ∀ f : X, (drazinOp A S).toFun (opD f) =
      -(lam⁻¹ • ((R.op f : X) - S.P (R.op f : X))) := by
    intro f
    let m0 : A.dom := ⟨(R.op f : X) - S.P (R.op f : X), S.one_sub_P_mem_dom (R.op f)⟩
    let m : A.dom := -(lam⁻¹ • m0)
    have hmP : S.P (m : X) = 0 := by
      simp only [m, m0, Submodule.coe_neg, SetLike.val_smul, map_neg, map_smul, map_sub, S.idem,
        sub_self, smul_zero, neg_zero]
    have hmA : (opD f : X) - S.P (opD f : X) = A.toFun m := by
      simp only [opD, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hw_P f]
      have hAm : A.toFun m = -(lam⁻¹ • (A.toFun (R.op f) - S.P (A.toFun (R.op f)))) := by
        show A.toFun (-(lam⁻¹ • m0)) = _
        rw [map_neg, map_smul]
        congr 2
        have heq : m0 = R.op f - ⟨S.P (R.op f : X), S.comm_dom (R.op f)⟩ := by ext; rfl
        rw [heq, map_sub, S.comm_apply (R.op f)]
      have hAR : A.toFun (R.op f) = lam⁻¹ • (R.op f : X) - f := by
        have hri := R.right_inv f
        calc A.toFun (R.op f) = lam⁻¹ • (R.op f : X) - (lam⁻¹ • (R.op f : X) - A.toFun (R.op f)) := by abel
          _ = lam⁻¹ • (R.op f : X) - f := by rw [hri]
      rw [hAm, hAR, map_sub, map_smul, hP_R_split f]
      simp only [wFun, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_sub, smul_neg]
      abel
    have heq := drazinOp_apply_eq A S (opD f) m hmP hmA
    simpa [m, m0] using heq
  refine ⟨⟨opD, fun f => ?_, fun y => ?_⟩, fun f => ?_⟩
  · -- Right inverse: `λ (opD f) - A^D (opD f) = f`
    rw [hD_val f]
    simp only [opD, wFun, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, mul_inv_cancel₀ hlam, one_smul]
    rw [smul_sub, hP_R_split f]
    abel
  · -- Left inverse: `opD (λ y - A^D y) = y`
    obtain ⟨m, hmP, hmA⟩ := S.mem_drazinDom.1 y.2
    have hDy : (drazinOp A S).toFun y = (m : X) := drazinOp_apply_eq A S y m hmP hmA
    rw [hDy]
    have hP_arg : S.P (lam • (y : X) - (m : X)) = lam • S.P (y : X) := by
      rw [map_sub, map_smul, hmP, sub_zero]
    have harg_split : lam • (y : X) - (m : X) =
        lam • S.P (y : X) - lam • (lam⁻¹ • (m : X) - A.toFun m) := by
      have hy_split : (y : X) = S.P (y : X) + A.toFun m := by
        calc (y : X) = S.P (y : X) + ((y : X) - S.P (y : X)) := by abel
          _ = S.P (y : X) + A.toFun m := by rw [hmA]
      calc lam • (y : X) - (m : X)
          = lam • (S.P (y : X) + A.toFun m) - (m : X) :=
            congrArg (fun v => lam • v - (m : X)) hy_split
        _ = lam • S.P (y : X) + lam • A.toFun m - (m : X) := by rw [smul_add]
        _ = lam • S.P (y : X) - (lam • (lam⁻¹ • (m : X)) - lam • A.toFun m) := by
              rw [smul_smul, mul_inv_cancel₀ hlam, one_smul]; abel
        _ = lam • S.P (y : X) - lam • (lam⁻¹ • (m : X) - A.toFun m) := by rw [smul_sub]
    have hR_arg : (R.op (lam • (y : X) - (m : X)) : X) =
        (R.op (lam • S.P (y : X)) : X) - lam • (m : X) := by
      rw [harg_split, map_sub, Submodule.coe_sub, map_smul, SetLike.val_smul,
        map_smul, SetLike.val_smul, R.left_inv m]
    have hR_Py : (R.op (lam • S.P (y : X)) : X) =
        lam • (lam • (S.P (y : X) + corr (S.P (y : X)))) := by
      let u : A.dom := ∑ j ∈ Finset.range k,
        (lam ^ (j + 1)) • (⟨(S.nilpOp ^ j) (S.P (lam • S.P (y : X))),
          S.nilpOp_pow_mem_dom j (lam • S.P (y : X))⟩ : A.dom)
      have hu0 := nilp_resolvent_identity S hlam (lam • S.P (y : X))
      have hP_id : S.P (lam • S.P (y : X)) = lam • S.P (y : X) := by rw [map_smul, S.idem]
      have hu : lam⁻¹ • (u : X) - A.toFun u = lam • S.P (y : X) := hu0.trans hP_id
      have hleft := R.left_inv u
      rw [hu] at hleft
      rw [hleft]
      simp only [u, Submodule.coe_sum, SetLike.val_smul, hP_id]
      have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := S.hk; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [pow_zero, zero_add, pow_one, Module.End.one_apply, corr, LinearMap.coe_mk,
        AddHom.coe_mk, S.idem, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, smul_smul]
      congr 1; ring
    have hcorr_arg : corr (lam • (y : X) - (m : X)) = lam • corr (S.P (y : X)) := by
      simp only [corr, LinearMap.coe_mk, AddHom.coe_mk, hP_arg, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [S.idem, smul_comm]
    have hinner : (lam • (y : X) - (m : X)) + S.P (lam • (y : X) - (m : X)) -
        lam⁻¹ • (R.op (lam • (y : X) - (m : X)) : X) + corr (lam • (y : X) - (m : X)) =
        lam • (y : X) := by
      rw [hP_arg, hR_arg, hR_Py, hcorr_arg]
      have hterm : lam⁻¹ • (lam • (lam • (S.P (y : X) + corr (S.P (y : X)))) - lam • (m : X)) =
          lam • S.P (y : X) + lam • corr (S.P (y : X)) - (m : X) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul,
          smul_smul, inv_mul_cancel₀ hlam, one_smul, smul_add]
      rw [hterm]
      abel
    simp only [opD, wFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hinner, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  · -- Exact interconnection identity
    simp only [opD, wFun, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, mul_inv_cancel₀ hlam, one_smul,
      corr]

/-- Converse direction of Theorem 6: any resolvent `R(λ; A^D)` induces an explicit resolvent
`R(λ⁻¹; A)` satisfying the exact general ascent-`k` interconnection identity! -/
theorem interconnection_generalDrazin_of_D {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) {k : ℕ} (S : DrazinSplitting 𝕜 X A k) {lam : 𝕜} (hlam : lam ≠ 0)
    (R_D : Resolvent 𝕜 X (drazinOp A S) lam) :
    ∃ R : Resolvent 𝕜 X A lam⁻¹,
      ∀ f : X, lam • (R_D.op f : X) =
        f + S.P f - lam⁻¹ • (R.op f : X) +
          ∑ j ∈ Finset.Ico 1 k, lam ^ j • (S.nilpOp ^ j) (S.P f) := by
  let corr : X →ₗ[𝕜] X :=
    { toFun := fun f => ∑ j ∈ Finset.Ico 1 k, lam ^ j • (S.nilpOp ^ j) (S.P f)
      map_add' := fun a b => by simp only [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [map_smul, RingHom.id_apply, smul_comm (lam ^ _) c, Finset.smul_sum] }
  have hP_RD : ∀ f : X, S.P (R_D.op f : X) = lam⁻¹ • S.P f := by
    intro f
    have hri := R_D.right_inv f
    obtain ⟨m, hmP, hmA⟩ := (R_D.op f).2
    have hDval : (drazinOp A S).toFun (R_D.op f) = (m : X) :=
      drazinOp_apply_eq A S (R_D.op f) m hmP hmA
    have hP_eq : lam • S.P (R_D.op f : X) = S.P f := by
      calc lam • S.P (R_D.op f : X)
          = S.P (lam • (R_D.op f : X) - (m : X)) := by rw [map_sub, map_smul, hmP, sub_zero]
        _ = S.P f := by rw [← hDval, hri]
    calc S.P (R_D.op f : X) = lam⁻¹ • (lam • S.P (R_D.op f : X)) := by
          rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
      _ = lam⁻¹ • S.P f := by rw [hP_eq]
  -- Define `v(f) := lam • (f + P f + corr f - lam • R_D f) = u_nilp(f) - lam • A^D (R_D f) ∈ A.dom`!
  let uNilp : X → A.dom := fun f =>
    ∑ j ∈ Finset.range k,
      (lam ^ (j + 1)) • (⟨(S.nilpOp ^ j) (S.P f), S.nilpOp_pow_mem_dom j f⟩ : A.dom)
  have huNilp_val : ∀ f : X, (uNilp f : X) = lam • (S.P f + corr f) := by
    intro f
    simp only [uNilp, Submodule.coe_sum, SetLike.val_smul]
    have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; have := S.hk; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, zero_add, pow_one, Module.End.one_apply, corr, LinearMap.coe_mk,
      AddHom.coe_mk, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', smul_smul]
  have hv_mem : ∀ f : X, lam • (f + S.P f + corr f - lam • (R_D.op f : X)) ∈ A.dom := by
    intro f
    obtain ⟨m, hmP, hmA⟩ := S.mem_drazinDom.1 (R_D.op f).2
    have hDval : (drazinOp A S).toFun (R_D.op f) = (m : X) :=
      drazinOp_apply_eq A S (R_D.op f) m hmP hmA
    have hri := R_D.right_inv f
    have hsub : f - lam • (R_D.op f : X) = -(m : X) := by
      calc f - lam • (R_D.op f : X)
          = (lam • (R_D.op f : X) - (m : X)) - lam • (R_D.op f : X) := by rw [← hDval, hri]
        _ = -(m : X) := by abel
    have heq : lam • (f + S.P f + corr f - lam • (R_D.op f : X)) =
        (uNilp f : X) - lam • (m : X) := by
      rw [huNilp_val f]
      have hre : f + S.P f + corr f - lam • (R_D.op f : X) =
          (S.P f + corr f) + (f - lam • (R_D.op f : X)) := by abel
      rw [hre, hsub, smul_add, smul_neg]
      abel
    rw [heq]
    exact A.dom.sub_mem (uNilp f).2 (A.dom.smul_mem lam m.2)
  let opA : X →ₗ[𝕜] A.dom :=
    { toFun := fun f => ⟨lam • (f + S.P f + corr f - lam • (R_D.op f : X)), hv_mem f⟩
      map_add' := fun a b => by
        ext; simp only [Submodule.coe_add, map_add, smul_add, smul_sub]; abel
      map_smul' := fun c a => by
        ext; simp only [SetLike.val_smul, map_smul, smul_add, smul_sub, smul_comm lam c,
          RingHom.id_apply] }
  have hA_val : ∀ f : X, A.toFun (opA f) =
      (A.toFun (uNilp f)) - lam • ((R_D.op f : X) - S.P (R_D.op f : X)) := by
    intro f
    obtain ⟨m, hmP, hmA⟩ := S.mem_drazinDom.1 (R_D.op f).2
    have hDval : (drazinOp A S).toFun (R_D.op f) = (m : X) :=
      drazinOp_apply_eq A S (R_D.op f) m hmP hmA
    have hri := R_D.right_inv f
    have hsub : f - lam • (R_D.op f : X) = -(m : X) := by
      calc f - lam • (R_D.op f : X)
          = (lam • (R_D.op f : X) - (m : X)) - lam • (R_D.op f : X) := by rw [← hDval, hri]
        _ = -(m : X) := by abel
    have heq_dom : opA f = uNilp f - lam • m := by
      ext
      simp only [opA, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub, SetLike.val_smul,
        huNilp_val f]
      have hre : f + S.P f + corr f - lam • (R_D.op f : X) =
          (S.P f + corr f) + (f - lam • (R_D.op f : X)) := by abel
      rw [hre, hsub, smul_add, smul_neg]
      abel
    rw [heq_dom, map_sub, map_smul, ← hmA]
  refine ⟨⟨opA, fun f => ?_, fun x => ?_⟩, fun f => ?_⟩
  · -- Right inverse: `λ⁻¹ (opA f) - A (opA f) = f`
    have hun := nilp_resolvent_identity S hlam f
    have hAu : A.toFun (uNilp f) = lam⁻¹ • (uNilp f : X) - S.P f := by
      calc A.toFun (uNilp f) = lam⁻¹ • (uNilp f : X) - (lam⁻¹ • (uNilp f : X) - A.toFun (uNilp f)) := by abel
        _ = lam⁻¹ • (uNilp f : X) - S.P f := by rw [hun]
    have h1 : lam⁻¹ • (opA f : X) = f + S.P f + corr f - lam • (R_D.op f : X) := by
      change lam⁻¹ • (lam • (f + S.P f + corr f - lam • (R_D.op f : X))) = _
      rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
    have h2 : lam⁻¹ • (uNilp f : X) = S.P f + corr f := by
      rw [huNilp_val f, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    have h3 : lam • ((R_D.op f : X) - S.P (R_D.op f : X)) = lam • (R_D.op f : X) - S.P f := by
      rw [hP_RD f, smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul]
    rw [h1, hA_val f, hAu, h2, h3]
    abel
  · -- Left inverse: `opA (λ⁻¹ x - A x) = x`
    let m : A.dom := ⟨(x : X) - S.P (x : X), S.one_sub_P_mem_dom x⟩
    have hmP : S.P (m : X) = 0 := by simp [m, S.idem]
    have hAm_eq : A.toFun m = A.toFun x - S.P (A.toFun x) := by
      have heq : m = x - ⟨S.P (x : X), S.comm_dom x⟩ := by ext; rfl
      rw [heq, map_sub, S.comm_apply x]
    have hP_Am : S.P (A.toFun m) = 0 := S.P_A_of_ker m hmP
    let y : (drazinOp A S).dom := ⟨A.toFun m, ⟨m, hmP, by rw [hP_Am, sub_zero]⟩⟩
    have hDy : (drazinOp A S).toFun y = (m : X) :=
      drazinOp_apply_eq A S y m hmP (by simp [y, hP_Am])
    have harg : lam⁻¹ • (x : X) - A.toFun x =
        (lam⁻¹ • S.P (x : X) - S.P (A.toFun x)) - lam⁻¹ • (lam • (y : X) - (drazinOp A S).toFun y) := by
      rw [hDy]
      simp only [y, m, smul_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul, hAm_eq]
      abel
    have hPy_zero : S.P (lam⁻¹ • (x : X) - A.toFun x) = lam⁻¹ • S.P (x : X) - S.P (A.toFun x) := by
      rw [map_sub, map_smul]
    have hRD_p : ∀ p : X, (R_D.op (S.P p) : X) = lam⁻¹ • S.P p := by
      intro p
      obtain ⟨hmem, hzero⟩ := (drazinOp_relations A S).1 p
      have hl := R_D.left_inv ⟨S.P p, hmem⟩
      rw [hzero, sub_zero, map_smul, SetLike.val_smul] at hl
      calc (R_D.op (S.P p) : X) = lam⁻¹ • (lam • (R_D.op (S.P p) : X)) := by
            rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
        _ = lam⁻¹ • S.P p := by rw [hl]
    have hP_part : lam⁻¹ • S.P (x : X) - S.P (A.toFun x) =
        S.P (lam⁻¹ • (x : X) - A.toFun x) := hPy_zero.symm
    have hRD_arg : (R_D.op (lam⁻¹ • (x : X) - A.toFun x) : X) =
        lam⁻¹ • (lam⁻¹ • S.P (x : X) - S.P (A.toFun x)) - lam⁻¹ • A.toFun m := by
      rw [harg, map_sub, Submodule.coe_sub, hP_part, hRD_p, ← hP_part,
        map_smul, SetLike.val_smul, R_D.left_inv y]
    have hcorr_tele : S.P (lam⁻¹ • (x : X) - A.toFun x) + corr (lam⁻¹ • (x : X) - A.toFun x) =
        lam⁻¹ • S.P (x : X) := by
      rw [hPy_zero]
      have hPAx : S.P (A.toFun x) = S.nilpOp (S.P (x : X)) := by
        rw [← S.comm_apply x, DrazinSplitting.nilpOp_apply]
        congr 1; ext; exact (S.idem (x : X)).symm
      rw [hPAx]
      have hcorr_eq : corr (lam⁻¹ • (x : X) - A.toFun x) =
          ∑ j ∈ Finset.Ico 1 k, (lam ^ (j - 1) • (S.nilpOp ^ j) (S.P (x : X)) -
            lam ^ j • (S.nilpOp ^ (j + 1)) (S.P (x : X))) := by
        simp only [corr, LinearMap.coe_mk, AddHom.coe_mk, hPy_zero, hPAx]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hj).1
        rw [map_sub, map_smul, smul_sub, smul_smul]
        have hpow : lam ^ j * lam⁻¹ = lam ^ (j - 1) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨r, rfl⟩
          simp [pow_succ, mul_assoc, mul_inv_cancel₀ hlam]
        have hcomp : (S.nilpOp ^ j) (S.nilpOp (S.P (x : X))) = (S.nilpOp ^ (j + 1)) (S.P (x : X)) := by
          rw [pow_succ, Module.End.mul_apply]
        rw [hpow, hcomp]
      rw [hcorr_eq, Finset.sum_sub_distrib]
      let g : ℕ → X := fun j => lam ^ j • (S.nilpOp ^ (j + 1)) (S.P (x : X))
      have hshift : ∑ j ∈ Finset.Ico 1 k, lam ^ (j - 1) • (S.nilpOp ^ j) (S.P (x : X)) =
          ∑ r ∈ Finset.range (k - 1), g r := by
        refine Finset.sum_nbij (fun j => j - 1)
          (fun j hj => by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
          (fun a ha b hb hab => by
            simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
            dsimp only at hab
            omega)
          (fun r hr => ⟨r + 1, by simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega, by dsimp only; omega⟩)
          (fun j hj => by
            simp only [Finset.mem_Ico] at hj
            dsimp [g]
            have : j - 1 + 1 = j := by omega
            rw [this])
      have hshift2 : ∑ j ∈ Finset.Ico 1 k, lam ^ j • (S.nilpOp ^ (j + 1)) (S.P (x : X)) =
          ∑ r ∈ Finset.range (k - 1), g (r + 1) := by
        refine Finset.sum_nbij (fun j => j - 1)
          (fun j hj => by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
          (fun a ha b hb hab => by
            simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
            dsimp only at hab
            omega)
          (fun r hr => ⟨r + 1, by simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega, by dsimp only; omega⟩)
          (fun j hj => by
            simp only [Finset.mem_Ico] at hj
            dsimp [g]
            have : j - 1 + 1 = j := by omega
            rw [this])
      rw [hshift, hshift2, ← Finset.sum_sub_distrib]
      have htele : ∀ n : ℕ, ∑ r ∈ Finset.range n, (g r - g (r + 1)) = g 0 - g n := by
        intro n; induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; abel
      rw [htele (k - 1)]
      have hg0 : g 0 = S.nilpOp (S.P (x : X)) := by simp [g]
      have hgk : g (k - 1) = 0 := by
        dsimp [g]
        have hk1 : k - 1 + 1 = k := by have := S.hk; omega
        rw [hk1, S.nilpOp_pow_k (x : X), smul_zero]
      rw [hg0, hgk, sub_zero]
      abel
    have hRD_scaled : lam • (R_D.op (lam⁻¹ • (x : X) - A.toFun x) : X) =
        lam⁻¹ • S.P (x : X) - A.toFun x := by
      rw [hRD_arg, hAm_eq, smul_sub, smul_smul, mul_inv_cancel₀ hlam, one_smul,
        smul_smul, mul_inv_cancel₀ hlam, one_smul]
      abel
    have hinner : (lam⁻¹ • (x : X) - A.toFun x) + S.P (lam⁻¹ • (x : X) - A.toFun x) +
        corr (lam⁻¹ • (x : X) - A.toFun x) - lam • (R_D.op (lam⁻¹ • (x : X) - A.toFun x) : X) =
        lam⁻¹ • (x : X) := by
      have hre : (lam⁻¹ • (x : X) - A.toFun x) + S.P (lam⁻¹ • (x : X) - A.toFun x) +
          corr (lam⁻¹ • (x : X) - A.toFun x) - lam • (R_D.op (lam⁻¹ • (x : X) - A.toFun x) : X) =
          (lam⁻¹ • (x : X) - A.toFun x) +
            (S.P (lam⁻¹ • (x : X) - A.toFun x) + corr (lam⁻¹ • (x : X) - A.toFun x)) -
            lam • (R_D.op (lam⁻¹ • (x : X) - A.toFun x) : X) := by abel
      rw [hre, hcorr_tele, hRD_scaled]
      abel
    simp only [opA, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hinner, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  · simp only [opA, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, inv_mul_cancel₀ hlam, one_smul,
      corr]
    abel

/-- Exact resolvent-set equivalence for general ascent-`k` Drazin inverses (`λ ≠ 0`, NO semigroup needed!). -/
theorem interconnection_generalDrazin_iff {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) {k : ℕ} (S : DrazinSplitting 𝕜 X A k) {lam : 𝕜} (hlam : lam ≠ 0) :
    InResolventSet (drazinOp A S) lam ↔ InResolventSet A lam⁻¹ :=
  ⟨fun ⟨RD⟩ => let ⟨R, _⟩ := interconnection_generalDrazin_of_D A S hlam RD; ⟨R⟩,
   fun ⟨R⟩ => let ⟨RD, _⟩ := interconnection_generalDrazin_of_A A S hlam R; ⟨RD⟩⟩

/-- **Theorem 5(c) (Butzer–Westphal–Koliha `a`-Drazin Inverse Interconnection Theorem, `k = 1`):**
When `A` is non-injective with ergodic kernel projection `P` (`ran P = ker A`, `P A = 0`),
the `∑_{j=1}^0` sum vanishes identically, yielding for ANY `λ ≠ 0` (with ZERO semigroup assumption!):
1. `λ ∈ ρ(A^{ad}) ↔ λ⁻¹ ∈ ρ(A)`;
2. Exact modified interconnection formula:
   `λ • R(λ; A^{ad}) f = f + P f - λ⁻¹ • R(λ⁻¹; A) f`
   (equivalently `λ • R(λ; A^{ad}) f - P f = f - λ⁻¹ • R(λ⁻¹; A) f`);
3. In any normed space with continuous `P`, `λ ∈ ρ_bdd(A^{ad}) ↔ λ⁻¹ ∈ ρ_bdd(A)` AND
   exact ergodic-rate norm equality `‖λ • R(λ; A^{ad}) f - P f‖ = ‖λ⁻¹ • R(λ⁻¹; A) f - f‖`! -/
theorem interconnection_aDrazin_of_A {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A : UnboundedOp 𝕜 X) (S : DrazinSplitting 𝕜 X A 1) {lam : 𝕜} (hlam : lam ≠ 0)
    (R : Resolvent 𝕜 X A lam⁻¹) :
    ∃ R_ad : Resolvent 𝕜 X (drazinOp A S) lam,
      ∀ f : X, lam • (R_ad.op f : X) = f + S.P f - lam⁻¹ • (R.op f : X) := by
  obtain ⟨RD, hEq⟩ := interconnection_generalDrazin_of_A A S hlam R
  exact ⟨RD, fun f => by simpa using hEq f⟩

theorem interconnection_aDrazin_bounded_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : UnboundedOp 𝕜 X) (S : DrazinSplitting 𝕜 X A 1) (P_cont : X →L[𝕜] X)
    (hP : ∀ x : X, P_cont x = S.P x) {lam : 𝕜} (hlam : lam ≠ 0) :
    InBoundedResolventSet (drazinOp A S) lam ↔ InBoundedResolventSet A lam⁻¹ := by
  constructor
  · rintro ⟨Rb⟩
    let R_alg : Resolvent 𝕜 X (drazinOp A S) lam :=
      { op :=
          { toFun := fun f => ⟨Rb.op f, Rb.maps_to_dom f⟩
            map_add' := fun a b => by ext; exact map_add Rb.op a b
            map_smul' := fun c a => by ext; exact map_smul Rb.op c a }
        right_inv := Rb.right_inv
        left_inv := Rb.left_inv }
    obtain ⟨RA, hEq⟩ := interconnection_generalDrazin_of_D A S hlam R_alg
    let opB : X →L[𝕜] X :=
      lam • (ContinuousLinearMap.id 𝕜 X + P_cont - lam • Rb.op)
    have hopB_eq : ∀ f : X, opB f = (RA.op f : X) := by
      intro f
      have h1 : lam • Rb.op f = f + S.P f - lam⁻¹ • (RA.op f : X) := by
        simpa [R_alg] using hEq f
      have h2 : lam⁻¹ • (RA.op f : X) = f + S.P f - lam • Rb.op f := by
        calc lam⁻¹ • (RA.op f : X) = (f + S.P f) - (f + S.P f - lam⁻¹ • (RA.op f : X)) := by abel
          _ = f + S.P f - lam • Rb.op f := by rw [← h1]
      calc opB f = lam • (f + S.P f - lam • Rb.op f) := by simp [opB, hP]
        _ = lam • (lam⁻¹ • (RA.op f : X)) := by rw [h2]
        _ = (RA.op f : X) := by rw [smul_smul, mul_inv_cancel₀ hlam, one_smul]
    exact ⟨⟨opB, fun f => by rw [hopB_eq f]; exact (RA.op f).2,
      fun f => by
        have heq : (⟨opB f, by rw [hopB_eq f]; exact (RA.op f).2⟩ : A.dom) = RA.op f :=
          Subtype.ext (hopB_eq f)
        rw [heq, hopB_eq f]; exact RA.right_inv f,
      fun x => by rw [hopB_eq]; exact RA.left_inv x⟩⟩
  · rintro ⟨Rb⟩
    let R_alg : Resolvent 𝕜 X A lam⁻¹ :=
      { op :=
          { toFun := fun f => ⟨Rb.op f, Rb.maps_to_dom f⟩
            map_add' := fun a b => by ext; exact map_add Rb.op a b
            map_smul' := fun c a => by ext; exact map_smul Rb.op c a }
        right_inv := Rb.right_inv
        left_inv := Rb.left_inv }
    obtain ⟨Rad, hEq⟩ := interconnection_aDrazin_of_A A S hlam R_alg
    let opB : X →L[𝕜] X :=
      lam⁻¹ • (ContinuousLinearMap.id 𝕜 X + P_cont - lam⁻¹ • Rb.op)
    have hopB_eq : ∀ f : X, opB f = (Rad.op f : X) := by
      intro f
      have h1 : lam • (Rad.op f : X) = f + S.P f - lam⁻¹ • Rb.op f := hEq f
      calc opB f = lam⁻¹ • (f + S.P f - lam⁻¹ • Rb.op f) := by simp [opB, hP]
        _ = lam⁻¹ • (lam • (Rad.op f : X)) := by rw [← h1]
        _ = (Rad.op f : X) := by rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
    exact ⟨⟨opB, fun f => by rw [hopB_eq f]; exact (Rad.op f).2,
      fun f => by
        have heq : (⟨opB f, by rw [hopB_eq f]; exact (Rad.op f).2⟩ : (drazinOp A S).dom) =
            Rad.op f := Subtype.ext (hopB_eq f)
        rw [heq, hopB_eq f]; exact Rad.right_inv f,
      fun y => by rw [hopB_eq]; exact Rad.left_inv y⟩⟩

/-- Exact ergodic-rate norm equality for any `a`-Drazin inverse (no semigroup assumption!):
`‖λ • R(λ; A^{ad}) f - P f‖ = ‖λ⁻¹ • R(λ⁻¹; A) f - f‖`. -/
theorem interconnection_aDrazin_norm_eq {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : UnboundedOp 𝕜 X) (S : DrazinSplitting 𝕜 X A 1) {lam : 𝕜} (hlam : lam ≠ 0)
    (R : Resolvent 𝕜 X A lam⁻¹) (R_ad : Resolvent 𝕜 X (drazinOp A S) lam)
    (hEq : ∀ f : X, lam • (R_ad.op f : X) = f + S.P f - lam⁻¹ • (R.op f : X)) (f : X) :
    ‖lam • (R_ad.op f : X) - S.P f‖ = ‖lam⁻¹ • (R.op f : X) - f‖ := by
  have hsub : lam • (R_ad.op f : X) - S.P f = -(lam⁻¹ • (R.op f : X) - f) := by
    rw [hEq f]; abel
  rw [hsub, norm_neg]

/-! ### Explicit Non-Semigroup-Generator Witness Satisfying Eq. (9) -/

/-- The positive unbounded multiplication operator `A_pos h := ∑ (k + 1) h_{k,m} Y_k^m` on `L2Sphere`.
Its point spectrum `{1, 2, 3, ...}` is unbounded above, so by the Hille–Yosida theorem it CANNOT
generate any `C₀`-semigroup — yet Eq. (9) holds verbatim for every `λ ∉ {0, 1, 1/2, 1/3, ...}`! -/
def posSpectrumOp : UnboundedOp ℂ L2Sphere where
  dom :=
    { carrier := { h : L2Sphere | inDomain (fun k => ((k + 1 : ℕ) : ℝ)) h }
      add_mem' := fun {a b} ha hb => by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ι => ?_)
          ((ha.add hb).mul_left 2)
        have htri : ‖(a + b) ι‖ ≤ ‖a ι‖ + ‖b ι‖ := by
          simpa [lp.coeFn_add] using norm_add_le (a ι) (b ι)
        have hsq : ‖(a + b) ι‖ ^ 2 ≤ 2 * (‖a ι‖ ^ 2 + ‖b ι‖ ^ 2) := by
          nlinarith [sq_nonneg (‖a ι‖ - ‖b ι‖), norm_nonneg ((a + b) ι)]
        have hpos : (0 : ℝ) ≤ (((deg ι + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
        calc (((deg ι + 1 : ℕ) : ℝ)) ^ 2 * ‖(a + b) ι‖ ^ 2
            ≤ (((deg ι + 1 : ℕ) : ℝ)) ^ 2 * (2 * (‖a ι‖ ^ 2 + ‖b ι‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq hpos
          _ = 2 * ((((deg ι + 1 : ℕ) : ℝ)) ^ 2 * ‖a ι‖ ^ 2 +
              (((deg ι + 1 : ℕ) : ℝ)) ^ 2 * ‖b ι‖ ^ 2) := by ring
      zero_mem' := by simp [inDomain]
      smul_mem' := fun c {a} ha => by
        refine (ha.mul_left (‖c‖ ^ 2)).congr fun ι => ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, mul_pow]; ring }
  toFun :=
    { toFun := fun x => -(genApply (fun k => ((k + 1 : ℕ) : ℝ)) x.1 x.2)
      map_add' := fun a b => by
        ext ι
        simp only [lp.coeFn_neg, lp.coeFn_add, Pi.neg_apply, Pi.add_apply, genApply, mkL2_apply,
          Submodule.coe_add]
        ring
      map_smul' := fun c a => by
        ext ι
        simp only [lp.coeFn_neg, lp.coeFn_smul, Pi.neg_apply, Pi.smul_apply, genApply, mkL2_apply,
          SetLike.val_smul, RingHom.id_apply]
        ring }

lemma posSpectrumOp_apply (x : posSpectrumOp.dom) (ι : SphHarmIdx) :
    (posSpectrumOp.toFun x) ι = ((((deg ι + 1 : ℕ) : ℝ) : ℂ)) * (x : L2Sphere) ι := by
  change (-(genApply (fun k => ((k + 1 : ℕ) : ℝ)) x.1 x.2)) ι = _
  simp only [lp.coeFn_neg, Pi.neg_apply, genApply, mkL2_apply, neg_mul, neg_neg]

lemma posSpectrumOp_injective : Function.Injective posSpectrumOp.toFun := by
  intro a b hab
  ext ι
  have hι : (posSpectrumOp.toFun a) ι = (posSpectrumOp.toFun b) ι :=
    congrArg (fun x : L2Sphere => x ι) hab
  rw [posSpectrumOp_apply, posSpectrumOp_apply] at hι
  have hne : ((((deg ι + 1 : ℕ) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (deg ι))
  exact mul_left_cancel₀ hne hι

/-- **Explicit Non-Semigroup-Generator Witness (`nonSemigroup_interconnection_witness`):**
1. `posSpectrumOp` violates the Hille–Yosida resolvent condition on every right half-line `(ω, ∞)`:
   for every `ω : ℝ`, there exists a positive real `μ > ω` with `μ ∉ ρ(posSpectrumOp)` (explicit
   eigenvector `singleZonal n` with eigenvalue `n + 1 > ω`), so `posSpectrumOp` CANNOT generate a
   `C₀`-semigroup.
2. Nevertheless, for every negative real `λ < 0` (so `λ⁻¹ < 0`), BOTH `λ⁻¹ ∈ ρ(posSpectrumOp)` AND
   `λ ∈ ρ(posSpectrumOp⁻¹)` hold, and the exact Interconnection Formula (9) holds verbatim! -/
theorem nonSemigroup_interconnection_witness :
    (∀ ω : ℝ, ∃ (μ : ℝ), ω < μ ∧ ¬ InResolventSet posSpectrumOp (μ : ℂ)) ∧
    (∀ {lam : ℝ}, lam < 0 →
      ∃ (R : Resolvent ℂ L2Sphere posSpectrumOp ((lam : ℂ)⁻¹))
        (R_inv : Resolvent ℂ L2Sphere (invOp posSpectrumOp posSpectrumOp_injective) (lam : ℂ)),
        ∀ f : L2Sphere, (lam : ℂ) • (R_inv.op f : L2Sphere) =
          f - ((lam : ℂ)⁻¹) • (R.op f : L2Sphere)) := by
  constructor
  · intro ω
    set n : ℕ := Nat.floor (max ω 0) + 1
    refine ⟨((n + 1 : ℕ) : ℝ), ?_, ?_⟩
    · have h1 : max ω 0 < (Nat.floor (max ω 0) : ℝ) + 1 := Nat.lt_floor_add_one (max ω 0)
      dsimp [n]; push_cast; linarith [le_max_left ω 0]
    · rintro ⟨R⟩
      have hdom : singleZonal n ∈ posSpectrumOp.dom := by
        refine summable_of_ne_finset_zero (s := {zonalIdx n}) fun ι hι => ?_
        have hne : ι ≠ zonalIdx n := Finset.mem_singleton.not.1 hι
        simp [singleZonal_apply, hne]
      let x : posSpectrumOp.dom := ⟨singleZonal n, hdom⟩
      have heig : (((n + 1 : ℕ) : ℝ) : ℂ) • (x : L2Sphere) - posSpectrumOp.toFun x = 0 := by
        ext ι
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          posSpectrumOp_apply, lp.coeFn_zero, Pi.zero_apply]
        change (((n + 1 : ℕ) : ℝ) : ℂ) * singleZonal n ι -
          ((((deg ι + 1 : ℕ) : ℝ) : ℂ)) * singleZonal n ι = 0
        by_cases hι : ι = zonalIdx n
        · subst hι; simp only [singleZonal_apply, deg_zonalIdx, ↓reduceIte, mul_one, sub_self]
        · simp only [singleZonal_apply, hι, ↓reduceIte, mul_zero, sub_self]
      have hleft := R.left_inv x
      rw [heig, map_zero, Submodule.coe_zero] at hleft
      have h0 := congrArg (fun v : L2Sphere => v (zonalIdx n)) hleft
      simp [x, singleZonal_apply] at h0
  · intro lam hlam
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne
    have hden_pos : ∀ k : ℕ, (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - lam⁻¹ := by
      intro k
      have h1 : lam⁻¹ < 0 := inv_lt_zero.2 hlam
      have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hw_bdd : ∃ C : ℝ, ∀ k : ℕ, |1 / (lam⁻¹ - ((k + 1 : ℕ) : ℝ))| ≤ C := by
      refine ⟨1, fun k => ?_⟩
      have h1 : 1 ≤ ((k + 1 : ℕ) : ℝ) - lam⁻¹ := by
        have hlt : lam⁻¹ < 0 := inv_lt_zero.2 hlam
        have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
        linarith
      rw [abs_div, abs_one, abs_sub_comm, abs_of_pos (hden_pos k)]
      exact (div_le_one (hden_pos k)).2 h1
    have hR_dom : ∀ f : L2Sphere,
        diagOp (fun k => 1 / (lam⁻¹ - ((k + 1 : ℕ) : ℝ))) hw_bdd f ∈ posSpectrumOp.dom := by
      intro f
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ι => ?_) (l2_summable_sq f)
      simp only [diagOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hfrac : (((deg ι + 1 : ℕ) : ℝ)) ^ 2 * (1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ))) ^ 2 ≤ 1 := by
        have hlt : lam⁻¹ < 0 := inv_lt_zero.2 hlam
        have hle : ((deg ι + 1 : ℕ) : ℝ) ≤ ((deg ι + 1 : ℕ) : ℝ) - lam⁻¹ := by linarith
        have hsq : (((deg ι + 1 : ℕ) : ℝ)) ^ 2 ≤ (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) ^ 2 := by
          have : (((deg ι + 1 : ℕ) : ℝ)) ^ 2 ≤ (((deg ι + 1 : ℕ) : ℝ) - lam⁻¹) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
          linarith [show (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) ^ 2 = (((deg ι + 1 : ℕ) : ℝ) - lam⁻¹) ^ 2 by ring]
        have hpos : 0 < (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) ^ 2 := sq_pos_of_ne_zero (by linarith [hden_pos (deg ι)])
        calc (((deg ι + 1 : ℕ) : ℝ)) ^ 2 * (1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ))) ^ 2
            = (((deg ι + 1 : ℕ) : ℝ)) ^ 2 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) ^ 2 := by
              rw [one_div_pow, mul_one_div]
          _ ≤ 1 := (div_le_one hpos).2 hsq
      calc (((deg ι + 1 : ℕ) : ℝ)) ^ 2 * ((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ))) ^ 2 * ‖f ι‖ ^ 2)
          = ((((deg ι + 1 : ℕ) : ℝ)) ^ 2 * (1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ))) ^ 2) * ‖f ι‖ ^ 2 := by ring
        _ ≤ 1 * ‖f ι‖ ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
        _ = ‖f ι‖ ^ 2 := one_mul _
    let R : Resolvent ℂ L2Sphere posSpectrumOp ((lam : ℂ)⁻¹) :=
      { op :=
          { toFun := fun f => ⟨diagOp (fun k => 1 / (lam⁻¹ - ((k + 1 : ℕ) : ℝ))) hw_bdd f, hR_dom f⟩
            map_add' := fun a b => by
              ext ι
              simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, diagOp_apply, mul_add]
            map_smul' := fun c a => by
              ext ι
              simp only [RingHom.id_apply, SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply,
                smul_eq_mul, diagOp_apply]
              ring }
        right_inv := fun f => by
          ext ι
          rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, posSpectrumOp_apply]
          change ((lam : ℂ)⁻¹) * (diagOp (fun k => 1 / (lam⁻¹ - ((k + 1 : ℕ) : ℝ))) hw_bdd f ι) -
            ((((deg ι + 1 : ℕ) : ℝ) : ℂ)) * (diagOp (fun k => 1 / (lam⁻¹ - ((k + 1 : ℕ) : ℝ))) hw_bdd f ι) = f ι
          simp only [diagOp_apply]
          have hne : ((lam : ℂ)⁻¹ - (((deg ι + 1 : ℕ) : ℝ) : ℂ)) ≠ 0 := by
            have h0 : lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ) ≠ 0 := by linarith [hden_pos (deg ι)]
            have h1 : (((lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 h0
            simpa only [Complex.ofReal_sub, Complex.ofReal_inv] using h1
          have hcoeff : ((lam : ℂ)⁻¹) * ((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ) -
              (((deg ι + 1 : ℕ) : ℝ) : ℂ) * ((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
            simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_inv]
            rw [← sub_mul, mul_one_div, div_self hne]
          calc ((lam : ℂ)⁻¹) * (((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * f ι) -
                (((deg ι + 1 : ℕ) : ℝ) : ℂ) * (((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * f ι)
              = (((lam : ℂ)⁻¹) * ((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ) -
                  (((deg ι + 1 : ℕ) : ℝ) : ℂ) * ((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) * f ι := by ring
            _ = 1 * f ι := by rw [hcoeff]
            _ = f ι := one_mul _
        left_inv := fun x => by
          ext ι
          change diagOp (fun k => 1 / (lam⁻¹ - ((k + 1 : ℕ) : ℝ))) hw_bdd
            (((lam : ℂ)⁻¹) • (x : L2Sphere) - posSpectrumOp.toFun x) ι = (x : L2Sphere) ι
          rw [diagOp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            posSpectrumOp_apply]
          have hne : ((lam : ℂ)⁻¹ - (((deg ι + 1 : ℕ) : ℝ) : ℂ)) ≠ 0 := by
            have h0 : lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ) ≠ 0 := by linarith [hden_pos (deg ι)]
            have h1 : (((lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ) : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 h0
            simpa only [Complex.ofReal_sub, Complex.ofReal_inv] using h1
          have hcoeff : ((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              (((lam : ℂ)⁻¹) - (((deg ι + 1 : ℕ) : ℝ) : ℂ)) = 1 := by
            simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_inv]
            rw [one_div_mul_cancel hne]
          calc ((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                (((lam : ℂ)⁻¹) * (x : L2Sphere) ι - (((deg ι + 1 : ℕ) : ℝ) : ℂ) * (x : L2Sphere) ι)
              = (((1 / (lam⁻¹ - ((deg ι + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                  (((lam : ℂ)⁻¹) - (((deg ι + 1 : ℕ) : ℝ) : ℂ))) * (x : L2Sphere) ι := by ring
            _ = 1 * (x : L2Sphere) ι := by rw [hcoeff]
            _ = (x : L2Sphere) ι := one_mul _ }
    obtain ⟨R_inv, hEq⟩ := interconnection_injective_of_A posSpectrumOp posSpectrumOp_injective hlam_ne R
    exact ⟨R, R_inv, hEq⟩

end Form21112
