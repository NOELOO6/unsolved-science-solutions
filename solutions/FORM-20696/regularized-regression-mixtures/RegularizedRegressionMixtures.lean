import Mathlib

/-!
# Complete Mathematical Resolution of Yeleyko & Yarova (2025) Open Problems on
# Regularized (Ridge, Lasso, and Elastic-Net) Mixtures of Multiple Regression Equations
# (`FORM-20696`)

Source paper:
  T. Ya. Yeleyko and O. A. Yarova,
  "The mixture of multiple regression equations: open problems",
  *Matematychni Studii* **63**(2) (2025), 221–224 (`doi:10.30970/ms.63.2.221-224`).

Yeleyko & Yarova (2025, p. 224) pose the open problem of extending mixtures of
multiple linear regression equations `Y = ∑_{r=1}^k p_r Y_r + ε` beyond ordinary
least squares (OLS) to the three standard regularized shrinkage/selection methods:
1. **Ridge regression** (`lam₁ = 0, lam₂ > 0`),
2. **Lasso regression** (`lam₁ > 0, lam₂ = 0`), and
3. **Elastic-Net regression** (`lam₁ > 0, lam₂ > 0`).

This file formalizes a unified, kernel-checked mathematical theory resolving all
three regularized mixture regimes and auditing Proposition 1 and the numerical
benchmark of Yeleyko & Yarova (2025):

- **Section 1 (Unified KKT Optimality & Global Uniqueness):**
  Exact first-order KKT subgradient characterization `elasticNet_kkt_iff_global_min`
  and quadratic excess lower bound `elasticNet_excess_lower_bound` for
  `L(β) = (1/2)‖y - Xβ‖₂² + lam₁‖β‖₁ + (lam₂/2)‖β‖₂²`, yielding global uniqueness
  `elasticNet_unique_minimizer` for every Ridge and Elastic-Net regime (`lam₂ > 0`),
  even when `X` is rank-deficient or `m > n`.
- **Section 2 (Ridge Normal Equations, Exact Invertibility, & Commutativity):**
  Proves `XᵀX + lam₂ I` is strictly positive definite and invertible for all `lam₂ > 0`,
  constructs the unique closed-form Ridge estimator `ridgeEst X lam₂ y`, and proves
  exact linearity/commutativity with convex regime mixing on a shared design
  (`ridge_commutes_with_mixture`).
- **Section 3 (Soft-Thresholding Closed Form, Zero-Threshold, & Zou–Hastie Grouping):**
  Proves exact coordinatewise soft-thresholding for orthogonal designs
  (`ortho_elasticNet_exact_solution`), the exact universal zero-solution threshold
  `elasticNet_zero_iff_below_threshold` (`‖Xᵀy‖_∞ ≤ lam₁`), the general Zou–Hastie
  correlated-predictor grouping bound `elasticNet_grouping_bound`, and its lift to
  Elastic-Net mixtures (`mixture_grouping_bound`).
- **Section 4 (Mixtures of Regularized Regressions: Commutativity Dichotomy):**
  Proves support containment and `ℓ₁`/`ℓ₂` norm contraction for regularized mixtures,
  exact block-disjoint regime decoupling (`inactive_coord_eq_zero`,
  `block_disjoint_mixture_formula`), strict non-commutativity witnesses for Lasso
  (`lasso_noncommutativity_witness`), Elastic Net (`elasticNet_noncommutativity_witness`),
  and heterogeneous-Gram Ridge (`ridge_heterogeneous_noncommutativity`), plus the
  exact collinear separation between Lasso non-uniqueness and Elastic-Net uniqueness
  (`lasso_collinear_nonunique_vs_elasticNet_unique`).
- **Section 5 (Mixture Variance Correction, Hoerl–Kennard MSE Dominance, & Benchmark Audit):**
  Proves `1/k ≤ ∑ p_r² ≤ 1` with strict inequality `< 1` for every non-degenerate
  mixture (correcting Proposition 1's `ε ~ N(0, 1)` claim), proves the general
  Hoerl–Kennard existence theorem that Ridge mixtures strictly dominate OLS mixtures
  in total MSE for all `0 < lam₂ < lam₂*` (`ridge_mixture_mse_strictly_dominates_ols`),
  and verifies the exact rational coefficients of Yeleyko & Yarova's 3-regime
  example (`yeleyko_yarova_2025_example_audit`, identifying the p. 224 sign error
  `+1.35 X₁` vs `-1.35 X₁`).
-/

set_option maxHeartbeats 800000

open scoped BigOperators
open Matrix Finset

namespace Form20696

noncomputable section

/-! ## Section 1: Unified Elastic-Net Objective, Exact KKT Optimality, & Global Uniqueness -/

/-- Squared Euclidean (`ℓ₂²`) norm on `Fin k → ℝ`. -/
def sqNorm {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ i : Fin k, (v i) ^ 2

/-- `ℓ₁` norm on `Fin k → ℝ`. -/
def l1Norm {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ i : Fin k, |v i|

/-- Standard Euclidean inner product on `Fin k → ℝ`. -/
def dotProd {k : ℕ} (u v : Fin k → ℝ) : ℝ := ∑ i : Fin k, u i * v i

lemma sqNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

lemma l1Norm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun i _ => abs_nonneg (v i)

lemma sqNorm_eq_zero_iff {k : ℕ} (v : Fin k → ℝ) : sqNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hle : (v i) ^ 2 ≤ sqNorm v :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have hsq : (v i) ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    simp [sqNorm]

lemma sqNorm_add {k : ℕ} (u v : Fin k → ℝ) :
    sqNorm (u + v) = sqNorm u + 2 * dotProd u v + sqNorm v := by
  unfold sqNorm dotProd
  have h : ∀ i : Fin k, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 := fun i => by ring
  simp only [Pi.add_apply, h, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma sqNorm_sub {k : ℕ} (u v : Fin k → ℝ) :
    sqNorm (u - v) = sqNorm u - 2 * dotProd u v + sqNorm v := by
  unfold sqNorm dotProd
  have h : ∀ i : Fin k, (u i - v i) ^ 2 = (u i) ^ 2 - 2 * (u i * v i) + (v i) ^ 2 := fun i => by ring
  simp only [Pi.sub_apply, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma dotProd_mulVec_transpose {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    dotProd u (X.mulVec v) = dotProd (Xᵀ.mulVec u) v := by
  unfold dotProd
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ i : Fin n, u i * ∑ j : Fin m, X i j * v j
      = ∑ i : Fin n, ∑ j : Fin m, u i * (X i j * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin m, ∑ i : Fin n, u i * (X i j * v j) := Finset.sum_comm
    _ = ∑ j : Fin m, (∑ i : Fin n, X i j * u i) * v j :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring

/-- Residual vector `y - X β`. -/
def resid {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (β : Fin m → ℝ) : Fin n → ℝ :=
  y - X.mulVec β

/-- Unified Elastic-Net objective:
`L(β) = (1/2) ‖y - Xβ‖₂² + lam₁ ‖β‖₁ + (lam₂/2) ‖β‖₂²`.
Recovers OLS (`lam₁ = lam₂ = 0`), Ridge (`lam₁ = 0, lam₂ > 0`), Lasso (`lam₁ > 0, lam₂ = 0`),
and Elastic Net (`lam₁ > 0, lam₂ > 0`). -/
def elasticNetObj {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (β : Fin m → ℝ) : ℝ :=
  (1 / 2) * sqNorm (resid X y β) + lam₁ * l1Norm β + (lam₂ / 2) * sqNorm β

/-- Ridge objective (`lam₁ = 0`). -/
def ridgeObj {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (lam₂ : ℝ) (β : Fin m → ℝ) : ℝ :=
  elasticNetObj X y 0 lam₂ β

/-- Lasso objective (`lam₂ = 0`). -/
def lassoObj {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (lam₁ : ℝ) (β : Fin m → ℝ) : ℝ :=
  elasticNetObj X y lam₁ 0 β

/-- Smooth part of the Elastic-Net gradient: `∇[(1/2)‖y - Xβ‖₂² + (lam₂/2)‖β‖₂²] = Xᵀ(Xβ - y) + lam₂ β`. -/
def smoothGrad {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (lam₂ : ℝ) (β : Fin m → ℝ) : Fin m → ℝ :=
  fun j => (Xᵀ.mulVec (X.mulVec β - y)) j + lam₂ * β j

/-- Exact quadratic expansion of the smooth part of `elasticNetObj`. -/
lemma elasticNetObj_diff_expansion {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (β β' : Fin m → ℝ) :
    elasticNetObj X y lam₁ lam₂ β' - elasticNetObj X y lam₁ lam₂ β =
      dotProd (smoothGrad X y lam₂ β) (β' - β) +
      lam₁ * (l1Norm β' - l1Norm β) +
      (1 / 2) * sqNorm (X.mulVec (β' - β)) +
      (lam₂ / 2) * sqNorm (β' - β) := by
  let δ : Fin m → ℝ := β' - β
  have hβ' : β' = β + δ := by ext j; dsimp [δ]; ring
  have hres : resid X y β' = resid X y β - X.mulVec δ := by
    rw [hβ']
    unfold resid
    rw [Matrix.mulVec_add]
    ext i; simp [Pi.sub_apply, Pi.add_apply]; ring
  have hsq_res : sqNorm (resid X y β') =
      sqNorm (resid X y β) - 2 * dotProd (resid X y β) (X.mulVec δ) + sqNorm (X.mulVec δ) := by
    rw [hres, sqNorm_sub]
  have hsq_β : sqNorm β' = sqNorm β + 2 * dotProd β δ + sqNorm δ := by
    conv_lhs => rw [hβ']
    exact sqNorm_add β δ
  have hdot_res : -dotProd (resid X y β) (X.mulVec δ) =
      dotProd (Xᵀ.mulVec (X.mulVec β - y)) δ := by
    rw [dotProd_mulVec_transpose]
    unfold dotProd resid
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : -(Xᵀ.mulVec (y - X.mulVec β)) j = (Xᵀ.mulVec (X.mulVec β - y)) j := by
      have : y - X.mulVec β = -(X.mulVec β - y) := by ext i; simp
      rw [this, Matrix.mulVec_neg, Pi.neg_apply, neg_neg]
    rw [← neg_mul, hneg]
  have hdot_smooth : dotProd (smoothGrad X y lam₂ β) δ =
      dotProd (Xᵀ.mulVec (X.mulVec β - y)) δ + lam₂ * dotProd β δ := by
    unfold smoothGrad dotProd
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  unfold elasticNetObj
  rw [hsq_res, hsq_β, hdot_smooth, ← hdot_res]
  ring

/-- First-order KKT subgradient optimality condition for the Elastic-Net problem. -/
def IsElasticNetKKT {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (β : Fin m → ℝ) : Prop :=
  ∃ s : Fin m → ℝ,
    (∀ j, |s j| ≤ 1) ∧
    (∀ j, β j ≠ 0 → s j = if 0 < β j then 1 else -1) ∧
    (∀ j, smoothGrad X y lam₂ β j + lam₁ * s j = 0)

/-- Global minimizer predicate for `elasticNetObj`. -/
def IsElasticNetMin {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (lam₁ lam₂ : ℝ) (β : Fin m → ℝ) : Prop :=
  ∀ β' : Fin m → ℝ, elasticNetObj X y lam₁ lam₂ β ≤ elasticNetObj X y lam₁ lam₂ β'

/-- **Exact Quadratic Excess Lower Bound (Strong Convexity Certificate):**
Any KKT point `β` satisfies `L(β') - L(β) ≥ (1/2)‖X(β'-β)‖₂² + (lam₂/2)‖β'-β‖₂²` for all `β'`. -/
theorem elasticNet_excess_lower_bound {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) {β : Fin m → ℝ}
    (hkkt : IsElasticNetKKT X y lam₁ lam₂ β) (β' : Fin m → ℝ) :
    (1 / 2) * sqNorm (X.mulVec (β' - β)) + (lam₂ / 2) * sqNorm (β' - β) ≤
      elasticNetObj X y lam₁ lam₂ β' - elasticNetObj X y lam₁ lam₂ β := by
  rcases hkkt with ⟨s, hs_bd, hs_sgn, hs_eq⟩
  rw [elasticNetObj_diff_expansion]
  have hsub : 0 ≤ dotProd (smoothGrad X y lam₂ β) (β' - β) + lam₁ * (l1Norm β' - l1Norm β) := by
    have hgrad_eq : dotProd (smoothGrad X y lam₂ β) (β' - β) = -lam₁ * dotProd s (β' - β) := by
      unfold dotProd
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hs_eq j
      have hsg : smoothGrad X y lam₂ β j = -lam₁ * s j := by linarith
      rw [hsg]; ring
    rw [hgrad_eq]
    have hl1_sub : dotProd s (β' - β) ≤ l1Norm β' - l1Norm β := by
      unfold dotProd l1Norm
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : s j * β' j ≤ |β' j| := by
        calc s j * β' j ≤ |s j * β' j| := le_abs_self _
          _ = |s j| * |β' j| := abs_mul _ _
          _ ≤ 1 * |β' j| := mul_le_mul_of_nonneg_right (hs_bd j) (abs_nonneg _)
          _ = |β' j| := one_mul _
      have h2 : s j * β j = |β j| := by
        by_cases h0 : β j = 0
        · simp [h0]
        · rw [hs_sgn j h0]
          split_ifs with hpos
          · rw [one_mul, abs_of_pos hpos]
          · have hneg : β j < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
            rw [abs_of_neg hneg]; ring
      dsimp only [Pi.sub_apply]
      linarith
    nlinarith
  linarith

/-- Helper: if `0 ≤ c * t + a * t²` for all `t ∈ (0, δ)` with `δ > 0`, then `0 ≤ c`. -/
lemma nonneg_of_quad_nonneg_small {c a δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t < δ → 0 ≤ c * t + a * t ^ 2) : 0 ≤ c := by
  by_contra hc
  push_neg at hc
  let M : ℝ := |a| + 1
  have hM : 0 < M := by positivity
  let t : ℝ := min (δ / 2) (-c / (2 * M))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos (by linarith) (by positivity))
  have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht_le : t ≤ -c / (2 * M) := min_le_right _ _
  have hval := h t ht_pos ht_lt
  have ha_le : a * t ^ 2 ≤ M * t ^ 2 := by
    have : a ≤ M := le_trans (le_abs_self a) (by dsimp [M]; linarith)
    exact mul_le_mul_of_nonneg_right this (sq_nonneg t)
  have hMt : M * t ≤ -c / 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht_le (le_of_lt hM)
    have hsimp : M * (-c / (2 * M)) = -c / 2 := by field_simp [ne_of_gt hM]
    linarith
  have hneg : c * t + M * t ^ 2 < 0 := by
    have : c * t + M * t ^ 2 = t * (c + M * t) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg ht_pos (by linarith)
  linarith

/-- **Exact KKT Equivalence Theorem (`elasticNet_kkt_iff_global_min`):**
For ALL `lam₁ ≥ 0, lam₂ ≥ 0`, `β` is a global minimizer of `elasticNetObj X y lam₁ lam₂` if and only if
it satisfies the first-order KKT condition `IsElasticNetKKT X y lam₁ lam₂ β`. -/
theorem elasticNet_kkt_iff_global_min {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) {β : Fin m → ℝ} :
    IsElasticNetKKT X y lam₁ lam₂ β ↔ IsElasticNetMin X y lam₁ lam₂ β := by
  constructor
  · intro hkkt β'
    have hex := elasticNet_excess_lower_bound hlam₁ hkkt β'
    have h1 : 0 ≤ (1 / 2) * sqNorm (X.mulVec (β' - β)) :=
      mul_nonneg (by norm_num) (sqNorm_nonneg _)
    have h2 : 0 ≤ (lam₂ / 2) * sqNorm (β' - β) :=
      mul_nonneg (by linarith) (sqNorm_nonneg _)
    linarith
  · intro hmin
    -- Coordinatewise directional variation along `e_j`
    have hcoord : ∀ j : Fin m,
        (β j ≠ 0 → smoothGrad X y lam₂ β j + lam₁ * (if 0 < β j then 1 else -1) = 0) ∧
        (β j = 0 → |smoothGrad X y lam₂ β j| ≤ lam₁) := by
      intro j
      let e : Fin m → ℝ := fun k => if k = j then 1 else 0
      let a : ℝ := (1 / 2) * sqNorm (X.mulVec e) + (lam₂ / 2) * sqNorm e
      have hpert : ∀ t : ℝ,
          0 ≤ smoothGrad X y lam₂ β j * t + lam₁ * (|β j + t| - |β j|) + a * t ^ 2 := by
        intro t
        let β' : Fin m → ℝ := fun k => β k + t * e k
        have hdiff : β' - β = t • e := by
          ext k; simp [β', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hle := hmin β'
        have hex := elasticNetObj_diff_expansion X y lam₁ lam₂ β β'
        rw [hdiff] at hex
        have hdot : dotProd (smoothGrad X y lam₂ β) (t • e) = smoothGrad X y lam₂ β j * t := by
          unfold dotProd
          rw [Finset.sum_eq_single j]
          · simp [e]
          · intro k _ hkj; simp [e, hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hl1 : l1Norm β' - l1Norm β = |β j + t| - |β j| := by
          unfold l1Norm
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp [β', e]
          · intro k _ hkj; simp [β', e, hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hsqX : sqNorm (X.mulVec (t • e)) = t ^ 2 * sqNorm (X.mulVec e) := by
          rw [Matrix.mulVec_smul]
          unfold sqNorm
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
        have hsqe : sqNorm (t • e) = t ^ 2 * sqNorm e := by
          unfold sqNorm
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
        rw [hdot, hl1, hsqX, hsqe] at hex
        dsimp only [a]
        linarith
      constructor
      · intro hne
        by_cases hpos : 0 < β j
        · simp only [hpos, ↓reduceIte, mul_one]
          have hge : 0 ≤ smoothGrad X y lam₂ β j + lam₁ :=
            nonneg_of_quad_nonneg_small (a := a) hpos fun t ht _ => by
              have hp := hpert t
              rw [abs_of_pos (by linarith), abs_of_pos hpos] at hp
              linarith
          have hle : 0 ≤ -(smoothGrad X y lam₂ β j + lam₁) :=
            nonneg_of_quad_nonneg_small (a := a) hpos fun t ht htlt => by
              have hp := hpert (-t)
              rw [abs_of_pos (by linarith), abs_of_pos hpos] at hp
              linarith
          linarith
        · simp only [hpos, ↓reduceIte]
          have hneg : β j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          have hδ : 0 < -β j := by linarith
          have hge : 0 ≤ smoothGrad X y lam₂ β j - lam₁ :=
            nonneg_of_quad_nonneg_small (a := a) hδ fun t ht htlt => by
              have hp := hpert t
              rw [abs_of_neg (by linarith), abs_of_neg hneg] at hp
              linarith
          have hle : 0 ≤ -(smoothGrad X y lam₂ β j - lam₁) :=
            nonneg_of_quad_nonneg_small (a := a) hδ fun t ht _ => by
              have hp := hpert (-t)
              rw [abs_of_neg (by linarith), abs_of_neg hneg] at hp
              linarith
          linarith
      · intro h0
        have hpos_dir : 0 ≤ smoothGrad X y lam₂ β j + lam₁ :=
          nonneg_of_quad_nonneg_small (a := a) zero_lt_one fun t ht _ => by
            have hp := hpert t
            rw [h0, zero_add, abs_zero, sub_zero, abs_of_pos ht] at hp
            linarith
        have hneg_dir : 0 ≤ -(smoothGrad X y lam₂ β j) + lam₁ :=
          nonneg_of_quad_nonneg_small (a := a) zero_lt_one fun t ht _ => by
            have hp := hpert (-t)
            rw [h0, zero_add, abs_zero, sub_zero, abs_of_neg (by linarith)] at hp
            linarith
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
    -- Construct the subgradient witness `s : Fin m → ℝ`
    refine ⟨fun j => if β j ≠ 0 then (if 0 < β j then 1 else -1)
                      else if lam₁ = 0 then 0 else -(smoothGrad X y lam₂ β j) / lam₁, ?_, ?_, ?_⟩
    · intro j
      beta_reduce
      by_cases hne : β j ≠ 0
      · rw [if_pos hne]
        split_ifs <;> norm_num
      · rw [if_neg hne]
        push_neg at hne
        have hbd := (hcoord j).2 hne
        split_ifs with h0
        · norm_num
        · have hlam₁_pos : 0 < lam₁ := lt_of_le_of_ne hlam₁ (Ne.symm h0)
          rw [abs_div, abs_neg, abs_of_pos hlam₁_pos]
          exact (div_le_one hlam₁_pos).mpr hbd
    · intro j hne
      simp [hne]
    · intro j
      by_cases hne : β j ≠ 0
      · beta_reduce
        rw [if_pos hne]
        exact (hcoord j).1 hne
      · beta_reduce
        rw [if_neg hne]
        push_neg at hne
        have hbd := (hcoord j).2 hne
        split_ifs with h0
        · rw [h0] at hbd
          have hg0 : smoothGrad X y lam₂ β j = 0 := abs_nonpos_iff.mp hbd
          simp [hg0, h0]
        · field_simp [h0]; ring

/-- **Global Uniqueness Theorem for Ridge and Elastic-Net Regimes (`lam₂ > 0`):**
Whenever `lam₁ ≥ 0` and `lam₂ > 0`, the Elastic-Net (in particular Ridge) minimizer is globally
unique—even when the regime design matrix `X` is rank-deficient or `m > n`. -/
theorem elasticNet_unique_minimizer {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂) {β₁ β₂ : Fin m → ℝ}
    (h1 : IsElasticNetMin X y lam₁ lam₂ β₁) (h2 : IsElasticNetMin X y lam₁ lam₂ β₂) :
    β₁ = β₂ := by
  have hkkt1 := (elasticNet_kkt_iff_global_min hlam₁ (le_of_lt hlam₂)).mpr h1
  have hex := elasticNet_excess_lower_bound hlam₁ hkkt1 β₂
  have heq : elasticNetObj X y lam₁ lam₂ β₁ = elasticNetObj X y lam₁ lam₂ β₂ :=
    le_antisymm (h1 β₂) (h2 β₁)
  have hsqX : 0 ≤ (1 / 2) * sqNorm (X.mulVec (β₂ - β₁)) :=
    mul_nonneg (by norm_num) (sqNorm_nonneg _)
  have hsq_le : (lam₂ / 2) * sqNorm (β₂ - β₁) ≤ 0 := by linarith
  have hsq0 : sqNorm (β₂ - β₁) = 0 := by
    have hnn := sqNorm_nonneg (β₂ - β₁)
    nlinarith
  have hdiff0 := (sqNorm_eq_zero_iff (β₂ - β₁)).mp hsq0
  ext j
  have := congrFun hdiff0 j
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

/-! ## Section 2: Ridge Normal Equations, Positive Definiteness, Closed Form, & Commutativity -/

/-- Ridge normal-equation matrix `Xᵀ X + lam₂ I_m`. -/
def ridgeGram {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (lam₂ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Xᵀ * X + lam₂ • (1 : Matrix (Fin m) (Fin m) ℝ)

lemma smoothGrad_zero_iff_ridge_normal {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (lam₂ : ℝ) (β : Fin m → ℝ) :
    (∀ j, smoothGrad X y lam₂ β j = 0) ↔ (ridgeGram X lam₂).mulVec β = Xᵀ.mulVec y := by
  have hrg : (ridgeGram X lam₂).mulVec β = Xᵀ.mulVec (X.mulVec β) + lam₂ • β := by
    unfold ridgeGram
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hmul : (ridgeGram X lam₂).mulVec β - Xᵀ.mulVec y = smoothGrad X y lam₂ β := by
    rw [hrg]
    ext j
    unfold smoothGrad
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    ext j
    have hj := congrFun hmul j
    simp only [Pi.sub_apply] at hj
    linarith [h j]
  · intro h j
    have hj := congrFun hmul j
    rw [h] at hj
    simp only [Pi.sub_apply, sub_self] at hj
    exact hj.symm

/-- Ridge optimality is equivalent to the linear normal equation `(XᵀX + lam₂ I) β = Xᵀ y`. -/
theorem ridge_min_iff_normal_eq {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ}
    {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂) {β : Fin m → ℝ} :
    IsElasticNetMin X y 0 lam₂ β ↔ (ridgeGram X lam₂).mulVec β = Xᵀ.mulVec y := by
  rw [← elasticNet_kkt_iff_global_min le_rfl hlam₂, ← smoothGrad_zero_iff_ridge_normal]
  constructor
  · rintro ⟨s, _, _, h⟩ j
    simpa using h j
  · intro h
    refine ⟨fun j => if β j ≠ 0 then (if 0 < β j then 1 else -1) else 0, ?_, ?_, ?_⟩
    · intro j; beta_reduce; split_ifs <;> norm_num
    · intro j hne; simp [hne]
    · intro j; simpa using h j

lemma ridgeGram_quadratic_form {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (lam₂ : ℝ) (v : Fin m → ℝ) :
    dotProd v ((ridgeGram X lam₂).mulVec v) = sqNorm (X.mulVec v) + lam₂ * sqNorm v := by
  unfold ridgeGram
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : dotProd v (Xᵀ.mulVec (X.mulVec v) + lam₂ • v) =
      dotProd (Xᵀ.mulVec (X.mulVec v)) v + lam₂ * sqNorm v := by
    unfold dotProd sqNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, ← dotProd_mulVec_transpose]
  have h2 : dotProd (X.mulVec v) (X.mulVec v) = sqNorm (X.mulVec v) := by
    unfold dotProd sqNorm
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [h2]

/-- Strict positive definiteness & invertibility of `Xᵀ X + lam₂ I_m` for every `lam₂ > 0`. -/
theorem ridgeGram_det_ne_zero {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) :
    (ridgeGram X lam₂).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq := ridgeGram_quadratic_form X lam₂ v
  rw [hv0] at hq
  have hdot0 : dotProd v 0 = 0 := by simp [dotProd]
  rw [hdot0] at hq
  have hsqX := sqNorm_nonneg (X.mulVec v)
  have hsqv := sqNorm_nonneg v
  have hv_sq0 : sqNorm v = 0 := by nlinarith
  exact hv_ne ((sqNorm_eq_zero_iff v).mp hv_sq0)

/-- Closed-form unique Ridge estimator `β̂_Ridge(X, lam₂, y) = (XᵀX + lam₂ I)⁻¹ Xᵀ y`. -/
def ridgeEst {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (lam₂ : ℝ) (y : Fin n → ℝ) : Fin m → ℝ :=
  (ridgeGram X lam₂)⁻¹.mulVec (Xᵀ.mulVec y)

/-- **Existence & Uniqueness of Closed-Form Ridge Estimator:**
For every `X`, `y`, and `lam₂ > 0`, `ridgeEst X lam₂ y` is the unique global minimizer of `ridgeObj`. -/
theorem ridgeEst_is_unique_min {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) :
    IsElasticNetMin X y 0 lam₂ (ridgeEst X lam₂ y) ∧
      ∀ β : Fin m → ℝ, IsElasticNetMin X y 0 lam₂ β → β = ridgeEst X lam₂ y := by
  have hunit : IsUnit (ridgeGram X lam₂).det := isUnit_iff_ne_zero.mpr (ridgeGram_det_ne_zero X hlam₂)
  have hmin : IsElasticNetMin X y 0 lam₂ (ridgeEst X lam₂ y) := by
    rw [ridge_min_iff_normal_eq (le_of_lt hlam₂)]
    unfold ridgeEst
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  exact ⟨hmin, fun β hβ => elasticNet_unique_minimizer le_rfl hlam₂ hβ hmin⟩

/-- **Exact Ridge Commutativity on a Common Design (`ridge_commutes_with_mixture`):**
When all `k` regimes share design matrix `X` and penalty `lam₂ > 0`, the Yeleyko–Yarova convex
mixture of Ridge estimators equals the Ridge estimator of the mixed response vector! -/
theorem ridge_commutes_with_mixture {k n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin k → ℝ) (ys : Fin k → Fin n → ℝ) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) :
    (fun j => ∑ r : Fin k, p r * ridgeEst X lam₂ (ys r) j) =
      ridgeEst X lam₂ (fun i => ∑ r : Fin k, p r * ys r i) := by
  have hmix_eq : (fun j => ∑ r : Fin k, p r * ridgeEst X lam₂ (ys r) j) =
      ∑ r : Fin k, p r • ridgeEst X lam₂ (ys r) := by
    ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hy_eq : (fun i => ∑ r : Fin k, p r * ys r i) = ∑ r : Fin k, p r • ys r := by
    ext i; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hmix_eq, hy_eq]
  -- Check that `∑ p_r • ridgeEst (ys r)` solves the Ridge normal equation for `∑ p_r • ys r`
  have hsol : (ridgeGram X lam₂).mulVec (∑ r : Fin k, p r • ridgeEst X lam₂ (ys r)) =
      Xᵀ.mulVec (∑ r : Fin k, p r • ys r) := by
    have hlinL : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (f : Fin k → Fin m → ℝ),
        A.mulVec (∑ r : Fin k, p r • f r) = ∑ r : Fin k, p r • A.mulVec (f r) := by
      intro A f
      ext j
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ l : Fin m, A j l * ∑ r : Fin k, p r * f r l
          = ∑ l : Fin m, ∑ r : Fin k, p r * (A j l * f r l) :=
            Finset.sum_congr rfl fun l _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin k, ∑ l : Fin m, p r * (A j l * f r l) := Finset.sum_comm
        _ = ∑ r : Fin k, p r * ∑ l : Fin m, A j l * f r l :=
            Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    have hlinR : Xᵀ.mulVec (∑ r : Fin k, p r • ys r) = ∑ r : Fin k, p r • Xᵀ.mulVec (ys r) := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin n, Xᵀ j i * ∑ r : Fin k, p r * ys r i
          = ∑ i : Fin n, ∑ r : Fin k, p r * (Xᵀ j i * ys r i) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin k, ∑ i : Fin n, p r * (Xᵀ j i * ys r i) := Finset.sum_comm
        _ = ∑ r : Fin k, p r * ∑ i : Fin n, Xᵀ j i * ys r i :=
            Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hlinL, hlinR]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr := (ridge_min_iff_normal_eq (le_of_lt hlam₂)).mp (ridgeEst_is_unique_min X (ys r) hlam₂).1
    rw [hr]
  have hmin : IsElasticNetMin X (∑ r : Fin k, p r • ys r) 0 lam₂
      (∑ r : Fin k, p r • ridgeEst X lam₂ (ys r)) :=
    (ridge_min_iff_normal_eq (le_of_lt hlam₂)).mpr hsol
  exact (ridgeEst_is_unique_min X _ hlam₂).2 _ hmin

/-! ## Section 3: Soft-Thresholding Closed Form, Zero-Threshold, & Zou–Hastie Grouping -/

/-- Soft-thresholding operator `S_τ(z) = sgn(z) * max(|z| - τ, 0)`. -/
def softThresh (τ z : ℝ) : ℝ :=
  if τ < z then z - τ else if z < -τ then z + τ else 0

lemma softThresh_zero (z : ℝ) : softThresh 0 z = z := by
  unfold softThresh
  split_ifs with h1 h2
  · ring
  · ring
  · linarith

lemma abs_softThresh_le {τ z : ℝ} (hτ : 0 ≤ τ) : |softThresh τ z| ≤ |z| := by
  unfold softThresh
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · simp [abs_nonneg]

/-- **Exact Closed-Form Elastic-Net / Lasso / Ridge Solution under Orthogonal Design:**
If `Xᵀ X = c • I_m` (`c ≥ 0`, `lam₁ ≥ 0`, `lam₂ ≥ 0`, `c + lam₂ > 0`), then
`β_j = S_{lam₁}((Xᵀ y)_j) / (c + lam₂)` is the unique global minimizer of `elasticNetObj X y lam₁ lam₂`. -/
theorem ortho_elasticNet_exact_solution {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ}
    {c lam₁ lam₂ : ℝ} (hc : 0 ≤ c) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hpos : 0 < c + lam₂)
    (hortho : Xᵀ * X = c • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let β : Fin m → ℝ := fun j => softThresh lam₁ ((Xᵀ.mulVec y) j) / (c + lam₂)
    IsElasticNetMin X y lam₁ lam₂ β ∧ ∀ β' : Fin m → ℝ, IsElasticNetMin X y lam₁ lam₂ β' → β' = β := by
  intro β
  have hgrad : ∀ j : Fin m, smoothGrad X y lam₂ β j = (c + lam₂) * β j - (Xᵀ.mulVec y) j := by
    intro j
    unfold smoothGrad
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, hortho,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  have hne0 : c + lam₂ ≠ 0 := ne_of_gt hpos
  have key : ∀ w : ℝ, (c + lam₂) * (w / (c + lam₂)) = w := fun w => by
    rw [mul_div_assoc', mul_div_cancel_left₀ w hne0]
  have hβj : ∀ j, β j = softThresh lam₁ ((Xᵀ.mulVec y) j) / (c + lam₂) := fun j => rfl
  have hkkt : IsElasticNetKKT X y lam₁ lam₂ β := by
    refine ⟨fun j =>
      if lam₁ < (Xᵀ.mulVec y) j then 1
      else if (Xᵀ.mulVec y) j < -lam₁ then -1
      else if lam₁ = 0 then 0 else (Xᵀ.mulVec y) j / lam₁, ?_, ?_, ?_⟩
    · intro j
      beta_reduce
      by_cases h1 : lam₁ < (Xᵀ.mulVec y) j
      · rw [if_pos h1]; norm_num
      · rw [if_neg h1]
        by_cases h2 : (Xᵀ.mulVec y) j < -lam₁
        · rw [if_pos h2]; norm_num
        · rw [if_neg h2]
          by_cases h0 : lam₁ = 0
          · rw [if_pos h0]; norm_num
          · rw [if_neg h0]
            have hpos' : 0 < lam₁ := lt_of_le_of_ne hlam₁ (Ne.symm h0)
            rw [abs_div, abs_of_pos hpos']
            exact (div_le_one hpos').mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    · intro j hne
      beta_reduce
      by_cases h1 : lam₁ < (Xᵀ.mulVec y) j
      · have hb : 0 < β j := by
          rw [hβj, softThresh, if_pos h1]; exact div_pos (by linarith) hpos
        rw [if_pos h1, if_pos hb]
      · by_cases h2 : (Xᵀ.mulVec y) j < -lam₁
        · have hb : β j < 0 := by
            rw [hβj, softThresh, if_neg h1, if_pos h2]
            exact div_neg_of_neg_of_pos (by linarith) hpos
          rw [if_neg h1, if_pos h2, if_neg (not_lt.mpr hb.le)]
        · exfalso; apply hne
          rw [hβj, softThresh, if_neg h1, if_neg h2, zero_div]
    · intro j
      rw [hgrad j, hβj]
      beta_reduce
      by_cases h1 : lam₁ < (Xᵀ.mulVec y) j
      · simp only [softThresh, if_pos h1]
        rw [key]; ring
      · by_cases h2 : (Xᵀ.mulVec y) j < -lam₁
        · simp only [softThresh, if_neg h1, if_pos h2]
          rw [key]; ring
        · simp only [softThresh, if_neg h1, if_neg h2]
          by_cases h0 : lam₁ = 0
          · rw [if_pos h0]
            have hz : (Xᵀ.mulVec y) j = 0 := by rw [h0] at h1 h2; linarith
            rw [hz, h0]; ring
          · rw [if_neg h0, zero_div, mul_zero, mul_div_assoc', mul_div_cancel_left₀ _ h0]
            ring
  have hmin : IsElasticNetMin X y lam₁ lam₂ β :=
    (elasticNet_kkt_iff_global_min hlam₁ hlam₂).mp hkkt
  refine ⟨hmin, fun β' hβ' => ?_⟩
  have hex := elasticNet_excess_lower_bound hlam₁ hkkt β'
  have heq : elasticNetObj X y lam₁ lam₂ β' = elasticNetObj X y lam₁ lam₂ β :=
    le_antisymm (hβ' β) (hmin β')
  have hsqX : sqNorm (X.mulVec (β' - β)) = c * sqNorm (β' - β) := by
    have hdot := dotProd_mulVec_transpose X (X.mulVec (β' - β)) (β' - β)
    rw [Matrix.mulVec_mulVec, hortho, Matrix.smul_mulVec, Matrix.one_mulVec] at hdot
    have hlhs : dotProd (X.mulVec (β' - β)) (X.mulVec (β' - β)) = sqNorm (X.mulVec (β' - β)) := by
      unfold dotProd sqNorm; exact Finset.sum_congr rfl fun i _ => (sq _).symm
    have hrhs : dotProd (c • (β' - β)) (β' - β) = c * sqNorm (β' - β) := by
      unfold dotProd sqNorm; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [← hlhs, hdot, hrhs]
  rw [heq, sub_self, hsqX] at hex
  have hsq0 : sqNorm (β' - β) = 0 := by
    have hnn := sqNorm_nonneg (β' - β)
    nlinarith
  have hd0 := (sqNorm_eq_zero_iff (β' - β)).mp hsq0
  ext j
  have := congrFun hd0 j
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

/-- **Universal Zero-Sparsity Threshold Theorem (`elasticNet_zero_iff_below_threshold`):**
For ANY design matrix `X` and `lam₁ ≥ 0, lam₂ ≥ 0`, `β = 0` is a global minimizer of the
Elastic-Net / Lasso objective if and only if `∀ j, |(Xᵀ y)_j| ≤ lam₁`. -/
theorem elasticNet_zero_iff_below_threshold {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    IsElasticNetMin X y lam₁ lam₂ 0 ↔ ∀ j : Fin m, |(Xᵀ.mulVec y) j| ≤ lam₁ := by
  rw [← elasticNet_kkt_iff_global_min hlam₁ hlam₂]
  have hg0 : ∀ j : Fin m, smoothGrad X y lam₂ 0 j = -(Xᵀ.mulVec y) j := by
    intro j
    unfold smoothGrad
    rw [Matrix.mulVec_zero, zero_sub, Matrix.mulVec_neg]
    simp
  constructor
  · rintro ⟨s, hs_bd, _, hs_eq⟩ j
    have hj := hs_eq j
    rw [hg0 j] at hj
    have heq : (Xᵀ.mulVec y) j = lam₁ * s j := by linarith
    rw [heq, abs_mul, abs_of_nonneg hlam₁]
    nlinarith [hs_bd j]
  · intro hbd
    refine ⟨fun j => if lam₁ = 0 then 0 else (Xᵀ.mulVec y) j / lam₁, ?_, ?_, ?_⟩
    · intro j
      split_ifs with h0
      · norm_num
      · have hlam₁_pos : 0 < lam₁ := lt_of_le_of_ne hlam₁ (Ne.symm h0)
        rw [abs_div, abs_of_pos hlam₁_pos]
        exact (div_le_one hlam₁_pos).mpr (hbd j)
    · intro j hne; exact absurd rfl hne
    · intro j
      rw [hg0 j]
      split_ifs with h0
      · have := hbd j
        rw [h0] at this
        have hxy0 : (Xᵀ.mulVec y) j = 0 := abs_nonpos_iff.mp this
        simp [hxy0, h0]
      · field_simp [h0]; ring

/-- **Zou–Hastie Elastic-Net Grouping Bound (`elasticNet_grouping_bound`):**
For ANY design matrix `X`, `lam₁ ≥ 0`, `lam₂ > 0`, and global minimizer `β`, any two predictors
`j₁, j₂` entering with the same strict sign (`β j₁ * β j₂ > 0`) satisfy
`|β j₁ - β j₂| ≤ (1 / lam₂) * √(‖y‖₂²) * √(∑_i (X_{i, j₁} - X_{i, j₂})²)`. -/
theorem elasticNet_grouping_bound {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂) {β : Fin m → ℝ}
    (hmin : IsElasticNetMin X y lam₁ lam₂ β) {j₁ j₂ : Fin m} (hsame : 0 < β j₁ * β j₂) :
    |β j₁ - β j₂| ≤
      (1 / lam₂) * Real.sqrt (sqNorm y) *
        Real.sqrt (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2) := by
  have hkkt := (elasticNet_kkt_iff_global_min hlam₁ (le_of_lt hlam₂)).mpr hmin
  rcases hkkt with ⟨s, _, hs_sgn, hs_eq⟩
  have hne1 : β j₁ ≠ 0 := by intro h; rw [h, zero_mul] at hsame; exact lt_irrefl 0 hsame
  have hne2 : β j₂ ≠ 0 := by intro h; rw [h, mul_zero] at hsame; exact lt_irrefl 0 hsame
  have hs_same : s j₁ = s j₂ := by
    rw [hs_sgn j₁ hne1, hs_sgn j₂ hne2]
    by_cases h1 : 0 < β j₁
    · have h2 : 0 < β j₂ := by nlinarith
      simp [h1, h2]
    · have h1' : β j₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hne1
      have h2' : β j₂ < 0 := by nlinarith
      simp [h1, not_lt.mpr (le_of_lt h2')]
  have hdiff_eq : lam₂ * (β j₁ - β j₂) = ∑ i : Fin n, (X i j₁ - X i j₂) * resid X y β i := by
    have h1 := hs_eq j₁
    have h2 := hs_eq j₂
    rw [hs_same] at h1
    have hsub : smoothGrad X y lam₂ β j₁ - smoothGrad X y lam₂ β j₂ = 0 := by linarith
    unfold smoothGrad at hsub
    have hxt : ∀ j : Fin m, (Xᵀ.mulVec (X.mulVec β - y)) j =
        ∑ i : Fin n, X i j * ((X.mulVec β) i - y i) := fun _ => rfl
    rw [hxt j₁, hxt j₂] at hsub
    unfold resid
    have hsum : (∑ i : Fin n, X i j₁ * ((X.mulVec β) i - y i)) -
        (∑ i : Fin n, X i j₂ * ((X.mulVec β) i - y i)) =
        -(∑ i : Fin n, (X i j₁ - X i j₂) * (y i - (X.mulVec β) i)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp only [Pi.sub_apply]
    linarith
  have hcs_sq : (∑ i : Fin n, (X i j₁ - X i j₂) * resid X y β i) ^ 2 ≤
      (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2) * sqNorm (resid X y β) := by
    unfold sqNorm
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => X i j₁ - X i j₂) (fun i => resid X y β i)
  have hres_le_y : sqNorm (resid X y β) ≤ sqNorm y := by
    have h0 := hmin 0
    unfold elasticNetObj at h0
    have hres0 : resid X y 0 = y := by ext i; simp [resid, Matrix.mulVec_zero]
    rw [hres0] at h0
    have hl10 : l1Norm (0 : Fin m → ℝ) = 0 := by simp [l1Norm]
    have hsq0 : sqNorm (0 : Fin m → ℝ) = 0 := by simp [sqNorm]
    rw [hl10, hsq0] at h0
    have hl1_nn : 0 ≤ lam₁ * l1Norm β := mul_nonneg hlam₁ (l1Norm_nonneg β)
    have hsq_nn : 0 ≤ (lam₂ / 2) * sqNorm β := mul_nonneg (by linarith) (sqNorm_nonneg β)
    linarith
  have hcol_nn : 0 ≤ ∑ i : Fin n, (X i j₁ - X i j₂) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq_bound : (lam₂ * (β j₁ - β j₂)) ^ 2 ≤
      (Real.sqrt (sqNorm y) * Real.sqrt (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2)) ^ 2 := by
    rw [hdiff_eq, mul_pow, Real.sq_sqrt (sqNorm_nonneg y), Real.sq_sqrt hcol_nn]
    calc (∑ i : Fin n, (X i j₁ - X i j₂) * resid X y β i) ^ 2
        ≤ (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2) * sqNorm (resid X y β) := hcs_sq
      _ ≤ (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2) * sqNorm y :=
          mul_le_mul_of_nonneg_left hres_le_y hcol_nn
      _ = sqNorm y * ∑ i : Fin n, (X i j₁ - X i j₂) ^ 2 := mul_comm _ _
  have habs : |lam₂ * (β j₁ - β j₂)| ≤
      Real.sqrt (sqNorm y) * Real.sqrt (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2) := by
    have hrhs_nn : 0 ≤ Real.sqrt (sqNorm y) * Real.sqrt (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq' : |lam₂ * (β j₁ - β j₂)| ^ 2 ≤
        (Real.sqrt (sqNorm y) * Real.sqrt (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2)) ^ 2 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg (lam₂ * (β j₁ - β j₂))]
  rw [abs_mul, abs_of_pos hlam₂] at habs
  have hdiv := (le_div_iff₀' hlam₂).mpr habs
  calc |β j₁ - β j₂|
      ≤ (Real.sqrt (sqNorm y) * Real.sqrt (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2)) / lam₂ := hdiv
    _ = (1 / lam₂) * Real.sqrt (sqNorm y) * Real.sqrt (∑ i : Fin n, (X i j₁ - X i j₂) ^ 2) := by ring

/-! ## Section 4: Mixtures of Regularized Regressions — Structural Laws & Non-Commutativity -/

/-- Simplex weight predicate: `p_r ≥ 0` and `∑_r p_r = 1`. -/
def IsSimplexWeights {k : ℕ} (p : Fin k → ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ ∑ r : Fin k, p r = 1

/-- Yeleyko–Yarova convex mixture of `k` regime regression coefficient vectors:
`β_mix = ∑_{r=1}^k p_r β^(r)`. -/
def mixtureEst {k m : ℕ} (p : Fin k → ℝ) (βs : Fin k → Fin m → ℝ) : Fin m → ℝ :=
  fun j => ∑ r : Fin k, p r * βs r j

/-- Support containment: a feature enters the mixture only if it is selected in at least one regime. -/
theorem mixture_support_subset {k m : ℕ} {p : Fin k → ℝ} {βs : Fin k → Fin m → ℝ} {j : Fin m}
    (h : mixtureEst p βs j ≠ 0) : ∃ r : Fin k, βs r j ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply h
  unfold mixtureEst
  exact Finset.sum_eq_zero fun r _ => by rw [hall r, mul_zero]

/-- `ℓ₁` norm contraction of regularized mixtures. -/
theorem mixture_l1_le {k m : ℕ} {p : Fin k → ℝ} (hp : ∀ r, 0 ≤ p r)
    (βs : Fin k → Fin m → ℝ) :
    l1Norm (mixtureEst p βs) ≤ ∑ r : Fin k, p r * l1Norm (βs r) := by
  unfold l1Norm mixtureEst
  calc ∑ j : Fin m, |∑ r : Fin k, p r * βs r j|
      ≤ ∑ j : Fin m, ∑ r : Fin k, |p r * βs r j| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin k, ∑ j : Fin m, |p r * βs r j| := Finset.sum_comm
    _ = ∑ r : Fin k, p r * ∑ j : Fin m, |βs r j| :=
        Finset.sum_congr rfl fun r _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hp r)]

/-- `ℓ₂²` norm contraction (Jensen inequality) for regularized mixtures. -/
theorem mixture_sqNorm_le {k m : ℕ} {p : Fin k → ℝ} (hp : IsSimplexWeights p)
    (βs : Fin k → Fin m → ℝ) :
    sqNorm (mixtureEst p βs) ≤ ∑ r : Fin k, p r * sqNorm (βs r) := by
  unfold sqNorm mixtureEst
  calc ∑ j : Fin m, (∑ r : Fin k, p r * βs r j) ^ 2
      ≤ ∑ j : Fin m, ∑ r : Fin k, p r * (βs r j) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun r : Fin k => Real.sqrt (p r)) (fun r : Fin k => Real.sqrt (p r) * βs r j)
        have hl : (∑ r : Fin k, Real.sqrt (p r) * (Real.sqrt (p r) * βs r j)) =
            ∑ r : Fin k, p r * βs r j :=
          Finset.sum_congr rfl fun r _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (hp.1 r)]
        have hr1 : (∑ r : Fin k, (Real.sqrt (p r)) ^ 2) = 1 := by
          have : (∑ r : Fin k, (Real.sqrt (p r)) ^ 2) = ∑ r : Fin k, p r :=
            Finset.sum_congr rfl fun r _ => Real.sq_sqrt (hp.1 r)
          rw [this, hp.2]
        have hr2 : (∑ r : Fin k, (Real.sqrt (p r) * βs r j) ^ 2) =
            ∑ r : Fin k, p r * (βs r j) ^ 2 :=
          Finset.sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt (hp.1 r)]
        rw [hl, hr1, hr2, one_mul] at hcs
        exact hcs
    _ = ∑ r : Fin k, ∑ j : Fin m, p r * (βs r j) ^ 2 := Finset.sum_comm
    _ = ∑ r : Fin k, p r * ∑ j : Fin m, (βs r j) ^ 2 :=
        Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm

/-- **Elastic-Net Mixture Grouping Bound (`mixture_grouping_bound`):**
If every regime `r` fits Elastic Net with `lam₂ > 0` and predictors `j₁, j₂` enter with the same
strict sign in each regime, the mixture coefficients satisfy the convexly weighted grouping bound. -/
theorem mixture_grouping_bound {k n m : ℕ} {p : Fin k → ℝ} (hp : ∀ r, 0 ≤ p r)
    (Xs : Fin k → Matrix (Fin n) (Fin m) ℝ) (ys : Fin k → Fin n → ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂)
    (βs : Fin k → Fin m → ℝ)
    (hmins : ∀ r, IsElasticNetMin (Xs r) (ys r) lam₁ lam₂ (βs r))
    {j₁ j₂ : Fin m} (hsame : ∀ r, 0 < βs r j₁ * βs r j₂) :
    |mixtureEst p βs j₁ - mixtureEst p βs j₂| ≤
      (1 / lam₂) * ∑ r : Fin k, p r *
        (Real.sqrt (sqNorm (ys r)) *
          Real.sqrt (∑ i : Fin n, (Xs r i j₁ - Xs r i j₂) ^ 2)) := by
  unfold mixtureEst
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc |∑ r : Fin k, (p r * βs r j₁ - p r * βs r j₂)|
      ≤ ∑ r : Fin k, |p r * βs r j₁ - p r * βs r j₂| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin k, (1 / lam₂) * (p r * (Real.sqrt (sqNorm (ys r)) *
          Real.sqrt (∑ i : Fin n, (Xs r i j₁ - Xs r i j₂) ^ 2))) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hfac : |p r * βs r j₁ - p r * βs r j₂| = p r * |βs r j₁ - βs r j₂| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (hp r)]
        rw [hfac]
        have hgb := elasticNet_grouping_bound hlam₁ hlam₂ (hmins r) (hsame r)
        have hmul := mul_le_mul_of_nonneg_left hgb (hp r)
        linarith

/-- **Inactive Coordinate Vanishing (`inactive_coord_eq_zero`):**
If predictor `j` is absent in regime `r` (`∀ i, X i j = 0`) and `lam₁ > 0 ∨ lam₂ > 0`, then
EVERY Elastic-Net / Lasso / Ridge global minimizer sets `β j = 0`. -/
theorem inactive_coord_eq_zero {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hreg : 0 < lam₁ ∨ 0 < lam₂)
    {β : Fin m → ℝ} (hmin : IsElasticNetMin X y lam₁ lam₂ β) {j : Fin m}
    (hcol0 : ∀ i : Fin n, X i j = 0) : β j = 0 := by
  have hkkt := (elasticNet_kkt_iff_global_min hlam₁ hlam₂).mpr hmin
  rcases hkkt with ⟨s, _, hs_sgn, hs_eq⟩
  have hXt0 : (Xᵀ.mulVec (X.mulVec β - y)) j = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hcol0 i, zero_mul]
  have heq : lam₂ * β j + lam₁ * s j = 0 := by
    have hj := hs_eq j
    unfold smoothGrad at hj
    rw [hXt0, zero_add] at hj
    exact hj
  by_contra hne
  rw [hs_sgn j hne] at heq
  split_ifs at heq with hpos
  · rcases hreg with h1 | h2 <;> nlinarith
  · have hneg : β j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    rcases hreg with h1 | h2 <;> nlinarith

/-- **Exact Block-Disjoint Regime Formula (`block_disjoint_mixture_formula`):**
When each predictor `j` belongs to a unique regime `owner j` (as in Yeleyko & Yarova's
factor-sifted model where regimes use disjoint predictors), every regularized mixture
(`lam₁ > 0 ∨ lam₂ > 0`) scales each regime's coefficient by its exact probability weight:
`β_mix j = p (owner j) * β^(owner j) j`. -/
theorem block_disjoint_mixture_formula {k n m : ℕ} (p : Fin k → ℝ)
    (Xs : Fin k → Matrix (Fin n) (Fin m) ℝ) (ys : Fin k → Fin n → ℝ)
    (owner : Fin m → Fin k)
    (hdisj : ∀ (r : Fin k) (j : Fin m), r ≠ owner j → ∀ i : Fin n, Xs r i j = 0)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hreg : 0 < lam₁ ∨ 0 < lam₂)
    (βs : Fin k → Fin m → ℝ)
    (hmins : ∀ r, IsElasticNetMin (Xs r) (ys r) lam₁ lam₂ (βs r)) (j : Fin m) :
    mixtureEst p βs j = p (owner j) * βs (owner j) j := by
  unfold mixtureEst
  rw [Finset.sum_eq_single (owner j)]
  · intro r _ hr
    rw [inactive_coord_eq_zero hlam₁ hlam₂ hreg (hmins r) (hdisj r j hr), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Universal Mixture Zero-Threshold (`mixture_vanishes_above_max_threshold`):**
When `lam₂ > 0` and `lam₁ ≥ |(X_rᵀ y_r)_j|` for every regime `r` and feature `j`,
every regime Elastic-Net estimator vanishes identically, hence `mixtureEst p βs = 0`. -/
theorem mixture_vanishes_above_max_threshold {k n m : ℕ} (p : Fin k → ℝ)
    (Xs : Fin k → Matrix (Fin n) (Fin m) ℝ) (ys : Fin k → Fin n → ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 < lam₂)
    (hbd : ∀ (r : Fin k) (j : Fin m), |((Xs r)ᵀ.mulVec (ys r)) j| ≤ lam₁)
    (βs : Fin k → Fin m → ℝ)
    (hmins : ∀ r, IsElasticNetMin (Xs r) (ys r) lam₁ lam₂ (βs r)) :
    mixtureEst p βs = 0 := by
  ext j
  unfold mixtureEst
  refine Finset.sum_eq_zero fun r _ => ?_
  have h0min := (elasticNet_zero_iff_below_threshold (Xs r) (ys r) hlam₁ (le_of_lt hlam₂)).mpr (hbd r)
  have hreq : βs r = 0 := elasticNet_unique_minimizer hlam₁ hlam₂ (hmins r) h0min
  rw [hreq]; simp

/-- **Strict Non-Commutativity of Lasso Mixtures (`lasso_noncommutativity_witness`):**
Even on identical `1 × 1` orthonormal design `X = [1]` and equal weights `p = (1/2, 1/2)`,
mixing two regime Lasso estimators (`y₁ = 3`, `y₂ = -1`, `lam₁ = 2`) yields `β_mix = 1/2`,
whereas applying Lasso to the mixed response `y_mix = 1` yields `β_pool = 0 ≠ 1/2`! -/
theorem lasso_noncommutativity_witness :
    let X : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y₁ : Fin 1 → ℝ := ![3]
    let y₂ : Fin 1 → ℝ := ![-1]
    let y_mix : Fin 1 → ℝ := fun i => p 0 * y₁ i + p 1 * y₂ i
    let β₁ : Fin 1 → ℝ := ![1]
    let β₂ : Fin 1 → ℝ := ![0]
    let β_pool : Fin 1 → ℝ := ![0]
    IsSimplexWeights p ∧
    IsElasticNetMin X y₁ 2 0 β₁ ∧
    IsElasticNetMin X y₂ 2 0 β₂ ∧
    IsElasticNetMin X y_mix 2 0 β_pool ∧
    mixtureEst p ![β₁, β₂] 0 = 1 / 2 ∧
    β_pool 0 = 0 ∧
    mixtureEst p ![β₁, β₂] 0 ≠ β_pool 0 := by
  intro X p y₁ y₂ y_mix β₁ β₂ β_pool
  have hortho : Xᵀ * X = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [X, Matrix.mul_apply]
  have h1_min := (ortho_elasticNet_exact_solution (X := X) (y := y₁) (c := 1) (lam₁ := 2) (lam₂ := 0)
    zero_le_one (by norm_num) le_rfl (by norm_num) hortho).1
  have h2_min := (ortho_elasticNet_exact_solution (X := X) (y := y₂) (c := 1) (lam₁ := 2) (lam₂ := 0)
    zero_le_one (by norm_num) le_rfl (by norm_num) hortho).1
  have hm_min := (ortho_elasticNet_exact_solution (X := X) (y := y_mix) (c := 1) (lam₁ := 2) (lam₂ := 0)
    zero_le_one (by norm_num) le_rfl (by norm_num) hortho).1
  have hβ1_eq : (fun j => softThresh 2 ((Xᵀ.mulVec y₁) j) / (1 + 0)) = β₁ := by
    ext j; fin_cases j
    simp [X, y₁, β₁, softThresh, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; norm_num
  have hβ2_eq : (fun j => softThresh 2 ((Xᵀ.mulVec y₂) j) / (1 + 0)) = β₂ := by
    ext j; fin_cases j
    simp [X, y₂, β₂, softThresh, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; norm_num
  have hβp_eq : (fun j => softThresh 2 ((Xᵀ.mulVec y_mix) j) / (1 + 0)) = β_pool := by
    ext j; fin_cases j
    simp [X, y_mix, y₁, y₂, p, β_pool, softThresh, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    norm_num
  rw [hβ1_eq] at h1_min
  rw [hβ2_eq] at h2_min
  rw [hβp_eq] at hm_min
  have hmix : mixtureEst p ![β₁, β₂] 0 = 1 / 2 := by
    simp [mixtureEst, Fin.sum_univ_two, p, β₁, β₂]
  refine ⟨⟨fun r => by fin_cases r <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩,
    h1_min, h2_min, hm_min, hmix, rfl, ?_⟩
  rw [hmix]; norm_num [β_pool]

/-- **Strict Non-Commutativity of Elastic-Net Mixtures (`elasticNet_noncommutativity_witness`):**
For `X = [1]`, `p = (1/2, 1/2)`, `y₁ = 3`, `y₂ = -1`, `lam₁ = 2`, `lam₂ = 1`:
`β_mix = 1/4 ≠ 0 = β_pool`! -/
theorem elasticNet_noncommutativity_witness :
    let X : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y₁ : Fin 1 → ℝ := ![3]
    let y₂ : Fin 1 → ℝ := ![-1]
    let y_mix : Fin 1 → ℝ := fun i => p 0 * y₁ i + p 1 * y₂ i
    let β₁ : Fin 1 → ℝ := ![1 / 2]
    let β₂ : Fin 1 → ℝ := ![0]
    let β_pool : Fin 1 → ℝ := ![0]
    IsElasticNetMin X y₁ 2 1 β₁ ∧
    IsElasticNetMin X y₂ 2 1 β₂ ∧
    IsElasticNetMin X y_mix 2 1 β_pool ∧
    mixtureEst p ![β₁, β₂] 0 = 1 / 4 ∧
    mixtureEst p ![β₁, β₂] 0 ≠ β_pool 0 := by
  intro X p y₁ y₂ y_mix β₁ β₂ β_pool
  have hortho : Xᵀ * X = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [X, Matrix.mul_apply]
  have h1_min := (ortho_elasticNet_exact_solution (X := X) (y := y₁) (c := 1) (lam₁ := 2) (lam₂ := 1)
    zero_le_one (by norm_num) zero_le_one (by norm_num) hortho).1
  have h2_min := (ortho_elasticNet_exact_solution (X := X) (y := y₂) (c := 1) (lam₁ := 2) (lam₂ := 1)
    zero_le_one (by norm_num) zero_le_one (by norm_num) hortho).1
  have hm_min := (ortho_elasticNet_exact_solution (X := X) (y := y_mix) (c := 1) (lam₁ := 2) (lam₂ := 1)
    zero_le_one (by norm_num) zero_le_one (by norm_num) hortho).1
  have hβ1_eq : (fun j => softThresh 2 ((Xᵀ.mulVec y₁) j) / (1 + 1)) = β₁ := by
    ext j; fin_cases j
    simp [X, y₁, β₁, softThresh, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; norm_num
  have hβ2_eq : (fun j => softThresh 2 ((Xᵀ.mulVec y₂) j) / (1 + 1)) = β₂ := by
    ext j; fin_cases j
    simp [X, y₂, β₂, softThresh, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; norm_num
  have hβp_eq : (fun j => softThresh 2 ((Xᵀ.mulVec y_mix) j) / (1 + 1)) = β_pool := by
    ext j; fin_cases j
    simp [X, y_mix, y₁, y₂, p, β_pool, softThresh, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    norm_num
  rw [hβ1_eq] at h1_min
  rw [hβ2_eq] at h2_min
  rw [hβp_eq] at hm_min
  have hmix : mixtureEst p ![β₁, β₂] 0 = 1 / 4 := by
    simp [mixtureEst, Fin.sum_univ_two, p, β₁, β₂]; norm_num
  refine ⟨h1_min, h2_min, hm_min, hmix, ?_⟩
  rw [hmix]; simp [β_pool]

/-- **Strict Non-Commutativity of Heterogeneous-Gram Ridge Mixtures:**
Even for linear Ridge regression (`lam₁ = 0, lam₂ = 1`), when regimes have different design scales
`X₁ = [1]` (`y₁ = 1`) and `X₂ = [2]` (`y₂ = 2`) with `p = (1/2, 1/2)`, the two-stage Ridge
mixture is `13/20`, whereas the weighted-pooled Ridge minimizer of
`(1/2)·(1/2)(1 - β)² + (1/2)·(1/2)(2 - 2β)² + (1/2)β²` is `5/7 ≠ 13/20`. -/
theorem ridge_heterogeneous_noncommutativity :
    let X₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let X₂ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y₁ : Fin 1 → ℝ := ![1]
    let y₂ : Fin 1 → ℝ := ![2]
    let β₁ : Fin 1 → ℝ := ![1 / 2]
    let β₂ : Fin 1 → ℝ := ![4 / 5]
    let β_pool : ℝ := 5 / 7
    IsElasticNetMin X₁ y₁ 0 1 β₁ ∧
    IsElasticNetMin X₂ y₂ 0 1 β₂ ∧
    (∀ β : ℝ,
      (1 / 4) * (1 - β_pool) ^ 2 + (1 / 4) * (2 - 2 * β_pool) ^ 2 + (1 / 2) * β_pool ^ 2 ≤
      (1 / 4) * (1 - β) ^ 2 + (1 / 4) * (2 - 2 * β) ^ 2 + (1 / 2) * β ^ 2) ∧
    mixtureEst p ![β₁, β₂] 0 = 13 / 20 ∧
    mixtureEst p ![β₁, β₂] 0 ≠ β_pool := by
  intro X₁ X₂ p y₁ y₂ β₁ β₂ β_pool
  have h1 : IsElasticNetMin X₁ y₁ 0 1 β₁ := by
    rw [ridge_min_iff_normal_eq zero_le_one]
    ext i; fin_cases i
    simp [ridgeGram, X₁, y₁, β₁, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    norm_num
  have h2 : IsElasticNetMin X₂ y₂ 0 1 β₂ := by
    rw [ridge_min_iff_normal_eq zero_le_one]
    ext i; fin_cases i
    simp [ridgeGram, X₂, y₂, β₂, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    norm_num
  have hpool : ∀ β : ℝ,
      (1 / 4) * (1 - β_pool) ^ 2 + (1 / 4) * (2 - 2 * β_pool) ^ 2 + (1 / 2) * β_pool ^ 2 ≤
      (1 / 4) * (1 - β) ^ 2 + (1 / 4) * (2 - 2 * β) ^ 2 + (1 / 2) * β ^ 2 := by
    intro β
    have hid :
        ((1 / 4) * (1 - β) ^ 2 + (1 / 4) * (2 - 2 * β) ^ 2 + (1 / 2) * β ^ 2) -
        ((1 / 4) * (1 - β_pool) ^ 2 + (1 / 4) * (2 - 2 * β_pool) ^ 2 + (1 / 2) * β_pool ^ 2) =
        (7 / 4) * (β - 5 / 7) ^ 2 := by
      dsimp [β_pool]; ring
    nlinarith [sq_nonneg (β - 5 / 7)]
  have hmix : mixtureEst p ![β₁, β₂] 0 = 13 / 20 := by
    simp [mixtureEst, Fin.sum_univ_two, p, β₁, β₂]; norm_num
  refine ⟨h1, h2, hpool, hmix, ?_⟩
  rw [hmix]; dsimp [β_pool]; norm_num

/-- **Collinear Factor Separation: Lasso Non-Uniqueness vs. Elastic-Net Global Uniqueness:**
On two perfectly collinear predictors `X = [1, 1]`, `y = [2]`, `lam₁ = 1`:
- **Lasso (`lam₂ = 0`)** admits an entire continuum `{(θ, 1 - θ) : θ ∈ [0, 1]}` of global minimizers
  (making mixture coefficients non-identifiable),
- **Elastic Net (`lam₂ = 1`)** has the UNIQUE global minimizer `(1/3, 1/3)`! -/
theorem lasso_collinear_nonunique_vs_elasticNet_unique :
    let X : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let y : Fin 1 → ℝ := ![2]
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → IsElasticNetMin X y 1 0 ![θ, 1 - θ]) ∧
    (IsElasticNetMin X y 1 1 ![1 / 3, 1 / 3] ∧
      ∀ β : Fin 2 → ℝ, IsElasticNetMin X y 1 1 β → β = ![1 / 3, 1 / 3]) := by
  intro X y
  refine ⟨?_, ?_⟩
  · intro θ h0 h1
    rw [← elasticNet_kkt_iff_global_min zero_le_one le_rfl]
    refine ⟨![1, 1], ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> norm_num
    · intro j hne
      fin_cases j
      · have hpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hne)
        simp [hpos]
      · have hpos : 0 < 1 - θ := lt_of_le_of_ne (by linarith) (Ne.symm hne)
        simp [hpos]
    · intro j
      fin_cases j <;>
      · simp [smoothGrad, X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
  · have hen_min : IsElasticNetMin X y 1 1 ![1 / 3, 1 / 3] := by
      rw [← elasticNet_kkt_iff_global_min zero_le_one zero_le_one]
      refine ⟨![1, 1], ?_, ?_, ?_⟩
      · intro j; fin_cases j <;> norm_num
      · intro j _; fin_cases j <;> norm_num
      · intro j; fin_cases j <;>
        · simp [smoothGrad, X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          norm_num
    exact ⟨hen_min, fun β hβ => elasticNet_unique_minimizer zero_le_one zero_lt_one hβ hen_min⟩

/-! ## Section 5: Mixture Variance Correction, Hoerl–Kennard MSE Dominance, & Benchmark Audit -/

/-- **Mixture Error Variance Bounds (Correcting Yeleyko & Yarova 2025, Proposition 1):**
For independent unit-variance regime errors `ε_r ~ N(0, 1)`, the mixture error `ε = ∑ p_r ε_r`
has variance `∑ p_r² ∈ [1/k, 1]`, which is **strictly less than 1** whenever at least two regimes
have positive weight (`p_{r₁} > 0, p_{r₂} > 0, r₁ ≠ r₂`). -/
theorem mixture_error_variance_bounds {k : ℕ} (hk : 0 < k) {p : Fin k → ℝ}
    (hp : IsSimplexWeights p) :
    (1 / (k : ℝ) ≤ ∑ r : Fin k, (p r) ^ 2) ∧
    (∑ r : Fin k, (p r) ^ 2 ≤ 1) ∧
    ((∃ r₁ r₂ : Fin k, r₁ ≠ r₂ ∧ 0 < p r₁ ∧ 0 < p r₂) →
      ∑ r : Fin k, (p r) ^ 2 < 1) := by
  have hlower : 1 / (k : ℝ) ≤ ∑ r : Fin k, (p r) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ)) p
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hp.2] at hcs
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact (div_le_iff₀' hk_pos).mpr (by linarith)
  have hle1 : ∀ r : Fin k, p r ≤ 1 := fun r => by
    have hsingle := Finset.single_le_sum (fun s _ => hp.1 s) (Finset.mem_univ r)
    linarith [hp.2]
  have hupper : ∑ r : Fin k, (p r) ^ 2 ≤ 1 := by
    calc ∑ r : Fin k, (p r) ^ 2
        ≤ ∑ r : Fin k, p r := Finset.sum_le_sum fun r _ => by nlinarith [hp.1 r, hle1 r]
      _ = 1 := hp.2
  refine ⟨hlower, hupper, ?_⟩
  rintro ⟨r₁, r₂, hne, hr1, hr2⟩
  have hr1_lt : p r₁ < 1 := by
    have hpair : p r₁ + p r₂ ≤ ∑ r : Fin k, p r := by
      have hsub : ({r₁, r₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hp.1 r
      rw [Finset.sum_pair hne] at hle
      exact hle
    linarith [hp.2]
  have hstrict : (p r₁) ^ 2 < p r₁ := by nlinarith
  calc ∑ r : Fin k, (p r) ^ 2
      < ∑ r : Fin k, p r :=
        Finset.sum_lt_sum (fun r _ => by nlinarith [hp.1 r, hle1 r])
          ⟨r₁, Finset.mem_univ r₁, hstrict⟩
    _ = 1 := hp.2

/-- Exact MSE of the orthogonal-regime Ridge mixture estimator `β̂_mix(lam₂)` for true regime
parameters `βstar`, Gram scales `c_r > 0`, and noise variance `σ²`:
`MSE(lam₂) = ∑_j (∑_r p_r (lam₂ / (c_r + lam₂)) β*_{r,j})² + ∑_r p_r² m σ² c_r / (c_r + lam₂)²`. -/
def orthoRidgeMixtureMSE {k m : ℕ} (p c : Fin k → ℝ) (βstar : Fin k → Fin m → ℝ)
    (σSq lam₂ : ℝ) : ℝ :=
  (∑ j : Fin m, (∑ r : Fin k, p r * (lam₂ / (c r + lam₂)) * βstar r j) ^ 2) +
    ∑ r : Fin k, (p r) ^ 2 * (m : ℝ) * σSq * (c r / (c r + lam₂) ^ 2)

/-- **Hoerl–Kennard Existence Theorem for Ridge Mixtures (`ridge_mixture_mse_strictly_dominates_ols`):**
For ANY `k ≥ 1` orthogonal regimes with scales `c_r > 0`, simplex weights `p_r`, `m ≥ 1`
predictors, noise variance `σ² > 0`, and arbitrary true regime vectors `β*`, there exists an
explicit positive threshold `lam₂* > 0` such that for ALL `lam₂ ∈ (0, lam₂*)`, the Ridge mixture
strictly dominates the OLS mixture (`lam₂ = 0`) in total mean squared error! -/
theorem ridge_mixture_mse_strictly_dominates_ols {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {p c : Fin k → ℝ} (hp : IsSimplexWeights p) (hc : ∀ r, 0 < c r)
    (βstar : Fin k → Fin m → ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    ∃ lamStar : ℝ, 0 < lamStar ∧ ∀ lam₂ : ℝ, 0 < lam₂ → lam₂ < lamStar →
      orthoRidgeMixtureMSE p c βstar σSq lam₂ < orthoRidgeMixtureMSE p c βstar σSq 0 := by
  -- Positive linear variance-reduction slope `V₁` and quadratic bias ceiling `B₂`
  let V₁ : ℝ := ∑ r : Fin k, (p r) ^ 2 * (m : ℝ) * σSq / (2 * (c r) ^ 2)
  let B₂ : ℝ := ∑ j : Fin m, (∑ r : Fin k, p r * |βstar r j| / c r) ^ 2
  have hV₁_pos : 0 < V₁ := by
    -- Since `∑ p_r = 1`, some `p r₀ > 0`
    have hex : ∃ r₀ : Fin k, 0 < p r₀ := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ r : Fin k, p r = 0 :=
        Finset.sum_eq_zero fun r _ => le_antisymm (hall r) (hp.1 r)
      linarith [hp.2]
    rcases hex with ⟨r₀, hr₀⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hterm_pos : 0 < (p r₀) ^ 2 * (m : ℝ) * σSq / (2 * (c r₀) ^ 2) :=
      div_pos (mul_pos (mul_pos (sq_pos_of_pos hr₀) hm_pos) hσ) (mul_pos two_pos (sq_pos_of_pos (hc r₀)))
    have hle : (p r₀) ^ 2 * (m : ℝ) * σSq / (2 * (c r₀) ^ 2) ≤ V₁ :=
      Finset.single_le_sum
        (fun r _ => div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt hm_pos)) (le_of_lt hσ))
          (by positivity))
        (Finset.mem_univ r₀)
    linarith
  have hB₂_nn : 0 ≤ B₂ := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let cMin : ℝ := Finset.univ.inf' hne c
  have hcMin_pos : 0 < cMin := by
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' hne c
    have : cMin = c r₀ := hr₀
    rw [this]; exact hc r₀
  have hcMin_le : ∀ r : Fin k, cMin ≤ c r := fun r => Finset.inf'_le c (Finset.mem_univ r)
  let lamStar : ℝ := min cMin (V₁ / (B₂ + 1))
  refine ⟨lamStar, lt_min hcMin_pos (div_pos hV₁_pos (by linarith)), fun lam₂ hlam₂_pos hlam₂_lt => ?_⟩
  have hlam₂_cMin : lam₂ < cMin := lt_of_lt_of_le hlam₂_lt (min_le_left _ _)
  have hlam₂_ratio : lam₂ < V₁ / (B₂ + 1) := lt_of_lt_of_le hlam₂_lt (min_le_right _ _)
  -- Step 1: OLS MSE has zero bias
  have hols_bias : (∑ j : Fin m, (∑ r : Fin k, p r * (0 / (c r + 0)) * βstar r j) ^ 2) = 0 := by
    simp
  -- Step 2: Upper bound on Ridge bias squared `≤ lam₂² * B₂`
  have hbias_le :
      (∑ j : Fin m, (∑ r : Fin k, p r * (lam₂ / (c r + lam₂)) * βstar r j) ^ 2) ≤ lam₂ ^ 2 * B₂ := by
    dsimp only [B₂]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have habs : |∑ r : Fin k, p r * (lam₂ / (c r + lam₂)) * βstar r j| ≤
        lam₂ * ∑ r : Fin k, p r * |βstar r j| / c r := by
      rw [Finset.mul_sum]
      calc |∑ r : Fin k, p r * (lam₂ / (c r + lam₂)) * βstar r j|
          ≤ ∑ r : Fin k, |p r * (lam₂ / (c r + lam₂)) * βstar r j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin k, lam₂ * (p r * |βstar r j| / c r) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hcr : 0 < c r := hc r
            have hden : 0 < c r + lam₂ := by linarith
            rw [abs_mul, abs_mul, abs_of_nonneg (hp.1 r),
                abs_of_pos (div_pos hlam₂_pos hden)]
            have hfrac : lam₂ / (c r + lam₂) ≤ lam₂ / c r :=
              div_le_div_of_nonneg_left (le_of_lt hlam₂_pos) hcr (by linarith)
            have h1 := mul_le_mul_of_nonneg_left hfrac (hp.1 r)
            have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (βstar r j))
            have heq : p r * (lam₂ / c r) * |βstar r j| = lam₂ * (p r * |βstar r j| / c r) := by ring
            linarith
    have hnn_rhs : 0 ≤ lam₂ * ∑ r : Fin k, p r * |βstar r j| / c r :=
      mul_nonneg (le_of_lt hlam₂_pos) (Finset.sum_nonneg fun r _ =>
        div_nonneg (mul_nonneg (hp.1 r) (abs_nonneg _)) (le_of_lt (hc r)))
    have hsq : (∑ r : Fin k, p r * (lam₂ / (c r + lam₂)) * βstar r j) ^ 2 ≤
        (lam₂ * ∑ r : Fin k, p r * |βstar r j| / c r) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hnn_rhs]; exact habs)
    rw [mul_pow] at hsq
    exact hsq
  -- Step 3: Lower bound on Ridge variance reduction `≥ lam₂ * V₁`
  have hvar_drop :
      lam₂ * V₁ ≤
      (∑ r : Fin k, (p r) ^ 2 * (m : ℝ) * σSq * (c r / (c r + 0) ^ 2)) -
      (∑ r : Fin k, (p r) ^ 2 * (m : ℝ) * σSq * (c r / (c r + lam₂) ^ 2)) := by
    dsimp only [V₁]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have hcr : 0 < c r := hc r
    have hlam_le_cr : lam₂ ≤ c r := le_of_lt (lt_of_lt_of_le hlam₂_cMin (hcMin_le r))
    have hden_pos : 0 < (c r + lam₂) ^ 2 := sq_pos_of_pos (by linarith)
    have hcoeff_nn : 0 ≤ (p r) ^ 2 * (m : ℝ) * σSq := by positivity
    have hdiff_frac :
        c r / (c r + 0) ^ 2 - c r / (c r + lam₂) ^ 2 =
        lam₂ * (2 * c r + lam₂) / (c r * (c r + lam₂) ^ 2) := by
      have hc0 : c r ≠ 0 := ne_of_gt hcr
      have hd0 : c r + lam₂ ≠ 0 := ne_of_gt (by linarith)
      field_simp [hc0, hd0]; ring
    have hfrac_ge : lam₂ / (2 * (c r) ^ 2) ≤ lam₂ * (2 * c r + lam₂) / (c r * (c r + lam₂) ^ 2) := by
      rw [div_le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hcr)) (mul_pos hcr hden_pos)]
      have hdiff_nn : 0 ≤ (lam₂ * c r) * (3 * (c r) ^ 2 - lam₂ ^ 2) :=
        mul_nonneg (le_of_lt (mul_pos hlam₂_pos hcr)) (by nlinarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac_ge hcoeff_nn
    have hlhs : lam₂ * ((p r) ^ 2 * (m : ℝ) * σSq / (2 * (c r) ^ 2)) =
        (p r) ^ 2 * (m : ℝ) * σSq * (lam₂ / (2 * (c r) ^ 2)) := by ring
    have hrhs : (p r) ^ 2 * (m : ℝ) * σSq * (c r / (c r + 0) ^ 2) -
        (p r) ^ 2 * (m : ℝ) * σSq * (c r / (c r + lam₂) ^ 2) =
        (p r) ^ 2 * (m : ℝ) * σSq * (c r / (c r + 0) ^ 2 - c r / (c r + lam₂) ^ 2) := by ring
    rw [hlhs, hrhs, hdiff_frac]
    exact hmul
  -- Combine: `Bias² ≤ lam₂² B₂ < lam₂ V₁ ≤ VarDrop`
  have hstrict : lam₂ ^ 2 * B₂ < lam₂ * V₁ := by
    have h1 : lam₂ * (B₂ + 1) < V₁ := (lt_div_iff₀ (by linarith)).mp hlam₂_ratio
    nlinarith
  unfold orthoRidgeMixtureMSE
  rw [hols_bias, zero_add]
  linarith

/-- **Worked Benchmark Audit of Yeleyko & Yarova (2025, pp. 223–224):**
Verifies the exact rational mixture coefficients for the 3-regime profit model
(`p = (0.5, 0.3, 0.2)`, `Y₁, Y₂, Y₃`), proving:
1. Exact mixture error variance `∑ p_r² = 19/50 = 0.38 < 1` (contradicting Proposition 1's `N(0, 1)`),
2. Exact `X₁` mixture coefficient is `+27/20 = +1.35 ≠ -1.35` (catching the p. 224 sign slip),
3. Exact rational values for intercept and all six predictors `X₁, ..., X₆`. -/
theorem yeleyko_yarova_2025_example_audit :
    let p : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]
    let βs : Fin 3 → Fin 7 → ℝ :=
      ![ ![-240, 27 / 10, 945 / 100, 0, 0, 0, 0],
         ![23945 / 100, 0, 96 / 1000, -1586 / 1000, -97 / 100, 0, 0],
         ![698 / 100, 0, 0, 0, -24 / 1000, 94 / 100, 11 / 100] ]
    IsSimplexWeights p ∧
    (∑ r : Fin 3, (p r) ^ 2 = 19 / 50) ∧
    (∑ r : Fin 3, (p r) ^ 2 < 1) ∧
    mixtureEst p βs 0 = -46769 / 1000 ∧
    mixtureEst p βs 1 = 27 / 20 ∧
    mixtureEst p βs 1 ≠ -27 / 20 ∧
    mixtureEst p βs 2 = 47538 / 10000 ∧
    mixtureEst p βs 3 = -4758 / 10000 ∧
    mixtureEst p βs 4 = -2958 / 10000 ∧
    mixtureEst p βs 5 = 188 / 1000 ∧
    mixtureEst p βs 6 = 22 / 1000 := by
  intro p βs
  refine ⟨⟨fun r => by fin_cases r <;> norm_num [p],
      by simp [Fin.sum_univ_three, p]; norm_num⟩,
    by simp [Fin.sum_univ_three, p]; norm_num,
    by simp [Fin.sum_univ_three, p]; norm_num,
    by simp [mixtureEst, Fin.sum_univ_three, p, βs]; norm_num,
    by simp [mixtureEst, Fin.sum_univ_three, p, βs]; norm_num,
    by simp [mixtureEst, Fin.sum_univ_three, p, βs]; norm_num,
    by simp [mixtureEst, Fin.sum_univ_three, p, βs]; norm_num,
    by simp [mixtureEst, Fin.sum_univ_three, p, βs]; norm_num,
    by simp [mixtureEst, Fin.sum_univ_three, p, βs]; norm_num,
    by simp [mixtureEst, Fin.sum_univ_three, p, βs]; norm_num,
    by simp [mixtureEst, Fin.sum_univ_three, p, βs]; norm_num⟩

end

end Form20696
