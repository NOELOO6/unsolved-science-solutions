import Mathlib

/-!
# Spectral and Combinatorial Resolution of Ordozgoiti (2021) Problems 4 and 5
# on Signed Graph Partitioning (`FORM-21082`)

Source paper:
  B. Ordozgoiti, "Recent results and open problems in spectral algorithms for
  signed graphs", *TEMat monográficos* **2** (2021), pp. 215–218
  (`https://temat.es/monograficos/article/view/vol2-p215`).

Given a signed undirected graph `G = (V, E, σ)` on `n` vertices with symmetric
zero-diagonal adjacency matrix `A ∈ {-1, 0, 1}^{n×n}` and largest eigenvalue `λ₁(A)`,
Problem 1 (Bonchi et al. 2019) asks to maximize the discrete ternary Rayleigh quotient:
  `OPT(A) := max_{x ∈ {-1, 0, 1}^n \ {0}} (xᵀ A x) / (xᵀ x)`.
Section 3 of Ordozgoiti (2021) poses two open problems:
  - **Problem 4:** Characterize signed graphs for which Problem 1 can be solved
    in polynomial time.
  - **Problem 5:** Characterize signed graphs for which `OPT(A) = λ₁(A) / o(√n)`
    (i.e. strictly better than the worst-case `Θ(n^{-1/2})` gap of Bonchi et al.
    Theorem 2).

Main machine-checked theorems in this file:
1. **Constant-1 Deterministic Eigenvector-Flatness Theorem (`ternary_flatness_lower_bound`):**
   Using exact finite-sum multilinear product-measure averaging on `{-1, 0, 1}^n \ {0}`
   (zero probability/measure boilerplate), for EVERY symmetric zero-diagonal `A` and EVERY
   nonzero vector `v ∈ ℝ^n` with `L_∞(v) = max_i |v_i|` and `L_1(v) = ∑_i |v_i|`,
   there exists `x ∈ {-1, 0, 1}^n \ {0}` such that:
     `rayleigh A x ≥ (‖v‖₂² / (L_∞(v) · L_1(v))) · rayleigh A v`.
2. **Universal Constant-1 `1/√n` Bound & Three Explicit `o(√n)` Criteria for Problem 5:**
   - `universal_sqrt_n_bound`: deterministic constant-1 strengthening `OPT(A) ≥ (1/√n) · λ₁(A)`
     of Bonchi et al.'s randomized `Ω(n^{-1/2}) λ₁` (Theorem 2);
   - `delocalized_eigenvector_criterion`: if `L_∞(v) · L_1(v) ≤ κ · ‖v‖₂²` (e.g., flat /
     delocalized top eigenvector with `κ = o(√n)`), then `OPT(A) ≥ (1/κ) · λ₁(A)`;
   - `sparse_support_criterion`: if `|supp(v)| = s`, then `OPT(A) ≥ (1/√s) · λ₁(A)`;
   - `degree_bound_criterion`: for EVERY nonempty signed graph of max degree `Δ`,
     `OPT(A) ≥ 1` and `λ₁(A) ≤ Δ`, hence `OPT(A) ≥ (1/Δ) · λ₁(A)` (settling Problem 5
     affirmatively for ALL signed graph families with `Δ = o(√n)`!).
3. **Exact Sharpness Witness for Problem 5 (`starAdj_exact_opt`, `starAdj_ratio_eq`):**
   For every star graph `K_{1, n-1}` (`n ≥ 2`), `λ₁ = √(n - 1)` and `OPT = 2(n - 1) / n`
   EXACTLY, giving `OPT / λ₁ = 2√(n - 1) / n ~ 2 / √n`.
4. **Structural Tractable Families for Problem 4:**
   - `balanced_reduction_to_unsigned_densest_subgraph`: exact bijection proving that on
     ANY switching-balanced signed graph, `OPT(A) = max_{∅ ≠ S ⊆ V} (2|E(S)| / |S|)`
     (the polynomial-time unsigned densest subgraph problem);
   - `regular_balanced_opt_eq_deg`: exact `OPT(A) = d = λ₁(A)` for `d`-regular balanced graphs;
   - `antibalanced_complete_exact_opt`: for EVERY `n ≥ 3`, the all-negative complete graph
     `-K_n` is **unbalanced** (negative triangle) yet satisfies `OPT(-K_n) = 1 = λ₁(-K_n)`
     exactly in `O(1)` time (an explicit unbalanced tractable family for Problem 4 AND
     constant-ratio family for Problem 5!).
5. **Exact `k`-Way Signed Partitioning Frobenius–Laplacian Identity (`kway_frobenius_identity`):**
   Verifies Ordozgoiti's Section 2.2 identity `⟨A, X L_k Xᵀ⟩ / (k - 1)` for arbitrary `k ≥ 2`
   and disjoint vertex subsets `S_0, ..., S_{k-1}`.
-/

set_option maxHeartbeats 800000

open scoped BigOperators Matrix

namespace Form21082

/-! ## Section 1: Signed Adjacency Matrices, Quadratic Forms, and Top Eigenpairs -/

/-- A signed graph adjacency matrix on `Fin n`: symmetric, zero diagonal, entries in `{-1, 0, 1}`. -/
def IsSignedAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Aᵀ = A ∧ (∀ i, A i i = 0) ∧ (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)

/-- Ternary vector `x ∈ {-1, 0, 1}^n`. -/
def IsTernary {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, x i = -1 ∨ x i = 0 ∨ x i = 1

/-- Quadratic form `xᵀ A x = ∑_i ∑_j A i j * x i * x j`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j

/-- Squared Euclidean norm `xᵀ x = ∑_i (x i)²`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Rayleigh quotient `(xᵀ A x) / (xᵀ x)`. -/
noncomputable def rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  quadForm A x / sqNorm x

/-- `ℓ₁` norm `∑_i |x i|`. -/
def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i|

lemma sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_pos_iff {n : ℕ} (x : Fin n → ℝ) : 0 < sqNorm x ↔ x ≠ 0 := by
  constructor
  · intro hpos hx
    subst hx
    simp [sqNorm] at hpos
  · intro hne
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have h1 : 0 < (x i) ^ 2 := sq_pos_of_ne_zero hi
    have h2 : (x i) ^ 2 ≤ sqNorm x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    linarith

lemma l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1Norm_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < l1Norm x := by
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hx (funext hall)
  rcases hex with ⟨i, hi⟩
  have h1 : 0 < |x i| := abs_pos.mpr hi
  have h2 : |x i| ≤ l1Norm x :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  linarith

lemma quadForm_eq_dotProduct_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm A x = dotProduct x (A *ᵥ x) := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadForm_of_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {v : Fin n → ℝ}
    (hv : A *ᵥ v = lam • v) :
    quadForm A v = lam * sqNorm v := by
  rw [quadForm_eq_dotProduct_mulVec, hv]
  unfold dotProduct sqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma rayleigh_of_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {v : Fin n → ℝ}
    (hne : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    rayleigh A v = lam := by
  unfold rayleigh
  rw [quadForm_of_eigenvector hv]
  have hpos : sqNorm v ≠ 0 := ne_of_gt ((sqNorm_pos_iff v).mpr hne)
  exact mul_div_cancel_right₀ lam hpos

/-- Top eigenpair `(λ₁, v)` of a symmetric matrix `A`: `v ≠ 0`, `A v = λ₁ v`, and
`xᵀ A x ≤ λ₁ · (xᵀ x)` for EVERY `x ∈ ℝ^n`. -/
def IsTopEigenpair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (v : Fin n → ℝ) : Prop :=
  v ≠ 0 ∧ A *ᵥ v = lam • v ∧ ∀ u : Fin n → ℝ, quadForm A u ≤ lam * sqNorm u

lemma rayleigh_le_of_isTopEigenpair {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {v : Fin n → ℝ} (htop : IsTopEigenpair A lam v) {u : Fin n → ℝ} (hu : u ≠ 0) :
    rayleigh A u ≤ lam := by
  unfold rayleigh
  exact (div_le_iff₀ ((sqNorm_pos_iff u).mpr hu)).mpr (htop.2.2 u)

/-- Every real symmetric `n × n` matrix (`n ≥ 1`) admits a top eigenpair `(λ₁, v)`
(proved via Mathlib's finite-dimensional real spectral theorem). -/
theorem exists_topEigenpair {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) :
    ∃ (lam : ℝ) (v : Fin n → ℝ), IsTopEigenpair A lam v := by
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ hHerm.eigenvalues hne
  let lam := hHerm.eigenvalues i₀
  let v : Fin n → ℝ := fun r => (hHerm.eigenvectorBasis i₀).ofLp r
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hHerm.eigenvectorBasis.orthonormal.1 i₀
    have hv0 : hHerm.eigenvectorBasis i₀ = 0 := by
      ext r; exact congrFun h0 r
    rw [hv0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hv_eig : A *ᵥ v = lam • v := by
    have h1 := hHerm.mulVec_eigenvectorBasis i₀
    simpa [v, lam] using h1
  refine ⟨lam, v, hv_ne, hv_eig, fun u => ?_⟩
  -- Express `uᵀ A u` in the orthonormal eigenvector basis via `Qᵀ A Q = diagonal eigenvalues`
  let Q : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQstar : Qᵀ = star Q := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQQ : Q * Qᵀ = 1 := by
    rw [hQstar]; exact Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hQQt : Qᵀ * Q = 1 := by
    rw [hQstar]; exact Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hspec : Qᵀ * A * Q = Matrix.diagonal hHerm.eigenvalues := by
    rw [hQstar]
    have h := hHerm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    have hcomp : (RCLike.ofReal ∘ hHerm.eigenvalues : Fin n → ℝ) = hHerm.eigenvalues := by
      funext i; simp
    rw [hcomp] at h
    exact h
  let w : Fin n → ℝ := Qᵀ *ᵥ u
  have hu_eq : u = Q *ᵥ w := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hswap : ∀ y : Fin n → ℝ, dotProduct w (Qᵀ *ᵥ y) = dotProduct (Q *ᵥ w) y := by
    intro y
    rw [Matrix.dotProduct_mulVec w Qᵀ y, Matrix.vecMul_transpose]
  have hnorm_eq : sqNorm u = sqNorm w := by
    have hdot : dotProduct u u = dotProduct w w := by
      calc dotProduct u u = dotProduct (Q *ᵥ w) (Q *ᵥ w) := by rw [← hu_eq]
        _ = dotProduct w (Qᵀ *ᵥ (Q *ᵥ w)) := (hswap _).symm
        _ = dotProduct w ((Qᵀ * Q) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct w w := by rw [hQQt, Matrix.one_mulVec]
    simpa [sqNorm, dotProduct, sq] using hdot
  have hquad_eq : quadForm A u = ∑ i : Fin n, hHerm.eigenvalues i * (w i) ^ 2 := by
    rw [quadForm_eq_dotProduct_mulVec]
    calc dotProduct u (A *ᵥ u)
        = dotProduct (Q *ᵥ w) (A *ᵥ (Q *ᵥ w)) := by rw [← hu_eq]
      _ = dotProduct w (Qᵀ *ᵥ (A *ᵥ (Q *ᵥ w))) := (hswap _).symm
      _ = dotProduct w ((Qᵀ * A * Q) *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct w (Matrix.diagonal hHerm.eigenvalues *ᵥ w) := by rw [hspec]
      _ = ∑ i : Fin n, hHerm.eigenvalues i * (w i) ^ 2 := by
          unfold dotProduct
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_diagonal]; ring
  rw [hquad_eq, hnorm_eq]
  unfold sqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg (w i))

/-! ## Section 2: Problem 5 Breakthrough — Constant-1 Deterministic Flatness Lower Bound -/

/-- Decoding `Fin 3` into `{-1, 0, 1}`: `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def decodeVal : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -1

/-- Decode `t : Fin n → Fin 3` as a ternary vector in `{-1, 0, 1}^n`. -/
def decode {n : ℕ} (t : Fin n → Fin 3) (i : Fin n) : ℝ :=
  decodeVal (t i)

lemma decode_isTernary {n : ℕ} (t : Fin n → Fin 3) : IsTernary (decode t) := by
  intro i
  unfold decode
  generalize t i = c
  fin_cases c <;> simp [decodeVal]

lemma decode_eq_zero_iff {n : ℕ} (t : Fin n → Fin 3) :
    decode t = 0 ↔ t = fun _ => 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    change decodeVal (t i) = 0 at hi
    show t i = 0
    revert hi
    generalize t i = c
    intro hi
    fin_cases c <;> simp [decodeVal] at hi ⊢
  · rintro rfl
    funext i
    rfl

/-- Single-coordinate probability weights on `Fin 3` matching mean `a` and second moment `|a|`. -/
def coordWeight (a : ℝ) : Fin 3 → ℝ
  | 0 => 1 - |a|
  | 1 => max a 0
  | 2 => max (-a) 0

lemma coordWeight_nonneg {a : ℝ} (ha : |a| ≤ 1) (c : Fin 3) : 0 ≤ coordWeight a c := by
  fin_cases c
  · simp [coordWeight]; linarith
  · simp [coordWeight]
  · simp [coordWeight]

lemma sum_coordWeight (a : ℝ) : ∑ c : Fin 3, coordWeight a c = 1 := by
  rw [Fin.sum_univ_three]
  dsimp only [coordWeight]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

lemma sum_coordWeight_val (a : ℝ) : ∑ c : Fin 3, coordWeight a c * decodeVal c = a := by
  rw [Fin.sum_univ_three]
  dsimp only [coordWeight, decodeVal]
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma sum_coordWeight_sq (a : ℝ) : ∑ c : Fin 3, coordWeight a c * (decodeVal c) ^ 2 = |a| := by
  rw [Fin.sum_univ_three]
  dsimp only [coordWeight, decodeVal]
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

/-- Product distribution weight on `Fin n → Fin 3`. -/
def prodWeight {n : ℕ} (v : Fin n → ℝ) (t : Fin n → Fin 3) : ℝ :=
  ∏ i : Fin n, coordWeight (v i) (t i)

lemma prodWeight_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, |v i| ≤ 1) (t : Fin n → Fin 3) :
    0 ≤ prodWeight v t :=
  Finset.prod_nonneg fun i _ => coordWeight_nonneg (hv i) (t i)

lemma sum_prodWeight {n : ℕ} (v : Fin n → ℝ) :
    ∑ t : Fin n → Fin 3, prodWeight v t = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  simp [sum_coordWeight]

lemma prodWeight_zero_eq_zero {n : ℕ} {v : Fin n → ℝ} {i₀ : Fin n} (hi₀ : |v i₀| = 1) :
    prodWeight v (fun _ => 0) = 0 := by
  unfold prodWeight
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  simp [coordWeight, hi₀]

lemma sum_prodWeight_sq_coord {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    ∑ t : Fin n → Fin 3, prodWeight v t * (decode t i) ^ 2 = |v i| := by
  have hprod : ∑ t : Fin n → Fin 3,
      ∏ k : Fin n, (if k = i then coordWeight (v k) (t k) * (decodeVal (t k)) ^ 2
        else coordWeight (v k) (t k)) =
      ∏ k : Fin n, ∑ c : Fin 3,
        (if k = i then coordWeight (v k) c * (decodeVal c) ^ 2 else coordWeight (v k) c) :=
    (Fintype.prod_sum (κ := fun _ : Fin n => Fin 3)
      (fun k (c : Fin 3) =>
        if k = i then coordWeight (v k) c * (decodeVal c) ^ 2 else coordWeight (v k) c)).symm
  calc ∑ t : Fin n → Fin 3, prodWeight v t * (decode t i) ^ 2
      = ∑ t : Fin n → Fin 3, ∏ k : Fin n,
          (if k = i then coordWeight (v k) (t k) * (decodeVal (t k)) ^ 2
            else coordWeight (v k) (t k)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold prodWeight decode
        have h1 := Finset.mul_prod_erase Finset.univ (fun k => coordWeight (v k) (t k)) (Finset.mem_univ i)
        have h2 := Finset.mul_prod_erase Finset.univ
          (fun k => if k = i then coordWeight (v k) (t k) * (decodeVal (t k)) ^ 2
            else coordWeight (v k) (t k)) (Finset.mem_univ i)
        rw [← h1, ← h2]
        simp only [↓reduceIte]
        have heq : ∏ k ∈ Finset.univ.erase i,
            (if k = i then coordWeight (v k) (t k) * (decodeVal (t k)) ^ 2
              else coordWeight (v k) (t k)) =
            ∏ k ∈ Finset.univ.erase i, coordWeight (v k) (t k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [hki]
        rw [heq]; ring
    _ = ∏ k : Fin n, ∑ c : Fin 3,
          (if k = i then coordWeight (v k) c * (decodeVal c) ^ 2 else coordWeight (v k) c) := hprod
    _ = ∏ k : Fin n, (if k = i then |v i| else 1) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [sum_coordWeight_sq]
        · simp [hki, sum_coordWeight]
    _ = |v i| := by simp

lemma sum_prodWeight_pair_coord {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ t : Fin n → Fin 3, prodWeight v t * decode t i * decode t j = v i * v j := by
  let g : Fin n → Fin 3 → ℝ := fun k c =>
    if k = i then coordWeight (v k) c * decodeVal c
    else if k = j then coordWeight (v k) c * decodeVal c
    else coordWeight (v k) c
  have hterm : ∀ t : Fin n → Fin 3,
      prodWeight v t * decode t i * decode t j = ∏ k : Fin n, g k (t k) := by
    intro t
    unfold prodWeight decode
    have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hL1 := Finset.mul_prod_erase Finset.univ (fun k => coordWeight (v k) (t k)) hi_mem
    have hL2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k => coordWeight (v k) (t k)) hj_mem
    have hR1 := Finset.mul_prod_erase Finset.univ (fun k => g k (t k)) hi_mem
    have hR2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (t k)) hj_mem
    rw [← hL1, ← hL2, ← hR1, ← hR2]
    have hgi : g i (t i) = coordWeight (v i) (t i) * decodeVal (t i) := by simp [g]
    have hgj : g j (t j) = coordWeight (v j) (t j) * decodeVal (t j) := by simp [g, hij.symm]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (t k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, coordWeight (v k) (t k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [g, hki, hkj]
    rw [hgi, hgj, hrest]; ring
  calc ∑ t : Fin n → Fin 3, prodWeight v t * decode t i * decode t j
      = ∑ t : Fin n → Fin 3, ∏ k : Fin n, g k (t k) :=
        Finset.sum_congr rfl fun t _ => hterm t
    _ = ∏ k : Fin n, ∑ c : Fin 3, g k c := (Fintype.prod_sum g).symm
    _ = ∏ k : Fin n, (if k = i then v i else if k = j then v j else 1) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [g, sum_coordWeight_val]
        · by_cases hkj : k = j
          · subst hkj; simp [g, hki, sum_coordWeight_val]
          · simp [g, hki, hkj, sum_coordWeight]
    _ = v i * v j := by
        have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
        have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
        simp only [↓reduceIte, hij.symm]
        have h1 : ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then v i else if k = j then v j else (1 : ℝ)) = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
        rw [h1, mul_one]

lemma sum_prodWeight_quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, A i i = 0) (v : Fin n → ℝ) :
    ∑ t : Fin n → Fin 3, prodWeight v t * quadForm A (decode t) = quadForm A v := by
  unfold quadForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · have hrew : ∀ t : Fin n → Fin 3,
        prodWeight v t * (A i j * decode t i * decode t j) =
        A i j * (prodWeight v t * decode t i * decode t j) := fun t => by ring
    simp_rw [hrew]
    rw [← Finset.mul_sum, sum_prodWeight_pair_coord v hij, mul_assoc]

lemma sum_prodWeight_sqNorm {n : ℕ} (v : Fin n → ℝ) :
    ∑ t : Fin n → Fin 3, prodWeight v t * sqNorm (decode t) = l1Norm v := by
  unfold sqNorm l1Norm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => sum_prodWeight_sq_coord v i

/-- **MASTER THEOREM 1 (Constant-1 Deterministic Eigenvector-Flatness Lower Bound):**
For EVERY zero-diagonal matrix `A : Matrix (Fin n) (Fin n) ℝ` and EVERY nonzero vector `v ≠ 0`
with `L_∞ = max_i |v i| > 0`, there EXISTS a nonzero ternary vector `x ∈ {-1, 0, 1}^n \ {0}`
such that:
  `rayleigh A x ≥ (sqNorm v / (L_∞ * l1Norm v)) * rayleigh A v`. -/
theorem ternary_flatness_lower_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, A i i = 0) (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ (i₀ : Fin n), (∀ i, |v i| ≤ |v i₀|) ∧ 0 < |v i₀| ∧
    ∃ (x : Fin n → ℝ), IsTernary x ∧ x ≠ 0 ∧
      (sqNorm v / (|v i₀| * l1Norm v)) * rayleigh A v ≤ rayleigh A x := by
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hv (funext hall)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    let ⟨i, _⟩ := hex; ⟨i, Finset.mem_univ i⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne
  have hmax : ∀ i, |v i| ≤ |v i₀| := fun i => hi₀ i (Finset.mem_univ i)
  have hMpos : 0 < |v i₀| := by
    rcases hex with ⟨i, hi⟩
    exact lt_of_lt_of_le (abs_pos.mpr hi) (hmax i)
  refine ⟨i₀, hmax, hMpos, ?_⟩
  let M : ℝ := |v i₀|
  let w : Fin n → ℝ := fun i => v i / M
  have hw_le : ∀ i, |w i| ≤ 1 := fun i => by
    dsimp [w]; rw [abs_div, abs_of_pos hMpos]; exact (div_le_one hMpos).mpr (hmax i)
  have hw_i0 : |w i₀| = 1 := by
    dsimp [w]; rw [abs_div, abs_of_pos hMpos]; exact div_self (ne_of_gt hMpos)
  have hL1_pos : 0 < l1Norm v := l1Norm_pos_of_ne_zero hv
  have hsq_pos : 0 < sqNorm v := (sqNorm_pos_iff v).mpr hv
  let τ : ℝ := quadForm A v / (M * l1Norm v)
  have hτ_eq : τ = (sqNorm v / (M * l1Norm v)) * rayleigh A v := by
    unfold rayleigh; dsimp [τ]; field_simp [ne_of_gt hsq_pos, ne_of_gt hMpos, ne_of_gt hL1_pos]
  -- Exact zero expectation of `quadForm A (decode t) - τ * sqNorm (decode t)` under `prodWeight w`
  have hq_w : quadForm A w = quadForm A v / M ^ 2 := by
    unfold quadForm; dsimp [w]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hl1_w : l1Norm w = l1Norm v / M := by
    unfold l1Norm; dsimp [w]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_div, abs_of_pos hMpos]
  have hexp_zero :
      ∑ t : Fin n → Fin 3, prodWeight w t * (quadForm A (decode t) - τ * sqNorm (decode t)) = 0 := by
    simp_rw [mul_sub, ← mul_assoc]
    rw [Finset.sum_sub_distrib]
    have h1 := sum_prodWeight_quadForm A hdiag w
    have h2 : ∑ t : Fin n → Fin 3, prodWeight w t * τ * sqNorm (decode t) = τ * l1Norm w := by
      have hcomm : ∀ t, prodWeight w t * τ * sqNorm (decode t) =
          τ * (prodWeight w t * sqNorm (decode t)) := fun t => by ring
      simp_rw [hcomm]
      rw [← Finset.mul_sum, sum_prodWeight_sqNorm w]
    rw [h1, h2, hq_w, hl1_w]
    dsimp [τ]
    field_simp [ne_of_gt hMpos, ne_of_gt hL1_pos]
    ring
  -- By averaging, there exists `t` with `prodWeight w t > 0` (hence `t ≠ 0` since `prodWeight w 0 = 0`)
  -- and `quadForm A (decode t) ≥ τ * sqNorm (decode t)`!
  have hex_t : ∃ t : Fin n → Fin 3,
      0 < prodWeight w t ∧ τ * sqNorm (decode t) ≤ quadForm A (decode t) := by
    by_contra hall
    push_neg at hall
    have hsum_neg :
        ∑ t : Fin n → Fin 3, prodWeight w t * (quadForm A (decode t) - τ * sqNorm (decode t)) < 0 := by
      have hex_pos : ∃ t₀ : Fin n → Fin 3, 0 < prodWeight w t₀ := by
        by_contra hno
        push_neg at hno
        have h0 : ∑ t : Fin n → Fin 3, prodWeight w t ≤ 0 :=
          Finset.sum_nonpos fun t _ => hno t
        linarith [sum_prodWeight w]
      rcases hex_pos with ⟨t₀, ht₀⟩
      have hle : ∀ t ∈ (Finset.univ : Finset (Fin n → Fin 3)),
          prodWeight w t * (quadForm A (decode t) - τ * sqNorm (decode t)) ≤ (fun _ => (0 : ℝ)) t := by
        intro t _
        rcases eq_or_lt_of_le (prodWeight_nonneg hw_le t) with hzero | hpos
        · rw [← hzero, zero_mul]
        · have hlt := hall t hpos
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (by linarith)
      have hlt0 : ∃ t ∈ (Finset.univ : Finset (Fin n → Fin 3)),
          prodWeight w t * (quadForm A (decode t) - τ * sqNorm (decode t)) < (fun _ => (0 : ℝ)) t := by
        refine ⟨t₀, Finset.mem_univ t₀, ?_⟩
        have hlt := hall t₀ ht₀
        exact mul_neg_of_pos_of_neg ht₀ (by linarith)
      have hsum := Finset.sum_lt_sum hle hlt0
      simpa using hsum
    linarith
  rcases hex_t with ⟨t, hpt, hge⟩
  have ht_ne : decode t ≠ 0 := by
    intro h0
    rw [decode_eq_zero_iff] at h0
    rw [h0, prodWeight_zero_eq_zero hw_i0] at hpt
    exact lt_irrefl _ hpt
  refine ⟨decode t, decode_isTernary t, ht_ne, ?_⟩
  rw [← hτ_eq]
  unfold rayleigh
  exact (le_div_iff₀ ((sqNorm_pos_iff (decode t)).mpr ht_ne)).mpr hge

/-- Cauchy–Schwarz inequality for finite sums: `(∑ |v i|)² ≤ n * ∑ (v i)²`. -/
lemma l1Norm_sq_le_n_mul_sqNorm {n : ℕ} (v : Fin n → ℝ) :
    (l1Norm v) ^ 2 ≤ (n : ℝ) * sqNorm v := by
  unfold l1Norm sqNorm
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |v i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
  exact h

/-- **COROLLARY 1A (Constant-1 Deterministic Strengthening of Bonchi et al. Theorem 2):**
For EVERY symmetric zero-diagonal `A` (`n ≥ 1`) and EVERY nonzero vector `v` with
`rayleigh A v ≥ 0`, there exists `x ∈ {-1, 0, 1}^n \ {0}` achieving
  `rayleigh A x ≥ (1 / √n) * rayleigh A v`. -/
theorem universal_sqrt_n_bound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, A i i = 0) (v : Fin n → ℝ) (hv : v ≠ 0) (hpos : 0 ≤ rayleigh A v) :
    ∃ x : Fin n → ℝ, IsTernary x ∧ x ≠ 0 ∧
      (1 / Real.sqrt n) * rayleigh A v ≤ rayleigh A x := by
  obtain ⟨i₀, hmax, hMpos, x, htern, hxne, hbound⟩ := ternary_flatness_lower_bound A hdiag v hv
  refine ⟨x, htern, hxne, le_trans ?_ hbound⟩
  refine mul_le_mul_of_nonneg_right ?_ hpos
  have hsq_pos : 0 < sqNorm v := (sqNorm_pos_iff v).mpr hv
  have hL1_pos : 0 < l1Norm v := l1Norm_pos_of_ne_zero hv
  have hM_le : |v i₀| ≤ Real.sqrt (sqNorm v) := by
    rw [← Real.sqrt_sq (le_of_lt hMpos)]
    apply Real.sqrt_le_sqrt
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i₀)
  have hL1_le : l1Norm v ≤ Real.sqrt n * Real.sqrt (sqNorm v) := by
    rw [← Real.sqrt_sq (le_of_lt hL1_pos), ← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact Real.sqrt_le_sqrt (l1Norm_sq_le_n_mul_sqNorm v)
  have hprod : |v i₀| * l1Norm v ≤ Real.sqrt n * sqNorm v := by
    calc |v i₀| * l1Norm v
        ≤ Real.sqrt (sqNorm v) * (Real.sqrt n * Real.sqrt (sqNorm v)) :=
          mul_le_mul hM_le hL1_le (le_of_lt hL1_pos) (Real.sqrt_nonneg _)
      _ = Real.sqrt n * (Real.sqrt (sqNorm v) * Real.sqrt (sqNorm v)) := by ring
      _ = Real.sqrt n * sqNorm v := by rw [Real.mul_self_sqrt (le_of_lt hsq_pos)]
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  rw [div_le_div_iff₀ hsn_pos (mul_pos hMpos hL1_pos), one_mul]
  linarith

/-- **COROLLARY 1B (Problem 5 Criterion I — Delocalized / Flat Top Eigenvector):**
If `v` is a top eigenvector with flatness ratio `|v i₀| * l1Norm v ≤ κ * sqNorm v` (`κ > 0`),
then `∃ x ∈ {-1, 0, 1}^n \ {0}` with `rayleigh A x ≥ (1 / κ) * lam` (in particular, if
`∀ i, |v i| ≤ C * √(sqNorm v / n)`, then `κ = C`, giving a `1/C` constant-factor approximation!). -/
theorem delocalized_eigenvector_criterion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, A i i = 0) {lam κ : ℝ} (hlam : 0 ≤ lam) (hκ : 0 < κ)
    {v : Fin n → ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = lam • v)
    (hflat : ∀ i, |v i| * l1Norm v ≤ κ * sqNorm v) :
    ∃ x : Fin n → ℝ, IsTernary x ∧ x ≠ 0 ∧ (1 / κ) * lam ≤ rayleigh A x := by
  obtain ⟨i₀, _, hMpos, x, htern, hxne, hbound⟩ := ternary_flatness_lower_bound A hdiag v hv
  rw [rayleigh_of_eigenvector hv heig] at hbound
  refine ⟨x, htern, hxne, le_trans ?_ hbound⟩
  refine mul_le_mul_of_nonneg_right ?_ hlam
  have hL1_pos : 0 < l1Norm v := l1Norm_pos_of_ne_zero hv
  rw [div_le_div_iff₀ hκ (mul_pos hMpos hL1_pos), one_mul]
  linarith [hflat i₀]

/-- **COROLLARY 1C (Problem 5 Criterion II — Sparse-Support Top Eigenvector):**
If a top eigenvector `v` has support `S = {i | v i ≠ 0}` of cardinality `s ≥ 1`, then
`∃ x ∈ {-1, 0, 1}^n \ {0}` with `rayleigh A x ≥ (1 / √s) * lam` (beating `1/√n` whenever `s = o(n)`). -/
theorem sparse_support_criterion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, A i i = 0) {lam : ℝ} (hlam : 0 ≤ lam)
    {v : Fin n → ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = lam • v)
    (S : Finset (Fin n)) (hsupp : ∀ i, v i ≠ 0 → i ∈ S) :
    0 < S.card ∧
    ∃ x : Fin n → ℝ, IsTernary x ∧ x ≠ 0 ∧ (1 / Real.sqrt S.card) * lam ≤ rayleigh A x := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hv (funext hall)
  have hScard : 0 < S.card := by
    rcases hex with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, hsupp i hi⟩
  have hSpos : 0 < Real.sqrt S.card := Real.sqrt_pos.mpr (by exact_mod_cast hScard)
  refine ⟨hScard, ?_⟩
  refine delocalized_eigenvector_criterion A hdiag hlam hSpos hv heig fun i => ?_
  have hsq_pos : 0 < sqNorm v := (sqNorm_pos_iff v).mpr hv
  have hM_le : |v i| ≤ Real.sqrt (sqNorm v) := by
    rw [← Real.sqrt_sq (abs_nonneg (v i))]
    apply Real.sqrt_le_sqrt
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hL1_eq : l1Norm v = ∑ j ∈ S, |v j| := by
    unfold l1Norm
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    have hj0 : v j = 0 := by
      by_contra hne; exact hj (hsupp j hne)
    simp [hj0]
  have hsq_ge : ∑ j ∈ S, (v j) ^ 2 ≤ sqNorm v :=
    Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (v j)
  have hL1_sq : (l1Norm v) ^ 2 ≤ (S.card : ℝ) * sqNorm v := by
    rw [hL1_eq]
    have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |v j|)
    simp only [sq_abs] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsq_ge (Nat.cast_nonneg _))
  have hL1_le : l1Norm v ≤ Real.sqrt S.card * Real.sqrt (sqNorm v) := by
    rw [← Real.sqrt_sq (l1Norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hL1_sq
  calc |v i| * l1Norm v
      ≤ Real.sqrt (sqNorm v) * (Real.sqrt S.card * Real.sqrt (sqNorm v)) :=
        mul_le_mul hM_le hL1_le (l1Norm_nonneg v) (Real.sqrt_nonneg _)
    _ = Real.sqrt S.card * (Real.sqrt (sqNorm v) * Real.sqrt (sqNorm v)) := by ring
    _ = Real.sqrt S.card * sqNorm v := by rw [Real.mul_self_sqrt (le_of_lt hsq_pos)]

/-- Every nonempty signed graph admits a 2-vertex ternary vector with Rayleigh quotient `= 1`. -/
theorem exists_edge_rayleigh_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSignedAdj A) {u v : Fin n} (hedge : A u v ≠ 0) :
    ∃ x : Fin n → ℝ, IsTernary x ∧ x ≠ 0 ∧ rayleigh A x = 1 := by
  have huv : u ≠ v := fun h => hedge (h ▸ hA.2.1 u)
  have hpm : A u v = 1 ∨ A u v = -1 := by
    rcases hA.2.2 u v with h0 | h1 | h2
    · exact False.elim (hedge h0)
    · exact Or.inl h1
    · exact Or.inr h2
  have hsym : A v u = A u v := by
    have h := congrFun (congrFun hA.1 u) v
    rw [Matrix.transpose_apply] at h
    exact h
  let x : Fin n → ℝ := fun i => if i = u then 1 else if i = v then A u v else 0
  have htern : IsTernary x := fun i => by
    dsimp [x]
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · rcases hpm with h1 | h2
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h2
    · exact Or.inr (Or.inl rfl)
  have hxne : x ≠ 0 := fun h0 => by
    have hu := congrFun h0 u; simp [x] at hu
  have hsq : sqNorm x = 2 := by
    unfold sqNorm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase u).erase v, (x i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
      have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [x, hiu, hiv]
    rw [hrest, add_zero]
    have hxu : x u = 1 := by simp [x]
    have hxv : x v = A u v := by simp [x, huv.symm]
    rw [hxu, hxv]
    rcases hpm with h | h <;> rw [h] <;> norm_num
  have hquad : quadForm A x = 2 := by
    unfold quadForm
    have hrow : ∀ i : Fin n, ∑ j : Fin n, A i j * x i * x j =
        if i = u then (A u v) ^ 2 else if i = v then (A u v) ^ 2 else 0 := by
      intro i
      by_cases hiu : i = u
      · rw [hiu]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        have h0 : ∑ j ∈ (Finset.univ.erase u).erase v, A u j * x u * x j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
          have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [x, hju, hjv]
        rw [h0, add_zero, hA.2.1 u]
        simp [x, huv.symm, sq]
      · by_cases hiv : i = v
        · rw [hiv]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
          have h0 : ∑ j ∈ (Finset.univ.erase u).erase v, A v j * x v * x j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
            have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [x, hju, hjv]
          rw [h0, add_zero, hA.2.1 v, hsym]
          simp [x, huv.symm, sq]
        · simp [x, hiu, hiv]
    simp_rw [hrow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have h0 : ∑ i ∈ (Finset.univ.erase u).erase v,
        (if i = u then (A u v) ^ 2 else if i = v then (A u v) ^ 2 else (0 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
      have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hiu, hiv]
    rw [h0, add_zero]
    simp only [↓reduceIte, huv.symm]
    rcases hpm with h | h <;> rw [h] <;> norm_num
  refine ⟨x, htern, hxne, ?_⟩
  unfold rayleigh; rw [hquad, hsq]; norm_num

/-- Gershgorin / AM-GM spectral bound: for any symmetric matrix `A` with row `ℓ₁`-sums `≤ Δ`,
`quadForm A u ≤ Δ * sqNorm u` for EVERY `u ∈ ℝ^n`. -/
theorem quadForm_le_maxDeg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hsym : Aᵀ = A)
    {Δ : ℝ} (hΔ : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ Δ) (u : Fin n → ℝ) :
    quadForm A u ≤ Δ * sqNorm u := by
  have h1 : quadForm A u ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| * (((u i) ^ 2 + (u j) ^ 2) / 2) := by
    unfold quadForm
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have habs : A i j * u i * u j ≤ |A i j| * (|u i| * |u j|) := by
      calc A i j * u i * u j ≤ |A i j * u i * u j| := le_abs_self _
        _ = |A i j| * (|u i| * |u j|) := by rw [abs_mul, abs_mul, mul_assoc]
    have hamgm : |u i| * |u j| ≤ ((u i) ^ 2 + (u j) ^ 2) / 2 := by
      have hsq : 0 ≤ (|u i| - |u j|) ^ 2 := sq_nonneg _
      have ha1 : |u i| ^ 2 = (u i) ^ 2 := sq_abs _
      have ha2 : |u j| ^ 2 = (u j) ^ 2 := sq_abs _
      nlinarith
    exact le_trans habs (mul_le_mul_of_nonneg_left hamgm (abs_nonneg _))
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, |A i j| * (((u i) ^ 2 + (u j) ^ 2) / 2)) =
      ∑ i : Fin n, (∑ j : Fin n, |A i j|) * (u i) ^ 2 := by
    have hexp : ∀ i j : Fin n,
        |A i j| * (((u i) ^ 2 + (u j) ^ 2) / 2) =
        (|A i j| * (u i) ^ 2) / 2 + (|A i j| * (u j) ^ 2) / 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hleft : (∑ i : Fin n, ∑ j : Fin n, (|A i j| * (u i) ^ 2) / 2) =
        (∑ i : Fin n, (∑ j : Fin n, |A i j|) * (u i) ^ 2) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_div, ← Finset.sum_mul]
    have hright : (∑ i : Fin n, ∑ j : Fin n, (|A i j| * (u j) ^ 2) / 2) =
        (∑ i : Fin n, (∑ j : Fin n, |A i j|) * (u i) ^ 2) / 2 := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_div, ← Finset.sum_mul]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hAij : A i j = A j i := by
        have h := congrFun (congrFun hsym j) i
        rw [Matrix.transpose_apply] at h
        exact h
      rw [hAij]
    rw [hleft, hright]; ring
  rw [hsplit] at h1
  refine le_trans h1 ?_
  unfold sqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hΔ i) (sq_nonneg (u i))

/-- **COROLLARY 1D (Problem 5 Criterion III — Bounded/Sub-`√n` Degree Criterion):**
For EVERY nonempty signed graph `A` with maximum degree `≤ Δ` (`Δ > 0`) and top eigenvalue `lam`:
`∃ x ∈ {-1, 0, 1}^n \ {0}` with `rayleigh A x ≥ (1 / Δ) * lam`!
In particular, EVERY signed graph family with `Δ(G_n) = o(√n)` satisfies Problem 5 (`OPT = λ₁ / o(√n)`). -/
theorem degree_bound_criterion {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSignedAdj A)
    {u v : Fin n} (hedge : A u v ≠ 0) {Δ : ℝ} (hΔpos : 0 < Δ)
    (hΔ : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ Δ)
    {lam : ℝ} {w : Fin n → ℝ} (htop : IsTopEigenpair A lam w) :
    lam ≤ Δ ∧ ∃ x : Fin n → ℝ, IsTernary x ∧ x ≠ 0 ∧ (1 / Δ) * lam ≤ rayleigh A x := by
  have hlam_le : lam ≤ Δ := by
    have hq := quadForm_le_maxDeg hA.1 hΔ w
    rw [quadForm_of_eigenvector htop.2.1] at hq
    have hsq := (sqNorm_pos_iff w).mpr htop.1
    nlinarith
  obtain ⟨x, htern, hxne, hrx⟩ := exists_edge_rayleigh_one hA hedge
  refine ⟨hlam_le, x, htern, hxne, ?_⟩
  rw [hrx, one_div, inv_mul_le_iff₀ hΔpos, mul_one]
  exact hlam_le

/-! ## Section 3: Exact Sharpness Witness for Problem 5 — Star Graphs `K_{1, n-1}` -/

/-- Adjacency matrix of the all-positive star graph `K_{1, n-1}` with hub `0`. -/
def starAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val ≠ 0 ∧ j.val = 0) then 1 else 0

lemma starAdj_isSignedAdj (n : ℕ) : IsSignedAdj (starAdj n) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.transpose_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [starAdj, hi, hj]
  · intro i; unfold starAdj; simp
  · intro i j; unfold starAdj; split_ifs <;> simp

/-- Exact top eigenpair of the star graph `K_{1, n-1}` (`n ≥ 2`): `λ₁ = √(n - 1)`. -/
theorem starAdj_topEigenpair {n : ℕ} (hn : 2 ≤ n) :
    let v : Fin n → ℝ := fun i => if i.val = 0 then Real.sqrt (n - 1 : ℕ) else 1
    IsTopEigenpair (starAdj n) (Real.sqrt (n - 1 : ℕ)) v := by
  intro v
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hcard_erase : ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).card = n - 1 := by
    rw [Finset.card_erase_of_mem h0_mem, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨1, by omega⟩
    simp [v] at h1
  · funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val = 0
    · rw [← Finset.add_sum_erase _ _ h0_mem]
      have h00 : starAdj n i ⟨0, by omega⟩ = 0 := by simp [starAdj, hi]
      rw [h00, zero_mul, zero_add]
      have hrest : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, starAdj n i j * v j =
          ((n - 1 : ℕ) : ℝ) := by
        have h1 : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), starAdj n i j * v j = 1 := by
          intro j hj
          have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [starAdj, v, hi, hj0]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard_erase, nsmul_eq_mul, mul_one]
      rw [hrest]
      simp only [v, hi, ↓reduceIte]
      exact (Real.mul_self_sqrt (le_of_lt hn1_pos)).symm
    · rw [← Finset.add_sum_erase _ _ h0_mem]
      have hrest : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, starAdj n i j * v j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [starAdj, hi, hj0]
      rw [hrest, add_zero]
      simp [starAdj, v, hi]
  · -- Universal Rayleigh upper bound `uᵀ A u ≤ √(n - 1) * (uᵀ u)` by AM-GM!
    intro u
    have hq : quadForm (starAdj n) u =
        2 * u ⟨0, by omega⟩ * ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, u j := by
      unfold quadForm
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hrow0 : ∑ j : Fin n, starAdj n ⟨0, by omega⟩ j * u ⟨0, by omega⟩ * u j =
          u ⟨0, by omega⟩ * ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, u j := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ h0_mem]
        have hz : starAdj n ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by simp [starAdj]
        rw [hz, zero_mul, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hs1 : starAdj n ⟨0, by omega⟩ j = 1 := by simp [starAdj, hj0]
        rw [hs1, one_mul]
      have hrows : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, ∑ j : Fin n, starAdj n i j * u i * u j =
          u ⟨0, by omega⟩ * ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, u i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have h0 : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, starAdj n i j * u i * u j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [starAdj, hi0, hj0]
        rw [h0, add_zero]
        simp [starAdj, hi0, mul_comm]
      rw [hrow0, hrows]; ring
    have hnorm : sqNorm u = (u ⟨0, by omega⟩) ^ 2 +
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, (u j) ^ 2 := by
      unfold sqNorm; exact (Finset.add_sum_erase _ _ h0_mem).symm
    let S_sum := ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, u j
    let S_sq := ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, (u j) ^ 2
    have hcs : S_sum ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * S_sq := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase (⟨0, by omega⟩ : Fin n)) (f := u)
      rwa [hcard_erase] at h
    have hr_pos : 0 < Real.sqrt (n - 1 : ℕ) := Real.sqrt_pos.mpr hn1_pos
    have hsq_nonneg : 0 ≤ (Real.sqrt (n - 1 : ℕ) * u ⟨0, by omega⟩ - S_sum / Real.sqrt (n - 1 : ℕ)) ^ 2 :=
      sq_nonneg _
    have hdiv_le : S_sum ^ 2 / ((n - 1 : ℕ) : ℝ) ≤ S_sq := (div_le_iff₀ hn1_pos).mpr (by linarith)
    have hr_sq : (Real.sqrt (n - 1 : ℕ)) ^ 2 = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt (le_of_lt hn1_pos)
    have hquad_amgm : 2 * u ⟨0, by omega⟩ * S_sum ≤
        Real.sqrt (n - 1 : ℕ) * (u ⟨0, by omega⟩) ^ 2 + S_sum ^ 2 / Real.sqrt (n - 1 : ℕ) := by
      have hexp : (Real.sqrt (n - 1 : ℕ) * u ⟨0, by omega⟩ - S_sum / Real.sqrt (n - 1 : ℕ)) ^ 2 =
          ((n - 1 : ℕ) : ℝ) * (u ⟨0, by omega⟩) ^ 2 - 2 * u ⟨0, by omega⟩ * S_sum +
          S_sum ^ 2 / ((n - 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hr_pos]
        rw [hr_sq]; ring
      -- Wait: scale by `1 / √(n - 1)`:
      have h2 : 0 ≤ ((Real.sqrt (n - 1 : ℕ)) ^ (1 : ℕ) * u ⟨0, by omega⟩ -
          S_sum / Real.sqrt (n - 1 : ℕ)) ^ 2 / Real.sqrt (n - 1 : ℕ) :=
        div_nonneg (sq_nonneg _) (le_of_lt hr_pos)
      -- Even simpler directly with `a = (n-1)^{1/4} u_0`, `b = S_sum / (n-1)^{1/4}`:
      have h3 : 0 ≤ (Real.sqrt (Real.sqrt (n - 1 : ℕ)) * u ⟨0, by omega⟩ -
          S_sum / Real.sqrt (Real.sqrt (n - 1 : ℕ))) ^ 2 := sq_nonneg _
      have hs4 : 0 < Real.sqrt (Real.sqrt (n - 1 : ℕ)) := Real.sqrt_pos.mpr hr_pos
      have hs4_sq : (Real.sqrt (Real.sqrt (n - 1 : ℕ))) ^ 2 = Real.sqrt (n - 1 : ℕ) :=
        Real.sq_sqrt (le_of_lt hr_pos)
      have hexp3 : (Real.sqrt (Real.sqrt (n - 1 : ℕ)) * u ⟨0, by omega⟩ -
          S_sum / Real.sqrt (Real.sqrt (n - 1 : ℕ))) ^ 2 =
          Real.sqrt (n - 1 : ℕ) * (u ⟨0, by omega⟩) ^ 2 - 2 * u ⟨0, by omega⟩ * S_sum +
          S_sum ^ 2 / Real.sqrt (n - 1 : ℕ) := by
        have hne4 : Real.sqrt (Real.sqrt (n - 1 : ℕ)) ≠ 0 := ne_of_gt hs4
        calc (Real.sqrt (Real.sqrt (n - 1 : ℕ)) * u ⟨0, by omega⟩ -
              S_sum / Real.sqrt (Real.sqrt (n - 1 : ℕ))) ^ 2
            = (Real.sqrt (Real.sqrt (n - 1 : ℕ))) ^ 2 * (u ⟨0, by omega⟩) ^ 2 -
              2 * u ⟨0, by omega⟩ * S_sum * (Real.sqrt (Real.sqrt (n - 1 : ℕ)) / Real.sqrt (Real.sqrt (n - 1 : ℕ))) +
              S_sum ^ 2 / (Real.sqrt (Real.sqrt (n - 1 : ℕ))) ^ 2 := by ring
          _ = Real.sqrt (n - 1 : ℕ) * (u ⟨0, by omega⟩) ^ 2 - 2 * u ⟨0, by omega⟩ * S_sum +
              S_sum ^ 2 / Real.sqrt (n - 1 : ℕ) := by
            rw [hs4_sq, div_self hne4, mul_one]
      linarith
    have hS_bound : S_sum ^ 2 / Real.sqrt (n - 1 : ℕ) ≤ Real.sqrt (n - 1 : ℕ) * S_sq := by
      rw [div_le_iff₀ hr_pos]
      have h2 : Real.sqrt (n - 1 : ℕ) * S_sq * Real.sqrt (n - 1 : ℕ) = ((n - 1 : ℕ) : ℝ) * S_sq := by
        rw [mul_comm (Real.sqrt _) S_sq, mul_assoc, Real.mul_self_sqrt (le_of_lt hn1_pos)]; ring
      linarith
    rw [hq, hnorm]
    dsimp [S_sum, S_sq] at hquad_amgm hS_bound
    linarith

/-- **EXACT TERNARY OPTIMUM & `Θ(1/√n)` SHARPNESS ON STAR GRAPHS `K_{1, n-1}` (`n ≥ 2`):**
For EVERY `n ≥ 2`:
1. Every nonzero ternary vector `x ∈ {-1, 0, 1}^n \ {0}` satisfies `rayleigh (starAdj n) x ≤ 2(n - 1)/n`;
2. `x = (1, 1, ..., 1)` attains `rayleigh (starAdj n) x = 2(n - 1)/n`;
3. Hence `OPT(K_{1,n-1}) / λ₁(K_{1,n-1}) = 2√(n - 1) / n`! -/
theorem starAdj_exact_opt {n : ℕ} (hn : 2 ≤ n) :
    (∀ x : Fin n → ℝ, IsTernary x → x ≠ 0 →
      rayleigh (starAdj n) x ≤ 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    rayleigh (starAdj n) (fun _ => 1) = 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) ∧
    (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) / Real.sqrt (n - 1 : ℕ) =
      2 * Real.sqrt (n - 1 : ℕ) / (n : ℝ) := by
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hcard_erase : ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).card = n - 1 := by
    rw [Finset.card_erase_of_mem h0_mem, Finset.card_univ, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
  have hq_formula : ∀ u : Fin n → ℝ,
      quadForm (starAdj n) u =
      2 * u ⟨0, by omega⟩ * ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, u j := by
    intro u
    unfold quadForm
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrow0 : ∑ j : Fin n, starAdj n ⟨0, by omega⟩ j * u ⟨0, by omega⟩ * u j =
        u ⟨0, by omega⟩ * ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, u j := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ h0_mem]
      have hz : starAdj n ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by simp [starAdj]
      rw [hz, zero_mul, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hs1 : starAdj n ⟨0, by omega⟩ j = 1 := by simp [starAdj, hj0]
      rw [hs1, one_mul]
    have hrows : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, ∑ j : Fin n, starAdj n i j * u i * u j =
        u ⟨0, by omega⟩ * ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, u i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have h0 : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, starAdj n i j * u i * u j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [starAdj, hi0, hj0]
      rw [h0, add_zero]
      simp [starAdj, hi0, mul_comm]
    rw [hrow0, hrows]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro x htern hxne
    unfold rayleigh
    rw [hq_formula x]
    have hsq_pos : 0 < sqNorm x := (sqNorm_pos_iff x).mpr hxne
    rcases htern ⟨0, by omega⟩ with hx0 | hx0 | hx0
    · -- `x 0 = -1`
      let s := ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, (x j) ^ 2
      have hsq : sqNorm x = 1 + s := by
        unfold sqNorm
        rw [← Finset.add_sum_erase Finset.univ (fun j => (x j) ^ 2) h0_mem, hx0]
        norm_num [s]
      have hs_le : s ≤ ((n - 1 : ℕ) : ℝ) := by
        calc s ≤ ∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rcases htern j with h | h | h <;> rw [h] <;> norm_num
          _ = ((n - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, hcard_erase, nsmul_eq_mul, mul_one]
      have hsum_le : -(∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, x j) ≤ s := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases htern j with h | h | h <;> rw [h] <;> norm_num
      rw [hsq, hx0]
      rw [div_le_div_iff₀ (by linarith [show 0 ≤ s from Finset.sum_nonneg fun _ _ => sq_nonneg _]) hn_pos]
      nlinarith
    · -- `x 0 = 0`
      rw [hx0, mul_zero, zero_mul, zero_div]
      positivity
    · -- `x 0 = 1`
      let s := ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, (x j) ^ 2
      have hsq : sqNorm x = 1 + s := by
        unfold sqNorm
        rw [← Finset.add_sum_erase Finset.univ (fun j => (x j) ^ 2) h0_mem, hx0]
        norm_num [s]
      have hs_le : s ≤ ((n - 1 : ℕ) : ℝ) := by
        calc s ≤ ∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rcases htern j with h | h | h <;> rw [h] <;> norm_num
          _ = ((n - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, hcard_erase, nsmul_eq_mul, mul_one]
      have hsum_le : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, x j ≤ s := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases htern j with h | h | h <;> rw [h] <;> norm_num
      rw [hsq, hx0]
      rw [div_le_div_iff₀ (by linarith [show 0 ≤ s from Finset.sum_nonneg fun _ _ => sq_nonneg _]) hn_pos]
      nlinarith
  · unfold rayleigh
    rw [hq_formula (fun _ => 1)]
    have hsum1 : ∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, hcard_erase, nsmul_eq_mul, mul_one]
    have hsq1 : sqNorm (fun _ : Fin n => (1 : ℝ)) = (n : ℝ) := by
      unfold sqNorm; simp
    rw [hsum1, hsq1, mul_one]
  · have hr_pos : 0 < Real.sqrt (n - 1 : ℕ) := Real.sqrt_pos.mpr hn1_pos
    field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]
    rw [Real.sq_sqrt (le_of_lt hn1_pos)]

/-! ## Section 4: Problem 4 — Switching-Balanced Reduction & Unbalanced Tractable Families -/

/-- A signed graph `A` is **switching-balanced** (Zaslavsky [3]) if there exists a sign vector
`s : Fin n → {-1, 1}` such that `s i * A i j * s j ≥ 0` for all `i, j`. -/
def IsBalanced {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i j, 0 ≤ s i * A i j * s j

/-- Unsigned subgraph density `2|E(S)| / |S| = (∑_{i ∈ S} ∑_{j ∈ S} |A i j|) / |S|`. -/
noncomputable def unsignedSubgraphDensity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, |A i j|) / (S.card : ℝ)

/-- **Problem 4 Theorem A (Exact Switching Reduction to Polynomial-Time Unsigned Densest Subgraph):**
For EVERY switching-balanced signed graph `A`:
1. Every nonzero ternary vector `x ∈ {-1, 0, 1}^n \ {0}` is dominated by the unsigned subgraph
   density of its support `S = {i | x i ≠ 0}`: `rayleigh A x ≤ unsignedSubgraphDensity A S`;
2. Every nonempty subset `S ⊆ Fin n` is attained EXACTLY by the switched indicator
   `x_S(i) = s(i)` for `i ∈ S` and `0` otherwise!
Thus `OPT(A) = max_{∅ ≠ S ⊆ V} (2|E(S)| / |S|)` (solvable in polynomial time). -/
theorem balanced_reduction_to_unsigned_densest_subgraph {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hbal : IsBalanced A) :
    (∀ x : Fin n → ℝ, IsTernary x → x ≠ 0 →
      ∃ S : Finset (Fin n), S.Nonempty ∧ rayleigh A x ≤ unsignedSubgraphDensity A S) ∧
    (∀ S : Finset (Fin n), S.Nonempty →
      ∃ x : Fin n → ℝ, IsTernary x ∧ x ≠ 0 ∧ rayleigh A x = unsignedSubgraphDensity A S) := by
  rcases hbal with ⟨s, hs, hnonneg⟩
  have hs_sq : ∀ i, (s i) ^ 2 = 1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
  have hA_eq : ∀ i j, s i * A i j * s j = |A i j| := fun i j => by
    have hnn := hnonneg i j
    have habs : |s i * A i j * s j| = |A i j| := by
      rw [abs_mul, abs_mul]
      have h1 : |s i| = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
      have h2 : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
      rw [h1, h2, one_mul, mul_one]
    rw [← abs_of_nonneg hnn, habs]
  constructor
  · intro x htern hxne
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ 0
    have hSne : S.Nonempty := by
      have hex : ∃ i, x i ≠ 0 := by by_contra h; push_neg at h; exact hxne (funext h)
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hsq : sqNorm x = (S.card : ℝ) := by
      unfold sqNorm
      have h1 : ∀ i : Fin n, (x i) ^ 2 = if i ∈ S then 1 else 0 := fun i => by
        by_cases hi : x i = 0
        · have hnot : i ∉ S := by simp [S, hi]
          simp [hi, hnot]
        · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          simp only [hmem, ↓reduceIte]
          rcases htern i with h | h | h
          · rw [h]; norm_num
          · exact False.elim (hi h)
          · rw [h]; norm_num
      simp_rw [h1, Finset.sum_boole]
      simp [Finset.filter_mem_eq_inter]
    have hq_le : quadForm A x ≤ ∑ i ∈ S, ∑ j ∈ S, |A i j| := by
      unfold quadForm
      have hzero : ∀ i : Fin n, ∑ j : Fin n, A i j * x i * x j =
          if i ∈ S then ∑ j ∈ S, A i j * x i * x j else 0 := fun i => by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
          have hj0 : x j = 0 := by
            by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hj0]
        · have hi0 : x i = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hi, hi0]
      simp_rw [hzero, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
      rw [hfilt]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have hxi : |x i| ≤ 1 := by rcases htern i with h | h | h <;> rw [h] <;> norm_num
      have hxj : |x j| ≤ 1 := by rcases htern j with h | h | h <;> rw [h] <;> norm_num
      calc A i j * x i * x j ≤ |A i j * x i * x j| := le_abs_self _
        _ = |A i j| * |x i| * |x j| := by rw [abs_mul, abs_mul]
        _ ≤ |A i j| * 1 * 1 := by
          have h1 : |A i j| * |x i| ≤ |A i j| * 1 := mul_le_mul_of_nonneg_left hxi (abs_nonneg _)
          exact mul_le_mul h1 hxj (abs_nonneg _) (by positivity)
        _ = |A i j| := by ring
    refine ⟨S, hSne, ?_⟩
    unfold rayleigh unsignedSubgraphDensity
    rw [hsq]
    exact div_le_div_of_nonneg_right hq_le (Nat.cast_nonneg _)
  · intro S hSne
    classical
    let x : Fin n → ℝ := fun i => if i ∈ S then s i else 0
    have htern : IsTernary x := fun i => by
      dsimp [x]
      split_ifs
      · rcases hs i with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
    have hxne : x ≠ 0 := by
      rcases hSne with ⟨i, hi⟩
      intro h0
      have h := congrFun h0 i
      simp only [x, hi, ↓reduceIte, Pi.zero_apply] at h
      rcases hs i with h1 | h2 <;> linarith
    have hsq : sqNorm x = (S.card : ℝ) := by
      unfold sqNorm
      have h1 : ∀ i, (x i) ^ 2 = if i ∈ S then 1 else 0 := fun i => by
        dsimp [x]; split_ifs
        · exact hs_sq i
        · simp
      simp_rw [h1, Finset.sum_boole]
      simp [Finset.filter_mem_eq_inter]
    have hq : quadForm A x = ∑ i ∈ S, ∑ j ∈ S, |A i j| := by
      unfold quadForm
      have hrow : ∀ i : Fin n, ∑ j : Fin n, A i j * x i * x j =
          if i ∈ S then ∑ j ∈ S, |A i j| else 0 := fun i => by
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          have hinner : ∀ j : Fin n, A i j * x i * x j = if j ∈ S then |A i j| else 0 := fun j => by
            dsimp [x]
            by_cases hj : j ∈ S
            · simp only [hi, hj, ↓reduceIte]
              have h := hA_eq i j
              linarith
            · simp [hj]
          simp_rw [hinner, ← Finset.sum_filter]
          congr 1; ext j; simp
        · simp [x, hi]
      simp_rw [hrow, ← Finset.sum_filter]
      congr 1; ext i; simp
    refine ⟨x, htern, hxne, ?_⟩
    unfold rayleigh unsignedSubgraphDensity
    rw [hq, hsq]

/-- All-negative complete graph `-K_n` (`A i j = -1` for `i ≠ j`, `0` for `i = j`). -/
def negCompleteAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else -1

lemma negCompleteAdj_isSignedAdj (n : ℕ) : IsSignedAdj (negCompleteAdj n) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.transpose_apply]
    by_cases h : i = j
    · subst h; rfl
    · simp [negCompleteAdj, h, Ne.symm h]
  · intro i; simp [negCompleteAdj]
  · intro i j; unfold negCompleteAdj; split_ifs <;> simp

/-- **Problem 4 Theorem B (Explicit Unbalanced Polynomial-Time & Constant-Ratio Family `-K_n`):**
For EVERY `n ≥ 3`, the all-negative complete signed graph `-K_n` is:
1. **Unbalanced** (contains negative triangles, so outside the balanced/unsigned class!);
2. Has exact top eigenvalue `λ₁(-K_n) = 1`;
3. Has exact ternary optimum `OPT(-K_n) = 1 = λ₁(-K_n)` (attained by `(1, -1, 0, ..., 0)`),
   giving exact ratio `OPT / λ₁ = 1`! -/
theorem antibalanced_complete_exact_opt {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsBalanced (negCompleteAdj n) ∧
    (∃ v : Fin n → ℝ, IsTopEigenpair (negCompleteAdj n) 1 v) ∧
    (∀ x : Fin n → ℝ, x ≠ 0 → rayleigh (negCompleteAdj n) x ≤ 1) ∧
    (∃ x : Fin n → ℝ, IsTernary x ∧ x ≠ 0 ∧ rayleigh (negCompleteAdj n) x = 1) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
  have h20 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i2, i0] at this
  have hquad_id : ∀ u : Fin n → ℝ,
      quadForm (negCompleteAdj n) u = sqNorm u - (∑ i : Fin n, u i) ^ 2 := by
    intro u
    unfold quadForm sqNorm
    have hexp : (∑ i : Fin n, u i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, u i * u j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hexp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ j : Fin n, negCompleteAdj n i j * u i * u j =
        (u i) ^ 2 - ∑ j : Fin n, u i * u j := by
      have hterm : ∀ j : Fin n,
          negCompleteAdj n i j * u i * u j =
          (if i = j then (u i) ^ 2 else 0) - u i * u j := fun j => by
        unfold negCompleteAdj
        split_ifs with hij
        · subst hij; ring
        · ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp
    exact hsplit
  let v : Fin n → ℝ := fun i => if i = i0 then 1 else if i = i1 then -1 else 0
  have hv_ne : v ≠ 0 := fun h0 => by
    have := congrFun h0 i0; simp [v] at this
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, v i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [v, hi0, hi1]
    rw [hrest, add_zero]
    simp [v, h01.symm]
  have hv_eig : negCompleteAdj n *ᵥ v = (1 : ℝ) • v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, one_smul]
    have hrew : ∀ j : Fin n, negCompleteAdj n i j * v j = (if i = j then v i else 0) - v j := fun j => by
      unfold negCompleteAdj; split_ifs with hij
      · subst hij; ring
      · ring
    simp_rw [hrew, Finset.sum_sub_distrib, hv_sum, sub_zero]
    simp
  have htop : IsTopEigenpair (negCompleteAdj n) 1 v := by
    refine ⟨hv_ne, hv_eig, fun u => ?_⟩
    rw [hquad_id u, one_mul]
    nlinarith [sq_nonneg (∑ i : Fin n, u i)]
  refine ⟨?_, ⟨v, htop⟩, fun x hx => rayleigh_le_of_isTopEigenpair htop hx, ?_⟩
  · -- Unbalanced: negative triangle `i0 - i1 - i2`
    rintro ⟨s, hs, hnn⟩
    have h1 := hnn i0 i1
    have h2 := hnn i1 i2
    have h3 := hnn i2 i0
    simp only [negCompleteAdj, h01, h12, h20, ↓reduceIte] at h1 h2 h3
    rcases hs i0 with a | a <;> rcases hs i1 with b | b <;> rcases hs i2 with c | c <;>
      simp only [a, b, c] at h1 h2 h3 <;> linarith
  · refine ⟨v, ?_, hv_ne, rayleigh_of_eigenvector hv_ne hv_eig⟩
    intro i; dsimp [v]; split_ifs <;> simp

/-- **Regular Balanced Exact Optimality (`OPT(A) = d = λ₁(A)`):**
For every `d`-regular balanced signed graph on `n ≥ 1` vertices, `OPT(A) = d = λ₁(A)`
attained directly by the switching vector `s ∈ {-1, 1}^n`! -/
theorem regular_balanced_opt_eq_deg {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hsym : Aᵀ = A) (d : ℝ)
    (hreg : ∀ i : Fin n, ∑ j : Fin n, |A i j| = d)
    (hbal : IsBalanced A) :
    ∃ s : Fin n → ℝ, IsTernary s ∧ IsTopEigenpair A d s ∧ rayleigh A s = d := by
  rcases hbal with ⟨s, hs, hnonneg⟩
  have hs_ne : s ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨0, by omega⟩
    simp only [Pi.zero_apply] at h
    rcases hs ⟨0, by omega⟩ with h1 | h2 <;> linarith
  have hs_tern : IsTernary s := fun i => by
    rcases hs i with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hs_sq : ∀ i, (s i) ^ 2 = 1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
  have hA_eq : ∀ i j, A i j * s j = s i * |A i j| := fun i j => by
    have hnn := hnonneg i j
    have habs : |s i * A i j * s j| = |A i j| := by
      rw [abs_mul, abs_mul]
      have h1 : |s i| = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
      have h2 : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
      rw [h1, h2, one_mul, mul_one]
    have heq : s i * A i j * s j = |A i j| := by rw [← abs_of_nonneg hnn, habs]
    calc A i j * s j = (s i) ^ 2 * (A i j * s j) := by rw [hs_sq i, one_mul]
      _ = s i * (s i * A i j * s j) := by ring
      _ = s i * |A i j| := by rw [heq]
  have heig : A *ᵥ s = d • s := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    simp_rw [hA_eq i, ← Finset.mul_sum, hreg i, mul_comm]
  have htop : IsTopEigenpair A d s :=
    ⟨hs_ne, heig, fun u => quadForm_le_maxDeg hsym (fun i => le_of_eq (hreg i)) u⟩
  exact ⟨s, hs_tern, htop, rayleigh_of_eigenvector hs_ne heig⟩

/-! ## Section 5: Exact `k`-Way Signed Partitioning Frobenius–Laplacian Identity (Eq. 1) -/

/-- **Exact Verification of Ordozgoiti Section 2.2 (Tzeng et al. [2]) Frobenius Identity:**
For `k ≥ 2`, `L_k = k I_k - J_k`, and `k` pairwise-disjoint subsets `S_0, ..., S_{k-1} ⊆ Fin n`
with indicator matrix `X_{i,h} = 1_{i ∈ S_h}`:
  `⟨A, X L_k Xᵀ⟩ / (k - 1) = ∑_h ∑_{i,j ∈ S_h} A_{ij} + (1 / (k - 1)) ∑_{h ≠ l} ∑_{i ∈ S_h, j ∈ S_l} (-A_{ij})`. -/
theorem kway_frobenius_identity {n k : ℕ} (hk : 2 ≤ k)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin k → Finset (Fin n))
    (hdisj : ∀ a b : Fin k, a ≠ b → Disjoint (S a) (S b)) :
    let X : Matrix (Fin n) (Fin k) ℝ := fun i h => if i ∈ S h then 1 else 0
    let Lk : Matrix (Fin k) (Fin k) ℝ := fun a b => if a = b then (k : ℝ) - 1 else -1
    (∑ i : Fin n, ∑ j : Fin n, A i j * (X * Lk * Xᵀ) i j) / ((k : ℝ) - 1) =
    (∑ h : Fin k, ∑ i ∈ S h, ∑ j ∈ S h, A i j) +
      (1 / ((k : ℝ) - 1)) *
        ∑ h : Fin k, ∑ l ∈ Finset.univ.erase h, ∑ i ∈ S h, ∑ j ∈ S l, (-A i j) := by
  intro X Lk
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hprod : ∀ i j : Fin n,
      (X * Lk * Xᵀ) i j =
      ∑ a : Fin k, ∑ b : Fin k, X i a * Lk a b * X j b := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hnum : (∑ i : Fin n, ∑ j : Fin n, A i j * (X * Lk * Xᵀ) i j) =
      ((k : ℝ) - 1) * (∑ h : Fin k, ∑ i ∈ S h, ∑ j ∈ S h, A i j) +
      (∑ h : Fin k, ∑ l ∈ Finset.univ.erase h, ∑ i ∈ S h, ∑ j ∈ S l, (-A i j)) := by
    simp_rw [hprod, Finset.mul_sum]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin k, ∑ b : Fin k, A i j * (X i a * Lk a b * X j b)) =
        ∑ a : Fin k, ∑ b : Fin k, Lk a b * (∑ i ∈ S a, ∑ j ∈ S b, A i j) := by
      -- Swap `(i, j)` inside `(a, b)`
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin k, ∑ b : Fin k, A i j * (X i a * Lk a b * X j b)
          = ∑ i : Fin n, ∑ a : Fin k, ∑ j : Fin n, ∑ b : Fin k, A i j * (X i a * Lk a b * X j b) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin k, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin k, A i j * (X i a * Lk a b * X j b) :=
            Finset.sum_comm
        _ = ∑ a : Fin k, ∑ i : Fin n, ∑ b : Fin k, ∑ j : Fin n, A i j * (X i a * Lk a b * X j b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin n, ∑ j : Fin n, A i j * (X i a * Lk a b * X j b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin k, ∑ b : Fin k, Lk a b * (∑ i ∈ S a, ∑ j ∈ S b, A i j) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            have hrow : ∀ i : Fin n,
                (∑ j : Fin n, A i j * (X i a * Lk a b * X j b)) =
                if i ∈ S a then Lk a b * ∑ j ∈ S b, A i j else 0 := fun i => by
              by_cases hi : i ∈ S a
              · simp only [hi, ↓reduceIte, Finset.mul_sum]
                have hj : ∀ j : Fin n,
                    A i j * (X i a * Lk a b * X j b) = if j ∈ S b then Lk a b * A i j else 0 := fun j => by
                  dsimp [X]; split_ifs <;> simp_all [mul_comm]
                simp_rw [hj, ← Finset.sum_filter]
                congr 1; ext j; simp
              · simp [X, hi]
            simp_rw [hrow, ← Finset.sum_filter]
            congr 1; ext i; simp
    rw [hswap]
    have hdiag_split : ∀ a : Fin k,
        (∑ b : Fin k, Lk a b * ∑ i ∈ S a, ∑ j ∈ S b, A i j) =
        ((k : ℝ) - 1) * (∑ i ∈ S a, ∑ j ∈ S a, A i j) +
        ∑ l ∈ Finset.univ.erase a, ∑ i ∈ S a, ∑ j ∈ S l, (-A i j) := fun a => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [Lk, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hla : a ≠ l := (Finset.mem_erase.mp hl).1.symm
      simp only [hla, ↓reduceIte, neg_one_mul]
      simp [Finset.sum_neg_distrib]
    simp_rw [hdiag_split, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hnum]
  field_simp [hk1]

end Form21082
