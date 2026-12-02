import Mathlib

/-!
# Complete Resolution of the Four Open Questions of Abobala (2021) on
# Refined and `n`-Refined Neutrosophic Matrices (`FORM-20445`)

Source paper:
  M. Abobala, "A Review On Recent Developments of Neutrosophic Matrix Theory
  and Open Problems", HAL preprint `hal-03222504` (2021).

This file completely resolves all four open questions posed in the "Future
Research Directions" section of Abobala (2021), proves two structural
corrections to theorems in the source paper, and verifies explicit concrete
benchmarks:

1. **Canonical Ring Isomorphism (`Section 1`):**
   For any commutative ring `R` and any `n : ℕ`, we construct the `n`-refined
   neutrosophic ring `RefinedRing R n` (`R_n(I) = {a_0 + a_1 I_1 + ... + a_n I_n}`)
   directly from the Smarandache–Abobala indeterminacy multiplication law
   `I_i * I_j = I_{min(i,j)}` (`1 ≤ i, j ≤ n`, `I_0 = 1`), and prove that
   Abobala's canonical sequence map (Definition 49)
     `M_0(X) = a_0`,  `M_j(X) = a_0 + ∑_{k=j}^n a_k` (`1 ≤ j ≤ n`)
   is an explicit ring isomorphism `canonRingEquiv : RefinedRing R n ≃+* (Fin (n+1) → R)`
   with telescoping inverse `ofCanon`, recovering Remark 50 and Theorem 51.

2. **Matrix Ring Isomorphism & Refutation of Theorem 55(a) (`Section 2`):**
   We lift `canonRingEquiv` to matrices `M_{m×k}(R_n(I)) ≃ (Fin (n+1) → M_{m×k}(R))`,
   prove Abobala's determinant identity `det X = ofCanon (j ↦ det (M_j(X)))`
   (Definition 54 & Theorem 55(b),(c)), **refute Theorem 55(a)** (`X` invertible
   iff `det X ≠ 0`) for every `n ≥ 1` via `X = I_1 · U_m` (`det X = I_1 ≠ 0`
   yet `X` is a zero divisor and non-invertible), and prove the exact corrected
   criterion: `IsUnit X ↔ IsUnit X.det ↔ ∀ j, (matCanon X j).det ≠ 0`.

3. **Open Questions 1 & 2 — Refined (`n = 2`) and `n`-Refined AH-Linear
   Transformations & Matrix Representations (`Section 3`):**
   We define the `n`-refined neutrosophic module `RefinedMod V n` (`V_n(I)`)
   and the **full `n`-refined AH-linear transformation** `fullAHLinear g`
   associated with `(n+1)` classical `R`-linear maps `g_0, ..., g_n : V →ₗ[R] W`,
   explicitly specializing to `n = 1` (recovering Abobala Theorem 21) and
   `n = 2` (Open Question 1). Using orthogonal idempotents, we prove without
   any finite-dimensionality hypothesis that:
   - EVERY `R_n(I)`-linear map `T : V_n(I) →ₗ[R_n(I)] W_n(I)` is UNIQUELY a
     full `n`-refined AH-linear transformation (`fullAHLinearEquiv`);
   - A matrix `M = A_0 + ∑_{k=1}^n A_k I_k` represents `fullAHLinear g` iff
     `A_k` is the classical matrix of `g_k` for every `k ∈ {0, ..., n}`
     (`matrix_represents_fullAHLinear_iff`);
   - Composition corresponds to `n`-refined matrix multiplication.
   We also refute Abobala's Theorem 27 / Example 28 (showing his `d^2`-element
   set in `ℝ²(I)` is linearly dependent via `l₁₁ + l₂₂ - l₁₂ - l₂₁ = 0`) and
   construct the genuine rank-`d` free `R_n(I)`-basis of `V_n(I)`.

4. **Open Question 3 — Exact Eigenvalue & Eigenvector Algorithm (`Section 4`):**
   Over any field `F`, we classify both **regular eigenpairs** (every canonical
   component `vecCanon v j ≠ 0`) and **weak eigenpairs** (merely `v ≠ 0`):
   - `Λ` admits a regular eigenvector iff `det(Λ I - X) = 0` iff
     `∀ j, c_j(Λ) ∈ Spec_F(M_j(X))`, with eigenvectors exactly
     `vecOfCanon (v_0, ..., v_n)` from classical eigenvectors of `M_j(X)`;
   - Regular spectrum size is `∏_j |Spec_F(M_j(X))| ≤ m^{n+1}`, sharp for all
     `m ≥ 1, n ≥ 0`;
   - `Λ` admits a weak eigenvector iff `¬ IsUnit (det(Λ I - X))` iff
     `∃ j, c_j(Λ) ∈ Spec_F(M_j(X))`, yielding an infinite weak spectrum
     whenever `F` is infinite and `n ≥ 1`.

5. **Open Question 4 — Necessary & Sufficient Conditions for Diagonalization
   (`Section 5`):**
   - **Master Criterion:** `X ∈ M_m(R_n(I))` is diagonalizable over `R_n(I)`
     iff EVERY canonical matrix `M_j(X)` (`0 ≤ j ≤ n`) is diagonalizable over `R`,
     with explicit constructive algorithm `P = matOfCanon (P_0, ..., P_n)`,
     `D = matOfCanon (D_0, ..., D_n)` and equivalent regular-eigenbasis
     formulation;
   - **Componentwise diagonalizability is NEITHER sufficient NOR necessary**
     for every `n ≥ 1` (explicit `2 × 2` counterexamples over `ℚ`);
   - **Non-uniqueness of diagonal normal form up to permutation:** for every
     `n ≥ 1`, `diag(0, 1)` is similar over `ℚ_n(I)` to `diag(I_n, 1 - I_n)`,
     whose diagonal spectrum is disjoint from `{0, 1}`;
   - **Real Symmetric Spectral Theorem:** every symmetric `X ∈ M_m(ℝ_n(I))`
     is orthogonally diagonalizable over `ℝ_n(I)`;
   - **Cayley–Hamilton Theorem** for `M_m(R_n(I))`.

6. **Concrete Verified Benchmarks (`Section 6`):**
   Explicit worked `2 × 2` refined (`n = 2`, 8 regular eigenvalues) and
   `3`-refined (`n = 3`) matrix diagonalizations verified directly in Lean.
-/

set_option maxHeartbeats 800000

open scoped BigOperators Matrix

namespace Form20445

/-! ## Section 1: The `n`-Refined Neutrosophic Ring `R_n(I)` and Canonical Isomorphism -/

/-- Indeterminacy index multiplication on `Fin (n + 1)`:
`0` represents the scalar unit `1`, and `k ≥ 1` represents `I_k`,
with the Smarandache–Abobala law `I_i * I_j = I_{min(i, j)}`. -/
def indMul {n : ℕ} (a b : Fin (n + 1)) : Fin (n + 1) :=
  if a = 0 then b else if b = 0 then a else min a b

/-- The support set of the `j`-th canonical component (Abobala Definition 49):
`{0}` for `j = 0`, and `{0} ∪ {k | j ≤ k}` for `1 ≤ j ≤ n`. -/
def canonSet {n : ℕ} (j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  if j = 0 then {0} else Finset.univ.filter fun k => k = 0 ∨ j ≤ k

lemma mem_canonSet_iff {n : ℕ} {j k : Fin (n + 1)} :
    k ∈ canonSet j ↔ k = 0 ∨ (j ≠ 0 ∧ j ≤ k) := by
  unfold canonSet
  split_ifs with hj
  · subst hj
    simp
  · simp [hj]

lemma zero_mem_canonSet {n : ℕ} (j : Fin (n + 1)) : (0 : Fin (n + 1)) ∈ canonSet j := by
  rw [mem_canonSet_iff]
  exact Or.inl rfl

/-- Key multiplicative closure property: `indMul a b ∈ canonSet j ↔ a ∈ canonSet j ∧ b ∈ canonSet j`. -/
lemma indMul_mem_canonSet_iff {n : ℕ} (j a b : Fin (n + 1)) :
    indMul a b ∈ canonSet j ↔ a ∈ canonSet j ∧ b ∈ canonSet j := by
  unfold indMul
  by_cases ha : a = 0
  · subst ha
    simp [zero_mem_canonSet]
  · by_cases hb : b = 0
    · subst hb
      simp [ha, zero_mem_canonSet]
    · simp only [ha, hb, ↓reduceIte, mem_canonSet_iff]
      have hmin_ne : min a b ≠ 0 := by
        rcases le_total a b with hle | hle
        · rw [min_eq_left hle]; exact ha
        · rw [min_eq_right hle]; exact hb
      simp only [hmin_ne, ha, hb, false_or, le_min_iff]
      tauto

lemma indMul_comm {n : ℕ} (a b : Fin (n + 1)) : indMul a b = indMul b a := by
  unfold indMul
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp [ha]
    · simp [ha, hb, min_comm]

/-- Elements of the `n`-refined neutrosophic ring `R_n(I) = {a_0 + a_1 I_1 + ... + a_n I_n}`. -/
@[ext]
structure RefinedRing (R : Type*) (n : ℕ) where
  coeff : Fin (n + 1) → R

instance [DecidableEq R] {n : ℕ} : DecidableEq (RefinedRing R n) := fun a b =>
  decidable_of_iff (∀ k : Fin (n + 1), a.coeff k = b.coeff k)
    ⟨fun h => RefinedRing.ext (funext h), fun h k => congrArg (fun x => x.coeff k) h⟩

namespace RefinedRing

variable {R : Type*} {n : ℕ}

/-- Abobala's canonical sequence (Definition 49):
`M_0(x) = a_0`, `M_j(x) = a_0 + ∑_{k=j}^n a_k` (`1 ≤ j ≤ n`). -/
def canon [AddCommMonoid R] (x : RefinedRing R n) (j : Fin (n + 1)) : R :=
  ∑ k ∈ canonSet j, x.coeff k

/-- Verification that `canon` matches Abobala's Definition 49 verbatim. -/
lemma canon_zero [AddCommMonoid R] (x : RefinedRing R n) :
    x.canon 0 = x.coeff 0 := by
  simp [canon, canonSet]

lemma canon_eq_abobala [AddCommMonoid R] (x : RefinedRing R n) {j : Fin (n + 1)} (hj : j ≠ 0) :
    x.canon j = x.coeff 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k), x.coeff k := by
  have hnot : (0 : Fin (n + 1)) ∉ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hle
    exact hj (le_antisymm hle (Fin.zero_le j))
  have hset : canonSet j = insert 0 (Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k)) := by
    ext k
    simp [mem_canonSet_iff, hj]
  rw [canon, hset, Finset.sum_insert hnot]

/-- Telescoping inverse `Φ_n⁻¹ : (Fin (n + 1) → R) → RefinedRing R n` of the canonical sequence. -/
def ofCanon [Ring R] (y : Fin (n + 1) → R) : RefinedRing R n :=
  ⟨fun j =>
    if _h0 : j.val = 0 then y 0
    else if hlt : j.val + 1 < n + 1 then y j - y ⟨j.val + 1, hlt⟩
    else y j - y 0⟩

lemma ofCanon_coeff_zero [Ring R] (y : Fin (n + 1) → R) :
    (ofCanon y).coeff 0 = y 0 := by
  simp [ofCanon]

private lemma sum_filter_ge_ofCanon [Ring R] (y : Fin (n + 1) → R) :
    ∀ d : ℕ, ∀ j : Fin (n + 1), j ≠ 0 → n - j.val = d →
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k), (ofCanon y).coeff k = y j - y 0
  | 0, j, hj, hd => by
    have hjn : j.val = n := by have := j.isLt; omega
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hle
        exact Fin.ext (by have := k.isLt; have : j.val ≤ k.val := hle; omega)
      · intro h; subst h; exact le_rfl
    rw [hfilt, Finset.sum_singleton]
    have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hlt : ¬ (j.val + 1 < n + 1) := by omega
    simp only [ofCanon, h0, hlt, ↓reduceDIte]
  | d + 1, j, hj, hd => by
    have hlt : j.val + 1 < n + 1 := by omega
    let j' : Fin (n + 1) := ⟨j.val + 1, hlt⟩
    have hj'_ne : j' ≠ 0 := fun h => by
      have : j'.val = 0 := congrArg Fin.val h
      simp [j'] at this
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) =
        insert j (Finset.univ.filter (fun k : Fin (n + 1) => j' ≤ k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, j']
      omega
    have hnot : j ∉ Finset.univ.filter (fun k : Fin (n + 1) => j' ≤ k) := by
      simp [Fin.le_def, j']
    rw [hfilt, Finset.sum_insert hnot]
    have ih := sum_filter_ge_ofCanon y d j' hj'_ne (by simp [j']; omega)
    rw [ih]
    have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [ofCanon, h0, hlt, ↓reduceDIte, j']
    abel

lemma canon_ofCanon [Ring R] (y : Fin (n + 1) → R) :
    (ofCanon y).canon = y := by
  funext j
  by_cases hj : j = 0
  · subst hj
    rw [canon_zero, ofCanon_coeff_zero]
  · rw [canon_eq_abobala _ hj, ofCanon_coeff_zero,
      sum_filter_ge_ofCanon y (n - j.val) j hj rfl]
    abel

lemma ofCanon_canon [Ring R] (x : RefinedRing R n) :
    ofCanon x.canon = x := by
  ext j
  by_cases hj : j = 0
  · subst hj
    rw [ofCanon_coeff_zero, canon_zero]
  · have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    by_cases hlt : j.val + 1 < n + 1
    · let j' : Fin (n + 1) := ⟨j.val + 1, hlt⟩
      have hj'_ne : j' ≠ 0 := fun h => by
        have : j'.val = 0 := congrArg Fin.val h
        simp [j'] at this
      simp only [ofCanon, h0, hlt, ↓reduceDIte]
      change x.canon j - x.canon j' = x.coeff j
      rw [canon_eq_abobala x hj, canon_eq_abobala x hj'_ne]
      have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) =
          insert j (Finset.univ.filter (fun k : Fin (n + 1) => j' ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, j']
        omega
      have hnot : j ∉ Finset.univ.filter (fun k : Fin (n + 1) => j' ≤ k) := by
        simp [Fin.le_def, j']
      rw [hfilt, Finset.sum_insert hnot]
      abel
    · simp only [ofCanon, h0, hlt, ↓reduceDIte]
      rw [canon_eq_abobala x hj, canon_zero]
      have hjn : j.val = n := by have := j.isLt; omega
      have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hle
          exact Fin.ext (by have := k.isLt; have : j.val ≤ k.val := hle; omega)
        · intro h; subst h; exact le_rfl
      rw [hfilt, Finset.sum_singleton]
      abel

lemma canon_injective [Ring R] : Function.Injective (canon (R := R) (n := n)) :=
  Function.LeftInverse.injective ofCanon_canon

/-- Equivalence between `RefinedRing R n` and `(Fin (n + 1) → R)`. -/
def canonEquiv [Ring R] : RefinedRing R n ≃ (Fin (n + 1) → R) where
  toFun := canon
  invFun := ofCanon
  left_inv := ofCanon_canon
  right_inv := canon_ofCanon

/-- Ring operations defined directly on `RefinedRing R n` via coefficients and
the Smarandache–Abobala indeterminacy multiplication law `I_i * I_j = I_{min(i, j)}`. -/
instance [Zero R] : Zero (RefinedRing R n) := ⟨⟨fun _ => 0⟩⟩

instance [Zero R] [One R] : One (RefinedRing R n) :=
  ⟨⟨fun k => if k = 0 then 1 else 0⟩⟩

instance [Add R] : Add (RefinedRing R n) :=
  ⟨fun x y => ⟨fun k => x.coeff k + y.coeff k⟩⟩

instance [Neg R] : Neg (RefinedRing R n) :=
  ⟨fun x => ⟨fun k => -x.coeff k⟩⟩

instance [Sub R] : Sub (RefinedRing R n) :=
  ⟨fun x y => ⟨fun k => x.coeff k - y.coeff k⟩⟩

instance [AddCommMonoid R] [Mul R] : Mul (RefinedRing R n) :=
  ⟨fun x y => ⟨fun k =>
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      if indMul a b = k then x.coeff a * y.coeff b else 0⟩⟩

@[simp] lemma zero_coeff [Zero R] (k : Fin (n + 1)) : (0 : RefinedRing R n).coeff k = 0 := rfl
@[simp] lemma one_coeff [Zero R] [One R] (k : Fin (n + 1)) :
    (1 : RefinedRing R n).coeff k = if k = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff [Add R] (x y : RefinedRing R n) (k : Fin (n + 1)) :
    (x + y).coeff k = x.coeff k + y.coeff k := rfl
@[simp] lemma neg_coeff [Neg R] (x : RefinedRing R n) (k : Fin (n + 1)) :
    (-x).coeff k = -x.coeff k := rfl
@[simp] lemma sub_coeff [Sub R] (x y : RefinedRing R n) (k : Fin (n + 1)) :
    (x - y).coeff k = x.coeff k - y.coeff k := rfl
lemma mul_coeff [AddCommMonoid R] [Mul R] (x y : RefinedRing R n) (k : Fin (n + 1)) :
    (x * y).coeff k = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      if indMul a b = k then x.coeff a * y.coeff b else 0 := rfl

@[simp] lemma canon_zero_elem [AddCommMonoid R] (j : Fin (n + 1)) :
    (0 : RefinedRing R n).canon j = 0 := by
  simp [canon]

@[simp] lemma canon_one_elem [Semiring R] (j : Fin (n + 1)) :
    (1 : RefinedRing R n).canon j = 1 := by
  simp [canon, zero_mem_canonSet]

@[simp] lemma canon_add [AddCommMonoid R] (x y : RefinedRing R n) (j : Fin (n + 1)) :
    (x + y).canon j = x.canon j + y.canon j := by
  simp [canon, Finset.sum_add_distrib]

@[simp] lemma canon_neg [AddCommGroup R] (x : RefinedRing R n) (j : Fin (n + 1)) :
    (-x).canon j = -x.canon j := by
  simp [canon]

@[simp] lemma canon_sub [AddCommGroup R] (x y : RefinedRing R n) (j : Fin (n + 1)) :
    (x - y).canon j = x.canon j - y.canon j := by
  simp [canon, Finset.sum_sub_distrib]

/-- Core Theorem: The canonical sequence map is multiplicative directly under
the Smarandache–Abobala law `I_i * I_j = I_{min(i, j)}`. -/
@[simp] lemma canon_mul [Semiring R] (x y : RefinedRing R n) (j : Fin (n + 1)) :
    (x * y).canon j = x.canon j * y.canon j := by
  unfold canon
  simp only [mul_coeff]
  rw [Finset.sum_comm]
  have h1 : ∀ a : Fin (n + 1),
      ∑ k ∈ canonSet j, ∑ b : Fin (n + 1),
        (if indMul a b = k then x.coeff a * y.coeff b else 0) =
      ∑ b : Fin (n + 1),
        if indMul a b ∈ canonSet j then x.coeff a * y.coeff b else 0 := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  simp_rw [h1, indMul_mem_canonSet_iff]
  have hsplit : ∀ a : Fin (n + 1),
      (∑ b : Fin (n + 1), if a ∈ canonSet j ∧ b ∈ canonSet j then x.coeff a * y.coeff b else 0) =
      if a ∈ canonSet j then x.coeff a * ∑ b ∈ canonSet j, y.coeff b else 0 := by
    intro a
    by_cases ha : a ∈ canonSet j
    · simp only [ha, true_and, ↓reduceIte, Finset.mul_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext b; simp) (fun _ _ => rfl)
    · simp [ha]
  simp_rw [hsplit]
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)

/-- `RefinedRing R n` is a `CommRing` whenever `R` is a `CommRing`. -/
instance [CommRing R] : CommRing (RefinedRing R n) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := canon_injective <| by funext j; simp [add_assoc]
  zero_add a := canon_injective <| by funext j; simp
  add_zero a := canon_injective <| by funext j; simp
  add_comm a b := canon_injective <| by funext j; simp [add_comm]
  neg_add_cancel a := canon_injective <| by funext j; simp
  sub_eq_add_neg a b := canon_injective <| by funext j; simp [sub_eq_add_neg]
  mul_assoc a b c := canon_injective <| by funext j; simp [mul_assoc]
  one_mul a := canon_injective <| by funext j; simp
  mul_one a := canon_injective <| by funext j; simp
  left_distrib a b c := canon_injective <| by funext j; simp [left_distrib]
  right_distrib a b c := canon_injective <| by funext j; simp [right_distrib]
  zero_mul a := canon_injective <| by funext j; simp
  mul_zero a := canon_injective <| by funext j; simp
  mul_comm a b := canon_injective <| by funext j; simp [mul_comm]

/-- The canonical ring isomorphism `Φ_n : R_n(I) ≃+* (Fin (n + 1) → R)`. -/
def canonRingEquiv [CommRing R] : RefinedRing R n ≃+* (Fin (n + 1) → R) where
  toFun := canon
  invFun := ofCanon
  left_inv := ofCanon_canon
  right_inv := canon_ofCanon
  map_mul' x y := by funext j; exact canon_mul x y j
  map_add' x y := by funext j; exact canon_add x y j

/-- The `j`-th canonical coordinate projection `M_j : R_n(I) →+* R`. -/
def canonRingHom [CommRing R] (j : Fin (n + 1)) : RefinedRing R n →+* R :=
  (Pi.evalRingHom (fun _ : Fin (n + 1) => R) j).comp canonRingEquiv.toRingHom

@[simp] lemma canonRingHom_apply [CommRing R] (j : Fin (n + 1)) (x : RefinedRing R n) :
    canonRingHom j x = x.canon j := rfl

/-- Scalar embedding `R →+* R_n(I)` (`a ↦ a + 0·I_1 + ... + 0·I_n`). -/
def scalarHom [CommRing R] : R →+* RefinedRing R n where
  toFun a := ⟨fun k => if k = 0 then a else 0⟩
  map_one' := rfl
  map_zero' := by ext k; simp
  map_add' a b := by ext k; simp only [add_coeff]; split_ifs <;> simp
  map_mul' a b := canon_injective <| by
    funext j
    simp only [canon_mul]
    simp [canon, zero_mem_canonSet]

@[simp] lemma canon_scalarHom [CommRing R] (a : R) (j : Fin (n + 1)) :
    (scalarHom (n := n) a).canon j = a := by
  simp [scalarHom, canon, zero_mem_canonSet]

/-- The `k`-th indeterminacy generator `I_{k+1}` (`0 ≤ k < n`). -/
def ind [CommRing R] (k : Fin n) : RefinedRing R n :=
  ⟨fun j => if j = k.succ then 1 else 0⟩

lemma canon_ind [CommRing R] (k : Fin n) (j : Fin (n + 1)) :
    (ind (R := R) k).canon j = if j ≠ 0 ∧ j ≤ k.succ then 1 else 0 := by
  simp only [canon, ind, Finset.sum_ite_eq', mem_canonSet_iff]
  have hne : k.succ ≠ 0 := Fin.succ_ne_zero k
  simp [hne]

/-- Verification of the Smarandache–Abobala generator law `I_i * I_j = I_{min(i, j)}`. -/
theorem ind_mul_ind [CommRing R] (i j : Fin n) :
    ind (R := R) i * ind j = ind (min i j) := by
  apply canon_injective
  funext r
  simp only [canon_mul, canon_ind]
  have hmin : (min i j).succ = min i.succ j.succ := by
    by_cases h : i ≤ j
    · simp [min_eq_left h, min_eq_left (Fin.succ_le_succ_iff.mpr h)]
    · have h2 : j ≤ i := le_of_not_ge h
      simp [min_eq_right h2, min_eq_right (Fin.succ_le_succ_iff.mpr h2)]
  simp only [hmin, le_min_iff]
  split_ifs <;> simp_all

theorem ind_sq [CommRing R] (i : Fin n) :
    ind (R := R) i * ind i = ind i := by
  simpa using ind_mul_ind (R := R) i i

/-- Every element of `R_n(I)` decomposes uniquely as `a_0 + ∑_{k=0}^{n-1} a_{k+1} I_{k+1}`. -/
theorem eq_sum_ind [CommRing R] (x : RefinedRing R n) :
    x = scalarHom (x.coeff 0) + ∑ k : Fin n, scalarHom (x.coeff k.succ) * ind k := by
  apply canon_injective
  funext j
  simp only [canon_add, canon_scalarHom]
  have hsum : (∑ k : Fin n, scalarHom (x.coeff k.succ) * ind k).canon j =
      ∑ k : Fin n, (scalarHom (x.coeff k.succ) * ind k).canon j := by
    exact map_sum (canonRingHom j) _ _
  rw [hsum]
  simp only [canon_mul, canon_scalarHom, canon_ind, mul_ite, mul_one, mul_zero]
  by_cases hj : j = 0
  · subst hj
    simp [canon_zero]
  · rw [canon_eq_abobala x hj]
    congr 1
    simp only [hj, ne_eq, not_false_eq_true, true_and]
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    have hnot0 : ¬ (j ≤ (0 : Fin (n + 1))) := fun hle =>
      hj (le_antisymm hle (Fin.zero_le j))
    simp [hnot0]

/-- Abobala's Remark 50 multiplication formula recovered from `canonRingEquiv`. -/
theorem abobala_remark50 [CommRing R] (x y : RefinedRing R n) :
    x * y = ofCanon (fun j => x.canon j * y.canon j) := by
  apply canon_injective
  funext j
  rw [canon_mul, congrFun (canon_ofCanon _) j]

/-- Abobala's Theorem 51 invertibility criterion:
`x ∈ R_n(I)` is a unit iff every canonical component `x.canon j` is a unit in `R`. -/
theorem isUnit_iff_forall_canon_isUnit [CommRing R] (x : RefinedRing R n) :
    IsUnit x ↔ ∀ j : Fin (n + 1), IsUnit (x.canon j) := by
  constructor
  · intro h j; exact h.map (canonRingHom j)
  · intro h
    choose u hu using h
    refine ⟨⟨x, ofCanon (fun j => (u j).inv), ?_, ?_⟩, rfl⟩
    · apply canon_injective; funext j
      rw [canon_mul, congrFun (canon_ofCanon _) j, ← hu j, Units.val_inv, canon_one_elem]
    · apply canon_injective; funext j
      rw [canon_mul, congrFun (canon_ofCanon _) j, ← hu j, Units.inv_val, canon_one_elem]

/-- Over a field `F`, `x ∈ F_n(I)` is a unit iff `∀ j, x.canon j ≠ 0`, with explicit inverse. -/
theorem isUnit_iff_forall_canon_ne_zero {F : Type*} [Field F] (x : RefinedRing F n) :
    IsUnit x ↔ ∀ j : Fin (n + 1), x.canon j ≠ 0 := by
  rw [isUnit_iff_forall_canon_isUnit]
  simp [isUnit_iff_ne_zero]

theorem mul_inv_of_forall_canon_ne_zero {F : Type*} [Field F] (x : RefinedRing F n)
    (hx : ∀ j : Fin (n + 1), x.canon j ≠ 0) :
    x * ofCanon (fun j => (x.canon j)⁻¹) = 1 := by
  apply canon_injective
  funext j
  rw [canon_mul, congrFun (canon_ofCanon _) j, canon_one_elem, mul_inv_cancel₀ (hx j)]

/-- Orthogonal primitive idempotents `e_j = Φ_n⁻¹(δ_j)` (`0 ≤ j ≤ n`) in `R_n(I)`. -/
def idem [CommRing R] (j : Fin (n + 1)) : RefinedRing R n :=
  ofCanon (Pi.single j 1)

@[simp] lemma canon_idem [CommRing R] (i j : Fin (n + 1)) :
    (idem (R := R) i).canon j = if j = i then 1 else 0 := by
  have h := congrFun (canon_ofCanon (R := R) (Pi.single i (1 : R))) j
  simpa [idem, Pi.single_apply] using h

lemma idem_mul_idem [CommRing R] (i j : Fin (n + 1)) :
    idem (R := R) i * idem j = if i = j then idem i else 0 := by
  apply canon_injective
  funext k
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, canon_mul, canon_idem]
    split_ifs <;> simp
  · simp only [hij, ↓reduceIte, canon_mul, canon_idem, canon_zero_elem]
    split_ifs with h1 h2
    · exact False.elim (hij (h1.symm.trans h2))
    · simp
    · simp
    · simp

lemma sum_idem [CommRing R] : ∑ j : Fin (n + 1), idem (R := R) j = 1 := by
  apply canon_injective
  funext k
  have hsum : (∑ j : Fin (n + 1), idem (R := R) j).canon k =
      ∑ j : Fin (n + 1), (idem (R := R) j).canon k :=
    map_sum (canonRingHom k) _ _
  rw [hsum, canon_one_elem]
  simp [canon_idem]

end RefinedRing

/-! ## Section 2: `n`-Refined Matrix Ring Isomorphism, Determinant, & Refutation of Theorem 55(a) -/

section MatrixIso

variable {R : Type*} [CommRing R] {n : ℕ} {α β γ : Type*}

/-- Canonical component matrix `M_j(A) ∈ M_{α×β}(R)` for an `n`-refined matrix `A`. -/
def matCanon (A : Matrix α β (RefinedRing R n)) (j : Fin (n + 1)) : Matrix α β R :=
  fun r c => (A r c).canon j

/-- Inverse reconstruction of an `n`-refined matrix from its canonical sequence `(M_0, ..., M_n)`. -/
def matOfCanon (M : Fin (n + 1) → Matrix α β R) : Matrix α β (RefinedRing R n) :=
  fun r c => RefinedRing.ofCanon (fun j => M j r c)

/-- Coefficient matrix `A_k ∈ M_{α×β}(R)` of `A = A_0 + A_1 I_1 + ... + A_n I_n`. -/
def matCoeff (A : Matrix α β (RefinedRing R n)) (k : Fin (n + 1)) : Matrix α β R :=
  fun r c => (A r c).coeff k

/-- Canonical component vector `c_j(v) ∈ (α → R)` for an `n`-refined vector `v`. -/
def vecCanon (v : α → RefinedRing R n) (j : Fin (n + 1)) : α → R :=
  fun i => (v i).canon j

/-- Inverse reconstruction of an `n`-refined vector from its canonical sequence. -/
def vecOfCanon (v : Fin (n + 1) → (α → R)) : α → RefinedRing R n :=
  fun i => RefinedRing.ofCanon (fun j => v j i)

lemma matCanon_matOfCanon (M : Fin (n + 1) → Matrix α β R) :
    matCanon (matOfCanon M) = M := by
  funext j r c
  exact congrFun (RefinedRing.canon_ofCanon (fun j' => M j' r c)) j

lemma matOfCanon_matCanon (A : Matrix α β (RefinedRing R n)) :
    matOfCanon (matCanon A) = A := by
  ext r c j
  exact congrArg (fun x => x.coeff j) (RefinedRing.ofCanon_canon (A r c))

lemma matCanon_injective : Function.Injective (matCanon (R := R) (n := n) (α := α) (β := β)) :=
  Function.LeftInverse.injective matOfCanon_matCanon

lemma vecCanon_vecOfCanon (v : Fin (n + 1) → (α → R)) :
    vecCanon (vecOfCanon v) = v := by
  funext j i
  exact congrFun (RefinedRing.canon_ofCanon (fun j' => v j' i)) j

lemma vecOfCanon_vecCanon (v : α → RefinedRing R n) :
    vecOfCanon (vecCanon v) = v := by
  funext i
  exact RefinedRing.ofCanon_canon (v i)

lemma vecCanon_injective : Function.Injective (vecCanon (R := R) (n := n) (α := α)) :=
  Function.LeftInverse.injective vecOfCanon_vecCanon

@[simp] lemma matCanon_zero (j : Fin (n + 1)) :
    matCanon (0 : Matrix α β (RefinedRing R n)) j = 0 := by
  ext r c; exact RefinedRing.canon_zero_elem j

@[simp] lemma matCanon_one [DecidableEq α] (j : Fin (n + 1)) :
    matCanon (1 : Matrix α α (RefinedRing R n)) j = 1 := by
  ext r c
  by_cases h : r = c
  · subst h; simp [matCanon]
  · simp [matCanon, Matrix.one_apply, h]

@[simp] lemma matCanon_add (A B : Matrix α β (RefinedRing R n)) (j : Fin (n + 1)) :
    matCanon (A + B) j = matCanon A j + matCanon B j := by
  ext r c; exact RefinedRing.canon_add (A r c) (B r c) j

@[simp] lemma matCanon_sub (A B : Matrix α β (RefinedRing R n)) (j : Fin (n + 1)) :
    matCanon (A - B) j = matCanon A j - matCanon B j := by
  ext r c; exact RefinedRing.canon_sub (A r c) (B r c) j

@[simp] lemma matCanon_smul (a : RefinedRing R n) (A : Matrix α β (RefinedRing R n))
    (j : Fin (n + 1)) :
    matCanon (a • A) j = a.canon j • matCanon A j := by
  ext r c; exact RefinedRing.canon_mul a (A r c) j

@[simp] lemma matCanon_transpose (A : Matrix α β (RefinedRing R n)) (j : Fin (n + 1)) :
    matCanon Aᵀ j = (matCanon A j)ᵀ := rfl

@[simp] lemma matCanon_diagonal [DecidableEq α] (d : α → RefinedRing R n) (j : Fin (n + 1)) :
    matCanon (Matrix.diagonal d) j = Matrix.diagonal (vecCanon d j) := by
  ext r c
  by_cases h : r = c
  · subst h; simp [matCanon, vecCanon]
  · simp [matCanon, Matrix.diagonal_apply, h]

@[simp] lemma matCanon_mul [Fintype β] (A : Matrix α β (RefinedRing R n))
    (B : Matrix β γ (RefinedRing R n)) (j : Fin (n + 1)) :
    matCanon (A * B) j = matCanon A j * matCanon B j := by
  ext r c
  change (RefinedRing.canonRingHom j) (∑ t : β, A r t * B t c) =
    ∑ t : β, (A r t).canon j * (B t c).canon j
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact map_mul (RefinedRing.canonRingHom j) _ _

@[simp] lemma vecCanon_zero (j : Fin (n + 1)) :
    vecCanon (0 : α → RefinedRing R n) j = 0 := by
  funext i; exact RefinedRing.canon_zero_elem j

@[simp] lemma vecCanon_smul (a : RefinedRing R n) (v : α → RefinedRing R n) (j : Fin (n + 1)) :
    vecCanon (a • v) j = a.canon j • vecCanon v j := by
  funext i; exact RefinedRing.canon_mul a (v i) j

@[simp] lemma vecCanon_mulVec [Fintype β] (A : Matrix α β (RefinedRing R n))
    (v : β → RefinedRing R n) (j : Fin (n + 1)) :
    vecCanon (A *ᵥ v) j = matCanon A j *ᵥ vecCanon v j := by
  funext r
  change (RefinedRing.canonRingHom j) (∑ t : β, A r t * v t) =
    ∑ t : β, (A r t).canon j * (v t).canon j
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact map_mul (RefinedRing.canonRingHom j) _ _

/-- Ring isomorphism `M_α(R_n(I)) ≃+* (Fin (n + 1) → M_α(R))`. -/
def matCanonRingEquiv [Fintype α] [DecidableEq α] :
    Matrix α α (RefinedRing R n) ≃+* (Fin (n + 1) → Matrix α α R) where
  toFun := matCanon
  invFun := matOfCanon
  left_inv := matOfCanon_matCanon
  right_inv := matCanon_matOfCanon
  map_mul' A B := by funext j; exact matCanon_mul A B j
  map_add' A B := by funext j; exact matCanon_add A B j

/-- Abobala's Definition 54 & Theorem 55(b): the canonical components of `det X`
are the determinants of the canonical component matrices `M_j(X)`. -/
theorem canon_det [Fintype α] [DecidableEq α] (A : Matrix α α (RefinedRing R n))
    (j : Fin (n + 1)) :
    A.det.canon j = (matCanon A j).det := by
  change (RefinedRing.canonRingHom j) A.det = (matCanon A j).det
  rw [Matrix.det_apply, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
  rfl

theorem det_eq_ofCanon [Fintype α] [DecidableEq α] (A : Matrix α α (RefinedRing R n)) :
    A.det = RefinedRing.ofCanon (fun j => (matCanon A j).det) := by
  apply RefinedRing.canon_injective
  funext j
  rw [canon_det, congrFun (RefinedRing.canon_ofCanon _) j]

/-- Corrected Theorem 55(a): over any field `F`, `X ∈ M_α(F_n(I))` is invertible
iff `X.det` is a UNIT in `F_n(I)` iff EVERY canonical determinant `(matCanon X j).det ≠ 0`. -/
theorem matrix_isUnit_iff_forall_det_ne_zero {F : Type*} [Field F] [Fintype α] [DecidableEq α]
    (A : Matrix α α (RefinedRing F n)) :
    IsUnit A ↔ ∀ j : Fin (n + 1), (matCanon A j).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, RefinedRing.isUnit_iff_forall_canon_ne_zero]
  simp only [canon_det]

theorem matrix_isUnit_iff_forall_isUnit [Fintype α] [DecidableEq α]
    (A : Matrix α α (RefinedRing R n)) :
    IsUnit A ↔ ∀ j : Fin (n + 1), IsUnit (matCanon A j) := by
  constructor
  · rintro ⟨u, rfl⟩ j
    refine ⟨⟨matCanon u.val j, matCanon u.inv j, ?_, ?_⟩, rfl⟩
    · rw [← matCanon_mul, u.val_inv, matCanon_one]
    · rw [← matCanon_mul, u.inv_val, matCanon_one]
  · intro h
    choose u hu using h
    refine ⟨⟨A, matOfCanon (fun j => (u j).inv), ?_, ?_⟩, rfl⟩
    · apply matCanon_injective; funext j
      rw [matCanon_mul, congrFun (matCanon_matOfCanon _) j, ← hu j, Units.val_inv, matCanon_one]
    · apply matCanon_injective; funext j
      rw [matCanon_mul, congrFun (matCanon_matOfCanon _) j, ← hu j, Units.inv_val, matCanon_one]

/-- **Refutation of Abobala (2021) Theorem 55(a):**
Theorem 55(a) asserts that a square `n`-refined neutrosophic matrix `X` is
invertible iff `det X ≠ 0`. For EVERY `n ≥ 1`, every `m ≥ 1`, and every field `F`,
the matrix `X = I_1 · U_m` has `det X = I_1 ≠ 0` yet `X` is NOT invertible
(because `M_0(X) = 0` has determinant `0`, so `det X = I_1` is a nonzero zero-divisor). -/
theorem refutation_theorem55a {F : Type*} [Field F] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ X : Matrix (Fin m) (Fin m) (RefinedRing F n),
      X.det ≠ 0 ∧ ¬ IsUnit X := by
  let I1 : RefinedRing F n := RefinedRing.ind ⟨0, by omega⟩
  refine ⟨I1 • (1 : Matrix (Fin m) (Fin m) (RefinedRing F n)), ?_, ?_⟩
  · intro hdet
    have h1 : (I1 • (1 : Matrix (Fin m) (Fin m) (RefinedRing F n))).det.canon ⟨1, by omega⟩ = 0 := by
      rw [hdet, RefinedRing.canon_zero_elem]
    rw [canon_det, matCanon_smul, matCanon_one] at h1
    have hc1 : I1.canon ⟨1, by omega⟩ = 1 := by
      simp [I1, RefinedRing.canon_ind, Fin.ext_iff]
    rw [hc1, one_smul, Matrix.det_one] at h1
    exact one_ne_zero h1
  · rw [matrix_isUnit_iff_forall_det_ne_zero]
    push_neg
    refine ⟨0, ?_⟩
    rw [matCanon_smul, matCanon_one]
    have hc0 : I1.canon 0 = 0 := by
      simp [I1, RefinedRing.canon_ind]
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    rw [hc0, zero_smul, Matrix.det_zero]

end MatrixIso

/-! ## Section 3: Open Questions 1 & 2 — Full Refined and `n`-Refined AH-Linear Transformations -/

/-- The `n`-refined neutrosophic module `V_n(I) = {v_0 + v_1 I_1 + ... + v_n I_n}` over `R_n(I)`. -/
@[ext]
structure RefinedMod (V : Type*) (n : ℕ) where
  coeff : Fin (n + 1) → V

namespace RefinedMod

variable {R V W : Type*} {n : ℕ}

/-- Canonical sequence `X_0 = v_0`, `X_j = v_0 + ∑_{k=j}^n v_k` (`1 ≤ j ≤ n`) on `V_n(I)`. -/
def modCanon [AddCommMonoid V] (x : RefinedMod V n) (j : Fin (n + 1)) : V :=
  ∑ k ∈ canonSet j, x.coeff k

lemma modCanon_zero [AddCommMonoid V] (x : RefinedMod V n) :
    x.modCanon 0 = x.coeff 0 := by
  simp [modCanon, canonSet]

lemma modCanon_eq_abobala [AddCommMonoid V] (x : RefinedMod V n) {j : Fin (n + 1)} (hj : j ≠ 0) :
    x.modCanon j = x.coeff 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k), x.coeff k := by
  have hnot : (0 : Fin (n + 1)) ∉ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hle
    exact hj (le_antisymm hle (Fin.zero_le j))
  have hset : canonSet j = insert 0 (Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k)) := by
    ext k
    simp [mem_canonSet_iff, hj]
  rw [modCanon, hset, Finset.sum_insert hnot]

/-- Telescoping inverse `modOfCanon : (Fin (n + 1) → V) → RefinedMod V n`. -/
def modOfCanon [AddCommGroup V] (y : Fin (n + 1) → V) : RefinedMod V n :=
  ⟨fun j =>
    if _h0 : j.val = 0 then y 0
    else if hlt : j.val + 1 < n + 1 then y j - y ⟨j.val + 1, hlt⟩
    else y j - y 0⟩

lemma modOfCanon_coeff_zero [AddCommGroup V] (y : Fin (n + 1) → V) :
    (modOfCanon y).coeff 0 = y 0 := by
  simp [modOfCanon]

private lemma sum_filter_ge_modOfCanon [AddCommGroup V] (y : Fin (n + 1) → V) :
    ∀ d : ℕ, ∀ j : Fin (n + 1), j ≠ 0 → n - j.val = d →
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k), (modOfCanon y).coeff k = y j - y 0
  | 0, j, hj, hd => by
    have hjn : j.val = n := by have := j.isLt; omega
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hle
        exact Fin.ext (by have := k.isLt; have : j.val ≤ k.val := hle; omega)
      · intro h; subst h; exact le_rfl
    rw [hfilt, Finset.sum_singleton]
    have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hlt : ¬ (j.val + 1 < n + 1) := by omega
    simp only [modOfCanon, h0, hlt, ↓reduceDIte]
  | d + 1, j, hj, hd => by
    have hlt : j.val + 1 < n + 1 := by omega
    let j' : Fin (n + 1) := ⟨j.val + 1, hlt⟩
    have hj'_ne : j' ≠ 0 := fun h => by
      have : j'.val = 0 := congrArg Fin.val h
      simp [j'] at this
    have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) =
        insert j (Finset.univ.filter (fun k : Fin (n + 1) => j' ≤ k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, j']
      omega
    have hnot : j ∉ Finset.univ.filter (fun k : Fin (n + 1) => j' ≤ k) := by
      simp [Fin.le_def, j']
    rw [hfilt, Finset.sum_insert hnot]
    have ih := sum_filter_ge_modOfCanon y d j' hj'_ne (by simp [j']; omega)
    rw [ih]
    have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [modOfCanon, h0, hlt, ↓reduceDIte, j']
    abel

lemma modCanon_modOfCanon [AddCommGroup V] (y : Fin (n + 1) → V) :
    (modOfCanon y).modCanon = y := by
  funext j
  by_cases hj : j = 0
  · subst hj
    rw [modCanon_zero, modOfCanon_coeff_zero]
  · rw [modCanon_eq_abobala _ hj, modOfCanon_coeff_zero,
      sum_filter_ge_modOfCanon y (n - j.val) j hj rfl]
    abel

lemma modOfCanon_modCanon [AddCommGroup V] (x : RefinedMod V n) :
    modOfCanon x.modCanon = x := by
  ext j
  by_cases hj : j = 0
  · subst hj
    rw [modOfCanon_coeff_zero, modCanon_zero]
  · have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    by_cases hlt : j.val + 1 < n + 1
    · let j' : Fin (n + 1) := ⟨j.val + 1, hlt⟩
      have hj'_ne : j' ≠ 0 := fun h => by
        have : j'.val = 0 := congrArg Fin.val h
        simp [j'] at this
      simp only [modOfCanon, h0, hlt, ↓reduceDIte]
      change x.modCanon j - x.modCanon j' = x.coeff j
      rw [modCanon_eq_abobala x hj, modCanon_eq_abobala x hj'_ne]
      have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) =
          insert j (Finset.univ.filter (fun k : Fin (n + 1) => j' ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff, j']
        omega
      have hnot : j ∉ Finset.univ.filter (fun k : Fin (n + 1) => j' ≤ k) := by
        simp [Fin.le_def, j']
      rw [hfilt, Finset.sum_insert hnot]
      abel
    · simp only [modOfCanon, h0, hlt, ↓reduceDIte]
      rw [modCanon_eq_abobala x hj, modCanon_zero]
      have hjn : j.val = n := by have := j.isLt; omega
      have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hle
          exact Fin.ext (by have := k.isLt; have : j.val ≤ k.val := hle; omega)
        · intro h; subst h; exact le_rfl
      rw [hfilt, Finset.sum_singleton]
      abel

lemma modCanon_injective [AddCommGroup V] : Function.Injective (modCanon (V := V) (n := n)) :=
  Function.LeftInverse.injective modOfCanon_modCanon

instance [Zero V] : Zero (RefinedMod V n) := ⟨⟨fun _ => 0⟩⟩
instance [Add V] : Add (RefinedMod V n) := ⟨fun x y => ⟨fun k => x.coeff k + y.coeff k⟩⟩
instance [Neg V] : Neg (RefinedMod V n) := ⟨fun x => ⟨fun k => -x.coeff k⟩⟩
instance [Sub V] : Sub (RefinedMod V n) := ⟨fun x y => ⟨fun k => x.coeff k - y.coeff k⟩⟩

instance [AddCommGroup V] : AddCommGroup (RefinedMod V n) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  add_comm a b := by ext k; exact add_comm _ _
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _

@[simp] lemma modCanon_zero_elem [AddCommMonoid V] (j : Fin (n + 1)) :
    (0 : RefinedMod V n).modCanon j = 0 := by
  change ∑ _k ∈ canonSet j, (0 : V) = 0
  simp

@[simp] lemma modCanon_add [AddCommMonoid V] (x y : RefinedMod V n) (j : Fin (n + 1)) :
    (x + y).modCanon j = x.modCanon j + y.modCanon j := by
  change ∑ k ∈ canonSet j, (x.coeff k + y.coeff k) = _
  rw [Finset.sum_add_distrib]
  rfl

/-- Direct `R_n(I)`-module scalar multiplication on `V_n(I)` from `I_i * I_j = I_{min(i, j)}`. -/
instance [AddCommMonoid V] [SMul R V] : SMul (RefinedRing R n) (RefinedMod V n) :=
  ⟨fun a x => ⟨fun k =>
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if indMul i j = k then a.coeff i • x.coeff j else 0⟩⟩

@[simp] lemma modCanon_smul [CommRing R] [AddCommGroup V] [Module R V]
    (a : RefinedRing R n) (x : RefinedMod V n) (j : Fin (n + 1)) :
    (a • x).modCanon j = a.canon j • x.modCanon j := by
  unfold modCanon RefinedRing.canon
  change ∑ k ∈ canonSet j, ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
      (if indMul p q = k then a.coeff p • x.coeff q else 0) =
    (∑ p ∈ canonSet j, a.coeff p) • (∑ q ∈ canonSet j, x.coeff q)
  rw [Finset.sum_comm]
  have h1 : ∀ p : Fin (n + 1),
      ∑ k ∈ canonSet j, ∑ q : Fin (n + 1),
        (if indMul p q = k then a.coeff p • x.coeff q else 0) =
      ∑ q : Fin (n + 1),
        if indMul p q ∈ canonSet j then a.coeff p • x.coeff q else 0 := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp
  simp_rw [h1, indMul_mem_canonSet_iff]
  have hsplit : ∀ p : Fin (n + 1),
      (∑ q : Fin (n + 1), if p ∈ canonSet j ∧ q ∈ canonSet j then a.coeff p • x.coeff q else 0) =
      if p ∈ canonSet j then a.coeff p • ∑ q ∈ canonSet j, x.coeff q else 0 := by
    intro p
    by_cases hp : p ∈ canonSet j
    · simp only [hp, true_and, ↓reduceIte, Finset.smul_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext q; simp) (fun _ _ => rfl)
    · simp [hp]
  simp_rw [hsplit]
  rw [← Finset.sum_filter, Finset.sum_smul]
  refine Finset.sum_congr (by ext p; simp) (fun _ _ => rfl)

instance [CommRing R] [AddCommGroup V] [Module R V] :
    Module (RefinedRing R n) (RefinedMod V n) where
  one_smul x := modCanon_injective <| by funext j; simp
  mul_smul a b x := modCanon_injective <| by funext j; simp [mul_smul]
  smul_zero a := modCanon_injective <| by funext j; simp
  smul_add a x y := modCanon_injective <| by funext j; simp [smul_add]
  add_smul a b x := modCanon_injective <| by funext j; simp [add_smul]
  zero_smul x := modCanon_injective <| by funext j; simp

/-- Embedding `embedAt j v = modOfCanon (Pi.single j v)` into the `j`-th canonical summand. -/
def embedAt [AddCommGroup V] (j : Fin (n + 1)) (v : V) : RefinedMod V n :=
  modOfCanon (Pi.single j v)

@[simp] lemma modCanon_embedAt [AddCommGroup V] (i j : Fin (n + 1)) (v : V) :
    (embedAt (n := n) i v).modCanon j = if j = i then v else 0 := by
  have h := congrFun (modCanon_modOfCanon (Pi.single i v)) j
  simpa [embedAt, Pi.single_apply] using h

lemma idem_smul_eq_embedAt [CommRing R] [AddCommGroup V] [Module R V]
    (j : Fin (n + 1)) (x : RefinedMod V n) :
    RefinedRing.idem (R := R) j • x = embedAt j (x.modCanon j) := by
  apply modCanon_injective
  funext k
  rw [modCanon_smul, RefinedRing.canon_idem, modCanon_embedAt]
  split_ifs with h
  · subst h; simp
  · simp

lemma idem_smul_embedAt [CommRing R] [AddCommGroup V] [Module R V]
    (j : Fin (n + 1)) (v : V) :
    RefinedRing.idem (R := R) j • embedAt j v = embedAt j v := by
  apply modCanon_injective
  funext k
  rw [modCanon_smul, RefinedRing.canon_idem, modCanon_embedAt]
  split_ifs <;> simp

/-- **Definition (Resolution of Open Questions 1 & 2):**
Given `(n + 1)` classical `R`-linear maps `g_0, g_1, ..., g_n : V →ₗ[R] W`,
the **full `n`-refined AH-linear transformation**
`f = g_0 + g_1 I_1 + ... + g_n I_n : V_n(I) →ₗ[R_n(I)] W_n(I)`
acts on canonical components via `G_0 = g_0` and `G_j = g_0 + ∑_{k=j}^n g_k` (`1 ≤ j ≤ n`). -/
def fullAHLinear [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (g : Fin (n + 1) → (V →ₗ[R] W)) :
    RefinedMod V n →ₗ[RefinedRing R n] RefinedMod W n where
  toFun x := modOfCanon (fun j => (∑ k ∈ canonSet j, g k) (x.modCanon j))
  map_add' x y := modCanon_injective <| by
    funext j
    simp [congrFun (modCanon_modOfCanon _) j, map_add]
  map_smul' a x := modCanon_injective <| by
    funext j
    simp [congrFun (modCanon_modOfCanon _) j, map_smul]

@[simp] lemma modCanon_fullAHLinear [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (g : Fin (n + 1) → (V →ₗ[R] W)) (x : RefinedMod V n) (j : Fin (n + 1)) :
    (fullAHLinear g x).modCanon j = (∑ k ∈ canonSet j, g k) (x.modCanon j) :=
  congrFun (modCanon_modOfCanon _) j

/-- Sanity check (`n = 1`): recovers Abobala (2021) Theorem 21 verbatim:
`f(x_0 + x_1 I) = g_0(x_0) + [(g_0 + g_1)(x_0 + x_1) - g_0(x_0)] I`. -/
theorem fullAHLinear_n1_formula [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (g : Fin 2 → (V →ₗ[R] W)) (x : RefinedMod V 1) :
    (fullAHLinear g x).coeff 0 = g 0 (x.coeff 0) ∧
    (fullAHLinear g x).coeff 1 = (g 0 + g 1) (x.coeff 0 + x.coeff 1) - g 0 (x.coeff 0) := by
  constructor
  · change (modOfCanon (fun j => (∑ k ∈ canonSet j, g k) (x.modCanon j))).coeff 0 = _
    simp [modOfCanon, modCanon, canonSet]
  · change (modOfCanon (fun j => (∑ k ∈ canonSet j, g k) (x.modCanon j))).coeff 1 = _
    have h0 : (1 : Fin 2).val ≠ 0 := by decide
    have hlt : ¬ ((1 : Fin 2).val + 1 < 1 + 1) := by decide
    simp only [modOfCanon, h0, hlt, ↓reduceDIte]
    have hs0 : canonSet (0 : Fin 2) = {0} := rfl
    have hs1 : canonSet (1 : Fin 2) = {0, 1} := by decide
    simp [modCanon, hs0, hs1]

/-- **Open Question 1 Explicit Formula (`n = 2`, Refined Neutrosophic AH-Linear Transformations):**
For three classical linear maps `g_0, g_1, g_2 : V →ₗ[R] W` and `x = x_0 + x_1 I_1 + x_2 I_2`:
- `coeff 0`: `g_0(x_0)`
- `coeff 1`: `(g_0 + g_1 + g_2)(x_0 + x_1 + x_2) - (g_0 + g_2)(x_0 + x_2)`
- `coeff 2`: `(g_0 + g_2)(x_0 + x_2) - g_0(x_0)`. -/
theorem fullAHLinear_n2_formula [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (g : Fin 3 → (V →ₗ[R] W)) (x : RefinedMod V 2) :
    (fullAHLinear g x).coeff 0 = g 0 (x.coeff 0) ∧
    (fullAHLinear g x).coeff 1 =
      (g 0 + g 1 + g 2) (x.coeff 0 + x.coeff 1 + x.coeff 2) -
      (g 0 + g 2) (x.coeff 0 + x.coeff 2) ∧
    (fullAHLinear g x).coeff 2 =
      (g 0 + g 2) (x.coeff 0 + x.coeff 2) - g 0 (x.coeff 0) := by
  have hs0 : canonSet (0 : Fin 3) = {0} := rfl
  have hs1 : canonSet (1 : Fin 3) = {0, 1, 2} := by decide
  have hs2 : canonSet (2 : Fin 3) = {0, 2} := by decide
  refine ⟨?_, ?_, ?_⟩
  · change (modOfCanon (fun j => (∑ k ∈ canonSet j, g k) (x.modCanon j))).coeff 0 = _
    simp [modOfCanon, modCanon, hs0]
  · change (modOfCanon (fun j => (∑ k ∈ canonSet j, g k) (x.modCanon j))).coeff 1 = _
    have h0 : (1 : Fin 3).val ≠ 0 := by decide
    have hlt : (1 : Fin 3).val + 1 < 2 + 1 := by decide
    simp only [modOfCanon, h0, hlt, ↓reduceDIte]
    have h12 : (⟨(1 : Fin 3).val + 1, hlt⟩ : Fin 3) = 2 := rfl
    rw [h12]
    simp [modCanon, hs1, hs2, add_assoc]
  · change (modOfCanon (fun j => (∑ k ∈ canonSet j, g k) (x.modCanon j))).coeff 2 = _
    have h0 : (2 : Fin 3).val ≠ 0 := by decide
    have hlt : ¬ ((2 : Fin 3).val + 1 < 2 + 1) := by decide
    simp only [modOfCanon, h0, hlt, ↓reduceDIte]
    simp [modCanon, hs0, hs2]

/-- Telescoping recovery of `(g_0, ..., g_n)` from canonical linear maps `(G_0, ..., G_n)`. -/
def ofCanonLinear [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (G : Fin (n + 1) → (V →ₗ[R] W)) : Fin (n + 1) → (V →ₗ[R] W) :=
  fun j =>
    if _h0 : j.val = 0 then G 0
    else if hlt : j.val + 1 < n + 1 then G j - G ⟨j.val + 1, hlt⟩
    else G j - G 0

lemma sum_canonSet_ofCanonLinear [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (G : Fin (n + 1) → (V →ₗ[R] W)) (j : Fin (n + 1)) :
    ∑ k ∈ canonSet j, ofCanonLinear G k = G j := by
  ext v
  simp only [LinearMap.sum_apply]
  have hv := congrFun (modCanon_modOfCanon (V := W) (fun i => G i v)) j
  have heq : ∀ k : Fin (n + 1), (ofCanonLinear G k) v = (modOfCanon (fun i => G i v)).coeff k := by
    intro k
    by_cases h0 : k.val = 0
    · simp only [ofCanonLinear, modOfCanon, h0, ↓reduceDIte]
    · by_cases hlt : k.val + 1 < n + 1
      · simp only [ofCanonLinear, modOfCanon, h0, hlt, ↓reduceDIte, LinearMap.sub_apply]
      · simp only [ofCanonLinear, modOfCanon, h0, hlt, ↓reduceDIte, LinearMap.sub_apply]
  simp_rw [heq]
  exact hv

lemma ofCanonLinear_sum_canonSet [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (g : Fin (n + 1) → (V →ₗ[R] W)) :
    ofCanonLinear (fun j => ∑ k ∈ canonSet j, g k) = g := by
  funext j
  ext v
  have hv := congrArg (fun x => x.coeff j) (modOfCanon_modCanon (V := W) ⟨fun k => g k v⟩)
  have heq : (ofCanonLinear (fun i => ∑ k ∈ canonSet i, g k) j) v =
      (modOfCanon (RefinedMod.mk (fun k => g k v)).modCanon).coeff j := by
    by_cases h0 : j.val = 0
    · simp only [ofCanonLinear, modOfCanon, modCanon, h0, ↓reduceDIte, LinearMap.sum_apply]
    · by_cases hlt : j.val + 1 < n + 1
      · simp only [ofCanonLinear, modOfCanon, modCanon, h0, hlt, ↓reduceDIte, LinearMap.sub_apply,
          LinearMap.sum_apply]
      · simp only [ofCanonLinear, modOfCanon, modCanon, h0, hlt, ↓reduceDIte, LinearMap.sub_apply,
          LinearMap.sum_apply]
  rw [heq]
  exact hv

/-- Extract the canonical linear maps `G_j : V →ₗ[R] W` from ANY `R_n(I)`-linear map
`T : V_n(I) →ₗ[R_n(I)] W_n(I)` using the orthogonal idempotents `idem j` (no basis required!). -/
def extractCanonLinear [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (T : RefinedMod V n →ₗ[RefinedRing R n] RefinedMod W n)
    (j : Fin (n + 1)) : V →ₗ[R] W where
  toFun v := (T (embedAt j v)).modCanon j
  map_add' u v := by
    have hadd : embedAt (n := n) j (u + v) = embedAt j u + embedAt j v := by
      apply modCanon_injective; funext k; simp [modCanon_embedAt]; split_ifs <;> simp
    rw [hadd, map_add, modCanon_add]
  map_smul' r v := by
    have hsmul : embedAt (n := n) j (r • v) =
        (RefinedRing.scalarHom (n := n) r) • embedAt (n := n) j v := by
      apply modCanon_injective; funext k; simp [modCanon_embedAt]
    rw [hsmul, map_smul, modCanon_smul, RefinedRing.canon_scalarHom]
    rfl

/-- **Master Theorem for Open Questions 1 & 2 (Universality & Uniqueness, Generalizing Theorem 29):**
For EVERY `n : ℕ` (in particular `n = 2` for refined matrices and arbitrary `n ≥ 1` for `n`-refined
matrices) and EVERY pair of `R`-modules `V, W` (finite- or infinite-dimensional), EVERY
`R_n(I)`-linear transformation `T : V_n(I) →ₗ[R_n(I)] W_n(I)` is UNIQUELY a full `n`-refined
AH-linear transformation `T = fullAHLinear g`. -/
def fullAHLinearEquiv [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] :
    (Fin (n + 1) → (V →ₗ[R] W)) ≃ (RefinedMod V n →ₗ[RefinedRing R n] RefinedMod W n) where
  toFun := fullAHLinear
  invFun T := ofCanonLinear (extractCanonLinear T)
  left_inv g := by
    have h : extractCanonLinear (fullAHLinear g) = fun j => ∑ k ∈ canonSet j, g k := by
      funext j
      ext v
      simp [extractCanonLinear, modCanon_fullAHLinear, modCanon_embedAt]
    change ofCanonLinear (extractCanonLinear (fullAHLinear g)) = g
    rw [h, ofCanonLinear_sum_canonSet]
  right_inv T := by
    refine LinearMap.ext fun x => ?_
    apply modCanon_injective
    funext j
    rw [modCanon_fullAHLinear, sum_canonSet_ofCanonLinear]
    change (T (embedAt j (x.modCanon j))).modCanon j = (T x).modCanon j
    rw [← idem_smul_eq_embedAt (R := R), map_smul, modCanon_smul, RefinedRing.canon_idem]
    simp

theorem every_linearMap_is_unique_fullAHLinear [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (T : RefinedMod V n →ₗ[RefinedRing R n] RefinedMod W n) :
    ∃! g : Fin (n + 1) → (V →ₗ[R] W), T = fullAHLinear g := by
  refine ⟨fullAHLinearEquiv.symm T, (fullAHLinearEquiv.apply_symm_apply T).symm, ?_⟩
  intro g hg
  exact fullAHLinearEquiv.injective (hg.symm.trans (fullAHLinearEquiv.apply_symm_apply T).symm)

/-- Identification between `n`-refined coordinate vectors `(Fin p → R_n(I))` and
`RefinedMod (Fin p → R) n`. -/
def vecToRefinedMod {p : ℕ} : (Fin p → RefinedRing R n) ≃ RefinedMod (Fin p → R) n where
  toFun v := ⟨fun k i => (v i).coeff k⟩
  invFun x := fun i => ⟨fun k => x.coeff k i⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma modCanon_vecToRefinedMod [CommRing R] {p : ℕ}
    (v : Fin p → RefinedRing R n) (j : Fin (n + 1)) :
    (vecToRefinedMod v).modCanon j = vecCanon v j := by
  funext i
  change (∑ k ∈ canonSet j, (fun i' => (v i').coeff k)) i = ∑ k ∈ canonSet j, (v i).coeff k
  rw [Finset.sum_apply]

/-- **Matrix Representation Bijection (Open Questions 1 & 2, Generalizing Theorems 24 & 26):**
An `n`-refined `q × p` matrix `M = A_0 + A_1 I_1 + ... + A_n I_n` represents the full
`n`-refined AH-linear transformation `fullAHLinear g` (i.e. `M *ᵥ v = fullAHLinear g v` for all
`v ∈ (R_n(I))^p`) IF AND ONLY IF for every `k ∈ {0, ..., n}`, the `k`-th coefficient matrix
`matCoeff M k` is the classical matrix `LinearMap.toMatrix' (g k)`. -/
theorem matrix_represents_fullAHLinear_iff [CommRing R] {p q : ℕ}
    (M : Matrix (Fin q) (Fin p) (RefinedRing R n))
    (g : Fin (n + 1) → ((Fin p → R) →ₗ[R] (Fin q → R))) :
    (∀ v : Fin p → RefinedRing R n,
      vecToRefinedMod (M *ᵥ v) = fullAHLinear g (vecToRefinedMod v)) ↔
    ∀ k : Fin (n + 1), matCoeff M k = LinearMap.toMatrix' (g k) := by
  have hstep1 :
      (∀ v : Fin p → RefinedRing R n,
        vecToRefinedMod (M *ᵥ v) = fullAHLinear g (vecToRefinedMod v)) ↔
      ∀ j : Fin (n + 1), matCanon M j = LinearMap.toMatrix' (∑ k ∈ canonSet j, g k) := by
    constructor
    · intro h j
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun u => ?_
      have hv := congrArg (fun x => x.modCanon j) (h (vecOfCanon (fun _ => u)))
      rw [modCanon_vecToRefinedMod, vecCanon_mulVec, modCanon_fullAHLinear,
        modCanon_vecToRefinedMod, congrFun (vecCanon_vecOfCanon _) j] at hv
      rw [Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      exact hv
    · intro h v
      apply modCanon_injective
      funext j
      rw [modCanon_vecToRefinedMod, vecCanon_mulVec, modCanon_fullAHLinear,
        modCanon_vecToRefinedMod, h j]
      exact LinearMap.toMatrix'_mulVec (∑ k ∈ canonSet j, g k) (vecCanon v j)
  rw [hstep1]
  constructor
  · intro h k
    have hEntry : ∀ r c, (matCoeff M k) r c = (LinearMap.toMatrix' (g k)) r c := by
      intro r c
      have heq : (matOfCanon (fun j => LinearMap.toMatrix' (∑ t ∈ canonSet j, g t)) r c).coeff k =
          (LinearMap.toMatrix' (g k)) r c := by
        have hlin : (ofCanonLinear (fun j => ∑ t ∈ canonSet j, g t) k) = g k :=
          congrFun (ofCanonLinear_sum_canonSet g) k
        have hm : LinearMap.toMatrix' (ofCanonLinear (fun j => ∑ t ∈ canonSet j, g t) k) r c =
            (LinearMap.toMatrix' (g k)) r c := by rw [hlin]
        rw [← hm]
        by_cases h0 : k.val = 0
        · simp only [matOfCanon, RefinedRing.ofCanon, ofCanonLinear, h0, ↓reduceDIte]
        · by_cases hlt : k.val + 1 < n + 1
          · simp only [matOfCanon, RefinedRing.ofCanon, ofCanonLinear, h0, hlt, ↓reduceDIte,
              map_sub, Matrix.sub_apply]
          · simp only [matOfCanon, RefinedRing.ofCanon, ofCanonLinear, h0, hlt, ↓reduceDIte,
              map_sub, Matrix.sub_apply]
      have hM : M = matOfCanon (fun j => LinearMap.toMatrix' (∑ t ∈ canonSet j, g t)) := by
        apply matCanon_injective
        funext j
        rw [h j, congrFun (matCanon_matOfCanon _) j]
      rw [← heq]
      change (M r c).coeff k = _
      rw [hM]
    ext r c
    exact hEntry r c
  · intro h j
    ext r c
    change (∑ k ∈ canonSet j, (M r c).coeff k) =
      (LinearMap.toMatrix' (∑ k ∈ canonSet j, g k)) r c
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrFun (congrFun (h k) r) c

/-- Composition of full `n`-refined AH-linear transformations matches canonical composition
(hence `n`-refined matrix multiplication). -/
theorem fullAHLinear_comp [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {U : Type*} [AddCommGroup U] [Module R U]
    (g : Fin (n + 1) → (W →ₗ[R] U)) (h : Fin (n + 1) → (V →ₗ[R] W)) :
    (fullAHLinear g).comp (fullAHLinear h) =
      fullAHLinear (ofCanonLinear fun j => (∑ k ∈ canonSet j, g k).comp (∑ k ∈ canonSet j, h k)) := by
  refine LinearMap.ext fun x => ?_
  apply modCanon_injective
  funext j
  rw [LinearMap.comp_apply, modCanon_fullAHLinear, modCanon_fullAHLinear,
    modCanon_fullAHLinear, sum_canonSet_ofCanonLinear, LinearMap.comp_apply]

/-- **Refutation of Abobala (2021) Theorem 27 & Example 28:**
Abobala claims that for `V = ℝ²` with basis `{(1,0), (0,1)}`, the 4-element set
`{l₁₁ = (1,0), l₂₂ = (0,1), l₁₂ = (1,0) + (-1,1)I, l₂₁ = (0,1) + (1,-1)I}` is a
basis of `ℝ²(I)` over `ℝ(I)`. In fact these four vectors are linearly dependent
(even with scalar coefficients `1, 1, -1, -1`): `l₁₁ + l₂₂ - l₁₂ - l₂₁ = 0`. -/
theorem refutation_theorem27_example28 :
    let v1 : Fin 2 → ℚ := ![1, 0]
    let v2 : Fin 2 → ℚ := ![0, 1]
    let l11 : RefinedMod (Fin 2 → ℚ) 1 := ⟨![v1, 0]⟩
    let l22 : RefinedMod (Fin 2 → ℚ) 1 := ⟨![v2, 0]⟩
    let l12 : RefinedMod (Fin 2 → ℚ) 1 := ⟨![v1, v2 - v1]⟩
    let l21 : RefinedMod (Fin 2 → ℚ) 1 := ⟨![v2, v1 - v2]⟩
    l11 + l22 - l12 - l21 = 0 := by
  intro v1 v2 l11 l22 l12 l21
  refine RefinedMod.ext (funext fun k => funext fun i => ?_)
  change l11.coeff k i + l22.coeff k i - l12.coeff k i - l21.coeff k i = 0
  fin_cases k <;> fin_cases i <;> simp [l11, l22, l12, l21, v1, v2] <;> norm_num

section RefinedBasis
open Classical

/-- **Corrected Basis Theorem (replacing Theorem 27 for ALL `n : ℕ`):**
For any finite basis `B : Module.Basis ι R V`, the embedded vectors `v_i + 0·I_1 + ... + 0·I_n`
form a genuine free `R_n(I)`-basis of `V_n(I)` of rank `|ι|` (NOT `|ι|²` or `|ι|^{n+1}`). -/
noncomputable def refinedBasis [CommRing R] [AddCommGroup V] [Module R V] {ι : Type*}
    (B : Module.Basis ι R V) : Module.Basis ι (RefinedRing R n) (RefinedMod V n) :=
  Module.Basis.ofRepr
    { toFun := fun x =>
        { toFun := fun i => RefinedRing.ofCanon (fun j => B.repr (x.modCanon j) i)
          support := (Finset.univ.biUnion fun j : Fin (n + 1) => (B.repr (x.modCanon j)).support).filter
            (fun i => RefinedRing.ofCanon (fun j => B.repr (x.modCanon j) i) ≠ 0)
          mem_support_toFun := fun i => by
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finsupp.mem_support_iff, and_iff_right_iff_imp]
            intro hne
            by_contra hall
            push_neg at hall
            apply hne
            apply RefinedRing.canon_injective
            funext j
            rw [congrFun (RefinedRing.canon_ofCanon _) j, hall j, RefinedRing.canon_zero_elem] }
      invFun := fun f =>
        modOfCanon (fun j => B.repr.symm (f.mapRange (fun a => a.canon j) (RefinedRing.canon_zero_elem j)))
      left_inv := fun x => by
        apply modCanon_injective
        funext j
        rw [congrFun (modCanon_modOfCanon _) j]
        have hmap : Finsupp.mapRange (fun a : RefinedRing R n => a.canon j)
            (RefinedRing.canon_zero_elem j)
            { toFun := fun i => RefinedRing.ofCanon (fun j' => B.repr (x.modCanon j') i)
              support := (Finset.univ.biUnion fun j' : Fin (n + 1) => (B.repr (x.modCanon j')).support).filter
                (fun i => RefinedRing.ofCanon (fun j' => B.repr (x.modCanon j') i) ≠ 0)
              mem_support_toFun := fun i => by
                simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
                  Finsupp.mem_support_iff, and_iff_right_iff_imp]
                intro hne
                by_contra hall
                push_neg at hall
                apply hne
                apply RefinedRing.canon_injective
                funext j'
                rw [congrFun (RefinedRing.canon_ofCanon _) j', hall j', RefinedRing.canon_zero_elem] } =
            B.repr (x.modCanon j) := by
          ext i
          simp only [Finsupp.mapRange_apply, Finsupp.coe_mk]
          exact congrFun (RefinedRing.canon_ofCanon _) j
        rw [hmap, LinearEquiv.symm_apply_apply]
      right_inv := fun f => by
        refine Finsupp.ext fun i => ?_
        apply RefinedRing.canon_injective
        funext j
        simp only [Finsupp.coe_mk]
        rw [congrFun (RefinedRing.canon_ofCanon _) j,
          congrFun (modCanon_modOfCanon _) j,
          LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
      map_add' := fun x y => by
        refine Finsupp.ext fun i => ?_
        apply RefinedRing.canon_injective
        funext j
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_mk, RefinedRing.canon_add,
          modCanon_add, map_add]
        rw [congrFun (RefinedRing.canon_ofCanon _) j,
          congrFun (RefinedRing.canon_ofCanon _) j,
          congrFun (RefinedRing.canon_ofCanon _) j]
      map_smul' := fun a x => by
        refine Finsupp.ext fun i => ?_
        apply RefinedRing.canon_injective
        funext j
        simp only [RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_mk,
          smul_eq_mul, RefinedRing.canon_mul, modCanon_smul, map_smul]
        rw [congrFun (RefinedRing.canon_ofCanon _) j,
          congrFun (RefinedRing.canon_ofCanon _) j] }

lemma refinedBasis_apply [CommRing R] [AddCommGroup V] [Module R V] {ι : Type*}
    (B : Module.Basis ι R V) (i : ι) :
    refinedBasis (n := n) B i = ⟨fun k => if k = 0 then B i else 0⟩ := by
  apply modCanon_injective
  funext j
  have h1 : (refinedBasis (n := n) B i).modCanon j = B i := by
    change (modOfCanon (fun j' => B.repr.symm
      ((Finsupp.single i (1 : RefinedRing R n)).mapRange
        (fun a => a.canon j') (RefinedRing.canon_zero_elem j')))).modCanon j = B i
    rw [congrFun (modCanon_modOfCanon _) j]
    have hmap : Finsupp.mapRange (fun a : RefinedRing R n => a.canon j)
        (RefinedRing.canon_zero_elem j) (Finsupp.single i 1) = Finsupp.single i 1 := by
      ext i'
      simp only [Finsupp.mapRange_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [hmap, Module.Basis.repr_symm_single_one]
  rw [h1]
  simp [modCanon, zero_mem_canonSet]

end RefinedBasis

end RefinedMod

/-! ## Section 4: Open Question 3 — Exact Eigenvalue & Eigenvector Algorithm -/

section EigenAlgorithm

variable {F : Type*} [Field F] {n m : ℕ}

/-- A **regular eigenpair** `(Λ, v)` of `X ∈ M_m(F_n(I))`: `X *ᵥ v = Λ • v` with
every canonical component `vecCanon v j ≠ 0` (the non-zero-divisor eigenvectors
needed for diagonalization and matching `det(Λ I - X) = 0`). -/
def IsRegularEigenpair (X : Matrix (Fin m) (Fin m) (RefinedRing F n))
    (lam : RefinedRing F n) (v : Fin m → RefinedRing F n) : Prop :=
  (∀ j : Fin (n + 1), vecCanon v j ≠ 0) ∧ X *ᵥ v = lam • v

/-- A **weak eigenpair** `(Λ, v)` of `X ∈ M_m(F_n(I))`: `X *ᵥ v = Λ • v` with merely `v ≠ 0`. -/
def IsWeakEigenpair (X : Matrix (Fin m) (Fin m) (RefinedRing F n))
    (lam : RefinedRing F n) (v : Fin m → RefinedRing F n) : Prop :=
  v ≠ 0 ∧ X *ᵥ v = lam • v

/-- Characteristic equation `det(Λ I - X) = 0` in `F_n(I)`. -/
def IsCharRoot (X : Matrix (Fin m) (Fin m) (RefinedRing F n))
    (lam : RefinedRing F n) : Prop :=
  (lam • (1 : Matrix (Fin m) (Fin m) (RefinedRing F n)) - X).det = 0

/-- Classical eigenpair over `F`. -/
def IsClassicalEigenpair (M : Matrix (Fin m) (Fin m) F) (μ : F) (v : Fin m → F) : Prop :=
  v ≠ 0 ∧ M *ᵥ v = μ • v

lemma isClassicalEigenpair_exists_iff (M : Matrix (Fin m) (Fin m) F) (μ : F) :
    (∃ v : Fin m → F, IsClassicalEigenpair M μ v) ↔
    (μ • (1 : Matrix (Fin m) (Fin m) F) - M).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, heq⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heq, sub_self]
  · rintro ⟨v, hv, heq⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at heq
    exact heq.symm

/-- **Open Question 3 — Componentwise Regular Eigenpair Equivalence:**
`(Λ, v)` is a regular eigenpair of `X` iff `(c_j(Λ), c_j(v))` is a classical
eigenpair of `M_j(X)` for EVERY `j ∈ {0, ..., n}`. -/
theorem isRegularEigenpair_iff (X : Matrix (Fin m) (Fin m) (RefinedRing F n))
    (lam : RefinedRing F n) (v : Fin m → RefinedRing F n) :
    IsRegularEigenpair X lam v ↔
    ∀ j : Fin (n + 1), IsClassicalEigenpair (matCanon X j) (lam.canon j) (vecCanon v j) := by
  constructor
  · rintro ⟨hne, heq⟩ j
    refine ⟨hne j, ?_⟩
    have h := congrArg (fun u => vecCanon u j) heq
    simpa [vecCanon_mulVec, vecCanon_smul] using h
  · intro h
    refine ⟨fun j => (h j).1, ?_⟩
    apply vecCanon_injective
    funext j
    rw [vecCanon_mulVec, vecCanon_smul]
    exact (h j).2

/-- **Open Question 3 — Master Regular Eigenvalue / Characteristic Equation Theorem:**
For any `X ∈ M_m(F_n(I))` and `Λ ∈ F_n(I)`, the following are equivalent:
1. `Λ` admits a regular eigenvector of `X`;
2. `det(Λ I - X) = 0`;
3. `∀ j, det(c_j(Λ) I - M_j(X)) = 0`;
4. `∀ j, c_j(Λ)` is a classical eigenvalue of `M_j(X)`. -/
theorem exists_regularEigenvector_iff_charRoot
    (X : Matrix (Fin m) (Fin m) (RefinedRing F n)) (lam : RefinedRing F n) :
    (∃ v, IsRegularEigenpair X lam v) ↔ IsCharRoot X lam := by
  have h1 : (∃ v, IsRegularEigenpair X lam v) ↔
      ∀ j : Fin (n + 1), ∃ vj : Fin m → F,
        IsClassicalEigenpair (matCanon X j) (lam.canon j) vj := by
    constructor
    · rintro ⟨v, hv⟩ j
      exact ⟨vecCanon v j, (isRegularEigenpair_iff X lam v).mp hv j⟩
    · intro hall
      choose vj hvj using hall
      refine ⟨vecOfCanon vj, (isRegularEigenpair_iff X lam _).mpr ?_⟩
      intro j
      simpa [congrFun (vecCanon_vecOfCanon vj) j] using hvj j
  rw [h1]
  simp_rw [isClassicalEigenpair_exists_iff]
  unfold IsCharRoot
  constructor
  · intro hall
    apply RefinedRing.canon_injective
    funext j
    rw [canon_det, matCanon_sub, matCanon_smul, matCanon_one, RefinedRing.canon_zero_elem]
    exact hall j
  · intro hdet j
    have h := congrArg (fun a => a.canon j) hdet
    rw [canon_det, matCanon_sub, matCanon_smul, matCanon_one, RefinedRing.canon_zero_elem] at h
    exact h

/-- **Constructive Eigenvalue/Eigenvector Algorithm (Open Question 3):**
Given classical eigenpairs `(μ_j, v_j)` of `M_j(X)` for `j = 0, ..., n`,
`Λ = ofCanon μ` and `v = vecOfCanon v_j` form an exact regular eigenpair of `X`. -/
theorem buildRegularEigenpair (X : Matrix (Fin m) (Fin m) (RefinedRing F n))
    (μ : Fin (n + 1) → F) (vj : Fin (n + 1) → (Fin m → F))
    (h : ∀ j : Fin (n + 1), IsClassicalEigenpair (matCanon X j) (μ j) (vj j)) :
    IsRegularEigenpair X (RefinedRing.ofCanon μ) (vecOfCanon vj) := by
  rw [isRegularEigenpair_iff]
  intro j
  rw [congrFun (RefinedRing.canon_ofCanon μ) j, congrFun (vecCanon_vecOfCanon vj) j]
  exact h j

/-- **Open Question 3 — Weak Eigenvalue Characterization:**
`Λ` admits a nonzero (possibly zero-divisor) eigenvector `v ≠ 0` iff `det(Λ I - X)` is NOT
a unit in `F_n(I)` iff AT LEAST ONE canonical component `c_j(Λ)` is an eigenvalue of `M_j(X)`. -/
theorem exists_weakEigenvector_iff_not_isUnit
    (X : Matrix (Fin m) (Fin m) (RefinedRing F n)) (lam : RefinedRing F n) :
    (∃ v, IsWeakEigenpair X lam v) ↔
    ¬ IsUnit (lam • (1 : Matrix (Fin m) (Fin m) (RefinedRing F n)) - X).det := by
  have h1 : (∃ v, IsWeakEigenpair X lam v) ↔
      ∃ j : Fin (n + 1), ∃ vj : Fin m → F,
        IsClassicalEigenpair (matCanon X j) (lam.canon j) vj := by
    constructor
    · rintro ⟨v, hv_ne, heq⟩
      have hex : ∃ j : Fin (n + 1), vecCanon v j ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hv_ne
        apply vecCanon_injective
        funext j
        rw [hall j, vecCanon_zero]
      rcases hex with ⟨j, hj⟩
      refine ⟨j, vecCanon v j, hj, ?_⟩
      have h := congrArg (fun u => vecCanon u j) heq
      simpa [vecCanon_mulVec, vecCanon_smul] using h
    · rintro ⟨j, vj, hvj_ne, hvj_eq⟩
      let w : Fin (n + 1) → (Fin m → F) := fun k => if k = j then vj else 0
      refine ⟨vecOfCanon w, ?_, ?_⟩
      · intro h0
        have h := congrArg (fun u => vecCanon u j) h0
        rw [congrFun (vecCanon_vecOfCanon w) j, vecCanon_zero] at h
        simp [w] at h
        exact hvj_ne h
      · apply vecCanon_injective
        funext k
        rw [vecCanon_mulVec, vecCanon_smul, congrFun (vecCanon_vecOfCanon w) k]
        by_cases hk : k = j
        · subst hk; simp [w, hvj_eq]
        · simp [w, hk]
  rw [h1]
  simp_rw [isClassicalEigenpair_exists_iff]
  rw [RefinedRing.isUnit_iff_forall_canon_ne_zero]
  push_neg
  simp only [canon_det, matCanon_sub, matCanon_smul, matCanon_one]

/-- **Infinite Weak Spectrum Phenomenon (`n ≥ 1`, infinite field `F`):**
Whenever `M_0(X)` has a classical eigenvalue `μ₀`, EVERY `Λ ∈ F_n(I)` with `Λ.canon 0 = μ₀`
(an infinite set parameterized by `c : F` in component `1`) is a weak eigenvalue of `X`. -/
theorem infinite_weak_eigenvalues [Infinite F] {n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin m) (Fin m) (RefinedRing F n))
    (μ₀ : F) (hμ : ∃ v₀, IsClassicalEigenpair (matCanon X 0) μ₀ v₀) :
    Set.Infinite {lam : RefinedRing F n | ∃ v, IsWeakEigenpair X lam v} := by
  let f : F → RefinedRing F n := fun t =>
    RefinedRing.ofCanon (fun j => if j = 0 then μ₀ else t)
  have hf_inj : Function.Injective f := by
    intro t1 t2 h
    have hc := congrArg (fun a => a.canon ⟨1, by omega⟩) h
    have hne : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
      intro h0; have := congrArg Fin.val h0; simp at this
    simp [f, congrFun (RefinedRing.canon_ofCanon _) _, hne] at hc
    exact hc
  refine Set.infinite_of_injective_forall_mem hf_inj fun t => ?_
  change ∃ v, IsWeakEigenpair X (f t) v
  rw [exists_weakEigenvector_iff_not_isUnit, RefinedRing.isUnit_iff_forall_canon_ne_zero]
  push_neg
  refine ⟨0, ?_⟩
  rw [canon_det, matCanon_sub, matCanon_smul, matCanon_one]
  have hc0 : (f t).canon 0 = μ₀ := by
    simp [f, congrFun (RefinedRing.canon_ofCanon _) _]
  rw [hc0]
  exact (isClassicalEigenpair_exists_iff _ _).mp hμ

/-- **Exact Sharpness of the `m^{n+1}` Regular Spectrum Bound:**
For every `n : ℕ` and `m ≥ 1`, the diagonal matrix `X = diag(0, 1, ..., m - 1)` over `ℚ_n(I)`
has regular spectrum of cardinality EXACTLY `m ^ (n + 1)`. -/
theorem regular_spectrum_card_sharp (n m : ℕ) :
    let X : Matrix (Fin m) (Fin m) (RefinedRing ℚ n) :=
      Matrix.diagonal (fun i : Fin m => RefinedRing.scalarHom (i.val : ℚ))
    let S : Finset (RefinedRing ℚ n) :=
      Finset.univ.image (fun idx : Fin (n + 1) → Fin m =>
        RefinedRing.ofCanon (fun j => ((idx j).val : ℚ)))
    S.card = m ^ (n + 1) ∧ ∀ lam, (∃ v, IsRegularEigenpair X lam v) ↔ lam ∈ S := by
  intro X S
  have hinj : Function.Injective (fun idx : Fin (n + 1) → Fin m =>
      RefinedRing.ofCanon (fun j => ((idx j).val : ℚ))) := by
    intro a b hab
    funext j
    have hc := congrArg (fun z => z.canon j) hab
    rw [congrFun (RefinedRing.canon_ofCanon _) j, congrFun (RefinedRing.canon_ofCanon _) j] at hc
    exact Fin.ext (Nat.cast_injective hc)
  constructor
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  · intro lam
    rw [exists_regularEigenvector_iff_charRoot]
    have hdiag : ∀ j : Fin (n + 1),
        (lam.canon j • (1 : Matrix (Fin m) (Fin m) ℚ) - matCanon X j) =
        Matrix.diagonal (fun i : Fin m => lam.canon j - (i.val : ℚ)) := by
      intro j
      funext r c
      change lam.canon j • (1 : Matrix (Fin m) (Fin m) ℚ) r c - (X r c).canon j =
        Matrix.diagonal (fun i : Fin m => lam.canon j - (i.val : ℚ)) r c
      simp only [X, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases h : r = c
      · simp only [if_pos h, mul_one, RefinedRing.canon_scalarHom]
      · simp only [if_neg h, mul_zero, RefinedRing.canon_zero_elem, sub_zero]
    constructor
    · intro hroot
      have hforall : ∀ j : Fin (n + 1), ∃ i : Fin m, lam.canon j = (i.val : ℚ) := by
        intro j
        have h0 := congrArg (fun a => a.canon j) hroot
        rw [canon_det, matCanon_sub, matCanon_smul, matCanon_one, hdiag j,
          Matrix.det_diagonal, RefinedRing.canon_zero_elem, Finset.prod_eq_zero_iff] at h0
        rcases h0 with ⟨i, _, hi⟩
        exact ⟨i, sub_eq_zero.mp hi⟩
      choose idx hidx using hforall
      rw [Finset.mem_image]
      refine ⟨idx, Finset.mem_univ _, ?_⟩
      apply RefinedRing.canon_injective
      funext j
      rw [congrFun (RefinedRing.canon_ofCanon _) j, hidx j]
    · intro hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨idx, _, rfl⟩
      unfold IsCharRoot
      apply RefinedRing.canon_injective
      funext j
      rw [canon_det, matCanon_sub, matCanon_smul, matCanon_one, hdiag j,
        Matrix.det_diagonal, RefinedRing.canon_zero_elem, Finset.prod_eq_zero_iff]
      refine ⟨idx j, Finset.mem_univ _, ?_⟩
      rw [congrFun (RefinedRing.canon_ofCanon _) j, sub_self]

end EigenAlgorithm

/-! ## Section 5: Open Question 4 — Necessary & Sufficient Conditions for Diagonalization -/

section Diagonalization

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- Matrix diagonalizability over a commutative ring `S`:
there exist an invertible matrix `P` (with inverse `Q`) and a diagonal matrix `diagonal d`
such that `Q * X * P = diagonal d`. -/
def IsDiagonalizable {S : Type*} [CommRing S] (X : Matrix (Fin m) (Fin m) S) : Prop :=
  ∃ (P Q : Matrix (Fin m) (Fin m) S) (d : Fin m → S),
    P * Q = 1 ∧ Q * P = 1 ∧ Q * X * P = Matrix.diagonal d

/-- **Open Question 4 — Master Necessary & Sufficient Criterion for Diagonalization:**
An `m × m` `n`-refined neutrosophic matrix `X ∈ M_m(R_n(I))` is diagonalizable over `R_n(I)`
IF AND ONLY IF EVERY canonical component matrix `M_j(X) ∈ M_m(R)` (`0 ≤ j ≤ n`) is
classically diagonalizable over `R`. -/
theorem isDiagonalizable_refined_iff (X : Matrix (Fin m) (Fin m) (RefinedRing R n)) :
    IsDiagonalizable X ↔ ∀ j : Fin (n + 1), IsDiagonalizable (matCanon X j) := by
  constructor
  · rintro ⟨P, Q, d, hPQ, hQP, hdiag⟩ j
    refine ⟨matCanon P j, matCanon Q j, vecCanon d j, ?_, ?_, ?_⟩
    · rw [← matCanon_mul, hPQ, matCanon_one]
    · rw [← matCanon_mul, hQP, matCanon_one]
    · rw [← matCanon_mul, ← matCanon_mul, hdiag, matCanon_diagonal]
  · intro hall
    choose Pj Qj dj hPQ hQP hdiag using hall
    refine ⟨matOfCanon Pj, matOfCanon Qj, vecOfCanon dj, ?_, ?_, ?_⟩
    · apply matCanon_injective
      funext j
      rw [matCanon_mul, congrFun (matCanon_matOfCanon Pj) j,
        congrFun (matCanon_matOfCanon Qj) j, hPQ j, matCanon_one]
    · apply matCanon_injective
      funext j
      rw [matCanon_mul, congrFun (matCanon_matOfCanon Qj) j,
        congrFun (matCanon_matOfCanon Pj) j, hQP j, matCanon_one]
    · apply matCanon_injective
      funext j
      rw [matCanon_mul, matCanon_mul, congrFun (matCanon_matOfCanon Qj) j,
        congrFun (matCanon_matOfCanon Pj) j, hdiag j, matCanon_diagonal,
        congrFun (vecCanon_vecOfCanon dj) j]

/-- **Equivalent Regular-Eigenbasis Criterion (Open Question 4):**
Over any field `F`, `X ∈ M_m(F_n(I))` is diagonalizable iff there exist an invertible
matrix `P ∈ GL_m(F_n(I))` and `d : Fin m → F_n(I)` whose columns `Pᵀ i` are regular
eigenvectors of `X` with eigenvalues `d i`. -/
theorem isDiagonalizable_iff_regular_eigenbasis {F : Type*} [Field F]
    (X : Matrix (Fin m) (Fin m) (RefinedRing F n)) :
    IsDiagonalizable X ↔
    ∃ (P : Matrix (Fin m) (Fin m) (RefinedRing F n)) (d : Fin m → RefinedRing F n),
      IsUnit P ∧ ∀ i : Fin m, IsRegularEigenpair X (d i) (fun r => P r i) := by
  constructor
  · rintro ⟨P, Q, d, hPQ, hQP, hdiag⟩
    have hXP : X * P = P * Matrix.diagonal d := by
      calc X * P = 1 * (X * P) := (one_mul _).symm
        _ = (P * Q) * (X * P) := by rw [hPQ]
        _ = P * (Q * X * P) := by simp only [Matrix.mul_assoc]
        _ = P * Matrix.diagonal d := by rw [hdiag]
    have hunit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
    refine ⟨P, d, hunit, fun i => ⟨?_, ?_⟩⟩
    · intro j hcol
      have hunit_j : IsUnit (matCanon P j) := (matrix_isUnit_iff_forall_isUnit P).mp hunit j
      have hdet_ne : (matCanon P j).det ≠ 0 := by
        rw [← isUnit_iff_ne_zero]
        exact (Matrix.isUnit_iff_isUnit_det (matCanon P j)).mp hunit_j
      have hmul0 : matCanon P j *ᵥ Pi.single i (1 : F) = 0 := by
        funext r
        have hcr := congrFun hcol r
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hcr
      have hzero : (matCanon P j).det = 0 :=
        (Matrix.exists_mulVec_eq_zero_iff (M := matCanon P j)).mp
          ⟨Pi.single i (1 : F), fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h i), hmul0⟩
      exact hdet_ne hzero
    · funext r
      have hrc := congrFun (congrFun hXP r) i
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at hrc
      change (∑ k, X r k * P k i) = d i * P r i
      rw [hrc, mul_comm]
  · rintro ⟨P, d, hunit, heig⟩
    rcases hunit with ⟨u, rfl⟩
    refine ⟨u.val, u.inv, d, u.val_inv, u.inv_val, ?_⟩
    have hXP : X * u.val = u.val * Matrix.diagonal d := by
      funext r i
      have hri := congrFun (heig i).2 r
      rw [Matrix.mul_apply, Matrix.mul_diagonal, mul_comm (u.val r i) (d i)]
      exact hri
    calc u.inv * X * u.val = u.inv * (X * u.val) := by rw [Matrix.mul_assoc]
      _ = u.inv * (u.val * Matrix.diagonal d) := by rw [hXP]
      _ = (u.inv * u.val) * Matrix.diagonal d := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [u.inv_val, one_mul]

/-- Helper: the nonzero nilpotent Jordan block `[[0, 1], [0, 0]]` is not diagonalizable over `ℚ`. -/
lemma jordan2_not_diagonalizable :
    ¬ IsDiagonalizable (!![(0 : ℚ), 1; 0, 0]) := by
  rintro ⟨P, Q, d, hPQ, hQP, hdiag⟩
  have hsq0 : (!![(0 : ℚ), 1; 0, 0]) * (!![(0 : ℚ), 1; 0, 0]) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hd2 : Matrix.diagonal d * Matrix.diagonal d = 0 := by
    calc Matrix.diagonal d * Matrix.diagonal d
        = (Q * !![(0 : ℚ), 1; 0, 0] * P) * (Q * !![(0 : ℚ), 1; 0, 0] * P) := by rw [hdiag]
      _ = Q * !![(0 : ℚ), 1; 0, 0] * (P * Q) * !![(0 : ℚ), 1; 0, 0] * P := by
          simp only [Matrix.mul_assoc]
      _ = Q * (!![(0 : ℚ), 1; 0, 0] * !![(0 : ℚ), 1; 0, 0]) * P := by
          rw [hPQ, mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsq0, Matrix.mul_zero, Matrix.zero_mul]
  have hd0 : d = 0 := by
    funext i
    have hi := congrFun (congrFun hd2 i) i
    simp [Matrix.diagonal_mul_diagonal] at hi
    exact hi
  have hJ0 : !![(0 : ℚ), 1; 0, 0] = 0 := by
    calc !![(0 : ℚ), 1; 0, 0]
        = (P * Q) * !![(0 : ℚ), 1; 0, 0] * (P * Q) := by rw [hPQ, one_mul, mul_one]
      _ = P * (Q * !![(0 : ℚ), 1; 0, 0] * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal d * Q := by rw [hdiag]
      _ = 0 := by rw [hd0, Matrix.diagonal_zero', Matrix.mul_zero, Matrix.zero_mul]
  have h10 : (1 : ℚ) = 0 := by
    simpa using congrFun (congrFun hJ0 0) 1
  exact one_ne_zero h10

/-- **Counterexample (a) to Componentwise Diagonalizability (Open Question 4):**
For EVERY `n ≥ 1`, there exists `X = A_0 + ... + A_n I_n ∈ M_2(ℚ_n(I))` such that
EVERY coefficient matrix `A_k` (`0 ≤ k ≤ n`) is diagonalizable over `ℚ`, YET `X` is
NOT diagonalizable over `ℚ_n(I)` (because `M_n(X) = A_0 + A_n = [[0,1],[0,0]]`). -/
theorem componentwise_diag_not_sufficient {n : ℕ} (hn : 1 ≤ n) :
    ∃ X : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ n),
      (∀ k : Fin (n + 1), IsDiagonalizable (matCoeff X k)) ∧ ¬ IsDiagonalizable X := by
  let A0 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 0]
  let An : Matrix (Fin 2) (Fin 2) ℚ := !![-1, 0; 0, 0]
  let X : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ n) :=
    fun r c => ⟨fun k => if k.val = 0 then A0 r c else if k.val = n then An r c else 0⟩
  refine ⟨X, ?_, ?_⟩
  · intro k
    by_cases hk0 : k.val = 0
    · have hEq : matCoeff X k = A0 := by
        ext r c; simp [matCoeff, X, hk0]
      rw [hEq]
      refine ⟨!![1, -1; 0, 1], !![1, 1; 0, 1], ![1, 0], ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, A0]
    · by_cases hkn : k.val = n
      · have hEq : matCoeff X k = An := by
          ext r c; simp only [matCoeff, X]; rw [if_neg hk0, if_pos hkn]
        rw [hEq]
        refine ⟨1, 1, ![-1, 0], mul_one 1, mul_one 1, ?_⟩
        rw [one_mul, mul_one]
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [An]
      · have hEq : matCoeff X k = 0 := by
          ext r c; simp [matCoeff, X, hk0, hkn]
        rw [hEq]
        refine ⟨1, 1, 0, mul_one 1, mul_one 1, ?_⟩
        simp [Matrix.diagonal_zero']
  · rw [isDiagonalizable_refined_iff]
    intro hall
    have hMn : matCanon X ⟨n, Nat.lt_succ_self n⟩ = !![(0 : ℚ), 1; 0, 0] := by
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ 0 := by
        intro h0; have := congrArg Fin.val h0; simp at this; omega
      have hfilt : Finset.univ.filter (fun k : Fin (n + 1) => (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≤ k) =
          {⟨n, Nat.lt_succ_self n⟩} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]
        have := k.isLt; omega
      ext r c
      change (X r c).canon ⟨n, Nat.lt_succ_self n⟩ = _
      rw [RefinedRing.canon_eq_abobala _ hne, hfilt, Finset.sum_singleton]
      have hn0 : n ≠ 0 := by omega
      fin_cases r <;> fin_cases c <;> simp [X, A0, An, hn0] <;> norm_num
    exact jordan2_not_diagonalizable (hMn ▸ hall ⟨n, Nat.lt_succ_self n⟩)

/-- **Counterexample (b) to Componentwise Diagonalizability (Open Question 4):**
For EVERY `n ≥ 1`, there exists `X ∈ M_2(ℚ_n(I))` that IS diagonalizable over `ℚ_n(I)`,
YET its coefficient matrix `A_n = [[0,1],[0,0]]` is NOT diagonalizable over `ℚ`.
Together with `componentwise_diag_not_sufficient`, this proves componentwise
diagonalizability is NEITHER necessary NOR sufficient. -/
theorem componentwise_diag_not_necessary {n : ℕ} (hn : 1 ≤ n) :
    ∃ X : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ n),
      IsDiagonalizable X ∧ ¬ IsDiagonalizable (matCoeff X ⟨n, Nat.lt_succ_self n⟩) := by
  let B0 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 2]
  let Bn : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let X : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ n) :=
    fun r c => ⟨fun k => if k.val = 0 then B0 r c else if k.val = n then Bn r c else 0⟩
  have hn0 : n ≠ 0 := by omega
  refine ⟨X, ?_, ?_⟩
  · rw [isDiagonalizable_refined_iff]
    intro j
    by_cases hj : j = 0
    · subst hj
      have hM0 : matCanon X 0 = B0 := by
        ext r c; simp [matCanon, RefinedRing.canon_zero, X]
      rw [hM0]
      refine ⟨1, 1, ![1, 2], mul_one 1, mul_one 1, ?_⟩
      rw [one_mul, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [B0]
    · have hMj : matCanon X j = !![(1 : ℚ), 1; 0, 2] := by
        have hmem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈
            Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          have := j.isLt; omega
        ext r c
        change (X r c).canon j = _
        rw [RefinedRing.canon_eq_abobala _ hj]
        have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => j ≤ k), (X r c).coeff k =
            Bn r c := by
          rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
          · simp [X, hn0]
          · intro k hk hkne
            have hk0 : k.val ≠ 0 := by
              intro h0
              have : j ≤ k := (Finset.mem_filter.mp hk).2
              have hjv : j.val ≤ k.val := this
              exact hj (Fin.ext (show j.val = 0 by omega))
            have hkn : k.val ≠ n := fun h => hkne (Fin.ext h)
            simp [X, hk0, hkn]
          · intro hnot; exact False.elim (hnot hmem)
        rw [hsum]
        fin_cases r <;> fin_cases c <;> simp [X, B0, Bn]
      rw [hMj]
      refine ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], ![1, 2], ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · have hEq : matCoeff X ⟨n, Nat.lt_succ_self n⟩ = !![(0 : ℚ), 1; 0, 0] := by
      ext r c; simp [matCoeff, X, hn0, Bn]
    rw [hEq]
    exact jordan2_not_diagonalizable

/-- **Non-Uniqueness of Diagonal Normal Form Up to Permutation (`n ≥ 1`):**
Unlike classical linear algebra over a field, the diagonal entries of a diagonalization
of `X ∈ M_m(ℚ_n(I))` are NOT unique even up to permutation: for every `n ≥ 1`,
`D₁ = diag(0, 1)` is similar over `ℚ_n(I)` to `D₂ = diag(I_n, 1 - I_n)`, whose
diagonal entries `{I_n, 1 - I_n}` are disjoint from `{0, 1}`. -/
theorem diagonal_form_nonunique {n : ℕ} (hn : 1 ≤ n) :
    let In : RefinedRing ℚ n := RefinedRing.ind ⟨n - 1, by omega⟩
    let D1 : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ n) := Matrix.diagonal ![0, 1]
    let D2 : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ n) := Matrix.diagonal ![In, 1 - In]
    let P : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ n) := !![1 - In, In; In, 1 - In]
    P * P = 1 ∧ P * D1 * P = D2 ∧
      In ≠ 0 ∧ In ≠ 1 ∧ (1 - In) ≠ 0 ∧ (1 - In) ≠ 1 := by
  intro In D1 D2 P
  have hIn0 : In.canon 0 = 0 := by simp [In, RefinedRing.canon_ind]
  have hIn_pos : ∀ j : Fin (n + 1), j ≠ 0 → In.canon j = 1 := by
    intro j hj
    have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨n, Nat.lt_succ_self n⟩ := by
      ext; simp; omega
    have hle : j ≤ (⟨n - 1, by omega⟩ : Fin n).succ := by
      rw [hsucc]; exact Fin.le_def.mpr (by dsimp only; have := j.isLt; omega)
    dsimp only [In]
    rw [RefinedRing.canon_ind, if_pos ⟨hj, hle⟩]
  have hP0 : matCanon P 0 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [P, matCanon, hIn0]
  have hP_pos : ∀ j : Fin (n + 1), j ≠ 0 → matCanon P j = !![0, 1; 1, 0] := by
    intro j hj
    ext r c; fin_cases r <;> fin_cases c <;> simp [P, matCanon, hIn_pos j hj]
  have hn_ne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply matCanon_injective
    funext j
    rw [matCanon_mul, matCanon_one]
    by_cases hj : j = 0
    · subst hj; rw [hP0, mul_one]
    · rw [hP_pos j hj]
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · apply matCanon_injective
    funext j
    rw [matCanon_mul, matCanon_mul]
    by_cases hj : j = 0
    · subst hj
      rw [hP0, one_mul, mul_one]
      ext r c; fin_cases r <;> fin_cases c <;> simp [D1, D2, matCanon, hIn0]
    · rw [hP_pos j hj]
      have hD1 : matCanon D1 j = !![0, 0; 0, 1] := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [D1, matCanon]
      have hD2 : matCanon D2 j = !![1, 0; 0, 0] := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [D2, matCanon, hIn_pos j hj]
      rw [hD1, hD2]
      ext r c; fin_cases r <;> fin_cases c <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hc := congrArg (fun a => a.canon ⟨n, Nat.lt_succ_self n⟩) h
    rw [hIn_pos _ hn_ne, RefinedRing.canon_zero_elem] at hc
    exact one_ne_zero hc
  · intro h
    have hc := congrArg (fun a => a.canon 0) h
    rw [hIn0, RefinedRing.canon_one_elem] at hc
    exact zero_ne_one hc
  · intro h
    have hc := congrArg (fun a => a.canon 0) h
    rw [RefinedRing.canon_sub, RefinedRing.canon_one_elem, hIn0, sub_zero,
      RefinedRing.canon_zero_elem] at hc
    exact one_ne_zero hc
  · intro h
    have hc := congrArg (fun a => a.canon ⟨n, Nat.lt_succ_self n⟩) h
    rw [RefinedRing.canon_sub, RefinedRing.canon_one_elem, hIn_pos _ hn_ne, sub_self] at hc
    exact zero_ne_one hc

/-- **Real Symmetric Orthogonal Diagonalization Theorem for `n`-Refined Matrices:**
Every symmetric `n`-refined real matrix `X ∈ M_m(ℝ_n(I))` (`Xᵀ = X`) is orthogonally
diagonalizable over `ℝ_n(I)`: there exist `Q ∈ M_m(ℝ_n(I))` and `d : Fin m → ℝ_n(I)`
with `Qᵀ * Q = 1`, `Q * Qᵀ = 1`, and `Qᵀ * X * Q = Matrix.diagonal d`. -/
theorem real_symmetric_orthogonally_diagonalizable
    (X : Matrix (Fin m) (Fin m) (RefinedRing ℝ n)) (hX : Xᵀ = X) :
    ∃ (Q : Matrix (Fin m) (Fin m) (RefinedRing ℝ n)) (d : Fin m → RefinedRing ℝ n),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Qᵀ * X * Q = Matrix.diagonal d := by
  have hHerm : ∀ j : Fin (n + 1), (matCanon X j).IsHermitian := by
    intro j
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [← matCanon_transpose, hX]
  let Qj : Fin (n + 1) → Matrix (Fin m) (Fin m) ℝ :=
    fun j => ((hHerm j).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let dj : Fin (n + 1) → (Fin m → ℝ) := fun j => (hHerm j).eigenvalues
  refine ⟨matOfCanon Qj, vecOfCanon dj, ?_, ?_, ?_⟩
  · apply matCanon_injective
    funext j
    rw [matCanon_mul, matCanon_transpose, congrFun (matCanon_matOfCanon Qj) j, matCanon_one]
    have hstar : (Qj j)ᵀ = star (Qj j) := by
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hstar]
    exact Unitary.coe_star_mul_self (hHerm j).eigenvectorUnitary
  · apply matCanon_injective
    funext j
    rw [matCanon_mul, matCanon_transpose, congrFun (matCanon_matOfCanon Qj) j, matCanon_one]
    have hstar : (Qj j)ᵀ = star (Qj j) := by
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hstar]
    exact Unitary.coe_mul_star_self (hHerm j).eigenvectorUnitary
  · apply matCanon_injective
    funext j
    rw [matCanon_mul, matCanon_mul, matCanon_transpose, congrFun (matCanon_matOfCanon Qj) j,
      matCanon_diagonal, congrFun (vecCanon_vecOfCanon dj) j]
    have hstar : (Qj j)ᵀ = star (Qj j) := by
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hstar]
    have hspec := (hHerm j).conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Qj, dj] using hspec

/-- **Cayley–Hamilton Theorem for `n`-Refined Neutrosophic Matrices:**
For any commutative ring `R`, `n, m : ℕ`, and `X ∈ M_m(R_n(I))`, `X` annihilates its
characteristic polynomial `X.charpoly`. -/
theorem cayley_hamilton_refined (X : Matrix (Fin m) (Fin m) (RefinedRing R n)) :
    Polynomial.aeval X X.charpoly = 0 :=
  Matrix.aeval_self_charpoly X

end Diagonalization

/-! ## Section 6: Concrete Verified Benchmark (`2 × 2` Refined `n = 2` Matrix) -/

section Benchmark

/-- Concrete `2 × 2` refined (`n = 2`) neutrosophic matrix whose canonical components
`M_0, M_1, M_2` have distinct spectra `{1, 10}`, `{2, 11}`, `{3, 12}` respectively.
Verifies exact diagonalization `P⁻¹ * X * P = D` and that all `2³ = 8` regular
eigenvalues are roots of `det(Λ I - X) = 0`. -/
theorem benchmark_refined_n2 :
    let Pj : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ := fun j => !![1, (j.val + 1 : ℚ); 0, 1]
    let Qj : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ := fun j => !![1, -((j.val + 1 : ℚ)); 0, 1]
    let dj : Fin 3 → (Fin 2 → ℚ) := fun j => ![(j.val + 1 : ℚ), (j.val + 10 : ℚ)]
    let Mj : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ := fun j => Pj j * Matrix.diagonal (dj j) * Qj j
    let X : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ 2) := matOfCanon Mj
    let P : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ 2) := matOfCanon Pj
    let Q : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ 2) := matOfCanon Qj
    let D : Matrix (Fin 2) (Fin 2) (RefinedRing ℚ 2) := Matrix.diagonal (vecOfCanon dj)
    P * Q = 1 ∧ Q * P = 1 ∧ Q * X * P = D ∧
    (Finset.univ.image (fun idx : Fin 3 → Fin 2 =>
      RefinedRing.ofCanon (fun j => dj j (idx j)))).card = 8 ∧
    ∀ idx : Fin 3 → Fin 2,
      IsCharRoot X (RefinedRing.ofCanon (fun j => dj j (idx j))) := by
  intro Pj Qj dj Mj X P Q D
  have hPQj : ∀ j : Fin 3, Pj j * Qj j = 1 := by
    intro j; fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      norm_num [Pj, Qj, Matrix.mul_apply, Fin.sum_univ_two]
  have hQPj : ∀ j : Fin 3, Qj j * Pj j = 1 := by
    intro j; fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      norm_num [Pj, Qj, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply matCanon_injective; funext j
    rw [matCanon_mul, congrFun (matCanon_matOfCanon Pj) j,
      congrFun (matCanon_matOfCanon Qj) j, hPQj j, matCanon_one]
  · apply matCanon_injective; funext j
    rw [matCanon_mul, congrFun (matCanon_matOfCanon Qj) j,
      congrFun (matCanon_matOfCanon Pj) j, hQPj j, matCanon_one]
  · apply matCanon_injective; funext j
    rw [matCanon_mul, matCanon_mul, congrFun (matCanon_matOfCanon Qj) j,
      congrFun (matCanon_matOfCanon Mj) j, congrFun (matCanon_matOfCanon Pj) j,
      matCanon_diagonal, congrFun (vecCanon_vecOfCanon dj) j]
    calc Qj j * (Pj j * Matrix.diagonal (dj j) * Qj j) * Pj j
        = (Qj j * Pj j) * Matrix.diagonal (dj j) * (Qj j * Pj j) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (dj j) := by rw [hQPj j, one_mul, mul_one]
  · have hinj : Function.Injective (fun idx : Fin 3 → Fin 2 =>
        RefinedRing.ofCanon (fun j => dj j (idx j))) := by
      intro a b hab
      funext j
      have hc := congrArg (fun z => z.canon j) hab
      rw [congrFun (RefinedRing.canon_ofCanon _) j, congrFun (RefinedRing.canon_ofCanon _) j] at hc
      have hne : ∀ (x y : Fin 2), dj j x = dj j y → x = y := by
        intro x y hxy
        fin_cases j <;> fin_cases x <;> fin_cases y <;>
          first | rfl | (exfalso; norm_num [dj] at hxy)
      exact hne (a j) (b j) hc
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    norm_num
  · intro idx
    rw [← exists_regularEigenvector_iff_charRoot]
    refine ⟨vecOfCanon (fun j => fun r => Pj j r (idx j)), ?_⟩
    apply buildRegularEigenpair X (fun j => dj j (idx j)) (fun j r => Pj j r (idx j))
    intro j
    rw [congrFun (matCanon_matOfCanon Mj) j]
    constructor
    · intro h0
      have hdet : (Pj j).det ≠ 0 := by
        fin_cases j <;> norm_num [Pj, Matrix.det_fin_two]
      have hmul : Pj j *ᵥ Pi.single (idx j) (1 : ℚ) = 0 := by
        funext r
        have hr := congrFun h0 r
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hr
      exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := Pj j)).mp
        ⟨Pi.single (idx j) (1 : ℚ), fun h => (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrFun h (idx j)), hmul⟩)
    · have hMj : Mj j * Pj j = Pj j * Matrix.diagonal (dj j) := by
        calc Mj j * Pj j
            = Pj j * Matrix.diagonal (dj j) * (Qj j * Pj j) := by simp only [Mj, Matrix.mul_assoc]
          _ = Pj j * Matrix.diagonal (dj j) := by rw [hQPj j, mul_one]
      funext r
      have hrc := congrFun (congrFun hMj r) (idx j)
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at hrc
      change (∑ k, Mj j r k * Pj j k (idx j)) = dj j (idx j) * Pj j r (idx j)
      rw [hrc, mul_comm]

end Benchmark

end Form20445
