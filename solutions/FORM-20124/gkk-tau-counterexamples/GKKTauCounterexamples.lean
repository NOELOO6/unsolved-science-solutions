import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Sharp Thresholds for GKK τ-Matrices (`FORM-20124`)

This file completely formalizes and proves our resolution of Problems 1a, 3a(ii–iv),
3b(ii–iv), 3c(ii–iv, n = 5), and 5 / 5b of Olga Holtz and Hans Schneider,
*"Open problems on GKK τ-matrices"*, Linear Algebra Appl. 345 (2002), 263–267
(`arXiv:math/0109030`):

1. **Problem 5 & 5b (Newton's inequalities for GKK τ-matrices and stable GKK τ-matrices):**
   - **Sharpness (`gkk_order1_newton`, `gkk_order2_newton`, `gkk_order3_newton`):**
     Every real GKK matrix of order `n ≤ 3` unconditionally satisfies Newton's inequalities
     `c_j^2 ≥ c_{j-1} c_{j+1}`.
   - **Refutation at minimal order `n = 4` (`B4_refutes_newton_strict_gkk_stable_tau`):**
     The explicit `4 × 4` integer matrix `B4` is a **strict GKK**, **positively stable**,
     **τ-matrix** violating Newton's inequality `c_2^2 < c_1 c_3`.
   - **Universal refutation for every `n ≥ 4` (`newton_fails_all_n_ge_4`):**
     For every `n ≥ 4`, there exists an `n × n` positively stable GKK τ-matrix
     violating Newton's inequalities (via `B4 ⊕ δ I_{n-4}` for small `δ > 0`).

2. **Problem 1a, Problem 3a(ii–iv), and Problem 3b(ii–iv) (Strict GKK stability & max order `n`):**
   - **Refutation at sharp minimal order `n = 5` (`B5_refutes_strict_gkk_tau_stability`):**
     The explicit `5 × 5` integer matrix `B5` is a **strict GKK**, **τ-matrix** that is
     **unstable** (possessing a complex eigenvalue with `Re λ < 0`), hence also violating
     Varga's sector inequality `|arg(λ - l(A))| ≤ π/2 - π/5`.
   - Combined with Carlson (1974) / Mehrmann (1984) for `n ≤ 4`, this pins down the exact
     maximum order `max n = 4` for stability and Varga's inequality across GKK τ-matrices,
     GKK matrices, and τ-matrices.
   - **Universal extension for every `n ≥ 5` (`unstable_gkk_tau_all_n_ge_5`):**
     For every `n ≥ 5`, `B5 ⊕ I_{n-5}` is an unstable GKK τ-matrix.

3. **Problem 3c(ii–iv) (Do stable GKK / τ / GKK τ-matrices of order `n` satisfy Varga's inequality?):**
   - **Refutation at `n = 5` (`S5_refutes_varga_for_stable_strict_gkk_tau`):**
     The explicit `5 × 5` integer matrix `S5` is a **strict GKK**, **positively stable**,
     **τ-matrix** possessing a complex eigenvalue `λ` with
     `|arg(λ - l(S5))| > π/3 > 3π/10 = π/2 - π/5`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`; standard axioms only.
-/

open scoped BigOperators
open Matrix Polynomial

namespace GKKTau

/-! ## Section 1: Exact Holtz–Schneider (2002) Definitions -/

/-- Principal submatrix `A(α, α)` indexed in canonical strictly increasing order `⟨n⟩`. -/
noncomputable def principalSubmatrix {R : Type*} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α : Finset (Fin n)) :
    Matrix (Fin α.card) (Fin α.card) R :=
  A.submatrix (α.orderEmbOfFin rfl) (α.orderEmbOfFin rfl)

/-- General square submatrix `A(α, β)` with `α.card = β.card` in canonical increasing order. -/
noncomputable def submat {R : Type*} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : Finset (Fin n)) (h : α.card = β.card) :
    Matrix (Fin α.card) (Fin α.card) R :=
  A.submatrix (α.orderEmbOfFin rfl) (β.orderEmbOfFin h.symm)

/-- Principal minor `A[α] = det A(α, α)` (with `A[∅] = 1`). -/
noncomputable def principalMinor {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α : Finset (Fin n)) : R :=
  (principalSubmatrix A α).det

/-- Minor `A[α, β] = det A(α, β)` for `#α = #β`. -/
noncomputable def minor {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (α β : Finset (Fin n)) (h : α.card = β.card) : R :=
  (submat A α β h).det

/-- A real matrix `A` is a `P`-matrix if all its principal minors are strictly positive. -/
def IsPMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ α : Finset (Fin n), 0 < principalMinor A α

/-- Dispersal-1 (almost principal) weak sign-symmetry:
`A[α, β] A[β, α] ≥ 0` whenever `#α = #β` and `#α - #(α ∩ β) = 1`. -/
def IsWeaklySignSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (α β : Finset (Fin n)) (h : α.card = β.card),
    α.card - (α ∩ β).card = 1 →
    0 ≤ minor A α β h * minor A β α h.symm

/-- Strict weak sign-symmetry:
`A[α, β] A[β, α] > 0` for all almost principal minors (dispersal 1). -/
def IsStrictlyWeaklySignSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (α β : Finset (Fin n)) (h : α.card = β.card),
    α.card - (α ∩ β).card = 1 →
    0 < minor A α β h * minor A β α h.symm

/-- GKK matrix: weakly sign-symmetric `P`-matrix. -/
def IsGKK {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPMatrix A ∧ IsWeaklySignSymmetric A

/-- Strict GKK matrix: `P`-matrix with strict inequalities on all almost principal minors. -/
def IsStrictGKK {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPMatrix A ∧ IsStrictlyWeaklySignSymmetric A

lemma IsStrictGKK.toIsGKK {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : IsStrictGKK A) :
    IsGKK A :=
  ⟨h.1, fun α β hcard hd => le_of_lt (h.2 α β hcard hd)⟩

/-- `r = l(M) = min (σ(M) ∩ ℝ)`: `r` is the least real eigenvalue of `M`. -/
def IsMinRealEig {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) : Prop :=
  M.charpoly.IsRoot r ∧ ∀ x : ℝ, M.charpoly.IsRoot x → r ≤ x

lemma IsMinRealEig.unique {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {r₁ r₂ : ℝ}
    (h₁ : IsMinRealEig M r₁) (h₂ : IsMinRealEig M r₂) : r₁ = r₂ :=
  le_antisymm (h₁.2 r₂ h₂.1) (h₂.2 r₁ h₁.1)

/-- Engel–Schneider `τ`-matrix: `P`-matrix with real-eigenvalue monotonicity
`l(A(α)) ≤ l(A(β)) < ∞` whenever `∅ ≠ β ⊆ α`, and `l(A(α)) ≥ 0`. -/
def IsTauMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPMatrix A ∧
  ∃ l : {α : Finset (Fin n) // α.Nonempty} → ℝ,
    (∀ α, IsMinRealEig (principalSubmatrix A α.1) (l α)) ∧
    (∀ α β, β.1 ⊆ α.1 → l α ≤ l β) ∧
    (∀ α, 0 ≤ l α)

/-- Positive stability: every complex eigenvalue of `A` lies in the open right half-plane. -/
def IsPositiveStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → 0 < z.re

/-- Varga's spectral sector inequality (eq. (2) of Holtz–Schneider 2002):
`|arg(λ - l(A))| ≤ π/2 - π/n` for all `λ ∈ σ(A)`. -/
def SatisfiesVarga {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 →
    |(z - (l : ℂ)).arg| ≤ Real.pi / 2 - Real.pi / (n : ℝ)

/-- Normalized characteristic polynomial coefficient
`c_j(A) = (∑_{#α = j} A[α]) / C(n, j)`. -/
noncomputable def newtonCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) : ℝ :=
  (∑ α ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = j),
    principalMinor A α) / (Nat.choose n j : ℝ)

/-- Newton's inequalities (eq. (4) of Holtz–Schneider 2002):
`c_j^2 ≥ c_{j-1} c_{j+1}` for all `1 ≤ j ≤ n - 1`. -/
def SatisfiesNewton {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j + 1 ≤ n →
    newtonCoeff A (j - 1) * newtonCoeff A (j + 1) ≤ (newtonCoeff A j) ^ 2

/-! ## Section 2: Exact Sharpness for Problem 5 — Every GKK Matrix of Order `n ≤ 3` Satisfies Newton's Inequalities -/

theorem gkk_order1_newton (A : Matrix (Fin 1) (Fin 1) ℝ) (_hA : IsGKK A) :
    SatisfiesNewton A := by
  intro j hj1 hj2
  omega

private lemma orderEmbOfFin_cast {n k₁ k₂ : ℕ} (α : Finset (Fin n))
    (h₁ : α.card = k₁) (h₂ : α.card = k₂) (h : k₂ = k₁) (t : Fin k₂) :
    α.orderEmbOfFin h₁ (Fin.cast h t) = α.orderEmbOfFin h₂ t := by
  subst h; rfl

private lemma orderEmbOfFin_univ {n : ℕ} (h : (Finset.univ : Finset (Fin n)).card = n) (t : Fin n) :
    (Finset.univ : Finset (Fin n)).orderEmbOfFin h t = t := by
  have huniq := Finset.orderEmbOfFin_unique h (f := id) (fun _ => Finset.mem_univ _) strictMono_id
  exact (congrFun huniq t).symm

private lemma orderEmbOfFin_pair {n : ℕ} {i j : Fin n} (hij : i < j)
    (h : ({i, j} : Finset (Fin n)).card = 2) (t : Fin 2) :
    ({i, j} : Finset (Fin n)).orderEmbOfFin h t = if t = 0 then i else j := by
  have hmono : StrictMono (fun k : Fin 2 => if k = 0 then i else j) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hmem : ∀ k : Fin 2, (if k = 0 then i else j) ∈ ({i, j} : Finset (Fin n)) := by
    intro k; fin_cases k <;> simp
  exact (congrFun (Finset.orderEmbOfFin_unique h hmem hmono) t).symm

private lemma charpoly_principal_univ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (principalSubmatrix M Finset.univ).charpoly = M.charpoly := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n := finCongr hcard
  rw [← Matrix.charpoly_reindex e]
  have hmat : Matrix.reindex e e (principalSubmatrix M Finset.univ) = M := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, principalSubmatrix]
    have hget : ∀ t : Fin n, (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl (e.symm t) = t := by
      intro t
      change (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl (Fin.cast hcard.symm t) = t
      rw [orderEmbOfFin_cast _ rfl hcard hcard.symm t, orderEmbOfFin_univ]
    rw [hget, hget]
  rw [hmat]

private lemma principalMinor_empty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    principalMinor A ∅ = 1 := by
  unfold principalMinor principalSubmatrix
  simp

private lemma principalMinor_singleton {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    principalMinor A {i} = A i i := by
  unfold principalMinor principalSubmatrix
  have hcard : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  let e : Fin ({i} : Finset (Fin n)).card ≃ Fin 1 := finCongr hcard
  rw [← Matrix.det_reindex_self e]
  simp only [Matrix.det_fin_one, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hi : ({i} : Finset (Fin n)).orderEmbOfFin rfl (e.symm 0) = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
  rw [hi]

private lemma principalMinor_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i < j) :
    principalMinor A {i, j} = A i i * A j j - A i j * A j i := by
  unfold principalMinor principalSubmatrix
  have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hij)
  let e : Fin ({i, j} : Finset (Fin n)).card ≃ Fin 2 := finCongr hcard
  rw [← Matrix.det_reindex_self e]
  simp only [Matrix.det_fin_two, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsub : ∀ k : Fin 2, ({i, j} : Finset (Fin n)).orderEmbOfFin rfl (e.symm k) =
      if k = 0 then i else j := by
    intro k
    change ({i, j} : Finset (Fin n)).orderEmbOfFin rfl (Fin.cast hcard.symm k) = _
    rw [orderEmbOfFin_cast _ rfl hcard hcard.symm k, orderEmbOfFin_pair hij]
  simp [hsub]

private lemma principalMinor_univ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    principalMinor A Finset.univ = A.det := by
  unfold principalMinor principalSubmatrix
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n := finCongr hcard
  rw [← Matrix.det_reindex_self e]
  have hmat : Matrix.reindex e e (A.submatrix ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)
      ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)) = A := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have h1 : ∀ k : Fin n, (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl (e.symm k) = k := by
      intro k
      change (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl (Fin.cast hcard.symm k) = k
      rw [orderEmbOfFin_cast _ rfl hcard hcard.symm k, orderEmbOfFin_univ]
    rw [h1, h1]
  rw [hmat]

private lemma minor_pair_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset (Fin n)).card = ({c, d} : Finset (Fin n)).card) :
    minor A {a, b} {c, d} h = A a c * A b d - A a d * A b c := by
  unfold minor submat
  have hcard1 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hab)
  have hcard2 : ({c, d} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hcd)
  let e : Fin ({a, b} : Finset (Fin n)).card ≃ Fin 2 := finCongr hcard1
  rw [← Matrix.det_reindex_self e]
  simp only [Matrix.det_fin_two, Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : ∀ k : Fin 2, ({a, b} : Finset (Fin n)).orderEmbOfFin rfl (e.symm k) =
      if k = 0 then a else b := by
    intro k
    change ({a, b} : Finset (Fin n)).orderEmbOfFin rfl (Fin.cast hcard1.symm k) = _
    rw [orderEmbOfFin_cast _ rfl hcard1 hcard1.symm k, orderEmbOfFin_pair hab]
  have h2 : ∀ k : Fin 2, ({c, d} : Finset (Fin n)).orderEmbOfFin h.symm (e.symm k) =
      if k = 0 then c else d := by
    intro k
    change ({c, d} : Finset (Fin n)).orderEmbOfFin h.symm (Fin.cast hcard1.symm k) = _
    rw [orderEmbOfFin_cast _ h.symm hcard2 hcard1.symm k, orderEmbOfFin_pair hcd]
  simp [h1, h2]

private lemma minor_pair_disjoint_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    minor A {i, j} {i, k} (by rw [Finset.card_pair (ne_of_lt hij), Finset.card_pair (ne_of_lt (lt_trans hij hjk))]) *
    minor A {i, k} {i, j} (by rw [Finset.card_pair (ne_of_lt (lt_trans hij hjk)), Finset.card_pair (ne_of_lt hij)]) =
    (A i i * A j k - A i k * A j i) * (A i i * A k j - A i j * A k i) := by
  rw [minor_pair_eq A hij (lt_trans hij hjk), minor_pair_eq A (lt_trans hij hjk) hij]

private lemma minor_pair_disjoint_mid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    minor A {i, j} {j, k} (by rw [Finset.card_pair (ne_of_lt hij), Finset.card_pair (ne_of_lt hjk)]) *
    minor A {j, k} {i, j} (by rw [Finset.card_pair (ne_of_lt hjk), Finset.card_pair (ne_of_lt hij)]) =
    (A i j * A j k - A i k * A j j) * (A j i * A k j - A j j * A k i) := by
  rw [minor_pair_eq A hij hjk, minor_pair_eq A hjk hij]

private lemma minor_pair_disjoint_hi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    minor A {i, k} {j, k} (by rw [Finset.card_pair (ne_of_lt (lt_trans hij hjk)), Finset.card_pair (ne_of_lt hjk)]) *
    minor A {j, k} {i, k} (by rw [Finset.card_pair (ne_of_lt hjk), Finset.card_pair (ne_of_lt (lt_trans hij hjk))]) =
    (A i j * A k k - A i k * A k j) * (A j i * A k k - A j k * A k i) := by
  rw [minor_pair_eq A (lt_trans hij hjk) hjk, minor_pair_eq A hjk (lt_trans hij hjk)]

private lemma minor_singleton_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    minor A {i} {j} (by simp) = A i j := by
  unfold minor submat
  have h1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  let e : Fin ({i} : Finset (Fin n)).card ≃ Fin 1 := finCongr h1
  rw [← Matrix.det_reindex_self e]
  simp only [Matrix.det_fin_one, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hi : ({i} : Finset (Fin n)).orderEmbOfFin rfl (e.symm 0) = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
  have hj : ({j} : Finset (Fin n)).orderEmbOfFin (by simp) (e.symm 0) = j :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
  rw [hi, hj]

/-- Every `2 × 2` GKK matrix satisfies Newton's inequality `c_1^2 ≥ c_0 c_2`. -/
theorem gkk_order2_newton (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsGKK A) :
    SatisfiesNewton A := by
  intro j hj1 hj2
  have hj : j = 1 := by omega
  subst hj
  have h01 : 0 ≤ A 0 1 * A 1 0 := by
    have h := hA.2 {0} {1} (by simp) (by decide)
    rw [minor_singleton_pair, minor_singleton_pair] at h
    exact h
  have hc0 : newtonCoeff A 0 = 1 := by
    unfold newtonCoeff
    have hfilt : (Finset.univ : Finset (Finset (Fin 2))).filter (fun s => s.card = 0) = {∅} := by
      decide
    rw [hfilt, Finset.sum_singleton, principalMinor_empty]
    norm_num
  have hc1 : newtonCoeff A 1 = (A 0 0 + A 1 1) / 2 := by
    unfold newtonCoeff
    have hfilt : (Finset.univ : Finset (Finset (Fin 2))).filter (fun s => s.card = 1) =
        {{0}, {1}} := by decide
    rw [hfilt, Finset.sum_pair (by decide), principalMinor_singleton, principalMinor_singleton]
    norm_num
  have hc2 : newtonCoeff A 2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    unfold newtonCoeff
    have hfilt : (Finset.univ : Finset (Finset (Fin 2))).filter (fun s => s.card = 2) =
        {Finset.univ} := by decide
    rw [hfilt, Finset.sum_singleton, principalMinor_univ, Matrix.det_fin_two]
    norm_num
  rw [show 1 - 1 = 0 by rfl, show 1 + 1 = 2 by rfl, hc0, hc1, hc2]
  nlinarith [sq_nonneg (A 0 0 - A 1 1)]

/-- Every `3 × 3` GKK matrix unconditionally satisfies all Newton inequalities
`c_1^2 ≥ c_0 c_2` and `c_2^2 ≥ c_1 c_3`, proving that `n = 4` is the sharp minimal order
for Newton's inequalities to fail among GKK and GKK τ-matrices. -/
theorem gkk_order3_newton (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsGKK A) :
    SatisfiesNewton A := by
  have hp0 : 0 < A 0 0 := by simpa [principalMinor_singleton] using hA.1 {0}
  have hp1 : 0 < A 1 1 := by simpa [principalMinor_singleton] using hA.1 {1}
  have hp2 : 0 < A 2 2 := by simpa [principalMinor_singleton] using hA.1 {2}
  have h01 : 0 ≤ A 0 1 * A 1 0 := by
    have h := hA.2 {0} {1} (by simp) (by decide)
    simpa [minor_singleton_pair] using h
  have h02 : 0 ≤ A 0 2 * A 2 0 := by
    have h := hA.2 {0} {2} (by simp) (by decide)
    simpa [minor_singleton_pair] using h
  have h12 : 0 ≤ A 1 2 * A 2 1 := by
    have h := hA.2 {1} {2} (by simp) (by decide)
    simpa [minor_singleton_pair] using h
  -- Sylvester/Dodgson identities for the three 2x2 dispersal-1 minor pairs:
  have hs0 : 0 ≤ (A 0 0 * A 1 2 - A 0 2 * A 1 0) * (A 0 0 * A 2 1 - A 0 1 * A 2 0) := by
    have h := hA.2 {0, 1} {0, 2} (by decide) (by decide)
    rw [minor_pair_disjoint_one A (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide)] at h
    exact h
  have hs1 : 0 ≤ (A 0 1 * A 1 2 - A 0 2 * A 1 1) * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
    have h := hA.2 {0, 1} {1, 2} (by decide) (by decide)
    rw [minor_pair_disjoint_mid A (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide)] at h
    exact h
  have hs2 : 0 ≤ (A 0 1 * A 2 2 - A 0 2 * A 2 1) * (A 1 0 * A 2 2 - A 1 2 * A 2 0) := by
    have h := hA.2 {0, 2} {1, 2} (by decide) (by decide)
    rw [minor_pair_disjoint_hi A (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide)] at h
    exact h
  -- Exact expressions for c_0, c_1, c_2, c_3:
  set p01 := A 0 0 * A 1 1 - A 0 1 * A 1 0
  set p02 := A 0 0 * A 2 2 - A 0 2 * A 2 0
  set p12 := A 1 1 * A 2 2 - A 1 2 * A 2 1
  set d := A.det
  have hd_eq : d = A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 -
      A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
      A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 := by
    simp only [d, Matrix.det_fin_three]
    try ring
  -- Three Hadamard-Fischer inequalities via Sylvester identities:
  have hhf0 : d * A 0 0 ≤ p01 * p02 := by
    have hid : p01 * p02 - d * A 0 0 =
        (A 0 0 * A 1 2 - A 0 2 * A 1 0) * (A 0 0 * A 2 1 - A 0 1 * A 2 0) := by
      rw [hd_eq]; simp only [p01, p02]; ring
    linarith
  have hhf1 : d * A 1 1 ≤ p01 * p12 := by
    have hid : p01 * p12 - d * A 1 1 =
        (A 0 1 * A 1 2 - A 0 2 * A 1 1) * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
      rw [hd_eq]; simp only [p01, p12]; ring
    linarith
  have hhf2 : d * A 2 2 ≤ p02 * p12 := by
    have hid : p02 * p12 - d * A 2 2 =
        (A 0 1 * A 2 2 - A 0 2 * A 2 1) * (A 1 0 * A 2 2 - A 1 2 * A 2 0) := by
      rw [hd_eq]; simp only [p02, p12]; ring
    linarith
  have hc0 : newtonCoeff A 0 = 1 := by
    unfold newtonCoeff
    have hfilt : (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s.card = 0) = {∅} := by decide
    rw [hfilt, Finset.sum_singleton, principalMinor_empty]; norm_num
  have hc1 : newtonCoeff A 1 = (A 0 0 + A 1 1 + A 2 2) / 3 := by
    unfold newtonCoeff
    have hfilt : (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s.card = 1) =
        {{0}, {1}, {2}} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      principalMinor_singleton, principalMinor_singleton, principalMinor_singleton]
    norm_num; ring
  have hc2 : newtonCoeff A 2 = (p01 + p02 + p12) / 3 := by
    unfold newtonCoeff
    have hfilt : (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s.card = 2) =
        {{0, 1}, {0, 2}, {1, 2}} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      principalMinor_pair A (by decide), principalMinor_pair A (by decide),
      principalMinor_pair A (by decide)]
    simp only [p01, p02, p12]; norm_num; ring
  have hc3 : newtonCoeff A 3 = d := by
    unfold newtonCoeff
    have hfilt : (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s.card = 3) =
        {Finset.univ} := by decide
    rw [hfilt, Finset.sum_singleton, principalMinor_univ]; norm_num; rfl
  intro j hj1 hj2
  have hj : j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl
  · rw [show 1 - 1 = 0 by rfl, show 1 + 1 = 2 by rfl, hc0, hc1, hc2]
    nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 0 - A 2 2), sq_nonneg (A 1 1 - A 2 2)]
  · rw [show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl, hc1, hc2, hc3]
    nlinarith [sq_nonneg (p01 - p02), sq_nonneg (p01 - p12), sq_nonneg (p02 - p12)]

/-! ## Section 3: Verified Computable Determinant, Charpoly, and Taylor-at-`a` Engine over `ℤ` -/

/-- Pure `Nat`-recursive summation over `Fin n` for fast kernel evaluation. -/
def sumFin {α : Type*} [Add α] (z : α) : (n : ℕ) → (Fin n → α) → α
  | 0, _ => z
  | n + 1, f => sumFin z n (fun i => f i.castSucc) + f (Fin.last n)

lemma sumFin_eq_sum {α : Type*} [AddCommMonoid α] :
    ∀ (n : ℕ) (f : Fin n → α), sumFin 0 n f = ∑ i : Fin n, f i
  | 0, _ => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq_sum, Fin.sum_univ_castSucc]

/-- Exact row-0 Laplace determinant over `ℤ`. -/
def detZ : {k : ℕ} → Matrix (Fin k) (Fin k) ℤ → ℤ
  | 0, _ => 1
  | k + 1, M =>
    sumFin 0 (k + 1) fun j =>
      (if j.1 % 2 = 0 then 1 else -1) * M 0 j * detZ (M.submatrix Fin.succ j.succAbove)

private lemma neg_one_pow_eq_ite (m : ℕ) :
    ((-1 : ℤ) ^ m) = if m % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (r + r) % 2 = 0 := by omega
    rw [if_pos h1, show r + r = 2 * r by omega, pow_mul]
    norm_num
  · have h1 : (2 * r + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, pow_succ, pow_mul]
    norm_num

theorem detZ_eq_det : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ), detZ M = M.det
  | 0, _ => by simp [detZ]
  | k + 1, M => by
    rw [detZ, sumFin_eq_sum, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [detZ_eq_det, neg_one_pow_eq_ite]

/-- Dense `List ℤ` polynomials (increasing degree order: `[c_0, c_1, ...]`). -/
def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: polyScale c p

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | [a], q => polyScale a q
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyNeg (p : List ℤ) : List ℤ := polyScale (-1) p

def polyEval {R : Type*} [CommRing R] : List ℤ → R → R
  | [], _ => 0
  | a :: p, x => (a : R) + x * polyEval p x

lemma polyEval_polyAdd {R : Type*} [CommRing R] (x : R) :
    ∀ p q : List ℤ, polyEval (polyAdd p q) x = polyEval p x + polyEval q x
  | [], q => by simp [polyAdd, polyEval]
  | a :: p, [] => by simp [polyAdd, polyEval]
  | a :: p, b :: q => by
    simp only [polyAdd, polyEval, Int.cast_add, polyEval_polyAdd x p q]
    ring

lemma polyEval_polyScale {R : Type*} [CommRing R] (c : ℤ) (x : R) :
    ∀ p : List ℤ, polyEval (polyScale c p) x = (c : R) * polyEval p x
  | [] => by simp [polyScale, polyEval]
  | a :: p => by
    simp only [polyScale, polyEval, Int.cast_mul, polyEval_polyScale c x p]
    ring

lemma polyEval_polyMul {R : Type*} [CommRing R] (x : R) :
    ∀ p q : List ℤ, polyEval (polyMul p q) x = polyEval p x * polyEval q x
  | [], _ => by simp [polyMul, polyEval]
  | [a], q => by simp [polyMul, polyEval, polyEval_polyScale]
  | a :: b :: p, q => by
    simp only [polyMul, polyEval_polyAdd, polyEval_polyScale, polyEval, polyEval_polyMul x (b :: p) q]
    simp only [Int.cast_zero, zero_add]
    ring

lemma polyEval_polyNeg {R : Type*} [CommRing R] (p : List ℤ) (x : R) :
    polyEval (polyNeg p) x = -polyEval p x := by
  simp [polyNeg, polyEval_polyScale]

/-- Horner composition `p(q(t))` over `List ℤ`. -/
def polyComp : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd [a] (polyMul q (polyComp p q))

lemma polyEval_polyComp {R : Type*} [CommRing R] (x : R) (q : List ℤ) :
    ∀ p : List ℤ, polyEval (polyComp p q) x = polyEval p (polyEval q x)
  | [] => by simp [polyComp, polyEval]
  | a :: p => by
    simp only [polyComp, polyEval_polyAdd, polyEval_polyMul, polyEval, polyEval_polyComp x q p]
    ring

/-- Sum of `List ℤ` polynomials over `Fin n`. -/
def sumFinPoly : (n : ℕ) → (Fin n → List ℤ) → List ℤ
  | 0, _ => []
  | n + 1, f => polyAdd (sumFinPoly n (fun i => f i.castSucc)) (f (Fin.last n))

lemma polyEval_sumFinPoly {R : Type*} [CommRing R] (x : R) :
    ∀ (n : ℕ) (f : Fin n → List ℤ),
      polyEval (sumFinPoly n f) x = ∑ i : Fin n, polyEval (f i) x
  | 0, _ => by simp [sumFinPoly, polyEval]
  | n + 1, f => by
    rw [sumFinPoly, polyEval_polyAdd, polyEval_sumFinPoly, Fin.sum_univ_castSucc]

/-- Exact row-0 Laplace determinant of a matrix of `List ℤ` polynomials. -/
def detPoly : {k : ℕ} → Matrix (Fin k) (Fin k) (List ℤ) → List ℤ
  | 0, _ => [1]
  | k + 1, P =>
    sumFinPoly (k + 1) fun j =>
      let entry := if j.1 % 2 = 0 then P 0 j else polyNeg (P 0 j)
      polyMul entry (detPoly (P.submatrix Fin.succ j.succAbove))

lemma polyEval_detPoly {R : Type*} [CommRing R] (x : R) :
    ∀ {k : ℕ} (P : Matrix (Fin k) (Fin k) (List ℤ)),
      polyEval (detPoly P) x = (P.map (fun l => polyEval l x)).det
  | 0, _ => by simp [detPoly, polyEval]
  | k + 1, P => by
    rw [detPoly, polyEval_sumFinPoly, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polyEval_polyMul, polyEval_detPoly x]
    have hsub : (P.submatrix Fin.succ j.succAbove).map (fun l => polyEval l x) =
        (P.map (fun l => polyEval l x)).submatrix Fin.succ j.succAbove := rfl
    rw [hsub]
    rcases Nat.even_or_odd j.1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hmod : j.1 % 2 = 0 := by omega
      have hpow : (-1 : R) ^ j.1 = 1 := by
        rw [hr, show r + r = 2 * r by omega, pow_mul]; norm_num
      simp [hmod, hpow]
    · have hmod : j.1 % 2 ≠ 0 := by omega
      have hpow : (-1 : R) ^ j.1 = -1 := by
        rw [hr, pow_succ, pow_mul]; norm_num
      simp [hmod, hpow, polyEval_polyNeg]

/-- Characteristic polynomial `det(X I - M)` computed as `List ℤ`. -/
def charpolyList {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : List ℤ :=
  detPoly (fun i j => if i = j then [-M i j, 1] else [-M i j])

theorem polyEval_charpolyList {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℤ) (x : R) :
    polyEval (charpolyList M) x = (M.map (Int.castRingHom R)).charpoly.eval x := by
  let P : Matrix (Fin k) (Fin k) (List ℤ) := fun i j => if i = j then [-M i j, 1] else [-M i j]
  change polyEval (detPoly P) x = _
  rw [polyEval_detPoly, Matrix.charpoly]
  have heval : ((Matrix.charmatrix (M.map (Int.castRingHom R))).det).eval x =
      ((Polynomial.evalRingHom x).mapMatrix
        (Matrix.charmatrix (M.map (Int.castRingHom R)))).det :=
    RingHom.map_det (Polynomial.evalRingHom x)
      (Matrix.charmatrix (M.map (Int.castRingHom R)))
  rw [heval]
  congr 1
  ext i j
  change polyEval (P i j) x =
    ((Polynomial.evalRingHom x).mapMatrix
      (Matrix.charmatrix (M.map (Int.castRingHom R)))) i j
  by_cases hij : i = j
  · subst hij
    simp [P, Matrix.charmatrix, Matrix.scalar_apply, polyEval]
    ring
  · simp [P, Matrix.charmatrix, Matrix.scalar_apply, hij, polyEval]

lemma polyEval_charpolyList_complex {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (z : ℂ) :
    polyEval (charpolyList M) z = Polynomial.aeval z (M.map (Int.castRingHom ℝ)).charpoly := by
  have h1 := polyEval_charpolyList (R := ℂ) M z
  rw [h1]
  have hmap : M.map (Int.castRingHom ℂ) =
      (M.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [hmap]
  have hcp : ((M.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).charpoly =
      (M.map (Int.castRingHom ℝ)).charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map (M.map (Int.castRingHom ℝ)) (algebraMap ℝ ℂ)
  rw [hcp, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- Bitmask-to-sorted-list encoding of subsets of `Fin n`. -/
def maskToList (n : ℕ) (m : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun i => (m >>> i.1) % 2 = 1)

def finsetToMask {n : ℕ} (α : Finset (Fin n)) : ℕ :=
  ∑ i ∈ α, 2 ^ i.1

lemma finsetToMask_lt {n : ℕ} (α : Finset (Fin n)) : finsetToMask α < 2 ^ n := by
  have h1 : finsetToMask α ≤ ∑ i : Fin n, 2 ^ i.1 := by
    unfold finsetToMask
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h2 : ∑ i : Fin n, 2 ^ i.1 < 2 ^ n := by
    clear h1 α
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      omega
  omega

private lemma sum_pow_two_testBit {n : ℕ} (α : Finset (Fin n)) (j : Fin n) :
    ((∑ i ∈ α, 2 ^ i.1) >>> j.1) % 2 = if j ∈ α then 1 else 0 := by
  have hdiv : ∀ (s : Finset (Fin n)) (k : ℕ),
      (∑ i ∈ s, 2 ^ i.1) / 2 ^ k % 2 = if ∃ i ∈ s, i.1 = k then 1 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro k; simp
    | @insert a s ha ih =>
      intro k
      rw [Finset.sum_insert ha]
      by_cases hka : a.1 = k
      · subst hka
        have hnot : ¬ ∃ i ∈ s, i.1 = a.1 := by
          rintro ⟨i, his, hi⟩
          exact ha (Fin.ext hi ▸ his)
        have hih := ih a.1
        rw [if_neg hnot] at hih
        have hsum : (2 ^ a.1 + ∑ i ∈ s, 2 ^ i.1) / 2 ^ a.1 =
            1 + (∑ i ∈ s, 2 ^ i.1) / 2 ^ a.1 := by
          rw [Nat.add_div_of_dvd_right (dvd_refl _)]
          simp [Nat.div_self (Nat.two_pow_pos a.1)]
        rw [if_pos ⟨a, Finset.mem_insert_self a s, rfl⟩, hsum]
        omega
      · by_cases hlt : a.1 < k
        · have hsmall : 2 ^ a.1 + (∑ i ∈ s.filter (fun x => x.1 < k), 2 ^ i.1) < 2 ^ k := by
            have hsub : insert a (s.filter (fun x => x.1 < k)) ⊆
                Finset.univ.filter (fun x : Fin n => x.1 < k) := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2⟩
            have ha' : a ∉ s.filter (fun x => x.1 < k) := fun h => ha (Finset.mem_filter.mp h).1
            calc 2 ^ a.1 + ∑ i ∈ s.filter (fun x => x.1 < k), 2 ^ i.1
                = ∑ i ∈ insert a (s.filter (fun x => x.1 < k)), 2 ^ i.1 :=
                    (Finset.sum_insert (f := fun i : Fin n => 2 ^ i.1) ha').symm
              _ ≤ ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.1 < k), 2 ^ i.1 :=
                    Finset.sum_le_sum_of_subset hsub
              _ < 2 ^ k := by
                    have hsum_range : ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.1 < k), 2 ^ i.1 ≤
                        ∑ m ∈ Finset.range k, 2 ^ m := by
                      have himg : ∑ i ∈ Finset.univ.filter (fun x : Fin n => x.1 < k), 2 ^ i.1 =
                          ∑ m ∈ (Finset.univ.filter (fun x : Fin n => x.1 < k)).image (fun x : Fin n => x.1), 2 ^ m := by
                        rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext hxy)]
                      rw [himg]
                      refine Finset.sum_le_sum_of_subset ?_
                      intro m hm
                      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
                      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
                    have hlt2 : ∑ m ∈ Finset.range k, 2 ^ m < 2 ^ k := by
                      clear hsum_range hsub ha' ha hka hlt ih s a
                      induction k with
                      | zero => simp
                      | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; omega
                    omega
          -- Split s into < k and ≥ k
          have hsplit : ∑ i ∈ s, 2 ^ i.1 =
              (∑ i ∈ s.filter (fun x => x.1 < k), 2 ^ i.1) +
              (∑ i ∈ s.filter (fun x => ¬ x.1 < k), 2 ^ i.1) :=
            (Finset.sum_filter_add_sum_filter_not s (fun x => x.1 < k) (fun i => 2 ^ i.1)).symm
          have hdvd : 2 ^ k ∣ ∑ i ∈ s.filter (fun x => ¬ x.1 < k), 2 ^ i.1 :=
            Finset.dvd_sum fun i hi =>
              Nat.pow_dvd_pow 2 (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2)
          have hlo_lt : ∑ i ∈ s.filter (fun x => x.1 < k), 2 ^ i.1 < 2 ^ k :=
            lt_of_le_of_lt (Nat.le_add_left _ _) hsmall
          have h1 : (2 ^ a.1 + ∑ i ∈ s, 2 ^ i.1) / 2 ^ k =
              (∑ i ∈ s.filter (fun x => ¬ x.1 < k), 2 ^ i.1) / 2 ^ k := by
            rw [hsplit, ← add_assoc, Nat.add_div_of_dvd_left hdvd,
                Nat.div_eq_of_lt hsmall, zero_add]
          have h2 : (∑ i ∈ s, 2 ^ i.1) / 2 ^ k =
              (∑ i ∈ s.filter (fun x => ¬ x.1 < k), 2 ^ i.1) / 2 ^ k := by
            rw [hsplit, Nat.add_div_of_dvd_left hdvd, Nat.div_eq_of_lt hlo_lt, zero_add]
          rw [h1, ← h2, ih k]
          by_cases hex : ∃ i ∈ s, i.1 = k <;> simp [hex, hka]
        · have hgt : k + 1 ≤ a.1 := by omega
          have hdvd1 : 2 ^ k ∣ 2 ^ a.1 := Nat.pow_dvd_pow 2 (by omega)
          have hdvd2 : 2 ∣ 2 ^ a.1 / 2 ^ k := by
            have hpow : 2 ^ a.1 = 2 ^ k * 2 ^ (a.1 - k) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
            exact dvd_pow_self 2 (by omega)
          rw [Nat.add_div_of_dvd_right hdvd1]
          have hmod0 : (2 ^ a.1 / 2 ^ k) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd2
          have hmod_eq : (2 ^ a.1 / 2 ^ k + (∑ i ∈ s, 2 ^ i.1) / 2 ^ k) % 2 =
              ((∑ i ∈ s, 2 ^ i.1) / 2 ^ k) % 2 := by omega
          rw [hmod_eq, ih k]
          by_cases hex : ∃ i ∈ s, i.1 = k <;> simp [hex, hka]
  rw [Nat.shiftRight_eq_div_pow, hdiv α j.1]
  have hiff : (∃ i ∈ α, i.1 = j.1) ↔ j ∈ α := by
    constructor
    · rintro ⟨i, hi, hij⟩; exact Fin.ext hij ▸ hi
    · intro hj; exact ⟨j, hj, rfl⟩
  simp [hiff]

lemma maskToList_finsetToMask {n : ℕ} (α : Finset (Fin n)) :
    maskToList n (finsetToMask α) = (List.finRange n).filter (fun i => decide (i ∈ α)) := by
  unfold maskToList finsetToMask
  refine List.filter_congr fun i _ => ?_
  rw [sum_pow_two_testBit]
  by_cases hi : i ∈ α <;> simp [hi]

lemma maskToList_length {n : ℕ} (α : Finset (Fin n)) :
    (maskToList n (finsetToMask α)).length = α.card := by
  rw [maskToList_finsetToMask]
  have hnodup : ((List.finRange n).filter (fun i => decide (i ∈ α))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp [List.mem_finRange]

lemma maskToList_get_eq_orderEmb {n : ℕ} (α : Finset (Fin n))
    (k : Fin (maskToList n (finsetToMask α)).length) :
    (maskToList n (finsetToMask α)).get k =
      α.orderEmbOfFin (maskToList_length α).symm k := by
  have hlen := maskToList_length α
  have hpw : (maskToList n (finsetToMask α)).Pairwise (· < ·) := by
    rw [maskToList_finsetToMask]
    exact (List.pairwise_lt_finRange n).filter _
  have hmono : StrictMono (fun t : Fin (maskToList n (finsetToMask α)).length =>
      (maskToList n (finsetToMask α)).get t) := by
    intro a b hab
    exact List.pairwise_iff_get.mp hpw a b hab
  have hmem : ∀ t : Fin (maskToList n (finsetToMask α)).length,
      (maskToList n (finsetToMask α)).get t ∈ α := by
    intro t
    have hm : (maskToList n (finsetToMask α)).get t ∈
        (List.finRange n).filter (fun i => decide (i ∈ α)) := by
      have h1 := List.get_mem (maskToList n (finsetToMask α)) t
      rwa [← maskToList_finsetToMask]
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  exact congrFun (Finset.orderEmbOfFin_unique hlen.symm hmem hmono) k

/-- Submatrix from two lists of indices of equal length. -/
def submatList {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (l₁ l₂ : List (Fin n)) (h : l₁.length = l₂.length) :
    Matrix (Fin l₁.length) (Fin l₁.length) R :=
  fun i j => M (l₁.get i) (l₂.get (Fin.cast h j))

lemma submatList_eq_submat {R : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (α β : Finset (Fin n)) (h : α.card = β.card) :
    let l₁ := maskToList n (finsetToMask α)
    let l₂ := maskToList n (finsetToMask β)
    have hl : l₁.length = l₂.length := by rw [maskToList_length, maskToList_length, h]
    Matrix.reindex (finCongr (maskToList_length α)) (finCongr (maskToList_length α))
      (submatList M l₁ l₂ hl) = submat M α β h := by
  intro l₁ l₂ hl
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, submatList, submat]
  have h1 : l₁.get ((finCongr (maskToList_length α)).symm i) = α.orderEmbOfFin rfl i := by
    rw [maskToList_get_eq_orderEmb]
    exact orderEmbOfFin_cast α (maskToList_length α).symm rfl (maskToList_length α).symm i
  have h2 : l₂.get (Fin.cast hl ((finCongr (maskToList_length α)).symm j)) =
      β.orderEmbOfFin h.symm j := by
    rw [maskToList_get_eq_orderEmb]
    have hcast : Fin.cast hl ((finCongr (maskToList_length α)).symm j) =
        Fin.cast (by rw [maskToList_length, h]) j := Fin.ext rfl
    rw [hcast]
    exact orderEmbOfFin_cast β (maskToList_length β).symm h.symm (by rw [maskToList_length, h]) j
  rw [h1, h2]

lemma minor_int_eq_detZ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (α β : Finset (Fin n)) (h : α.card = β.card) :
    minor (M.map (Int.castRingHom ℝ)) α β h =
      ((detZ (submatList M (maskToList n (finsetToMask α)) (maskToList n (finsetToMask β))
        (by rw [maskToList_length, maskToList_length, h])) : ℤ) : ℝ) := by
  let l₁ := maskToList n (finsetToMask α)
  let l₂ := maskToList n (finsetToMask β)
  have hl : l₁.length = l₂.length := by rw [maskToList_length, maskToList_length, h]
  have hsub := submatList_eq_submat (M.map (Int.castRingHom ℝ)) α β h
  unfold minor
  rw [← hsub, Matrix.det_reindex_self]
  have hmap : submatList (M.map (Int.castRingHom ℝ)) l₁ l₂ hl =
      (Int.castRingHom ℝ).mapMatrix (submatList M l₁ l₂ hl) := rfl
  rw [hmap, ← RingHom.map_det, detZ_eq_det]
  rfl

lemma principalMinor_int_eq_detZ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (α : Finset (Fin n)) :
    principalMinor (M.map (Int.castRingHom ℝ)) α =
      ((detZ (submatList M (maskToList n (finsetToMask α)) (maskToList n (finsetToMask α)) rfl) : ℤ) : ℝ) :=
  minor_int_eq_detZ M α α rfl

lemma charpoly_principal_eq_list {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (α : Finset (Fin n)) (x : ℝ) :
    (principalSubmatrix (M.map (Int.castRingHom ℝ)) α).charpoly.eval x =
      polyEval (charpolyList (submatList M (maskToList n (finsetToMask α))
        (maskToList n (finsetToMask α)) rfl)) x := by
  have hsub := submatList_eq_submat (M.map (Int.castRingHom ℝ)) α α rfl
  have hps : principalSubmatrix (M.map (Int.castRingHom ℝ)) α =
      submat (M.map (Int.castRingHom ℝ)) α α rfl := rfl
  rw [hps, ← hsub, Matrix.charpoly_reindex]
  have hmap : submatList (M.map (Int.castRingHom ℝ))
      (maskToList n (finsetToMask α)) (maskToList n (finsetToMask α)) rfl =
      (submatList M (maskToList n (finsetToMask α)) (maskToList n (finsetToMask α)) rfl).map
        (Int.castRingHom ℝ) := rfl
  rw [hmap, polyEval_charpolyList]

/-- Soundness checker for Strict GKK over all bitmasks `m < 2^n`. -/
def checkAllMasks (k : ℕ) (P : ℕ → Bool) : Bool :=
  match k with
  | 0 => true
  | m + 1 => P m && checkAllMasks m P

lemma checkAllMasks_sound (P : ℕ → Bool) :
    ∀ k : ℕ, checkAllMasks k P = true → ∀ m < k, P m = true
  | 0, _, _, hm => by omega
  | k + 1, h, m, hm => by
    simp only [checkAllMasks, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
    · exact checkAllMasks_sound P k h.2 m hlt
    · exact h.1

def checkStrictGKK (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  let N := 2 ^ n
  checkAllMasks N (fun m =>
    let l := maskToList n m
    decide (0 < detZ (submatList M l l rfl))) &&
  checkAllMasks N (fun m₁ =>
    let l₁ := maskToList n m₁
    checkAllMasks N (fun m₂ =>
      let l₂ := maskToList n m₂
      if hlen : l₁.length = l₂.length then
        let lint := maskToList n (m₁ &&& m₂)
        if l₁.length - lint.length = 1 then
          decide (0 < detZ (submatList M l₁ l₂ hlen) * detZ (submatList M l₂ l₁ hlen.symm))
        else true
      else true))

private lemma testBit_eq_decide_mod2 (m k : ℕ) :
    m.testBit k = decide ((m >>> k) % 2 = 1) := by
  rw [Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> k) with h | h <;> simp [h]

private lemma testBit_false_of_lt_two_pow {m k : ℕ} (h : m < 2 ^ k) :
    m.testBit k = false := by
  rw [testBit_eq_decide_mod2, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  decide

private lemma finsetToMask_inter {n : ℕ} (α β : Finset (Fin n)) :
    finsetToMask (α ∩ β) = finsetToMask α &&& finsetToMask β := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  have htb : ∀ (s : Finset (Fin n)), (finsetToMask s).testBit k =
      if hk : k < n then decide (⟨k, hk⟩ ∈ s) else false := by
    intro s
    by_cases hk : k < n
    · rw [dif_pos hk, testBit_eq_decide_mod2]
      unfold finsetToMask
      rw [sum_pow_two_testBit s ⟨k, hk⟩]
      by_cases hm : (⟨k, hk⟩ : Fin n) ∈ s <;> simp [hm]
    · rw [dif_neg hk, testBit_false_of_lt_two_pow]
      exact lt_of_lt_of_le (finsetToMask_lt s) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [htb (α ∩ β), htb α, htb β]
  by_cases hk : k < n
  · simp [hk, Finset.mem_inter]
  · simp [hk]

theorem checkStrictGKK_sound (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ)
    (hcheck : checkStrictGKK n M = true) :
    IsStrictGKK (M.map (Int.castRingHom ℝ)) := by
  simp only [checkStrictGKK, Bool.and_eq_true] at hcheck
  refine ⟨?_, ?_⟩
  · intro α
    rw [principalMinor_int_eq_detZ]
    have hm := checkAllMasks_sound _ (2 ^ n) hcheck.1 (finsetToMask α) (finsetToMask_lt α)
    have hpos : (0 : ℤ) < detZ (submatList M (maskToList n (finsetToMask α))
        (maskToList n (finsetToMask α)) rfl) := of_decide_eq_true hm
    exact_mod_cast hpos
  · intro α β hcard hdisp
    rw [minor_int_eq_detZ M α β hcard, minor_int_eq_detZ M β α hcard.symm]
    have hm1 := checkAllMasks_sound _ (2 ^ n) hcheck.2 (finsetToMask α) (finsetToMask_lt α)
    have hm2 := checkAllMasks_sound _ (2 ^ n) hm1 (finsetToMask β) (finsetToMask_lt β)
    have hlen : (maskToList n (finsetToMask α)).length = (maskToList n (finsetToMask β)).length := by
      rw [maskToList_length, maskToList_length, hcard]
    have hdisp' : (maskToList n (finsetToMask α)).length -
        (maskToList n (finsetToMask α &&& finsetToMask β)).length = 1 := by
      rw [← finsetToMask_inter, maskToList_length, maskToList_length, hdisp]
    simp only [dif_pos hlen, if_pos hdisp', decide_eq_true_eq] at hm2
    exact_mod_cast hm2

/-! ## Section 4: Taylor-at-`a` + IVT Soundness Checker for `IsTauMatrix` -/

/-- Check that every coefficient of `List ℤ` is nonnegative. -/
def allNonnegList : List ℤ → Bool
  | [] => true
  | a :: rest => decide (0 ≤ a) && allNonnegList rest

/-- Check that a `List ℤ` polynomial has strictly positive constant term and all
other coefficients nonnegative (robust to trailing zeros from `polyMul`). -/
def posConstNonneg : List ℤ → Bool
  | [] => false
  | a :: rest => decide (0 < a) && allNonnegList rest

lemma polyEval_nonneg_of_allNonneg {p : List ℤ} (hp : allNonnegList p = true) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ polyEval p t := by
  induction p with
  | nil => simp [polyEval]
  | cons a rest ih =>
    simp only [allNonnegList, Bool.and_eq_true, decide_eq_true_eq] at hp
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hp.1
    have hr : 0 ≤ polyEval rest t := ih hp.2
    simp only [polyEval]
    nlinarith

lemma polyEval_pos_of_posConstNonneg {p : List ℤ} (hp : posConstNonneg p = true) {t : ℝ} (ht : 0 ≤ t) :
    0 < polyEval p t := by
  cases p with
  | nil => simp [posConstNonneg] at hp
  | cons a rest =>
    simp only [posConstNonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hp.1
    have hr : 0 ≤ polyEval rest t := polyEval_nonneg_of_allNonneg hp.2 ht
    simp only [polyEval]
    nlinarith

/-- `shiftedNegPoly k p lo` represents `(-1)^k * p(lo - t)` as a polynomial in `t`. -/
def shiftedNegPoly (k : ℕ) (p : List ℤ) (lo : ℤ) : List ℤ :=
  let q := polyComp p [lo, -1]
  if k % 2 = 0 then q else polyNeg q

lemma polyEval_shiftedNegPoly (k : ℕ) (p : List ℤ) (lo : ℤ) (x : ℝ) :
    polyEval (shiftedNegPoly k p lo) ((lo : ℝ) - x) =
      (-1 : ℝ) ^ k * polyEval p x := by
  unfold shiftedNegPoly
  have hcomp : polyEval (polyComp p [lo, -1]) ((lo : ℝ) - x) = polyEval p x := by
    rw [polyEval_polyComp]
    have harg : polyEval [lo, -1] ((lo : ℝ) - x) = x := by
      simp only [polyEval, Int.cast_neg, Int.cast_one, mul_zero, add_zero]; ring
    rw [harg]
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hmod : (r + r) % 2 = 0 := by omega
    have hpow : (-1 : ℝ) ^ (r + r) = 1 := by
      rw [show r + r = 2 * r by omega, pow_mul]; norm_num
    simp only [hmod, ↓reduceIte, hpow, one_mul, hcomp]
  · have hmod : ¬ (2 * r + 1) % 2 = 0 := by omega
    have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    simp only [hmod, ↓reduceIte, hpow, polyEval_polyNeg, hcomp]
    ring

/-- If `posConstNonneg (shiftedNegPoly k p lo) = true`, then `polyEval p x ≠ 0` for all `x ≤ lo`. -/
lemma no_root_le_of_shiftedNeg {k : ℕ} {p : List ℤ} {lo : ℤ}
    (hpos : posConstNonneg (shiftedNegPoly k p lo) = true) {x : ℝ} (hx : x ≤ (lo : ℝ)) :
    polyEval p x ≠ 0 := by
  have ht : 0 ≤ (lo : ℝ) - x := by linarith
  have hval := polyEval_pos_of_posConstNonneg hpos ht
  rw [polyEval_shiftedNegPoly] at hval
  intro hzero
  rw [hzero, mul_zero] at hval
  exact lt_irrefl 0 hval

/-- Computable certificate verifier for `IsTauMatrix` on an integer matrix `M`
using integer isolating intervals `cert m = (lo, hi)` for each nonempty mask `1 ≤ m < 2^n`. -/
def checkTauCert (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (cert : ℕ → ℤ × ℤ) : Bool :=
  let N := 2 ^ n
  checkAllMasks N (fun m =>
    if m = 0 then true
    else
      let l := maskToList n m
      let k := l.length
      let cp := charpolyList (submatList M l l rfl)
      let lo := (cert m).1
      let hi := (cert m).2
      if k = 1 then
        decide (0 ≤ lo) && decide (lo = hi) && decide (polyEval cp lo = 0)
      else
        decide (0 ≤ lo) && decide (lo < hi) &&
        posConstNonneg (shiftedNegPoly k cp lo) &&
        decide (polyEval cp lo * polyEval cp hi < 0)) &&
  checkAllMasks N (fun m =>
    if m = 0 then true
    else
      let hi_m := (cert m).2
      checkAllMasks N (fun msub =>
        if msub = 0 then true
        else if (msub &&& m == msub) && (msub != m) then
          let lo_sub := (cert msub).1
          decide (hi_m ≤ lo_sub)
        else true))

private lemma polyEval_int_cast (p : List ℤ) (a : ℤ) :
    ((polyEval (R := ℤ) p a : ℤ) : ℝ) = polyEval (R := ℝ) p (a : ℝ) := by
  induction p with
  | nil => simp [polyEval]
  | cons c rest ih => simp [polyEval, ih]

private lemma finsetToMask_pos {n : ℕ} {α : Finset (Fin n)} (hα : α.Nonempty) :
    finsetToMask α ≠ 0 := by
  rcases hα with ⟨i, hi⟩
  have hle : 2 ^ i.1 ≤ finsetToMask α := by
    unfold finsetToMask
    exact Finset.single_le_sum (f := fun j : Fin n => 2 ^ j.1) (fun _ _ => Nat.zero_le _) hi
  have hpos := Nat.two_pow_pos i.1
  omega

private lemma finsetToMask_inj {n : ℕ} {α β : Finset (Fin n)}
    (h : finsetToMask α = finsetToMask β) : α = β := by
  ext i
  have h1 := sum_pow_two_testBit α i
  have h2 := sum_pow_two_testBit β i
  change (finsetToMask α >>> i.1) % 2 = _ at h1
  change (finsetToMask β >>> i.1) % 2 = _ at h2
  rw [h] at h1
  by_cases ha : i ∈ α <;> by_cases hb : i ∈ β <;> simp_all

theorem checkTauCert_sound (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ)
    (cert : ℕ → ℤ × ℤ)
    (hP : IsPMatrix (M.map (Int.castRingHom ℝ)))
    (hcheck : checkTauCert n M cert = true) :
    IsTauMatrix (M.map (Int.castRingHom ℝ)) ∧
    ∀ (α : Finset (Fin n)) (hα : α.Nonempty) (r : ℝ),
      IsMinRealEig (principalSubmatrix (M.map (Int.castRingHom ℝ)) α) r →
      ((cert (finsetToMask α)).1 : ℝ) ≤ r ∧ r ≤ ((cert (finsetToMask α)).2 : ℝ) := by
  simp only [checkTauCert, Bool.and_eq_true] at hcheck
  set A := M.map (Int.castRingHom ℝ)
  -- For every nonempty α, extract a real root in [lo, hi] and show no real root < lo:
  have hbounds : ∀ (α : Finset (Fin n)), α.Nonempty →
      ∃ r : ℝ, IsMinRealEig (principalSubmatrix A α) r ∧
        ((cert (finsetToMask α)).1 : ℝ) ≤ r ∧ r ≤ ((cert (finsetToMask α)).2 : ℝ) := by
    intro α hα
    set m := finsetToMask α
    have hm_ne : m ≠ 0 := finsetToMask_pos hα
    have hm_lt : m < 2 ^ n := finsetToMask_lt α
    have hc := checkAllMasks_sound _ (2 ^ n) hcheck.1 m hm_lt
    simp only [if_neg hm_ne] at hc
    set p := (principalSubmatrix A α).charpoly
    have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hp_eval : ∀ x : ℝ, p.eval x =
        polyEval (charpolyList (submatList M (maskToList n m) (maskToList n m) rfl)) x := fun x =>
      charpoly_principal_eq_list M α x
    have hlo_hi_root : (∃ r₀ : ℝ, ((cert m).1 : ℝ) ≤ r₀ ∧ r₀ ≤ ((cert m).2 : ℝ) ∧ p.IsRoot r₀) ∧
        (∀ x : ℝ, p.IsRoot x → ((cert m).1 : ℝ) ≤ x) := by
      by_cases hk : (maskToList n m).length = 1
      · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨_, hlo_eq⟩, hrootZ⟩
        have hrootR : p.IsRoot ((cert m).1 : ℝ) := by
          rw [Polynomial.IsRoot, hp_eval, ← polyEval_int_cast, hrootZ, Int.cast_zero]
        refine ⟨⟨((cert m).1 : ℝ), le_rfl, by rw [hlo_eq], hrootR⟩, ?_⟩
        -- p is monic of degree 1, so its unique root is (cert m).1
        intro x hx
        have hdeg : p.natDegree = 1 := by
          have := Matrix.charpoly_natDegree_eq_dim (principalSubmatrix A α)
          simpa [p, Fintype.card_fin, ← maskToList_length α, m, hk] using this
        have hlin : p = Polynomial.X - Polynomial.C ((cert m).1 : ℝ) := by
          have hdvd : Polynomial.X - Polynomial.C ((cert m).1 : ℝ) ∣ p :=
            Polynomial.dvd_iff_isRoot.mpr hrootR
          rcases hdvd with ⟨q, hq⟩
          have hq_monic : q.Monic := by
            have hpm : p.Monic := Matrix.charpoly_monic (principalSubmatrix A α)
            rw [hq] at hpm
            exact (Polynomial.monic_X_sub_C _).of_mul_monic_left hpm
          have hq_deg : q.natDegree = 0 := by
            have h1 := congrArg Polynomial.natDegree hq
            rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq_monic.ne_zero,
                Polynomial.natDegree_X_sub_C] at h1
            omega
          have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
          rw [hq, hq1, mul_one]
        rw [Polynomial.IsRoot, hlin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_eq_zero] at hx
        linarith
      · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨_, hlt⟩, hshift⟩, hprod⟩
        have hltR : ((cert m).1 : ℝ) < ((cert m).2 : ℝ) := by exact_mod_cast hlt
        have hprodR : p.eval ((cert m).1 : ℝ) * p.eval ((cert m).2 : ℝ) < 0 := by
          rw [hp_eval, hp_eval, ← polyEval_int_cast, ← polyEval_int_cast]
          exact_mod_cast hprod
        have hroot_ex : ∃ r₀ : ℝ, ((cert m).1 : ℝ) ≤ r₀ ∧ r₀ ≤ ((cert m).2 : ℝ) ∧ p.IsRoot r₀ := by
          have hcont : ContinuousOn (fun x : ℝ => p.eval x) (Set.Icc ((cert m).1 : ℝ) ((cert m).2 : ℝ)) :=
            p.continuous.continuousOn
          by_cases hfa : p.eval ((cert m).1 : ℝ) ≤ 0
          · have hfb : 0 ≤ p.eval ((cert m).2 : ℝ) := by nlinarith
            have hmem : (0 : ℝ) ∈ Set.Icc (p.eval ((cert m).1 : ℝ)) (p.eval ((cert m).2 : ℝ)) :=
              ⟨hfa, hfb⟩
            rcases intermediate_value_Icc (le_of_lt hltR) hcont hmem with ⟨r₀, ⟨hr1, hr2⟩, hr0⟩
            exact ⟨r₀, hr1, hr2, hr0⟩
          · push_neg at hfa
            have hfb : p.eval ((cert m).2 : ℝ) ≤ 0 := by nlinarith
            have hmem : (0 : ℝ) ∈ Set.Icc (p.eval ((cert m).2 : ℝ)) (p.eval ((cert m).1 : ℝ)) :=
              ⟨hfb, le_of_lt hfa⟩
            rcases intermediate_value_Icc' (le_of_lt hltR) hcont hmem with ⟨r₀, ⟨hr1, hr2⟩, hr0⟩
            exact ⟨r₀, hr1, hr2, hr0⟩
        refine ⟨hroot_ex, ?_⟩
        intro x hx
        by_contra hlt_x
        push_neg at hlt_x
        have hne := no_root_le_of_shiftedNeg hshift (le_of_lt hlt_x)
        rw [Polynomial.IsRoot, hp_eval] at hx
        exact hne hx
    -- Now pick the exact minimum of the finite nonempty set of real roots of p:
    rcases hlo_hi_root.1 with ⟨r₀, _, hr₀_hi, hr₀_root⟩
    have hne_roots : p.roots.toFinset.Nonempty :=
      ⟨r₀, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hr₀_root)⟩
    set r := p.roots.toFinset.min' hne_roots
    have hr_root : p.IsRoot r :=
      (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne_roots))
    have hr_min : IsMinRealEig (principalSubmatrix A α) r :=
      ⟨hr_root, fun x hx => Finset.min'_le _ x (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hx))⟩
    exact ⟨r, hr_min, hlo_hi_root.2 r hr_root, le_trans (hr_min.2 r₀ hr₀_root) hr₀_hi⟩
  -- Assemble the `IsTauMatrix` witness using Classical.choose:
  choose l hl_eig hl_lo hl_hi using fun α : {s : Finset (Fin n) // s.Nonempty} => hbounds α.1 α.2
  refine ⟨⟨hP, ⟨l, hl_eig, ?_, ?_⟩⟩, ?_⟩
  · intro α β hsub
    by_cases heq : β.1 = α.1
    · have hsubeq : β = α := Subtype.ext heq
      rw [hsubeq]
    · have hm := checkAllMasks_sound _ (2 ^ n) hcheck.2 (finsetToMask α.1) (finsetToMask_lt α.1)
      simp only [if_neg (finsetToMask_pos α.2)] at hm
      have hms := checkAllMasks_sound _ (2 ^ n) hm (finsetToMask β.1) (finsetToMask_lt β.1)
      have hband : (finsetToMask β.1 &&& finsetToMask α.1 == finsetToMask β.1) = true := by
        rw [beq_iff_eq, ← finsetToMask_inter, Finset.inter_eq_left.mpr hsub]
      have hbne : (finsetToMask β.1 != finsetToMask α.1) = true :=
        bne_iff_ne.mpr (fun h => heq (finsetToMask_inj h))
      simp [finsetToMask_pos β.2, hband, hbne] at hms
      have hgap : ((cert (finsetToMask α.1)).2 : ℝ) ≤ ((cert (finsetToMask β.1)).1 : ℝ) := by
        exact_mod_cast hms
      exact le_trans (hl_hi α) (le_trans hgap (hl_lo β))
  · intro α
    have hm := checkAllMasks_sound _ (2 ^ n) hcheck.1 (finsetToMask α.1) (finsetToMask_lt α.1)
    simp only [if_neg (finsetToMask_pos α.2)] at hm
    have hlo0 : (0 : ℤ) ≤ (cert (finsetToMask α.1)).1 := by
      by_cases hk : (maskToList n (finsetToMask α.1)).length = 1
      · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.1
      · simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.1.1
    exact le_trans (by exact_mod_cast hlo0) (hl_lo α)
  · intro α hα r hr
    have heq : r = l ⟨α, hα⟩ := hr.unique (hl_eig ⟨α, hα⟩)
    rw [heq]
    exact ⟨hl_lo ⟨α, hα⟩, hl_hi ⟨α, hα⟩⟩

/-! ## Section 5: Vieta + IVT Complex-Root Engine (Stability, Instability, and Varga Violation) -/

private lemma eval_zero_prod_X_sub_C (s : Multiset ℂ) :
    (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval 0 = (-1 : ℂ) ^ s.card * s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, ih,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Multiset.card_cons, Multiset.prod_cons, pow_succ]
    ring

private lemma natDegree_prod_X_sub_C (s : Multiset ℂ) :
    (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hm : (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)
    rw [Multiset.map_cons, Multiset.prod_cons,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hm.ne_zero,
        Polynomial.natDegree_X_sub_C, ih, Multiset.card_cons]
    omega

private lemma coeff_sub_one_prod_X_sub_C (s : Multiset ℂ) (hs : 1 ≤ s.card) :
    (s.map (fun r => Polynomial.X - Polynomial.C r)).prod.coeff (s.card - 1) = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons]
    simp only [Nat.add_sub_cancel]
    set Q := (s.map (fun r => Polynomial.X - Polynomial.C r)).prod
    have hQm : Q.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)
    have hQd : Q.natDegree = s.card := natDegree_prod_X_sub_C s
    have hlead : Q.coeff s.card = 1 := by rw [← hQd]; exact hQm.leadingCoeff
    cases hc : s.card with
    | zero =>
      have hs_empty : s = 0 := Multiset.card_eq_zero.mp hc
      subst hs_empty
      simp [Q]
    | succ m =>
      have hs1 : 1 ≤ s.card := by omega
      have hcoeff : ((Polynomial.X - Polynomial.C a) * Q).coeff (m + 1) =
          Q.coeff m - a * Q.coeff (m + 1) := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hcoeff, ← hc, hlead, show m = s.card - 1 by omega, ih hs1]
      ring

private lemma real_poly_vieta_complex {p : Polynomial ℝ} (hm : p.Monic) (hd : 1 ≤ p.natDegree) :
    let pC := p.map (algebraMap ℝ ℂ)
    pC.roots.card = p.natDegree ∧
    pC.roots.sum = -(p.coeff (p.natDegree - 1) : ℂ) ∧
    pC.roots.prod = (-1 : ℂ) ^ p.natDegree * (p.coeff 0 : ℂ) := by
  intro pC
  have hmC : pC.Monic := hm.map (algebraMap ℝ ℂ)
  have hdC : pC.natDegree = p.natDegree := hm.natDegree_map (algebraMap ℝ ℂ)
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hcard : pC.roots.card = p.natDegree := by
    rw [← hdC, ← Polynomial.splits_iff_card_roots]
    exact hsplits
  have hprod : (pC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod = pC :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmC (hcard.trans hdC.symm)
  refine ⟨hcard, ?_, ?_⟩
  · have hsum := coeff_sub_one_prod_X_sub_C pC.roots (by omega)
    rw [hprod, hcard] at hsum
    have hc : pC.coeff (p.natDegree - 1) = (p.coeff (p.natDegree - 1) : ℂ) := by
      simp [pC]
    rw [hc] at hsum
    rw [hsum, neg_neg]
  · have hev := eval_zero_prod_X_sub_C pC.roots
    rw [hprod, hcard] at hev
    have hc0 : pC.eval 0 = (p.coeff 0 : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [pC]
    rw [hc0] at hev
    have hpow : (-1 : ℂ) ^ p.natDegree * (-1 : ℂ) ^ p.natDegree = 1 := by
      rw [← mul_pow]; norm_num
    calc pC.roots.prod = 1 * pC.roots.prod := (one_mul _).symm
      _ = (-1 : ℂ) ^ p.natDegree * ((-1 : ℂ) ^ p.natDegree * pC.roots.prod) := by
          rw [← mul_assoc, hpow]
      _ = (-1 : ℂ) ^ p.natDegree * (p.coeff 0 : ℂ) := by rw [← hev]

private lemma aeval_ofReal (p : Polynomial ℝ) (r : ℝ) :
    Polynomial.aeval (r : ℂ) p = ((p.eval r : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, Polynomial.eval_add, ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private lemma aeval_conj_zero {p : Polynomial ℝ} {z : ℂ}
    (hz : Polynomial.aeval z p = 0) : Polynomial.aeval (star z) p = 0 := by
  have hstar : ∀ q : Polynomial ℝ, star (Polynomial.aeval z q) = Polynomial.aeval (star z) q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b iha ihb => simp [map_add, iha, ihb]
    | monomial n a => simp [Polynomial.aeval_monomial]
  have h := congrArg star hz
  rw [star_zero, hstar] at h
  exact h

private lemma root_mem_complex_roots {p : Polynomial ℝ} (hm : p.Monic) {z : ℂ} :
    z ∈ (p.map (algebraMap ℝ ℂ)).roots ↔ Polynomial.aeval z p = 0 := by
  have hne : (p.map (algebraMap ℝ ℂ)) ≠ 0 := (hm.map (algebraMap ℝ ℂ)).ne_zero
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private lemma ivt_root_in_Ioo {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) :
    ∃ r : ℝ, a < r ∧ r < b ∧ p.IsRoot r := by
  have hcont : ContinuousOn (fun x : ℝ => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  have ha_ne : p.eval a ≠ 0 := fun h => by rw [h, zero_mul] at hsign; exact lt_irrefl 0 hsign
  have hb_ne : p.eval b ≠ 0 := fun h => by rw [h, mul_zero] at hsign; exact lt_irrefl 0 hsign
  rcases lt_or_gt_of_ne ha_ne with hfa | hfa
  · have hfb : 0 < p.eval b := by nlinarith
    rcases intermediate_value_Icc (le_of_lt hab) hcont ⟨le_of_lt hfa, le_of_lt hfb⟩ with
      ⟨r, ⟨hr1, hr2⟩, hr0⟩
    refine ⟨r, lt_of_le_of_ne hr1 (fun h => ha_ne (h ▸ hr0)),
      lt_of_le_of_ne hr2 (fun h => hb_ne (h.symm ▸ hr0)), hr0⟩
  · have hfb : p.eval b < 0 := by nlinarith
    rcases intermediate_value_Icc' (le_of_lt hab) hcont ⟨le_of_lt hfb, le_of_lt hfa⟩ with
      ⟨r, ⟨hr1, hr2⟩, hr0⟩
    refine ⟨r, lt_of_le_of_ne hr1 (fun h => ha_ne (h ▸ hr0)),
      lt_of_le_of_ne hr2 (fun h => hb_ne (h.symm ▸ hr0)), hr0⟩

/-- **Degree-4 positive stability via 2 IVT real roots + no root ≤ 0 + Vieta sum > 0.** -/
theorem degree4_poly_positive_stable {p : Polynomial ℝ} (hm : p.Monic) (hd : p.natDegree = 4)
    (hno_neg : ∀ x : ℝ, x ≤ 0 → p.eval x ≠ 0)
    {r₁ r₂ : ℝ} (hr₁_pos : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr₁_root : p.IsRoot r₁) (hr₂_root : p.IsRoot r₂)
    (hsum_pos : r₁ + r₂ < -p.coeff 3) :
    ∀ z : ℂ, Polynomial.aeval z p = 0 → 0 < z.re := by
  have hvieta := real_poly_vieta_complex hm (by omega)
  rw [hd] at hvieta
  set pC := p.map (algebraMap ℝ ℂ)
  have hmem : ∀ r : ℝ, p.IsRoot r → (r : ℂ) ∈ pC.roots := fun r hr =>
    (root_mem_complex_roots hm).mpr (by rw [aeval_ofReal]; exact_mod_cast hr)
  have hmem1 := hmem r₁ hr₁_root
  have hmem2 := hmem r₂ hr₂_root
  have hne12 : (r₂ : ℂ) ≠ (r₁ : ℂ) := by exact_mod_cast (ne_of_gt hr₁₂)
  set s₁ := pC.roots.erase (r₁ : ℂ)
  have hs₁ : pC.roots = (r₁ : ℂ) ::ₘ s₁ := (Multiset.cons_erase hmem1).symm
  have hmem2' : (r₂ : ℂ) ∈ s₁ := (Multiset.mem_cons.mp (hs₁ ▸ hmem2)).resolve_left hne12
  set rem := s₁.erase (r₂ : ℂ)
  have hrem : pC.roots = (r₁ : ℂ) ::ₘ (r₂ : ℂ) ::ₘ rem := by
    rw [hs₁, Multiset.cons_erase hmem2']
  have hcard_rem : rem.card = 2 := by
    have := congrArg Multiset.card hrem
    simp [hvieta.1] at this; omega
  rcases Multiset.card_eq_two.mp hcard_rem with ⟨z₁, z₂, hzrem⟩
  rw [hzrem] at hrem
  have hsumC : (r₁ : ℂ) + (r₂ : ℂ) + z₁ + z₂ = -(p.coeff 3 : ℂ) := by
    have h := hvieta.2.1
    rw [hrem] at h
    simpa [add_assoc] using h
  have hall_z : ∀ u ∈ pC.roots, u = r₁ ∨ u = r₂ ∨ u = z₁ ∨ u = z₂ := by
    intro u hu; rw [hrem] at hu
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hu
    simpa [or_assoc] using hu
  have hcheck_rem : ∀ w₁ w₂ : ℂ, w₁ + w₂ = -(p.coeff 3 : ℂ) - r₁ - r₂ →
      w₁ ∈ pC.roots →
      (∀ u ∈ pC.roots, u = r₁ ∨ u = r₂ ∨ u = w₁ ∨ u = w₂) →
      0 < w₁.re := by
    intro w₁ w₂ hwsum hw1mem hall
    by_cases him : w₁.im = 0
    · have hw1R : w₁ = (w₁.re : ℂ) := Complex.ext rfl (by simp [him])
      have hrootR : p.eval w₁.re = 0 := by
        have h3 := (root_mem_complex_roots hm).mp hw1mem
        rw [hw1R, aeval_ofReal] at h3
        exact_mod_cast h3
      by_contra hle
      push_neg at hle
      exact hno_neg w₁.re hle hrootR
    · have hconj : star w₁ ∈ pC.roots :=
        (root_mem_complex_roots hm).mpr (aeval_conj_zero ((root_mem_complex_roots hm).mp hw1mem))
      have hne_r1 : star w₁ ≠ (r₁ : ℂ) := fun h => him (by
        have := congrArg Complex.im h; simp at this; linarith)
      have hne_r2 : star w₁ ≠ (r₂ : ℂ) := fun h => him (by
        have := congrArg Complex.im h; simp at this; linarith)
      have hne_w1 : star w₁ ≠ w₁ := fun h => him (by
        have := congrArg Complex.im h; simp at this; linarith)
      have hw2_eq : w₂ = star w₁ := by
        rcases hall (star w₁) hconj with h | h | h | h
        · exact absurd h hne_r1
        · exact absurd h hne_r2
        · exact absurd h hne_w1
        · exact h.symm
      have hre := congrArg Complex.re hwsum
      rw [hw2_eq] at hre
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.sub_re,
        Complex.neg_re, Complex.ofReal_re] at hre
      linarith
  intro z hz
  have hzmem := hall_z z ((root_mem_complex_roots hm).mpr hz)
  rcases hzmem with rfl | rfl | rfl | rfl
  · simpa using hr₁_pos
  · simp; linarith
  · exact hcheck_rem z z₂ (by linear_combination hsumC)
      (by rw [hrem]; simp) hall_z
  · exact hcheck_rem z z₁ (by linear_combination hsumC)
      (by rw [hrem]; simp) (fun u hu => by
        rcases hall_z u hu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h)))

/-- **Degree-5 instability via 3 distinct real roots whose sum exceeds `-coeff 4`.** -/
theorem degree5_poly_unstable_of_three_roots {p : Polynomial ℝ} (hm : p.Monic) (hd : p.natDegree = 5)
    {r₁ r₂ r₃ : ℝ} (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hr₁_root : p.IsRoot r₁) (hr₂_root : p.IsRoot r₂)
    (hr₃_root : p.IsRoot r₃)
    (hsum_gt : -p.coeff 4 < r₁ + r₂ + r₃) :
    ∃ z : ℂ, Polynomial.aeval z p = 0 ∧ z.re < 0 := by
  have hvieta := real_poly_vieta_complex hm (by omega)
  rw [hd] at hvieta
  set pC := p.map (algebraMap ℝ ℂ)
  have hmem : ∀ r : ℝ, p.IsRoot r → (r : ℂ) ∈ pC.roots := fun r hr =>
    (root_mem_complex_roots hm).mpr (by rw [aeval_ofReal]; exact_mod_cast hr)
  have hmem1 := hmem r₁ hr₁_root
  have hmem2 := hmem r₂ hr₂_root
  have hmem3 := hmem r₃ hr₃_root
  have hne12 : (r₂ : ℂ) ≠ (r₁ : ℂ) := by exact_mod_cast (ne_of_gt hr₁₂)
  have hne13 : (r₃ : ℂ) ≠ (r₁ : ℂ) := by exact_mod_cast (ne_of_gt (lt_trans hr₁₂ hr₂₃))
  have hne23 : (r₃ : ℂ) ≠ (r₂ : ℂ) := by exact_mod_cast (ne_of_gt hr₂₃)
  set s₁ := pC.roots.erase (r₁ : ℂ)
  have hs₁ : pC.roots = (r₁ : ℂ) ::ₘ s₁ := (Multiset.cons_erase hmem1).symm
  have hmem2' : (r₂ : ℂ) ∈ s₁ := (Multiset.mem_cons.mp (hs₁ ▸ hmem2)).resolve_left hne12
  set s₂ := s₁.erase (r₂ : ℂ)
  have hs₂ : pC.roots = (r₁ : ℂ) ::ₘ (r₂ : ℂ) ::ₘ s₂ := by rw [hs₁, Multiset.cons_erase hmem2']
  have hmem3' : (r₃ : ℂ) ∈ s₂ := by
    rw [hs₂, Multiset.mem_cons, Multiset.mem_cons] at hmem3
    exact (hmem3.resolve_left hne13).resolve_left hne23
  set rem := s₂.erase (r₃ : ℂ)
  have hrem : pC.roots = (r₁ : ℂ) ::ₘ (r₂ : ℂ) ::ₘ (r₃ : ℂ) ::ₘ rem := by
    rw [hs₂, Multiset.cons_erase hmem3']
  have hcard_rem : rem.card = 2 := by
    have := congrArg Multiset.card hrem
    simp [hvieta.1] at this; omega
  rcases Multiset.card_eq_two.mp hcard_rem with ⟨z₁, z₂, hzrem⟩
  rw [hzrem] at hrem
  have hsumC : (r₁ : ℂ) + (r₂ : ℂ) + (r₃ : ℂ) + z₁ + z₂ = -(p.coeff 4 : ℂ) := by
    have h := hvieta.2.1; rw [hrem] at h; simpa [add_assoc] using h
  have hre := congrArg Complex.re hsumC
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre
  have hneg : z₁.re + z₂.re < 0 := by linarith
  by_cases hz1 : z₁.re < 0
  · exact ⟨z₁, (root_mem_complex_roots hm).mp (by rw [hrem]; simp), hz1⟩
  · exact ⟨z₂, (root_mem_complex_roots hm).mp (by rw [hrem]; simp), by linarith⟩

/-- **Degree-5 positive stability AND Varga violation (`|arg(λ - r₁)| > π/3 > 3π/10`)
via 3 IVT real roots + Vieta sum & product bounds.** -/
theorem degree5_poly_stable_and_varga_violation {p : Polynomial ℝ} (hm : p.Monic) (hd : p.natDegree = 5)
    {r₁ r₂ r₃ : ℝ} (hr₁_pos : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hr₁_root : p.IsRoot r₁) (hr₂_root : p.IsRoot r₂) (hr₃_root : p.IsRoot r₃)
    (hsum_lo : 2 * r₁ < -p.coeff 4 - (r₁ + r₂ + r₃))
    (hvarga : let α := (-p.coeff 4 - (r₁ + r₂ + r₃)) / 2
              let N := -p.coeff 0 / (r₁ * r₂ * r₃)
              α ^ 2 + 3 * (α - r₁) ^ 2 < N) :
    (∀ z : ℂ, Polynomial.aeval z p = 0 → 0 < z.re) ∧
    (∃ w : ℂ, Polynomial.aeval w p = 0 ∧ Real.pi / 2 - Real.pi / ((5 : ℕ) : ℝ) < |(w - (r₁ : ℂ)).arg|) := by
  have hvieta := real_poly_vieta_complex hm (by omega)
  rw [hd] at hvieta
  set pC := p.map (algebraMap ℝ ℂ)
  have hmem : ∀ r : ℝ, p.IsRoot r → (r : ℂ) ∈ pC.roots := fun r hr =>
    (root_mem_complex_roots hm).mpr (by rw [aeval_ofReal]; exact_mod_cast hr)
  have hmem1 := hmem r₁ hr₁_root
  have hmem2 := hmem r₂ hr₂_root
  have hmem3 := hmem r₃ hr₃_root
  have hne12 : (r₂ : ℂ) ≠ (r₁ : ℂ) := by exact_mod_cast (ne_of_gt hr₁₂)
  have hne13 : (r₃ : ℂ) ≠ (r₁ : ℂ) := by exact_mod_cast (ne_of_gt (lt_trans hr₁₂ hr₂₃))
  have hne23 : (r₃ : ℂ) ≠ (r₂ : ℂ) := by exact_mod_cast (ne_of_gt hr₂₃)
  set s₁ := pC.roots.erase (r₁ : ℂ)
  have hs₁ : pC.roots = (r₁ : ℂ) ::ₘ s₁ := (Multiset.cons_erase hmem1).symm
  have hmem2' : (r₂ : ℂ) ∈ s₁ := (Multiset.mem_cons.mp (hs₁ ▸ hmem2)).resolve_left hne12
  set s₂ := s₁.erase (r₂ : ℂ)
  have hs₂ : pC.roots = (r₁ : ℂ) ::ₘ (r₂ : ℂ) ::ₘ s₂ := by rw [hs₁, Multiset.cons_erase hmem2']
  have hmem3' : (r₃ : ℂ) ∈ s₂ := by
    rw [hs₂, Multiset.mem_cons, Multiset.mem_cons] at hmem3
    exact (hmem3.resolve_left hne13).resolve_left hne23
  set rem := s₂.erase (r₃ : ℂ)
  have hrem : pC.roots = (r₁ : ℂ) ::ₘ (r₂ : ℂ) ::ₘ (r₃ : ℂ) ::ₘ rem := by
    rw [hs₂, Multiset.cons_erase hmem3']
  have hcard_rem : rem.card = 2 := by
    have := congrArg Multiset.card hrem
    simp [hvieta.1] at this; omega
  rcases Multiset.card_eq_two.mp hcard_rem with ⟨z₁, z₂, hzrem⟩
  rw [hzrem] at hrem
  set c4 : ℝ := p.coeff 4
  set c0 : ℝ := p.coeff 0
  set α : ℝ := (-c4 - (r₁ + r₂ + r₃)) / 2 with hα_def
  set N : ℝ := -c0 / (r₁ * r₂ * r₃)
  have hsum_lo' : 2 * r₁ < -c4 - (r₁ + r₂ + r₃) := hsum_lo
  have hvarga' : α ^ 2 + 3 * (α - r₁) ^ 2 < N := hvarga
  have hα_gt_r1 : r₁ < α := by linarith [hα_def]
  have hα_pos : 0 < α := lt_trans hr₁_pos hα_gt_r1
  have hr2_pos : 0 < r₂ := lt_trans hr₁_pos hr₁₂
  have hr3_pos : 0 < r₃ := lt_trans hr2_pos hr₂₃
  have hprod_pos : 0 < r₁ * r₂ * r₃ := by positivity
  have hsumC : z₁ + z₂ = (2 * α : ℝ) := by
    have h := hvieta.2.1; rw [hrem] at h
    have h' : (r₁ : ℂ) + (r₂ : ℂ) + (r₃ : ℂ) + z₁ + z₂ = -(c4 : ℂ) := by
      simpa [c4, add_assoc] using h
    have h2α : ((2 * α : ℝ) : ℂ) = -(c4 : ℂ) - (r₁ : ℂ) - (r₂ : ℂ) - (r₃ : ℂ) := by
      simp only [α]; push_cast; ring
    rw [h2α]; linear_combination h'
  have hprodC : z₁ * z₂ = (N : ℂ) := by
    have h := hvieta.2.2; rw [hrem] at h
    have h' : (r₁ : ℂ) * (r₂ : ℂ) * (r₃ : ℂ) * (z₁ * z₂) = -(c0 : ℂ) := by
      have hpow : (-1 : ℂ) ^ 5 = -1 := by norm_num
      rw [hpow] at h
      simpa [c0, mul_assoc] using h
    have hne : ((r₁ : ℂ) * (r₂ : ℂ) * (r₃ : ℂ)) ≠ 0 := by
      have : ((r₁ * r₂ * r₃ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hprod_pos)
      simpa [mul_assoc] using this
    apply mul_left_cancel₀ hne
    rw [h']
    simp only [N]
    push_cast
    field_simp [ne_of_gt hr₁_pos, ne_of_gt hr2_pos, ne_of_gt hr3_pos]
  have hz1_im_ne : z₁.im ≠ 0 := by
    intro him1
    have him2 : z₂.im = 0 := by
      have := congrArg Complex.im hsumC; simp [him1] at this; exact this
    have hre_sum : z₁.re + z₂.re = 2 * α := by
      have := congrArg Complex.re hsumC; simpa using this
    have hre_prod : z₁.re * z₂.re = N := by
      have := congrArg Complex.re hprodC
      simp [Complex.mul_re, him1, him2] at this; exact this
    nlinarith [sq_nonneg (z₁.re - z₂.re), sq_nonneg (α - r₁)]
  have hall_z : ∀ u ∈ pC.roots, u = r₁ ∨ u = r₂ ∨ u = r₃ ∨ u = z₁ ∨ u = z₂ := by
    intro u hu; rw [hrem] at hu
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hu
    simpa [or_assoc] using hu
  have hz2_eq : z₂ = star z₁ := by
    have hconj : star z₁ ∈ pC.roots :=
      (root_mem_complex_roots hm).mpr
        (aeval_conj_zero ((root_mem_complex_roots hm).mp (by rw [hrem]; simp)))
    have hne_real : ∀ r : ℝ, star z₁ ≠ (r : ℂ) := fun r h => hz1_im_ne (by
      have := congrArg Complex.im h; simp at this; linarith)
    have hne_self : star z₁ ≠ z₁ := fun h => hz1_im_ne (by
      have := congrArg Complex.im h; simp at this; linarith)
    rcases hall_z (star z₁) hconj with h | h | h | h | h
    · exact absurd h (hne_real r₁)
    · exact absurd h (hne_real r₂)
    · exact absurd h (hne_real r₃)
    · exact absurd h hne_self
    · exact h.symm
  have hz1_re : z₁.re = α := by
    have := congrArg Complex.re hsumC; rw [hz2_eq] at this; simp at this; linarith
  have hz2_re : z₂.re = α := by rw [hz2_eq]; simp [hz1_re]
  have hz1_im_sq : z₁.im ^ 2 = N - α ^ 2 := by
    have := congrArg Complex.re hprodC
    rw [hz2_eq] at this
    simp [Complex.mul_re, hz1_re] at this
    linarith
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases hall_z z ((root_mem_complex_roots hm).mpr hz) with rfl | rfl | rfl | rfl | rfl
    · simpa using hr₁_pos
    · simpa using hr2_pos
    · simpa using hr3_pos
    · rw [hz1_re]; exact hα_pos
    · rw [hz2_re]; exact hα_pos
  · obtain ⟨w, hw_root, hw_re, hw_im_pos, hw_im_sq⟩ :
        ∃ w : ℂ, Polynomial.aeval w p = 0 ∧ w.re = α ∧ 0 < w.im ∧ w.im ^ 2 = N - α ^ 2 := by
      rcases lt_or_gt_of_ne hz1_im_ne with hneg | hpos
      · refine ⟨z₂, (root_mem_complex_roots hm).mp (by rw [hrem]; simp), hz2_re, ?_, ?_⟩
        · rw [hz2_eq]; simp; linarith
        · rw [hz2_eq]; simp [hz1_im_sq]
      · exact ⟨z₁, (root_mem_complex_roots hm).mp (by rw [hrem]; simp), hz1_re, hpos, hz1_im_sq⟩
    set u : ℂ := w - (r₁ : ℂ)
    have hu_re : u.re = α - r₁ := by simp [u, hw_re]
    have hu_im : u.im = w.im := by simp [u]
    have hu_re_pos : 0 < u.re := by linarith
    have hu_im_pos : 0 < u.im := by rw [hu_im]; exact hw_im_pos
    have hu_ne : u ≠ 0 := fun h => ne_of_gt hu_re_pos (by rw [h]; simp)
    have hnorm_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm_gt : 2 * u.re < ‖u‖ := by
      have h1 : (2 * u.re) ^ 2 < ‖u‖ ^ 2 := by
        rw [hnorm_sq, hu_re, hu_im, hw_im_sq]; nlinarith [hvarga']
      nlinarith [norm_nonneg u]
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hcos_lt : Real.cos u.arg < Real.cos (Real.pi / 3) := by
      rw [Complex.cos_arg hu_ne, Real.cos_pi_div_three, div_lt_iff₀ hnorm_pos]
      linarith
    have harg_nonneg : 0 ≤ u.arg := Complex.arg_nonneg_iff.mpr (le_of_lt hu_im_pos)
    have harg_le_pi : u.arg ≤ Real.pi := Complex.arg_le_pi u
    have harg_gt : Real.pi / 3 < u.arg := by
      by_contra hle
      push_neg at hle
      have hanti := Real.strictAntiOn_cos
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hcos_lt; exact lt_irrefl _ hcos_lt
      · have h1 := hanti ⟨harg_nonneg, harg_le_pi⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
        linarith
    refine ⟨w, hw_root, ?_⟩
    rw [abs_of_nonneg harg_nonneg]
    have hpi : Real.pi / 2 - Real.pi / ((5 : ℕ) : ℝ) < Real.pi / 3 := by
      push_cast; linarith [Real.pi_pos]
    linarith

/-! ## Section 6: Block-Diagonal Padding `A ⊕ d I_m` Preserves GKK, `τ`-Matrix, and Stability -/

/-- Block-diagonal padding `padDiag A d = A ⊕ (d • I_m)` of order `k + m`. -/
def padDiag {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ) :
    Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
  fun i j =>
    if hi : i.1 < k then
      if hj : j.1 < k then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if i = j then d else 0

private lemma padDiag_castAdd_castAdd {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ)
    (i j : Fin k) : padDiag (m := m) A d (Fin.castAdd m i) (Fin.castAdd m j) = A i j := by
  simp only [padDiag, Fin.val_castAdd, dif_pos i.2, dif_pos j.2, Fin.eta]

private lemma padDiag_castAdd_natAdd {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ)
    (i : Fin k) (j : Fin m) : padDiag (m := m) A d (Fin.castAdd m i) (Fin.natAdd k j) = 0 := by
  have hnot : ¬ k + j.1 < k := by omega
  simp only [padDiag, Fin.val_castAdd, Fin.val_natAdd, dif_pos i.2, dif_neg hnot]

private lemma padDiag_natAdd_castAdd {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ)
    (i : Fin m) (j : Fin k) : padDiag (m := m) A d (Fin.natAdd k i) (Fin.castAdd m j) = 0 := by
  have hnot : ¬ k + i.1 < k := by omega
  have hne : Fin.natAdd k i ≠ Fin.castAdd m j := by
    intro h; have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
  simp only [padDiag, Fin.val_natAdd, dif_neg hnot, if_neg hne]

private lemma padDiag_natAdd_natAdd {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ)
    (i j : Fin m) : padDiag (m := m) A d (Fin.natAdd k i) (Fin.natAdd k j) = if i = j then d else 0 := by
  have hnot : ¬ k + i.1 < k := by omega
  have hiff : Fin.natAdd k i = Fin.natAdd k j ↔ i = j :=
    ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; omega),
     fun h => h ▸ rfl⟩
  simp only [padDiag, Fin.val_natAdd, dif_neg hnot, hiff]

private def splitLeft {k m : ℕ} (α : Finset (Fin (k + m))) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => Fin.castAdd m i ∈ α)

private def splitRight {k m : ℕ} (α : Finset (Fin (k + m))) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => Fin.natAdd k j ∈ α)

private lemma split_card {k m : ℕ} (α : Finset (Fin (k + m))) :
    α.card = (splitLeft α).card + (splitRight α).card := by
  have h1 : (splitLeft α).card = (α.filter (fun x : Fin (k + m) => x.1 < k)).card := by
    refine Finset.card_bij (fun i _ => Fin.castAdd m i) ?_ ?_ ?_
    · intro i hi
      simp only [splitLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨hi, i.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.val_castAdd] at hv; exact hv)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxα, hxk⟩
      exact ⟨⟨x.1, hxk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxα⟩,
        Fin.ext rfl⟩
  have h2 : (splitRight α).card = (α.filter (fun x : Fin (k + m) => ¬ x.1 < k)).card := by
    refine Finset.card_bij (fun j _ => Fin.natAdd k j) ?_ ?_ ?_
    · intro j hj
      simp only [splitRight, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨hj, by simp [Fin.val_natAdd]⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.val_natAdd] at hv; omega)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxα, hxk⟩
      have hxge : k ≤ x.1 := Nat.le_of_not_lt hxk
      refine ⟨⟨x.1 - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · convert hxα using 1; apply Fin.ext; simp [Fin.val_natAdd]; omega
      · apply Fin.ext; simp [Fin.val_natAdd]; omega
  rw [h1, h2, Finset.card_filter_add_card_filter_not]

private lemma orderEmb_split {k m : ℕ} (α : Finset (Fin (k + m)))
    (t : Fin ((splitLeft α).card + (splitRight α).card)) :
    α.orderEmbOfFin (split_card α) t =
      if ht : t.1 < (splitLeft α).card then
        Fin.castAdd m ((splitLeft α).orderEmbOfFin rfl ⟨t.1, ht⟩)
      else
        Fin.natAdd k ((splitRight α).orderEmbOfFin rfl ⟨t.1 - (splitLeft α).card, by omega⟩) := by
  let f : Fin ((splitLeft α).card + (splitRight α).card) → Fin (k + m) := fun u =>
    if hu : u.1 < (splitLeft α).card then
      Fin.castAdd m ((splitLeft α).orderEmbOfFin rfl ⟨u.1, hu⟩)
    else
      Fin.natAdd k ((splitRight α).orderEmbOfFin rfl ⟨u.1 - (splitLeft α).card, by omega⟩)
  have hmem : ∀ u, f u ∈ α := by
    intro u
    by_cases hu : u.1 < (splitLeft α).card
    · simp only [f, dif_pos hu]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (splitLeft α) rfl ⟨u.1, hu⟩)).2
    · simp only [f, dif_neg hu]
      exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (splitRight α) rfl
        ⟨u.1 - (splitLeft α).card, by omega⟩)).2
  have hmono : StrictMono f := by
    intro a b hab
    by_cases ha : a.1 < (splitLeft α).card <;> by_cases hb : b.1 < (splitLeft α).card
    · simp only [f, dif_pos ha, dif_pos hb, Fin.lt_iff_val_lt_val, Fin.val_castAdd]
      exact ((splitLeft α).orderEmbOfFin rfl).strictMono (show (⟨a.1, ha⟩ : Fin _) < ⟨b.1, hb⟩ from hab)
    · simp only [f, dif_pos ha, dif_neg hb, Fin.lt_iff_val_lt_val, Fin.val_castAdd, Fin.val_natAdd]
      have := ((splitLeft α).orderEmbOfFin rfl ⟨a.1, ha⟩).2
      omega
    · omega
    · simp only [f, dif_neg ha, dif_neg hb, Fin.lt_iff_val_lt_val, Fin.val_natAdd]
      have hlt : (⟨a.1 - (splitLeft α).card, by omega⟩ : Fin (splitRight α).card) <
          ⟨b.1 - (splitLeft α).card, by omega⟩ := by
        simp only [Fin.lt_iff_val_lt_val]; omega
      have := ((splitRight α).orderEmbOfFin rfl).strictMono hlt
      simp only [Fin.lt_iff_val_lt_val] at this
      omega
  exact (congrFun (Finset.orderEmbOfFin_unique (split_card α) hmem hmono) t).symm

private lemma principalSubmatrix_padDiag_reindex {k m : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ) (α : Finset (Fin (k + m))) :
    let eqv : Fin α.card ≃ Fin (splitLeft α).card ⊕ Fin (splitRight α).card :=
      (finCongr (split_card α)).trans finSumFinEquiv.symm
    Matrix.reindex eqv eqv (principalSubmatrix (padDiag (m := m) A d) α) =
      Matrix.fromBlocks (principalSubmatrix A (splitLeft α)) 0 0
        (Matrix.diagonal (fun _ : Fin (splitRight α).card => d)) := by
  intro eqv
  have hget : ∀ u : Fin (splitLeft α).card ⊕ Fin (splitRight α).card,
      α.orderEmbOfFin rfl (eqv.symm u) =
        Sum.elim (fun i => Fin.castAdd m ((splitLeft α).orderEmbOfFin rfl i))
                 (fun j => Fin.natAdd k ((splitRight α).orderEmbOfFin rfl j)) u := by
    intro u
    have h1 : α.orderEmbOfFin rfl (eqv.symm u) =
        α.orderEmbOfFin (split_card α) (finSumFinEquiv u) :=
      orderEmbOfFin_cast α rfl (split_card α) (split_card α).symm (finSumFinEquiv u)
    rw [h1, orderEmb_split]
    cases u with
    | inl i =>
      have hlt : (finSumFinEquiv (Sum.inl i : Fin (splitLeft α).card ⊕ Fin (splitRight α).card)).1 <
          (splitLeft α).card := by
        simp [finSumFinEquiv_apply_left]
      rw [dif_pos hlt]
      simp only [Sum.elim_inl]
      congr 2
    | inr j =>
      have hge : ¬ (finSumFinEquiv (Sum.inr j : Fin (splitLeft α).card ⊕ Fin (splitRight α).card)).1 <
          (splitLeft α).card := by
        simp [finSumFinEquiv_apply_right]
      rw [dif_neg hge]
      simp only [Sum.elim_inr]
      congr 2; apply Fin.ext; simp [finSumFinEquiv_apply_right]
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, principalSubmatrix, hget]
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      simp only [Sum.elim_inl, Matrix.fromBlocks_apply₁₁, padDiag_castAdd_castAdd,
        Matrix.submatrix_apply]
    | inr j =>
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        padDiag_castAdd_natAdd]
  | inr i =>
    cases v with
    | inl j =>
      simp only [Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        padDiag_natAdd_castAdd]
    | inr j =>
      simp only [Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
        padDiag_natAdd_natAdd]
      have hiff : (splitRight α).orderEmbOfFin rfl i = (splitRight α).orderEmbOfFin rfl j ↔ i = j :=
        ⟨fun h => ((splitRight α).orderEmbOfFin rfl).injective h, fun h => h ▸ rfl⟩
      simp only [hiff]

theorem principalMinor_padDiag {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ)
    (α : Finset (Fin (k + m))) :
    principalMinor (padDiag (m := m) A d) α = principalMinor A (splitLeft α) * d ^ (splitRight α).card := by
  let eqv : Fin α.card ≃ Fin (splitLeft α).card ⊕ Fin (splitRight α).card :=
    (finCongr (split_card α)).trans finSumFinEquiv.symm
  unfold principalMinor
  rw [← Matrix.det_reindex_self eqv, principalSubmatrix_padDiag_reindex,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
  simp

theorem charpoly_principal_padDiag {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ)
    (α : Finset (Fin (k + m))) :
    (principalSubmatrix (padDiag (m := m) A d) α).charpoly =
      (principalSubmatrix A (splitLeft α)).charpoly *
        (Polynomial.X - Polynomial.C d) ^ (splitRight α).card := by
  let eqv : Fin α.card ≃ Fin (splitLeft α).card ⊕ Fin (splitRight α).card :=
    (finCongr (split_card α)).trans finSumFinEquiv.symm
  rw [← Matrix.charpoly_reindex eqv, principalSubmatrix_padDiag_reindex,
      Matrix.charpoly_fromBlocks_zero₁₂]
  congr 1
  rw [Matrix.charpoly]
  have hdiag : Matrix.charmatrix (Matrix.diagonal (fun _ : Fin (splitRight α).card => d)) =
      Matrix.diagonal (fun _ : Fin (splitRight α).card => Polynomial.X - Polynomial.C d) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  rw [hdiag, Matrix.det_diagonal]
  simp

theorem padDiag_isGKK {k m : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {d : ℝ}
    (hA : IsGKK A) (hd : 0 < d) : IsGKK (padDiag (m := m) A d) := by
  refine ⟨?_, ?_⟩
  · intro α
    rw [principalMinor_padDiag]
    exact mul_pos (hA.1 (splitLeft α)) (pow_pos hd _)
  · intro α β hcard hdisp
    by_cases hR : splitRight α = splitRight β
    · have hLcard : (splitLeft α).card = (splitLeft β).card := by
        have h1 := split_card α; have h2 := split_card β
        rw [hR] at h1; omega
      have hLdisp : (splitLeft α).card - (splitLeft α ∩ splitLeft β).card = 1 := by
        have hinter : splitLeft (α ∩ β) = splitLeft α ∩ splitLeft β := by
          ext i; simp [splitLeft, Finset.mem_inter]
        have hinterR : splitRight (α ∩ β) = splitRight α ∩ splitRight β := by
          ext j; simp [splitRight, Finset.mem_inter]
        have h1 := split_card α
        have h2 := split_card (α ∩ β)
        rw [hR] at h1
        rw [hinter, hinterR, hR, Finset.inter_self] at h2
        omega
      -- Reindex submat (padDiag A d) α β into fromBlocks (submat A (splitLeft α) (splitLeft β)) 0 0 (d • I)
      have hminor_eq : ∀ (γ δ : Finset (Fin (k + m))) (hc : γ.card = δ.card)
          (hReq : splitRight γ = splitRight δ) (hLc : (splitLeft γ).card = (splitLeft δ).card),
          minor (padDiag (m := m) A d) γ δ hc =
            minor A (splitLeft γ) (splitLeft δ) hLc * d ^ (splitRight γ).card := by
        intro γ δ hc hReq hLc
        let eqv : Fin γ.card ≃ Fin (splitLeft γ).card ⊕ Fin (splitRight γ).card :=
          (finCongr (split_card γ)).trans finSumFinEquiv.symm
        unfold minor
        rw [← Matrix.det_reindex_self eqv]
        have hblk : Matrix.reindex eqv eqv (submat (padDiag (m := m) A d) γ δ hc) =
            Matrix.fromBlocks (submat A (splitLeft γ) (splitLeft δ) hLc) 0 0
              (Matrix.diagonal (fun _ : Fin (splitRight γ).card => d)) := by
          have hgetγ : ∀ u : Fin (splitLeft γ).card ⊕ Fin (splitRight γ).card,
              γ.orderEmbOfFin rfl (eqv.symm u) =
                Sum.elim (fun i => Fin.castAdd m ((splitLeft γ).orderEmbOfFin rfl i))
                         (fun j => Fin.natAdd k ((splitRight γ).orderEmbOfFin rfl j)) u := by
            intro u
            have h1 : γ.orderEmbOfFin rfl (eqv.symm u) =
                γ.orderEmbOfFin (split_card γ) (finSumFinEquiv u) :=
              orderEmbOfFin_cast γ rfl (split_card γ) (split_card γ).symm (finSumFinEquiv u)
            rw [h1, orderEmb_split]
            cases u with
            | inl i =>
              have hlt : (finSumFinEquiv (Sum.inl i : Fin (splitLeft γ).card ⊕ Fin (splitRight γ).card)).1 <
                  (splitLeft γ).card := by
                simp [finSumFinEquiv_apply_left]
              rw [dif_pos hlt]
              simp only [Sum.elim_inl]
              congr 2
            | inr j =>
              have hge : ¬ (finSumFinEquiv (Sum.inr j : Fin (splitLeft γ).card ⊕ Fin (splitRight γ).card)).1 <
                  (splitLeft γ).card := by
                simp [finSumFinEquiv_apply_right]
              rw [dif_neg hge]
              simp only [Sum.elim_inr]
              congr 2; apply Fin.ext; simp [finSumFinEquiv_apply_right]
          have hgetδ : ∀ v : Fin (splitLeft γ).card ⊕ Fin (splitRight γ).card,
              δ.orderEmbOfFin hc.symm (eqv.symm v) =
                Sum.elim (fun i => Fin.castAdd m ((splitLeft δ).orderEmbOfFin hLc.symm i))
                         (fun j => Fin.natAdd k ((splitRight γ).orderEmbOfFin rfl j)) v := by
            intro v
            have hcomb : (splitLeft δ).card + (splitRight δ).card = γ.card := by
              rw [← split_card δ, ← hc]
            have hsum_eq : (splitLeft γ).card + (splitRight γ).card =
                (splitLeft δ).card + (splitRight δ).card := by
              rw [hLc, hReq]
            have h1 : δ.orderEmbOfFin hc.symm (eqv.symm v) =
                δ.orderEmbOfFin (split_card δ) (Fin.cast hsum_eq (finSumFinEquiv v)) := by
              have hcast : eqv.symm v = Fin.cast hcomb (Fin.cast hsum_eq (finSumFinEquiv v)) :=
                Fin.ext (by simp [eqv])
              rw [hcast]
              exact orderEmbOfFin_cast δ hc.symm (split_card δ) hcomb _
            rw [h1, orderEmb_split]
            cases v with
            | inl i =>
              have hlt : (Fin.cast hsum_eq (finSumFinEquiv (Sum.inl i))).1 < (splitLeft δ).card := by
                simp only [Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd]; omega
              rw [dif_pos hlt]
              simp only [Sum.elim_inl]
              congr 1
            | inr j =>
              have hge : ¬ (Fin.cast hsum_eq (finSumFinEquiv (Sum.inr j))).1 < (splitLeft δ).card := by
                simp only [Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
              rw [dif_neg hge]
              simp only [Sum.elim_inr]
              congr 1
              have hfin_eq : ∀ (s₁ s₂ : Finset (Fin m)) (hs : s₁ = s₂)
                  (a : Fin s₁.card) (b : Fin s₂.card),
                  b.1 = a.1 → s₂.orderEmbOfFin rfl b = s₁.orderEmbOfFin rfl a := by
                rintro s₁ _ rfl a b hval
                congr 1; exact Fin.ext hval
              exact hfin_eq _ _ hReq j _ (by simp [finSumFinEquiv_apply_right]; omega)
          ext u v
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, submat, hgetγ, hgetδ]
          cases u with
          | inl i =>
            cases v with
            | inl j =>
              simp only [Sum.elim_inl, Matrix.fromBlocks_apply₁₁, padDiag_castAdd_castAdd,
                Matrix.submatrix_apply]
            | inr j =>
              simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
                padDiag_castAdd_natAdd]
          | inr i =>
            cases v with
            | inl j =>
              simp only [Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
                padDiag_natAdd_castAdd]
            | inr j =>
              simp only [Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
                padDiag_natAdd_natAdd]
              have hiff : (splitRight γ).orderEmbOfFin rfl i = (splitRight γ).orderEmbOfFin rfl j ↔ i = j :=
                ⟨fun h => ((splitRight γ).orderEmbOfFin rfl).injective h, fun h => h ▸ rfl⟩
              simp only [hiff]
        rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
        simp
      rw [hminor_eq α β hcard hR hLcard, hminor_eq β α hcard.symm hR.symm hLcard.symm, hR]
      have hA_wss := hA.2 (splitLeft α) (splitLeft β) hLcard hLdisp
      have hd_sq : 0 ≤ (d ^ (splitRight β).card) * (d ^ (splitRight β).card) := by positivity
      calc 0 ≤ (minor A (splitLeft α) (splitLeft β) hLcard *
                minor A (splitLeft β) (splitLeft α) hLcard.symm) *
               (d ^ (splitRight β).card * d ^ (splitRight β).card) := mul_nonneg hA_wss hd_sq
        _ = (minor A (splitLeft α) (splitLeft β) hLcard * d ^ (splitRight β).card) *
            (minor A (splitLeft β) (splitLeft α) hLcard.symm * d ^ (splitRight β).card) := by ring
    · -- splitRight α ≠ splitRight β: one of them has an element not in the other -> zero row -> det = 0!
      have hex : (∃ j ∈ splitRight α, j ∉ splitRight β) ∨ (∃ j ∈ splitRight β, j ∉ splitRight α) := by
        by_contra hall
        push_neg at hall
        exact hR (Finset.Subset.antisymm (fun j hj => hall.1 j hj) (fun j hj => hall.2 j hj))
      have hzero_row : ∀ (γ δ : Finset (Fin (k + m))) (hc : γ.card = δ.card),
          (∃ j ∈ splitRight γ, j ∉ splitRight δ) → minor (padDiag A d) γ δ hc = 0 := by
        intro γ δ hc ⟨j, hjγ, hjδ⟩
        have hmemγ : Fin.natAdd k j ∈ γ := (Finset.mem_filter.mp hjγ).2
        have hnotδ : Fin.natAdd k j ∉ δ := fun h => hjδ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hrange : Fin.natAdd k j ∈ Set.range (γ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hmemγ
        rcases hrange with ⟨r, hr⟩
        unfold minor submat
        apply Matrix.det_eq_zero_of_row_eq_zero r
        intro c
        simp only [Matrix.submatrix_apply, hr, padDiag]
        have hnotlt : ¬ (Fin.natAdd k j).1 < k := by simp [Fin.val_natAdd]
        rw [dif_neg hnotlt]
        have hne : Fin.natAdd k j ≠ δ.orderEmbOfFin hc.symm c := fun h =>
          hnotδ (h ▸ Finset.orderEmbOfFin_mem δ hc.symm c)
        rw [if_neg hne]
      rcases hex with h1 | h2
      · rw [hzero_row α β hcard h1, zero_mul]
      · rw [hzero_row β α hcard.symm h2, mul_zero]

theorem padDiag_isTauMatrix {k m : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {d : ℝ}
    (hA : IsTauMatrix A) (hd : 0 < d) : IsTauMatrix (padDiag (m := m) A d) := by
  rcases hA with ⟨hP, lA, hlA_eig, hlA_mono, hlA_nonneg⟩
  have hPpad : IsPMatrix (padDiag (m := m) A d) := by
    intro α; rw [principalMinor_padDiag]; exact mul_pos (hP _) (pow_pos hd _)
  let l : {α : Finset (Fin (k + m)) // α.Nonempty} → ℝ := fun α =>
    if hL : (splitLeft α.1).Nonempty then
      if (splitRight α.1).Nonempty then min (lA ⟨splitLeft α.1, hL⟩) d
      else lA ⟨splitLeft α.1, hL⟩
    else d
  refine ⟨hPpad, l, ?_, ?_, ?_⟩
  · intro α
    have hcp := charpoly_principal_padDiag (m := m) A d α.1
    by_cases hL : (splitLeft α.1).Nonempty
    · by_cases hR : (splitRight α.1).Nonempty
      · simp only [l, dif_pos hL, if_pos hR]
        have hRpos : (splitRight α.1).card ≠ 0 := (Finset.card_pos.mpr hR).ne'
        have hroot_iff : ∀ x : ℝ, (principalSubmatrix (padDiag (m := m) A d) α.1).charpoly.IsRoot x ↔
            (principalSubmatrix A (splitLeft α.1)).charpoly.IsRoot x ∨ x = d := by
          intro x
          simp only [Polynomial.IsRoot, hcp, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
            pow_eq_zero_iff hRpos, sub_eq_zero]
        refine ⟨?_, ?_⟩
        · rw [hroot_iff]
          rcases min_cases (lA ⟨splitLeft α.1, hL⟩) d with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact Or.inl (hlA_eig ⟨splitLeft α.1, hL⟩).1
          · rw [h]; exact Or.inr rfl
        · intro x hx
          rcases (hroot_iff x).mp hx with hxL | rfl
          · exact le_trans (min_le_left _ _) ((hlA_eig ⟨splitLeft α.1, hL⟩).2 x hxL)
          · exact min_le_right _ _
      · simp only [l, dif_pos hL, if_neg hR]
        have hR0 : (splitRight α.1).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hR)
        rw [hR0, pow_zero, mul_one] at hcp
        simpa [IsMinRealEig, hcp] using hlA_eig ⟨splitLeft α.1, hL⟩
    · simp only [l, dif_neg hL]
      have hL0 : splitLeft α.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      have hRne : (splitRight α.1).Nonempty := by
        have h1 := split_card α.1
        have h2 : 0 < α.1.card := Finset.card_pos.mpr α.2
        rw [hL0, Finset.card_empty, zero_add] at h1
        exact Finset.card_pos.mp (by omega)
      have hRpos : (splitRight α.1).card ≠ 0 := (Finset.card_pos.mpr hRne).ne'
      have hcpL : (principalSubmatrix A (splitLeft α.1)).charpoly = 1 := by
        have hc0 : (splitLeft α.1).card = 0 := by rw [hL0]; rfl
        have hm := Matrix.charpoly_monic (principalSubmatrix A (splitLeft α.1))
        have hdeg : (principalSubmatrix A (splitLeft α.1)).charpoly.natDegree = 0 := by
          simpa [Fintype.card_fin, hc0] using Matrix.charpoly_natDegree_eq_dim (principalSubmatrix A (splitLeft α.1))
        exact Polynomial.eq_one_of_monic_natDegree_zero hm hdeg
      rw [hcpL, one_mul] at hcp
      refine ⟨?_, ?_⟩
      · simp [Polynomial.IsRoot, hcp, hRpos]
      · intro x hx
        simp only [Polynomial.IsRoot, hcp, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, pow_eq_zero_iff hRpos, sub_eq_zero] at hx
        linarith
  · intro α β hsub
    have hsubL : splitLeft β.1 ⊆ splitLeft α.1 := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hi).2⟩
    have hsubR : splitRight β.1 ⊆ splitRight α.1 := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hj).2⟩
    by_cases hLβ : (splitLeft β.1).Nonempty
    · have hLα : (splitLeft α.1).Nonempty := hLβ.mono hsubL
      have hmono := hlA_mono ⟨splitLeft α.1, hLα⟩ ⟨splitLeft β.1, hLβ⟩ hsubL
      by_cases hRβ : (splitRight β.1).Nonempty
      · have hRα : (splitRight α.1).Nonempty := hRβ.mono hsubR
        simp only [l, dif_pos hLα, dif_pos hLβ, if_pos hRα, if_pos hRβ]
        exact min_le_min hmono le_rfl
      · by_cases hRα : (splitRight α.1).Nonempty
        · simp only [l, dif_pos hLα, dif_pos hLβ, if_pos hRα, if_neg hRβ]
          exact le_trans (min_le_left _ _) hmono
        · simp only [l, dif_pos hLα, dif_pos hLβ, if_neg hRα, if_neg hRβ]
          exact hmono
    · have hLβ0 : splitLeft β.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLβ
      have hRβ : (splitRight β.1).Nonempty := by
        have h1 := split_card β.1; have h2 : 0 < β.1.card := Finset.card_pos.mpr β.2
        rw [hLβ0, Finset.card_empty, zero_add] at h1
        exact Finset.card_pos.mp (by omega)
      have hRα : (splitRight α.1).Nonempty := hRβ.mono hsubR
      by_cases hLα : (splitLeft α.1).Nonempty
      · simp only [l, dif_pos hLα, dif_neg hLβ, if_pos hRα]; exact min_le_right _ _
      · simp only [l, dif_neg hLα, dif_neg hLβ]; exact le_rfl
  · intro α
    by_cases hL : (splitLeft α.1).Nonempty
    · by_cases hR : (splitRight α.1).Nonempty
      · simp only [l, dif_pos hL, if_pos hR]
        exact le_min (hlA_nonneg ⟨splitLeft α.1, hL⟩) (le_of_lt hd)
      · simp only [l, dif_pos hL, if_neg hR]; exact hlA_nonneg ⟨splitLeft α.1, hL⟩
    · simp only [l, dif_neg hL]; exact le_of_lt hd

theorem charpoly_padDiag {k m : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (d : ℝ) :
    (padDiag (m := m) A d).charpoly = A.charpoly * (Polynomial.X - Polynomial.C d) ^ m := by
  have h1 := charpoly_principal_padDiag (m := m) A d Finset.univ
  have hL : splitLeft (Finset.univ : Finset (Fin (k + m))) = Finset.univ := by
    ext i; simp [splitLeft]
  have hR : splitRight (Finset.univ : Finset (Fin (k + m))) = Finset.univ := by
    ext j; simp [splitRight]
  rw [charpoly_principal_univ, hL, charpoly_principal_univ, hR, Finset.card_fin] at h1
  exact h1

theorem padDiag_isPositiveStable {k m : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {d : ℝ}
    (hA : IsPositiveStable A) (hd : 0 < d) : IsPositiveStable (padDiag (m := m) A d) := by
  intro z hz
  rw [charpoly_padDiag, map_mul, map_pow, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, mul_eq_zero] at hz
  rcases hz with h1 | h2
  · exact hA z h1
  · have h3 : z - (d : ℂ) = 0 := by
      by_contra hne
      exact pow_ne_zero m hne h2
    have h4 : z = (d : ℂ) := sub_eq_zero.mp h3
    rw [h4]; simpa using hd

/-! ## Section 7: Explicit Integer Witness Matrices `B4`, `B5`, `S5` and Main Theorems -/

/-- `4 × 4` integer strict GKK, positively stable `τ`-matrix violating Newton's inequality
(`B4 = 5·10^8 · make_family(4, 25, 1/25, 1/50000, 1/100)`). -/
def B4Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![  500000000,    4799900,      47999,   500000000;
       479990000,  500000000,    4799900,   500000000;
       479990000,  479990000,  500000000,   500000000;
     12000000000, 12000000000, 12000000000, 12500000000]

noncomputable def B4 : Matrix (Fin 4) (Fin 4) ℝ := B4Z.map (Int.castRingHom ℝ)

/-- Integer isolating intervals `[lo, hi]` for all 15 nonempty principal submatrices of `B4Z`. -/
def B4Cert : ℕ → ℤ × ℤ
  | 1  => (500000000, 500000000)
  | 2  => (500000000, 500000000)
  | 4  => (500000000, 500000000)
  | 8  => (12500000000, 12500000000)
  | 3  => (450000000, 455000000)
  | 6  => (450000000, 455000000)
  | 5  => (495000000, 497500000)
  | 9  => (17500000, 20000000)
  | 10 => (17500000, 20000000)
  | 12 => (17500000, 20000000)
  | 7  => (430000000, 440000000)
  | 11 => (5000000, 10000000)
  | 14 => (5000000, 10000000)
  | 13 => (5000000, 10000000)
  | 15 => (450000, 550000)
  | _  => (0, 0)

theorem B4_isStrictGKK : IsStrictGKK B4 :=
  checkStrictGKK_sound 4 B4Z (by decide)

theorem B4_isTauMatrix : IsTauMatrix B4 :=
  (checkTauCert_sound 4 B4Z B4Cert B4_isStrictGKK.1 (by decide)).1

/-- Sum of `j × j` principal minors of an integer matrix `M`, computed in `ℤ`. -/
def elemSymZ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) : ℤ :=
  sumFin 0 (2 ^ n) fun m =>
    let l := maskToList n m.1
    if l.length = j then detZ (submatList M l l rfl) else 0

lemma sum_principalMinor_eq_elemSymZ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) :
    (∑ α ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = j),
      principalMinor (M.map (Int.castRingHom ℝ)) α) = (elemSymZ n M j : ℝ) := by
  unfold elemSymZ
  rw [sumFin_eq_sum, Int.cast_sum]
  symm
  simp only [Int.cast_ite, Int.cast_zero]
  rw [← Finset.sum_filter (p := fun m : Fin (2 ^ n) => (maskToList n m.1).length = j)]
  refine Finset.sum_bij (fun m _ => (maskToList n m.1).toFinset) ?_ ?_ ?_ ?_
  · intro m hm
    have hlen := (Finset.mem_filter.mp hm).2
    have hnd : (maskToList n m.1).Nodup := (List.nodup_finRange n).filter _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [List.toFinset_card_of_nodup hnd, hlen]⟩
  · intro m₁ _ m₂ _ hEq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n
    · have hmem : ∀ m : Fin (2 ^ n), (⟨k, hk⟩ : Fin n) ∈ (maskToList n m.1).toFinset ↔
          m.1.testBit k = true := by
        intro m
        rw [testBit_eq_decide_mod2]
        simp [maskToList, List.mem_finRange]
      have hiff : (⟨k, hk⟩ : Fin n) ∈ (maskToList n m₁.1).toFinset ↔
          (⟨k, hk⟩ : Fin n) ∈ (maskToList n m₂.1).toFinset := by rw [hEq]
      rw [hmem, hmem] at hiff
      cases h1 : m₁.1.testBit k <;> cases h2 : m₂.1.testBit k <;> simp_all
    · rw [testBit_false_of_lt_two_pow (lt_of_lt_of_le m₁.2 (Nat.pow_le_pow_right (by norm_num) (by omega))),
          testBit_false_of_lt_two_pow (lt_of_lt_of_le m₂.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · intro α hα
    have hcard := (Finset.mem_filter.mp hα).2
    refine ⟨⟨finsetToMask α, finsetToMask_lt α⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [maskToList_length, hcard]⟩, ?_⟩
    ext i
    rw [maskToList_finsetToMask]
    simp [List.mem_finRange]
  · intro m hm
    have hlen := (Finset.mem_filter.mp hm).2
    set α := (maskToList n m.1).toFinset
    have hm_eq : finsetToMask α = m.1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < n
      · rw [testBit_eq_decide_mod2, testBit_eq_decide_mod2]
        unfold finsetToMask
        rw [sum_pow_two_testBit α ⟨k, hk⟩]
        have hmem : (⟨k, hk⟩ : Fin n) ∈ α ↔ (m.1 >>> k) % 2 = 1 := by
          have h1 : (⟨k, hk⟩ : Fin n) ∈ (maskToList n m.1).toFinset ↔ m.1.testBit k = true := by
            rw [testBit_eq_decide_mod2]; simp [maskToList, List.mem_finRange]
          rw [show α = (maskToList n m.1).toFinset from rfl, h1, testBit_eq_decide_mod2,
              decide_eq_true_eq]
        rcases Nat.mod_two_eq_zero_or_one (m.1 >>> k) with h0 | h1
        · have hnot : (⟨k, hk⟩ : Fin n) ∉ α := fun h => by rw [hmem] at h; omega
          simp [hnot, h0]
        · have hhas : (⟨k, hk⟩ : Fin n) ∈ α := hmem.mpr h1
          simp [hhas, h1]
      · rw [testBit_false_of_lt_two_pow (lt_of_lt_of_le (finsetToMask_lt α) (Nat.pow_le_pow_right (by norm_num) (by omega))),
            testBit_false_of_lt_two_pow (lt_of_lt_of_le m.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [principalMinor_int_eq_detZ, hm_eq]

private lemma B4_elemSym_ineq :
    2 * (elemSymZ 4 B4Z 2) ^ 2 < 3 * elemSymZ 4 B4Z 1 * elemSymZ 4 B4Z 3 := by
  decide

theorem B4_not_satisfiesNewton : ¬ SatisfiesNewton B4 := by
  intro hN
  have h2 := hN 2 (by omega) (by omega)
  simp only [show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl, newtonCoeff, B4,
    sum_principalMinor_eq_elemSymZ] at h2
  have hcho1 : (Nat.choose 4 1 : ℝ) = 4 := by
    exact_mod_cast (show Nat.choose 4 1 = 4 by decide)
  have hcho2 : (Nat.choose 4 2 : ℝ) = 6 := by
    exact_mod_cast (show Nat.choose 4 2 = 6 by decide)
  have hcho3 : (Nat.choose 4 3 : ℝ) = 4 := by
    exact_mod_cast (show Nat.choose 4 3 = 4 by decide)
  rw [hcho1, hcho2, hcho3] at h2
  have hineqR : 2 * (elemSymZ 4 B4Z 2 : ℝ) ^ 2 <
      3 * (elemSymZ 4 B4Z 1 : ℝ) * (elemSymZ 4 B4Z 3 : ℝ) := by
    exact_mod_cast B4_elemSym_ineq
  have hpos1 : (0 : ℝ) < (elemSymZ 4 B4Z 1 : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < elemSymZ 4 B4Z 1 by decide)
  have hpos3 : (0 : ℝ) < (elemSymZ 4 B4Z 3 : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < elemSymZ 4 B4Z 3 by decide)
  nlinarith

private lemma eval_finset_sum_R {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ j ∈ s, f j).eval x = ∑ j ∈ s, (f j).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma coeff_finset_sum_R {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (i : ℕ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma charpoly_coeff_from_list {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (i : ℕ) :
    (M.map (Int.castRingHom ℝ)).charpoly.coeff i =
      (((charpolyList M).getD i 0 : ℤ) : ℝ) := by
  -- Prove polynomial equality via equality at all x : ℝ
  have hpoly : (M.map (Int.castRingHom ℝ)).charpoly =
      ∑ j ∈ Finset.range (charpolyList M).length,
        Polynomial.C (((charpolyList M).getD j 0 : ℤ) : ℝ) * Polynomial.X ^ j := by
    apply Polynomial.funext
    intro x
    rw [← polyEval_charpolyList, eval_finset_sum_R]
    have hgen : ∀ (l : List ℤ) (y : ℝ),
        polyEval l y = ∑ j ∈ Finset.range l.length, ((l.getD j 0 : ℤ) : ℝ) * y ^ j := by
      intro l
      induction l with
      | nil => intro y; simp [polyEval]
      | cons a rest ih =>
        intro y
        rw [polyEval, ih y, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one,
          Finset.mul_sum, pow_succ']
        ring_nf
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using
      hgen (charpolyList M) x
  rw [hpoly, coeff_finset_sum_R]
  by_cases hi : i < (charpolyList M).length
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Polynomial.coeff_C_mul_X_pow, hji.symm]
    · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
  · have hget : (charpolyList M).getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl
    rw [hget, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
    simp [Polynomial.coeff_C_mul_X_pow, hji.symm]

private lemma charpolyList_B4Z :
    charpolyList B4Z =
      [68196627677497500000000000000000, -137527899471498799800000000,
       1495369152957990000, -14000000000, 1] := by
  decide

theorem B4_isPositiveStable : IsPositiveStable B4 := by
  have hno_neg : ∀ x : ℝ, x ≤ 0 → B4.charpoly.eval x ≠ 0 := by
    intro x hx
    rw [B4, ← polyEval_charpolyList, charpolyList_B4Z]
    exact no_root_le_of_shiftedNeg (k := 4) (lo := 0) (by decide) (by simpa using hx)
  have hr1_sign : B4.charpoly.eval ((450000 : ℤ) : ℝ) * B4.charpoly.eval ((550000 : ℤ) : ℝ) < 0 := by
    rw [B4, ← polyEval_charpolyList, ← polyEval_charpolyList, charpolyList_B4Z,
        ← polyEval_int_cast, ← polyEval_int_cast]
    exact_mod_cast (show polyEval (R := ℤ)
        [68196627677497500000000000000000, -137527899471498799800000000,
         1495369152957990000, -14000000000, 1] 450000 *
      polyEval (R := ℤ)
        [68196627677497500000000000000000, -137527899471498799800000000,
         1495369152957990000, -14000000000, 1] 550000 < 0 by decide)
  have hr2_sign : B4.charpoly.eval ((13850000000 : ℤ) : ℝ) * B4.charpoly.eval ((13900000000 : ℤ) : ℝ) < 0 := by
    rw [B4, ← polyEval_charpolyList, ← polyEval_charpolyList, charpolyList_B4Z,
        ← polyEval_int_cast, ← polyEval_int_cast]
    exact_mod_cast (show polyEval (R := ℤ)
        [68196627677497500000000000000000, -137527899471498799800000000,
         1495369152957990000, -14000000000, 1] 13850000000 *
      polyEval (R := ℤ)
        [68196627677497500000000000000000, -137527899471498799800000000,
         1495369152957990000, -14000000000, 1] 13900000000 < 0 by decide)
  rcases ivt_root_in_Ioo (by norm_num : ((450000 : ℤ) : ℝ) < ((550000 : ℤ) : ℝ)) hr1_sign with
    ⟨r₁, hr1_lo, hr1_hi, hr1_root⟩
  rcases ivt_root_in_Ioo (by norm_num : ((13850000000 : ℤ) : ℝ) < ((13900000000 : ℤ) : ℝ)) hr2_sign with
    ⟨r₂, hr2_lo, hr2_hi, hr2_root⟩
  push_cast at hr1_lo hr1_hi hr2_lo hr2_hi
  have hcoeff3 : B4.charpoly.coeff 3 = -14000000000 := by
    rw [B4, charpoly_coeff_from_list, charpolyList_B4Z]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    norm_num
  have hdeg : B4.charpoly.natDegree = 4 := by simp [Matrix.charpoly_natDegree_eq_dim]
  exact degree4_poly_positive_stable (Matrix.charpoly_monic B4) hdeg hno_neg
    (by linarith) (by linarith) hr1_root hr2_root (by rw [hcoeff3]; linarith)

/-- **Main Theorem 1 (Problems 5 & 5b at minimal order `n = 4`):**
`B4` is an explicit `4 × 4` **strict GKK**, **positively stable**, **τ-matrix**
that violates Newton's inequality `c_2^2 ≥ c_1 c_3`. -/
theorem B4_refutes_newton_strict_gkk_stable_tau :
    IsStrictGKK B4 ∧ IsTauMatrix B4 ∧ IsPositiveStable B4 ∧ ¬ SatisfiesNewton B4 :=
  ⟨B4_isStrictGKK, B4_isTauMatrix, B4_isPositiveStable, B4_not_satisfiesNewton⟩

/-- **Main Theorem 2 (Problems 5 & 5b for EVERY order `n ≥ 4`):**
For every integer `n ≥ 4`, there exists an `n × n` positively stable GKK `τ`-matrix
violating Newton's inequalities. -/
theorem newton_fails_all_n_ge_4 (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      IsGKK A ∧ IsTauMatrix A ∧ IsPositiveStable A ∧ ¬ SatisfiesNewton A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  -- Consider f(d) = (c_2(padDiag B4 d))^2 - c_1(padDiag B4 d) * c_3(padDiag B4 d), continuous in d!
  let F : ℝ → ℝ := fun d =>
    (newtonCoeff (padDiag (m := m) B4 d) 2) ^ 2 -
    newtonCoeff (padDiag (m := m) B4 d) 1 * newtonCoeff (padDiag (m := m) B4 d) 3
  have hsum_cont : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ x ∈ s, Continuous (f x)) → Continuous (fun d => ∑ x ∈ s, f x d) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hcont_c : ∀ j : ℕ, Continuous (fun d : ℝ => newtonCoeff (padDiag (m := m) B4 d) j) := by
    intro j
    unfold newtonCoeff
    refine Continuous.div_const ?_ _
    refine hsum_cont _ _ fun α _ => ?_
    simp_rw [principalMinor_padDiag]
    exact continuous_const.mul (continuous_pow _)
  have hcontF : Continuous F :=
    ((hcont_c 2).pow 2).sub ((hcont_c 1).mul (hcont_c 3))
  -- Evaluate newtonCoeff (padDiag B4 0) j for j = 1, 2, 3:
  have hzero_c : ∀ j : ℕ, newtonCoeff (padDiag (m := m) B4 0) j =
      (elemSymZ 4 B4Z j : ℝ) / (Nat.choose (4 + m) j : ℝ) := by
    intro j
    unfold newtonCoeff
    congr 1
    rw [← sum_principalMinor_eq_elemSymZ 4 B4Z j]
    -- Restrict sum to subsets with splitRight α = ∅:
    have hsum_sub :
        (∑ α ∈ (Finset.univ : Finset (Finset (Fin (4 + m)))).filter (fun s => s.card = j),
          principalMinor (padDiag (m := m) B4 0) α) =
        ∑ α ∈ ((Finset.univ : Finset (Finset (Fin (4 + m)))).filter (fun s => s.card = j)).filter
            (fun α => (splitRight α).card = 0),
          principalMinor (padDiag (m := m) B4 0) α := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [principalMinor_padDiag]
      by_cases h0 : (splitRight α).card = 0
      · simp [h0]
      · simp [h0, zero_pow h0]
    rw [hsum_sub]
    refine Finset.sum_bij (fun α _ => splitLeft α) ?_ ?_ ?_ ?_
    · intro α hα
      rcases Finset.mem_filter.mp hα with ⟨hαj, hR0⟩
      have hc := split_card α
      rw [(Finset.mem_filter.mp hαj).2, hR0, add_zero] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩
    · intro α₁ hα₁ α₂ hα₂ hLeq
      have hR1 : splitRight α₁ = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hα₁).2
      have hR2 : splitRight α₂ = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hα₂).2
      ext x
      by_cases hx : x.1 < 4
      · have hx' : x = Fin.castAdd m ⟨x.1, hx⟩ := Fin.ext rfl
        rw [hx']
        have h1 : (⟨x.1, hx⟩ : Fin 4) ∈ splitLeft α₁ ↔ (⟨x.1, hx⟩ : Fin 4) ∈ splitLeft α₂ := by rw [hLeq]
        simpa [splitLeft] using h1
      · have hx' : x = Fin.natAdd 4 ⟨x.1 - 4, by omega⟩ := by apply Fin.ext; simp [Fin.val_natAdd]; omega
        rw [hx']
        have h1 : (⟨x.1 - 4, by omega⟩ : Fin m) ∉ splitRight α₁ := by rw [hR1]; simp
        have h2 : (⟨x.1 - 4, by omega⟩ : Fin m) ∉ splitRight α₂ := by rw [hR2]; simp
        simp only [splitRight, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        simp only [h1, h2]
    · intro β hβ
      have hβc := (Finset.mem_filter.mp hβ).2
      let α : Finset (Fin (4 + m)) :=
        β.map ⟨Fin.castAdd m, fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.val_castAdd] at hv; exact hv)⟩
      have hL : splitLeft α = β := by
        ext i
        simp only [splitLeft, α, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨a, ha, h⟩
          have hai : a = i := Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.val_castAdd] at hv; exact hv)
          exact hai ▸ ha
        · intro hi; exact ⟨i, hi, rfl⟩
      have hR : splitRight α = ∅ := by
        ext j
        simp only [splitRight, α, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.coeFn_mk, Finset.notMem_empty, iff_false, not_exists]
        rintro i ⟨_, heq⟩
        change Fin.castAdd m i = Fin.natAdd 4 j at heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have hi := i.2
        omega
      refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [split_card, hL, hR, Finset.card_empty, add_zero, hβc]⟩, by rw [hR]; rfl⟩, hL⟩
    · intro α hα
      have hR0 := (Finset.mem_filter.mp hα).2
      rw [principalMinor_padDiag, hR0, pow_zero, mul_one]; rfl
  -- Show F(0) < 0 for every m : ℕ:
  have hF0 : F 0 < 0 := by
    simp only [F, hzero_c]
    set N : ℝ := ((4 + m : ℕ) : ℝ)
    have hN4 : 4 ≤ N := by simp only [N]; norm_cast
    have hch1 : (Nat.choose (4 + m) 1 : ℝ) = N := by simp [N]
    have hch2 : (Nat.choose (4 + m) 2 : ℝ) = N * (N - 1) / 2 := by
      have h2 : Nat.choose (4 + m) 2 * 2 = (4 + m) * (4 + m - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (4 + m)).two_dvd]
      have hcast : ((Nat.choose (4 + m) 2 : ℝ) * 2) = N * (N - 1) := by
        have hcast' : ((Nat.choose (4 + m) 2 * 2 : ℕ) : ℝ) = (((4 + m) * (4 + m - 1) : ℕ) : ℝ) :=
          congrArg Nat.cast h2
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 4 + m by omega)] at hcast'
        simpa [N] using hcast'
      linarith
    have hch3 : (Nat.choose (4 + m) 3 : ℝ) = N * (N - 1) * (N - 2) / 6 := by
      have h3 : Nat.choose (4 + m) 3 * 6 = (4 + m) * (4 + m - 1) * (4 + m - 2) := by
        have hsucc := Nat.choose_succ_right_eq (4 + m) 2
        have h2 : Nat.choose (4 + m) 2 * 2 = (4 + m) * (4 + m - 1) := by
          rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (4 + m)).two_dvd]
        calc Nat.choose (4 + m) 3 * 6
            = (Nat.choose (4 + m) 3 * 3) * 2 := by ring
          _ = (Nat.choose (4 + m) 2 * (4 + m - 2)) * 2 := by rw [← hsucc]
          _ = (Nat.choose (4 + m) 2 * 2) * (4 + m - 2) := by ring
          _ = (4 + m) * (4 + m - 1) * (4 + m - 2) := by rw [h2]
      have hcast' : ((Nat.choose (4 + m) 3 * 6 : ℕ) : ℝ) =
          (((4 + m) * (4 + m - 1) * (4 + m - 2) : ℕ) : ℝ) := congrArg Nat.cast h3
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (show 1 ≤ 4 + m by omega),
          Nat.cast_sub (show 2 ≤ 4 + m by omega)] at hcast'
      have hcast : (Nat.choose (4 + m) 3 : ℝ) * 6 = N * (N - 1) * (N - 2) := by
        simpa [N] using hcast'
      linarith
    rw [hch1, hch2, hch3]
    set e1 : ℝ := (elemSymZ 4 B4Z 1 : ℝ)
    set e2 : ℝ := (elemSymZ 4 B4Z 2 : ℝ)
    set e3 : ℝ := (elemSymZ 4 B4Z 3 : ℝ)
    have hineq : 2 * e2 ^ 2 < 3 * e1 * e3 := by
      dsimp only [e1, e2, e3]; exact_mod_cast B4_elemSym_ineq
    have he2_sq : 0 ≤ e2 ^ 2 := sq_nonneg e2
    have hNm1 : 0 < N - 1 := by linarith
    have hNm2 : 0 < N - 2 := by linarith
    have hNpos : 0 < N := by linarith
    have hden : 0 < N ^ 2 * (N - 1) ^ 2 * (N - 2) := by positivity
    have hnum : 4 * (N - 2) * e2 ^ 2 < 6 * (N - 1) * e1 * e3 := by nlinarith
    have hdiff : (e2 / (N * (N - 1) / 2)) ^ 2 -
        (e1 / N) * (e3 / (N * (N - 1) * (N - 2) / 6)) =
        (4 * (N - 2) * e2 ^ 2 - 6 * (N - 1) * e1 * e3) /
          (N ^ 2 * (N - 1) ^ 2 * (N - 2)) := by
      field_simp [ne_of_gt hNpos, ne_of_gt hNm1, ne_of_gt hNm2]; ring
    rw [hdiff, div_lt_iff₀ hden, zero_mul]
    linarith
  -- By continuity of F at 0, pick d > 0 with F d < 0:
  have hev : ∀ᶠ d in nhds (0 : ℝ), F d < 0 :=
    hcontF.continuousAt.eventually (IsOpen.mem_nhds isOpen_Iio hF0)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hFε⟩
  set d := ε / 2 with hd_def
  have hd_pos : 0 < d := by linarith [hd_def]
  have hFd : F d < 0 := hFε (by rw [Real.dist_eq, sub_zero, abs_of_pos hd_pos]; linarith [hd_def])
  refine ⟨padDiag (m := m) B4 d, padDiag_isGKK B4_isStrictGKK.toIsGKK hd_pos,
    padDiag_isTauMatrix B4_isTauMatrix hd_pos,
    padDiag_isPositiveStable B4_isPositiveStable hd_pos, ?_⟩
  intro hN
  have h2 := hN 2 (by omega) (by omega)
  simp only [show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl] at h2
  linarith [hFd]

/-! ### Witness `B5`: `5 × 5` Unstable Strict GKK `τ`-Matrix (Problems 1a, 3a, 3b) -/

/-- `5 × 5` integer strict GKK `τ`-matrix that is UNSTABLE
(`B5 = 7.5·10^14 · make_family(5, 100, 1/30, 1/2000000, 1/500)`). -/
def B5Z : Matrix (Fin 5) (Fin 5) ℤ :=
  !![  750000000000000,   1449999250000,    2899998500,       5799997,   750000000000000;
       724999625000000, 750000000000000, 1449999250000,    2899998500,   750000000000000;
       724999625000000, 724999625000000, 750000000000000, 1449999250000, 750000000000000;
       724999625000000, 724999625000000, 724999625000000, 750000000000000, 750000000000000;
     72500000000000000, 72500000000000000, 72500000000000000, 72500000000000000, 75000000000000000]

noncomputable def B5 : Matrix (Fin 5) (Fin 5) ℝ := B5Z.map (Int.castRingHom ℝ)

/-- Integer isolating intervals `[lo, hi]` for all 31 nonempty principal submatrices of `B5Z`. -/
def B5Cert : ℕ → ℤ × ℤ
  | 1  => (750000000000000, 750000000000000)
  | 2  => (750000000000000, 750000000000000)
  | 4  => (750000000000000, 750000000000000)
  | 8  => (750000000000000, 750000000000000)
  | 16 => (75000000000000000, 75000000000000000)
  | 3  => (717570000000000, 717577500000000)
  | 6  => (717570000000000, 717577500000000)
  | 12 => (717570000000000, 717577500000000)
  | 5  => (748500000000000, 749250000000000)
  | 10 => (748500000000000, 749250000000000)
  | 9  => (749932500000000, 749940000000000)
  | 17 => (22500000000000, 30000000000000)
  | 18 => (22500000000000, 30000000000000)
  | 20 => (22500000000000, 30000000000000)
  | 24 => (22500000000000, 30000000000000)
  | 7  => (704250000000000, 705000000000000)
  | 14 => (704250000000000, 705000000000000)
  | 11 => (717540000000000, 717547500000000)
  | 13 => (717540000000000, 717547500000000)
  | 19 => (14250000000000, 15000000000000)
  | 22 => (14250000000000, 15000000000000)
  | 28 => (14250000000000, 15000000000000)
  | 21 => (14250000000000, 15000000000000)
  | 26 => (14250000000000, 15000000000000)
  | 25 => (14250000000000, 15000000000000)
  | 15 => (698250000000000, 699000000000000)
  | 23 => (1500000000000, 2250000000000)
  | 30 => (1500000000000, 2250000000000)
  | 27 => (1500000000000, 2250000000000)
  | 29 => (1500000000000, 2250000000000)
  | 31 => (52500000000, 60000000000)
  | _  => (0, 0)

theorem B5_isStrictGKK : IsStrictGKK B5 :=
  checkStrictGKK_sound 5 B5Z (by decide)

theorem B5_isTauMatrix : IsTauMatrix B5 :=
  (checkTauCert_sound 5 B5Z B5Cert B5_isStrictGKK.1 (by decide)).1

private lemma charpolyList_B5Z :
    charpolyList B5Z =
      [-17092951161771373963232115260156250000000000000000000000000000000000000,
       319258011637211429807373163784453468750000000000000000000000,
       -1963896954284774849379974154562500000000000000,
       10871842044061853505123875000000,
       -78000000000000000, 1] := by
  decide

theorem B5_has_neg_real_part_eig :
    ∃ z : ℂ, Polynomial.aeval z B5.charpoly = 0 ∧ z.re < 0 := by
  have hr1_sign : B5.charpoly.eval ((52500000000 : ℤ) : ℝ) * B5.charpoly.eval ((60000000000 : ℤ) : ℝ) < 0 := by
    rw [B5, ← polyEval_charpolyList, ← polyEval_charpolyList, charpolyList_B5Z,
        ← polyEval_int_cast, ← polyEval_int_cast]
    exact_mod_cast (show polyEval (R := ℤ)
        [-17092951161771373963232115260156250000000000000000000000000000000000000,
         319258011637211429807373163784453468750000000000000000000000,
         -1963896954284774849379974154562500000000000000,
         10871842044061853505123875000000,
         -78000000000000000, 1] 52500000000 *
      polyEval (R := ℤ)
        [-17092951161771373963232115260156250000000000000000000000000000000000000,
         319258011637211429807373163784453468750000000000000000000000,
         -1963896954284774849379974154562500000000000000,
         10871842044061853505123875000000,
         -78000000000000000, 1] 60000000000 < 0 by decide)
  have hr2_sign : B5.charpoly.eval ((151500000000000 : ℤ) : ℝ) * B5.charpoly.eval ((152250000000000 : ℤ) : ℝ) < 0 := by
    rw [B5, ← polyEval_charpolyList, ← polyEval_charpolyList, charpolyList_B5Z,
        ← polyEval_int_cast, ← polyEval_int_cast]
    exact_mod_cast (show polyEval (R := ℤ)
        [-17092951161771373963232115260156250000000000000000000000000000000000000,
         319258011637211429807373163784453468750000000000000000000000,
         -1963896954284774849379974154562500000000000000,
         10871842044061853505123875000000,
         -78000000000000000, 1] 151500000000000 *
      polyEval (R := ℤ)
        [-17092951161771373963232115260156250000000000000000000000000000000000000,
         319258011637211429807373163784453468750000000000000000000000,
         -1963896954284774849379974154562500000000000000,
         10871842044061853505123875000000,
         -78000000000000000, 1] 152250000000000 < 0 by decide)
  have hr3_sign : B5.charpoly.eval ((77857500000000000 : ℤ) : ℝ) * B5.charpoly.eval ((77865000000000000 : ℤ) : ℝ) < 0 := by
    rw [B5, ← polyEval_charpolyList, ← polyEval_charpolyList, charpolyList_B5Z,
        ← polyEval_int_cast, ← polyEval_int_cast]
    exact_mod_cast (show polyEval (R := ℤ)
        [-17092951161771373963232115260156250000000000000000000000000000000000000,
         319258011637211429807373163784453468750000000000000000000000,
         -1963896954284774849379974154562500000000000000,
         10871842044061853505123875000000,
         -78000000000000000, 1] 77857500000000000 *
      polyEval (R := ℤ)
        [-17092951161771373963232115260156250000000000000000000000000000000000000,
         319258011637211429807373163784453468750000000000000000000000,
         -1963896954284774849379974154562500000000000000,
         10871842044061853505123875000000,
         -78000000000000000, 1] 77865000000000000 < 0 by decide)
  rcases ivt_root_in_Ioo (by norm_num : ((52500000000 : ℤ) : ℝ) < ((60000000000 : ℤ) : ℝ)) hr1_sign with
    ⟨r₁, hr1_lo, hr1_hi, hr1_root⟩
  rcases ivt_root_in_Ioo (by norm_num : ((151500000000000 : ℤ) : ℝ) < ((152250000000000 : ℤ) : ℝ)) hr2_sign with
    ⟨r₂, hr2_lo, hr2_hi, hr2_root⟩
  rcases ivt_root_in_Ioo (by norm_num : ((77857500000000000 : ℤ) : ℝ) < ((77865000000000000 : ℤ) : ℝ)) hr3_sign with
    ⟨r₃, hr3_lo, hr3_hi, hr3_root⟩
  push_cast at hr1_lo hr1_hi hr2_lo hr2_hi hr3_lo hr3_hi
  have hcoeff4 : B5.charpoly.coeff 4 = -78000000000000000 := by
    rw [B5, charpoly_coeff_from_list, charpolyList_B5Z]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    norm_num
  have hdeg : B5.charpoly.natDegree = 5 := by simp [Matrix.charpoly_natDegree_eq_dim]
  exact degree5_poly_unstable_of_three_roots (Matrix.charpoly_monic B5) hdeg
    (by linarith) (by linarith) hr1_root hr2_root hr3_root (by rw [hcoeff4]; linarith)

/-- **Main Theorem 3 (Problems 1a, 3a(ii–iv), and 3b(ii–iv) at sharp minimal order `n = 5`):**
`B5` is an explicit `5 × 5` **strict GKK**, **τ-matrix** that is **NOT positively stable**
(and hence violates Varga's inequality for every `l ≥ 0`). -/
theorem B5_refutes_strict_gkk_tau_stability :
    IsStrictGKK B5 ∧ IsTauMatrix B5 ∧ ¬ IsPositiveStable B5 ∧
    ∀ l : ℝ, 0 ≤ l → ¬ SatisfiesVarga B5 l := by
  refine ⟨B5_isStrictGKK, B5_isTauMatrix, ?_, ?_⟩
  · intro hstab
    rcases B5_has_neg_real_part_eig with ⟨z, hz, hre⟩
    linarith [hstab z hz]
  · intro l hl hVarga
    rcases B5_has_neg_real_part_eig with ⟨z, hz, hre⟩
    have hbound := hVarga z hz
    have hu_re : (z - (l : ℂ)).re < 0 := by simp; linarith
    have harg_gt : Real.pi / 2 < |(z - (l : ℂ)).arg| := by
      have hne : z - (l : ℂ) ≠ 0 := fun h => ne_of_lt hu_re (by rw [h]; simp)
      have hcos : Real.cos (z - (l : ℂ)).arg < 0 := by
        rw [Complex.cos_arg hne]
        exact div_neg_of_neg_of_pos hu_re (norm_pos_iff.mpr hne)
      by_contra hle
      push_neg at hle
      have hcos_nn : 0 ≤ Real.cos (z - (l : ℂ)).arg :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp hle], (abs_le.mp hle).2⟩
      linarith
    have hpi : (0 : ℝ) < Real.pi / ((5 : ℕ) : ℝ) := div_pos Real.pi_pos (by norm_num)
    linarith

/-- **Main Theorem 4 (Unstable GKK `τ`-matrices for EVERY order `n ≥ 5`):**
For every `n ≥ 5`, `B5 ⊕ I_{n-5}` is an unstable GKK `τ`-matrix. -/
theorem unstable_gkk_tau_all_n_ge_5 (n : ℕ) (hn : 5 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      IsGKK A ∧ IsTauMatrix A ∧ ¬ IsPositiveStable A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨padDiag (m := m) B5 1, padDiag_isGKK B5_isStrictGKK.toIsGKK one_pos,
    padDiag_isTauMatrix B5_isTauMatrix one_pos, ?_⟩
  intro hstab
  rcases B5_has_neg_real_part_eig with ⟨z, hz, hre⟩
  have hzpad : Polynomial.aeval z (padDiag (m := m) B5 1).charpoly = 0 := by
    rw [charpoly_padDiag, map_mul, hz, zero_mul]
  linarith [hstab z hzpad]

/-! ### Witness `S5`: `5 × 5` Positively Stable Strict GKK `τ`-Matrix Violating Varga's Inequality (Problem 3c) -/

/-- `5 × 5` integer strict GKK, positively stable `τ`-matrix violating Varga's sector bound
(`S5 = 4·10^11 · make_family(5, 25, 1/10, 1/50000, 1/200)`). -/
def S5Z : Matrix (Fin 5) (Fin 5) ℤ :=
  !![  400000000000,   1799960000,      8999800,        44999,   400000000000;
       359992000000, 400000000000,   1799960000,      8999800,   400000000000;
       359992000000, 359992000000, 400000000000,   1799960000,   400000000000;
       359992000000, 359992000000, 359992000000, 400000000000,   400000000000;
      9000000000000, 9000000000000, 9000000000000, 9000000000000, 10000000000000]

noncomputable def S5 : Matrix (Fin 5) (Fin 5) ℝ := S5Z.map (Int.castRingHom ℝ)

/-- Integer isolating intervals `[lo, hi]` for all 31 nonempty principal submatrices of `S5Z`. -/
def S5Cert : ℕ → ℤ × ℤ
  | 1  => (400000000000, 400000000000)
  | 2  => (400000000000, 400000000000)
  | 4  => (400000000000, 400000000000)
  | 8  => (400000000000, 400000000000)
  | 16 => (10000000000000, 10000000000000)
  | 3  => (374520000000, 374560000000)
  | 6  => (374520000000, 374560000000)
  | 12 => (374520000000, 374560000000)
  | 5  => (398000000000, 398400000000)
  | 10 => (398000000000, 398400000000)
  | 9  => (399840000000, 399880000000)
  | 17 => (36000000000, 40000000000)
  | 18 => (36000000000, 40000000000)
  | 20 => (36000000000, 40000000000)
  | 24 => (36000000000, 40000000000)
  | 7  => (364000000000, 368000000000)
  | 14 => (364000000000, 368000000000)
  | 11 => (374488000000, 374492000000)
  | 13 => (374488000000, 374492000000)
  | 19 => (20000000000, 24000000000)
  | 22 => (20000000000, 24000000000)
  | 28 => (20000000000, 24000000000)
  | 21 => (20000000000, 24000000000)
  | 26 => (20000000000, 24000000000)
  | 25 => (20000000000, 24000000000)
  | 15 => (360000000000, 360400000000)
  | 23 => (4000000000, 8000000000)
  | 30 => (4000000000, 8000000000)
  | 27 => (4000000000, 8000000000)
  | 29 => (4000000000, 8000000000)
  | 31 => (720000000, 760000000)
  | _  => (0, 0)

theorem S5_isStrictGKK : IsStrictGKK S5 :=
  checkStrictGKK_sound 5 S5Z (by decide)

private lemma isMinRealEig_principal_univ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} :
    IsMinRealEig (principalSubmatrix M Finset.univ) r ↔ IsMinRealEig M r := by
  simp only [IsMinRealEig, charpoly_principal_univ]

theorem S5_tau_and_bounds :
    IsTauMatrix S5 ∧
    ∀ r : ℝ, IsMinRealEig S5 r → (720000000 : ℝ) ≤ r ∧ r ≤ (760000000 : ℝ) := by
  have h := checkTauCert_sound 5 S5Z S5Cert S5_isStrictGKK.1 (by decide)
  refine ⟨h.1, ?_⟩
  intro r hr
  have hfull := h.2 Finset.univ Finset.univ_nonempty r
    ((isMinRealEig_principal_univ (M := S5)).mpr hr)
  have hm31 : finsetToMask (Finset.univ : Finset (Fin 5)) = 31 := by decide
  rw [hm31] at hfull
  simpa [S5Cert] using hfull

private lemma charpolyList_S5Z :
    charpolyList S5Z =
      [-20000881410284202701803520000000000000000000000000000000,
       27795270177185346467594340352000000000000000000,
       -350271994439585100108544000000000000,
       2558049590487756792000000,
       -11600000000000, 1] := by
  decide

private lemma S5_varga_arith {r₁ r₂ r₃ c0 : ℝ}
    (hr1_lo : 720000000 ≤ r₁) (hr1_hi : r₁ ≤ 760000000)
    (hr2_lo : 128000000000 < r₂) (hr2_hi : r₂ < 132000000000)
    (hr3_lo : 11376000000000 < r₃) (hr3_hi : r₃ < 11380000000000)
    (hc0 : (15 : ℝ) * 10 ^ 54 < -c0) :
    ((- -11600000000000 - (r₁ + r₂ + r₃)) / 2) ^ 2 +
      3 * ((- -11600000000000 - (r₁ + r₂ + r₃)) / 2 - r₁) ^ 2 <
    -c0 / (r₁ * r₂ * r₃) := by
  have hα_hi : (- -11600000000000 - (r₁ + r₂ + r₃)) / 2 ≤ 47640000000 := by linarith
  have hα_lo : 43620000000 ≤ (- -11600000000000 - (r₁ + r₂ + r₃)) / 2 := by linarith
  have hr1_pos : 0 < r₁ := by linarith
  have hr2_pos : 0 < r₂ := by linarith
  have hr3_pos : 0 < r₃ := by linarith
  have hprod_pos : 0 < r₁ * r₂ * r₃ := mul_pos (mul_pos hr1_pos hr2_pos) hr3_pos
  have h12 : r₁ * r₂ ≤ 760000000 * 132000000000 :=
    mul_le_mul hr1_hi (le_of_lt hr2_hi) (le_of_lt hr2_pos) (by norm_num)
  have hprod_hi : r₁ * r₂ * r₃ ≤ 760000000 * 132000000000 * 11380000000000 :=
    mul_le_mul h12 (le_of_lt hr3_hi) (le_of_lt hr3_pos) (by norm_num)
  rw [lt_div_iff₀ hprod_pos]
  have hsq1 : ((- -11600000000000 - (r₁ + r₂ + r₃)) / 2) ^ 2 ≤ (47640000000 : ℝ) ^ 2 := by
    nlinarith
  have hsq2 : ((- -11600000000000 - (r₁ + r₂ + r₃)) / 2 - r₁) ^ 2 ≤
      (47640000000 - 720000000 : ℝ) ^ 2 := by
    nlinarith
  have hlhs : ((- -11600000000000 - (r₁ + r₂ + r₃)) / 2) ^ 2 +
      3 * ((- -11600000000000 - (r₁ + r₂ + r₃)) / 2 - r₁) ^ 2 ≤
      47640000000 ^ 2 + 3 * (47640000000 - 720000000) ^ 2 := by linarith
  have hnum_lt : (47640000000 ^ 2 + 3 * (47640000000 - 720000000) ^ 2 : ℝ) *
      (760000000 * 132000000000 * 11380000000000) <
      (15 : ℝ) * 10 ^ 54 := by norm_num
  calc (((- -11600000000000 - (r₁ + r₂ + r₃)) / 2) ^ 2 +
          3 * ((- -11600000000000 - (r₁ + r₂ + r₃)) / 2 - r₁) ^ 2) * (r₁ * r₂ * r₃)
      ≤ (47640000000 ^ 2 + 3 * (47640000000 - 720000000) ^ 2) *
          (760000000 * 132000000000 * 11380000000000) :=
        mul_le_mul hlhs hprod_hi (le_of_lt hprod_pos) (by norm_num)
    _ < (15 : ℝ) * 10 ^ 54 := hnum_lt
    _ < -c0 := hc0

private lemma apply_S5_varga (p : Polynomial ℝ) (hm : p.Monic) (hd : p.natDegree = 5)
    {r₁ r₂ r₃ : ℝ}
    (hr1_lo : 720000000 ≤ r₁) (hr1_hi : r₁ ≤ 760000000)
    (hr2_lo : 128000000000 < r₂) (hr2_hi : r₂ < 132000000000)
    (hr3_lo : 11376000000000 < r₃) (hr3_hi : r₃ < 11380000000000)
    (hr1_root : p.IsRoot r₁) (hr2_root : p.IsRoot r₂) (hr3_root : p.IsRoot r₃)
    (hc4 : p.coeff 4 = -11600000000000)
    (he0 : (15 : ℝ) * 10 ^ 54 < -p.eval 0) :
    (∀ z : ℂ, Polynomial.aeval z p = 0 → 0 < z.re) ∧
    (∃ w : ℂ, Polynomial.aeval w p = 0 ∧ Real.pi / 2 - Real.pi / ((5 : ℕ) : ℝ) < |(w - (r₁ : ℂ)).arg|) :=
  degree5_poly_stable_and_varga_violation hm hd
    (by linarith) (by linarith) (by linarith) hr1_root hr2_root hr3_root
    (by rw [hc4]; linarith)
    (by
      dsimp only
      rw [hc4]
      have hc0 : (15 : ℝ) * 10 ^ 54 < -p.coeff 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; exact he0
      exact S5_varga_arith hr1_lo hr1_hi hr2_lo hr2_hi hr3_lo hr3_hi hc0)

/-- **Main Theorem 5 (Problem 3c(ii–iv) at `n = 5`):**
`S5` is an explicit `5 × 5` **strict GKK**, **positively stable**, **τ-matrix**
that violates Varga's sector inequality `|arg(λ - l(S5))| ≤ π/2 - π/5` (its complex
eigenvalues satisfy `|arg(λ - l(S5))| > π/3 > 3π/10`). -/
theorem S5_refutes_varga_for_stable_strict_gkk_tau :
    IsStrictGKK S5 ∧ IsTauMatrix S5 ∧ IsPositiveStable S5 ∧
    ∀ l : ℝ, IsMinRealEig S5 l → ¬ SatisfiesVarga S5 l := by
  have htau := S5_tau_and_bounds.1
  rcases htau.2 with ⟨lfun, hl_eig, _, _⟩
  set r₁ := lfun ⟨Finset.univ, Finset.univ_nonempty⟩
  have hr1_min : IsMinRealEig S5 r₁ :=
    (isMinRealEig_principal_univ (M := S5)).mp (hl_eig ⟨Finset.univ, Finset.univ_nonempty⟩)
  rcases S5_tau_and_bounds.2 r₁ hr1_min with ⟨hr1_lo, hr1_hi⟩
  have hr2_sign : S5.charpoly.eval ((128000000000 : ℤ) : ℝ) * S5.charpoly.eval ((132000000000 : ℤ) : ℝ) < 0 := by
    rw [S5, ← polyEval_charpolyList, ← polyEval_charpolyList, charpolyList_S5Z,
        ← polyEval_int_cast, ← polyEval_int_cast]
    exact_mod_cast (show polyEval (R := ℤ)
        [-20000881410284202701803520000000000000000000000000000000,
         27795270177185346467594340352000000000000000000,
         -350271994439585100108544000000000000,
         2558049590487756792000000,
         -11600000000000, 1] 128000000000 *
      polyEval (R := ℤ)
        [-20000881410284202701803520000000000000000000000000000000,
         27795270177185346467594340352000000000000000000,
         -350271994439585100108544000000000000,
         2558049590487756792000000,
         -11600000000000, 1] 132000000000 < 0 by decide)
  have hr3_sign : S5.charpoly.eval ((11376000000000 : ℤ) : ℝ) * S5.charpoly.eval ((11380000000000 : ℤ) : ℝ) < 0 := by
    rw [S5, ← polyEval_charpolyList, ← polyEval_charpolyList, charpolyList_S5Z,
        ← polyEval_int_cast, ← polyEval_int_cast]
    exact_mod_cast (show polyEval (R := ℤ)
        [-20000881410284202701803520000000000000000000000000000000,
         27795270177185346467594340352000000000000000000,
         -350271994439585100108544000000000000,
         2558049590487756792000000,
         -11600000000000, 1] 11376000000000 *
      polyEval (R := ℤ)
        [-20000881410284202701803520000000000000000000000000000000,
         27795270177185346467594340352000000000000000000,
         -350271994439585100108544000000000000,
         2558049590487756792000000,
         -11600000000000, 1] 11380000000000 < 0 by decide)
  rcases ivt_root_in_Ioo (by norm_num : ((128000000000 : ℤ) : ℝ) < ((132000000000 : ℤ) : ℝ)) hr2_sign with
    ⟨r₂, hr2_lo, hr2_hi, hr2_root⟩
  rcases ivt_root_in_Ioo (by norm_num : ((11376000000000 : ℤ) : ℝ) < ((11380000000000 : ℤ) : ℝ)) hr3_sign with
    ⟨r₃, hr3_lo, hr3_hi, hr3_root⟩
  push_cast at hr2_lo hr2_hi hr3_lo hr3_hi
  have hcoeff4 : S5.charpoly.coeff 4 = -11600000000000 := by
    rw [S5, charpoly_coeff_from_list, charpolyList_S5Z]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    norm_num
  have heval0_lt : (15 : ℝ) * 10 ^ 54 <
      -S5.charpoly.eval 0 := by
    rw [S5, ← polyEval_charpolyList, charpolyList_S5Z]
    simp only [polyEval]
    norm_num
  have hdeg : S5.charpoly.natDegree = 5 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hmain := apply_S5_varga S5.charpoly (Matrix.charpoly_monic S5) hdeg
    hr1_lo hr1_hi hr2_lo hr2_hi hr3_lo hr3_hi hr1_min.1 hr2_root hr3_root hcoeff4 heval0_lt
  refine ⟨S5_isStrictGKK, htau, hmain.1, ?_⟩
  intro l hl hVarga
  have hl_eq : l = r₁ := hl.unique hr1_min
  subst hl_eq
  rcases hmain.2 with ⟨w, hw_root, hgt⟩
  linarith only [hgt, hVarga w hw_root]

end GKKTau
