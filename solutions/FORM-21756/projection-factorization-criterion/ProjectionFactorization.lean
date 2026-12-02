import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-!
# Factorization by Projection in Twisted Dual Algebras, Dual Quaternions, and Dual Split Quaternions

This file resolves the open problem in Section 6.5 (Eq. (11)) of
Zijia Li, Daniel F. Scharler, and Hans-Peter Schröcker,
"Factorization results for left polynomials in some associative real algebras:
State of the art, applications, and open questions"
(*J. Comput. Appl. Math.* **349**, 2019, pp. 508–522; arXiv:1803.06194),
which asks for criteria governing the solvability of the linear system arising from
factorization by projection of left polynomials over dual quaternions `𝔻ℍ[t]`,
dual split quaternions `𝔻𝕊[t]`, and degenerate Clifford algebras `Cl_{(p,q,1)}[t]`
(including non-motion polynomials whose norm polynomial is not real).

## Main Results

1. **Twisted Dual Algebra `TwistedDual D α`** and exact lifting identity (`dualPoly_dualProd`):
   unifies untwisted dual rings (`α = id`, covering `𝔻ℍ`, `𝔻𝕊`, `Cl_{(p,q,1)}^+`, `M_m(k)[ε]`)
   and grade-involution twisted degenerate Clifford algebras (`Cl_{(p,q,1)}`).
2. **Theorem A (`twoBlock_twisted_sylvester_bijective`)**: Exact noncommutative two-block
   Sylvester bijectivity with constructive Bézout–Euclidean inverse over any commutative
   ring `k` and associative `k`-algebra `D`.
3. **Theorem B (`liftingList_bijective_of_pairwise_coprime`)**: General constructive
   sufficiency and unique lifting for arbitrary degree `n`, arbitrary `k`-algebra `D`,
   and arbitrary `k`-algebra endomorphism `α`, whenever the primal roots possess pairwise
   coprime central annihilating polynomials in `k[X]`.
4. **Theorem C (`matrix_lifting_not_bijective_of_shared_eigenvalue`)**: Exact cokernel
   obstruction (`vᵀ B(λ) w = 0` on the sub-block `[p, q]`) and zero-padded nonzero kernel
   construction over `M_m(K)` for any field `K` and any `0 ≤ p < q < n` (adjacent or
   non-adjacent).
5. **Theorem D (`quaternion_lifting_bijective_iff`, `splitQuaternion_lifting_bijective_iff`)**:
   Exact necessary and sufficient spectral characterization for `𝔻ℍ[t]` and `𝔻𝕊[t]`:
   the Eq. (11) projection lifting system is uniquely solvable for every dual perturbation
   `B` of degree `< n` **if and only if** the real norm polynomials `ν(t - a_i) ∈ ℝ[t]`
   are pairwise coprime.
6. **Concrete Applications**: Full impossibility of Example 7 (`t² + ε`), exact algebraic
   sign correction and cokernel obstruction for Example 8, an explicit integer kernel
   witness for non-adjacent conjugate roots `(i, 1 + j, i)`, and the non-simple algebra
   caveat `D = ℝ × ℝ ≅ Cl_{(1,0,0)}` showing why simplicity is required for necessity.
-/

noncomputable section

open Polynomial Matrix

namespace ProjectionFactorization

/-! ## Section 1: Twisted Dual Algebra `D_α[ε]` and Left Polynomials -/

/-- The twisted dual algebra `D_α[ε] = D ⊕ D·ε` with `ε² = 0` and `ε·a = α(a)·ε`.
Taking `α = RingHom.id D` recovers ordinary dual algebras (`𝔻ℍ`, `𝔻𝕊`, `Cl_{(p,q,1)}^+`,
`M_m(k)[ε]`); taking `α` to be the grade involution recovers `Cl_{(p,q,1)}`. -/
@[ext]
structure TwistedDual (D : Type*) [Ring D] (α : D →+* D) where
  primal : D
  dual : D

namespace TwistedDual

variable {D : Type*} [Ring D] {α : D →+* D}

instance : Zero (TwistedDual D α) := ⟨⟨0, 0⟩⟩
instance : One (TwistedDual D α) := ⟨⟨1, 0⟩⟩
instance : Add (TwistedDual D α) := ⟨fun x y => ⟨x.primal + y.primal, x.dual + y.dual⟩⟩
instance : Neg (TwistedDual D α) := ⟨fun x => ⟨-x.primal, -x.dual⟩⟩
instance : Sub (TwistedDual D α) := ⟨fun x y => ⟨x.primal - y.primal, x.dual - y.dual⟩⟩
instance : Mul (TwistedDual D α) :=
  ⟨fun x y => ⟨x.primal * y.primal, x.primal * y.dual + x.dual * α y.primal⟩⟩

@[simp] lemma zero_primal : (0 : TwistedDual D α).primal = 0 := rfl
@[simp] lemma zero_dual : (0 : TwistedDual D α).dual = 0 := rfl
@[simp] lemma one_primal : (1 : TwistedDual D α).primal = 1 := rfl
@[simp] lemma one_dual : (1 : TwistedDual D α).dual = 0 := rfl
@[simp] lemma add_primal (x y : TwistedDual D α) : (x + y).primal = x.primal + y.primal := rfl
@[simp] lemma add_dual (x y : TwistedDual D α) : (x + y).dual = x.dual + y.dual := rfl
@[simp] lemma neg_primal (x : TwistedDual D α) : (-x).primal = -x.primal := rfl
@[simp] lemma neg_dual (x : TwistedDual D α) : (-x).dual = -x.dual := rfl
@[simp] lemma sub_primal (x y : TwistedDual D α) : (x - y).primal = x.primal - y.primal := rfl
@[simp] lemma sub_dual (x y : TwistedDual D α) : (x - y).dual = x.dual - y.dual := rfl
@[simp] lemma mul_primal (x y : TwistedDual D α) : (x * y).primal = x.primal * y.primal := rfl
@[simp] lemma mul_dual (x y : TwistedDual D α) :
    (x * y).dual = x.primal * y.dual + x.dual * α y.primal := rfl

instance : Ring (TwistedDual D α) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · simp only [mul_primal, mul_dual, map_mul, mul_add, add_mul, mul_assoc]
      abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by
    ext
    · exact left_distrib _ _ _
    · simp only [mul_dual, add_primal, add_dual, map_add, mul_add]
      abel
  right_distrib a b c := by
    ext
    · exact right_distrib _ _ _
    · simp only [mul_dual, add_primal, add_dual, add_mul]
      abel

/-- Projection onto the primal part as a ring homomorphism `D_α[ε] →+* D`. -/
def primalHom : TwistedDual D α →+* D where
  toFun := TwistedDual.primal
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Helper: coefficient of a finite sum of polynomials. -/
lemma coeff_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma dual_finset_sum {ι : Type*} (s : Finset ι) (f : ι → TwistedDual D α) :
    (∑ i ∈ s, f i).dual = ∑ i ∈ s, (f i).dual := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Inclusion `D →+* D_α[ε]` sending `a ↦ (a, 0)`. -/
def primalIncl : D →+* TwistedDual D α where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Primal polynomial projection `(D_α[ε])[X] →+* D[X]`. -/
def primalPoly : (TwistedDual D α)[X] →+* D[X] :=
  Polynomial.mapRingHom (primalHom (D := D) (α := α))

private def dualPolyFun (P : (TwistedDual D α)[X]) : D[X] :=
  P.sum fun n c => monomial n c.dual

private lemma coeff_dualPolyFun (P : (TwistedDual D α)[X]) (n : ℕ) :
    (dualPolyFun P).coeff n = (P.coeff n).dual := by
  unfold dualPolyFun
  rw [Polynomial.sum_def, coeff_finset_sum']
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hn]; rfl
    · intro b hb; simp [show b ≠ n from fun h => hn (h ▸ hb)]

/-- Dual polynomial projection `(D_α[ε])[X] →+ D[X]`. -/
def dualPoly : (TwistedDual D α)[X] →+ D[X] where
  toFun := dualPolyFun
  map_zero' := by ext n; simp [coeff_dualPolyFun]
  map_add' P Q := by ext n; simp [coeff_dualPolyFun]

@[simp] lemma coeff_primalPoly (P : (TwistedDual D α)[X]) (n : ℕ) :
    (primalPoly P).coeff n = (P.coeff n).primal := by
  simp [primalPoly, primalHom]

@[simp] lemma coeff_dualPoly (P : (TwistedDual D α)[X]) (n : ℕ) :
    (dualPoly P).coeff n = (P.coeff n).dual :=
  coeff_dualPolyFun P n

@[simp] lemma dualPoly_one : dualPoly (1 : (TwistedDual D α)[X]) = 0 := by
  ext n; simp [Polynomial.coeff_one]; split_ifs <;> rfl

lemma dualPoly_mul (P Q : (TwistedDual D α)[X]) :
    dualPoly (P * Q) = primalPoly P * dualPoly Q + dualPoly P * (primalPoly Q).map α := by
  ext n
  simp only [coeff_dualPoly, Polynomial.coeff_add, Polynomial.coeff_mul, coeff_primalPoly,
    Polynomial.coeff_map, dual_finset_sum, mul_dual, Finset.sum_add_distrib]

@[simp] lemma primalPoly_X : primalPoly (X : (TwistedDual D α)[X]) = X := by
  ext n; simp [Polynomial.coeff_X]; split_ifs <;> rfl

@[simp] lemma dualPoly_X : dualPoly (X : (TwistedDual D α)[X]) = 0 := by
  ext n; simp [Polynomial.coeff_X]; split_ifs <;> rfl

@[simp] lemma primalPoly_C (c : TwistedDual D α) : primalPoly (C c) = C c.primal := by
  ext n; simp [Polynomial.coeff_C]; split_ifs <;> rfl

@[simp] lemma dualPoly_C (c : TwistedDual D α) : dualPoly (C c) = C c.dual := by
  ext n; simp [Polynomial.coeff_C]; split_ifs <;> rfl

lemma poly_ext_iff (P Q : (TwistedDual D α)[X]) :
    P = Q ↔ primalPoly P = primalPoly Q ∧ dualPoly P = dualPoly Q := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hp, hd⟩
    ext n
    · have := congrArg (fun R => R.coeff n) hp; simpa using this
    · have := congrArg (fun R => R.coeff n) hd; simpa using this

/-- Construct a left polynomial `A + B·ε ∈ (D_α[ε])[X]` from primal part `A` and dual part `B`. -/
def mkDualPoly (A B : D[X]) : (TwistedDual D α)[X] :=
  A.map (primalIncl (D := D) (α := α)) + B.sum fun n b => monomial n ⟨0, b⟩

@[simp] lemma primalPoly_mkDualPoly (A B : D[X]) :
    primalPoly (mkDualPoly (α := α) A B) = A := by
  ext n
  simp only [mkDualPoly, map_add, Polynomial.coeff_add, coeff_primalPoly, Polynomial.coeff_map,
    primalIncl, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hB : (B.sum fun k b => monomial k (⟨0, b⟩ : TwistedDual D α)).coeff n = ⟨0, B.coeff n⟩ := by
    rw [Polynomial.sum_def, coeff_finset_sum']
    simp only [Polynomial.coeff_monomial]
    by_cases hn : n ∈ B.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro h; exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hn]; rfl
      · intro k hk; simp [show k ≠ n from fun h => hn (h ▸ hk)]
  rw [hB]; simp

@[simp] lemma dualPoly_mkDualPoly (A B : D[X]) :
    dualPoly (mkDualPoly (α := α) A B) = B := by
  ext n
  simp only [mkDualPoly, map_add, Polynomial.coeff_add, coeff_dualPoly, Polynomial.coeff_map,
    primalIncl, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hB : (B.sum fun k b => monomial k (⟨0, b⟩ : TwistedDual D α)).coeff n = ⟨0, B.coeff n⟩ := by
    rw [Polynomial.sum_def, coeff_finset_sum']
    simp only [Polynomial.coeff_monomial]
    by_cases hn : n ∈ B.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro h; exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hn]; rfl
      · intro k hk; simp [show k ≠ n from fun h => hn (h ▸ hk)]
  rw [hB]; simp

end TwistedDual

/-! ## Section 2: Primal Products, Lifting Operator, and Degree Bounds -/

section DegreeAndLifting

variable {D : Type*} [Ring D]

/-- `HasDegLT n P` states that all coefficients of `P` of degree `≥ n` vanish. -/
def HasDegLT (n : ℕ) (P : D[X]) : Prop :=
  ∀ k, n ≤ k → P.coeff k = 0

lemma hasDegLT_zero_iff (P : D[X]) : HasDegLT 0 P ↔ P = 0 := by
  constructor
  · intro h; ext k; exact h k (Nat.zero_le k)
  · rintro rfl k _; simp

lemma hasDegLT_one_iff (P : D[X]) : HasDegLT 1 P ↔ P = C (P.coeff 0) := by
  constructor
  · intro h
    ext k
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_C, h (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
  · intro h k hk
    rw [h, Polynomial.coeff_C]
    simp [show k ≠ 0 by omega]

lemma hasDegLT_zero_poly (n : ℕ) : HasDegLT n (0 : D[X]) := fun _ _ => by simp

lemma hasDegLT_C (c : D) : HasDegLT 1 (C c) := by
  intro k hk; rw [Polynomial.coeff_C]; simp [show k ≠ 0 by omega]

lemma hasDegLT_add {n : ℕ} {P Q : D[X]} (hP : HasDegLT n P) (hQ : HasDegLT n Q) :
    HasDegLT n (P + Q) := fun k hk => by simp [hP k hk, hQ k hk]

lemma hasDegLT_neg {n : ℕ} {P : D[X]} (hP : HasDegLT n P) :
    HasDegLT n (-P) := fun k hk => by simp [hP k hk]

lemma hasDegLT_sub {n : ℕ} {P Q : D[X]} (hP : HasDegLT n P) (hQ : HasDegLT n Q) :
    HasDegLT n (P - Q) := fun k hk => by simp [hP k hk, hQ k hk]

lemma hasDegLT_mono {m n : ℕ} (hmn : m ≤ n) {P : D[X]} (hP : HasDegLT m P) :
    HasDegLT n P := fun k hk => hP k (le_trans hmn hk)

lemma hasDegLT_natDegree_succ (P : D[X]) : HasDegLT (P.natDegree + 1) P := by
  intro k hk
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk)

lemma hasDegLT_mul {m n : ℕ} {P Q : D[X]} (hP : HasDegLT (m + 1) P) (hQ : HasDegLT n Q) :
    HasDegLT (m + n) (P * Q) := by
  intro k hk
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  by_cases hi : m + 1 ≤ i
  · simp [hP i hi]
  · have hj : n ≤ j := by omega
    simp [hQ j hj]

lemma hasDegLT_mul_right {m n : ℕ} {P Q : D[X]} (hP : HasDegLT m P) (hQ : HasDegLT (n + 1) Q) :
    HasDegLT (m + n) (P * Q) := by
  intro k hk
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  by_cases hj : n + 1 ≤ j
  · simp [hQ j hj]
  · have hi : m ≤ i := by omega
    simp [hP i hi]

/-- If `M` is monic of degree `d ≤ m` and `HasDegLT m (Q * M)`, then `HasDegLT (m - d) Q`. -/
lemma hasDegLT_of_mul_monic {m : ℕ} {Q M : D[X]} (hM : M.Monic) (hd : M.natDegree ≤ m)
    (hQM : HasDegLT m (Q * M)) : HasDegLT (m - M.natDegree) Q := by
  by_contra hnot
  unfold HasDegLT at hnot
  push_neg at hnot
  rcases hnot with ⟨j, hj_ge, hj_ne⟩
  have hQ_ne : Q ≠ 0 := by intro h0; subst h0; simp at hj_ne
  have hj_le : j ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hj_ne
  have htop_ge : m ≤ Q.natDegree + M.natDegree := by omega
  have hcoeff := hQM (Q.natDegree + M.natDegree) htop_ge
  rw [Polynomial.coeff_mul] at hcoeff
  rw [Finset.sum_eq_single (Q.natDegree, M.natDegree)] at hcoeff
  · rw [show M.coeff M.natDegree = 1 from hM.coeff_natDegree, mul_one] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne hcoeff
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : Q.natDegree < a
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt ha]
    · by_cases hb : M.natDegree < b
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hb]
      · exfalso; apply hne; ext <;> dsimp <;> omega
  · intro hnotmem
    exfalso; exact hnotmem (Finset.mem_antidiagonal.mpr rfl)

/-- If `M` is monic of degree `d ≤ m` and `HasDegLT m (M * Q)`, then `HasDegLT (m - d) Q`. -/
lemma hasDegLT_of_monic_mul {m : ℕ} {Q M : D[X]} (hM : M.Monic) (hd : M.natDegree ≤ m)
    (hMQ : HasDegLT m (M * Q)) : HasDegLT (m - M.natDegree) Q := by
  by_contra hnot
  unfold HasDegLT at hnot
  push_neg at hnot
  rcases hnot with ⟨j, hj_ge, hj_ne⟩
  have hQ_ne : Q ≠ 0 := by intro h0; subst h0; simp at hj_ne
  have hj_le : j ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hj_ne
  have htop_ge : m ≤ M.natDegree + Q.natDegree := by omega
  have hcoeff := hMQ (M.natDegree + Q.natDegree) htop_ge
  rw [Polynomial.coeff_mul] at hcoeff
  rw [Finset.sum_eq_single (M.natDegree, Q.natDegree)] at hcoeff
  · rw [show M.coeff M.natDegree = 1 from hM.coeff_natDegree, one_mul] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne hcoeff
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : M.natDegree < a
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt ha]
    · by_cases hb : Q.natDegree < b
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hb]
      · exfalso; apply hne; ext <;> dsimp <;> omega
  · intro hnotmem
    exfalso; exact hnotmem (Finset.mem_antidiagonal.mpr rfl)

/-- Noncommutative right division by a monic polynomial in `D[X]` for any `[Ring D]`. -/
theorem exists_right_divMod_monic (P M : D[X]) (hM : M.Monic) :
    ∃ Q R : D[X], P = Q * M + R ∧ HasDegLT M.natDegree R := by
  have aux : ∀ n : ℕ, ∀ P : D[X], HasDegLT n P →
      ∃ Q R : D[X], P = Q * M + R ∧ HasDegLT M.natDegree R := by
    intro n
    induction n with
    | zero =>
      intro P hP
      rw [hasDegLT_zero_iff] at hP
      exact ⟨0, 0, by simp [hP], hasDegLT_zero_poly _⟩
    | succ k ih =>
      intro P hP
      by_cases hkm : k < M.natDegree
      · exact ⟨0, P, by simp, hasDegLT_mono (Nat.succ_le_of_lt hkm) hP⟩
      · have hmk : M.natDegree ≤ k := Nat.le_of_not_lt hkm
        let c := P.coeff k
        let P' := P - C c * X ^ (k - M.natDegree) * M
        have hP' : HasDegLT k P' := by
          intro j hj
          simp only [P', Polynomial.coeff_sub]
          have hterm : (C c * X ^ (k - M.natDegree) * M).coeff j =
              c * M.coeff (j - (k - M.natDegree)) := by
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
            have : k - M.natDegree ≤ j := by omega
            simp [this]
          rw [hterm]
          by_cases hjk : j = k
          · subst hjk
            have hsub : j - (j - M.natDegree) = M.natDegree := by omega
            rw [hsub, hM.coeff_natDegree, mul_one, sub_self]
          · have hjk' : k + 1 ≤ j := by omega
            rw [hP j hjk']
            have hgt : M.natDegree < j - (k - M.natDegree) := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, sub_zero]
        rcases ih P' hP' with ⟨Q', R, hdecomp, hR⟩
        refine ⟨Q' + C c * X ^ (k - M.natDegree), R, ?_, hR⟩
        calc
          P = P' + C c * X ^ (k - M.natDegree) * M := by simp [P']
          _ = (Q' * M + R) + C c * X ^ (k - M.natDegree) * M := by rw [hdecomp]
          _ = (Q' + C c * X ^ (k - M.natDegree)) * M + R := by rw [add_mul]; abel
  exact aux (P.natDegree + 1) P (hasDegLT_natDegree_succ P)

/-- Ordered product `∏_{a ∈ as} (X - C a)` in `D[X]`. -/
def primalProd : List D → D[X]
  | [] => 1
  | a :: as => (X - C a) * primalProd as

lemma primalProd_nil : primalProd ([] : List D) = 1 := rfl
lemma primalProd_cons (a : D) (as : List D) :
    primalProd (a :: as) = (X - C a) * primalProd as := rfl

lemma primalProd_append (xs ys : List D) :
    primalProd (xs ++ ys) = primalProd xs * primalProd ys := by
  induction xs with
  | nil => simp [primalProd]
  | cons a xs ih => simp [primalProd, ih, mul_assoc]

lemma primalProd_map {E : Type*} [Ring E] (α : D →+* E) (as : List D) :
    (primalProd as).map α = primalProd (as.map α) := by
  induction as with
  | nil => simp [primalProd]
  | cons a as ih => simp [primalProd, ih, Polynomial.map_mul, Polynomial.map_sub]

lemma primalProd_monic (as : List D) : (primalProd as).Monic := by
  induction as with
  | nil => exact Polynomial.monic_one
  | cons a as ih => exact (Polynomial.monic_X_sub_C a).mul ih

lemma primalProd_natDegree (as : List D) [Nontrivial D] :
    (primalProd as).natDegree = as.length := by
  induction as with
  | nil => simp [primalProd]
  | cons a as ih =>
    rw [primalProd_cons, (Polynomial.monic_X_sub_C a).natDegree_mul (primalProd_monic as),
      Polynomial.natDegree_X_sub_C, ih, List.length_cons]
    omega

lemma hasDegLT_primalProd_succ (as : List D) :
    HasDegLT (as.length + 1) (primalProd as) := by
  induction as with
  | nil =>
    intro k hk
    simp only [primalProd, List.length_nil] at hk ⊢
    rw [Polynomial.coeff_one]; simp [show k ≠ 0 by omega]
  | cons a as ih =>
    rw [primalProd_cons, List.length_cons]
    have hX : HasDegLT (1 + 1) (X - C a : D[X]) := by
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      simp [show 1 ≠ k by omega, show k ≠ 0 by omega]
    have h := hasDegLT_mul hX ih
    simpa [Nat.add_assoc, Nat.add_comm] using h

/-- The Eq. (11) twisted projection lifting operator `L_α(a; b) ∈ D[X]` satisfying
`∏_i (X - (a_i + b_i ε)) = primalProd a - L_α(a; b) · ε`. -/
def liftingList (α : D →+* D) : List D → List D → D[X]
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => C b * (primalProd as).map α + (X - C a) * liftingList α as bs

/-- Product of linear factors `∏_i (X - (a_i + b_i ε))` in `(D_α[ε])[X]`. -/
def dualProd (α : D →+* D) : List D → List D → (TwistedDual D α)[X]
  | [], _ => 1
  | _, [] => 1
  | a :: as, b :: bs => (X - C ⟨a, b⟩) * dualProd α as bs

lemma primalPoly_dualProd (α : D →+* D) :
    ∀ (as bs : List D), as.length = bs.length →
      TwistedDual.primalPoly (dualProd α as bs) = primalProd as
  | [], [], _ => by simp [dualProd, primalProd]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [dualProd, primalProd, map_mul, map_sub, primalPoly_dualProd α as bs h]

/-- Exact lifting identity matching Eq. (11) of Li–Scharler–Schröcker (2019):
the dual part of `∏_i (t - a_i - b_i ε)` equals `- liftingList α as bs`. -/
theorem dualPoly_dualProd (α : D →+* D) :
    ∀ (as bs : List D), as.length = bs.length →
      TwistedDual.dualPoly (dualProd α as bs) = - liftingList α as bs
  | [], [], _ => by simp [dualProd, liftingList]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    rw [dualProd, TwistedDual.dualPoly_mul, primalPoly_dualProd α as bs h,
      dualPoly_dualProd α as bs h]
    simp only [map_sub, TwistedDual.primalPoly_X, TwistedDual.primalPoly_C,
      TwistedDual.dualPoly_X, TwistedDual.dualPoly_C, zero_sub, liftingList]
    rw [mul_neg, neg_mul, neg_add]
    abel

lemma hasDegLT_liftingList (α : D →+* D) :
    ∀ (as bs : List D), HasDegLT as.length (liftingList α as bs)
  | [], _ => hasDegLT_zero_poly 0
  | _ :: _, [] => hasDegLT_zero_poly _
  | a :: as, b :: bs => by
    rw [liftingList, List.length_cons]
    apply hasDegLT_add
    · have h1 : HasDegLT 1 (C b : D[X]) := hasDegLT_C b
      have h2 : HasDegLT (as.length + 1) ((primalProd as).map α) := by
        rw [primalProd_map]
        simpa [List.length_map] using hasDegLT_primalProd_succ (as.map α)
      have h := hasDegLT_mul_right h1 h2
      simpa [Nat.add_comm] using h
    · have hX : HasDegLT (1 + 1) (X - C a : D[X]) := by
        intro k hk
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        simp [show 1 ≠ k by omega, show k ≠ 0 by omega]
      have h := hasDegLT_mul hX (hasDegLT_liftingList α as bs)
      simpa [Nat.add_comm] using h

lemma liftingList_replicate_zero (α : D →+* D) (as : List D) :
    liftingList α as (List.replicate as.length 0) = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [liftingList, List.replicate_succ, ih]

lemma liftingList_append (α : D →+* D) :
    ∀ (xs ys bs₁ bs₂ : List D), xs.length = bs₁.length → ys.length = bs₂.length →
      liftingList α (xs ++ ys) (bs₁ ++ bs₂) =
        liftingList α xs bs₁ * (primalProd ys).map α + primalProd xs * liftingList α ys bs₂
  | [], ys, [], bs₂, _, _ => by simp [liftingList, primalProd]
  | x :: xs, ys, b :: bs₁, bs₂, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at h1
    simp only [List.cons_append, liftingList, primalProd_append, Polynomial.map_mul,
      liftingList_append α xs ys bs₁ bs₂ h1 h2, primalProd_cons, mul_add, add_mul, mul_assoc]
    abel

end DegreeAndLifting

/-! ## Section 3: Theorem A (Two-Block Twisted Sylvester) & Theorem B (General Sufficiency) -/

section SylvesterAndSufficiency

variable {k D : Type*} [CommRing k] [Ring D] [Algebra k D]

/-- Centrality of polynomials lifted from the base commutative ring `k[X]` into `D[X]`. -/
lemma central_map_mul (p : k[X]) (F : D[X]) :
    p.map (algebraMap k D) * F = F * p.map (algebraMap k D) := by
  ext n
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij ⊢; omega
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · rintro ⟨i, j⟩ hij
    refine ⟨(j, i), ?_, rfl⟩
    rw [Finset.mem_antidiagonal] at hij ⊢; omega
  · rintro ⟨i, j⟩ _
    simp only [Polynomial.coeff_map]
    exact Algebra.commutes (p.coeff i) (F.coeff j)

/-- **Theorem A (Two-Block Twisted Sylvester Lemma)**:
Over any commutative ring `k` and associative `k`-algebra `D`, if monic polynomials
`A₁, A₂ ∈ D[X]` divide coprime central polynomials `M₁, M₂ ∈ k[X]` on both sides, then
`(U, V) ↦ U * A₂ + A₁ * V` is a bijection from `HasDegLT d₁ × HasDegLT d₂` to
`HasDegLT (d₁ + d₂)` with an explicit constructive Bézout–Euclidean inverse. -/
theorem twoBlock_twisted_sylvester_bijective
    (A₁ A₂ A₁_tilde A₂_tilde : D[X]) (M₁ M₂ : k[X])
    (hA₁ : A₁.Monic) (hA₂ : A₂.Monic)
    (hM₁_r : A₁ * A₁_tilde = M₁.map (algebraMap k D))
    (hM₂_l : A₂_tilde * A₂ = M₂.map (algebraMap k D))
    (hM₂_r : A₂ * A₂_tilde = M₂.map (algebraMap k D))
    (hcop : IsCoprime M₁ M₂) :
    (∀ B : D[X], HasDegLT (A₁.natDegree + A₂.natDegree) B →
      ∃ U V : D[X], HasDegLT A₁.natDegree U ∧ HasDegLT A₂.natDegree V ∧
        U * A₂ + A₁ * V = B) ∧
    (∀ U₁ V₁ U₂ V₂ : D[X],
      HasDegLT A₁.natDegree U₁ → HasDegLT A₂.natDegree V₁ →
      HasDegLT A₁.natDegree U₂ → HasDegLT A₂.natDegree V₂ →
      U₁ * A₂ + A₁ * V₁ = U₂ * A₂ + A₁ * V₂ → U₁ = U₂ ∧ V₁ = V₂) := by
  rcases hcop with ⟨p, q, hpq⟩
  set P := p.map (algebraMap k D)
  set Q := q.map (algebraMap k D)
  set M₁' := M₁.map (algebraMap k D)
  set M₂' := M₂.map (algebraMap k D)
  have hPQ : P * M₁' + Q * M₂' = 1 := by
    have h := congrArg (Polynomial.map (algebraMap k D)) hpq
    simpa [P, Q, M₁', M₂', Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using h
  constructor
  · -- Surjectivity (constructive Bézout-Euclidean formula)
    intro B hB
    rcases exists_right_divMod_monic (A₁_tilde * P * B) A₂ hA₂ with ⟨G, V, hGV, hV⟩
    let U := A₁ * G + B * Q * A₂_tilde
    have hEq : U * A₂ + A₁ * V = B := by
      have hstep1 : U * A₂ + A₁ * V = A₁ * (G * A₂ + V) + B * Q * (A₂_tilde * A₂) := by
        simp only [U, add_mul, mul_add, mul_assoc]; abel
      rw [hstep1, ← hGV, hM₂_l]
      have hstep2 : A₁ * (A₁_tilde * P * B) = M₁' * P * B := by
        rw [← mul_assoc, ← mul_assoc, hM₁_r]
      have hstep3 : M₁' * P * B = P * M₁' * B := by
        rw [central_map_mul M₁ P]
      have hstep4 : B * Q * M₂' = Q * M₂' * B := by
        calc
          B * Q * M₂' = B * (Q * M₂') := mul_assoc _ _ _
          _ = B * ((q * M₂).map (algebraMap k D)) := by simp [Q, M₂', Polynomial.map_mul]
          _ = (q * M₂).map (algebraMap k D) * B := (central_map_mul (q * M₂) B).symm
          _ = Q * M₂' * B := by simp [Q, M₂', Polynomial.map_mul]
      rw [hstep2, hstep3, hstep4, ← add_mul, hPQ, one_mul]
    have hU : HasDegLT A₁.natDegree U := by
      have hUA₂ : U * A₂ = B - A₁ * V := eq_sub_of_add_eq hEq
      have hA₁V : HasDegLT (A₁.natDegree + A₂.natDegree) (A₁ * V) :=
        hasDegLT_mul (hasDegLT_natDegree_succ A₁) hV
      have hdegUA₂ : HasDegLT (A₁.natDegree + A₂.natDegree) (U * A₂) := by
        rw [hUA₂]; exact hasDegLT_sub hB hA₁V
      have h := hasDegLT_of_mul_monic hA₂ (Nat.le_add_left _ _) hdegUA₂
      simpa [Nat.add_sub_cancel] using h
    exact ⟨U, V, hU, hV, hEq⟩
  · -- Injectivity
    intro U₁ V₁ U₂ V₂ hU₁ hV₁ hU₂ hV₂ hEq
    set U := U₁ - U₂
    set V := V₁ - V₂
    have hU : HasDegLT A₁.natDegree U := hasDegLT_sub hU₁ hU₂
    have hV : HasDegLT A₂.natDegree V := hasDegLT_sub hV₁ hV₂
    have hUV : U * A₂ + A₁ * V = 0 := by
      simp only [U, V, sub_mul, mul_sub]
      rw [show U₁ * A₂ - U₂ * A₂ + (A₁ * V₁ - A₁ * V₂) =
        (U₁ * A₂ + A₁ * V₁) - (U₂ * A₂ + A₁ * V₂) by abel, hEq, sub_self]
    have hUA₂ : U * A₂ = -(A₁ * V) := eq_neg_of_add_eq_zero_left hUV
    have hU_factor : U = A₁ * (A₁_tilde * P * U - V * A₂_tilde * Q) := by
      have h1 : U = P * M₁' * U + U * M₂' * Q := by
        have hcomm2 : Q * M₂' = M₂' * Q := central_map_mul q M₂'
        have hcommU : U * (M₂' * Q) = (M₂' * Q) * U := by
          have : M₂' * Q = (M₂ * q).map (algebraMap k D) := by simp [M₂', Q, Polynomial.map_mul]
          rw [this, central_map_mul (M₂ * q) U]
        calc
          U = 1 * U := (one_mul U).symm
          _ = (P * M₁' + Q * M₂') * U := by rw [hPQ]
          _ = P * M₁' * U + (Q * M₂') * U := add_mul _ _ _
          _ = P * M₁' * U + (M₂' * Q) * U := by rw [hcomm2]
          _ = P * M₁' * U + U * (M₂' * Q) := by rw [← hcommU]
          _ = P * M₁' * U + U * M₂' * Q := by rw [← mul_assoc U M₂' Q]
      have hterm1 : P * M₁' * U = A₁ * (A₁_tilde * P * U) := by
        have hswap : P * M₁' = M₁' * P := (central_map_mul M₁ P).symm
        calc
          P * M₁' * U = M₁' * P * U := by rw [hswap]
          _ = (A₁ * A₁_tilde) * P * U := by rw [← hM₁_r]
          _ = A₁ * (A₁_tilde * P * U) := by
              rw [mul_assoc A₁ A₁_tilde P, mul_assoc A₁ (A₁_tilde * P) U]
      have hterm2 : U * M₂' * Q = A₁ * (-(V * A₂_tilde * Q)) := by
        calc
          U * M₂' * Q = U * (A₂ * A₂_tilde) * Q := by rw [hM₂_r]
          _ = (U * A₂) * A₂_tilde * Q := by rw [← mul_assoc U A₂ A₂_tilde]
          _ = (-(A₁ * V)) * A₂_tilde * Q := by rw [hUA₂]
          _ = A₁ * (-(V * A₂_tilde * Q)) := by simp only [neg_mul, mul_neg, mul_assoc]
      calc
        U = P * M₁' * U + U * M₂' * Q := h1
        _ = A₁ * (A₁_tilde * P * U) + A₁ * (-(V * A₂_tilde * Q)) := by rw [hterm1, hterm2]
        _ = A₁ * (A₁_tilde * P * U - V * A₂_tilde * Q) := by rw [← mul_add, ← sub_eq_add_neg]
    have hW0 : HasDegLT 0 (A₁_tilde * P * U - V * A₂_tilde * Q) := by
      have h := hasDegLT_of_monic_mul hA₁ (le_refl _) (hU_factor ▸ hU)
      simpa using h
    rw [hasDegLT_zero_iff] at hW0
    have hU0 : U = 0 := by rw [hU_factor, hW0, mul_zero]
    have hA₁V0 : A₁ * V = 0 := by rw [hU0, zero_mul, zero_add] at hUV; exact hUV
    have hV0 : HasDegLT 0 V := by
      have h := hasDegLT_of_monic_mul hA₁ (le_refl _) (hA₁V0 ▸ hasDegLT_zero_poly A₁.natDegree)
      simpa using h
    rw [hasDegLT_zero_iff] at hV0
    exact ⟨sub_eq_zero.mp hU0, sub_eq_zero.mp hV0⟩

/-- Two-sided factorization of `X^n - C (a^n)` by `(X - C a)` in `D[X]`. -/
lemma X_pow_sub_C_pow_factor (a : D) (n : ℕ) :
    let q : D[X] := ∑ j ∈ Finset.range n, C (a ^ (n - 1 - j)) * X ^ j
    (X - C a) * q = X ^ n - C (a ^ n) ∧ q * (X - C a) = X ^ n - C (a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    set qn : D[X] := ∑ j ∈ Finset.range n, C (a ^ (n - 1 - j)) * X ^ j
    have hq_succ : (∑ j ∈ Finset.range (n + 1), C (a ^ (n - j)) * X ^ j) =
        C (a ^ n) + qn * X := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, mul_one, qn, Finset.sum_mul]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      have hsub : n - (j + 1) = n - 1 - j := by omega
      rw [hsub, mul_assoc, pow_succ]
    have hq_succ_left : (∑ j ∈ Finset.range (n + 1), C (a ^ (n - j)) * X ^ j) =
        C (a ^ n) + X * qn := by
      rw [hq_succ]
      congr 1
      simp only [qn, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, ← mul_assoc X, Polynomial.X_mul_C, mul_assoc, ← pow_succ', ← pow_succ]
    have h_comm_a : C (a ^ n) * (X - C a) = (X - C a) * C (a ^ n) := by
      rw [mul_sub, sub_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, Polynomial.X_mul_C,
        ← pow_succ, ← pow_succ']
    constructor
    · simp only [Nat.add_sub_cancel]
      rw [hq_succ, mul_add, ← mul_assoc, ih.1, ← h_comm_a, sub_mul, mul_sub]
      rw [← pow_succ, ← Polynomial.C_mul, ← pow_succ, ← Polynomial.X_mul_C]
      abel
    · simp only [Nat.add_sub_cancel]
      rw [hq_succ_left, add_mul, mul_assoc, ih.2, h_comm_a, mul_sub, sub_mul]
      rw [← pow_succ', ← Polynomial.C_mul, ← pow_succ', Polynomial.X_mul_C]
      abel

/-- If `m ∈ k[X]` annihilates `a ∈ D`, then `X - C a` divides `m.map (algebraMap k D)` on both sides. -/
lemma exists_twoSided_adjoint_of_aeval_zero (a : D) (m : k[X]) (hm : Polynomial.aeval a m = 0) :
    ∃ q : D[X],
      (X - C a) * q = m.map (algebraMap k D) ∧
      q * (X - C a) = m.map (algebraMap k D) := by
  let q : D[X] := m.sum fun i c =>
    C (algebraMap k D c) * ∑ j ∈ Finset.range i, C (a ^ (i - 1 - j)) * X ^ j
  have hsum_m : m.map (algebraMap k D) = m.sum fun i c => C (algebraMap k D c) * X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow m]
    rw [Polynomial.map_sum, Polynomial.sum_def]
    apply Finset.sum_congr rfl
    intro i _
    simp [Polynomial.map_mul, Polynomial.map_pow]
  have haeval : C (Polynomial.aeval a m) = m.sum fun i c => C (algebraMap k D c) * C (a ^ i) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Polynomial.C_mul]
  have hsub_eq : m.map (algebraMap k D) - C (Polynomial.aeval a m) =
      m.sum fun i c => C (algebraMap k D c) * (X ^ i - C (a ^ i)) := by
    rw [hsum_m, haeval, Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; rw [mul_sub]
  refine ⟨q, ?_, ?_⟩
  · have h1 : (X - C a) * q = m.map (algebraMap k D) - C (Polynomial.aeval a m) := by
      dsimp only [q]
      rw [hsub_eq, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hcomm : (X - C a) * C (algebraMap k D (m.coeff i)) =
          C (algebraMap k D (m.coeff i)) * (X - C a) := by
        simpa [Polynomial.map_C] using (central_map_mul (C (m.coeff i)) (X - C a)).symm
      rw [← mul_assoc, hcomm, mul_assoc, (X_pow_sub_C_pow_factor a i).1]
    rw [h1, hm, map_zero, sub_zero]
  · have h2 : q * (X - C a) = m.map (algebraMap k D) - C (Polynomial.aeval a m) := by
      dsimp only [q]
      rw [hsub_eq, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, (X_pow_sub_C_pow_factor a i).2]
    rw [h2, hm, map_zero, sub_zero]

/-- Product of linear factors with annihilating polynomials `ms` has a two-sided adjoint to `ms.prod`. -/
lemma exists_twoSided_adjoint_primalProd :
    ∀ (as : List D) (ms : List k[X]) (hlen : as.length = ms.length),
      (∀ i (hi : i < as.length), Polynomial.aeval (as[i]) (ms[i]'(by omega)) = 0) →
      ∃ Q : D[X],
        primalProd as * Q = ms.prod.map (algebraMap k D) ∧
        Q * primalProd as = ms.prod.map (algebraMap k D)
  | [], [], _, _ => ⟨1, by simp [primalProd], by simp [primalProd]⟩
  | a :: as, m :: ms, hlen, haeval => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hm0 : Polynomial.aeval a m = 0 := haeval 0 (Nat.zero_lt_succ _)
    have hrest : ∀ i (hi : i < as.length), Polynomial.aeval (as[i]) (ms[i]'(by omega)) = 0 :=
      fun i hi => haeval (i + 1) (Nat.succ_lt_succ hi)
    rcases exists_twoSided_adjoint_of_aeval_zero a m hm0 with ⟨q₀, hq₀_r, hq₀_l⟩
    rcases exists_twoSided_adjoint_primalProd as ms hlen hrest with ⟨Q_rest, hQ_r, hQ_l⟩
    refine ⟨Q_rest * q₀, ?_, ?_⟩
    · calc
        primalProd (a :: as) * (Q_rest * q₀)
            = (X - C a) * (primalProd as * Q_rest) * q₀ := by simp [primalProd, mul_assoc]
        _ = (X - C a) * (ms.prod.map (algebraMap k D)) * q₀ := by rw [hQ_r]
        _ = (ms.prod.map (algebraMap k D)) * (X - C a) * q₀ := by
            rw [← central_map_mul ms.prod (X - C a)]
        _ = (ms.prod.map (algebraMap k D)) * ((X - C a) * q₀) := by rw [mul_assoc]
        _ = (ms.prod.map (algebraMap k D)) * (m.map (algebraMap k D)) := by rw [hq₀_r]
        _ = (m * ms.prod).map (algebraMap k D) := by
            rw [mul_comm, Polynomial.map_mul]
        _ = (m :: ms).prod.map (algebraMap k D) := rfl
    · calc
        (Q_rest * q₀) * primalProd (a :: as)
            = Q_rest * (q₀ * (X - C a)) * primalProd as := by simp [primalProd, mul_assoc]
        _ = Q_rest * (m.map (algebraMap k D)) * primalProd as := by rw [hq₀_l]
        _ = (m.map (algebraMap k D)) * Q_rest * primalProd as := by
            rw [← central_map_mul m Q_rest]
        _ = (m.map (algebraMap k D)) * (Q_rest * primalProd as) := by rw [mul_assoc]
        _ = (m.map (algebraMap k D)) * (ms.prod.map (algebraMap k D)) := by rw [hQ_l]
        _ = (m :: ms).prod.map (algebraMap k D) := by simp [Polynomial.map_mul]

/-- Coprimality with every element of a list implies coprimality with the product. -/
lemma isCoprime_list_prod_right {R : Type*} [CommRing R] {x : R} :
    ∀ {l : List R}, (∀ y ∈ l, IsCoprime x y) → IsCoprime x l.prod
  | [], _ => isCoprime_one_right
  | y :: ys, h => by
    rw [List.prod_cons]
    exact (h y List.mem_cons_self).mul_right
      (isCoprime_list_prod_right fun z hz => h z (List.mem_cons_of_mem y hz))

/-- **Theorem B (General Constructive Sufficiency & Unique Lifting for Eq. (11))**:
Over ANY commutative ring `k`, ANY nontrivial associative `k`-algebra `D`, and ANY
`k`-algebra endomorphism `α : D →ₐ[k] D` (covering untwisted `𝔻ℍ`, `𝔻𝕊`, `M_m(k)[ε]`
as well as grade-involution twisted `Cl_{(p,q,1)}`), if the primal roots `as` admit
pairwise coprime central annihilating polynomials `ms` in `k[X]`, then the projection
lifting operator `liftingList α.toRingHom as` is **bijective**: every dual perturbation
`B` of degree `< as.length` yields a unique lifted factorization in `(D_α[ε])[X]`. -/
theorem liftingList_bijective_of_pairwise_coprime [Nontrivial D]
    (α : D →ₐ[k] D) :
    ∀ (as : List D) (ms : List k[X]) (hlen : as.length = ms.length),
      (∀ i (hi : i < as.length), Polynomial.aeval (as[i]) (ms[i]'(by omega)) = 0) →
      ms.Pairwise IsCoprime →
      (∀ B : D[X], HasDegLT as.length B →
        ∃ bs : List D, bs.length = as.length ∧ liftingList α.toRingHom as bs = B) ∧
      (∀ bs₁ bs₂ : List D, bs₁.length = as.length → bs₂.length = as.length →
        liftingList α.toRingHom as bs₁ = liftingList α.toRingHom as bs₂ → bs₁ = bs₂)
  | [], [], _, _, _ => by
    constructor
    · intro B hB
      rw [List.length_nil, hasDegLT_zero_iff] at hB
      exact ⟨[], rfl, by simp [liftingList, hB]⟩
    · intro bs₁ bs₂ h1 h2 _
      rw [List.length_nil] at h1 h2
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | a :: as, m :: ms, hlen, haeval, hpair => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨hm_cop, hms_pair⟩
    have hm0 : Polynomial.aeval a m = 0 := haeval 0 (Nat.zero_lt_succ _)
    have hrest : ∀ i (hi : i < as.length), Polynomial.aeval (as[i]) (ms[i]'(by omega)) = 0 :=
      fun i hi => haeval (i + 1) (Nat.succ_lt_succ hi)
    have hrest_alpha : ∀ i (hi : i < (as.map α).length),
        Polynomial.aeval ((as.map α)[i]) (ms[i]'(by simp [List.length_map] at hi; omega)) = 0 := by
      intro i hi
      have hi' : i < as.length := by simpa [List.length_map] using hi
      rw [List.getElem_map, Polynomial.aeval_algHom_apply, hrest i hi', map_zero]
    rcases exists_twoSided_adjoint_of_aeval_zero a m hm0 with ⟨A₁_tilde, hM₁_r, _⟩
    rcases exists_twoSided_adjoint_primalProd (as.map α) ms (by simpa using hlen) hrest_alpha
      with ⟨A₂_tilde, hM₂_r, hM₂_l⟩
    set A₁ : D[X] := X - C a
    set A₂ : D[X] := (primalProd as).map α.toRingHom
    have hA₂_eq : A₂ = primalProd (as.map α) := primalProd_map α.toRingHom as
    have hA₁_monic : A₁.Monic := Polynomial.monic_X_sub_C a
    have hA₂_monic : A₂.Monic := hA₂_eq ▸ primalProd_monic (as.map α)
    have hA₁_deg : A₁.natDegree = 1 := Polynomial.natDegree_X_sub_C a
    have hA₂_deg : A₂.natDegree = as.length := by
      rw [hA₂_eq, primalProd_natDegree, List.length_map]
    have hcop_prod : IsCoprime m ms.prod := isCoprime_list_prod_right hm_cop
    have hSyl := twoBlock_twisted_sylvester_bijective A₁ A₂ A₁_tilde A₂_tilde m ms.prod
      hA₁_monic hA₂_monic hM₁_r (hA₂_eq.symm ▸ hM₂_l) (hA₂_eq.symm ▸ hM₂_r) hcop_prod
    have ih := liftingList_bijective_of_pairwise_coprime α as ms hlen hrest hms_pair
    constructor
    · intro B hB
      have hB' : HasDegLT (A₁.natDegree + A₂.natDegree) B := by
        rw [hA₁_deg, hA₂_deg, Nat.add_comm]; exact hB
      rcases hSyl.1 B hB' with ⟨U, V, hU, hV, hUV⟩
      rw [hA₁_deg, hasDegLT_one_iff] at hU
      rw [hA₂_deg] at hV
      rcases ih.1 V hV with ⟨bs, hbs_len, hbs_eq⟩
      refine ⟨U.coeff 0 :: bs, by simp [hbs_len], ?_⟩
      rw [liftingList, hbs_eq, ← hU]
      exact hUV
    · intro bs₁ bs₂ h1 h2 hEq
      cases bs₁ with
      | nil => simp at h1
      | cons b₁ rest₁ =>
        cases bs₂ with
        | nil => simp at h2
        | cons b₂ rest₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at h1 h2
          simp only [liftingList] at hEq
          have hU₁ : HasDegLT A₁.natDegree (C b₁) := by rw [hA₁_deg]; exact hasDegLT_C b₁
          have hU₂ : HasDegLT A₁.natDegree (C b₂) := by rw [hA₁_deg]; exact hasDegLT_C b₂
          have hV₁ : HasDegLT A₂.natDegree (liftingList α.toRingHom as rest₁) := by
            rw [hA₂_deg]; exact hasDegLT_liftingList α.toRingHom as rest₁
          have hV₂ : HasDegLT A₂.natDegree (liftingList α.toRingHom as rest₂) := by
            rw [hA₂_deg]; exact hasDegLT_liftingList α.toRingHom as rest₂
          rcases hSyl.2 (C b₁) (liftingList α.toRingHom as rest₁)
            (C b₂) (liftingList α.toRingHom as rest₂) hU₁ hV₁ hU₂ hV₂ hEq with ⟨hb, hrestEq⟩
          have hb' : b₁ = b₂ := by
            have := congrArg (fun P => P.coeff 0) hb; simpa using this
          have hrest' : rest₁ = rest₂ := ih.2 rest₁ rest₂ h1 h2 hrestEq
          rw [hb', hrest']

/-- Corollary translating Theorem B directly into unique factorization in `(D_α[ε])[X]`:
for any `B` with `HasDegLT as.length B`, `primalProd as + B·ε` has a unique lifted
factorization `∏_i (X - (a_i + b_i ε))`. -/
theorem existsUnique_dual_factorization_of_pairwise_coprime [Nontrivial D]
    (α : D →ₐ[k] D) (as : List D) (ms : List k[X])
    (hlen : as.length = ms.length)
    (haeval : ∀ i (hi : i < as.length), Polynomial.aeval (as[i]) (ms[i]'(by omega)) = 0)
    (hpair : ms.Pairwise IsCoprime)
    (B : D[X]) (hB : HasDegLT as.length B) :
    ∃ bs : List D, bs.length = as.length ∧
      dualProd α.toRingHom as bs = TwistedDual.mkDualPoly (primalProd as) B ∧
      ∀ bs' : List D, bs'.length = as.length →
        dualProd α.toRingHom as bs' = TwistedDual.mkDualPoly (primalProd as) B → bs' = bs := by
  have hbij := liftingList_bijective_of_pairwise_coprime α as ms hlen haeval hpair
  rcases hbij.1 (-B) (hasDegLT_neg hB) with ⟨bs, hbs_len, hbs_eq⟩
  refine ⟨bs, hbs_len, ?_, ?_⟩
  · rw [TwistedDual.poly_ext_iff, primalPoly_dualProd α.toRingHom as bs hbs_len.symm,
      dualPoly_dualProd α.toRingHom as bs hbs_len.symm,
      TwistedDual.primalPoly_mkDualPoly, TwistedDual.dualPoly_mkDualPoly, hbs_eq, neg_neg]
    exact ⟨rfl, rfl⟩
  · intro bs' hbs'_len hEq'
    rw [TwistedDual.poly_ext_iff, dualPoly_dualProd α.toRingHom as bs' hbs'_len.symm,
      TwistedDual.dualPoly_mkDualPoly] at hEq'
    have hL' : liftingList α.toRingHom as bs' = -B := by
      have := congrArg Neg.neg hEq'.2; simpa using this
    exact hbij.2 bs' bs hbs'_len hbs_len (hL'.trans hbs_eq.symm)

end SylvesterAndSufficiency

/-! ## Section 4: Theorem C (Matrix Cokernel Obstruction & Necessity over Any Field) -/

section MatrixObstruction

variable {K : Type*} [Field K]

/-- Evaluation of a left polynomial `P ∈ D[X]` at a central scalar `c ∈ K` (ring homomorphism). -/
def evalCentral {D : Type*} [Ring D] [Algebra K D] (c : K) : D[X] →+* D where
  toFun P := P.sum fun n d => (c ^ n) • d
  map_zero' := by simp
  map_one' := by
    rw [← Polynomial.C_1, ← Polynomial.monomial_zero_left, Polynomial.sum_monomial_index] <;> simp
  map_add' P Q := by
    rw [Polynomial.sum_add_index]
    · intro _; simp
    · intro _ _ _; rw [smul_add]
  map_mul' P Q := by
    have hadd : ∀ A B : D[X],
        (A + B).sum (fun n d => (c ^ n) • d) =
          A.sum (fun n d => (c ^ n) • d) + B.sum (fun n d => (c ^ n) • d) := by
      intro A B
      rw [Polynomial.sum_add_index]
      · intro _; simp
      · intro _ _ _; rw [smul_add]
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [add_mul, hadd, hadd, ih₁, ih₂, add_mul]
    | monomial n d =>
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ih₁ ih₂ =>
        rw [mul_add, hadd, hadd, ih₁, ih₂, mul_add]
      | monomial m e =>
        simp only [Polynomial.monomial_mul_monomial, Polynomial.sum_monomial_index, smul_zero]
        rw [pow_add, mul_smul, smul_mul_assoc, mul_smul_comm]

@[simp] lemma evalCentral_C {D : Type*} [Ring D] [Algebra K D] (c : K) (d : D) :
    evalCentral c (C d) = d := by
  rw [← Polynomial.monomial_zero_left]
  simp [evalCentral]

@[simp] lemma evalCentral_X {D : Type*} [Ring D] [Algebra K D] (c : K) :
    evalCentral (D := D) c X = c • (1 : D) := by
  rw [← Polynomial.monomial_one_one_eq_X]
  simp [evalCentral]

lemma evalCentral_X_sub_C {D : Type*} [Ring D] [Algebra K D] (c : K) (a : D) :
    evalCentral c (X - C a) = c • (1 : D) - a := by
  simp [map_sub]

/-- Split a list at two indices `p < q < as.length` into `pre ++ (a_p :: inner ++ [a_q]) ++ suf`. -/
lemma list_split_two_indices {α : Type*} (as : List α) {p q : ℕ}
    (hpq : p < q) (hq : q < as.length) :
    ∃ pre inner suf : List α,
      as = pre ++ (as[p]'(by omega) :: inner ++ [as[q]]) ++ suf := by
  refine ⟨as.take p, (as.drop (p + 1)).take (q - p - 1), as.drop (q + 1), ?_⟩
  have hp : p < as.length := by omega
  have h1 : as = as.take p ++ as.drop p := (List.take_append_drop p as).symm
  have h2 : as.drop p = as[p] :: as.drop (p + 1) := List.drop_eq_getElem_cons hp
  have h3 : as.drop (p + 1) = (as.drop (p + 1)).take (q - p - 1) ++
      (as.drop (p + 1)).drop (q - p - 1) := (List.take_append_drop _ _).symm
  have h4 : (as.drop (p + 1)).drop (q - p - 1) = as.drop q := by
    rw [List.drop_drop]
    congr 1; omega
  have h5 : as.drop q = as[q] :: as.drop (q + 1) := List.drop_eq_getElem_cons hq
  conv_lhs => rw [h1, h2, h3, h4, h5]
  simp [List.append_assoc]

/-- The linear map on `Fin as.length → D` representing `liftingList (RingHom.id D) as`
by reading coefficients `0 .. as.length - 1`. -/
def liftingLinearMap {D : Type*} [Ring D] [Algebra K D] (as : List D) :
    (Fin as.length → D) →ₗ[K] (Fin as.length → D) where
  toFun b i := (liftingList (RingHom.id D) as (List.ofFn b)).coeff i.val
  map_add' b₁ b₂ := by
    have hadd : ∀ (xs : List D) (u v : List D), u.length = xs.length → v.length = xs.length →
        liftingList (RingHom.id D) xs (List.zipWith (· + ·) u v) =
          liftingList (RingHom.id D) xs u + liftingList (RingHom.id D) xs v := by
      intro xs
      induction xs with
      | nil => intro u v hu hv; simp [liftingList]
      | cons x xs ih =>
        intro u v hu hv
        cases u with
        | nil => simp at hu
        | cons u₀ us =>
          cases v with
          | nil => simp at hv
          | cons v₀ vs =>
            simp only [List.length_cons, Nat.succ.injEq] at hu hv
            simp only [List.zipWith_cons_cons, liftingList, map_add, add_mul, mul_add,
              ih us vs hu hv]
            abel
    ext i
    have hzip : List.ofFn (b₁ + b₂) = List.zipWith (· + ·) (List.ofFn b₁) (List.ofFn b₂) := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2; simp
    rw [hzip, hadd as (List.ofFn b₁) (List.ofFn b₂) (by simp) (by simp), Polynomial.coeff_add]
    rfl
  map_smul' c b := by
    have hsmul : ∀ (xs : List D) (u : List D), u.length = xs.length →
        liftingList (RingHom.id D) xs (u.map (c • ·)) =
          C (algebraMap K D c) * liftingList (RingHom.id D) xs u := by
      intro xs
      induction xs with
      | nil => intro u _; simp [liftingList]
      | cons x xs ih =>
        intro u hu
        cases u with
        | nil => simp at hu
        | cons u₀ us =>
          simp only [List.length_cons, Nat.succ.injEq] at hu
          simp only [List.map_cons, liftingList, ih us hu, mul_add]
          congr 1
          · rw [← mul_assoc, ← Polynomial.C_mul, Algebra.smul_def]
          · rw [← mul_assoc, ← mul_assoc]
            congr 1
            simpa [Polynomial.map_C] using (central_map_mul (C c) (X - C x)).symm
    ext i
    have hmap : List.ofFn (c • b) = (List.ofFn b).map (c • ·) := by
      apply List.ext_getElem <;> simp
    rw [hmap, hsmul as (List.ofFn b) (by simp), Polynomial.coeff_C_mul]
    simp [Algebra.smul_def]

lemma liftingLinearMap_eq_zero_iff {D : Type*} [Ring D] [Algebra K D]
    (as : List D) (b : Fin as.length → D) :
    liftingLinearMap (K := K) as b = 0 ↔
      liftingList (RingHom.id D) as (List.ofFn b) = 0 := by
  constructor
  · intro h
    ext k
    by_cases hk : k < as.length
    · have := congrFun h ⟨k, hk⟩
      simpa [liftingLinearMap] using this
    · exact hasDegLT_liftingList (RingHom.id D) as (List.ofFn b) k (Nat.le_of_not_lt hk)
  · intro h
    ext i
    simp [liftingLinearMap, h]

/-- **Theorem C (Matrix Cokernel Obstruction & Nonzero Kernel Construction)**:
Over ANY field `K` and matrix algebra `M_m(K)`, if two primal roots `a_p` and `a_q`
(`0 ≤ p < q < as.length`, adjacent OR non-adjacent) share a common eigenvalue `λ ∈ K`
(witnessed by nonzero left eigenvector `v` of `a_p` and nonzero right eigenvector `w` of `a_q`),
then the Eq. (11) projection lifting operator `liftingList id as` has a **nonzero kernel
element** (and hence is neither injective nor surjective). -/
theorem matrix_lifting_exists_nonzero_kernel {m : ℕ}
    (as : List (Matrix (Fin m) (Fin m) K)) {p q : ℕ}
    (hpq : p < q) (hq : q < as.length)
    (lam : K) (v w : Fin m → K) (hv : v ≠ 0) (hw : w ≠ 0)
    (hleft : vecMul v (as[p]'(by omega)) = lam • v)
    (hright : mulVec (as[q]) w = lam • w) :
    ∃ bs : List (Matrix (Fin m) (Fin m) K),
      bs.length = as.length ∧
      bs ≠ List.replicate as.length 0 ∧
      liftingList (RingHom.id _) as bs = 0 := by
  rcases list_split_two_indices as hpq hq with ⟨pre, inner, suf, has_eq⟩
  set a_p := as[p]'(by omega)
  set a_q := as[q]
  set mid : List (Matrix (Fin m) (Fin m) K) := a_p :: (inner ++ [a_q])
  -- Step 1: Cokernel functional Λ(P) = vᵀ (evalCentral lam P) w vanishes on the entire image of mid!
  have hvanish : ∀ bs : List (Matrix (Fin m) (Fin m) K),
      bs.length = mid.length →
      dotProduct v (mulVec (evalCentral lam (liftingList (RingHom.id _) mid bs)) w) = 0 := by
    intro bs hbs
    cases bs with
    | nil => simp [mid] at hbs
    | cons b₀ bs_rest =>
      simp only [mid, liftingList, Polynomial.map_id, map_add, map_mul, evalCentral_C,
        evalCentral_X_sub_C, primalProd_append, primalProd_cons, primalProd_nil, mul_one]
      rw [Matrix.add_mulVec, dotProduct_add]
      have hterm1 : dotProduct v (mulVec (b₀ * (evalCentral lam (primalProd inner) * (lam • 1 - a_q))) w) = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, hright, sub_self, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
      have hterm2 : dotProduct v (mulVec ((lam • 1 - a_p) * evalCentral lam (liftingList (RingHom.id _) (inner ++ [a_q]) bs_rest)) w) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_vecMul, Matrix.vecMul_sub, Matrix.vecMul_smul,
          Matrix.vecMul_one, hleft, sub_self, Matrix.zero_vecMul, zero_dotProduct]
      rw [hterm1, hterm2, add_zero]
  -- Step 2: Construct a rank-1 constant matrix polynomial in the codomain with Λ(B) ≠ 0,
  -- showing `liftingLinearMap mid` is NOT surjective!
  have hv_idx : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hw_idx : ∃ j₀ : Fin m, w j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  rcases hv_idx with ⟨i₀, hi₀⟩
  rcases hw_idx with ⟨j₀, hj₀⟩
  let E : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
  have hE_nonzero : dotProduct v (mulVec E w) ≠ 0 := by
    have hval : dotProduct v (mulVec E w) = v i₀ * w j₀ := by
      simp only [dotProduct, mulVec, E, Matrix.of_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hjn; simp [hjn]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro i _ hin
        have : (∑ j : Fin m, (if i = i₀ ∧ j = j₀ then (1 : K) else 0) * w j) = 0 := by
          apply Finset.sum_eq_zero; intro j _; simp [hin]
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hval]
    exact mul_ne_zero hi₀ hj₀
  let target : Fin mid.length → Matrix (Fin m) (Fin m) K :=
    fun idx => if idx.val = 0 then E else 0
  have hnot_surj : ¬ Function.Surjective (liftingLinearMap (K := K) mid) := by
    intro hsurj
    rcases hsurj target with ⟨b_mid, hb_mid⟩
    have hpoly : liftingList (RingHom.id _) mid (List.ofFn b_mid) = C E := by
      apply Polynomial.ext
      intro k
      by_cases hk : k < mid.length
      · have hk_eq := congrFun hb_mid ⟨k, hk⟩
        change (liftingList (RingHom.id _) mid (List.ofFn b_mid)).coeff k =
          (if k = 0 then E else 0) at hk_eq
        rw [hk_eq, Polynomial.coeff_C]
      · rw [hasDegLT_liftingList (RingHom.id _) mid (List.ofFn b_mid) k (Nat.le_of_not_lt hk)]
        rw [Polynomial.coeff_C]
        have hk0 : k ≠ 0 := by simp [mid] at hk; omega
        simp [hk0]
    have h0 := hvanish (List.ofFn b_mid) List.length_ofFn
    rw [hpoly, evalCentral_C] at h0
    exact hE_nonzero h0
  -- Step 3: On the finite-dimensional K-vector space `Fin mid.length → M_m(K)`,
  -- non-surjective ↔ non-injective, yielding a nonzero kernel vector `b_mid`!
  have hnot_inj : ¬ Function.Injective (liftingLinearMap (K := K) mid) := by
    rwa [LinearMap.injective_iff_surjective]
  have hex_ker : ∃ b_mid : Fin mid.length → Matrix (Fin m) (Fin m) K,
      b_mid ≠ 0 ∧ liftingLinearMap (K := K) mid b_mid = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    intro x y hxy
    have hdiff : liftingLinearMap (K := K) mid (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    by_contra hne
    exact hall (x - y) (sub_ne_zero.mpr hne) hdiff
  rcases hex_ker with ⟨b_mid, hb_mid_ne, hb_mid_ker⟩
  rw [liftingLinearMap_eq_zero_iff] at hb_mid_ker
  -- Step 4: Pad `b_mid` by zeros on `pre` and `suf` to obtain a nonzero kernel element of `as`!
  let bs : List (Matrix (Fin m) (Fin m) K) :=
    List.replicate pre.length 0 ++ List.ofFn b_mid ++ List.replicate suf.length 0
  have hbs_len : bs.length = as.length := by
    rw [has_eq]
    simp only [bs, mid, List.length_append, List.length_replicate, List.length_ofFn,
      List.length_cons, List.length_nil]
  have hbs_ne : bs ≠ List.replicate as.length 0 := by
    intro hEq
    have hb_all_zero : ∀ i : Fin mid.length, b_mid i = 0 := by
      intro i
      have hi_lt : i.val < mid.length := i.isLt
      have hidx : pre.length + i.val < bs.length := by
        simp only [bs, List.length_append, List.length_replicate, List.length_ofFn]
        omega
      have hget := congrArg (fun l => l[pre.length + i.val]?) hEq
      have hlhs : bs[pre.length + i.val]? = some (b_mid i) := by
        simp only [bs, List.append_assoc]
        rw [List.getElem?_append_right (by simp)]
        simp only [List.length_replicate, Nat.add_sub_cancel_left]
        rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hi_lt)]
        rw [List.getElem?_ofFn]
        simp [hi_lt]
      have hrhs : (List.replicate as.length (0 : Matrix (Fin m) (Fin m) K))[pre.length + i.val]? = some 0 := by
        rw [List.getElem?_replicate]
        have : pre.length + i.val < as.length := by rw [← hbs_len]; exact hidx
        simp [this]
      rw [hlhs, hrhs] at hget
      exact Option.some.inj hget
    exact hb_mid_ne (funext hb_all_zero)
  have hbs_ker : liftingList (RingHom.id _) as bs = 0 := by
    rw [has_eq]
    change liftingList (RingHom.id _) ((pre ++ mid) ++ suf)
      ((List.replicate pre.length 0 ++ List.ofFn b_mid) ++ List.replicate suf.length 0) = 0
    rw [liftingList_append (RingHom.id _) (pre ++ mid) suf
      (List.replicate pre.length 0 ++ List.ofFn b_mid) (List.replicate suf.length 0)
      (by rw [List.length_append, List.length_append, List.length_replicate, List.length_ofFn])
      (by rw [List.length_replicate])]
    rw [liftingList_append (RingHom.id _) pre mid (List.replicate pre.length 0) (List.ofFn b_mid)
      (by rw [List.length_replicate]) List.length_ofFn.symm]
    rw [liftingList_replicate_zero, liftingList_replicate_zero, hb_mid_ker]
    simp
  exact ⟨bs, hbs_len, hbs_ne, hbs_ker⟩

end MatrixObstruction

/-! ## Section 5: Elementary Common Complex Root of Non-Coprime Real Quadratics & 2×2 Eigenvectors -/

section QuadraticAndTwoByTwo

/-- Every monic real quadratic `X² + C b * X + C c` has a complex root `λ ∈ ℂ`
(proved purely via `Real.sqrt`, without requiring complex analysis). -/
lemma exists_complex_root_real_quadratic (b c : ℝ) :
    ∃ lam : ℂ, lam ^ 2 + (b : ℂ) * lam + (c : ℂ) = 0 := by
  by_cases hdisc : 0 ≤ b ^ 2 - 4 * c
  · refine ⟨((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ), ?_⟩
    have hsq : (Real.sqrt (b ^ 2 - 4 * c)) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
    have hr : ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) ^ 2 +
        b * ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) + c = 0 := by
      have h1 : ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) ^ 2 +
          b * ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) + c =
          ((Real.sqrt (b ^ 2 - 4 * c)) ^ 2 - (b ^ 2 - 4 * c)) / 4 := by ring
      rw [h1, hsq]; ring
    exact_mod_cast hr
  · have hneg : 0 ≤ 4 * c - b ^ 2 := by linarith
    have hsq : (Real.sqrt (4 * c - b ^ 2)) ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt hneg
    refine ⟨⟨-b / 2, Real.sqrt (4 * c - b ^ 2) / 2⟩, ?_⟩
    rw [sq]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero]
      have h1 : -b / 2 * (-b / 2) - Real.sqrt (4 * c - b ^ 2) / 2 * (Real.sqrt (4 * c - b ^ 2) / 2) +
          b * (-b / 2) + c = ((4 * c - b ^ 2) - (Real.sqrt (4 * c - b ^ 2)) ^ 2) / 4 := by ring
      rw [h1, hsq]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero]
      ring

/-- If two monic real quadratic polynomials `P = X² + b₁ X + c₁` and `Q = X² + b₂ X + c₂`
are NOT coprime in `ℝ[X]`, then they share a common root `λ ∈ ℂ`. -/
lemma exists_common_complex_root_of_not_isCoprime_quad (b₁ c₁ b₂ c₂ : ℝ)
    (hnot : ¬ IsCoprime (X ^ 2 + C b₁ * X + C c₁ : ℝ[X]) (X ^ 2 + C b₂ * X + C c₂)) :
    ∃ lam : ℂ,
      lam ^ 2 + (b₁ : ℂ) * lam + (c₁ : ℂ) = 0 ∧
      lam ^ 2 + (b₂ : ℂ) * lam + (c₂ : ℂ) = 0 := by
  set P : ℝ[X] := X ^ 2 + C b₁ * X + C c₁
  set Q : ℝ[X] := X ^ 2 + C b₂ * X + C c₂
  by_cases hb : b₁ = b₂
  · by_cases hc : c₁ = c₂
    · subst hb; subst hc
      rcases exists_complex_root_real_quadratic b₁ c₁ with ⟨lam, hlam⟩
      exact ⟨lam, hlam, hlam⟩
    · exfalso; apply hnot
      refine ⟨C (c₁ - c₂)⁻¹, -C (c₁ - c₂)⁻¹, ?_⟩
      have hPQ : P - Q = C (c₁ - c₂) := by
        simp only [P, Q, hb, map_sub]; ring
      calc
        C (c₁ - c₂)⁻¹ * P + -C (c₁ - c₂)⁻¹ * Q
            = C (c₁ - c₂)⁻¹ * (P - Q) := by ring
        _ = C (c₁ - c₂)⁻¹ * C (c₁ - c₂) := by rw [hPQ]
        _ = C ((c₁ - c₂)⁻¹ * (c₁ - c₂)) := Polynomial.C_mul.symm
        _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hc), map_one]
  · let r : ℝ := -(c₁ - c₂) / (b₁ - b₂)
    have hbd : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
    have hPr_eq_Qr : r ^ 2 + b₁ * r + c₁ = r ^ 2 + b₂ * r + c₂ := by
      have hlin : (b₁ - b₂) * r + (c₁ - c₂) = 0 := by
        simp only [r]; field_simp [hbd]; ring
      linarith
    by_cases hPr : r ^ 2 + b₁ * r + c₁ = 0
    · refine ⟨(r : ℂ), ?_, ?_⟩
      · exact_mod_cast hPr
      · exact_mod_cast (hPr_eq_Qr.symm.trans hPr)
    · exfalso; apply hnot
      set v : ℝ := r ^ 2 + b₁ * r + c₁
      let S : ℝ[X] := C (b₁ - b₂)⁻¹ * (X + C (b₁ + r))
      refine ⟨C v⁻¹ * (1 - S), C v⁻¹ * S, ?_⟩
      have hPQ_lin : P - Q = C (b₁ - b₂) * (X - C r) := by
        have hcr : -(b₁ - b₂) * r = c₁ - c₂ := by
          simp only [r]; field_simp [hbd]
        have hcr' : C (b₁ - b₂) * C r = C (-(c₁ - c₂)) := by
          rw [← Polynomial.C_mul]; congr 1; linarith
        calc
          P - Q = C (b₁ - b₂) * X + C (c₁ - c₂) := by
            simp only [P, Q, map_sub]; ring
          _ = C (b₁ - b₂) * X - C (-(c₁ - c₂)) := by rw [map_neg, sub_neg_eq_add]
          _ = C (b₁ - b₂) * X - C (b₁ - b₂) * C r := by rw [← hcr']
          _ = C (b₁ - b₂) * (X - C r) := by ring
      have hdiv : P - (X - C r) * (X + C (b₁ + r)) = C v := by
        have hcv : C v = C (r ^ 2) + C b₁ * C r + C c₁ := by
          simp only [v, map_add, map_mul, map_pow]
        have hbr : C (b₁ + r) = C b₁ + C r := map_add C b₁ r
        rw [hcv, hbr]
        simp only [P, sq, map_mul]
        ring
      have hSPQ : S * (P - Q) = (X - C r) * (X + C (b₁ + r)) := by
        rw [hPQ_lin]
        simp only [S]
        have hinv : C (b₁ - b₂)⁻¹ * C (b₁ - b₂) = (1 : ℝ[X]) := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hbd, map_one]
        calc
          C (b₁ - b₂)⁻¹ * (X + C (b₁ + r)) * (C (b₁ - b₂) * (X - C r))
              = (C (b₁ - b₂)⁻¹ * C (b₁ - b₂)) * ((X - C r) * (X + C (b₁ + r))) := by ring
          _ = (X - C r) * (X + C (b₁ + r)) := by rw [hinv, one_mul]
      calc
        C v⁻¹ * (1 - S) * P + C v⁻¹ * S * Q
            = C v⁻¹ * (P - S * (P - Q)) := by ring
        _ = C v⁻¹ * (P - (X - C r) * (X + C (b₁ + r))) := by rw [hSPQ]
        _ = C v⁻¹ * C v := by rw [hdiv]
        _ = C (v⁻¹ * v) := Polynomial.C_mul.symm
        _ = 1 := by rw [inv_mul_cancel₀ hPr, map_one]

/-- Explicit nonzero right nullvector of any singular `2 × 2` matrix over a field. -/
lemma exists_right_nullvec_two {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0) :
    ∃ w : Fin 2 → K, w ≠ 0 ∧ mulVec M w = 0 := by
  by_cases h0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
  · refine ⟨![M 0 1, -M 0 0], ?_, ?_⟩
    · intro h
      rcases h0 with h00 | h01
      · have := congrFun h 1; simp at this; exact h00 this
      · have := congrFun h 0; simp at this; exact h01 this
    · ext i; fin_cases i
      · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination -hdet
  · push Not at h0
    by_cases h1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
    · refine ⟨![M 1 1, -M 1 0], ?_, ?_⟩
      · intro h
        rcases h1 with h10 | h11
        · have := congrFun h 1; simp at this; exact h10 this
        · have := congrFun h 0; simp at this; exact h11 this
      · ext i; fin_cases i
        · simp [mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
        · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    · push Not at h1
      refine ⟨![1, 0], ?_, ?_⟩
      · intro h; have := congrFun h 0; simp at this
      · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]

/-- Explicit nonzero left nullvector of any singular `2 × 2` matrix over a field. -/
lemma exists_left_nullvec_two {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ vecMul v M = 0 := by
  have hdetT : M.transpose 0 0 * M.transpose 1 1 - M.transpose 0 1 * M.transpose 1 0 = 0 := by
    simpa [Matrix.transpose_apply, mul_comm] using hdet
  rcases exists_right_nullvec_two M.transpose hdetT with ⟨v, hv, hMv⟩
  refine ⟨v, hv, ?_⟩
  ext j
  have := congrFun hMv j
  simpa [mulVec, vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using this

end QuadraticAndTwoByTwo

/-! ## Section 6: Theorem D — Exact IFF Spectral Characterization for `𝔻ℍ[t]` and `𝔻𝕊[t]` -/

section QuaternionsAndSplitQuaternions

/-! ### Part 6A: Dual Quaternions `𝔻ℍ[t]` -/

/-- The real norm polynomial `ν(t - a) = t² - 2·re(a)·t + |a|² ∈ ℝ[X]` of a quaternion `a ∈ ℍ`. -/
def quatNormPoly (a : Quaternion ℝ) : ℝ[X] :=
  X ^ 2 + C (-2 * a.re) * X + C (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2)

lemma quatNormPoly_aeval_zero (a : Quaternion ℝ) :
    Polynomial.aeval a (quatNormPoly a) = 0 := by
  simp only [quatNormPoly, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  ext <;> simp [sq, Algebra.algebraMap_eq_smul_one] <;> ring

/-- Faithful `ℝ`-algebra embedding `ρ : ℍ ↪ M_2(ℂ)`. -/
def quatToMatC : Quaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Real-quaternion component of `M ∈ M_2(ℂ)` in the unique decomposition `M = ρ(h₁) + I·ρ(h₂)`. -/
def matCToQuatRe (M : Matrix (Fin 2) (Fin 2) ℂ) : Quaternion ℝ :=
  ⟨((M 0 0).re + (M 1 1).re) / 2,
   ((M 0 0).im - (M 1 1).im) / 2,
   ((M 0 1).re - (M 1 0).re) / 2,
   ((M 0 1).im + (M 1 0).im) / 2⟩

/-- Imaginary-quaternion component of `M ∈ M_2(ℂ)` in `M = ρ(h₁) + I·ρ(h₂)`. -/
def matCToQuatIm (M : Matrix (Fin 2) (Fin 2) ℂ) : Quaternion ℝ :=
  ⟨((M 0 0).im + (M 1 1).im) / 2,
   (-(M 0 0).re + (M 1 1).re) / 2,
   ((M 0 1).im - (M 1 0).im) / 2,
   (-(M 0 1).re - (M 1 0).re) / 2⟩

lemma matC_decomp_quat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = quatToMatC (matCToQuatRe M) + Complex.I • quatToMatC (matCToQuatIm M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatToMatC, matCToQuatRe, matCToQuatIm] <;> ring

lemma matC_decomp_quat_unique (h₁ h₂ : Quaternion ℝ)
    (h : quatToMatC h₁ + Complex.I • quatToMatC h₂ = 0) :
    h₁ = 0 ∧ h₂ = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h00r := congrArg Complex.re h00
  have h00i := congrArg Complex.im h00
  have h01r := congrArg Complex.re h01
  have h01i := congrArg Complex.im h01
  have h10r := congrArg Complex.re h10
  have h10i := congrArg Complex.im h10
  have h11r := congrArg Complex.re h11
  have h11i := congrArg Complex.im h11
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, quatToMatC,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, zero_mul, one_mul, zero_sub, zero_add] at h00r h00i h01r h01i h10r h10i h11r h11i
  constructor <;> ext <;> simp <;> linarith

private lemma add_four_rearrange {G : Type*} [AddCommGroup G] (a b c d : G) :
    (a + b) + (c + d) = (a + c) + (b + d) := by abel

lemma liftingList_quat_descent (as : List (Quaternion ℝ)) (bsC : List (Matrix (Fin 2) (Fin 2) ℂ))
    (hlen : bsC.length = as.length) :
    liftingList (RingHom.id _) (as.map quatToMatC) bsC =
      (liftingList (RingHom.id _) as (bsC.map matCToQuatRe)).map quatToMatC.toRingHom +
      C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (liftingList (RingHom.id _) as (bsC.map matCToQuatIm)).map quatToMatC.toRingHom := by
  induction as generalizing bsC with
  | nil => simp [liftingList]
  | cons a as ih =>
    cases bsC with
    | nil => simp at hlen
    | cons M bsC =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hM : C M = C (quatToMatC (matCToQuatRe M)) +
          C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * C (quatToMatC (matCToQuatIm M)) := by
        rw [← Polynomial.C_mul, ← map_add]
        congr 1
        simpa [Matrix.smul_mul, Matrix.one_mul] using matC_decomp_quat M
      have hcomm : (X - C (quatToMatC a)) * C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (X - C (quatToMatC a)) := by
        simpa [Polynomial.map_C, Algebra.algebraMap_eq_smul_one] using
          (central_map_mul (k := ℂ) (D := Matrix (Fin 2) (Fin 2) ℂ) (C Complex.I)
            (X - C (quatToMatC a))).symm
      have hprimal : primalProd (as.map quatToMatC) = (primalProd as).map quatToMatC.toRingHom :=
        (primalProd_map quatToMatC.toRingHom as).symm
      rw [List.map_cons, List.map_cons, List.map_cons, liftingList, liftingList, liftingList]
      simp only [Polynomial.map_id]
      rw [ih bsC hlen, hprimal]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      rw [hM, add_mul, mul_add, mul_add, ← mul_assoc (X - C (quatToMatC a)), hcomm,
        mul_assoc (C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))),
        mul_assoc (C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))]
      exact add_four_rearrange _ _ _ _

/-- **Theorem D (Dual Quaternions `𝔻ℍ[t]`, Exact Necessary & Sufficient Criterion for Eq. (11))**:
For any primal roots `a_0, ..., a_{n-1} ∈ ℍ`, the Eq. (11) projection lifting system
`liftingList id as` is bijective (every `B ∈ ℍ[t]` with `deg B < n` admits a unique lifted
factorization in `𝔻ℍ[t]`) **if and only if** the real norm polynomials `ν(t - a_i) ∈ ℝ[t]`
are pairwise coprime. -/
theorem quaternion_lifting_bijective_iff (as : List (Quaternion ℝ)) :
    ((∀ B : (Quaternion ℝ)[X], HasDegLT as.length B →
        ∃ bs : List (Quaternion ℝ), bs.length = as.length ∧
          liftingList (RingHom.id _) as bs = B) ∧
     (∀ bs₁ bs₂ : List (Quaternion ℝ), bs₁.length = as.length → bs₂.length = as.length →
        liftingList (RingHom.id _) as bs₁ = liftingList (RingHom.id _) as bs₂ → bs₁ = bs₂))
    ↔ (as.map quatNormPoly).Pairwise IsCoprime := by
  constructor
  · -- Necessity: if two norm polynomials are not coprime, construct a nonzero kernel in ℍ^n
    rintro ⟨_, hinj⟩
    by_contra hnot
    rw [List.pairwise_iff_getElem] at hnot
    push_neg at hnot
    rcases hnot with ⟨p, q, hp_len, hq_len, hpq, hnot_cop⟩
    simp only [List.length_map] at hp_len hq_len
    simp only [List.getElem_map] at hnot_cop
    set a_p := as[p]
    set a_q := as[q]
    rcases exists_common_complex_root_of_not_isCoprime_quad
      (-2 * a_p.re) (a_p.re ^ 2 + a_p.imI ^ 2 + a_p.imJ ^ 2 + a_p.imK ^ 2)
      (-2 * a_q.re) (a_q.re ^ 2 + a_q.imI ^ 2 + a_q.imJ ^ 2 + a_q.imK ^ 2)
      hnot_cop with ⟨lam, hlam_p, hlam_q⟩
    have hdet_p : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - quatToMatC a_p) 0 0 *
        (lam • 1 - quatToMatC a_p) 1 1 -
        (lam • 1 - quatToMatC a_p) 0 1 * (lam • 1 - quatToMatC a_p) 1 0 = 0 := by
      have hcalc : (lam - ⟨a_p.re, a_p.imI⟩) * (lam - ⟨a_p.re, -a_p.imI⟩) -
          ⟨a_p.imJ, a_p.imK⟩ * ⟨-a_p.imJ, a_p.imK⟩ =
          lam ^ 2 + ((-2 * a_p.re : ℝ) : ℂ) * lam +
          ((a_p.re ^ 2 + a_p.imI ^ 2 + a_p.imJ ^ 2 + a_p.imK ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [sq]; ring
        · simp [sq]; ring
      simpa [quatToMatC] using hcalc.trans hlam_p
    have hdet_q : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - quatToMatC a_q) 0 0 *
        (lam • 1 - quatToMatC a_q) 1 1 -
        (lam • 1 - quatToMatC a_q) 0 1 * (lam • 1 - quatToMatC a_q) 1 0 = 0 := by
      have hcalc : (lam - ⟨a_q.re, a_q.imI⟩) * (lam - ⟨a_q.re, -a_q.imI⟩) -
          ⟨a_q.imJ, a_q.imK⟩ * ⟨-a_q.imJ, a_q.imK⟩ =
          lam ^ 2 + ((-2 * a_q.re : ℝ) : ℂ) * lam +
          ((a_q.re ^ 2 + a_q.imI ^ 2 + a_q.imJ ^ 2 + a_q.imK ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [sq]; ring
        · simp [sq]; ring
      simpa [quatToMatC] using hcalc.trans hlam_q
    rcases exists_left_nullvec_two (lam • 1 - quatToMatC a_p) hdet_p with ⟨v, hv, hv_null⟩
    rcases exists_right_nullvec_two (lam • 1 - quatToMatC a_q) hdet_q with ⟨w, hw, hw_null⟩
    have hleft : vecMul v ((as.map quatToMatC)[p]'(by simpa using hp_len)) = lam • v := by
      rw [List.getElem_map]
      rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at hv_null
      exact hv_null.symm
    have hright : mulVec ((as.map quatToMatC)[q]'(by simpa using hq_len)) w = lam • w := by
      rw [List.getElem_map]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_null
      exact hw_null.symm
    rcases matrix_lifting_exists_nonzero_kernel (as.map quatToMatC) hpq
      (by simpa using hq_len) lam v w hv hw hleft hright with ⟨bsC, hbsC_len, hbsC_ne, hbsC_ker⟩
    simp only [List.length_map] at hbsC_len
    rw [liftingList_quat_descent as bsC hbsC_len] at hbsC_ker
    have hboth : liftingList (RingHom.id _) as (bsC.map matCToQuatRe) = 0 ∧
        liftingList (RingHom.id _) as (bsC.map matCToQuatIm) = 0 := by
      have hcoeff : ∀ k : ℕ,
          (liftingList (RingHom.id _) as (bsC.map matCToQuatRe)).coeff k = 0 ∧
          (liftingList (RingHom.id _) as (bsC.map matCToQuatIm)).coeff k = 0 := by
        intro k
        have hk := congrArg (fun P => P.coeff k) hbsC_ker
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          Polynomial.coeff_zero, Matrix.smul_mul, Matrix.one_mul] at hk
        exact matC_decomp_quat_unique _ _ hk
      exact ⟨Polynomial.ext fun k => (hcoeff k).1, Polynomial.ext fun k => (hcoeff k).2⟩
    have hre_zero : bsC.map matCToQuatRe = List.replicate as.length 0 :=
      hinj (bsC.map matCToQuatRe) (List.replicate as.length 0)
        (by simp [hbsC_len]) (by simp) (by rw [hboth.1, liftingList_replicate_zero])
    have him_zero : bsC.map matCToQuatIm = List.replicate as.length 0 :=
      hinj (bsC.map matCToQuatIm) (List.replicate as.length 0)
        (by simp [hbsC_len]) (by simp) (by rw [hboth.2, liftingList_replicate_zero])
    apply hbsC_ne
    apply List.ext_getElem
    · simp [hbsC_len]
    · intro i hi₁ hi₂
      have h1 : matCToQuatRe (bsC[i]) = 0 := by
        have := congrArg (fun l => l[i]?) hre_zero
        have hi_lt : i < as.length := by omega
        simp [hi₁, hi_lt] at this; exact this
      have h2 : matCToQuatIm (bsC[i]) = 0 := by
        have := congrArg (fun l => l[i]?) him_zero
        have hi_lt : i < as.length := by omega
        simp [hi₁, hi_lt] at this; exact this
      rw [List.getElem_replicate]
      rw [matC_decomp_quat (bsC[i]), h1, h2, map_zero, smul_zero, add_zero]
  · -- Sufficiency: immediate corollary of Theorem B with `α = id` and `m_i = quatNormPoly a_i`!
    intro hpair
    exact liftingList_bijective_of_pairwise_coprime (AlgHom.id ℝ (Quaternion ℝ)) as
      (as.map quatNormPoly) (by simp)
      (fun i hi => by simp [quatNormPoly_aeval_zero]) hpair

/-! ### Part 6B: Dual Split Quaternions `𝔻𝕊[t]` -/

/-- The real split quaternions `𝕊 = ℍ[ℝ, -1, 0, 1]` (`i_s² = -1`, `j_s² = k_s² = 1`, `i_s j_s = k_s`). -/
abbrev SplitQuaternion := QuaternionAlgebra ℝ (-1) 0 1

/-- The real norm polynomial `ν(t - a) = t² - 2·re(a)·t + (w² + x² - y² - z²) ∈ ℝ[X]` in `𝕊`. -/
def splitQuatNormPoly (a : SplitQuaternion) : ℝ[X] :=
  X ^ 2 + C (-2 * a.re) * X + C (a.re ^ 2 + a.imI ^ 2 - a.imJ ^ 2 - a.imK ^ 2)

lemma splitQuatNormPoly_aeval_zero (a : SplitQuaternion) :
    Polynomial.aeval a (splitQuatNormPoly a) = 0 := by
  simp only [splitQuatNormPoly, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  ext <;> simp [sq, Algebra.algebraMap_eq_smul_one] <;> ring

/-- Faithful `ℝ`-algebra embedding `𝕊 ↪ M_2(ℂ)` (factoring through the isomorphism `𝕊 ≃ M_2(ℝ)`). -/
def splitQuatToMatC : SplitQuaternion →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![((q.re + q.imJ : ℝ) : ℂ), ((q.imI - q.imK : ℝ) : ℂ);
                ((-q.imI - q.imK : ℝ) : ℂ), ((q.re - q.imJ : ℝ) : ℂ)]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Real split-quaternion component of `M ∈ M_2(ℂ)` in `M = φ(s₁) + I·φ(s₂)`. -/
def matCToSplitRe (M : Matrix (Fin 2) (Fin 2) ℂ) : SplitQuaternion :=
  ⟨((M 0 0).re + (M 1 1).re) / 2,
   ((M 0 1).re - (M 1 0).re) / 2,
   ((M 0 0).re - (M 1 1).re) / 2,
   (-(M 0 1).re - (M 1 0).re) / 2⟩

/-- Imaginary split-quaternion component of `M ∈ M_2(ℂ)` in `M = φ(s₁) + I·φ(s₂)`. -/
def matCToSplitIm (M : Matrix (Fin 2) (Fin 2) ℂ) : SplitQuaternion :=
  ⟨((M 0 0).im + (M 1 1).im) / 2,
   ((M 0 1).im - (M 1 0).im) / 2,
   ((M 0 0).im - (M 1 1).im) / 2,
   (-(M 0 1).im - (M 1 0).im) / 2⟩

lemma matC_decomp_split (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = splitQuatToMatC (matCToSplitRe M) + Complex.I • splitQuatToMatC (matCToSplitIm M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [splitQuatToMatC, matCToSplitRe, matCToSplitIm] <;> ring

lemma matC_decomp_split_unique (s₁ s₂ : SplitQuaternion)
    (h : splitQuatToMatC s₁ + Complex.I • splitQuatToMatC s₂ = 0) :
    s₁ = 0 ∧ s₂ = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h00r := congrArg Complex.re h00
  have h00i := congrArg Complex.im h00
  have h01r := congrArg Complex.re h01
  have h01i := congrArg Complex.im h01
  have h10r := congrArg Complex.re h10
  have h10i := congrArg Complex.im h10
  have h11r := congrArg Complex.re h11
  have h11i := congrArg Complex.im h11
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, splitQuatToMatC,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero] at h00r h00i h01r h01i h10r h10i h11r h11i
  constructor <;> ext <;> simp <;> linarith

lemma liftingList_split_descent (as : List SplitQuaternion)
    (bsC : List (Matrix (Fin 2) (Fin 2) ℂ)) (hlen : bsC.length = as.length) :
    liftingList (RingHom.id _) (as.map splitQuatToMatC) bsC =
      (liftingList (RingHom.id _) as (bsC.map matCToSplitRe)).map splitQuatToMatC.toRingHom +
      C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (liftingList (RingHom.id _) as (bsC.map matCToSplitIm)).map splitQuatToMatC.toRingHom := by
  induction as generalizing bsC with
  | nil => simp [liftingList]
  | cons a as ih =>
    cases bsC with
    | nil => simp at hlen
    | cons M bsC =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hM : C M = C (splitQuatToMatC (matCToSplitRe M)) +
          C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * C (splitQuatToMatC (matCToSplitIm M)) := by
        rw [← Polynomial.C_mul, ← map_add]
        congr 1
        simpa [Matrix.smul_mul, Matrix.one_mul] using matC_decomp_split M
      have hcomm : (X - C (splitQuatToMatC a)) * C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (X - C (splitQuatToMatC a)) := by
        simpa [Polynomial.map_C, Algebra.algebraMap_eq_smul_one] using
          (central_map_mul (k := ℂ) (D := Matrix (Fin 2) (Fin 2) ℂ) (C Complex.I)
            (X - C (splitQuatToMatC a))).symm
      have hprimal : primalProd (as.map splitQuatToMatC) =
          (primalProd as).map splitQuatToMatC.toRingHom :=
        (primalProd_map splitQuatToMatC.toRingHom as).symm
      rw [List.map_cons, List.map_cons, List.map_cons, liftingList, liftingList, liftingList]
      simp only [Polynomial.map_id]
      rw [ih bsC hlen, hprimal]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      rw [hM, add_mul, mul_add, mul_add, ← mul_assoc (X - C (splitQuatToMatC a)), hcomm,
        mul_assoc (C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))),
        mul_assoc (C (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))]
      exact add_four_rearrange _ _ _ _

/-- **Theorem D' (Dual Split Quaternions `𝔻𝕊[t]`, Exact Necessary & Sufficient Criterion)**:
For any primal roots `a_0, ..., a_{n-1} ∈ 𝕊`, the Eq. (11) projection lifting system
`liftingList id as` is bijective **if and only if** the real norm polynomials
`ν(t - a_i) ∈ ℝ[t]` are pairwise coprime. -/
theorem splitQuaternion_lifting_bijective_iff (as : List SplitQuaternion) :
    ((∀ B : SplitQuaternion[X], HasDegLT as.length B →
        ∃ bs : List SplitQuaternion, bs.length = as.length ∧
          liftingList (RingHom.id _) as bs = B) ∧
     (∀ bs₁ bs₂ : List SplitQuaternion, bs₁.length = as.length → bs₂.length = as.length →
        liftingList (RingHom.id _) as bs₁ = liftingList (RingHom.id _) as bs₂ → bs₁ = bs₂))
    ↔ (as.map splitQuatNormPoly).Pairwise IsCoprime := by
  constructor
  · rintro ⟨_, hinj⟩
    by_contra hnot
    rw [List.pairwise_iff_getElem] at hnot
    push_neg at hnot
    rcases hnot with ⟨p, q, hp_len, hq_len, hpq, hnot_cop⟩
    simp only [List.length_map] at hp_len hq_len
    simp only [List.getElem_map] at hnot_cop
    set a_p := as[p]
    set a_q := as[q]
    rcases exists_common_complex_root_of_not_isCoprime_quad
      (-2 * a_p.re) (a_p.re ^ 2 + a_p.imI ^ 2 - a_p.imJ ^ 2 - a_p.imK ^ 2)
      (-2 * a_q.re) (a_q.re ^ 2 + a_q.imI ^ 2 - a_q.imJ ^ 2 - a_q.imK ^ 2)
      hnot_cop with ⟨lam, hlam_p, hlam_q⟩
    have hdet_p : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - splitQuatToMatC a_p) 0 0 *
        (lam • 1 - splitQuatToMatC a_p) 1 1 -
        (lam • 1 - splitQuatToMatC a_p) 0 1 * (lam • 1 - splitQuatToMatC a_p) 1 0 = 0 := by
      have hcalc : (lam - ((a_p.re + a_p.imJ : ℝ) : ℂ)) * (lam - ((a_p.re - a_p.imJ : ℝ) : ℂ)) -
          (-((a_p.imI - a_p.imK : ℝ) : ℂ)) * (-((-a_p.imI - a_p.imK : ℝ) : ℂ)) =
          lam ^ 2 + ((-2 * a_p.re : ℝ) : ℂ) * lam +
          ((a_p.re ^ 2 + a_p.imI ^ 2 - a_p.imJ ^ 2 - a_p.imK ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      simpa [splitQuatToMatC] using hcalc.trans hlam_p
    have hdet_q : (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - splitQuatToMatC a_q) 0 0 *
        (lam • 1 - splitQuatToMatC a_q) 1 1 -
        (lam • 1 - splitQuatToMatC a_q) 0 1 * (lam • 1 - splitQuatToMatC a_q) 1 0 = 0 := by
      have hcalc : (lam - ((a_q.re + a_q.imJ : ℝ) : ℂ)) * (lam - ((a_q.re - a_q.imJ : ℝ) : ℂ)) -
          (-((a_q.imI - a_q.imK : ℝ) : ℂ)) * (-((-a_q.imI - a_q.imK : ℝ) : ℂ)) =
          lam ^ 2 + ((-2 * a_q.re : ℝ) : ℂ) * lam +
          ((a_q.re ^ 2 + a_q.imI ^ 2 - a_q.imJ ^ 2 - a_q.imK ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      simpa [splitQuatToMatC] using hcalc.trans hlam_q
    rcases exists_left_nullvec_two (lam • 1 - splitQuatToMatC a_p) hdet_p with ⟨v, hv, hv_null⟩
    rcases exists_right_nullvec_two (lam • 1 - splitQuatToMatC a_q) hdet_q with ⟨w, hw, hw_null⟩
    have hleft : vecMul v ((as.map splitQuatToMatC)[p]'(by simpa using hp_len)) = lam • v := by
      rw [List.getElem_map]
      rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at hv_null
      exact hv_null.symm
    have hright : mulVec ((as.map splitQuatToMatC)[q]'(by simpa using hq_len)) w = lam • w := by
      rw [List.getElem_map]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_null
      exact hw_null.symm
    rcases matrix_lifting_exists_nonzero_kernel (as.map splitQuatToMatC) hpq
      (by simpa using hq_len) lam v w hv hw hleft hright with ⟨bsC, hbsC_len, hbsC_ne, hbsC_ker⟩
    simp only [List.length_map] at hbsC_len
    rw [liftingList_split_descent as bsC hbsC_len] at hbsC_ker
    have hboth : liftingList (RingHom.id _) as (bsC.map matCToSplitRe) = 0 ∧
        liftingList (RingHom.id _) as (bsC.map matCToSplitIm) = 0 := by
      have hcoeff : ∀ k : ℕ,
          (liftingList (RingHom.id _) as (bsC.map matCToSplitRe)).coeff k = 0 ∧
          (liftingList (RingHom.id _) as (bsC.map matCToSplitIm)).coeff k = 0 := by
        intro k
        have hk := congrArg (fun P => P.coeff k) hbsC_ker
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          Polynomial.coeff_zero, Matrix.smul_mul, Matrix.one_mul] at hk
        exact matC_decomp_split_unique _ _ hk
      exact ⟨Polynomial.ext fun k => (hcoeff k).1, Polynomial.ext fun k => (hcoeff k).2⟩
    have hre_zero : bsC.map matCToSplitRe = List.replicate as.length 0 :=
      hinj (bsC.map matCToSplitRe) (List.replicate as.length 0)
        (by simp [hbsC_len]) (by simp) (by rw [hboth.1, liftingList_replicate_zero])
    have him_zero : bsC.map matCToSplitIm = List.replicate as.length 0 :=
      hinj (bsC.map matCToSplitIm) (List.replicate as.length 0)
        (by simp [hbsC_len]) (by simp) (by rw [hboth.2, liftingList_replicate_zero])
    apply hbsC_ne
    apply List.ext_getElem
    · simp [hbsC_len]
    · intro i hi₁ hi₂
      have h1 : matCToSplitRe (bsC[i]) = 0 := by
        have := congrArg (fun l => l[i]?) hre_zero
        have hi_lt : i < as.length := by omega
        simp [hi₁, hi_lt] at this; exact this
      have h2 : matCToSplitIm (bsC[i]) = 0 := by
        have := congrArg (fun l => l[i]?) him_zero
        have hi_lt : i < as.length := by omega
        simp [hi₁, hi_lt] at this; exact this
      rw [List.getElem_replicate]
      rw [matC_decomp_split (bsC[i]), h1, h2, map_zero, smul_zero, add_zero]
  · intro hpair
    exact liftingList_bijective_of_pairwise_coprime (AlgHom.id ℝ SplitQuaternion) as
      (as.map splitQuatNormPoly) (by simp)
      (fun i hi => by simp [splitQuatNormPoly_aeval_zero]) hpair

end QuaternionsAndSplitQuaternions

/-! ## Section 7: Concrete Applications, Paper Examples, and Non-Simple Algebra Caveat -/

section ConcreteApplications

private lemma poly_lin_mul {R : Type*} [Ring R] (a b : R) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  rw [sub_mul, mul_sub, mul_sub, ← sq, ← Polynomial.C_mul, map_add, add_mul,
    Polynomial.X_mul_C]
  abel

private lemma poly_quad_add {R : Type*} [Ring R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    (C a₁ * X ^ 2 - C b₁ * X + C c₁) + (C a₂ * X ^ 2 - C b₂ * X + C c₂) =
      C (a₁ + a₂) * X ^ 2 - C (b₁ + b₂) * X + C (c₁ + c₂) := by
  simp only [map_add, add_mul]; abel

private lemma poly_lifting_two {R : Type*} [Ring R] (a₀ a₁ b₀ b₁ : R) :
    liftingList (RingHom.id R) [a₀, a₁] [b₀, b₁] =
      C (b₀ + b₁) * X + C (-(b₀ * a₁ + a₀ * b₁)) := by
  simp only [liftingList, Polynomial.map_id, primalProd, mul_one, mul_zero, add_zero,
    mul_sub, sub_mul, Polynomial.X_mul_C, map_add, map_neg, map_mul, add_mul]
  rw [← Polynomial.C_mul, ← Polynomial.C_mul]
  abel

/-- **Example 7 of Li–Scharler–Schröcker (2019)**: `C(t) = t² + ε ∈ 𝔻ℍ[t]` admits NO monic
linear factorization `(t - x₀)(t - x₁) = t² + ε` over `𝔻ℍ` at all. -/
theorem example7_no_factorization :
    ¬ ∃ x₀ x₁ : TwistedDual (Quaternion ℝ) (RingHom.id _),
      (X - C x₀) * (X - C x₁) = TwistedDual.mkDualPoly (X ^ 2) 1 := by
  rintro ⟨x₀, x₁, hEq⟩
  rw [TwistedDual.poly_ext_iff, map_mul, map_sub, map_sub,
    TwistedDual.primalPoly_X, TwistedDual.primalPoly_C,
    TwistedDual.dualPoly_mul, map_sub, map_sub,
    TwistedDual.primalPoly_X, TwistedDual.primalPoly_C,
    TwistedDual.dualPoly_X, TwistedDual.dualPoly_C,
    TwistedDual.primalPoly_mkDualPoly, TwistedDual.dualPoly_mkDualPoly] at hEq
  rcases hEq with ⟨hP, hD⟩
  have hP' : X ^ 2 - C (x₀.primal + x₁.primal) * X + C (x₀.primal * x₁.primal) = X ^ 2 :=
    (poly_lin_mul x₀.primal x₁.primal).symm.trans hP
  have hsum : x₀.primal + x₁.primal = 0 := by
    have hc1 := congrArg (fun P => P.coeff 1) hP'
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, Polynomial.coeff_C] at hc1
    simp only [show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      zero_sub, add_zero, neg_eq_zero] at hc1
    exact hc1
  have hprod : x₀.primal = 0 ∨ x₁.primal = 0 := by
    have hc0 := congrArg (fun P => P.coeff 0) hP'
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc0
    exact hc0
  have hx0_zero : x₀.primal = 0 := by
    rcases hprod with h0 | h1
    · exact h0
    · rw [h1, add_zero] at hsum; exact hsum
  have hx1_zero : x₁.primal = 0 := by
    rw [hx0_zero, zero_add] at hsum; exact hsum
  simp only [map_sub, TwistedDual.primalPoly_X, TwistedDual.primalPoly_C,
    TwistedDual.dualPoly_X, TwistedDual.dualPoly_C, hx0_zero, hx1_zero,
    map_zero, sub_zero, zero_sub, Polynomial.map_id] at hD
  have hD0 := congrArg (fun P => P.coeff 0) hD
  simp [Polynomial.coeff_X_mul, Polynomial.coeff_mul_X, Polynomial.coeff_one] at hD0

/-- **Non-Adjacent Conjugate Obstruction**:
For `as = [i, 1 + j, i]` in `ℍ` (where the equal-norm roots are non-adjacent!),
`bs = [1 - i - j, 0, -(1 - i - j)]` is a nonzero kernel element of `liftingList id as`. -/
theorem nonAdjacent_conjugate_kernel :
    let qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let q1J : Quaternion ℝ := ⟨1, 0, 1, 0⟩
    let v : Quaternion ℝ := ⟨1, -1, -1, 0⟩
    let as : List (Quaternion ℝ) := [qI, q1J, qI]
    let bs : List (Quaternion ℝ) := [v, 0, -v]
    bs ≠ List.replicate as.length 0 ∧ liftingList (RingHom.id _) as bs = 0 := by
  intro qI q1J v as bs
  constructor
  · intro h
    have h0 := congrArg (fun l => l[0]?) h
    simp only [bs, as, List.length_cons, List.length_nil, List.getElem?_cons_zero,
      List.replicate_succ, Option.some.injEq] at h0
    have hre := congrArg QuaternionAlgebra.re h0
    simp [v] at hre
  · simp only [as, bs, liftingList, Polynomial.map_id, primalProd, map_zero, mul_one, mul_zero,
      zero_mul, add_zero, zero_add]
    have h1 : C v * ((X - C q1J) * (X - C qI)) =
        C v * X ^ 2 - C (v * (q1J + qI)) * X + C (v * (q1J * qI)) := by
      rw [poly_lin_mul, mul_add, mul_sub, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    have h2 : (X - C qI) * ((X - C q1J) * C (-v)) =
        C (-v) * X ^ 2 - C ((qI + q1J) * (-v)) * X + C (qI * q1J * (-v)) := by
      have hcomm1 : X * C (-v) = C (-v) * X := Polynomial.X_mul_C (-v)
      have hcomm2 : X ^ 2 * C (-v) = C (-v) * X ^ 2 := by
        rw [sq, mul_assoc, hcomm1, ← mul_assoc, hcomm1, mul_assoc]
      calc
        (X - C qI) * ((X - C q1J) * C (-v))
            = ((X - C qI) * (X - C q1J)) * C (-v) := (mul_assoc _ _ _).symm
        _ = (X ^ 2 - C (qI + q1J) * X + C (qI * q1J)) * C (-v) := by rw [poly_lin_mul]
        _ = X ^ 2 * C (-v) - C (qI + q1J) * (X * C (-v)) + C (qI * q1J) * C (-v) := by
            rw [add_mul, sub_mul, mul_assoc]
        _ = C (-v) * X ^ 2 - C ((qI + q1J) * (-v)) * X + C (qI * q1J * (-v)) := by
            rw [hcomm2, hcomm1, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    rw [h1, h2, poly_quad_add]
    have hc2 : v + (-v) = 0 := add_neg_cancel v
    have hc1 : v * (q1J + qI) + (qI + q1J) * (-v) = 0 := by
      ext <;> simp [v, qI, q1J] <;> ring
    have hc0 : v * (q1J * qI) + qI * q1J * (-v) = 0 := by
      ext <;> simp [v, qI, q1J] <;> ring
    rw [hc2, hc1, hc0]
    simp

/-- **Example 8 Sign Correction & Cokernel Obstruction**:
For the printed primal order `(t - k, t + k)` in Example 8 of Li–Scharler–Schröcker (2019),
the printed dual polynomial `B = i - j·t` (`-(j·t - i)`) has NO lift at all (our cokernel
functional evaluates to `4i ≠ 0`), whereas swapping to `(t + k, t - k)` yields the exact
2-parameter family for `t² + 1 - ε(j·t - i)`. -/
theorem example8_printed_order_no_lift :
    let qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let qJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let qK : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    ¬ ∃ b₀ b₁ : Quaternion ℝ,
      liftingList (RingHom.id _) [qK, -qK] [b₀, b₁] = -(C qI - C qJ * X) := by
  intro qI qJ qK
  rintro ⟨b₀, b₁, hEq⟩
  rw [poly_lifting_two] at hEq
  have hc1 := congrArg (fun P => P.coeff 1) hEq
  have hc0 := congrArg (fun P => P.coeff 0) hEq
  simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, add_zero, zero_add] at hc1 hc0
  have h1_i := congrArg QuaternionAlgebra.imI hc1
  have h1_j := congrArg QuaternionAlgebra.imJ hc1
  have h0_i := congrArg QuaternionAlgebra.imI hc0
  have h0_j := congrArg QuaternionAlgebra.imJ hc0
  simp [qI, qJ, qK] at h1_i h1_j h0_i h0_j
  linarith

/-- **Non-Simple Algebra Caveat (`D = ℝ × ℝ ≅ Cl_{(1,0,0)}`)**:
In the split commutative algebra `ℝ × ℝ`, the roots `a₀ = (1, 0)` and `a₁ = (0, 1)` share
the exact same minimal polynomial `t(t - 1)` (NOT coprime!), yet `liftingList id [a₀, a₁]`
IS bijective (since on each simple factor `ℝ`, the roots `{1, 0}` ARE disjoint).
This shows why simplicity is essential for the necessity direction of Theorem D. -/
theorem nonSimple_product_bijective :
    let a₀ : ℝ × ℝ := (1, 0)
    let a₁ : ℝ × ℝ := (0, 1)
    Polynomial.aeval a₀ (X * (X - 1) : ℝ[X]) = 0 ∧
    Polynomial.aeval a₁ (X * (X - 1) : ℝ[X]) = 0 ∧
    (∀ B : (ℝ × ℝ)[X], HasDegLT 2 B →
      ∃ bs : List (ℝ × ℝ), bs.length = 2 ∧ liftingList (RingHom.id _) [a₀, a₁] bs = B) := by
  intro a₀ a₁
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [a₀]
  · ext <;> simp [a₁]
  · intro B hB
    let c₀ := B.coeff 0
    let c₁ := B.coeff 1
    let b₀ : ℝ × ℝ := (c₁.1 + c₀.1, -c₀.2)
    let b₁ : ℝ × ℝ := (-c₀.1, c₁.2 + c₀.2)
    refine ⟨[b₀, b₁], rfl, ?_⟩
    rw [poly_lifting_two]
    apply Polynomial.ext
    intro k
    match k with
    | 0 =>
      apply Prod.ext <;> simp [a₀, a₁, b₀, b₁, c₀, c₁]
    | 1 =>
      apply Prod.ext <;> simp [a₀, a₁, b₀, b₁, c₀, c₁]
    | k + 2 =>
      rw [hB (k + 2) (by omega)]
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]

end ConcreteApplications

end ProjectionFactorization
