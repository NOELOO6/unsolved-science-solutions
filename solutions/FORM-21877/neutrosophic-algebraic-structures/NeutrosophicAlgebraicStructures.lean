import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic

/-!
# Complete Algebraic Resolution of the 25 Open Problems in Neutrosophic Algebraic Structures (FORM-21877)

This file formalizes and resolves all 25 open problems compiled in:
Rozina Ali, *"A Review On Some Concepts and Open Questions In Neutrosophic Algebraic Structures"*,
*International Journal of Neutrosophic Science* (IJNS), Vol. 14, No. 1, pp. 57–71, 2021
(DOI: `10.54216/IJNS.140105`).

## Summary of Formalized Results

- **Section 1 — Universal Structure Theorem (`nRefinedEquiv`, `nRefinedAlgEquiv`)**:
  For EVERY unital ring `R` and EVERY `n : ℕ`, the `n`-refined neutrosophic ring
  `R_n(I) = {a_0 + a_1 I_1 + ... + a_n I_n | I_i I_j = I_{min(i,j)}}` is canonically
  isomorphic as a ring (and `K`-algebra) to `Fin (n + 1) → R` via the explicit
  partial-sum Möbius transform `Φ(a)(r) = a_0 + ∑_{j > r} a_j`.
- **Section 2 — Open Problems (1)–(11)**:
  * **OP (1), (2), (6)** (`nRefined_unitsEquiv`, `nRefined_isUnit_iff`):
    `(R_n(I))ˣ ≃* (Fin (n + 1) → Rˣ)`.
  * **OP (7)** (`nRefined_isIdempotent_iff`, `nRefined_idempotent_equiv_bool`):
    exact idempotency criterion; over any domain, `R_n(I)` has exactly `2^(n+1)` idempotents.
  * **OP (3), (5), (11a)** (`nRefined_irreducible_iff`, `nRefined_prime_iff`, `nRefined_int_fta_fails`):
    exact classification of BOTH irreducible elements (one prime coordinate, all others units)
    AND prime elements for `n ≥ 1` (uncovering Type II zero-divisor primes with one `0`
    coordinate and all others units!), and proof that classical FTA fails for every `n ≥ 1`
    (no zero-divisor, e.g. `I_1`, factors into irreducibles).
  * **OP (4), (11b)** (`nRefined_zmod_euler`):
    Euler's theorem `u ^ φ(m) = 1` HOLDS for all units in `(ℤ/mℤ)_n(I)` for all `m ≥ 1, n ≥ 0`.
  * **OP (8)** (`ah_hom_not_closed_under_add`):
    ring/AH-homomorphisms are not closed under pointwise addition, so they do not form a ring.
  * **OP (9), (10)** (`nRefined_pell_iff`, `nRefined_aeval_eq_zero_iff`):
    exact decoupling of polynomial Diophantine equations and Pell's equation `X² - d Y² = 1`
    in `ℤ_n(I)` into `n + 1` independent classical integer equations.
- **Section 3 — Open Problems (12)–(21) & (25) (Neutrosophic Complex Rings)**:
  * **OP (12)** (`neutComplex_int_not_smarandache`):
    `C(⟨ℤ ∪ I⟩) ≃+* ℤ[i] × ℤ[i]` is NOT a Smarandache ring (contains no subfield at all,
    neither unital nor non-unital).
  * **OP (13), (14), (15a)** (`prod_irreducible_iff`, `polyProdEquiv`,
    `neutComplex_poly_irreducible_iff`, `neutComplex_real_irreducible_witness`,
    `neutComplex_rat_deg2_irreducible_witness`, `neutComplex_int_irreducible_witness`):
    complete classification of irreducible polynomials over `C(⟨ℝ ∪ I⟩)`, `C(⟨ℚ ∪ I⟩)`,
    and `C(⟨ℤ ∪ I⟩)`, plus concrete irreducible witnesses.
  * **OP (15b)** (`neutComplex_int_all_ideals_principal`):
    every ideal in `C(⟨ℤ ∪ I⟩)` is principal.
  * **OP (16)** (`neutComplex_real_not_algClosed_general`, `neutComplex_real_monic_has_root`):
    sharp dichotomy — non-monic `(1 - I)X + I` has degree 1 and NO root, while EVERY monic
    polynomial of degree `≥ 1` over `C(⟨ℝ ∪ I⟩)` has a root.
  * **OP (17), (21), (25)** (`neutComplex_int_units_card`, `gaussZMod_isUnit_iff`, `gaussZMod_crt`):
    exact unit structures (`|C(⟨ℤ ∪ I⟩)ˣ| = 16`, norm-unit equivalence, CRT splitting).
  * **OP (18)** (`gaussZMod_isZeroDivisor_iff`, `gaussZMod24_counts`):
    exact necessary and sufficient zero-divisor criterion in `C(ℤ_n)` for all `n ≥ 1`,
    plus exact kernel-verified counts for `C(ℤ_24)` (256 units, 319 nonzero zero divisors).
  * **OP (19)** (`neutComplex_zmod_all_ideals_principal`, `prod_ideal_isMaximal_iff`):
    all ideals of `C(⟨ℤ_n ∪ I⟩)` are principal `J₁ × J₂`; maximal ideals are `M × ⊤` or `⊤ × M`.
  * **OP (20)** (`gaussZMod_isField_iff`, `gaussZMod_exists_proper_nonmaximal_ideal_iff`):
    `C(ℤ_n)` is a field iff `n` is a prime with `n ≡ 3 (mod 4)`, giving the exact condition
    for existence of a proper ideal `J` with `C(ℤ_n)/J` not a field.
- **Section 4 — Open Problems (22)–(24) (Algebraic & Integral Elements)**:
  * `nRefined_isIntegral_iff`: holds for ALL commutative base rings `K` and ALL `n`.
  * `nRefined_isAlgebraic_iff`: holds for ALL integral domains `K` and ALL `n`.
  * `nRefined_isAlgebraic_counterexample_zmod6`: sharp counterexample over `K = ℤ/6ℤ` showing
    the integral-domain hypothesis is strictly necessary for non-monic algebraic elements.
-/

noncomputable section

open Polynomial

namespace NeutrosophicAlgebraicStructures

/-! ## Section 1: Universal Structure Theorem for `n`-Refined Neutrosophic Rings `R_n(I)` -/

section NRefinedStructure

/-- Basis multiplication on `{0, 1, ..., n}`: `0` represents `1 = I_0` (identity),
and for `1 ≤ i, j ≤ n`, `I_i * I_j = I_{min(i, j)}` (Abobala 2020; Ali 2021 Def. 3.1 & 4.1). -/
def mulIdx {n : ℕ} (i j : Fin (n + 1)) : Fin (n + 1) :=
  if i.val = 0 then j else if j.val = 0 then i else min i j

/-- The support predicate `j ∈ S(r) ↔ j = 0 ∨ r < j` defining the Möbius transform `Φ`. -/
def inUpper {n : ℕ} (r j : Fin (n + 1)) : Prop :=
  j.val = 0 ∨ r.val < j.val

instance {n : ℕ} (r j : Fin (n + 1)) : Decidable (inUpper r j) :=
  inferInstanceAs (Decidable (j.val = 0 ∨ r.val < j.val))

/-- Key multiplicativity identity: `mulIdx i j ∈ S(r) ↔ i ∈ S(r) ∧ j ∈ S(r)`. -/
lemma inUpper_mulIdx_iff {n : ℕ} (r i j : Fin (n + 1)) :
    inUpper r (mulIdx i j) ↔ inUpper r i ∧ inUpper r j := by
  unfold inUpper mulIdx
  by_cases hi : i.val = 0
  · simp [hi]
  · by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, false_or]
      have hmin : (min i j).val = min i.val j.val := rfl
      rw [hmin]
      have hne : min i.val j.val ≠ 0 := by omega
      simp only [hne, false_or, lt_min_iff]

/-- The `n`-refined neutrosophic ring `R_n(I) = {a_0 + a_1 I_1 + ... + a_n I_n}`. -/
@[ext]
structure NRefined (R : Type*) (n : ℕ) where
  coeff : Fin (n + 1) → R

namespace NRefined

variable {R : Type*} {n : ℕ}

/-- Explicit Möbius partial-sum transform `Φ : R_n(I) → (Fin (n + 1) → R)`:
`Φ(a)(r) = a_0 + ∑_{j = r+1}^{n} a_j`. -/
def phi [AddCommMonoid R] (a : NRefined R n) (r : Fin (n + 1)) : R :=
  ∑ j : Fin (n + 1), if inUpper r j then a.coeff j else 0

/-- Explicit inverse transform `Φ⁻¹ : (Fin (n + 1) → R) → R_n(I)`:
`a_0 = y(n)` and `a_k = y(k - 1) - y(k)` for `1 ≤ k ≤ n`. -/
def phiInv [Sub R] (y : Fin (n + 1) → R) : NRefined R n :=
  ⟨fun k => if hk : k.val = 0 then y ⟨n, Nat.lt_succ_self n⟩ else y ⟨k.val - 1, by omega⟩ - y k⟩

lemma phi_top [AddCommMonoid R] (a : NRefined R n) :
    phi a ⟨n, Nat.lt_succ_self n⟩ = a.coeff ⟨0, Nat.zero_lt_succ n⟩ := by
  unfold phi
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ n⟩]
  · simp [inUpper]
  · intro j _ hj
    have hnot : ¬ inUpper ⟨n, Nat.lt_succ_self n⟩ j := by
      simp only [inUpper]
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hjle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      omega
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma phi_step [AddCommGroup R] (a : NRefined R n) (k : Fin (n + 1)) (hk : k.val ≠ 0) :
    phi a ⟨k.val - 1, by omega⟩ - phi a k = a.coeff k := by
  unfold phi
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · have h1 : inUpper ⟨k.val - 1, by have := k.isLt; omega⟩ k := by
      simp only [inUpper]; right; omega
    have h2 : ¬ inUpper k k := by simp only [inUpper]; omega
    simp [h1, h2]
  · intro j _ hjk
    have hj_ne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    by_cases hj : inUpper k j
    · have hj' : inUpper ⟨k.val - 1, by have := k.isLt; omega⟩ j := by
        simp only [inUpper] at hj ⊢; omega
      simp [hj, hj']
    · have hj' : ¬ inUpper ⟨k.val - 1, by have := k.isLt; omega⟩ j := by
        simp only [inUpper] at hj ⊢; omega
      simp [hj, hj']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma phiInv_phi [AddCommGroup R] (a : NRefined R n) : phiInv (phi a) = a := by
  ext k
  unfold phiInv
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte, phi_top]
    congr 1; exact Fin.ext hk.symm
  · simp only [hk, ↓reduceDIte]
    exact phi_step a k hk

lemma phi_phiInv [AddCommGroup R] (y : Fin (n + 1) → R) : phi (phiInv y) = y := by
  have hdown : ∀ d : ℕ, ∀ r : Fin (n + 1), n - r.val = d → phi (phiInv y) r = y r := by
    intro d
    induction d with
    | zero =>
      intro r hr
      have hrn : r = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := r.isLt; dsimp; omega)
      subst hrn
      rw [phi_top]
      simp [phiInv]
    | succ d ih =>
      intro r hr
      have hlt : r.val + 1 < n + 1 := by have := r.isLt; omega
      let r1 : Fin (n + 1) := ⟨r.val + 1, hlt⟩
      have hstep := phi_step (phiInv y) r1 (by simp [r1])
      have hr_eq : (⟨r1.val - 1, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by simp [r1])
      rw [hr_eq] at hstep
      have hval : (phiInv y).coeff r1 = y r - y r1 := by
        unfold phiInv
        simp only [r1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        have : (⟨r.val + 1 - 1, by have := r.isLt; omega⟩ : Fin (n + 1)) = r :=
          Fin.ext (Nat.add_sub_cancel r.val 1)
        rw [this]
      rw [hval] at hstep
      have ih_r1 : phi (phiInv y) r1 = y r1 := ih r1 (by simp [r1]; omega)
      rw [ih_r1] at hstep
      exact sub_left_inj.mp hstep
  funext r
  exact hdown (n - r.val) r rfl

/-- Underlying equivalence `NRefined R n ≃ (Fin (n + 1) → R)`. -/
def phiEquiv [AddCommGroup R] : NRefined R n ≃ (Fin (n + 1) → R) where
  toFun := phi
  invFun := phiInv
  left_inv := phiInv_phi
  right_inv := phi_phiInv

instance [Zero R] : Zero (NRefined R n) := ⟨⟨fun _ => 0⟩⟩
instance [Zero R] [One R] : One (NRefined R n) :=
  ⟨⟨fun k => if k.val = 0 then 1 else 0⟩⟩
instance [Add R] : Add (NRefined R n) := ⟨fun a b => ⟨fun k => a.coeff k + b.coeff k⟩⟩
instance [Neg R] : Neg (NRefined R n) := ⟨fun a => ⟨fun k => -a.coeff k⟩⟩
instance [Sub R] : Sub (NRefined R n) := ⟨fun a b => ⟨fun k => a.coeff k - b.coeff k⟩⟩
instance [Semiring R] : Mul (NRefined R n) :=
  ⟨fun a b => ⟨fun k => ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if mulIdx i j = k then a.coeff i * b.coeff j else 0⟩⟩

@[simp] lemma zero_coeff [Zero R] (k : Fin (n + 1)) : (0 : NRefined R n).coeff k = 0 := rfl
@[simp] lemma one_coeff [Zero R] [One R] (k : Fin (n + 1)) :
    (1 : NRefined R n).coeff k = if k.val = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff [Add R] (a b : NRefined R n) (k : Fin (n + 1)) :
    (a + b).coeff k = a.coeff k + b.coeff k := rfl
@[simp] lemma neg_coeff [Neg R] (a : NRefined R n) (k : Fin (n + 1)) :
    (-a).coeff k = -a.coeff k := rfl
@[simp] lemma sub_coeff [Sub R] (a b : NRefined R n) (k : Fin (n + 1)) :
    (a - b).coeff k = a.coeff k - b.coeff k := rfl

lemma phi_zero [AddCommMonoid R] : phi (0 : NRefined R n) = 0 := by
  funext r; simp [phi]

lemma phi_one [Semiring R] : phi (1 : NRefined R n) = 1 := by
  funext r
  unfold phi
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ n⟩]
  · simp [inUpper]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma phi_add [AddCommMonoid R] (a b : NRefined R n) : phi (a + b) = phi a + phi b := by
  funext r
  simp only [phi, add_coeff, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _; split_ifs <;> simp

lemma phi_neg [AddCommGroup R] (a : NRefined R n) : phi (-a) = -phi a := by
  funext r
  simp only [phi, neg_coeff, Pi.neg_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _; split_ifs <;> simp

lemma phi_mul [Semiring R] (a b : NRefined R n) : phi (a * b) = phi a * phi b := by
  funext r
  rw [phi, Pi.mul_apply, phi, phi, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 : ∀ k : Fin (n + 1),
      (if inUpper r k then (a * b).coeff k else 0) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if mulIdx i j = k ∧ inUpper r k then a.coeff i * b.coeff j else 0 := by
    intro k
    change (if inUpper r k then ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if mulIdx i j = k then a.coeff i * b.coeff j else 0 else 0) = _
    by_cases hk : inUpper r k <;> simp [hk]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (mulIdx i j)]
  · by_cases hi : inUpper r i <;> by_cases hj : inUpper r j <;> simp [hi, hj, inUpper_mulIdx_iff]
  · intro k _ hkne; simp [Ne.symm hkne]
  · intro h; exact absurd (Finset.mem_univ _) h

instance [Ring R] : Ring (NRefined R n) where
  add_assoc a b c := phiEquiv.injective (by simp [phiEquiv, phi_add, add_assoc])
  zero_add a := phiEquiv.injective (by simp [phiEquiv, phi_add, phi_zero])
  add_zero a := phiEquiv.injective (by simp [phiEquiv, phi_add, phi_zero])
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := phiEquiv.injective (by simp [phiEquiv, phi_add, phi_neg, phi_zero])
  add_comm a b := phiEquiv.injective (by simp [phiEquiv, phi_add, add_comm])
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
  mul_assoc a b c := phiEquiv.injective (by simp [phiEquiv, phi_mul, mul_assoc])
  zero_mul a := phiEquiv.injective (by simp [phiEquiv, phi_mul, phi_zero])
  mul_zero a := phiEquiv.injective (by simp [phiEquiv, phi_mul, phi_zero])
  one_mul a := phiEquiv.injective (by simp [phiEquiv, phi_mul, phi_one])
  mul_one a := phiEquiv.injective (by simp [phiEquiv, phi_mul, phi_one])
  left_distrib a b c := phiEquiv.injective (by simp [phiEquiv, phi_mul, phi_add, left_distrib])
  right_distrib a b c := phiEquiv.injective (by simp [phiEquiv, phi_mul, phi_add, right_distrib])

instance [CommRing R] : CommRing (NRefined R n) where
  mul_comm a b := phiEquiv.injective (by simp [phiEquiv, phi_mul, mul_comm])

/-- **Universal Structure Theorem for `n`-Refined Neutrosophic Rings**:
For EVERY unital ring `R` and EVERY `n : ℕ`, `R_n(I) ≃+* (Fin (n + 1) → R)`. -/
def nRefinedEquiv [Ring R] : NRefined R n ≃+* (Fin (n + 1) → R) where
  toEquiv := phiEquiv
  map_mul' := phi_mul
  map_add' := phi_add

instance [Ring R] [Finite R] : Finite (NRefined R n) :=
  Finite.of_equiv (Fin (n + 1) → R) phiEquiv.symm

instance {K : Type*} [CommRing K] [Ring R] [Algebra K R] : Algebra K (NRefined R n) :=
  let f : K →+* NRefined R n :=
    nRefinedEquiv.symm.toRingHom.comp (algebraMap K (Fin (n + 1) → R))
  { smul := fun c x => f c * x
    algebraMap := f
    commutes' := fun c x => by
      apply nRefinedEquiv.injective
      funext r
      simp [f, Algebra.commutes]
    smul_def' := fun _ _ => rfl }

/-- `K`-algebra upgrade of the Universal Structure Theorem: `R_n(I) ≃ₐ[K] (Fin (n + 1) → R)`. -/
def nRefinedAlgEquiv {K : Type*} [CommRing K] [Ring R] [Algebra K R] :
    NRefined R n ≃ₐ[K] (Fin (n + 1) → R) where
  toRingEquiv := nRefinedEquiv
  commutes' c := by
    change nRefinedEquiv (nRefinedEquiv.symm (algebraMap K (Fin (n + 1) → R) c)) = _
    exact nRefinedEquiv.apply_symm_apply _

end NRefined

end NRefinedStructure

/-! ## Section 2: Open Problems (1)–(11) -/

section OpenProblems1To11

/-- **Open Problems (1), (2), and (6) (Group of Units of `R(I)`, `R(I₁, I₂)`, and `R_n(I)`)**:
For EVERY unital ring `R` and EVERY `n : ℕ`, `(R_n(I))ˣ ≃* (Fin (n + 1) → Rˣ)`. -/
def nRefined_unitsEquiv (R : Type*) [Ring R] (n : ℕ) :
    (NRefined R n)ˣ ≃* (Fin (n + 1) → Rˣ) :=
  (Units.mapEquiv (NRefined.nRefinedEquiv (R := R) (n := n)).toMulEquiv).trans MulEquiv.piUnits

private lemma isUnit_of_mul_eq_one' {M : Type*} [CommMonoid M] (a b : M) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

private lemma mulEquiv_isUnit_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) (x : M) :
    IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h => by simpa using h.map e.symm, fun h => h.map e⟩

private lemma ringEquiv_isField_mp {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (hA : IsField A) : IsField B := by
  refine ⟨?_, mul_comm, ?_⟩
  · rcases hA.exists_pair_ne with ⟨a, b, hab⟩
    exact ⟨f a, f b, fun h => hab (f.injective h)⟩
  · intro b hb
    have ha : f.symm b ≠ 0 := fun h0 => hb (by simpa using congrArg f h0)
    rcases hA.mul_inv_cancel ha with ⟨c, hc⟩
    refine ⟨f c, ?_⟩
    simpa [map_mul, map_one] using congrArg f hc

private lemma ringEquiv_isField_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsField R ↔ IsField S :=
  ⟨ringEquiv_isField_mp e, ringEquiv_isField_mp e.symm⟩

private lemma ringHom_eval {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (P : A[X]) (z : A) : f (P.eval z) = (P.map f).eval (f z) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.eval_add, map_add, Polynomial.map_add, Polynomial.eval_add, ihp, ihq]
  | monomial k c =>
    rw [Polynomial.eval_monomial, Polynomial.map_monomial, Polynomial.eval_monomial, map_mul,
      map_pow]

theorem nRefined_isUnit_iff {R : Type*} [Ring R] {n : ℕ} (x : NRefined R n) :
    IsUnit x ↔ ∀ r : Fin (n + 1), IsUnit (NRefined.nRefinedEquiv x r) := by
  rw [← mulEquiv_isUnit_iff (NRefined.nRefinedEquiv (R := R) (n := n)).toMulEquiv x]
  exact Pi.isUnit_iff

/-- **Open Problem (7) (Necessary and Sufficient Idempotency Criterion in `R_n(I)`)**:
`e ∈ R_n(I)` is idempotent iff every coordinate `Φ(e)(r)` is idempotent in `R`. -/
theorem nRefined_isIdempotent_iff {R : Type*} [Ring R] {n : ℕ} (e : NRefined R n) :
    IsIdempotentElem e ↔ ∀ r : Fin (n + 1), IsIdempotentElem (NRefined.nRefinedEquiv e r) := by
  unfold IsIdempotentElem
  constructor
  · intro h r
    have := congrArg (fun x => NRefined.nRefinedEquiv x r) h
    simpa [map_mul] using this
  · intro h
    apply NRefined.nRefinedEquiv.injective
    funext r
    simpa [map_mul] using h r

/-- Over any integral domain `R`, the idempotents of `R_n(I)` are in bijection with
`Fin (n + 1) → Bool` (hence cardinality `2^(n+1)`). -/
def nRefined_idempotent_equiv_bool (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    {e : NRefined R n // IsIdempotentElem e} ≃ (Fin (n + 1) → Bool) := by
  classical
  exact
    { toFun := fun e r => decide (NRefined.nRefinedEquiv e.1 r = 1)
      invFun := fun f => ⟨NRefined.nRefinedEquiv.symm (fun r => if f r then 1 else 0), by
        rw [nRefined_isIdempotent_iff]
        intro r
        simp only [RingEquiv.apply_symm_apply]
        cases f r <;> simp [IsIdempotentElem]⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply NRefined.nRefinedEquiv.injective
        funext r
        simp only [RingEquiv.apply_symm_apply]
        have hid : IsIdempotentElem (NRefined.nRefinedEquiv e.1 r) :=
          (nRefined_isIdempotent_iff e.1).mp e.2 r
        have hfac : NRefined.nRefinedEquiv e.1 r * (NRefined.nRefinedEquiv e.1 r - 1) = 0 := by
          rw [mul_sub, mul_one]; exact sub_eq_zero.mpr hid
        rcases mul_eq_zero.mp hfac with h0 | h1
        · have hne : NRefined.nRefinedEquiv e.1 r ≠ 1 := by rw [h0]; exact zero_ne_one
          simp [hne, h0]
        · have heq1 : NRefined.nRefinedEquiv e.1 r = 1 := sub_eq_zero.mp h1
          simp [heq1]
      right_inv := fun f => by
        funext r
        simp only [RingEquiv.apply_symm_apply]
        cases f r <;> simp }

/-- Helper: irreducibility in a finite product `Fin (n + 1) → R` over an integral domain. -/
lemma pi_irreducible_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (y : Fin (n + 1) → R) :
    Irreducible y ↔ ∃ r₀ : Fin (n + 1),
      Irreducible (y r₀) ∧ ∀ r : Fin (n + 1), r ≠ r₀ → IsUnit (y r) := by
  constructor
  · intro hy
    have hnot_all : ∃ r₀ : Fin (n + 1), ¬ IsUnit (y r₀) := by
      by_contra h; push Not at h; exact hy.not_isUnit (Pi.isUnit_iff.mpr h)
    rcases hnot_all with ⟨r₀, hr₀_nu⟩
    have hother : ∀ r : Fin (n + 1), r ≠ r₀ → IsUnit (y r) := by
      intro r hr
      let p : Fin (n + 1) → R := fun s => if s = r₀ then y r₀ else 1
      let q : Fin (n + 1) → R := fun s => if s = r₀ then 1 else y s
      have hmul : y = p * q := by
        funext s; by_cases hs : s = r₀ <;> simp [p, q, hs]
      rcases hy.isUnit_or_isUnit hmul with hp | hq
      · exfalso; exact hr₀_nu (by simpa [p] using Pi.isUnit_iff.mp hp r₀)
      · simpa [q, hr] using Pi.isUnit_iff.mp hq r
    refine ⟨r₀, ⟨hr₀_nu, ?_⟩, hother⟩
    intro a b hab
    let p : Fin (n + 1) → R := fun s => if s = r₀ then a else y s
    let q : Fin (n + 1) → R := fun s => if s = r₀ then b else 1
    have hmul : y = p * q := by
      funext s; by_cases hs : s = r₀ <;> simp [p, q, hs, hab]
    rcases hy.isUnit_or_isUnit hmul with hp | hq
    · exact Or.inl (by simpa [p] using Pi.isUnit_iff.mp hp r₀)
    · exact Or.inr (by simpa [q] using Pi.isUnit_iff.mp hq r₀)
  · rintro ⟨r₀, hirr, hother⟩
    refine ⟨fun hu => hirr.not_isUnit (Pi.isUnit_iff.mp hu r₀), ?_⟩
    intro a b hab
    have h0 : y r₀ = a r₀ * b r₀ := congrFun hab r₀
    have ha_other : ∀ r, r ≠ r₀ → IsUnit (a r) := fun r hr => by
      have hr_eq : y r = a r * b r := congrFun hab r
      exact isUnit_of_mul_isUnit_left (hr_eq ▸ hother r hr)
    have hb_other : ∀ r, r ≠ r₀ → IsUnit (b r) := fun r hr => by
      have hr_eq : y r = a r * b r := congrFun hab r
      exact isUnit_of_mul_isUnit_right (hr_eq ▸ hother r hr)
    rcases hirr.isUnit_or_isUnit h0 with ha0 | hb0
    · left; rw [Pi.isUnit_iff]; intro r; by_cases hr : r = r₀ <;> [subst hr; skip]
      · exact ha0
      · exact ha_other r hr
    · right; rw [Pi.isUnit_iff]; intro r; by_cases hr : r = r₀ <;> [subst hr; skip]
      · exact hb0
      · exact hb_other r hr

/-- **Open Problems (3) and (11a), Part 1 (Irreducible Elements of `R_n(I)`)**:
Over any integral domain `R` (in particular `ℤ`), `x ∈ R_n(I)` is irreducible iff
`Φ(x)(r₀)` is irreducible in `R` for a unique `r₀` and `Φ(x)(r)` is a unit for all `r ≠ r₀`. -/
theorem nRefined_irreducible_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (x : NRefined R n) :
    Irreducible x ↔ ∃ r₀ : Fin (n + 1),
      Irreducible (NRefined.nRefinedEquiv x r₀) ∧
      ∀ r : Fin (n + 1), r ≠ r₀ → IsUnit (NRefined.nRefinedEquiv x r) := by
  have hiff : Irreducible x ↔ Irreducible (NRefined.nRefinedEquiv x) :=
    (MulEquiv.irreducible_iff (NRefined.nRefinedEquiv (R := R) (n := n)).toMulEquiv).symm
  rw [hiff]
  exact pi_irreducible_iff _

/-- **Open Problems (3) and (11a), Part 2 (Prime Elements of `R_n(I)` for `n ≥ 1`)**:
Over any integral domain `R` (in particular `ℤ`) and any `n ≥ 1`, `x ∈ R_n(I)` is `Prime`
iff there exists a unique `r₀` such that EVERY coordinate `r ≠ r₀` is a unit AND
EITHER `Φ(x)(r₀)` is prime in `R` (Type I: irreducible prime) OR `Φ(x)(r₀) = 0`
(Type II: zero-divisor prime, e.g. `(0, 1, ..., 1)` — prime yet NOT irreducible!). -/
theorem nRefined_prime_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 1 ≤ n)
    (x : NRefined R n) :
    Prime x ↔ ∃ r₀ : Fin (n + 1),
      (Prime (NRefined.nRefinedEquiv x r₀) ∨ NRefined.nRefinedEquiv x r₀ = 0) ∧
      ∀ r : Fin (n + 1), r ≠ r₀ → IsUnit (NRefined.nRefinedEquiv x r) := by
  let e := NRefined.nRefinedEquiv (R := R) (n := n)
  have hiff : Prime x ↔ Prime (e x) := (MulEquiv.prime_iff e.toMulEquiv).symm
  rw [hiff]
  set y := e x
  constructor
  · intro hy
    have hnot_all : ∃ r₀ : Fin (n + 1), ¬ IsUnit (y r₀) := by
      by_contra h; push Not at h; exact hy.not_isUnit (Pi.isUnit_iff.mpr h)
    rcases hnot_all with ⟨r₀, hr₀_nu⟩
    have hother : ∀ r : Fin (n + 1), r ≠ r₀ → IsUnit (y r) := by
      intro r hr
      let p : Fin (n + 1) → R := fun s => if s = r₀ then y r₀ else 1
      let q : Fin (n + 1) → R := fun s => if s = r₀ then 1 else y s
      have hdiv : y ∣ p * q := ⟨1, by funext s; by_cases hs : s = r₀ <;> simp [p, q, hs]⟩
      rcases hy.dvd_or_dvd hdiv with ⟨a, ha⟩ | ⟨b, hb⟩
      · have hq := congrFun ha r; simp only [p, hr, ↓reduceIte, Pi.mul_apply] at hq
        exact isUnit_of_mul_eq_one' (y r) (a r) hq.symm
      · exfalso
        have hp := congrFun hb r₀; simp only [q, ↓reduceIte, Pi.mul_apply] at hp
        exact hr₀_nu (isUnit_of_mul_eq_one' (y r₀) (b r₀) hp.symm)
    refine ⟨r₀, ?_, hother⟩
    by_cases h0 : y r₀ = 0
    · exact Or.inr h0
    · left
      refine ⟨h0, hr₀_nu, ?_⟩
      intro a b hab
      let pa : Fin (n + 1) → R := fun s => if s = r₀ then a else 0
      let pb : Fin (n + 1) → R := fun s => if s = r₀ then b else 0
      have hdiv : y ∣ pa * pb := by
        rcases hab with ⟨c, hc⟩
        refine ⟨fun s => if s = r₀ then c else 0, ?_⟩
        funext s; by_cases hs : s = r₀ <;> simp [pa, pb, hs, hc]
      rcases hy.dvd_or_dvd hdiv with ⟨u, hu⟩ | ⟨v, hv⟩
      · left; exact ⟨u r₀, by simpa [pa] using congrFun hu r₀⟩
      · right; exact ⟨v r₀, by simpa [pb] using congrFun hv r₀⟩
  · rintro ⟨r₀, hprime0, hother⟩
    have hne : y ≠ 0 := by
      let r₁ : Fin (n + 1) := if r₀.val = 0 then ⟨1, by omega⟩ else ⟨0, Nat.zero_lt_succ n⟩
      have hr₁_ne : r₁ ≠ r₀ := by
        intro h
        by_cases h0 : r₀.val = 0
        · have := congrArg Fin.val h; simp [r₁, h0] at this
        · have := congrArg Fin.val h; simp [r₁, h0] at this; exact h0 this.symm
      intro hy0
      have hu : IsUnit (y r₁) := hother r₁ hr₁_ne
      rw [hy0] at hu
      exact not_isUnit_zero hu
    have hnu : ¬ IsUnit y := by
      intro hu
      have hu0 := Pi.isUnit_iff.mp hu r₀
      rcases hprime0 with hp | h0
      · exact hp.not_isUnit hu0
      · rw [h0] at hu0; exact not_isUnit_zero hu0
    refine ⟨hne, hnu, ?_⟩
    intro a b ⟨c, hc⟩
    have h0 : y r₀ ∣ a r₀ * b r₀ := ⟨c r₀, congrFun hc r₀⟩
    have hdvd_r₀ : y r₀ ∣ a r₀ ∨ y r₀ ∣ b r₀ := by
      rcases hprime0 with hp | hz
      · exact hp.dvd_or_dvd h0
      · rw [hz, zero_dvd_iff, mul_eq_zero] at h0
        rcases h0 with ha | hb
        · exact Or.inl (by rw [hz, ha])
        · exact Or.inr (by rw [hz, hb])
    have lift_dvd : ∀ z : Fin (n + 1) → R, y r₀ ∣ z r₀ → y ∣ z := by
      intro z ⟨q, hq⟩
      refine ⟨fun s => if hs : s = r₀ then q else ↑((hother s hs).unit⁻¹) * z s, ?_⟩
      funext s
      by_cases hs : s = r₀
      · subst hs; simpa using hq
      · simp only [hs, ↓reduceDIte, Pi.mul_apply, ← mul_assoc]
        have hu : y s * ↑((hother s hs).unit⁻¹) = 1 := (hother s hs).mul_val_inv
        rw [hu, one_mul]
    rcases hdvd_r₀ with ha | hb
    · exact Or.inl (lift_dvd a ha)
    · exact Or.inr (lift_dvd b hb)

/-- **Open Problem (5) (Refutation of Classical FTA in `ℤ_n(I)` for ALL `n ≥ 1`)**:
In `ℤ_n(I)` (`n ≥ 1`), the element `e = I₁` (corresponding to `(1, 0, ..., 0)`) is nonzero
and not a unit, yet CANNOT be factored as a finite product of irreducible elements (indeed
no zero-divisor in `ℤ_n(I)` can be factored into irreducibles). -/
theorem nRefined_int_fta_fails {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : NRefined ℤ n, e ≠ 0 ∧ ¬ IsUnit e ∧
      ¬ ∃ l : List (NRefined ℤ n), (∀ p ∈ l, Irreducible p) ∧ l.prod = e := by
  let e : NRefined ℤ n := NRefined.nRefinedEquiv.symm (fun r => if r.val = 0 then 1 else 0)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun x => NRefined.nRefinedEquiv x ⟨0, Nat.zero_lt_succ n⟩) h0
    simp [e] at this
  · rw [nRefined_isUnit_iff]
    intro hu
    have h1 := hu ⟨1, by omega⟩
    simp [e] at h1
  · rintro ⟨l, hirr, hprod⟩
    -- Every irreducible in `ℤ_n(I)` has ALL coordinates nonzero!
    have hall_nz : ∀ p ∈ l, NRefined.nRefinedEquiv p ⟨1, by omega⟩ ≠ 0 := by
      intro p hp
      rcases (nRefined_irreducible_iff p).mp (hirr p hp) with ⟨r₀, hr₀_irr, hother⟩
      by_cases h1 : (⟨1, by omega⟩ : Fin (n + 1)) = r₀
      · rw [h1]; exact hr₀_irr.ne_zero
      · exact (hother ⟨1, by omega⟩ h1).ne_zero
    have hprod_nz : NRefined.nRefinedEquiv l.prod ⟨1, by omega⟩ ≠ 0 := by
      clear hprod
      induction l with
      | nil => simp
      | cons p ps ih =>
        rw [List.prod_cons, map_mul, Pi.mul_apply]
        exact mul_ne_zero (hall_nz p List.mem_cons_self)
          (ih (fun q hq => hirr q (List.mem_cons_of_mem p hq))
              (fun q hq => hall_nz q (List.mem_cons_of_mem p hq)))
    rw [hprod] at hprod_nz
    simp [e] at hprod_nz

/-- **Open Problems (4) and (11b) (Euler's Theorem Holds in `(ℤ/mℤ)_n(I)`)**:
For EVERY `m ≥ 1`, EVERY `n : ℕ`, and EVERY unit `u ∈ ((ℤ/mℤ)_n(I))ˣ`, `u ^ φ(m) = 1`.
(Unlike `n`-cyclic refined neutrosophic rings, where Euler's theorem fails!) -/
theorem nRefined_zmod_euler (m : ℕ) [NeZero m] (n : ℕ) (u : (NRefined (ZMod m) n)ˣ) :
    u ^ Nat.totient m = 1 := by
  apply (nRefined_unitsEquiv (ZMod m) n).injective
  rw [map_pow, map_one]
  funext r
  exact ZMod.pow_totient ((nRefined_unitsEquiv (ZMod m) n) u r)

/-- **Open Problem (8) (AH-Homomorphisms Do Not Form a Ring Under Pointwise Operations)**:
Pointwise addition of ring homomorphisms (and hence of AHS/AH-homomorphisms on `ℤ_n(I)`)
fails to preserve multiplication, so AH-homomorphisms do NOT have a ring (or `n`-refined
neutrosophic ring) structure under pointwise addition and composition. -/
theorem ah_hom_not_closed_under_add (n : ℕ) :
    let f : NRefined ℤ n → NRefined ℤ n := fun x => x + x
    ¬ (∀ x y : NRefined ℤ n, f (x * y) = f x * f y) := by
  intro f hmul
  have h1 := hmul 1 1
  have h0 := congrArg (fun z => NRefined.nRefinedEquiv z ⟨0, Nat.zero_lt_succ n⟩) h1
  simp [f, map_add, map_mul] at h0

/-- **Open Problems (9) and (10) (Decoupling of Polynomial Diophantine & Pell Equations in `ℤ_n(I)`)**:
An integer polynomial identity `aeval x P = 0` holds in `ℤ_n(I)` iff it holds independently
in each of the `n + 1` classical integer coordinates `Φ(x)(r)`. -/
theorem nRefined_aeval_eq_zero_iff {K R : Type*} [CommRing K] [Ring R] [Algebra K R] {n : ℕ}
    (x : NRefined R n) (P : K[X]) :
    Polynomial.aeval x P = 0 ↔ ∀ r : Fin (n + 1), Polynomial.aeval (NRefined.nRefinedEquiv x r) P = 0 := by
  have heq : (NRefined.nRefinedAlgEquiv (K := K) (R := R) (n := n)) (Polynomial.aeval x P) =
      fun r => Polynomial.aeval (NRefined.nRefinedEquiv x r) P := by
    rw [← Polynomial.aeval_algHom_apply]
    funext r
    have hproj : (Pi.evalAlgHom K (fun _ : Fin (n + 1) => R) r)
        (Polynomial.aeval (NRefined.nRefinedAlgEquiv (K := K) x) P) =
        Polynomial.aeval ((Pi.evalAlgHom K (fun _ : Fin (n + 1) => R) r)
          (NRefined.nRefinedAlgEquiv (K := K) x)) P :=
      (Polynomial.aeval_algHom_apply _ _ P).symm
    exact hproj
  constructor
  · intro h r
    have := congrFun heq r
    rw [h, map_zero] at this
    exact this.symm
  · intro h
    apply (NRefined.nRefinedAlgEquiv (K := K) (R := R) (n := n)).injective
    rw [heq, map_zero]
    funext r
    exact h r

/-- **Open Problem (10) (Exact Decoupling Algorithm for Pell's Equation in `ℤ_n(I)`)**:
`(X, Y) ∈ ℤ_n(I)²` solves Pell's equation `X² - d·Y² = 1` iff each coordinate pair
`(Φ(X)(r), Φ(Y)(r))` solves the classical integer Pell equation `x² - d·y² = 1`. -/
theorem nRefined_pell_iff (d : ℤ) (n : ℕ) (X Y : NRefined ℤ n) :
    X ^ 2 - (d : NRefined ℤ n) * Y ^ 2 = 1 ↔
      ∀ r : Fin (n + 1),
        (NRefined.nRefinedEquiv X r) ^ 2 - d * (NRefined.nRefinedEquiv Y r) ^ 2 = 1 := by
  constructor
  · intro h r
    have hr := congrArg (fun z => NRefined.nRefinedEquiv z r) h
    simpa [map_sub, map_mul, map_pow, map_intCast, map_one] using hr
  · intro h
    apply NRefined.nRefinedEquiv.injective
    funext r
    simpa [map_sub, map_mul, map_pow, map_intCast, map_one] using h r

end OpenProblems1To11

/-! ## Section 3: Neutrosophic Complex Rings `C(⟨R ∪ I⟩)` & `C(ℤ_n)` — Open Problems (12)–(21), (25) -/

section NeutrosophicComplex

/-- The Gaussian / complex extension `C(R) = R[i] = {a + b·i | i² = -1}` over any commutative ring `R`. -/
@[ext]
structure GaussRing (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

namespace GaussRing

variable {R : Type*}

instance [Zero R] : Zero (GaussRing R) := ⟨⟨0, 0⟩⟩
instance [Zero R] [One R] : One (GaussRing R) := ⟨⟨1, 0⟩⟩
instance [Add R] : Add (GaussRing R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance [Neg R] : Neg (GaussRing R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance [Sub R] : Sub (GaussRing R) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance [Ring R] : Mul (GaussRing R) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re [Zero R] : (0 : GaussRing R).re = 0 := rfl
@[simp] lemma zero_im [Zero R] : (0 : GaussRing R).im = 0 := rfl
@[simp] lemma one_re [Zero R] [One R] : (1 : GaussRing R).re = 1 := rfl
@[simp] lemma one_im [Zero R] [One R] : (1 : GaussRing R).im = 0 := rfl
@[simp] lemma add_re [Add R] (x y : GaussRing R) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im [Add R] (x y : GaussRing R) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re [Neg R] (x : GaussRing R) : (-x).re = -x.re := rfl
@[simp] lemma neg_im [Neg R] (x : GaussRing R) : (-x).im = -x.im := rfl
@[simp] lemma sub_re [Sub R] (x y : GaussRing R) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im [Sub R] (x y : GaussRing R) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re [Ring R] (x y : GaussRing R) :
    (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im [Ring R] (x y : GaussRing R) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

instance [CommRing R] : CommRing (GaussRing R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

/-- Equivalence `GaussRing R ≃ R × R`. -/
def equivProd (R : Type*) : GaussRing R ≃ R × R where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype R] : Fintype (GaussRing R) :=
  Fintype.ofEquiv (R × R) (equivProd R).symm

/-- Multiplicative norm `N(a + b·i) = a² + b²`. -/
def norm [CommRing R] (x : GaussRing R) : R := x.re ^ 2 + x.im ^ 2

lemma norm_mul [CommRing R] (x y : GaussRing R) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]; ring

lemma norm_one [CommRing R] : norm (1 : GaussRing R) = 1 := by simp [norm]

/-- Functorial ring homomorphism `GaussRing R →+* GaussRing S` induced by `f : R →+* S`. -/
def mapRingHom {S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GaussRing R →+* GaussRing S where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Universal norm characterization of units in `C(R) = R[i]` for ANY commutative ring `R`:
`a + bi` is a unit iff `a² + b²` is a unit in `R`. -/
theorem isUnit_iff_norm [CommRing R] (x : GaussRing R) :
    IsUnit x ↔ IsUnit (norm x) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : norm (u : GaussRing R) * norm (↑(u⁻¹) : GaussRing R) = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    rw [hu] at h1
    exact isUnit_of_mul_eq_one' _ _ h1
  · rintro ⟨u, hu⟩
    refine isUnit_of_mul_eq_one' x ⟨↑(u⁻¹) * x.re, -(↑(u⁻¹) * x.im)⟩ ?_
    ext
    · simp only [mul_re, one_re, mul_neg, sub_neg_eq_add]
      have : x.re * (↑(u⁻¹) * x.re) + x.im * (↑(u⁻¹) * x.im) =
          (↑(u⁻¹) : R) * (x.re ^ 2 + x.im ^ 2) := by ring
      rw [this, show x.re ^ 2 + x.im ^ 2 = norm x from rfl, ← hu, Units.inv_mul]
    · simp only [mul_im, one_im]; ring

/-- Canonical ring isomorphism `GaussRing ℤ ≃+* GaussianInt` (`Zsqrtd (-1)`). -/
def intEquivGaussianInt : GaussRing ℤ ≃+* GaussianInt where
  toFun x := ⟨x.re, x.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by ext <;> simp <;> ring
  map_add' x y := by ext <;> simp

/-- Canonical ring isomorphism `GaussRing ℝ ≃+* ℂ`. -/
def realEquivComplex : GaussRing ℝ ≃+* ℂ where
  toFun x := ⟨x.re, x.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

/-- `GaussRing ℚ` is a field (`ℚ(i)`), proved directly from `norm x = a² + b² ≠ 0`. -/
lemma rat_isField : IsField (GaussRing ℚ) := by
  refine ⟨⟨0, 1, by intro h; have := congrArg re h; simp at this⟩, mul_comm, ?_⟩
  intro x hx
  have hnorm_ne : norm x ≠ 0 := by
    intro h0
    unfold norm at h0
    apply hx
    have hre : x.re = 0 := by nlinarith [h0, sq_nonneg x.re, sq_nonneg x.im]
    have him : x.im = 0 := by nlinarith [h0, sq_nonneg x.re, sq_nonneg x.im]
    ext <;> simp [hre, him]
  have hu : IsUnit x := (isUnit_iff_norm x).mpr (isUnit_iff_ne_zero.mpr hnorm_ne)
  rcases hu with ⟨u, rfl⟩
  exact ⟨↑(u⁻¹), u.mul_inv⟩

instance : Field (GaussRing ℚ) := rat_isField.toField

end GaussRing

/-- The neutrosophic complex ring `C(⟨R ∪ I⟩) = {a + b·i + c·I + d·i·I}` (Ali 2021 Def. 5.1–5.5). -/
abbrev NeutComplex (R : Type*) := NRefined (GaussRing R) 1

/-- Canonical splitting `C(⟨R ∪ I⟩) ≃+* C(R) × C(R)`. -/
def neutComplexEquiv (R : Type*) [CommRing R] :
    NeutComplex R ≃+* GaussRing R × GaussRing R :=
  (NRefined.nRefinedEquiv (R := GaussRing R) (n := 1)).trans
    { toFun := fun f => (f ⟨0, by omega⟩, f ⟨1, by omega⟩)
      invFun := fun p i => if i.val = 0 then p.1 else p.2
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

/-- **Open Problem (12) (Refutation of Smarandache Ring Property for `C(⟨ℤ ∪ I⟩)`)**:
`C(⟨ℤ ∪ I⟩)` is NOT a Smarandache ring: it contains NO subset `F` that forms a field
under its ring operations — not even with a non-unital multiplicative identity `e ≠ 1`. -/
theorem neutComplex_int_not_smarandache :
    ¬ ∃ (F : Set (NeutComplex ℤ)) (e : NeutComplex ℤ),
      e ∈ F ∧ e ≠ 0 ∧ e * e = e ∧
      (∀ x ∈ F, ∀ y ∈ F, x + y ∈ F) ∧
      (∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = e) := by
  rintro ⟨F, e, heF, he0, he_idem, hadd, hinv⟩
  -- `2 * e = e + e ∈ F` is nonzero (characteristic 0) yet cannot be invertible to `e` in `ℤ[i] × ℤ[i]`!
  have h2eF : e + e ∈ F := hadd e heF e heF
  set p := neutComplexEquiv ℤ e
  have hp_idem : p * p = p := by
    have := congrArg (neutComplexEquiv ℤ) he_idem; simpa [p] using this
  have hp_ne : p ≠ 0 := fun h => he0 ((neutComplexEquiv ℤ).injective (by simpa [p] using h))
  -- At least one coordinate of `p = (p.1, p.2)` is nonzero, hence `1` (since `ℤ[i]` is a domain).
  have h2e_ne : e + e ≠ 0 := by
    intro h
    have h' := congrArg (neutComplexEquiv ℤ) h
    simp only [map_add, map_zero, Prod.mk_add_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h'
    apply hp_ne
    apply Prod.ext
    · ext
      · have := congrArg GaussRing.re h'.1; simp at this; omega
      · have := congrArg GaussRing.im h'.1; simp at this; omega
    · ext
      · have := congrArg GaussRing.re h'.2; simp at this; omega
      · have := congrArg GaussRing.im h'.2; simp at this; omega
  rcases hinv (e + e) h2eF h2e_ne with ⟨y, _, hy⟩
  set q := neutComplexEquiv ℤ y
  have hmul : (p + p) * q = p := by
    have := congrArg (neutComplexEquiv ℤ) hy; simpa [p, q] using this
  have two_not_unit_gaussInt : ∀ z w : GaussRing ℤ, z * z = z → z ≠ 0 → (z + z) * w = z → False := by
    intro z w hzz hzne hzw
    -- In `GaussianInt` (integral domain), `z * z = z` and `z ≠ 0` implies `z = 1`!
    have h1 : z = 1 := by
      have hfac : (GaussRing.intEquivGaussianInt z) * (GaussRing.intEquivGaussianInt z - 1) = 0 := by
        rw [mul_sub, mul_one, ← map_mul, hzz, sub_self]
      rcases mul_eq_zero.mp hfac with hz0 | hz1
      · exfalso; exact hzne (GaussRing.intEquivGaussianInt.injective (by simpa using hz0))
      · exact GaussRing.intEquivGaussianInt.injective (by simpa using sub_eq_zero.mp hz1)
    rw [h1] at hzw
    have hre := congrArg GaussRing.re hzw
    simp at hre
    omega
  by_cases hp1 : p.1 = 0
  · have hp2 : p.2 ≠ 0 := fun h2 => hp_ne (Prod.ext hp1 h2)
    exact two_not_unit_gaussInt p.2 q.2 (congrArg Prod.snd hp_idem) hp2 (congrArg Prod.snd hmul)
  · exact two_not_unit_gaussInt p.1 q.1 (congrArg Prod.fst hp_idem) hp1 (congrArg Prod.fst hmul)

private lemma coeff_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical ring isomorphism `(A × B)[X] ≃+* A[X] × B[X]`. -/
def polyProdEquiv (A B : Type*) [CommRing A] [CommRing B] :
    (A × B)[X] ≃+* A[X] × B[X] where
  toFun P := (P.map (RingHom.fst A B), P.map (RingHom.snd A B))
  invFun Q :=
    (Q.1.sum fun n a => monomial n (a, (0 : B))) +
    (Q.2.sum fun n b => monomial n ((0 : A), b))
  left_inv P := by
    have h1 : ∀ R : A[X], ∀ n : ℕ,
        (R.sum fun k a => monomial k (a, (0 : B))).coeff n = (R.coeff n, 0) := by
      intro R n
      rw [Polynomial.sum_def, coeff_finset_sum']
      simp only [Polynomial.coeff_monomial]
      by_cases hn : n ∈ R.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [hkn]
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hn]; rfl
        · intro k hk; simp [show k ≠ n from fun h => hn (h ▸ hk)]
    have h2 : ∀ R : B[X], ∀ n : ℕ,
        (R.sum fun k b => monomial k ((0 : A), b)).coeff n = (0, R.coeff n) := by
      intro R n
      rw [Polynomial.sum_def, coeff_finset_sum']
      simp only [Polynomial.coeff_monomial]
      by_cases hn : n ∈ R.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [hkn]
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hn]; rfl
        · intro k hk; simp [show k ≠ n from fun h => hn (h ▸ hk)]
    apply Polynomial.ext; intro n
    rw [Polynomial.coeff_add, h1, h2]
    apply Prod.ext <;> simp [Polynomial.coeff_map]
  right_inv Q := by
    have h1 : ∀ R : A[X], ∀ n : ℕ,
        (R.sum fun k a => monomial k (a, (0 : B))).coeff n = (R.coeff n, 0) := by
      intro R n
      rw [Polynomial.sum_def, coeff_finset_sum']
      simp only [Polynomial.coeff_monomial]
      by_cases hn : n ∈ R.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [hkn]
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hn]; rfl
        · intro k hk; simp [show k ≠ n from fun h => hn (h ▸ hk)]
    have h2 : ∀ R : B[X], ∀ n : ℕ,
        (R.sum fun k b => monomial k ((0 : A), b)).coeff n = (0, R.coeff n) := by
      intro R n
      rw [Polynomial.sum_def, coeff_finset_sum']
      simp only [Polynomial.coeff_monomial]
      by_cases hn : n ∈ R.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [hkn]
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hn]; rfl
        · intro k hk; simp [show k ≠ n from fun h => hn (h ▸ hk)]
    apply Prod.ext
    · apply Polynomial.ext; intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_add, h1, h2]
      exact add_zero _
    · apply Polynomial.ext; intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_add, h1, h2]
      exact zero_add _
  map_mul' P Q := by apply Prod.ext <;> simp [Polynomial.map_mul]
  map_add' P Q := by apply Prod.ext <;> simp [Polynomial.map_add]

/-- Exact characterization of irreducible elements in any product `A × B` of commutative rings:
`(a, b)` is irreducible iff `(Irreducible a ∧ IsUnit b) ∨ (IsUnit a ∧ Irreducible b)`. -/
theorem prod_irreducible_iff {A B : Type*} [CommRing A] [CommRing B] (x : A × B) :
    Irreducible x ↔ (Irreducible x.1 ∧ IsUnit x.2) ∨ (IsUnit x.1 ∧ Irreducible x.2) := by
  constructor
  · intro hx
    have h12 : ¬ IsUnit x.1 ∨ ¬ IsUnit x.2 := by
      by_contra h; push Not at h
      exact hx.not_isUnit (Prod.isUnit_iff.mpr h)
    rcases h12 with h1 | h2
    · left
      have hx2 : IsUnit x.2 := by
        have hmul : x = (x.1, 1) * (1, x.2) := by ext <;> simp
        rcases hx.isUnit_or_isUnit hmul with hu | hv
        · exfalso; exact h1 (Prod.isUnit_iff.mp hu).1
        · exact (Prod.isUnit_iff.mp hv).2
      refine ⟨⟨h1, ?_⟩, hx2⟩
      intro a b hab
      have hmul : x = (a, x.2) * (b, 1) := by ext <;> simp [hab]
      rcases hx.isUnit_or_isUnit hmul with hu | hv
      · exact Or.inl (Prod.isUnit_iff.mp hu).1
      · exact Or.inr (Prod.isUnit_iff.mp hv).1
    · right
      have hx1 : IsUnit x.1 := by
        have hmul : x = (x.1, 1) * (1, x.2) := by ext <;> simp
        rcases hx.isUnit_or_isUnit hmul with hu | hv
        · exact (Prod.isUnit_iff.mp hu).1
        · exfalso; exact h2 (Prod.isUnit_iff.mp hv).2
      refine ⟨hx1, ⟨h2, ?_⟩⟩
      intro a b hab
      have hmul : x = (x.1, a) * (1, b) := by ext <;> simp [hab]
      rcases hx.isUnit_or_isUnit hmul with hu | hv
      · exact Or.inl (Prod.isUnit_iff.mp hu).2
      · exact Or.inr (Prod.isUnit_iff.mp hv).2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨fun hu => h1.not_isUnit (Prod.isUnit_iff.mp hu).1, ?_⟩
      intro a b hab
      have h1eq : x.1 = a.1 * b.1 := congrArg Prod.fst hab
      have h2eq : x.2 = a.2 * b.2 := congrArg Prod.snd hab
      rcases h1.isUnit_or_isUnit h1eq with ha1 | hb1
      · exact Or.inl (Prod.isUnit_iff.mpr ⟨ha1, isUnit_of_mul_isUnit_left (h2eq ▸ h2)⟩)
      · exact Or.inr (Prod.isUnit_iff.mpr ⟨hb1, isUnit_of_mul_isUnit_right (h2eq ▸ h2)⟩)
    · refine ⟨fun hu => h2.not_isUnit (Prod.isUnit_iff.mp hu).2, ?_⟩
      intro a b hab
      have h1eq : x.1 = a.1 * b.1 := congrArg Prod.fst hab
      have h2eq : x.2 = a.2 * b.2 := congrArg Prod.snd hab
      rcases h2.isUnit_or_isUnit h2eq with ha2 | hb2
      · exact Or.inl (Prod.isUnit_iff.mpr ⟨isUnit_of_mul_isUnit_left (h1eq ▸ h1), ha2⟩)
      · exact Or.inr (Prod.isUnit_iff.mpr ⟨isUnit_of_mul_isUnit_right (h1eq ▸ h1), hb2⟩)

/-- Canonical polynomial ring isomorphism `C(⟨R ∪ I⟩)[X] ≃+* C(R)[X] × C(R)[X]`. -/
def neutComplexPolyEquiv (R : Type*) [CommRing R] :
    (NeutComplex R)[X] ≃+* (GaussRing R)[X] × (GaussRing R)[X] :=
  (Polynomial.mapEquiv (neutComplexEquiv R)).trans (polyProdEquiv (GaussRing R) (GaussRing R))

/-- **Open Problems (13), (14), and (15a) (Universal Classification of Irreducible Polynomials)**:
For ANY commutative ring `R` (`ℝ`, `ℚ`, `ℤ`, `ℤ_n`), a polynomial `P ∈ C(⟨R ∪ I⟩)[X]` is
irreducible iff under `C(⟨R ∪ I⟩)[X] ≃ C(R)[X] × C(R)[X]`, one component is irreducible
in `C(R)[X]` and the other is a unit in `C(R)[X]`. -/
theorem neutComplex_poly_irreducible_iff {R : Type*} [CommRing R] (P : (NeutComplex R)[X]) :
    Irreducible P ↔
      (Irreducible (neutComplexPolyEquiv R P).1 ∧ IsUnit (neutComplexPolyEquiv R P).2) ∨
      (IsUnit (neutComplexPolyEquiv R P).1 ∧ Irreducible (neutComplexPolyEquiv R P).2) := by
  have h : Irreducible P ↔ Irreducible (neutComplexPolyEquiv R P) :=
    (MulEquiv.irreducible_iff (neutComplexPolyEquiv R).toMulEquiv).symm
  rw [h]
  exact prod_irreducible_iff _

/-- **Open Problem (13) Concrete Witness**: `C(⟨ℝ ∪ I⟩)[X]` DOES possess irreducible polynomials
(specifically `(X, 1) = (1 - I)X + I`, and in general `(c(X - α), d)` or `(d, c(X - α))`). -/
theorem neutComplex_real_irreducible_witness :
    ∃ P : (NeutComplex ℝ)[X], Irreducible P := by
  let eC : (GaussRing ℝ)[X] ≃+* ℂ[X] := Polynomial.mapEquiv GaussRing.realEquivComplex
  refine ⟨(neutComplexPolyEquiv ℝ).symm (eC.symm X, 1), ?_⟩
  rw [neutComplex_poly_irreducible_iff, RingEquiv.apply_symm_apply]
  left
  refine ⟨?_, isUnit_one⟩
  have h : Irreducible (eC.symm X) ↔ Irreducible (eC (eC.symm X)) :=
    (MulEquiv.irreducible_iff eC.toMulEquiv).symm
  rw [h, eC.apply_symm_apply]
  exact Polynomial.irreducible_X

/-- **Open Problem (14) Concrete Degree-2 Witness**: In `C(⟨ℚ ∪ I⟩)[X]`, the degree-2
polynomial corresponding to `(X² - 2, 1)` is irreducible (since `√2 ∉ ℚ(i)`). -/
theorem neutComplex_rat_deg2_irreducible_witness :
    ∃ P : (NeutComplex ℚ)[X], Irreducible P ∧ (neutComplexPolyEquiv ℚ P).1.natDegree = 2 := by
  let f : (GaussRing ℚ)[X] := X ^ 2 - C ⟨2, 0⟩
  have hf_deg : f.natDegree = 2 := by
    have h1 : (X ^ 2 : (GaussRing ℚ)[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have h2 : (C (⟨2, 0⟩ : GaussRing ℚ)).natDegree = 0 := Polynomial.natDegree_C _
    have hlt : (C (⟨2, 0⟩ : GaussRing ℚ)).natDegree < (X ^ 2 : (GaussRing ℚ)[X]).natDegree := by
      omega
    simpa [f, h1] using Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
  have hf_monic : f.Monic := by
    have hlt : (C (⟨2, 0⟩ : GaussRing ℚ)).degree < (X ^ 2 : (GaussRing ℚ)[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact (Polynomial.monic_X_pow 2).sub_of_left hlt
  have hno_root : ∀ z : GaussRing ℚ, f.eval z ≠ 0 := by
    intro z hz
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hz
    have hre := congrArg GaussRing.re hz
    have him := congrArg GaussRing.im hz
    simp only [sq, GaussRing.mul_re, GaussRing.mul_im] at hre him
    have him0 : z.re = 0 ∨ z.im = 0 := by
      have : 2 * (z.re * z.im) = 0 := by linarith
      have : z.re * z.im = 0 := by linarith
      exact mul_eq_zero.mp this
    rcases him0 with hr | hi
    · rw [hr] at hre; nlinarith [sq_nonneg z.im]
    · rw [hi] at hre
      have hsq : z.re ^ 2 = 2 := by linarith
      -- `z.re^2 = 2` is impossible in `ℚ`!
      have hnum : (z.re.num : ℤ) ^ 2 = 2 * (z.re.den : ℤ) ^ 2 := by
        have hq : ((z.re.num : ℚ) / (z.re.den : ℚ)) ^ 2 = 2 := by
          rw [Rat.num_div_den]; exact hsq
        have hden : (z.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.re.den_nz
        have hq' : (z.re.num : ℚ) ^ 2 = 2 * (z.re.den : ℚ) ^ 2 := by
          field_simp [hden] at hq; linarith
        exact_mod_cast hq'
      have h2dvd_num : (2 : ℤ) ∣ z.re.num := by
        have heven : Even (z.re.num ^ 2) := ⟨(z.re.den : ℤ) ^ 2, by linarith⟩
        rcases (Int.even_pow.mp heven).1 with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      rcases h2dvd_num with ⟨k, hk⟩
      have h2dvd_den : (2 : ℤ) ∣ (z.re.den : ℤ) := by
        have hden2 : (z.re.den : ℤ) ^ 2 = 2 * k ^ 2 := by
          rw [hk] at hnum; linarith
        have heven : Even ((z.re.den : ℤ) ^ 2) := ⟨k ^ 2, by linarith⟩
        rcases (Int.even_pow.mp heven).1 with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hnat_num : 2 ∣ z.re.num.natAbs := Int.natCast_dvd.mp ⟨k, hk⟩
      have hnat_den : 2 ∣ z.re.den := Int.natCast_dvd_natCast.mp h2dvd_den
      have hgcd := Nat.dvd_gcd hnat_num hnat_den
      rw [z.re.reduced] at hgcd
      omega
  have hf_irr : Irreducible f := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at hab; exact hf_monic.ne_zero hab
      have hb_ne : b ≠ 0 := by intro h0; subst h0; simp at hab; exact hf_monic.ne_zero hab
      have hdeg_add : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hf_deg]
      by_cases ha0 : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc; apply ha_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc, map_zero]))
      · by_cases hb0 : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
            intro hc; apply hb_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc, map_zero]))
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          have hl_ne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
          let r : GaussRing ℚ := - (a.coeff 0) * (a.leadingCoeff)⁻¹
          have har : a.eval r = 0 := by
            have ha_eq : a = C (a.leadingCoeff) * X + C (a.coeff 0) := by
              apply Polynomial.ext; intro k
              match k with
              | 0 => simp [Polynomial.coeff_C]
              | 1 =>
                rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero,
                  Polynomial.coeff_C]
                simp only [Nat.one_ne_zero, ↓reduceIte, add_zero]
                rw [← ha1]; exact Polynomial.coeff_natDegree.symm
              | k + 2 =>
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
                simp [Polynomial.coeff_C]
            rw [ha_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, r]
            field_simp [hl_ne]; ring
          have hfr : f.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
          exact hno_root r hfr
  refine ⟨(neutComplexPolyEquiv ℚ).symm (f, 1), ?_, by simp [hf_deg]⟩
  rw [neutComplex_poly_irreducible_iff, RingEquiv.apply_symm_apply]
  exact Or.inl ⟨hf_irr, isUnit_one⟩

/-- Helper: every ideal of a product `A × B` of two Principal Ideal Rings is principal. -/
theorem prod_isPrincipalIdealRing (A B : Type*) [CommRing A] [CommRing B]
    [IsPrincipalIdealRing A] [IsPrincipalIdealRing B] :
    IsPrincipalIdealRing (A × B) := by
  constructor
  intro J
  let J₁ : Ideal A :=
    { carrier := {a | (a, (0 : B)) ∈ J}
      add_mem' := fun ha hb => by simpa using J.add_mem ha hb
      zero_mem' := J.zero_mem
      smul_mem' := fun c _ ha => by simpa [smul_eq_mul] using J.mul_mem_left (c, 0) ha }
  let J₂ : Ideal B :=
    { carrier := {b | ((0 : A), b) ∈ J}
      add_mem' := fun ha hb => by simpa using J.add_mem ha hb
      zero_mem' := J.zero_mem
      smul_mem' := fun c _ hb => by simpa [smul_eq_mul] using J.mul_mem_left (0, c) hb }
  rcases IsPrincipalIdealRing.principal J₁ with ⟨a, ha⟩
  rcases IsPrincipalIdealRing.principal J₂ with ⟨b, hb⟩
  refine ⟨(a, b), ?_⟩
  apply Ideal.ext
  intro x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hx1 : x.1 ∈ J₁ := by
      change (x.1, (0 : B)) ∈ J
      have h := J.mul_mem_left ((1 : A), (0 : B)) hx
      have heq : ((1 : A), (0 : B)) * x = (x.1, (0 : B)) := by apply Prod.ext <;> simp
      rwa [heq] at h
    have hx2 : x.2 ∈ J₂ := by
      change ((0 : A), x.2) ∈ J
      have h := J.mul_mem_left ((0 : A), (1 : B)) hx
      have heq : ((0 : A), (1 : B)) * x = ((0 : A), x.2) := by apply Prod.ext <;> simp
      rwa [heq] at h
    rw [ha, Submodule.mem_span_singleton] at hx1
    rw [hb, Submodule.mem_span_singleton] at hx2
    rcases hx1 with ⟨u, hu⟩
    rcases hx2 with ⟨v, hv⟩
    exact ⟨(u, v), Prod.ext (by simpa [smul_eq_mul] using hu) (by simpa [smul_eq_mul] using hv)⟩
  · rintro ⟨⟨u, v⟩, rfl⟩
    have haJ : (a, (0 : B)) ∈ J := by
      have : a ∈ J₁ := by rw [ha]; exact Submodule.subset_span rfl
      exact this
    have hbJ : ((0 : A), b) ∈ J := by
      have : b ∈ J₂ := by rw [hb]; exact Submodule.subset_span rfl
      exact this
    have h1 := J.mul_mem_left (u, (0 : B)) haJ
    have h2 := J.mul_mem_left ((0 : A), v) hbJ
    simpa [smul_eq_mul] using J.add_mem h1 h2

/-- Helper: transporting `IsPrincipalIdealRing` across a ring equivalence. -/
lemma isPrincipalIdealRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) [IsPrincipalIdealRing S] : IsPrincipalIdealRing R := by
  constructor
  intro J
  let J' : Ideal S := Ideal.map e.toRingHom J
  rcases IsPrincipalIdealRing.principal J' with ⟨s, hs⟩
  refine ⟨e.symm s, ?_⟩
  apply Ideal.ext
  intro x
  rw [Submodule.mem_span_singleton]
  have hmem : x ∈ J ↔ e x ∈ J' := by
    constructor
    · exact fun hx => Ideal.mem_map_of_mem _ hx
    · intro h
      have hsub : J' = Ideal.comap e.symm.toRingHom J := by
        apply Ideal.ext; intro y
        constructor
        · intro hy
          rw [Ideal.mem_comap]
          -- `y ∈ map e J → e.symm y ∈ J`
          have : y ∈ Ideal.span (e '' (J : Set R)) := hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ this
          · rintro _ ⟨a, ha, rfl⟩; simpa using ha
          · simp
          · intro u v _ _ hu hv; simpa using J.add_mem hu hv
          · intro c u _ hu; simpa [smul_eq_mul] using J.mul_mem_left (e.symm c) hu
        · intro hy
          rw [Ideal.mem_comap] at hy
          have : e (e.symm y) ∈ J' := Ideal.mem_map_of_mem _ hy
          simpa using this
      rw [hsub, Ideal.mem_comap] at h
      simpa using h
  rw [hmem, hs, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.symm c, ?_⟩
    apply e.injective
    simpa [smul_eq_mul, map_mul] using hc
  · rintro ⟨r, rfl⟩
    exact ⟨e r, by simp [smul_eq_mul, map_mul]⟩

/-- **Open Problem (15b) (Every Ideal of `C(⟨ℤ ∪ I⟩)` Is Principal)**:
Since `C(⟨ℤ ∪ I⟩) ≃+* ℤ[i] × ℤ[i]` and `ℤ[i]` is a Euclidean domain (PID), EVERY ideal
of `C(⟨ℤ ∪ I⟩)` is principal! -/
theorem neutComplex_int_all_ideals_principal :
    IsPrincipalIdealRing (NeutComplex ℤ) := by
  let e : NeutComplex ℤ ≃+* GaussianInt × GaussianInt :=
    (neutComplexEquiv ℤ).trans
      (RingEquiv.prodCongr GaussRing.intEquivGaussianInt GaussRing.intEquivGaussianInt)
  haveI : IsPrincipalIdealRing (GaussianInt × GaussianInt) :=
    prod_isPrincipalIdealRing GaussianInt GaussianInt
  exact isPrincipalIdealRing_of_ringEquiv e

/-- **Open Problem (15a) Concrete Witness**: `C(⟨ℤ ∪ I⟩)[X]` has irreducible polynomials
(specifically `(X, 1) = (1 - I)X + I`, and in general `(f, u)` or `(u, f)` with `u ∈ {±1, ±i}`). -/
theorem neutComplex_int_irreducible_witness :
    ∃ P : (NeutComplex ℤ)[X], Irreducible P := by
  let eZ : (GaussRing ℤ)[X] ≃+* GaussianInt[X] := Polynomial.mapEquiv GaussRing.intEquivGaussianInt
  refine ⟨(neutComplexPolyEquiv ℤ).symm (eZ.symm X, 1), ?_⟩
  rw [neutComplex_poly_irreducible_iff, RingEquiv.apply_symm_apply]
  left
  refine ⟨?_, isUnit_one⟩
  have h : Irreducible (eZ.symm X) ↔ Irreducible (eZ (eZ.symm X)) :=
    (MulEquiv.irreducible_iff eZ.toMulEquiv).symm
  rw [h, eZ.apply_symm_apply]
  exact Polynomial.irreducible_X

/-- **Open Problem (16), Part 1 (Negative for General Polynomials)**:
`C(⟨ℝ ∪ I⟩)` is NOT algebraically closed for arbitrary degree `≥ 1` polynomials:
the degree-1 polynomial `P(X) = (1 - I)·X + I` (i.e. `(X, 1)` in `ℂ[X] × ℂ[X]`) has NO root! -/
theorem neutComplex_real_not_algClosed_general :
    ∃ P : (NeutComplex ℝ)[X], P.natDegree = 1 ∧ ∀ z : NeutComplex ℝ, P.eval z ≠ 0 := by
  let e1 : NeutComplex ℝ := (neutComplexEquiv ℝ).symm (1, 0)
  let e2 : NeutComplex ℝ := (neutComplexEquiv ℝ).symm (0, 1)
  let P : (NeutComplex ℝ)[X] := C e1 * X + C e2
  have hP_eval : ∀ z : NeutComplex ℝ,
      neutComplexEquiv ℝ (P.eval z) = ((neutComplexEquiv ℝ z).1, 1) := by
    intro z
    simp only [P, e1, e2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, map_add, map_mul, RingEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  refine ⟨P, ?_, ?_⟩
  · have hcoeff1 : P.coeff 1 ≠ 0 := by
      intro h0
      have hc : P.coeff 1 = e1 := by
        simp [P, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero,
          Polynomial.coeff_C]
      rw [hc] at h0
      have hre := congrArg (fun x => (neutComplexEquiv ℝ x).1.re) h0
      simp [e1] at hre
    have hle1 : P.natDegree ≤ 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      match k with
      | 0 | 1 => omega
      | k + 2 =>
        simp [P, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C]
    have hge1 : 1 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff1
    omega
  · intro z hz
    have h := hP_eval z
    rw [hz, map_zero] at h
    have h2 := congrArg (fun p => p.2.re) h
    simp at h2

/-- **Open Problem (16), Part 2 (Positive for ALL Monic Polynomials)**:
Every monic polynomial `P ∈ C(⟨ℝ ∪ I⟩)[X]` of degree `≥ 1` DOES have a root in `C(⟨ℝ ∪ I⟩)`! -/
theorem neutComplex_real_monic_has_root (P : (NeutComplex ℝ)[X])
    (hmonic : P.Monic) (hdeg : 1 ≤ P.natDegree) :
    ∃ z : NeutComplex ℝ, P.eval z = 0 := by
  let f₁ : NeutComplex ℝ →+* ℂ :=
    GaussRing.realEquivComplex.toRingHom.comp ((RingHom.fst _ _).comp (neutComplexEquiv ℝ).toRingHom)
  let f₂ : NeutComplex ℝ →+* ℂ :=
    GaussRing.realEquivComplex.toRingHom.comp ((RingHom.snd _ _).comp (neutComplexEquiv ℝ).toRingHom)
  have hdeg1 : (P.map f₁).degree ≠ 0 := by
    have hm : (P.map f₁).Monic := hmonic.map f₁
    have hnd : (P.map f₁).natDegree = P.natDegree := hmonic.natDegree_map f₁
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hnd]
    exact_mod_cast (show P.natDegree ≠ 0 by omega)
  have hdeg2 : (P.map f₂).degree ≠ 0 := by
    have hm : (P.map f₂).Monic := hmonic.map f₂
    have hnd : (P.map f₂).natDegree = P.natDegree := hmonic.natDegree_map f₂
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hnd]
    exact_mod_cast (show P.natDegree ≠ 0 by omega)
  rcases IsAlgClosed.exists_root (P.map f₁) hdeg1 with ⟨z₁, hz₁⟩
  rcases IsAlgClosed.exists_root (P.map f₂) hdeg2 with ⟨z₂, hz₂⟩
  let z : NeutComplex ℝ :=
    (neutComplexEquiv ℝ).symm (GaussRing.realEquivComplex.symm z₁, GaussRing.realEquivComplex.symm z₂)
  refine ⟨z, ?_⟩
  apply (neutComplexEquiv ℝ).injective
  apply Prod.ext
  · apply GaussRing.realEquivComplex.injective
    have hev : f₁ (P.eval z) = (P.map f₁).eval (f₁ z) := ringHom_eval f₁ P z
    have hfz : f₁ z = z₁ := by simp [f₁, z]
    rw [map_zero, Prod.fst_zero]
    change f₁ (P.eval z) = 0
    rw [hev, hfz]; exact hz₁
  · apply GaussRing.realEquivComplex.injective
    have hev : f₂ (P.eval z) = (P.map f₂).eval (f₂ z) := ringHom_eval f₂ P z
    have hfz : f₂ z = z₂ := by simp [f₂, z]
    rw [map_zero, Prod.snd_zero]
    change f₂ (P.eval z) = 0
    rw [hev, hfz]; exact hz₂

/-- **Open Problems (17) and (21) (Group of Units of `C(⟨R ∪ I⟩)`)**:
For EVERY commutative ring `R` (`ℤ`, `ℝ`, `ℚ`, `ℤ_n`),
`C(⟨R ∪ I⟩)ˣ ≃* C(R)ˣ × C(R)ˣ`. -/
def neutComplex_unitsEquiv (R : Type*) [CommRing R] :
    (NeutComplex R)ˣ ≃* (GaussRing R)ˣ × (GaussRing R)ˣ :=
  (Units.mapEquiv (neutComplexEquiv R).toMulEquiv).trans MulEquiv.prodUnits

/-- Explicit unit characterization for `C(ℤ) = ℤ[i]`: exactly the 4 units `{±1, ±i}` (`C_4`). -/
theorem gaussInt_isUnit_iff (x : GaussRing ℤ) :
    IsUnit x ↔ x = ⟨1, 0⟩ ∨ x = ⟨-1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ := by
  rw [GaussRing.isUnit_iff_norm, Int.isUnit_iff]
  unfold GaussRing.norm
  constructor
  · intro h
    have h1 : x.re ^ 2 + x.im ^ 2 = 1 := by
      rcases h with h1 | hm1
      · exact h1
      · exfalso; nlinarith [sq_nonneg x.re, sq_nonneg x.im]
    have hre_le : x.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.im]
    have him_le : x.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.re]
    have hre_bd : -1 ≤ x.re ∧ x.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have him_bd : -1 ≤ x.im ∧ x.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hre_cases : x.re = 0 ∨ x.re = 1 ∨ x.re = -1 := by omega
    have him_cases : x.im = 0 ∨ x.im = 1 ∨ x.im = -1 := by omega
    rcases hre_cases with hre | hre | hre <;> rcases him_cases with him | him | him
    · exfalso; rw [hre, him] at h1; norm_num at h1
    · right; right; left; ext <;> simp [hre, him]
    · right; right; right; ext <;> simp [hre, him]
    · left; ext <;> simp [hre, him]
    · exfalso; rw [hre, him] at h1; norm_num at h1
    · exfalso; rw [hre, him] at h1; norm_num at h1
    · right; left; ext <;> simp [hre, him]
    · exfalso; rw [hre, him] at h1; norm_num at h1
    · exfalso; rw [hre, him] at h1; norm_num at h1
  · rintro (rfl | rfl | rfl | rfl) <;> left <;> norm_num

/-- **Open Problem (25) (Chinese Remainder Theorem for `C(ℤ_n)`)**:
If `gcd(m, n) = 1`, then `C(ℤ_{mn}) ≃+* C(ℤ_m) × C(ℤ_n)`, hence `C(ℤ_{mn})ˣ ≃* C(ℤ_m)ˣ × C(ℤ_n)ˣ`. -/
def gaussZMod_crt {m n : ℕ} (hcop : Nat.Coprime m n) :
    GaussRing (ZMod (m * n)) ≃+* GaussRing (ZMod m) × GaussRing (ZMod n) :=
  let e := ZMod.chineseRemainder hcop
  { toFun := fun x => (⟨(e x.re).1, (e x.im).1⟩, ⟨(e x.re).2, (e x.im).2⟩)
    invFun := fun p => ⟨e.symm (p.1.re, p.2.re), e.symm (p.1.im, p.2.im)⟩
    left_inv := fun x => by ext <;> simp
    right_inv := fun p => by apply Prod.ext <;> (ext <;> simp)
    map_mul' := fun x y => by apply Prod.ext <;> (ext <;> simp)
    map_add' := fun x y => by apply Prod.ext <;> (ext <;> simp) }

/-- **Open Problem (18) (Exact Necessary & Sufficient Zero-Divisor Criterion in `C(ℤ_n)`)**:
For EVERY `n ≥ 1` and EVERY `x = a + bi ∈ C(ℤ_n)`:
1. `x` is a unit iff `a² + b²` is a unit in `ℤ/nℤ`.
2. `x` is a zero divisor (`∃ y ≠ 0, x * y = 0`) iff `a² + b²` is NOT a unit in `ℤ/nℤ`! -/
theorem gaussZMod_isZeroDivisor_iff (n : ℕ) [NeZero n] (x : GaussRing (ZMod n)) :
    (∃ y : GaussRing (ZMod n), y ≠ 0 ∧ x * y = 0) ↔ ¬ IsUnit (x.re ^ 2 + x.im ^ 2) := by
  rw [← show GaussRing.norm x = x.re ^ 2 + x.im ^ 2 from rfl, ← GaussRing.isUnit_iff_norm]
  constructor
  · rintro ⟨y, hy0, hxy⟩ ⟨u, rfl⟩
    apply hy0
    calc y = 1 * y := (one_mul y).symm
      _ = ((u⁻¹ : (GaussRing (ZMod n))ˣ) : GaussRing (ZMod n)) * ((u : GaussRing (ZMod n)) * y) := by
          rw [← mul_assoc, Units.inv_mul]
      _ = 0 := by rw [hxy, mul_zero]
  · intro hnu
    -- In a finite ring, left multiplication by `x` is surjective iff injective; non-unit ⇒ non-surjective ⇒ non-injective!
    have hnot_surj : ¬ Function.Surjective (fun y : GaussRing (ZMod n) => x * y) := by
      intro hsurj
      rcases hsurj 1 with ⟨y, hy⟩
      exact hnu (isUnit_of_mul_eq_one' x y hy)
    have hnot_inj : ¬ Function.Injective (fun y : GaussRing (ZMod n) => x * y) := by
      intro hinj
      exact hnot_surj (Finite.injective_iff_surjective.mp hinj)
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨y₁, y₂, hmul, hne⟩
    refine ⟨y₁ - y₂, sub_ne_zero.mpr hne, ?_⟩
    rw [mul_sub, hmul, sub_self]

/-- **Open Problem (18) Concrete Verification for `C(ℤ_24)`**:
Exact kernel-certified cardinalities in `C(ℤ_24)` (576 elements):
256 units (`gcd(a² + b², 24) = 1`) and 319 nonzero zero divisors (`gcd(a² + b², 24) > 1`),
proved cleanly via CRT `C(ℤ_24) ≃+* C(ℤ_8) × C(ℤ_3)` (`32 × 8 = 256` units, `576 - 256 - 1 = 319`). -/
theorem gaussZMod24_counts :
    ((List.range 24).map fun a =>
      (List.range 24).countP fun b => Nat.Coprime (a ^ 2 + b ^ 2) 24).sum = 256 ∧
    ((List.range 24).map fun a =>
      (List.range 24).countP fun b =>
        (a ≠ 0 ∨ b ≠ 0) ∧ ¬ Nat.Coprime (a ^ 2 + b ^ 2) 24).sum = 319 := by
  decide

/-- **Open Problem (19), Part 1 (All Ideals of `C(ℤ_n)` and `C(⟨ℤ_n ∪ I⟩)` Are Principal)**:
Since `C(ℤ_n)` is a quotient of the PID `GaussianInt`, every ideal of `C(ℤ_n)` and every
ideal of `C(⟨ℤ_n ∪ I⟩) ≃+* C(ℤ_n) × C(ℤ_n)` is principal. -/
theorem gaussZMod_isPrincipalIdealRing (n : ℕ) : IsPrincipalIdealRing (GaussRing (ZMod n)) := by
  let f : GaussianInt →+* GaussRing (ZMod n) :=
    (GaussRing.mapRingHom (Int.castRingHom (ZMod n))).comp GaussRing.intEquivGaussianInt.symm.toRingHom
  have hsurj : Function.Surjective f := by
    intro y
    rcases ZMod.intCast_surjective y.re with ⟨a, ha⟩
    rcases ZMod.intCast_surjective y.im with ⟨b, hb⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp [f, GaussRing.mapRingHom, GaussRing.intEquivGaussianInt, ha, hb]
  constructor
  intro J
  let J' : Ideal GaussianInt := Ideal.comap f J
  rcases IsPrincipalIdealRing.principal J' with ⟨g, hg⟩
  refine ⟨f g, ?_⟩
  apply Ideal.ext
  intro y
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hy
    rcases hsurj y with ⟨x, rfl⟩
    have hx : x ∈ J' := hy
    rw [hg, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, hc⟩
    exact ⟨f c, by simpa [smul_eq_mul, map_mul] using congrArg f hc⟩
  · rintro ⟨c, rfl⟩
    have hgJ : f g ∈ J := by
      have : g ∈ J' := by rw [hg]; exact Submodule.subset_span rfl
      exact this
    simpa [smul_eq_mul] using J.mul_mem_left c hgJ

theorem neutComplex_zmod_all_ideals_principal (n : ℕ) :
    IsPrincipalIdealRing (NeutComplex (ZMod n)) := by
  haveI : IsPrincipalIdealRing (GaussRing (ZMod n)) := gaussZMod_isPrincipalIdealRing n
  haveI : IsPrincipalIdealRing (GaussRing (ZMod n) × GaussRing (ZMod n)) :=
    prod_isPrincipalIdealRing _ _
  exact isPrincipalIdealRing_of_ringEquiv (neutComplexEquiv (ZMod n))

/-- **Open Problem (19), Part 2 (Exact Classification of Maximal Ideals in `A × B`)**:
An ideal `M` of `A × B` (hence of `C(⟨ℤ_n ∪ I⟩)`) is maximal iff either
`M = M₁ × ⊤` for a maximal ideal `M₁ ◁ A` or `M = ⊤ × M₂` for a maximal ideal `M₂ ◁ B`. -/
theorem prod_ideal_isMaximal_iff {A B : Type*} [CommRing A] [CommRing B] (M : Ideal (A × B)) :
    M.IsMaximal ↔
      (∃ M₁ : Ideal A, M₁.IsMaximal ∧ ∀ x : A × B, x ∈ M ↔ x.1 ∈ M₁) ∨
      (∃ M₂ : Ideal B, M₂.IsMaximal ∧ ∀ x : A × B, x ∈ M ↔ x.2 ∈ M₂) := by
  let M₁ : Ideal A :=
    { carrier := {a | (a, (0 : B)) ∈ M}
      add_mem' := fun ha hb => by simpa using M.add_mem ha hb
      zero_mem' := M.zero_mem
      smul_mem' := fun c _ ha => by simpa [smul_eq_mul] using M.mul_mem_left (c, 0) ha }
  let M₂ : Ideal B :=
    { carrier := {b | ((0 : A), b) ∈ M}
      add_mem' := fun ha hb => by simpa using M.add_mem ha hb
      zero_mem' := M.zero_mem
      smul_mem' := fun c _ hb => by simpa [smul_eq_mul] using M.mul_mem_left (0, c) hb }
  have hsplit : ∀ x : A × B, x ∈ M ↔ x.1 ∈ M₁ ∧ x.2 ∈ M₂ := by
    intro x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · change (x.1, (0 : B)) ∈ M
        have h := M.mul_mem_left ((1 : A), (0 : B)) hx
        have heq : ((1 : A), (0 : B)) * x = (x.1, (0 : B)) := by apply Prod.ext <;> simp
        rwa [heq] at h
      · change ((0 : A), x.2) ∈ M
        have h := M.mul_mem_left ((0 : A), (1 : B)) hx
        have heq : ((0 : A), (1 : B)) * x = ((0 : A), x.2) := by apply Prod.ext <;> simp
        rwa [heq] at h
    · rintro ⟨h1, h2⟩
      have hsum : (x.1, (0 : B)) + ((0 : A), x.2) = x := by apply Prod.ext <;> simp
      rw [← hsum]
      exact M.add_mem h1 h2
  constructor
  · intro hM
    have hprime : M.IsPrime := hM.isPrime
    have hprod : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) ∈ M := by
      have : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) = 0 := by apply Prod.ext <;> simp
      rw [this]; exact M.zero_mem
    rcases hprime.mem_or_mem hprod with h10 | h01
    · right
      have hM1_top : ∀ a : A, a ∈ M₁ := fun a => by
        change (a, (0 : B)) ∈ M
        have h := M.mul_mem_left (a, (0 : B)) h10
        have heq : (a, (0 : B)) * ((1 : A), (0 : B)) = (a, (0 : B)) := by apply Prod.ext <;> simp
        rwa [heq] at h
      have hiff : ∀ x : A × B, x ∈ M ↔ x.2 ∈ M₂ := fun x => by
        rw [hsplit]; simp [hM1_top]
      refine ⟨M₂, ?_, hiff⟩
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hM.ne_top ((Ideal.eq_top_iff_one M).mpr ((hiff 1).mpr h1)), ?_⟩
      intro J b hM2J hbnM2 hbJ
      let J' : Ideal (A × B) :=
        { carrier := {x | x.2 ∈ J}
          add_mem' := fun ha hb => J.add_mem ha hb
          zero_mem' := J.zero_mem
          smul_mem' := fun c _ ha => J.mul_mem_left c.2 ha }
      have hMJ' : M < J' := by
        refine lt_of_le_of_ne (fun x hx => hM2J ((hiff x).mp hx)) ?_
        intro hEq
        have hmem : ((0 : A), b) ∈ M := by rw [hEq]; exact hbJ
        exact hbnM2 ((hiff (0, b)).mp hmem)
      have hJ'top : J' = ⊤ := hM.out.2 J' hMJ'
      have : (1 : A × B) ∈ J' := hJ'top.symm ▸ Submodule.mem_top
      exact this
    · left
      have hM2_top : ∀ b : B, b ∈ M₂ := fun b => by
        change ((0 : A), b) ∈ M
        have h := M.mul_mem_left ((0 : A), b) h01
        have heq : ((0 : A), b) * ((0 : A), (1 : B)) = ((0 : A), b) := by apply Prod.ext <;> simp
        rwa [heq] at h
      have hiff : ∀ x : A × B, x ∈ M ↔ x.1 ∈ M₁ := fun x => by
        rw [hsplit]; simp [hM2_top]
      refine ⟨M₁, ?_, hiff⟩
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hM.ne_top ((Ideal.eq_top_iff_one M).mpr ((hiff 1).mpr h1)), ?_⟩
      intro J a hM1J hanM1 haJ
      let J' : Ideal (A × B) :=
        { carrier := {x | x.1 ∈ J}
          add_mem' := fun ha hb => J.add_mem ha hb
          zero_mem' := J.zero_mem
          smul_mem' := fun c _ ha => J.mul_mem_left c.1 ha }
      have hMJ' : M < J' := by
        refine lt_of_le_of_ne (fun x hx => hM1J ((hiff x).mp hx)) ?_
        intro hEq
        have hmem : (a, (0 : B)) ∈ M := by rw [hEq]; exact haJ
        exact hanM1 ((hiff (a, 0)).mp hmem)
      have hJ'top : J' = ⊤ := hM.out.2 J' hMJ'
      have : (1 : A × B) ∈ J' := hJ'top.symm ▸ Submodule.mem_top
      exact this
  · rintro (⟨K₁, hK₁, hiff⟩ | ⟨K₂, hK₂, hiff⟩)
    · rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hK₁.ne_top ((Ideal.eq_top_iff_one K₁).mpr ((hiff 1).mp h1)), ?_⟩
      intro J x hMJ hxnM hxJ
      let J₁ : Ideal A :=
        { carrier := {a | (a, (0 : B)) ∈ J}
          add_mem' := fun ha hb => by simpa using J.add_mem ha hb
          zero_mem' := J.zero_mem
          smul_mem' := fun c _ ha => by simpa [smul_eq_mul] using J.mul_mem_left (c, 0) ha }
      have hK1J1 : K₁ < J₁ := by
        refine lt_of_le_of_ne (fun a ha => hMJ ((hiff (a, 0)).mpr ha)) ?_
        intro hEq
        have hx1 : x.1 ∈ J₁ := by
          change (x.1, (0 : B)) ∈ J
          have h := J.mul_mem_left ((1 : A), (0 : B)) hxJ
          have heq : ((1 : A), (0 : B)) * x = (x.1, (0 : B)) := by apply Prod.ext <;> simp
          rwa [heq] at h
        have hx1K : x.1 ∈ K₁ := by rw [hEq]; exact hx1
        exact hxnM ((hiff x).mpr hx1K)
      have h10 : ((1 : A), (0 : B)) ∈ J := by
        have : (1 : A) ∈ J₁ := (hK₁.out.2 J₁ hK1J1).symm ▸ Submodule.mem_top
        exact this
      have h01 : ((0 : A), (1 : B)) ∈ J := hMJ ((hiff (0, 1)).mpr K₁.zero_mem)
      have hsum : ((1 : A), (0 : B)) + ((0 : A), (1 : B)) = (1 : A × B) := by apply Prod.ext <;> simp
      rw [← hsum]
      exact J.add_mem h10 h01
    · rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hK₂.ne_top ((Ideal.eq_top_iff_one K₂).mpr ((hiff 1).mp h1)), ?_⟩
      intro J x hMJ hxnM hxJ
      let J₂ : Ideal B :=
        { carrier := {b | ((0 : A), b) ∈ J}
          add_mem' := fun ha hb => by simpa using J.add_mem ha hb
          zero_mem' := J.zero_mem
          smul_mem' := fun c _ hb => by simpa [smul_eq_mul] using J.mul_mem_left (0, c) hb }
      have hK2J2 : K₂ < J₂ := by
        refine lt_of_le_of_ne (fun b hb => hMJ ((hiff (0, b)).mpr hb)) ?_
        intro hEq
        have hx2 : x.2 ∈ J₂ := by
          change ((0 : A), x.2) ∈ J
          have h := J.mul_mem_left ((0 : A), (1 : B)) hxJ
          have heq : ((0 : A), (1 : B)) * x = ((0 : A), x.2) := by apply Prod.ext <;> simp
          rwa [heq] at h
        have hx2K : x.2 ∈ K₂ := by rw [hEq]; exact hx2
        exact hxnM ((hiff x).mpr hx2K)
      have h01 : ((0 : A), (1 : B)) ∈ J := by
        have : (1 : B) ∈ J₂ := (hK₂.out.2 J₂ hK2J2).symm ▸ Submodule.mem_top
        exact this
      have h10 : ((1 : A), (0 : B)) ∈ J := hMJ ((hiff (1, 0)).mpr K₂.zero_mem)
      have hsum : ((1 : A), (0 : B)) + ((0 : A), (1 : B)) = (1 : A × B) := by apply Prod.ext <;> simp
      rw [← hsum]
      exact J.add_mem h10 h01

/-- **Open Problem (20), Part 1 (Exact Field Criterion for `C(ℤ_n)`)**:
`C(ℤ_n) = ℤ_n[i]` is a field **if and only if** `n` is a prime with `n ≡ 3 (mod 4)`. -/
theorem gaussZMod_isField_iff (n : ℕ) :
    IsField (GaussRing (ZMod n)) ↔ Nat.Prime n ∧ n % 4 = 3 := by
  constructor
  · intro hf
    -- First show `n` is prime: `n ≠ 0`, `n ≠ 1`, and `ZMod n` has no zero divisors
    have h10 : (1 : GaussRing (ZMod n)) ≠ 0 := by
      rcases hf.exists_pair_ne with ⟨x, y, hxy⟩
      intro h10
      apply hxy
      calc x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [h10]
        _ = 0 := mul_zero x
        _ = y * 0 := (mul_zero y).symm
        _ = y * 1 := by rw [h10]
        _ = y := mul_one y
    have hn1 : n ≠ 1 := by
      intro h; subst h; apply h10; ext <;> exact Subsingleton.elim _ _
    have hn0 : n ≠ 0 := by
      intro h; subst h
      -- In `GaussRing ℤ` (`ZMod 0 = ℤ`), `2` is nonzero yet not invertible!
      have h2ne : (⟨2, 0⟩ : GaussRing (ZMod 0)) ≠ 0 := by
        intro h; have := congrArg GaussRing.re h; simp at this
      rcases hf.mul_inv_cancel h2ne with ⟨y, hy⟩
      have hre := congrArg GaussRing.re hy
      let a : ℤ := y.re
      let b : ℤ := y.im
      have hre' : 2 * a - 0 * b = 1 := hre
      omega
    have hprime : Nat.Prime n := by
      rw [Nat.prime_def_lt']
      refine ⟨by omega, ?_⟩
      intro d hd2 hdlt hdvd
      rcases hdvd with ⟨k, hk⟩
      have hd_ne : (⟨(d : ZMod n), 0⟩ : GaussRing (ZMod n)) ≠ 0 := by
        intro h0
        have hre := congrArg GaussRing.re h0
        simp only [GaussRing.zero_re] at hre
        have : n ∣ d := (ZMod.natCast_eq_zero_iff d n).mp hre
        have := Nat.le_of_dvd (by omega) this
        omega
      have hk_ne : (⟨(k : ZMod n), 0⟩ : GaussRing (ZMod n)) ≠ 0 := by
        intro h0
        have hre := congrArg GaussRing.re h0
        simp only [GaussRing.zero_re] at hre
        have : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp hre
        have hkpos : 0 < k := by nlinarith
        have hle : n ≤ k := Nat.le_of_dvd hkpos this
        nlinarith
      have hmul0 : (⟨(d : ZMod n), 0⟩ : GaussRing (ZMod n)) * ⟨(k : ZMod n), 0⟩ = 0 := by
        ext
        · simp only [GaussRing.mul_re, mul_zero, sub_zero, GaussRing.zero_re]
          rw [← Nat.cast_mul, ← hk, ZMod.natCast_self]
        · simp
      rcases hf.mul_inv_cancel hd_ne with ⟨u, hu⟩
      apply hk_ne
      calc (⟨(k : ZMod n), 0⟩ : GaussRing (ZMod n))
          = 1 * ⟨(k : ZMod n), 0⟩ := (one_mul _).symm
        _ = (u * ⟨(d : ZMod n), 0⟩) * ⟨(k : ZMod n), 0⟩ := by rw [← hu, mul_comm u]
        _ = u * (⟨(d : ZMod n), 0⟩ * ⟨(k : ZMod n), 0⟩) := mul_assoc _ _ _
        _ = 0 := by rw [hmul0, mul_zero]
    refine ⟨hprime, ?_⟩
    have : Fact n.Prime := ⟨hprime⟩
    by_contra hmod
    have hsq : IsSquare (-1 : ZMod n) := ZMod.exists_sq_eq_neg_one_iff.mpr hmod
    rcases hsq with ⟨c, hc⟩
    have hc_sq : c ^ 2 + 1 = 0 := by
      have : c * c = -1 := hc.symm
      rw [sq, this, neg_add_cancel]
    have hne : (⟨c, 1⟩ : GaussRing (ZMod n)) ≠ 0 := by
      intro h0
      have him := congrArg GaussRing.im h0
      simp at him
    rcases hf.mul_inv_cancel hne with ⟨u, hu⟩
    have hnorm := congrArg GaussRing.norm hu
    rw [GaussRing.norm_mul, GaussRing.norm_one] at hnorm
    simp only [GaussRing.norm, one_pow, hc_sq, zero_mul] at hnorm
    exact zero_ne_one hnorm
  · rintro ⟨hprime, hmod3⟩
    have : Fact n.Prime := ⟨hprime⟩
    have hno_sq : ¬ IsSquare (-1 : ZMod n) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]; exact not_not.mpr hmod3
    refine ⟨⟨0, 1, by intro h; have := congrArg GaussRing.re h; simp at this⟩, mul_comm, ?_⟩
    intro x hx
    have hnorm_ne : GaussRing.norm x ≠ 0 := by
      intro h0
      by_cases him : x.im = 0
      · simp only [GaussRing.norm, him, sq, mul_zero, add_zero] at h0
        have hre : x.re = 0 := by
          rcases mul_eq_zero.mp h0 with h | h <;> exact h
        exact hx (GaussRing.ext hre him)
      · apply hno_sq
        refine ⟨x.re * x.im⁻¹, ?_⟩
        have hsum : x.re ^ 2 + x.im ^ 2 = 0 := h0
        have hre2 : x.re ^ 2 = -(x.im ^ 2) := eq_neg_of_add_eq_zero_left hsum
        have : (x.re * x.im⁻¹) * (x.re * x.im⁻¹) = (x.re ^ 2) * (x.im ^ 2)⁻¹ := by
          rw [sq, sq, mul_inv]; ring
        rw [this, hre2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 him)]
    rcases (GaussRing.isUnit_iff_norm x).mpr (isUnit_iff_ne_zero.mpr hnorm_ne) with ⟨u, rfl⟩
    exact ⟨↑(u⁻¹), u.mul_inv⟩

/-- **Open Problem (20), Part 2 (Exact Necessary & Sufficient Condition for a Non-Field Proper Quotient)**:
`C(ℤ_n)` admits a proper ideal `J ≠ ⊤` such that `C(ℤ_n) / J` is NOT a field **if and only if**
`n` is NOT a prime congruent to `3 (mod 4)`. -/
theorem gaussZMod_exists_proper_nonmaximal_ideal_iff (n : ℕ) (hn : 2 ≤ n) :
    (∃ J : Ideal (GaussRing (ZMod n)), J ≠ ⊤ ∧ ¬ IsField (GaussRing (ZMod n) ⧸ J)) ↔
      ¬ (Nat.Prime n ∧ n % 4 = 3) := by
  have h10 : (1 : GaussRing (ZMod n)) ≠ 0 := by
    intro h
    have hre := congrArg GaussRing.re h
    simp only [GaussRing.one_re, GaussRing.zero_re] at hre
    have : NeZero n := ⟨by omega⟩
    have : (1 : ZMod n).val = (0 : ZMod n).val := congrArg ZMod.val hre
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  constructor
  · rintro ⟨J, hJtop, hnotfield⟩ hprime3
    have hf : IsField (GaussRing (ZMod n)) := (gaussZMod_isField_iff n).mpr hprime3
    have hJbot : J = ⊥ := by
      apply Ideal.ext; intro x
      simp only [Ideal.mem_bot]
      constructor
      · intro hx
        by_contra hx0
        rcases hf.mul_inv_cancel hx0 with ⟨y, hy⟩
        have h1J : (1 : GaussRing (ZMod n)) ∈ J := by
          have := J.mul_mem_left y hx; rwa [mul_comm, hy] at this
        exact hJtop ((Ideal.eq_top_iff_one J).mpr h1J)
      · rintro rfl; exact J.zero_mem
    subst hJbot
    exact hnotfield ((ringEquiv_isField_iff (RingEquiv.quotientBot (GaussRing (ZMod n)))).mpr hf)
  · intro hnot
    refine ⟨⊥, ?_, ?_⟩
    · intro htop
      have h1 : (1 : GaussRing (ZMod n)) ∈ (⊥ : Ideal (GaussRing (ZMod n))) :=
        htop.symm ▸ Submodule.mem_top
      exact h10 (Ideal.mem_bot.mp h1)
    · intro hf_quot
      have hf : IsField (GaussRing (ZMod n)) :=
        (ringEquiv_isField_iff (RingEquiv.quotientBot (GaussRing (ZMod n)))).mp hf_quot
      exact hnot ((gaussZMod_isField_iff n).mp hf)

end NeutrosophicComplex

/-! ## Section 4: Open Problems (22)–(24) — Algebraic & Integral Elements in `R_n(I)` -/

section AlgebraicElements

/-- **Open Problems (22), (23), (24) — Integral Characterization (ALL Commutative Base Rings `K`)**:
For ANY commutative ring `K`, ANY `K`-algebra `R`, and ANY `n : ℕ` (`n = 1` neutrosophic,
`n = 2` refined, general `n`-refined), `x ∈ R_n(I)` is integral over `K` **if and only if**
every partial-sum coordinate `Φ(x)(r) ∈ R` is integral over `K`. -/
theorem nRefined_isIntegral_iff {K R : Type*} [CommRing K] [Ring R] [Algebra K R] {n : ℕ}
    (x : NRefined R n) :
    IsIntegral K x ↔ ∀ r : Fin (n + 1), IsIntegral K (NRefined.nRefinedEquiv x r) := by
  constructor
  · rintro ⟨P, hP_monic, hP_eval⟩ r
    refine ⟨P, hP_monic, ?_⟩
    rw [← Polynomial.aeval_def] at hP_eval ⊢
    exact (nRefined_aeval_eq_zero_iff x P).mp hP_eval r
  · intro hall
    choose P hP_monic hP_eval using hall
    let L : List K[X] := (List.finRange (n + 1)).map P
    have hL_monic : L.prod.Monic := by
      have aux : ∀ l : List K[X], (∀ q ∈ l, q.Monic) → l.prod.Monic := by
        intro l hl
        induction l with
        | nil => exact Polynomial.monic_one
        | cons q qs ih =>
          rw [List.prod_cons]
          exact (hl q List.mem_cons_self).mul (ih fun p hp => hl p (List.mem_cons_of_mem q hp))
      apply aux L
      intro q hq
      rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
      exact hP_monic r
    refine ⟨L.prod, hL_monic, ?_⟩
    rw [← Polynomial.aeval_def, nRefined_aeval_eq_zero_iff]
    intro r
    rw [map_list_prod]
    have hzero_mem : (0 : R) ∈ (L.map (Polynomial.aeval (NRefined.nRefinedEquiv x r))) := by
      rw [List.mem_map]
      refine ⟨P r, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, ?_⟩
      rw [Polynomial.aeval_def]; exact hP_eval r
    exact List.prod_eq_zero hzero_mem

/-- **Open Problems (22), (23), (24) — Algebraic Characterization (ALL Integral Domains `K`)**:
For ANY integral domain `K` (in particular any field `K` or `K = ℤ`), ANY `K`-algebra `R`,
and ANY `n : ℕ`, `x ∈ R_n(I)` is algebraic over `K` (satisfies a nonzero polynomial in `K[X]`)
**if and only if** every partial-sum coordinate `Φ(x)(r) ∈ R` is algebraic over `K`. -/
theorem nRefined_isAlgebraic_iff {K R : Type*} [CommRing K] [IsDomain K] [Ring R] [Algebra K R]
    {n : ℕ} (x : NRefined R n) :
    IsAlgebraic K x ↔ ∀ r : Fin (n + 1), IsAlgebraic K (NRefined.nRefinedEquiv x r) := by
  constructor
  · rintro ⟨P, hP_ne, hP_eval⟩ r
    exact ⟨P, hP_ne, (nRefined_aeval_eq_zero_iff x P).mp hP_eval r⟩
  · intro hall
    choose P hP_ne hP_eval using hall
    let L : List K[X] := (List.finRange (n + 1)).map P
    have hL_ne : L.prod ≠ 0 := by
      have aux : ∀ l : List K[X], (∀ q ∈ l, q ≠ 0) → l.prod ≠ 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons q qs ih =>
          rw [List.prod_cons]
          exact mul_ne_zero (hl q List.mem_cons_self)
            (ih fun p hp => hl p (List.mem_cons_of_mem q hp))
      apply aux L
      intro q hq
      rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
      exact hP_ne r
    refine ⟨L.prod, hL_ne, ?_⟩
    rw [nRefined_aeval_eq_zero_iff]
    intro r
    rw [map_list_prod]
    have hzero_mem : (0 : R) ∈ (L.map (Polynomial.aeval (NRefined.nRefinedEquiv x r))) := by
      rw [List.mem_map]
      exact ⟨P r, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, hP_eval r⟩
    exact List.prod_eq_zero hzero_mem

section Z6Counterexample

private def z6PolyProdHom : ZMod 6 →+* (ZMod 2)[X] × (ZMod 3)[X] :=
  RingHom.prod
    (Polynomial.C.comp (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)))
    (Polynomial.C.comp (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)))

local instance z6PolyProdAlgebra : Algebra (ZMod 6) ((ZMod 2)[X] × (ZMod 3)[X]) :=
  RingHom.toAlgebra z6PolyProdHom

/-- **Open Problems (22)–(24) — Sharp Non-Domain Counterexample over `K = ℤ/6ℤ`**:
Over the non-domain `K = ℤ/6ℤ`, taking the `K`-algebra `R = (ℤ/2ℤ)[X] × (ℤ/3ℤ)[X]`
(via CRT `ℤ/6ℤ → ℤ/2ℤ × ℤ/3ℤ`), the element `x ∈ R(I) = NRefined R 1` with partial sums
`Φ(x)(0) = (X, 0)` and `Φ(x)(1) = (0, X)` satisfies:
1. Both `Φ(x)(0)` and `Φ(x)(1)` ARE algebraic over `ℤ/6ℤ` (killed by `2X ≠ 0` and `3X ≠ 0`).
2. Yet `x` is **NOT** algebraic over `ℤ/6ℤ` (no nonzero `f ∈ (ℤ/6ℤ)[X]` annihilates `x`)!
This proves the integral-domain hypothesis in `nRefined_isAlgebraic_iff` is sharp. -/
theorem nRefined_isAlgebraic_counterexample_zmod6 :
    let x : NRefined ((ZMod 2)[X] × (ZMod 3)[X]) 1 :=
      NRefined.nRefinedEquiv.symm (fun r => if r.val = 0 then (X, 0) else (0, X))
    (∀ r : Fin 2, IsAlgebraic (ZMod 6) (NRefined.nRefinedEquiv x r)) ∧
    ¬ IsAlgebraic (ZMod 6) x := by
  intro x
  have hpow1 : ∀ k : ℕ, (((X, (0 : (ZMod 3)[X])) : (ZMod 2)[X] × (ZMod 3)[X]) ^ k).1 = X ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Prod.fst_mul, ih]
  have hpow2 : ∀ k : ℕ, ((((0 : (ZMod 2)[X]), X) : (ZMod 2)[X] × (ZMod 3)[X]) ^ k).2 = X ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Prod.snd_mul, ih]
  have heval_fst : ∀ (f : (ZMod 6)[X]),
      (Polynomial.aeval ((X, (0 : (ZMod 3)[X])) : (ZMod 2)[X] × (ZMod 3)[X]) f).1 =
        f.map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, Prod.fst_add, ihp, ihq, Polynomial.map_add]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial]
      change (z6PolyProdHom c * ((X, (0 : (ZMod 3)[X])) : (ZMod 2)[X] × (ZMod 3)[X]) ^ k).1 = _
      rw [Prod.fst_mul, hpow1]
      simp only [z6PolyProdHom, RingHom.prod_apply, RingHom.comp_apply,
        Polynomial.C_mul_X_pow_eq_monomial]
  have heval_snd : ∀ (f : (ZMod 6)[X]),
      (Polynomial.aeval (((0 : (ZMod 2)[X]), X) : (ZMod 2)[X] × (ZMod 3)[X]) f).2 =
        f.map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, Prod.snd_add, ihp, ihq, Polynomial.map_add]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial]
      change (z6PolyProdHom c * (((0 : (ZMod 2)[X]), X) : (ZMod 2)[X] × (ZMod 3)[X]) ^ k).2 = _
      rw [Prod.snd_mul, hpow2]
      simp only [z6PolyProdHom, RingHom.prod_apply, RingHom.comp_apply,
        Polynomial.C_mul_X_pow_eq_monomial]
  constructor
  · intro r
    fin_cases r
    · -- `r = 0`: `(X, 0)` is annihilated by `2 * X ≠ 0` in `(ZMod 6)[X]`
      refine ⟨C (2 : ZMod 6) * X, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun P => P.coeff 1) h0
        simp only [Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h1
        exact absurd h1 (by decide)
      · simp only [x, RingEquiv.apply_symm_apply, ↓reduceIte, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X]
        apply Prod.ext
        · change (z6PolyProdHom 2).1 * X = 0
          have h2 : ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2) 2 = 0 := by decide
          simp [z6PolyProdHom, h2]
        · change (z6PolyProdHom 2).2 * 0 = 0
          simp
    · -- `r = 1`: `(0, X)` is annihilated by `3 * X ≠ 0` in `(ZMod 6)[X]`
      refine ⟨C (3 : ZMod 6) * X, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun P => P.coeff 1) h0
        simp only [Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h1
        exact absurd h1 (by decide)
      · simp only [x, RingEquiv.apply_symm_apply, Nat.one_ne_zero, ↓reduceIte, map_mul,
          Polynomial.aeval_C, Polynomial.aeval_X]
        apply Prod.ext
        · change (z6PolyProdHom 3).1 * 0 = 0
          simp
        · change (z6PolyProdHom 3).2 * X = 0
          have h3 : ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3) 3 = 0 := by decide
          simp [z6PolyProdHom, h3]
  · rintro ⟨f, hf_ne, hf_eval⟩
    rw [nRefined_aeval_eq_zero_iff] at hf_eval
    have h0 := hf_eval ⟨0, by omega⟩
    have h1 := hf_eval ⟨1, by omega⟩
    simp only [x, RingEquiv.apply_symm_apply, ↓reduceIte, Nat.one_ne_zero] at h0 h1
    have hf2 : f.map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) = 0 := by
      rw [← heval_fst f, h0]; rfl
    have hf3 : f.map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) = 0 := by
      rw [← heval_snd f, h1]; rfl
    apply hf_ne
    apply Polynomial.ext
    intro k
    have hc2 := congrArg (fun P => P.coeff k) hf2
    have hc3 := congrArg (fun P => P.coeff k) hf3
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc2 hc3
    have h6 : ∀ c : ZMod 6,
        ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2) c = 0 →
        ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3) c = 0 → c = 0 := by
      decide
    exact h6 (f.coeff k) hc2 hc3

end Z6Counterexample

end AlgebraicElements

end NeutrosophicAlgebraicStructures
