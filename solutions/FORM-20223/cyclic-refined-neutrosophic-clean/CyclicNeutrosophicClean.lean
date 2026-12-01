import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Universal Structure and Clean-Ring Dichotomy for n-Cyclic Refined Neutrosophic Rings (FORM-20223)

This file formalizes the n-cyclic refined neutrosophic ring `R_n(I)` of Abobala (2020) and
Basheer–Ahmad–Ali (JNFS 3(2), 2022, pp. 37–42) and proves:

1. **Universal Structure Theorem** (`cyclicNeutrosophicEquiv`):
   For every unital ring `R` and every `n ≥ 1`,
   `CyclicNeutrosophic R n ≃+* R × AddMonoidAlgebra R (ZMod n)` (`R_n(I) ≅ R × R[C_n]`).
2. **Structural Corollaries** for unit groups (Open Problems 6 & 16), idempotents and nilpotents
   (Open Problem 7).
3. **Complete Sharp Resolution of Open Problem 8 (Clean Rings)**:
   - Necessary condition (`isCleanRing_of_cyclicNeutrosophic`): if `R_n(I)` is clean then `R` is clean.
   - `n = 1` (`isCleanRing_cyclicNeutrosophic_one`): `R_1(I)` is clean iff `R` is clean (all rings `R`).
   - `n = 2` (`isCleanRing_cyclicNeutrosophic_two`): `R_2(I)` is clean iff `R` is clean (all commutative rings `R`).
   - `n = 3` arithmetic counterexample (`not_isCleanRing_z7_three`): `R = ℤ_(7)` is local (hence clean),
     yet `(ℤ_(7))_3(I)` is not clean.
   - All `n ≥ 3` (`exists_clean_commRing_not_clean_cyclicNeutrosophic`): for every `n ≥ 3`,
     the discrete valuation ring `R = ℚ[t]_(Φ_n(t))` is local (hence clean), yet `R_n(I)` is not clean.
4. **Open Problem 11 (Euler's Theorem)** (`euler_naive_counterexample`):
   In `(ℤ/5ℤ)_3(I)`, `x = 1 + I_1` is a unit with `x ^ φ(5) ≠ 1` and `x ^ 12 = 1`.
5. **Exact Worked Examples** from p. 38 of Basheer–Ahmad–Ali (2022) (Open Problems 1 and 3).
-/

namespace CyclicNeutrosophicClean

noncomputable section

open scoped BigOperators
open Polynomial

/-! ## Section 1: Definition of the n-Cyclic Refined Neutrosophic Ring `R_n(I)` -/

/-- An element `a_0 + ∑_{k=1}^n a_k I_k` of the `n`-cyclic refined neutrosophic ring `R_n(I)`,
with `scalar = a_0` and `indet k` indexing the `n` sub-indeterminacies by `ZMod n`
(where `0 : ZMod n` represents `I_n`, and `k` for `1 ≤ k < n` represents `I_k`, matching
the cyclic multiplication law `I_i * I_j = I_{(i + j) mod n}` of Abobala 2020 and
Basheer–Ahmad–Ali 2022). -/
@[ext]
structure CyclicNeutrosophic (R : Type*) (n : ℕ) where
  scalar : R
  indet : ZMod n → R

namespace CyclicNeutrosophic

variable {R : Type*} {n : ℕ}

section RingOps

variable [Ring R] [NeZero n]

instance : Zero (CyclicNeutrosophic R n) := ⟨⟨0, fun _ => 0⟩⟩
instance : One (CyclicNeutrosophic R n) := ⟨⟨1, fun _ => 0⟩⟩
instance : Add (CyclicNeutrosophic R n) :=
  ⟨fun x y => ⟨x.scalar + y.scalar, fun k => x.indet k + y.indet k⟩⟩
instance : Neg (CyclicNeutrosophic R n) :=
  ⟨fun x => ⟨-x.scalar, fun k => -x.indet k⟩⟩
instance : Sub (CyclicNeutrosophic R n) :=
  ⟨fun x y => ⟨x.scalar - y.scalar, fun k => x.indet k - y.indet k⟩⟩
instance : Mul (CyclicNeutrosophic R n) :=
  ⟨fun x y =>
    ⟨x.scalar * y.scalar,
      fun k => x.scalar * y.indet k + x.indet k * y.scalar +
        ∑ i : ZMod n, x.indet i * y.indet (k - i)⟩⟩

/-- Canonical generator `I_k` (for `k : ZMod n`, with `I_0` representing `I_n`). -/
def gen (k : ZMod n) : CyclicNeutrosophic R n :=
  ⟨0, fun j => if j = k then 1 else 0⟩

/-- Auxiliary map to `R × AddMonoidAlgebra R (ZMod n)` used both to transport ring axioms
cleanly and as the underlying function of the Universal Structure Theorem. -/
def toProd (x : CyclicNeutrosophic R n) : R × AddMonoidAlgebra R (ZMod n) :=
  (x.scalar, AddMonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm (fun k => (if k = 0 then x.scalar else 0) + x.indet k)))

/-- Inverse of `toProd`. -/
def ofProd (p : R × AddMonoidAlgebra R (ZMod n)) : CyclicNeutrosophic R n :=
  ⟨p.1, fun k => p.2.coeff k - (if k = 0 then p.1 else 0)⟩

lemma left_inv_toProd (x : CyclicNeutrosophic R n) : ofProd (toProd x) = x := by
  ext k
  · rfl
  · simp [ofProd, toProd]

lemma right_inv_toProd (p : R × AddMonoidAlgebra R (ZMod n)) : toProd (ofProd p) = p := by
  rcases p with ⟨r, f⟩
  apply Prod.ext
  · rfl
  · ext k
    simp [toProd, ofProd]

lemma toProd_injective : Function.Injective (toProd (R := R) (n := n)) :=
  Function.LeftInverse.injective left_inv_toProd

lemma toProd_zero : toProd (0 : CyclicNeutrosophic R n) = 0 := by
  apply Prod.ext
  · rfl
  · ext k
    change (if k = 0 then (0 : R) else 0) + 0 = (0 : AddMonoidAlgebra R (ZMod n)).coeff k
    simp

lemma toProd_one : toProd (1 : CyclicNeutrosophic R n) = 1 := by
  apply Prod.ext
  · rfl
  · ext k
    change (if k = 0 then (1 : R) else 0) + 0 = (1 : AddMonoidAlgebra R (ZMod n)).coeff k
    rw [add_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    by_cases hk : k = 0 <;> simp [hk]

lemma toProd_add (x y : CyclicNeutrosophic R n) :
    toProd (x + y) = toProd x + toProd y := by
  apply Prod.ext
  · rfl
  · ext k
    change (if k = 0 then x.scalar + y.scalar else 0) + (x.indet k + y.indet k) =
      ((if k = 0 then x.scalar else 0) + x.indet k) +
      ((if k = 0 then y.scalar else 0) + y.indet k)
    split_ifs <;> abel

lemma toProd_neg (x : CyclicNeutrosophic R n) :
    toProd (-x) = -toProd x := by
  apply Prod.ext
  · rfl
  · ext k
    change (if k = 0 then -x.scalar else 0) + -x.indet k =
      -((if k = 0 then x.scalar else 0) + x.indet k)
    split_ifs <;> abel

lemma toProd_sub (x y : CyclicNeutrosophic R n) :
    toProd (x - y) = toProd x - toProd y := by
  apply Prod.ext
  · rfl
  · ext k
    change (if k = 0 then x.scalar - y.scalar else 0) + (x.indet k - y.indet k) =
      ((if k = 0 then x.scalar else 0) + x.indet k) -
      ((if k = 0 then y.scalar else 0) + y.indet k)
    split_ifs <;> abel

private lemma coeff_mul_zmod (f g : AddMonoidAlgebra R (ZMod n)) (k : ZMod n) :
    (f * g).coeff k = ∑ i : ZMod n, f.coeff i * g.coeff (k - i) := by
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [Finset.sum_eq_single (k - i)]
  · simp
  · intro j _ hj
    have : i + j ≠ k := by
      intro h
      apply hj
      exact eq_sub_of_add_eq' h
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma toProd_mul (x y : CyclicNeutrosophic R n) :
    toProd (x * y) = toProd x * toProd y := by
  apply Prod.ext
  · rfl
  · ext k
    rw [Prod.snd_mul, coeff_mul_zmod]
    change (if k = 0 then x.scalar * y.scalar else 0) +
        (x.scalar * y.indet k + x.indet k * y.scalar +
          ∑ i : ZMod n, x.indet i * y.indet (k - i)) =
      ∑ i : ZMod n,
        ((if i = 0 then x.scalar else 0) + x.indet i) *
        ((if k - i = 0 then y.scalar else 0) + y.indet (k - i))
    have hexpand : ∀ i : ZMod n,
        ((if i = 0 then x.scalar else 0) + x.indet i) *
        ((if k - i = 0 then y.scalar else 0) + y.indet (k - i)) =
        (if i = 0 then x.scalar * (if k - i = 0 then y.scalar else 0) else 0) +
        (if i = 0 then x.scalar * y.indet (k - i) else 0) +
        (if k - i = 0 then x.indet i * y.scalar else 0) +
        x.indet i * y.indet (k - i) := by
      intro i
      split_ifs <;> simp only [zero_add, add_zero, mul_zero, mul_add, add_mul]
      abel
    simp_rw [hexpand, Finset.sum_add_distrib]
    have s1 : (∑ i : ZMod n, if i = 0 then x.scalar * (if k - i = 0 then y.scalar else 0) else 0) =
        if k = 0 then x.scalar * y.scalar else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ 0]
      simp
    have s2 : (∑ i : ZMod n, if i = 0 then x.scalar * y.indet (k - i) else 0) =
        x.scalar * y.indet k := by
      rw [Finset.sum_ite_eq' Finset.univ 0]
      simp
    have s3 : (∑ i : ZMod n, if k - i = 0 then x.indet i * y.scalar else 0) =
        x.indet k * y.scalar := by
      have hiff : ∀ i : ZMod n, (k - i = 0) ↔ (i = k) := fun i => by
        rw [sub_eq_zero, eq_comm]
      simp_rw [hiff]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp
    rw [s1, s2, s3]
    abel

/-- Explicit ring structure on `CyclicNeutrosophic R n` (for any unital ring `R` and `n ≥ 1`). -/
instance instRing : Ring (CyclicNeutrosophic R n) where
  add_assoc a b c := toProd_injective (by simp [toProd_add, add_assoc])
  zero_add a := toProd_injective (by simp [toProd_add, toProd_zero])
  add_zero a := toProd_injective (by simp [toProd_add, toProd_zero])
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := toProd_injective (by simp [toProd_add, toProd_neg, toProd_zero])
  add_comm a b := toProd_injective (by simp [toProd_add, add_comm])
  mul_assoc a b c := toProd_injective (by simp [toProd_mul, mul_assoc])
  one_mul a := toProd_injective (by simp [toProd_mul, toProd_one])
  mul_one a := toProd_injective (by simp [toProd_mul, toProd_one])
  left_distrib a b c := toProd_injective (by simp [toProd_mul, toProd_add, left_distrib])
  right_distrib a b c := toProd_injective (by simp [toProd_mul, toProd_add, right_distrib])
  zero_mul a := toProd_injective (by simp [toProd_mul, toProd_zero])
  mul_zero a := toProd_injective (by simp [toProd_mul, toProd_zero])
  sub_eq_add_neg a b := toProd_injective (by simp [toProd_sub, toProd_add, toProd_neg, sub_eq_add_neg])

/-- Verify directly that the generators obey the cyclic law `I_i * I_j = I_{i + j}` in `ZMod n`. -/
theorem gen_mul (i j : ZMod n) :
    (gen i : CyclicNeutrosophic R n) * gen j = gen (i + j) := by
  ext k
  · change (0 : R) * 0 = 0; simp
  · change 0 * (if k = j then (1 : R) else 0) + (if k = i then (1 : R) else 0) * 0 +
      ∑ t : ZMod n, (if t = i then (1 : R) else 0) * (if k - t = j then (1 : R) else 0) =
      if k = i + j then (1 : R) else 0
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
      by_cases h : k = i + j
      · subst h; simp
      · have h' : k - i ≠ j := fun heq => h (eq_add_of_sub_eq' heq)
        simp [h, h']
    · intro t _ ht
      simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Theorem 1 (Universal Structure Theorem):**
For every unital ring `R` and every integer `n ≥ 1`, the `n`-cyclic refined neutrosophic ring
`R_n(I)` is canonically isomorphic as a ring to `R × R[C_n]`. -/
def equivProdGroupRing :
    CyclicNeutrosophic R n ≃+* R × AddMonoidAlgebra R (ZMod n) where
  toFun := toProd
  invFun := ofProd
  left_inv := left_inv_toProd
  right_inv := right_inv_toProd
  map_mul' := toProd_mul
  map_add' := toProd_add

/-- **Open Problems 6 & 16 (Unit Group Classification):**
`(R_n(I))ˣ ≃* Rˣ × (R[C_n])ˣ` for every unital ring `R` and `n ≥ 1`. -/
def unitsEquiv :
    (CyclicNeutrosophic R n)ˣ ≃* Rˣ × (AddMonoidAlgebra R (ZMod n))ˣ :=
  (Units.mapEquiv equivProdGroupRing.toMulEquiv).trans MulEquiv.prodUnits

/-- **Open Problem 7 (Idempotents):**
An element `x ∈ R_n(I)` is idempotent iff both components of `Φ(x) ∈ R × R[C_n]` are idempotent. -/
theorem isIdempotentElem_iff (x : CyclicNeutrosophic R n) :
    IsIdempotentElem x ↔
      IsIdempotentElem (equivProdGroupRing x).1 ∧ IsIdempotentElem (equivProdGroupRing x).2 := by
  constructor
  · intro hx
    have h : IsIdempotentElem (equivProdGroupRing x) := by
      unfold IsIdempotentElem at hx ⊢
      rw [← map_mul, hx]
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h1, h2⟩
    apply equivProdGroupRing.injective
    rw [map_mul]
    exact Prod.ext h1 h2

/-- **Open Problem 7 (Nilpotents):**
An element `x ∈ R_n(I)` is nilpotent iff both components of `Φ(x) ∈ R × R[C_n]` are nilpotent. -/
theorem isNilpotent_iff (x : CyclicNeutrosophic R n) :
    IsNilpotent x ↔
      IsNilpotent (equivProdGroupRing x).1 ∧ IsNilpotent (equivProdGroupRing x).2 := by
  constructor
  · rintro ⟨k, hk⟩
    have h : (equivProdGroupRing x) ^ k = 0 := by
      rw [← map_pow, hk, map_zero]
    exact ⟨⟨k, congrArg Prod.fst h⟩, ⟨k, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    refine ⟨max k1 k2, ?_⟩
    apply equivProdGroupRing.injective
    rw [map_pow, map_zero]
    apply Prod.ext
    · change (equivProdGroupRing x).1 ^ max k1 k2 = 0
      rw [← Nat.add_sub_of_le (le_max_left k1 k2), pow_add, hk1, zero_mul]
    · change (equivProdGroupRing x).2 ^ max k1 k2 = 0
      rw [← Nat.add_sub_of_le (le_max_right k1 k2), pow_add, hk2, zero_mul]

end RingOps

instance instCommRing [CommRing R] [NeZero n] : CommRing (CyclicNeutrosophic R n) where
  mul_comm x y := by
    apply toProd_injective
    rw [toProd_mul, toProd_mul, mul_comm]

end CyclicNeutrosophic

/-! ## Section 2: Clean Rings and General Structural Lemmas -/

/-- An element `x` of a unital ring `R` is *clean* if `x = e + u` for some idempotent `e`
and unit `u` of `R`. -/
def IsCleanElement {R : Type*} [Ring R] (x : R) : Prop :=
  ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ x = e + u

/-- A unital ring `R` is *clean* (Nicholson 1977) if every element of `R` is clean. -/
def IsCleanRing (R : Type*) [Ring R] : Prop :=
  ∀ x : R, IsCleanElement x

/-- Every homomorphic image of a clean ring is clean. -/
theorem IsCleanRing.of_surjective {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (hR : IsCleanRing R) : IsCleanRing S := by
  intro y
  rcases hf y with ⟨x, rfl⟩
  rcases hR x with ⟨e, u, he, hu, hxeu⟩
  refine ⟨f e, f u, ?_, hu.map f, ?_⟩
  · unfold IsIdempotentElem at he ⊢
    rw [← map_mul, he]
  · rw [hxeu, map_add]

theorem isCleanRing_iff_of_ringEquiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) : IsCleanRing R ↔ IsCleanRing S :=
  ⟨IsCleanRing.of_surjective e.toRingHom e.surjective,
   IsCleanRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

theorem isCleanRing_prod_iff {R S : Type*} [Ring R] [Ring S] :
    IsCleanRing (R × S) ↔ IsCleanRing R ∧ IsCleanRing S := by
  constructor
  · intro h
    exact ⟨IsCleanRing.of_surjective (RingHom.fst R S) Prod.fst_surjective h,
           IsCleanRing.of_surjective (RingHom.snd R S) Prod.snd_surjective h⟩
  · rintro ⟨hR, hS⟩ ⟨x, y⟩
    rcases hR x with ⟨e1, u1, he1, hu1, hx⟩
    rcases hS y with ⟨e2, u2, he2, hu2, hy⟩
    refine ⟨(e1, e2), (u1, u2), ?_, ?_, ?_⟩
    · exact Prod.ext he1 he2
    · exact MulEquiv.prodUnits.symm (hu1.unit, hu2.unit) |>.isUnit
    · exact Prod.ext hx hy

/-- Every local ring is clean. -/
theorem IsCleanRing.of_isLocalRing (R : Type*) [Ring R] [IsLocalRing R] : IsCleanRing R := by
  intro x
  by_cases hx : IsUnit x
  · exact ⟨0, x, by simp [IsIdempotentElem], hx, by simp⟩
  · have h1x : IsUnit (1 - x) := by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with h | h
      · exact absurd h hx
      · exact h
    have hx1 : IsUnit (x - 1) := by
      have : x - 1 = -(1 - x) := by abel
      rw [this]
      exact h1x.neg
    exact ⟨1, x - 1, by simp [IsIdempotentElem], hx1, by abel⟩

/-- In an integral domain, the only idempotents are `0` and `1`; hence an element `y` with
neither `y` nor `y - 1` a unit is not clean. -/
theorem not_isCleanElement_of_domain {S : Type*} [CommRing S] [IsDomain S] {y : S}
    (hy : ¬ IsUnit y) (hy1 : ¬ IsUnit (y - 1)) : ¬ IsCleanElement y := by
  rintro ⟨e, u, he, hu, hyeu⟩
  have h01 : e = 0 ∨ e = 1 := by
    have hmul : e * (e - 1) = 0 := by
      have : e * e = e := he
      linear_combination this
    rcases mul_eq_zero.mp hmul with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  rcases h01 with rfl | rfl
  · rw [zero_add] at hyeu
    exact hy (hyeu ▸ hu)
  · have : y - 1 = u := by rw [hyeu]; ring
    exact hy1 (this ▸ hu)

/-! ## Section 3: Open Problem 8 — Positive Results (`n = 1`, `n = 2`, and Necessity) -/

/-- **Open Problem 8 (Necessity for all `n ≥ 1`):**
If `R_n(I)` is clean, then `R` is clean. -/
theorem isCleanRing_of_cyclicNeutrosophic {R : Type*} [Ring R] (n : ℕ) [NeZero n]
    (h : IsCleanRing (CyclicNeutrosophic R n)) : IsCleanRing R := by
  rw [isCleanRing_iff_of_ringEquiv (CyclicNeutrosophic.equivProdGroupRing (R := R) (n := n)),
      isCleanRing_prod_iff] at h
  exact h.1

/-- **Open Problem 8 (`n = 1`):**
For every unital ring `R`, `R_1(I)` is clean if and only if `R` is clean. -/
theorem isCleanRing_cyclicNeutrosophic_one (R : Type*) [Ring R] :
    IsCleanRing (CyclicNeutrosophic R 1) ↔ IsCleanRing R := by
  rw [isCleanRing_iff_of_ringEquiv (CyclicNeutrosophic.equivProdGroupRing (R := R) (n := 1)),
      isCleanRing_prod_iff]
  rw [isCleanRing_iff_of_ringEquiv (AddMonoidAlgebra.uniqueRingEquiv (R := R) (M := ZMod 1))]
  tauto

/-- **Key Algebraic Lemma for `n = 2`:**
For EVERY commutative clean ring `R`, the cyclic group ring `R[C_2]` is clean.
(Purely constructive 6-line Peirce-decomposition proof requiring no topology and no Axiom of Choice.) -/
theorem isCleanRing_groupRing_zmod2 {R : Type*} [CommRing R] (hR : IsCleanRing R) :
    IsCleanRing (AddMonoidAlgebra R (ZMod 2)) := by
  intro x
  set a : R := x.coeff 0
  set b : R := x.coeff 1
  -- Step 1: Write a + b = e₁ + u₁ cleanly in R.
  rcases hR (a + b) with ⟨e1, u1, he1, hu1, hab⟩
  set v : R := (a - b) - e1
  -- Observe 2b + v = u₁ ∈ Rˣ.
  have h2bv : 2 * b + v = u1 := by
    have : 2 * b + ((a - b) - e1) = (a + b) - e1 := by ring
    rw [this, hab]; ring
  -- Step 2: Set r = 2b * u₁⁻¹ and t = v * u₁⁻¹, so r + t = 1.
  let u1Inv : R := ↑(hu1.unit⁻¹)
  have hu1_mul : u1 * u1Inv = 1 := hu1.unit.mul_inv
  set r : R := 2 * b * u1Inv
  set t : R := v * u1Inv
  have hrt : r + t = 1 := by
    change 2 * b * u1Inv + v * u1Inv = 1
    rw [← add_mul, h2bv, hu1_mul]
  -- Step 3: Write r = e + w cleanly in R; let f = 1 - e.
  rcases hR r with ⟨e, w, he, hw, hr⟩
  let wInv : R := ↑(hw.unit⁻¹)
  have hw_mul : w * wInv = 1 := hw.unit.mul_inv
  set f : R := 1 - e
  have hf_idem : f * f = f := by
    have : e * e = e := he
    change (1 - e) * (1 - e) = 1 - e
    linear_combination this
  have hfe : f * e = 0 := by
    have : e * e = e := he
    change (1 - e) * e = 0
    linear_combination -this
  set s : R := f * wInv * b * u1Inv
  have h2s : 2 * s = f := by
    have hfr : f * r = f * w := by
      rw [hr, mul_add, hfe, zero_add]
    have h1 : f * w * wInv = f := by rw [mul_assoc, hw_mul, mul_one]
    have h2 : 2 * s = f * r * wInv := by
      change 2 * (f * wInv * b * u1Inv) = f * (2 * b * u1Inv) * wInv
      ring
    rw [h2, hfr, h1]
  have hfs : f * s = s := by
    change f * (f * wInv * b * u1Inv) = f * wInv * b * u1Inv
    calc f * (f * wInv * b * u1Inv) = (f * f) * wInv * b * u1Inv := by ring
      _ = f * wInv * b * u1Inv := by rw [hf_idem]
  have hev : (e * v) * (-e * wInv * u1Inv) = e := by
    have het : e * t = -(e * w) := by
      have : e * (r + t) = e * 1 := by rw [hrt]
      rw [mul_add, mul_one, hr, mul_add, show e * e = e from he] at this
      linear_combination this
    have h1 : e * v * u1Inv = -(e * w) := by
      have : e * (v * u1Inv) = -(e * w) := het
      linear_combination this
    calc (e * v) * (-e * wInv * u1Inv)
        = -(e * (e * v * u1Inv)) * wInv := by ring
      _ = -(e * -(e * w)) * wInv := by rw [h1]
      _ = (e * e) * (w * wInv) := by ring
      _ = e * 1 := by rw [show e * e = e from he, hw_mul]
      _ = e := mul_one e
  -- Step 4: Write (a - b) = e₂ + u₂ cleanly in R.
  rcases hR (a - b) with ⟨e2, u2, he2, hu2, hamb⟩
  let u2Inv : R := ↑(hu2.unit⁻¹)
  have hu2_mul : u2 * u2Inv = 1 := hu2.unit.mul_inv
  set E0 : R := e * e1 + s * (e1 + e2)
  set E1 : R := s * (e1 - e2)
  let E : AddMonoidAlgebra R (ZMod 2) :=
    AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun k => if k = 0 then E0 else E1))
  have mul_zmod2 : ∀ (p q : AddMonoidAlgebra R (ZMod 2)),
      (p * q).coeff 0 = p.coeff 0 * q.coeff 0 + p.coeff 1 * q.coeff 1 ∧
      (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
    intro p q
    have hmul : ∀ k : ZMod 2, (p * q).coeff k = ∑ i : ZMod 2, p.coeff i * q.coeff (k - i) := by
      intro k
      rw [AddMonoidAlgebra.coeff_mul]
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rw [Finset.sum_eq_single (k - i)]
      · simp
      · intro j _ hj
        have : i + j ≠ k := fun h => hj (eq_sub_of_add_eq' h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    constructor
    · rw [hmul 0, huniv2, Finset.sum_pair (by decide)]
      have h01 : (0 : ZMod 2) - 1 = 1 := by decide
      simp [h01]
    · rw [hmul 1, huniv2, Finset.sum_pair (by decide)]
      have h10 : (1 : ZMod 2) - 0 = 1 := by decide
      simp [h10]
  have hE0 : E.coeff 0 = E0 := by simp [E]
  have hE1 : E.coeff 1 = E1 := by simp [E]
  have hE_idem : IsIdempotentElem E := by
    unfold IsIdempotentElem
    ext k
    have hm := mul_zmod2 E E
    have hse : s * e = 0 := by
      calc s * e = (f * s) * e := by rw [hfs]
        _ = s * (f * e) := by ring
        _ = 0 := by rw [hfe, mul_zero]
    have h2ss : 2 * (s * s) = s := by
      calc 2 * (s * s) = (2 * s) * s := by ring
        _ = f * s := by rw [h2s]
        _ = s := hfs
    have he_sq : e * e = e := he
    have he1_sq : e1 * e1 = e1 := he1
    have he2_sq : e2 * e2 = e2 := he2
    fin_cases k
    · change (E * E).coeff 0 = E.coeff 0
      rw [hm.1, hE0, hE1]
      change (e * e1 + s * (e1 + e2)) * (e * e1 + s * (e1 + e2)) +
        (s * (e1 - e2)) * (s * (e1 - e2)) = e * e1 + s * (e1 + e2)
      linear_combination e1 * e1 * he_sq + e * he1_sq + (2 * e1 * (e1 + e2)) * hse +
        (e1 * e1 + e2 * e2) * h2ss + s * he1_sq + s * he2_sq
    · change (E * E).coeff 1 = E.coeff 1
      rw [hm.2, hE0, hE1]
      change (e * e1 + s * (e1 + e2)) * (s * (e1 - e2)) +
        (s * (e1 - e2)) * (e * e1 + s * (e1 + e2)) = s * (e1 - e2)
      linear_combination (2 * e1 * (e1 - e2)) * hse + (e1 * e1 - e2 * e2) * h2ss +
        s * he1_sq - s * he2_sq
  set U : AddMonoidAlgebra R (ZMod 2) := x - E
  have hU0 : U.coeff 0 = a - E0 := by simp [U, a, hE0]
  have hU1 : U.coeff 1 = b - E1 := by simp [U, b, hE1]
  have hU_plus : U.coeff 0 + U.coeff 1 = u1 := by
    rw [hU0, hU1]
    have hE_plus : E0 + E1 = e1 := by
      change (e * e1 + s * (e1 + e2)) + s * (e1 - e2) = e1
      have : e + f = 1 := by change e + (1 - e) = 1; ring
      linear_combination e1 * h2s + e1 * this
    linear_combination hab - hE_plus
  have hU_minus : U.coeff 0 - U.coeff 1 = e * v + f * u2 := by
    rw [hU0, hU1]
    have hE_minus : E0 - E1 = e * e1 + f * e2 := by
      change (e * e1 + s * (e1 + e2)) - s * (e1 - e2) = e * e1 + f * e2
      linear_combination e2 * h2s
    have hef1 : e + f = 1 := by change e + (1 - e) = 1; ring
    have hvdef : v = (a - b) - e1 := rfl
    linear_combination f * hamb + (a - b) * hef1 - e * hvdef - hE_minus
  set mInv : R := (-e * wInv * u1Inv) + f * u2Inv
  have hm_mul : (e * v + f * u2) * mInv = 1 := by
    have hef1 : e + f = 1 := by change e + (1 - e) = 1; ring
    calc (e * v + f * u2) * ((-e * wInv * u1Inv) + f * u2Inv)
        = (e * v) * (-e * wInv * u1Inv) + (f * e) * (v * u2Inv - u2 * wInv * u1Inv) +
          (f * f) * (u2 * u2Inv) := by ring
      _ = e + 0 * (v * u2Inv - u2 * wInv * u1Inv) + f * 1 := by
          rw [hev, hfe, hf_idem, hu2_mul]
      _ = e + f := by ring
      _ = 1 := hef1
  set dInv : R := u1Inv * mInv
  have hd_mul : (U.coeff 0 * U.coeff 0 - U.coeff 1 * U.coeff 1) * dInv = 1 := by
    calc (U.coeff 0 * U.coeff 0 - U.coeff 1 * U.coeff 1) * (u1Inv * mInv)
        = ((U.coeff 0 + U.coeff 1) * u1Inv) * ((U.coeff 0 - U.coeff 1) * mInv) := by ring
      _ = (u1 * u1Inv) * ((e * v + f * u2) * mInv) := by rw [hU_plus, hU_minus]
      _ = 1 * 1 := by rw [hu1_mul, hm_mul]
      _ = 1 := mul_one 1
  let V : AddMonoidAlgebra R (ZMod 2) :=
    AddMonoidAlgebra.ofCoeff
      (Finsupp.equivFunOnFinite.symm (fun k => if k = 0 then dInv * U.coeff 0 else -(dInv * U.coeff 1)))
  have hUV : U * V = 1 := by
    ext k
    have hm := mul_zmod2 U V
    have hV0 : V.coeff 0 = dInv * U.coeff 0 := by simp [V]
    have hV1 : V.coeff 1 = -(dInv * U.coeff 1) := by simp [V]
    fin_cases k
    · change (U * V).coeff 0 = (1 : AddMonoidAlgebra R (ZMod 2)).coeff 0
      rw [hm.1, hV0, hV1, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
      linear_combination hd_mul
    · change (U * V).coeff 1 = (1 : AddMonoidAlgebra R (ZMod 2)).coeff 1
      rw [hm.2, hV0, hV1, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (by decide)]
      ring
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨V, hUV⟩
  exact ⟨E, U, hE_idem, hU_unit, by change x = E + (x - E); abel⟩

/-- **Open Problem 8 (`n = 2`, Complete Characterization for Commutative Rings):**
For every commutative ring `R`, `R_2(I)` is clean if and only if `R` is clean. -/
theorem isCleanRing_cyclicNeutrosophic_two (R : Type*) [CommRing R] :
    IsCleanRing (CyclicNeutrosophic R 2) ↔ IsCleanRing R := by
  rw [isCleanRing_iff_of_ringEquiv (CyclicNeutrosophic.equivProdGroupRing (R := R) (n := 2)),
      isCleanRing_prod_iff]
  exact ⟨fun h => h.1, fun hR => ⟨hR, isCleanRing_groupRing_zmod2 hR⟩⟩

/-! ## Section 4: Open Problem 8 — Concrete Arithmetic Counterexample for `n = 3` (`R = ℤ_(7)`) -/

section CounterexampleZ7

/-- The Eisenstein-type quadratic extension `R[ω] = R[X]/(X^2 + X + 1)` represented directly as
`R × R` with multiplication `(a, b) * (c, d) = (a*c - b*d, a*d + b*c - b*d)`. -/
@[ext]
structure EisensteinExt (R : Type*) where
  re : R
  im : R

namespace EisensteinExt

variable {R : Type*} [CommRing R]

instance : Zero (EisensteinExt R) := ⟨⟨0, 0⟩⟩
instance : One (EisensteinExt R) := ⟨⟨1, 0⟩⟩
instance : Add (EisensteinExt R) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (EisensteinExt R) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (EisensteinExt R) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (EisensteinExt R) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] lemma zero_re : (0 : EisensteinExt R).re = 0 := rfl
@[simp] lemma zero_im : (0 : EisensteinExt R).im = 0 := rfl
@[simp] lemma one_re : (1 : EisensteinExt R).re = 1 := rfl
@[simp] lemma one_im : (1 : EisensteinExt R).im = 0 := rfl
@[simp] lemma add_re (x y : EisensteinExt R) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : EisensteinExt R) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : EisensteinExt R) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : EisensteinExt R) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : EisensteinExt R) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : EisensteinExt R) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : EisensteinExt R) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : EisensteinExt R) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

instance : CommRing (EisensteinExt R) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring

/-- Algebraic norm `N(a + b ω) = a^2 - a*b + b^2`. -/
def norm (x : EisensteinExt R) : R :=
  x.re * x.re - x.re * x.im + x.im * x.im

lemma norm_mul (x y : EisensteinExt R) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]
  ring

lemma norm_one : norm (1 : EisensteinExt R) = 1 := by
  simp [norm]

/-- If `x` is a unit in `EisensteinExt R`, its norm is a unit in `R`. -/
lemma isUnit_norm_of_isUnit {x : EisensteinExt R} (hx : IsUnit x) : IsUnit (norm x) := by
  rcases hx with ⟨u, rfl⟩
  exact isUnit_iff_exists_inv.mpr ⟨norm u.inv, by rw [← norm_mul, u.val_inv, norm_one]⟩

/-- Surjective ring homomorphism `R_3(I) →+* EisensteinExt R` sending
`a_0 + a_1 I_1 + a_2 I_2 + a_3 I_3 ↦ (a_0 + a_3 - a_2) + (a_1 - a_2) ω`. -/
def ofCyclic3 : CyclicNeutrosophic R 3 →+* EisensteinExt R where
  toFun x := ⟨x.scalar + x.indet 0 - x.indet 2, x.indet 1 - x.indet 2⟩
  map_one' := by
    ext
    · change (1 : R) + 0 - 0 = 1; ring
    · change (0 : R) - 0 = 0; ring
  map_zero' := by
    ext
    · change (0 : R) + 0 - 0 = 0; ring
    · change (0 : R) - 0 = 0; ring
  map_add' x y := by
    ext
    · change (x.scalar + y.scalar) + (x.indet 0 + y.indet 0) - (x.indet 2 + y.indet 2) =
        (x.scalar + x.indet 0 - x.indet 2) + (y.scalar + y.indet 0 - y.indet 2); ring
    · change (x.indet 1 + y.indet 1) - (x.indet 2 + y.indet 2) =
        (x.indet 1 - x.indet 2) + (y.indet 1 - y.indet 2); ring
  map_mul' x y := by
    have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have hsum : ∀ (k : ZMod 3),
        (∑ i : ZMod 3, x.indet i * y.indet (k - i)) =
          x.indet 0 * y.indet (k - 0) + x.indet 1 * y.indet (k - 1) +
          x.indet 2 * y.indet (k - 2) := by
      intro k
      rw [huniv3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      ring
    have h00 : (0 : ZMod 3) - 0 = 0 := by decide
    have h01 : (0 : ZMod 3) - 1 = 2 := by decide
    have h02 : (0 : ZMod 3) - 2 = 1 := by decide
    have h10 : (1 : ZMod 3) - 0 = 1 := by decide
    have h11 : (1 : ZMod 3) - 1 = 0 := by decide
    have h12 : (1 : ZMod 3) - 2 = 2 := by decide
    have h20 : (2 : ZMod 3) - 0 = 2 := by decide
    have h21 : (2 : ZMod 3) - 1 = 1 := by decide
    have h22 : (2 : ZMod 3) - 2 = 0 := by decide
    ext
    · change x.scalar * y.scalar +
        (x.scalar * y.indet 0 + x.indet 0 * y.scalar +
          ∑ i : ZMod 3, x.indet i * y.indet (0 - i)) -
        (x.scalar * y.indet 2 + x.indet 2 * y.scalar +
          ∑ i : ZMod 3, x.indet i * y.indet (2 - i)) =
        (x.scalar + x.indet 0 - x.indet 2) * (y.scalar + y.indet 0 - y.indet 2) -
        (x.indet 1 - x.indet 2) * (y.indet 1 - y.indet 2)
      rw [hsum 0, hsum 2, h00, h01, h02, h20, h21, h22]
      ring
    · change (x.scalar * y.indet 1 + x.indet 1 * y.scalar +
          ∑ i : ZMod 3, x.indet i * y.indet (1 - i)) -
        (x.scalar * y.indet 2 + x.indet 2 * y.scalar +
          ∑ i : ZMod 3, x.indet i * y.indet (2 - i)) =
        (x.scalar + x.indet 0 - x.indet 2) * (y.indet 1 - y.indet 2) +
        (x.indet 1 - x.indet 2) * (y.scalar + y.indet 0 - y.indet 2) -
        (x.indet 1 - x.indet 2) * (y.indet 1 - y.indet 2)
      rw [hsum 1, hsum 2, h10, h11, h12, h20, h21, h22]
      ring

lemma ofCyclic3_surjective : Function.Surjective (@ofCyclic3 R _) := by
  rintro ⟨u, v⟩
  refine ⟨⟨0, fun k => if k = 0 then u else if k = 1 then v else 0⟩, ?_⟩
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  ext
  · change 0 + u - 0 = u; ring
  · change (if (1 : ZMod 3) = 0 then u else if (1 : ZMod 3) = 1 then v else 0) -
      (if (2 : ZMod 3) = 0 then u else if (2 : ZMod 3) = 1 then v else 0) = v
    simp [h10, h20, h21]

end EisensteinExt

local instance prime_span_seven : (Ideal.span {(7 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by decide))

/-- Localization of `ℤ` at the prime ideal `(7)`. -/
abbrev Z7 := Localization.AtPrime (Ideal.span {(7 : ℤ)})

/-- The ring `ℤ_(7)` embeds injectively into `ℚ`. -/
private def z7ToRat : Z7 →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(7 : ℤ)}).primeCompl)
    (g := Int.castRingHom ℚ)
    (fun ⟨m, hm⟩ => by
      have hm0 : m ≠ 0 := fun h0 => hm (by simp [h0])
      exact isUnit_iff_ne_zero.mpr (by change (m : ℚ) ≠ 0; exact Int.cast_ne_zero.mpr hm0))

private lemma z7ToRat_injective : Function.Injective z7ToRat := by
  intro x y hxy
  rcases IsLocalization.mk'_surjective (Ideal.span {(7 : ℤ)}).primeCompl x with ⟨⟨a, s⟩, rfl⟩
  rcases IsLocalization.mk'_surjective (Ideal.span {(7 : ℤ)}).primeCompl y with ⟨⟨b, t⟩, rfl⟩
  have hl : ∀ m : ℤ, z7ToRat (algebraMap ℤ Z7 m) = (m : ℚ) := fun m => by
    change IsLocalization.lift _ (algebraMap ℤ Z7 m) = (m : ℚ)
    rw [IsLocalization.lift_eq]; rfl
  have h1 : z7ToRat (IsLocalization.mk' Z7 a s) * (s : ℚ) = (a : ℚ) := by
    have hspec := congrArg z7ToRat (IsLocalization.mk'_spec' Z7 a s)
    rw [map_mul, mul_comm, hl s, hl a] at hspec
    exact hspec
  have h2 : z7ToRat (IsLocalization.mk' Z7 b t) * (t : ℚ) = (b : ℚ) := by
    have hspec := congrArg z7ToRat (IsLocalization.mk'_spec' Z7 b t)
    rw [map_mul, mul_comm, hl t, hl b] at hspec
    exact hspec
  have hq : (t : ℚ) * (a : ℚ) = (s : ℚ) * (b : ℚ) := by
    rw [mul_comm (t : ℚ), mul_comm (s : ℚ), ← h1, ← h2, hxy]; ring
  have hint : (t : ℤ) * a = (s : ℤ) * b := by exact_mod_cast hq
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap ℤ Z7) hint

private lemma norm_eq_zero_iff_z7 (x : EisensteinExt Z7) :
    EisensteinExt.norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hq : z7ToRat (EisensteinExt.norm x) = 0 := by rw [h, map_zero]
    set a : ℚ := z7ToRat x.re
    set b : ℚ := z7ToRat x.im
    have hq' : a * a - a * b + b * b = 0 := by
      simpa [EisensteinExt.norm, a, b] using hq
    have hsq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linarith
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha : a = 0 := by nlinarith [sq_nonneg (2 * a - b), hb]
    ext
    · exact z7ToRat_injective (by simpa [a] using ha)
    · exact z7ToRat_injective (by simpa [b] using hb)
  · rintro rfl
    simp [EisensteinExt.norm]

instance instIsDomainEisensteinZ7 : IsDomain (EisensteinExt Z7) := by
  have : Nontrivial (EisensteinExt Z7) := ⟨⟨1, 0, fun h => by
    have h10 : (1 : Z7) = 0 := congrArg EisensteinExt.re h
    exact one_ne_zero (α := ℚ) (by simpa using congrArg z7ToRat h10)⟩⟩
  have : NoZeroDivisors (EisensteinExt Z7) := ⟨fun {x y} hxy => by
    have hn : EisensteinExt.norm x * EisensteinExt.norm y = 0 := by
      rw [← EisensteinExt.norm_mul, hxy, (norm_eq_zero_iff_z7 0).mpr rfl]
    rcases mul_eq_zero.mp hn with hx | hy
    · left; exact (norm_eq_zero_iff_z7 x).mp hx
    · right; exact (norm_eq_zero_iff_z7 y).mp hy⟩
  exact NoZeroDivisors.to_isDomain _

/-- **Open Problem 8 (Concrete Arithmetic Counterexample for `n = 3`):**
The localization `R = ℤ_(7)` is a commutative local ring (hence clean), yet the 3-cyclic
refined neutrosophic ring `R_3(I)` is **not** clean. -/
theorem not_isCleanRing_z7_three :
    IsCleanRing Z7 ∧ ¬ IsCleanRing (CyclicNeutrosophic Z7 3) := by
  refine ⟨IsCleanRing.of_isLocalRing Z7, fun hclean => ?_⟩
  have hE : IsCleanRing (EisensteinExt Z7) :=
    IsCleanRing.of_surjective EisensteinExt.ofCyclic3 EisensteinExt.ofCyclic3_surjective hclean
  have h5mem : (5 : ℤ) ∈ (Ideal.span {(7 : ℤ)}).primeCompl := by
    simp only [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
    omega
  have h5unit : IsUnit (5 : Z7) := by
    simpa using IsLocalization.map_units Z7 ⟨(5 : ℤ), h5mem⟩
  let inv5 : Z7 := ↑(h5unit.unit⁻¹)
  have h5inv : (5 : Z7) * inv5 = 1 := h5unit.unit.mul_inv
  have h7notunit : ¬ IsUnit (7 : Z7) := by
    intro h7u
    have h7mem : (7 : Z7) ∈ IsLocalRing.maximalIdeal Z7 := by
      have : (7 : ℤ) ∈ Ideal.span {(7 : ℤ)} := Ideal.subset_span rfl
      have hmap := Localization.AtPrime.map_eq_maximalIdeal (I := Ideal.span {(7 : ℤ)})
      rw [← hmap]
      simpa using Ideal.mem_map_of_mem (algebraMap ℤ Z7) this
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h7mem
    exact h7mem h7u
  let y : EisensteinExt Z7 := ⟨3 * inv5, inv5⟩
  have hny : EisensteinExt.norm y = 7 * (inv5 * inv5) := by
    change (3 * inv5) * (3 * inv5) - (3 * inv5) * inv5 + inv5 * inv5 = 7 * (inv5 * inv5)
    ring
  have hny1 : EisensteinExt.norm (y - 1) = 7 * (inv5 * inv5) := by
    have hre : (y - 1).re = -2 * inv5 := by
      change 3 * inv5 - 1 = -2 * inv5
      linear_combination h5inv
    have him : (y - 1).im = inv5 := by
      change inv5 - 0 = inv5; ring
    change (y - 1).re * (y - 1).re - (y - 1).re * (y - 1).im + (y - 1).im * (y - 1).im =
      7 * (inv5 * inv5)
    rw [hre, him]
    ring
  have h7inv_not_unit : ¬ IsUnit ((7 : Z7) * (inv5 * inv5)) := by
    intro hu
    exact h7notunit (isUnit_of_mul_isUnit_left hu)
  have hy_not_unit : ¬ IsUnit y := fun hu =>
    h7inv_not_unit (hny ▸ EisensteinExt.isUnit_norm_of_isUnit hu)
  have hy1_not_unit : ¬ IsUnit (y - 1) := fun hu =>
    h7inv_not_unit (hny1 ▸ EisensteinExt.isUnit_norm_of_isUnit hu)
  exact not_isCleanElement_of_domain hy_not_unit hy1_not_unit (hE y)

end CounterexampleZ7

/-! ## Section 5: Open Problem 8 — Universal Counterexample for EVERY `n ≥ 3` -/

section CounterexampleAllN

/-- For every `n ≥ 3`, the `n`-th cyclotomic polynomial `Φ_n ∈ ℚ[t]` does not divide `t^2 - 1`. -/
private lemma cyclotomic_not_dvd_X_sq_sub_one (n : ℕ) (hn : 3 ≤ n) :
    ¬ (Polynomial.cyclotomic n ℚ ∣ X ^ 2 - 1) := by
  intro hdvd
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by omega)
  have hfact : (X ^ 2 - 1 : ℚ[X]) = (X - 1) * (X + 1) := by ring
  rw [hfact] at hdvd
  have hdiv : Polynomial.cyclotomic n ℚ ∣ (X - 1 : ℚ[X]) ∨
      Polynomial.cyclotomic n ℚ ∣ (X + 1 : ℚ[X]) :=
    hirr.prime.dvd_or_dvd hdvd
  have hdeg : 2 ≤ (Polynomial.cyclotomic n ℚ).natDegree := by
    rw [Polynomial.natDegree_cyclotomic]
    have hphi : 2 ≤ Nat.totient n := by
      have h1 : 1 ∈ (Finset.range n).filter (Nat.Coprime n) := by
        simp; omega
      have h2 : n - 1 ∈ (Finset.range n).filter (Nat.Coprime n) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hsub : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hsub]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      have hne : (1 : ℕ) ≠ n - 1 := by omega
      have hcard : 2 ≤ ((Finset.range n).filter (Nat.Coprime n)).card := by
        have hsub : ({1, n - 1} : Finset ℕ) ⊆ (Finset.range n).filter (Nat.Coprime n) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        calc 2 = ({1, n - 1} : Finset ℕ).card := by rw [Finset.card_pair hne]
          _ ≤ ((Finset.range n).filter (Nat.Coprime n)).card := Finset.card_le_card hsub
      simpa [Nat.totient] using hcard
    exact hphi
  rcases hdiv with h1 | h2
  · have hle := Polynomial.natDegree_le_of_dvd h1 (Polynomial.X_sub_C_ne_zero 1)
    have hdeg1 : (X - 1 : ℚ[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℚ)
    omega
  · have hne : (X + 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      norm_num at this
    have hle := Polynomial.natDegree_le_of_dvd h2 hne
    have hdeg1 : (X + 1 : ℚ[X]).natDegree = 1 := by
      simp
    omega

/-- A constant-in-`t` polynomial `P.map C ∈ (ℚ[t])[X]` is irreducible whenever `P ∈ ℚ[X]` is
irreducible. -/
private lemma irreducible_map_C {P : ℚ[X]} (hP : Irreducible P) :
    Irreducible (P.map (Polynomial.C : ℚ →+* ℚ[X])) := by
  let embedT : ℚ[X] →+* (ℚ[X])[X] := Polynomial.mapRingHom Polynomial.C
  let sw : (ℚ[X])[X] →+* (ℚ[X])[X] := Polynomial.eval₂RingHom embedT (Polynomial.C Polynomial.X)
  have hsw_mono : ∀ (k j : ℕ) (c : ℚ),
      sw (Polynomial.monomial k (Polynomial.monomial j c)) =
        Polynomial.monomial j (Polynomial.monomial k c) := by
    intro k j c
    rw [show sw (Polynomial.monomial k (Polynomial.monomial j c)) =
        embedT (Polynomial.monomial j c) * (Polynomial.C Polynomial.X) ^ k by
      simp [sw, Polynomial.eval₂_monomial]]
    rw [show embedT (Polynomial.monomial j c) = Polynomial.monomial j (Polynomial.C c) by
      simp [embedT, Polynomial.map_monomial]]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow]
    ring
  have hsw_inv : ∀ q : (ℚ[X])[X], sw (sw q) = q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial k a =>
      induction a using Polynomial.induction_on' with
      | add a₁ a₂ ih₁ ih₂ =>
        rw [map_add (Polynomial.monomial k), map_add, map_add, ih₁, ih₂]
      | monomial j c =>
        rw [hsw_mono k j c, hsw_mono j k c]
  have hsw_C_all : ∀ Q : ℚ[X], sw (Q.map Polynomial.C) = Polynomial.C Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial k c =>
      rw [Polynomial.map_monomial, show Polynomial.C c = Polynomial.monomial 0 c by simp,
        hsw_mono k 0 c, Polynomial.monomial_zero_left]
  have hsw_C : sw (P.map Polynomial.C) = Polynomial.C P := hsw_C_all P
  let hsw_equiv : (ℚ[X])[X] ≃+* (ℚ[X])[X] :=
    { toFun := sw
      invFun := sw
      left_inv := hsw_inv
      right_inv := hsw_inv
      map_mul' := map_mul sw
      map_add' := map_add sw }
  -- Transfer irreducibility across `hsw_equiv` from `C P`!
  have hCP : Irreducible (Polynomial.C P) := by
    refine ⟨?_, ?_⟩
    · intro hu
      exact hP.not_isUnit (Polynomial.isUnit_C.mp hu)
    · intro a b hab
      have hne0 : (Polynomial.C P : (ℚ[X])[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hP.ne_zero
      have ha0 : a ≠ 0 := fun ha => hne0 (by rw [hab, ha, zero_mul])
      have hb0 : b ≠ 0 := fun hb => hne0 (by rw [hab, hb, mul_zero])
      have hdeg : a.natDegree + b.natDegree = 0 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, Polynomial.natDegree_C]
      have ha_deg : a.natDegree = 0 := by omega
      have hb_deg : b.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg,
          Polynomial.eq_C_of_natDegree_eq_zero hb_deg, ← map_mul] at hab
      have hPab : P = a.coeff 0 * b.coeff 0 := Polynomial.C_injective hab
      rcases hP.isUnit_or_isUnit hPab with hua | hub
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
        exact Polynomial.isUnit_C.mpr hua
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
        exact Polynomial.isUnit_C.mpr hub
  have hback : hsw_equiv.symm (Polynomial.C P) = P.map Polynomial.C := by
    show sw (Polynomial.C P) = P.map Polynomial.C
    rw [← hsw_C, hsw_inv]
  rw [← hback]
  exact hCP.map hsw_equiv.symm.toMulEquiv

/-- **Theorem 2 (Open Problem 8 — Universal Counterexample for ALL `n ≥ 3`):**
For EVERY integer `n ≥ 3`, there exists a commutative clean (in fact, local discrete valuation)
ring `R` such that the `n`-cyclic refined neutrosophic ring `R_n(I)` is **not** clean. -/
theorem exists_clean_commRing_not_clean_cyclicNeutrosophic (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∃ (R : Type) (_ : CommRing R), IsCleanRing R ∧ ¬ IsCleanRing (CyclicNeutrosophic R n) := by
  let P : ℚ[X] := Polynomial.cyclotomic n ℚ
  have hP_irred : Irreducible P := Polynomial.cyclotomic.irreducible_rat (by omega)
  have hP_monic : P.Monic := Polynomial.cyclotomic.monic n ℚ
  have hP_prime_ideal : (Ideal.span {P}).IsPrime :=
    (Ideal.span_singleton_prime hP_irred.ne_zero).mpr hP_irred.prime
  have : (Ideal.span {P}).IsPrime := hP_prime_ideal
  let R := Localization.AtPrime (Ideal.span {P})
  refine ⟨R, inferInstance, IsCleanRing.of_isLocalRing R, fun hclean => ?_⟩
  -- Let i : ℚ →+* R be the canonical map `ℚ → ℚ[t] → R`, and PR := P.map i ∈ R[X].
  let i : ℚ →+* R := (algebraMap ℚ[X] R).comp Polynomial.C
  let PR : R[X] := P.map i
  have hPR_monic : PR.Monic := hP_monic.map i
  -- Step 1: Build a surjective ring hom `CyclicNeutrosophic R n →+* AdjoinRoot PR`.
  let S := AdjoinRoot PR
  let xS : S := AdjoinRoot.root PR
  have hxS_pow : xS ^ n = 1 := by
    have hdvdQ : P ∣ X ^ n - 1 := Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ
    rcases hdvdQ with ⟨Q, hQ⟩
    have hPR_dvd : PR ∣ X ^ n - 1 := by
      refine ⟨Q.map i, ?_⟩
      have := congrArg (Polynomial.map i) hQ
      simpa [PR, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
        using this
    rcases hPR_dvd with ⟨QR, hQR⟩
    have h0 : Polynomial.aeval xS (X ^ n - 1 : R[X]) = 0 := by
      rw [hQR, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at h0
    exact sub_eq_zero.mp h0
  -- Homomorphism `R[C_n] →+* S` sending `k : ZMod n ↦ xS ^ k.val`.
  let gHom : Multiplicative (ZMod n) →* S :=
    { toFun := fun k => xS ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun a b => by
        change xS ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          xS ^ (Multiplicative.toAdd a).val * xS ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hmod : ∀ m : ℕ, xS ^ (m % n) = xS ^ m := by
          intro m
          conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hxS_pow, one_pow, one_mul]
        exact hmod _ }
  let grpToS : AddMonoidAlgebra R (ZMod n) →+* S :=
    (AddMonoidAlgebra.lift R S (ZMod n) gHom).toRingHom
  have hgrp_surj : Function.Surjective grpToS := by
    intro s
    induction s using AdjoinRoot.induction_on with
    | ih q =>
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨a₁, ha₁⟩
        rcases ih₂ with ⟨a₂, ha₂⟩
        exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, map_add]⟩
      | monomial k r =>
        refine ⟨AddMonoidAlgebra.single (k : ZMod n) r, ?_⟩
        change (AddMonoidAlgebra.lift R S (ZMod n) gHom) (AddMonoidAlgebra.single (k : ZMod n) r) =
          AdjoinRoot.mk PR (Polynomial.monomial k r)
        rw [AddMonoidAlgebra.lift_single]
        simp only [gHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Algebra.smul_def]
        rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X]
        congr 1
        have hmod : xS ^ (k : ZMod n).val = xS ^ k := by
          rw [ZMod.val_natCast]
          conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hxS_pow, one_pow, one_mul]
        exact hmod
  let fullHom : CyclicNeutrosophic R n →+* S :=
    grpToS.comp ((RingHom.snd R (AddMonoidAlgebra R (ZMod n))).comp
      CyclicNeutrosophic.equivProdGroupRing.toRingHom)
  have hfull_surj : Function.Surjective fullHom :=
    hgrp_surj.comp (Prod.snd_surjective.comp CyclicNeutrosophic.equivProdGroupRing.surjective)
  have hS_clean : IsCleanRing S := IsCleanRing.of_surjective fullHom hfull_surj hclean
  -- Step 2: Prove `S = AdjoinRoot PR` is an integral domain by embedding it into the field
  -- `AdjoinRoot (P.map j)` over `K := FractionRing ℚ[X]`.
  let K := FractionRing ℚ[X]
  let rToK : R →+* K :=
    IsLocalization.lift (M := (Ideal.span {P}).primeCompl)
      (g := algebraMap ℚ[X] K)
      (fun ⟨q, hq⟩ => by
        have hq0 : q ≠ 0 := fun h0 => hq (by simp [h0])
        exact IsLocalization.map_units K ⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩)
  have hrToK_inj : Function.Injective rToK := by
    intro a b hab
    rcases IsLocalization.mk'_surjective (Ideal.span {P}).primeCompl a with ⟨⟨p₁, s₁⟩, rfl⟩
    rcases IsLocalization.mk'_surjective (Ideal.span {P}).primeCompl b with ⟨⟨p₂, s₂⟩, rfl⟩
    have h1 : rToK (IsLocalization.mk' R p₁ s₁) * algebraMap ℚ[X] K s₁ = algebraMap ℚ[X] K p₁ := by
      have hspec := congrArg rToK (IsLocalization.mk'_spec' R p₁ s₁)
      rw [map_mul, mul_comm] at hspec
      simpa [rToK] using hspec
    have h2 : rToK (IsLocalization.mk' R p₂ s₂) * algebraMap ℚ[X] K s₂ = algebraMap ℚ[X] K p₂ := by
      have hspec := congrArg rToK (IsLocalization.mk'_spec' R p₂ s₂)
      rw [map_mul, mul_comm] at hspec
      simpa [rToK] using hspec
    have heqK : algebraMap ℚ[X] K ((s₂ : ℚ[X]) * p₁) = algebraMap ℚ[X] K ((s₁ : ℚ[X]) * p₂) := by
      rw [map_mul, map_mul, ← h1, ← h2, hab]
      ring
    have heqQ : (s₂ : ℚ[X]) * p₁ = (s₁ : ℚ[X]) * p₂ :=
      IsFractionRing.injective ℚ[X] K heqK
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap ℚ[X] R) heqQ
  let j : ℚ →+* K := rToK.comp i
  have hj_eq : j = (algebraMap ℚ[X] K).comp Polynomial.C := by
    ext q
    simp [j, i, rToK]
  let PK : K[X] := P.map j
  have hPK_irred : Irreducible PK := by
    have hprim : (P.map (Polynomial.C : ℚ →+* ℚ[X])).IsPrimitive :=
      (hP_monic.map Polynomial.C).isPrimitive
    have hirr0 : Irreducible (P.map (Polynomial.C : ℚ →+* ℚ[X])) := irreducible_map_C hP_irred
    have hirrK :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K) hprim).mp hirr0
    have hmap_eq : (P.map (Polynomial.C : ℚ →+* ℚ[X])).map (algebraMap ℚ[X] K) = PK := by
      rw [Polynomial.map_map, ← hj_eq]
    rwa [hmap_eq] at hirrK
  have : Fact (Irreducible PK) := ⟨hPK_irred⟩
  let SK := AdjoinRoot PK
  let sToSK : S →+* SK :=
    AdjoinRoot.lift ((AdjoinRoot.of PK).comp rToK) (AdjoinRoot.root PK) (by
      have hPR_map : PR.map rToK = PK := by
        simp [PR, PK, j, Polynomial.map_map]
      rw [← Polynomial.eval₂_map, hPR_map]
      exact AdjoinRoot.eval₂_root PK)
  have hsToSK_inj : Function.Injective sToSK := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using AdjoinRoot.induction_on with
    | ih q =>
      have hmod : AdjoinRoot.mk PR q = AdjoinRoot.mk PR (q %ₘ PR) := by
        rw [AdjoinRoot.mk_eq_mk]
        exact ⟨q /ₘ PR, by
          have hdiv := Polynomial.modByMonic_add_div q PR
          linear_combination -hdiv⟩
      rw [hmod] at hz ⊢
      set r := q %ₘ PR
      have hrmap : sToSK (AdjoinRoot.mk PR r) = AdjoinRoot.mk PK (r.map rToK) := by
        change AdjoinRoot.lift ((AdjoinRoot.of PK).comp rToK) (AdjoinRoot.root PK) _
          (AdjoinRoot.mk PR r) = AdjoinRoot.mk PK (r.map rToK)
        rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
        exact AdjoinRoot.aeval_eq (r.map rToK)
      rw [hrmap] at hz
      have hdvdK : PK ∣ r.map rToK := (AdjoinRoot.mk_eq_zero).mp hz
      have hr0 : r.map rToK = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvdK hne
        have hlt : r.natDegree < PR.natDegree := by
          have hPR_deg : 0 < PR.natDegree := by
            rw [hP_monic.natDegree_map i]
            rw [Polynomial.natDegree_cyclotomic]
            exact Nat.totient_pos.mpr (by omega)
          exact Polynomial.natDegree_modByMonic_lt q hPR_monic (by
            intro h1
            have : PR.natDegree = 0 := by rw [h1, Polynomial.natDegree_one]
            omega)
        have hdeg_r : (r.map rToK).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
        have hdeg_PK : PK.natDegree = PR.natDegree := by
          rw [hP_monic.natDegree_map j, hP_monic.natDegree_map i]
        omega
      have hr_zero : r = 0 := Polynomial.map_injective rToK hrToK_inj (by simpa using hr0)
      rw [hr_zero, map_zero]
  have : IsDomain S := Function.Injective.isDomain sToSK hsToSK_inj
  -- Step 3: Construct TWO distinct homomorphisms `φ₁, φ₂ : S →+* F` where `F = AdjoinRoot P`,
  -- sending `xS ↦ α` and `xS ↦ α⁻¹` respectively, where `α = AdjoinRoot.root P`.
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  let F := AdjoinRoot P
  let α : F := AdjoinRoot.root P
  have hα_root : Polynomial.IsRoot (P.map (algebraMap ℚ F)) α := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact AdjoinRoot.eval₂_root P
  have hα_prim : IsPrimitiveRoot α n :=
    (Polynomial.isRoot_cyclotomic_iff (R := F) (n := n) (μ := α)).mp (by
      simpa [P, Polynomial.map_cyclotomic] using hα_root)
  have hα_ne0 : α ≠ 0 := hα_prim.ne_zero (NeZero.ne n)
  have hαinv_prim : IsPrimitiveRoot α⁻¹ n := hα_prim.inv
  have hαinv_root : Polynomial.eval₂ (algebraMap ℚ F) α⁻¹ P = 0 := by
    have hr := (Polynomial.isRoot_cyclotomic_iff (R := F) (n := n) (μ := α⁻¹)).mpr hαinv_prim
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic n (algebraMap ℚ F),
      Polynomial.eval_map] at hr
    exact hr
  -- Reduction map `π : R →+* F` sending `q(t) ↦ AdjoinRoot.mk P q`.
  let π : R →+* F :=
    IsLocalization.lift (M := (Ideal.span {P}).primeCompl)
      (g := AdjoinRoot.mk P)
      (fun ⟨q, hq⟩ => by
        have hne : AdjoinRoot.mk P q ≠ 0 := by
          intro h0
          apply hq
          exact Ideal.mem_span_singleton.mpr (AdjoinRoot.mk_eq_zero.mp h0)
        exact isUnit_iff_ne_zero.mpr hne)
  have hπ_comp : π.comp i = algebraMap ℚ F := by
    ext q
    simp [π, i]
  let φ₁ : S →+* F :=
    AdjoinRoot.lift π α (by
      change Polynomial.eval₂ π α (P.map i) = 0
      rw [Polynomial.eval₂_map, hπ_comp]
      exact AdjoinRoot.eval₂_root P)
  let φ₂ : S →+* F :=
    AdjoinRoot.lift π α⁻¹ (by
      change Polynomial.eval₂ π α⁻¹ (P.map i) = 0
      rw [Polynomial.eval₂_map, hπ_comp]
      exact hαinv_root)
  -- Step 4: Construct the explicit non-clean element `y = (t^2 - 1)⁻¹ * (t * xS - 1) ∈ S`.
  have hX2_mem : (X ^ 2 - 1 : ℚ[X]) ∈ (Ideal.span {P}).primeCompl := by
    simp only [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
    exact cyclotomic_not_dvd_X_sq_sub_one n hn
  let tR : R := algebraMap ℚ[X] R Polynomial.X
  have hu_unit : IsUnit (tR ^ 2 - 1) := by
    have hmap := IsLocalization.map_units R ⟨(X ^ 2 - 1 : ℚ[X]), hX2_mem⟩
    simpa [tR] using hmap
  let uInv : R := ↑(hu_unit.unit⁻¹)
  have hu_mul : (tR ^ 2 - 1) * uInv = 1 := hu_unit.unit.mul_inv
  have hπ_tR : π tR = α := by
    simp [π, tR, α]
    rfl
  let y : S := AdjoinRoot.of PR uInv * (AdjoinRoot.of PR tR * xS - 1)
  have hφ₂_y : φ₂ y = 0 := by
    simp only [y, xS, map_mul, map_sub, map_one, φ₂]
    rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of, AdjoinRoot.lift_root, hπ_tR,
      mul_inv_cancel₀ hα_ne0, sub_self, mul_zero]
  have hφ₁_y1 : φ₁ (y - 1) = 0 := by
    simp only [y, xS, map_sub, map_mul, map_one, φ₁]
    rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of, AdjoinRoot.lift_root, hπ_tR]
    have hmul : (α ^ 2 - 1) * π uInv = 1 := by
      have := congrArg π hu_mul
      simpa [hπ_tR, map_mul, map_sub, map_pow, map_one] using this
    calc π uInv * (α * α - 1) - 1 = (α ^ 2 - 1) * π uInv - 1 := by ring
      _ = 1 - 1 := by rw [hmul]
      _ = 0 := sub_self 1
  have hy_not_unit : ¬ IsUnit y := fun hu => by
    have huF : IsUnit (φ₂ y) := hu.map φ₂
    rw [hφ₂_y] at huF
    exact not_isUnit_zero huF
  have hy1_not_unit : ¬ IsUnit (y - 1) := fun hu => by
    have huF : IsUnit (φ₁ (y - 1)) := hu.map φ₁
    rw [hφ₁_y1] at huF
    exact not_isUnit_zero huF
  exact not_isCleanElement_of_domain hy_not_unit hy1_not_unit (hS_clean y)

end CounterexampleAllN

/-! ## Section 6: Open Problem 11 (Euler's Theorem) & Paper Worked Examples (p. 38) -/

/-- Helper: explicit formula for multiplication in `R_3(I)` at index `k : ZMod 3`. -/
private lemma mul_indet_three {R : Type*} [Ring R] (x y : CyclicNeutrosophic R 3) (k : ZMod 3) :
    (x * y).indet k = x.scalar * y.indet k + x.indet k * y.scalar +
      (x.indet 0 * y.indet (k - 0) + (x.indet 1 * y.indet (k - 1) +
        x.indet 2 * y.indet (k - 2))) := by
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  change x.scalar * y.indet k + x.indet k * y.scalar +
    ∑ i : ZMod 3, x.indet i * y.indet (k - i) = _
  rw [huniv3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

/-- **Open Problem 11 (Euler's Theorem in `ℤ_n(I)`):**
In the finite quotient ring `(ℤ/5ℤ)_3(I)`, the element `x = 1 + I_1` is a unit,
yet `x ^ φ(5) = x ^ 4 ≠ 1`, while `x ^ 12 = 1` (the naive classical exponent `φ(m)` fails). -/
theorem euler_naive_counterexample :
    let x : CyclicNeutrosophic (ZMod 5) 3 := 1 + CyclicNeutrosophic.gen 1
    IsUnit x ∧ x ^ (Nat.totient 5) ≠ 1 ∧ x ^ 12 = 1 := by
  intro x
  let xInv : CyclicNeutrosophic (ZMod 5) 3 :=
    ⟨1, fun k => if k = 0 then 2 else if k = 1 then 2 else 3⟩
  have hmul : x * xInv = 1 := by
    ext k
    · change (1 + 0 : ZMod 5) * 1 = 1; decide
    · rw [mul_indet_three]
      fin_cases k <;> (simp only [x, xInv, CyclicNeutrosophic.gen]; decide)
  have hunit : IsUnit x := isUnit_iff_exists_inv.mpr ⟨xInv, hmul⟩
  have hx2 : x * x = ⟨1, fun k => if k = 0 then 0 else if k = 1 then 2 else 1⟩ := by
    ext k
    · change (1 + 0 : ZMod 5) * (1 + 0) = 1; decide
    · rw [mul_indet_three]
      fin_cases k <;> (simp only [x, CyclicNeutrosophic.gen]; decide)
  have hx4 : x ^ 4 = ⟨1, fun k => if k = 0 then 4 else if k = 1 then 0 else 1⟩ := by
    rw [show x ^ 4 = (x * x) * (x * x) by ring, hx2]
    ext k
    · change (1 : ZMod 5) * 1 = 1; decide
    · rw [mul_indet_three]
      fin_cases k <;> decide
  have hx8 : x ^ 8 = ⟨1, fun k => if k = 0 then 4 else if k = 1 then 1 else 0⟩ := by
    rw [show x ^ 8 = (x ^ 4) * (x ^ 4) by ring, hx4]
    ext k
    · change (1 : ZMod 5) * 1 = 1; decide
    · rw [mul_indet_three]
      fin_cases k <;> decide
  have hphi5 : Nat.totient 5 = 4 := by decide
  have hne4 : x ^ (Nat.totient 5) ≠ 1 := by
    rw [hphi5, hx4]
    intro h4
    have h0 := congrArg (fun z : CyclicNeutrosophic (ZMod 5) 3 => z.indet 0) h4
    change (4 : ZMod 5) = 0 at h0
    revert h0; decide
  have h12 : x ^ 12 = 1 := by
    rw [show x ^ 12 = (x ^ 8) * (x ^ 4) by ring, hx8, hx4]
    ext k
    · change (1 : ZMod 5) * 1 = 1; decide
    · rw [mul_indet_three]
      fin_cases k <;> decide
  exact ⟨hunit, hne4, h12⟩

/-- **Worked Example from Open Problem 1 (Basheer–Ahmad–Ali 2022, p. 38):**
In `ℚ_3(I)`, `(2 + I_1 - 3 I_2 + I_3)` is invertible with inverse
`1/2 + (3/14) I_1 + (5/14) I_2 - (1/14) I_3`, and the unique solution to
`(2 + I_1 - 3 I_2 + I_3) X + (I_1 - I_2 - I_3) = 0` is
`X = (1/7) I_1 + (4/7) I_2 + (2/7) I_3`. -/
theorem worked_example_1 :
    let A : CyclicNeutrosophic ℚ 3 := ⟨2, fun k => if k = 0 then 1 else if k = 1 then 1 else -3⟩
    let B : CyclicNeutrosophic ℚ 3 := ⟨0, fun k => if k = 0 then -1 else if k = 1 then 1 else -1⟩
    let Ainv : CyclicNeutrosophic ℚ 3 :=
      ⟨1/2, fun k => if k = 0 then -1/14 else if k = 1 then 3/14 else 5/14⟩
    let X : CyclicNeutrosophic ℚ 3 :=
      ⟨0, fun k => if k = 0 then 2/7 else if k = 1 then 1/7 else 4/7⟩
    A * Ainv = 1 ∧ A * X + B = 0 := by
  intro A B Ainv X
  have h01 : (0 : ZMod 3) - 1 = 2 := by decide
  have h02 : (0 : ZMod 3) - 2 = 1 := by decide
  have h10 : (1 : ZMod 3) - 0 = 1 := by decide
  have h12 : (1 : ZMod 3) - 2 = 2 := by decide
  have h20 : (2 : ZMod 3) - 0 = 2 := by decide
  have h21 : (2 : ZMod 3) - 1 = 1 := by decide
  constructor
  · ext k
    · change (2 : ℚ) * (1 / 2) = 1; norm_num
    · rw [mul_indet_three]
      fin_cases k
      · change 2 * (-1 / 14 : ℚ) + 1 * (1 / 2) +
          (1 * (-1 / 14) + (1 * (5 / 14) + (-3) * (3 / 14))) = 0; norm_num
      · change 2 * (3 / 14 : ℚ) + 1 * (1 / 2) +
          (1 * (3 / 14) + (1 * (-1 / 14) + (-3) * (5 / 14))) = 0; norm_num
      · change 2 * (5 / 14 : ℚ) + (-3) * (1 / 2) +
          (1 * (5 / 14) + (1 * (3 / 14) + (-3) * (-1 / 14))) = 0; norm_num
  · ext k
    · change (2 : ℚ) * 0 + 0 = 0; norm_num
    · change (A * X).indet k + B.indet k = 0
      rw [mul_indet_three]
      fin_cases k
      · change 2 * (2 / 7 : ℚ) + 1 * 0 +
          (1 * (2 / 7) + (1 * (4 / 7) + (-3) * (1 / 7))) + (-1) = 0; norm_num
      · change 2 * (1 / 7 : ℚ) + 1 * 0 +
          (1 * (1 / 7) + (1 * (2 / 7) + (-3) * (4 / 7))) + 1 = 0; norm_num
      · change 2 * (4 / 7 : ℚ) + (-3) * 0 +
          (1 * (4 / 7) + (1 * (1 / 7) + (-3) * (2 / 7))) + (-1) = 0; norm_num

end

end CyclicNeutrosophicClean
