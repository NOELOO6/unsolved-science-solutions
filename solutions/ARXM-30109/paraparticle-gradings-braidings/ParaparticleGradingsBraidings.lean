import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Classification of Gradings, Braidings, Universal R-Matrices, Bosonizations,
# and Graded Multinomial Theorems for Paraparticle Algebras (ARXM-30109)

Formally resolves Modules 1 (Section 3.2: Research Objectives 1, 2, 3) and
2 (Section 4.2: Anticommuting and Nilpotent Multinomial Theorems for the Braided Green Ansatz)
of K. Kanakoglou, *"Gradings, Braidings, Representations, Paraparticles: Some Open Problems"*
(arXiv:1210.2348v1; Symmetry 4(4) (2012), 564–588).
-/

namespace ParaparticleGradingsBraidings

open scoped BigOperators Function

lemma neg_one_smul_alg {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (x : A) :
    (-1 : k) • x = -x := by
  rw [Algebra.smul_def, map_neg, map_one, neg_one_mul]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : x.val < 2 := ZMod.val_lt x
  have h01 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h01 with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h1)

/-! ## Section 1: Signs, Bicharacters, and Skew-Symmetry -/

inductive Sign : Type
  | plus
  | minus
  deriving DecidableEq, Repr

namespace Sign

def toInt : Sign → ℤ
  | plus => 1
  | minus => -1

def flip : Sign → Sign
  | plus => minus
  | minus => plus

@[simp] lemma flip_flip (s : Sign) : s.flip.flip = s := by cases s <;> rfl
@[simp] lemma toInt_plus : toInt .plus = 1 := rfl
@[simp] lemma toInt_minus : toInt .minus = -1 := rfl
@[simp] lemma toInt_flip (s : Sign) : s.flip.toInt = -s.toInt := by cases s <;> rfl

/-- Coefficient `½(ε - η)²` (`2` if `ε ≠ η`, `0` if `ε = η`). -/
def sqDiffHalf (ε η : Sign) : ℤ := if ε = η then 0 else 2

lemma sqDiffHalf_spec (ε η : Sign) : 2 * sqDiffHalf ε η = (ε.toInt - η.toInt) ^ 2 := by
  cases ε <;> cases η <;> decide

/-- Coefficient `ε - η`. -/
def diff (ε η : Sign) : ℤ := ε.toInt - η.toInt

@[simp] lemma diff_self (ε : Sign) : diff ε ε = 0 := by cases ε <;> rfl
@[simp] lemma diff_plus_minus : diff .plus .minus = 2 := rfl
@[simp] lemma diff_minus_plus : diff .minus .plus = -2 := rfl
@[simp] lemma sqDiffHalf_self (ε : Sign) : sqDiffHalf ε ε = 0 := by cases ε <;> rfl
@[simp] lemma sqDiffHalf_plus_minus : sqDiffHalf .plus .minus = 2 := rfl
@[simp] lemma sqDiffHalf_minus_plus : sqDiffHalf .minus .plus = 2 := rfl

end Sign

/-- A bicharacter `θ : G × G → kˣ` on an additive abelian group `G`. -/
structure Bicharacter (G : Type*) [AddCommGroup G] (k : Type*) [CommRing k] where
  toFun : G → G → kˣ
  map_add_left' : ∀ g₁ g₂ h, toFun (g₁ + g₂) h = toFun g₁ h * toFun g₂ h
  map_add_right' : ∀ g h₁ h₂, toFun g (h₁ + h₂) = toFun g h₁ * toFun g h₂

namespace Bicharacter

variable {G : Type*} [AddCommGroup G] {k : Type*} [CommRing k]

instance : CoeFun (Bicharacter G k) (fun _ => G → G → kˣ) := ⟨Bicharacter.toFun⟩

@[ext]
lemma ext {θ₁ θ₂ : Bicharacter G k} (h : ∀ g h', θ₁ g h' = θ₂ g h') : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; congr; funext g h'; exact h g h'

@[simp] lemma map_add_left (θ : Bicharacter G k) (g₁ g₂ h : G) :
    θ (g₁ + g₂) h = θ g₁ h * θ g₂ h := θ.map_add_left' g₁ g₂ h

@[simp] lemma map_add_right (θ : Bicharacter G k) (g h₁ h₂ : G) :
    θ g (h₁ + h₂) = θ g h₁ * θ g h₂ := θ.map_add_right' g h₁ h₂

@[simp] lemma map_zero_left (θ : Bicharacter G k) (h : G) : θ 0 h = 1 := by
  have h1 : θ 0 h * θ 0 h = θ 0 h * 1 := by rw [← θ.map_add_left, zero_add, mul_one]
  exact mul_left_cancel h1

@[simp] lemma map_zero_right (θ : Bicharacter G k) (g : G) : θ g 0 = 1 := by
  have h1 : θ g 0 * θ g 0 = θ g 0 * 1 := by rw [← θ.map_add_right, zero_add, mul_one]
  exact mul_left_cancel h1

@[simp] lemma map_neg_left (θ : Bicharacter G k) (g h : G) : θ (-g) h = (θ g h)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← θ.map_add_left, neg_add_cancel, θ.map_zero_left]

@[simp] lemma map_neg_right (θ : Bicharacter G k) (g h : G) : θ g (-h) = (θ g h)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← θ.map_add_right, neg_add_cancel, θ.map_zero_right]

def val (θ : Bicharacter G k) (g h : G) : k := (θ g h : k)

@[simp] lemma val_zero_left (θ : Bicharacter G k) (h : G) : θ.val 0 h = 1 := by simp [val]
@[simp] lemma val_zero_right (θ : Bicharacter G k) (g : G) : θ.val g 0 = 1 := by simp [val]

@[simp] lemma val_add_left (θ : Bicharacter G k) (g₁ g₂ h : G) :
    θ.val (g₁ + g₂) h = θ.val g₁ h * θ.val g₂ h := by simp [val]

@[simp] lemma val_add_right (θ : Bicharacter G k) (g h₁ h₂ : G) :
    θ.val g (h₁ + h₂) = θ.val g h₁ * θ.val g h₂ := by simp [val]

@[simp] lemma val_mul_neg_left (θ : Bicharacter G k) (g h : G) :
    θ.val (-g) h * θ.val g h = 1 := by
  rw [← θ.val_add_left, neg_add_cancel, θ.val_zero_left]

@[simp] lemma val_mul_neg_right (θ : Bicharacter G k) (g h : G) :
    θ.val g (-h) * θ.val g h = 1 := by
  rw [← θ.val_add_right, neg_add_cancel, θ.val_zero_right]

@[simp] lemma val_mul_neg_left' (θ : Bicharacter G k) (g h : G) :
    θ.val g h * θ.val (-g) h = 1 := by rw [mul_comm, θ.val_mul_neg_left]

@[simp] lemma val_mul_neg_right' (θ : Bicharacter G k) (g h : G) :
    θ.val g h * θ.val g (-h) = 1 := by rw [mul_comm, θ.val_mul_neg_right]

lemma val_neg_left_of_neg_one (θ : Bicharacter G k) {g h : G} (hv : θ.val g h = -1) :
    θ.val (-g) h = -1 := by
  have hm := θ.val_mul_neg_left g h; rw [hv] at hm; linear_combination -hm

lemma val_neg_right_of_neg_one (θ : Bicharacter G k) {g h : G} (hv : θ.val g h = -1) :
    θ.val g (-h) = -1 := by
  have hm := θ.val_mul_neg_right g h; rw [hv] at hm; linear_combination -hm

lemma val_neg_left_of_one (θ : Bicharacter G k) {g h : G} (hv : θ.val g h = 1) :
    θ.val (-g) h = 1 := by
  have hm := θ.val_mul_neg_left g h; rw [hv, mul_one] at hm; exact hm

lemma val_neg_right_of_one (θ : Bicharacter G k) {g h : G} (hv : θ.val g h = 1) :
    θ.val g (-h) = 1 := by
  have hm := θ.val_mul_neg_right g h; rw [hv, mul_one] at hm; exact hm

def IsSkewSymmetric (θ : Bicharacter G k) : Prop :=
  ∀ g h : G, θ g h * θ h g = 1

def comap {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) (θ : Bicharacter G₂ k) : Bicharacter G₁ k where
  toFun g h := θ (φ g) (φ h)
  map_add_left' g₁ g₂ h := by rw [map_add, θ.map_add_left]
  map_add_right' g h₁ h₂ := by rw [map_add, θ.map_add_right]

def trivial (G : Type*) [AddCommGroup G] (k : Type*) [CommRing k] : Bicharacter G k where
  toFun _ _ := 1
  map_add_left' _ _ _ := by simp
  map_add_right' _ _ _ := by simp

end Bicharacter

/-! ## Section 2: Associative Identities, Table 1 Sign Audit, and the Six Paraparticle Algebras -/

def comm {R : Type*} [Ring R] (x y : R) : R := x * y - y * x
def anti {R : Type*} [Ring R] (x y : R) : R := x * y + y * x

theorem assoc_id_pbf_bbf {R : Type*} [Ring R] (b₁ b₂ f : R) :
    comm (anti b₁ b₂) f + comm (anti f b₁) b₂ + comm (anti f b₂) b₁ = 0 := by
  simp only [comm, anti]; noncomm_ring

theorem assoc_id_pbf_ffb {R : Type*} [Ring R] (b f₁ f₂ : R) :
    comm (comm f₁ f₂) b + (anti (anti b f₁) f₂ - anti (anti b f₂) f₁) = 0 := by
  simp only [comm, anti]; noncomm_ring

theorem assoc_id_pfb_bbf {R : Type*} [Ring R] (b₁ b₂ f : R) :
    comm (anti b₁ b₂) f + (anti (comm f b₁) b₂ + anti (comm f b₂) b₁) = 0 := by
  simp only [comm, anti]; noncomm_ring

theorem assoc_id_pfb_ffb {R : Type*} [Ring R] (b f₁ f₂ : R) :
    comm (comm f₁ f₂) b + (comm (comm b f₁) f₂ - comm (comm b f₂) f₁) = 0 := by
  simp only [comm]; noncomm_ring

theorem pbf_mixed_implies_vanishing {R : Type*} [Ring R] {I J : Type*} [DecidableEq I] [DecidableEq J]
    (b : I → Sign → R) (f : J → Sign → R)
    (h1 : ∀ k l m ξ η ε,
      comm (anti (f k ξ) (b l η)) (b m ε) =
        if l = m then ((Sign.diff ε η : ℤ) : R) * f k ξ else 0)
    (h2 : ∀ k l m ξ η ε,
      anti (anti (b k ξ) (f l η)) (f m ε) =
        if l = m then ((Sign.sqDiffHalf ε η : ℤ) : R) * b k ξ else 0) :
    (∀ i j k ξ η ε, comm (anti (b i ξ) (b j η)) (f k ε) = 0) ∧
    (∀ i j k ξ η ε, comm (comm (f i ξ) (f j η)) (b k ε) = 0) := by
  constructor
  · intro i j k ξ η ε
    have hid := assoc_id_pbf_bbf (b i ξ) (b j η) (f k ε)
    rw [h1 k i j ε ξ η, h1 k j i ε η ξ] at hid
    have hsum : (if i = j then ((Sign.diff η ξ : ℤ) : R) * f k ε else 0) +
        (if j = i then ((Sign.diff ξ η : ℤ) : R) * f k ε else 0) = 0 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Sign.diff]; push_cast; noncomm_ring
      · simp [hij, Ne.symm hij]
    rw [add_assoc, hsum, add_zero] at hid; exact hid
  · intro i j k ξ η ε
    have hid := assoc_id_pbf_ffb (b k ε) (f i ξ) (f j η)
    rw [h2 k i j ε ξ η, h2 k j i ε η ξ] at hid
    have hdiff : (if i = j then ((Sign.sqDiffHalf η ξ : ℤ) : R) * b k ε else 0) -
        (if j = i then ((Sign.sqDiffHalf ξ η : ℤ) : R) * b k ε else 0) = 0 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Sign.sqDiffHalf]
        by_cases hξη : η = ξ
        · subst hξη; simp
        · simp [hξη, Ne.symm hξη]
      · simp [hij, Ne.symm hij]
    rw [hdiff, add_zero] at hid; exact hid

theorem pfb_mixed_implies_vanishing {R : Type*} [Ring R] {I J : Type*} [DecidableEq I] [DecidableEq J]
    (b : I → Sign → R) (f : J → Sign → R)
    (h1 : ∀ k l m ξ η ε,
      anti (comm (f k ξ) (b l η)) (b m ε) =
        if l = m then ((Sign.diff ε η : ℤ) : R) * f k ξ else 0)
    (h2 : ∀ k l m ξ η ε,
      comm (comm (b k ξ) (f l η)) (f m ε) =
        if l = m then ((Sign.sqDiffHalf ε η : ℤ) : R) * b k ξ else 0) :
    (∀ i j k ξ η ε, comm (anti (b i ξ) (b j η)) (f k ε) = 0) ∧
    (∀ i j k ξ η ε, comm (comm (f i ξ) (f j η)) (b k ε) = 0) := by
  constructor
  · intro i j k ξ η ε
    have hid := assoc_id_pfb_bbf (b i ξ) (b j η) (f k ε)
    rw [h1 k i j ε ξ η, h1 k j i ε η ξ] at hid
    have hsum : (if i = j then ((Sign.diff η ξ : ℤ) : R) * f k ε else 0) +
        (if j = i then ((Sign.diff ξ η : ℤ) : R) * f k ε else 0) = 0 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Sign.diff]; push_cast; noncomm_ring
      · simp [hij, Ne.symm hij]
    rw [hsum, add_zero] at hid; exact hid
  · intro i j k ξ η ε
    have hid := assoc_id_pfb_ffb (b k ε) (f i ξ) (f j η)
    rw [h2 k i j ε ξ η, h2 k j i ε η ξ] at hid
    have hdiff : (if i = j then ((Sign.sqDiffHalf η ξ : ℤ) : R) * b k ε else 0) -
        (if j = i then ((Sign.sqDiffHalf ξ η : ℤ) : R) * b k ε else 0) = 0 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Sign.sqDiffHalf]
        by_cases hξη : η = ξ
        · subst hξη; simp
        · simp [hξη, Ne.symm hξη]
      · simp [hij, Ne.symm hij]
    rw [hdiff, add_zero] at hid; exact hid

theorem table1_pf_plus_typo_collapses {R : Type*} [Ring R] {J : Type*} [DecidableEq J]
    (f : J → Sign → R)
    (htypo : ∀ i j k ξ η ε,
      comm (comm (f i ξ) (f j η)) (f k ε) =
        (if j = k then ((Sign.sqDiffHalf ε η : ℤ) : R) * f i ξ else 0) +
        (if i = k then ((Sign.sqDiffHalf ε ξ : ℤ) : R) * f j η else 0))
    (j₀ : J) : (4 : R) * f j₀ .plus = 0 := by
  have h := htypo j₀ j₀ j₀ .plus .plus .minus
  simp only [comm, sub_self, zero_mul, mul_zero, ↓reduceIte, Sign.sqDiffHalf_minus_plus,
    Int.cast_ofNat] at h
  have h4 : (2 : R) * f j₀ .plus + (2 : R) * f j₀ .plus = (4 : R) * f j₀ .plus := by
    rw [← add_mul]; norm_num
  rw [h4] at h
  exact h.symm

inductive Gen (I J : Type*) : Type _
  | b (i : I) (s : Sign)
  | f (j : J) (s : Sign)
  deriving DecidableEq

inductive ParaAlgKind : Type
  | PB
  | PF
  | PBF
  | PFB
  | SCR
  | SAR
  deriving DecidableEq, Repr

section DefiningRelations

variable (k : Type*) [CommRing k] {I J : Type*} [DecidableEq I] [DecidableEq J]

abbrev genB (i : I) (s : Sign) : FreeAlgebra k (Gen I J) := FreeAlgebra.ι k (Gen.b i s)
abbrev genF (j : J) (s : Sign) : FreeAlgebra k (Gen I J) := FreeAlgebra.ι k (Gen.f j s)

inductive ParaRel (kind : ParaAlgKind) :
    FreeAlgebra k (Gen I J) → FreeAlgebra k (Gen I J) → Prop
  | pb (hkind : kind ≠ .PF) (i j l : I) (ξ η ε : Sign) :
      ParaRel kind
        (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε))
        ((if j = l then ((Sign.diff ε η : ℤ) : FreeAlgebra k (Gen I J)) * genB k i ξ else 0) +
         (if i = l then ((Sign.diff ε ξ : ℤ) : FreeAlgebra k (Gen I J)) * genB k j η else 0))
  | pf (hkind : kind ≠ .PB) (i j l : J) (ξ η ε : Sign) :
      ParaRel kind
        (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε))
        ((if j = l then ((Sign.sqDiffHalf ε η : ℤ) : FreeAlgebra k (Gen I J)) * genF k i ξ else 0) -
         (if i = l then ((Sign.sqDiffHalf ε ξ : ℤ) : FreeAlgebra k (Gen I J)) * genF k j η else 0))
  | pbf_mixed1 (hkind : kind = .PBF) (u : J) (l m : I) (ξ η ε : Sign) :
      ParaRel kind
        (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε))
        (if l = m then ((Sign.diff ε η : ℤ) : FreeAlgebra k (Gen I J)) * genF k u ξ else 0)
  | pbf_mixed2 (hkind : kind = .PBF) (u : I) (l m : J) (ξ η ε : Sign) :
      ParaRel kind
        (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε))
        (if l = m then ((Sign.sqDiffHalf ε η : ℤ) : FreeAlgebra k (Gen I J)) * genB k u ξ else 0)
  | pfb_mixed1 (hkind : kind = .PFB) (u : J) (l m : I) (ξ η ε : Sign) :
      ParaRel kind
        (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε))
        (if l = m then ((Sign.diff ε η : ℤ) : FreeAlgebra k (Gen I J)) * genF k u ξ else 0)
  | pfb_mixed2 (hkind : kind = .PFB) (u : I) (l m : J) (ξ η ε : Sign) :
      ParaRel kind
        (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε))
        (if l = m then ((Sign.sqDiffHalf ε η : ℤ) : FreeAlgebra k (Gen I J)) * genB k u ξ else 0)
  | scr_mixed (hkind : kind = .SCR) (i : I) (j : J) (ξ η : Sign) :
      ParaRel kind (comm (genB k i ξ) (genF k j η)) 0
  | sar_mixed (hkind : kind = .SAR) (i : I) (j : J) (ξ η : Sign) :
      ParaRel kind (anti (genB k i ξ) (genF k j η)) 0

abbrev ParaAlg (kind : ParaAlgKind) (I J : Type*) [DecidableEq I] [DecidableEq J] :=
  RingQuot (ParaRel k (I := I) (J := J) kind)

noncomputable abbrev mkPara (kind : ParaAlgKind) :
    FreeAlgebra k (Gen I J) →ₐ[k] ParaAlg k kind I J :=
  RingQuot.mkAlgHom k (ParaRel k kind)

end DefiningRelations

/-! ## Section 3: Full-Mode Exact `G`-Graded Fock Representations `W_s` and `W_as` (p = 1) -/

abbrev FullFockState (I J : Type*) := (I →₀ ℕ) × Finset J
abbrev FullFockSpace (k I J : Type*) := FullFockState I J → k
abbrev FullFockTensor (k I J : Type*) := FullFockState I J × FullFockState I J → k

structure FullStencil (k I J : Type*) where
  step : FullFockState I J → Option (k × FullFockState I J)

namespace FullStencil

variable {k I J : Type*} [CommRing k]

def toEnd (T : FullStencil k I J) : Module.End k (FullFockSpace k I J) where
  toFun f s := match T.step s with
    | none => 0
    | some (c, s') => c * f s'
  map_add' f g := by
    ext s; cases h : T.step s with
    | none => simp [h]
    | some p => simp [h, mul_add]
  map_smul' r f := by
    ext s; cases h : T.step s with
    | none => simp [h]
    | some p => simp [h, mul_left_comm]

def leftEnd (T : FullStencil k I J) : Module.End k (FullFockTensor k I J) where
  toFun f p := match T.step p.1 with
    | none => 0
    | some (c, s₁') => c * f (s₁', p.2)
  map_add' f g := by
    ext ⟨s₁, s₂⟩; cases h : T.step s₁ with
    | none => simp [h]
    | some p => simp [h, mul_add]
  map_smul' r f := by
    ext ⟨s₁, s₂⟩; cases h : T.step s₁ with
    | none => simp [h]
    | some p => simp [h, mul_left_comm]

def rightEnd {G : Type*} [AddCommGroup G] (θ : Bicharacter G k)
    (stDeg : FullFockState I J → G) (dT : G) (T : FullStencil k I J) :
    Module.End k (FullFockTensor k I J) where
  toFun f p := match T.step p.2 with
    | none => 0
    | some (c, s₂') => θ.val dT (stDeg p.1) * c * f (p.1, s₂')
  map_add' f g := by
    ext ⟨s₁, s₂⟩; cases h : T.step s₂ with
    | none => simp [h]
    | some p => simp [h, mul_add]
  map_smul' r f := by
    ext ⟨s₁, s₂⟩; cases h : T.step s₂ with
    | none => simp [h]
    | some p => simp [h]; ring

lemma rightEnd_mul_leftEnd {G : Type*} [AddCommGroup G] (θ : Bicharacter G k)
    (stDeg : FullFockState I J → G) (dA dB : G) (A B : FullStencil k I J)
    (hdegA : ∀ s c s', A.step s = some (c, s') → stDeg s = stDeg s' + dA) :
    B.rightEnd θ stDeg dB * A.leftEnd = θ.val dB dA • (A.leftEnd * B.rightEnd θ stDeg dB) := by
  ext f ⟨s₁, s₂⟩
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    rightEnd, leftEnd, LinearMap.coe_mk, AddHom.coe_mk]
  cases hB : B.step s₂ with
  | none =>
    cases hA : A.step s₁ with
    | none => simp
    | some pA => simp [hB]
  | some pB =>
    cases hA : A.step s₁ with
    | none => simp
    | some pA =>
      rcases pA with ⟨cA, s₁'⟩
      rcases pB with ⟨cB, s₂'⟩
      have hd := hdegA s₁ cA s₁' hA
      simp only [hd, Bicharacter.val_add_right]
      ring

end FullStencil

section FullFockOps

variable {k I J : Type*} [CommRing k] [DecidableEq I] [LinearOrder J]

noncomputable def fullStB (antiMix : Bool) (i : I) : Sign → FullStencil k I J
  | .plus => ⟨fun ⟨n, m⟩ =>
      if n i = 0 then none
      else some (if antiMix then (-1 : k) ^ m.card else 1,
        (n - Finsupp.single i 1, m))⟩
  | .minus => ⟨fun ⟨n, m⟩ =>
      some ((if antiMix then (-1 : k) ^ m.card else 1) * ((n i + 1 : ℕ) : k),
        (n + Finsupp.single i 1, m))⟩

def fullStF (j : J) : Sign → FullStencil k I J
  | .plus => ⟨fun ⟨n, m⟩ =>
      if j ∈ m then some ((-1 : k) ^ (m.filter (· < j)).card, (n, m.erase j))
      else none⟩
  | .minus => ⟨fun ⟨n, m⟩ =>
      if j ∉ m then some ((-1 : k) ^ (m.filter (· < j)).card, (n, insert j m))
      else none⟩

noncomputable def fullStGen (antiMix : Bool) : Gen I J → FullStencil k I J
  | .b i s => fullStB antiMix i s
  | .f j s => fullStF j s

lemma neg_one_pow_succ_cancel (a b : ℕ) (h : a + 1 = b) :
    ((-1 : k) ^ a) + ((-1 : k) ^ b) = 0 := by
  rw [← h, pow_succ]; ring

lemma neg_one_pow_sq (a : ℕ) : ((-1 : k) ^ a) * ((-1 : k) ^ a) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma fullStB_ccr (antiMix : Bool) (i j : I) (ξ η : Sign) :
    comm (fullStB (k := k) (J := J) antiMix i ξ).toEnd (fullStB antiMix j η).toEnd =
      if i = j then
        match ξ, η with
        | .minus, .plus => 1
        | .plus, .minus => -1
        | _, _ => 0
      else 0 := by
  have hsub_add : ∀ (n : I →₀ ℕ) (a : I), (n + Finsupp.single a 1) - Finsupp.single a 1 = n := by
    intro n a; ext x; by_cases hx : x = a <;> simp [hx, Finsupp.single_apply]
  have hadd_sub : ∀ (n : I →₀ ℕ) (a : I), n a ≠ 0 →
      (n - Finsupp.single a 1) + Finsupp.single a 1 = n := by
    intro n a hne; ext x
    by_cases hx : x = a
    · subst hx; simp [Finsupp.single_apply]; omega
    · simp [hx, Finsupp.single_apply]
  have hsub_comm : ∀ (n : I →₀ ℕ) (a b : I),
      (n - Finsupp.single a 1) - Finsupp.single b 1 = (n - Finsupp.single b 1) - Finsupp.single a 1 := by
    intro n a b; ext x; simp only [Finsupp.tsub_apply]; omega
  have hsub_add_ne : ∀ (n : I →₀ ℕ) (a b : I), a ≠ b →
      (n + Finsupp.single b 1) - Finsupp.single a 1 = (n - Finsupp.single a 1) + Finsupp.single b 1 := by
    intro n a b hab; ext x
    by_cases hxa : x = a
    · subst hxa; simp [Finsupp.single_apply, hab]
    · by_cases hxb : x = b
      · subst hxb; simp [Finsupp.single_apply, Ne.symm hab]
      · simp [Finsupp.single_apply, hxa, hxb]
  have hsq : ∀ (m : Finset J),
      (if antiMix then (-1 : k) ^ m.card else 1) * (if antiMix then (-1 : k) ^ m.card else 1) = 1 := by
    intro m; cases antiMix
    · simp
    · simp [neg_one_pow_sq]
  cases ξ <;> cases η
  · -- plus, plus
    ext f ⟨n, m⟩
    by_cases hij : i = j
    · subst hij; simp [comm, fullStB, FullStencil.toEnd, mul_apply_eq_comp]
    · simp only [comm, fullStB, FullStencil.toEnd, LinearMap.sub_apply, Pi.sub_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, LinearMap.zero_apply,
        Pi.zero_apply]
      by_cases hi : n i = 0 <;> by_cases hj : n j = 0
      · simp [hi, hj]
      · simp [hi, hj, Finsupp.single_apply, hij]
      · simp [hi, hj, Finsupp.single_apply, Ne.symm hij]
      · simp [hi, hj, Finsupp.single_apply, hij, Ne.symm hij, hsub_comm n j i]
  · -- plus, minus
    ext f ⟨n, m⟩
    by_cases hij : i = j
    · subst hij
      simp only [comm, fullStB, FullStencil.toEnd, LinearMap.sub_apply, Pi.sub_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, LinearMap.neg_apply,
        one_apply_eq_self, Pi.neg_apply]
      by_cases hi : n i = 0
      · cases antiMix
        · simp [hi, Finsupp.single_apply, hsub_add]
        · simp only [hi, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same, zero_add,
            one_ne_zero, Nat.cast_one, mul_one, hsub_add, zero_sub]
          rw [← mul_assoc, neg_one_pow_sq, one_mul]
      · have hni : (n - Finsupp.single i 1 : I →₀ ℕ) i + 1 = n i := by
          simp [Finsupp.single_apply]; omega
        cases antiMix
        · simp only [hi, ↓reduceIte, Bool.false_eq_true, Finsupp.add_apply, Finsupp.single_eq_same,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, hsub_add, hadd_sub n i hi, hni,
            one_mul, Nat.cast_add, Nat.cast_one]
          ring
        · simp only [hi, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, hsub_add, hadd_sub n i hi, hni,
            Nat.cast_add, Nat.cast_one]
          linear_combination -f (n, m) * neg_one_pow_sq (k := k) m.card
    · simp only [comm, fullStB, FullStencil.toEnd, LinearMap.sub_apply, Pi.sub_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, LinearMap.zero_apply,
        Pi.zero_apply]
      by_cases hi : n i = 0
      · simp [hi, Finsupp.single_apply, hij]
      · simp [hi, Finsupp.single_apply, hij, Ne.symm hij, hsub_add_ne n i j hij]
        ring
  · -- minus, plus
    ext f ⟨n, m⟩
    by_cases hij : i = j
    · subst hij
      simp only [comm, fullStB, FullStencil.toEnd, LinearMap.sub_apply, Pi.sub_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, one_apply_eq_self]
      by_cases hi : n i = 0
      · cases antiMix
        · simp [hi, Finsupp.single_apply, hsub_add]
        · simp only [hi, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same, zero_add,
            one_ne_zero, Nat.cast_one, mul_one, hsub_add, sub_zero]
          rw [← mul_assoc, neg_one_pow_sq, one_mul]
      · have hni : (n - Finsupp.single i 1 : I →₀ ℕ) i + 1 = n i := by
          simp [Finsupp.single_apply]; omega
        cases antiMix
        · simp only [hi, ↓reduceIte, Bool.false_eq_true, Finsupp.add_apply, Finsupp.single_eq_same,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, hsub_add, hadd_sub n i hi, hni,
            one_mul, Nat.cast_add, Nat.cast_one]
          ring
        · simp only [hi, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, hsub_add, hadd_sub n i hi, hni,
            Nat.cast_add, Nat.cast_one]
          linear_combination f (n, m) * neg_one_pow_sq (k := k) m.card
    · simp only [comm, fullStB, FullStencil.toEnd, LinearMap.sub_apply, Pi.sub_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, LinearMap.zero_apply,
        Pi.zero_apply]
      by_cases hj : n j = 0
      · simp [hj, Finsupp.single_apply, Ne.symm hij]
      · simp [hj, Finsupp.single_apply, hij, Ne.symm hij, hsub_add_ne n j i (Ne.symm hij)]
        ring
  · -- minus, minus
    ext f ⟨n, m⟩
    by_cases hij : i = j
    · subst hij; simp [comm, fullStB, FullStencil.toEnd, mul_apply_eq_comp]
    · simp only [comm, fullStB, FullStencil.toEnd, LinearMap.sub_apply, Pi.sub_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, LinearMap.zero_apply,
        Pi.zero_apply]
      simp [Finsupp.single_apply, hij, Ne.symm hij, add_right_comm]
      ring

lemma filter_lt_erase_of_lt (m : Finset J) {i j : J} (hij : i < j) (hi : i ∈ m) :
    ((m.erase i).filter (· < j)).card + 1 = (m.filter (· < j)).card := by
  have heq : (m.erase i).filter (· < j) = (m.filter (· < j)).erase i := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi, hij⟩)

lemma filter_lt_erase_of_gt (m : Finset J) {i j : J} (hij : j < i) :
    (m.erase i).filter (· < j) = m.filter (· < j) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hxj⟩ => ⟨hx, hxj⟩,
         fun ⟨hx, hxj⟩ => ⟨⟨ne_of_lt (lt_trans hxj hij), hx⟩, hxj⟩⟩

lemma filter_lt_insert_of_lt (m : Finset J) {i j : J} (hij : i < j) (hi : i ∉ m) :
    ((insert i m).filter (· < j)).card = (m.filter (· < j)).card + 1 := by
  have heq : (insert i m).filter (· < j) = insert i (m.filter (· < j)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxj⟩
      · left; rfl
      · right; exact ⟨hx, hxj⟩
    · rintro (rfl | ⟨hx, hxj⟩)
      · exact ⟨Or.inl rfl, hij⟩
      · exact ⟨Or.inr hx, hxj⟩
  rw [heq, Finset.card_insert_of_notMem]; simp [hi]

lemma filter_lt_insert_of_gt (m : Finset J) {i j : J} (hij : j < i) :
    (insert i m).filter (· < j) = m.filter (· < j) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hxj⟩
    · exact absurd (lt_trans hxj hij) (lt_irrefl _)
    · exact ⟨hx, hxj⟩
  · rintro ⟨hx, hxj⟩; exact ⟨Or.inr hx, hxj⟩

lemma fullStF_car (i j : J) (ξ η : Sign) :
    anti (fullStF (k := k) (I := I) i ξ).toEnd (fullStF j η).toEnd =
      if i = j then
        match ξ, η with
        | .minus, .plus => 1
        | .plus, .minus => 1
        | _, _ => 0
      else 0 := by
  have herase_comm : ∀ (m : Finset J), (m.erase i).erase j = (m.erase j).erase i := fun m => by
    ext x; simp only [Finset.mem_erase]; tauto
  have herase_insert : ∀ (m : Finset J), i ≠ j →
      insert j (m.erase i) = (insert j m).erase i := fun m hij => by
    ext x; simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hxi, hxm⟩)
      · exact ⟨hij.symm, Or.inl rfl⟩
      · exact ⟨hxi, Or.inr hxm⟩
    · rintro ⟨hxi, rfl | hxm⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxi, hxm⟩
  cases ξ <;> cases η
  · -- plus, plus
    ext f ⟨n, m⟩
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ m <;> simp [hi, anti, fullStF, FullStencil.toEnd, mul_apply_eq_comp]
    · simp only [anti, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, LinearMap.zero_apply,
        Pi.zero_apply]
      by_cases hi : i ∈ m <;> by_cases hj : j ∈ m
      · simp only [hi, hj, ↓reduceIte, Finset.mem_erase, ne_eq, hij, Ne.symm hij, not_false_eq_true,
          and_self, and_true, true_and, herase_comm m]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [filter_lt_erase_of_gt m hlt]
          have hc := filter_lt_erase_of_lt m hlt hi
          have h0 : ((-1 : k) ^ (m.filter (· < i)).card *
              ((-1 : k) ^ ((m.erase i).filter (· < j)).card * f (n, (m.erase j).erase i)) +
              (-1 : k) ^ (m.filter (· < j)).card *
              ((-1 : k) ^ (m.filter (· < i)).card * f (n, (m.erase j).erase i))) =
              ((-1 : k) ^ ((m.erase i).filter (· < j)).card + (-1 : k) ^ (m.filter (· < j)).card) *
              ((-1 : k) ^ (m.filter (· < i)).card * f (n, (m.erase j).erase i)) := by ring
          rw [h0, neg_one_pow_succ_cancel _ _ hc, zero_mul]
        · rw [filter_lt_erase_of_gt m hgt]
          have hc := filter_lt_erase_of_lt m hgt hj
          have h0 : ((-1 : k) ^ (m.filter (· < i)).card *
              ((-1 : k) ^ (m.filter (· < j)).card * f (n, (m.erase j).erase i)) +
              (-1 : k) ^ (m.filter (· < j)).card *
              ((-1 : k) ^ ((m.erase j).filter (· < i)).card * f (n, (m.erase j).erase i))) =
              ((-1 : k) ^ ((m.erase j).filter (· < i)).card + (-1 : k) ^ (m.filter (· < i)).card) *
              ((-1 : k) ^ (m.filter (· < j)).card * f (n, (m.erase j).erase i)) := by ring
          rw [h0, neg_one_pow_succ_cancel _ _ hc, zero_mul]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
  · -- plus, minus
    ext f ⟨n, m⟩
    by_cases hij : i = j
    · subst hij
      simp only [anti, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, one_apply_eq_self]
      by_cases hi : i ∈ m
      · have he1 : insert i (m.erase i) = m := Finset.insert_erase hi
        have hf : (m.erase i).filter (· < i) = m.filter (· < i) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨ne_of_lt h2, h1⟩, h2⟩⟩
        simp [hi, he1, hf, ← mul_assoc, neg_one_pow_sq]
      · have he2 : (insert i m).erase i = m := Finset.erase_insert hi
        have hf : (insert i m).filter (· < i) = m.filter (· < i) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (ne_of_lt h2), h2⟩,
                 fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        simp [hi, he2, hf, ← mul_assoc, neg_one_pow_sq]
    · simp only [anti, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, LinearMap.zero_apply,
        Pi.zero_apply]
      by_cases hi : i ∈ m <;> by_cases hj : j ∈ m
      · simp [hi, hj, hij, Ne.symm hij]
      · simp only [hi, hj, ↓reduceIte, Finset.mem_erase, Finset.mem_insert, ne_eq, hij, Ne.symm hij,
          not_false_eq_true, false_or, and_self, and_true, true_and, herase_insert m hij]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [filter_lt_insert_of_gt m hlt]
          have hc := filter_lt_erase_of_lt m hlt hi
          have h0 : ((-1 : k) ^ (m.filter (· < i)).card *
              ((-1 : k) ^ ((m.erase i).filter (· < j)).card * f (n, (insert j m).erase i)) +
              (-1 : k) ^ (m.filter (· < j)).card *
              ((-1 : k) ^ (m.filter (· < i)).card * f (n, (insert j m).erase i))) =
              ((-1 : k) ^ ((m.erase i).filter (· < j)).card + (-1 : k) ^ (m.filter (· < j)).card) *
              ((-1 : k) ^ (m.filter (· < i)).card * f (n, (insert j m).erase i)) := by ring
          rw [h0, neg_one_pow_succ_cancel _ _ hc, zero_mul]
        · rw [filter_lt_erase_of_gt m hgt]
          have hc := filter_lt_insert_of_lt m hgt hj
          have h0 : ((-1 : k) ^ (m.filter (· < i)).card *
              ((-1 : k) ^ (m.filter (· < j)).card * f (n, (insert j m).erase i)) +
              (-1 : k) ^ (m.filter (· < j)).card *
              ((-1 : k) ^ ((insert j m).filter (· < i)).card * f (n, (insert j m).erase i))) =
              ((-1 : k) ^ (m.filter (· < i)).card + (-1 : k) ^ ((insert j m).filter (· < i)).card) *
              ((-1 : k) ^ (m.filter (· < j)).card * f (n, (insert j m).erase i)) := by ring
          rw [h0, neg_one_pow_succ_cancel _ _ hc.symm, zero_mul]
      · simp [hi, hj, hij, Ne.symm hij]
      · simp [hi, hj, hij, Ne.symm hij]
  · -- minus, plus
    ext f ⟨n, m⟩
    by_cases hij : i = j
    · subst hij
      simp only [anti, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, one_apply_eq_self]
      by_cases hi : i ∈ m
      · have he1 : insert i (m.erase i) = m := Finset.insert_erase hi
        have hf : (m.erase i).filter (· < i) = m.filter (· < i) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨ne_of_lt h2, h1⟩, h2⟩⟩
        simp [hi, he1, hf, ← mul_assoc, neg_one_pow_sq]
      · have he2 : (insert i m).erase i = m := Finset.erase_insert hi
        have hf : (insert i m).filter (· < i) = m.filter (· < i) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (ne_of_lt h2), h2⟩,
                 fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        simp [hi, he2, hf, ← mul_assoc, neg_one_pow_sq]
    · simp only [anti, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, LinearMap.zero_apply,
        Pi.zero_apply]
      by_cases hi : i ∈ m <;> by_cases hj : j ∈ m
      · simp [hi, hj, hij, Ne.symm hij]
      · simp [hi, hj, hij, Ne.symm hij]
      · have hcomm : insert i (m.erase j) = (insert i m).erase j := by
          ext x; simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hxj, hxm⟩)
            · exact ⟨hij, Or.inl rfl⟩
            · exact ⟨hxj, Or.inr hxm⟩
          · rintro ⟨hxj, rfl | hxm⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxj, hxm⟩
        simp only [hi, hj, ↓reduceIte, Finset.mem_erase, Finset.mem_insert, ne_eq, hij, Ne.symm hij,
          not_false_eq_true, false_or, and_self, and_true, true_and, hcomm]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [filter_lt_erase_of_gt m hlt]
          have hc := filter_lt_insert_of_lt m hlt hi
          have h0 : ((-1 : k) ^ (m.filter (· < i)).card *
              ((-1 : k) ^ ((insert i m).filter (· < j)).card * f (n, (insert i m).erase j)) +
              (-1 : k) ^ (m.filter (· < j)).card *
              ((-1 : k) ^ (m.filter (· < i)).card * f (n, (insert i m).erase j))) =
              ((-1 : k) ^ (m.filter (· < j)).card + (-1 : k) ^ ((insert i m).filter (· < j)).card) *
              ((-1 : k) ^ (m.filter (· < i)).card * f (n, (insert i m).erase j)) := by ring
          rw [h0, neg_one_pow_succ_cancel _ _ hc.symm, zero_mul]
        · rw [filter_lt_insert_of_gt m hgt]
          have hc := filter_lt_erase_of_lt m hgt hj
          have h0 : ((-1 : k) ^ (m.filter (· < i)).card *
              ((-1 : k) ^ (m.filter (· < j)).card * f (n, (insert i m).erase j)) +
              (-1 : k) ^ (m.filter (· < j)).card *
              ((-1 : k) ^ ((m.erase j).filter (· < i)).card * f (n, (insert i m).erase j))) =
              ((-1 : k) ^ ((m.erase j).filter (· < i)).card + (-1 : k) ^ (m.filter (· < i)).card) *
              ((-1 : k) ^ (m.filter (· < j)).card * f (n, (insert i m).erase j)) := by ring
          rw [h0, neg_one_pow_succ_cancel _ _ hc, zero_mul]
      · simp [hi, hj, hij, Ne.symm hij]
  · -- minus, minus
    ext f ⟨n, m⟩
    by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ m <;> simp [hi, anti, fullStF, FullStencil.toEnd, mul_apply_eq_comp]
    · simp only [anti, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
        mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, LinearMap.zero_apply,
        Pi.zero_apply]
      by_cases hi : i ∈ m <;> by_cases hj : j ∈ m
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte, Finset.mem_insert, hij, Ne.symm hij, false_or,
          not_false_eq_true, Finset.insert_comm i j m]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [filter_lt_insert_of_gt m hlt]
          have hc := filter_lt_insert_of_lt m hlt hi
          have h0 : ((-1 : k) ^ (m.filter (· < i)).card *
              ((-1 : k) ^ ((insert i m).filter (· < j)).card * f (n, insert j (insert i m))) +
              (-1 : k) ^ (m.filter (· < j)).card *
              ((-1 : k) ^ (m.filter (· < i)).card * f (n, insert j (insert i m)))) =
              ((-1 : k) ^ (m.filter (· < j)).card + (-1 : k) ^ ((insert i m).filter (· < j)).card) *
              ((-1 : k) ^ (m.filter (· < i)).card * f (n, insert j (insert i m))) := by ring
          rw [h0, neg_one_pow_succ_cancel _ _ hc.symm, zero_mul]
        · rw [filter_lt_insert_of_gt m hgt]
          have hc := filter_lt_insert_of_lt m hgt hj
          have h0 : ((-1 : k) ^ (m.filter (· < i)).card *
              ((-1 : k) ^ (m.filter (· < j)).card * f (n, insert j (insert i m))) +
              (-1 : k) ^ (m.filter (· < j)).card *
              ((-1 : k) ^ ((insert j m).filter (· < i)).card * f (n, insert j (insert i m)))) =
              ((-1 : k) ^ (m.filter (· < i)).card + (-1 : k) ^ ((insert j m).filter (· < i)).card) *
              ((-1 : k) ^ (m.filter (· < j)).card * f (n, insert j (insert i m))) := by ring
          rw [h0, neg_one_pow_succ_cancel _ _ hc.symm, zero_mul]

lemma fullStBF_comm (i : I) (j : J) (ξ η : Sign) :
    comm (fullStB (k := k) false i ξ).toEnd (fullStF j η).toEnd = 0 := by
  cases ξ <;> cases η <;> ext f ⟨n, m⟩ <;>
  · simp only [comm, fullStB, fullStF, FullStencil.toEnd, LinearMap.sub_apply, Pi.sub_apply,
      mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
      Bool.false_eq_true, ↓reduceIte, one_mul]
    by_cases h1 : n i = 0 <;> by_cases h2 : j ∈ m <;> simp [h1, h2] <;> ring

lemma fullStBF_anti (i : I) (j : J) (ξ η : Sign) :
    anti (fullStB (k := k) true i ξ).toEnd (fullStF j η).toEnd = 0 := by
  cases ξ <;> cases η
  · -- plus, plus
    ext f ⟨n, m⟩
    simp only [anti, fullStB, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
      mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
      ↓reduceIte]
    by_cases h1 : n i = 0 <;> by_cases h2 : j ∈ m
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      have hc : (m.erase j).card + 1 = m.card := Finset.card_erase_add_one h2
      have h0 : (-1 : k) ^ m.card * ((-1 : k) ^ (m.filter (· < j)).card * f (n - Finsupp.single i 1, m.erase j)) +
          (-1 : k) ^ (m.filter (· < j)).card * ((-1 : k) ^ (m.erase j).card * f (n - Finsupp.single i 1, m.erase j)) =
          ((-1 : k) ^ (m.erase j).card + (-1 : k) ^ m.card) *
          ((-1 : k) ^ (m.filter (· < j)).card * f (n - Finsupp.single i 1, m.erase j)) := by ring
      rw [h0, neg_one_pow_succ_cancel _ _ hc, zero_mul]
    · simp [h1, h2]
  · -- plus, minus
    ext f ⟨n, m⟩
    simp only [anti, fullStB, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
      mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
      ↓reduceIte]
    by_cases h1 : n i = 0 <;> by_cases h2 : j ∈ m
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte, not_false_eq_true]
      have hc : (insert j m).card = m.card + 1 := Finset.card_insert_of_notMem h2
      have h0 : (-1 : k) ^ m.card * ((-1 : k) ^ (m.filter (· < j)).card * f (n - Finsupp.single i 1, insert j m)) +
          (-1 : k) ^ (m.filter (· < j)).card * ((-1 : k) ^ (insert j m).card * f (n - Finsupp.single i 1, insert j m)) =
          ((-1 : k) ^ m.card + (-1 : k) ^ (insert j m).card) *
          ((-1 : k) ^ (m.filter (· < j)).card * f (n - Finsupp.single i 1, insert j m)) := by ring
      rw [h0, neg_one_pow_succ_cancel _ _ hc.symm, zero_mul]
  · -- minus, plus
    ext f ⟨n, m⟩
    simp only [anti, fullStB, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
      mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
      ↓reduceIte]
    by_cases h2 : j ∈ m
    · simp only [h2, ↓reduceIte]
      have hc : (m.erase j).card + 1 = m.card := Finset.card_erase_add_one h2
      have h0 : (-1 : k) ^ m.card * ((n i + 1 : ℕ) : k) *
          ((-1 : k) ^ (m.filter (· < j)).card * f (n + Finsupp.single i 1, m.erase j)) +
          (-1 : k) ^ (m.filter (· < j)).card *
          ((-1 : k) ^ (m.erase j).card * ((n i + 1 : ℕ) : k) * f (n + Finsupp.single i 1, m.erase j)) =
          ((-1 : k) ^ (m.erase j).card + (-1 : k) ^ m.card) *
          (((n i + 1 : ℕ) : k) * (-1 : k) ^ (m.filter (· < j)).card *
            f (n + Finsupp.single i 1, m.erase j)) := by ring
      rw [h0, neg_one_pow_succ_cancel _ _ hc, zero_mul]
    · simp [h2]
  · -- minus, minus
    ext f ⟨n, m⟩
    simp only [anti, fullStB, fullStF, FullStencil.toEnd, LinearMap.add_apply, Pi.add_apply,
      mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
      ↓reduceIte]
    by_cases h2 : j ∈ m
    · simp [h2]
    · simp only [h2, ↓reduceIte, not_false_eq_true]
      have hc : (insert j m).card = m.card + 1 := Finset.card_insert_of_notMem h2
      have h0 : (-1 : k) ^ m.card * ((n i + 1 : ℕ) : k) *
          ((-1 : k) ^ (m.filter (· < j)).card * f (n + Finsupp.single i 1, insert j m)) +
          (-1 : k) ^ (m.filter (· < j)).card *
          ((-1 : k) ^ (insert j m).card * ((n i + 1 : ℕ) : k) * f (n + Finsupp.single i 1, insert j m)) =
          ((-1 : k) ^ m.card + (-1 : k) ^ (insert j m).card) *
          (((n i + 1 : ℕ) : k) * (-1 : k) ^ (m.filter (· < j)).card *
            f (n + Finsupp.single i 1, insert j m)) := by ring
      rw [h0, neg_one_pow_succ_cancel _ _ hc.symm, zero_mul]

def usesWas : ParaAlgKind → Bool
  | .PFB | .SAR => true
  | _ => false

lemma ccr_implies_pb {R : Type*} [Ring R] {I : Type*} [DecidableEq I]
    (b : I → Sign → R)
    (hccr : ∀ i j ξ η, comm (b i ξ) (b j η) =
      if i = j then (match ξ, η with | .minus, .plus => 1 | .plus, .minus => -1 | _, _ => 0) else 0)
    (i j l : I) (ξ η ε : Sign) :
    comm (anti (b i ξ) (b j η)) (b l ε) =
      (if j = l then ((Sign.diff ε η : ℤ) : R) * b i ξ else 0) +
      (if i = l then ((Sign.diff ε ξ : ℤ) : R) * b j η else 0) := by
  have hid : comm (anti (b i ξ) (b j η)) (b l ε) =
      b i ξ * comm (b j η) (b l ε) + comm (b i ξ) (b l ε) * b j η +
      b j η * comm (b i ξ) (b l ε) + comm (b j η) (b l ε) * b i ξ := by
    simp only [comm, anti]; noncomm_ring
  rw [hid, hccr j l η ε, hccr i l ξ ε]
  by_cases hjl : j = l <;> by_cases hil : i = l <;>
  · cases ξ <;> cases η <;> cases ε <;>
    simp [hjl, hil, Sign.diff] <;>
    try (push_cast; noncomm_ring)

lemma car_implies_pf {R : Type*} [Ring R] {J : Type*} [DecidableEq J]
    (f : J → Sign → R)
    (hcar : ∀ i j ξ η, anti (f i ξ) (f j η) =
      if i = j then (match ξ, η with | .minus, .plus => 1 | .plus, .minus => 1 | _, _ => 0) else 0)
    (i j l : J) (ξ η ε : Sign) :
    comm (comm (f i ξ) (f j η)) (f l ε) =
      (if j = l then ((Sign.sqDiffHalf ε η : ℤ) : R) * f i ξ else 0) -
      (if i = l then ((Sign.sqDiffHalf ε ξ : ℤ) : R) * f j η else 0) := by
  have hid : comm (comm (f i ξ) (f j η)) (f l ε) =
      f i ξ * anti (f j η) (f l ε) - anti (f i ξ) (f l ε) * f j η -
      f j η * anti (f i ξ) (f l ε) + anti (f j η) (f l ε) * f i ξ := by
    simp only [comm, anti]; noncomm_ring
  rw [hid, hcar j l η ε, hcar i l ξ ε]
  by_cases hjl : j = l <;> by_cases hil : i = l <;>
  · cases ξ <;> cases η <;> cases ε <;>
    simp [hjl, hil, Sign.sqDiffHalf] <;>
    try (push_cast; noncomm_ring)

lemma ws_implies_pbf {R : Type*} [Ring R] {I J : Type*} [DecidableEq I] [DecidableEq J]
    (b : I → Sign → R) (f : J → Sign → R)
    (hccr : ∀ i j ξ η, comm (b i ξ) (b j η) =
      if i = j then (match ξ, η with | .minus, .plus => 1 | .plus, .minus => -1 | _, _ => 0) else 0)
    (hcar : ∀ i j ξ η, anti (f i ξ) (f j η) =
      if i = j then (match ξ, η with | .minus, .plus => 1 | .plus, .minus => 1 | _, _ => 0) else 0)
    (hbf : ∀ i j ξ η, comm (b i ξ) (f j η) = 0) :
    (∀ u l m ξ η ε, comm (anti (f u ξ) (b l η)) (b m ε) =
      if l = m then ((Sign.diff ε η : ℤ) : R) * f u ξ else 0) ∧
    (∀ u l m ξ η ε, anti (anti (b u ξ) (f l η)) (f m ε) =
      if l = m then ((Sign.sqDiffHalf ε η : ℤ) : R) * b u ξ else 0) := by
  have hcomm : ∀ i j ξ η, b i ξ * f j η = f j η * b i ξ := by
    intro i j ξ η; have := hbf i j ξ η; simp only [comm, sub_eq_zero] at this; exact this
  constructor
  · intro u l m ξ η ε
    have ha : anti (f u ξ) (b l η) = f u ξ * b l η + f u ξ * b l η := by
      simp [anti, hcomm l u η ξ]
    have hlhs : comm (anti (f u ξ) (b l η)) (b m ε) =
        f u ξ * comm (b l η) (b m ε) + f u ξ * comm (b l η) (b m ε) := by
      rw [ha]; have h1 := hcomm m u ε ξ; simp only [comm]
      calc (f u ξ * b l η + f u ξ * b l η) * b m ε - b m ε * (f u ξ * b l η + f u ξ * b l η)
          = f u ξ * b l η * b m ε + f u ξ * b l η * b m ε -
            (b m ε * f u ξ) * b l η - (b m ε * f u ξ) * b l η := by noncomm_ring
        _ = f u ξ * b l η * b m ε + f u ξ * b l η * b m ε -
            (f u ξ * b m ε) * b l η - (f u ξ * b m ε) * b l η := by rw [h1]
        _ = f u ξ * (b l η * b m ε - b m ε * b l η) +
            f u ξ * (b l η * b m ε - b m ε * b l η) := by noncomm_ring
    rw [hlhs, hccr l m η ε]
    by_cases hlm : l = m <;> cases η <;> cases ε <;>
    simp [hlm, Sign.diff] <;> try (push_cast; noncomm_ring)
  · intro u l m ξ η ε
    have ha : anti (b u ξ) (f l η) = b u ξ * f l η + b u ξ * f l η := by
      simp [anti, hcomm u l ξ η]
    have hlhs : anti (anti (b u ξ) (f l η)) (f m ε) =
        b u ξ * anti (f l η) (f m ε) + b u ξ * anti (f l η) (f m ε) := by
      rw [ha]; have h1 := (hcomm u m ξ ε).symm; simp only [anti]
      calc (b u ξ * f l η + b u ξ * f l η) * f m ε + f m ε * (b u ξ * f l η + b u ξ * f l η)
          = b u ξ * f l η * f m ε + b u ξ * f l η * f m ε +
            (f m ε * b u ξ) * f l η + (f m ε * b u ξ) * f l η := by noncomm_ring
        _ = b u ξ * f l η * f m ε + b u ξ * f l η * f m ε +
            (b u ξ * f m ε) * f l η + (b u ξ * f m ε) * f l η := by rw [h1]
        _ = b u ξ * (f l η * f m ε + f m ε * f l η) +
            b u ξ * (f l η * f m ε + f m ε * f l η) := by noncomm_ring
    rw [hlhs, hcar l m η ε]
    by_cases hlm : l = m <;> cases η <;> cases ε <;>
    simp [hlm, Sign.sqDiffHalf] <;> try (push_cast; noncomm_ring)

lemma was_implies_pfb {R : Type*} [Ring R] {I J : Type*} [DecidableEq I] [DecidableEq J]
    (b : I → Sign → R) (f : J → Sign → R)
    (hccr : ∀ i j ξ η, comm (b i ξ) (b j η) =
      if i = j then (match ξ, η with | .minus, .plus => 1 | .plus, .minus => -1 | _, _ => 0) else 0)
    (hcar : ∀ i j ξ η, anti (f i ξ) (f j η) =
      if i = j then (match ξ, η with | .minus, .plus => 1 | .plus, .minus => 1 | _, _ => 0) else 0)
    (hbf : ∀ i j ξ η, anti (b i ξ) (f j η) = 0) :
    (∀ u l m ξ η ε, anti (comm (f u ξ) (b l η)) (b m ε) =
      if l = m then ((Sign.diff ε η : ℤ) : R) * f u ξ else 0) ∧
    (∀ u l m ξ η ε, comm (comm (b u ξ) (f l η)) (f m ε) =
      if l = m then ((Sign.sqDiffHalf ε η : ℤ) : R) * b u ξ else 0) := by
  have hanti : ∀ i j ξ η, b i ξ * f j η = -(f j η * b i ξ) := by
    intro i j ξ η; have := hbf i j ξ η; simp only [anti, add_eq_zero_iff_eq_neg] at this; exact this
  constructor
  · intro u l m ξ η ε
    have hc : comm (f u ξ) (b l η) = f u ξ * b l η + f u ξ * b l η := by
      simp [comm, hanti l u η ξ]
    have hlhs : anti (comm (f u ξ) (b l η)) (b m ε) =
        f u ξ * comm (b l η) (b m ε) + f u ξ * comm (b l η) (b m ε) := by
      rw [hc]; have h1 := hanti m u ε ξ; simp only [comm, anti]
      calc (f u ξ * b l η + f u ξ * b l η) * b m ε + b m ε * (f u ξ * b l η + f u ξ * b l η)
          = f u ξ * b l η * b m ε + f u ξ * b l η * b m ε +
            (b m ε * f u ξ) * b l η + (b m ε * f u ξ) * b l η := by noncomm_ring
        _ = f u ξ * b l η * b m ε + f u ξ * b l η * b m ε +
            (-(f u ξ * b m ε)) * b l η + (-(f u ξ * b m ε)) * b l η := by rw [h1]
        _ = f u ξ * (b l η * b m ε - b m ε * b l η) +
            f u ξ * (b l η * b m ε - b m ε * b l η) := by noncomm_ring
    rw [hlhs, hccr l m η ε]
    by_cases hlm : l = m <;> cases η <;> cases ε <;>
    simp [hlm, Sign.diff] <;> try (push_cast; noncomm_ring)
  · intro u l m ξ η ε
    have hc : comm (b u ξ) (f l η) = b u ξ * f l η + b u ξ * f l η := by
      have h1 := hanti u l ξ η; simp only [comm]
      have h2 : f l η * b u ξ = -(b u ξ * f l η) := by rw [h1, neg_neg]
      rw [h2]; noncomm_ring
    have hlhs : comm (comm (b u ξ) (f l η)) (f m ε) =
        b u ξ * anti (f l η) (f m ε) + b u ξ * anti (f l η) (f m ε) := by
      rw [hc]; have h1 : f m ε * b u ξ = -(b u ξ * f m ε) := by rw [hanti u m ξ ε, neg_neg]
      simp only [comm, anti]
      calc (b u ξ * f l η + b u ξ * f l η) * f m ε - f m ε * (b u ξ * f l η + b u ξ * f l η)
          = b u ξ * f l η * f m ε + b u ξ * f l η * f m ε -
            (f m ε * b u ξ) * f l η - (f m ε * b u ξ) * f l η := by noncomm_ring
        _ = b u ξ * f l η * f m ε + b u ξ * f l η * f m ε -
            (-(b u ξ * f m ε)) * f l η - (-(b u ξ * f m ε)) * f l η := by rw [h1]
        _ = b u ξ * (f l η * f m ε + f m ε * f l η) +
            b u ξ * (f l η * f m ε + f m ε * f l η) := by noncomm_ring
    rw [hlhs, hcar l m η ε]
    by_cases hlm : l = m <;> cases η <;> cases ε <;>
    simp [hlm, Sign.sqDiffHalf] <;> try (push_cast; noncomm_ring)

noncomputable def fockRep (kind : ParaAlgKind) :
    ParaAlg k kind I J →ₐ[k] Module.End k (FullFockSpace k I J) :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun g => (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).toEnd), by
      intro x y hrel
      let F := FreeAlgebra.lift k (fun g => (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).toEnd)
      have hb : ∀ i s, F (genB k i s) = (fullStB (k := k) (J := J) (usesWas kind) i s).toEnd := fun i s => by
        simp [F, genB, fullStGen]
      have hf : ∀ j s, F (genF k j s) = (fullStF (k := k) (I := I) j s).toEnd := fun j s => by
        simp [F, genF, fullStGen]
      cases hrel with
      | pb _ i j l ξ η ε =>
        have h := ccr_implies_pb (fun a s => (fullStB (k := k) (J := J) (usesWas kind) a s).toEnd)
          (fullStB_ccr (usesWas kind)) i j l ξ η ε
        change F _ = F _
        simpa only [comm, anti, map_sub, map_add, apply_ite F, map_mul, map_intCast, map_zero,
          hb] using h
      | pf _ i j l ξ η ε =>
        have h := car_implies_pf (fun a s => (fullStF (k := k) (I := I) a s).toEnd) fullStF_car i j l ξ η ε
        change F _ = F _
        simpa only [comm, map_sub, apply_ite F, map_mul, map_intCast, map_zero, hf] using h
      | pbf_mixed1 hk u l m ξ η ε =>
        subst hk
        have h := (ws_implies_pbf (fun a s => (fullStB (k := k) (J := J) false a s).toEnd)
          (fun a s => (fullStF (k := k) (I := I) a s).toEnd) (fullStB_ccr false) fullStF_car fullStBF_comm).1
          u l m ξ η ε
        change F _ = F _
        simpa only [comm, anti, usesWas, map_sub, map_add, apply_ite F, map_mul, map_intCast,
          map_zero, hb, hf] using h
      | pbf_mixed2 hk u l m ξ η ε =>
        subst hk
        have h := (ws_implies_pbf (fun a s => (fullStB (k := k) (J := J) false a s).toEnd)
          (fun a s => (fullStF (k := k) (I := I) a s).toEnd) (fullStB_ccr false) fullStF_car fullStBF_comm).2
          u l m ξ η ε
        change F _ = F _
        simpa only [anti, usesWas, map_add, apply_ite F, map_mul, map_intCast, map_zero, hb, hf] using h
      | pfb_mixed1 hk u l m ξ η ε =>
        subst hk
        have h := (was_implies_pfb (fun a s => (fullStB (k := k) (J := J) true a s).toEnd)
          (fun a s => (fullStF (k := k) (I := I) a s).toEnd) (fullStB_ccr true) fullStF_car fullStBF_anti).1
          u l m ξ η ε
        change F _ = F _
        simpa only [comm, anti, usesWas, map_sub, map_add, apply_ite F, map_mul, map_intCast,
          map_zero, hb, hf] using h
      | pfb_mixed2 hk u l m ξ η ε =>
        subst hk
        have h := (was_implies_pfb (fun a s => (fullStB (k := k) (J := J) true a s).toEnd)
          (fun a s => (fullStF (k := k) (I := I) a s).toEnd) (fullStB_ccr true) fullStF_car fullStBF_anti).2
          u l m ξ η ε
        change F _ = F _
        simpa only [comm, usesWas, map_sub, apply_ite F, map_mul, map_intCast, map_zero, hb, hf] using h
      | scr_mixed hk i j ξ η =>
        subst hk
        have h := fullStBF_comm (k := k) (I := I) (J := J) i j ξ η
        change F _ = F _
        simpa only [comm, usesWas, map_sub, map_mul, map_zero, hb, hf] using h
      | sar_mixed hk i j ξ η =>
        subst hk
        have h := fullStBF_anti (k := k) (I := I) (J := J) i j ξ η
        change F _ = F _
        simpa only [anti, usesWas, map_add, map_mul, map_zero, hb, hf] using h⟩

lemma two_smul_genB_ne_zero (h2 : (2 : k) ≠ 0) (kind : ParaAlgKind) (i : I) :
    (2 : k) • mkPara k (I := I) (J := J) kind (genB k i .plus) ≠ 0 := by
  intro h
  have hrep := congrArg (fockRep (k := k) (I := I) (J := J) kind) h
  simp only [map_smul, map_zero] at hrep
  let δ : FullFockSpace k I J := fun s => if s = (0, ∅) then 1 else 0
  have hev := congr_fun (congrArg (fun T : Module.End k _ => T δ) hrep) (Finsupp.single i 1, ∅)
  simp only [fockRep, RingQuot.liftAlgHom_mkAlgHom_apply, genB, FreeAlgebra.lift_ι_apply,
    fullStGen, fullStB, FullStencil.toEnd, LinearMap.smul_apply, LinearMap.zero_apply,
    Pi.smul_apply, Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
    Finsupp.single_eq_same, one_ne_zero, ↓reduceIte, Finset.card_empty, pow_zero,
    tsub_self, δ, mul_one, mul_ite, mul_zero, ite_self] at hev
  exact h2 hev

lemma two_smul_genF_ne_zero (h2 : (2 : k) ≠ 0) (kind : ParaAlgKind) (j : J) :
    (2 : k) • mkPara k (I := I) (J := J) kind (genF k j .plus) ≠ 0 := by
  intro h
  have hrep := congrArg (fockRep (k := k) (I := I) (J := J) kind) h
  simp only [map_smul, map_zero] at hrep
  let δ : FullFockSpace k I J := fun s => if s = (0, ∅) then 1 else 0
  have hev := congr_fun (congrArg (fun T : Module.End k _ => T δ) hrep) (0, {j})
  simp only [fockRep, RingQuot.liftAlgHom_mkAlgHom_apply, genF, FreeAlgebra.lift_ι_apply,
    fullStGen, fullStF, FullStencil.toEnd, LinearMap.smul_apply, LinearMap.zero_apply,
    Pi.smul_apply, Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
    Finset.mem_singleton, ↓reduceIte, Finset.erase_singleton, δ, mul_one] at hev
  have hfilt : (({j} : Finset J).filter (· < j)) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; exact lt_irrefl _
  rw [hfilt, Finset.card_empty, pow_zero, mul_one] at hev
  exact h2 hev

end FullFockOps

/-! ## Section 4: Complete Classification of Generator-Homogeneous `G`-Gradings &
    Compatible `(G, θ)`-Braided Hopf Structures on the True Quotient Algebras -/

section Classification

variable {k G I J : Type*} [CommRing k] [AddCommGroup G] [DecidableEq I] [DecidableEq J]

def IsBalancedDeg (deg : Gen I J → G) : Prop :=
  (∀ i : I, deg (.b i .plus) + deg (.b i .minus) = 0) ∧
  (∀ j : J, deg (.f j .plus) + deg (.f j .minus) = 0)

lemma IsBalancedDeg.deg_b_minus {deg : Gen I J → G} (hb : IsBalancedDeg deg) (i : I) :
    deg (.b i .minus) = -deg (.b i .plus) :=
  eq_neg_of_add_eq_zero_right (hb.1 i)

lemma IsBalancedDeg.deg_f_minus {deg : Gen I J → G} (hb : IsBalancedDeg deg) (j : J) :
    deg (.f j .minus) = -deg (.f j .plus) :=
  eq_neg_of_add_eq_zero_right (hb.2 j)

structure RingGrading (G R : Type*) [AddCommGroup G] [Ring R] where
  comp : G → AddSubgroup R
  one_mem : (1 : R) ∈ comp 0
  mul_mem : ∀ {g₁ g₂ x y}, x ∈ comp g₁ → y ∈ comp g₂ → x * y ∈ comp (g₁ + g₂)
  disjoint : ∀ {g₁ g₂ x}, x ∈ comp g₁ → x ∈ comp g₂ → x ≠ 0 → g₁ = g₂

end Classification

/-- **Theorem 4.1 (Grading Homogeneity Necessity on True Quotient Algebras)**. -/
theorem grading_balanced_necessary {k G I J : Type*} [CommRing k] [AddCommGroup G]
    [DecidableEq I] [decJ : DecidableEq J] (h2 : (2 : k) ≠ 0) (kind : ParaAlgKind)
    (deg : Gen I J → G) (gr : RingGrading G (ParaAlg k kind I J))
    (hgen : ∀ g : Gen I J, mkPara k kind (FreeAlgebra.ι k g) ∈ gr.comp (deg g)) :
    (kind ≠ .PF → ∀ i : I, deg (.b i .plus) + deg (.b i .minus) = 0) ∧
    (kind ≠ .PB → ∀ j : J, deg (.f j .plus) + deg (.f j .minus) = 0) := by
  classical
  letI ord : LinearOrder J := linearOrderOfSTO WellOrderingRel
  have hdec : decJ = ord.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  have hmul3 : ∀ {g₁ g₂ g₃ x y z},
      x ∈ gr.comp g₁ → y ∈ gr.comp g₂ → z ∈ gr.comp g₃ →
      comm (anti x y) z ∈ gr.comp (g₁ + g₂ + g₃) ∧
      comm (comm x y) z ∈ gr.comp (g₁ + g₂ + g₃) := by
    intro g₁ g₂ g₃ x y z hx hy hz
    have hxy : x * y ∈ gr.comp (g₁ + g₂) := gr.mul_mem hx hy
    have hyx : y * x ∈ gr.comp (g₁ + g₂) := by rw [add_comm g₁ g₂]; exact gr.mul_mem hy hx
    have ha : anti x y ∈ gr.comp (g₁ + g₂) := AddSubgroup.add_mem _ hxy hyx
    have hc : comm x y ∈ gr.comp (g₁ + g₂) := AddSubgroup.sub_mem _ hxy hyx
    have hza : z * anti x y ∈ gr.comp (g₁ + g₂ + g₃) := by
      rw [add_comm (g₁ + g₂) g₃]; exact gr.mul_mem hz ha
    have hzc : z * comm x y ∈ gr.comp (g₁ + g₂ + g₃) := by
      rw [add_comm (g₁ + g₂) g₃]; exact gr.mul_mem hz hc
    exact ⟨AddSubgroup.sub_mem _ (gr.mul_mem ha hz) hza,
           AddSubgroup.sub_mem _ (gr.mul_mem hc hz) hzc⟩
  constructor
  · intro hk i
    have hrel := RingQuot.mkAlgHom_rel k (ParaRel.pb (k := k) (I := I) (J := J) hk i i i .plus .minus .plus)
    simp only [comm, anti, map_add, map_sub, map_mul, map_intCast, ↓reduceIte,
      Sign.diff_plus_minus, Sign.diff_self, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero,
      map_ofNat] at hrel
    have hmem_lhs : comm (anti (mkPara k kind (genB k i .plus)) (mkPara k kind (genB k i .minus)))
        (mkPara k kind (genB k i .plus)) ∈
        gr.comp (deg (.b i .plus) + deg (.b i .minus) + deg (.b i .plus)) :=
      (hmul3 (hgen (.b i .plus)) (hgen (.b i .minus)) (hgen (.b i .plus))).1
    have h2eq : (2 : ParaAlg k kind I J) * mkPara k kind (genB k i .plus) =
        (2 : k) • mkPara k kind (genB k i .plus) := by rw [Algebra.smul_def, map_ofNat]
    have hmem_rhs : (2 : k) • mkPara k kind (genB k i .plus) ∈ gr.comp (deg (.b i .plus)) := by
      rw [two_smul]; exact AddSubgroup.add_mem _ (hgen (.b i .plus)) (hgen (.b i .plus))
    have hmem_lhs' : (2 : k) • mkPara k kind (genB k i .plus) ∈
        gr.comp (deg (.b i .plus) + deg (.b i .minus) + deg (.b i .plus)) := by
      rw [← h2eq, ← hrel]; exact hmem_lhs
    have hdeg := gr.disjoint hmem_lhs' hmem_rhs (two_smul_genB_ne_zero (I := I) (J := J) h2 kind i)
    have hcancel : deg (.b i .plus) + deg (.b i .minus) + deg (.b i .plus) =
        0 + deg (.b i .plus) := by rw [zero_add]; exact hdeg
    exact add_right_cancel hcancel
  · intro hk j
    have hrel := RingQuot.mkAlgHom_rel k (ParaRel.pf (k := k) (I := I) (J := J) hk j j j .plus .minus .plus)
    simp only [comm, map_sub, map_mul, map_intCast, ↓reduceIte, Sign.sqDiffHalf_plus_minus,
      Sign.sqDiffHalf_self, Int.cast_ofNat, Int.cast_zero, zero_mul, sub_zero, map_ofNat] at hrel
    have hmem_lhs : comm (comm (mkPara k kind (genF k j .plus)) (mkPara k kind (genF k j .minus)))
        (mkPara k kind (genF k j .plus)) ∈
        gr.comp (deg (.f j .plus) + deg (.f j .minus) + deg (.f j .plus)) :=
      (hmul3 (hgen (.f j .plus)) (hgen (.f j .minus)) (hgen (.f j .plus))).2
    have h2eq : (2 : ParaAlg k kind I J) * mkPara k kind (genF k j .plus) =
        (2 : k) • mkPara k kind (genF k j .plus) := by rw [Algebra.smul_def, map_ofNat]
    have hmem_rhs : (2 : k) • mkPara k kind (genF k j .plus) ∈ gr.comp (deg (.f j .plus)) := by
      rw [two_smul]; exact AddSubgroup.add_mem _ (hgen (.f j .plus)) (hgen (.f j .plus))
    have hmem_lhs' : (2 : k) • mkPara k kind (genF k j .plus) ∈
        gr.comp (deg (.f j .plus) + deg (.f j .minus) + deg (.f j .plus)) := by
      rw [← h2eq, ← hrel]; exact hmem_lhs
    have hdeg := gr.disjoint hmem_lhs' hmem_rhs (two_smul_genF_ne_zero (I := I) (J := J) h2 kind j)
    have hcancel : deg (.f j .plus) + deg (.f j .minus) + deg (.f j .plus) =
        0 + deg (.f j .plus) := by rw [zero_add]; exact hdeg
    exact add_right_cancel hcancel

section Classification

variable {k G I J : Type*} [CommRing k] [AddCommGroup G] [DecidableEq I] [DecidableEq J]

inductive BraidedTensorRel (k : Type*) [CommRing k] {G I J : Type*}
    [AddCommGroup G] [DecidableEq I] [DecidableEq J]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    FreeAlgebra k (Gen I J ⊕ Gen I J) → FreeAlgebra k (Gen I J ⊕ Gen I J) → Prop
  | interchange (a b : Gen I J) :
      BraidedTensorRel k deg θ kind
        (FreeAlgebra.ι k (Sum.inr b) * FreeAlgebra.ι k (Sum.inl a))
        (θ.val (deg b) (deg a) • (FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inr b)))
  | left_rel {x y : FreeAlgebra k (Gen I J)} (h : ParaRel k kind x y) :
      BraidedTensorRel k deg θ kind
        (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inl g)) x)
        (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inl g)) y)
  | right_rel {x y : FreeAlgebra k (Gen I J)} (h : ParaRel k kind x y) :
      BraidedTensorRel k deg θ kind
        (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inr g)) x)
        (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inr g)) y)

abbrev BraidedTensorAlg (k : Type*) [CommRing k] {G I J : Type*}
    [AddCommGroup G] [DecidableEq I] [DecidableEq J]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :=
  RingQuot (BraidedTensorRel k deg θ kind)

noncomputable abbrev mkBT (k : Type*) [CommRing k] {G I J : Type*}
    [AddCommGroup G] [DecidableEq I] [DecidableEq J]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    FreeAlgebra k (Gen I J ⊕ Gen I J) →ₐ[k] BraidedTensorAlg k deg θ kind :=
  RingQuot.mkAlgHom k (BraidedTensorRel k deg θ kind)

def HasPrimitiveBraidedCoprod (k : Type*) [CommRing k] {G I J : Type*}
    [AddCommGroup G] [DecidableEq I] [DecidableEq J]
    (kind : ParaAlgKind) (deg : Gen I J → G) (θ : Bicharacter G k) : Prop :=
  ∃ Δ : ParaAlg k kind I J →ₐ[k] BraidedTensorAlg k deg θ kind,
    ∀ g : Gen I J,
      Δ (mkPara k kind (FreeAlgebra.ι k g)) =
        mkBT k deg θ kind (FreeAlgebra.ι k (Sum.inl g)) +
        mkBT k deg θ kind (FreeAlgebra.ι k (Sum.inr g))

def BicharCompat (kind : ParaAlgKind) (deg : Gen I J → G) (θ : Bicharacter G k) : Prop :=
  match kind with
  | .PB =>
      ∀ i₁ i₂ : I, θ.val (deg (.b i₁ .plus)) (deg (.b i₂ .plus)) = -1
  | .PF =>
      ∀ j₁ j₂ : J, θ.val (deg (.f j₁ .plus)) (deg (.f j₂ .plus)) = 1
  | .PBF | .SAR =>
      (∀ i₁ i₂ : I, θ.val (deg (.b i₁ .plus)) (deg (.b i₂ .plus)) = -1) ∧
      (∀ j₁ j₂ : J, θ.val (deg (.f j₁ .plus)) (deg (.f j₂ .plus)) = 1) ∧
      (∀ (i : I) (j : J),
        θ.val (deg (.b i .plus)) (deg (.f j .plus)) = -1 ∧
        θ.val (deg (.f j .plus)) (deg (.b i .plus)) = -1)
  | .PFB | .SCR =>
      (∀ i₁ i₂ : I, θ.val (deg (.b i₁ .plus)) (deg (.b i₂ .plus)) = -1) ∧
      (∀ j₁ j₂ : J, θ.val (deg (.f j₁ .plus)) (deg (.f j₂ .plus)) = 1) ∧
      (∀ (i : I) (j : J),
        θ.val (deg (.b i .plus)) (deg (.f j .plus)) = 1 ∧
        θ.val (deg (.f j .plus)) (deg (.b i .plus)) = 1)

lemma val_b_b_all_signs {deg : Gen I J → G} {θ : Bicharacter G k}
    (hb : IsBalancedDeg deg)
    (h : ∀ i₁ i₂ : I, θ.val (deg (.b i₁ .plus)) (deg (.b i₂ .plus)) = -1)
    (i₁ i₂ : I) (ξ₁ ξ₂ : Sign) :
    θ.val (deg (.b i₁ ξ₁)) (deg (.b i₂ ξ₂)) = -1 := by
  cases ξ₁ <;> cases ξ₂
  · exact h i₁ i₂
  · rw [hb.deg_b_minus]; exact θ.val_neg_right_of_neg_one (h i₁ i₂)
  · rw [hb.deg_b_minus]; exact θ.val_neg_left_of_neg_one (h i₁ i₂)
  · rw [hb.deg_b_minus, hb.deg_b_minus]
    exact θ.val_neg_left_of_neg_one (θ.val_neg_right_of_neg_one (h i₁ i₂))

lemma val_f_f_all_signs {deg : Gen I J → G} {θ : Bicharacter G k}
    (hb : IsBalancedDeg deg)
    (h : ∀ j₁ j₂ : J, θ.val (deg (.f j₁ .plus)) (deg (.f j₂ .plus)) = 1)
    (j₁ j₂ : J) (η₁ η₂ : Sign) :
    θ.val (deg (.f j₁ η₁)) (deg (.f j₂ η₂)) = 1 := by
  cases η₁ <;> cases η₂
  · exact h j₁ j₂
  · rw [hb.deg_f_minus]; exact θ.val_neg_right_of_one (h j₁ j₂)
  · rw [hb.deg_f_minus]; exact θ.val_neg_left_of_one (h j₁ j₂)
  · rw [hb.deg_f_minus, hb.deg_f_minus]
    exact θ.val_neg_left_of_one (θ.val_neg_right_of_one (h j₁ j₂))

lemma val_bf_all_signs_neg {deg : Gen I J → G} {θ : Bicharacter G k}
    (hb : IsBalancedDeg deg)
    (h : ∀ (i : I) (j : J),
      θ.val (deg (.b i .plus)) (deg (.f j .plus)) = -1 ∧
      θ.val (deg (.f j .plus)) (deg (.b i .plus)) = -1)
    (i : I) (j : J) (ξ η : Sign) :
    θ.val (deg (.b i ξ)) (deg (.f j η)) = -1 ∧ θ.val (deg (.f j η)) (deg (.b i ξ)) = -1 := by
  constructor
  · cases ξ <;> cases η
    · exact (h i j).1
    · rw [hb.deg_f_minus]; exact θ.val_neg_right_of_neg_one (h i j).1
    · rw [hb.deg_b_minus]; exact θ.val_neg_left_of_neg_one (h i j).1
    · rw [hb.deg_b_minus, hb.deg_f_minus]
      exact θ.val_neg_left_of_neg_one (θ.val_neg_right_of_neg_one (h i j).1)
  · cases ξ <;> cases η
    · exact (h i j).2
    · rw [hb.deg_f_minus]; exact θ.val_neg_left_of_neg_one (h i j).2
    · rw [hb.deg_b_minus]; exact θ.val_neg_right_of_neg_one (h i j).2
    · rw [hb.deg_f_minus, hb.deg_b_minus]
      exact θ.val_neg_left_of_neg_one (θ.val_neg_right_of_neg_one (h i j).2)

lemma val_bf_all_signs_pos {deg : Gen I J → G} {θ : Bicharacter G k}
    (hb : IsBalancedDeg deg)
    (h : ∀ (i : I) (j : J),
      θ.val (deg (.b i .plus)) (deg (.f j .plus)) = 1 ∧
      θ.val (deg (.f j .plus)) (deg (.b i .plus)) = 1)
    (i : I) (j : J) (ξ η : Sign) :
    θ.val (deg (.b i ξ)) (deg (.f j η)) = 1 ∧ θ.val (deg (.f j η)) (deg (.b i ξ)) = 1 := by
  constructor
  · cases ξ <;> cases η
    · exact (h i j).1
    · rw [hb.deg_f_minus]; exact θ.val_neg_right_of_one (h i j).1
    · rw [hb.deg_b_minus]; exact θ.val_neg_left_of_one (h i j).1
    · rw [hb.deg_b_minus, hb.deg_f_minus]
      exact θ.val_neg_left_of_one (θ.val_neg_right_of_one (h i j).1)
  · cases ξ <;> cases η
    · exact (h i j).2
    · rw [hb.deg_f_minus]; exact θ.val_neg_left_of_one (h i j).2
    · rw [hb.deg_b_minus]; exact θ.val_neg_right_of_one (h i j).2
    · rw [hb.deg_f_minus, hb.deg_b_minus]
      exact θ.val_neg_left_of_one (θ.val_neg_right_of_one (h i j).2)

lemma braided_anti_prim {R : Type*} [Ring R] (l₁ r₁ l₂ r₂ : R)
    (h12 : r₁ * l₂ = -(l₂ * r₁)) (h21 : r₂ * l₁ = -(l₁ * r₂)) :
    anti (l₁ + r₁) (l₂ + r₂) = anti l₁ l₂ + anti r₁ r₂ := by
  simp only [anti]
  calc (l₁ + r₁) * (l₂ + r₂) + (l₂ + r₂) * (l₁ + r₁)
      = l₁ * l₂ + l₁ * r₂ + r₁ * l₂ + r₁ * r₂ +
        l₂ * l₁ + l₂ * r₁ + r₂ * l₁ + r₂ * r₁ := by noncomm_ring
    _ = l₁ * l₂ + l₁ * r₂ + -(l₂ * r₁) + r₁ * r₂ +
        l₂ * l₁ + l₂ * r₁ + -(l₁ * r₂) + r₂ * r₁ := by rw [h12, h21]
    _ = (l₁ * l₂ + l₂ * l₁) + (r₁ * r₂ + r₂ * r₁) := by abel

lemma braided_comm_prim {R : Type*} [Ring R] (l₁ r₁ l₂ r₂ : R)
    (h12 : r₁ * l₂ = l₂ * r₁) (h21 : r₂ * l₁ = l₁ * r₂) :
    comm (l₁ + r₁) (l₂ + r₂) = comm l₁ l₂ + comm r₁ r₂ := by
  simp only [comm]
  calc (l₁ + r₁) * (l₂ + r₂) - (l₂ + r₂) * (l₁ + r₁)
      = l₁ * l₂ + l₁ * r₂ + r₁ * l₂ + r₁ * r₂ -
        (l₂ * l₁ + l₂ * r₁ + r₂ * l₁ + r₂ * r₁) := by noncomm_ring
    _ = l₁ * l₂ + l₁ * r₂ + l₂ * r₁ + r₁ * r₂ -
        (l₂ * l₁ + l₂ * r₁ + l₁ * r₂ + r₂ * r₁) := by rw [h12, h21]
    _ = (l₁ * l₂ - l₂ * l₁) + (r₁ * r₂ - r₂ * r₁) := by abel

/-- **Theorem 4.2 (Sufficiency for ALL Six Paraparticle Algebras)**. -/
theorem braided_coprod_of_compat (kind : ParaAlgKind) (deg : Gen I J → G)
    (θ : Bicharacter G k) (hb : IsBalancedDeg deg) (hc : BicharCompat kind deg θ) :
    HasPrimitiveBraidedCoprod k kind deg θ := by
  let L : FreeAlgebra k (Gen I J) →ₐ[k] BraidedTensorAlg k deg θ kind :=
    (mkBT k deg θ kind).comp (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inl g)))
  let R : FreeAlgebra k (Gen I J) →ₐ[k] BraidedTensorAlg k deg θ kind :=
    (mkBT k deg θ kind).comp (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inr g)))
  let Δfree : FreeAlgebra k (Gen I J) →ₐ[k] BraidedTensorAlg k deg θ kind :=
    FreeAlgebra.lift k (fun g => L (FreeAlgebra.ι k g) + R (FreeAlgebra.ι k g))
  have hint : ∀ a b : Gen I J,
      R (FreeAlgebra.ι k b) * L (FreeAlgebra.ι k a) =
        θ.val (deg b) (deg a) • (L (FreeAlgebra.ι k a) * R (FreeAlgebra.ι k b)) := by
    intro a b
    have h := RingQuot.mkAlgHom_rel k (BraidedTensorRel.interchange (k := k) (deg := deg) (θ := θ) (kind := kind) a b)
    simpa only [L, R, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, map_mul, map_smul] using h
  have hRL_neg : ∀ a b : Gen I J, θ.val (deg b) (deg a) = -1 →
      R (FreeAlgebra.ι k b) * L (FreeAlgebra.ι k a) = -(L (FreeAlgebra.ι k a) * R (FreeAlgebra.ι k b)) := by
    intro a b hq; rw [hint a b, hq]; module
  have hRL_pos : ∀ a b : Gen I J, θ.val (deg b) (deg a) = 1 →
      R (FreeAlgebra.ι k b) * L (FreeAlgebra.ι k a) = L (FreeAlgebra.ι k a) * R (FreeAlgebra.ι k b) := by
    intro a b hq; rw [hint a b, hq, one_smul]
  have hRL2 : ∀ a b c : Gen I J, ∀ qac qbc : k,
      θ.val (deg c) (deg a) = qac → θ.val (deg c) (deg b) = qbc →
      R (FreeAlgebra.ι k c) * (L (FreeAlgebra.ι k a) * L (FreeAlgebra.ι k b)) =
        (qac * qbc) • ((L (FreeAlgebra.ι k a) * L (FreeAlgebra.ι k b)) * R (FreeAlgebra.ι k c)) := by
    intro a b c qac qbc ha hbq
    calc R (FreeAlgebra.ι k c) * (L (FreeAlgebra.ι k a) * L (FreeAlgebra.ι k b))
        = (R (FreeAlgebra.ι k c) * L (FreeAlgebra.ι k a)) * L (FreeAlgebra.ι k b) := by rw [mul_assoc]
      _ = (qac • (L (FreeAlgebra.ι k a) * R (FreeAlgebra.ι k c))) * L (FreeAlgebra.ι k b) := by
          rw [hint a c, ha]
      _ = qac • (L (FreeAlgebra.ι k a) * (R (FreeAlgebra.ι k c) * L (FreeAlgebra.ι k b))) := by
          simp [smul_mul_assoc, mul_assoc]
      _ = qac • (L (FreeAlgebra.ι k a) * (qbc • (L (FreeAlgebra.ι k b) * R (FreeAlgebra.ι k c)))) := by
          rw [hint b c, hbq]
      _ = (qac * qbc) • ((L (FreeAlgebra.ι k a) * L (FreeAlgebra.ι k b)) * R (FreeAlgebra.ι k c)) := by
          simp [mul_smul_comm, smul_smul, mul_assoc]
  have hR2L : ∀ a b c : Gen I J, ∀ qac qbc : k,
      θ.val (deg a) (deg c) = qac → θ.val (deg b) (deg c) = qbc →
      (R (FreeAlgebra.ι k a) * R (FreeAlgebra.ι k b)) * L (FreeAlgebra.ι k c) =
        (qac * qbc) • (L (FreeAlgebra.ι k c) * (R (FreeAlgebra.ι k a) * R (FreeAlgebra.ι k b))) := by
    intro a b c qac qbc ha hbq
    calc (R (FreeAlgebra.ι k a) * R (FreeAlgebra.ι k b)) * L (FreeAlgebra.ι k c)
        = R (FreeAlgebra.ι k a) * (R (FreeAlgebra.ι k b) * L (FreeAlgebra.ι k c)) := by rw [mul_assoc]
      _ = R (FreeAlgebra.ι k a) * (qbc • (L (FreeAlgebra.ι k c) * R (FreeAlgebra.ι k b))) := by
          rw [hint c b, hbq]
      _ = qbc • ((R (FreeAlgebra.ι k a) * L (FreeAlgebra.ι k c)) * R (FreeAlgebra.ι k b)) := by
          simp [mul_smul_comm, mul_assoc]
      _ = qbc • ((qac • (L (FreeAlgebra.ι k c) * R (FreeAlgebra.ι k a))) * R (FreeAlgebra.ι k b)) := by
          rw [hint c a, ha]
      _ = (qac * qbc) • (L (FreeAlgebra.ι k c) * (R (FreeAlgebra.ι k a) * R (FreeAlgebra.ι k b))) := by
          simp [smul_mul_assoc, smul_smul, mul_assoc, mul_comm qbc qac]
  have h_ca : ∀ a b c : Gen I J,
      θ.val (deg a) (deg b) = -1 → θ.val (deg b) (deg a) = -1 →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = 1 →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = 1 →
      comm (anti (Δfree (FreeAlgebra.ι k a)) (Δfree (FreeAlgebra.ι k b))) (Δfree (FreeAlgebra.ι k c)) =
        L (comm (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c)) +
        R (comm (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c)) := by
    intro a b c hab hba habc hcab
    simp only [Δfree, FreeAlgebra.lift_ι_apply]
    rw [braided_anti_prim _ _ _ _ (hRL_neg b a hab) (hRL_neg a b hba)]
    rw [braided_comm_prim]
    · simp only [map_sub, map_add, map_mul, comm, anti]
    · simp only [anti, add_mul, mul_add]
      rw [hR2L a b c _ _ rfl rfl, hR2L b a c _ _ rfl rfl, habc, mul_comm (θ.val (deg b) (deg c)),
        habc, one_smul, one_smul]
    · simp only [anti, mul_add, add_mul]
      rw [hRL2 a b c _ _ rfl rfl, hRL2 b a c _ _ rfl rfl, hcab, mul_comm (θ.val (deg c) (deg b)),
        hcab, one_smul, one_smul]
  have h_cc : ∀ a b c : Gen I J,
      θ.val (deg a) (deg b) = 1 → θ.val (deg b) (deg a) = 1 →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = 1 →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = 1 →
      comm (comm (Δfree (FreeAlgebra.ι k a)) (Δfree (FreeAlgebra.ι k b))) (Δfree (FreeAlgebra.ι k c)) =
        L (comm (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c)) +
        R (comm (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c)) := by
    intro a b c hab hba habc hcab
    simp only [Δfree, FreeAlgebra.lift_ι_apply]
    rw [braided_comm_prim _ _ _ _ (hRL_pos b a hab) (hRL_pos a b hba)]
    rw [braided_comm_prim]
    · simp only [map_sub, map_mul, comm]
    · simp only [comm, sub_mul, mul_sub]
      rw [hR2L a b c _ _ rfl rfl, hR2L b a c _ _ rfl rfl, habc, mul_comm (θ.val (deg b) (deg c)),
        habc, one_smul, one_smul]
    · simp only [comm, mul_sub, sub_mul]
      rw [hRL2 a b c _ _ rfl rfl, hRL2 b a c _ _ rfl rfl, hcab, mul_comm (θ.val (deg c) (deg b)),
        hcab, one_smul, one_smul]
  have h_aa : ∀ a b c : Gen I J,
      θ.val (deg a) (deg b) = -1 → θ.val (deg b) (deg a) = -1 →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = -1 →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = -1 →
      anti (anti (Δfree (FreeAlgebra.ι k a)) (Δfree (FreeAlgebra.ι k b))) (Δfree (FreeAlgebra.ι k c)) =
        L (anti (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c)) +
        R (anti (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c)) := by
    intro a b c hab hba habc hcab
    simp only [Δfree, FreeAlgebra.lift_ι_apply]
    rw [braided_anti_prim _ _ _ _ (hRL_neg b a hab) (hRL_neg a b hba)]
    rw [braided_anti_prim]
    · simp only [map_add, map_mul, anti]
    · simp only [anti, add_mul, mul_add]
      rw [hR2L a b c _ _ rfl rfl, hR2L b a c _ _ rfl rfl, habc, mul_comm (θ.val (deg b) (deg c)),
        habc]; module
    · simp only [anti, mul_add, add_mul]
      rw [hRL2 a b c _ _ rfl rfl, hRL2 b a c _ _ rfl rfl, hcab, mul_comm (θ.val (deg c) (deg b)),
        hcab]; module
  have h_ac : ∀ a b c : Gen I J,
      θ.val (deg a) (deg b) = 1 → θ.val (deg b) (deg a) = 1 →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = -1 →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = -1 →
      anti (comm (Δfree (FreeAlgebra.ι k a)) (Δfree (FreeAlgebra.ι k b))) (Δfree (FreeAlgebra.ι k c)) =
        L (anti (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c)) +
        R (anti (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c)) := by
    intro a b c hab hba habc hcab
    simp only [Δfree, FreeAlgebra.lift_ι_apply]
    rw [braided_comm_prim _ _ _ _ (hRL_pos b a hab) (hRL_pos a b hba)]
    rw [braided_anti_prim]
    · simp only [map_sub, map_add, map_mul, comm, anti]
    · simp only [comm, sub_mul, mul_sub]
      rw [hR2L a b c _ _ rfl rfl, hR2L b a c _ _ rfl rfl, habc, mul_comm (θ.val (deg b) (deg c)),
        habc]; module
    · simp only [comm, mul_sub, sub_mul]
      rw [hRL2 a b c _ _ rfl rfl, hRL2 b a c _ _ rfl rfl, hcab, mul_comm (θ.val (deg c) (deg b)),
        hcab]; module
  have hL_rel : ∀ {x y}, ParaRel k kind x y → L x = L y := fun h =>
    RingQuot.mkAlgHom_rel k (BraidedTensorRel.left_rel (deg := deg) (θ := θ) (kind := kind) h)
  have hR_rel : ∀ {x y}, ParaRel k kind x y → R x = R y := fun h =>
    RingQuot.mkAlgHom_rel k (BraidedTensorRel.right_rel (deg := deg) (θ := θ) (kind := kind) h)
  have hΔ_lin : ∀ (c : ℤ) (g : Gen I J),
      Δfree ((c : FreeAlgebra k (Gen I J)) * FreeAlgebra.ι k g) =
        L ((c : FreeAlgebra k (Gen I J)) * FreeAlgebra.ι k g) +
        R ((c : FreeAlgebra k (Gen I J)) * FreeAlgebra.ι k g) := by
    intro c g
    simp only [Δfree, map_mul, map_intCast, FreeAlgebra.lift_ι_apply, mul_add]
  have hBB : kind ≠ .PF → ∀ i₁ i₂ ξ₁ ξ₂, θ.val (deg (.b i₁ ξ₁)) (deg (.b i₂ ξ₂)) = -1 := by
    intro hk i₁ i₂ ξ₁ ξ₂
    cases kind <;> simp only [BicharCompat] at hc
    · exact val_b_b_all_signs hb hc i₁ i₂ ξ₁ ξ₂
    · exact absurd rfl hk
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
  have hFF : kind ≠ .PB → ∀ j₁ j₂ η₁ η₂, θ.val (deg (.f j₁ η₁)) (deg (.f j₂ η₂)) = 1 := by
    intro hk j₁ j₂ η₁ η₂
    cases kind <;> simp only [BicharCompat] at hc
    · exact absurd rfl hk
    · exact val_f_f_all_signs hb hc j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
  refine ⟨RingQuot.liftAlgHom k ⟨Δfree, ?_⟩, ?_⟩
  · intro x y hrel
    cases hrel with
    | pb hk i j l ξ η ε =>
      have hlhs : Δfree (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε)) =
          L (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε)) +
          R (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε)) := by
        have h := h_ca (.b i ξ) (.b j η) (.b l ε) (hBB hk i j ξ η) (hBB hk j i η ξ)
          (by rw [hBB hk i l ξ ε, hBB hk j l η ε]; norm_num)
          (by rw [hBB hk l i ε ξ, hBB hk l j ε η]; norm_num)
        simpa only [comm, anti, map_sub, map_add, map_mul, genB] using h
      rw [hlhs, hL_rel (ParaRel.pb hk i j l ξ η ε), hR_rel (ParaRel.pb hk i j l ξ η ε)]
      simp only [map_add, apply_ite Δfree, apply_ite L, apply_ite R, map_zero, hΔ_lin]
      by_cases h1 : j = l <;> by_cases h2 : i = l <;> simp [h1, h2] <;> abel
    | pf hk i j l ξ η ε =>
      have hlhs : Δfree (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε)) =
          L (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε)) +
          R (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε)) := by
        have h := h_cc (.f i ξ) (.f j η) (.f l ε) (hFF hk i j ξ η) (hFF hk j i η ξ)
          (by rw [hFF hk i l ξ ε, hFF hk j l η ε]; norm_num)
          (by rw [hFF hk l i ε ξ, hFF hk l j ε η]; norm_num)
        simpa only [comm, map_sub, map_mul, genF] using h
      rw [hlhs, hL_rel (ParaRel.pf hk i j l ξ η ε), hR_rel (ParaRel.pf hk i j l ξ η ε)]
      simp only [map_sub, apply_ite Δfree, apply_ite L, apply_ite R, map_zero, hΔ_lin]
      by_cases h1 : j = l <;> by_cases h2 : i = l <;> simp [h1, h2] <;> abel
    | pbf_mixed1 hk u l m ξ η ε =>
      subst hk
      have hbf := val_bf_all_signs_neg hb hc.2.2
      have hbb := val_b_b_all_signs hb hc.1
      have hlhs : Δfree (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε)) =
          L (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε)) +
          R (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε)) := by
        have h := h_ca (.f u ξ) (.b l η) (.b m ε) (hbf l u η ξ).2 (hbf l u η ξ).1
          (by rw [(hbf m u ε ξ).2, hbb l m η ε]; norm_num)
          (by rw [(hbf m u ε ξ).1, hbb m l ε η]; norm_num)
        simpa only [comm, anti, map_sub, map_add, map_mul, genB, genF] using h
      rw [hlhs, hL_rel (ParaRel.pbf_mixed1 rfl u l m ξ η ε),
          hR_rel (ParaRel.pbf_mixed1 rfl u l m ξ η ε)]
      by_cases hlm : l = m <;> simp [hlm, hΔ_lin]
    | pbf_mixed2 hk u l m ξ η ε =>
      subst hk
      have hbf := val_bf_all_signs_neg hb hc.2.2
      have hff := val_f_f_all_signs hb hc.2.1
      have hlhs : Δfree (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε)) =
          L (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε)) +
          R (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε)) := by
        have h := h_aa (.b u ξ) (.f l η) (.f m ε) (hbf u l ξ η).1 (hbf u l ξ η).2
          (by rw [(hbf u m ξ ε).1, hff l m η ε]; norm_num)
          (by rw [(hbf u m ξ ε).2, hff m l ε η]; norm_num)
        simpa only [anti, map_add, map_mul, genB, genF] using h
      rw [hlhs, hL_rel (ParaRel.pbf_mixed2 rfl u l m ξ η ε),
          hR_rel (ParaRel.pbf_mixed2 rfl u l m ξ η ε)]
      by_cases hlm : l = m <;> simp [hlm, hΔ_lin]
    | pfb_mixed1 hk u l m ξ η ε =>
      subst hk
      have hbf := val_bf_all_signs_pos hb hc.2.2
      have hbb := val_b_b_all_signs hb hc.1
      have hlhs : Δfree (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε)) =
          L (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε)) +
          R (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε)) := by
        have h := h_ac (.f u ξ) (.b l η) (.b m ε) (hbf l u η ξ).2 (hbf l u η ξ).1
          (by rw [(hbf m u ε ξ).2, hbb l m η ε]; norm_num)
          (by rw [(hbf m u ε ξ).1, hbb m l ε η]; norm_num)
        simpa only [comm, anti, map_sub, map_add, map_mul, genB, genF] using h
      rw [hlhs, hL_rel (ParaRel.pfb_mixed1 rfl u l m ξ η ε),
          hR_rel (ParaRel.pfb_mixed1 rfl u l m ξ η ε)]
      by_cases hlm : l = m <;> simp [hlm, hΔ_lin]
    | pfb_mixed2 hk u l m ξ η ε =>
      subst hk
      have hbf := val_bf_all_signs_pos hb hc.2.2
      have hff := val_f_f_all_signs hb hc.2.1
      have hlhs : Δfree (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε)) =
          L (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε)) +
          R (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε)) := by
        have h := h_cc (.b u ξ) (.f l η) (.f m ε) (hbf u l ξ η).1 (hbf u l ξ η).2
          (by rw [(hbf u m ξ ε).1, hff l m η ε]; norm_num)
          (by rw [(hbf u m ξ ε).2, hff m l ε η]; norm_num)
        simpa only [comm, map_sub, map_mul, genB, genF] using h
      rw [hlhs, hL_rel (ParaRel.pfb_mixed2 rfl u l m ξ η ε),
          hR_rel (ParaRel.pfb_mixed2 rfl u l m ξ η ε)]
      by_cases hlm : l = m <;> simp [hlm, hΔ_lin]
    | scr_mixed hk i j ξ η =>
      subst hk
      have hbf := val_bf_all_signs_pos hb hc.2.2
      have hlhs : Δfree (comm (genB k i ξ) (genF k j η)) =
          L (comm (genB k i ξ) (genF k j η)) + R (comm (genB k i ξ) (genF k j η)) := by
        have h := braided_comm_prim (L (genB k i ξ)) (R (genB k i ξ))
          (L (genF k j η)) (R (genF k j η))
          (hRL_pos (.f j η) (.b i ξ) (hbf i j ξ η).1)
          (hRL_pos (.b i ξ) (.f j η) (hbf i j ξ η).2)
        simpa only [comm, map_sub, map_mul, Δfree, genB, genF, FreeAlgebra.lift_ι_apply] using h
      rw [hlhs, hL_rel (ParaRel.scr_mixed rfl i j ξ η), hR_rel (ParaRel.scr_mixed rfl i j ξ η)]
      simp
    | sar_mixed hk i j ξ η =>
      subst hk
      have hbf := val_bf_all_signs_neg hb hc.2.2
      have hlhs : Δfree (anti (genB k i ξ) (genF k j η)) =
          L (anti (genB k i ξ) (genF k j η)) + R (anti (genB k i ξ) (genF k j η)) := by
        have h := braided_anti_prim (L (genB k i ξ)) (R (genB k i ξ))
          (L (genF k j η)) (R (genF k j η))
          (hRL_neg (.f j η) (.b i ξ) (hbf i j ξ η).1)
          (hRL_neg (.b i ξ) (.f j η) (hbf i j ξ η).2)
        simpa only [anti, map_add, map_mul, Δfree, genB, genF, FreeAlgebra.lift_ι_apply] using h
      rw [hlhs, hL_rel (ParaRel.sar_mixed rfl i j ξ η), hR_rel (ParaRel.sar_mixed rfl i j ξ η)]
      simp
  · intro g
    simp [Δfree, L, R]

end Classification

/-! ### Exact `G`-Graded Braided Tensor Representation `ρ₁ ⊗_θ ρ₁` & Fast Necessity Proof -/

section FockTensorRep

variable {k G I J : Type*} [CommRing k] [AddCommGroup G] [DecidableEq I] [LinearOrder J]

def fullStateDeg (deg : Gen I J → G) (s : FullFockState I J) : G :=
  s.1.sum (fun i c => (c : ℤ) • deg (.b i .plus)) + ∑ j ∈ s.2, deg (.f j .plus)

lemma fullStateDeg_single_boson (deg : Gen I J → G) (i : I) :
    fullStateDeg deg (Finsupp.single i 1, ∅) = deg (.b i .plus) := by
  simp [fullStateDeg]

lemma fullStateDeg_single_fermion (deg : Gen I J → G) (j : J) :
    fullStateDeg deg (0, {j}) = deg (.f j .plus) := by
  simp [fullStateDeg]

lemma fullStateDeg_vac (deg : Gen I J → G) :
    fullStateDeg deg (0, ∅) = 0 := by
  simp [fullStateDeg]

lemma fullStGen_deg_shift (antiMix : Bool)
    (deg : Gen I J → G) (hb : IsBalancedDeg deg) (g : Gen I J)
    (s : FullFockState I J) (c : k) (s' : FullFockState I J)
    (hstep : (fullStGen (k := k) antiMix g).step s = some (c, s')) :
    fullStateDeg deg s = fullStateDeg deg s' + deg g := by
  rcases s with ⟨n, m⟩
  cases g with
  | b i sg =>
    cases sg
    · simp only [fullStGen, fullStB] at hstep
      by_cases h0 : n i = 0
      · simp [h0] at hstep
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩
        have hadd : (n - Finsupp.single i 1) + Finsupp.single i 1 = n := by
          ext x; by_cases hx : x = i
          · subst hx; simp [Finsupp.single_apply]; omega
          · simp [hx, Finsupp.single_apply]
        simp only [fullStateDeg]
        conv_lhs => rw [← hadd]
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
        simp; abel
    · simp only [fullStGen, fullStB, Option.some.injEq] at hstep
      rcases hstep with ⟨_, rfl⟩
      simp only [fullStateDeg]
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
      simp [hb.deg_b_minus i]; abel
  | f j sg =>
    cases sg
    · simp only [fullStGen, fullStF] at hstep
      by_cases hmem : j ∈ m
      · simp only [hmem, ↓reduceIte, Option.some.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩
        simp only [fullStateDeg]
        rw [← Finset.sum_erase_add m (fun x => deg (.f x .plus)) hmem]
        abel
      · simp [hmem] at hstep
    · simp only [fullStGen, fullStF] at hstep
      by_cases hmem : j ∈ m
      · simp [hmem] at hstep
      · simp only [hmem, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        rcases hstep with ⟨_, rfl⟩
        simp only [fullStateDeg]
        rw [Finset.sum_insert hmem, hb.deg_f_minus j]
        abel

noncomputable def fockBraidedTensorRep (kind : ParaAlgKind)
    (deg : Gen I J → G) (θ : Bicharacter G k) (hb : IsBalancedDeg deg) :
    BraidedTensorAlg k deg θ kind →ₐ[k] Module.End k (FullFockTensor k I J) := by
  let stDeg := fullStateDeg deg
  let genOp : Gen I J ⊕ Gen I J → Module.End k (FullFockTensor k I J) :=
    Sum.elim
      (fun g => (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).leftEnd)
      (fun g => (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).rightEnd θ stDeg (deg g))
  let F : FreeAlgebra k (Gen I J ⊕ Gen I J) →ₐ[k] Module.End k (FullFockTensor k I J) :=
    FreeAlgebra.lift k genOp
  let embL : Module.End k (FullFockSpace k I J) →ₐ[k] Module.End k (FullFockTensor k I J) :=
    { toFun := fun T =>
        { toFun := fun f p => T (fun s₁ => f (s₁, p.2)) p.1
          map_add' := fun f g => by ext ⟨s₁, s₂⟩; exact congr_fun (T.map_add _ _) s₁
          map_smul' := fun r f => by ext ⟨s₁, s₂⟩; exact congr_fun (T.map_smul r _) s₁ }
      map_one' := by ext f ⟨s₁, s₂⟩; rfl
      map_mul' := fun S T => by ext f ⟨s₁, s₂⟩; rfl
      map_zero' := by ext f ⟨s₁, s₂⟩; rfl
      map_add' := fun S T => by ext f ⟨s₁, s₂⟩; rfl
      commutes' := fun r => by ext f ⟨s₁, s₂⟩; simp [Algebra.algebraMap_eq_smul_one] }
  have hL_eq : ∀ x : FreeAlgebra k (Gen I J),
      F (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inl g)) x) =
        embL (FreeAlgebra.lift k (fun g => (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).toEnd) x) := by
    intro x
    have hcomp : F.comp (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inl g))) =
        embL.comp (FreeAlgebra.lift k (fun g => (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).toEnd)) := by
      apply FreeAlgebra.hom_ext; ext g f ⟨s₁, s₂⟩
      simp [F, genOp, embL, FullStencil.leftEnd, FullStencil.toEnd]
    exact AlgHom.congr_fun hcomp x
  have hR_eval : ∀ (x : FreeAlgebra k (Gen I J)) (f : FullFockTensor k I J) (s₁ s₂ : FullFockState I J),
      F (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inr g)) x) f (s₁, s₂) =
        FreeAlgebra.lift k (fun g => θ.val (deg g) (stDeg s₁) •
          (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).toEnd) x (fun s₂' => f (s₁, s₂')) s₂ := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro f s₁ s₂
      simp [F, Algebra.algebraMap_eq_smul_one]
    | grade1 g =>
      intro f s₁ s₂
      simp only [F, genOp, FreeAlgebra.lift_ι_apply, Sum.elim_inr, FullStencil.rightEnd,
        FullStencil.toEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        Pi.smul_apply, smul_eq_mul]
      cases h : (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).step s₂ with
      | none => simp [h]
      | some p => simp [h, mul_assoc]
    | mul a b iha ihb =>
      intro f s₁ s₂
      simp only [map_mul, Module.End.mul_apply]
      rw [iha, show (fun s₂' => F (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inr g)) b) f (s₁, s₂')) =
        (FreeAlgebra.lift k (fun g => θ.val (deg g) (stDeg s₁) •
          (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).toEnd) b (fun s₂' => f (s₁, s₂'))) from
        funext fun s₂' => ihb f s₁ s₂']
    | add a b iha ihb =>
      intro f s₁ s₂
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, iha, ihb]
  refine RingQuot.liftAlgHom k ⟨F, ?_⟩
  intro x y hrel
  cases hrel with
  | interchange a b =>
    simp only [F, map_mul, map_smul, FreeAlgebra.lift_ι_apply, genOp, Sum.elim_inl, Sum.elim_inr]
    exact FullStencil.rightEnd_mul_leftEnd θ stDeg (deg a) (deg b)
      (fullStGen (k := k) (I := I) (J := J) (usesWas kind) a)
      (fullStGen (k := k) (I := I) (J := J) (usesWas kind) b)
      (fullStGen_deg_shift (k := k) (usesWas kind) deg hb a)
  | left_rel hr =>
    rw [hL_eq, hL_eq]
    have h1 := RingQuot.mkAlgHom_rel k hr
    have h2 := congrArg (fockRep (k := k) (I := I) (J := J) kind) h1
    simp only [fockRep, RingQuot.liftAlgHom_mkAlgHom_apply] at h2
    exact congrArg embL h2
  | @right_rel x y hr =>
    ext f ⟨s₁, s₂⟩
    rw [hR_eval, hR_eval]
    let tB : I → Sign → Module.End k (FullFockSpace k I J) :=
      fun i sg => θ.val (deg (.b i sg)) (stDeg s₁) • (fullStB (k := k) (J := J) (usesWas kind) i sg).toEnd
    let tF : J → Sign → Module.End k (FullFockSpace k I J) :=
      fun j sg => θ.val (deg (.f j sg)) (stDeg s₁) • (fullStF (k := k) (I := I) j sg).toEnd
    have htB_ccr : ∀ i j ξ η, comm (tB i ξ) (tB j η) =
        if i = j then (match ξ, η with | .minus, .plus => 1 | .plus, .minus => -1 | _, _ => 0) else 0 := by
      intro i j ξ η
      have hcomm : comm (tB i ξ) (tB j η) =
          (θ.val (deg (.b i ξ)) (stDeg s₁) * θ.val (deg (.b j η)) (stDeg s₁)) •
            comm (fullStB (k := k) (J := J) (usesWas kind) i ξ).toEnd (fullStB (usesWas kind) j η).toEnd := by
        simp only [comm, tB, smul_mul_smul_comm, smul_sub, mul_comm]
      rw [hcomm, fullStB_ccr]
      by_cases hij : i = j
      · subst hij; cases ξ <;> cases η <;> simp [hb.deg_b_minus i]
      · simp [hij]
    have htF_car : ∀ i j ξ η, anti (tF i ξ) (tF j η) =
        if i = j then (match ξ, η with | .minus, .plus => 1 | .plus, .minus => 1 | _, _ => 0) else 0 := by
      intro i j ξ η
      have hanti : anti (tF i ξ) (tF j η) =
          (θ.val (deg (.f i ξ)) (stDeg s₁) * θ.val (deg (.f j η)) (stDeg s₁)) •
            anti (fullStF (k := k) (I := I) i ξ).toEnd (fullStF j η).toEnd := by
        simp only [anti, tF, smul_mul_smul_comm, smul_add, mul_comm]
      rw [hanti, fullStF_car]
      by_cases hij : i = j
      · subst hij; cases ξ <;> cases η <;> simp [hb.deg_f_minus i]
      · simp [hij]
    have htBF_comm : usesWas kind = false → ∀ i j ξ η, comm (tB i ξ) (tF j η) = 0 := by
      intro hu i j ξ η
      have hc : comm (tB i ξ) (tF j η) =
          (θ.val (deg (.b i ξ)) (stDeg s₁) * θ.val (deg (.f j η)) (stDeg s₁)) •
            comm (fullStB (k := k) (J := J) false i ξ).toEnd (fullStF j η).toEnd := by
        simp only [comm, tB, tF, hu, smul_mul_smul_comm, smul_sub, mul_comm]
      rw [hc, fullStBF_comm, smul_zero]
    have htBF_anti : usesWas kind = true → ∀ i j ξ η, anti (tB i ξ) (tF j η) = 0 := by
      intro hu i j ξ η
      have ha : anti (tB i ξ) (tF j η) =
          (θ.val (deg (.b i ξ)) (stDeg s₁) * θ.val (deg (.f j η)) (stDeg s₁)) •
            anti (fullStB (k := k) (J := J) true i ξ).toEnd (fullStF j η).toEnd := by
        simp only [anti, tB, tF, hu, smul_mul_smul_comm, smul_add, mul_comm]
      rw [ha, fullStBF_anti, smul_zero]
    let T := FreeAlgebra.lift k (fun g => θ.val (deg g) (stDeg s₁) •
      (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).toEnd)
    have hT_eq : T x = T y := by
      have hTb : ∀ i s, T (genB k i s) = tB i s := fun i s => by simp [T, genB, fullStGen, tB]
      have hTf : ∀ j s, T (genF k j s) = tF j s := fun j s => by simp [T, genF, fullStGen, tF]
      cases hr with
      | pb _ i j l ξ η ε =>
        have h := ccr_implies_pb tB htB_ccr i j l ξ η ε
        simpa only [comm, anti, map_sub, map_add, apply_ite T, map_mul, map_intCast, map_zero,
          hTb] using h
      | pf _ i j l ξ η ε =>
        have h := car_implies_pf tF htF_car i j l ξ η ε
        simpa only [comm, map_sub, apply_ite T, map_mul, map_intCast, map_zero, hTf] using h
      | pbf_mixed1 hk u l m ξ η ε =>
        subst hk
        have h := (ws_implies_pbf tB tF htB_ccr htF_car (htBF_comm rfl)).1 u l m ξ η ε
        simpa only [comm, anti, map_sub, map_add, apply_ite T, map_mul, map_intCast, map_zero,
          hTb, hTf] using h
      | pbf_mixed2 hk u l m ξ η ε =>
        subst hk
        have h := (ws_implies_pbf tB tF htB_ccr htF_car (htBF_comm rfl)).2 u l m ξ η ε
        simpa only [anti, map_add, apply_ite T, map_mul, map_intCast, map_zero, hTb, hTf] using h
      | pfb_mixed1 hk u l m ξ η ε =>
        subst hk
        have h := (was_implies_pfb tB tF htB_ccr htF_car (htBF_anti rfl)).1 u l m ξ η ε
        simpa only [comm, anti, map_sub, map_add, apply_ite T, map_mul, map_intCast, map_zero,
          hTb, hTf] using h
      | pfb_mixed2 hk u l m ξ η ε =>
        subst hk
        have h := (was_implies_pfb tB tF htB_ccr htF_car (htBF_anti rfl)).2 u l m ξ η ε
        simpa only [comm, map_sub, apply_ite T, map_mul, map_intCast, map_zero, hTb, hTf] using h
      | scr_mixed hk i j ξ η =>
        subst hk
        have h := htBF_comm rfl i j ξ η
        simpa only [comm, map_sub, map_mul, map_zero, hTb, hTf] using h
      | sar_mixed hk i j ξ η =>
        subst hk
        have h := htBF_anti rfl i j ξ η
        simpa only [anti, map_add, map_mul, map_zero, hTb, hTf] using h
    exact congr_fun (congrArg (fun M : Module.End k _ => M (fun s₂' => f (s₁, s₂'))) hT_eq) s₂

end FockTensorRep

section Classification2

variable {k G I J : Type*} [CommRing k] [AddCommGroup G] [DecidableEq I]

/-- Pure-algebraic normal-ordering of `(l₁ + r₁) * (l₂ + r₂) * (l₃ + r₃)` into `L-word * R-word`. -/
lemma mul3_LR_pure {k E : Type*} [CommRing k] [Ring E] [Algebra k E]
    (l₁ r₁ l₂ r₂ l₃ r₃ : E) (q12 q13 q23 : k)
    (h12 : r₁ * l₂ = q12 • (l₂ * r₁))
    (h13 : r₁ * l₃ = q13 • (l₃ * r₁))
    (h23 : r₂ * l₃ = q23 • (l₃ * r₂)) :
    (l₁ + r₁) * (l₂ + r₂) * (l₃ + r₃) =
      l₁ * (l₂ * l₃) + l₁ * (l₂ * r₃) + q23 • (l₁ * (l₃ * r₂)) + l₁ * (r₂ * r₃) +
      (q12 * q13) • (l₂ * (l₃ * r₁)) + q12 • (l₂ * (r₁ * r₃)) +
      (q13 * q23) • (l₃ * (r₁ * r₂)) + r₁ * (r₂ * r₃) := by
  have h_r1_l2_l3 : r₁ * l₂ * l₃ = (q12 * q13) • (l₂ * (l₃ * r₁)) := by
    calc r₁ * l₂ * l₃ = (q12 • (l₂ * r₁)) * l₃ := by rw [h12]
      _ = q12 • (l₂ * (r₁ * l₃)) := by rw [smul_mul_assoc, mul_assoc]
      _ = q12 • (l₂ * (q13 • (l₃ * r₁))) := by rw [h13]
      _ = (q12 * q13) • (l₂ * (l₃ * r₁)) := by rw [mul_smul_comm, smul_smul]
  have h_r1_l2_r3 : r₁ * l₂ * r₃ = q12 • (l₂ * (r₁ * r₃)) := by
    rw [h12, smul_mul_assoc, mul_assoc]
  have h_l1_r2_l3 : l₁ * r₂ * l₃ = q23 • (l₁ * (l₃ * r₂)) := by
    rw [mul_assoc l₁ r₂ l₃, h23, mul_smul_comm]
  have h_r1_r2_l3 : r₁ * r₂ * l₃ = (q13 * q23) • (l₃ * (r₁ * r₂)) := by
    calc r₁ * r₂ * l₃ = r₁ * (r₂ * l₃) := mul_assoc _ _ _
      _ = r₁ * (q23 • (l₃ * r₂)) := by rw [h23]
      _ = q23 • ((r₁ * l₃) * r₂) := by rw [mul_smul_comm, mul_assoc]
      _ = q23 • ((q13 • (l₃ * r₁)) * r₂) := by rw [h13]
      _ = (q13 * q23) • (l₃ * (r₁ * r₂)) := by
          rw [smul_mul_assoc, smul_smul, mul_comm q23 q13, mul_assoc]
  calc (l₁ + r₁) * (l₂ + r₂) * (l₃ + r₃)
      = l₁ * l₂ * l₃ + l₁ * l₂ * r₃ + l₁ * r₂ * l₃ + l₁ * r₂ * r₃ +
        r₁ * l₂ * l₃ + r₁ * l₂ * r₃ + r₁ * r₂ * l₃ + r₁ * r₂ * r₃ := by noncomm_ring
    _ = _ := by
        rw [h_l1_r2_l3, h_r1_l2_l3, h_r1_l2_r3, h_r1_r2_l3]
        simp only [mul_assoc]

/-- Master vacuum-extraction identity for ANY trilinear bracket `⟪⟪x₁, x₂⟫_{s₁}, x₃⟫_{s₂}`
where `x_a = l_a + r_a` with `r_a * l_b = q_{ab} • (l_b * r_a)`.
If `φ : E →ₗ[k] k` vanishes on `l₁ * _`, `l₃ * _`, `_ * l₂`, `_ * r₂`, `l₂ * (r_a * r_b)`,
and `l₂ * (l_a * l_b)`, then ONLY `l₂ * (l₃ * r₁)`, `l₂ * (l₁ * r₃)`, and the pure-`r`
bracket survive! -/
lemma eval_trilinear_LR {k E : Type*} [CommRing k] [Ring E] [Algebra k E]
    (φ : E →ₗ[k] k) (s₁ s₂ : k) (l₁ r₁ l₂ r₂ l₃ r₃ : E)
    (q12 q13 q21 q23 q31 q32 : k)
    (h12 : r₁ * l₂ = q12 • (l₂ * r₁)) (h13 : r₁ * l₃ = q13 • (l₃ * r₁))
    (h21 : r₂ * l₁ = q21 • (l₁ * r₂)) (h23 : r₂ * l₃ = q23 • (l₃ * r₂))
    (h31 : r₃ * l₁ = q31 • (l₁ * r₃)) (h32 : r₃ * l₂ = q32 • (l₂ * r₃))
    (hl1 : ∀ x, φ (l₁ * x) = 0) (hl3 : ∀ x, φ (l₃ * x) = 0)
    (h_end_l2 : ∀ x, φ (x * l₂) = 0) (h_end_r2 : ∀ x, φ (x * r₂) = 0)
    (h_2rr13 : φ (l₂ * (r₁ * r₃)) = 0) (h_2rr31 : φ (l₂ * (r₃ * r₁)) = 0)
    (h_2ll13 : φ (l₂ * (l₁ * l₃)) = 0) :
    φ (((l₁ + r₁) * (l₂ + r₂) + s₁ • ((l₂ + r₂) * (l₁ + r₁))) * (l₃ + r₃) +
       s₂ • ((l₃ + r₃) * ((l₁ + r₁) * (l₂ + r₂) + s₁ • ((l₂ + r₂) * (l₁ + r₁))))) =
      (q12 * q13 + s₁ * q13) * φ (l₂ * (l₃ * r₁)) +
      (s₁ + s₁ * s₂ * q32 * q31) * φ (l₂ * (l₁ * r₃)) +
      φ ((r₁ * r₂ + s₁ • (r₂ * r₁)) * r₃ + s₂ • (r₃ * (r₁ * r₂ + s₁ • (r₂ * r₁)))) := by
  have h1 : φ ((l₁ + r₁) * (l₂ + r₂) * (l₃ + r₃)) =
      (q12 * q13) * φ (l₂ * (l₃ * r₁)) + φ (r₁ * (r₂ * r₃)) := by
    rw [mul3_LR_pure l₁ r₁ l₂ r₂ l₃ r₃ q12 q13 q23 h12 h13 h23]
    simp only [map_add, map_smul, smul_eq_mul, hl1, hl3, h_2rr13, mul_zero, add_zero, zero_add]
  have h2 : φ ((l₂ + r₂) * (l₁ + r₁) * (l₃ + r₃)) =
      φ (l₂ * (l₁ * r₃)) + q13 * φ (l₂ * (l₃ * r₁)) + φ (r₂ * (r₁ * r₃)) := by
    rw [mul3_LR_pure l₂ r₂ l₁ r₁ l₃ r₃ q21 q23 q13 h21 h23 h13]
    simp only [map_add, map_smul, smul_eq_mul, hl1, hl3, h_2ll13, h_2rr13,
      mul_zero, add_zero, zero_add]
  have h3 : φ ((l₃ + r₃) * (l₁ + r₁) * (l₂ + r₂)) = φ (r₃ * (r₁ * r₂)) := by
    have hzero : φ ((l₃ + r₃) * (l₁ + r₁) * (l₂ + r₂)) = 0 := by
      rw [mul_add, map_add, h_end_l2, h_end_r2, add_zero]
    have hrz : φ (r₃ * (r₁ * r₂)) = 0 := by rw [← mul_assoc]; exact h_end_r2 _
    rw [hzero, hrz]
  have h4 : φ ((l₃ + r₃) * (l₂ + r₂) * (l₁ + r₁)) =
      (q32 * q31) * φ (l₂ * (l₁ * r₃)) + φ (r₃ * (r₂ * r₁)) := by
    rw [mul3_LR_pure l₃ r₃ l₂ r₂ l₁ r₁ q32 q31 q21 h32 h31 h21]
    simp only [map_add, map_smul, smul_eq_mul, hl1, hl3, h_2rr31, mul_zero, add_zero, zero_add]
  have hexp_lhs :
      ((l₁ + r₁) * (l₂ + r₂) + s₁ • ((l₂ + r₂) * (l₁ + r₁))) * (l₃ + r₃) +
      s₂ • ((l₃ + r₃) * ((l₁ + r₁) * (l₂ + r₂) + s₁ • ((l₂ + r₂) * (l₁ + r₁)))) =
      (l₁ + r₁) * (l₂ + r₂) * (l₃ + r₃) +
      s₁ • ((l₂ + r₂) * (l₁ + r₁) * (l₃ + r₃)) +
      s₂ • ((l₃ + r₃) * (l₁ + r₁) * (l₂ + r₂)) +
      (s₁ * s₂) • ((l₃ + r₃) * (l₂ + r₂) * (l₁ + r₁)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      mul_comm s₂ s₁, mul_assoc]
    abel
  have hexp_r :
      (r₁ * r₂ + s₁ • (r₂ * r₁)) * r₃ + s₂ • (r₃ * (r₁ * r₂ + s₁ • (r₂ * r₁))) =
      r₁ * (r₂ * r₃) + s₁ • (r₂ * (r₁ * r₃)) + s₂ • (r₃ * (r₁ * r₂)) +
      (s₁ * s₂) • (r₃ * (r₂ * r₁)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      mul_comm s₂ s₁, mul_assoc]
    abel
  rw [hexp_lhs, hexp_r]
  simp only [map_add, map_smul, smul_eq_mul, h1, h2, h3, h4]
  ring

set_option maxHeartbeats 400000 in
/-- **Theorem 4.3 (Necessity on the True Quotient Algebras for ALL Six Paraparticle Algebras)**:
If `deg` is balanced and `ParaAlg k kind I J` admits a primitive-generator `(G, θ)`-braided
comultiplication, then `BicharCompat kind deg θ` MUST hold! -/
theorem compat_of_braided_coprod [decJ : DecidableEq J] (kind : ParaAlgKind) (deg : Gen I J → G)
    (θ : Bicharacter G k) (hb : IsBalancedDeg deg)
    (hΔ : HasPrimitiveBraidedCoprod k kind deg θ) :
    BicharCompat kind deg θ := by
  classical
  letI ord : LinearOrder J := linearOrderOfSTO WellOrderingRel
  have hdec : decJ = ord.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  rcases hΔ with ⟨Δ, hΔ_gen⟩
  let ρBT := fockBraidedTensorRep (k := k) (I := I) (J := J) kind deg θ hb
  let ρ : ParaAlg k kind I J →ₐ[k] Module.End k (FullFockTensor k I J) := ρBT.comp Δ
  let L : Gen I J → Module.End k (FullFockTensor k I J) :=
    fun g => (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).leftEnd
  let R : Gen I J → Module.End k (FullFockTensor k I J) :=
    fun g => (fullStGen (k := k) (I := I) (J := J) (usesWas kind) g).rightEnd θ (fullStateDeg deg) (deg g)
  have hρ_gen : ∀ g : Gen I J, ρ (mkPara k kind (FreeAlgebra.ι k g)) = L g + R g := by
    intro g
    simp only [ρ, ρBT, AlgHom.comp_apply, hΔ_gen g, map_add, fockBraidedTensorRep,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, L, R]
  have hint : ∀ a b : Gen I J, R b * L a = θ.val (deg b) (deg a) • (L a * R b) := fun a b =>
    FullStencil.rightEnd_mul_leftEnd θ (fullStateDeg deg) (deg a) (deg b)
      (fullStGen (usesWas kind) a) (fullStGen (usesWas kind) b)
      (fullStGen_deg_shift (usesWas kind) deg hb a)
  let vac : FullFockState I J := (0, ∅)
  let δvac : FullFockTensor k I J := fun p => if p = (vac, vac) then 1 else 0
  let ev (p : FullFockState I J × FullFockState I J) :
      Module.End k (FullFockTensor k I J) →ₗ[k] k :=
    { toFun := fun M => M δvac p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Universal annihilation lemmas on `vac` and `δvac`!
  have hL_bp_vac : ∀ (i : I) (s₂ : FullFockState I J) (X : Module.End k (FullFockTensor k I J)),
      ev (vac, s₂) (L (.b i .plus) * X) = 0 := by
    intro i s₂ X; simp [ev, L, fullStGen, fullStB, FullStencil.leftEnd, vac]
  have hL_fp_vac : ∀ (j : J) (s₂ : FullFockState I J) (X : Module.End k (FullFockTensor k I J)),
      ev (vac, s₂) (L (.f j .plus) * X) = 0 := by
    intro j s₂ X; simp [ev, L, fullStGen, fullStF, FullStencil.leftEnd, vac]
  have hL_bm_end : ∀ (i : I) (p : FullFockState I J × FullFockState I J)
      (X : Module.End k (FullFockTensor k I J)), ev p (X * L (.b i .minus)) = 0 := by
    intro i p X
    have h0 : L (.b i .minus) δvac = 0 := by
      ext ⟨⟨n, m⟩, s₂⟩
      have hne : n + Finsupp.single i 1 ≠ 0 := by
        intro h; have := Finsupp.ext_iff.mp h i; simp at this
      simp [L, fullStGen, fullStB, FullStencil.leftEnd, δvac, vac, hne]
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, h0, map_zero, Pi.zero_apply]
  have hR_bm_end : ∀ (i : I) (p : FullFockState I J × FullFockState I J)
      (X : Module.End k (FullFockTensor k I J)), ev p (X * R (.b i .minus)) = 0 := by
    intro i p X
    have h0 : R (.b i .minus) δvac = 0 := by
      ext ⟨s₁, ⟨n, m⟩⟩
      have hne : n + Finsupp.single i 1 ≠ 0 := by
        intro h; have := Finsupp.ext_iff.mp h i; simp at this
      simp [R, fullStGen, fullStB, FullStencil.rightEnd, δvac, vac, hne]
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, h0, map_zero, Pi.zero_apply]
  have hL_fm_end : ∀ (j : J) (p : FullFockState I J × FullFockState I J)
      (X : Module.End k (FullFockTensor k I J)), ev p (X * L (.f j .minus)) = 0 := by
    intro j p X
    have h0 : L (.f j .minus) δvac = 0 := by
      ext ⟨⟨n, m⟩, s₂⟩
      by_cases hm : j ∈ m <;> simp [L, fullStGen, fullStF, FullStencil.leftEnd, δvac, vac, hm]
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, h0, map_zero, Pi.zero_apply]
  have hR_fm_end : ∀ (j : J) (p : FullFockState I J × FullFockState I J)
      (X : Module.End k (FullFockTensor k I J)), ev p (X * R (.f j .minus)) = 0 := by
    intro j p X
    have h0 : R (.f j .minus) δvac = 0 := by
      ext ⟨s₁, ⟨n, m⟩⟩
      by_cases hm : j ∈ m <;> simp [R, fullStGen, fullStF, FullStencil.rightEnd, δvac, vac, hm]
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, h0, map_zero, Pi.zero_apply]
  -- `L_minus * (R_a * R_b)` on `(vac, s₂)` vanishes because left state becomes non-vac!
  have hL_RR_vac : ∀ (g₂ gₐ g_b : Gen I J) (s₂ : FullFockState I J),
      (∀ c s', (fullStGen (k := k) (usesWas kind) g₂).step vac = some (c, s') → s' ≠ vac) →
      ev (vac, s₂) (L g₂ * (R gₐ * R g_b)) = 0 := by
    intro g₂ gₐ g_b s₂ hne
    simp only [ev, L, R, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp,
      FullStencil.leftEnd, FullStencil.rightEnd]
    cases hst : (fullStGen (k := k) (usesWas kind) g₂).step vac with
    | none => simp [hst]
    | some p2 =>
      rcases p2 with ⟨c2, s1'⟩
      have hne' := hne c2 s1' hst
      cases ha : (fullStGen (k := k) (usesWas kind) gₐ).step s₂ with
      | none => simp [hst, ha]
      | some pa =>
        cases hb' : (fullStGen (k := k) (usesWas kind) g_b).step pa.2 with
        | none => simp [hst, ha, hb']
        | some pb => simp [hst, ha, hb', δvac, hne']
  -- `L_a * (L_b * L_c)` on `(vac, s₂)` vanishes whenever `s₂ ≠ vac`!
  have hLLL_vac : ∀ (g₁ g₂ g₃ : Gen I J) (s₂ : FullFockState I J), s₂ ≠ vac →
      ev (vac, s₂) (L g₁ * (L g₂ * L g₃)) = 0 := by
    intro g₁ g₂ g₃ s₂ hne
    simp only [ev, L, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, FullStencil.leftEnd]
    cases h1 : (fullStGen (k := k) (usesWas kind) g₁).step vac with
    | none => simp [h1]
    | some p1 =>
      cases h2 : (fullStGen (k := k) (usesWas kind) g₂).step p1.2 with
      | none => simp [h1, h2]
      | some p2 =>
        cases h3 : (fullStGen (k := k) (usesWas kind) g₃).step p2.2 with
        | none => simp [h1, h2, h3]
        | some p3 => simp [h1, h2, h3, δvac, hne]
  -- Pure-`R` evaluation of any relation `ParaRel`: since `ρBT ∘ inr` preserves `ParaRel`!
  let Ralg : FreeAlgebra k (Gen I J) →ₐ[k] Module.End k (FullFockTensor k I J) :=
    ρBT.comp ((mkBT k deg θ kind).comp (FreeAlgebra.lift k (fun g => FreeAlgebra.ι k (Sum.inr g))))
  have hRalg_gen : ∀ g : Gen I J, Ralg (FreeAlgebra.ι k g) = R g := fun g => by
    simp [Ralg, ρBT, R, fockBraidedTensorRep]
  have hRalg_rel : ∀ {x y}, ParaRel k kind x y → Ralg x = Ralg y := fun hr => by
    simp only [Ralg, AlgHom.comp_apply]
    exact congrArg ρBT (RingQuot.mkAlgHom_rel k (BraidedTensorRel.right_rel hr))
  have hfilt_sing : ∀ j : J, (({j} : Finset J).filter (· < j)) = ∅ := fun j => by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; exact lt_irrefl _
  -- Exact values of `L(x⁻) * (L(y⁺) * R(z⁺))` on `(vac, |1_z⟩)`!
  have h_Lb_Rb : ∀ (i₁ i₂ : I),
      ev (vac, (Finsupp.single i₁ 1, ∅)) (L (.b i₂ .minus) * (L (.b i₂ .plus) * R (.b i₁ .plus))) = 1 := by
    intro i₁ i₂
    have hsub : (Finsupp.single i₂ 1 - Finsupp.single i₂ 1 : I →₀ ℕ) = 0 := tsub_self _
    have hsub1 : (Finsupp.single i₁ 1 - Finsupp.single i₁ 1 : I →₀ ℕ) = 0 := tsub_self _
    simp [ev, L, R, fullStGen, fullStB, FullStencil.leftEnd, FullStencil.rightEnd, vac, δvac,
      hsub, hsub1, fullStateDeg_vac]
  have h_Lb_Rf : ∀ (j₁ : J) (i₂ : I),
      ev (vac, (0, {j₁})) (L (.b i₂ .minus) * (L (.b i₂ .plus) * R (.f j₁ .plus))) = 1 := by
    intro j₁ i₂
    have hsub : (Finsupp.single i₂ 1 - Finsupp.single i₂ 1 : I →₀ ℕ) = 0 := tsub_self _
    simp [ev, L, R, fullStGen, fullStB, fullStF, FullStencil.leftEnd, FullStencil.rightEnd, vac, δvac,
      hsub, hfilt_sing, fullStateDeg_vac]
  have h_Lf_Rf : ∀ (j₁ j₂ : J),
      ev (vac, (0, {j₁})) (L (.f j₂ .minus) * (L (.f j₂ .plus) * R (.f j₁ .plus))) = 1 := by
    intro j₁ j₂
    simp [ev, L, R, fullStGen, fullStF, FullStencil.leftEnd, FullStencil.rightEnd, vac, δvac,
      hfilt_sing, fullStateDeg_vac]
  have h_Lf_Rb : ∀ (i₁ : I) (j₂ : J),
      ev (vac, (Finsupp.single i₁ 1, ∅)) (L (.f j₂ .minus) * (L (.f j₂ .plus) * R (.b i₁ .plus))) = 1 := by
    intro i₁ j₂
    have hsub1 : (Finsupp.single i₁ 1 - Finsupp.single i₁ 1 : I →₀ ℕ) = 0 := tsub_self _
    simp [ev, L, R, fullStGen, fullStB, fullStF, FullStencil.leftEnd, FullStencil.rightEnd, vac, δvac,
      hsub1, hfilt_sing, fullStateDeg_vac]
  -- Off-diagonal terms vanish:
  have h_Lb_ne_zero : ∀ (i₁ i₂ : I), i₁ ≠ i₂ →
      ev (vac, (Finsupp.single i₁ 1, ∅)) (L (.b i₂ .minus) * (L (.b i₁ .plus) * R (.b i₂ .plus))) = 0 := by
    intro i₁ i₂ hne
    simp [ev, L, R, fullStGen, fullStB, FullStencil.leftEnd, FullStencil.rightEnd, vac,
      Finsupp.single_eq_of_ne hne]
  have h_Lf_ne_zero : ∀ (j₁ j₂ : J), j₁ ≠ j₂ →
      ev (vac, (0, {j₁})) (L (.f j₂ .minus) * (L (.f j₁ .plus) * R (.f j₂ .plus))) = 0 := by
    intro j₁ j₂ hne
    simp [ev, L, R, fullStGen, fullStF, FullStencil.leftEnd, FullStencil.rightEnd, vac, hne]
  have h_Lb_Lf_zero : ∀ (i : I) (j : J) (s₂ : FullFockState I J),
      ev (vac, s₂) (L (.b i .minus) * (L (.f j .plus) * R (.b i .plus))) = 0 := by
    intro i j s₂
    simp [ev, L, R, fullStGen, fullStB, fullStF, FullStencil.leftEnd, FullStencil.rightEnd, vac]
  have h_Lf_Lb_zero : ∀ (i : I) (j : J) (s₂ : FullFockState I J),
      ev (vac, s₂) (L (.f j .minus) * (L (.b i .plus) * R (.f j .plus))) = 0 := by
    intro i j s₂
    simp [ev, L, R, fullStGen, fullStB, fullStF, FullStencil.leftEnd, FullStencil.rightEnd, vac]
  -- Non-vac step helpers:
  have hstep_bm : ∀ (i : I) c s',
      (fullStGen (k := k) (I := I) (J := J) (usesWas kind) (.b i .minus)).step vac = some (c, s') → s' ≠ vac := by
    intro i c s' h; simp [fullStGen, fullStB, vac] at h; rcases h with ⟨_, rfl⟩
    intro heq; have := Finsupp.ext_iff.mp (congrArg Prod.fst heq) i; simp at this
  have hstep_fm : ∀ (j : J) c s',
      (fullStGen (k := k) (I := I) (J := J) (usesWas kind) (.f j .minus)).step vac = some (c, s') → s' ≠ vac := by
    intro j c s' h; simp [fullStGen, fullStF, vac] at h; rcases h with ⟨_, rfl⟩
    intro heq; exact Finset.singleton_ne_empty j (congrArg Prod.snd heq)
  have hne_sb : ∀ (i : I), ((Finsupp.single i 1, ∅) : FullFockState I J) ≠ vac := by
    intro i h; have := Finsupp.ext_iff.mp (congrArg Prod.fst h) i; simp at this
  have hne_sf : ∀ (j : J), ((0, {j}) : FullFockState I J) ≠ vac := by
    intro j h; exact Finset.singleton_ne_empty j (congrArg Prod.snd h)
  -- Helper: extract pure paraboson `θ(B_{i₁}^+, B_{i₂}^+) = -1`!
  have extract_BB : kind ≠ .PF → ∀ i₁ i₂ : I,
      θ.val (deg (.b i₁ .plus)) (deg (.b i₂ .plus)) = -1 := by
    intro hk i₁ i₂
    have hrel0 := congrArg ρ (RingQuot.mkAlgHom_rel k (ParaRel.pb (k := k) (I := I) (J := J) hk i₁ i₂ i₂ .plus .minus .plus))
    have hRrel0 := hRalg_rel (ParaRel.pb (k := k) (I := I) (J := J) hk i₁ i₂ i₂ .plus .minus .plus)
    have hform : ∀ (X Y Z : Module.End k (FullFockTensor k I J)),
        (X * Y + Y * X) * Z - Z * (X * Y + Y * X) =
          (X * Y + (1 : k) • (Y * X)) * Z + (-1 : k) • (Z * (X * Y + (1 : k) • (Y * X))) := by
      intro X Y Z; rw [one_smul]; module
    simp only [comm, anti, map_add, map_sub, map_mul, map_intCast, map_ofNat, apply_ite ρ,
      apply_ite Ralg, map_zero, genB, hρ_gen, hRalg_gen, ↓reduceIte, Sign.diff_plus_minus,
      Sign.diff_self, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero, ite_self] at hrel0 hRrel0
    rw [hform] at hrel0 hRrel0
    have hrel := congrArg (ev (vac, (Finsupp.single i₁ 1, ∅))) hrel0
    have hRrel := congrArg (ev (vac, (Finsupp.single i₁ 1, ∅))) hRrel0
    rw [eval_trilinear_LR (ev (vac, (Finsupp.single i₁ 1, ∅))) 1 (-1)
      (L (.b i₁ .plus)) (R (.b i₁ .plus)) (L (.b i₂ .minus)) (R (.b i₂ .minus))
      (L (.b i₂ .plus)) (R (.b i₂ .plus))
      _ _ _ _ _ _ (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _)
      (hL_bp_vac i₁ _) (hL_bp_vac i₂ _) (hL_bm_end i₂ _) (hR_bm_end i₂ _)
      (hL_RR_vac _ _ _ _ (hstep_bm i₂)) (hL_RR_vac _ _ _ _ (hstep_bm i₂))
      (hLLL_vac _ _ _ _ (hne_sb i₁))] at hrel
    rw [hRrel] at hrel
    have hR_rhs : ev (vac, (Finsupp.single i₁ 1, ∅)) ((2 : Module.End k _) * (L (.b i₁ .plus) + R (.b i₁ .plus))) =
        ev (vac, (Finsupp.single i₁ 1, ∅)) ((2 : Module.End k _) * R (.b i₁ .plus)) := by
      have h2m : ∀ X : Module.End k (FullFockTensor k I J), (2 : Module.End k _) * X = (2 : k) • X := by
        intro X; rw [Algebra.smul_def, map_ofNat]
      rw [h2m, h2m, smul_add, map_add, map_smul, show ev (vac, (Finsupp.single i₁ 1, ∅)) (L (.b i₁ .plus)) = 0 from by
        have := hL_bp_vac i₁ (Finsupp.single i₁ 1, ∅) 1; simpa using this]
      simp
    rw [hR_rhs] at hrel
    have hprod1 : θ.val (deg (.b i₁ .plus)) (deg (.b i₂ .minus)) *
        θ.val (deg (.b i₁ .plus)) (deg (.b i₂ .plus)) = 1 := by
      rw [hb.deg_b_minus i₂, θ.val_mul_neg_right]
    rw [hprod1, h_Lb_Rb] at hrel
    by_cases h12 : i₁ = i₂
    · subst h12
      have hprod2 : θ.val (deg (.b i₁ .plus)) (deg (.b i₁ .minus)) *
          θ.val (deg (.b i₁ .plus)) (deg (.b i₁ .plus)) = 1 := by
        rw [hb.deg_b_minus i₁, θ.val_mul_neg_right]
      linear_combination hrel - (1 * (-1 : k)) * hprod2 * ev (vac, (Finsupp.single i₁ 1, ∅)) (L (.b i₁ .minus) * (L (.b i₁ .plus) * R (.b i₁ .plus)))
    · rw [h_Lb_ne_zero i₁ i₂ h12] at hrel
      linear_combination hrel
  -- Helper: extract pure parafermion `θ(F_{j₁}^+, F_{j₂}^+) = 1`!
  have extract_FF : kind ≠ .PB → ∀ j₁ j₂ : J,
      θ.val (deg (.f j₁ .plus)) (deg (.f j₂ .plus)) = 1 := by
    intro hk j₁ j₂
    have hrel0 := congrArg ρ (RingQuot.mkAlgHom_rel k (ParaRel.pf (k := k) (I := I) (J := J) hk j₁ j₂ j₂ .plus .minus .plus))
    have hRrel0 := hRalg_rel (ParaRel.pf (k := k) (I := I) (J := J) hk j₁ j₂ j₂ .plus .minus .plus)
    have hform : ∀ (X Y Z : Module.End k (FullFockTensor k I J)),
        (X * Y - Y * X) * Z - Z * (X * Y - Y * X) =
          (X * Y + (-1 : k) • (Y * X)) * Z + (-1 : k) • (Z * (X * Y + (-1 : k) • (Y * X))) := by
      intro X Y Z
      have hn : ∀ A : Module.End k (FullFockTensor k I J), (-1 : k) • A = -A := fun A => by module
      simp only [hn]; abel
    simp only [comm, map_sub, map_mul, map_intCast, map_ofNat, apply_ite ρ, apply_ite Ralg,
      map_zero, genF, hρ_gen, hRalg_gen, ↓reduceIte, Sign.sqDiffHalf_plus_minus,
      Sign.sqDiffHalf_self, Int.cast_ofNat, Int.cast_zero, zero_mul, sub_zero, ite_self] at hrel0 hRrel0
    rw [hform] at hrel0 hRrel0
    have hrel := congrArg (ev (vac, (0, {j₁}))) hrel0
    have hRrel := congrArg (ev (vac, (0, {j₁}))) hRrel0
    rw [eval_trilinear_LR (ev (vac, (0, {j₁}))) (-1) (-1)
      (L (.f j₁ .plus)) (R (.f j₁ .plus)) (L (.f j₂ .minus)) (R (.f j₂ .minus))
      (L (.f j₂ .plus)) (R (.f j₂ .plus))
      _ _ _ _ _ _ (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _)
      (hL_fp_vac j₁ _) (hL_fp_vac j₂ _) (hL_fm_end j₂ _) (hR_fm_end j₂ _)
      (hL_RR_vac _ _ _ _ (hstep_fm j₂)) (hL_RR_vac _ _ _ _ (hstep_fm j₂))
      (hLLL_vac _ _ _ _ (hne_sf j₁))] at hrel
    rw [hRrel] at hrel
    have hR_rhs : ev (vac, (0, {j₁})) ((2 : Module.End k _) * (L (.f j₁ .plus) + R (.f j₁ .plus))) =
        ev (vac, (0, {j₁})) ((2 : Module.End k _) * R (.f j₁ .plus)) := by
      have h2m : ∀ X : Module.End k (FullFockTensor k I J), (2 : Module.End k _) * X = (2 : k) • X := by
        intro X; rw [Algebra.smul_def, map_ofNat]
      rw [h2m, h2m, smul_add, map_add, map_smul, show ev (vac, (0, {j₁})) (L (.f j₁ .plus)) = 0 from by
        have := hL_fp_vac j₁ (0, {j₁}) 1; simpa using this]
      simp
    rw [hR_rhs] at hrel
    have hprod1 : θ.val (deg (.f j₁ .plus)) (deg (.f j₂ .minus)) *
        θ.val (deg (.f j₁ .plus)) (deg (.f j₂ .plus)) = 1 := by
      rw [hb.deg_f_minus j₂, θ.val_mul_neg_right]
    rw [hprod1, h_Lf_Rf] at hrel
    by_cases h12 : j₁ = j₂
    · subst h12
      have hprod2 : θ.val (deg (.f j₁ .plus)) (deg (.f j₁ .minus)) *
          θ.val (deg (.f j₁ .plus)) (deg (.f j₁ .plus)) = 1 := by
        rw [hb.deg_f_minus j₁, θ.val_mul_neg_right]
      linear_combination -hrel + ((-1 : k) * (-1 : k)) * hprod2 * ev (vac, (0, {j₁})) (L (.f j₁ .minus) * (L (.f j₁ .plus) * R (.f j₁ .plus)))
    · rw [h_Lf_ne_zero j₁ j₂ h12] at hrel
      linear_combination -hrel
  -- Helper: extract mixed P_BF equations `θ(B, F) = -1` and `θ(F, B) = -1`!
  have extract_PBF : kind = .PBF → ∀ (i : I) (j : J),
      θ.val (deg (.b i .plus)) (deg (.f j .plus)) = -1 ∧
      θ.val (deg (.f j .plus)) (deg (.b i .plus)) = -1 := by
    intro hk i j
    constructor
    · have hrel0 := congrArg ρ (RingQuot.mkAlgHom_rel k (ParaRel.pbf_mixed2 (k := k) (I := I) (J := J) hk i j j .plus .minus .plus))
      have hRrel0 := hRalg_rel (ParaRel.pbf_mixed2 (k := k) (I := I) (J := J) hk i j j .plus .minus .plus)
      have hform : ∀ (X Y Z : Module.End k (FullFockTensor k I J)),
          (X * Y + Y * X) * Z + Z * (X * Y + Y * X) =
            (X * Y + (1 : k) • (Y * X)) * Z + (1 : k) • (Z * (X * Y + (1 : k) • (Y * X))) := by
        intro X Y Z; simp only [one_smul]
      simp only [anti, map_add, map_mul, map_intCast, map_ofNat, genB, genF, hρ_gen, hRalg_gen,
        ↓reduceIte, Sign.sqDiffHalf_plus_minus, Int.cast_ofNat] at hrel0 hRrel0
      rw [hform] at hrel0 hRrel0
      have hrel := congrArg (ev (vac, (Finsupp.single i 1, ∅))) hrel0
      have hRrel := congrArg (ev (vac, (Finsupp.single i 1, ∅))) hRrel0
      rw [eval_trilinear_LR (ev (vac, (Finsupp.single i 1, ∅))) 1 1
        (L (.b i .plus)) (R (.b i .plus)) (L (.f j .minus)) (R (.f j .minus))
        (L (.f j .plus)) (R (.f j .plus))
        _ _ _ _ _ _ (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _)
        (hL_bp_vac i _) (hL_fp_vac j _) (hL_fm_end j _) (hR_fm_end j _)
        (hL_RR_vac _ _ _ _ (hstep_fm j)) (hL_RR_vac _ _ _ _ (hstep_fm j))
        (hLLL_vac _ _ _ _ (hne_sb i))] at hrel
      rw [hRrel, h_Lf_Rb, h_Lf_Lb_zero] at hrel
      have hR_rhs : ev (vac, (Finsupp.single i 1, ∅)) ((2 : Module.End k _) * (L (.b i .plus) + R (.b i .plus))) =
          ev (vac, (Finsupp.single i 1, ∅)) ((2 : Module.End k _) * R (.b i .plus)) := by
        have h2m : ∀ X : Module.End k (FullFockTensor k I J), (2 : Module.End k _) * X = (2 : k) • X := by
          intro X; rw [Algebra.smul_def, map_ofNat]
        rw [h2m, h2m, smul_add, map_add, map_smul, show ev (vac, (Finsupp.single i 1, ∅)) (L (.b i .plus)) = 0 from by
          have := hL_bp_vac i (Finsupp.single i 1, ∅) 1; simpa using this]
        simp
      rw [hR_rhs] at hrel
      have hprod : θ.val (deg (.b i .plus)) (deg (.f j .minus)) *
          θ.val (deg (.b i .plus)) (deg (.f j .plus)) = 1 := by
        rw [hb.deg_f_minus j, θ.val_mul_neg_right]
      rw [hprod] at hrel
      linear_combination hrel
    · have hrel0 := congrArg ρ (RingQuot.mkAlgHom_rel k (ParaRel.pbf_mixed1 (k := k) (I := I) (J := J) hk j i i .plus .minus .plus))
      have hRrel0 := hRalg_rel (ParaRel.pbf_mixed1 (k := k) (I := I) (J := J) hk j i i .plus .minus .plus)
      have hform : ∀ (X Y Z : Module.End k (FullFockTensor k I J)),
          (X * Y + Y * X) * Z - Z * (X * Y + Y * X) =
            (X * Y + (1 : k) • (Y * X)) * Z + (-1 : k) • (Z * (X * Y + (1 : k) • (Y * X))) := by
        intro X Y Z; rw [one_smul]; module
      simp only [comm, anti, map_add, map_sub, map_mul, map_intCast, map_ofNat, genB, genF, hρ_gen,
        hRalg_gen, ↓reduceIte, Sign.diff_plus_minus, Int.cast_ofNat] at hrel0 hRrel0
      rw [hform] at hrel0 hRrel0
      have hrel := congrArg (ev (vac, (0, {j}))) hrel0
      have hRrel := congrArg (ev (vac, (0, {j}))) hRrel0
      rw [eval_trilinear_LR (ev (vac, (0, {j}))) 1 (-1)
        (L (.f j .plus)) (R (.f j .plus)) (L (.b i .minus)) (R (.b i .minus))
        (L (.b i .plus)) (R (.b i .plus))
        _ _ _ _ _ _ (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _)
        (hL_fp_vac j _) (hL_bp_vac i _) (hL_bm_end i _) (hR_bm_end i _)
        (hL_RR_vac _ _ _ _ (hstep_bm i)) (hL_RR_vac _ _ _ _ (hstep_bm i))
        (hLLL_vac _ _ _ _ (hne_sf j))] at hrel
      rw [hRrel, h_Lb_Rf, h_Lb_Lf_zero] at hrel
      have hR_rhs : ev (vac, (0, {j})) ((2 : Module.End k _) * (L (.f j .plus) + R (.f j .plus))) =
          ev (vac, (0, {j})) ((2 : Module.End k _) * R (.f j .plus)) := by
        have h2m : ∀ X : Module.End k (FullFockTensor k I J), (2 : Module.End k _) * X = (2 : k) • X := by
          intro X; rw [Algebra.smul_def, map_ofNat]
        rw [h2m, h2m, smul_add, map_add, map_smul, show ev (vac, (0, {j})) (L (.f j .plus)) = 0 from by
          have := hL_fp_vac j (0, {j}) 1; simpa using this]
        simp
      rw [hR_rhs] at hrel
      have hprod : θ.val (deg (.f j .plus)) (deg (.b i .minus)) *
          θ.val (deg (.f j .plus)) (deg (.b i .plus)) = 1 := by
        rw [hb.deg_b_minus i, θ.val_mul_neg_right]
      rw [hprod] at hrel
      linear_combination hrel
  -- Helper: extract mixed P_FB equations `θ(B, F) = 1` and `θ(F, B) = 1`!
  have extract_PFB : kind = .PFB → ∀ (i : I) (j : J),
      θ.val (deg (.b i .plus)) (deg (.f j .plus)) = 1 ∧
      θ.val (deg (.f j .plus)) (deg (.b i .plus)) = 1 := by
    intro hk i j
    constructor
    · have hrel0 := congrArg ρ (RingQuot.mkAlgHom_rel k (ParaRel.pfb_mixed2 (k := k) (I := I) (J := J) hk i j j .plus .minus .plus))
      have hRrel0 := hRalg_rel (ParaRel.pfb_mixed2 (k := k) (I := I) (J := J) hk i j j .plus .minus .plus)
      have hform : ∀ (X Y Z : Module.End k (FullFockTensor k I J)),
          (X * Y - Y * X) * Z - Z * (X * Y - Y * X) =
            (X * Y + (-1 : k) • (Y * X)) * Z + (-1 : k) • (Z * (X * Y + (-1 : k) • (Y * X))) := by
        intro X Y Z
        have hn : ∀ A : Module.End k (FullFockTensor k I J), (-1 : k) • A = -A := fun A => by module
        simp only [hn]; abel
      simp only [comm, map_sub, map_mul, map_intCast, map_ofNat, genB, genF, hρ_gen, hRalg_gen,
        ↓reduceIte, Sign.sqDiffHalf_plus_minus, Int.cast_ofNat] at hrel0 hRrel0
      rw [hform] at hrel0 hRrel0
      have hrel := congrArg (ev (vac, (Finsupp.single i 1, ∅))) hrel0
      have hRrel := congrArg (ev (vac, (Finsupp.single i 1, ∅))) hRrel0
      rw [eval_trilinear_LR (ev (vac, (Finsupp.single i 1, ∅))) (-1) (-1)
        (L (.b i .plus)) (R (.b i .plus)) (L (.f j .minus)) (R (.f j .minus))
        (L (.f j .plus)) (R (.f j .plus))
        _ _ _ _ _ _ (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _)
        (hL_bp_vac i _) (hL_fp_vac j _) (hL_fm_end j _) (hR_fm_end j _)
        (hL_RR_vac _ _ _ _ (hstep_fm j)) (hL_RR_vac _ _ _ _ (hstep_fm j))
        (hLLL_vac _ _ _ _ (hne_sb i))] at hrel
      rw [hRrel, h_Lf_Rb, h_Lf_Lb_zero] at hrel
      have hR_rhs : ev (vac, (Finsupp.single i 1, ∅)) ((2 : Module.End k _) * (L (.b i .plus) + R (.b i .plus))) =
          ev (vac, (Finsupp.single i 1, ∅)) ((2 : Module.End k _) * R (.b i .plus)) := by
        have h2m : ∀ X : Module.End k (FullFockTensor k I J), (2 : Module.End k _) * X = (2 : k) • X := by
          intro X; rw [Algebra.smul_def, map_ofNat]
        rw [h2m, h2m, smul_add, map_add, map_smul, show ev (vac, (Finsupp.single i 1, ∅)) (L (.b i .plus)) = 0 from by
          have := hL_bp_vac i (Finsupp.single i 1, ∅) 1; simpa using this]
        simp
      rw [hR_rhs] at hrel
      have hprod : θ.val (deg (.b i .plus)) (deg (.f j .minus)) *
          θ.val (deg (.b i .plus)) (deg (.f j .plus)) = 1 := by
        rw [hb.deg_f_minus j, θ.val_mul_neg_right]
      rw [hprod] at hrel
      linear_combination -hrel
    · have hrel0 := congrArg ρ (RingQuot.mkAlgHom_rel k (ParaRel.pfb_mixed1 (k := k) (I := I) (J := J) hk j i i .plus .minus .plus))
      have hRrel0 := hRalg_rel (ParaRel.pfb_mixed1 (k := k) (I := I) (J := J) hk j i i .plus .minus .plus)
      have hform : ∀ (X Y Z : Module.End k (FullFockTensor k I J)),
          (X * Y - Y * X) * Z + Z * (X * Y - Y * X) =
            (X * Y + (-1 : k) • (Y * X)) * Z + (1 : k) • (Z * (X * Y + (-1 : k) • (Y * X))) := by
        intro X Y Z
        have hn : ∀ A : Module.End k (FullFockTensor k I J), (-1 : k) • A = -A := fun A => by module
        simp only [one_smul, hn]; abel
      simp only [comm, anti, map_add, map_sub, map_mul, map_intCast, map_ofNat, genB, genF, hρ_gen,
        hRalg_gen, ↓reduceIte, Sign.diff_plus_minus, Int.cast_ofNat] at hrel0 hRrel0
      rw [hform] at hrel0 hRrel0
      have hrel := congrArg (ev (vac, (0, {j}))) hrel0
      have hRrel := congrArg (ev (vac, (0, {j}))) hRrel0
      rw [eval_trilinear_LR (ev (vac, (0, {j}))) (-1) 1
        (L (.f j .plus)) (R (.f j .plus)) (L (.b i .minus)) (R (.b i .minus))
        (L (.b i .plus)) (R (.b i .plus))
        _ _ _ _ _ _ (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _) (hint _ _)
        (hL_fp_vac j _) (hL_bp_vac i _) (hL_bm_end i _) (hR_bm_end i _)
        (hL_RR_vac _ _ _ _ (hstep_bm i)) (hL_RR_vac _ _ _ _ (hstep_bm i))
        (hLLL_vac _ _ _ _ (hne_sf j))] at hrel
      rw [hRrel, h_Lb_Rf, h_Lb_Lf_zero] at hrel
      have hR_rhs : ev (vac, (0, {j})) ((2 : Module.End k _) * (L (.f j .plus) + R (.f j .plus))) =
          ev (vac, (0, {j})) ((2 : Module.End k _) * R (.f j .plus)) := by
        have h2m : ∀ X : Module.End k (FullFockTensor k I J), (2 : Module.End k _) * X = (2 : k) • X := by
          intro X; rw [Algebra.smul_def, map_ofNat]
        rw [h2m, h2m, smul_add, map_add, map_smul, show ev (vac, (0, {j})) (L (.f j .plus)) = 0 from by
          have := hL_fp_vac j (0, {j}) 1; simpa using this]
        simp
      rw [hR_rhs] at hrel
      have hprod : θ.val (deg (.f j .plus)) (deg (.b i .minus)) *
          θ.val (deg (.f j .plus)) (deg (.b i .plus)) = 1 := by
        rw [hb.deg_b_minus i, θ.val_mul_neg_right]
      rw [hprod] at hrel
      linear_combination -hrel
  -- Helper: extract mixed SCR (`[b, f] = 0`) and SAR (`{b, f} = 0`)!
  have extract_SCR : kind = .SCR → ∀ (i : I) (j : J),
      θ.val (deg (.b i .plus)) (deg (.f j .plus)) = 1 ∧
      θ.val (deg (.f j .plus)) (deg (.b i .plus)) = 1 := by
    intro hk i j
    have hrel := congrArg ρ (RingQuot.mkAlgHom_rel k
      (ParaRel.scr_mixed (k := k) (I := I) (J := J) hk i j .plus .plus))
    have hfilt := hfilt_sing j
    have hsub : (Finsupp.single i 1 - Finsupp.single i 1 : I →₀ ℕ) = 0 := tsub_self _
    have hexp : comm (L (.b i .plus) + R (.b i .plus)) (L (.f j .plus) + R (.f j .plus)) =
        comm (L (.b i .plus)) (L (.f j .plus)) + comm (R (.b i .plus)) (R (.f j .plus)) +
        (1 - θ.val (deg (.f j .plus)) (deg (.b i .plus))) • (L (.b i .plus) * R (.f j .plus)) +
        (θ.val (deg (.b i .plus)) (deg (.f j .plus)) - 1) • (L (.f j .plus) * R (.b i .plus)) := by
      have h1 := hint (.f j .plus) (.b i .plus)
      have h2 := hint (.b i .plus) (.f j .plus)
      simp only [comm, sub_smul, one_smul]
      calc (L (.b i .plus) + R (.b i .plus)) * (L (.f j .plus) + R (.f j .plus)) -
            (L (.f j .plus) + R (.f j .plus)) * (L (.b i .plus) + R (.b i .plus))
          = (L (.b i .plus) * L (.f j .plus) - L (.f j .plus) * L (.b i .plus)) +
            (R (.b i .plus) * R (.f j .plus) - R (.f j .plus) * R (.b i .plus)) +
            (L (.b i .plus) * R (.f j .plus) - R (.f j .plus) * L (.b i .plus)) +
            (R (.b i .plus) * L (.f j .plus) - L (.f j .plus) * R (.b i .plus)) := by noncomm_ring
        _ = _ := by rw [h1, h2]; module
    simp only [comm, map_sub, map_mul, map_zero, genB, genF, hρ_gen] at hrel
    have h0 : comm (L (.b i .plus) + R (.b i .plus)) (L (.f j .plus) + R (.f j .plus)) = 0 := hrel
    rw [hexp] at h0
    have hLL : comm (L (.b i .plus)) (L (.f j .plus)) = 0 := by
      ext f ⟨s₁, s₂⟩
      have := congr_fun (congrArg (fun M : Module.End k _ => M (fun s => f (s, s₂)))
        (fullStBF_comm (k := k) i j .plus .plus)) s₁
      simpa [comm, L, fullStGen, FullStencil.leftEnd, FullStencil.toEnd, usesWas, hk] using this
    have hRR : comm (R (.b i .plus)) (R (.f j .plus)) = 0 := by
      have h1 := hRalg_rel (ParaRel.scr_mixed (k := k) (I := I) (J := J) hk i j .plus .plus)
      simpa [comm, genB, genF, hRalg_gen] using h1
    rw [hLL, hRR, add_zero, zero_add] at h0
    constructor
    · have hev := congr_fun (congrArg (fun M : Module.End k _ => M δvac) h0)
        ((0, {j}), (Finsupp.single i 1, ∅))
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Module.End.mul_apply, L, R, fullStGen,
        fullStB, fullStF, usesWas, hk, Bool.false_eq_true, FullStencil.leftEnd,
        FullStencil.rightEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Finsupp.zero_apply,
        Finsupp.single_eq_same, one_ne_zero, Finset.mem_singleton, Finset.erase_singleton,
        Finset.card_empty, pow_zero, hfilt, hsub, fullStateDeg_vac, Bicharacter.val_zero_right,
        vac, δvac, one_mul, mul_one, mul_zero, zero_add] at hev
      linear_combination hev
    · have hev := congr_fun (congrArg (fun M : Module.End k _ => M δvac) h0)
        ((Finsupp.single i 1, ∅), (0, {j}))
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Module.End.mul_apply, L, R, fullStGen,
        fullStB, fullStF, usesWas, hk, Bool.false_eq_true, FullStencil.leftEnd,
        FullStencil.rightEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Finsupp.zero_apply,
        Finsupp.single_eq_same, one_ne_zero, Finset.notMem_empty, Finset.mem_singleton,
        Finset.erase_singleton, Finset.card_empty, pow_zero, hfilt, hsub, fullStateDeg_vac,
        Bicharacter.val_zero_right, vac, δvac, one_mul, mul_one, mul_zero, add_zero] at hev
      linear_combination -hev
  have extract_SAR : kind = .SAR → ∀ (i : I) (j : J),
      θ.val (deg (.b i .plus)) (deg (.f j .plus)) = -1 ∧
      θ.val (deg (.f j .plus)) (deg (.b i .plus)) = -1 := by
    intro hk i j
    have hrel := congrArg ρ (RingQuot.mkAlgHom_rel k
      (ParaRel.sar_mixed (k := k) (I := I) (J := J) hk i j .plus .plus))
    have hfilt := hfilt_sing j
    have hsub : (Finsupp.single i 1 - Finsupp.single i 1 : I →₀ ℕ) = 0 := tsub_self _
    have hexp : anti (L (.b i .plus) + R (.b i .plus)) (L (.f j .plus) + R (.f j .plus)) =
        anti (L (.b i .plus)) (L (.f j .plus)) + anti (R (.b i .plus)) (R (.f j .plus)) +
        (1 + θ.val (deg (.f j .plus)) (deg (.b i .plus))) • (L (.b i .plus) * R (.f j .plus)) +
        (θ.val (deg (.b i .plus)) (deg (.f j .plus)) + 1) • (L (.f j .plus) * R (.b i .plus)) := by
      have h1 := hint (.f j .plus) (.b i .plus)
      have h2 := hint (.b i .plus) (.f j .plus)
      simp only [anti, add_smul, one_smul]
      calc (L (.b i .plus) + R (.b i .plus)) * (L (.f j .plus) + R (.f j .plus)) +
            (L (.f j .plus) + R (.f j .plus)) * (L (.b i .plus) + R (.b i .plus))
          = (L (.b i .plus) * L (.f j .plus) + L (.f j .plus) * L (.b i .plus)) +
            (R (.b i .plus) * R (.f j .plus) + R (.f j .plus) * R (.b i .plus)) +
            (L (.b i .plus) * R (.f j .plus) + R (.f j .plus) * L (.b i .plus)) +
            (R (.b i .plus) * L (.f j .plus) + L (.f j .plus) * R (.b i .plus)) := by noncomm_ring
        _ = _ := by rw [h1, h2]
    simp only [anti, map_add, map_mul, map_zero, genB, genF, hρ_gen] at hrel
    have h0 : anti (L (.b i .plus) + R (.b i .plus)) (L (.f j .plus) + R (.f j .plus)) = 0 := hrel
    rw [hexp] at h0
    have hLL : anti (L (.b i .plus)) (L (.f j .plus)) = 0 := by
      ext f ⟨s₁, s₂⟩
      have := congr_fun (congrArg (fun M : Module.End k _ => M (fun s => f (s, s₂)))
        (fullStBF_anti (k := k) i j .plus .plus)) s₁
      simpa [anti, L, fullStGen, FullStencil.leftEnd, FullStencil.toEnd, usesWas, hk] using this
    have hRR : anti (R (.b i .plus)) (R (.f j .plus)) = 0 := by
      have h1 := hRalg_rel (ParaRel.sar_mixed (k := k) (I := I) (J := J) hk i j .plus .plus)
      simpa [anti, genB, genF, hRalg_gen] using h1
    rw [hLL, hRR, add_zero, zero_add] at h0
    constructor
    · have hev := congr_fun (congrArg (fun M : Module.End k _ => M δvac) h0)
        ((0, {j}), (Finsupp.single i 1, ∅))
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Module.End.mul_apply, L, R, fullStGen,
        fullStB, fullStF, usesWas, hk, FullStencil.leftEnd, FullStencil.rightEnd,
        LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Finsupp.zero_apply, Finsupp.single_eq_same,
        one_ne_zero, Finset.mem_singleton, Finset.erase_singleton, Finset.card_empty, pow_zero,
        hfilt, hsub, fullStateDeg_vac, Bicharacter.val_zero_right, vac, δvac, one_mul, mul_one,
        mul_zero, zero_add] at hev
      linear_combination hev
    · have hev := congr_fun (congrArg (fun M : Module.End k _ => M δvac) h0)
        ((Finsupp.single i 1, ∅), (0, {j}))
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Module.End.mul_apply, L, R, fullStGen,
        fullStB, fullStF, usesWas, hk, FullStencil.leftEnd, FullStencil.rightEnd,
        LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Finsupp.zero_apply, Finsupp.single_eq_same,
        one_ne_zero, Finset.notMem_empty, Finset.mem_singleton, Finset.erase_singleton,
        Finset.card_empty, pow_zero, hfilt, hsub, fullStateDeg_vac, Bicharacter.val_zero_right,
        vac, δvac, one_mul, mul_one, mul_zero, add_zero] at hev
      linear_combination hev
  cases kind with
  | PB => exact extract_BB (by decide)
  | PF => exact extract_FF (by decide)
  | PBF => exact ⟨extract_BB (by decide), extract_FF (by decide), extract_PBF rfl⟩
  | PFB => exact ⟨extract_BB (by decide), extract_FF (by decide), extract_PFB rfl⟩
  | SCR => exact ⟨extract_BB (by decide), extract_FF (by decide), extract_SCR rfl⟩
  | SAR => exact ⟨extract_BB (by decide), extract_FF (by decide), extract_SAR rfl⟩

variable [DecidableEq J]

/-- **Main Classification Theorem (Theorem 4.4)**. -/
theorem braided_coprod_iff_compat (kind : ParaAlgKind) (deg : Gen I J → G)
    (θ : Bicharacter G k) (hb : IsBalancedDeg deg) :
    HasPrimitiveBraidedCoprod k kind deg θ ↔ BicharCompat kind deg θ :=
  ⟨compat_of_braided_coprod kind deg θ hb, braided_coprod_of_compat kind deg θ hb⟩

theorem pbf_iff_sar_braided (deg : Gen I J → G) (θ : Bicharacter G k) (hb : IsBalancedDeg deg) :
    HasPrimitiveBraidedCoprod k .PBF deg θ ↔ HasPrimitiveBraidedCoprod k .SAR deg θ := by
  rw [braided_coprod_iff_compat .PBF deg θ hb, braided_coprod_iff_compat .SAR deg θ hb]; rfl

theorem pfb_iff_scr_braided (deg : Gen I J → G) (θ : Bicharacter G k) (hb : IsBalancedDeg deg) :
    HasPrimitiveBraidedCoprod k .PFB deg θ ↔ HasPrimitiveBraidedCoprod k .SCR deg θ := by
  rw [braided_coprod_iff_compat .PFB deg θ hb, braided_coprod_iff_compat .SCR deg θ hb]; rfl

end Classification2

/-! ## Section 5: 2-Rank Obstruction, Parity Obstruction, Support Skew-Symmetry,
    and Exact Small-Group Classifications (`ℤ₂, ℤ₃, ℤ₄, ℤ₂ × ℤ₂`) -/

section ObstructionsAndSmallGroups

variable {k G : Type*} [CommRing k] [AddCommGroup G]

/-- Sign-to-`ZMod 2` helper when `(2 : k) ≠ 0` (`1 ↦ 0`, `-1 ↦ 1`). -/
noncomputable def signToZMod2 (x : k) : ZMod 2 :=
  by classical exact if x = 1 then 0 else 1

lemma neg_one_ne_one_of_two_ne_zero (h2 : (2 : k) ≠ 0) : (-1 : k) ≠ 1 := by
  intro h; apply h2
  have h1 : (2 : k) = 1 + 1 := by norm_num
  linear_combination h1 - h

lemma signToZMod2_mul (h2 : (2 : k) ≠ 0) {x y : k}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    signToZMod2 (x * y) = signToZMod2 x + signToZMod2 y := by
  have hne : (-1 : k) ≠ 1 := neg_one_ne_one_of_two_ne_zero h2
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
  simp [signToZMod2, hne] <;> decide

/-- **Theorem 5.1 (2-Rank Surjection Obstruction for `P_BF` and `SAR`)**:
For ANY abelian group `G` and ANY commutative ring `k` with `(2 : k) ≠ 0`, if `B, F ∈ G`
and `θ : Bicharacter G k` satisfy the `P_BF`/`SAR` equations `θ(B,B) = -1`, `θ(F,F) = 1`,
`θ(B,F) = -1`, `θ(F,B) = -1`, then the subgroup `H = ⟨B, F⟩ ≤ G` admits a SURJECTIVE
additive group homomorphism `ψ : H ↠ ZMod 2 × ZMod 2`! -/
theorem pbf_surjects_z2_z2 (h2 : (2 : k) ≠ 0) (θ : Bicharacter G k) (B F : G)
    (hBB : θ.val B B = -1) (hFF : θ.val F F = 1)
    (hBF : θ.val B F = -1) (hFB : θ.val F B = -1) :
    ∃ ψ : AddSubgroup.closure ({B, F} : Set G) →+ ZMod 2 × ZMod 2, Function.Surjective ψ := by
  let H := AddSubgroup.closure ({B, F} : Set G)
  have hsign : ∀ x ∈ H, (θ.val x B = 1 ∨ θ.val x B = -1) ∧ (θ.val x F = 1 ∨ θ.val x F = -1) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨Or.inr hBB, Or.inr hBF⟩
      · exact ⟨Or.inr hFB, Or.inl hFF⟩
    | zero => exact ⟨Or.inl (θ.val_zero_left B), Or.inl (θ.val_zero_left F)⟩
    | add y z _ _ ihy ihz =>
      constructor
      · rw [θ.val_add_left]; rcases ihy.1 with h1 | h1 <;> rcases ihz.1 with h2' | h2' <;>
        simp [h1, h2']
      · rw [θ.val_add_left]; rcases ihy.2 with h1 | h1 <;> rcases ihz.2 with h2' | h2' <;>
        simp [h1, h2']
    | neg y _ ihy =>
      constructor
      · rcases ihy.1 with h1 | h1
        · exact Or.inl (θ.val_neg_left_of_one h1)
        · exact Or.inr (θ.val_neg_left_of_neg_one h1)
      · rcases ihy.2 with h1 | h1
        · exact Or.inl (θ.val_neg_left_of_one h1)
        · exact Or.inr (θ.val_neg_left_of_neg_one h1)
  let ψ : H →+ ZMod 2 × ZMod 2 :=
    { toFun := fun x => (signToZMod2 (θ.val x.1 B), signToZMod2 (θ.val x.1 F))
      map_zero' := by simp [signToZMod2]
      map_add' := fun x y => by
        ext
        · simp only [AddSubgroup.coe_add, θ.val_add_left, Prod.fst_add]
          exact signToZMod2_mul h2 (hsign x.1 x.2).1 (hsign y.1 y.2).1
        · simp only [AddSubgroup.coe_add, θ.val_add_left, Prod.snd_add]
          exact signToZMod2_mul h2 (hsign x.1 x.2).2 (hsign y.1 y.2).2 }
  refine ⟨ψ, ?_⟩
  have hne : (-1 : k) ≠ 1 := neg_one_ne_one_of_two_ne_zero h2
  have hBm : B ∈ H := AddSubgroup.subset_closure (by simp)
  have hFm : F ∈ H := AddSubgroup.subset_closure (by simp)
  have hBFm : B + F ∈ H := AddSubgroup.add_mem H hBm hFm
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · refine ⟨0, Prod.ext ?_ ?_⟩
    · change signToZMod2 (θ.val 0 B) = 0; simp [signToZMod2]
    · change signToZMod2 (θ.val 0 F) = 0; simp [signToZMod2]
  · refine ⟨⟨B + F, hBFm⟩, Prod.ext ?_ ?_⟩
    · change signToZMod2 (θ.val (B + F) B) = 0; simp [signToZMod2, θ.val_add_left, hBB, hFB]
    · change signToZMod2 (θ.val (B + F) F) = 1; simp [signToZMod2, θ.val_add_left, hBF, hFF, hne]
  · refine ⟨⟨F, hFm⟩, Prod.ext ?_ ?_⟩
    · change signToZMod2 (θ.val F B) = 1; simp [signToZMod2, hFB, hne]
    · change signToZMod2 (θ.val F F) = 0; simp [signToZMod2, hFF]
  · refine ⟨⟨B, hBm⟩, Prod.ext ?_ ?_⟩
    · change signToZMod2 (θ.val B B) = 1; simp [signToZMod2, hBB, hne]
    · change signToZMod2 (θ.val B F) = 1; simp [signToZMod2, hBF, hne]

/-- **Theorem 5.2 (Impossibility for ALL Cyclic Groups — Ruling out `ℤ₂, ℤ₃, ℤ₄, ℤ₆, ℤ₈, ...`)**:
NO cyclic abelian group `G` (finite or infinite) admits a compatible `(G, θ)`-braided Hopf
structure on `P_BF` or `SAR`! -/
theorem pbf_no_cyclic (h2 : (2 : k) ≠ 0) [IsAddCyclic G] (θ : Bicharacter G k) (B F : G)
    (hBB : θ.val B B = -1) (hFF : θ.val F F = 1)
    (hBF : θ.val B F = -1) (hFB : θ.val F B = -1) : False := by
  rcases pbf_surjects_z2_z2 h2 θ B F hBB hFF hBF hFB with ⟨ψ, hsurj⟩
  rcases IsAddCyclic.exists_generator (α := G) with ⟨g₀, hg₀⟩
  rcases hg₀ B with ⟨u, hu⟩
  rcases hg₀ F with ⟨v, hv⟩
  -- Bézout: d = gcd(u, v) = gcdA u v * u + gcdB u v * v, so D = d • g₀ ∈ H = ⟨B, F⟩!
  set d : ℤ := (Int.gcd u v : ℤ)
  let H := AddSubgroup.closure ({B, F} : Set G)
  have hBm : B ∈ H := AddSubgroup.subset_closure (by simp)
  have hFm : F ∈ H := AddSubgroup.subset_closure (by simp)
  have hD_eq : d • g₀ = Int.gcdA u v • B + Int.gcdB u v • F := by
    rw [← hu, ← hv, ← mul_zsmul, ← mul_zsmul, ← add_zsmul]
    have hbez : d = u * Int.gcdA u v + v * Int.gcdB u v := Int.gcd_eq_gcd_ab u v
    rw [hbez]; congr 1; ring
  have hDm : d • g₀ ∈ H := by
    rw [hD_eq]; exact AddSubgroup.add_mem H (AddSubgroup.zsmul_mem H hBm _) (AddSubgroup.zsmul_mem H hFm _)
  let D : H := ⟨d • g₀, hDm⟩
  -- Every element of H is an integer multiple of D!
  have hH_cyc : ∀ x : H, ∃ m : ℤ, m • D = x := by
    rintro ⟨x, hx⟩
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · rcases Int.gcd_dvd_left u v with ⟨q, hq⟩
        have hq' : u = d * q := hq
        refine ⟨q, Subtype.ext ?_⟩
        change q • (d • g₀) = y
        rw [hy, ← mul_zsmul, mul_comm, ← hq']
        exact hu
      · rcases Int.gcd_dvd_right u v with ⟨q, hq⟩
        have hq' : v = d * q := hq
        refine ⟨q, Subtype.ext ?_⟩
        change q • (d • g₀) = y
        rw [hy, ← mul_zsmul, mul_comm, ← hq']
        exact hv
    | zero => exact ⟨0, Subtype.ext (by simp)⟩
    | add y z _ _ ihy ihz =>
      rcases ihy with ⟨m₁, hm₁⟩; rcases ihz with ⟨m₂, hm₂⟩
      refine ⟨m₁ + m₂, Subtype.ext ?_⟩
      simp [add_zsmul, congrArg Subtype.val hm₁, congrArg Subtype.val hm₂]
    | neg y _ ihy =>
      rcases ihy with ⟨m, hm⟩
      refine ⟨-m, Subtype.ext ?_⟩
      simp [neg_zsmul, congrArg Subtype.val hm]
  -- Hence the image of ψ has at most 2 elements `{0, ψ D}`, contradicting surjectivity onto `ZMod 2 × ZMod 2`!
  have h2val : ∀ w : ZMod 2 × ZMod 2, w = 0 ∨ w = ψ D := by
    intro w
    rcases hsurj w with ⟨x, rfl⟩
    rcases hH_cyc x with ⟨m, rfl⟩
    rw [map_zsmul]
    have hmod : ∀ (n : ℤ) (v : ZMod 2 × ZMod 2), n • v = 0 ∨ n • v = v := by
      intro n v
      rcases Int.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · left
        have h2v : (2 : ℤ) • v = 0 := by
          rcases v with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
        rw [show r + r = r * 2 by ring, mul_zsmul, h2v, zsmul_zero]
      · right
        have h2v : (2 : ℤ) • v = 0 := by
          rcases v with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
        rw [add_zsmul, mul_comm (2 : ℤ) r, mul_zsmul, h2v, zsmul_zero, zero_add, one_zsmul]
    exact hmod m (ψ D)
  -- Check the 3 nonzero elements `(1,0), (0,1), (1,1)` of `ZMod 2 × ZMod 2`: at least two must equal `ψ D`, impossible!
  have h10 := (h2val (1, 0)).resolve_left (by decide)
  have h01 := (h2val (0, 1)).resolve_left (by decide)
  have heq : ((1 : ZMod 2), (0 : ZMod 2)) = (0, 1) := h10.trans h01.symm
  exact absurd heq (by decide)

/-- Corollary: `ZMod n` NEVER admits a compatible `(ZMod n, θ)`-braided Hopf structure on `P_BF` or `SAR`. -/
theorem pbf_no_zmod (h2 : (2 : k) ≠ 0) (n : ℕ) [NeZero n] (θ : Bicharacter (ZMod n) k) (B F : ZMod n)
    (hBB : θ.val B B = -1) (hFF : θ.val F F = 1)
    (hBF : θ.val B F = -1) (hFB : θ.val F B = -1) : False :=
  pbf_no_cyclic h2 θ B F hBB hFF hBF hFB

/-- **Theorem 5.3 (Order Divisibility Obstruction for `P_BF` and `SAR`)**:
For any finite abelian group `G` admitting a compatible `P_BF` or `SAR` braided Hopf structure,
`4 ∣ Fintype.card G` (so `ℤ₂ × ℤ₂` of order 4 is the unique minimal finite abelian group!). -/
theorem pbf_card_div_four (h2 : (2 : k) ≠ 0) [Fintype G] (θ : Bicharacter G k) (B F : G)
    (hBB : θ.val B B = -1) (hFF : θ.val F F = 1)
    (hBF : θ.val B F = -1) (hFB : θ.val F B = -1) :
    4 ∣ Fintype.card G := by
  classical
  rcases pbf_surjects_z2_z2 h2 θ B F hBB hFF hBF hFB with ⟨ψ, hsurj⟩
  let H := AddSubgroup.closure ({B, F} : Set G)
  have hcard_z22 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  have h1 : Fintype.card (ZMod 2 × ZMod 2) ∣ Fintype.card H := by
    have heq := (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
    have hq := Fintype.card_congr heq
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
    simp only [Nat.card_eq_fintype_card] at hlag
    rw [hq] at hlag
    exact ⟨Fintype.card ψ.ker, hlag⟩
  have h2dvd : Fintype.card H ∣ Fintype.card G := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    simp only [Nat.card_eq_fintype_card] at hlag
    exact ⟨Fintype.card (G ⧸ H), by rw [mul_comm]; exact hlag⟩
  rw [← hcard_z22]
  exact dvd_trans h1 h2dvd

/-- **Theorem 5.4 (Parity Obstruction for `P_B`, `P_FB`, and `SCR`)**:
If `θ(B, B) = -1` in a finite abelian group `G` (with `(2 : k) ≠ 0`), then `2 ∣ Fintype.card G`
(excluding `ℤ₃` and all odd-order groups!). -/
theorem pb_card_even (h2 : (2 : k) ≠ 0) [Fintype G] (θ : Bicharacter G k) (B : G)
    (hBB : θ.val B B = -1) : 2 ∣ Fintype.card G := by
  classical
  let H := AddSubgroup.closure ({B} : Set G)
  have hsign : ∀ x ∈ H, θ.val x B = 1 ∨ θ.val x B = -1 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => rcases Set.mem_singleton_iff.mp hy with rfl; exact Or.inr hBB
    | zero => exact Or.inl (θ.val_zero_left B)
    | add y z _ _ ihy ihz =>
      rw [θ.val_add_left]; rcases ihy with h1 | h1 <;> rcases ihz with h2' | h2' <;> simp [h1, h2']
    | neg y _ ihy =>
      rcases ihy with h1 | h1
      · exact Or.inl (θ.val_neg_left_of_one h1)
      · exact Or.inr (θ.val_neg_left_of_neg_one h1)
  let ψ : H →+ ZMod 2 :=
    { toFun := fun x => signToZMod2 (θ.val x.1 B)
      map_zero' := by simp [signToZMod2]
      map_add' := fun x y => by
        simp only [AddSubgroup.coe_add, θ.val_add_left]
        exact signToZMod2_mul h2 (hsign x.1 x.2) (hsign y.1 y.2) }
  have hsurj : Function.Surjective ψ := by
    have hne : (-1 : k) ≠ 1 := neg_one_ne_one_of_two_ne_zero h2
    intro a; fin_cases a
    · exact ⟨0, by change signToZMod2 (θ.val 0 B) = 0; simp [signToZMod2]⟩
    · exact ⟨⟨B, AddSubgroup.subset_closure (Set.mem_singleton B)⟩, by
        change signToZMod2 (θ.val B B) = 1; simp [signToZMod2, hBB, hne]⟩
  have hcard_z2 : Fintype.card (ZMod 2) = 2 := by decide
  have h1 : Fintype.card (ZMod 2) ∣ Fintype.card H := by
    have heq := (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
    have hq := Fintype.card_congr heq
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
    simp only [Nat.card_eq_fintype_card] at hlag
    rw [hq] at hlag
    exact ⟨Fintype.card ψ.ker, hlag⟩
  have h2dvd : Fintype.card H ∣ Fintype.card G := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    simp only [Nat.card_eq_fintype_card] at hlag
    exact ⟨Fintype.card (G ⧸ H), by rw [mul_comm]; exact hlag⟩
  rw [← hcard_z2]
  exact dvd_trans h1 h2dvd

/-- **Theorem 5.5 (Automatic Support Skew-Symmetry / Color-Lie Theorem)**:
On the support subgroup `H = ⟨deg(g) : g ∈ Gen I J⟩ ≤ G`, EVERY compatible bicharacter `θ`
for ANY of the six paraparticle algebras restricts to a symmetric `{±1}`-valued (hence
skew-symmetric / color-Lie) bicharacter on `H × H`! -/
theorem support_auto_skew_symmetric {I J : Type*} [DecidableEq I] [DecidableEq J]
    (kind : ParaAlgKind) (deg : Gen I J → G) (θ : Bicharacter G k)
    (hb : IsBalancedDeg deg) (hc : BicharCompat kind deg θ)
    (hsupp : ∀ g₁ g₂ : Gen I J,
      (θ.val (deg g₁) (deg g₂) = 1 ∨ θ.val (deg g₁) (deg g₂) = -1) ∧
      θ.val (deg g₁) (deg g₂) = θ.val (deg g₂) (deg g₁)) :
    ∀ x ∈ AddSubgroup.closure (Set.range deg),
    ∀ y ∈ AddSubgroup.closure (Set.range deg),
      θ x y = θ y x ∧ θ x y * θ y x = 1 := by
  have hval : ∀ x ∈ AddSubgroup.closure (Set.range deg),
      ∀ y ∈ AddSubgroup.closure (Set.range deg),
      (θ.val x y = 1 ∨ θ.val x y = -1) ∧ θ.val x y = θ.val y x := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x' hx' =>
      rcases hx' with ⟨g₁, rfl⟩
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem y' hy' => rcases hy' with ⟨g₂, rfl⟩; exact hsupp g₁ g₂
      | zero => simp
      | add y₁ y₂ _ _ ih1 ih2 =>
        constructor
        · rw [θ.val_add_right]
          rcases ih1.1 with h1 | h1 <;> rcases ih2.1 with h2 | h2 <;> simp [h1, h2]
        · rw [θ.val_add_right, θ.val_add_left, ih1.2, ih2.2]
      | neg y₁ _ ih1 =>
        constructor
        · rcases ih1.1 with h1 | h1
          · exact Or.inl (θ.val_neg_right_of_one h1)
          · exact Or.inr (θ.val_neg_right_of_neg_one h1)
        · rcases ih1.1 with h1 | h1
          · rw [θ.val_neg_right_of_one h1, θ.val_neg_left_of_one (ih1.2.symm.trans h1)]
          · rw [θ.val_neg_right_of_neg_one h1, θ.val_neg_left_of_neg_one (ih1.2.symm.trans h1)]
    | zero =>
      intro y _; simp
    | add x₁ x₂ _ _ ih1 ih2 =>
      intro y hy
      constructor
      · rw [θ.val_add_left]
        rcases (ih1 y hy).1 with h1 | h1 <;> rcases (ih2 y hy).1 with h2 | h2 <;> simp [h1, h2]
      · rw [θ.val_add_left, θ.val_add_right, (ih1 y hy).2, (ih2 y hy).2]
    | neg x₁ _ ih1 =>
      intro y hy
      constructor
      · rcases (ih1 y hy).1 with h1 | h1
        · exact Or.inl (θ.val_neg_left_of_one h1)
        · exact Or.inr (θ.val_neg_left_of_neg_one h1)
      · rcases (ih1 y hy).1 with h1 | h1
        · rw [θ.val_neg_left_of_one h1, θ.val_neg_right_of_one ((ih1 y hy).2.symm.trans h1)]
        · rw [θ.val_neg_left_of_neg_one h1, θ.val_neg_right_of_neg_one ((ih1 y hy).2.symm.trans h1)]
  intro x hx y hy
  rcases hval x hx y hy with ⟨hpm, hsym⟩
  have h1 : θ x y = θ y x := Units.ext hsym
  have h2 : θ x y * θ y x = 1 := by
    apply Units.ext
    change θ.val x y * θ.val y x = 1
    rw [← hsym]
    rcases hpm with h | h <;> simp [h]
  exact ⟨h1, h2⟩

/-! ### Explicit `ℤ₂ × ℤ₂` and `ℤ₄` Classifications & Concrete Witnesses -/

abbrev K2 := ZMod 2 × ZMod 2

/-- Unit `(-1)^e ∈ kˣ` for `e : ZMod 2`. -/
def zmod2Sign (k : Type*) [CommRing k] (e : ZMod 2) : kˣ :=
  if e = 0 then 1 else -1

@[simp] lemma zmod2Sign_zero : zmod2Sign k 0 = 1 := rfl
@[simp] lemma zmod2Sign_one : zmod2Sign k 1 = -1 := by
  simp [zmod2Sign]

lemma zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign k (a + b) = zmod2Sign k a * zmod2Sign k b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
  simp [zmod2Sign, h10, h11]

/-- Parametrization of all 16 bicharacters on `K2 = ZMod 2 × ZMod 2` by a `2 × 2` matrix
`M : Fin 2 → Fin 2 → ZMod 2`: `θ_M((a₀,a₁), (b₀,b₁)) = (-1)^(a^T M b)`. -/
def k2Bichar (k : Type*) [CommRing k] (m00 m01 m10 m11 : ZMod 2) : Bicharacter K2 k where
  toFun a b := zmod2Sign k (a.1 * m00 * b.1 + a.1 * m01 * b.2 + a.2 * m10 * b.1 + a.2 * m11 * b.2)
  map_add_left' a₁ a₂ b := by
    rw [← zmod2Sign_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring
  map_add_right' a b₁ b₂ := by
    rw [← zmod2Sign_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The unique Yang–Jing color commutation factor on `K2 = ZMod 2 × ZMod 2`:
`M = [[1, 1], [1, 0]]`, i.e., `θ((a₀,a₁),(b₀,b₁)) = (-1)^(a₀b₀ + a₀b₁ + a₁b₀)`. -/
def yangJingBichar (k : Type*) [CommRing k] : Bicharacter K2 k := k2Bichar k 1 1 1 0

/-- **Theorem 5.6 (Direct Answer to Kanakoglou §3.2 Bullet 1 — Uniqueness on the Yang–Jing Grading)**:
On the Yang–Jing `(ℤ₂ × ℤ₂)`-grading `B = (1, 0), F = (0, 1)` of `P_BF` (over ANY ring `k`
with `(2 : k) ≠ 0`), out of ALL bicharacters `θ` on `ℤ₂ × ℤ₂`, `θ = yangJingBichar k` is the
UNIQUE compatible bicharacter! No alternative braiding exists on the Yang–Jing grading. -/
theorem yang_jing_unique_bichar (_h2 : (2 : k) ≠ 0) (θ : Bicharacter K2 k)
    (hBB : θ.val (1, 0) (1, 0) = -1) (hFF : θ.val (0, 1) (0, 1) = 1)
    (hBF : θ.val (1, 0) (0, 1) = -1) (hFB : θ.val (0, 1) (1, 0) = -1) :
    θ = yangJingBichar k := by
  ext a b
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  have h10 : θ.toFun (1, 0) (1, 0) = -1 := Units.ext hBB
  have h01 : θ.toFun (0, 1) (0, 1) = 1 := Units.ext hFF
  have h1001 : θ.toFun (1, 0) (0, 1) = -1 := Units.ext hBF
  have h0110 : θ.toFun (0, 1) (1, 0) = -1 := Units.ext hFB
  have h0l : ∀ x : K2, θ.toFun (0, 0) x = 1 := fun x => θ.map_zero_left x
  have h0r : ∀ x : K2, θ.toFun x (0, 0) = 1 := fun x => θ.map_zero_right x
  have haddL : ∀ x y z : K2, θ.toFun (x + y) z = θ.toFun x z * θ.toFun y z := θ.map_add_left'
  have haddR : ∀ x y z : K2, θ.toFun x (y + z) = θ.toFun x y * θ.toFun x z := θ.map_add_right'
  have h11 : ((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) + (0, 1) := by decide
  have h11_10 : θ.toFun (1, 1) (1, 0) = 1 := by rw [h11, haddL, h10, h0110]; simp
  have h11_01 : θ.toFun (1, 1) (0, 1) = -1 := by rw [h11, haddL, h1001, h01]; simp
  have h10_11 : θ.toFun (1, 0) (1, 1) = 1 := by rw [h11, haddR, h10, h1001]; simp
  have h01_11 : θ.toFun (0, 1) (1, 1) = -1 := by rw [h11, haddR, h0110, h01]; simp
  have h11_11 : θ.toFun (1, 1) (1, 1) = -1 := by rw [h11, haddL, haddR, haddR, h10, h1001, h0110, h01]; simp
  have h1p1 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
  simp [yangJingBichar, k2Bichar, h0l, h0r, h10, h01, h1001, h0110,
    h11_10, h11_01, h10_11, h01_11, h11_11, h1p1, h1ne0, zmod2Sign]

/-- Concrete witness of a genuinely new `ℤ₄`-graded braided Hopf structure on `P_FB` where
`deg(b⁺) = 1 ≠ 3 = deg(b⁻)` (`2 · deg(b⁺) ≠ 0` in `ℤ₄`)! -/
def zmod4ParityBichar (k : Type*) [CommRing k] : Bicharacter (ZMod 4) k where
  toFun a b := zmod2Sign k (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a * b))
  map_add_left' a₁ a₂ b := by
    rw [← zmod2Sign_add]; congr 1
    rw [add_mul, map_add]
  map_add_right' a b₁ b₂ := by
    rw [← zmod2Sign_add]; congr 1
    rw [mul_add, map_add]

theorem zmod4_pfb_distinct_pm_witness (_h2 : (2 : k) ≠ 0) :
    let deg : Gen Unit Unit → ZMod 4 := fun
      | .b () .plus => 1
      | .b () .minus => 3
      | .f () .plus => 2
      | .f () .minus => 2
    deg (.b () .plus) ≠ deg (.b () .minus) ∧
    IsBalancedDeg deg ∧
    HasPrimitiveBraidedCoprod k .PFB deg (zmod4ParityBichar k) := by
  intro deg
  have hne : deg (.b () .plus) ≠ deg (.b () .minus) := by decide
  have hbal : IsBalancedDeg deg := by
    constructor <;> intro u <;> cases u <;> decide
  have hc1 : (ZMod.cast (1 : ZMod 4) : ZMod 2) = 1 := by decide
  have hc2 : (ZMod.cast (2 : ZMod 4) : ZMod 2) = 0 := by decide
  refine ⟨hne, hbal, ?_⟩
  rw [braided_coprod_iff_compat .PFB deg (zmod4ParityBichar k) hbal]
  refine ⟨?_, ?_, ?_⟩
  · intro _ _; simp [deg, zmod4ParityBichar, Bicharacter.val, hc1]
  · intro _ _; simp [deg, zmod4ParityBichar, Bicharacter.val, hc2]
  · intro _ _; constructor <;> simp [deg, zmod4ParityBichar, Bicharacter.val, hc2]

/-- Concrete witness of a STRICTLY NON-SKEW-SYMMETRIC (non-triangular R-matrix, non-color-Lie)
compatible `(ℤ₂ × ℤ₂, θ)`-braided Hopf structure on `P_FB` and `SCR`! -/
def nonSkewPFBBichar (k : Type*) [CommRing k] : Bicharacter K2 k := k2Bichar k 1 1 0 0

theorem z2z2_pfb_nonskew_witness (h2 : (2 : k) ≠ 0) :
    let deg : Gen Unit Unit → K2 := fun
      | .b () _ => (1, 0)
      | .f () _ => (0, 0)
    ¬ (nonSkewPFBBichar k).IsSkewSymmetric ∧
    IsBalancedDeg deg ∧
    HasPrimitiveBraidedCoprod k .PFB deg (nonSkewPFBBichar k) := by
  intro deg
  have hns : ¬ (nonSkewPFBBichar k).IsSkewSymmetric := by
    intro h
    have h1 := congrArg Units.val (h (1, 0) (0, 1))
    simp [nonSkewPFBBichar, k2Bichar, zmod2Sign] at h1
    exact neg_one_ne_one_of_two_ne_zero h2 h1
  have hbal : IsBalancedDeg deg := by
    constructor <;> intro u <;> cases u <;> decide
  refine ⟨hns, hbal, ?_⟩
  rw [braided_coprod_iff_compat .PFB deg (nonSkewPFBBichar k) hbal]
  refine ⟨?_, ?_, ?_⟩
  · intro _ _; simp [deg, nonSkewPFBBichar, k2Bichar, Bicharacter.val, zmod2Sign]
  · intro _ _; simp [deg, nonSkewPFBBichar, k2Bichar, Bicharacter.val, zmod2Sign]
  · intro _ _; constructor <;> simp [deg, nonSkewPFBBichar, k2Bichar, Bicharacter.val, zmod2Sign]

/-- Exact finite-enumeration counts of compatible `(B, F, M)` triples on `K2 = ZMod 2 × ZMod 2`
(split into skew-symmetric vs strictly non-skew-symmetric):
* `P_BF`: 6 total (6 skew-symmetric, 0 non-skew-symmetric);
* `P_FB`: 30 total (18 skew-symmetric, 12 strictly non-skew-symmetric);
* `P_B`: 24 total (12 skew-symmetric, 12 strictly non-skew-symmetric). -/
def k2Eval (M : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) (a b : K2) : ZMod 2 :=
  a.1 * M.1 * b.1 + a.1 * M.2.1 * b.2 + a.2 * M.2.2.1 * b.1 + a.2 * M.2.2.2 * b.2

def k2IsSkew (M : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) : Bool :=
  decide (M.2.1 = M.2.2.1)

theorem k2_exact_counts :
    -- P_BF: 6 total, 6 skew, 0 non-skew
    ((Finset.univ : Finset (K2 × K2 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))).filter
      fun t => k2Eval t.2.2 t.1 t.1 = 1 ∧ k2Eval t.2.2 t.2.1 t.2.1 = 0 ∧
               k2Eval t.2.2 t.1 t.2.1 = 1 ∧ k2Eval t.2.2 t.2.1 t.1 = 1).card = 6 ∧
    ((Finset.univ : Finset (K2 × K2 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))).filter
      fun t => k2Eval t.2.2 t.1 t.1 = 1 ∧ k2Eval t.2.2 t.2.1 t.2.1 = 0 ∧
               k2Eval t.2.2 t.1 t.2.1 = 1 ∧ k2Eval t.2.2 t.2.1 t.1 = 1 ∧
               k2IsSkew t.2.2 = true).card = 6 ∧
    -- P_FB: 30 total, 18 skew, 12 non-skew
    ((Finset.univ : Finset (K2 × K2 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))).filter
      fun t => k2Eval t.2.2 t.1 t.1 = 1 ∧ k2Eval t.2.2 t.2.1 t.2.1 = 0 ∧
               k2Eval t.2.2 t.1 t.2.1 = 0 ∧ k2Eval t.2.2 t.2.1 t.1 = 0).card = 30 ∧
    ((Finset.univ : Finset (K2 × K2 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))).filter
      fun t => k2Eval t.2.2 t.1 t.1 = 1 ∧ k2Eval t.2.2 t.2.1 t.2.1 = 0 ∧
               k2Eval t.2.2 t.1 t.2.1 = 0 ∧ k2Eval t.2.2 t.2.1 t.1 = 0 ∧
               k2IsSkew t.2.2 = true).card = 18 ∧
    ((Finset.univ : Finset (K2 × K2 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))).filter
      fun t => k2Eval t.2.2 t.1 t.1 = 1 ∧ k2Eval t.2.2 t.2.1 t.2.1 = 0 ∧
               k2Eval t.2.2 t.1 t.2.1 = 0 ∧ k2Eval t.2.2 t.2.1 t.1 = 0 ∧
               k2IsSkew t.2.2 = false).card = 12 ∧
    -- P_B: 24 total, 12 skew, 12 non-skew
    ((Finset.univ : Finset (K2 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))).filter
      fun t => k2Eval t.2 t.1 t.1 = 1).card = 24 ∧
    ((Finset.univ : Finset (K2 × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))).filter
      fun t => k2Eval t.2 t.1 t.1 = 1 ∧ k2IsSkew t.2 = true).card = 12 := by
  decide

end ObstructionsAndSmallGroups

/-! ## Section 6: Scheunert Universal R-Matrices on `k[ℤ₂ × ℤ₂]` &
    Complete Radford–Majid Bosonization `A ⋊_θ kG` (Research Objectives 2 & 3) -/

section UniversalRMatrix

variable {k : Type*} [Field k]

/-- Canonical bicharacter pairing `⟨a, g⟩ = (-1)^(a₀g₀ + a₁g₁)` on `K2 = ZMod 2 × ZMod 2`. -/
def k2Char (k : Type*) [CommRing k] (a g : K2) : k :=
  (zmod2Sign k (a.1 * g.1 + a.2 * g.2) : k)

/-- Scheunert's Universal R-Matrix `R_θ ∈ k[K2] ⊗ k[K2]` (represented by its coefficient
function `K2 × K2 → k`, matching Kanakoglou p. 7). -/
def k2RMat (θ : Bicharacter K2 k) (p : K2 × K2) : k :=
  (16 : k)⁻¹ * ∑ a : K2, ∑ b : K2, θ.val a b * k2Char k a p.1 * k2Char k b p.2

/-- Convolution multiplication in `k[K2] ⊗ k[K2]`. -/
def k2Conv2 (A B : K2 × K2 → k) (p : K2 × K2) : k :=
  ∑ g₁ : K2, ∑ h₁ : K2, A (g₁, h₁) * B (p.1 - g₁, p.2 - h₁)

/-- Convolution multiplication in `k[K2] ⊗ k[K2] ⊗ k[K2]`. -/
def k2Conv3 (A B : K2 × K2 × K2 → k) (p : K2 × K2 × K2) : k :=
  ∑ g₁ : K2, ∑ g₂ : K2, ∑ g₃ : K2, A (g₁, g₂, g₃) * B (p.1 - g₁, p.2.1 - g₂, p.2.2 - g₃)

/-- Identity `1 ⊗ 1` in `k[K2] ⊗ k[K2]`. -/
def k2One2 (p : K2 × K2) : k := if p = (0, 0) then 1 else 0

/-- Swap `R₂₁`. -/
def k2Swap (A : K2 × K2 → k) (p : K2 × K2) : k := A (p.2, p.1)

/-- Coproducts `(Δ ⊗ id)(R)` and `(id ⊗ Δ)(R)` in `k[K2]^⊗3`. -/
def k2DeltaL (A : K2 × K2 → k) (p : K2 × K2 × K2) : k :=
  if p.1 = p.2.1 then A (p.1, p.2.2) else 0

def k2DeltaR (A : K2 × K2 → k) (p : K2 × K2 × K2) : k :=
  if p.2.1 = p.2.2 then A (p.1, p.2.1) else 0

/-- Embeddings `R₁₂, R₁₃, R₂₃` in `k[K2]^⊗3`. -/
def k2R12 (A : K2 × K2 → k) (p : K2 × K2 × K2) : k := if p.2.2 = 0 then A (p.1, p.2.1) else 0
def k2R13 (A : K2 × K2 → k) (p : K2 × K2 × K2) : k := if p.2.1 = 0 then A (p.1, p.2.2) else 0
def k2R23 (A : K2 × K2 → k) (p : K2 × K2 × K2) : k := if p.1 = 0 then A (p.2.1, p.2.2) else 0

/-- Primitive orthogonal idempotents `e_a = (1/4) ∑_g ⟨a, g⟩ g` in `k[K2]`. -/
def k2Idemp (a g : K2) : k := (4 : k)⁻¹ * k2Char k a g

/-- Expansion in the tensor-idempotent basis of `k[K2]^⊗2` and `k[K2]^⊗3`. -/
def k2Eval2 (F : K2 × K2 → k) (p : K2 × K2) : k :=
  ∑ a : K2, ∑ b : K2, F (a, b) * k2Idemp a p.1 * k2Idemp b p.2

def k2Eval3 (F : K2 × K2 × K2 → k) (p : K2 × K2 × K2) : k :=
  ∑ a : K2, ∑ b : K2, ∑ c : K2, F (a, b, c) * k2Idemp a p.1 * k2Idemp b p.2.1 * k2Idemp c p.2.2

/-- Every bicharacter `θ` on `K2 = ZMod 2 × ZMod 2` over a field `k` is one of the 16 `k2Bichar`s! -/
lemma k2_bichar_eq_matrix (θ : Bicharacter K2 k) :
    ∃ m00 m01 m10 m11 : ZMod 2, θ = k2Bichar k m00 m01 m10 m11 := by
  have hsq : ∀ g h : K2, θ.val g h = 1 ∨ θ.val g h = -1 := by
    intro g h
    have h2g : g + g = 0 := by rcases g with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
    have hm : θ.val g h * θ.val g h = 1 := by
      rw [← θ.val_add_left, h2g, θ.val_zero_left]
    have hfac : (θ.val g h - 1) * (θ.val g h + 1) = 0 := by linear_combination hm
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have pick : ∀ g h : K2, ∃ e : ZMod 2, θ g h = zmod2Sign k e := by
    intro g h
    rcases hsq g h with h1 | h2
    · exact ⟨0, Units.ext h1⟩
    · exact ⟨1, Units.ext h2⟩
  rcases pick (1, 0) (1, 0) with ⟨m00, h00⟩
  rcases pick (1, 0) (0, 1) with ⟨m01, h01⟩
  rcases pick (0, 1) (1, 0) with ⟨m10, h10⟩
  rcases pick (0, 1) (0, 1) with ⟨m11, h11⟩
  refine ⟨m00, m01, m10, m11, ?_⟩
  ext ⟨a0, a1⟩ ⟨b0, b1⟩
  have h0l : ∀ x : K2, θ.toFun (0, 0) x = 1 := fun x => θ.map_zero_left x
  have h0r : ∀ x : K2, θ.toFun x (0, 0) = 1 := fun x => θ.map_zero_right x
  have haddL : ∀ x y z : K2, θ.toFun (x + y) z = θ.toFun x z * θ.toFun y z := θ.map_add_left'
  have haddR : ∀ x y z : K2, θ.toFun x (y + z) = θ.toFun x y * θ.toFun x z := θ.map_add_right'
  have h11g : ((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) + (0, 1) := by decide
  have h11_10 : θ.toFun (1, 1) (1, 0) = zmod2Sign k (m00 + m10) := by
    rw [h11g, haddL, h00, h10, ← zmod2Sign_add]
  have h11_01 : θ.toFun (1, 1) (0, 1) = zmod2Sign k (m01 + m11) := by
    rw [h11g, haddL, h01, h11, ← zmod2Sign_add]
  have h10_11 : θ.toFun (1, 0) (1, 1) = zmod2Sign k (m00 + m01) := by
    rw [h11g, haddR, h00, h01, ← zmod2Sign_add]
  have h01_11 : θ.toFun (0, 1) (1, 1) = zmod2Sign k (m10 + m11) := by
    rw [h11g, haddR, h10, h11, ← zmod2Sign_add]
  have h11_11 : θ.toFun (1, 1) (1, 1) = zmod2Sign k (m00 + m01 + m10 + m11) := by
    rw [h11g, haddL, haddR, haddR, h00, h01, h10, h11, ← zmod2Sign_add, ← zmod2Sign_add, ← zmod2Sign_add]
    congr 1; ring
  rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
  simp [k2Bichar, h0l, h0r, h00, h01, h10, h11, h11_10, h11_01, h10_11, h01_11, h11_11]

private lemma k2_sub_eq_add (g h : K2) : g - h = g + h := by
  rcases g with ⟨g0, g1⟩; rcases h with ⟨h0, h1⟩
  fin_cases g0 <;> fin_cases g1 <;> fin_cases h0 <;> fin_cases h1 <;> decide

private lemma k2Char_symm (a g : K2) : k2Char k a g = k2Char k g a := by
  simp only [k2Char]; congr 2; ring

private lemma k2Char_add_r (a g h : K2) : k2Char k a (g + h) = k2Char k a g * k2Char k a h := by
  simp only [k2Char]
  have : a.1 * (g.1 + h.1) + a.2 * (g.2 + h.2) =
      (a.1 * g.1 + a.2 * g.2) + (a.1 * h.1 + a.2 * h.2) := by ring
  simp only [Prod.fst_add, Prod.snd_add, this, zmod2Sign_add, Units.val_mul]

private lemma k2Char_sub_r (a g h : K2) : k2Char k a (g - h) = k2Char k a g * k2Char k a h := by
  rw [k2_sub_eq_add, k2Char_add_r]

private lemma k2Char_add_l (a b g : K2) : k2Char k (a + b) g = k2Char k a g * k2Char k b g := by
  rw [k2Char_symm (a + b) g, k2Char_add_r, k2Char_symm g a, k2Char_symm g b]

private lemma sum_zmod2 (f : ZMod 2 → k) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma k2Char_orth (a b : K2) :
    ∑ g : K2, k2Char k a g * k2Char k b g = if a = b then (4 : k) else 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
  simp [k2Char, zmod2Sign, Fintype.sum_prod_type, sum_zmod2, h10, h11] <;> ring

private lemma k2Idemp_conv (h2 : (2 : k) ≠ 0) (a b g : K2) :
    ∑ g₁ : K2, k2Idemp (k := k) a g₁ * k2Idemp (k := k) b (g - g₁) =
      if a = b then k2Idemp (k := k) a g else 0 := by
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  calc ∑ g₁ : K2, k2Idemp (k := k) a g₁ * k2Idemp (k := k) b (g - g₁)
      = (4 : k)⁻¹ * (4 : k)⁻¹ * k2Char k b g * ∑ g₁ : K2, k2Char k a g₁ * k2Char k b g₁ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ => ?_
        simp only [k2Idemp, k2Char_sub_r]; ring
    _ = (4 : k)⁻¹ * (4 : k)⁻¹ * k2Char k b g * (if a = b then (4 : k) else 0) := by
        rw [k2Char_orth]
    _ = if a = b then k2Idemp (k := k) a g else 0 := by
        split_ifs with hab
        · subst hab; simp only [k2Idemp]; field_simp [h4]
        · ring

private lemma k2Idemp_sum (h2 : (2 : k) ≠ 0) (g : K2) :
    ∑ a : K2, k2Idemp (k := k) a g = if g = 0 then 1 else 0 := by
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases g with ⟨g0, g1⟩
  rcases zmod2_eq_zero_or_one g0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one g1 with rfl | rfl <;>
  simp [k2Idemp, k2Char, zmod2Sign, Fintype.sum_prod_type, sum_zmod2, h10, h11, Prod.mk_eq_zero] <;>
  field_simp [h4] <;> ring

private lemma k2Idemp_diag (h2 : (2 : k) ≠ 0) (c g h : K2) :
    (if g = h then k2Idemp (k := k) c g else 0) =
      ∑ a : K2, k2Idemp (k := k) a g * k2Idemp (k := k) (c + a) h := by
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hsym : ∑ a : K2, k2Char k a g * k2Char k a h = if g = h then (4 : k) else 0 := by
    simpa only [k2Char_symm] using k2Char_orth (k := k) g h
  symm
  calc ∑ a : K2, k2Idemp (k := k) a g * k2Idemp (k := k) (c + a) h
      = (4 : k)⁻¹ * (4 : k)⁻¹ * k2Char k c h * ∑ a : K2, k2Char k a g * k2Char k a h := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        simp only [k2Idemp, k2Char_add_l]; ring
    _ = (4 : k)⁻¹ * (4 : k)⁻¹ * k2Char k c h * (if g = h then (4 : k) else 0) := by
        rw [hsym]
    _ = if g = h then k2Idemp (k := k) c g else 0 := by
        split_ifs with hgh
        · subst hgh; simp only [k2Idemp]; field_simp [h4]
        · ring

private lemma k2Conv1_idemp (h2 : (2 : k) ≠ 0) (u v : K2 → k) (g : K2) :
    ∑ g₁ : K2, (∑ a : K2, u a * k2Idemp (k := k) a g₁) *
               (∑ b : K2, v b * k2Idemp (k := k) b (g - g₁)) =
      ∑ a : K2, (u a * v a) * k2Idemp (k := k) a g := by
  calc ∑ g₁ : K2, (∑ a : K2, u a * k2Idemp a g₁) * (∑ b : K2, v b * k2Idemp b (g - g₁))
      = ∑ g₁ : K2, ∑ a : K2, ∑ b : K2, (u a * v b) * (k2Idemp a g₁ * k2Idemp b (g - g₁)) := by
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a : K2, ∑ g₁ : K2, ∑ b : K2, (u a * v b) * (k2Idemp a g₁ * k2Idemp b (g - g₁)) :=
        Finset.sum_comm
    _ = ∑ a : K2, ∑ b : K2, (u a * v b) * ∑ g₁ : K2, k2Idemp a g₁ * k2Idemp b (g - g₁) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
    _ = ∑ a : K2, (u a * v a) * k2Idemp a g := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [k2Idemp_conv h2]

private lemma k2Eval2_conv2 (h2 : (2 : k) ≠ 0) (F G : K2 × K2 → k) :
    k2Conv2 (k2Eval2 F) (k2Eval2 G) = k2Eval2 (fun q => F q * G q) := by
  funext ⟨p1, p2⟩
  simp only [k2Conv2, k2Eval2]
  have h1 : ∀ g₁ h₁ : K2,
      (∑ a : K2, ∑ b : K2, F (a, b) * k2Idemp a g₁ * k2Idemp b h₁) =
        ∑ a : K2, (∑ b : K2, F (a, b) * k2Idemp b h₁) * k2Idemp a g₁ := fun g₁ h₁ => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
  have h2' : ∀ g₁ h₁ : K2,
      (∑ a : K2, ∑ b : K2, G (a, b) * k2Idemp a g₁ * k2Idemp b h₁) =
        ∑ a : K2, (∑ b : K2, G (a, b) * k2Idemp b h₁) * k2Idemp a g₁ := fun g₁ h₁ => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
  calc ∑ g₁ : K2, ∑ h₁ : K2,
        (∑ a : K2, ∑ b : K2, F (a, b) * k2Idemp a g₁ * k2Idemp b h₁) *
        (∑ a : K2, ∑ b : K2, G (a, b) * k2Idemp a (p1 - g₁) * k2Idemp b (p2 - h₁))
      = ∑ h₁ : K2, ∑ g₁ : K2,
          (∑ a : K2, (∑ b : K2, F (a, b) * k2Idemp b h₁) * k2Idemp a g₁) *
          (∑ a : K2, (∑ b : K2, G (a, b) * k2Idemp b (p2 - h₁)) * k2Idemp a (p1 - g₁)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun g₁ _ => by rw [h1, h2']
    _ = ∑ h₁ : K2, ∑ a : K2,
          ((∑ b : K2, F (a, b) * k2Idemp b h₁) * (∑ b : K2, G (a, b) * k2Idemp b (p2 - h₁))) *
          k2Idemp a p1 := by
        refine Finset.sum_congr rfl fun h₁ _ => k2Conv1_idemp h2 _ _ p1
    _ = ∑ a : K2, (∑ h₁ : K2, (∑ b : K2, F (a, b) * k2Idemp b h₁) *
          (∑ b : K2, G (a, b) * k2Idemp b (p2 - h₁))) * k2Idemp a p1 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul ..).symm
    _ = ∑ a : K2, (∑ b : K2, (F (a, b) * G (a, b)) * k2Idemp b p2) * k2Idemp a p1 := by
        refine Finset.sum_congr rfl fun a _ => by rw [k2Conv1_idemp h2]
    _ = ∑ a : K2, ∑ b : K2, (F (a, b) * G (a, b)) * k2Idemp a p1 * k2Idemp b p2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring

private lemma k2Eval3_conv3 (h2 : (2 : k) ≠ 0) (F G : K2 × K2 × K2 → k) :
    k2Conv3 (k2Eval3 F) (k2Eval3 G) = k2Eval3 (fun q => F q * G q) := by
  funext ⟨p1, p2, p3⟩
  simp only [k2Conv3]
  have hsplit : ∀ (H : K2 × K2 × K2 → k) (g1 g2 g3 : K2),
      k2Eval3 H (g1, g2, g3) =
        ∑ a : K2, (k2Eval2 (fun q => H (a, q.1, q.2)) (g2, g3)) * k2Idemp a g1 := by
    intro H g1 g2 g3
    simp only [k2Eval3, k2Eval2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
  calc ∑ g₁ : K2, ∑ g₂ : K2, ∑ g₃ : K2,
        k2Eval3 F (g₁, g₂, g₃) * k2Eval3 G (p1 - g₁, p2 - g₂, p3 - g₃)
      = ∑ g₂ : K2, ∑ g₃ : K2, ∑ g₁ : K2,
          (∑ a : K2, k2Eval2 (fun q => F (a, q.1, q.2)) (g₂, g₃) * k2Idemp a g₁) *
          (∑ a : K2, k2Eval2 (fun q => G (a, q.1, q.2)) (p2 - g₂, p3 - g₃) * k2Idemp a (p1 - g₁)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g₃ _ => Finset.sum_congr rfl fun g₁ _ => by
          rw [hsplit F, hsplit G]
    _ = ∑ g₂ : K2, ∑ g₃ : K2, ∑ a : K2,
          (k2Eval2 (fun q => F (a, q.1, q.2)) (g₂, g₃) *
           k2Eval2 (fun q => G (a, q.1, q.2)) (p2 - g₂, p3 - g₃)) * k2Idemp a p1 := by
        refine Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun g₃ _ =>
          k2Conv1_idemp h2 _ _ p1
    _ = ∑ a : K2, (k2Conv2 (k2Eval2 (fun q => F (a, q.1, q.2)))
                           (k2Eval2 (fun q => G (a, q.1, q.2))) (p2, p3)) * k2Idemp a p1 := by
        simp only [k2Conv2]
        conv_lhs => enter [2, g₂]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g₂ _ => by rw [Finset.sum_mul]
    _ = ∑ a : K2, k2Eval2 (fun q => F (a, q.1, q.2) * G (a, q.1, q.2)) (p2, p3) * k2Idemp a p1 := by
        refine Finset.sum_congr rfl fun a _ => by rw [k2Eval2_conv2 h2]
    _ = k2Eval3 (fun q => F q * G q) (p1, p2, p3) := by
        rw [hsplit (fun q => F q * G q)]

private lemma k2Eval2_inj (h2 : (2 : k) ≠ 0) {F G : K2 × K2 → k}
    (h : k2Eval2 F = k2Eval2 G) : F = G := by
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hextract : ∀ (H : K2 × K2 → k) (a b : K2),
      ∑ g : K2, ∑ h' : K2, k2Eval2 H (g, h') * k2Char k a g * k2Char k b h' = H (a, b) := by
    intro H a b
    simp only [k2Eval2, k2Idemp]
    calc ∑ g : K2, ∑ h' : K2,
          (∑ c : K2, ∑ d : K2, H (c, d) * ((4 : k)⁻¹ * k2Char k c g) *
            ((4 : k)⁻¹ * k2Char k d h')) * k2Char k a g * k2Char k b h'
        = ∑ c : K2, ∑ d : K2, H (c, d) * (4 : k)⁻¹ * (4 : k)⁻¹ *
            ((∑ g : K2, k2Char k c g * k2Char k a g) *
             (∑ h' : K2, k2Char k d h' * k2Char k b h')) := by
          have hstep1 : ∀ g h' : K2,
              (∑ c : K2, ∑ d : K2, H (c, d) * ((4 : k)⁻¹ * k2Char k c g) *
                ((4 : k)⁻¹ * k2Char k d h')) * k2Char k a g * k2Char k b h' =
              ∑ c : K2, ∑ d : K2, H (c, d) * (4 : k)⁻¹ * (4 : k)⁻¹ *
                ((k2Char k c g * k2Char k a g) * (k2Char k d h' * k2Char k b h')) := by
            intro g h'
            simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun d _ => by ring
          simp_rw [hstep1]
          rw [Finset.sum_comm]
          conv_lhs => enter [2, h']; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          conv_lhs => enter [2, h']; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_mul]
      _ = H (a, b) := by
          simp_rw [k2Char_orth]
          simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          field_simp [h4]
  funext ⟨a, b⟩
  rw [← hextract F a b, ← hextract G a b, h]

/-- **Theorem 6.1 (Complete Scheunert Quasitriangularity, YBE, and Triangularity Equivalence on `k[ℤ₂ × ℤ₂]`)**:
For EVERY field `k` with `(2 : k) ≠ 0` and EVERY bicharacter `θ` on `K2 = ℤ₂ × ℤ₂`:
1. `R_θ * R_θ = 1 ⊗ 1` (invertibility);
2. `(Δ ⊗ id)(R_θ) = R₁₃ R₂₃` (left quasitriangularity);
3. `(id ⊗ Δ)(R_θ) = R₁₃ R₁₂` (right quasitriangularity);
4. `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` (Quantum Yang–Baxter Equation);
5. `R₂₁ R₁₂ = 1 ⊗ 1 ↔ θ.IsSkewSymmetric` (triangularity iff color commutation factor)! -/
theorem k2RMat_quasitriangular (h2 : (2 : k) ≠ 0) (θ : Bicharacter K2 k) :
    k2Conv2 (k2RMat θ) (k2RMat θ) = k2One2 ∧
    k2DeltaL (k2RMat θ) = k2Conv3 (k2R13 (k2RMat θ)) (k2R23 (k2RMat θ)) ∧
    k2DeltaR (k2RMat θ) = k2Conv3 (k2R13 (k2RMat θ)) (k2R12 (k2RMat θ)) ∧
    k2Conv3 (k2Conv3 (k2R12 (k2RMat θ)) (k2R13 (k2RMat θ))) (k2R23 (k2RMat θ)) =
      k2Conv3 (k2Conv3 (k2R23 (k2RMat θ)) (k2R13 (k2RMat θ))) (k2R12 (k2RMat θ)) ∧
    (k2Conv2 (k2Swap (k2RMat θ)) (k2RMat θ) = k2One2 ↔ θ.IsSkewSymmetric) := by
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h16eq : (16 : k)⁻¹ = (4 : k)⁻¹ * (4 : k)⁻¹ := by
    have : (16 : k) = 4 * 4 := by norm_num
    rw [this, mul_inv]
  have hR : k2RMat θ = k2Eval2 (fun q => θ.val q.1 q.2) := by
    funext ⟨p1, p2⟩
    simp only [k2RMat, k2Eval2, k2Idemp, h16eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hOne : (k2One2 : K2 × K2 → k) = k2Eval2 (fun _ => 1) := by
    funext ⟨p1, p2⟩
    simp only [k2One2, k2Eval2, one_mul]
    have : ∑ a : K2, ∑ b : K2, k2Idemp (k := k) a p1 * k2Idemp (k := k) b p2 =
        (∑ a : K2, k2Idemp (k := k) a p1) * (∑ b : K2, k2Idemp (k := k) b p2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [this, k2Idemp_sum h2, k2Idemp_sum h2]
    by_cases h1 : p1 = 0 <;> by_cases h2' : p2 = 0 <;> simp [h1, h2']
  have hSwap : k2Swap (k2RMat θ) = k2Eval2 (fun q => θ.val q.2 q.1) := by
    rw [hR]; funext ⟨p1, p2⟩
    simp only [k2Swap, k2Eval2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hR12 : k2R12 (k2RMat θ) = k2Eval3 (fun q => θ.val q.1 q.2.1) := by
    rw [hR]; funext ⟨p1, p2, p3⟩
    simp only [k2R12, k2Eval2, k2Eval3]
    have hsum : ∑ a : K2, ∑ b : K2, ∑ c : K2,
        θ.val a b * k2Idemp a p1 * k2Idemp b p2 * k2Idemp c p3 =
        (∑ a : K2, ∑ b : K2, θ.val a b * k2Idemp a p1 * k2Idemp b p2) *
          (∑ c : K2, k2Idemp c p3) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
    rw [hsum, k2Idemp_sum h2]; split_ifs <;> ring
  have hR13 : k2R13 (k2RMat θ) = k2Eval3 (fun q => θ.val q.1 q.2.2) := by
    rw [hR]; funext ⟨p1, p2, p3⟩
    simp only [k2R13, k2Eval2, k2Eval3]
    have hsum : ∑ a : K2, ∑ b : K2, ∑ c : K2,
        θ.val a c * k2Idemp a p1 * k2Idemp b p2 * k2Idemp c p3 =
        (∑ a : K2, ∑ c : K2, θ.val a c * k2Idemp a p1 * k2Idemp c p3) *
          (∑ b : K2, k2Idemp b p2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, k2Idemp_sum h2]; split_ifs <;> ring
  have hR23 : k2R23 (k2RMat θ) = k2Eval3 (fun q => θ.val q.2.1 q.2.2) := by
    rw [hR]; funext ⟨p1, p2, p3⟩
    simp only [k2R23, k2Eval2, k2Eval3]
    have hsum : ∑ a : K2, ∑ b : K2, ∑ c : K2,
        θ.val b c * k2Idemp a p1 * k2Idemp b p2 * k2Idemp c p3 =
        (∑ b : K2, ∑ c : K2, θ.val b c * k2Idemp b p2 * k2Idemp c p3) *
          (∑ a : K2, k2Idemp a p1) := by
      rw [Finset.sum_comm]
      conv_lhs => enter [2, b]; rw [Finset.sum_comm]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsum, k2Idemp_sum h2]; split_ifs <;> ring
  have hDL : k2DeltaL (k2RMat θ) = k2Eval3 (fun q => θ.val (q.1 + q.2.1) q.2.2) := by
    rw [hR]; funext ⟨p1, p2, p3⟩
    simp only [k2DeltaL, k2Eval2, k2Eval3]
    have h1 : (if p1 = p2 then ∑ d : K2, ∑ c : K2, θ.val d c * k2Idemp d p1 * k2Idemp c p3 else 0) =
        ∑ d : K2, ∑ c : K2, θ.val d c * (if p1 = p2 then k2Idemp d p1 else 0) * k2Idemp c p3 := by
      split_ifs <;> simp
    rw [h1]
    simp_rw [k2Idemp_diag h2]
    calc ∑ d : K2, ∑ c : K2, θ.val d c * (∑ a : K2, k2Idemp a p1 * k2Idemp (d + a) p2) * k2Idemp c p3
        = ∑ a : K2, ∑ d : K2, ∑ c : K2, θ.val d c * k2Idemp a p1 * k2Idemp (d + a) p2 * k2Idemp c p3 := by
          have hinner : ∀ d c : K2,
              θ.val d c * (∑ a : K2, k2Idemp a p1 * k2Idemp (d + a) p2) * k2Idemp c p3 =
              ∑ a : K2, θ.val d c * k2Idemp a p1 * k2Idemp (d + a) p2 * k2Idemp c p3 := by
            intro d c; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
          simp_rw [hinner]
          conv_lhs => enter [2, d]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ a : K2, ∑ b : K2, ∑ c : K2, θ.val (a + b) c * k2Idemp a p1 * k2Idemp b p2 * k2Idemp c p3 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun d => ?_
          have hda : a + (d + a) = d := by
            rcases a with ⟨a0, a1⟩; rcases d with ⟨d0, d1⟩
            fin_cases a0 <;> fin_cases a1 <;> fin_cases d0 <;> fin_cases d1 <;> decide
          simp [Equiv.addRight, hda]
  have hDR : k2DeltaR (k2RMat θ) = k2Eval3 (fun q => θ.val q.1 (q.2.1 + q.2.2)) := by
    rw [hR]; funext ⟨p1, p2, p3⟩
    simp only [k2DeltaR, k2Eval2, k2Eval3]
    have h1 : (if p2 = p3 then ∑ a : K2, ∑ d : K2, θ.val a d * k2Idemp a p1 * k2Idemp d p2 else 0) =
        ∑ a : K2, ∑ d : K2, θ.val a d * k2Idemp a p1 * (if p2 = p3 then k2Idemp d p2 else 0) := by
      split_ifs <;> simp
    rw [h1]
    simp_rw [k2Idemp_diag h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ d : K2, θ.val a d * k2Idemp a p1 * (∑ b : K2, k2Idemp b p2 * k2Idemp (d + b) p3)
        = ∑ b : K2, ∑ d : K2, θ.val a d * k2Idemp a p1 * k2Idemp b p2 * k2Idemp (d + b) p3 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ b : K2, ∑ c : K2, θ.val a (b + c) * k2Idemp a p1 * k2Idemp b p2 * k2Idemp c p3 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun d => ?_
          have hdb : b + (d + b) = d := by
            rcases b with ⟨b0, b1⟩; rcases d with ⟨d0, d1⟩
            fin_cases b0 <;> fin_cases b1 <;> fin_cases d0 <;> fin_cases d1 <;> decide
          simp [Equiv.addRight, hdb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Invertibility: R * R = 1
    rw [hR, k2Eval2_conv2 h2, hOne]
    congr 1; funext ⟨a, b⟩
    have ha : a + a = 0 := by rcases a with ⟨a0, a1⟩; fin_cases a0 <;> fin_cases a1 <;> decide
    rw [← θ.val_add_left, ha, θ.val_zero_left]
  · -- 2. Left quasitriangularity: (Δ ⊗ id)(R) = R₁₃ R₂₃
    rw [hDL, hR13, hR23, k2Eval3_conv3 h2]
    congr 1; funext ⟨a, b, c⟩; exact θ.val_add_left a b c
  · -- 3. Right quasitriangularity: (id ⊗ Δ)(R) = R₁₃ R₁₂
    rw [hDR, hR13, hR12, k2Eval3_conv3 h2]
    congr 1; funext ⟨a, b, c⟩; rw [mul_comm]; exact θ.val_add_right a b c
  · -- 4. Quantum Yang-Baxter Equation: R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂
    rw [hR12, hR13, hR23, k2Eval3_conv3 h2, k2Eval3_conv3 h2, k2Eval3_conv3 h2, k2Eval3_conv3 h2]
    congr 1; funext ⟨a, b, c⟩; ring
  · -- 5. Triangularity: R₂₁ R₁₂ = 1 ↔ IsSkewSymmetric
    rw [hSwap, hR, k2Eval2_conv2 h2, hOne]
    constructor
    · intro heq a b
      have hfg := congr_fun (k2Eval2_inj h2 heq) (a, b)
      exact Units.ext (by simpa [Bicharacter.val, mul_comm] using hfg)
    · intro hskew
      congr 1; funext ⟨a, b⟩
      have h := congrArg Units.val (hskew b a)
      simpa [Bicharacter.val] using h

/-- **Corollary 6.2 (Explicit 4-Term Non-Triangular Universal R-Matrix for `P_FB` and `SCR`)**:
For the non-skew-symmetric bicharacter `nonSkewPFBBichar k` (`M = [[1,1],[0,0]]`), Scheunert's
universal R-matrix collapses to the explicit 4-term quasitriangular, strictly NON-triangular element
`R_ns = (1/2) (1⊗1 + 1⊗g₁g₂ + g₁⊗1 - g₁⊗g₁g₂)`! -/
theorem k2RMat_nonSkewPFB_explicit (h2 : (2 : k) ≠ 0) :
    (∀ g h : K2, k2RMat (nonSkewPFBBichar k) (g, h) =
      if g = (0, 0) ∧ h = (0, 0) then (2 : k)⁻¹
      else if g = (0, 0) ∧ h = (1, 1) then (2 : k)⁻¹
      else if g = (1, 0) ∧ h = (0, 0) then (2 : k)⁻¹
      else if g = (1, 0) ∧ h = (1, 1) then -((2 : k)⁻¹)
      else 0) ∧
    k2Conv2 (k2Swap (k2RMat (nonSkewPFBBichar k))) (k2RMat (nonSkewPFBBichar k)) ≠ k2One2 := by
  have h16 : (16 : k) ≠ 0 := by
    have h4 : (4 : k) ≠ 0 := by
      have : (4 : k) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have : (16 : k) = 4 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h4 h4
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · rintro ⟨g0, g1⟩ ⟨h0, h1⟩
    rcases zmod2_eq_zero_or_one g0 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one g1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one h0 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one h1 with rfl | rfl <;>
    simp [k2RMat, nonSkewPFBBichar, k2Bichar, Bicharacter.val, k2Char, zmod2Sign,
      Fintype.sum_prod_type, sum_zmod2, h10, h11] <;>
    (try field_simp [h2, h16]) <;> (try ring) <;> (try simp [h16])
  · rw [ne_eq, (k2RMat_quasitriangular h2 (nonSkewPFBBichar k)).2.2.2.2]
    exact (z2z2_pfb_nonskew_witness h2).1

end UniversalRMatrix

/-! ## Section 6B: Complete Radford–Majid Bosonization `A ⋊_θ kG` for ALL Six Paraparticle Algebras
    and Arbitrary Compatible `(G, θ)` (Research Objective 3) -/

section Bosonization

variable {k : Type*} [CommRing k]
variable {G : Type*} [AddCommGroup G]
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- Defining relations of the Radford–Majid smash product / bosonization `A ⋊_θ kG`:
`K_0 = 1`, `K_g K_h = K_{g+h}`, `K_g x = θ(g, |x|) x K_g`, together with all defining
paraparticle relations `ParaRel k kind` on the generators `x ∈ Gen I J`. -/
inductive BosRel (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    FreeAlgebra k (Gen I J ⊕ G) → FreeAlgebra k (Gen I J ⊕ G) → Prop
  | gen_rel {x y : FreeAlgebra k (Gen I J)} :
      ParaRel k kind x y →
      BosRel k deg θ kind
        (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a)) x)
        (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a)) y)
  | grp_one :
      BosRel k deg θ kind (FreeAlgebra.ι k (Sum.inr (0 : G))) 1
  | grp_mul (g h : G) :
      BosRel k deg θ kind
        (FreeAlgebra.ι k (Sum.inr g) * FreeAlgebra.ι k (Sum.inr h))
        (FreeAlgebra.ι k (Sum.inr (g + h)))
  | comm_rule (g : G) (a : Gen I J) :
      BosRel k deg θ kind
        (FreeAlgebra.ι k (Sum.inr g) * FreeAlgebra.ι k (Sum.inl a))
        (θ.val g (deg a) • (FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inr g)))

abbrev BosAlg (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :=
  RingQuot (BosRel k deg θ kind)

def mkBos (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    FreeAlgebra k (Gen I J ⊕ G) →ₐ[k] BosAlg k deg θ kind :=
  RingQuot.mkAlgHom k (BosRel k deg θ kind)

def bosGen (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) (a : Gen I J) :
    BosAlg k deg θ kind :=
  mkBos k deg θ kind (FreeAlgebra.ι k (Sum.inl a))

def bosK (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) (g : G) :
    BosAlg k deg θ kind :=
  mkBos k deg θ kind (FreeAlgebra.ι k (Sum.inr g))

/-- Ordinary (UNBRAIDED!) tensor product algebra `B ⊗ B` of `B = BosAlg k deg θ kind`,
where left and right tensor factors commute strictly (`(1 ⊗ v)(u ⊗ 1) = (u ⊗ 1)(1 ⊗ v)`). -/
inductive OrdTensorRel (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    FreeAlgebra k ((Gen I J ⊕ G) ⊕ (Gen I J ⊕ G)) →
    FreeAlgebra k ((Gen I J ⊕ G) ⊕ (Gen I J ⊕ G)) → Prop
  | left_rel {x y : FreeAlgebra k (Gen I J ⊕ G)} :
      BosRel k deg θ kind x y →
      OrdTensorRel k deg θ kind
        (FreeAlgebra.lift k (fun u => FreeAlgebra.ι k (Sum.inl u)) x)
        (FreeAlgebra.lift k (fun u => FreeAlgebra.ι k (Sum.inl u)) y)
  | right_rel {x y : FreeAlgebra k (Gen I J ⊕ G)} :
      BosRel k deg θ kind x y →
      OrdTensorRel k deg θ kind
        (FreeAlgebra.lift k (fun u => FreeAlgebra.ι k (Sum.inr u)) x)
        (FreeAlgebra.lift k (fun u => FreeAlgebra.ι k (Sum.inr u)) y)
  | commute (u v : Gen I J ⊕ G) :
      OrdTensorRel k deg θ kind
        (FreeAlgebra.ι k (Sum.inr v) * FreeAlgebra.ι k (Sum.inl u))
        (FreeAlgebra.ι k (Sum.inl u) * FreeAlgebra.ι k (Sum.inr v))

abbrev OrdTensorAlg (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :=
  RingQuot (OrdTensorRel k deg θ kind)

def mkOT (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    FreeAlgebra k ((Gen I J ⊕ G) ⊕ (Gen I J ⊕ G)) →ₐ[k] OrdTensorAlg k deg θ kind :=
  RingQuot.mkAlgHom k (OrdTensorRel k deg θ kind)

def otL (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    BosAlg k deg θ kind →ₐ[k] OrdTensorAlg k deg θ kind :=
  RingQuot.liftAlgHom k
    ⟨(mkOT k deg θ kind).comp (FreeAlgebra.lift k (fun u => FreeAlgebra.ι k (Sum.inl u))),
     fun _ _ h => RingQuot.mkAlgHom_rel k (OrdTensorRel.left_rel h)⟩

def otR (k : Type*) [CommRing k] {G : Type*} [AddCommGroup G]
    (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    BosAlg k deg θ kind →ₐ[k] OrdTensorAlg k deg θ kind :=
  RingQuot.liftAlgHom k
    ⟨(mkOT k deg θ kind).comp (FreeAlgebra.lift k (fun u => FreeAlgebra.ι k (Sum.inr u))),
     fun _ _ h => RingQuot.mkAlgHom_rel k (OrdTensorRel.right_rel h)⟩

lemma bosK_zero (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) :
    bosK k deg θ kind 0 = 1 := by
  have h := RingQuot.mkAlgHom_rel k (BosRel.grp_one (k := k) (deg := deg) (θ := θ) (kind := kind))
  simpa [bosK, mkBos] using h

lemma bosK_mul (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind) (g h : G) :
    bosK k deg θ kind g * bosK k deg θ kind h = bosK k deg θ kind (g + h) := by
  have hr := RingQuot.mkAlgHom_rel k (BosRel.grp_mul (k := k) (deg := deg) (θ := θ) (kind := kind) g h)
  simpa [bosK, mkBos, map_mul] using hr

lemma bosK_gen_comm (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind)
    (g : G) (a : Gen I J) :
    bosK k deg θ kind g * bosGen k deg θ kind a =
      θ.val g (deg a) • (bosGen k deg θ kind a * bosK k deg θ kind g) := by
  have hr := RingQuot.mkAlgHom_rel k (BosRel.comm_rule (k := k) (deg := deg) (θ := θ) (kind := kind) g a)
  simpa [bosK, bosGen, mkBos, map_mul, map_smul] using hr

lemma bosGen_K_neg (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind)
    (a : Gen I J) (g : G) :
    bosGen k deg θ kind a * bosK k deg θ kind (-g) =
      θ.val g (deg a) • (bosK k deg θ kind (-g) * bosGen k deg θ kind a) := by
  rw [bosK_gen_comm, smul_smul, ← θ.val_add_left, add_neg_cancel, θ.val_zero_left, one_smul]

lemma otR_otL_comm (deg : Gen I J → G) (θ : Bicharacter G k) (kind : ParaAlgKind)
    (u v : Gen I J ⊕ G) :
    otR k deg θ kind (mkBos k deg θ kind (FreeAlgebra.ι k v)) *
    otL k deg θ kind (mkBos k deg θ kind (FreeAlgebra.ι k u)) =
    otL k deg θ kind (mkBos k deg θ kind (FreeAlgebra.ι k u)) *
    otR k deg θ kind (mkBos k deg θ kind (FreeAlgebra.ι k v)) := by
  have hr := RingQuot.mkAlgHom_rel k (OrdTensorRel.commute (k := k) (deg := deg) (θ := θ) (kind := kind) u v)
  simpa [otL, otR, mkBos, mkOT, map_mul] using hr

/-- Ordinary counit `ε : A ⋊_θ kG → k` sending `K_g ↦ 1` and `x_a ↦ 0`. -/
def bosCounit (kind : ParaAlgKind) (deg : Gen I J → G) (θ : Bicharacter G k) :
    BosAlg k deg θ kind →ₐ[k] k := by
  let εfree : FreeAlgebra k (Gen I J ⊕ G) →ₐ[k] k :=
    FreeAlgebra.lift k (Sum.elim (fun _ => (0 : k)) (fun _ => (1 : k)))
  have hzero : ∀ x : FreeAlgebra k (Gen I J),
      εfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a)) x) =
        FreeAlgebra.lift k (fun _ : Gen I J => (0 : k)) x := by
    intro x
    have hcomp : εfree.comp (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))) =
        FreeAlgebra.lift k (fun _ : Gen I J => (0 : k)) := by
      apply FreeAlgebra.hom_ext; ext a; simp [εfree]
    exact AlgHom.congr_fun hcomp x
  refine RingQuot.liftAlgHom k ⟨εfree, ?_⟩
  intro x y hr
  cases hr with
  | grp_one => simp [εfree]
  | grp_mul g h => simp [εfree]
  | comm_rule g a => simp [εfree]
  | gen_rel h =>
    rw [hzero, hzero]
    cases h <;> simp only [comm, anti, genB, genF, map_sub, map_add, map_mul, map_zero,
      FreeAlgebra.lift_ι_apply, mul_zero, zero_mul, sub_self, add_zero] <;>
    (try split_ifs) <;> simp [genB, genF]

/-- **Theorem 6.3 (Ordinary Unbraided Comultiplication on the Bosonization `A ⋊_θ kG`)**:
For EVERY `kind`, arbitrary abelian group `G`, balanced `deg`, and compatible bicharacter `θ`
(INCLUDING strictly non-skew-symmetric `θ`!), `BosAlg k deg θ kind` carries a well-defined
ORDINARY (unbraided) algebra homomorphism `Δ̂ : A ⋊_θ kG → (A ⋊_θ kG) ⊗ (A ⋊_θ kG)` with
`Δ̂(K_g) = K_g ⊗ K_g` and `Δ̂(x) = x ⊗ 1 + K_{|x|} ⊗ x`! -/
theorem bosCoprod_exists (kind : ParaAlgKind) (deg : Gen I J → G) (θ : Bicharacter G k)
    (hb : IsBalancedDeg deg) (hc : BicharCompat kind deg θ) :
    ∃ Δ : BosAlg k deg θ kind →ₐ[k] OrdTensorAlg k deg θ kind,
      (∀ g : G, Δ (bosK k deg θ kind g) =
        otL k deg θ kind (bosK k deg θ kind g) * otR k deg θ kind (bosK k deg θ kind g)) ∧
      (∀ a : Gen I J, Δ (bosGen k deg θ kind a) =
        otL k deg θ kind (bosGen k deg θ kind a) +
        otL k deg θ kind (bosK k deg θ kind (deg a)) * otR k deg θ kind (bosGen k deg θ kind a)) := by
  let L := otL k deg θ kind
  let R := otR k deg θ kind
  let Lx : Gen I J → OrdTensorAlg k deg θ kind := fun a => L (bosGen k deg θ kind a)
  let Rx : Gen I J → OrdTensorAlg k deg θ kind := fun a =>
    L (bosK k deg θ kind (deg a)) * R (bosGen k deg θ kind a)
  let Δfree : FreeAlgebra k (Gen I J ⊕ G) →ₐ[k] OrdTensorAlg k deg θ kind :=
    FreeAlgebra.lift k (Sum.elim (fun a => Lx a + Rx a)
      (fun g => L (bosK k deg θ kind g) * R (bosK k deg θ kind g)))
  have hRL_comm : ∀ u v : Gen I J ⊕ G,
      R (mkBos k deg θ kind (FreeAlgebra.ι k v)) * L (mkBos k deg θ kind (FreeAlgebra.ι k u)) =
      L (mkBos k deg θ kind (FreeAlgebra.ι k u)) * R (mkBos k deg θ kind (FreeAlgebra.ι k v)) :=
    otR_otL_comm deg θ kind
  have hR_L_gen : ∀ (v : Gen I J) (u : Gen I J),
      R (bosGen k deg θ kind v) * L (bosGen k deg θ kind u) =
      L (bosGen k deg θ kind u) * R (bosGen k deg θ kind v) :=
    fun v u => hRL_comm (Sum.inl u) (Sum.inl v)
  have hR_L_K : ∀ (v : Gen I J) (g : G),
      R (bosGen k deg θ kind v) * L (bosK k deg θ kind g) =
      L (bosK k deg θ kind g) * R (bosGen k deg θ kind v) :=
    fun v g => hRL_comm (Sum.inr g) (Sum.inl v)
  have hRK_L_gen : ∀ (g : G) (u : Gen I J),
      R (bosK k deg θ kind g) * L (bosGen k deg θ kind u) =
      L (bosGen k deg θ kind u) * R (bosK k deg θ kind g) :=
    fun g u => hRL_comm (Sum.inl u) (Sum.inr g)
  have hRK_L_K : ∀ (g h : G),
      R (bosK k deg θ kind g) * L (bosK k deg θ kind h) =
      L (bosK k deg θ kind h) * R (bosK k deg θ kind g) :=
    fun g h => hRL_comm (Sum.inr h) (Sum.inr g)
  -- Braided interchange `Rx b * Lx a = θ(deg b, deg a) • (Lx a * Rx b)` arises automatically!
  have hint : ∀ a b : Gen I J, Rx b * Lx a = θ.val (deg b) (deg a) • (Lx a * Rx b) := by
    intro a b
    simp only [Rx, Lx]
    calc L (bosK k deg θ kind (deg b)) * R (bosGen k deg θ kind b) * L (bosGen k deg θ kind a)
        = L (bosK k deg θ kind (deg b)) * (R (bosGen k deg θ kind b) * L (bosGen k deg θ kind a)) := mul_assoc _ _ _
      _ = L (bosK k deg θ kind (deg b)) * (L (bosGen k deg θ kind a) * R (bosGen k deg θ kind b)) := by
          rw [hR_L_gen]
      _ = L (bosK k deg θ kind (deg b) * bosGen k deg θ kind a) * R (bosGen k deg θ kind b) := by
          rw [← mul_assoc, ← map_mul]
      _ = L (θ.val (deg b) (deg a) • (bosGen k deg θ kind a * bosK k deg θ kind (deg b))) *
            R (bosGen k deg θ kind b) := by rw [bosK_gen_comm]
      _ = θ.val (deg b) (deg a) • (L (bosGen k deg θ kind a) *
            (L (bosK k deg θ kind (deg b)) * R (bosGen k deg θ kind b))) := by
          simp [map_smul, map_mul, smul_mul_assoc, mul_assoc]
  have hRL_neg : ∀ a b : Gen I J, θ.val (deg b) (deg a) = -1 → Rx b * Lx a = -(Lx a * Rx b) :=
    fun a b h => by rw [hint a b, h]; module
  have hRL_pos : ∀ a b : Gen I J, θ.val (deg b) (deg a) = 1 → Rx b * Lx a = Lx a * Rx b :=
    fun a b h => by rw [hint a b, h, one_smul]
  have hRL2 : ∀ a b c : Gen I J, ∀ qac qbc : k,
      θ.val (deg c) (deg a) = qac → θ.val (deg c) (deg b) = qbc →
      Rx c * (Lx a * Lx b) = (qac * qbc) • ((Lx a * Lx b) * Rx c) := by
    intro a b c qac qbc ha hbq
    calc Rx c * (Lx a * Lx b) = (Rx c * Lx a) * Lx b := (mul_assoc _ _ _).symm
      _ = (qac • (Lx a * Rx c)) * Lx b := by rw [hint a c, ha]
      _ = qac • (Lx a * (Rx c * Lx b)) := by simp [smul_mul_assoc, mul_assoc]
      _ = qac • (Lx a * (qbc • (Lx b * Rx c))) := by rw [hint b c, hbq]
      _ = (qac * qbc) • ((Lx a * Lx b) * Rx c) := by simp [mul_smul_comm, smul_smul, mul_assoc]
  have hR2L : ∀ a b c : Gen I J, ∀ qac qbc : k,
      θ.val (deg a) (deg c) = qac → θ.val (deg b) (deg c) = qbc →
      (Rx a * Rx b) * Lx c = (qac * qbc) • (Lx c * (Rx a * Rx b)) := by
    intro a b c qac qbc ha hbq
    calc (Rx a * Rx b) * Lx c = Rx a * (Rx b * Lx c) := by rw [mul_assoc]
      _ = Rx a * (qbc • (Lx c * Rx b)) := by rw [hint c b, hbq]
      _ = qbc • ((Rx a * Lx c) * Rx b) := by simp [mul_smul_comm, mul_assoc]
      _ = qbc • ((qac • (Lx c * Rx a)) * Rx b) := by rw [hint c a, ha]
      _ = (qac * qbc) • (Lx c * (Rx a * Rx b)) := by simp [smul_mul_assoc, smul_smul, mul_assoc, mul_comm qbc qac]
  -- Multiplication of `Rx` elements pulls out the total group element `L(K_{∑ deg})`!
  have hRx_mul2 : ∀ a b : Gen I J,
      Rx a * Rx b = L (bosK k deg θ kind (deg a + deg b)) *
        R (bosGen k deg θ kind a * bosGen k deg θ kind b) := by
    intro a b
    simp only [Rx]
    calc L (bosK k deg θ kind (deg a)) * R (bosGen k deg θ kind a) *
          (L (bosK k deg θ kind (deg b)) * R (bosGen k deg θ kind b))
        = L (bosK k deg θ kind (deg a)) *
          (R (bosGen k deg θ kind a) * L (bosK k deg θ kind (deg b))) *
          R (bosGen k deg θ kind b) := by simp only [mul_assoc]
      _ = L (bosK k deg θ kind (deg a)) *
          (L (bosK k deg θ kind (deg b)) * R (bosGen k deg θ kind a)) *
          R (bosGen k deg θ kind b) := by rw [hR_L_K]
      _ = L (bosK k deg θ kind (deg a) * bosK k deg θ kind (deg b)) *
          R (bosGen k deg θ kind a * bosGen k deg θ kind b) := by
          simp only [map_mul, mul_assoc]
      _ = _ := by rw [bosK_mul]
  have hRx_mul3 : ∀ a b c : Gen I J,
      Rx a * Rx b * Rx c = L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (bosGen k deg θ kind a * bosGen k deg θ kind b * bosGen k deg θ kind c) := by
    intro a b c
    rw [hRx_mul2]
    simp only [Rx]
    have hR2_K : R (bosGen k deg θ kind a * bosGen k deg θ kind b) * L (bosK k deg θ kind (deg c)) =
        L (bosK k deg θ kind (deg c)) * R (bosGen k deg θ kind a * bosGen k deg θ kind b) := by
      simp only [map_mul]
      calc R (bosGen k deg θ kind a) * R (bosGen k deg θ kind b) * L (bosK k deg θ kind (deg c))
          = R (bosGen k deg θ kind a) * (R (bosGen k deg θ kind b) * L (bosK k deg θ kind (deg c))) := mul_assoc _ _ _
        _ = R (bosGen k deg θ kind a) * (L (bosK k deg θ kind (deg c)) * R (bosGen k deg θ kind b)) := by rw [hR_L_K]
        _ = (R (bosGen k deg θ kind a) * L (bosK k deg θ kind (deg c))) * R (bosGen k deg θ kind b) := (mul_assoc _ _ _).symm
        _ = (L (bosK k deg θ kind (deg c)) * R (bosGen k deg θ kind a)) * R (bosGen k deg θ kind b) := by rw [hR_L_K]
        _ = _ := mul_assoc _ _ _
    calc L (bosK k deg θ kind (deg a + deg b)) * R (bosGen k deg θ kind a * bosGen k deg θ kind b) *
          (L (bosK k deg θ kind (deg c)) * R (bosGen k deg θ kind c))
        = L (bosK k deg θ kind (deg a + deg b)) *
          (R (bosGen k deg θ kind a * bosGen k deg θ kind b) * L (bosK k deg θ kind (deg c))) *
          R (bosGen k deg θ kind c) := by simp only [mul_assoc]
      _ = L (bosK k deg θ kind (deg a + deg b)) *
          (L (bosK k deg θ kind (deg c)) * R (bosGen k deg θ kind a * bosGen k deg θ kind b)) *
          R (bosGen k deg θ kind c) := by rw [hR2_K]
      _ = L (bosK k deg θ kind (deg a + deg b) * bosK k deg θ kind (deg c)) *
          R (bosGen k deg θ kind a * bosGen k deg θ kind b * bosGen k deg θ kind c) := by
          simp only [map_mul, mul_assoc]
      _ = _ := by rw [bosK_mul]
  let embB : FreeAlgebra k (Gen I J) →ₐ[k] BosAlg k deg θ kind :=
    (mkBos k deg θ kind).comp (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a)))
  have hemb_gen : ∀ a : Gen I J, embB (FreeAlgebra.ι k a) = bosGen k deg θ kind a := fun a => by
    simp [embB, bosGen]
  have hemb_rel : ∀ {x y : FreeAlgebra k (Gen I J)}, ParaRel k kind x y → embB x = embB y :=
    fun hr => RingQuot.mkAlgHom_rel k (BosRel.gen_rel hr)
  -- Master degree-homogeneity helper for `Rx` brackets:
  have hRx_ca : ∀ a b c : Gen I J,
      comm (anti (Rx a) (Rx b)) (Rx c) =
        L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (embB (comm (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) := by
    intro a b c
    have h1 : deg b + deg a + deg c = deg a + deg b + deg c := by abel
    have h2 : deg c + deg a + deg b = deg a + deg b + deg c := by abel
    have h3 : deg c + deg b + deg a = deg a + deg b + deg c := by abel
    simp only [comm, anti, add_mul, mul_add, sub_mul, mul_sub, map_sub, map_add, map_mul, hemb_gen,
      ← mul_assoc]
    rw [hRx_mul3 a b c, hRx_mul3 b a c, hRx_mul3 c a b, hRx_mul3 c b a, h1, h2, h3]
    simp only [map_sub, map_add, map_mul, mul_sub, mul_add, mul_assoc]
  have hRx_cc : ∀ a b c : Gen I J,
      comm (comm (Rx a) (Rx b)) (Rx c) =
        L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (embB (comm (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) := by
    intro a b c
    have h1 : deg b + deg a + deg c = deg a + deg b + deg c := by abel
    have h2 : deg c + deg a + deg b = deg a + deg b + deg c := by abel
    have h3 : deg c + deg b + deg a = deg a + deg b + deg c := by abel
    simp only [comm, sub_mul, mul_sub, map_sub, map_mul, hemb_gen, ← mul_assoc]
    rw [hRx_mul3 a b c, hRx_mul3 b a c, hRx_mul3 c a b, hRx_mul3 c b a, h1, h2, h3]
    simp only [map_sub, map_mul, mul_sub, mul_assoc]
  have hRx_aa : ∀ a b c : Gen I J,
      anti (anti (Rx a) (Rx b)) (Rx c) =
        L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (embB (anti (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) := by
    intro a b c
    have h1 : deg b + deg a + deg c = deg a + deg b + deg c := by abel
    have h2 : deg c + deg a + deg b = deg a + deg b + deg c := by abel
    have h3 : deg c + deg b + deg a = deg a + deg b + deg c := by abel
    simp only [anti, add_mul, mul_add, map_add, map_mul, hemb_gen, ← mul_assoc]
    rw [hRx_mul3 a b c, hRx_mul3 b a c, hRx_mul3 c a b, hRx_mul3 c b a, h1, h2, h3]
    simp only [map_add, map_mul, mul_add, mul_assoc]
  have hRx_ac : ∀ a b c : Gen I J,
      anti (comm (Rx a) (Rx b)) (Rx c) =
        L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (embB (anti (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) := by
    intro a b c
    have h1 : deg b + deg a + deg c = deg a + deg b + deg c := by abel
    have h2 : deg c + deg a + deg b = deg a + deg b + deg c := by abel
    have h3 : deg c + deg b + deg a = deg a + deg b + deg c := by abel
    simp only [comm, anti, add_mul, mul_add, sub_mul, mul_sub, map_sub, map_add, map_mul, hemb_gen,
      ← mul_assoc]
    rw [hRx_mul3 a b c, hRx_mul3 b a c, hRx_mul3 c a b, hRx_mul3 c b a, h1, h2, h3]
    simp only [map_sub, map_add, map_mul, mul_sub, mul_add, mul_assoc]
  have h_ca : ∀ a b c : Gen I J,
      θ.val (deg a) (deg b) = -1 → θ.val (deg b) (deg a) = -1 →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = 1 →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = 1 →
      comm (anti (Lx a + Rx a) (Lx b + Rx b)) (Lx c + Rx c) =
        L (embB (comm (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) +
        L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (embB (comm (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) := by
    intro a b c hab hba habc hcab
    rw [braided_anti_prim _ _ _ _ (hRL_neg b a hab) (hRL_neg a b hba)]
    rw [braided_comm_prim]
    · rw [hRx_ca]; simp only [comm, anti, map_sub, map_add, map_mul, Lx, hemb_gen]
    · simp only [anti, add_mul, mul_add]
      rw [hR2L a b c _ _ rfl rfl, hR2L b a c _ _ rfl rfl, habc, mul_comm (θ.val (deg b) (deg c)),
        habc, one_smul, one_smul]
    · simp only [anti, mul_add, add_mul]
      rw [hRL2 a b c _ _ rfl rfl, hRL2 b a c _ _ rfl rfl, hcab, mul_comm (θ.val (deg c) (deg b)),
        hcab, one_smul, one_smul]
  have h_cc : ∀ a b c : Gen I J,
      θ.val (deg a) (deg b) = 1 → θ.val (deg b) (deg a) = 1 →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = 1 →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = 1 →
      comm (comm (Lx a + Rx a) (Lx b + Rx b)) (Lx c + Rx c) =
        L (embB (comm (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) +
        L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (embB (comm (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) := by
    intro a b c hab hba habc hcab
    rw [braided_comm_prim _ _ _ _ (hRL_pos b a hab) (hRL_pos a b hba)]
    rw [braided_comm_prim]
    · rw [hRx_cc]; simp only [comm, map_sub, map_mul, Lx, hemb_gen]
    · simp only [comm, sub_mul, mul_sub]
      rw [hR2L a b c _ _ rfl rfl, hR2L b a c _ _ rfl rfl, habc, mul_comm (θ.val (deg b) (deg c)),
        habc, one_smul, one_smul]
    · simp only [comm, mul_sub, sub_mul]
      rw [hRL2 a b c _ _ rfl rfl, hRL2 b a c _ _ rfl rfl, hcab, mul_comm (θ.val (deg c) (deg b)),
        hcab, one_smul, one_smul]
  have h_aa : ∀ a b c : Gen I J,
      θ.val (deg a) (deg b) = -1 → θ.val (deg b) (deg a) = -1 →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = -1 →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = -1 →
      anti (anti (Lx a + Rx a) (Lx b + Rx b)) (Lx c + Rx c) =
        L (embB (anti (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) +
        L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (embB (anti (anti (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) := by
    intro a b c hab hba habc hcab
    rw [braided_anti_prim _ _ _ _ (hRL_neg b a hab) (hRL_neg a b hba)]
    rw [braided_anti_prim]
    · rw [hRx_aa]; simp only [anti, map_add, map_mul, Lx, hemb_gen]
    · simp only [anti, add_mul, mul_add]
      rw [hR2L a b c _ _ rfl rfl, hR2L b a c _ _ rfl rfl, habc, mul_comm (θ.val (deg b) (deg c)),
        habc]; module
    · simp only [anti, mul_add, add_mul]
      rw [hRL2 a b c _ _ rfl rfl, hRL2 b a c _ _ rfl rfl, hcab, mul_comm (θ.val (deg c) (deg b)),
        hcab]; module
  have h_ac : ∀ a b c : Gen I J,
      θ.val (deg a) (deg b) = 1 → θ.val (deg b) (deg a) = 1 →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = -1 →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = -1 →
      anti (comm (Lx a + Rx a) (Lx b + Rx b)) (Lx c + Rx c) =
        L (embB (anti (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) +
        L (bosK k deg θ kind (deg a + deg b + deg c)) *
        R (embB (anti (comm (FreeAlgebra.ι k a) (FreeAlgebra.ι k b)) (FreeAlgebra.ι k c))) := by
    intro a b c hab hba habc hcab
    rw [braided_comm_prim _ _ _ _ (hRL_pos b a hab) (hRL_pos a b hba)]
    rw [braided_anti_prim]
    · rw [hRx_ac]; simp only [comm, anti, map_sub, map_add, map_mul, Lx, hemb_gen]
    · simp only [comm, sub_mul, mul_sub]
      rw [hR2L a b c _ _ rfl rfl, hR2L b a c _ _ rfl rfl, habc, mul_comm (θ.val (deg b) (deg c)),
        habc]; module
    · simp only [comm, mul_sub, sub_mul]
      rw [hRL2 a b c _ _ rfl rfl, hRL2 b a c _ _ rfl rfl, hcab, mul_comm (θ.val (deg c) (deg b)),
        hcab]; module
  -- Helper matching `L(K_d) * R(c * x_a) = c * Rx a` when `d = deg a` or `c = 0`:
  have hKR_lin : ∀ (d : G) (c : ℤ) (a : Gen I J), (c ≠ 0 → d = deg a) →
      L (bosK k deg θ kind d) * R (embB ((c : FreeAlgebra k (Gen I J)) * FreeAlgebra.ι k a)) =
        (c : OrdTensorAlg k deg θ kind) * Rx a := by
    intro d c a hdc
    by_cases hc0 : c = 0
    · subst hc0; simp
    · rw [hdc hc0]; simp only [map_mul, map_intCast, hemb_gen, Rx]
      rw [← mul_assoc, ← Int.cast_comm c (L (bosK k deg θ kind (deg a))), mul_assoc]
  have hΔ_lin : ∀ (c : ℤ) (a : Gen I J),
      Δfree (FreeAlgebra.lift k (fun u => FreeAlgebra.ι k (Sum.inl u))
        ((c : FreeAlgebra k (Gen I J)) * FreeAlgebra.ι k a)) =
        L (embB ((c : FreeAlgebra k (Gen I J)) * FreeAlgebra.ι k a)) +
        (c : OrdTensorAlg k deg θ kind) * Rx a := by
    intro c a
    simp only [Δfree, map_mul, map_intCast, FreeAlgebra.lift_ι_apply, Sum.elim_inl, mul_add,
      hemb_gen, Lx]
  have hBB : kind ≠ .PF → ∀ i₁ i₂ ξ₁ ξ₂, θ.val (deg (.b i₁ ξ₁)) (deg (.b i₂ ξ₂)) = -1 := by
    intro hk i₁ i₂ ξ₁ ξ₂
    cases kind <;> simp only [BicharCompat] at hc
    · exact val_b_b_all_signs hb hc i₁ i₂ ξ₁ ξ₂
    · exact absurd rfl hk
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
  have hFF : kind ≠ .PB → ∀ j₁ j₂ η₁ η₂, θ.val (deg (.f j₁ η₁)) (deg (.f j₂ η₂)) = 1 := by
    intro hk j₁ j₂ η₁ η₂
    cases kind <;> simp only [BicharCompat] at hc
    · exact absurd rfl hk
    · exact val_f_f_all_signs hb hc j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
  have hdeg_b_cancel : ∀ (i : I) (η ε : Sign), Sign.diff ε η ≠ 0 → deg (.b i η) + deg (.b i ε) = 0 := by
    intro i η ε hne; cases η <;> cases ε <;> simp [Sign.diff] at hne
    · exact hb.1 i
    · rw [add_comm]; exact hb.1 i
  have hdeg_f_sq : ∀ (j : J) (η ε : Sign), Sign.sqDiffHalf ε η ≠ 0 → deg (.f j η) + deg (.f j ε) = 0 := by
    intro j η ε hne; cases η <;> cases ε <;> simp [Sign.sqDiffHalf] at hne
    · exact hb.2 j
    · rw [add_comm]; exact hb.2 j
  refine ⟨RingQuot.liftAlgHom k ⟨Δfree, ?_⟩, ?_, ?_⟩
  · intro x y hr
    cases hr with
    | grp_one =>
      simp only [Δfree, FreeAlgebra.lift_ι_apply, Sum.elim_inr, map_one, bosK_zero, mul_one]
    | grp_mul g h =>
      simp only [Δfree, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      calc L (bosK k deg θ kind g) * R (bosK k deg θ kind g) *
            (L (bosK k deg θ kind h) * R (bosK k deg θ kind h))
          = L (bosK k deg θ kind g) * (R (bosK k deg θ kind g) * L (bosK k deg θ kind h)) *
            R (bosK k deg θ kind h) := by simp only [mul_assoc]
        _ = L (bosK k deg θ kind g) * (L (bosK k deg θ kind h) * R (bosK k deg θ kind g)) *
            R (bosK k deg θ kind h) := by rw [hRK_L_K]
        _ = L (bosK k deg θ kind g * bosK k deg θ kind h) *
            R (bosK k deg θ kind g * bosK k deg θ kind h) := by simp only [map_mul, mul_assoc]
        _ = _ := by rw [bosK_mul]
    | comm_rule g a =>
      simp only [Δfree, map_mul, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl,
        Lx, Rx, mul_add, add_mul, smul_add]
      congr 1
      · calc L (bosK k deg θ kind g) * R (bosK k deg θ kind g) * L (bosGen k deg θ kind a)
            = L (bosK k deg θ kind g) * (R (bosK k deg θ kind g) * L (bosGen k deg θ kind a)) := mul_assoc _ _ _
          _ = L (bosK k deg θ kind g) * (L (bosGen k deg θ kind a) * R (bosK k deg θ kind g)) := by rw [hRK_L_gen]
          _ = L (bosK k deg θ kind g * bosGen k deg θ kind a) * R (bosK k deg θ kind g) := by
              rw [← mul_assoc, ← map_mul]
          _ = θ.val g (deg a) • (L (bosGen k deg θ kind a) * (L (bosK k deg θ kind g) * R (bosK k deg θ kind g))) := by
              rw [bosK_gen_comm]; simp [map_smul, map_mul, smul_mul_assoc, mul_assoc]
      · have hcommK : bosK k deg θ kind g * bosK k deg θ kind (deg a) =
            bosK k deg θ kind (deg a) * bosK k deg θ kind g := by
          rw [bosK_mul, bosK_mul, add_comm]
        calc L (bosK k deg θ kind g) * R (bosK k deg θ kind g) *
              (L (bosK k deg θ kind (deg a)) * R (bosGen k deg θ kind a))
            = L (bosK k deg θ kind g) * (R (bosK k deg θ kind g) * L (bosK k deg θ kind (deg a))) *
              R (bosGen k deg θ kind a) := by simp only [mul_assoc]
          _ = L (bosK k deg θ kind g) * (L (bosK k deg θ kind (deg a)) * R (bosK k deg θ kind g)) *
              R (bosGen k deg θ kind a) := by rw [hRK_L_K]
          _ = L (bosK k deg θ kind g * bosK k deg θ kind (deg a)) *
              R (bosK k deg θ kind g * bosGen k deg θ kind a) := by simp only [map_mul, mul_assoc]
          _ = L (bosK k deg θ kind (deg a) * bosK k deg θ kind g) *
              R (θ.val g (deg a) • (bosGen k deg θ kind a * bosK k deg θ kind g)) := by
              rw [hcommK, bosK_gen_comm]
          _ = θ.val g (deg a) • (L (bosK k deg θ kind (deg a)) *
              (L (bosK k deg θ kind g) * R (bosGen k deg θ kind a)) * R (bosK k deg θ kind g)) := by
              simp [map_smul, map_mul, mul_smul_comm, mul_assoc]
          _ = θ.val g (deg a) • (L (bosK k deg θ kind (deg a)) * R (bosGen k deg θ kind a) *
              (L (bosK k deg θ kind g) * R (bosK k deg θ kind g))) := by
              rw [← hR_L_K]; simp only [mul_assoc]
    | gen_rel h =>
      cases h with
      | pb hk i j l ξ η ε =>
        have hlhs := h_ca (.b i ξ) (.b j η) (.b l ε) (hBB hk i j ξ η) (hBB hk j i η ξ)
          (by rw [hBB hk i l ξ ε, hBB hk j l η ε]; norm_num)
          (by rw [hBB hk l i ε ξ, hBB hk l j ε η]; norm_num)
        have hstep : Δfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
            (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε))) =
            L (embB (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε))) +
            L (bosK k deg θ kind (deg (.b i ξ) + deg (.b j η) + deg (.b l ε))) *
            R (embB (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε))) := by
          simpa only [Δfree, comm, anti, genB, map_sub, map_add, map_mul, FreeAlgebra.lift_ι_apply,
            Sum.elim_inl] using hlhs
        rw [hstep, hemb_rel (ParaRel.pb hk i j l ξ η ε)]
        simp only [map_add, apply_ite (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))),
          apply_ite Δfree, apply_ite embB, apply_ite L, apply_ite R, map_zero, mul_add, hΔ_lin]
        by_cases h1 : j = l <;> by_cases h2 : i = l
        · subst h1; subst h2
          simp only [↓reduceIte]
          rw [hKR_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_b_cancel i η ε hne, add_zero]),
              hKR_lin _ _ _ (fun hne => by
                have := hdeg_b_cancel i ξ ε hne
                calc deg (.b i ξ) + deg (.b i η) + deg (.b i ε)
                    = (deg (.b i ξ) + deg (.b i ε)) + deg (.b i η) := by abel
                  _ = deg (.b i η) := by rw [this, zero_add])]
          abel
        · subst h1; simp only [↓reduceIte, h2, add_zero, mul_zero]
          rw [hKR_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_b_cancel j η ε hne, add_zero])]
        · subst h2; simp only [↓reduceIte, h1, zero_add, mul_zero]
          rw [hKR_lin _ _ _ (fun hne => by
            have := hdeg_b_cancel i ξ ε hne
            calc deg (.b i ξ) + deg (.b j η) + deg (.b i ε)
                = (deg (.b i ξ) + deg (.b i ε)) + deg (.b j η) := by abel
              _ = deg (.b j η) := by rw [this, zero_add])]
        · simp [h1, h2]
      | pf hk i j l ξ η ε =>
        have hlhs := h_cc (.f i ξ) (.f j η) (.f l ε) (hFF hk i j ξ η) (hFF hk j i η ξ)
          (by rw [hFF hk i l ξ ε, hFF hk j l η ε]; norm_num)
          (by rw [hFF hk l i ε ξ, hFF hk l j ε η]; norm_num)
        have hstep : Δfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
            (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε))) =
            L (embB (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε))) +
            L (bosK k deg θ kind (deg (.f i ξ) + deg (.f j η) + deg (.f l ε))) *
            R (embB (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε))) := by
          simpa only [Δfree, comm, genF, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
            Sum.elim_inl] using hlhs
        rw [hstep, hemb_rel (ParaRel.pf hk i j l ξ η ε)]
        simp only [map_sub, apply_ite (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))),
          apply_ite Δfree, apply_ite embB, apply_ite L, apply_ite R, map_zero, mul_sub, hΔ_lin]
        by_cases h1 : j = l <;> by_cases h2 : i = l
        · subst h1; subst h2
          simp only [↓reduceIte]
          rw [hKR_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_f_sq i η ε hne, add_zero]),
              hKR_lin _ _ _ (fun hne => by
                have := hdeg_f_sq i ξ ε hne
                calc deg (.f i ξ) + deg (.f i η) + deg (.f i ε)
                    = (deg (.f i ξ) + deg (.f i ε)) + deg (.f i η) := by abel
                  _ = deg (.f i η) := by rw [this, zero_add])]
          abel
        · subst h1; simp only [↓reduceIte, h2, sub_zero, mul_zero]
          rw [hKR_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_f_sq j η ε hne, add_zero])]
        · subst h2; simp only [↓reduceIte, h1, zero_sub, mul_zero]
          rw [hKR_lin _ _ _ (fun hne => by
            have := hdeg_f_sq i ξ ε hne
            calc deg (.f i ξ) + deg (.f j η) + deg (.f i ε)
                = (deg (.f i ξ) + deg (.f i ε)) + deg (.f j η) := by abel
              _ = deg (.f j η) := by rw [this, zero_add])]
          abel
        · simp [h1, h2]
      | pbf_mixed1 hk u l m ξ η ε =>
        subst hk
        have hbf := val_bf_all_signs_neg hb hc.2.2
        have hbb := val_b_b_all_signs hb hc.1
        have hlhs := h_ca (.f u ξ) (.b l η) (.b m ε) (hbf l u η ξ).2 (hbf l u η ξ).1
          (by rw [(hbf m u ε ξ).2, hbb l m η ε]; norm_num)
          (by rw [(hbf m u ε ξ).1, hbb m l ε η]; norm_num)
        have hstep : Δfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
            (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε))) =
            L (embB (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε))) +
            L (bosK k deg θ .PBF (deg (.f u ξ) + deg (.b l η) + deg (.b m ε))) *
            R (embB (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε))) := by
          simpa only [Δfree, comm, anti, genB, genF, map_sub, map_add, map_mul,
            FreeAlgebra.lift_ι_apply, Sum.elim_inl] using hlhs
        rw [hstep, hemb_rel (ParaRel.pbf_mixed1 rfl u l m ξ η ε)]
        by_cases hlm : l = m
        · subst hlm
          simp only [↓reduceIte, hΔ_lin]
          rw [hKR_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_b_cancel l η ε hne, add_zero])]
        · simp [hlm]
      | pbf_mixed2 hk u l m ξ η ε =>
        subst hk
        have hbf := val_bf_all_signs_neg hb hc.2.2
        have hff := val_f_f_all_signs hb hc.2.1
        have hlhs := h_aa (.b u ξ) (.f l η) (.f m ε) (hbf u l ξ η).1 (hbf u l ξ η).2
          (by rw [(hbf u m ξ ε).1, hff l m η ε]; norm_num)
          (by rw [(hbf u m ξ ε).2, hff m l ε η]; norm_num)
        have hstep : Δfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
            (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε))) =
            L (embB (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε))) +
            L (bosK k deg θ .PBF (deg (.b u ξ) + deg (.f l η) + deg (.f m ε))) *
            R (embB (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε))) := by
          simpa only [Δfree, anti, genB, genF, map_add, map_mul, FreeAlgebra.lift_ι_apply,
            Sum.elim_inl] using hlhs
        rw [hstep, hemb_rel (ParaRel.pbf_mixed2 rfl u l m ξ η ε)]
        by_cases hlm : l = m
        · subst hlm
          simp only [↓reduceIte, hΔ_lin]
          rw [hKR_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_f_sq l η ε hne, add_zero])]
        · simp [hlm]
      | pfb_mixed1 hk u l m ξ η ε =>
        subst hk
        have hbf := val_bf_all_signs_pos hb hc.2.2
        have hbb := val_b_b_all_signs hb hc.1
        have hlhs := h_ac (.f u ξ) (.b l η) (.b m ε) (hbf l u η ξ).2 (hbf l u η ξ).1
          (by rw [(hbf m u ε ξ).2, hbb l m η ε]; norm_num)
          (by rw [(hbf m u ε ξ).1, hbb m l ε η]; norm_num)
        have hstep : Δfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
            (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε))) =
            L (embB (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε))) +
            L (bosK k deg θ .PFB (deg (.f u ξ) + deg (.b l η) + deg (.b m ε))) *
            R (embB (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε))) := by
          simpa only [Δfree, comm, anti, genB, genF, map_sub, map_add, map_mul,
            FreeAlgebra.lift_ι_apply, Sum.elim_inl] using hlhs
        rw [hstep, hemb_rel (ParaRel.pfb_mixed1 rfl u l m ξ η ε)]
        by_cases hlm : l = m
        · subst hlm
          simp only [↓reduceIte, hΔ_lin]
          rw [hKR_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_b_cancel l η ε hne, add_zero])]
        · simp [hlm]
      | pfb_mixed2 hk u l m ξ η ε =>
        subst hk
        have hbf := val_bf_all_signs_pos hb hc.2.2
        have hff := val_f_f_all_signs hb hc.2.1
        have hlhs := h_cc (.b u ξ) (.f l η) (.f m ε) (hbf u l ξ η).1 (hbf u l ξ η).2
          (by rw [(hbf u m ξ ε).1, hff l m η ε]; norm_num)
          (by rw [(hbf u m ξ ε).2, hff m l ε η]; norm_num)
        have hstep : Δfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
            (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε))) =
            L (embB (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε))) +
            L (bosK k deg θ .PFB (deg (.b u ξ) + deg (.f l η) + deg (.f m ε))) *
            R (embB (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε))) := by
          simpa only [Δfree, comm, genB, genF, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
            Sum.elim_inl] using hlhs
        rw [hstep, hemb_rel (ParaRel.pfb_mixed2 rfl u l m ξ η ε)]
        by_cases hlm : l = m
        · subst hlm
          simp only [↓reduceIte, hΔ_lin]
          rw [hKR_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_f_sq l η ε hne, add_zero])]
        · simp [hlm]
      | scr_mixed hk i j ξ η =>
        subst hk
        have hbf := val_bf_all_signs_pos hb hc.2.2
        have h1 := braided_comm_prim (Lx (.b i ξ)) (Rx (.b i ξ)) (Lx (.f j η)) (Rx (.f j η))
          (hRL_pos (.f j η) (.b i ξ) (hbf i j ξ η).1)
          (hRL_pos (.b i ξ) (.f j η) (hbf i j ξ η).2)
        have h2 : comm (Rx (.b i ξ)) (Rx (.f j η)) =
            L (bosK k deg θ .SCR (deg (.b i ξ) + deg (.f j η))) *
            R (embB (comm (genB k i ξ) (genF k j η))) := by
          simp only [comm, hRx_mul2, add_comm (deg (.f j η)) (deg (.b i ξ)),
            map_sub, map_mul, hemb_gen, genB, genF, mul_sub]
        have h3 : comm (Lx (.b i ξ)) (Lx (.f j η)) = L (embB (comm (genB k i ξ) (genF k j η))) := by
          simp only [comm, map_sub, map_mul, Lx, hemb_gen, genB, genF]
        have hstep : Δfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
            (comm (genB k i ξ) (genF k j η))) =
            L (embB (comm (genB k i ξ) (genF k j η))) +
            L (bosK k deg θ .SCR (deg (.b i ξ) + deg (.f j η))) *
            R (embB (comm (genB k i ξ) (genF k j η))) := by
          rw [← h2, ← h3, ← h1]
          simp only [Δfree, comm, genB, genF, map_sub, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
        rw [hstep, hemb_rel (ParaRel.scr_mixed rfl i j ξ η)]; simp
      | sar_mixed hk i j ξ η =>
        subst hk
        have hbf := val_bf_all_signs_neg hb hc.2.2
        have h1 := braided_anti_prim (Lx (.b i ξ)) (Rx (.b i ξ)) (Lx (.f j η)) (Rx (.f j η))
          (hRL_neg (.f j η) (.b i ξ) (hbf i j ξ η).1)
          (hRL_neg (.b i ξ) (.f j η) (hbf i j ξ η).2)
        have h2 : anti (Rx (.b i ξ)) (Rx (.f j η)) =
            L (bosK k deg θ .SAR (deg (.b i ξ) + deg (.f j η))) *
            R (embB (anti (genB k i ξ) (genF k j η))) := by
          simp only [anti, hRx_mul2, add_comm (deg (.f j η)) (deg (.b i ξ)),
            map_add, map_mul, hemb_gen, genB, genF, mul_add]
        have h3 : anti (Lx (.b i ξ)) (Lx (.f j η)) = L (embB (anti (genB k i ξ) (genF k j η))) := by
          simp only [anti, map_add, map_mul, Lx, hemb_gen, genB, genF]
        have hstep : Δfree (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
            (anti (genB k i ξ) (genF k j η))) =
            L (embB (anti (genB k i ξ) (genF k j η))) +
            L (bosK k deg θ .SAR (deg (.b i ξ) + deg (.f j η))) *
            R (embB (anti (genB k i ξ) (genF k j η))) := by
          rw [← h2, ← h3, ← h1]
          simp only [Δfree, anti, genB, genF, map_add, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
        rw [hstep, hemb_rel (ParaRel.sar_mixed rfl i j ξ η)]; simp
  · intro g; simp [bosK, mkBos, Δfree, L, R]
  · intro a; simp [bosGen, mkBos, Δfree, Lx, Rx, L, R]

/-- **Theorem 6.4 (Complete Ordinary Antipode `Ŝ : A ⋊_θ kG → (A ⋊_θ kG)ᵐᵒᵖ` + Hopf Axioms)**:
For EVERY `kind`, arbitrary abelian group `G`, balanced `deg`, and compatible bicharacter `θ`
(including non-skew-symmetric `θ`), the bosonization `A ⋊_θ kG` carries a well-defined anti-homomorphism
`Ŝ(K_g) = K_{-g}`, `Ŝ(x) = -K_{-|x|} x` satisfying the left and right antipode axioms on every generator! -/
theorem bosAntipode_exists (kind : ParaAlgKind) (deg : Gen I J → G) (θ : Bicharacter G k)
    (hb : IsBalancedDeg deg) (hc : BicharCompat kind deg θ) :
    ∃ S : BosAlg k deg θ kind →ₐ[k] (BosAlg k deg θ kind)ᵐᵒᵖ,
      (∀ g : G, MulOpposite.unop (S (bosK k deg θ kind g)) = bosK k deg θ kind (-g)) ∧
      (∀ a : Gen I J, MulOpposite.unop (S (bosGen k deg θ kind a)) =
        -(bosK k deg θ kind (-deg a) * bosGen k deg θ kind a)) ∧
      -- Left and right antipode Hopf axioms on every generator `K_g` and `x_a`!
      (∀ g : G,
        MulOpposite.unop (S (bosK k deg θ kind g)) * bosK k deg θ kind g = 1 ∧
        bosK k deg θ kind g * MulOpposite.unop (S (bosK k deg θ kind g)) = 1) ∧
      (∀ a : Gen I J,
        MulOpposite.unop (S (bosGen k deg θ kind a)) * 1 +
          MulOpposite.unop (S (bosK k deg θ kind (deg a))) * bosGen k deg θ kind a = 0 ∧
        bosGen k deg θ kind a * 1 +
          bosK k deg θ kind (deg a) * MulOpposite.unop (S (bosGen k deg θ kind a)) = 0) := by
  let Sfree : FreeAlgebra k (Gen I J ⊕ G) →ₐ[k] (BosAlg k deg θ kind)ᵐᵒᵖ :=
    FreeAlgebra.lift k (Sum.elim
      (fun a => MulOpposite.op (-(bosK k deg θ kind (-deg a) * bosGen k deg θ kind a)))
      (fun g => MulOpposite.op (bosK k deg θ kind (-g))))
  let Su : FreeAlgebra k (Gen I J ⊕ G) → BosAlg k deg θ kind := fun x => MulOpposite.unop (Sfree x)
  let embB : FreeAlgebra k (Gen I J) →ₐ[k] BosAlg k deg θ kind :=
    (mkBos k deg θ kind).comp (FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a)))
  let inlF : FreeAlgebra k (Gen I J) →ₐ[k] FreeAlgebra k (Gen I J ⊕ G) :=
    FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))
  have hemb_gen : ∀ a : Gen I J, embB (FreeAlgebra.ι k a) = bosGen k deg θ kind a := fun a => by
    simp [embB, bosGen]
  have hemb_rel : ∀ {x y : FreeAlgebra k (Gen I J)}, ParaRel k kind x y → embB x = embB y :=
    fun hr => RingQuot.mkAlgHom_rel k (BosRel.gen_rel hr)
  have hSu_mul : ∀ x y, Su (x * y) = Su y * Su x := fun x y => by simp [Su, map_mul]
  have hSu_add : ∀ x y, Su (x + y) = Su x + Su y := fun x y => by simp [Su, map_add]
  have hSu_sub : ∀ x y, Su (x - y) = Su x - Su y := fun x y => by simp [Su, map_sub]
  have hSu_gen : ∀ a : Gen I J, Su (FreeAlgebra.ι k (Sum.inl a)) =
      -(bosK k deg θ kind (-deg a) * bosGen k deg θ kind a) := fun a => by simp [Su, Sfree]
  have hSu_K : ∀ g : G, Su (FreeAlgebra.ι k (Sum.inr g)) = bosK k deg θ kind (-g) := fun g => by
    simp [Su, Sfree]
  have hnm : ∀ x y : BosAlg k deg θ kind, (-x) * (-y) = x * y := fun x y => neg_mul_neg x y
  have hnl : ∀ x y : BosAlg k deg θ kind, (-x) * y = -(x * y) := fun x y => neg_mul x y
  have hnr : ∀ x y : BosAlg k deg θ kind, x * (-y) = -(x * y) := fun x y => mul_neg x y
  have hSu0 : Su 0 = 0 := by simp [Su]
  -- Reversal formula for 2-letter and 3-letter words!
  have hSu_word2 : ∀ a b : Gen I J,
      Su (FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inl b)) =
        θ.val (deg a) (deg b) • (bosK k deg θ kind (-(deg a + deg b)) *
          (bosGen k deg θ kind b * bosGen k deg θ kind a)) := by
    intro a b
    rw [hSu_mul, hSu_gen, hSu_gen, hnm, mul_assoc, ← mul_assoc (bosGen k deg θ kind b),
      bosGen_K_neg, smul_mul_assoc, mul_smul_comm,
      mul_assoc (bosK k deg θ kind (-deg a)), ← mul_assoc (bosK k deg θ kind (-deg b)),
      bosK_mul, show -deg b + -deg a = -(deg a + deg b) by abel]
  have hSu_word3 : ∀ a b c : Gen I J,
      Su (FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inl b) * FreeAlgebra.ι k (Sum.inl c)) =
        -((θ.val (deg a) (deg b) * θ.val (deg a) (deg c) * θ.val (deg b) (deg c)) •
          (bosK k deg θ kind (-(deg a + deg b + deg c)) *
            (bosGen k deg θ kind c * bosGen k deg θ kind b * bosGen k deg θ kind a))) := by
    intro a b c
    rw [hSu_mul, hSu_word2 a b, hSu_gen, mul_smul_comm, hnl, smul_neg,
      mul_assoc, ← mul_assoc (bosGen k deg θ kind c), bosGen_K_neg, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc (bosK k deg θ kind (-(deg a + deg b))),
      ← mul_assoc (bosK k deg θ kind (-deg c)), bosK_mul,
      show -deg c + -(deg a + deg b) = -(deg a + deg b + deg c) by abel,
      ← mul_assoc (bosGen k deg θ kind c), θ.val_add_left]
    congr 1; congr 1; ring
  -- Master identity for ANY trilinear bracket `⟪⟪a, b⟫_{s₁}, c⟫_{s₂}` (`s₁, s₂ ∈ {±1}`)!
  have hSu_trilinear : ∀ (a b c : Gen I J) (s₁ s₂ : k),
      s₁ * s₁ = 1 → s₂ * s₂ = 1 →
      θ.val (deg a) (deg b) = -s₁ → θ.val (deg b) (deg a) = -s₁ →
      θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = -s₂ →
      θ.val (deg c) (deg a) * θ.val (deg c) (deg b) = -s₂ →
      Su (inlF (((FreeAlgebra.ι k a * FreeAlgebra.ι k b + s₁ • (FreeAlgebra.ι k b * FreeAlgebra.ι k a)) *
                 FreeAlgebra.ι k c) +
                s₂ • (FreeAlgebra.ι k c *
                  (FreeAlgebra.ι k a * FreeAlgebra.ι k b + s₁ • (FreeAlgebra.ι k b * FreeAlgebra.ι k a))))) =
        -(bosK k deg θ kind (-(deg a + deg b + deg c)) *
          embB (((FreeAlgebra.ι k a * FreeAlgebra.ι k b + s₁ • (FreeAlgebra.ι k b * FreeAlgebra.ι k a)) *
                 FreeAlgebra.ι k c) +
                s₂ • (FreeAlgebra.ι k c *
                  (FreeAlgebra.ι k a * FreeAlgebra.ι k b + s₁ • (FreeAlgebra.ι k b * FreeAlgebra.ι k a))))) := by
    intro a b c s₁ s₂ hs1 hs2 hab hba habc hcab
    have hD1 : -(deg b + deg a + deg c) = -(deg a + deg b + deg c) := by abel
    have hD2 : -(deg c + deg a + deg b) = -(deg a + deg b + deg c) := by abel
    have hD3 : -(deg c + deg b + deg a) = -(deg a + deg b + deg c) := by abel
    have h_abc : θ.val (deg a) (deg b) * θ.val (deg a) (deg c) * θ.val (deg b) (deg c) = s₁ * s₂ := by
      rw [mul_assoc, habc, hab]; ring
    have h_bac : θ.val (deg b) (deg a) * θ.val (deg b) (deg c) * θ.val (deg a) (deg c) = s₁ * s₂ := by
      rw [mul_assoc, mul_comm (θ.val (deg b) (deg c)), habc, hba]; ring
    have h_cab : θ.val (deg c) (deg a) * θ.val (deg c) (deg b) * θ.val (deg a) (deg b) = s₁ * s₂ := by
      rw [hcab, hab]; ring
    have h_cba : θ.val (deg c) (deg b) * θ.val (deg c) (deg a) * θ.val (deg b) (deg a) = s₁ * s₂ := by
      rw [mul_comm (θ.val (deg c) (deg b)), hcab, hba]; ring
    have hexp : ∀ (x y z : FreeAlgebra k (Gen I J)),
        (x * y + s₁ • (y * x)) * z + s₂ • (z * (x * y + s₁ • (y * x))) =
          x * y * z + s₁ • (y * x * z) + s₂ • (z * x * y) + (s₁ * s₂) • (z * y * x) := by
      intro x y z
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        mul_comm s₂ s₁, mul_assoc]; abel
    rw [hexp]
    simp only [inlF, map_add, map_smul, map_mul, FreeAlgebra.lift_ι_apply, Su, MulOpposite.unop_add,
      MulOpposite.unop_smul]
    change Su (FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inl b) * FreeAlgebra.ι k (Sum.inl c)) +
      s₁ • Su (FreeAlgebra.ι k (Sum.inl b) * FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inl c)) +
      s₂ • Su (FreeAlgebra.ι k (Sum.inl c) * FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inl b)) +
      (s₁ * s₂) • Su (FreeAlgebra.ι k (Sum.inl c) * FreeAlgebra.ι k (Sum.inl b) * FreeAlgebra.ι k (Sum.inl a)) = _
    rw [hSu_word3 a b c, hSu_word3 b a c, hSu_word3 c a b, hSu_word3 c b a,
      hD1, hD2, hD3, h_abc, h_bac, h_cab, h_cba]
    simp only [smul_neg, smul_smul, hemb_gen, mul_add, mul_smul_comm]
    have hc1 : s₁ * (s₁ * s₂) = s₂ := by rw [← mul_assoc, hs1, one_mul]
    have hc2 : s₂ * (s₁ * s₂) = s₁ := by
      calc s₂ * (s₁ * s₂) = s₁ * (s₂ * s₂) := by ring
        _ = s₁ := by rw [hs2, mul_one]
    have hc3 : s₁ * s₂ * (s₁ * s₂) = 1 := by
      calc s₁ * s₂ * (s₁ * s₂) = (s₁ * s₁) * (s₂ * s₂) := by ring
        _ = 1 := by rw [hs1, hs2, mul_one]
    rw [hc1, hc2, hc3, one_smul]
    simp only [neg_add, mul_assoc]
    abel
  have hSu_lin : ∀ (d : G) (c : ℤ) (a : Gen I J), (c ≠ 0 → d = deg a) →
      -(bosK k deg θ kind (-d) * embB ((c : FreeAlgebra k (Gen I J)) * FreeAlgebra.ι k a)) =
        Su (inlF ((c : FreeAlgebra k (Gen I J)) * FreeAlgebra.ι k a)) := by
    intro d c a hdc
    by_cases hc0 : c = 0
    · subst hc0; simp [Su, inlF]
    · rw [hdc hc0]
      simp only [inlF, map_mul, map_intCast, FreeAlgebra.lift_ι_apply, hemb_gen,
        hSu_mul, hSu_gen, Su, Sfree, map_intCast, MulOpposite.unop_intCast]
      rw [← mul_assoc, ← Int.cast_comm c (bosK k deg θ kind (-deg a)), mul_assoc,
        Int.cast_comm c (bosK k deg θ kind (-deg a) * bosGen k deg θ kind a), hnl]
  have hBB : kind ≠ .PF → ∀ i₁ i₂ ξ₁ ξ₂, θ.val (deg (.b i₁ ξ₁)) (deg (.b i₂ ξ₂)) = -1 := by
    intro hk i₁ i₂ ξ₁ ξ₂
    cases kind <;> simp only [BicharCompat] at hc
    · exact val_b_b_all_signs hb hc i₁ i₂ ξ₁ ξ₂
    · exact absurd rfl hk
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
    · exact val_b_b_all_signs hb hc.1 i₁ i₂ ξ₁ ξ₂
  have hFF : kind ≠ .PB → ∀ j₁ j₂ η₁ η₂, θ.val (deg (.f j₁ η₁)) (deg (.f j₂ η₂)) = 1 := by
    intro hk j₁ j₂ η₁ η₂
    cases kind <;> simp only [BicharCompat] at hc
    · exact absurd rfl hk
    · exact val_f_f_all_signs hb hc j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
    · exact val_f_f_all_signs hb hc.2.1 j₁ j₂ η₁ η₂
  have hdeg_b_cancel : ∀ (i : I) (η ε : Sign), Sign.diff ε η ≠ 0 → deg (.b i η) + deg (.b i ε) = 0 := by
    intro i η ε hne; cases η <;> cases ε <;> simp [Sign.diff] at hne
    · exact hb.1 i
    · rw [add_comm]; exact hb.1 i
  have hdeg_f_sq : ∀ (j : J) (η ε : Sign), Sign.sqDiffHalf ε η ≠ 0 → deg (.f j η) + deg (.f j ε) = 0 := by
    intro j η ε hne; cases η <;> cases ε <;> simp [Sign.sqDiffHalf] at hne
    · exact hb.2 j
    · rw [add_comm]; exact hb.2 j
  have hS_well : ∀ x y, BosRel k deg θ kind x y → Sfree x = Sfree y := by
    intro x y hr
    apply MulOpposite.unop_injective
    change Su x = Su y
    cases hr with
    | grp_one =>
      rw [hSu_K, neg_zero, bosK_zero]; simp [Su]
    | grp_mul g h =>
      rw [hSu_mul, hSu_K, hSu_K, hSu_K, bosK_mul, show -h + -g = -(g + h) by abel]
    | comm_rule g a =>
      rw [hSu_mul, hSu_K, hSu_gen]
      simp only [Su, map_smul, MulOpposite.unop_smul]
      change -(bosK k deg θ kind (-deg a) * bosGen k deg θ kind a) * bosK k deg θ kind (-g) =
        θ.val g (deg a) • Su (FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inr g))
      rw [hSu_mul, hSu_K, hSu_gen, hnl, hnr, smul_neg, mul_assoc, bosGen_K_neg, mul_smul_comm,
        ← mul_assoc, bosK_mul, ← mul_assoc, bosK_mul, add_comm (-deg a) (-g)]
    | gen_rel h =>
      cases h with
      | pb hk i j l ξ η ε =>
        have htri := hSu_trilinear (.b i ξ) (.b j η) (.b l ε) 1 (-1) (by norm_num) (by norm_num)
          (hBB hk i j ξ η) (hBB hk j i η ξ)
          (by rw [hBB hk i l ξ ε, hBB hk j l η ε]; norm_num)
          (by rw [hBB hk l i ε ξ, hBB hk l j ε η]; norm_num)
        have hstep : Su (inlF (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε))) =
            -(bosK k deg θ kind (-(deg (.b i ξ) + deg (.b j η) + deg (.b l ε))) *
              embB (comm (anti (genB k i ξ) (genB k j η)) (genB k l ε))) := by
          simpa only [comm, anti, genB, one_smul, neg_one_smul_alg, ← sub_eq_add_neg] using htri
        change Su (inlF _) = Su (inlF _)
        rw [hstep, hemb_rel (ParaRel.pb hk i j l ξ η ε)]
        simp only [map_add, hSu_add, apply_ite embB, apply_ite inlF, apply_ite Su, map_zero, mul_add]
        by_cases h1 : j = l <;> by_cases h2 : i = l
        · subst h1; subst h2; simp only [↓reduceIte]
          rw [neg_add (bosK k deg θ kind _ * _) (bosK k deg θ kind _ * _),
              hSu_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_b_cancel i η ε hne, add_zero]),
              hSu_lin _ _ _ (fun hne => by
                have := hdeg_b_cancel i ξ ε hne
                calc deg (.b i ξ) + deg (.b i η) + deg (.b i ε)
                    = (deg (.b i ξ) + deg (.b i ε)) + deg (.b i η) := by abel
                  _ = deg (.b i η) := by rw [this, zero_add])]
        · subst h1; simp only [↓reduceIte, h2, mul_zero, add_zero, Su, map_zero, MulOpposite.unop_zero]
          exact hSu_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_b_cancel j η ε hne, add_zero])
        · subst h2; simp only [↓reduceIte, h1, mul_zero, zero_add, Su, map_zero, MulOpposite.unop_zero]
          exact hSu_lin _ _ _ (fun hne => by
            have := hdeg_b_cancel i ξ ε hne
            calc deg (.b i ξ) + deg (.b j η) + deg (.b i ε)
                = (deg (.b i ξ) + deg (.b i ε)) + deg (.b j η) := by abel
              _ = deg (.b j η) := by rw [this, zero_add])
        · simp [h1, h2, Su]
      | pf hk i j l ξ η ε =>
        have htri := hSu_trilinear (.f i ξ) (.f j η) (.f l ε) (-1) (-1) (by norm_num) (by norm_num)
          (by rw [hFF hk i j ξ η]; norm_num) (by rw [hFF hk j i η ξ]; norm_num)
          (by rw [hFF hk i l ξ ε, hFF hk j l η ε]; norm_num)
          (by rw [hFF hk l i ε ξ, hFF hk l j ε η]; norm_num)
        have hstep : Su (inlF (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε))) =
            -(bosK k deg θ kind (-(deg (.f i ξ) + deg (.f j η) + deg (.f l ε))) *
              embB (comm (comm (genF k i ξ) (genF k j η)) (genF k l ε))) := by
          simpa only [comm, genF, neg_one_smul_alg, ← sub_eq_add_neg] using htri
        change Su (inlF _) = Su (inlF _)
        rw [hstep, hemb_rel (ParaRel.pf hk i j l ξ η ε)]
        simp only [map_sub, hSu_sub, apply_ite embB, apply_ite inlF, apply_ite Su, map_zero, mul_sub]
        by_cases h1 : j = l <;> by_cases h2 : i = l
        · subst h1; subst h2; simp only [↓reduceIte]
          rw [neg_sub',
              hSu_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_f_sq i η ε hne, add_zero]),
              hSu_lin _ _ _ (fun hne => by
                have := hdeg_f_sq i ξ ε hne
                calc deg (.f i ξ) + deg (.f i η) + deg (.f i ε)
                    = (deg (.f i ξ) + deg (.f i ε)) + deg (.f i η) := by abel
                  _ = deg (.f i η) := by rw [this, zero_add])]
        · subst h1; simp only [↓reduceIte, h2, mul_zero, sub_zero, hSu0]
          exact hSu_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_f_sq j η ε hne, add_zero])
        · subst h2; simp only [↓reduceIte, h1, mul_zero, zero_sub, neg_neg, hSu0]
          have := hSu_lin (deg (.f i ξ) + deg (.f j η) + deg (.f i ε)) (Sign.sqDiffHalf ε ξ) (.f j η)
            (fun hne => by
              have hc := hdeg_f_sq i ξ ε hne
              calc deg (.f i ξ) + deg (.f j η) + deg (.f i ε)
                  = (deg (.f i ξ) + deg (.f i ε)) + deg (.f j η) := by abel
                _ = deg (.f j η) := by rw [hc, zero_add])
          have hneg := congrArg Neg.neg this
          simpa only [neg_neg] using hneg
        · simp [h1, h2, Su]
      | pbf_mixed1 hk u l m ξ η ε =>
        subst hk
        have hbf := val_bf_all_signs_neg hb hc.2.2
        have hbb := val_b_b_all_signs hb hc.1
        have htri := hSu_trilinear (.f u ξ) (.b l η) (.b m ε) 1 (-1) (by norm_num) (by norm_num)
          (hbf l u η ξ).2 (hbf l u η ξ).1
          (by rw [(hbf m u ε ξ).2, hbb l m η ε]; norm_num)
          (by rw [(hbf m u ε ξ).1, hbb m l ε η]; norm_num)
        have hstep : Su (inlF (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε))) =
            -(bosK k deg θ .PBF (-(deg (.f u ξ) + deg (.b l η) + deg (.b m ε))) *
              embB (comm (anti (genF k u ξ) (genB k l η)) (genB k m ε))) := by
          simpa only [comm, anti, genB, genF, one_smul, neg_one_smul_alg, ← sub_eq_add_neg] using htri
        change Su (inlF _) = Su (inlF _)
        rw [hstep, hemb_rel (ParaRel.pbf_mixed1 rfl u l m ξ η ε)]
        by_cases hlm : l = m
        · subst hlm; simp only [↓reduceIte]
          exact hSu_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_b_cancel l η ε hne, add_zero])
        · simp [hlm, Su]
      | pbf_mixed2 hk u l m ξ η ε =>
        subst hk
        have hbf := val_bf_all_signs_neg hb hc.2.2
        have hff := val_f_f_all_signs hb hc.2.1
        have htri := hSu_trilinear (.b u ξ) (.f l η) (.f m ε) 1 1 (by norm_num) (by norm_num)
          (hbf u l ξ η).1 (hbf u l ξ η).2
          (by rw [(hbf u m ξ ε).1, hff l m η ε]; norm_num)
          (by rw [(hbf u m ξ ε).2, hff m l ε η]; norm_num)
        have hstep : Su (inlF (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε))) =
            -(bosK k deg θ .PBF (-(deg (.b u ξ) + deg (.f l η) + deg (.f m ε))) *
              embB (anti (anti (genB k u ξ) (genF k l η)) (genF k m ε))) := by
          simpa only [anti, genB, genF, one_smul] using htri
        change Su (inlF _) = Su (inlF _)
        rw [hstep, hemb_rel (ParaRel.pbf_mixed2 rfl u l m ξ η ε)]
        by_cases hlm : l = m
        · subst hlm; simp only [↓reduceIte]
          exact hSu_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_f_sq l η ε hne, add_zero])
        · simp [hlm, Su]
      | pfb_mixed1 hk u l m ξ η ε =>
        subst hk
        have hbf := val_bf_all_signs_pos hb hc.2.2
        have hbb := val_b_b_all_signs hb hc.1
        have htri := hSu_trilinear (.f u ξ) (.b l η) (.b m ε) (-1) 1 (by norm_num) (by norm_num)
          (by rw [(hbf l u η ξ).2]; norm_num) (by rw [(hbf l u η ξ).1]; norm_num)
          (by rw [(hbf m u ε ξ).2, hbb l m η ε]; norm_num)
          (by rw [(hbf m u ε ξ).1, hbb m l ε η]; norm_num)
        have hstep : Su (inlF (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε))) =
            -(bosK k deg θ .PFB (-(deg (.f u ξ) + deg (.b l η) + deg (.b m ε))) *
              embB (anti (comm (genF k u ξ) (genB k l η)) (genB k m ε))) := by
          simpa only [comm, anti, genB, genF, one_smul, neg_one_smul_alg, ← sub_eq_add_neg] using htri
        change Su (inlF _) = Su (inlF _)
        rw [hstep, hemb_rel (ParaRel.pfb_mixed1 rfl u l m ξ η ε)]
        by_cases hlm : l = m
        · subst hlm; simp only [↓reduceIte]
          exact hSu_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_b_cancel l η ε hne, add_zero])
        · simp [hlm, Su]
      | pfb_mixed2 hk u l m ξ η ε =>
        subst hk
        have hbf := val_bf_all_signs_pos hb hc.2.2
        have hff := val_f_f_all_signs hb hc.2.1
        have htri := hSu_trilinear (.b u ξ) (.f l η) (.f m ε) (-1) (-1) (by norm_num) (by norm_num)
          (by rw [(hbf u l ξ η).1]; norm_num) (by rw [(hbf u l ξ η).2]; norm_num)
          (by rw [(hbf u m ξ ε).1, hff l m η ε]; norm_num)
          (by rw [(hbf u m ξ ε).2, hff m l ε η]; norm_num)
        have hstep : Su (inlF (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε))) =
            -(bosK k deg θ .PFB (-(deg (.b u ξ) + deg (.f l η) + deg (.f m ε))) *
              embB (comm (comm (genB k u ξ) (genF k l η)) (genF k m ε))) := by
          simpa only [comm, genB, genF, neg_one_smul_alg, ← sub_eq_add_neg] using htri
        change Su (inlF _) = Su (inlF _)
        rw [hstep, hemb_rel (ParaRel.pfb_mixed2 rfl u l m ξ η ε)]
        by_cases hlm : l = m
        · subst hlm; simp only [↓reduceIte]
          exact hSu_lin _ _ _ (fun hne => by rw [add_assoc, hdeg_f_sq l η ε hne, add_zero])
        · simp [hlm, Su]
      | scr_mixed hk i j ξ η =>
        subst hk
        have hbf := val_bf_all_signs_pos hb hc.2.2
        change Su (inlF (comm (genB k i ξ) (genF k j η))) = Su (inlF 0)
        simp only [inlF, comm, genB, genF, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply,
          hSu_sub, hSu_word2, (hbf i j ξ η).1, (hbf i j ξ η).2, one_smul]
        rw [show -(deg (.f j η) + deg (.b i ξ)) = -(deg (.b i ξ) + deg (.f j η)) by abel,
          ← mul_sub]
        have hrel := hemb_rel (ParaRel.scr_mixed rfl i j ξ η)
        simp only [comm, genB, genF, map_sub, map_mul, map_zero, hemb_gen] at hrel
        have hrel' : bosGen k deg θ .SCR (.f j η) * bosGen k deg θ .SCR (.b i ξ) -
            bosGen k deg θ .SCR (.b i ξ) * bosGen k deg θ .SCR (.f j η) = 0 := by
          rw [← neg_sub, hrel, neg_zero]
        rw [hrel', mul_zero]; simp [Su]
      | sar_mixed hk i j ξ η =>
        subst hk
        have hbf := val_bf_all_signs_neg hb hc.2.2
        have hnegB : ∀ x : BosAlg k deg θ .SAR, (-1 : k) • x = -x := fun x => by module
        change Su (inlF (anti (genB k i ξ) (genF k j η))) = Su (inlF 0)
        simp only [inlF, anti, genB, genF, map_add, map_mul, map_zero, FreeAlgebra.lift_ι_apply,
          hSu_add, hSu_word2, (hbf i j ξ η).1, (hbf i j ξ η).2, hnegB]
        rw [show -(deg (.f j η) + deg (.b i ξ)) = -(deg (.b i ξ) + deg (.f j η)) by abel,
          ← neg_add, ← mul_add]
        have hrel := hemb_rel (ParaRel.sar_mixed rfl i j ξ η)
        simp only [anti, genB, genF, map_add, map_mul, map_zero, hemb_gen] at hrel
        rw [add_comm (bosGen k deg θ .SAR (.f j η) * bosGen k deg θ .SAR (.b i ξ)),
          hrel, mul_zero, neg_zero]; simp [Su]
  let S : BosAlg k deg θ kind →ₐ[k] (BosAlg k deg θ kind)ᵐᵒᵖ := RingQuot.liftAlgHom k ⟨Sfree, hS_well⟩
  have hSK : ∀ g : G, MulOpposite.unop (S (bosK k deg θ kind g)) = bosK k deg θ kind (-g) :=
    fun g => by simp [S, bosK, mkBos, Sfree]
  have hSgen : ∀ a : Gen I J, MulOpposite.unop (S (bosGen k deg θ kind a)) =
      -(bosK k deg θ kind (-deg a) * bosGen k deg θ kind a) :=
    fun a => by simp [S, bosGen, mkBos, Sfree]
  refine ⟨S, hSK, hSgen, ?_, ?_⟩
  · intro g
    rw [hSK]
    constructor
    · rw [bosK_mul, neg_add_cancel, bosK_zero]
    · rw [bosK_mul, add_neg_cancel, bosK_zero]
  · intro a
    rw [hSgen, hSK]
    constructor
    · rw [mul_one, neg_add_cancel]
    · rw [mul_one, hnr, ← mul_assoc, bosK_mul, add_neg_cancel, bosK_zero, one_mul, add_neg_cancel]

end Bosonization

/-! ## Section 7: Module 2 (§4.2) Graded Anticommuting & Nilpotent Multinomial Theorems
    and Exact Order-`p` Paraboson Fock Norms (Kanakoglou pp. 12–13) -/

section GradedMultinomialAndFockNorms

/-- **Lemma 7.1 (Squares of Pairwise Anticommuting Elements Centralize All Generators)**:
If `x_i x_j = - x_j x_i` for all `i ≠ j` (with NO assumption `x_i^2 = 0`!), then `x_i^2`
commutes with every `x_j` (and hence all squares `x_i^2` pairwise commute). -/
lemma anticomm_sq_commute {ι R : Type*} [Ring R] {x : ι → R}
    (hanti : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) (i j : ι) :
    Commute (x i ^ 2) (x j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.pow_left rfl 2
  · rw [Commute, SemiconjBy, sq]
    calc x i * x i * x j = x i * (x i * x j) := mul_assoc _ _ _
      _ = x i * (-(x j * x i)) := by rw [hanti i j hij]
      _ = -(x i * x j) * x i := by rw [mul_neg, neg_mul, mul_assoc]
      _ = -(-(x j * x i)) * x i := by rw [hanti i j hij]
      _ = x j * (x i * x i) := by rw [neg_neg, mul_assoc]

/-- **Lemma 7.2 (Collapse of Cross Terms in the Square of a Sum of Anticommuting Elements)**:
For any finite sum of pairwise anticommuting elements in any ring `R`, `(∑ x_i)^2 = ∑ x_i^2`! -/
theorem anticomm_sum_sq {ι R : Type*} [DecidableEq ι] [Ring R] (s : Finset ι) {x : ι → R}
    (hanti : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) :
    (∑ i ∈ s, x i) ^ 2 = ∑ i ∈ s, x i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hcross : x a * (∑ i ∈ s, x i) + (∑ i ∈ s, x i) * x a = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [hanti a i hne, neg_add_cancel]
    calc (x a + ∑ i ∈ s, x i) ^ 2
        = x a ^ 2 + (x a * ∑ i ∈ s, x i + (∑ i ∈ s, x i) * x a) + (∑ i ∈ s, x i) ^ 2 := by
          simp only [sq]; noncomm_ring
      _ = x a ^ 2 + ∑ i ∈ s, x i ^ 2 := by rw [hcross, add_zero, ih]

/-- **Theorem 7.3 (Anticommuting Even-Power Multinomial Theorem — Kanakoglou §4.2, p. 12–13)**:
For ANY pairwise anticommuting family `x : ι → R` (e.g., Green-ansatz paraboson components
`b_α^+` with `b_α^+ b_β^+ = -b_β^+ b_α^+` and `(b_α^+)^2 ≠ 0`),
`(∑_{i ∈ s} x_i)^(2m) = ∑_{k ∈ piAntidiag s m} multinomial(s, k) * ∏_{i ∈ s} x_i^(2 k_i)`! -/
theorem anticomm_multinomial_even {ι R : Type*} [DecidableEq ι] [Ring R] (s : Finset ι) {x : ι → R}
    (hanti : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) (m : ℕ) :
    (∑ i ∈ s, x i) ^ (2 * m) =
      ∑ k ∈ Finset.piAntidiag s m, (Nat.multinomial s k : R) *
        s.noncommProd (fun i => x i ^ (2 * k i))
          (fun i _ j _ _ => ((anticomm_sq_commute hanti i j).pow_right 2).pow_pow (k i) (k j) |>
            fun h => by simpa only [← pow_mul] using h) := by
  rw [pow_mul, anticomm_sum_sq s hanti]
  have hcomm : (s : Set ι).Pairwise (Commute on fun i => x i ^ 2) := fun i _ j _ _ =>
    (anticomm_sq_commute hanti i j).pow_right 2
  rw [Finset.sum_pow_eq_sum_piAntidiag_of_commute s (fun i => x i ^ 2) hcomm m]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Finset.noncommProd_congr rfl (fun i _ => (pow_mul (x i) 2 (k i)).symm) _

/-- **Corollary 7.4 (Anticommuting Odd-Power Multinomial Theorem — Kanakoglou §4.2)**:
`(∑_{i ∈ s} x_i)^(2m + 1) = ∑_{r ∈ s} ∑_{k ∈ piAntidiag s m} multinomial(s, k) * (∏ x_i^(2 k_i)) * x_r`! -/
theorem anticomm_multinomial_odd {ι R : Type*} [DecidableEq ι] [Ring R] (s : Finset ι) {x : ι → R}
    (hanti : ∀ i j, i ≠ j → x i * x j = -(x j * x i)) (m : ℕ) :
    (∑ i ∈ s, x i) ^ (2 * m + 1) =
      ∑ r ∈ s, ∑ k ∈ Finset.piAntidiag s m, (Nat.multinomial s k : R) *
        s.noncommProd (fun i => x i ^ (2 * k i))
          (fun i _ j _ _ => ((anticomm_sq_commute hanti i j).pow_right 2).pow_pow (k i) (k j) |>
            fun h => by simpa only [← pow_mul] using h) * x r := by
  rw [pow_succ, anticomm_multinomial_even s hanti m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]

/-- **Theorem 7.5 (Commuting Nilpotent Multinomial Theorem for Green-Ansatz Parafermions)**:
For ANY pairwise commuting family `y : ι → R` with `y_i^2 = 0` (e.g., Green-ansatz parafermion
components `f_α^+` with `f_α^+ f_β^+ = f_β^+ f_α^+` and `(f_α^+)^2 = 0`),
`(∑_{i ∈ s} y_i)^n = n! * ∑_{t ∈ s.powersetCard n} ∏_{i ∈ t} y_i`! -/
theorem comm_nilpotent_multinomial {ι R : Type*} [DecidableEq ι] [Ring R] (s : Finset ι) {y : ι → R}
    (hcomm : ∀ i j, Commute (y i) (y j)) (hnil : ∀ i ∈ s, y i ^ 2 = 0) (n : ℕ) :
    (∑ i ∈ s, y i) ^ n =
      (Nat.factorial n : R) *
        ∑ t ∈ s.powersetCard n, t.noncommProd y (fun i _ j _ _ => hcomm i j) := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero =>
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Finset.powersetCard_zero,
        Finset.sum_singleton]
      rfl
    | succ m =>
      have hemp : (∅ : Finset ι).powersetCard (m + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      rw [Finset.sum_empty, zero_pow (Nat.succ_ne_zero m), hemp, Finset.sum_empty, mul_zero]
  | insert a s ha ih =>
    have hnil_a : y a ^ 2 = 0 := hnil a (Finset.mem_insert_self a s)
    have hnil_s : ∀ i ∈ s, y i ^ 2 = 0 := fun i hi => hnil i (Finset.mem_insert_of_mem hi)
    cases n with
    | zero =>
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Finset.powersetCard_zero,
        Finset.sum_singleton]
      rfl
    | succ m =>
      rw [Finset.sum_insert ha]
      have hca : Commute (y a) (∑ i ∈ s, y i) :=
        Commute.sum_right _ _ _ fun i _ => hcomm a i
      rw [hca.add_pow]
      -- Truncate binomial sum at j = 0, 1 since y a ^ j = 0 for j ≥ 2!
      have htrunc : ∑ j ∈ Finset.range (m + 2),
          y a ^ j * (∑ i ∈ s, y i) ^ (m + 1 - j) * ((m + 1).choose j : R) =
          (∑ i ∈ s, y i) ^ (m + 1) + ((m + 1 : ℕ) : R) * (y a * (∑ i ∈ s, y i) ^ m) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range m,
            y a ^ (x + 1 + 1) * (∑ i ∈ s, y i) ^ (m + 1 - (x + 1 + 1)) *
              ((m + 1).choose (x + 1 + 1) : R) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hpow : y a ^ (x + 1 + 1) = 0 := by
            rw [show x + 1 + 1 = 2 + x by omega, pow_add, hnil_a, zero_mul]
          rw [hpow, zero_mul, zero_mul]
        rw [hrest, zero_add]
        simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, pow_one, Nat.choose_one_right, add_tsub_cancel_right]
        rw [add_comm, ← Nat.cast_comm (m + 1)]
      have hdisj : Disjoint (s.powersetCard (m + 1)) ((s.powersetCard m).image (insert a)) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 => by
          rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
          exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))
      rw [htrunc, ih hnil_s (m + 1), ih hnil_s m, Finset.powersetCard_succ_insert ha,
        Finset.sum_union hdisj, mul_add]
      congr 1
      rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ heq => by
        have ha1 : a ∉ t₁ := fun h => ha ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp ht₁)).1 h)
        have ha2 : a ∉ t₂ := fun h => ha ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp ht₂)).1 h)
        have h1 := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1)]
      rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc (y a), ← Nat.cast_comm (Nat.factorial m),
        mul_assoc ((Nat.factorial m : R)), ← mul_assoc ((m + 1 : ℕ) : R)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
      exact (Finset.noncommProd_insert_of_notMem t a y _ hat).symm

/-- **Corollary 7.6 (Order-`p` Parafermion Pauli Exclusion Principle)**:
If `p = s.card < n`, then `(∑_{i ∈ s} y_i)^n = 0`! In particular `(f^+)^(p + 1) = 0`. -/
theorem parafermion_pauli_exclusion {ι R : Type*} [DecidableEq ι] [Ring R] (s : Finset ι) {y : ι → R}
    (hcomm : ∀ i j, Commute (y i) (y j)) (hnil : ∀ i ∈ s, y i ^ 2 = 0) {n : ℕ}
    (hn : s.card < n) :
    (∑ i ∈ s, y i) ^ n = 0 := by
  rw [comm_nilpotent_multinomial s hcomm hnil n, Finset.powersetCard_eq_empty.mpr hn]
  simp

/-- Step-2 rising factorial `R(a, m) = ∏_{j < m} (a + 2j)`. -/
def risingTwo (a m : ℕ) : ℕ := ∏ j ∈ Finset.range m, (a + 2 * j)

/-- **Lemma 7.7 (Step-2 Chu–Vandermonde Binomial Identity for Rising Factorials)**:
`∑_{j=0}^m C(m, j) * R(a, j) * R(b, m - j) = R(a + b, m)` for all `a, b, m : ℕ`. -/
lemma risingTwo_add (a b m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), m.choose j * risingTwo a j * risingTwo b (m - j) =
      risingTwo (a + b) m := by
  induction m with
  | zero => simp [risingTwo]
  | succ m ih =>
    have hsplit : risingTwo (a + b) (m + 1) =
        ∑ j ∈ Finset.range (m + 1),
          m.choose j * risingTwo a (j + 1) * risingTwo b (m - j) +
        ∑ j ∈ Finset.range (m + 1),
          m.choose j * risingTwo a j * risingTwo b (m - j + 1) := by
      rw [risingTwo, Finset.prod_range_succ, ← risingTwo, ← ih, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2m : a + b + 2 * m = (a + 2 * j) + (b + 2 * (m - j)) := by omega
      simp only [risingTwo, Finset.prod_range_succ]
      rw [h2m]; ring
    rw [hsplit, Finset.sum_range_succ', Finset.sum_range_succ]
    have h1 : ∑ x ∈ Finset.range m, (m + 1).choose (x + 1) * risingTwo a (x + 1) *
        risingTwo b (m + 1 - (x + 1)) =
        ∑ x ∈ Finset.range m, m.choose x * risingTwo a (x + 1) * risingTwo b (m - x) +
        ∑ x ∈ Finset.range m, m.choose (x + 1) * risingTwo a (x + 1) * risingTwo b (m - x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]; ring
    rw [h1]
    have hA : ∑ j ∈ Finset.range (m + 1), m.choose j * risingTwo a (j + 1) * risingTwo b (m - j) =
        (∑ x ∈ Finset.range m, m.choose x * risingTwo a (x + 1) * risingTwo b (m - x)) +
        risingTwo a (m + 1) * risingTwo b 0 := by
      rw [Finset.sum_range_succ]; simp
    have hB : ∑ j ∈ Finset.range (m + 1), m.choose j * risingTwo a j * risingTwo b (m - j + 1) =
        risingTwo a 0 * risingTwo b (m + 1) +
        ∑ x ∈ Finset.range m, m.choose (x + 1) * risingTwo a (x + 1) * risingTwo b (m - x) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxm : x + 1 ≤ m := Finset.mem_range.mp hx
      have hsub : m - (x + 1) + 1 = m - x := by omega
      rw [hsub]
    rw [hA, hB]
    simp only [Nat.choose_zero_right, Nat.choose_self, one_mul, Nat.sub_zero, Nat.sub_self]
    ring

private lemma double_factorial_eq_risingTwo (j : ℕ) :
    (2 * j).factorial = 2 ^ j * j.factorial * risingTwo 1 j := by
  induction j with
  | zero => simp [risingTwo]
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      ih, pow_succ, Nat.factorial_succ]
    conv_rhs => rw [risingTwo, Finset.prod_range_succ, ← risingTwo]
    ring

/-- **Theorem 7.8 (Exact Order-`p` Single-Mode Paraboson Even Fock Norm Identity — Kanakoglou p. 13)**:
For ANY finite Green-ansatz component set `s` of order `p = s.card` and ANY `m : ℕ`,
`∑_{k ∈ piAntidiag s m} (multinomial(s, k))^2 * ∏_{i ∈ s} (2 k_i)! = 2^m * m! * ∏_{j < m} (p + 2j)`! -/
theorem paraboson_fock_norm_even {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    ∑ k ∈ Finset.piAntidiag s m, (Nat.multinomial s k) ^ 2 * ∏ i ∈ s, (2 * k i).factorial =
      2 ^ m * m.factorial * risingTwo s.card m := by
  induction s using Finset.cons_induction generalizing m with
  | empty =>
    cases m with
    | zero => simp [risingTwo]
    | succ m =>
      have h0 : risingTwo 0 (m + 1) = 0 := by
        rw [risingTwo, Finset.prod_range_succ']; simp
      simp [Finset.piAntidiag_empty, h0]
  | cons a s has ih =>
    rw [Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    have hterm : ∀ p ∈ Finset.antidiagonal m,
        ∑ g ∈ Finset.piAntidiag s p.2,
          (Nat.multinomial (Finset.cons a s has) (g + fun i => if i = a then p.1 else 0)) ^ 2 *
          ∏ i ∈ Finset.cons a s has, (2 * (g i + if i = a then p.1 else 0)).factorial =
        (m.choose p.1) ^ 2 * (2 * p.1).factorial *
          ∑ g ∈ Finset.piAntidiag s p.2, (Nat.multinomial s g) ^ 2 * ∏ i ∈ s, (2 * g i).factorial := by
      intro p hp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.mem_piAntidiag] at hg
      have hga : g a = 0 := not_imp_comm.mp (hg.2 a) has
      have hmul : Nat.multinomial (Finset.cons a s has) (g + fun i => if i = a then p.1 else 0) =
          m.choose p.1 * Nat.multinomial s g := by
        rw [Nat.multinomial_cons]
        simp only [Pi.add_apply, ↓reduceIte, hga, zero_add]
        have hsum_eq : ∑ i ∈ s, (g i + if i = a then p.1 else 0) = p.2 := by
          rw [← hg.1]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hta : t ≠ a := ne_of_mem_of_not_mem ht has
          simp [hta]
        rw [hsum_eq, Finset.mem_antidiagonal.mp hp]
        congr 1
        refine Nat.multinomial_congr fun t ht => ?_
        have hta : t ≠ a := ne_of_mem_of_not_mem ht has
        simp [hta]
      have hprod : ∏ i ∈ Finset.cons a s has, (2 * (g i + if i = a then p.1 else 0)).factorial =
          (2 * p.1).factorial * ∏ i ∈ s, (2 * g i).factorial := by
        rw [Finset.prod_cons]
        simp only [↓reduceIte, hga, zero_add]
        congr 1
        refine Finset.prod_congr rfl fun t ht => ?_
        have hta : t ≠ a := ne_of_mem_of_not_mem ht has
        simp [hta]
      rw [hmul, hprod]; ring
    calc ∑ p ∈ Finset.antidiagonal m,
          ∑ g ∈ (Finset.piAntidiag s p.2).map (addRightEmbedding fun i => if i = a then p.1 else 0),
            (Nat.multinomial (Finset.cons a s has) g) ^ 2 * ∏ i ∈ Finset.cons a s has, (2 * g i).factorial
        = ∑ p ∈ Finset.antidiagonal m,
            (m.choose p.1) ^ 2 * (2 * p.1).factorial *
              (2 ^ p.2 * p.2.factorial * risingTwo s.card p.2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.sum_map, addRightEmbedding_apply, Pi.add_apply]
          rw [hterm p hp, ih p.2]
      _ = ∑ j ∈ Finset.range (m + 1),
            (m.choose j) ^ 2 * (2 * j).factorial *
              (2 ^ (m - j) * (m - j).factorial * risingTwo s.card (m - j)) := by
          simp only [Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
          rfl
      _ = 2 ^ m * m.factorial *
            ∑ j ∈ Finset.range (m + 1), m.choose j * risingTwo 1 j * risingTwo s.card (m - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : 2 ^ j * 2 ^ (m - j) = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
          have hfac : m.choose j * j.factorial * (m - j).factorial = m.factorial :=
            Nat.choose_mul_factorial_mul_factorial hjm
          rw [double_factorial_eq_risingTwo j]
          calc (m.choose j) ^ 2 * (2 ^ j * j.factorial * risingTwo 1 j) *
                (2 ^ (m - j) * (m - j).factorial * risingTwo s.card (m - j))
              = (2 ^ j * 2 ^ (m - j)) * (m.choose j * j.factorial * (m - j).factorial) *
                (m.choose j * risingTwo 1 j * risingTwo s.card (m - j)) := by ring
            _ = 2 ^ m * m.factorial * (m.choose j * risingTwo 1 j * risingTwo s.card (m - j)) := by
                rw [hpow, hfac]
      _ = 2 ^ m * m.factorial * risingTwo (Finset.cons a s has).card m := by
          rw [risingTwo_add 1 s.card m, Finset.card_cons, add_comm 1 s.card]

/-- **Corollary 7.9 (Exact Order-`p` Single-Mode Paraboson Odd Fock Norm Identity — Kanakoglou p. 13)**:
`∑_{r ∈ s} ∑_{k ∈ piAntidiag s m} (multinomial(s, k))^2 * (2 k_r + 1) * ∏_{i ∈ s} (2 k_i)! = 2^m * m! * ∏_{j < m + 1} (p + 2j)`! -/
theorem paraboson_fock_norm_odd {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    ∑ r ∈ s, ∑ k ∈ Finset.piAntidiag s m,
        (Nat.multinomial s k) ^ 2 * (2 * k r + 1) * ∏ i ∈ s, (2 * k i).factorial =
      2 ^ m * m.factorial * risingTwo s.card (m + 1) := by
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.piAntidiag s m,
      ∑ r ∈ s, (Nat.multinomial s k) ^ 2 * (2 * k r + 1) * ∏ i ∈ s, (2 * k i).factorial =
        (s.card + 2 * m) * ((Nat.multinomial s k) ^ 2 * ∏ i ∈ s, (2 * k i).factorial) := by
    intro k hk
    have hsumk : ∑ r ∈ s, k r = m := (Finset.mem_piAntidiag.mp hk).1
    calc ∑ r ∈ s, (Nat.multinomial s k) ^ 2 * (2 * k r + 1) * ∏ i ∈ s, (2 * k i).factorial
        = (∑ r ∈ s, (2 * k r + 1)) * ((Nat.multinomial s k) ^ 2 * ∏ i ∈ s, (2 * k i).factorial) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = (s.card + 2 * m) * ((Nat.multinomial s k) ^ 2 * ∏ i ∈ s, (2 * k i).factorial) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumk, Finset.sum_const, smul_eq_mul,
            mul_one, add_comm]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, paraboson_fock_norm_even s m]
  conv_rhs => rw [risingTwo, Finset.prod_range_succ, ← risingTwo]
  ring

end GradedMultinomialAndFockNorms

end ParaparticleGradingsBraidings
