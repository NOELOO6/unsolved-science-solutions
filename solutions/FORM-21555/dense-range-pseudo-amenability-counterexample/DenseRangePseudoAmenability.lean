import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# FORM-21555: Refutation of Yong Zhang's Question 8 on Dense-Range Homomorphisms
# for Pseudo-Amenable and Pseudo-Contractible Banach Algebras

This file formalizes a complete, self-contained resolution of **Question 8** from
Yong Zhang, *"Solved and unsolved problems in generalized notions of amenability
for Banach algebras"*, Banach Center Publications **91** (2010), 441–454 (arXiv:1207.4511),
for all six pseudo-amenability and pseudo-contractibility classes (pseudo-amenable,
boundedly pseudo-amenable, sequentially pseudo-amenable, pseudo-contractible,
boundedly pseudo-contractible, and sequentially pseudo-contractible), together with
sharp positive companion theorems delineating the exact boundary of dense-range transfer.

## Main Counterexample (`zhang_question8_refuted_pseudo`)

1. Let $A = \ell^1(\mathbb{N}, \mathbb{C})$ equipped with pointwise multiplication
   (`L1Pointwise`). We prove that $A$ is a complete commutative Banach algebra which is
   **sequentially boundedly pseudo-contractible** (via the explicit central approximate
   diagonal $u_N = \sum_{k=0}^{N-1} e_k \otimes e_k \in A \hat\otimes_\gamma A$), hence
   satisfies all six pseudo-amenability and pseudo-contractibility notions.

2. Inside the Banach algebra $B(H)$ of bounded linear operators on the Hilbert space
   $H = \ell^2(\mathbb{N}, \mathbb{C})$ with standard orthonormal basis $\{e_k\}_{k \ge 0}$,
   define the rank-one oblique projections
   $$q_n(x) = \langle e_1 + e_{n+2}, x \rangle (e_0 + e_{n+2}) \qquad (n \in \mathbb{N}).$$
   They satisfy $q_n q_m = \delta_{n,m} q_n$ and $\|q_n\|_{\mathrm{op}} = 2$.
   Let $B = \overline{\operatorname{span}}_{\mathbb{C}}\{q_n : n \in \mathbb{N}\} \subset B(H)$
   (`BAlg`). Then $B$ is a separable commutative Banach algebra.

3. The map $T : \ell^1(\mathbb{N}, \mathbb{C}) \to B$, $T(c) = \sum_{n=0}^{\infty} c_n q_n$,
   is a **continuous** ($\|T\| \le 2$), **injective** Banach algebra homomorphism with
   **dense range** in $B$.

4. The rank-one operator $b(x) = \langle e_1, x \rangle e_0$ lies in $B$ since the
   Cesàro averages $a^{(N)} = \frac{1}{N} \sum_{n=0}^{N-1} q_n \in T(A)$ satisfy
   $$\|a^{(N)} - b\|_{\mathrm{op}} \le \frac{3}{\sqrt{N}} \longrightarrow 0.$$
   Moreover $\|b\|_{\mathrm{op}} = 1 \ne 0$, yet $b \cdot x = x \cdot b = 0$ for all $x \in B$.

5. Consequently $B$ admits **no left or right approximate identity** (for any directed net),
   so $B$ is **neither pseudo-amenable nor pseudo-contractible** (in any variant), and also
   **neither approximately contractible nor (weak\*-)approximately amenable**.

## Sharp Positive Companion Theorems

- `dense_range_preserves_bounded_left_approx_id`: Dense-range homomorphisms preserve bounded
  approximate identities (showing that the lack of a b.a.i. in $\ell^1(\mathbb{N})$ is essential
  for the annihilator obstruction).
- `surjective_preserves_pseudo_contractible` and `surjective_preserves_pseudo_amenable`:
  Continuous **surjective** homomorphisms preserve pseudo-contractibility and pseudo-amenability
  (showing surjectivity vs. dense range is the sharp threshold).
- `dense_range_preserves_symmetric_derivation_vanishing`: Over commutative Banach algebras,
  vanishing of continuous derivations into symmetric bimodules (in particular weak amenability)
  always transfers across continuous dense-range homomorphisms.
-/

open scoped BigOperators Topology ComplexInnerProductSpace ENNReal
open Filter

noncomputable section

namespace DenseRangePseudoAmenability

/-! ## Section 1: Exact Definitions (Yong Zhang 2010, Definitions 1.1–1.3) -/

section Definitions

/-- A left approximate identity in `A` indexed by a directed preorder `ι`. -/
def IsLeftApproxId (A : Type*) [NonUnitalNormedRing A]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (u : ι → A) : Prop :=
  ∀ a : A, Tendsto (fun i => u i * a) atTop (nhds a)

/-- A right approximate identity in `A` indexed by a directed preorder `ι`. -/
def IsRightApproxId (A : Type*) [NonUnitalNormedRing A]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (u : ι → A) : Prop :=
  ∀ a : A, Tendsto (fun i => a * u i) atTop (nhds a)

/-- A Banach algebra `A` has a bounded left approximate identity (indexed by a directed net). -/
def HasBoundedLeftApproxId.{u} (A : Type u) [NonUnitalNormedRing A] : Prop :=
  ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (u : ι → A) (M : ℝ), 0 ≤ M ∧ (∀ i, ‖u i‖ ≤ M) ∧
    ∀ a : A, Tendsto (fun i => u i * a) atTop (nhds a)

/-- A Banach algebra `A` has a bounded right approximate identity (indexed by a directed net). -/
def HasBoundedRightApproxId.{u} (A : Type u) [NonUnitalNormedRing A] : Prop :=
  ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (u : ι → A) (M : ℝ), 0 ≤ M ∧ (∀ i, ‖u i‖ ≤ M) ∧
    ∀ a : A, Tendsto (fun i => a * u i) atTop (nhds a)

/-- Grothendieck absolutely convergent series representation of an element of the
projective tensor product `A ⊗̂_γ A`: a series `∑' k, a k ⊗ b k` with `∑' k, ‖a k‖ * ‖b k‖ < ∞`. -/
structure ProjTensorRep (A : Type*) [NormedAddCommGroup A] where
  a : ℕ → A
  b : ℕ → A
  summable : Summable (fun k => ‖a k‖ * ‖b k‖)

/-- The `ℓ¹`-tensor bound `∑' k, ‖a k‖ * ‖b k‖` of a series representation. -/
def ProjTensorRep.normBound {A : Type*} [NormedAddCommGroup A] (s : ProjTensorRep A) : ℝ :=
  ∑' k, ‖s.a k‖ * ‖s.b k‖

lemma ProjTensorRep.normBound_nonneg {A : Type*} [NormedAddCommGroup A] (s : ProjTensorRep A) :
    0 ≤ s.normBound :=
  tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Evaluation of a continuous `ℂ`-bilinear map `Φ : A →L[ℂ] A →L[ℂ] E` on a projective
tensor series `s` yields a convergent series in any complete Banach space `E`. -/
lemma ProjTensorRep.summable_bilinear {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : A →L[ℂ] A →L[ℂ] E) (s : ProjTensorRep A) :
    Summable (fun k => ‖Φ (s.a k) (s.b k)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (s.summable.mul_left ‖Φ‖)
  calc ‖Φ (s.a k) (s.b k)‖
      ≤ ‖Φ (s.a k)‖ * ‖s.b k‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖Φ‖ * ‖s.a k‖) * ‖s.b k‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖Φ‖ * (‖s.a k‖ * ‖s.b k‖) := mul_assoc _ _ _

/-- Two series represent the same element of the projective tensor product `A ⊗̂_γ A`
iff every continuous `ℂ`-bilinear map into every Banach space `E` evaluates identically
on both series (universal property of `A ⊗̂_γ A`). -/
def ProjEquiv.{u} {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (s t : ProjTensorRep A) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Φ : A →L[ℂ] A →L[ℂ] E),
    ∑' k, Φ (s.a k) (s.b k) = ∑' k, Φ (t.a k) (t.b k)

/-- The exact projective tensor norm `‖[s]‖_γ = inf { ∑ ‖a_k‖ ‖b_k‖ : r ≈ s }`. -/
def projNorm.{u} {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (s : ProjTensorRep A) : ℝ :=
  sInf { x : ℝ | ∃ r : ProjTensorRep A, ProjEquiv r s ∧ x = r.normBound }

lemma projNorm_nonneg.{u} {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (s : ProjTensorRep A) : 0 ≤ projNorm s := by
  apply Real.sInf_nonneg
  rintro x ⟨r, -, rfl⟩
  exact r.normBound_nonneg

lemma projNorm_le_normBound.{u} {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (s : ProjTensorRep A) : projNorm s ≤ s.normBound := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨r, -, rfl⟩
    exact r.normBound_nonneg
  · exact ⟨s, fun _ _ _ _ _ => rfl, rfl⟩

/-- The zero representation `0 ∈ A ⊗̂_γ A`. -/
def ProjTensorRep.zero (A : Type*) [NormedAddCommGroup A] : ProjTensorRep A where
  a := fun _ => 0
  b := fun _ => 0
  summable := by simp [summable_zero]

lemma ProjTensorRep.normBound_zero (A : Type*) [NormedAddCommGroup A] :
    (ProjTensorRep.zero A).normBound = 0 := by
  simp [ProjTensorRep.normBound, ProjTensorRep.zero]

/-- Left `A`-module action `x · (∑ a_k ⊗ b_k) = ∑ (x a_k) ⊗ b_k`. -/
def ProjTensorRep.lmul {A : Type*} [NonUnitalNormedRing A] (x : A) (s : ProjTensorRep A) :
    ProjTensorRep A where
  a := fun k => x * s.a k
  b := s.b
  summable := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k => ?_) (s.summable.mul_left ‖x‖)
    calc ‖x * s.a k‖ * ‖s.b k‖
        ≤ (‖x‖ * ‖s.a k‖) * ‖s.b k‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖x‖ * (‖s.a k‖ * ‖s.b k‖) := mul_assoc _ _ _

/-- Right `A`-module action `(∑ a_k ⊗ b_k) · x = ∑ a_k ⊗ (b_k x)`. -/
def ProjTensorRep.rmul {A : Type*} [NonUnitalNormedRing A] (s : ProjTensorRep A) (x : A) :
    ProjTensorRep A where
  a := s.a
  b := fun k => s.b k * x
  summable := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k => ?_) (s.summable.mul_right ‖x‖)
    calc ‖s.a k‖ * ‖s.b k * x‖
        ≤ ‖s.a k‖ * (‖s.b k‖ * ‖x‖) := by gcongr; exact norm_mul_le _ _
      _ = (‖s.a k‖ * ‖s.b k‖) * ‖x‖ := (mul_assoc _ _ _).symm

/-- Negation `-(∑ a_k ⊗ b_k) = ∑ (-a_k) ⊗ b_k`. -/
def ProjTensorRep.neg {A : Type*} [NormedAddCommGroup A] (s : ProjTensorRep A) :
    ProjTensorRep A where
  a := fun k => -s.a k
  b := s.b
  summable := by simpa [norm_neg] using s.summable

/-- Sum of two series by even/odd interleaving. -/
def ProjTensorRep.add {A : Type*} [NormedAddCommGroup A] (s t : ProjTensorRep A) :
    ProjTensorRep A where
  a := fun k => if k % 2 = 0 then s.a (k / 2) else t.a (k / 2)
  b := fun k => if k % 2 = 0 then s.b (k / 2) else t.b (k / 2)
  summable := by
    have heven : Summable (fun k : ℕ => ‖s.a k‖ * ‖s.b k‖) := s.summable
    have hodd : Summable (fun k : ℕ => ‖t.a k‖ * ‖t.b k‖) := t.summable
    have h1 : Summable (fun k : ℕ => if k % 2 = 0 then ‖s.a (k / 2)‖ * ‖s.b (k / 2)‖ else 0) := by
      have hinj : Function.Injective (fun m : ℕ => 2 * m) := by
        intro m₁ m₂ h; dsimp only at h; omega
      have hcomp := (Function.Injective.summable_iff hinj (f := fun k =>
        if k % 2 = 0 then ‖s.a (k / 2)‖ * ‖s.b (k / 2)‖ else 0) ?_).mp
      · apply hcomp
        convert heven using 1
        ext m; simp
      · intro k hk
        have hmod : k % 2 ≠ 0 := by
          intro h0; apply hk; exact ⟨k / 2, by dsimp only; omega⟩
        simp [hmod]
    have h2 : Summable (fun k : ℕ => if k % 2 = 0 then 0 else ‖t.a (k / 2)‖ * ‖t.b (k / 2)‖) := by
      have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := by
        intro m₁ m₂ h; dsimp only at h; omega
      have hcomp := (Function.Injective.summable_iff hinj (f := fun k =>
        if k % 2 = 0 then 0 else ‖t.a (k / 2)‖ * ‖t.b (k / 2)‖) ?_).mp
      · apply hcomp
        convert hodd using 1
        ext m
        have hm2 : (2 * m + 1) / 2 = m := by omega
        simp [hm2]
      · intro k hk
        have hmod : k % 2 = 0 := by
          by_contra hne; apply hk; exact ⟨k / 2, by dsimp only; omega⟩
        simp [hmod]
    convert h1.add h2 using 1
    ext k
    by_cases hk : k % 2 = 0 <;> simp [hk]

/-- Difference of two projective tensor representations. -/
def ProjTensorRep.sub {A : Type*} [NormedAddCommGroup A] (s t : ProjTensorRep A) :
    ProjTensorRep A :=
  s.add t.neg

lemma tsum_even_odd {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f g : ℕ → E) (hf : Summable f) (hg : Summable g) :
    (∑' k : ℕ, if k % 2 = 0 then f (k / 2) else g (k / 2)) = (∑' k, f k) + (∑' k, g k) := by
  have h1 : HasSum (fun k : ℕ => if k % 2 = 0 then f (k / 2) else 0) (∑' k, f k) := by
    have hinj : Function.Injective (fun m : ℕ => 2 * m) := by
      intro m₁ m₂ h; dsimp only at h; omega
    rw [← hinj.hasSum_iff]
    · convert hf.hasSum using 1; ext m; simp
    · intro k hk
      have hmod : k % 2 ≠ 0 := fun h0 => hk ⟨k / 2, by dsimp only; omega⟩
      simp [hmod]
  have h2 : HasSum (fun k : ℕ => if k % 2 = 0 then 0 else g (k / 2)) (∑' k, g k) := by
    have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := by
      intro m₁ m₂ h; dsimp only at h; omega
    rw [← hinj.hasSum_iff]
    · convert hg.hasSum using 1
      ext m
      have hm2 : (2 * m + 1) / 2 = m := by omega
      simp [hm2]
    · intro k hk
      have hmod : k % 2 = 0 := by by_contra hne; exact hk ⟨k / 2, by dsimp only; omega⟩
      simp [hmod]
  have hsum := h1.add h2
  convert hsum.tsum_eq using 1
  congr 1; ext k
  by_cases hk : k % 2 = 0 <;> simp [hk]

lemma projNorm_sub_eq_zero_of_equiv.{u} {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {s t : ProjTensorRep A} (h : ProjEquiv s t) :
    projNorm (s.sub t) = 0 := by
  apply le_antisymm _ (projNorm_nonneg _)
  have hzero : ProjEquiv (ProjTensorRep.zero A) (s.sub t) := by
    intro E _ _ _ Φ
    have hs : Summable (fun k => Φ (s.a k) (s.b k)) := (s.summable_bilinear Φ).of_norm
    have ht : Summable (fun k => Φ (t.a k) (t.b k)) := (t.summable_bilinear Φ).of_norm
    have htneg : Summable (fun k => Φ (-t.a k) (t.b k)) := by
      simpa [map_neg, neg_apply] using ht.neg
    have hsub :
        (∑' k, Φ ((s.sub t).a k) ((s.sub t).b k)) =
          (∑' k, Φ (s.a k) (s.b k)) + (∑' k, Φ (-t.a k) (t.b k)) := by
      convert tsum_even_odd (fun k => Φ (s.a k) (s.b k)) (fun k => Φ (-t.a k) (t.b k)) hs htneg
        using 1
      congr 1; ext k; by_cases hk : k % 2 = 0 <;> simp [ProjTensorRep.sub, ProjTensorRep.add,
        ProjTensorRep.neg, hk]
    rw [hsub]
    have hneg_eq : (∑' k, Φ (-t.a k) (t.b k)) = -(∑' k, Φ (t.a k) (t.b k)) := by
      simp_rw [map_neg, neg_apply]
      exact ht.hasSum.neg.tsum_eq
    rw [hneg_eq, h E Φ, add_neg_cancel]
    simp [ProjTensorRep.zero]
  calc projNorm (s.sub t)
      ≤ (ProjTensorRep.zero A).normBound := by
        apply csInf_le
        · exact ⟨0, by rintro _ ⟨r, -, rfl⟩; exact r.normBound_nonneg⟩
        · exact ⟨ProjTensorRep.zero A, hzero, rfl⟩
    _ = 0 := ProjTensorRep.normBound_zero A

/-- The diagonal product map `π : A ⊗̂_γ A → A`, `π(∑ a_k ⊗ b_k) = ∑ a_k b_k`. -/
def ProjTensorRep.piMap {A : Type*} [NonUnitalNormedRing A] (s : ProjTensorRep A) : A :=
  ∑' k, s.a k * s.b k

lemma ProjTensorRep.summable_mul {A : Type*} [NonUnitalNormedRing A] [CompleteSpace A]
    (s : ProjTensorRep A) :
    Summable (fun k => s.a k * s.b k) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _) s.summable).of_norm

/-- Map a projective tensor representation forward along a continuous `ℂ`-linear map `T : A →L[ℂ] B`. -/
def ProjTensorRep.map {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) (s : ProjTensorRep A) : ProjTensorRep B where
  a := fun k => T (s.a k)
  b := fun k => T (s.b k)
  summable := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k => ?_) (s.summable.mul_left (‖T‖ * ‖T‖))
    calc ‖T (s.a k)‖ * ‖T (s.b k)‖
        ≤ (‖T‖ * ‖s.a k‖) * (‖T‖ * ‖s.b k‖) :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖T‖ * ‖T‖) * (‖s.a k‖ * ‖s.b k‖) := by ring

lemma ProjTensorRep.map_normBound_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) (s : ProjTensorRep A) :
    (s.map T).normBound ≤ (‖T‖ * ‖T‖) * s.normBound := by
  unfold normBound
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (s.map T).summable (s.summable.mul_left _)
  calc ‖T (s.a k)‖ * ‖T (s.b k)‖
      ≤ (‖T‖ * ‖s.a k‖) * (‖T‖ * ‖s.b k‖) :=
        mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖T‖ * ‖T‖) * (‖s.a k‖ * ‖s.b k‖) := by ring

/-- Exact definition of an approximate diagonal `(u_i) ⊂ A ⊗̂_γ A` (Zhang 2010, Def. 1.3):
`a · u_i - u_i · a → 0` in projective norm and `π(u_i) a → a`, `a π(u_i) → a` for all `a ∈ A`. -/
def IsApproxDiag.{u, v} {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    {ι : Type v} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (u : ι → ProjTensorRep A) : Prop :=
  ∀ a : A,
    Tendsto (fun i => projNorm ((ProjTensorRep.lmul a (u i)).sub (ProjTensorRep.rmul (u i) a)))
      atTop (nhds 0) ∧
    Tendsto (fun i => (u i).piMap * a) atTop (nhds a) ∧
    Tendsto (fun i => a * (u i).piMap) atTop (nhds a)

/-- Central approximate diagonal (Zhang 2010, Def. 1.3): `a · u_i = u_i · a` in `A ⊗̂_γ A`. -/
def IsCentralApproxDiag.{u, v} {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    {ι : Type v} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (u : ι → ProjTensorRep A) : Prop :=
  (∀ i a, ProjEquiv (ProjTensorRep.lmul a (u i)) (ProjTensorRep.rmul (u i) a)) ∧
  (∀ a : A,
    Tendsto (fun i => (u i).piMap * a) atTop (nhds a) ∧
    Tendsto (fun i => a * (u i).piMap) atTop (nhds a))

/-- Multiplier-boundedness condition for bounded pseudo-amenability/contractibility (Zhang 2010, p. 2–3). -/
def IsMultiplierBounded.{u, v} {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    {ι : Type v} (u : ι → ProjTensorRep A) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i a,
    projNorm ((ProjTensorRep.lmul a (u i)).sub (ProjTensorRep.rmul (u i) a)) ≤ K * ‖a‖ ∧
    ‖(u i).piMap * a‖ ≤ K * ‖a‖ ∧
    ‖a * (u i).piMap‖ ≤ K * ‖a‖

lemma IsCentralApproxDiag.toApproxDiag.{u, v} {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    {ι : Type v} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {u : ι → ProjTensorRep A} (h : IsCentralApproxDiag u) : IsApproxDiag u := by
  intro a
  refine ⟨?_, (h.2 a).1, (h.2 a).2⟩
  have h0 : (fun i => projNorm ((ProjTensorRep.lmul a (u i)).sub (ProjTensorRep.rmul (u i) a))) =
      fun _ => 0 := by
    ext i; exact projNorm_sub_eq_zero_of_equiv (h.1 i a)
  rw [h0]
  exact tendsto_const_nhds

/-- Pseudo-amenable Banach algebra (Zhang 2010, Def. 1.3). -/
def PseudoAmenable.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] : Prop :=
  ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (u : ι → ProjTensorRep A), IsApproxDiag u

/-- Boundedly pseudo-amenable Banach algebra (Zhang 2010, Def. 1.3). -/
def BoundedlyPseudoAmenable.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] : Prop :=
  ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (u : ι → ProjTensorRep A), IsApproxDiag u ∧ IsMultiplierBounded u

/-- Sequentially pseudo-amenable Banach algebra (Zhang 2010, Def. 1.3). -/
def SequentiallyPseudoAmenable.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] : Prop :=
  ∃ u : ℕ → ProjTensorRep A, IsApproxDiag u

/-- Pseudo-contractible Banach algebra (Zhang 2010, Def. 1.3). -/
def PseudoContractible.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] : Prop :=
  ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (u : ι → ProjTensorRep A), IsCentralApproxDiag u

/-- Boundedly pseudo-contractible Banach algebra (Zhang 2010, Def. 1.3). -/
def BoundedlyPseudoContractible.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] : Prop :=
  ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
    (u : ι → ProjTensorRep A), IsCentralApproxDiag u ∧ IsMultiplierBounded u

/-- Sequentially pseudo-contractible Banach algebra (Zhang 2010, Def. 1.3). -/
def SequentiallyPseudoContractible.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] : Prop :=
  ∃ u : ℕ → ProjTensorRep A, IsCentralApproxDiag u

/-- Sequentially boundedly pseudo-contractible Banach algebra (strongest of all 6 pseudo classes). -/
def SequentiallyBoundedlyPseudoContractible.{u} (A : Type u) [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] : Prop :=
  ∃ u : ℕ → ProjTensorRep A, IsCentralApproxDiag u ∧ IsMultiplierBounded u

/-- Banach `A`-bimodule structure on a Banach space `X` over `ℂ`. -/
structure BanachBimodule (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  lmul : A →L[ℂ] X →L[ℂ] X
  rmul : X →L[ℂ] A →L[ℂ] X
  lmul_mul : ∀ a b x, lmul (a * b) x = lmul a (lmul b x)
  rmul_mul : ∀ x a b, rmul x (a * b) = rmul (rmul x a) b
  assoc : ∀ a x b, rmul (lmul a x) b = lmul a (rmul x b)

/-- A symmetric Banach `A`-bimodule satisfies `a · x = x · a`. -/
def BanachBimodule.IsSymmetric {A X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (M : BanachBimodule A X) : Prop :=
  ∀ a x, M.lmul a x = M.rmul x a

/-- A continuous derivation `D : A →L[ℂ] X` into a Banach `A`-bimodule `X`. -/
def IsContinuousDerivation {A X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : BanachBimodule A X) (D : A →L[ℂ] X) : Prop :=
  ∀ a b : A, D (a * b) = M.lmul a (D b) + M.rmul (D a) b

/-- The dual Banach `A`-bimodule `X* = StrongDual ℂ X` with `(a · f)(x) = f(x · a)` and
`(f · a)(x) = f(a · x)` (Zhang 2010, Sec. 1; Naderi–Zhang 2026, p. 1). -/
def BanachBimodule.dual {A X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (M : BanachBimodule A X) :
    BanachBimodule A (StrongDual ℂ X) where
  lmul :=
    LinearMap.mkContinuous₂
      { toFun := fun a =>
          { toFun := fun f =>
              LinearMap.mkContinuous
                { toFun := fun x => f (M.rmul x a)
                  map_add' := fun x y => by simp
                  map_smul' := fun c x => by simp }
                (‖f‖ * ‖M.rmul‖ * ‖a‖)
                (fun x => by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk]
                  calc ‖f (M.rmul x a)‖
                      ≤ ‖f‖ * ‖M.rmul x a‖ := ContinuousLinearMap.le_opNorm _ _
                    _ ≤ ‖f‖ * (‖M.rmul x‖ * ‖a‖) := by
                        gcongr; exact ContinuousLinearMap.le_opNorm _ _
                    _ ≤ ‖f‖ * ((‖M.rmul‖ * ‖x‖) * ‖a‖) := by
                        gcongr; exact ContinuousLinearMap.le_opNorm _ _
                    _ = ‖f‖ * ‖M.rmul‖ * ‖a‖ * ‖x‖ := by ring)
            map_add' := fun f g => by
              ext x; change (f + g) (M.rmul x a) = f (M.rmul x a) + g (M.rmul x a); rfl
            map_smul' := fun c f => by
              ext x; change (c • f) (M.rmul x a) = c • f (M.rmul x a); rfl }
        map_add' := fun a b => by
          ext f x; change f (M.rmul x (a + b)) = f (M.rmul x a) + f (M.rmul x b); simp
        map_smul' := fun c a => by
          ext f x; change f (M.rmul x (c • a)) = c • f (M.rmul x a); simp }
      ‖M.rmul‖
      (fun a f => by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]
        calc ‖f (M.rmul x a)‖
            ≤ ‖f‖ * ‖M.rmul x a‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖f‖ * (‖M.rmul x‖ * ‖a‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖f‖ * ((‖M.rmul‖ * ‖x‖) * ‖a‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = ‖M.rmul‖ * ‖a‖ * ‖f‖ * ‖x‖ := by ring)
  rmul :=
    LinearMap.mkContinuous₂
      { toFun := fun f =>
          { toFun := fun a =>
              LinearMap.mkContinuous
                { toFun := fun x => f (M.lmul a x)
                  map_add' := fun x y => by simp
                  map_smul' := fun c x => by simp }
                (‖f‖ * ‖M.lmul‖ * ‖a‖)
                (fun x => by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk]
                  calc ‖f (M.lmul a x)‖
                      ≤ ‖f‖ * ‖M.lmul a x‖ := ContinuousLinearMap.le_opNorm _ _
                    _ ≤ ‖f‖ * (‖M.lmul a‖ * ‖x‖) := by
                        gcongr; exact ContinuousLinearMap.le_opNorm _ _
                    _ ≤ ‖f‖ * ((‖M.lmul‖ * ‖a‖) * ‖x‖) := by
                        gcongr; exact ContinuousLinearMap.le_opNorm _ _
                    _ = ‖f‖ * ‖M.lmul‖ * ‖a‖ * ‖x‖ := by ring)
            map_add' := fun a b => by
              ext x; change f (M.lmul (a + b) x) = f (M.lmul a x) + f (M.lmul b x); simp
            map_smul' := fun c a => by
              ext x; change f (M.lmul (c • a) x) = c • f (M.lmul a x); simp }
        map_add' := fun f g => by
          ext a x; change (f + g) (M.lmul a x) = f (M.lmul a x) + g (M.lmul a x); rfl
        map_smul' := fun c f => by
          ext a x; change (c • f) (M.lmul a x) = c • f (M.lmul a x); rfl }
      ‖M.lmul‖
      (fun f a => by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]
        calc ‖f (M.lmul a x)‖
            ≤ ‖f‖ * ‖M.lmul a x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖f‖ * (‖M.lmul a‖ * ‖x‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖f‖ * ((‖M.lmul‖ * ‖a‖) * ‖x‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = ‖M.lmul‖ * ‖f‖ * ‖a‖ * ‖x‖ := by ring)
  lmul_mul := fun a b f => by
    ext x
    change f (M.rmul x (a * b)) = f (M.rmul (M.rmul x a) b)
    rw [M.rmul_mul]
  rmul_mul := fun f a b => by
    ext x
    change f (M.lmul (a * b) x) = f (M.lmul a (M.lmul b x))
    rw [M.lmul_mul]
  assoc := fun a f b => by
    ext x
    change f (M.rmul (M.lmul b x) a) = f (M.lmul b (M.rmul x a))
    rw [M.assoc]

@[simp] lemma BanachBimodule.dual_lmul_apply {A X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (M : BanachBimodule A X)
    (a : A) (f : StrongDual ℂ X) (x : X) :
    (M.dual.lmul a f) x = f (M.rmul x a) := rfl

@[simp] lemma BanachBimodule.dual_rmul_apply {A X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (M : BanachBimodule A X)
    (f : StrongDual ℂ X) (a : A) (x : X) :
    (M.dual.rmul f a) x = f (M.lmul a x) := rfl

/-- Approximate contractibility (Zhang 2010, Def. 1.1). -/
def ApproximatelyContractible.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (M : BanachBimodule A X) (D : A →L[ℂ] X),
    IsContinuousDerivation M D →
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (x : ι → X),
      ∀ a : A, Tendsto (fun i => M.lmul a (x i) - M.rmul (x i) a) atTop (nhds (D a))

/-- Approximate amenability (Zhang 2010, Def. 1.2). -/
def ApproximatelyAmenable.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (M : BanachBimodule A X) (D : A →L[ℂ] StrongDual ℂ X),
    IsContinuousDerivation M.dual D →
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (f : ι → StrongDual ℂ X),
      ∀ a : A, Tendsto (fun i => M.dual.lmul a (f i) - M.dual.rmul (f i) a) atTop (nhds (D a))

/-- Weak* approximate amenability (Zhang 2010, Def. 1.2). -/
def WeakStarApproximatelyAmenable.{u} (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] :
    Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (M : BanachBimodule A X) (D : A →L[ℂ] StrongDual ℂ X),
    IsContinuousDerivation M.dual D →
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (f : ι → StrongDual ℂ X),
      ∀ (a : A) (x : X),
        Tendsto (fun i => (M.dual.lmul a (f i) - M.dual.rmul (f i) a) x) atTop (nhds (D a x))

end Definitions

/-! ## Section 2: `A = ℓ¹(ℕ, ℂ)` with Pointwise Multiplication (`L1Pointwise`) -/

section L1PointwiseAlgebra

/-- The Banach algebra `ℓ¹(ℕ, ℂ)` equipped with pointwise multiplication. -/
@[ext]
structure L1Pointwise where
  val : lp (fun _ : ℕ => ℂ) 1

namespace L1Pointwise

lemma lp1_norm_eq_tsum (x : lp (fun _ : ℕ => ℂ) 1) : ‖x‖ = ∑' n : ℕ, ‖x n‖ := by
  have h := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x
  simpa using h

lemma lp1_summable_norm (x : lp (fun _ : ℕ => ℂ) 1) : Summable (fun n : ℕ => ‖x n‖) := by
  have h := (lp.memℓp x).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa using h

/-- Pointwise multiplication on `ℓ¹(ℕ, ℂ)` lands in `ℓ¹(ℕ, ℂ)`. -/
def mul (a b : L1Pointwise) : L1Pointwise where
  val :=
    ⟨fun n => a.val n * b.val n, by
      change Memℓp (fun n : ℕ => a.val n * b.val n) 1
      rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((lp1_summable_norm a.val).mul_right ‖b.val‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) b.val n) (norm_nonneg _)⟩

instance : NonUnitalNormedCommRing L1Pointwise where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := L1Pointwise.ext (zero_nsmul a.val)
  nsmul_succ n a := L1Pointwise.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := L1Pointwise.ext (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := L1Pointwise.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := L1Pointwise.ext (SubNegMonoid.zsmul_neg' n a.val)
  add_assoc a b c := L1Pointwise.ext (add_assoc a.val b.val c.val)
  zero_add a := L1Pointwise.ext (zero_add a.val)
  add_zero a := L1Pointwise.ext (add_zero a.val)
  add_comm a b := L1Pointwise.ext (add_comm a.val b.val)
  neg_add_cancel a := L1Pointwise.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := L1Pointwise.ext (sub_eq_add_neg a.val b.val)
  mul := mul
  mul_assoc a b c := L1Pointwise.ext (lp.ext (funext fun n => mul_assoc (a.val n) (b.val n) (c.val n)))
  zero_mul a := L1Pointwise.ext (lp.ext (funext fun n => zero_mul (a.val n)))
  mul_zero a := L1Pointwise.ext (lp.ext (funext fun n => mul_zero (a.val n)))
  left_distrib a b c := L1Pointwise.ext (lp.ext (funext fun n => left_distrib (a.val n) (b.val n) (c.val n)))
  right_distrib a b c := L1Pointwise.ext (lp.ext (funext fun n => right_distrib (a.val n) (b.val n) (c.val n)))
  mul_comm a b := L1Pointwise.ext (lp.ext (funext fun n => mul_comm (a.val n) (b.val n)))
  norm a := ‖a.val‖
  dist a b := dist a.val b.val
  dist_self a := dist_self a.val
  dist_comm a b := dist_comm a.val b.val
  dist_triangle a b c := dist_triangle a.val b.val c.val
  eq_of_dist_eq_zero h := L1Pointwise.ext (eq_of_dist_eq_zero h)
  dist_eq a b := by
    change dist a.val b.val = ‖-a.val + b.val‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  norm_mul_le a b := by
    change ‖(mul a b).val‖ ≤ ‖a.val‖ * ‖b.val‖
    rw [lp1_norm_eq_tsum, lp1_norm_eq_tsum, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun n => ?_) (lp1_summable_norm (mul a b).val)
      ((lp1_summable_norm a.val).mul_right ‖b.val‖)
    change ‖a.val n * b.val n‖ ≤ ‖a.val n‖ * ‖b.val‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) b.val n) (norm_nonneg _)

instance : SMul ℂ L1Pointwise := ⟨fun c a => ⟨c • a.val⟩⟩

@[simp] lemma zero_val : (0 : L1Pointwise).val = 0 := rfl
@[simp] lemma add_val (a b : L1Pointwise) : (a + b).val = a.val + b.val := rfl
@[simp] lemma neg_val (a : L1Pointwise) : (-a).val = -a.val := rfl
@[simp] lemma sub_val (a b : L1Pointwise) : (a - b).val = a.val - b.val := rfl
@[simp] lemma smul_val (c : ℂ) (a : L1Pointwise) : (c • a).val = c • a.val := rfl
@[simp] lemma mul_val_apply (a b : L1Pointwise) (n : ℕ) :
    (a * b).val n = a.val n * b.val n := rfl

lemma norm_eq_tsum (a : L1Pointwise) : ‖a‖ = ∑' n : ℕ, ‖a.val n‖ :=
  lp1_norm_eq_tsum a.val

lemma summable_norm (a : L1Pointwise) : Summable (fun n : ℕ => ‖a.val n‖) :=
  lp1_summable_norm a.val

lemma norm_apply_le (a : L1Pointwise) (n : ℕ) : ‖a.val n‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm (by simp) a.val n

instance : NormedSpace ℂ L1Pointwise where
  one_smul a := L1Pointwise.ext (one_smul ℂ a.val)
  mul_smul c d a := L1Pointwise.ext (mul_smul c d a.val)
  smul_zero c := L1Pointwise.ext (smul_zero c)
  smul_add c a b := L1Pointwise.ext (smul_add c a.val b.val)
  add_smul c d a := L1Pointwise.ext (add_smul c d a.val)
  zero_smul a := L1Pointwise.ext (zero_smul ℂ a.val)
  norm_smul_le c a := norm_smul_le c a.val

instance : CompleteSpace L1Pointwise :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hval : CauchySeq (fun n => (u n).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      exact hu
    rcases cauchySeq_tendsto_of_complete hval with ⟨y, hy⟩
    refine ⟨⟨y⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hy ⊢
    exact hy

instance : IsScalarTower ℂ L1Pointwise L1Pointwise where
  smul_assoc c a b := by ext n; exact mul_assoc c (a.val n) (b.val n)

instance : SMulCommClass ℂ L1Pointwise L1Pointwise where
  smul_comm c a b := by ext n; exact (mul_left_comm (a.val n) c (b.val n)).symm

/-- Standard coordinate basis idempotent `e_k ∈ ℓ¹(ℕ, ℂ)`. -/
def basis (k : ℕ) : L1Pointwise := ⟨lp.single 1 k (1 : ℂ)⟩

@[simp] lemma basis_val_apply (k n : ℕ) :
    (basis k).val n = if n = k then 1 else 0 := by
  change (lp.single (E := fun _ : ℕ => ℂ) 1 k (1 : ℂ)) n = _
  rw [lp.coeFn_single]
  by_cases h : n = k
  · subst h; simp [Pi.single_eq_same]
  · simp [h]

lemma basis_norm (k : ℕ) : ‖basis k‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ => ℂ) 1 k (1 : ℂ)‖ = 1
  simp

lemma mul_basis (a : L1Pointwise) (k : ℕ) : a * basis k = (a.val k) • basis k := by
  ext n
  by_cases h : n = k
  · subst h; simp
  · simp [h]

lemma basis_mul (k : ℕ) (a : L1Pointwise) : basis k * a = (a.val k) • basis k := by
  rw [mul_comm, mul_basis]

/-- The `N`-th central approximate diagonal `u_N = ∑_{k < N} e_k ⊗ e_k` in `ℓ¹ ⊗̂_γ ℓ¹`. -/
def diagRep (N : ℕ) : ProjTensorRep L1Pointwise where
  a := fun k => if k < N then basis k else 0
  b := fun k => if k < N then basis k else 0
  summable := by
    refine summable_of_ne_finset_zero (s := Finset.range N) ?_
    intro k hk
    have hge : ¬ k < N := by simpa [Finset.mem_range] using hk
    simp [hge]

lemma diagRep_piMap (N : ℕ) : (diagRep N).piMap = ∑ k ∈ Finset.range N, basis k := by
  unfold ProjTensorRep.piMap
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro k hk
    have hlt : k < N := Finset.mem_range.mp hk
    simp only [diagRep, hlt, ↓reduceIte]
    ext n
    by_cases h : n = k <;> simp [h]
  · intro k hk
    have hge : ¬ k < N := by simpa [Finset.mem_range] using hk
    simp [diagRep, hge]

lemma diagRep_piMap_mul_val (N : ℕ) (a : L1Pointwise) (n : ℕ) :
    ((diagRep N).piMap * a).val n = if n < N then a.val n else 0 := by
  rw [diagRep_piMap, Finset.sum_mul]
  have hsum : ∀ (s : Finset ℕ), (∑ k ∈ s, basis k * a).val n =
      ∑ k ∈ s, (basis k * a).val n := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_val, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  · rw [Finset.sum_eq_zero]
    · simp [hn]
    · intro k hk
      have hkn : n ≠ k := fun h => hn (h ▸ Finset.mem_range.mp hk)
      simp [hkn]

lemma diagRep_piMap_mul_norm_le (N : ℕ) (a : L1Pointwise) :
    ‖(diagRep N).piMap * a‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum, norm_eq_tsum]
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm _) (summable_norm _)
  rw [diagRep_piMap_mul_val]
  split_ifs
  · exact le_rfl
  · simp [norm_nonneg]

lemma diagRep_piMap_mul_tendsto (a : L1Pointwise) :
    Tendsto (fun N => (diagRep N).piMap * a) atTop (nhds a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htsum : HasSum (fun n : ℕ => ‖a.val n‖) (∑' n, ‖a.val n‖) := (summable_norm a).hasSum
  have hpart := htsum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hpart
  rcases hpart ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hdiff : ‖(diagRep N).piMap * a - a‖ =
      (∑' n, ‖a.val n‖) - ∑ n ∈ Finset.range N, ‖a.val n‖ := by
    have hnorm : ‖(diagRep N).piMap * a - a‖ =
        ∑' n, if n < N then (0 : ℝ) else ‖a.val n‖ := by
      rw [norm_eq_tsum]
      congr 1; ext n
      rw [sub_val, lp.coeFn_sub, Pi.sub_apply, diagRep_piMap_mul_val]
      split_ifs <;> simp
    rw [hnorm]
    have hsplit : (∑' n, ‖a.val n‖) =
        (∑ n ∈ Finset.range N, ‖a.val n‖) + ∑' n, if n < N then (0 : ℝ) else ‖a.val n‖ := by
      have h1 : Summable (fun n : ℕ => if n < N then ‖a.val n‖ else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) (fun n hn => by
          have : ¬ n < N := by simpa [Finset.mem_range] using hn
          simp [this])
      have h2 : Summable (fun n : ℕ => if n < N then (0 : ℝ) else ‖a.val n‖) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) (summable_norm a)
      have hsum1 : (∑' n, if n < N then ‖a.val n‖ else 0) = ∑ n ∈ Finset.range N, ‖a.val n‖ := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · apply Finset.sum_congr rfl; intro n hn; simp [Finset.mem_range.mp hn]
        · intro n hn
          have hge : ¬ n < N := by simpa [Finset.mem_range] using hn
          simp [hge]
      rw [← hsum1, ← h1.tsum_add h2]
      congr 1; ext n; split_ifs <;> simp
    linarith
  rw [hdiff]
  have hdist := hN₀ N hN
  rw [Real.dist_eq, abs_sub_comm] at hdist
  have hle : ∑ n ∈ Finset.range N, ‖a.val n‖ ≤ ∑' n, ‖a.val n‖ :=
    Summable.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _) (summable_norm a)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
  exact hdist

/-- **Theorem (Pseudo-Contractibility of `ℓ¹(ℕ, ℂ)`)**:
`L1Pointwise` is sequentially boundedly pseudo-contractible (central approximate diagonal
`u_N = ∑_{k < N} e_k ⊗ e_k` with multiplier bound `K = 1`). -/
theorem l1Pointwise_seq_bounded_pseudo_contractible :
    SequentiallyBoundedlyPseudoContractible L1Pointwise := by
  refine ⟨diagRep, ⟨?_, ?_⟩, ⟨1, zero_le_one, ?_⟩⟩
  · intro N a E _ _ _ Φ
    congr 1; ext k
    by_cases hk : k < N
    · simp only [ProjTensorRep.lmul, ProjTensorRep.rmul, diagRep, hk, ↓reduceIte,
        mul_basis, basis_mul, map_smul, smul_apply]
    · simp [ProjTensorRep.lmul, ProjTensorRep.rmul, diagRep, hk]
  · intro a
    refine ⟨diagRep_piMap_mul_tendsto a, ?_⟩
    simpa only [mul_comm] using diagRep_piMap_mul_tendsto a
  · intro N a
    have hcent : ProjEquiv (ProjTensorRep.lmul a (diagRep N))
        (ProjTensorRep.rmul (diagRep N) a) := by
      intro E _ _ _ Φ
      congr 1; ext k
      by_cases hk : k < N
      · simp only [ProjTensorRep.lmul, ProjTensorRep.rmul, diagRep, hk, ↓reduceIte,
          mul_basis, basis_mul, map_smul, smul_apply]
      · simp [ProjTensorRep.lmul, ProjTensorRep.rmul, diagRep, hk]
    refine ⟨?_, ?_, ?_⟩
    · rw [projNorm_sub_eq_zero_of_equiv hcent]; positivity
    · simpa only [one_mul] using diagRep_piMap_mul_norm_le N a
    · rw [mul_comm, one_mul]; exact diagRep_piMap_mul_norm_le N a

theorem l1Pointwise_all_pseudo_classes :
    SequentiallyBoundedlyPseudoContractible L1Pointwise ∧
    SequentiallyPseudoContractible L1Pointwise ∧
    BoundedlyPseudoContractible L1Pointwise ∧
    PseudoContractible L1Pointwise ∧
    SequentiallyPseudoAmenable L1Pointwise ∧
    BoundedlyPseudoAmenable L1Pointwise ∧
    PseudoAmenable L1Pointwise := by
  rcases l1Pointwise_seq_bounded_pseudo_contractible with ⟨u, hcent, hbdd⟩
  exact ⟨⟨u, hcent, hbdd⟩,
    ⟨u, hcent⟩,
    ⟨ℕ, inferInstance, inferInstance, inferInstance, u, hcent, hbdd⟩,
    ⟨ℕ, inferInstance, inferInstance, inferInstance, u, hcent⟩,
    ⟨u, hcent.toApproxDiag⟩,
    ⟨ℕ, inferInstance, inferInstance, inferInstance, u, hcent.toApproxDiag, hbdd⟩,
    ⟨ℕ, inferInstance, inferInstance, inferInstance, u, hcent.toApproxDiag⟩⟩

end L1Pointwise

end L1PointwiseAlgebra

/-! ## Section 3: The Hilbert-Space Oblique-Projection Banach Algebra `BAlg ⊂ B(ℓ²(ℕ, ℂ))` -/

section ObliqueProjectionAlgebra

/-- The ambient separable Hilbert space `H = ℓ²(ℕ, ℂ)`. -/
abbrev H := lp (fun _ : ℕ => ℂ) 2

/-- Standard orthonormal basis vector `e_k ∈ ℓ²(ℕ, ℂ)`. -/
def e (k : ℕ) : H := lp.single 2 k (1 : ℂ)

lemma inner_e_left (k : ℕ) (x : H) : ⟪e k, x⟫ = x k := by
  unfold e
  rw [lp.inner_single_left]
  simp

lemma inner_e_e (i j : ℕ) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  rw [inner_e_left]
  unfold e
  rw [lp.coeFn_single]
  by_cases h : i = j
  · subst h; simp [Pi.single_eq_same]
  · simp [h]

lemma norm_e (k : ℕ) : ‖e k‖ = 1 := by
  simp [e]

lemma norm_e_add_e {i j : ℕ} (hij : i ≠ j) : ‖e i + e j‖ = Real.sqrt 2 := by
  have horth : ⟪e i, e j⟫ = 0 := by simp [inner_e_e, hij]
  have hsq : ‖e i + e j‖ ^ 2 = 2 := by
    have h := @norm_add_sq ℂ H _ _ _ (e i) (e j)
    rw [horth, norm_e, norm_e] at h
    norm_num at h
    linarith
  have hnn : 0 ≤ ‖e i + e j‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, hsq]

/-- The rank-one oblique projection `q_n(x) = ⟪e_1 + e_{n+2}, x⟫ • (e_0 + e_{n+2})`. -/
def q (n : ℕ) : H →L[ℂ] H :=
  (innerSL ℂ (e 1 + e (n + 2))).smulRight (e 0 + e (n + 2))

/-- The rank-one annihilator operator `b(x) = ⟪e_1, x⟫ • e_0`. -/
def bOp : H →L[ℂ] H :=
  (innerSL ℂ (e 1)).smulRight (e 0)

lemma q_apply (n : ℕ) (x : H) :
    q n x = (x 1 + x (n + 2)) • (e 0 + e (n + 2)) := by
  simp only [q, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
    inner_e_left]

lemma bOp_apply (x : H) : bOp x = (x 1) • e 0 := by
  simp only [bOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_e_left]

lemma e_apply (k j : ℕ) : (e k) j = if j = k then 1 else 0 := by
  unfold e
  rw [lp.coeFn_single]
  by_cases h : j = k
  · subst h; simp [Pi.single_eq_same]
  · simp [h]

/-- Exact pairwise orthogonal idempotency: `q n * q m = if n = m then q n else 0`. -/
theorem q_mul (n m : ℕ) : q n * q m = if n = m then q n else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change q n (q m x) = (if n = m then q n else 0) x
  rw [q_apply, q_apply]
  have h1 : ((x 1 + x (m + 2)) • (e 0 + e (m + 2))) 1 = 0 := by
    rw [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, e_apply, e_apply]
    simp
  have h2 : ((x 1 + x (m + 2)) • (e 0 + e (m + 2))) (n + 2) =
      if n = m then x 1 + x (m + 2) else 0 := by
    rw [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e_apply, e_apply]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm]
  rw [h1, zero_add, h2]
  by_cases hnm : n = m
  · subst hnm; simp [q_apply]
  · simp [hnm]

/-- Exact operator norm: `‖q n‖ = 2` for every `n : ℕ`. -/
theorem q_norm (n : ℕ) : ‖q n‖ = 2 := by
  unfold q
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  rw [norm_e_add_e (by omega), norm_e_add_e (by omega)]
  exact Real.mul_self_sqrt (by norm_num)

/-- Exact operator norm: `‖bOp‖ = 1`. -/
theorem bOp_norm : ‖bOp‖ = 1 := by
  unfold bOp
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_e, norm_e, mul_one]

theorem bOp_ne_zero : bOp ≠ 0 := by
  intro h; have := congrArg norm h; rw [bOp_norm, norm_zero] at this; norm_num at this

theorem bOp_mul_q (n : ℕ) : bOp * q n = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change bOp (q n x) = 0
  rw [q_apply, bOp_apply]
  have h1 : ((x 1 + x (n + 2)) • (e 0 + e (n + 2))) 1 = 0 := by
    rw [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, e_apply, e_apply]
    simp
  rw [h1, zero_smul]

theorem q_mul_bOp (n : ℕ) : q n * bOp = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change q n (bOp x) = 0
  rw [bOp_apply, q_apply]
  have h1 : ((x 1) • e 0) 1 = 0 := by simp [lp.coeFn_smul, e_apply]
  have h2 : ((x 1) • e 0) (n + 2) = 0 := by
    simp [lp.coeFn_smul, e_apply]
  rw [h1, h2, add_zero, zero_smul]

theorem bOp_mul_bOp : bOp * bOp = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change bOp (bOp x) = 0
  rw [bOp_apply, bOp_apply]
  have h1 : ((x 1) • e 0) 1 = 0 := by simp [lp.coeFn_smul, e_apply]
  rw [h1, zero_smul]

/-- The Cesàro average `a^(N) = (1/N) ∑_{n < N} q_n ∈ span{q_n}`. -/
def avgOp (N : ℕ) : H →L[ℂ] H :=
  ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, q n

/-- The normalized tail vector `v_N = (1/N) ∑_{n < N} e_{n+2} ∈ H`. -/
def avgVec (N : ℕ) : H :=
  ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, e (n + 2)

lemma norm_sum_e_range (N : ℕ) : ‖∑ n ∈ Finset.range N, e (n + 2)‖ = Real.sqrt N := by
  have hsq : ‖∑ n ∈ Finset.range N, e (n + 2)‖ ^ 2 = (N : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have horth : ⟪∑ n ∈ Finset.range N, e (n + 2), e (N + 2)⟫ = 0 := by
        rw [sum_inner]
        apply Finset.sum_eq_zero
        intro n hn
        have hlt : n < N := Finset.mem_range.mp hn
        simp [inner_e_e, Nat.ne_of_lt hlt]
      have h := @norm_add_sq ℂ H _ _ _ (∑ n ∈ Finset.range N, e (n + 2)) (e (N + 2))
      rw [horth, ih, norm_e] at h
      push_cast
      simp only [map_zero, mul_zero, add_zero, one_pow] at h
      linarith
  have hnn : 0 ≤ ‖∑ n ∈ Finset.range N, e (n + 2)‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, hsq]

lemma norm_avgVec (N : ℕ) (hN : 0 < N) : ‖avgVec N‖ = 1 / Real.sqrt N := by
  unfold avgVec
  rw [norm_smul, norm_inv, Complex.norm_natCast, norm_sum_e_range]
  have hpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
  field_simp [hpos.ne', (Nat.cast_ne_zero.mpr hN.ne')]
  linarith [hsq]

lemma clm_sum_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → H →L[ℂ] H) (x : H) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Diagonal tail projection `P_N(x) = ∑_{n < N} x_{n+2} • e_{n+2}`. -/
def diagProj (N : ℕ) : H →L[ℂ] H :=
  ∑ n ∈ Finset.range N, (innerSL ℂ (e (n + 2))).smulRight (e (n + 2))

lemma norm_diagProj_le_one (N : ℕ) : ‖diagProj N‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have hsq_lhs : ‖diagProj N x‖ ^ 2 = ∑ n ∈ Finset.range N, ‖x (n + 2)‖ ^ 2 := by
    have happly : diagProj N x = ∑ n ∈ Finset.range N, (x (n + 2)) • e (n + 2) := by
      unfold diagProj
      rw [clm_sum_apply]
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_e_left]
    rw [happly]
    clear happly
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have horth : ⟪∑ n ∈ Finset.range N, (x (n + 2)) • e (n + 2),
          (x (N + 2)) • e (N + 2)⟫ = 0 := by
        rw [sum_inner]
        apply Finset.sum_eq_zero
        intro n hn
        have hlt : n < N := Finset.mem_range.mp hn
        rw [inner_smul_left, inner_smul_right, inner_e_e]
        simp [Nat.ne_of_lt hlt]
      have h := @norm_add_sq ℂ H _ _ _
        (∑ n ∈ Finset.range N, (x (n + 2)) • e (n + 2)) ((x (N + 2)) • e (N + 2))
      rw [horth, ih, norm_smul, norm_e, mul_one] at h
      simp only [map_zero, mul_zero, add_zero] at h
      linarith
  have hle_sq : ‖diagProj N x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hsq_lhs]
    let s : Finset ℕ := (Finset.range N).image (· + 2)
    have hsum_eq : ∑ n ∈ Finset.range N, ‖x (n + 2)‖ ^ 2 = ∑ k ∈ s, ‖x k‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    rw [hsum_eq]
    have h := lp.sum_rpow_le_norm_rpow (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x s
    simpa [Real.rpow_two] using h
  nlinarith [norm_nonneg (diagProj N x), norm_nonneg x]

/-- Exact 3-term decomposition of `avgOp N - bOp`. -/
lemma avgOp_sub_bOp_eq (N : ℕ) (hN : 0 < N) :
    avgOp N - bOp =
      (innerSL ℂ (avgVec N)).smulRight (e 0) +
      (innerSL ℂ (e 1)).smulRight (avgVec N) +
      ((N : ℂ)⁻¹) • diagProj N := by
  apply ContinuousLinearMap.ext
  intro x
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [avgOp, avgVec, diagProj, sub_apply, add_apply,
    smul_apply, clm_sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, bOp_apply, q_apply, inner_e_left]
  have hinner_avg : ⟪((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, e (n + 2), x⟫ =
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, x (n + 2) := by
    rw [inner_smul_left, sum_inner]
    simp [inner_e_left]
  rw [hinner_avg]
  have hsum_split :
      (∑ n ∈ Finset.range N, (x 1 + x (n + 2)) • (e 0 + e (n + 2))) =
        ((N : ℂ) * x 1) • e 0 +
        (∑ n ∈ Finset.range N, x (n + 2)) • e 0 +
        (x 1) • (∑ n ∈ Finset.range N, e (n + 2)) +
        ∑ n ∈ Finset.range N, (x (n + 2)) • e (n + 2) := by
    have h1 : ∀ n, (x 1 + x (n + 2)) • (e 0 + e (n + 2)) =
        (x 1) • e 0 + (x (n + 2)) • e 0 + (x 1) • e (n + 2) + (x (n + 2)) • e (n + 2) := by
      intro n; rw [add_smul, smul_add, smul_add]; abel
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [← Finset.sum_smul, ← Finset.smul_sum]
  rw [hsum_split, smul_add, smul_add, smul_add]
  have hterm1 : ((N : ℂ)⁻¹) • (((N : ℂ) * x 1) • e 0) = (x 1) • e 0 := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  have hterm2 : ((N : ℂ)⁻¹) • ((∑ n ∈ Finset.range N, x (n + 2)) • e 0) =
      (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, x (n + 2)) • e 0 := smul_smul _ _ _
  have hterm3 : ((N : ℂ)⁻¹) • ((x 1) • ∑ n ∈ Finset.range N, e (n + 2)) =
      (x 1) • (((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, e (n + 2)) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hterm1, hterm2, hterm3]
  abel

/-- Explicit operator-norm convergence rate `‖a^(N) - b‖ ≤ 3 / √N` for all `N ≥ 1`. -/
theorem avgOp_sub_bOp_norm_le (N : ℕ) (hN : 0 < N) :
    ‖avgOp N - bOp‖ ≤ 3 / Real.sqrt N := by
  rw [avgOp_sub_bOp_eq N hN]
  have h1 : ‖(innerSL ℂ (avgVec N)).smulRight (e 0)‖ = 1 / Real.sqrt N := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_avgVec N hN,
      norm_e, mul_one]
  have h2 : ‖(innerSL ℂ (e 1)).smulRight (avgVec N)‖ = 1 / Real.sqrt N := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_e, norm_avgVec N hN,
      one_mul]
  have h3 : ‖((N : ℂ)⁻¹) • diagProj N‖ ≤ 1 / Real.sqrt N := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsqrt_le : Real.sqrt N ≤ (N : ℝ) := by
      have hsq : (Real.sqrt N) ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg N]
    have hpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by positivity)
    calc (N : ℝ)⁻¹ * ‖diagProj N‖
        ≤ (N : ℝ)⁻¹ * 1 := by gcongr; exact norm_diagProj_le_one N
      _ = 1 / (N : ℝ) := by rw [mul_one, one_div]
      _ ≤ 1 / Real.sqrt N := by gcongr
  calc ‖(innerSL ℂ (avgVec N)).smulRight (e 0) +
          (innerSL ℂ (e 1)).smulRight (avgVec N) +
          ((N : ℂ)⁻¹) • diagProj N‖
      ≤ ‖(innerSL ℂ (avgVec N)).smulRight (e 0) +
          (innerSL ℂ (e 1)).smulRight (avgVec N)‖ +
        ‖((N : ℂ)⁻¹) • diagProj N‖ := norm_add_le _ _
    _ ≤ ‖(innerSL ℂ (avgVec N)).smulRight (e 0)‖ +
        ‖(innerSL ℂ (e 1)).smulRight (avgVec N)‖ +
        ‖((N : ℂ)⁻¹) • diagProj N‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 1 / Real.sqrt N + 1 / Real.sqrt N + 1 / Real.sqrt N := by linarith
    _ = 3 / Real.sqrt N := by ring

theorem avgOp_tendsto_bOp : Tendsto avgOp atTop (nhds bOp) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((3 / ε) ^ 2)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hN)
  have hNgt : (3 / ε) ^ 2 < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hN)
  have hsqrt : 3 / ε < Real.sqrt N := by
    have hpos3 : 0 < 3 / ε := by positivity
    rw [← Real.sqrt_sq hpos3.le]
    exact Real.sqrt_lt_sqrt (by positivity) hNgt
  rw [dist_eq_norm]
  calc ‖avgOp N - bOp‖
      ≤ 3 / Real.sqrt N := avgOp_sub_bOp_norm_le N hNpos
    _ < ε := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos))]
        have := (div_lt_iff₀ hε).mp hsqrt
        linarith

/-- The finite linear span `B_0 = span_ℂ {q_n : n ∈ ℕ} ⊂ B(H)`. -/
def BSpan : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ (Set.range q)

instance : IsScalarTower ℂ (H →L[ℂ] H) (H →L[ℂ] H) :=
  ⟨fun c f g => by
    apply ContinuousLinearMap.ext; intro x
    change (c • f) (g x) = c • (f (g x))
    rfl⟩

instance : SMulCommClass ℂ (H →L[ℂ] H) (H →L[ℂ] H) :=
  ⟨fun c f g => by
    apply ContinuousLinearMap.ext; intro x
    change c • (f (g x)) = f ((c • g) x)
    exact (map_smul f c (g x)).symm⟩

lemma BSpan_mul_mem {x y : H →L[ℂ] H} (hx : x ∈ BSpan) (hy : y ∈ BSpan) :
    x * y ∈ BSpan := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨n, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨m, rfl⟩
      rw [q_mul]
      split_ifs
      · exact Submodule.subset_span ⟨n, rfl⟩
      · exact BSpan.zero_mem
    | zero => rw [mul_zero]; exact BSpan.zero_mem
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact BSpan.add_mem ih₁ ih₂
    | smul c v _ ih => rw [mul_smul_comm]; exact BSpan.smul_mem c ih
  | zero => rw [zero_mul]; exact BSpan.zero_mem
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact BSpan.add_mem ih₁ ih₂
  | smul c u _ ih => rw [smul_mul_assoc]; exact BSpan.smul_mem c ih

lemma BSpan_mul_comm {x y : H →L[ℂ] H} (hx : x ∈ BSpan) (hy : y ∈ BSpan) :
    x * y = y * x := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨n, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨m, rfl⟩
      rw [q_mul, q_mul]
      by_cases h : n = m
      · subst h; simp
      · simp [h, Ne.symm h]
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
    | smul c v _ ih => rw [mul_smul_comm, smul_mul_assoc, ih]
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
  | smul c u _ ih => rw [smul_mul_assoc, mul_smul_comm, ih]

/-- The closed Banach subalgebra `B = closure (span_ℂ {q_n}) ⊂ B(H)`. -/
def BSubmodule : Submodule ℂ (H →L[ℂ] H) :=
  BSpan.topologicalClosure

lemma BSubmodule_isClosed : IsClosed (BSubmodule : Set (H →L[ℂ] H)) :=
  BSpan.isClosed_topologicalClosure

lemma BSubmodule_mul_mem {x y : H →L[ℂ] H} (hx : x ∈ BSubmodule) (hy : y ∈ BSubmodule) :
    x * y ∈ BSubmodule := by
  have hx' : x ∈ closure (BSpan : Set (H →L[ℂ] H)) := hx
  have hy' : y ∈ closure (BSpan : Set (H →L[ℂ] H)) := hy
  have hpair : (x, y) ∈ closure ((BSpan : Set (H →L[ℂ] H)) ×ˢ (BSpan : Set (H →L[ℂ] H))) := by
    rw [closure_prod_eq]; exact ⟨hx', hy'⟩
  have himg : x * y ∈ closure ((fun p : (H →L[ℂ] H) × (H →L[ℂ] H) => p.1 * p.2) ''
      ((BSpan : Set (H →L[ℂ] H)) ×ˢ (BSpan : Set (H →L[ℂ] H)))) :=
    image_closure_subset_closure_image continuous_mul ⟨(x, y), hpair, rfl⟩
  refine closure_minimal ?_ BSubmodule_isClosed himg
  rintro z ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact Submodule.le_topologicalClosure _ (BSpan_mul_mem hu hv)

lemma BSubmodule_mul_comm {x y : H →L[ℂ] H} (hx : x ∈ BSubmodule) (hy : y ∈ BSubmodule) :
    x * y = y * x := by
  have hclosed : IsClosed { p : (H →L[ℂ] H) × (H →L[ℂ] H) | p.1 * p.2 = p.2 * p.1 } :=
    isClosed_eq continuous_mul (continuous_snd.mul continuous_fst)
  have hpair : (x, y) ∈ closure ((BSpan : Set (H →L[ℂ] H)) ×ˢ (BSpan : Set (H →L[ℂ] H))) := by
    rw [closure_prod_eq]; exact ⟨hx, hy⟩
  refine closure_minimal ?_ hclosed hpair
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  exact BSpan_mul_comm hu hv

/-- Carrier type of the target Banach algebra `B = closure (span_ℂ {q_n}) ⊂ B(H)`. -/
@[ext]
structure BAlg where
  val : H →L[ℂ] H
  mem : val ∈ BSubmodule

instance : NonUnitalNormedCommRing BAlg where
  zero := ⟨0, BSubmodule.zero_mem⟩
  add x y := ⟨x.val + y.val, BSubmodule.add_mem x.mem y.mem⟩
  neg x := ⟨-x.val, BSubmodule.neg_mem x.mem⟩
  sub x y := ⟨x.val - y.val, BSubmodule.sub_mem x.mem y.mem⟩
  nsmul n x := ⟨n • x.val, by
    have h : (n • x.val) = (n : ℂ) • x.val := (Nat.cast_smul_eq_nsmul ℂ n x.val).symm
    rw [h]; exact BSubmodule.smul_mem (n : ℂ) x.mem⟩
  nsmul_zero x := BAlg.ext (zero_nsmul x.val)
  nsmul_succ n x := BAlg.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val, by
    have h : (n • x.val) = (n : ℂ) • x.val := (Int.cast_smul_eq_zsmul ℂ n x.val).symm
    rw [h]; exact BSubmodule.smul_mem (n : ℂ) x.mem⟩
  zsmul_zero' x := BAlg.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := BAlg.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := BAlg.ext (SubNegMonoid.zsmul_neg' n x.val)
  add_assoc x y z := BAlg.ext (add_assoc x.val y.val z.val)
  zero_add x := BAlg.ext (zero_add x.val)
  add_zero x := BAlg.ext (add_zero x.val)
  add_comm x y := BAlg.ext (add_comm x.val y.val)
  neg_add_cancel x := BAlg.ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := BAlg.ext (sub_eq_add_neg x.val y.val)
  mul x y := ⟨x.val * y.val, BSubmodule_mul_mem x.mem y.mem⟩
  mul_assoc x y z := BAlg.ext (mul_assoc x.val y.val z.val)
  zero_mul x := BAlg.ext (zero_mul x.val)
  mul_zero x := BAlg.ext (mul_zero x.val)
  left_distrib x y z := BAlg.ext (left_distrib x.val y.val z.val)
  right_distrib x y z := BAlg.ext (right_distrib x.val y.val z.val)
  mul_comm x y := BAlg.ext (BSubmodule_mul_comm x.mem y.mem)
  norm x := ‖x.val‖
  dist x y := dist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := BAlg.ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.val y.val = ‖-x.val + y.val‖
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
  norm_mul_le x y := ContinuousLinearMap.opNorm_comp_le x.val y.val

instance : SMul ℂ BAlg := ⟨fun c x => ⟨c • x.val, BSubmodule.smul_mem c x.mem⟩⟩

@[simp] lemma BAlg.mul_val (x y : BAlg) : (x * y).val = x.val * y.val := rfl
@[simp] lemma BAlg.add_val (x y : BAlg) : (x + y).val = x.val + y.val := rfl
@[simp] lemma BAlg.zero_val : (0 : BAlg).val = 0 := rfl
@[simp] lemma BAlg.smul_val (c : ℂ) (x : BAlg) : (c • x).val = c • x.val := rfl

instance : NormedSpace ℂ BAlg where
  one_smul x := BAlg.ext (one_smul ℂ x.val)
  mul_smul c d x := BAlg.ext (mul_smul c d x.val)
  smul_zero c := BAlg.ext (by
    apply ContinuousLinearMap.ext; intro x
    change c • ((0 : H →L[ℂ] H) x) = (0 : H →L[ℂ] H) x
    simp)
  smul_add c x y := BAlg.ext (smul_add c x.val y.val)
  add_smul c d x := BAlg.ext (add_smul c d x.val)
  zero_smul x := BAlg.ext (zero_smul ℂ x.val)
  norm_smul_le c x := norm_smul_le c x.val

instance : IsScalarTower ℂ BAlg BAlg where
  smul_assoc c x y := BAlg.ext (smul_mul_assoc c x.val y.val)

instance : SMulCommClass ℂ BAlg BAlg where
  smul_comm c x y := BAlg.ext (mul_smul_comm c x.val y.val).symm

instance : CompleteSpace BAlg :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hval : CauchySeq (fun n => (u n).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      exact hu
    rcases cauchySeq_tendsto_of_complete hval with ⟨y, hy⟩
    have hymem : y ∈ BSubmodule :=
      BSubmodule_isClosed.mem_of_tendsto hy (Eventually.of_forall fun n => (u n).mem)
    refine ⟨⟨y, hymem⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hy ⊢
    exact hy

lemma q_mem_BSubmodule (n : ℕ) : q n ∈ BSubmodule :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

lemma avgOp_mem_BSubmodule (N : ℕ) : avgOp N ∈ BSubmodule := by
  apply BSubmodule.smul_mem
  apply BSubmodule.sum_mem
  intro n _
  exact q_mem_BSubmodule n

/-- **Key Membership Lemma**: The rank-one annihilator `bOp` lies in `BAlg`. -/
lemma bOp_mem_BSubmodule : bOp ∈ BSubmodule :=
  BSubmodule_isClosed.mem_of_tendsto avgOp_tendsto_bOp (Eventually.of_forall avgOp_mem_BSubmodule)

/-- The nonzero annihilator element `b ∈ BAlg`. -/
def bElt : BAlg := ⟨bOp, bOp_mem_BSubmodule⟩

lemma bElt_ne_zero : bElt ≠ 0 := fun h => bOp_ne_zero (congrArg BAlg.val h)

lemma bOp_mul_BSpan {x : H →L[ℂ] H} (hx : x ∈ BSpan) : bOp * x = 0 := by
  induction hx using Submodule.span_induction with
  | mem u hu => rcases hu with ⟨n, rfl⟩; exact bOp_mul_q n
  | zero => exact mul_zero _
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [mul_add, ih₁, ih₂, add_zero]
  | smul c u _ ih => rw [mul_smul_comm, ih, smul_zero]

/-- **Key Annihilator Theorem**: `bElt` annihilates the entire Banach algebra `BAlg`. -/
theorem bElt_mul_eq_zero (x : BAlg) : bElt * x = 0 := by
  apply BAlg.ext
  change bOp * x.val = 0
  have hclosed : IsClosed { y : H →L[ℂ] H | bOp * y = 0 } :=
    isClosed_eq (continuous_const.mul continuous_id) continuous_const
  exact closure_minimal (fun y hy => bOp_mul_BSpan hy) hclosed x.mem

theorem mul_bElt_eq_zero (x : BAlg) : x * bElt = 0 := by
  rw [mul_comm, bElt_mul_eq_zero]

end ObliqueProjectionAlgebra

/-! ## Section 4: The Continuous Injective Dense-Range Homomorphism `T : ℓ¹(ℕ, ℂ) → BAlg` -/

section Homomorphism

/-- The underlying operator sum `T_0(c) = ∑' n, c_n • q_n ∈ B(H)`. -/
def homTOp (c : L1Pointwise) : H →L[ℂ] H :=
  ∑' n : ℕ, (c.val n) • q n

lemma homTOp_summable_norm (c : L1Pointwise) : Summable (fun n : ℕ => ‖(c.val n) • q n‖) := by
  have h : (fun n : ℕ => ‖(c.val n) • q n‖) = fun n => 2 * ‖c.val n‖ := by
    ext n; rw [norm_smul, q_norm, mul_comm]
  rw [h]
  exact (L1Pointwise.summable_norm c).mul_left 2

lemma homTOp_summable (c : L1Pointwise) : Summable (fun n : ℕ => (c.val n) • q n) :=
  (homTOp_summable_norm c).of_norm

lemma homTOp_norm_le (c : L1Pointwise) : ‖homTOp c‖ ≤ 2 * ‖c‖ := by
  calc ‖homTOp c‖
      ≤ ∑' n, ‖(c.val n) • q n‖ := norm_tsum_le_tsum_norm (homTOp_summable_norm c)
    _ = ∑' n, 2 * ‖c.val n‖ := by congr 1; ext n; rw [norm_smul, q_norm, mul_comm]
    _ = 2 * ∑' n, ‖c.val n‖ := tsum_mul_left
    _ = 2 * ‖c‖ := by rw [L1Pointwise.norm_eq_tsum]

lemma homTOp_mem_BSubmodule (c : L1Pointwise) : homTOp c ∈ BSubmodule := by
  have hpart := (homTOp_summable c).hasSum.tendsto_sum_nat
  refine BSubmodule_isClosed.mem_of_tendsto hpart (Eventually.of_forall fun N => ?_)
  apply BSubmodule.sum_mem
  intro n _
  exact BSubmodule.smul_mem _ (q_mem_BSubmodule n)

lemma homTOp_add (a c : L1Pointwise) : homTOp (a + c) = homTOp a + homTOp c := by
  unfold homTOp
  rw [← (homTOp_summable a).tsum_add (homTOp_summable c)]
  congr 1; funext n
  rw [L1Pointwise.add_val, lp.coeFn_add, Pi.add_apply]
  exact add_smul (a.val n : ℂ) (c.val n : ℂ) (q n)

lemma homTOp_smul (α : ℂ) (a : L1Pointwise) : homTOp (α • a) = α • homTOp a := by
  unfold homTOp
  rw [← (homTOp_summable a).tsum_const_smul α]
  congr 1; funext n
  rw [L1Pointwise.smul_val, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]

lemma homTOp_basis (k : ℕ) : homTOp (L1Pointwise.basis k) = q k := by
  unfold homTOp
  rw [tsum_eq_single k]
  · simp
  · intro n hnk
    have h0 : (L1Pointwise.basis k).val n = 0 := by simp [hnk]
    rw [h0]
    exact zero_smul ℂ (q n)

lemma homTOp_mul (a c : L1Pointwise) : homTOp (a * c) = homTOp a * homTOp c := by
  have hpart_a := (homTOp_summable a).hasSum.tendsto_sum_nat
  have hpart_c := (homTOp_summable c).hasSum.tendsto_sum_nat
  have hpart_ac := (homTOp_summable (a * c)).hasSum.tendsto_sum_nat
  have hmul_part : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (a.val n) • q n) * (∑ m ∈ Finset.range N, (c.val m) • q m) =
        ∑ n ∈ Finset.range N, ((a * c).val n) • q n := by
    intro N
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single n]
    · have ha_c : ((a.val n : ℂ) • q n) * ((c.val n : ℂ) • q n) = ((a.val n : ℂ) * (c.val n : ℂ)) • (q n * q n) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      change ((a.val n : ℂ) • q n) * ((c.val n : ℂ) • q n) = ((a * c).val n : ℂ) • q n
      rw [ha_c, q_mul, L1Pointwise.mul_val_apply]
      simp
    · intro m _ hmn
      have ha_c : ((a.val n : ℂ) • q n) * ((c.val m : ℂ) • q m) = ((a.val n : ℂ) * (c.val m : ℂ)) • (q n * q m) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      change ((a.val n : ℂ) • q n) * ((c.val m : ℂ) • q m) = 0
      rw [ha_c, q_mul]
      simp only [Ne.symm hmn, ↓reduceIte]
      apply ContinuousLinearMap.ext; intro x
      change ((a.val n : ℂ) * (c.val m : ℂ)) • ((0 : H →L[ℂ] H) x) = (0 : H →L[ℂ] H) x
      simp
    · intro h; exact absurd hn h
  have hprod_tendsto :
      Tendsto (fun N => (∑ n ∈ Finset.range N, (a.val n) • q n) *
          (∑ m ∈ Finset.range N, (c.val m) • q m))
        atTop (nhds (homTOp a * homTOp c)) := hpart_a.mul hpart_c
  simp_rw [hmul_part] at hprod_tendsto
  exact tendsto_nhds_unique hpart_ac hprod_tendsto

/-- The continuous `ℂ`-linear Banach algebra homomorphism `T : ℓ¹(ℕ, ℂ) →L[ℂ] BAlg`. -/
def homT : L1Pointwise →L[ℂ] BAlg :=
  LinearMap.mkContinuous
    { toFun := fun c => ⟨homTOp c, homTOp_mem_BSubmodule c⟩
      map_add' := fun a c => BAlg.ext (homTOp_add a c)
      map_smul' := fun α a => BAlg.ext (by change homTOp (α • a) = α • homTOp a; exact homTOp_smul α a) }
    2
    (fun c => homTOp_norm_le c)

lemma homT_val (c : L1Pointwise) : (homT c).val = homTOp c := rfl

/-- `homT` is multiplicative: `T(a * c) = T(a) * T(c)`. -/
theorem homT_mul (a c : L1Pointwise) : homT (a * c) = homT a * homT c :=
  BAlg.ext (homTOp_mul a c)

/-- `homT` has operator norm at most `2`. -/
theorem homT_norm_le : ‖homT‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- `homT` is injective: evaluating `T(c)(e_{k+2})` recovers `c_k`. -/
theorem homT_injective : Function.Injective homT := by
  intro a c hac
  have hop : homTOp a = homTOp c := congrArg BAlg.val hac
  ext k
  have heval : ∀ (u : L1Pointwise), homTOp u (e (k + 2)) = (u.val k) • (e 0 + e (k + 2)) := by
    intro u
    have hsum := (homTOp_summable u).hasSum
    have happly : HasSum (fun n => ((u.val n) • q n) (e (k + 2))) (homTOp u (e (k + 2))) :=
      hsum.map (ContinuousLinearMap.apply ℂ H (e (k + 2)))
        (ContinuousLinearMap.apply ℂ H (e (k + 2))).continuous
    have hsingle : HasSum (fun n => ((u.val n) • q n) (e (k + 2)))
        ((u.val k) • (e 0 + e (k + 2))) := by
      convert hasSum_ite_eq k ((u.val k) • (e 0 + e (k + 2))) using 1
      ext n
      simp only [smul_apply, q_apply, e_apply]
      by_cases hnk : n = k
      · subst hnk; simp
      · simp [hnk]
    exact happly.unique hsingle
  have h1 := heval a
  have h2 := heval c
  rw [hop] at h1
  have heq : (a.val k) • (e 0 + e (k + 2)) = (c.val k) • (e 0 + e (k + 2)) := h1.symm.trans h2
  have hinner := congrArg (fun v : H => ⟪e 0, v⟫) heq
  dsimp only at hinner
  rw [inner_smul_right, inner_smul_right, inner_add_right, inner_e_e, inner_e_e] at hinner
  simp at hinner
  exact hinner

/-- `homT` has dense range in `BAlg`. -/
theorem homT_denseRange : DenseRange homT := by
  rw [denseRange_iff_closure_range]
  ext x
  simp only [Set.mem_univ, iff_true]
  have hspan_sub : ∀ y : H →L[ℂ] H, y ∈ BSpan → ∃ c : L1Pointwise, homTOp c = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨n, rfl⟩
      exact ⟨L1Pointwise.basis n, homTOp_basis n⟩
    | zero =>
      refine ⟨0, ?_⟩
      unfold homTOp
      simp only [L1Pointwise.zero_val, lp.coeFn_zero, Pi.zero_apply]
      have hz : (fun n : ℕ => (0 : ℂ) • q n) = fun _ => 0 := by funext n; exact zero_smul ℂ (q n)
      rw [hz, tsum_zero]
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, rfl⟩; rcases ih₂ with ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, homTOp_add c₁ c₂⟩
    | smul α u _ ih =>
      rcases ih with ⟨c, rfl⟩
      exact ⟨α • c, homTOp_smul α c⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx' : x.val ∈ closure (BSpan : Set (H →L[ℂ] H)) := x.mem
  rw [Metric.mem_closure_iff] at hx'
  rcases hx' ε hε with ⟨y, hySpan, hxy⟩
  rcases hspan_sub y hySpan with ⟨c, hcy⟩
  refine ⟨homT c, ⟨c, rfl⟩, ?_⟩
  change dist x.val (homTOp c) < ε
  rwa [hcy]

end Homomorphism

/-! ## Section 5: Refutation of Yong Zhang's Question 8 on `BAlg` -/

section Refutation

/-- `BAlg` has NO left approximate identity for ANY directed net (in any universe). -/
theorem bAlg_no_left_approx_id {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (u : ι → BAlg) : ¬ IsLeftApproxId BAlg u := by
  intro hu
  have h := hu bElt
  have h0 : (fun i => u i * bElt) = fun _ => 0 := by funext i; exact mul_bElt_eq_zero (u i)
  rw [h0] at h
  exact bElt_ne_zero (tendsto_nhds_unique h tendsto_const_nhds)

/-- `BAlg` has NO right approximate identity for ANY directed net (in any universe). -/
theorem bAlg_no_right_approx_id {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (u : ι → BAlg) : ¬ IsRightApproxId BAlg u := by
  intro hu
  have h := hu bElt
  have h0 : (fun i => bElt * u i) = fun _ => 0 := by funext i; exact bElt_mul_eq_zero (u i)
  rw [h0] at h
  exact bElt_ne_zero (tendsto_nhds_unique h tendsto_const_nhds)

/-- `BAlg` admits NO approximate diagonal indexed by ANY directed net (in any universe). -/
theorem bAlg_no_approx_diag_any_net {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (u : ι → ProjTensorRep BAlg) : ¬ IsApproxDiag u := by
  intro hu
  exact bAlg_no_left_approx_id (fun i => (u i).piMap) (fun a => (hu a).2.1)

/-- `BAlg` fails ALL six pseudo-amenability and pseudo-contractibility classes. -/
theorem bAlg_not_pseudo_amenable : ¬ PseudoAmenable BAlg := by
  rintro ⟨ι, _, _, _, u, hu⟩
  exact bAlg_no_approx_diag_any_net u hu

theorem bAlg_not_all_pseudo_classes :
    ¬ PseudoAmenable BAlg ∧
    ¬ BoundedlyPseudoAmenable BAlg ∧
    ¬ SequentiallyPseudoAmenable BAlg ∧
    ¬ PseudoContractible BAlg ∧
    ¬ BoundedlyPseudoContractible BAlg ∧
    ¬ SequentiallyPseudoContractible BAlg := by
  refine ⟨bAlg_not_pseudo_amenable, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ι, _, _, _, u, hu, -⟩; exact bAlg_no_approx_diag_any_net u hu
  · rintro ⟨u, hu⟩; exact bAlg_no_approx_diag_any_net u hu
  · rintro ⟨ι, _, _, _, u, hu⟩; exact bAlg_no_approx_diag_any_net u hu.toApproxDiag
  · rintro ⟨ι, _, _, _, u, hu, -⟩; exact bAlg_no_approx_diag_any_net u hu.toApproxDiag
  · rintro ⟨u, hu⟩; exact bAlg_no_approx_diag_any_net u hu.toApproxDiag

/-- Left multiplication `BAlg`-bimodule with trivial right action: `a · x = a * x`, `x · a = 0`. -/
def leftZeroBimodule (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] : BanachBimodule A A where
  lmul :=
    LinearMap.mkContinuous₂
      { toFun := fun a =>
          { toFun := fun x => a * x
            map_add' := fun x y => mul_add a x y
            map_smul' := fun c x => mul_smul_comm c a x }
        map_add' := fun a b => by ext x; exact add_mul a b x
        map_smul' := fun c a => by ext x; exact smul_mul_assoc c a x }
      1
      (fun a x => by simp [norm_mul_le])
  rmul := 0
  lmul_mul := fun a b x => by simp [LinearMap.mkContinuous₂_apply, mul_assoc]
  rmul_mul := fun _ _ _ => rfl
  assoc := fun _ _ _ => by simp [LinearMap.mkContinuous₂_apply]

@[simp] lemma leftZeroBimodule_lmul_apply {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (a x : A) :
    (leftZeroBimodule A).lmul a x = a * x := by
  simp [leftZeroBimodule]

@[simp] lemma leftZeroBimodule_rmul_apply {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (x a : A) :
    (leftZeroBimodule A).rmul x a = 0 := by
  simp [leftZeroBimodule]

/-- `BAlg` is NOT approximately contractible (witnessed by `D = id : BAlg → BAlg_left`). -/
theorem bAlg_not_approximately_contractible : ¬ ApproximatelyContractible BAlg := by
  intro hac
  have hD : IsContinuousDerivation (leftZeroBimodule BAlg) (ContinuousLinearMap.id ℂ BAlg) := by
    intro a b
    simp
  rcases hac BAlg (leftZeroBimodule BAlg) (ContinuousLinearMap.id ℂ BAlg) hD with
    ⟨ι, _, _, _, x, hx⟩
  have hb := hx bElt
  have h0 : (fun i => (leftZeroBimodule BAlg).lmul bElt (x i) -
      (leftZeroBimodule BAlg).rmul (x i) bElt) = fun _ => 0 := by
    funext i
    simp [bElt_mul_eq_zero]
  rw [h0] at hb
  exact bElt_ne_zero (tendsto_nhds_unique hb tendsto_const_nhds)

/-- Explicit continuous linear functional `f_0(S) = ⟪e_0, S(e_1)⟫` on `BAlg` with `f_0(b) = 1`. -/
def sepFunctional : StrongDual ℂ BAlg :=
  LinearMap.mkContinuous
    { toFun := fun x : BAlg => ⟪e 0, x.val (e 1)⟫
      map_add' := fun x y => by simp [BAlg.add_val, inner_add_right]
      map_smul' := fun c x => by simp [BAlg.smul_val, inner_smul_right] }
    1
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖⟪e 0, x.val (e 1)⟫‖
          ≤ ‖e 0‖ * ‖x.val (e 1)‖ := norm_inner_le_norm _ _
        _ = ‖x.val (e 1)‖ := by rw [norm_e, one_mul]
        _ ≤ ‖x.val‖ * ‖e 1‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖x‖ := by rw [norm_e, mul_one]; rfl)

lemma sepFunctional_bElt : sepFunctional bElt = 1 := by
  change ⟪e 0, bOp (e 1)⟫ = 1
  rw [bOp_apply, e_apply]
  simp only [↓reduceIte, one_smul]
  rw [inner_e_e]
  simp

/-- Right-action-only `BAlg`-bimodule structure on `BAlg*`: `a · f = 0`, `(f · a)(y) = f(a * y)`.
Its dual is the bidual `BAlg**` with `(a · Φ)(f) = Φ(f · a)` and `Φ · a = 0`. -/
def dualLeftZeroPreBimodule (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] : BanachBimodule A (StrongDual ℂ A) :=
  (leftZeroBimodule A).dual

/-- Canonical bidual evaluation embedding `ι : A →L[ℂ] (A*)*`. -/
def bidualEval (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] :
    A →L[ℂ] StrongDual ℂ (StrongDual ℂ A) :=
  LinearMap.mkContinuous
    { toFun := fun a : A =>
        LinearMap.mkContinuous
          ({ toFun := fun f : StrongDual ℂ A => f a
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl } : StrongDual ℂ A →ₗ[ℂ] ℂ)
          ‖a‖
          (fun f => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [mul_comm]; exact ContinuousLinearMap.le_opNorm f a)
      map_add' := fun a b => by ext f; exact map_add f a b
      map_smul' := fun c a => by ext f; exact map_smul f c a }
    1
    (fun a => by
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
      intro f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]
      rw [mul_comm]; exact ContinuousLinearMap.le_opNorm f a)

@[simp] lemma bidualEval_apply {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (a : A) (f : StrongDual ℂ A) :
    bidualEval A a f = f a := rfl

/-- `BAlg` is NOT even weak*-approximately amenable (and hence NOT approximately amenable),
proved directly from the definition via `D = bidualEval : BAlg → (BAlg*)*` and `sepFunctional`. -/
theorem bAlg_not_weakStar_approximately_amenable : ¬ WeakStarApproximatelyAmenable BAlg := by
  intro hwa
  have hD : IsContinuousDerivation (dualLeftZeroPreBimodule BAlg).dual (bidualEval BAlg) := by
    intro a c
    ext f
    simp [dualLeftZeroPreBimodule]
  rcases hwa (StrongDual ℂ BAlg) (dualLeftZeroPreBimodule BAlg) (bidualEval BAlg) hD with
    ⟨ι, _, _, _, Φ, hΦ⟩
  have hb := hΦ bElt sepFunctional
  have h0 : (fun i =>
      ((dualLeftZeroPreBimodule BAlg).dual.lmul bElt (Φ i) -
        (dualLeftZeroPreBimodule BAlg).dual.rmul (Φ i) bElt) sepFunctional) = fun _ => 0 := by
    funext i
    have hrmul_zero : (dualLeftZeroPreBimodule BAlg).rmul sepFunctional bElt = 0 := by
      ext y
      simp [dualLeftZeroPreBimodule, bElt_mul_eq_zero]
    have hlmul_zero : (dualLeftZeroPreBimodule BAlg).lmul bElt sepFunctional = 0 := by
      ext y
      simp [dualLeftZeroPreBimodule]
    simp [hrmul_zero, hlmul_zero]
  rw [h0] at hb
  have h1 : (bidualEval BAlg bElt) sepFunctional = 1 := sepFunctional_bElt
  rw [h1] at hb
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique tendsto_const_nhds hb
  exact zero_ne_one h01

theorem bAlg_not_approximately_amenable : ¬ ApproximatelyAmenable BAlg := by
  intro haa
  apply bAlg_not_weakStar_approximately_amenable
  intro X _ _ _ M D hD
  rcases haa X M D hD with ⟨ι, hP, hD', hN, f, hf⟩
  refine ⟨ι, hP, hD', hN, f, fun a x => ?_⟩
  exact ((ContinuousLinearMap.apply ℂ ℂ x).continuous.tendsto _).comp (hf a)

/-- **Master Refutation of Yong Zhang (2010, FORM-21555), Question 8 (Pseudo-Amenability &
Pseudo-Contractibility Classes)**:
There exist separable commutative complex Banach algebras `A = L1Pointwise` and `B = BAlg` and
a continuous (`‖T‖ ≤ 2`), injective Banach algebra homomorphism `T : A →L[ℂ] B` with dense range
such that `A` is sequentially boundedly pseudo-contractible (satisfying all six pseudo-amenability
and pseudo-contractibility classes), whereas `B` has no left or right approximate identity and
fails all six pseudo-amenability/pseudo-contractibility classes as well as approximate
contractibility and (weak*-)approximate amenability. -/
theorem zhang_question8_refuted_pseudo :
    (∀ a c, homT (a * c) = homT a * homT c) ∧
    Function.Injective homT ∧
    DenseRange homT ∧
    ‖homT‖ ≤ 2 ∧
    SequentiallyBoundedlyPseudoContractible L1Pointwise ∧
    PseudoContractible L1Pointwise ∧
    PseudoAmenable L1Pointwise ∧
    ¬ PseudoAmenable BAlg ∧
    ¬ BoundedlyPseudoAmenable BAlg ∧
    ¬ SequentiallyPseudoAmenable BAlg ∧
    ¬ PseudoContractible BAlg ∧
    ¬ BoundedlyPseudoContractible BAlg ∧
    ¬ SequentiallyPseudoContractible BAlg ∧
    ¬ ApproximatelyContractible BAlg ∧
    ¬ ApproximatelyAmenable BAlg ∧
    ¬ WeakStarApproximatelyAmenable BAlg :=
  ⟨homT_mul, homT_injective, homT_denseRange, homT_norm_le,
    L1Pointwise.l1Pointwise_seq_bounded_pseudo_contractible,
    L1Pointwise.l1Pointwise_all_pseudo_classes.2.2.2.1,
    L1Pointwise.l1Pointwise_all_pseudo_classes.2.2.2.2.2.2,
    bAlg_not_all_pseudo_classes.1,
    bAlg_not_all_pseudo_classes.2.1,
    bAlg_not_all_pseudo_classes.2.2.1,
    bAlg_not_all_pseudo_classes.2.2.2.1,
    bAlg_not_all_pseudo_classes.2.2.2.2.1,
    bAlg_not_all_pseudo_classes.2.2.2.2.2,
    bAlg_not_approximately_contractible,
    bAlg_not_approximately_amenable,
    bAlg_not_weakStar_approximately_amenable⟩

end Refutation

/-! ## Section 6: Sharp Positive Companion Theorems (Boundary of Question 8) -/

section PositiveCompanions

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]

/-- **Positive Companion 1 (Bounded Approximate Identities Always Transfer)**:
If `T : A →L[ℂ] B` is a continuous Banach algebra homomorphism with dense range and `A` has a
bounded left approximate identity, then `B` has a bounded left approximate identity.
This proves that the lack of a b.a.i. in `ℓ¹(ℕ)` is essential for the annihilator mechanism. -/
theorem dense_range_preserves_bounded_left_approx_id
    {A B : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) (hTmul : ∀ a c, T (a * c) = T a * T c) (hdense : DenseRange T)
    (hA : HasBoundedLeftApproxId A) :
    HasBoundedLeftApproxId B := by
  rcases hA with ⟨ι, hP, hD, hN, u, M, hM, hubdd, hu⟩
  refine ⟨ι, hP, hD, hN, fun i => T (u i), ‖T‖ * M, mul_nonneg (norm_nonneg _) hM, ?_, ?_⟩
  · intro i
    calc ‖T (u i)‖ ≤ ‖T‖ * ‖u i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖T‖ * M := by gcongr; exact hubdd i
  · intro b
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K : ℝ := ‖T‖ * M + 1
    have hKpos : 0 < K := by positivity
    have hdense' := Metric.mem_closure_iff.mp (denseRange_iff_closure_range.mp hdense ▸ Set.mem_univ b)
    rcases hdense' (ε / (3 * K)) (by positivity) with ⟨y, ⟨a, rfl⟩, hby⟩
    have hTa : Tendsto (fun i => T (u i) * T a) atTop (nhds (T a)) := by
      simp_rw [← hTmul]
      exact (T.continuous.tendsto a).comp (hu a)
    have hTa' := (Metric.tendsto_nhds.mp hTa) (ε / 3) (by positivity)
    rcases Filter.eventually_atTop.mp hTa' with ⟨i₀, hi₀⟩
    rw [Filter.eventually_atTop]
    refine ⟨i₀, fun i hi => ?_⟩
    rw [dist_eq_norm]
    have hsplit : T (u i) * b - b = T (u i) * (b - T a) + (T (u i) * T a - T a) + (T a - b) := by
      rw [mul_sub]; abel
    rw [hsplit]
    have h1 : ‖T (u i) * (b - T a)‖ ≤ (‖T‖ * M) * ‖b - T a‖ := by
      calc ‖T (u i) * (b - T a)‖
          ≤ ‖T (u i)‖ * ‖b - T a‖ := norm_mul_le _ _
        _ ≤ (‖T‖ * M) * ‖b - T a‖ := by
            gcongr
            calc ‖T (u i)‖ ≤ ‖T‖ * ‖u i‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖T‖ * M := by gcongr; exact hubdd i
    have hby' : ‖b - T a‖ < ε / (3 * K) := by rwa [← dist_eq_norm]
    have hterm1 : ‖T (u i) * (b - T a)‖ < ε / 3 := by
      calc ‖T (u i) * (b - T a)‖
          ≤ (‖T‖ * M) * ‖b - T a‖ := h1
        _ ≤ K * ‖b - T a‖ := by gcongr; dsimp [K]; linarith
        _ < K * (ε / (3 * K)) := by gcongr
        _ = ε / 3 := by field_simp [hKpos.ne']
    have hterm2 : ‖T (u i) * T a - T a‖ < ε / 3 := by
      simpa [dist_eq_norm] using hi₀ i hi
    have hterm3 : ‖T a - b‖ < ε / 3 := by
      rw [norm_sub_rev]
      calc ‖b - T a‖ < ε / (3 * K) := hby'
        _ ≤ ε / 3 := by
            apply div_le_div_of_nonneg_left hε.le (by positivity)
            dsimp [K]; nlinarith [norm_nonneg T]
    calc ‖T (u i) * (b - T a) + (T (u i) * T a - T a) + (T a - b)‖
        ≤ ‖T (u i) * (b - T a) + (T (u i) * T a - T a)‖ + ‖T a - b‖ := norm_add_le _ _
      _ ≤ ‖T (u i) * (b - T a)‖ + ‖T (u i) * T a - T a‖ + ‖T a - b‖ := by
          gcongr; exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [CompleteSpace B] in
lemma projTensorRep_map_piMap
    (T : A →L[ℂ] B) (hTmul : ∀ a c, T (a * c) = T a * T c) (s : ProjTensorRep A) :
    (s.map T).piMap = T s.piMap := by
  unfold ProjTensorRep.piMap
  have hsum := s.summable_mul.hasSum
  have hmap : HasSum (fun k => T (s.a k * s.b k)) (T (∑' k, s.a k * s.b k)) :=
    hsum.map T.toLinearMap T.continuous
  have heq : (fun k => T (s.a k * s.b k)) = fun k => (s.map T).a k * (s.map T).b k := by
    funext k; exact hTmul _ _
  rw [heq] at hmap
  exact hmap.tsum_eq

lemma projTensorRep_map_equiv.{u}
    {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) {s t : ProjTensorRep A} (h : ProjEquiv s t) :
    ProjEquiv (s.map T) (t.map T) := by
  intro E _ _ _ Φ
  let Ψ : A →L[ℂ] A →L[ℂ] E := (Φ.comp T).flip.comp T |>.flip
  have hΨ : ∀ x y, Ψ x y = Φ (T x) (T y) := fun _ _ => rfl
  simpa only [hΨ, ProjTensorRep.map] using h E Ψ

lemma projNorm_map_le.{u}
    {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) (s : ProjTensorRep A) :
    projNorm (s.map T) ≤ (‖T‖ * ‖T‖) * projNorm s := by
  have hne : { x : ℝ | ∃ r : ProjTensorRep A, ProjEquiv r s ∧ x = r.normBound }.Nonempty :=
    ⟨s.normBound, s, fun _ _ _ _ _ => rfl, rfl⟩
  have hbdd : BddBelow { x : ℝ | ∃ r : ProjTensorRep A, ProjEquiv r s ∧ x = r.normBound } :=
    ⟨0, by rintro _ ⟨r, -, rfl⟩; exact r.normBound_nonneg⟩
  by_cases hT0 : ‖T‖ = 0
  · have hTzero : T = 0 := norm_eq_zero.mp hT0
    subst hTzero
    have h0 : (s.map (0 : A →L[ℂ] B)).normBound = 0 := by
      simp [ProjTensorRep.normBound, ProjTensorRep.map]
    have hle := projNorm_le_normBound (s.map (0 : A →L[ℂ] B))
    rw [h0] at hle
    have hge := projNorm_nonneg (s.map (0 : A →L[ℂ] B))
    simp [le_antisymm hle hge]
  · have hpos : 0 < ‖T‖ * ‖T‖ := mul_pos (lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0))
      (lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0))
    rw [← div_le_iff₀' hpos]
    apply le_csInf hne
    rintro x ⟨r, hrs, rfl⟩
    rw [div_le_iff₀' hpos]
    calc projNorm (s.map T)
        ≤ (r.map T).normBound := by
          apply csInf_le
          · exact ⟨0, by rintro _ ⟨w, -, rfl⟩; exact w.normBound_nonneg⟩
          · exact ⟨r.map T, projTensorRep_map_equiv T hrs, rfl⟩
      _ ≤ (‖T‖ * ‖T‖) * r.normBound := r.map_normBound_le T

/-- **Positive Companion 2a (Surjectivity Preserves Pseudo-Contractibility)**:
If `T : A →L[ℂ] B` is a continuous **surjective** Banach algebra homomorphism and `A` is
pseudo-contractible, then `B` is pseudo-contractible. -/
theorem surjective_preserves_pseudo_contractible.{u}
    {A B : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
    (T : A →L[ℂ] B) (hTmul : ∀ a c, T (a * c) = T a * T c) (hsurj : Function.Surjective T)
    (hA : PseudoContractible A) :
    PseudoContractible B := by
  rcases hA with ⟨ι, hP, hD, hN, u, hcent, happrox⟩
  refine ⟨ι, hP, hD, hN, fun i => (u i).map T, ?_, ?_⟩
  · intro i b
    rcases hsurj b with ⟨a, rfl⟩
    have hlmul : ProjTensorRep.lmul (T a) ((u i).map T) = (ProjTensorRep.lmul a (u i)).map T := by
      cases u i; simp [ProjTensorRep.lmul, ProjTensorRep.map, hTmul]
    have hrmul : ProjTensorRep.rmul ((u i).map T) (T a) = (ProjTensorRep.rmul (u i) a).map T := by
      cases u i; simp [ProjTensorRep.rmul, ProjTensorRep.map, hTmul]
    rw [hlmul, hrmul]
    exact projTensorRep_map_equiv T (hcent i a)
  · intro b
    rcases hsurj b with ⟨a, rfl⟩
    simp_rw [projTensorRep_map_piMap T hTmul, ← hTmul]
    exact ⟨(T.continuous.tendsto a).comp (happrox a).1,
           (T.continuous.tendsto a).comp (happrox a).2⟩

/-- **Positive Companion 2b (Surjectivity Preserves Pseudo-Amenability)**:
If `T : A →L[ℂ] B` is a continuous **surjective** Banach algebra homomorphism and `A` is
pseudo-amenable, then `B` is pseudo-amenable. -/
theorem surjective_preserves_pseudo_amenable.{u}
    {A B : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
    (T : A →L[ℂ] B) (hTmul : ∀ a c, T (a * c) = T a * T c) (hsurj : Function.Surjective T)
    (hA : PseudoAmenable A) :
    PseudoAmenable B := by
  rcases hA with ⟨ι, hP, hD, hN, u, hu⟩
  refine ⟨ι, hP, hD, hN, fun i => (u i).map T, fun b => ?_⟩
  rcases hsurj b with ⟨a, rfl⟩
  have hsub :
      ∀ i, (ProjTensorRep.lmul (T a) ((u i).map T)).sub (ProjTensorRep.rmul ((u i).map T) (T a)) =
        ((ProjTensorRep.lmul a (u i)).sub (ProjTensorRep.rmul (u i) a)).map T := by
    intro i
    cases u i
    simp only [ProjTensorRep.sub, ProjTensorRep.add, ProjTensorRep.neg, ProjTensorRep.lmul,
      ProjTensorRep.rmul, ProjTensorRep.map, ProjTensorRep.mk.injEq]
    constructor <;> (ext k; by_cases hk : k % 2 = 0 <;> simp [hk, hTmul, map_neg])
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hsub]
    refine squeeze_zero (fun i => projNorm_nonneg _) (fun i => projNorm_map_le T _) ?_
    simpa using (hu a).1.const_mul (‖T‖ * ‖T‖)
  · simp_rw [projTensorRep_map_piMap T hTmul, ← hTmul]
    exact (T.continuous.tendsto a).comp (hu a).2.1
  · simp_rw [projTensorRep_map_piMap T hTmul, ← hTmul]
    exact (T.continuous.tendsto a).comp (hu a).2.2

/-- Pullback of a Banach `B`-bimodule `X` along a continuous algebra homomorphism `T : A →L[ℂ] B`. -/
def BanachBimodule.pullback {A B X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : A →L[ℂ] B) (hTmul : ∀ a c, T (a * c) = T a * T c)
    (M : BanachBimodule B X) : BanachBimodule A X where
  lmul := M.lmul.comp T
  rmul := (M.rmul.flip.comp T).flip
  lmul_mul := fun a c x => by
    change M.lmul (T (a * c)) x = M.lmul (T a) (M.lmul (T c) x)
    rw [hTmul, M.lmul_mul]
  rmul_mul := fun x a c => by
    change M.rmul x (T (a * c)) = M.rmul (M.rmul x (T a)) (T c)
    rw [hTmul, M.rmul_mul]
  assoc := fun a x c => by
    change M.rmul (M.lmul (T a) x) (T c) = M.lmul (T a) (M.rmul x (T c))
    exact M.assoc (T a) x (T c)

/-- **Positive Companion 3 (Symmetric Derivations / Weak Amenability Always Transfer)**:
If `T : A →L[ℂ] B` is a continuous Banach algebra homomorphism with dense range, and every
continuous derivation from `A` into a symmetric Banach `A`-bimodule vanishes (in particular,
when `A` is commutative and weakly amenable), then every continuous derivation from `B` into
a symmetric Banach `B`-bimodule vanishes. -/
theorem dense_range_preserves_symmetric_derivation_vanishing
    {A B : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B]
    (T : A →L[ℂ] B) (hTmul : ∀ a c, T (a * c) = T a * T c) (hdense : DenseRange T)
    (hA : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (M : BanachBimodule A X), M.IsSymmetric →
      ∀ (D : A →L[ℂ] X), IsContinuousDerivation M D → D = 0) :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (M : BanachBimodule B X), M.IsSymmetric →
      ∀ (D : B →L[ℂ] X), IsContinuousDerivation M D → D = 0 := by
  intro X _ _ _ M hMsym D hD
  have hPullSym : (M.pullback T hTmul).IsSymmetric := fun a x => hMsym (T a) x
  have hDT : IsContinuousDerivation (M.pullback T hTmul) (D.comp T) := by
    intro a c
    change D (T (a * c)) = M.lmul (T a) (D (T c)) + M.rmul (D (T a)) (T c)
    rw [hTmul, hD]
  have hzero : D.comp T = 0 := hA X (M.pullback T hTmul) hPullSym (D.comp T) hDT
  ext b
  have hcl : IsClosed { y : B | D y = 0 } := isClosed_eq D.continuous continuous_const
  have hmem : b ∈ closure (Set.range T) := denseRange_iff_closure_range.mp hdense ▸ Set.mem_univ b
  exact closure_minimal (by rintro _ ⟨a, rfl⟩; exact congrArg (fun f => f a) hzero) hcl hmem

end PositiveCompanions

end DenseRangePseudoAmenability
