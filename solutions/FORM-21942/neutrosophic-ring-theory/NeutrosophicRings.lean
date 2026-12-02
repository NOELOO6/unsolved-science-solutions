import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic

/-!
# Complete Resolution of the 25 Open Problems in Dagher (2020) on Neutrosophic Ring Theory

Formal resolution of Open Problems (1)–(25) posed in:
  Katia Dagher, *A Study Of Some Interesting Open Questions In Neutrosophic Ring Theory*,
  Tartous University Journal for Research and Scientific Studies – Basic Sciences Series,
  Vol. 4, No. 5 (2020), pp. 37–48 (`hal-03267655`, Unsolved Science ID `FORM-21942`).
-/

open scoped BigOperators Polynomial
open Finset Polynomial

noncomputable section

namespace NeutrosophicRings

/-!
## Section 1: Exact Definition of `NRefined R n` and Master Splitting Isomorphism
-/

/-- The multiplication index law on `{I_0, I_1, ..., I_n}`: `I_0 = 1` and `I_i * I_j = I_{min(i,j)}`
for `1 ≤ i, j ≤ n` (Definition 4.1 of Dagher 2020 / Smarandache–Abobala 2020). -/
def meetIdx {n : ℕ} (i j : Fin (n + 1)) : Fin (n + 1) :=
  if i.val = 0 then j
  else if j.val = 0 then i
  else ⟨min i.val j.val, by omega⟩

/-- Evaluation support predicate: `inTail k i` holds iff the `k`-th splitting character sends
`I_i ↦ 1`. -/
def inTail {n : ℕ} (k i : Fin (n + 1)) : Prop :=
  i.val = 0 ∨ (k.val ≠ 0 ∧ k.val ≤ i.val)

instance instDecidableInTail {n : ℕ} (k i : Fin (n + 1)) : Decidable (inTail k i) := by
  unfold inTail; infer_instance

lemma inTail_meetIdx {n : ℕ} (k i j : Fin (n + 1)) :
    inTail k (meetIdx i j) ↔ inTail k i ∧ inTail k j := by
  unfold inTail meetIdx
  by_cases hi : i.val = 0
  · simp [hi]
  · by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, false_or]
      have hmin : min i.val j.val ≠ 0 := by omega
      simp only [hmin, false_or]
      constructor
      · rintro ⟨hk, hle⟩
        exact ⟨⟨hk, le_trans hle (min_le_left _ _)⟩, ⟨hk, le_trans hle (min_le_right _ _)⟩⟩
      · rintro ⟨⟨hk, h1⟩, ⟨_, h2⟩⟩
        exact ⟨hk, le_min h1 h2⟩

/-- General helper: ring equivalences preserve `IsUnit`. -/
lemma ringEquiv_isUnit_iff {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) (x : A) :
    IsUnit (e x) ↔ IsUnit x := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨e.symm u.val, e.symm u.inv, ?_, ?_⟩, ?_⟩
    · rw [← map_mul, u.val_inv, map_one]
    · rw [← map_mul, u.inv_val, map_one]
    · dsimp; rw [hu, e.symm_apply_apply]
  · rintro ⟨u, rfl⟩
    exact (Units.map e.toMonoidHom u).isUnit

/-- General helper: ring equivalences preserve `Irreducible`. -/
lemma ringEquiv_irreducible_iff {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (x : A) :
    Irreducible (e x) ↔ Irreducible x := by
  constructor
  · intro h
    refine ⟨fun hu => h.not_isUnit ((ringEquiv_isUnit_iff e x).2 hu), fun a b hab => ?_⟩
    rcases h.isUnit_or_isUnit (by simpa using congrArg e hab) with ha | hb
    · left; exact (ringEquiv_isUnit_iff e a).1 ha
    · right; exact (ringEquiv_isUnit_iff e b).1 hb
  · intro h
    refine ⟨fun hu => h.not_isUnit ((ringEquiv_isUnit_iff e x).1 hu), fun a b hab => ?_⟩
    have hfac : x = e.symm a * e.symm b := by apply e.injective; simpa using hab
    rcases h.isUnit_or_isUnit hfac with ha | hb
    · left; simpa using (ringEquiv_isUnit_iff e (e.symm a)).2 ha
    · right; simpa using (ringEquiv_isUnit_iff e (e.symm b)).2 hb

/-- General helper: ring equivalences preserve `Prime`. -/
lemma ringEquiv_prime_iff {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (x : A) :
    Prime (e x) ↔ Prime x := by
  constructor
  · intro h
    refine ⟨fun h0 => h.ne_zero (by rw [h0, map_zero]),
            fun hu => h.not_isUnit ((ringEquiv_isUnit_iff e x).2 hu),
            fun a b ⟨c, hc⟩ => ?_⟩
    have hdvd : e x ∣ e a * e b := ⟨e c, by rw [← map_mul, ← map_mul, hc]⟩
    rcases h.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · left; exact ⟨e.symm q, e.injective (by rw [map_mul, e.apply_symm_apply, hq])⟩
    · right; exact ⟨e.symm q, e.injective (by rw [map_mul, e.apply_symm_apply, hq])⟩
  · intro h
    refine ⟨fun h0 => h.ne_zero (e.injective (by rw [h0, map_zero])),
            fun hu => h.not_isUnit ((ringEquiv_isUnit_iff e x).1 hu),
            fun a b ⟨c, hc⟩ => ?_⟩
    have hdvd : x ∣ e.symm a * e.symm b :=
      ⟨e.symm c, e.injective (by simp [hc])⟩
    rcases h.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · left; exact ⟨e q, by have := congrArg e hq; simpa using this⟩
    · right; exact ⟨e q, by have := congrArg e hq; simpa using this⟩

/-- General helper: `IsPrincipalIdealRing` transfers across ring equivalences. -/
theorem isPrincipalIdealRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsPrincipalIdealRing B] (e : A ≃+* B) : IsPrincipalIdealRing A := by
  refine ⟨fun J => ?_⟩
  let K : Ideal B := Ideal.map e.toRingHom J
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal K
  refine ⟨⟨e.symm g, ?_⟩⟩
  apply le_antisymm
  · intro x hx
    have hxK : e x ∈ K := Ideal.mem_map_of_mem _ hx
    rw [hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hxK
    rcases hxK with ⟨q, hq⟩
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    refine ⟨e.symm q, ?_⟩
    apply e.injective
    simpa using hq
  · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
    have hgK : g ∈ K := by rw [hg, Ideal.submodule_span_eq]; exact Ideal.subset_span rfl
    have hsub : K ≤ Ideal.comap e.symm.toRingHom J := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simpa [Ideal.mem_comap] using hx
    exact hsub hgK

/-- General lemma: a finite product `Fin m → R` of principal ideal rings is a principal ideal ring. -/
theorem isPrincipalIdealRing_pi {R : Type*} [CommRing R] [IsPrincipalIdealRing R] (m : ℕ) :
    IsPrincipalIdealRing (Fin m → R) := by
  refine ⟨fun J => ?_⟩
  let coordIdeal : Fin m → Ideal R := fun k =>
    { carrier := {r : R | ∃ f ∈ J, f k = r}
      add_mem' := by
        rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f + g, J.add_mem hf hg, rfl⟩
      zero_mem' := ⟨0, J.zero_mem, rfl⟩
      smul_mem' := by
        rintro c a ⟨f, hf, rfl⟩
        refine ⟨(fun _ => c) * f, J.mul_mem_left _ hf, rfl⟩ }
  have hgen : ∀ k, ∃ g : R, coordIdeal k = Ideal.span {g} := fun k =>
    ⟨Submodule.IsPrincipal.generator (coordIdeal k),
     (Submodule.IsPrincipal.span_singleton_generator (coordIdeal k)).symm⟩
  choose g hg using hgen
  refine ⟨⟨g, ?_⟩⟩
  apply le_antisymm
  · intro f hf
    have hmem : ∀ k, f k ∈ Ideal.span {g k} := by
      intro k; rw [← hg k]; exact ⟨f, hf, rfl⟩
    have hdvd : ∀ k, ∃ q : R, f k = q * g k := by
      intro k
      rcases Ideal.mem_span_singleton.1 (hmem k) with ⟨q, hq⟩
      exact ⟨q, by rw [hq, mul_comm]⟩
    choose q hq using hdvd
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact ⟨q, by funext k; rw [Pi.mul_apply, mul_comm, hq k]⟩
  · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
    have hbasis : ∀ k : Fin m, (fun j => if j = k then g k else 0) ∈ J := by
      intro k
      have hgk : g k ∈ coordIdeal k := by rw [hg k]; exact Ideal.subset_span rfl
      rcases hgk with ⟨f, hf, hfk⟩
      have heq : (fun j => if j = k then g k else 0) = (fun j => if j = k then (1 : R) else 0) * f := by
        funext j; by_cases hj : j = k <;> simp [hj, hfk]
      rw [heq]
      exact J.mul_mem_left _ hf
    have hsum : g = ∑ k : Fin m, (fun j => if j = k then g k else 0) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact J.sum_mem fun k _ => hbasis k

/-- General Product-Ring PIR Theorem: `A × B` is a PIR whenever `A` and `B` are PIRs. -/
theorem isPrincipalIdealRing_prod {A B : Type*} [CommRing A] [CommRing B]
    [IsPrincipalIdealRing A] [IsPrincipalIdealRing B] :
    IsPrincipalIdealRing (A × B) := by
  refine ⟨fun J => ?_⟩
  let J1 : Ideal A :=
    { carrier := {a : A | ∃ b : B, (a, b) ∈ J}
      add_mem' := by rintro a₁ a₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩; exact ⟨b₁ + b₂, J.add_mem h₁ h₂⟩
      zero_mem' := ⟨0, J.zero_mem⟩
      smul_mem' := by
        rintro c a ⟨b, hab⟩
        exact ⟨0, by simpa using J.mul_mem_left (c, (0 : B)) hab⟩ }
  let J2 : Ideal B :=
    { carrier := {b : B | ∃ a : A, (a, b) ∈ J}
      add_mem' := by rintro b₁ b₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩; exact ⟨a₁ + a₂, J.add_mem h₁ h₂⟩
      zero_mem' := ⟨0, J.zero_mem⟩
      smul_mem' := by
        rintro c b ⟨a, hab⟩
        exact ⟨0, by simpa using J.mul_mem_left ((0 : A), c) hab⟩ }
  obtain ⟨g₁, hg₁⟩ := IsPrincipalIdealRing.principal J1
  obtain ⟨g₂, hg₂⟩ := IsPrincipalIdealRing.principal J2
  refine ⟨⟨(g₁, g₂), ?_⟩⟩
  apply le_antisymm
  · rintro ⟨a, b⟩ hab
    have ha : a ∈ Ideal.span {g₁} := by
      rw [← Ideal.submodule_span_eq, ← hg₁]; exact ⟨b, hab⟩
    have hb : b ∈ Ideal.span {g₂} := by
      rw [← Ideal.submodule_span_eq, ← hg₂]; exact ⟨a, hab⟩
    rcases Ideal.mem_span_singleton.1 ha with ⟨q₁, hq₁⟩
    rcases Ideal.mem_span_singleton.1 hb with ⟨q₂, hq₂⟩
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact ⟨(q₁, q₂), Prod.ext hq₁ hq₂⟩
  · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
    have hg1_mem : g₁ ∈ J1 := by rw [hg₁, Ideal.submodule_span_eq]; exact Ideal.subset_span rfl
    have hg2_mem : g₂ ∈ J2 := by rw [hg₂, Ideal.submodule_span_eq]; exact Ideal.subset_span rfl
    rcases hg1_mem with ⟨b₀, hb₀⟩
    rcases hg2_mem with ⟨a₀, ha₀⟩
    have h1 : (g₁, (0 : B)) ∈ J := by simpa using J.mul_mem_left ((1 : A), (0 : B)) hb₀
    have h2 : ((0 : A), g₂) ∈ J := by simpa using J.mul_mem_left ((0 : A), (1 : B)) ha₀
    simpa using J.add_mem h1 h2

/-- The `n`-refined neutrosophic ring `R_n(I)` over a ring `R`. -/
@[ext]
structure NRefined (R : Type*) (n : ℕ) where
  coeff : Fin (n + 1) → R

namespace NRefined

variable {R : Type*} {n : ℕ}

/-- Explicit canonical splitting map `Φ_n : R_n(I) → R^{n+1}`. -/
def splitFun [AddCommMonoid R] (x : NRefined R n) (k : Fin (n + 1)) : R :=
  ∑ i : Fin (n + 1), if inTail k i then x.coeff i else 0

/-- Explicit inverse map `Ψ_n : R^{n+1} → R_n(I)`. -/
def unsplitFun [Sub R] (u : Fin (n + 1) → R) : NRefined R n where
  coeff k :=
    if k.val = 0 then u 0
    else if h : k.val < n then u k - u ⟨k.val + 1, by omega⟩
    else u k - u 0

lemma splitFun_zero_coord [AddCommMonoid R] (x : NRefined R n) :
    splitFun x 0 = x.coeff 0 := by
  unfold splitFun inTail
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma splitFun_pos_coord [AddCommMonoid R] (x : NRefined R n) (k : Fin (n + 1)) (hk : k.val ≠ 0) :
    splitFun x k = x.coeff 0 + ∑ i : Fin (n + 1), if k.val ≤ i.val then x.coeff i else 0 := by
  unfold splitFun inTail
  have hsplit : ∀ i : Fin (n + 1),
      (if i.val = 0 ∨ k.val ≠ 0 ∧ k.val ≤ i.val then x.coeff i else 0) =
      (if i = 0 then x.coeff i else 0) + (if k.val ≤ i.val then x.coeff i else 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hnot : ¬ k.val ≤ 0 := by omega
      simp [hnot]
    · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi, hne, hk]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma splitFun_unsplitFun_tail [AddCommGroup R] (u : Fin (n + 1) → R) :
    ∀ d : ℕ, ∀ (k : Fin (n + 1)), k.val ≠ 0 → n - k.val = d →
      splitFun (unsplitFun u) k = u k := by
  intro d
  induction d with
  | zero =>
    intro k hk hd
    have hkn : k.val = n := by omega
    rw [splitFun_pos_coord _ k hk]
    have h0 : (unsplitFun u).coeff 0 = u 0 := by simp [unsplitFun]
    rw [h0]
    have hsum : (∑ i : Fin (n + 1), if k.val ≤ i.val then (unsplitFun u).coeff i else 0) =
        (unsplitFun u).coeff k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        have hnot : ¬ k.val ≤ i.val := by
          intro hle; apply hik; exact Fin.ext (by omega)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hlt : ¬ k.val < n := by omega
    have hck : (unsplitFun u).coeff k = u k - u 0 := by
      unfold unsplitFun; dsimp; simp only [hk, hlt, ↓reduceIte, ↓reduceDIte]
    rw [hck]; abel
  | succ d ih =>
    intro k hk hd
    have hlt : k.val < n := by omega
    let k' : Fin (n + 1) := ⟨k.val + 1, by omega⟩
    have hk' : k'.val ≠ 0 := by simp [k']
    have hd' : n - k'.val = d := by simp [k']; omega
    have hih := ih k' hk' hd'
    rw [splitFun_pos_coord _ k hk]
    rw [splitFun_pos_coord _ k' hk'] at hih
    have hdiff :
        (∑ i : Fin (n + 1), if k.val ≤ i.val then (unsplitFun u).coeff i else 0) =
        (unsplitFun u).coeff k +
        (∑ i : Fin (n + 1), if k'.val ≤ i.val then (unsplitFun u).coeff i else 0) := by
      have hpt : ∀ i : Fin (n + 1),
          (if k.val ≤ i.val then (unsplitFun u).coeff i else 0) =
          (if i = k then (unsplitFun u).coeff i else 0) +
          (if k'.val ≤ i.val then (unsplitFun u).coeff i else 0) := by
        intro i
        by_cases hik : i = k
        · subst hik
          have hnot : ¬ k'.val ≤ i.val := by simp [k']
          simp [hnot]
        · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
          by_cases hle : k.val ≤ i.val
          · have hle' : k'.val ≤ i.val := by simp [k']; omega
            simp [hik, hle, hle']
          · have hnot' : ¬ k'.val ≤ i.val := by simp [k']; omega
            simp [hik, hle, hnot']
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hdiff]
    have hck : (unsplitFun u).coeff k = u k - u k' := by
      unfold unsplitFun; dsimp; simp only [hk, hlt, ↓reduceIte, ↓reduceDIte, k']
    rw [hck]
    calc (unsplitFun u).coeff 0 + ((u k - u k') +
            ∑ i : Fin (n + 1), if k'.val ≤ i.val then (unsplitFun u).coeff i else 0)
        = (u k - u k') + ((unsplitFun u).coeff 0 +
            ∑ i : Fin (n + 1), if k'.val ≤ i.val then (unsplitFun u).coeff i else 0) := by
          abel
      _ = (u k - u k') + u k' := by rw [hih]
      _ = u k := sub_add_cancel _ _

lemma splitFun_unsplitFun [AddCommGroup R] (u : Fin (n + 1) → R) :
    splitFun (unsplitFun u) = u := by
  funext k
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    rw [splitFun_zero_coord]
    simp [unsplitFun]
  · exact splitFun_unsplitFun_tail u (n - k.val) k hk rfl

lemma unsplitFun_splitFun [AddCommGroup R] (x : NRefined R n) :
    unsplitFun (splitFun x) = x := by
  ext k
  unfold unsplitFun
  dsimp
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    simp [splitFun_zero_coord]
  · simp only [hk, ↓reduceIte]
    by_cases hlt : k.val < n
    · simp only [hlt, ↓reduceDIte]
      let k' : Fin (n + 1) := ⟨k.val + 1, by omega⟩
      have hk' : k'.val ≠ 0 := by simp [k']
      change splitFun x k - splitFun x k' = x.coeff k
      rw [splitFun_pos_coord x k hk, splitFun_pos_coord x k' hk']
      have hdiff :
          (∑ i : Fin (n + 1), if k.val ≤ i.val then x.coeff i else 0) =
          x.coeff k + (∑ i : Fin (n + 1), if k'.val ≤ i.val then x.coeff i else 0) := by
        have hpt : ∀ i : Fin (n + 1),
            (if k.val ≤ i.val then x.coeff i else 0) =
            (if i = k then x.coeff i else 0) + (if k'.val ≤ i.val then x.coeff i else 0) := by
          intro i
          by_cases hik : i = k
          · subst hik
            have hnot : ¬ k'.val ≤ i.val := by simp [k']
            simp [hnot]
          · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
            by_cases hle : k.val ≤ i.val
            · have hle' : k'.val ≤ i.val := by simp [k']; omega
              simp [hik, hle, hle']
            · have hnot' : ¬ k'.val ≤ i.val := by simp [k']; omega
              simp [hik, hle, hnot']
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hdiff]
      abel
    · simp only [hlt, ↓reduceDIte]
      have hkn : k.val = n := by omega
      rw [splitFun_pos_coord x k hk, splitFun_zero_coord]
      have hsum : (∑ i : Fin (n + 1), if k.val ≤ i.val then x.coeff i else 0) = x.coeff k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik
          have hnot : ¬ k.val ≤ i.val := by
            intro hle; apply hik; exact Fin.ext (by omega)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      abel

lemma splitFun_injective [AddCommGroup R] : Function.Injective (splitFun (R := R) (n := n)) :=
  Function.LeftInverse.injective unsplitFun_splitFun

/-! ### Exact Ring Operations Directly from Definition 4.1 -/

instance [Zero R] : Zero (NRefined R n) := ⟨⟨fun _ => 0⟩⟩
instance [Zero R] [One R] : One (NRefined R n) := ⟨⟨fun k => if k.val = 0 then 1 else 0⟩⟩
instance [Add R] : Add (NRefined R n) := ⟨fun x y => ⟨fun k => x.coeff k + y.coeff k⟩⟩
instance [Neg R] : Neg (NRefined R n) := ⟨fun x => ⟨fun k => -x.coeff k⟩⟩
instance [Sub R] : Sub (NRefined R n) := ⟨fun x y => ⟨fun k => x.coeff k - y.coeff k⟩⟩

instance [NonUnitalNonAssocSemiring R] : Mul (NRefined R n) :=
  ⟨fun x y =>
    ⟨fun k =>
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if meetIdx i j = k then x.coeff i * y.coeff j else 0⟩⟩

@[simp] lemma zero_coeff [Zero R] (k : Fin (n + 1)) : (0 : NRefined R n).coeff k = 0 := rfl
@[simp] lemma one_coeff [Zero R] [One R] (k : Fin (n + 1)) :
    (1 : NRefined R n).coeff k = if k.val = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff [Add R] (x y : NRefined R n) (k : Fin (n + 1)) :
    (x + y).coeff k = x.coeff k + y.coeff k := rfl
@[simp] lemma neg_coeff [Neg R] (x : NRefined R n) (k : Fin (n + 1)) :
    (-x).coeff k = -x.coeff k := rfl
@[simp] lemma sub_coeff [Sub R] (x y : NRefined R n) (k : Fin (n + 1)) :
    (x - y).coeff k = x.coeff k - y.coeff k := rfl

lemma splitFun_zero [AddCommMonoid R] : splitFun (0 : NRefined R n) = 0 := by
  funext k; simp [splitFun]

lemma splitFun_one [AddCommMonoidWithOne R] : splitFun (1 : NRefined R n) = 1 := by
  funext k
  change (∑ i : Fin (n + 1), if inTail k i then (if i.val = 0 then (1 : R) else 0) else 0) = 1
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [inTail]
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma splitFun_add [AddCommMonoid R] (x y : NRefined R n) :
    splitFun (x + y) = splitFun x + splitFun y := by
  funext k
  change (∑ i : Fin (n + 1), if inTail k i then x.coeff i + y.coeff i else 0) =
    splitFun x k + splitFun y k
  unfold splitFun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma splitFun_neg [AddCommGroup R] (x : NRefined R n) :
    splitFun (-x) = -splitFun x := by
  funext k
  change (∑ i : Fin (n + 1), if inTail k i then -x.coeff i else 0) = -(splitFun x k)
  unfold splitFun
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma splitFun_sub [AddCommGroup R] (x y : NRefined R n) :
    splitFun (x - y) = splitFun x - splitFun y := by
  funext k
  change (∑ i : Fin (n + 1), if inTail k i then x.coeff i - y.coeff i else 0) =
    splitFun x k - splitFun y k
  unfold splitFun
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma splitFun_mul [NonUnitalNonAssocSemiring R] (x y : NRefined R n) :
    splitFun (x * y) = splitFun x * splitFun y := by
  funext k
  change (∑ m : Fin (n + 1), if inTail k m then
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if meetIdx i j = m then x.coeff i * y.coeff j else 0) else 0) =
    splitFun x k * splitFun y k
  have h1 :
      (∑ m : Fin (n + 1), if inTail k m then
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if meetIdx i j = m then x.coeff i * y.coeff j else 0 else 0) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        ∑ m : Fin (n + 1),
          if inTail k m then (if meetIdx i j = m then x.coeff i * y.coeff j else 0) else 0 := by
    have hpush : ∀ m : Fin (n + 1),
        (if inTail k m then
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            if meetIdx i j = m then x.coeff i * y.coeff j else 0 else 0) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          if inTail k m then (if meetIdx i j = m then x.coeff i * y.coeff j else 0) else 0 := by
      intro m; split_ifs <;> simp
    simp_rw [hpush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [h1]
  have h2 : ∀ i j : Fin (n + 1),
      (∑ m : Fin (n + 1),
        if inTail k m then (if meetIdx i j = m then x.coeff i * y.coeff j else 0) else 0) =
      (if inTail k i then x.coeff i else 0) * (if inTail k j then y.coeff j else 0) := by
    intro i j
    rw [Finset.sum_eq_single (meetIdx i j)]
    · by_cases hi : inTail k i <;> by_cases hj : inTail k j <;> simp [inTail_meetIdx, hi, hj]
    · intro m _ hm
      have hne : meetIdx i j ≠ m := Ne.symm hm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h2]
  unfold splitFun
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

instance instRing [Ring R] : Ring (NRefined R n) where
  add_assoc a b c := splitFun_injective (by simp [splitFun_add, add_assoc])
  zero_add a := splitFun_injective (by simp [splitFun_add, splitFun_zero])
  add_zero a := splitFun_injective (by simp [splitFun_add, splitFun_zero])
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := splitFun_injective (by simp [splitFun_add, add_comm])
  neg_add_cancel a := splitFun_injective (by simp [splitFun_add, splitFun_neg, splitFun_zero])
  sub_eq_add_neg a b := splitFun_injective (by simp [splitFun_sub, splitFun_add, splitFun_neg, sub_eq_add_neg])
  mul_assoc a b c := splitFun_injective (by simp [splitFun_mul, mul_assoc])
  zero_mul a := splitFun_injective (by simp [splitFun_mul, splitFun_zero])
  mul_zero a := splitFun_injective (by simp [splitFun_mul, splitFun_zero])
  one_mul a := splitFun_injective (by simp [splitFun_mul, splitFun_one])
  mul_one a := splitFun_injective (by simp [splitFun_mul, splitFun_one])
  left_distrib a b c := splitFun_injective (by simp [splitFun_mul, splitFun_add, left_distrib])
  right_distrib a b c := splitFun_injective (by simp [splitFun_mul, splitFun_add, right_distrib])

instance instCommRing [CommRing R] : CommRing (NRefined R n) where
  mul_comm a b := splitFun_injective (by simp [splitFun_mul, mul_comm])

/-- **Master Splitting Isomorphism:** For ANY ring `R` with unity and ANY `n : ℕ`,
`R_n(I) ≃+* R^{n+1}`. -/
def splitRingEquiv [Ring R] : NRefined R n ≃+* (Fin (n + 1) → R) where
  toFun := splitFun
  invFun := unsplitFun
  left_inv := unsplitFun_splitFun
  right_inv := splitFun_unsplitFun
  map_mul' := splitFun_mul
  map_add' := splitFun_add

lemma splitRingEquiv_apply [Ring R] (x : NRefined R n) :
    splitRingEquiv x = splitFun x := rfl

lemma splitRingEquiv_symm_apply [Ring R] (u : Fin (n + 1) → R) :
    splitRingEquiv.symm u = unsplitFun u := rfl

@[simp] lemma splitFun_zero_apply [AddCommMonoid R] (k : Fin (n + 1)) :
    splitFun (0 : NRefined R n) k = 0 := congrFun splitFun_zero k

@[simp] lemma splitFun_one_apply [AddCommMonoidWithOne R] (k : Fin (n + 1)) :
    splitFun (1 : NRefined R n) k = 1 := congrFun splitFun_one k

@[simp] lemma splitFun_add_apply [AddCommMonoid R] (x y : NRefined R n) (k : Fin (n + 1)) :
    splitFun (x + y) k = splitFun x k + splitFun y k := congrFun (splitFun_add x y) k

@[simp] lemma splitFun_sub_apply [AddCommGroup R] (x y : NRefined R n) (k : Fin (n + 1)) :
    splitFun (x - y) k = splitFun x k - splitFun y k := congrFun (splitFun_sub x y) k

@[simp] lemma splitFun_mul_apply [NonUnitalNonAssocSemiring R] (x y : NRefined R n) (k : Fin (n + 1)) :
    splitFun (x * y) k = splitFun x k * splitFun y k := congrFun (splitFun_mul x y) k

@[simp] lemma splitFun_pow_apply [Ring R] (x : NRefined R n) (m : ℕ) (k : Fin (n + 1)) :
    splitFun (x ^ m) k = splitFun x k ^ m := by
  have h := congrFun (map_pow (splitRingEquiv (R := R) (n := n)) x m) k
  simpa [splitRingEquiv_apply] using h

lemma splitFun_base_elem [Ring R] (r : R) (k : Fin (n + 1)) :
    splitFun (⟨fun j => if j.val = 0 then r else 0⟩ : NRefined R n) k = r := by
  unfold splitFun inTail
  dsimp
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The canonical embedding `R ↪ R_n(I)` sending `r ↦ r · I_0`. -/
def embedBase [Ring R] : R →+* NRefined R n where
  toFun r := ⟨fun k => if k.val = 0 then r else 0⟩
  map_one' := rfl
  map_mul' x y := splitFun_injective (by
    funext k
    rw [splitFun_mul_apply, splitFun_base_elem, splitFun_base_elem, splitFun_base_elem])
  map_zero' := by ext k; simp
  map_add' x y := by
    ext k
    change (if k.val = 0 then x + y else 0) =
      (if k.val = 0 then x else 0) + (if k.val = 0 then y else 0)
    split_ifs <;> simp

@[simp] lemma splitFun_embedBase [Ring R] (r : R) (k : Fin (n + 1)) :
    splitFun (embedBase (n := n) r) k = r :=
  splitFun_base_elem r k

/-- Basis indeterminacies `I_k` (`I_0 = 1`, `I_1, ..., I_n`). -/
def indet [Ring R] (k : Fin (n + 1)) : NRefined R n :=
  ⟨fun i => if i = k then 1 else 0⟩

@[simp] lemma splitFun_indet [Ring R] (k j : Fin (n + 1)) :
    splitFun (indet (R := R) k) j = if inTail j k then 1 else 0 := by
  unfold indet splitFun
  dsimp
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [hik]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma indet_zero [Ring R] : indet (R := R) (n := n) 0 = 1 := by
  ext i
  change (if i = 0 then (1 : R) else 0) = (if i.val = 0 then 1 else 0)
  by_cases h : i = 0
  · subst h; simp
  · have hne : i.val ≠ 0 := fun hv => h (Fin.ext hv)
    simp [h, hne]

lemma indet_mul_indet [Ring R] (i j : Fin (n + 1)) :
    indet (R := R) i * indet j = indet (meetIdx i j) := by
  apply splitFun_injective
  funext k
  rw [splitFun_mul_apply, splitFun_indet, splitFun_indet, splitFun_indet]
  by_cases hi : inTail k i <;> by_cases hj : inTail k j <;> simp [inTail_meetIdx, hi, hj]

/-- Verification of Definition 2.1: in `R(I) = R_1(I)`, `I^2 = I`. -/
theorem neutrosophic_I_sq [Ring R] :
    (indet (R := R) (n := 1) 1) ^ 2 = indet 1 := by
  rw [sq, indet_mul_indet]; rfl

/-- Verification of Definition 3.1: in `R(I_1, I_2) = R_2(I)`,
`I_1^2 = I_1`, `I_2^2 = I_2`, and `I_1 I_2 = I_2 I_1 = I_1`. -/
theorem refined_indet_relations [Ring R] :
    (indet (R := R) (n := 2) 1) ^ 2 = indet 1 ∧
    (indet (R := R) (n := 2) 2) ^ 2 = indet 2 ∧
    indet (R := R) (n := 2) 1 * indet 2 = indet 1 ∧
    indet (R := R) (n := 2) 2 * indet 1 = indet 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sq, indet_mul_indet, meetIdx]

/-! ### `K`-Algebra Structure on `NRefined R n` -/

instance instAlgebra [CommRing K] [CommRing R] [Algebra K R] :
    Algebra K (NRefined R n) :=
  RingHom.toAlgebra ((embedBase (R := R) (n := n)).comp (algebraMap K R))

/-- Canonical `K`-algebra isomorphism `R_n(I) ≃ₐ[K] R^{n+1}`. -/
def splitAlgEquiv [CommRing K] [CommRing R] [Algebra K R] :
    NRefined R n ≃ₐ[K] (Fin (n + 1) → R) :=
  { splitRingEquiv with
    commutes' := fun c => by
      funext k
      exact splitFun_embedBase (algebraMap K R c) k }

/-!
## Section 2: Open Problems (1), (2), and (6) — Group of Units of `R(I)`, `R(I_1, I_2)`, `R_n(I)`
-/

/-- **Open Problem (6):** Exact group isomorphism `U(R_n(I)) ≃* U(R)^{n+1}` for any ring `R`
with unity and any `n : ℕ`. -/
def unitsEquiv [Ring R] : (NRefined R n)ˣ ≃* (Fin (n + 1) → Rˣ) :=
  (Units.mapEquiv splitRingEquiv.toMulEquiv).trans MulEquiv.piUnits

/-- Necessary and sufficient coordinate criterion for invertibility in `R_n(I)`. -/
theorem isUnit_nRefined_iff [Ring R] (x : NRefined R n) :
    IsUnit x ↔ ∀ k : Fin (n + 1), IsUnit (splitFun x k) := by
  rw [← ringEquiv_isUnit_iff splitRingEquiv x, splitRingEquiv_apply]
  exact Pi.isUnit_iff

/-- **Open Problem (1):** Group of units of a neutrosophic ring `R(I) = R_1(I)`:
`U(R(I)) ≃* U(R) × U(R)`. -/
def unitsEquiv_one [Ring R] : (NRefined R 1)ˣ ≃* Rˣ × Rˣ :=
  unitsEquiv.trans
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun _ _ => rfl }

/-- Explicit unit condition for `a + b I ∈ R(I)` (Open Problem 1). -/
theorem isUnit_nRefined_one_iff [Ring R] (a b : R) :
    IsUnit (embedBase (n := 1) a + embedBase (n := 1) b * indet 1) ↔
      IsUnit a ∧ IsUnit (a + b) := by
  rw [isUnit_nRefined_iff]
  have h0 : splitFun (embedBase (n := 1) a + embedBase (n := 1) b * indet 1) 0 = a := by
    simp [inTail]
  have h1 : splitFun (embedBase (n := 1) a + embedBase (n := 1) b * indet 1) 1 = a + b := by
    simp [inTail]
  constructor
  · intro h; exact ⟨h0 ▸ h 0, h1 ▸ h 1⟩
  · rintro ⟨ha, hab⟩ k; fin_cases k
    · simpa [h0] using ha
    · simpa [h1] using hab

/-- Diagonal embedding `U(R) ↪ U(R(I))` (Open Problem 1). -/
def unitsDiagOne [Ring R] : Rˣ →* (NRefined R 1)ˣ :=
  Units.map (embedBase (n := 1)).toMonoidHom

theorem unitsEquiv_one_diag [Ring R] (u : Rˣ) :
    unitsEquiv_one (unitsDiagOne u) = (u, u) := by
  ext <;> simp [unitsEquiv_one, unitsDiagOne, unitsEquiv, splitRingEquiv]

/-- For commutative `R`, the ratio homomorphism `(u_0, u_1) ↦ u_0⁻¹ * u_1` splits
`1 → U(R) → U(R(I)) → U(R) → 1` with exact kernel equal to the diagonal image of `U(R)`. -/
def unitsRatioOne [CommRing R] : (NRefined R 1)ˣ →* Rˣ where
  toFun u := (unitsEquiv_one u).1⁻¹ * (unitsEquiv_one u).2
  map_one' := by simp
  map_mul' u v := by
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, mul_inv]
    rw [mul_assoc, ← mul_assoc ((unitsEquiv_one v).1⁻¹), mul_comm ((unitsEquiv_one v).1⁻¹),
        mul_assoc, ← mul_assoc]

theorem ker_unitsRatioOne_eq_range_diag [CommRing R] :
    (unitsRatioOne (R := R)).ker = (unitsDiagOne (R := R)).range := by
  ext u
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, unitsRatioOne, MonoidHom.coe_mk, OneHom.coe_mk]
  constructor
  · intro h
    have heq : (unitsEquiv_one u).1 = (unitsEquiv_one u).2 := by
      have h' := congrArg ((unitsEquiv_one u).1 * ·) h
      simpa using h'.symm
    refine ⟨(unitsEquiv_one u).1, ?_⟩
    apply unitsEquiv_one.injective
    rw [unitsEquiv_one_diag]
    exact Prod.ext rfl heq
  · rintro ⟨r, rfl⟩
    rw [unitsEquiv_one_diag]
    simp

/-- **Open Problem (2):** Group of units of a refined neutrosophic ring `R(I_1, I_2) = R_2(I)`:
`U(R(I_1, I_2)) ≃* U(R) × U(R) × U(R)`. -/
def unitsEquiv_two [Ring R] : (NRefined R 2)ˣ ≃* Rˣ × Rˣ × Rˣ :=
  unitsEquiv.trans
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun p i =>
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      map_mul' := fun _ _ => rfl }

/-- Explicit unit condition for `a + b I_1 + c I_2 ∈ R(I_1, I_2)` (Open Problem 2). -/
theorem isUnit_nRefined_two_iff [Ring R] (a b c : R) :
    IsUnit (embedBase (n := 2) a + embedBase (n := 2) b * indet 1 + embedBase (n := 2) c * indet 2) ↔
      IsUnit a ∧ IsUnit (a + b + c) ∧ IsUnit (a + c) := by
  rw [isUnit_nRefined_iff]
  set x := embedBase (n := 2) a + embedBase (n := 2) b * indet 1 + embedBase (n := 2) c * indet 2
  have h0 : splitFun x 0 = a := by simp [x, inTail]
  have h1 : splitFun x 1 = a + b + c := by simp [x, inTail]
  have h2 : splitFun x 2 = a + c := by simp [x, inTail]
  constructor
  · intro h; exact ⟨h0 ▸ h 0, h1 ▸ h 1, h2 ▸ h 2⟩
  · rintro ⟨ha, habc, hac⟩ k; fin_cases k
    · simpa [h0] using ha
    · simpa [h1] using habc
    · simpa [h2] using hac

/-!
## Section 3: Open Problem (7) — Necessary and Sufficient Condition for Idempotency in `R_n(I)`
-/

/-- **Open Problem (7):** An element `x ∈ R_n(I)` is idempotent (`x^2 = x`) iff every
splitting coordinate `Φ_n(x)_k` is idempotent in `R`. -/
theorem isIdempotentElem_nRefined_iff [Ring R] (x : NRefined R n) :
    IsIdempotentElem x ↔ ∀ k : Fin (n + 1), IsIdempotentElem (splitFun x k) := by
  unfold IsIdempotentElem
  constructor
  · intro hx k
    have h := congrArg (fun z => splitFun z k) hx
    simpa using h
  · intro h
    apply splitFun_injective
    funext k
    simpa using h k

/-- Explicit bijection between idempotents of `R_n(I)` and `{0, 1}^{n+1}` when `R` is a domain. -/
def idempotentsEquivBool [CommRing R] [IsDomain R] :
    {x : NRefined R n // IsIdempotentElem x} ≃ (Fin (n + 1) → Bool) := by
  classical
  exact
    { toFun := fun x k => decide (splitFun x.1 k = 1)
      invFun := fun b =>
        ⟨unsplitFun (fun k => if b k then (1 : R) else 0),
         (isIdempotentElem_nRefined_iff _).2 fun k => by
           unfold IsIdempotentElem
           rw [splitFun_unsplitFun]
           cases b k <;> simp⟩
      left_inv := fun x => by
        ext1
        apply splitFun_injective
        rw [splitFun_unsplitFun]
        funext k
        have hid := (isIdempotentElem_nRefined_iff x.1).1 x.2 k
        have h01 : splitFun x.1 k = 0 ∨ splitFun x.1 k = 1 := by
          have hfac : splitFun x.1 k * (splitFun x.1 k - 1) = 0 := by
            rw [mul_sub, mul_one, sub_eq_zero]
            exact hid
          rcases mul_eq_zero.1 hfac with h0 | h1
          · left; exact h0
          · right; exact sub_eq_zero.1 h1
        rcases h01 with h0 | h1
        · simp [h0]
        · simp [h1]
      right_inv := fun b => by
        funext k
        dsimp
        rw [splitFun_unsplitFun]
        cases b k <;> simp }

/-- **Open Problem (7) Corollary:** Over any integral domain `R`, `R_n(I)` has exactly `2^{n+1}`
idempotents. -/
theorem card_idempotents_nRefined [CommRing R] [IsDomain R] :
    Nat.card {x : NRefined R n // IsIdempotentElem x} = 2 ^ (n + 1) := by
  rw [Nat.card_congr (idempotentsEquivBool (R := R) (n := n))]
  simp [Nat.card_eq_fintype_card]

/-!
## Section 4: Open Problem (8) — AH-Homomorphisms and `n`-Refined Neutrosophic Ring Structure
-/

/-- Additive AH-endomorphisms of `R_n(I)` (following Sankari–Abobala [27]). -/
@[ext]
structure AHAddEnd (R : Type*) [AddCommGroup R] (n : ℕ) where
  comp : Fin (n + 1) → Module.End ℤ R

namespace AHAddEnd

variable {R : Type*} [AddCommGroup R] {n : ℕ}

def apply (f : AHAddEnd R n) (x : NRefined R n) : NRefined R n :=
  ⟨fun k => f.comp k (x.coeff k)⟩

instance : Zero (AHAddEnd R n) := ⟨⟨0⟩⟩
instance : One (AHAddEnd R n) := ⟨⟨1⟩⟩
instance : Add (AHAddEnd R n) := ⟨fun f g => ⟨f.comp + g.comp⟩⟩
instance : Neg (AHAddEnd R n) := ⟨fun f => ⟨-f.comp⟩⟩
instance : Sub (AHAddEnd R n) := ⟨fun f g => ⟨f.comp - g.comp⟩⟩
instance : Mul (AHAddEnd R n) := ⟨fun f g => ⟨f.comp * g.comp⟩⟩

instance : Ring (AHAddEnd R n) where
  add_assoc a b c := by ext k x; exact add_assoc _ _ _
  zero_add a := by ext k x; exact zero_add _
  add_zero a := by ext k x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by ext k x; exact add_comm _ _
  neg_add_cancel a := by ext k x; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext k x; exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    apply AHAddEnd.ext; funext k; exact mul_assoc (a.comp k) (b.comp k) (c.comp k)
  zero_mul a := by apply AHAddEnd.ext; funext k; exact zero_mul (a.comp k)
  mul_zero a := by apply AHAddEnd.ext; funext k; exact mul_zero (a.comp k)
  one_mul a := by apply AHAddEnd.ext; funext k; exact one_mul (a.comp k)
  mul_one a := by apply AHAddEnd.ext; funext k; exact mul_one (a.comp k)
  left_distrib a b c := by
    apply AHAddEnd.ext; funext k; exact left_distrib (a.comp k) (b.comp k) (c.comp k)
  right_distrib a b c := by
    apply AHAddEnd.ext; funext k; exact right_distrib (a.comp k) (b.comp k) (c.comp k)

/-- **Open Problem (8) Positive Part:** `AHAddEnd R n ≃+* (End_ℤ(R))_n(I)`. -/
def equivNRefined : AHAddEnd R n ≃+* NRefined (Module.End ℤ R) n :=
  ({ toFun := fun f => f.comp
     invFun := fun g => ⟨g⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl
     map_add' := fun _ _ => rfl } : AHAddEnd R n ≃+* (Fin (n + 1) → Module.End ℤ R)).trans
    splitRingEquiv.symm

end AHAddEnd

/-- Coordinatewise application of an `(n+1)`-tuple of ring homomorphisms `R →+* T`. -/
def applyAHRingHom [Ring R] [Ring T] (f : Fin (n + 1) → (R →+* T))
    (x : NRefined R n) : NRefined T n :=
  ⟨fun k => f k (x.coeff k)⟩

lemma embedBase_mul_indet [Ring R] (s : R) (k : Fin (n + 1)) :
    embedBase (n := n) s * indet k = ⟨fun i => if i = k then s else 0⟩ := by
  apply splitFun_injective
  funext j
  rw [splitFun_mul_apply, splitFun_embedBase, splitFun_indet]
  unfold splitFun
  dsimp
  rw [Finset.sum_eq_single k]
  · by_cases hjk : inTail j k <;> simp [hjk]
  · intro i _ hik; simp [hik]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Open Problem (8) Rigidity Lemma:** A ring AH-homomorphism is multiplicative on `R_n(I)`
iff `f_k = f_0` for all `k` (i.e., it is an AHS-homomorphism). -/
theorem applyAHRingHom_isMul_iff [Ring R] [Ring T] (f : Fin (n + 1) → (R →+* T)) :
    (∀ x y : NRefined R n, applyAHRingHom f (x * y) = applyAHRingHom f x * applyAHRingHom f y) ↔
      ∀ k : Fin (n + 1), f k = f 0 := by
  constructor
  · intro hmul k
    ext r
    have h := congrArg (fun z => z.coeff k) (hmul (embedBase r) (indet k))
    have hL : (applyAHRingHom f (embedBase r * indet k)).coeff k = f k r := by
      rw [embedBase_mul_indet]; simp [applyAHRingHom]
    have hR1 : applyAHRingHom f (embedBase r) = embedBase (f 0 r) := by
      ext i
      unfold applyAHRingHom embedBase
      dsimp
      by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0; simp
      · simp [hi]
    have hR2 : applyAHRingHom f (indet k) = indet k := by
      ext i
      unfold applyAHRingHom indet
      dsimp
      by_cases hi : i = k
      · subst hi; simp
      · simp [hi]
    rw [hL, hR1, hR2, embedBase_mul_indet] at h
    simpa using h
  · intro heq x y
    have hsame : ∀ z : NRefined R n,
        splitFun (applyAHRingHom f z) = fun k => f 0 (splitFun z k) := by
      intro z
      funext k
      unfold splitFun applyAHRingHom
      dsimp
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heq i]
      split_ifs <;> simp
    apply splitFun_injective
    funext k
    have hxy := congrFun (hsame (x * y)) k
    have hx := congrFun (hsame x) k
    have hy := congrFun (hsame y) k
    rw [hxy, splitFun_mul_apply, splitFun_mul_apply, hx, hy, map_mul]

/-- **Open Problem (8) Negative Part:** Pointwise addition of ring homomorphisms does not
preserve multiplication over `ℤ`. -/
theorem ringHom_add_not_closed_int :
    ¬ ∃ g : ℤ → ℤ, (∀ x y, g (x * y) = g x * g y) ∧
      ∀ x, g x = (RingHom.id ℤ) x + (RingHom.id ℤ) x := by
  rintro ⟨g, hmul, hadd⟩
  have h1 : g 1 = 2 := by simpa using hadd 1
  have hsq : g (1 * 1) = g 1 * g 1 := hmul 1 1
  rw [one_mul, h1] at hsq
  omega

/-!
## Section 5: Open Problems (3), (4), (5), (9), and (11) — Complete Arithmetic of `ℤ_n(I)`
-/

/-- General Product-Ring Irreducibility Theorem. -/
theorem irreducible_prod_iff {A B : Type*} [CommMonoid A] [CommMonoid B] (p : A × B) :
    Irreducible p ↔ (Irreducible p.1 ∧ IsUnit p.2) ∨ (IsUnit p.1 ∧ Irreducible p.2) := by
  rcases p with ⟨a, b⟩
  constructor
  · intro hp
    have hsplit : (a, b) = (a, (1 : B)) * ((1 : A), b) := by simp
    rcases hp.isUnit_or_isUnit hsplit with hu | hv
    · right
      have ha : IsUnit a := (Prod.isUnit_iff.1 hu).1
      refine ⟨ha, ⟨fun hb => hp.not_isUnit (Prod.isUnit_iff.2 ⟨ha, hb⟩), fun x y hxy => ?_⟩⟩
      have hfac : (a, b) = (a, x) * ((1 : A), y) := Prod.ext (mul_one a).symm hxy
      rcases hp.isUnit_or_isUnit hfac with h1 | h2
      · left; exact (Prod.isUnit_iff.1 h1).2
      · right; exact (Prod.isUnit_iff.1 h2).2
    · left
      have hb : IsUnit b := (Prod.isUnit_iff.1 hv).2
      refine ⟨⟨fun ha => hp.not_isUnit (Prod.isUnit_iff.2 ⟨ha, hb⟩), fun x y hxy => ?_⟩, hb⟩
      have hfac : (a, b) = (x, b) * (y, (1 : B)) := Prod.ext hxy (mul_one b).symm
      rcases hp.isUnit_or_isUnit hfac with h1 | h2
      · left; exact (Prod.isUnit_iff.1 h1).1
      · right; exact (Prod.isUnit_iff.1 h2).1
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · refine ⟨fun h => ha.not_isUnit (Prod.isUnit_iff.1 h).1, fun x y hxy => ?_⟩
      have h1 : a = x.1 * y.1 := congrArg Prod.fst hxy
      have h2 : b = x.2 * y.2 := congrArg Prod.snd hxy
      have hx2 : IsUnit x.2 := isUnit_of_mul_isUnit_left (h2 ▸ hb)
      have hy2 : IsUnit y.2 := isUnit_of_mul_isUnit_right (h2 ▸ hb)
      rcases ha.isUnit_or_isUnit h1 with hx1 | hy1
      · left; exact Prod.isUnit_iff.2 ⟨hx1, hx2⟩
      · right; exact Prod.isUnit_iff.2 ⟨hy1, hy2⟩
    · refine ⟨fun h => hb.not_isUnit (Prod.isUnit_iff.1 h).2, fun x y hxy => ?_⟩
      have h1 : a = x.1 * y.1 := congrArg Prod.fst hxy
      have h2 : b = x.2 * y.2 := congrArg Prod.snd hxy
      have hx1 : IsUnit x.1 := isUnit_of_mul_isUnit_left (h1 ▸ ha)
      have hy1 : IsUnit y.1 := isUnit_of_mul_isUnit_right (h1 ▸ ha)
      rcases hb.isUnit_or_isUnit h2 with hx2 | hy2
      · left; exact Prod.isUnit_iff.2 ⟨hx1, hx2⟩
      · right; exact Prod.isUnit_iff.2 ⟨hy1, hy2⟩

/-- General Pi-Ring Irreducibility Theorem. -/
theorem irreducible_pi_iff {A : Type*} [CommMonoid A] (u : Fin (n + 1) → A) :
    Irreducible u ↔ ∃ k : Fin (n + 1), Irreducible (u k) ∧ ∀ j ≠ k, IsUnit (u j) := by
  constructor
  · intro hu
    have hnot : ¬ ∀ k, IsUnit (u k) := fun h => hu.not_isUnit (Pi.isUnit_iff.2 h)
    push Not at hnot
    rcases hnot with ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · refine ⟨hk, fun x y hxy => ?_⟩
      let v : Fin (n + 1) → A := fun j => if j = k then x else u j
      let w : Fin (n + 1) → A := fun j => if j = k then y else 1
      have hfac : u = v * w := by
        funext j; by_cases hj : j = k <;> simp [v, w, hj, hxy]
      rcases hu.isUnit_or_isUnit hfac with hv | hw
      · left; simpa [v] using Pi.isUnit_iff.1 hv k
      · right; simpa [w] using Pi.isUnit_iff.1 hw k
    · intro j hjk
      let v : Fin (n + 1) → A := fun i => if i = k then u k else 1
      let w : Fin (n + 1) → A := fun i => if i = k then 1 else u i
      have hfac : u = v * w := by
        funext i; by_cases hi : i = k <;> simp [v, w, hi]
      rcases hu.isUnit_or_isUnit hfac with hv | hw
      · exact absurd (by simpa [v] using Pi.isUnit_iff.1 hv k) hk
      · simpa [w, hjk] using Pi.isUnit_iff.1 hw j
  · rintro ⟨k, hk, hrest⟩
    refine ⟨fun h => hk.not_isUnit (Pi.isUnit_iff.1 h k), fun v w hvw => ?_⟩
    have hcoord : ∀ j, u j = v j * w j := fun j => congrFun hvw j
    have hvj : ∀ j ≠ k, IsUnit (v j) := fun j hj =>
      isUnit_of_mul_isUnit_left (hcoord j ▸ hrest j hj)
    have hwj : ∀ j ≠ k, IsUnit (w j) := fun j hj =>
      isUnit_of_mul_isUnit_right (hcoord j ▸ hrest j hj)
    rcases hk.isUnit_or_isUnit (hcoord k) with hvk | hwk
    · left; refine Pi.isUnit_iff.2 fun j => if h : j = k then h ▸ hvk else hvj j h
    · right; refine Pi.isUnit_iff.2 fun j => if h : j = k then h ▸ hwk else hwj j h

/-- General Pi-Ring Prime Classification over `ℤ`. -/
theorem prime_pi_int_iff (u : Fin (n + 1) → ℤ) :
    Prime u ↔ u ≠ 0 ∧ ∃ k : Fin (n + 1), (u k = 0 ∨ Prime (u k)) ∧ ∀ j ≠ k, IsUnit (u j) := by
  constructor
  · intro hp
    refine ⟨hp.ne_zero, ?_⟩
    have hnot : ¬ ∀ k, IsUnit (u k) := fun h => hp.not_isUnit (Pi.isUnit_iff.2 h)
    push Not at hnot
    rcases hnot with ⟨k, hk⟩
    have hrest : ∀ j ≠ k, IsUnit (u j) := by
      intro j hjk
      let v : Fin (n + 1) → ℤ := fun i => if i = k then u k else 1
      let w : Fin (n + 1) → ℤ := fun i => if i = k then 1 else u i
      have hdvd : u ∣ v * w := ⟨1, by funext i; by_cases hi : i = k <;> simp [v, w, hi]⟩
      rcases hp.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hqj : 1 = u j * q j := by simpa [v, hjk] using congrFun hq j
        exact isUnit_iff_exists_inv.2 ⟨q j, hqj.symm⟩
      · have hqk : 1 = u k * q k := by simpa [w] using congrFun hq k
        exact absurd (isUnit_iff_exists_inv.2 ⟨q k, hqk.symm⟩) hk
    refine ⟨k, ?_, hrest⟩
    by_cases h0 : u k = 0
    · left; exact h0
    · right
      refine ⟨h0, hk, fun a b hab => ?_⟩
      let v : Fin (n + 1) → ℤ := fun i => if i = k then a else 0
      let w : Fin (n + 1) → ℤ := fun i => if i = k then b else 0
      have hdvd : u ∣ v * w := by
        rcases hab with ⟨c, hc⟩
        refine ⟨fun i => if i = k then c else 0, ?_⟩
        funext i; by_cases hi : i = k <;> simp [v, w, hi, hc]
      rcases hp.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
      · left; exact ⟨q k, by simpa [v] using congrFun hq k⟩
      · right; exact ⟨q k, by simpa [w] using congrFun hq k⟩
  · rintro ⟨hne, k, hk, hrest⟩
    refine ⟨hne, ?_, ?_⟩
    · intro hu
      have huk : IsUnit (u k) := Pi.isUnit_iff.1 hu k
      rcases hk with h0 | hpk
      · rw [h0] at huk; exact not_isUnit_zero huk
      · exact hpk.not_isUnit huk
    · intro v w ⟨q, hq⟩
      have hcoord : v k * w k = u k * q k := congrFun hq k
      have hdiv_of : ∀ (z : Fin (n + 1) → ℤ), u k ∣ z k → u ∣ z := by
        intro z ⟨c, hc⟩
        refine ⟨fun j => if h : j = k then c else ((hrest j h).unit⁻¹ : ℤˣ) * z j, ?_⟩
        funext j
        by_cases hj : j = k
        · subst hj; simpa using hc
        · simp only [Pi.mul_apply, hj, ↓reduceDIte]
          have hu := hrest j hj
          have hinv : u j * ((hu.unit⁻¹ : ℤˣ) : ℤ) = 1 := by
            have := hu.unit.val_inv
            simpa [IsUnit.unit_spec] using this
          calc z j = 1 * z j := (one_mul _).symm
            _ = (u j * ((hu.unit⁻¹ : ℤˣ) : ℤ)) * z j := by rw [hinv]
            _ = u j * (((hu.unit⁻¹ : ℤˣ) : ℤ) * z j) := by rw [mul_assoc]
      rcases hk with h0 | hpk
      · rw [h0, zero_mul] at hcoord
        rcases mul_eq_zero.1 hcoord with hvk | hwk
        · left; exact hdiv_of v ⟨0, by simp [h0, hvk]⟩
        · right; exact hdiv_of w ⟨0, by simp [h0, hwk]⟩
      · rcases hpk.dvd_or_dvd ⟨q k, hcoord⟩ with hdv | hdw
        · left; exact hdiv_of v hdv
        · right; exact hdiv_of w hdw

/-- **Open Problems (3) & (11) — Exact Classification of ALL Prime Elements in `ℤ_n(I)`.** -/
theorem prime_nRefined_int_iff (x : NRefined ℤ n) :
    Prime x ↔ x ≠ 0 ∧ ∃ k : Fin (n + 1),
      (splitFun x k = 0 ∨ Prime (splitFun x k)) ∧ ∀ j ≠ k, IsUnit (splitFun x j) := by
  rw [← ringEquiv_prime_iff splitRingEquiv x, splitRingEquiv_apply, prime_pi_int_iff]
  have hne : splitFun x ≠ 0 ↔ x ≠ 0 := by
    constructor
    · intro h h0; subst h0; exact h splitFun_zero
    · intro h h0; exact h (splitFun_injective (h0.trans splitFun_zero.symm))
  rw [hne]

/-- **Open Problems (3) & (11) — Exact Classification of ALL Irreducible Elements in `ℤ_n(I)`.** -/
theorem irreducible_nRefined_int_iff (x : NRefined ℤ n) :
    Irreducible x ↔ ∃ k : Fin (n + 1), Prime (splitFun x k) ∧ ∀ j ≠ k, IsUnit (splitFun x j) := by
  rw [← ringEquiv_irreducible_iff splitRingEquiv x, splitRingEquiv_apply, irreducible_pi_iff]
  simp only [irreducible_iff_prime]

/-! ### Multiplicative Norm, Divisibility, Bézout's Identity, and PIR Theorem (Open Problem 9) -/

def normN (x : NRefined ℤ n) : ℤ :=
  ∏ k : Fin (n + 1), splitFun x k

lemma normN_mul (x y : NRefined ℤ n) : normN (x * y) = normN x * normN y := by
  unfold normN
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => splitFun_mul_apply x y k

lemma normN_one : normN (1 : NRefined ℤ n) = 1 := by
  unfold normN; simp

theorem isUnit_iff_natAbs_normN_eq_one (x : NRefined ℤ n) :
    IsUnit x ↔ (normN x).natAbs = 1 := by
  rw [isUnit_nRefined_iff]
  unfold normN
  rw [Int.natAbs_prod, Finset.prod_eq_one_iff]
  simp only [Finset.mem_univ, forall_true_left, Int.isUnit_iff_natAbs_eq]

theorem isRegular_iff_normN_ne_zero (x : NRefined ℤ n) :
    (∀ y : NRefined ℤ n, x * y = 0 → y = 0) ↔ normN x ≠ 0 := by
  unfold normN
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro hreg k _ h0
    let e : NRefined ℤ n := unsplitFun (fun j => if j = k then 1 else 0)
    have hmul : x * e = 0 := by
      apply splitFun_injective
      funext j
      rw [splitFun_mul_apply, splitFun_unsplitFun, splitFun_zero_apply]
      by_cases hj : j = k
      · subst hj; simp [h0]
      · simp [hj]
    have he0 := hreg e hmul
    have h1 := congrArg (fun z => splitFun z k) he0
    simp [e, splitFun_unsplitFun] at h1
  · intro hne y hxy
    apply splitFun_injective
    funext k
    have hk := congrArg (fun z => splitFun z k) hxy
    rw [splitFun_mul_apply, splitFun_zero_apply] at hk
    have hne_k := hne k (Finset.mem_univ k)
    rcases mul_eq_zero.1 hk with hx | hy
    · exact absurd hx hne_k
    · rw [splitFun_zero_apply]; exact hy

/-- **Sharp Norm Characterization of Irreducibles in `ℤ_n(I)` (Open Problems 3, 9, 11):**
`x ∈ ℤ_n(I)` is irreducible iff `|N_n(x)|` is a rational prime. -/
theorem irreducible_iff_prime_natAbs_normN (x : NRefined ℤ n) :
    Irreducible x ↔ (normN x).natAbs.Prime := by
  rw [irreducible_nRefined_int_iff]
  unfold normN
  rw [Int.natAbs_prod]
  constructor
  · rintro ⟨k, hpk, hrest⟩
    rw [Finset.prod_eq_single k]
    · exact Int.prime_iff_natAbs_prime.1 hpk
    · intro j _ hjk
      exact Int.isUnit_iff_natAbs_eq.1 (hrest j hjk)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro hp
    have hne1 : ∃ k ∈ Finset.univ, (splitFun x k).natAbs ≠ 1 := by
      by_contra hall
      push Not at hall
      have h1 : (∏ k : Fin (n + 1), (splitFun x k).natAbs) = 1 :=
        Finset.prod_eq_one hall
      rw [h1] at hp
      exact Nat.not_prime_one hp
    rcases hne1 with ⟨k, _, hk1⟩
    have hsplit_prod : (∏ j : Fin (n + 1), (splitFun x j).natAbs) =
        (splitFun x k).natAbs * ∏ j ∈ Finset.univ.erase k, (splitFun x j).natAbs :=
      (Finset.mul_prod_erase Finset.univ (fun j => (splitFun x j).natAbs) (Finset.mem_univ k)).symm
    rw [hsplit_prod] at hp
    rcases (Nat.prime_mul_iff.1 hp) with ⟨hpk, hrest1⟩ | ⟨_, h1⟩
    · refine ⟨k, Int.prime_iff_natAbs_prime.2 hpk, fun j hjk => ?_⟩
      rw [Int.isUnit_iff_natAbs_eq]
      exact Finset.prod_eq_one_iff.1 hrest1 j (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)
    · exact absurd h1 hk1

def gcdN (a b : NRefined ℤ n) : NRefined ℤ n :=
  unsplitFun (fun k => (Int.gcd (splitFun a k) (splitFun b k) : ℤ))

theorem dvd_nRefined_iff [CommRing R] (a b : NRefined R n) :
    a ∣ b ↔ ∀ k : Fin (n + 1), splitFun a k ∣ splitFun b k := by
  constructor
  · rintro ⟨c, rfl⟩ k
    exact ⟨splitFun c k, splitFun_mul_apply a c k⟩
  · intro h
    choose c hc using h
    refine ⟨unsplitFun c, ?_⟩
    apply splitFun_injective
    funext k
    rw [splitFun_mul_apply, splitFun_unsplitFun]
    exact hc k

theorem gcdN_dvd_left (a b : NRefined ℤ n) : gcdN a b ∣ a := by
  rw [dvd_nRefined_iff]; intro k; simp [gcdN, splitFun_unsplitFun, Int.gcd_dvd_left]

theorem gcdN_dvd_right (a b : NRefined ℤ n) : gcdN a b ∣ b := by
  rw [dvd_nRefined_iff]; intro k; simp [gcdN, splitFun_unsplitFun, Int.gcd_dvd_right]

theorem dvd_gcdN {d a b : NRefined ℤ n} (ha : d ∣ a) (hb : d ∣ b) : d ∣ gcdN a b := by
  rw [dvd_nRefined_iff] at ha hb ⊢
  intro k
  simp only [gcdN, splitFun_unsplitFun]
  rw [← Int.natAbs_dvd_natAbs]
  simpa [Int.gcd] using Nat.dvd_gcd (Int.natAbs_dvd_natAbs.2 (ha k)) (Int.natAbs_dvd_natAbs.2 (hb k))

theorem bezout_nRefined_int (a b : NRefined ℤ n) :
    ∃ u v : NRefined ℤ n, u * a + v * b = gcdN a b := by
  refine ⟨unsplitFun (fun k => Int.gcdA (splitFun a k) (splitFun b k)),
          unsplitFun (fun k => Int.gcdB (splitFun a k) (splitFun b k)), ?_⟩
  apply splitFun_injective
  funext k
  rw [splitFun_add_apply, splitFun_mul_apply, splitFun_mul_apply,
      splitFun_unsplitFun, splitFun_unsplitFun]
  simp only [gcdN, splitFun_unsplitFun]
  have h := Int.gcd_eq_gcd_ab (splitFun a k) (splitFun b k)
  linarith

instance isPrincipalIdealRing_nRefined_int : IsPrincipalIdealRing (NRefined ℤ n) := by
  have : IsPrincipalIdealRing (Fin (n + 1) → ℤ) := isPrincipalIdealRing_pi (n + 1)
  exact isPrincipalIdealRing_of_ringEquiv splitRingEquiv

/-! ### Open Problem (5): Exact Status of the Fundamental Theorem of Arithmetic in `ℤ_n(I)` -/

theorem fta_fails_zero_divisor (hn : 1 ≤ n) :
    let i1 : NRefined ℤ n := indet ⟨1, by omega⟩
    i1 ≠ 0 ∧ ¬ ∃ (u : (NRefined ℤ n)ˣ) (s : Multiset (NRefined ℤ n)),
      (∀ q ∈ s, Irreducible q) ∧ (u : NRefined ℤ n) * s.prod = i1 := by
  intro i1
  constructor
  · intro h0
    have h1 := congrArg (fun z => z.coeff ⟨1, by omega⟩) h0
    simp [i1, indet] at h1
  · rintro ⟨u, s, hs, heq⟩
    have hnorm_i1 : normN i1 = 0 := by
      unfold normN
      apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1)))
      simp [i1, inTail]
    have hnorm_ne : ∀ (t : Multiset (NRefined ℤ n)), (∀ q ∈ t, Irreducible q) → normN t.prod ≠ 0 := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _; simp [normN_one]
      | cons a t ih =>
        intro ht
        rw [Multiset.prod_cons, normN_mul]
        have ha : normN a ≠ 0 := by
          have hp := (irreducible_iff_prime_natAbs_normN a).1 (ht a (Multiset.mem_cons_self a t))
          intro h0; rw [h0] at hp; exact Nat.not_prime_zero hp
        exact mul_ne_zero ha (ih fun q hq => ht q (Multiset.mem_cons_of_mem hq))
    have hu_ne : normN (u : NRefined ℤ n) ≠ 0 := by
      have h1 := (isUnit_iff_natAbs_normN_eq_one (u : NRefined ℤ n)).1 u.isUnit
      intro h0; rw [h0] at h1; simp at h1
    have hprod_ne : normN ((u : NRefined ℤ n) * s.prod) ≠ 0 := by
      rw [normN_mul]; exact mul_ne_zero hu_ne (hnorm_ne s hs)
    rw [heq] at hprod_ne
    exact hprod_ne hnorm_i1

theorem prime_factorization_not_unique (hn : 1 ≤ n) :
    let e : NRefined ℤ n := unsplitFun (fun k => if k = 0 then 0 else 1)
    Prime e ∧ e * e = e ∧
      ∀ p : ℕ, p.Prime →
        let πp : NRefined ℤ n := unsplitFun (fun k => if k = 0 then (p : ℤ) else 1)
        Prime πp ∧ e * πp = e := by
  intro e
  have he_ne : e ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z => splitFun z ⟨1, by omega⟩) h0
    have hne0 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [e, splitFun_unsplitFun, hne0] at h1
  have he_prime : Prime e := by
    rw [prime_nRefined_int_iff]
    refine ⟨he_ne, 0, Or.inl (by simp [e, splitFun_unsplitFun]), fun j hj => ?_⟩
    simp [e, splitFun_unsplitFun, hj]
  refine ⟨he_prime, ?_, ?_⟩
  · apply splitFun_injective; funext k
    rw [splitFun_mul_apply, splitFun_unsplitFun]
    by_cases hk : k = 0 <;> simp [hk]
  · intro p hp πp
    constructor
    · rw [prime_nRefined_int_iff]
      refine ⟨?_, 0, Or.inr ?_, fun j hj => ?_⟩
      · intro h0
        have h1 := congrArg (fun z => splitFun z ⟨1, by omega⟩) h0
        have hne0 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [πp, splitFun_unsplitFun, hne0] at h1
      · simp only [πp, splitFun_unsplitFun, ↓reduceIte]
        exact Int.prime_iff_natAbs_prime.2 (by simpa using hp)
      · simp [πp, splitFun_unsplitFun, hj]
    · apply splitFun_injective; funext k
      rw [splitFun_mul_apply, splitFun_unsplitFun, splitFun_unsplitFun]
      by_cases hk : k = 0 <;> simp [hk]

def coordPrime (k : Fin (n + 1)) (p : ℕ) : NRefined ℤ n :=
  unsplitFun (fun j => if j = k then (p : ℤ) else 1)

lemma coordPrime_irreducible (k : Fin (n + 1)) {p : ℕ} (hp : p.Prime) :
    Irreducible (coordPrime (n := n) k p) := by
  rw [irreducible_nRefined_int_iff]
  refine ⟨k, ?_, fun j hjk => ?_⟩
  · simp [coordPrime, splitFun_unsplitFun, Int.prime_iff_natAbs_prime, hp]
  · simp [coordPrime, splitFun_unsplitFun, hjk]

theorem restricted_fta_regular_exists (x : NRefined ℤ n) (hx : normN x ≠ 0) :
    ∃ (u : (NRefined ℤ n)ˣ) (s : Multiset (NRefined ℤ n)),
      (∀ q ∈ s, Irreducible q) ∧ (u : NRefined ℤ n) * s.prod = x := by
  have hcoord_ne : ∀ k : Fin (n + 1), splitFun x k ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.1 hx k (Finset.mem_univ k)
  let s_k : Fin (n + 1) → Multiset (NRefined ℤ n) := fun k =>
    ((splitFun x k).natAbs.primeFactorsList.map (coordPrime k) : Multiset (NRefined ℤ n))
  let s : Multiset (NRefined ℤ n) := ∑ k : Fin (n + 1), s_k k
  have hs_irr : ∀ q ∈ s, Irreducible q := by
    intro q hq
    rw [Multiset.mem_sum] at hq
    rcases hq with ⟨k, _, hqk⟩
    simp only [s_k, Multiset.mem_coe, List.mem_map] at hqk
    rcases hqk with ⟨p, hp, rfl⟩
    exact coordPrime_irreducible k (Nat.prime_of_mem_primeFactorsList hp)
  have hprod_sk : ∀ k j : Fin (n + 1),
      splitFun (s_k k).prod j = if j = k then ((splitFun x k).natAbs : ℤ) else 1 := by
    intro k j
    have haux : ∀ (L : List ℕ),
        splitFun ((L.map (coordPrime (n := n) k) : Multiset (NRefined ℤ n)).prod) j =
          if j = k then (L.prod : ℤ) else 1 := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.map_cons, Multiset.prod_coe, List.prod_cons, splitFun_mul_apply]
        rw [← Multiset.prod_coe, ih]
        simp only [coordPrime, splitFun_unsplitFun, List.prod_cons, Nat.cast_mul]
        by_cases hj : j = k <;> simp [hj]
    rw [haux]
    by_cases hj : j = k
    · subst hj
      simp [Nat.prod_primeFactorsList (Int.natAbs_ne_zero.2 (hcoord_ne j))]
    · simp [hj]
  have hprod_s : ∀ j : Fin (n + 1), splitFun s.prod j = ((splitFun x j).natAbs : ℤ) := by
    intro j
    have hmul : splitFun s.prod j = ∏ k : Fin (n + 1), splitFun (s_k k).prod j := by
      change (splitRingEquiv (Finset.univ.sum s_k).prod) j = _
      rw [Multiset.prod_sum, map_prod, Finset.prod_apply]
      rfl
    rw [hmul]
    simp_rw [hprod_sk]
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
  let signVec : Fin (n + 1) → ℤ := fun k => if 0 ≤ splitFun x k then 1 else -1
  have hsign_unit : IsUnit (unsplitFun signVec) := by
    rw [isUnit_nRefined_iff]
    intro k
    rw [splitFun_unsplitFun]
    by_cases h0 : 0 ≤ splitFun x k <;> simp [signVec, h0]
  refine ⟨hsign_unit.unit, s, hs_irr, ?_⟩
  apply splitFun_injective
  funext j
  rw [splitFun_mul_apply, IsUnit.unit_spec, splitFun_unsplitFun, hprod_s j]
  by_cases h0 : 0 ≤ splitFun x j
  · simp only [signVec, h0, ↓reduceIte, one_mul]
    exact Int.natAbs_of_nonneg h0
  · simp only [signVec, h0, ↓reduceIte, neg_mul, one_mul]
    have hlt : splitFun x j < 0 := lt_of_not_ge h0
    have habs : ((splitFun x j).natAbs : ℤ) = -(splitFun x j) := by omega
    rw [habs, neg_neg]

theorem restricted_fta_regular_unique (s₁ s₂ : Multiset (NRefined ℤ n))
    (h₁ : ∀ q ∈ s₁, Irreducible q) (h₂ : ∀ q ∈ s₂, Irreducible q)
    (u₁ u₂ : (NRefined ℤ n)ˣ)
    (heq : (u₁ : NRefined ℤ n) * s₁.prod = (u₂ : NRefined ℤ n) * s₂.prod) :
    ∀ (k : Fin (n + 1)) (p : ℕ), p.Prime →
      (by classical exact (s₁.filter (fun q => Associated q (coordPrime k p))).card) =
      (by classical exact (s₂.filter (fun q => Associated q (coordPrime k p))).card) := by
  classical
  intro k p hp
  have hcoord_eq : (splitFun s₁.prod k).natAbs = (splitFun s₂.prod k).natAbs := by
    have h := congrArg (fun z => (splitFun z k).natAbs) heq
    simp only [splitFun_mul_apply, Int.natAbs_mul] at h
    have hu1 : (splitFun (u₁ : NRefined ℤ n) k).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.1 ((isUnit_nRefined_iff _).1 u₁.isUnit k)
    have hu2 : (splitFun (u₂ : NRefined ℤ n) k).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.1 ((isUnit_nRefined_iff _).1 u₂.isUnit k)
    simpa [hu1, hu2] using h
  have hcount : ∀ (s : Multiset (NRefined ℤ n)), (∀ q ∈ s, Irreducible q) →
      (s.filter (fun q => Associated q (coordPrime k p))).card =
        (splitFun s.prod k).natAbs.factorization p := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha_irr := hs a (Multiset.mem_cons_self a s)
      have hs_irr : ∀ q ∈ s, Irreducible q := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.filter_cons, Multiset.prod_cons, splitFun_mul_apply, Int.natAbs_mul]
      have ha_ne : (splitFun a k).natAbs ≠ 0 := by
        rcases (irreducible_nRefined_int_iff a).1 ha_irr with ⟨j, hpj, hrest⟩
        by_cases hjk : k = j
        · subst hjk; exact Int.natAbs_ne_zero.2 hpj.ne_zero
        · rw [Int.isUnit_iff_natAbs_eq.1 (hrest k hjk)]; omega
      have hs_ne : (splitFun s.prod k).natAbs ≠ 0 := by
        have hrec : ∀ (t : Multiset (NRefined ℤ n)), (∀ q ∈ t, Irreducible q) →
            (splitFun t.prod k).natAbs ≠ 0 := by
          intro t
          induction t using Multiset.induction_on with
          | empty => intro _; simp
          | cons b t iht =>
            intro ht
            rw [Multiset.prod_cons, splitFun_mul_apply, Int.natAbs_mul]
            refine mul_ne_zero ?_ (iht fun q hq => ht q (Multiset.mem_cons_of_mem hq))
            rcases (irreducible_nRefined_int_iff b).1 (ht b (Multiset.mem_cons_self b t)) with ⟨j, hpj, hrest⟩
            by_cases hjk : k = j
            · subst hjk; exact Int.natAbs_ne_zero.2 hpj.ne_zero
            · rw [Int.isUnit_iff_natAbs_eq.1 (hrest k hjk)]; omega
        exact hrec s hs_irr
      rw [Nat.factorization_mul ha_ne hs_ne, Finsupp.add_apply, ← ih hs_irr]
      have hassoc : Associated a (coordPrime k p) ↔ (splitFun a k).natAbs = p := by
        rcases (irreducible_nRefined_int_iff a).1 ha_irr with ⟨j, hpj, hrest⟩
        constructor
        · rintro ⟨w, hw⟩
          have hwk := congrArg (fun z => (splitFun z k).natAbs) hw
          rw [splitFun_mul_apply, Int.natAbs_mul,
              Int.isUnit_iff_natAbs_eq.1 ((isUnit_nRefined_iff _).1 w.isUnit k),
              mul_one] at hwk
          simpa [coordPrime, splitFun_unsplitFun] using hwk
        · intro hkp
          have hjk : j = k := by
            by_contra hne
            have h1 := Int.isUnit_iff_natAbs_eq.1 (hrest k (Ne.symm hne))
            rw [hkp] at h1
            exact hp.ne_one h1
          subst hjk
          let w0 : Fin (n + 1) → ℤ := fun i =>
            if hi : i = j then (if 0 ≤ splitFun a j then 1 else -1)
            else ((hrest i hi).unit⁻¹ : ℤˣ)
          have hw_unit : IsUnit (unsplitFun w0) := by
            rw [isUnit_nRefined_iff]
            intro i
            rw [splitFun_unsplitFun]
            by_cases hi : i = j
            · simp only [w0, hi, ↓reduceDIte]
              split_ifs <;> simp
            · simp only [w0, hi, ↓reduceDIte]
              exact (hrest i hi).unit⁻¹.isUnit
          refine ⟨hw_unit.unit, ?_⟩
          apply splitFun_injective
          funext i
          rw [splitFun_mul_apply, IsUnit.unit_spec, splitFun_unsplitFun]
          simp only [coordPrime, splitFun_unsplitFun]
          by_cases hi : i = j
          · subst hi
            simp only [w0, ↓reduceDIte, ↓reduceIte]
            by_cases h0 : 0 ≤ splitFun a i
            · simp only [h0, ↓reduceIte, mul_one]
              rw [← hkp, Int.natAbs_of_nonneg h0]
            · simp only [h0, ↓reduceIte, mul_neg, mul_one]
              have hlt : splitFun a i < 0 := lt_of_not_ge h0
              omega
          · simp only [w0, hi, ↓reduceDIte, ↓reduceIte]
            have hu := hrest i hi
            have hinv : splitFun a i * ((hu.unit⁻¹ : ℤˣ) : ℤ) = 1 := by
              have := hu.unit.val_inv
              simpa [IsUnit.unit_spec] using this
            exact hinv
      by_cases hmem : Associated a (coordPrime k p)
      · simp only [hmem, ↓reduceIte, Multiset.card_add, Multiset.card_singleton,
                   hassoc.1 hmem, hp.factorization_self]
      · simp only [hmem, ↓reduceIte]
        have hne_p : (splitFun a k).natAbs ≠ p := fun h => hmem (hassoc.2 h)
        have hfac0 : (splitFun a k).natAbs.factorization p = 0 := by
          rcases (irreducible_nRefined_int_iff a).1 ha_irr with ⟨j, hpj, hrest⟩
          by_cases hjk : k = j
          · subst hjk
            have hpk : (splitFun a k).natAbs.Prime := Int.prime_iff_natAbs_prime.1 hpj
            rw [hpk.factorization, Finsupp.single_apply]
            simp only [hne_p, ↓reduceIte]
          · rw [Int.isUnit_iff_natAbs_eq.1 (hrest k hjk), Nat.factorization_one, Finsupp.zero_apply]
        simp [hfac0]
  rw [hcount s₁ h₁, hcount s₂ h₂, hcoord_eq]

/-! ### Open Problems (4) & (11): Generalized Euler's Theorem in `ℤ(I_1, I_2)` and `ℤ_n(I)` -/

def totientN (m : NRefined ℤ n) : ℕ :=
  ∏ k : Fin (n + 1), (splitFun m k).natAbs.totient

def totientAllN (m : NRefined ℤ n) : ℕ :=
  ∏ k : Fin (n + 1), if splitFun m k = 0 then 2 else (splitFun m k).natAbs.totient

def lcmTotientN (m : NRefined ℤ n) : ℕ :=
  Finset.univ.lcm (fun k : Fin (n + 1) => (splitFun m k).natAbs.totient)

lemma int_euler_dvd (a m : ℤ) (hcop : Int.gcd a m = 1) (hm : m ≠ 0) :
    m ∣ a ^ m.natAbs.totient - 1 := by
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.2 hm
  have : NeZero m.natAbs := ⟨Nat.ne_of_gt hm_pos⟩
  have hunit : IsUnit (a : ZMod m.natAbs) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    have hg : Int.gcd (m.natAbs : ℤ) a = 1 := by
      rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]; exact hcop
    exact Int.isCoprime_iff_gcd_eq_one.2 hg
  have hcard : Fintype.card (ZMod m.natAbs)ˣ = m.natAbs.totient := ZMod.card_units_eq_totient m.natAbs
  have h1 : hunit.unit ^ m.natAbs.totient = 1 := by
    rw [← hcard]; exact pow_card_eq_one
  have hpow : (a : ZMod m.natAbs) ^ m.natAbs.totient = 1 := by
    have hv : ((hunit.unit ^ m.natAbs.totient : (ZMod m.natAbs)ˣ) : ZMod m.natAbs) = 1 := by
      rw [h1]; rfl
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hv
    exact hv
  have hz : ((a ^ m.natAbs.totient - 1 : ℤ) : ZMod m.natAbs) = 0 := by
    push_cast; rw [hpow, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  exact Int.natAbs_dvd.1 hz

lemma int_dvd_pow_sub_one_of_dvd {a m : ℤ} {e f : ℕ} (h : m ∣ a ^ e - 1) (hef : e ∣ f) :
    m ∣ a ^ f - 1 := by
  rcases hef with ⟨r, rfl⟩
  rw [pow_mul]
  exact dvd_trans h (sub_one_dvd_pow_sub_one (a ^ e) r)

theorem euler_theorem_nRefined_all (m a : NRefined ℤ n)
    (hcop : ∀ k : Fin (n + 1), Int.gcd (splitFun a k) (splitFun m k) = 1) :
    m ∣ a ^ totientAllN m - 1 := by
  rw [dvd_nRefined_iff]
  intro k
  rw [splitFun_sub_apply, splitFun_pow_apply, splitFun_one_apply]
  have hdvd_exp : (if splitFun m k = 0 then 2 else (splitFun m k).natAbs.totient) ∣ totientAllN m :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  by_cases hm0 : splitFun m k = 0
  · simp only [hm0, ↓reduceIte] at hdvd_exp
    have ha1 : (splitFun a k).natAbs = 1 := by
      have hc := hcop k; rw [hm0, Int.gcd_zero_right] at hc; exact hc
    have hsq : (splitFun a k) ^ 2 - 1 = 0 := by
      rcases Int.natAbs_eq_iff.1 ha1 with h1 | h1 <;> norm_num [h1]
    exact int_dvd_pow_sub_one_of_dvd (by rw [hsq]; exact dvd_zero _) hdvd_exp
  · simp only [hm0, ↓reduceIte] at hdvd_exp
    exact int_dvd_pow_sub_one_of_dvd (int_euler_dvd _ _ (hcop k) hm0) hdvd_exp

theorem euler_theorem_nRefined_regular (m a : NRefined ℤ n) (hm : normN m ≠ 0)
    (hcop : ∀ k : Fin (n + 1), Int.gcd (splitFun a k) (splitFun m k) = 1) :
    m ∣ a ^ lcmTotientN m - 1 ∧ m ∣ a ^ totientN m - 1 := by
  have hm_ne : ∀ k : Fin (n + 1), splitFun m k ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.1 hm k (Finset.mem_univ k)
  constructor
  · rw [dvd_nRefined_iff]
    intro k
    rw [splitFun_sub_apply, splitFun_pow_apply, splitFun_one_apply]
    exact int_dvd_pow_sub_one_of_dvd (int_euler_dvd _ _ (hcop k) (hm_ne k))
      (Finset.dvd_lcm (Finset.mem_univ k))
  · have heq : totientAllN m = totientN m := by
      unfold totientAllN totientN
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [hm_ne k]
    rw [← heq]
    exact euler_theorem_nRefined_all m a hcop

theorem naive_euler_counterexample :
    let m : NRefined ℤ 2 := unsplitFun ![2, 5, 4]
    let a : NRefined ℤ 2 := unsplitFun ![1, 2, 3]
    (∀ k, Int.gcd (splitFun a k) (splitFun m k) = 1) ∧
    (m.coeff 0).natAbs.totient = 1 ∧
    ¬ (m ∣ a ^ (m.coeff 0).natAbs.totient - 1) := by
  intro m a
  have hmc0 : m.coeff 0 = 2 := by simp [m, unsplitFun]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [a, m, splitFun_unsplitFun] <;> decide
  · simp [hmc0]
  · rw [hmc0]
    intro hdvd
    rw [dvd_nRefined_iff] at hdvd
    have h1 := hdvd 1
    rw [splitFun_sub_apply, splitFun_pow_apply, splitFun_one_apply] at h1
    simp [a, m, splitFun_unsplitFun] at h1

/-!
## Section 6: Open Problem (10) — Diophantine & Pell's Equation Algorithm in `ℤ_n(I)`
-/

theorem linear_diophantine_nRefined_iff (A B C : NRefined ℤ n) :
    (∃ X Y : NRefined ℤ n, A * X + B * Y = C) ↔ gcdN A B ∣ C := by
  constructor
  · rintro ⟨X, Y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (gcdN_dvd_left A B) X)
                  (dvd_mul_of_dvd_left (gcdN_dvd_right A B) Y)
  · rintro ⟨Q, rfl⟩
    rcases bezout_nRefined_int A B with ⟨U, V, hUV⟩
    refine ⟨U * Q, V * Q, ?_⟩
    calc A * (U * Q) + B * (V * Q) = (U * A + V * B) * Q := by ring
      _ = gcdN A B * Q := by rw [hUV]

theorem pell_nRefined_iff (D X Y : NRefined ℤ n) :
    X ^ 2 - D * Y ^ 2 = 1 ↔
      ∀ k : Fin (n + 1), splitFun X k ^ 2 - splitFun D k * splitFun Y k ^ 2 = 1 := by
  constructor
  · intro h k
    have hk := congrArg (fun z => splitFun z k) h
    simpa using hk
  · intro h
    apply splitFun_injective
    funext k
    simpa using h k

theorem classical_pell_infinite_iff (d : ℤ) :
    Set.Infinite {p : ℤ × ℤ | p.1 ^ 2 - d * p.2 ^ 2 = 1} ↔
      d = 0 ∨ (0 < d ∧ ¬ IsSquare d) := by
  constructor
  · intro hinf
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hd0, hle_or_sq⟩
    have hfin : Set.Finite {p : ℤ × ℤ | p.1 ^ 2 - d * p.2 ^ 2 = 1} := by
      by_cases hneg : d < 0
      · have hsub : {p : ℤ × ℤ | p.1 ^ 2 - d * p.2 ^ 2 = 1} ⊆
            ({(-1, 0), (1, 0), (0, -1), (0, 1)} : Set (ℤ × ℤ)) := by
          rintro ⟨x, y⟩ hxy
          change x ^ 2 - d * y ^ 2 = 1 at hxy
          have h1 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
          have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
          have hx_bnd : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          have hy_bnd : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          have hx_cases : x = -1 ∨ x = 0 ∨ x = 1 := by omega
          have hy_cases : y = -1 ∨ y = 0 ∨ y = 1 := by omega
          rcases hx_cases with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl | rfl <;>
            simp_all
        exact (Set.toFinite _).subset hsub
      · have hpos : 0 < d := by omega
        obtain ⟨m, rfl⟩ := hle_or_sq hpos
        have hsub : {p : ℤ × ℤ | p.1 ^ 2 - (m * m) * p.2 ^ 2 = 1} ⊆
            ({(-1, 0), (1, 0)} : Set (ℤ × ℤ)) := by
          rintro ⟨x, y⟩ hxy
          change x ^ 2 - (m * m) * y ^ 2 = 1 at hxy
          have hm0 : m ≠ 0 := by rintro rfl; simp at hpos
          have hfac : (x - m * y) * (x + m * y) = 1 := by linarith
          have h1 : x - m * y = 1 ∨ x - m * y = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hfac
          rcases h1 with h | h
          · have h2 : x + m * y = 1 := by nlinarith
            have hmy : m * y = 0 := by linarith
            have hy0 : y = 0 := (mul_eq_zero.1 hmy).resolve_left hm0
            have hx1 : x = 1 := by linarith
            simp [hx1, hy0]
          · have h2 : x + m * y = -1 := by nlinarith
            have hmy : m * y = 0 := by linarith
            have hy0 : y = 0 := (mul_eq_zero.1 hmy).resolve_left hm0
            have hx1 : x = -1 := by linarith
            simp [hx1, hy0]
        exact (Set.toFinite _).subset hsub
    exact hinf hfin
  · rintro (rfl | ⟨hpos, hnsq⟩)
    · refine Set.infinite_of_injective_forall_mem (f := fun v : ℤ => (1, v))
        (fun _ _ h => (Prod.mk.inj h).2) (fun v => by simp)
    · obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hpos hnsq
      refine Set.infinite_of_injective_forall_mem
        (f := fun k : ℤ => ((a ^ k).x, (a ^ k).y)) ?_ (fun k => (a ^ k).prop)
      intro k₁ k₂ hk
      have hsol : a ^ k₁ = a ^ k₂ := Pell.Solution₁.ext (Prod.mk.inj hk).1 (Prod.mk.inj hk).2
      have h1 : a ^ (k₁ - k₂) = 1 := by rw [zpow_sub, hsol, mul_inv_cancel]
      exact sub_eq_zero.1 ((ha.zpow_eq_one_iff (k₁ - k₂)).1 h1)

theorem pell_nRefined_infinite_iff (D : NRefined ℤ n) :
    Set.Infinite {p : NRefined ℤ n × NRefined ℤ n | p.1 ^ 2 - D * p.2 ^ 2 = 1} ↔
      ∃ k : Fin (n + 1), splitFun D k = 0 ∨ (0 < splitFun D k ∧ ¬ IsSquare (splitFun D k)) := by
  let S := {p : NRefined ℤ n × NRefined ℤ n | p.1 ^ 2 - D * p.2 ^ 2 = 1}
  let T : Fin (n + 1) → Set (ℤ × ℤ) := fun k => {q : ℤ × ℤ | q.1 ^ 2 - splitFun D k * q.2 ^ 2 = 1}
  let e : S ≃ (∀ k : Fin (n + 1), T k) :=
    { toFun := fun p k => ⟨(splitFun p.1.1 k, splitFun p.1.2 k), (pell_nRefined_iff D _ _).1 p.2 k⟩
      invFun := fun f =>
        ⟨(unsplitFun (fun k => (f k).1.1), unsplitFun (fun k => (f k).1.2)),
         (pell_nRefined_iff D _ _).2 fun k => by
           simp only [splitFun_unsplitFun]; exact (f k).2⟩
      left_inv := fun ⟨⟨X, Y⟩, _⟩ => by
        ext1; exact Prod.ext (unsplitFun_splitFun X) (unsplitFun_splitFun Y)
      right_inv := fun f => by
        funext k; ext1; simp [splitFun_unsplitFun] }
  rw [show Set.Infinite S ↔ Infinite S from Set.infinite_coe_iff.symm, e.infinite_iff]
  constructor
  · intro hinf
    by_contra hnot
    push Not at hnot
    have hfin_all : ∀ k : Fin (n + 1), Finite (T k) := fun k => by
      have hfin : (T k).Finite := by
        by_contra hinfk
        rcases (classical_pell_infinite_iff _).1 hinfk with h0 | ⟨hpos, hnsq⟩
        · exact (hnot k).1 h0
        · exact hnsq ((hnot k).2 hpos)
      exact Set.finite_coe_iff.2 hfin
    exact not_finite (∀ k : Fin (n + 1), T k)
  · rintro ⟨k, hk⟩
    have hinfk : Infinite (T k) :=
      Set.infinite_coe_iff.2 ((classical_pell_infinite_iff _).2 hk)
    have hne : ∀ j : Fin (n + 1), Nonempty (T j) := fun j => ⟨⟨(1, 0), by simp [T]⟩⟩
    let base : ∀ j : Fin (n + 1), T j := fun j => Classical.arbitrary (T j)
    refine Infinite.of_injective
      (fun (x : T k) (j : Fin (n + 1)) => if h : j = k then h ▸ x else base j) ?_
    intro x y hxy
    have h := congrFun hxy k
    simpa using h

/-!
## Section 9 (inside `NRefined`): Open Problems (22), (23), (24) — Algebraic & Integral Elements
-/

lemma splitFun_aeval [CommRing K] [CommRing R] [Algebra K R]
    (x : NRefined R n) (P : K[X]) (k : Fin (n + 1)) :
    splitFun (Polynomial.aeval x P) k = Polynomial.aeval (splitFun x k) P := by
  let ev : (Fin (n + 1) → R) →ₐ[K] R := Pi.evalAlgHom K (fun _ => R) k
  have h1 := Polynomial.aeval_algHom_apply (ev.comp (splitAlgEquiv (K := K) (R := R) (n := n)).toAlgHom) x P
  simpa [ev, splitAlgEquiv, splitRingEquiv] using h1.symm

theorem isAlgebraic_nRefined_iff_of_domain [CommRing K] [IsDomain K] [CommRing R] [Algebra K R]
    (x : NRefined R n) :
    IsAlgebraic K x ↔ ∀ k : Fin (n + 1), IsAlgebraic K (splitFun x k) := by
  constructor
  · rintro ⟨P, hP0, hPx⟩ k
    refine ⟨P, hP0, ?_⟩
    rw [← splitFun_aeval, hPx, splitFun_zero_apply]
  · intro hall
    choose P hP0 hPx using hall
    refine ⟨∏ k : Fin (n + 1), P k, ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.2 fun k _ => hP0 k
    · apply splitFun_injective
      funext k
      rw [splitFun_aeval, splitFun_zero_apply, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (hPx k)

theorem isIntegral_nRefined_iff [CommRing K] [CommRing R] [Algebra K R] (x : NRefined R n) :
    IsIntegral K x ↔ ∀ k : Fin (n + 1), IsIntegral K (splitFun x k) := by
  constructor
  · rintro ⟨P, hPmon, hPx⟩ k
    refine ⟨P, hPmon, ?_⟩
    rw [← Polynomial.aeval_def] at hPx ⊢
    rw [← splitFun_aeval, hPx, splitFun_zero_apply]
  · intro hall
    choose P hPmon hPx using hall
    refine ⟨∏ k : Fin (n + 1), P k, ?_, ?_⟩
    · exact Polynomial.monic_prod_of_monic _ _ fun k _ => hPmon k
    · rw [← Polynomial.aeval_def]
      apply splitFun_injective
      funext k
      rw [splitFun_aeval, splitFun_zero_apply, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [Polynomial.aeval_def]
      exact hPx k

theorem isIntegral_nRefined_iff_coeff [CommRing K] [CommRing R] [Algebra K R] (x : NRefined R n) :
    IsIntegral K x ↔ ∀ k : Fin (n + 1), IsIntegral K (x.coeff k) := by
  rw [isIntegral_nRefined_iff]
  constructor
  · intro h k
    have hrec : x.coeff k = (unsplitFun (splitFun x)).coeff k := by rw [unsplitFun_splitFun]
    rw [hrec]
    unfold unsplitFun
    dsimp
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; exact h 0
    · simp only [hk, ↓reduceIte]
      by_cases hlt : k.val < n
      · simp only [hlt, ↓reduceDIte]; exact (h k).sub (h ⟨k.val + 1, by omega⟩)
      · simp only [hlt, ↓reduceDIte]; exact (h k).sub (h 0)
  · intro h k
    unfold splitFun
    refine Finset.sum_induction _ (fun y => IsIntegral K y) (fun _ _ ha hb => ha.add hb)
      isIntegral_zero fun i _ => ?_
    by_cases hi : inTail k i
    · simp only [hi, ↓reduceIte]; exact h i
    · simp only [hi, ↓reduceIte]; exact isIntegral_zero

theorem isAlgebraic_nRefined_iff_coeff_of_field [Field K] [CommRing R] [Algebra K R]
    (x : NRefined R n) :
    IsAlgebraic K x ↔ ∀ k : Fin (n + 1), IsAlgebraic K (x.coeff k) := by
  simp only [isAlgebraic_iff_isIntegral]
  exact isIntegral_nRefined_iff_coeff x

theorem minpoly_nRefined_dvd_iff [Field K] [CommRing R] [Algebra K R]
    (x : NRefined R n) (P : K[X]) :
    Polynomial.aeval x P = 0 ↔ ∀ k : Fin (n + 1), minpoly K (splitFun x k) ∣ P := by
  constructor
  · intro hP k
    have hk : Polynomial.aeval (splitFun x k) P = 0 := by
      rw [← splitFun_aeval, hP, splitFun_zero_apply]
    exact minpoly.dvd K (splitFun x k) hk
  · intro hdvd
    apply splitFun_injective
    funext k
    rw [splitFun_aeval, splitFun_zero_apply]
    rcases hdvd k with ⟨Q, rfl⟩
    rw [map_mul, minpoly.aeval, zero_mul]

theorem isIntegral_nRefined_over_base [CommRing R] (x : NRefined R n) :
    IsIntegral R x := by
  refine ⟨∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C (splitFun x k)), ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  · rw [← Polynomial.aeval_def]
    apply splitFun_injective
    funext k
    rw [splitFun_aeval, splitFun_zero_apply, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp

theorem algebraic_counterexample_zero_divisors :
    let u0 : (ZMod 6)[X] := Polynomial.C 2 * Polynomial.X
    let u1 : (ZMod 6)[X] := Polynomial.C 3 * Polynomial.X
    let x : NRefined ((ZMod 6)[X]) 1 := unsplitFun ![u0, u1]
    IsAlgebraic (ZMod 6) u0 ∧ IsAlgebraic (ZMod 6) u1 ∧ ¬ IsAlgebraic (ZMod 6) x := by
  intro u0 u1 x
  have hpow2 : ∀ k : ℕ, (2 : ZMod 6) ^ (k + 1) = 2 ∨ (2 : ZMod 6) ^ (k + 1) = 4 := by
    intro k
    induction k with
    | zero => left; decide
    | succ k ih =>
      rcases ih with h2 | h4
      · right; rw [pow_succ, h2]; decide
      · left; rw [pow_succ, h4]; decide
  have hpow3 : ∀ k : ℕ, (3 : ZMod 6) ^ (k + 1) = 3 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ, ih]; decide
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Polynomial.C 3 * Polynomial.X, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun P => P.coeff 1) h0
      simp at hc
      exact (by decide : (3 : ZMod 6) ≠ 0) hc
    · simp only [u0, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change (Polynomial.C 3 * (Polynomial.C 2 * Polynomial.X) : (ZMod 6)[X]) = 0
      rw [← mul_assoc, ← map_mul]
      have h6 : (3 : ZMod 6) * 2 = 0 := by decide
      simp [h6]
  · refine ⟨Polynomial.C 2 * Polynomial.X, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun P => P.coeff 1) h0
      simp at hc
      exact (by decide : (2 : ZMod 6) ≠ 0) hc
    · simp only [u1, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X) : (ZMod 6)[X]) = 0
      rw [← mul_assoc, ← map_mul]
      have h6 : (2 : ZMod 6) * 3 = 0 := by decide
      simp [h6]
  · rintro ⟨P, hP0, hPx⟩
    have h0 : Polynomial.aeval u0 P = 0 := by
      have h := congrArg (fun z => splitFun z 0) hPx
      rw [splitFun_aeval, splitFun_zero_apply] at h
      simpa [x, splitFun_unsplitFun] using h
    have h1 : Polynomial.aeval u1 P = 0 := by
      have h := congrArg (fun z => splitFun z 1) hPx
      rw [splitFun_aeval, splitFun_zero_apply] at h
      simpa [x, splitFun_unsplitFun] using h
    apply hP0
    ext m
    have heval : ∀ (c : ZMod 6) (Q : (ZMod 6)[X]),
        (Polynomial.aeval (Polynomial.C c * Polynomial.X) Q).coeff m = Q.coeff m * c ^ m := by
      intro c Q
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [map_add, Polynomial.coeff_add, ihp, ihq, add_mul]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Polynomial.algebraMap_eq,
          mul_pow, ← mul_assoc, ← map_pow, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp [hmk]
    have hc0 : P.coeff m * (2 : ZMod 6) ^ m = 0 := by
      have hm := congrArg (fun Q : (ZMod 6)[X] => Q.coeff m) h0
      rw [heval] at hm; simpa using hm
    have hc1 : P.coeff m * (3 : ZMod 6) ^ m = 0 := by
      have hm := congrArg (fun Q : (ZMod 6)[X] => Q.coeff m) h1
      rw [heval] at hm; simpa using hm
    cases m with
    | zero => simpa using hc0
    | succ m' =>
      rw [hpow3 m'] at hc1
      rcases hpow2 m' with h2 | h4
      · rw [h2] at hc0
        have hsub : P.coeff (m' + 1) * ((3 : ZMod 6) - 2) = 0 := by
          rw [mul_sub, hc1, hc0, sub_self]
        have h32 : (3 : ZMod 6) - 2 = 1 := by decide
        rw [h32, mul_one] at hsub
        exact hsub
      · rw [h4] at hc0
        have hsub : P.coeff (m' + 1) * ((4 : ZMod 6) - 3) = 0 := by
          rw [mul_sub, hc0, hc1, sub_self]
        have h43 : (4 : ZMod 6) - 3 = 1 := by decide
        rw [h43, mul_one] at hsub
        exact hsub

end NRefined

/-!
## Section 7: Definitions 5.1–5.5 & Open Problems (12)–(17) — Neutrosophic Complex Rings
-/

/-- The Gaussian / complex extension `C(R) = R[i]/(i^2 + 1) = {a + bi | a, b ∈ R}`. -/
@[ext]
structure ComplexExt (R : Type*) where
  re : R
  im : R
deriving DecidableEq

namespace ComplexExt

variable {R : Type*}

instance [Zero R] : Zero (ComplexExt R) := ⟨⟨0, 0⟩⟩
instance [Zero R] [One R] : One (ComplexExt R) := ⟨⟨1, 0⟩⟩
instance [Add R] : Add (ComplexExt R) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance [Neg R] : Neg (ComplexExt R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance [Sub R] : Sub (ComplexExt R) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance [Add R] [Sub R] [Mul R] : Mul (ComplexExt R) :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] lemma zero_re [Zero R] : (0 : ComplexExt R).re = 0 := rfl
@[simp] lemma zero_im [Zero R] : (0 : ComplexExt R).im = 0 := rfl
@[simp] lemma one_re [Zero R] [One R] : (1 : ComplexExt R).re = 1 := rfl
@[simp] lemma one_im [Zero R] [One R] : (1 : ComplexExt R).im = 0 := rfl
@[simp] lemma add_re [Add R] (z w : ComplexExt R) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im [Add R] (z w : ComplexExt R) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re [Neg R] (z : ComplexExt R) : (-z).re = -z.re := rfl
@[simp] lemma neg_im [Neg R] (z : ComplexExt R) : (-z).im = -z.im := rfl
@[simp] lemma sub_re [Sub R] (z w : ComplexExt R) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im [Sub R] (z w : ComplexExt R) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re [Add R] [Sub R] [Mul R] (z w : ComplexExt R) :
    (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im [Add R] [Sub R] [Mul R] (z w : ComplexExt R) :
    (z * w).im = z.re * w.im + z.im * w.re := rfl

instance instCommRing [CommRing R] : CommRing (ComplexExt R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

@[simp] lemma natCast_re [CommRing R] (k : ℕ) : ((k : ComplexExt R)).re = (k : R) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] lemma natCast_im [CommRing R] (k : ℕ) : ((k : ComplexExt R)).im = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] lemma intCast_re [CommRing R] (k : ℤ) : ((k : ComplexExt R)).re = (k : R) := by
  cases k with
  | ofNat m => simp
  | negSucc m => simp

@[simp] lemma intCast_im [CommRing R] (k : ℤ) : ((k : ComplexExt R)).im = 0 := by
  cases k with
  | ofNat m => simp
  | negSucc m => simp

@[simp] lemma ofNat_re [CommRing R] (k : ℕ) [k.AtLeastTwo] :
    (ofNat(k) : ComplexExt R).re = ofNat(k) := by
  rw [← Nat.cast_ofNat (R := ComplexExt R) (n := k), ← Nat.cast_ofNat (R := R) (n := k)]
  exact natCast_re (OfNat.ofNat k)

@[simp] lemma ofNat_im [CommRing R] (k : ℕ) [k.AtLeastTwo] :
    (ofNat(k) : ComplexExt R).im = 0 := by
  rw [← Nat.cast_ofNat (R := ComplexExt R) (n := k)]
  exact natCast_im (OfNat.ofNat k)

instance [Fintype R] : Fintype (ComplexExt R) :=
  Fintype.ofEquiv (R × R)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun z => (z.re, z.im)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma card_eq [Fintype R] : Fintype.card (ComplexExt R) = Fintype.card R * Fintype.card R := by
  have e : ComplexExt R ≃ R × R :=
    { toFun := fun z => (z.re, z.im)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]

/-- Imaginary unit `i ∈ C(R)` satisfying `i^2 = -1`. -/
def iUnit [Zero R] [One R] : ComplexExt R := ⟨0, 1⟩

@[simp] lemma iUnit_re [Zero R] [One R] : (iUnit (R := R)).re = 0 := rfl
@[simp] lemma iUnit_im [Zero R] [One R] : (iUnit (R := R)).im = 1 := rfl

@[simp] lemma iUnit_sq [CommRing R] : (iUnit (R := R)) ^ 2 = -1 := by
  ext <;> simp [sq]

/-- Multiplicative norm `N(a + bi) = a^2 + b^2 ∈ R`. -/
def norm [CommRing R] (z : ComplexExt R) : R := z.re ^ 2 + z.im ^ 2

lemma norm_mul [CommRing R] (z w : ComplexExt R) : norm (z * w) = norm z * norm w := by
  simp only [norm, mul_re, mul_im]; ring

/-- **Universal Norm Criterion for Units in `C(R)`:** `a + bi ∈ U(C(R)) ↔ a^2 + b^2 ∈ U(R)`. -/
theorem isUnit_iff_norm [CommRing R] (z : ComplexExt R) :
    IsUnit z ↔ IsUnit (norm z) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : norm (u : ComplexExt R) * norm ((u⁻¹ : (ComplexExt R)ˣ) : ComplexExt R) = 1 := by
      rw [← norm_mul, Units.mul_inv]; simp [norm]
    rw [hu] at h1
    exact isUnit_iff_exists_inv.2 ⟨norm ((u⁻¹ : (ComplexExt R)ˣ) : ComplexExt R), h1⟩
  · rintro ⟨v, hv⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨((v⁻¹ : Rˣ) : R) * z.re, -(((v⁻¹ : Rˣ) : R) * z.im)⟩, ?_⟩
    have hmul : norm z * ((v⁻¹ : Rˣ) : R) = 1 := by
      rw [← hv]; exact Units.mul_inv v
    ext
    · simp only [mul_re, one_re]
      calc z.re * (((v⁻¹ : Rˣ) : R) * z.re) - z.im * -(((v⁻¹ : Rˣ) : R) * z.im)
          = (z.re ^ 2 + z.im ^ 2) * ((v⁻¹ : Rˣ) : R) := by ring
        _ = norm z * ((v⁻¹ : Rˣ) : R) := rfl
        _ = 1 := hmul
    · simp only [mul_im, one_im]; ring

/-- Canonical isomorphism `C(ℝ) ≃+* ℂ`. -/
def realEquiv : ComplexExt ℝ ≃+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl
  map_mul' z w := Complex.ext (by simp) (by simp)
  map_add' z w := Complex.ext (by simp) (by simp)

/-- Canonical isomorphism `C(ℤ) ≃+* GaussianInt`. -/
def intEquiv : ComplexExt ℤ ≃+* GaussianInt where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl
  map_mul' z w := by ext <;> (simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; try ring)
  map_add' z w := by ext <;> simp

/-- `C(ℚ) = ℚ(i)` is a field. -/
instance instFieldRat : Field (ComplexExt ℚ) where
  inv z := ⟨z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)⟩
  inv_zero := by ext <;> simp
  mul_inv_cancel z hz := by
    have hnorm : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
      intro h0
      have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      exact hz (ComplexExt.ext hre him)
    ext
    · simp only [mul_re, one_re]; field_simp; ring
    · simp only [mul_im, one_im]; field_simp; ring
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg ComplexExt.re h; simp at this⟩
  nnqsmul := _
  qsmul := _

end ComplexExt

/-- The neutrosophic complex ring `C(R ∪ I) = {a + bI + ci + dIi | a, b, c, d ∈ R}`. -/
@[ext]
structure NComplex (R : Type*) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq

namespace NComplex

variable {R : Type*}

instance [Zero R] : Zero (NComplex R) := ⟨⟨0, 0, 0, 0⟩⟩
instance [Zero R] [One R] : One (NComplex R) := ⟨⟨1, 0, 0, 0⟩⟩
instance [Add R] : Add (NComplex R) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance [Neg R] : Neg (NComplex R) :=
  ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance [Sub R] : Sub (NComplex R) :=
  ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance [Add R] [Sub R] [Mul R] : Mul (NComplex R) :=
  ⟨fun x y =>
    ⟨x.a * y.a - x.c * y.c,
     x.a * y.b + x.b * y.a + x.b * y.b - x.c * y.d - x.d * y.c - x.d * y.d,
     x.a * y.c + x.c * y.a,
     x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + x.b * y.d + x.d * y.b⟩⟩

@[simp] lemma zero_a [Zero R] : (0 : NComplex R).a = 0 := rfl
@[simp] lemma zero_b [Zero R] : (0 : NComplex R).b = 0 := rfl
@[simp] lemma zero_c [Zero R] : (0 : NComplex R).c = 0 := rfl
@[simp] lemma zero_d [Zero R] : (0 : NComplex R).d = 0 := rfl
@[simp] lemma one_a [Zero R] [One R] : (1 : NComplex R).a = 1 := rfl
@[simp] lemma one_b [Zero R] [One R] : (1 : NComplex R).b = 0 := rfl
@[simp] lemma one_c [Zero R] [One R] : (1 : NComplex R).c = 0 := rfl
@[simp] lemma one_d [Zero R] [One R] : (1 : NComplex R).d = 0 := rfl
@[simp] lemma add_a [Add R] (x y : NComplex R) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b [Add R] (x y : NComplex R) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c [Add R] (x y : NComplex R) : (x + y).c = x.c + y.c := rfl
@[simp] lemma add_d [Add R] (x y : NComplex R) : (x + y).d = x.d + y.d := rfl
@[simp] lemma neg_a [Neg R] (x : NComplex R) : (-x).a = -x.a := rfl
@[simp] lemma neg_b [Neg R] (x : NComplex R) : (-x).b = -x.b := rfl
@[simp] lemma neg_c [Neg R] (x : NComplex R) : (-x).c = -x.c := rfl
@[simp] lemma neg_d [Neg R] (x : NComplex R) : (-x).d = -x.d := rfl
@[simp] lemma sub_a [Sub R] (x y : NComplex R) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b [Sub R] (x y : NComplex R) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c [Sub R] (x y : NComplex R) : (x - y).c = x.c - y.c := rfl
@[simp] lemma sub_d [Sub R] (x y : NComplex R) : (x - y).d = x.d - y.d := rfl
@[simp] lemma mul_a [Add R] [Sub R] [Mul R] (x y : NComplex R) :
    (x * y).a = x.a * y.a - x.c * y.c := rfl
@[simp] lemma mul_b [Add R] [Sub R] [Mul R] (x y : NComplex R) :
    (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b - x.c * y.d - x.d * y.c - x.d * y.d := rfl
@[simp] lemma mul_c [Add R] [Sub R] [Mul R] (x y : NComplex R) :
    (x * y).c = x.a * y.c + x.c * y.a := rfl
@[simp] lemma mul_d [Add R] [Sub R] [Mul R] (x y : NComplex R) :
    (x * y).d = x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b + x.b * y.d + x.d * y.b := rfl

instance instCommRing [CommRing R] : CommRing (NComplex R) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  mul_comm x y := by ext <;> simp <;> ring

/-- **Canonical Splitting Isomorphism:** `Θ_R : C(R ∪ I) ≃+* C(R) × C(R)`. -/
def splitEquiv [CommRing R] : NComplex R ≃+* ComplexExt R × ComplexExt R where
  toFun x := (⟨x.a, x.c⟩, ⟨x.a + x.b, x.c + x.d⟩)
  invFun p := ⟨p.1.re, p.2.re - p.1.re, p.1.im, p.2.im - p.1.im⟩
  left_inv x := by ext <;> dsimp <;> ring
  right_inv p := by rcases p with ⟨⟨a1, c1⟩, ⟨a2, c2⟩⟩; ext <;> dsimp <;> ring
  map_mul' x y := by
    apply Prod.ext <;> (ext <;> simp <;> ring)
  map_add' x y := by
    apply Prod.ext <;> (ext <;> simp <;> ring)

/-- The indeterminacy element `I ∈ C(R ∪ I)`. -/
def elemI [Zero R] [One R] : NComplex R := ⟨0, 1, 0, 0⟩

/-- **Open Problem (12):** `C(⟨ℤ ∪ I⟩)` is NEVER a Smarandache ring. -/
theorem nComplexInt_not_smarandache :
    ¬ ∃ (F : Set (NComplex ℤ)) (e : NComplex ℤ),
      e ∈ F ∧ e ≠ 0 ∧ e * e = e ∧
      (∀ x ∈ F, ∀ y ∈ F, x + y ∈ F) ∧
      (∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = e) := by
  rintro ⟨F, e, heF, he0, hesq, hadd, hinv⟩
  have h2eF : e + e ∈ F := hadd e heF e heF
  let p := splitEquiv e
  have hpsq : p * p = p := by simpa [p] using congrArg splitEquiv hesq
  have hp0 : p ≠ 0 := fun h => he0 (splitEquiv.injective (by simpa [p] using h))
  have h1sq : p.1 * p.1 = p.1 := congrArg Prod.fst hpsq
  have h2sq : p.2 * p.2 = p.2 := congrArg Prod.snd hpsq
  have hdom : ∀ z : ComplexExt ℤ, z * z = z → z = 0 ∨ z = 1 := by
    intro z hz
    have hgi : ComplexExt.intEquiv z * (ComplexExt.intEquiv z - 1) = 0 := by
      rw [mul_sub, mul_one, ← map_mul, hz, sub_self]
    rcases mul_eq_zero.1 hgi with h0 | h1
    · left; exact ComplexExt.intEquiv.injective (by simpa using h0)
    · right; exact ComplexExt.intEquiv.injective (by simpa using sub_eq_zero.1 h1)
  have h2e_ne : e + e ≠ 0 := by
    intro h0
    have hp2 := congrArg splitEquiv h0
    rw [map_add, map_zero] at hp2
    have hsum1 : p.1 + p.1 = 0 := congrArg Prod.fst hp2
    have hsum2 : p.2 + p.2 = 0 := congrArg Prod.snd hp2
    have hre1 : p.1.re = 0 := by have := congrArg ComplexExt.re hsum1; simp at this; omega
    have him1 : p.1.im = 0 := by have := congrArg ComplexExt.im hsum1; simp at this; omega
    have hre2 : p.2.re = 0 := by have := congrArg ComplexExt.re hsum2; simp at this; omega
    have him2 : p.2.im = 0 := by have := congrArg ComplexExt.im hsum2; simp at this; omega
    exact hp0 (Prod.ext (ComplexExt.ext hre1 him1) (ComplexExt.ext hre2 him2))
  rcases hinv (e + e) h2eF h2e_ne with ⟨y, _, hy⟩
  have hpy := congrArg splitEquiv hy
  rw [map_mul, map_add] at hpy
  rcases hdom p.1 h1sq with h10 | h11
  · rcases hdom p.2 h2sq with h20 | h21
    · exact hp0 (Prod.ext h10 h20)
    · have h2y : (p.2 + p.2) * (splitEquiv y).2 = p.2 := congrArg Prod.snd hpy
      rw [h21] at h2y
      have hre := congrArg ComplexExt.re h2y
      simp at hre; omega
  · have h1y : (p.1 + p.1) * (splitEquiv y).1 = p.1 := congrArg Prod.fst hpy
    rw [h11] at h1y
    have hre := congrArg ComplexExt.re h1y
    simp at hre; omega

/-! ### Polynomial Ring Splitting `(A × B)[X] ≃+* A[X] × B[X]` (Open Problems 13–16) -/

def polyProdEquiv {A B : Type*} [CommRing A] [CommRing B] :
    (A × B)[X] ≃+* A[X] × B[X] where
  toFun P := (P.map (RingHom.fst A B), P.map (RingHom.snd A B))
  invFun fg :=
    ⟨Finsupp.onFinset (fg.1.support ∪ fg.2.support)
      (fun k => (fg.1.coeff k, fg.2.coeff k))
      (fun k hk => by
        rw [Finset.mem_union, Polynomial.mem_support_iff, Polynomial.mem_support_iff]
        by_contra h
        push Not at h
        exact hk (Prod.ext h.1 h.2))⟩
  left_inv P := by
    ext k
    · change (P.map (RingHom.fst A B)).coeff k = (P.coeff k).1
      rw [Polynomial.coeff_map]; rfl
    · change (P.map (RingHom.snd A B)).coeff k = (P.coeff k).2
      rw [Polynomial.coeff_map]; rfl
  right_inv fg := by
    apply Prod.ext <;> (ext k; simp [Polynomial.coeff_map])
  map_mul' P Q := Prod.ext (Polynomial.map_mul _) (Polynomial.map_mul _)
  map_add' P Q := Prod.ext (Polynomial.map_add _) (Polynomial.map_add _)

def realSplitEquiv : NComplex ℝ ≃+* ℂ × ℂ :=
  splitEquiv.trans (RingEquiv.prodCongr ComplexExt.realEquiv ComplexExt.realEquiv)

def intSplitEquiv : NComplex ℤ ≃+* GaussianInt × GaussianInt :=
  splitEquiv.trans (RingEquiv.prodCongr ComplexExt.intEquiv ComplexExt.intEquiv)

def polyRealEquiv : (NComplex ℝ)[X] ≃+* ℂ[X] × ℂ[X] :=
  (Polynomial.mapEquiv realSplitEquiv).trans polyProdEquiv

def polyRatEquiv : (NComplex ℚ)[X] ≃+* (ComplexExt ℚ)[X] × (ComplexExt ℚ)[X] :=
  (Polynomial.mapEquiv (splitEquiv (R := ℚ))).trans polyProdEquiv

def polyIntEquiv : (NComplex ℤ)[X] ≃+* GaussianInt[X] × GaussianInt[X] :=
  (Polynomial.mapEquiv intSplitEquiv).trans polyProdEquiv

lemma polyRealEquiv_fst (P : (NComplex ℝ)[X]) :
    (polyRealEquiv P).1 = P.map ((RingHom.fst ℂ ℂ).comp realSplitEquiv.toRingHom) := by
  change (P.map realSplitEquiv.toRingHom).map (RingHom.fst ℂ ℂ) = _
  rw [Polynomial.map_map]

lemma polyRealEquiv_snd (P : (NComplex ℝ)[X]) :
    (polyRealEquiv P).2 = P.map ((RingHom.snd ℂ ℂ).comp realSplitEquiv.toRingHom) := by
  change (P.map realSplitEquiv.toRingHom).map (RingHom.snd ℂ ℂ) = _
  rw [Polynomial.map_map]

theorem irreducible_complex_poly_iff (f : ℂ[X]) :
    Irreducible f ↔ f.natDegree = 1 := by
  constructor
  · intro hf
    have hpos : 0 < f.degree := by
      by_contra hle
      push Not at hle
      rcases eq_or_ne f 0 with rfl | hne
      · exact hf.ne_zero rfl
      · have hdeg0 : f.degree = 0 := le_antisymm hle (Polynomial.zero_le_degree_iff.2 hne)
        exact hf.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 hdeg0)
    obtain ⟨r, hr⟩ := Complex.exists_root hpos
    rcases Polynomial.dvd_iff_isRoot.2 hr with ⟨q, hq⟩
    rcases hf.isUnit_or_isUnit hq with hlin | hq_unit
    · have h0 := Polynomial.isUnit_iff_degree_eq_zero.1 hlin
      rw [Polynomial.degree_X_sub_C] at h0
      exact absurd h0 (by decide)
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
      have hqne : q ≠ 0 := hq_unit.ne_zero
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hqne,
          Polynomial.natDegree_X_sub_C, hq0]
  · intro h1
    have hne : f ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
    exact Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hne, h1]; rfl)

/-- **Open Problem (13) — Complete Classification of Irreducible Polynomials in `C(ℝ ∪ I)[X]`.** -/
theorem irreducible_nComplexReal_poly_iff (P : (NComplex ℝ)[X]) :
    Irreducible P ↔
      ((polyRealEquiv P).1.natDegree = 1 ∧ IsUnit (polyRealEquiv P).2) ∨
      (IsUnit (polyRealEquiv P).1 ∧ (polyRealEquiv P).2.natDegree = 1) := by
  rw [← ringEquiv_irreducible_iff polyRealEquiv P, NRefined.irreducible_prod_iff,
      irreducible_complex_poly_iff, irreducible_complex_poly_iff]

theorem nComplexReal_has_irreducible :
    let P : (NComplex ℝ)[X] := Polynomial.C (1 - elemI) * Polynomial.X + Polynomial.C elemI
    Irreducible P := by
  intro P
  rw [irreducible_nComplexReal_poly_iff]
  left
  have h1 : (polyRealEquiv P).1 = Polynomial.X := by
    rw [polyRealEquiv_fst]
    simp only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    have hc1 : ((RingHom.fst ℂ ℂ).comp realSplitEquiv.toRingHom) (1 - elemI) = 1 :=
      Complex.ext (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
                  (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
    have hc2 : ((RingHom.fst ℂ ℂ).comp realSplitEquiv.toRingHom) elemI = 0 :=
      Complex.ext (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
                  (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
    rw [hc1, hc2]; simp
  have h2 : (polyRealEquiv P).2 = 1 := by
    rw [polyRealEquiv_snd]
    simp only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    have hc1 : ((RingHom.snd ℂ ℂ).comp realSplitEquiv.toRingHom) (1 - elemI) = 0 :=
      Complex.ext (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
                  (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
    have hc2 : ((RingHom.snd ℂ ℂ).comp realSplitEquiv.toRingHom) elemI = 1 :=
      Complex.ext (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
                  (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
    rw [hc1, hc2]; simp
  rw [h1, h2]
  exact ⟨Polynomial.natDegree_X, isUnit_one⟩

theorem nComplexReal_X_reducible :
    let P₁ : (NComplex ℝ)[X] := Polynomial.C (1 - elemI) * Polynomial.X + Polynomial.C elemI
    let P₂ : (NComplex ℝ)[X] := Polynomial.C elemI * Polynomial.X + Polynomial.C (1 - elemI)
    P₁ * P₂ = Polynomial.X ∧ ¬ Irreducible (Polynomial.X : (NComplex ℝ)[X]) := by
  intro P₁ P₂
  have h1a : ((RingHom.fst ℂ ℂ).comp realSplitEquiv.toRingHom) (1 - elemI) = 1 :=
    Complex.ext (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
                (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
  have h1b : ((RingHom.fst ℂ ℂ).comp realSplitEquiv.toRingHom) elemI = 0 :=
    Complex.ext (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
                (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
  have h2a : ((RingHom.snd ℂ ℂ).comp realSplitEquiv.toRingHom) (1 - elemI) = 0 :=
    Complex.ext (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
                (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
  have h2b : ((RingHom.snd ℂ ℂ).comp realSplitEquiv.toRingHom) elemI = 1 :=
    Complex.ext (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
                (by simp [realSplitEquiv, splitEquiv, ComplexExt.realEquiv, elemI])
  have hmul : P₁ * P₂ = Polynomial.X := by
    apply polyRealEquiv.injective
    apply Prod.ext
    · rw [map_mul, Prod.fst_mul, polyRealEquiv_fst, polyRealEquiv_fst, polyRealEquiv_fst]
      simp only [P₁, P₂, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, h1a, h1b]
      simp
    · rw [map_mul, Prod.snd_mul, polyRealEquiv_snd, polyRealEquiv_snd, polyRealEquiv_snd]
      simp only [P₁, P₂, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, h2a, h2b]
      simp
  refine ⟨hmul, ?_⟩
  rw [irreducible_nComplexReal_poly_iff, polyRealEquiv_fst, polyRealEquiv_snd]
  simp only [Polynomial.map_X]
  rintro (⟨_, hu⟩ | ⟨hu, _⟩) <;>
    exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)

theorem nComplexReal_no_monic_irreducible (P : (NComplex ℝ)[X]) (hmon : P.Monic) :
    ¬ Irreducible P := by
  rw [irreducible_nComplexReal_poly_iff, polyRealEquiv_fst, polyRealEquiv_snd]
  have hd1 : (P.map ((RingHom.fst ℂ ℂ).comp realSplitEquiv.toRingHom)).natDegree = P.natDegree :=
    hmon.natDegree_map _
  have hd2 : (P.map ((RingHom.snd ℂ ℂ).comp realSplitEquiv.toRingHom)).natDegree = P.natDegree :=
    hmon.natDegree_map _
  rintro (⟨hdeg, hu⟩ | ⟨hu, hdeg⟩)
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega

theorem nComplexReal_irreducible_natDegree_eq_one (P : (NComplex ℝ)[X]) (hP : Irreducible P) :
    P.natDegree = 1 := by
  have hcoeff_iff : ∀ k, P.coeff k = 0 ↔
      (polyRealEquiv P).1.coeff k = 0 ∧ (polyRealEquiv P).2.coeff k = 0 := by
    intro k
    rw [polyRealEquiv_fst, polyRealEquiv_snd, Polynomial.coeff_map, Polynomial.coeff_map]
    change P.coeff k = 0 ↔ (realSplitEquiv (P.coeff k)).1 = 0 ∧ (realSplitEquiv (P.coeff k)).2 = 0
    constructor
    · intro h; rw [h, map_zero]; exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hb⟩; exact realSplitEquiv.injective (by rw [map_zero]; exact Prod.ext ha hb)
  have hle : P.natDegree ≤ 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff_iff]
    rcases (irreducible_nComplexReal_poly_iff P).1 hP with ⟨hd1, hu2⟩ | ⟨hu1, hd2⟩
    · have hd2 : (polyRealEquiv P).2.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
      exact ⟨Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
             Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
    · have hd1 : (polyRealEquiv P).1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
      exact ⟨Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
             Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
  have hne0 : P.coeff 1 ≠ 0 := by
    intro h0
    rcases (hcoeff_iff 1).1 h0 with ⟨h1, h2⟩
    rcases (irreducible_nComplexReal_poly_iff P).1 hP with ⟨hd1, _⟩ | ⟨_, hd2⟩
    · have hlc : (polyRealEquiv P).1.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (by
        intro hz; rw [hz, Polynomial.natDegree_zero] at hd1; omega)
      rw [Polynomial.leadingCoeff, hd1] at hlc
      exact hlc h1
    · have hlc : (polyRealEquiv P).2.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (by
        intro hz; rw [hz, Polynomial.natDegree_zero] at hd2; omega)
      rw [Polynomial.leadingCoeff, hd2] at hlc
      exact hlc h2
  have hge : 1 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hne0
  omega

/-- **Open Problem (14) — Complete Classification of Irreducible Polynomials over `C(ℚ ∪ I)`.** -/
theorem irreducible_nComplexRat_poly_iff (P : (NComplex ℚ)[X]) :
    Irreducible P ↔
      (Irreducible (polyRatEquiv P).1 ∧ IsUnit (polyRatEquiv P).2) ∨
      (IsUnit (polyRatEquiv P).1 ∧ Irreducible (polyRatEquiv P).2) := by
  rw [← ringEquiv_irreducible_iff polyRatEquiv P, NRefined.irreducible_prod_iff]

lemma no_sqrt_two_in_complexExtRat (z : ComplexExt ℚ) : z ^ 2 ≠ 2 := by
  intro h
  have hre : z.re ^ 2 - z.im ^ 2 = 2 := by
    have := congrArg ComplexExt.re h
    simpa [sq] using this
  have him : 2 * z.re * z.im = 0 := by
    have := congrArg ComplexExt.im h
    simp only [sq, ComplexExt.mul_im, ComplexExt.ofNat_im] at this
    linarith
  have hprod : z.re = 0 ∨ z.im = 0 := by
    rcases mul_eq_zero.1 him with h1 | h2
    · left; linarith
    · right; exact h2
  rcases hprod with hre0 | him0
  · rw [hre0] at hre; nlinarith [sq_nonneg z.im]
  · rw [him0] at hre
    have hq : z.re ^ 2 = 2 := by linarith
    have hnum : (z.re.num : ℤ) ^ 2 = 2 * (z.re.den : ℤ) ^ 2 := by
      have hq' : (z.re.num : ℚ) / (z.re.den : ℚ) = z.re := Rat.num_div_den z.re
      rw [← hq'] at hq
      have hden0 : (z.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z.re.den_nz
      have hrat : (z.re.num : ℚ) ^ 2 = 2 * (z.re.den : ℚ) ^ 2 := by
        field_simp [hden0] at hq; linarith
      exact_mod_cast hrat
    have hnat : z.re.num.natAbs ^ 2 = 2 * z.re.den ^ 2 := by
      have := congrArg Int.natAbs hnum
      simpa [Int.natAbs_pow, Int.natAbs_mul] using this
    have h2num : 2 ∣ z.re.num.natAbs :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨z.re.den ^ 2, hnat⟩
    rcases h2num with ⟨k, hk⟩
    have h2den : 2 ∣ z.re.den := by
      rw [hk] at hnat
      have hd : 2 ∣ z.re.den ^ 2 := ⟨k ^ 2, by linarith⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
    have h21 : 2 ∣ 1 := z.re.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ h2den
    omega

theorem nComplexRat_deg_two_irreducible :
    let P : (NComplex ℚ)[X] := polyRatEquiv.symm (Polynomial.X ^ 2 - Polynomial.C 2, 1)
    Irreducible P := by
  intro P
  rw [irreducible_nComplexRat_poly_iff]
  left
  simp only [P, RingEquiv.apply_symm_apply]
  refine ⟨?_, isUnit_one⟩
  set f : (ComplexExt ℚ)[X] := Polynomial.X ^ 2 - Polynomial.C 2
  have hdeg : f.natDegree = 2 := by simp [f]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
          fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h => by rw [h, zero_mul] at hpq; rw [hpq] at hdeg; simp at hdeg
  have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hpq; rw [hpq] at hdeg; simp at hdeg
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  by_cases hp : p.natDegree = 0
  · left; exact Polynomial.isUnit_iff_degree_eq_zero.2 (by rw [Polynomial.degree_eq_natDegree hp0, hp]; rfl)
  · by_cases hq : q.natDegree = 0
    · right; exact Polynomial.isUnit_iff_degree_eq_zero.2 (by rw [Polynomial.degree_eq_natDegree hq0, hq]; rfl)
    · exfalso
      have hp1 : p.natDegree = 1 := by omega
      have hroot : ∃ r : ComplexExt ℚ, p.IsRoot r := by
        set r0 : ComplexExt ℚ := -p.coeff 0 / p.coeff 1
        refine ⟨r0, ?_⟩
        have hlc : p.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.2 hp0
          rwa [Polynomial.leadingCoeff, hp1] at this
        have hdeg_le : p.degree ≤ 1 := by rw [Polynomial.degree_eq_natDegree hp0, hp1]; exact le_rfl
        have hp_eq := Polynomial.eq_X_add_C_of_degree_le_one hdeg_le
        rw [Polynomial.IsRoot.def, hp_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r0]
        field_simp [hlc]; ring
      rcases hroot with ⟨r, hr⟩
      have hfr : f.eval r = 0 := by rw [hpq, Polynomial.eval_mul, hr.eq_zero, zero_mul]
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                 Polynomial.eval_C, sub_eq_zero] at hfr
      exact no_sqrt_two_in_complexExtRat r hfr

/-- **Open Problem (15) Part 1:** Irreducible polynomials in `C(ℤ ∪ I)[X]`. -/
theorem irreducible_nComplexInt_poly_iff (P : (NComplex ℤ)[X]) :
    Irreducible P ↔
      (Irreducible (polyIntEquiv P).1 ∧ IsUnit (polyIntEquiv P).2) ∨
      (IsUnit (polyIntEquiv P).1 ∧ Irreducible (polyIntEquiv P).2) := by
  rw [← ringEquiv_irreducible_iff polyIntEquiv P, NRefined.irreducible_prod_iff]

/-- **Open Problem (15) Part 2:** YES, every ideal in `C(⟨ℤ ∪ I⟩)` is principal. -/
instance isPrincipalIdealRing_nComplexInt : IsPrincipalIdealRing (NComplex ℤ) := by
  have : IsPrincipalIdealRing (GaussianInt × GaussianInt) := isPrincipalIdealRing_prod
  exact isPrincipalIdealRing_of_ringEquiv intSplitEquiv

/-- **Open Problem (15) Contrast:** `C(ℤ ∪ I)[X]` is NOT a principal ideal ring. -/
theorem nComplexInt_poly_not_pir : ¬ IsPrincipalIdealRing (NComplex ℤ)[X] := by
  intro hpir
  have : IsPrincipalIdealRing (GaussianInt[X] × GaussianInt[X]) :=
    isPrincipalIdealRing_of_ringEquiv polyIntEquiv.symm
  let J : Ideal (GaussianInt[X] × GaussianInt[X]) :=
    Ideal.span {(Polynomial.C (3 : GaussianInt), 1), (Polynomial.X, 1)}
  obtain ⟨⟨p, q⟩, hgen⟩ := IsPrincipalIdealRing.principal J
  have h3 : (Polynomial.C (3 : GaussianInt), (1 : GaussianInt[X])) ∈ Ideal.span {(p, q)} := by
    rw [← Ideal.submodule_span_eq, ← hgen]; exact Ideal.subset_span (by simp)
  have hX : (Polynomial.X, (1 : GaussianInt[X])) ∈ Ideal.span {(p, q)} := by
    rw [← Ideal.submodule_span_eq, ← hgen]; exact Ideal.subset_span (by simp)
  rcases Ideal.mem_span_singleton.1 h3 with ⟨⟨r1, s1⟩, hr1⟩
  rcases Ideal.mem_span_singleton.1 hX with ⟨⟨r2, s2⟩, hr2⟩
  have hp3 : Polynomial.C (3 : GaussianInt) = p * r1 := congrArg Prod.fst hr1
  have hpX : (Polynomial.X : GaussianInt[X]) = p * r2 := congrArg Prod.fst hr2
  have hq1 : (1 : GaussianInt[X]) = q * s1 := congrArg Prod.snd hr1
  have hp0 : p ≠ 0 := fun h => by rw [h, zero_mul] at hpX; exact Polynomial.X_ne_zero hpX
  have hr10 : r1 ≠ 0 := fun h => by
    rw [h, mul_zero] at hp3
    have hc := congrArg (fun f : GaussianInt[X] => (f.coeff 0).re) hp3
    simp at hc
  have hdeg_p : p.natDegree = 0 := by
    have hsum := Polynomial.natDegree_mul hp0 hr10
    rw [← hp3, Polynomial.natDegree_C] at hsum
    omega
  have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_p
  have hp_unit : IsUnit (p.coeff 0) := by
    have hc1 := congrArg (fun f : GaussianInt[X] => f.coeff 1) hpX
    rw [hp_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_one] at hc1
    exact isUnit_iff_exists_inv.2 ⟨r2.coeff 1, hc1.symm⟩
  have hp_poly_unit : IsUnit p := by rw [hp_eq]; exact hp_unit.map Polynomial.C
  have hq_unit : IsUnit q := isUnit_iff_exists_inv.2 ⟨s1, hq1.symm⟩
  have hone_mem : ((1 : GaussianInt[X]), (1 : GaussianInt[X])) ∈ J := by
    rw [hgen, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact ⟨((hp_poly_unit.unit⁻¹ : GaussianInt[X]ˣ), (hq_unit.unit⁻¹ : GaussianInt[X]ˣ)),
           Prod.ext (by simpa [IsUnit.unit_spec] using (Units.mul_inv hp_poly_unit.unit).symm)
                    (by simpa [IsUnit.unit_spec] using (Units.mul_inv hq_unit.unit).symm)⟩
  let ev0 : GaussianInt[X] × GaussianInt[X] →+* GaussianInt :=
    (Polynomial.evalRingHom 0).comp (RingHom.fst _ _)
  have hle : J ≤ Ideal.comap ev0 (Ideal.span {(3 : GaussianInt)}) := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change (Polynomial.C (3 : GaussianInt)).eval 0 ∈ Ideal.span {(3 : GaussianInt)}
      simp [Ideal.mem_span_singleton]
    · change (Polynomial.X : GaussianInt[X]).eval 0 ∈ Ideal.span {(3 : GaussianInt)}
      simp [Ideal.mem_span_singleton]
  have h1_in := hle hone_mem
  change (1 : GaussianInt[X]).eval 0 ∈ Ideal.span {(3 : GaussianInt)} at h1_in
  rw [Polynomial.eval_one, Ideal.mem_span_singleton] at h1_in
  rcases h1_in with ⟨c, hc⟩
  have hre : (1 : ℤ) = 3 * c.re := by
    have := congrArg Zsqrtd.re hc
    simpa [Zsqrtd.re_mul] using this
  omega

/-- **Open Problem (16) — Negative Resolution for Arbitrary Non-Constant Polynomials.** -/
theorem nComplexReal_not_algClosed :
    let P : (NComplex ℝ)[X] := Polynomial.C (1 - elemI) * Polynomial.X + Polynomial.C elemI
    P.natDegree = 1 ∧ ∀ r : NComplex ℝ, ¬ P.IsRoot r := by
  intro P
  have h1 : P.natDegree = 1 := nComplexReal_irreducible_natDegree_eq_one P nComplexReal_has_irreducible
  refine ⟨h1, fun r hr => ?_⟩
  have hev := congrArg (fun z => (splitEquiv z).2) hr.eq_zero
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
             Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, map_zero, map_sub, map_one,
             Prod.snd_add, Prod.snd_mul, Prod.snd_sub, Prod.snd_one, Prod.snd_zero] at hev
  have hI2 : (splitEquiv (elemI (R := ℝ))).2 = 1 := by
    ext <;> simp [splitEquiv, elemI]
  rw [hI2, sub_self, zero_mul, zero_add] at hev
  have hre := congrArg ComplexExt.re hev
  simp at hre

/-- **Open Problem (16) — Exact Necessary and Sufficient Root-Existence Criterion.** -/
theorem nComplexReal_has_root_iff (P : (NComplex ℝ)[X]) :
    (∃ r : NComplex ℝ, P.IsRoot r) ↔
      ¬ IsUnit (polyRealEquiv P).1 ∧ ¬ IsUnit (polyRealEquiv P).2 := by
  have heval : ∀ r : NComplex ℝ,
      realSplitEquiv (P.eval r) =
        ((polyRealEquiv P).1.eval (realSplitEquiv r).1,
         (polyRealEquiv P).2.eval (realSplitEquiv r).2) := by
    intro r
    apply Prod.ext
    · rw [polyRealEquiv_fst, Polynomial.eval_map]
      have h := Polynomial.hom_eval₂ P (RingHom.id (NComplex ℝ))
        ((RingHom.fst ℂ ℂ).comp realSplitEquiv.toRingHom) r
      rw [RingHom.comp_id] at h
      exact h
    · rw [polyRealEquiv_snd, Polynomial.eval_map]
      have h := Polynomial.hom_eval₂ P (RingHom.id (NComplex ℝ))
        ((RingHom.snd ℂ ℂ).comp realSplitEquiv.toRingHom) r
      rw [RingHom.comp_id] at h
      exact h
  constructor
  · rintro ⟨r, hr⟩
    have h0 : realSplitEquiv (P.eval r) = 0 := by rw [hr.eq_zero, map_zero]
    rw [heval r] at h0
    have h1 : (polyRealEquiv P).1.eval (realSplitEquiv r).1 = 0 := congrArg Prod.fst h0
    have h2 : (polyRealEquiv P).2.eval (realSplitEquiv r).2 = 0 := congrArg Prod.snd h0
    constructor
    · intro hu
      rcases Polynomial.isUnit_iff.1 hu with ⟨c, hc_u, hc_eq⟩
      rw [← hc_eq, Polynomial.eval_C] at h1
      exact hc_u.ne_zero h1
    · intro hu
      rcases Polynomial.isUnit_iff.1 hu with ⟨c, hc_u, hc_eq⟩
      rw [← hc_eq, Polynomial.eval_C] at h2
      exact hc_u.ne_zero h2
  · rintro ⟨hu1, hu2⟩
    have hex : ∀ f : ℂ[X], ¬ IsUnit f → ∃ z : ℂ, f.eval z = 0 := by
      intro f hf
      by_cases h0 : f = 0
      · exact ⟨0, by simp [h0]⟩
      · have hpos : 0 < f.degree := by
          have hge := Polynomial.zero_le_degree_iff.2 h0
          have hne : f.degree ≠ 0 := fun hd => hf (Polynomial.isUnit_iff_degree_eq_zero.2 hd)
          exact lt_of_le_of_ne hge (Ne.symm hne)
        exact Complex.exists_root hpos
    rcases hex _ hu1 with ⟨z1, hz1⟩
    rcases hex _ hu2 with ⟨z2, hz2⟩
    refine ⟨realSplitEquiv.symm (z1, z2), ?_⟩
    rw [Polynomial.IsRoot.def]
    apply realSplitEquiv.injective
    rw [heval, realSplitEquiv.apply_symm_apply, map_zero]
    exact Prod.ext hz1 hz2

/-- **Open Problem (16) — Positive Part for Monic Polynomials.** -/
theorem nComplexReal_monic_has_root (P : (NComplex ℝ)[X]) (hmon : P.Monic) (hdeg : 1 ≤ P.natDegree) :
    ∃ r : NComplex ℝ, P.IsRoot r := by
  rw [nComplexReal_has_root_iff, polyRealEquiv_fst, polyRealEquiv_snd]
  have hd1 : (P.map ((RingHom.fst ℂ ℂ).comp realSplitEquiv.toRingHom)).natDegree = P.natDegree :=
    hmon.natDegree_map _
  have hd2 : (P.map ((RingHom.snd ℂ ℂ).comp realSplitEquiv.toRingHom)).natDegree = P.natDegree :=
    hmon.natDegree_map _
  constructor
  · intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega

/-! ### Open Problem (17): Groups of Units of `C(ℤ ∪ I)`, `C(ℝ ∪ I)`, `C(ℚ ∪ I)` -/

def unitsComplexExtIntEquiv : (ComplexExt ℤ)ˣ ≃* Multiplicative (ZMod 4) := by
  have hi_unit : IsUnit (ComplexExt.iUnit (R := ℤ)) :=
    (ComplexExt.isUnit_iff_norm _).2 (by simp [ComplexExt.norm])
  have hi4 : hi_unit.unit ^ 4 = 1 := by
    ext <;> simp [pow_succ, IsUnit.unit_spec]
  let φ : Multiplicative (ZMod 4) →* (ComplexExt ℤ)ˣ :=
    { toFun := fun a => hi_unit.unit ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        have hval : (Multiplicative.toAdd (a * b)).val =
            ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % 4 := by
          simp only [toAdd_mul, ZMod.val_add]
        rw [hval, ← pow_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 4
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hi4, one_pow, one_mul] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have ha : (Multiplicative.toAdd a).val < 4 := ZMod.val_lt _
      have hb : (Multiplicative.toAdd b).val < 4 := ZMod.val_lt _
      have hval_eq : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
        have hre := congrArg (fun u : (ComplexExt ℤ)ˣ => (u : ComplexExt ℤ).re) hab
        have him := congrArg (fun u : (ComplexExt ℤ)ˣ => (u : ComplexExt ℤ).im) hab
        simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hre him
        interval_cases h1 : (Multiplicative.toAdd a).val <;>
          interval_cases h2 : (Multiplicative.toAdd b).val <;>
          simp [pow_succ] at hre him ⊢
      exact Multiplicative.toAdd.injective (ZMod.val_injective 4 hval_eq)
    · intro u
      have hn : ((u : ComplexExt ℤ).re) ^ 2 + ((u : ComplexExt ℤ).im) ^ 2 = 1 := by
        have hu := (ComplexExt.isUnit_iff_norm (u : ComplexExt ℤ)).1 u.isUnit
        rcases Int.isUnit_eq_one_or hu with h1 | hm1
        · exact h1
        · exfalso; unfold ComplexExt.norm at hm1
          nlinarith [sq_nonneg (u : ComplexExt ℤ).re, sq_nonneg (u : ComplexExt ℤ).im]
      have hre_bnd : -1 ≤ (u : ComplexExt ℤ).re ∧ (u : ComplexExt ℤ).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have him_bnd : -1 ≤ (u : ComplexExt ℤ).im ∧ (u : ComplexExt ℤ).im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hre_c : (u : ComplexExt ℤ).re = -1 ∨ (u : ComplexExt ℤ).re = 0 ∨ (u : ComplexExt ℤ).re = 1 := by omega
      have him_c : (u : ComplexExt ℤ).im = -1 ∨ (u : ComplexExt ℤ).im = 0 ∨ (u : ComplexExt ℤ).im = 1 := by omega
      rcases hre_c with hre | hre | hre <;> rcases him_c with him | him | him
      · exfalso; nlinarith
      · refine ⟨Multiplicative.ofAdd (2 : ZMod 4), ?_⟩
        change hi_unit.unit ^ 2 = u
        ext <;> simp [pow_succ, IsUnit.unit_spec, hre, him]
      · exfalso; nlinarith
      · refine ⟨Multiplicative.ofAdd (3 : ZMod 4), ?_⟩
        change hi_unit.unit ^ 3 = u
        ext <;> simp [pow_succ, IsUnit.unit_spec, hre, him]
      · exfalso; nlinarith
      · refine ⟨Multiplicative.ofAdd (1 : ZMod 4), ?_⟩
        change hi_unit.unit ^ 1 = u
        ext <;> simp [pow_succ, IsUnit.unit_spec, hre, him]
      · exfalso; nlinarith
      · refine ⟨Multiplicative.ofAdd (0 : ZMod 4), ?_⟩
        change hi_unit.unit ^ 0 = u
        ext <;> simp [pow_succ, IsUnit.unit_spec, hre, him]
      · exfalso; nlinarith
  exact (MulEquiv.ofBijective φ hbij).symm

def multiplicativeProdEquiv {A B : Type*} [AddMonoid A] [AddMonoid B] :
    Multiplicative A × Multiplicative B ≃* Multiplicative (A × B) where
  toFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  invFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
               Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun _ => rfl
  map_mul' := fun _ _ => rfl

/-- **Open Problem (17) Part 1:** `U(C(⟨ℤ ∪ I⟩)) ≃* Multiplicative (ZMod 4 × ZMod 4)` (order 16). -/
def units_nComplexInt_equiv : (NComplex ℤ)ˣ ≃* Multiplicative (ZMod 4 × ZMod 4) :=
  (Units.mapEquiv splitEquiv.toMulEquiv).trans
    (MulEquiv.prodUnits.trans
      ((MulEquiv.prodCongr unitsComplexExtIntEquiv unitsComplexExtIntEquiv).trans
        multiplicativeProdEquiv))

theorem card_units_nComplexInt : Nat.card (NComplex ℤ)ˣ = 16 := by
  rw [Nat.card_congr units_nComplexInt_equiv.toEquiv]
  simp [Nat.card_eq_fintype_card]

/-- **Open Problem (17) Part 2:** `U(C(⟨ℝ ∪ I⟩)) ≃* ℂˣ × ℂˣ`. -/
def units_nComplexReal_equiv : (NComplex ℝ)ˣ ≃* ℂˣ × ℂˣ :=
  (Units.mapEquiv realSplitEquiv.toMulEquiv).trans MulEquiv.prodUnits

/-- **Open Problem (17) Part 3:** `U(C(⟨ℚ ∪ I⟩)) ≃* (ℚ(i))ˣ × (ℚ(i))ˣ`. -/
def units_nComplexRat_equiv : (NComplex ℚ)ˣ ≃* (ComplexExt ℚ)ˣ × (ComplexExt ℚ)ˣ :=
  (Units.mapEquiv (splitEquiv (R := ℚ)).toMulEquiv).trans MulEquiv.prodUnits

end NComplex

/-!
## Section 8: Open Problems (18), (19), (20), (21), and (25) — Modular Gaussian Rings `C(ℤ_n)` and `C(ℤ_n ∪ I)`
-/

namespace ModularGaussian

/-! ### Open Problem (18): Exact Unit & Zero-Divisor Criteria in `C(ℤ_n)` and `C(ℤ_24)` -/

/-- **Open Problem (18) — Exact Unit Criterion in `C(ℤ_n)`:**
`z = a + bi ∈ C(ℤ_n)` (`n ≥ 1`) is a unit iff `gcd(a^2 + b^2, n) = 1`. -/
theorem isUnit_complexZMod_iff (n : ℕ) [NeZero n] (z : ComplexExt (ZMod n)) :
    IsUnit z ↔ Nat.Coprime (z.re.val ^ 2 + z.im.val ^ 2) n := by
  rw [ComplexExt.isUnit_iff_norm]
  unfold ComplexExt.norm
  have hcast : ((z.re.val ^ 2 + z.im.val ^ 2 : ℕ) : ZMod n) = z.re ^ 2 + z.im ^ 2 := by
    push_cast; simp [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.isUnit_iff_coprime]

/-- **Open Problem (18) — Exact Necessary and Sufficient Condition for Zero Divisors in `C(ℤ_n)`:**
For every `n ≥ 1`, a nonzero `z = a + bi ∈ C(ℤ_n)` is a zero divisor iff `gcd(a^2 + b^2, n) > 1`
(i.e. `¬ Coprime (a^2 + b^2) n`). -/
theorem isZeroDivisor_complexZMod_iff (n : ℕ) [NeZero n] (z : ComplexExt (ZMod n)) :
    (z ≠ 0 ∧ ∃ w : ComplexExt (ZMod n), w ≠ 0 ∧ z * w = 0) ↔
      z ≠ 0 ∧ ¬ Nat.Coprime (z.re.val ^ 2 + z.im.val ^ 2) n := by
  rw [← isUnit_complexZMod_iff]
  constructor
  · rintro ⟨hz0, w, hw0, hzw⟩
    refine ⟨hz0, fun hu => ?_⟩
    rcases hu with ⟨u, rfl⟩
    have : w = 0 := by
      calc w = ((u⁻¹ : (ComplexExt (ZMod n))ˣ) : ComplexExt (ZMod n)) * ((u : ComplexExt (ZMod n)) * w) := by
              rw [← mul_assoc]; simp
        _ = 0 := by rw [hzw, mul_zero]
    exact hw0 this
  · rintro ⟨hz0, hnu⟩
    refine ⟨hz0, ?_⟩
    have hnsurj : ¬ Function.Surjective (fun w : ComplexExt (ZMod n) => z * w) := by
      intro hsurj
      rcases hsurj 1 with ⟨w, hw⟩
      exact hnu (isUnit_iff_exists_inv.2 ⟨w, hw⟩)
    have hninj : ¬ Function.Injective (fun w : ComplexExt (ZMod n) => z * w) := fun hinj =>
      hnsurj (Finite.injective_iff_surjective.1 hinj)
    unfold Function.Injective at hninj
    push Not at hninj
    rcases hninj with ⟨w₁, w₂, heq, hne⟩
    refine ⟨w₁ - w₂, sub_ne_zero.2 hne, ?_⟩
    rw [mul_sub, heq, sub_self]

/-- **Chinese Remainder Theorem for `C(ℤ_n)`:** `gcd(m, n) = 1 → C(ℤ_{mn}) ≃+* C(ℤ_m) × C(ℤ_n)`. -/
def complexZModCRT {m n : ℕ} (h : m.Coprime n) :
    ComplexExt (ZMod (m * n)) ≃+* ComplexExt (ZMod m) × ComplexExt (ZMod n) :=
  let e := ZMod.chineseRemainder h
  { toFun := fun z => (⟨(e z.re).1, (e z.im).1⟩, ⟨(e z.re).2, (e z.im).2⟩)
    invFun := fun p => ⟨e.symm (p.1.re, p.2.re), e.symm (p.1.im, p.2.im)⟩
    left_inv := fun z => by ext <;> simp
    right_inv := fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ => by
      apply Prod.ext <;> (ext <;> simp)
    map_mul' := fun z w => by
      apply Prod.ext <;> (ext <;> simp)
    map_add' := fun z w => by
      apply Prod.ext <;> (ext <;> simp) }

/-! ### Open Problem (19): Ideals & Maximal Ideals in `C(ℤ_n)` and `C(ℤ_n ∪ I)` -/

/-- Canonical surjective ring homomorphism `ℤ[i] →+* C(ℤ_n)`. -/
def gaussianToComplexZMod (n : ℕ) : GaussianInt →+* ComplexExt (ZMod n) where
  toFun z := ⟨(z.re : ZMod n), (z.im : ZMod n)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> (simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; try ring)
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

lemma gaussianToComplexZMod_surjective (n : ℕ) :
    Function.Surjective (gaussianToComplexZMod n) := by
  rintro ⟨a, b⟩
  rcases ZMod.intCast_surjective a with ⟨x, rfl⟩
  rcases ZMod.intCast_surjective b with ⟨y, rfl⟩
  exact ⟨⟨x, y⟩, rfl⟩

lemma ker_gaussianToComplexZMod (n : ℕ) :
    RingHom.ker (gaussianToComplexZMod n) = Ideal.span {(n : GaussianInt)} := by
  ext z
  simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h0
    have hre : ((z.re : ℤ) : ZMod n) = 0 := congrArg ComplexExt.re h0
    have him : ((z.im : ℤ) : ZMod n) = 0 := congrArg ComplexExt.im h0
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z.re n).1 hre with ⟨a, ha⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd z.im n).1 him with ⟨b, hb⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · simpa [Zsqrtd.re_mul] using ha
    · simpa [Zsqrtd.im_mul] using hb
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [map_mul]
    have hn0 : gaussianToComplexZMod n (n : GaussianInt) = 0 := by
      ext <;> simp [gaussianToComplexZMod]
    rw [hn0, zero_mul]

/-- **Open Problem (19) Part 1:** Every ideal of `C(ℤ_n)` is principal. -/
instance isPrincipalIdealRing_complexZMod (n : ℕ) : IsPrincipalIdealRing (ComplexExt (ZMod n)) := by
  refine ⟨fun J => ?_⟩
  let f := gaussianToComplexZMod n
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.comap f J)
  refine ⟨⟨f g, ?_⟩⟩
  apply le_antisymm
  · intro y hy
    rcases gaussianToComplexZMod_surjective n y with ⟨x, rfl⟩
    have hx : x ∈ Ideal.span {g} := by rw [← Ideal.submodule_span_eq, ← hg]; exact hy
    rcases Ideal.mem_span_singleton.1 hx with ⟨q, rfl⟩
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact ⟨f q, map_mul f g q⟩
  · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
    have hg_mem : g ∈ Ideal.comap f J := by rw [hg, Ideal.submodule_span_eq]; exact Ideal.subset_span rfl
    exact hg_mem

/-- **Open Problem (19) Part 2:** Every ideal of `C(⟨ℤ_n ∪ I⟩)` is principal. -/
instance isPrincipalIdealRing_nComplexZMod (n : ℕ) : IsPrincipalIdealRing (NComplex (ZMod n)) := by
  have : IsPrincipalIdealRing (ComplexExt (ZMod n) × ComplexExt (ZMod n)) := isPrincipalIdealRing_prod
  exact isPrincipalIdealRing_of_ringEquiv NComplex.splitEquiv

/-- **Open Problem (19) Part 3 — Exact Splitting of ALL Ideals in `A × B` (hence `C(ℤ_n ∪ I)`):** -/
theorem ideal_prod_iff {A B : Type*} [CommRing A] [CommRing B] (J : Ideal (A × B)) :
    ∃ (J1 : Ideal A) (J2 : Ideal B), ∀ p : A × B, p ∈ J ↔ p.1 ∈ J1 ∧ p.2 ∈ J2 := by
  let J1 : Ideal A :=
    { carrier := {a : A | (a, (0 : B)) ∈ J}
      add_mem' := fun ha hb => by simpa using J.add_mem ha hb
      zero_mem' := J.zero_mem
      smul_mem' := fun c _ ha => by simpa using J.mul_mem_left (c, (0 : B)) ha }
  let J2 : Ideal B :=
    { carrier := {b : B | ((0 : A), b) ∈ J}
      add_mem' := fun ha hb => by simpa using J.add_mem ha hb
      zero_mem' := J.zero_mem
      smul_mem' := fun c _ ha => by simpa using J.mul_mem_left ((0 : A), c) ha }
  refine ⟨J1, J2, fun ⟨a, b⟩ => ?_⟩
  constructor
  · intro hab
    exact ⟨show (a, (0 : B)) ∈ J by simpa using J.mul_mem_left ((1 : A), (0 : B)) hab,
           show ((0 : A), b) ∈ J by simpa using J.mul_mem_left ((0 : A), (1 : B)) hab⟩
  · rintro ⟨ha, hb⟩
    simpa using J.add_mem ha hb

/-- **Open Problem (19) Part 4 — Exact Classification of ALL Maximal Ideals in `A × B`
(hence in `C(ℤ_n ∪ I) ≃+* C(ℤ_n) × C(ℤ_n)`):**
An ideal `J = J1 × J2` is maximal iff `(J1.IsMaximal ∧ J2 = ⊤) ∨ (J1 = ⊤ ∧ J2.IsMaximal)`. -/
theorem isMaximal_prod_iff {A B : Type*} [CommRing A] [CommRing B] (J : Ideal (A × B)) :
    J.IsMaximal ↔
      (∃ M : Ideal A, M.IsMaximal ∧ J = Ideal.comap (RingHom.fst A B) M) ∨
      (∃ M : Ideal B, M.IsMaximal ∧ J = Ideal.comap (RingHom.snd A B) M) := by
  rcases ideal_prod_iff J with ⟨J1, J2, hJ⟩
  constructor
  · intro hmax
    have hne : J ≠ ⊤ := hmax.ne_top
    have hnot_both : ¬ (J1 = ⊤ ∧ J2 = ⊤) := by
      rintro ⟨h1, h2⟩
      apply hne
      rw [Ideal.eq_top_iff_one, hJ]
      exact ⟨h1 ▸ Submodule.mem_top, h2 ▸ Submodule.mem_top⟩
    by_cases h1 : J1 = ⊤
    · right
      have h2ne : J2 ≠ ⊤ := fun h2 => hnot_both ⟨h1, h2⟩
      refine ⟨J2, ⟨⟨h2ne, fun K hK => ?_⟩⟩, ?_⟩
      · have hlt : J < Ideal.comap (RingHom.snd A B) K := by
          refine lt_of_le_of_ne (fun p hp => hK.le ((hJ p).1 hp).2) ?_
          intro heq
          apply hK.ne
          ext b
          constructor
          · intro hb; exact hK.le hb
          · intro hb
            have hmem : ((0 : A), b) ∈ Ideal.comap (RingHom.snd A B) K := hb
            rw [← heq, hJ] at hmem
            exact hmem.2
        have htop := hmax.out.2 _ hlt
        rw [Ideal.eq_top_iff_one]
        have h1mem : ((1 : A), (1 : B)) ∈ Ideal.comap (RingHom.snd A B) K := by
          rw [htop]; exact Submodule.mem_top
        exact h1mem
      · ext p; rw [hJ, Ideal.mem_comap]; simp [h1]
    · left
      have h2 : J2 = ⊤ := by
        by_contra h2ne
        have hlt : J < Ideal.comap (RingHom.fst A B) J1 := by
          refine lt_of_le_of_ne (fun p hp => ((hJ p).1 hp).1) ?_
          intro heq
          apply h2ne
          rw [Ideal.eq_top_iff_one]
          have h01 : ((0 : A), (1 : B)) ∈ Ideal.comap (RingHom.fst A B) J1 := J1.zero_mem
          rw [← heq, hJ] at h01
          exact h01.2
        have htop := hmax.out.2 _ hlt
        apply h1
        rw [Ideal.eq_top_iff_one]
        have h11 : ((1 : A), (1 : B)) ∈ Ideal.comap (RingHom.fst A B) J1 := by
          rw [htop]; exact Submodule.mem_top
        exact h11
      refine ⟨J1, ⟨⟨h1, fun K hK => ?_⟩⟩, ?_⟩
      · have hlt : J < Ideal.comap (RingHom.fst A B) K := by
          refine lt_of_le_of_ne (fun p hp => hK.le ((hJ p).1 hp).1) ?_
          intro heq
          apply hK.ne
          ext a
          constructor
          · intro ha; exact hK.le ha
          · intro ha
            have hmem : (a, (0 : B)) ∈ Ideal.comap (RingHom.fst A B) K := ha
            rw [← heq, hJ] at hmem
            exact hmem.1
        have htop := hmax.out.2 _ hlt
        rw [Ideal.eq_top_iff_one]
        have h1mem : ((1 : A), (1 : B)) ∈ Ideal.comap (RingHom.fst A B) K := by
          rw [htop]; exact Submodule.mem_top
        exact h1mem
      · ext p; rw [hJ, Ideal.mem_comap]; simp [h2]
  · rintro (⟨M, hM, rfl⟩ | ⟨M, hM, rfl⟩)
    · refine ⟨⟨fun htop => hM.ne_top (by
          rw [Ideal.eq_top_iff_one]
          have : ((1 : A), (1 : B)) ∈ Ideal.comap (RingHom.fst A B) M := by
            rw [htop]; exact Submodule.mem_top
          exact this),
        fun K hK => ?_⟩⟩
      rcases ideal_prod_iff K with ⟨K1, K2, hKeq⟩
      have hK2 : K2 = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        have h01 : ((0 : A), (1 : B)) ∈ K := hK.le (show (0 : A) ∈ M from M.zero_mem)
        exact ((hKeq _).1 h01).2
      have hMlt : M < K1 := by
        refine lt_of_le_of_ne (fun a ha => ((hKeq (a, 0)).1 (hK.le ha)).1) ?_
        intro heq
        apply hK.ne
        ext p
        rw [hKeq, Ideal.mem_comap, heq]
        simp [hK2]
      have hK1 : K1 = ⊤ := hM.out.2 _ hMlt
      rw [Ideal.eq_top_iff_one, hKeq]
      exact ⟨hK1 ▸ Submodule.mem_top, hK2 ▸ Submodule.mem_top⟩
    · refine ⟨⟨fun htop => hM.ne_top (by
          rw [Ideal.eq_top_iff_one]
          have : ((1 : A), (1 : B)) ∈ Ideal.comap (RingHom.snd A B) M := by
            rw [htop]; exact Submodule.mem_top
          exact this),
        fun K hK => ?_⟩⟩
      rcases ideal_prod_iff K with ⟨K1, K2, hKeq⟩
      have hK1 : K1 = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        have h10 : ((1 : A), (0 : B)) ∈ K := hK.le (show (0 : B) ∈ M from M.zero_mem)
        exact ((hKeq _).1 h10).1
      have hMlt : M < K2 := by
        refine lt_of_le_of_ne (fun b hb => ((hKeq (0, b)).1 (hK.le hb)).2) ?_
        intro heq
        apply hK.ne
        ext p
        rw [hKeq, Ideal.mem_comap, heq]
        simp [hK1]
      have hK2 : K2 = ⊤ := hM.out.2 _ hMlt
      rw [Ideal.eq_top_iff_one, hKeq]
      exact ⟨hK1 ▸ Submodule.mem_top, hK2 ▸ Submodule.mem_top⟩

/-! ### Open Problem (20): Non-Field Quotients of `C(ℤ_n)` and Gaussian Prime Multiplicity -/

/-- `C(ℤ_n)` is a field iff `n` is a prime congruent to `3 (mod 4)`. -/
theorem complexZMod_isField_iff (n : ℕ) :
    IsField (ComplexExt (ZMod n)) ↔ n.Prime ∧ n % 4 = 3 := by
  constructor
  · intro hf
    have hn0 : n ≠ 0 := by
      rintro rfl
      have h2ne : (2 : ComplexExt (ZMod 0)) ≠ 0 := by
        intro h
        have hre : (2 : ZMod 0) = 0 := by simpa using congrArg ComplexExt.re h
        change (2 : ℤ) = 0 at hre
        omega
      rcases hf.mul_inv_cancel h2ne with ⟨y, hy⟩
      have hre : (2 : ZMod 0) * y.re = 1 := by
        have := congrArg ComplexExt.re hy
        simpa using this
      have hreZ : (2 : ℤ) * (show ℤ from y.re) = 1 := hre
      omega
    have hn1 : n ≠ 1 := by
      rintro rfl
      rcases hf.exists_pair_ne with ⟨x, y, hxy⟩
      exact hxy (ComplexExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    have : NeZero n := ⟨hn0⟩
    have hp : n.Prime := by
      rw [Nat.prime_def_lt']
      refine ⟨by omega, fun d hd1 hdlt hdvd => ?_⟩
      rcases hdvd with ⟨q, hq⟩
      have hd_ne : (d : ComplexExt (ZMod n)) ≠ 0 := by
        intro h
        have hre : (d : ZMod n) = 0 := by simpa using congrArg ComplexExt.re h
        have hd_dvd : n ∣ d := (ZMod.natCast_eq_zero_iff d n).1 hre
        have := Nat.le_of_dvd (by omega) hd_dvd
        omega
      have hq_ne : (q : ComplexExt (ZMod n)) ≠ 0 := by
        intro h
        have hre : (q : ZMod n) = 0 := by simpa using congrArg ComplexExt.re h
        have hq_dvd : n ∣ q := (ZMod.natCast_eq_zero_iff q n).1 hre
        have hq_pos : 0 < q := by nlinarith
        have := Nat.le_of_dvd hq_pos hq_dvd
        nlinarith
      have hprod : (d : ComplexExt (ZMod n)) * (q : ComplexExt (ZMod n)) = 0 := by
        rw [← Nat.cast_mul, ← hq]
        ext <;> simp
      rcases hf.mul_inv_cancel hd_ne with ⟨y, hy⟩
      have : (q : ComplexExt (ZMod n)) = 0 := by
        calc (q : ComplexExt (ZMod n)) = 1 * (q : ComplexExt (ZMod n)) := (one_mul _).symm
          _ = (y * d) * q := by rw [mul_comm y, hy]
          _ = y * (d * q) := by rw [mul_assoc]
          _ = 0 := by rw [hprod, mul_zero]
      exact hq_ne this
    refine ⟨hp, ?_⟩
    by_contra hne3
    have : Fact n.Prime := ⟨hp⟩
    rcases ZMod.exists_sq_eq_neg_one_iff.2 hne3 with ⟨s, hs⟩
    have hs2 : s ^ 2 = -1 := by rw [sq, ← hs]
    let u : ComplexExt (ZMod n) := ⟨s, 1⟩
    let v : ComplexExt (ZMod n) := ⟨s, -1⟩
    have hu0 : u ≠ 0 := by
      intro h; have := congrArg ComplexExt.im h; simp [u] at this
    have hv0 : v ≠ 0 := by
      intro h; have := congrArg ComplexExt.im h; simp [v] at this
    have huv : u * v = 0 := by
      ext
      · simp [u, v, ← sq, hs2]
      · simp [u, v]
    rcases hf.mul_inv_cancel hu0 with ⟨y, hy⟩
    have : v = 0 := by
      calc v = 1 * v := (one_mul _).symm
        _ = (y * u) * v := by rw [mul_comm y, hy]
        _ = y * (u * v) := by rw [mul_assoc]
        _ = 0 := by rw [huv, mul_zero]
    exact hv0 this
  · rintro ⟨hp, h3⟩
    have : Fact n.Prime := ⟨hp⟩
    refine ⟨⟨0, 1, fun h => by have := congrArg ComplexExt.re h; simp at this⟩,
            mul_comm, fun {z} hz => ?_⟩
    have hnorm : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
      intro h0
      by_cases him : z.im = 0
      · rw [him] at h0
        have hre2 : z.re ^ 2 = 0 := by simpa using h0
        exact hz (ComplexExt.ext (sq_eq_zero_iff.1 hre2) him)
      · have hsq : (z.re * z.im⁻¹) ^ 2 = -1 := by
          have : z.re ^ 2 = -(z.im ^ 2) := eq_neg_of_add_eq_zero_left h0
          rw [mul_pow, this, neg_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 him)]
        have hex : IsSquare (-1 : ZMod n) := ⟨z.re * z.im⁻¹, by rw [← sq, hsq]⟩
        exact (ZMod.exists_sq_eq_neg_one_iff.1 hex) h3
    have hu : IsUnit z := (ComplexExt.isUnit_iff_norm z).2 (IsUnit.mk0 _ hnorm)
    exact ⟨(hu.unit⁻¹ : (ComplexExt (ZMod n))ˣ), by simpa [IsUnit.unit_spec] using Units.mul_inv hu.unit⟩

/-- **Open Problem (20) Criterion 1:** `C(ℤ_n)/J` is a field iff `J` is a maximal ideal. -/
theorem quotient_isField_iff_isMaximal (n : ℕ) (J : Ideal (ComplexExt (ZMod n))) :
    IsField (ComplexExt (ZMod n) ⧸ J) ↔ J.IsMaximal :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient J).symm

/-- **Open Problem (20) Criterion 2 (Proper Ideals):** For `n ≥ 1`, `C(ℤ_n)` admits a proper
ideal `J ≠ ⊤` with `C(ℤ_n)/J` not a field iff `n ≥ 2` and `n` is not a prime `≡ 3 (mod 4)`. -/
theorem exists_proper_nonfield_quotient_iff (n : ℕ) (hn : 1 ≤ n) :
    (∃ J : Ideal (ComplexExt (ZMod n)), J ≠ ⊤ ∧ ¬ IsField (ComplexExt (ZMod n) ⧸ J)) ↔
      2 ≤ n ∧ ¬ (n.Prime ∧ n % 4 = 3) := by
  constructor
  · rintro ⟨J, hJtop, hJnf⟩
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      apply hJtop
      rw [Ideal.eq_top_iff_one]
      have h10 : (1 : ComplexExt (ZMod 1)) = 0 :=
        ComplexExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      rw [h10]; exact J.zero_mem
    refine ⟨hn2, fun hfield => ?_⟩
    have hf : IsField (ComplexExt (ZMod n)) := (complexZMod_isField_iff n).2 hfield
    have hJbot : J = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      by_contra hx0
      rcases hf.mul_inv_cancel hx0 with ⟨y, hy⟩
      apply hJtop
      rw [Ideal.eq_top_iff_one, ← hy, mul_comm]
      exact J.mul_mem_left y hx
    subst hJbot
    have hbotmax : (⊥ : Ideal (ComplexExt (ZMod n))).IsMaximal := by
      refine ⟨⟨?_, fun K hK => ?_⟩⟩
      · intro htop
        rcases hf.exists_pair_ne with ⟨x, y, hxy⟩
        have hx : x = 0 := by
          have : x ∈ (⊥ : Ideal (ComplexExt (ZMod n))) := by rw [htop]; exact Submodule.mem_top
          exact this
        have hy : y = 0 := by
          have : y ∈ (⊥ : Ideal (ComplexExt (ZMod n))) := by rw [htop]; exact Submodule.mem_top
          exact this
        exact hxy (hx.trans hy.symm)
      · have hne : ∃ x ∈ K, x ≠ 0 := by
          by_contra hall; push Not at hall
          exact hK.ne (le_antisymm bot_le fun x hx => hall x hx)
        rcases hne with ⟨x, hxK, hx0⟩
        rcases hf.mul_inv_cancel hx0 with ⟨y, hy⟩
        rw [Ideal.eq_top_iff_one, ← hy, mul_comm]
        exact K.mul_mem_left y hxK
    exact hJnf ((quotient_isField_iff_isMaximal n ⊥).2 hbotmax)
  · rintro ⟨hn2, hnf⟩
    refine ⟨⊥, ?_, ?_⟩
    · intro htop
      have h10 : (1 : ComplexExt (ZMod n)) = 0 := by
        have : (1 : ComplexExt (ZMod n)) ∈ (⊥ : Ideal (ComplexExt (ZMod n))) := by
          rw [htop]; exact Submodule.mem_top
        exact this
      have hre : (1 : ZMod n) = 0 := congrArg ComplexExt.re h10
      have : NeZero n := ⟨by omega⟩
      have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).1 (by simpa using hre)
      have hle1 : n ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · rw [quotient_isField_iff_isMaximal]
      intro hbotmax
      have hf : IsField (ComplexExt (ZMod n)) := by
        have hfQ := (Ideal.Quotient.maximal_ideal_iff_isField_quotient (⊥ : Ideal (ComplexExt (ZMod n)))).1 hbotmax
        let e := RingEquiv.quotientBot (ComplexExt (ZMod n))
        exact
          { exists_pair_ne := by
              rcases hfQ.exists_pair_ne with ⟨x, y, hxy⟩
              exact ⟨e x, e y, fun h => hxy (e.injective h)⟩
            mul_comm := mul_comm
            mul_inv_cancel := fun {a} ha => by
              have hne : e.symm a ≠ 0 := fun h => ha (by simpa using congrArg e h)
              rcases hfQ.mul_inv_cancel hne with ⟨b, hb⟩
              have h := congrArg e hb
              rw [map_mul, e.apply_symm_apply, map_one] at h
              exact ⟨e b, h⟩ }
      exact hnf ((complexZMod_isField_iff n).1 hf)

/-- Total number of Gaussian prime factors of `n` (with multiplicity):
`Ω_{ℤ[i]}(n) = 2 v_2(n) + ∑_{p ≡ 3 (4)} v_p(n) + 2 ∑_{p ≡ 1 (4)} v_p(n)`. -/
def gaussianOmega (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (if p % 4 = 3 then 1 else 2) * n.factorization p

local instance : StrongNormalizationMonoid GaussianInt :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

lemma gaussianInt_irreducible_of_norm_prime (α : GaussianInt) (hp : α.norm.natAbs.Prime) :
    Irreducible α := by
  have hnorm_ge : α.norm.natAbs ≠ 1 := hp.ne_one
  refine ⟨fun hu => hnorm_ge (by
      rcases hu with ⟨u, rfl⟩
      have h1 : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
        rw [← Zsqrtd.norm_mul, Units.mul_inv]; simp
      have habs : (u : GaussianInt).norm.natAbs * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm.natAbs = 1 := by
        have := congrArg Int.natAbs h1; simpa [Int.natAbs_mul] using this
      exact (mul_eq_one.1 habs).1),
    fun a b hab => ?_⟩
  have hmul : α.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
    have := congrArg (fun z : GaussianInt => z.norm.natAbs) hab
    simpa [Zsqrtd.norm_mul, Int.natAbs_mul] using this
  rw [hmul] at hp
  have hunit_of_norm : ∀ z : GaussianInt, z.norm.natAbs = 1 → IsUnit z := by
    intro z hz
    have hz1 : z.norm = 1 := by
      have hnn := GaussianInt.norm_nonneg z
      omega
    refine isUnit_iff_exists_inv.2 ⟨star z, ?_⟩
    have hmulz : z * star z = (z.norm : GaussianInt) := by
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def] <;> ring
    rw [hmulz, hz1]; simp
  rcases Nat.prime_mul_iff.1 hp with ⟨_, hb1⟩ | ⟨_, ha1⟩
  · right; exact hunit_of_norm b hb1
  · left; exact hunit_of_norm a ha1

lemma gaussianInt_prime_count_nat_prime {p : ℕ} (hp : p.Prime) :
    (UniqueFactorizationMonoid.normalizedFactors (p : GaussianInt)).card =
      if p % 4 = 3 then 1 else 2 := by
  by_cases h3 : p % 4 = 3
  · simp only [h3, ↓reduceIte]
    have hirr : Irreducible (p : GaussianInt) := by
      have hpne1 : p ≠ 1 := hp.ne_one
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · rcases hu with ⟨u, hu⟩
        have h1 : (p : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
          rw [← Zsqrtd.norm_mul, ← hu, Units.mul_inv]; simp
        have hnp : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
          simp [Zsqrtd.norm_def, sq]
        rw [hnp] at h1
        have hdvd : (p : ℤ) ∣ 1 := ⟨(p : ℤ) * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm, by linarith⟩
        have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.1 hdvd
        have hle1 : p ≤ 1 := Nat.le_of_dvd (by norm_num) hp1
        omega
      · have hmul : p ^ 2 = a.norm.natAbs * b.norm.natAbs := by
          have h := congrArg (fun z : GaussianInt => z.norm.natAbs) hab
          have hnp : ((p : GaussianInt).norm).natAbs = p ^ 2 := by
            have : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by simp [Zsqrtd.norm_def, sq]
            rw [this]; simp
          rw [hnp, Zsqrtd.norm_mul, Int.natAbs_mul] at h
          exact h
        have hunit_of_norm : ∀ z : GaussianInt, z.norm.natAbs = 1 → IsUnit z := by
          intro z hz
          have hz1 : z.norm = 1 := by have hnn := GaussianInt.norm_nonneg z; omega
          refine isUnit_iff_exists_inv.2 ⟨star z, ?_⟩
          have hmulz : z * star z = (z.norm : GaussianInt) := by
            ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def] <;> ring
          rw [hmulz, hz1]; simp
        have hdvd : a.norm.natAbs ∣ p ^ 2 := ⟨b.norm.natAbs, hmul⟩
        rcases (Nat.dvd_prime_pow hp).1 hdvd with ⟨k, hk2, hka⟩
        interval_cases k
        · left; exact hunit_of_norm a (by simpa using hka)
        · exfalso
          have hnp : a.norm = (p : ℤ) := by
            have hnn := GaussianInt.norm_nonneg a
            have hka' : a.norm.natAbs = p := by simpa using hka
            omega
          have hsq : a.re ^ 2 + a.im ^ 2 = (p : ℤ) := by
            simpa [Zsqrtd.norm_def, sq, sub_neg_eq_add] using hnp
          have hmod : (a.re ^ 2 + a.im ^ 2) % 4 = (p : ℤ) % 4 := congrArg (· % 4) hsq
          have hp4 : (p : ℤ) % 4 = 3 := by omega
          rw [hp4] at hmod
          have hsq4 : ∀ t : ℤ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
            intro t
            have hr : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
            have hpow : t ^ 2 % 4 = (t % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
            rw [hpow]
            rcases hr with hr | hr | hr | hr <;> simp [hr]
          rcases hsq4 a.re with h1 | h1 <;> rcases hsq4 a.im with h2 | h2 <;> omega
        · right
          rw [hka] at hmul
          have hb1 : b.norm.natAbs = 1 := by
            have hp0 : 0 < p ^ 2 := pow_pos hp.pos 2
            nlinarith
          exact hunit_of_norm b hb1
    simpa using congrArg Multiset.card (UniqueFactorizationMonoid.normalizedFactors_irreducible hirr)
  · simp only [h3, ↓reduceIte]
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h3
    let α : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
    let β : GaussianInt := ⟨(a : ℤ), -(b : ℤ)⟩
    have hprod : (p : GaussianInt) = α * β := by
      ext
      · change (p : ℤ) = (a : ℤ) * (a : ℤ) + (-1 : ℤ) * (b : ℤ) * -(b : ℤ)
        have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
        linarith
      · change (0 : ℤ) = (a : ℤ) * -(b : ℤ) + (b : ℤ) * (a : ℤ)
        ring
    have hα_irr : Irreducible α := by
      apply gaussianInt_irreducible_of_norm_prime
      have hna : α.norm = (p : ℤ) := by
        simp only [α, Zsqrtd.norm_def]
        have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
        linarith
      rw [hna]; simpa using hp
    have hβ_irr : Irreducible β := by
      apply gaussianInt_irreducible_of_norm_prime
      have hnb : β.norm = (p : ℤ) := by
        simp only [β, Zsqrtd.norm_def]
        have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
        linarith
      rw [hnb]; simpa using hp
    rw [hprod, UniqueFactorizationMonoid.normalizedFactors_mul hα_irr.ne_zero hβ_irr.ne_zero,
        Multiset.card_add,
        congrArg Multiset.card (UniqueFactorizationMonoid.normalizedFactors_irreducible hα_irr),
        congrArg Multiset.card (UniqueFactorizationMonoid.normalizedFactors_irreducible hβ_irr)]
    simp

lemma gaussianInt_card_normalizedFactors_nat (n : ℕ) (hn : n ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors (n : GaussianInt)).card = gaussianOmega n := by
  have hfac : (n : GaussianInt) = ∏ p ∈ n.primeFactors, (p : GaussianInt) ^ n.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hn
    conv_lhs => rw [← h]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by simp
  rw [hfac]
  unfold gaussianOmega
  have hprod_card : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
      (UniqueFactorizationMonoid.normalizedFactors
        (∏ p ∈ s, (p : GaussianInt) ^ n.factorization p)).card =
      ∑ p ∈ s, (if p % 4 = 3 then 1 else 2) * n.factorization p := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert p s hps ih =>
      intro hs
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps, Finset.sum_insert hps]
      have hp_ne : ((p : GaussianInt) ^ n.factorization p) ≠ 0 := by
        apply pow_ne_zero
        intro h0
        have := congrArg Zsqrtd.re h0
        simp at this
        exact hp.ne_zero this
      have hs_ne : (∏ q ∈ s, (q : GaussianInt) ^ n.factorization q) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro q hq
        apply pow_ne_zero
        intro h0
        have := congrArg Zsqrtd.re h0
        simp at this
        exact (hs' q hq).ne_zero this
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hp_ne hs_ne, Multiset.card_add, ih hs',
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.card_nsmul,
          gaussianInt_prime_count_nat_prime hp]
      ring
  exact hprod_card n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-- **Open Problem (20) Criterion 3 (Nontrivial Proper Ideals):**
For `n ≥ 1`, `C(ℤ_n)` admits a NONTRIVIAL proper ideal `0 ⊂neq J ⊂neq C(ℤ_n)` such that
`C(ℤ_n)/J` is NOT a field **if and only if** `Ω_{ℤ[i]}(n) ≥ 3`! -/
theorem exists_nontrivial_proper_nonfield_quotient_iff (n : ℕ) (hn : 1 ≤ n) :
    (∃ J : Ideal (ComplexExt (ZMod n)), J ≠ ⊥ ∧ J ≠ ⊤ ∧ ¬ IsField (ComplexExt (ZMod n) ⧸ J)) ↔
      3 ≤ gaussianOmega n := by
  have hn0 : n ≠ 0 := by omega
  have hnG0 : (n : GaussianInt) ≠ 0 := by
    intro h; have := congrArg Zsqrtd.re h; simp at this; omega
  let f := gaussianToComplexZMod n
  have hsurj : Function.Surjective f := gaussianToComplexZMod_surjective n
  have hker : RingHom.ker f = Ideal.span {(n : GaussianInt)} := ker_gaussianToComplexZMod n
  constructor
  · rintro ⟨J, hJbot, hJtop, hJnf⟩
    obtain ⟨α, hα⟩ := IsPrincipalIdealRing.principal (Ideal.comap f J)
    have hα_span : Ideal.comap f J = Ideal.span {α} := by rwa [Ideal.submodule_span_eq] at hα
    have hα_dvd : α ∣ (n : GaussianInt) := by
      have hn_mem : (n : GaussianInt) ∈ Ideal.comap f J := by
        have : (n : GaussianInt) ∈ RingHom.ker f := by rw [hker]; exact Ideal.subset_span rfl
        rw [RingHom.mem_ker] at this
        change f (n : GaussianInt) ∈ J
        rw [this]; exact J.zero_mem
      rw [hα_span, Ideal.mem_span_singleton] at hn_mem
      exact hn_mem
    rcases hα_dvd with ⟨β, hβ⟩
    have hα0 : α ≠ 0 := fun h0 => hnG0 (by rw [hβ, h0, zero_mul])
    have hβ0 : β ≠ 0 := fun h0 => hnG0 (by rw [hβ, h0, mul_zero])
    have hα_nu : ¬ IsUnit α := by
      intro hu
      apply hJtop
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : GaussianInt) ∈ Ideal.comap f J := by
        rw [hα_span, Ideal.mem_span_singleton]; exact hu.dvd
      simpa [Ideal.mem_comap] using h1
    have hβ_nu : ¬ IsUnit β := by
      intro hu
      apply hJbot
      rw [eq_bot_iff]
      intro y hy
      rcases hsurj y with ⟨x, rfl⟩
      have hx : α ∣ x := Ideal.mem_span_singleton.1 (by rw [← hα_span]; exact hy)
      have hnx : (n : GaussianInt) ∣ x := by
        rw [hβ]
        rcases hx with ⟨c, rfl⟩
        exact ⟨((hu.unit⁻¹ : GaussianIntˣ) : GaussianInt) * c, by
          calc α * c = α * (1 * c) := by rw [one_mul]
            _ = α * ((β * ((hu.unit⁻¹ : GaussianIntˣ) : GaussianInt)) * c) := by
                have := Units.mul_inv hu.unit; rw [IsUnit.unit_spec] at this; rw [this]
            _ = α * β * (((hu.unit⁻¹ : GaussianIntˣ) : GaussianInt) * c) := by ring⟩
      have hkerx : x ∈ RingHom.ker f := by rw [hker, Ideal.mem_span_singleton]; exact hnx
      exact hkerx
    have hα_nirr : ¬ Irreducible α := by
      intro hirr
      apply hJnf
      rw [quotient_isField_iff_isMaximal]
      refine ⟨⟨hJtop, fun K hK => ?_⟩⟩
      have hcomap_lt : Ideal.comap f J < Ideal.comap f K := by
        refine lt_of_le_of_ne (Ideal.comap_mono hK.le) ?_
        intro heq
        apply hK.ne
        ext y
        rcases hsurj y with ⟨x, rfl⟩
        exact Set.ext_iff.1 (congrArg SetLike.coe heq) x
      have hα_max : (Ideal.span {α}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hirr
      rw [hα_span] at hcomap_lt
      have htopK : Ideal.comap f K = ⊤ := hα_max.out.2 _ hcomap_lt
      rw [Ideal.eq_top_iff_one]
      have : (1 : GaussianInt) ∈ Ideal.comap f K := by rw [htopK]; exact Submodule.mem_top
      simpa [Ideal.mem_comap] using this
    have hcard_n : (UniqueFactorizationMonoid.normalizedFactors (n : GaussianInt)).card =
        (UniqueFactorizationMonoid.normalizedFactors α).card +
        (UniqueFactorizationMonoid.normalizedFactors β).card := by
      rw [hβ, UniqueFactorizationMonoid.normalizedFactors_mul hα0 hβ0, Multiset.card_add]
    have hcα : 2 ≤ (UniqueFactorizationMonoid.normalizedFactors α).card := by
      by_contra hlt
      have hle1 : (UniqueFactorizationMonoid.normalizedFactors α).card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with hc0 | hc1
      · have hemp : UniqueFactorizationMonoid.normalizedFactors α = 0 :=
          Multiset.card_eq_zero.1 hc0
        have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hα0
        rw [hemp, Multiset.prod_zero] at hprod
        exact hα_nu (hprod.isUnit_iff.1 isUnit_one)
      · rcases Multiset.card_eq_one.1 hc1 with ⟨q, hq⟩
        have hqirr : Irreducible q :=
          UniqueFactorizationMonoid.irreducible_of_normalized_factor q (by rw [hq]; simp)
        have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hα0
        rw [hq, Multiset.prod_singleton] at hprod
        exact hα_nirr (hprod.irreducible_iff.1 hqirr)
    have hcβ : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors β).card := by
      by_contra hlt
      have hc0 : (UniqueFactorizationMonoid.normalizedFactors β).card = 0 := by omega
      have hemp : UniqueFactorizationMonoid.normalizedFactors β = 0 := Multiset.card_eq_zero.1 hc0
      have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hβ0
      rw [hemp, Multiset.prod_zero] at hprod
      exact hβ_nu (hprod.isUnit_iff.1 isUnit_one)
    rw [← gaussianInt_card_normalizedFactors_nat n hn0, hcard_n]
    omega
  · intro hge3
    rw [← gaussianInt_card_normalizedFactors_nat n hn0] at hge3
    set s := UniqueFactorizationMonoid.normalizedFactors (n : GaussianInt) with hs_def
    have hs_pos : 0 < s.card := by omega
    obtain ⟨q₁, hq₁⟩ := Multiset.card_pos_iff_exists_mem.1 hs_pos
    obtain ⟨s₁, hs₁⟩ := Multiset.exists_cons_of_mem hq₁
    have hs₁_pos : 0 < s₁.card := by
      have := congrArg Multiset.card hs₁; rw [Multiset.card_cons] at this; omega
    obtain ⟨q₂, hq₂⟩ := Multiset.card_pos_iff_exists_mem.1 hs₁_pos
    obtain ⟨s₂, hs₂⟩ := Multiset.exists_cons_of_mem hq₂
    have hs₂_pos : 0 < s₂.card := by
      have h1 := congrArg Multiset.card hs₁
      rw [hs₂, Multiset.card_cons, Multiset.card_cons] at h1; omega
    obtain ⟨q₃, hq₃⟩ := Multiset.card_pos_iff_exists_mem.1 hs₂_pos
    have hq1_irr : Irreducible q₁ :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q₁ (hs_def ▸ hq₁)
    have hq2_irr : Irreducible q₂ :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q₂
        (by rw [← hs_def, hs₁]; exact Multiset.mem_cons_of_mem hq₂)
    have hq3_irr : Irreducible q₃ :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q₃
        (by rw [← hs_def, hs₁, hs₂]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq₃))
    let α : GaussianInt := q₁ * q₂
    have hα_dvd : α ∣ (n : GaussianInt) := by
      have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hnG0
      rw [← hs_def, hs₁, hs₂, Multiset.prod_cons, Multiset.prod_cons] at hprod
      rcases hprod with ⟨u, hu⟩
      exact ⟨s₂.prod * (u : GaussianInt), by rw [← hu]; ring⟩
    let J : Ideal (ComplexExt (ZMod n)) := Ideal.span {f α}
    have hcomap : Ideal.comap f J = Ideal.span {α} := by
      ext x
      simp only [J, Ideal.mem_comap, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨y, hy⟩
        rcases hsurj y with ⟨c, rfl⟩
        have hdiff : x - α * c ∈ RingHom.ker f := by
          rw [RingHom.mem_ker, map_sub, map_mul, hy, sub_self]
        rw [hker, Ideal.mem_span_singleton] at hdiff
        rcases hdiff with ⟨d, hd⟩
        rcases hα_dvd with ⟨β, hβ⟩
        refine ⟨c + β * d, ?_⟩
        calc x = α * c + (x - α * c) := by ring
          _ = α * c + (n : GaussianInt) * d := by rw [hd]
          _ = α * c + (α * β) * d := by rw [hβ]
          _ = α * (c + β * d) := by ring
      · rintro ⟨c, rfl⟩
        exact ⟨f c, map_mul f α c⟩
    refine ⟨J, ?_, ?_, ?_⟩
    · intro hbot
      have hα_ker : α ∈ RingHom.ker f := by
        have : α ∈ Ideal.comap f J := by rw [hcomap]; exact Ideal.subset_span rfl
        rw [hbot] at this; exact this
      rw [hker, Ideal.mem_span_singleton] at hα_ker
      rcases hα_ker with ⟨d, hd⟩
      have hcard_le : s.card ≤ (UniqueFactorizationMonoid.normalizedFactors α).card := by
        have hd0 : d ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hd
          exact mul_ne_zero hq1_irr.ne_zero hq2_irr.ne_zero hd
        rw [hd, UniqueFactorizationMonoid.normalizedFactors_mul hnG0 hd0, Multiset.card_add, ← hs_def]
        omega
      have hcard_α : (UniqueFactorizationMonoid.normalizedFactors α).card = 2 := by
        rw [UniqueFactorizationMonoid.normalizedFactors_mul hq1_irr.ne_zero hq2_irr.ne_zero,
            Multiset.card_add,
            congrArg Multiset.card (UniqueFactorizationMonoid.normalizedFactors_irreducible hq1_irr),
            congrArg Multiset.card (UniqueFactorizationMonoid.normalizedFactors_irreducible hq2_irr)]
        simp
      omega
    · intro htop
      have h1 : (1 : GaussianInt) ∈ Ideal.span {α} := by
        rw [← hcomap, htop]; exact Submodule.mem_top
      rw [Ideal.mem_span_singleton] at h1
      rcases h1 with ⟨c, hc⟩
      have hu : IsUnit α := isUnit_iff_exists_inv.2 ⟨c, hc.symm⟩
      exact hq1_irr.not_isUnit (isUnit_of_mul_isUnit_left hu)
    · rw [quotient_isField_iff_isMaximal]
      intro hmax
      have hlt : J < Ideal.span {f q₁} := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          exact ⟨f q₂, map_mul f q₁ q₂⟩
        · intro heq
          have hq1_in : q₁ ∈ Ideal.span {α} := by
            rw [← hcomap]
            change f q₁ ∈ J
            rw [heq]; exact Ideal.subset_span rfl
          rw [Ideal.mem_span_singleton] at hq1_in
          rcases hq1_in with ⟨c, hc⟩
          have h1 : q₂ * c = 1 := by
            have : q₁ * (q₂ * c) = q₁ * 1 := by
              calc q₁ * (q₂ * c) = (q₁ * q₂) * c := by ring
                _ = q₁ := hc.symm
                _ = q₁ * 1 := (mul_one q₁).symm
            exact mul_left_cancel₀ hq1_irr.ne_zero this
          exact hq2_irr.not_isUnit (isUnit_iff_exists_inv.2 ⟨c, h1⟩)
      have htop : Ideal.span {f q₁} = ⊤ := hmax.out.2 _ hlt
      have h1_in : (1 : ComplexExt (ZMod n)) ∈ Ideal.span {f q₁} := by
        rw [htop]; exact Submodule.mem_top
      rw [Ideal.mem_span_singleton] at h1_in
      rcases h1_in with ⟨y, hy⟩
      rcases hsurj y with ⟨c, rfl⟩
      have hdiff : 1 - q₁ * c ∈ RingHom.ker f := by
        rw [RingHom.mem_ker, map_sub, map_one, map_mul, ← hy, sub_self]
      rw [hker, Ideal.mem_span_singleton] at hdiff
      rcases hdiff with ⟨d, hd⟩
      have hq1_dvd_n : q₁ ∣ (n : GaussianInt) := dvd_trans ⟨q₂, rfl⟩ hα_dvd
      rcases hq1_dvd_n with ⟨e, he⟩
      have hu1 : IsUnit q₁ := isUnit_iff_exists_inv.2 ⟨c + e * d, by
        calc q₁ * (c + e * d) = q₁ * c + (q₁ * e) * d := by ring
          _ = q₁ * c + (n : GaussianInt) * d := by rw [← he]
          _ = q₁ * c + (1 - q₁ * c) := by rw [← hd]
          _ = 1 := by ring⟩
      exact hq1_irr.not_isUnit hu1

/-! ### Open Problems (21) & (25): Complete Prime-Power Unit Group Structure of `U(C(ℤ_n))` and `U(C(ℤ_n ∪ I))` -/

/-- **Open Problem (25) Case 1 (`p = 2, e = 1`):** `U(C(ℤ_2)) ≃* Multiplicative (ZMod 2)`. -/
def units_complexZMod_two_one : (ComplexExt (ZMod 2))ˣ ≃* Multiplicative (ZMod 2) := by
  have hi_u : IsUnit (ComplexExt.iUnit (R := ZMod 2)) :=
    (ComplexExt.isUnit_iff_norm _).2 (by simp [ComplexExt.norm])
  have hi2 : hi_u.unit ^ 2 = 1 := by
    ext <;> simp [pow_succ, IsUnit.unit_spec] <;> decide
  let φ : Multiplicative (ZMod 2) →* (ComplexExt (ZMod 2))ˣ :=
    { toFun := fun a => hi_u.unit ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        have hval : (Multiplicative.toAdd (a * b)).val =
            ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % 2 := by
          simp only [toAdd_mul, ZMod.val_add]
        rw [hval, ← pow_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) 2
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hi2, one_pow, one_mul] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have ha : (Multiplicative.toAdd a).val < 2 := ZMod.val_lt _
      have hb : (Multiplicative.toAdd b).val < 2 := ZMod.val_lt _
      have hre := congrArg (fun u : (ComplexExt (ZMod 2))ˣ => (u : ComplexExt (ZMod 2)).re) hab
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hre
      have hv : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
        interval_cases h1 : (Multiplicative.toAdd a).val <;>
          interval_cases h2 : (Multiplicative.toAdd b).val <;>
          simp [pow_succ] at hre ⊢
      exact Multiplicative.toAdd.injective (ZMod.val_injective 2 hv)
    · intro u
      have hu := (isUnit_complexZMod_iff 2 (u : ComplexExt (ZMod 2))).1 u.isUnit
      have hr : (u : ComplexExt (ZMod 2)).re.val < 2 := ZMod.val_lt _
      have hi : (u : ComplexExt (ZMod 2)).im.val < 2 := ZMod.val_lt _
      interval_cases hrv : (u : ComplexExt (ZMod 2)).re.val <;>
        interval_cases hiv : (u : ComplexExt (ZMod 2)).im.val
      · simp at hu
      · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
        change hi_u.unit ^ 1 = u
        ext
        · have : (u : ComplexExt (ZMod 2)).re = 0 := by
            rw [← ZMod.natCast_zmod_val (u : ComplexExt (ZMod 2)).re, hrv]; rfl
          simp [IsUnit.unit_spec, this]
        · have : (u : ComplexExt (ZMod 2)).im = 1 := by
            rw [← ZMod.natCast_zmod_val (u : ComplexExt (ZMod 2)).im, hiv]; rfl
          simp [IsUnit.unit_spec, this]
      · refine ⟨Multiplicative.ofAdd (0 : ZMod 2), ?_⟩
        change hi_u.unit ^ 0 = u
        ext
        · have : (u : ComplexExt (ZMod 2)).re = 1 := by
            rw [← ZMod.natCast_zmod_val (u : ComplexExt (ZMod 2)).re, hrv]; rfl
          simp [IsUnit.unit_spec, this]
        · have : (u : ComplexExt (ZMod 2)).im = 0 := by
            rw [← ZMod.natCast_zmod_val (u : ComplexExt (ZMod 2)).im, hiv]; rfl
          simp [IsUnit.unit_spec, this]
      · simp at hu
  exact (MulEquiv.ofBijective φ hbij).symm

/-- Exact cardinality of `U(C(ℤ_{2^e}))` is `2^(2e - 1)` for all `e ≥ 1`. -/
lemma card_units_complexZMod_two_pow (e : ℕ) (he : 1 ≤ e) :
    Fintype.card (ComplexExt (ZMod (2 ^ e)))ˣ = 2 ^ (2 * e - 1) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  have hcard_u : Fintype.card (ComplexExt (ZMod (2 ^ e)))ˣ =
      Fintype.card {z : ComplexExt (ZMod (2 ^ e)) // IsUnit z} :=
    Fintype.card_congr
      { toFun := fun u => ⟨u.val, u.isUnit⟩
        invFun := fun z => z.2.unit
        left_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit)
        right_inv := fun z => Subtype.ext (IsUnit.unit_spec z.2) }
  rw [hcard_u]
  -- `z` is a unit iff `(z.re.val + z.im.val) % 2 = 1`
  have hchar : ∀ z : ComplexExt (ZMod (2 ^ e)),
      IsUnit z ↔ (z.re.val + z.im.val) % 2 = 1 := by
    intro z
    rw [isUnit_complexZMod_iff, Nat.coprime_pow_right_iff (by omega : 0 < e),
        Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    have hpar : (z.re.val ^ 2 + z.im.val ^ 2) % 2 = (z.re.val + z.im.val) % 2 := by
      have ha : z.re.val ^ 2 % 2 = z.re.val % 2 := by
        rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one z.re.val with h | h <;> simp [h]
      have hb : z.im.val ^ 2 % 2 = z.im.val % 2 := by
        rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one z.im.val with h | h <;> simp [h]
      omega
    omega
  -- Bijection `{z // IsUnit z} ≃ ZMod (2^e) × Fin (2^(e-1))` via `a ↦ b = 2*q + (1 - a%2)`
  have hpow_eq : 2 ^ e = 2 * 2 ^ (e - 1) := by
    cases e with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  let equiv : {z : ComplexExt (ZMod (2 ^ e)) // IsUnit z} ≃ ZMod (2 ^ e) × Fin (2 ^ (e - 1)) :=
    { toFun := fun z =>
        (z.1.re, ⟨z.1.im.val / 2, by have hlt : z.1.im.val < 2 ^ e := ZMod.val_lt z.1.im; omega⟩)
      invFun := fun p =>
        let bval : ℕ := 2 * p.2.val + (1 - p.1.val % 2)
        have hblt : bval < 2 ^ e := by
          have hlt : p.2.val < 2 ^ (e - 1) := p.2.isLt
          dsimp [bval]; omega
        ⟨⟨p.1, (bval : ZMod (2 ^ e))⟩, (hchar _).2 (by
          rw [ZMod.val_natCast_of_lt hblt]; dsimp [bval]; omega)⟩
      left_inv := fun z => by
        ext1; apply ComplexExt.ext
        · rfl
        · dsimp
          have hz := (hchar z.1).1 z.2
          have him : 2 * (z.1.im.val / 2) + (1 - z.1.re.val % 2) = z.1.im.val := by omega
          rw [him, ZMod.natCast_zmod_val]
      right_inv := fun ⟨a, ⟨q, hq⟩⟩ => by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          dsimp
          have hblt : 2 * q + (1 - a.val % 2) < 2 ^ e := by omega
          rw [ZMod.val_natCast_of_lt hblt]
          omega }
  rw [Fintype.card_congr equiv, Fintype.card_prod, ZMod.card, Fintype.card_fin, ← pow_add]
  congr 1; omega

/-- Lifting-the-exponent lemma for `5`: `5^(2^k) = 1 + 2^(k+2) * m` with `m` odd. -/
lemma lte_five (k : ℕ) : ∃ m : ℤ, m % 2 = 1 ∧ (5 : ℤ) ^ (2 ^ k) = 1 + 2 ^ (k + 2) * m := by
  induction k with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨m, hm, heq⟩
    refine ⟨m + 2 ^ (k + 1) * m ^ 2, ?_, ?_⟩
    · have h2 : (2 : ℤ) ^ (k + 1) % 2 = 0 := by
        rw [pow_succ]; exact Int.mul_emod_left _ _
      rw [Int.add_emod, Int.mul_emod, h2, zero_mul, Int.zero_emod, add_zero, Int.emod_emod]
      exact hm
    · rw [pow_succ, pow_mul, heq]
      have hpow : (2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 1 + 2) * (2 : ℤ) ^ (k + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h2x : 2 * (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 1 + 2) := by
        rw [pow_succ]; ring
      calc (1 + 2 ^ (k + 2) * m) ^ 2
          = 1 + 2 * 2 ^ (k + 2) * m + (2 ^ (k + 2) * 2 ^ (k + 2)) * m ^ 2 := by ring
        _ = 1 + 2 ^ (k + 1 + 2) * m + 2 ^ (k + 1 + 2) * 2 ^ (k + 1) * m ^ 2 := by rw [h2x, hpow]
        _ = 1 + 2 ^ (k + 1 + 2) * (m + 2 ^ (k + 1) * m ^ 2) := by ring

/-- Lifting-the-exponent lemma for `1 + 2i`: for `k ≥ 1`,
`(1 + 2i)^(2^k) = 1 + 2^(k+1)*(-1 + i) + 2^(k+2)*(u + v*i)` in `ComplexExt ℤ`. -/
lemma lte_one_add_two_i (k : ℕ) (hk : 1 ≤ k) :
    ∃ u v : ℤ, ((⟨1, 2⟩ : ComplexExt ℤ) ^ (2 ^ k)) =
      ⟨1 - 2 ^ (k + 1) + 2 ^ (k + 2) * u, 2 ^ (k + 1) + 2 ^ (k + 2) * v⟩ := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨0, 0, ?_⟩
    ext <;> simp [pow_succ] <;> norm_num
  | succ k hk ih =>
    rcases ih with ⟨u, v, heq⟩
    have hge : k + 3 ≤ 2 * (k + 1) := by omega
    let t : ℕ := 2 * (k + 1) - (k + 3)
    have ht : 2 * (k + 1) = (k + 3) + t := by omega
    refine ⟨u + 2 ^ t * ((-1 + 2 * u) ^ 2 - (1 + 2 * v) ^ 2),
            v + 2 ^ t * (2 * (-1 + 2 * u) * (1 + 2 * v)), ?_⟩
    rw [pow_succ, pow_mul, heq]
    have hpow2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ t := by
      rw [← pow_mul, mul_comm, ht, pow_add]
    have h2a : 2 * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 2) := by rw [pow_succ]; ring
    have h2b : 2 * (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 3) := by rw [pow_succ]; ring
    ext
    · simp only [sq, ComplexExt.mul_re]
      have hfactor :
          (1 - 2 ^ (k + 1) + 2 ^ (k + 2) * u) * (1 - 2 ^ (k + 1) + 2 ^ (k + 2) * u) -
          (2 ^ (k + 1) + 2 ^ (k + 2) * v) * (2 ^ (k + 1) + 2 ^ (k + 2) * v) =
          1 - 2 * 2 ^ (k + 1) + 2 * 2 ^ (k + 2) * u +
            ((2 : ℤ) ^ (k + 1)) ^ 2 * ((-1 + 2 * u) ^ 2 - (1 + 2 * v) ^ 2) := by
        rw [show (2 : ℤ) ^ (k + 2) = 2 * 2 ^ (k + 1) from by rw [pow_succ]; ring]
        ring
      rw [hfactor, h2a, h2b, hpow2]
      ring
    · simp only [sq, ComplexExt.mul_im]
      have hfactor :
          (1 - 2 ^ (k + 1) + 2 ^ (k + 2) * u) * (2 ^ (k + 1) + 2 ^ (k + 2) * v) +
          (2 ^ (k + 1) + 2 ^ (k + 2) * v) * (1 - 2 ^ (k + 1) + 2 ^ (k + 2) * u) =
          2 * 2 ^ (k + 1) + 2 * 2 ^ (k + 2) * v +
            ((2 : ℤ) ^ (k + 1)) ^ 2 * (2 * (-1 + 2 * u) * (1 + 2 * v)) := by
        rw [show (2 : ℤ) ^ (k + 2) = 2 * 2 ^ (k + 1) from by rw [pow_succ]; ring]
        ring
      rw [hfactor, h2a, h2b, hpow2]
      ring

/-- Odd-power stability for `1 + 2^r * w`: if `w = ⟨a, b⟩` and `r ≥ 2`, then
`(1 + 2^r * w)^m ≡ 1 + m * 2^r * w (mod 2^(r+1))` in `ComplexExt ℤ`. -/
lemma pow_one_add_two_pow_mod (r : ℕ) (hr : 2 ≤ r) (w : ComplexExt ℤ) (m : ℕ) :
    ∃ q : ComplexExt ℤ,
      ((1 : ComplexExt ℤ) + (2 ^ r : ℤ) * w) ^ m =
        1 + (m : ℤ) * (2 ^ r : ℤ) * w + (2 ^ (r + 1) : ℤ) * q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    have hpow : ((2 ^ r : ℤ) : ComplexExt ℤ) * ((2 ^ r : ℤ) : ComplexExt ℤ) =
        ((2 ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((2 ^ (r - 1) : ℤ) : ComplexExt ℤ) := by
      rw [← Int.cast_mul, ← Int.cast_mul]
      congr 1
      rw [← pow_add, ← pow_add]; congr 1; omega
    refine ⟨q + (2 ^ r : ℤ) * w * q + (m : ℤ) * (2 ^ (r - 1) : ℤ) * (w * w), ?_⟩
    rw [pow_succ, hq]
    have hmsucc : (((m + 1 : ℕ) : ℤ) : ComplexExt ℤ) = (m : ℤ) + 1 := by push_cast; rfl
    rw [hmsucc]
    calc (1 + (m : ℤ) * (2 ^ r : ℤ) * w + (2 ^ (r + 1) : ℤ) * q) *
            (1 + (2 ^ r : ℤ) * w)
        = 1 + ((m : ℤ) + 1) * (2 ^ r : ℤ) * w +
          (2 ^ (r + 1) : ℤ) * (q + (2 ^ r : ℤ) * w * q) +
          (m : ℤ) * (((2 ^ r : ℤ) : ComplexExt ℤ) * ((2 ^ r : ℤ) : ComplexExt ℤ)) * (w * w) := by
          ring
      _ = 1 + ((m : ℤ) + 1) * (2 ^ r : ℤ) * w +
          (2 ^ (r + 1) : ℤ) * (q + (2 ^ r : ℤ) * w * q +
            (m : ℤ) * (2 ^ (r - 1) : ℤ) * (w * w)) := by
          rw [hpow]; ring

/-- **Open Problem (25) Case 2 (`p = 2, e ≥ 2`):**
`U(C(ℤ_{2^e})) ≃* Multiplicative (ZMod 4 × ZMod (2^(e-2)) × ZMod (2^(e-1)))`. -/
def units_complexZMod_two_pow (e : ℕ) (he : 2 ≤ e) :
    (ComplexExt (ZMod (2 ^ e)))ˣ ≃*
      Multiplicative (ZMod 4 × ZMod (2 ^ (e - 2)) × ZMod (2 ^ (e - 1))) := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by norm_num)⟩
  have : NeZero (2 ^ (e - 2)) := ⟨pow_ne_zero _ (by norm_num)⟩
  have : NeZero (2 ^ (e - 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  let R := ComplexExt (ZMod (2 ^ e))
  have hi_u : IsUnit (ComplexExt.iUnit (R := ZMod (2 ^ e))) :=
    (ComplexExt.isUnit_iff_norm _).2 (by simp [ComplexExt.norm])
  have h5_u : IsUnit (5 : R) := by
    rw [ComplexExt.isUnit_iff_norm]
    have hnorm : ComplexExt.norm (5 : R) = ((25 : ℕ) : ZMod (2 ^ e)) := by
      simp [ComplexExt.norm]; norm_num
    rw [hnorm, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < e)]
    decide
  have h12_u : IsUnit (⟨1, 2⟩ : R) := by
    rw [ComplexExt.isUnit_iff_norm]
    have hnorm : ComplexExt.norm (⟨1, 2⟩ : R) = ((5 : ℕ) : ZMod (2 ^ e)) := by
      simp [ComplexExt.norm]; norm_num
    rw [hnorm, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < e)]
    decide
  let uI : Rˣ := hi_u.unit
  let u5 : Rˣ := h5_u.unit
  let u12 : Rˣ := h12_u.unit
  have huI4 : uI ^ 4 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hi_eq : (uI : R) = ComplexExt.iUnit := IsUnit.unit_spec hi_u
    rw [hi_eq, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ComplexExt.iUnit_sq]
    ring
  have hu5_ord : u5 ^ (2 ^ (e - 2)) = 1 := by
    rcases lte_five (e - 2) with ⟨m, _, hm⟩
    have hexp : (e - 2) + 2 = e := by omega
    rw [hexp] at hm
    have hcast : ((5 : ZMod (2 ^ e)) ^ (2 ^ (e - 2))) = 1 := by
      have hz : (((5 : ℤ) ^ (2 ^ (e - 2)) : ℤ) : ZMod (2 ^ e)) = 1 := by
        rw [hm]; push_cast
        have h0 : ((2 : ZMod (2 ^ e)) ^ e) = 0 := by
          norm_cast; exact ZMod.natCast_self (2 ^ e)
        simp [h0]
      simpa using hz
    ext
    · rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      change (((5 : ComplexExt (ZMod (2 ^ e))) ^ (2 ^ (e - 2))).re) = 1
      have h5pow : (5 : ComplexExt (ZMod (2 ^ e))) ^ (2 ^ (e - 2)) = ⟨(5 : ZMod (2 ^ e)) ^ (2 ^ (e - 2)), 0⟩ := by
        have hmap : ∀ k : ℕ, (5 : ComplexExt (ZMod (2 ^ e))) ^ k = ⟨(5 : ZMod (2 ^ e)) ^ k, 0⟩ := by
          intro k; induction k with
          | zero => ext <;> simp
          | succ k ih => rw [pow_succ, pow_succ, ih]; ext <;> simp
        exact hmap _
      rw [h5pow]; exact hcast
    · rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      change (((5 : ComplexExt (ZMod (2 ^ e))) ^ (2 ^ (e - 2))).im) = 0
      have hmap : ∀ k : ℕ, ((5 : ComplexExt (ZMod (2 ^ e))) ^ k).im = 0 := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [pow_succ]; simp [ih]
      exact hmap _
  have hu12_ord : u12 ^ (2 ^ (e - 1)) = 1 := by
    rcases lte_one_add_two_i (e - 1) (by omega) with ⟨u, v, huv⟩
    have hexp1 : (e - 1) + 1 = e := by omega
    have hexp2 : (e - 1) + 2 = e + 1 := by omega
    rw [hexp1, hexp2] at huv
    let proj : ComplexExt ℤ →+* R :=
      { toFun := fun z => ⟨(z.re : ZMod (2 ^ e)), (z.im : ZMod (2 ^ e))⟩
        map_one' := by ext <;> simp
        map_mul' := fun z w => by ext <;> (dsimp; push_cast; rfl)
        map_zero' := by ext <;> simp
        map_add' := fun z w => by ext <;> (dsimp; push_cast; rfl) }
    have hproj12 : proj ⟨1, 2⟩ = (u12 : R) := by
      ext <;> simp [proj, u12, IsUnit.unit_spec]
    have h0 : ((2 : ZMod (2 ^ e)) ^ e) = 0 := by
      norm_cast; exact ZMod.natCast_self (2 ^ e)
    have h0' : ((2 : ZMod (2 ^ e)) ^ (e + 1)) = 0 := by rw [pow_succ, h0, zero_mul]
    ext
    · rw [Units.val_pow_eq_pow_val, ← hproj12, ← map_pow, huv]
      simp [proj, h0, h0']
    · rw [Units.val_pow_eq_pow_val, ← hproj12, ← map_pow, huv]
      simp [proj, h0, h0']
  let G := Multiplicative (ZMod 4 × ZMod (2 ^ (e - 2)) × ZMod (2 ^ (e - 1)))
  let φ : G →* Rˣ :=
    { toFun := fun x =>
        let t := Multiplicative.toAdd x
        uI ^ t.1.val * u5 ^ t.2.1.val * u12 ^ t.2.2.val
      map_one' := by simp
      map_mul' := fun x y => by
        have hred : ∀ {M : ℕ} [NeZero M] (g : Rˣ) (hg : g ^ M = 1) (a b : ZMod M),
            g ^ (a + b).val = g ^ a.val * g ^ b.val := by
          intro M _ g hg a b
          have hval : (a + b).val = (a.val + b.val) % M := ZMod.val_add a b
          rw [hval, ← pow_add]
          have hdiv := Nat.div_add_mod (a.val + b.val) M
          conv_rhs => rw [← hdiv, pow_add, pow_mul, hg, one_pow, one_mul]
        change uI ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1).val *
               u5 ^ ((Multiplicative.toAdd x).2.1 + (Multiplicative.toAdd y).2.1).val *
               u12 ^ ((Multiplicative.toAdd x).2.2 + (Multiplicative.toAdd y).2.2).val =
               (uI ^ (Multiplicative.toAdd x).1.val * u5 ^ (Multiplicative.toAdd x).2.1.val *
                 u12 ^ (Multiplicative.toAdd x).2.2.val) *
               (uI ^ (Multiplicative.toAdd y).1.val * u5 ^ (Multiplicative.toAdd y).2.1.val *
                 u12 ^ (Multiplicative.toAdd y).2.2.val)
        rw [hred uI huI4, hred u5 hu5_ord, hred u12 hu12_ord]
        ac_rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    set a := (Multiplicative.toAdd x).1
    set b := (Multiplicative.toAdd x).2.1
    set c := (Multiplicative.toAdd x).2.2
    have ha_lt : a.val < 4 := ZMod.val_lt a
    have hb_lt : b.val < 2 ^ (e - 2) := ZMod.val_lt b
    have hc_lt : c.val < 2 ^ (e - 1) := ZMod.val_lt c
    -- Lift equation `uI^a * u5^b * u12^c = 1` to `ComplexExt ℤ` mod `2^e`
    let proj : ComplexExt ℤ →+* R :=
      { toFun := fun z => ⟨(z.re : ZMod (2 ^ e)), (z.im : ZMod (2 ^ e))⟩
        map_one' := by ext <;> simp
        map_mul' := fun z w => by ext <;> (dsimp; push_cast; rfl)
        map_zero' := by ext <;> simp
        map_add' := fun z w => by ext <;> (dsimp; push_cast; rfl) }
    have hlift : proj (ComplexExt.iUnit ^ a.val * (5 : ComplexExt ℤ) ^ b.val *
        (⟨1, 2⟩ : ComplexExt ℤ) ^ c.val) = 1 := by
      simp only [map_mul, map_pow]
      have hi_p : proj ComplexExt.iUnit = (uI : R) := by ext <;> simp [proj, uI, IsUnit.unit_spec]
      have h5_p : proj (5 : ComplexExt ℤ) = (u5 : R) := by ext <;> simp [proj, u5, IsUnit.unit_spec]
      have h12_p : proj ⟨1, 2⟩ = (u12 : R) := by ext <;> simp [proj, u12, IsUnit.unit_spec]
      rw [hi_p, h5_p, h12_p]
      have hval := congrArg (fun u : Rˣ => (u : R)) hx
      simpa [φ, a, b, c] using hval
    have hdvd_e : ∀ z : ComplexExt ℤ, proj z = 1 →
        ((2 : ℤ) ^ e ∣ z.re - 1) ∧ ((2 : ℤ) ^ e ∣ z.im) := by
      intro z hz
      have hre : ((z.re - 1 : ℤ) : ZMod (2 ^ e)) = 0 := by
        have := congrArg ComplexExt.re hz; push_cast; simp [proj] at this; rw [this, sub_self]
      have him : ((z.im : ℤ) : ZMod (2 ^ e)) = 0 := by
        have := congrArg ComplexExt.im hz; simpa [proj] using this
      exact ⟨by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re - 1) (2 ^ e)).1 hre,
             by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd z.im (2 ^ e)).1 him⟩
    -- Step 1: reduce mod 4 to prove `2 ∣ c.val` and `a.val = 0`!
    let zprod : ComplexExt ℤ :=
      ComplexExt.iUnit ^ a.val * (5 : ComplexExt ℤ) ^ b.val * (⟨1, 2⟩ : ComplexExt ℤ) ^ c.val
    have h4_dvd : ((4 : ℤ) ∣ zprod.re - 1) ∧ ((4 : ℤ) ∣ zprod.im) := by
      rcases hdvd_e zprod hlift with ⟨hr, hi⟩
      have h4e : (4 : ℤ) ∣ (2 : ℤ) ^ e := by
        have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        rw [this]; exact pow_dvd_pow 2 he
      exact ⟨dvd_trans h4e hr, dvd_trans h4e hi⟩
    let mod4 : ComplexExt ℤ →+* ComplexExt (ZMod 4) :=
      { toFun := fun z => ⟨(z.re : ZMod 4), (z.im : ZMod 4)⟩
        map_one' := by ext <;> simp
        map_mul' := fun z w => by ext <;> (dsimp; push_cast; rfl)
        map_zero' := by ext <;> simp
        map_add' := fun z w => by ext <;> (dsimp; push_cast; rfl) }
    have hmod4_eq : mod4 zprod = 1 := by
      ext
      · change ((zprod.re : ℤ) : ZMod 4) = 1
        have : ((zprod.re - 1 : ℤ) : ZMod 4) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by simpa using h4_dvd.1)
        push_cast at this; exact sub_eq_zero.1 this
      · change ((zprod.im : ℤ) : ZMod 4) = 0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by simpa using h4_dvd.2)
    have h5_mod4 : mod4 (5 : ComplexExt ℤ) = 1 := by ext <;> decide
    have h12sq_mod4 : mod4 (⟨1, 2⟩ : ComplexExt ℤ) ^ 2 = 1 := by
      rw [← map_pow]; ext <;> decide
    have h12_mod4 : mod4 (⟨1, 2⟩ : ComplexExt ℤ) ^ c.val =
        mod4 (⟨1, 2⟩ : ComplexExt ℤ) ^ (c.val % 2) := by
      have hdiv := Nat.div_add_mod c.val 2
      conv_lhs => rw [← hdiv, pow_add, pow_mul, h12sq_mod4, one_pow, one_mul]
    simp only [zprod, map_mul, map_pow, h5_mod4, one_pow, mul_one, h12_mod4] at hmod4_eq
    have ha0_and_ceven : a.val = 0 ∧ c.val % 2 = 0 := by
      have hc2 : c.val % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases h1 : a.val <;> interval_cases h2 : c.val % 2
      · exact ⟨rfl, rfl⟩
      all_goals
        exfalso
        have hre := congrArg ComplexExt.re hmod4_eq
        have him := congrArg ComplexExt.im hmod4_eq
        simp [mod4, pow_succ] at hre him
        first | exact absurd hre (by decide) | exact absurd him (by decide)
    rcases ha0_and_ceven with ⟨ha0, hc_even⟩
    -- Step 2: prove `c.val = 0` using `lte_one_add_two_i` and `pow_one_add_two_pow_mod`!
    have hc0 : c.val = 0 := by
      by_contra hc_ne
      have hc_pos : 0 < c.val := Nat.pos_of_ne_zero hc_ne
      -- Write `c.val = 2^k * m` with `m` odd and `1 ≤ k ≤ e - 2`!
      set k := c.val.factorization 2
      set m := c.val / 2 ^ k
      have hk_dvd : 2 ^ k ∣ c.val := Nat.ordProj_dvd c.val 2
      have hcm : c.val = 2 ^ k * m := (Nat.mul_div_cancel' hk_dvd).symm
      have hk_ge1 : 1 ≤ k := by
        have h2c : 2 ∣ c.val := Nat.dvd_of_mod_eq_zero hc_even
        exact Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hc_ne |>.1 h2c
      have hk_le : k ≤ e - 2 := by
        by_contra hgt
        have hge : e - 1 ≤ k := by omega
        have hle_c : 2 ^ (e - 1) ≤ c.val :=
          le_trans (Nat.pow_le_pow_right (by omega) hge) (Nat.le_of_dvd hc_pos hk_dvd)
        omega
      have hm_odd : m % 2 = 1 := by
        have hnot2 : ¬ (2 ∣ m) := by
          intro h2m
          have hpow1 : 2 ^ (k + 1) ∣ c.val := by
            rcases h2m with ⟨t, ht⟩
            exact ⟨t, by rw [hcm, ht, pow_succ]; ring⟩
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hc_ne).1 hpow1
          omega
        omega
      -- Evaluate `(1 + 2i)^(2^k * m)` via `lte_one_add_two_i` + `pow_one_add_two_pow_mod`
      rcases lte_one_add_two_i k hk_ge1 with ⟨u, v, huv⟩
      have heq_w : (⟨1, 2⟩ : ComplexExt ℤ) ^ (2 ^ k) =
          1 + (2 ^ (k + 1) : ℤ) * ⟨-1 + 2 * u, 1 + 2 * v⟩ := by
        rw [huv]
        ext
        · simp only [ComplexExt.add_re, ComplexExt.one_re, ComplexExt.mul_re,
                     ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
          rw [show (2 : ℤ) ^ (k + 2) = 2 ^ (k + 1) * 2 from by rw [pow_succ]]; ring
        · simp only [ComplexExt.add_im, ComplexExt.one_im, ComplexExt.mul_im,
                     ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
          rw [show (2 : ℤ) ^ (k + 2) = 2 ^ (k + 1) * 2 from by rw [pow_succ]]; ring
      rcases pow_one_add_two_pow_mod (k + 1) (by omega) ⟨-1 + 2 * u, 1 + 2 * v⟩ m with ⟨q, hq⟩
      have h12_pow : (⟨1, 2⟩ : ComplexExt ℤ) ^ c.val =
          1 + (m : ℤ) * (2 ^ (k + 1) : ℤ) * ⟨-1 + 2 * u, 1 + 2 * v⟩ + (2 ^ (k + 2) : ℤ) * q := by
        rw [hcm, pow_mul, heq_w, hq]
      -- Compute imaginary part of `zprod = 5^b * (1 + 2i)^c` modulo `2^(k + 2)`!
      have him_dvd : (2 : ℤ) ^ (k + 2) ∣ zprod.im := by
        have hk2_le : k + 2 ≤ e := by omega
        exact dvd_trans (pow_dvd_pow 2 hk2_le) (hdvd_e zprod hlift).2
      have h5_pow_re : ((5 : ComplexExt ℤ) ^ b.val).re = (5 : ℤ) ^ b.val ∧
                       ((5 : ComplexExt ℤ) ^ b.val).im = 0 := by
        induction b.val with
        | zero => simp
        | succ t iht =>
          rw [pow_succ, pow_succ]
          exact ⟨by simp [iht.1, iht.2], by simp [iht.1, iht.2]⟩
      have hzprod_im : zprod.im = (5 : ℤ) ^ b.val *
          ((m : ℤ) * 2 ^ (k + 1) * (1 + 2 * v) + 2 ^ (k + 2) * q.im) := by
        simp only [zprod, ha0, pow_zero, one_mul, h12_pow, ComplexExt.mul_im,
                   h5_pow_re.1, h5_pow_re.2, zero_mul, add_zero,
                   ComplexExt.add_im, ComplexExt.one_im, ComplexExt.mul_re,
                   ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
        ring
      rw [hzprod_im] at him_dvd
      have hdiv2 : (2 : ℤ) ^ (k + 2) ∣ (5 : ℤ) ^ b.val * ((m : ℤ) * 2 ^ (k + 1) * (1 + 2 * v)) := by
        have hterm : (2 : ℤ) ^ (k + 2) ∣ (5 : ℤ) ^ b.val * (2 ^ (k + 2) * q.im) :=
          ⟨(5 : ℤ) ^ b.val * q.im, by ring⟩
        have hsub := dvd_sub him_dvd hterm
        convert hsub using 1; ring
      have hcancel : (2 : ℤ) ∣ (5 : ℤ) ^ b.val * (m : ℤ) * (1 + 2 * v) := by
        rcases hdiv2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hpos : (2 : ℤ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        apply mul_left_cancel₀ hpos
        have h2k : (2 : ℤ) ^ (k + 2) = 2 ^ (k + 1) * 2 := by rw [pow_succ]
        calc (2 : ℤ) ^ (k + 1) * ((5 : ℤ) ^ b.val * (m : ℤ) * (1 + 2 * v))
            = (5 : ℤ) ^ b.val * ((m : ℤ) * 2 ^ (k + 1) * (1 + 2 * v)) := by ring
          _ = 2 ^ (k + 2) * t := ht
          _ = 2 ^ (k + 1) * (2 * t) := by rw [h2k]; ring
      have h5odd : ((5 : ℤ) ^ b.val) % 2 = 1 := by
        induction b.val with
        | zero => norm_num
        | succ t iht => rw [pow_succ, Int.mul_emod, iht]; norm_num
      have hmod2 : ((5 : ℤ) ^ b.val * (m : ℤ) * (1 + 2 * v)) % 2 = 1 := by
        have hm' : (m : ℤ) % 2 = 1 := by exact_mod_cast hm_odd
        rw [Int.mul_emod ((5 : ℤ) ^ b.val * (m : ℤ)), Int.mul_emod ((5 : ℤ) ^ b.val), h5odd, hm']
        omega
      rcases hcancel with ⟨t, ht⟩
      omega
    -- Step 3: prove `b.val = 0` using `lte_five`!
    have hb0 : b.val = 0 := by
      by_contra hb_ne
      have hb_pos : 0 < b.val := Nat.pos_of_ne_zero hb_ne
      have he3 : 3 ≤ e := by
        by_contra hlt
        have he2 : e = 2 := by omega
        subst he2
        have hb1 : b.val < 1 := by simpa using hb_lt
        omega
      set k := b.val.factorization 2
      set m := b.val / 2 ^ k
      have hk_dvd : 2 ^ k ∣ b.val := Nat.ordProj_dvd b.val 2
      have hbm : b.val = 2 ^ k * m := (Nat.mul_div_cancel' hk_dvd).symm
      have hk_le : k ≤ e - 3 := by
        by_contra hgt
        have hge : e - 2 ≤ k := by omega
        have hle_b : 2 ^ (e - 2) ≤ b.val :=
          le_trans (Nat.pow_le_pow_right (by omega) hge) (Nat.le_of_dvd hb_pos hk_dvd)
        omega
      have hm_odd : m % 2 = 1 := by
        have hnot2 : ¬ (2 ∣ m) := by
          intro h2m
          have hpow1 : 2 ^ (k + 1) ∣ b.val := by
            rcases h2m with ⟨t, ht⟩
            exact ⟨t, by rw [hbm, ht, pow_succ]; ring⟩
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb_ne).1 hpow1
          omega
        omega
      rcases lte_five k with ⟨w, hw_odd, hw_eq⟩
      -- Expand `(1 + 2^(k+2)*w)^m` via `pow_one_add_two_pow_mod` in `ComplexExt ℤ`!
      rcases pow_one_add_two_pow_mod (k + 2) (by omega) ⟨w, 0⟩ m with ⟨q, hq⟩
      have h5b : (5 : ComplexExt ℤ) ^ b.val =
          1 + (m : ℤ) * (2 ^ (k + 2) : ℤ) * ⟨w, 0⟩ + (2 ^ (k + 3) : ℤ) * q := by
        rw [hbm, pow_mul]
        have h5k : (5 : ComplexExt ℤ) ^ (2 ^ k) = 1 + (2 ^ (k + 2) : ℤ) * ⟨w, 0⟩ := by
          have hmap : ∀ t : ℕ, (5 : ComplexExt ℤ) ^ t = ⟨(5 : ℤ) ^ t, 0⟩ := by
            intro t; induction t with
            | zero => ext <;> simp
            | succ t iht => rw [pow_succ, pow_succ, iht]; ext <;> simp
          rw [hmap, hw_eq]
          ext
          · simp only [ComplexExt.add_re, ComplexExt.one_re, ComplexExt.mul_re,
                       ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
            ring
          · simp only [ComplexExt.add_im, ComplexExt.one_im, ComplexExt.mul_im,
                       ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
            ring
        rw [h5k, hq]
      have hre_dvd : (2 : ℤ) ^ (k + 3) ∣ zprod.re - 1 := by
        have hk3_le : k + 3 ≤ e := by omega
        exact dvd_trans (pow_dvd_pow 2 hk3_le) (hdvd_e zprod hlift).1
      have hzprod_re : zprod.re - 1 = (m : ℤ) * 2 ^ (k + 2) * w + 2 ^ (k + 3) * q.re := by
        simp only [zprod, ha0, hc0, pow_zero, one_mul, mul_one, h5b,
                   ComplexExt.add_re, ComplexExt.one_re, ComplexExt.mul_re, ComplexExt.mul_im,
                   ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
        ring
      rw [hzprod_re] at hre_dvd
      have hdiv2 : (2 : ℤ) ^ (k + 3) ∣ (m : ℤ) * 2 ^ (k + 2) * w := by
        have hsub := dvd_sub hre_dvd (dvd_mul_right ((2 : ℤ) ^ (k + 3)) q.re)
        convert hsub using 1; ring
      have hcancel : (2 : ℤ) ∣ (m : ℤ) * w := by
        rcases hdiv2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hpos : (2 : ℤ) ^ (k + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
        apply mul_left_cancel₀ hpos
        have h2k : (2 : ℤ) ^ (k + 3) = 2 ^ (k + 2) * 2 := by rw [pow_succ]
        calc (2 : ℤ) ^ (k + 2) * ((m : ℤ) * w)
            = (m : ℤ) * 2 ^ (k + 2) * w := by ring
          _ = 2 ^ (k + 3) * t := ht
          _ = 2 ^ (k + 2) * (2 * t) := by rw [h2k]; ring
      have hmod2 : ((m : ℤ) * w) % 2 = 1 := by
        have hm' : (m : ℤ) % 2 = 1 := by exact_mod_cast hm_odd
        rw [Int.mul_emod, hm', hw_odd]; norm_num
      rcases hcancel with ⟨t, ht⟩
      omega
    -- Conclude `x = 1`!
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · exact ZMod.val_injective 4 (by simpa [a] using ha0)
    · apply Prod.ext
      · exact ZMod.val_injective (2 ^ (e - 2)) (by simpa [b] using hb0)
      · exact ZMod.val_injective (2 ^ (e - 1)) (by simpa [c] using hc0)
  have hcard : Fintype.card G = Fintype.card Rˣ := by
    rw [card_units_complexZMod_two_pow e (by omega)]
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ _)]
    simp only [Fintype.card_prod, ZMod.card]
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_add, ← pow_add]
    congr 1; omega
  have hbij : Function.Bijective φ :=
    ⟨hinj, (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩ |>.2⟩
  exact (MulEquiv.ofBijective φ hbij).symm

/-- Hensel lifting of `√(-1)` modulo `p^e` for any odd prime `p ≡ 1 (mod 4)`. -/
lemma hensel_sqrt_neg_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) :
    ∀ e : ℕ, 1 ≤ e → ∃ s : ℤ, (p : ℤ) ^ e ∣ s ^ 2 + 1 := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    have : Fact p.Prime := ⟨hp⟩
    have hne3 : p % 4 ≠ 3 := by omega
    rcases ZMod.exists_sq_eq_neg_one_iff.2 hne3 with ⟨s0, hs0⟩
    rcases ZMod.intCast_surjective s0 with ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    have hz : ((s ^ 2 + 1 : ℤ) : ZMod p) = 0 := by
      push_cast; rw [sq, ← hs0, neg_add_cancel]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (s ^ 2 + 1) p).1 hz
  | succ k hk ih =>
    rcases ih with ⟨s, m, hm⟩
    have : Fact p.Prime := ⟨hp⟩
    have hp_odd : p ≠ 2 := by omega
    have h2s_ne : ((2 * s : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ 2 * s := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * s) p).1 h0
      have hp_primeZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
      rcases hp_primeZ.dvd_or_dvd hdvd with h2 | hs
      · have : p ∣ 2 := Int.natCast_dvd_natCast.1 h2
        have := Nat.le_of_dvd (by norm_num) this
        have := hp.two_le
        omega
      · have hp1 : (p : ℤ) ∣ s ^ 2 + 1 := dvd_trans (dvd_pow_self _ (by omega : k ≠ 0)) ⟨m, hm⟩
        have h1d : (p : ℤ) ∣ 1 := by
          have := dvd_sub hp1 (dvd_mul_of_dvd_left hs s)
          convert this using 1; ring
        have : p ∣ 1 := Int.natCast_dvd_natCast.1 h1d
        have := Nat.le_of_dvd (by norm_num) this
        have := hp.two_le
        omega
    obtain ⟨u0, hu0⟩ : ∃ u0 : ZMod p, ((2 * s : ℤ) : ZMod p) * u0 = 1 :=
      ⟨((2 * s : ℤ) : ZMod p)⁻¹, mul_inv_cancel₀ h2s_ne⟩
    rcases ZMod.intCast_surjective u0 with ⟨u, rfl⟩
    have h1_sub : (p : ℤ) ∣ 1 - 2 * s * u := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have : ((2 * s : ℤ) : ZMod p) * (u : ZMod p) = 1 := hu0
      push_cast at this
      rw [mul_assoc, ← mul_assoc (2 : ZMod p), this, sub_self]
    rcases h1_sub with ⟨r, hr⟩
    refine ⟨s - (p : ℤ) ^ k * m * u, ?_⟩
    have h2k : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (2 * k) := pow_dvd_pow _ (by omega)
    rcases h2k with ⟨t, ht⟩
    refine ⟨m * r + t * m ^ 2 * u ^ 2, ?_⟩
    calc (s - (p : ℤ) ^ k * m * u) ^ 2 + 1
        = (s ^ 2 + 1) - 2 * s * u * ((p : ℤ) ^ k * m) + ((p : ℤ) ^ k) ^ 2 * m ^ 2 * u ^ 2 := by ring
      _ = (p : ℤ) ^ k * m * (1 - 2 * s * u) + (p : ℤ) ^ (2 * k) * m ^ 2 * u ^ 2 := by
          rw [hm, ← pow_mul, mul_comm 2 k]; ring
      _ = (p : ℤ) ^ k * m * ((p : ℤ) * r) + ((p : ℤ) ^ (k + 1) * t) * m ^ 2 * u ^ 2 := by
          rw [hr, ht]
      _ = (p : ℤ) ^ (k + 1) * (m * r + t * m ^ 2 * u ^ 2) := by rw [pow_succ]; ring

/-- **Open Problem (25) Case 3 (`p ≡ 1 (mod 4), e ≥ 1`):**
`C(ℤ_{p^e}) ≃+* ℤ_{p^e} × ℤ_{p^e}`, hence `U(C(ℤ_{p^e})) ≃* U(ℤ_{p^e}) × U(ℤ_{p^e})`. -/
def complexZMod_prime_mod1_pow_equiv (p e : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) (he : 1 ≤ e) :
    ComplexExt (ZMod (p ^ e)) ≃+* ZMod (p ^ e) × ZMod (p ^ e) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let sZ : ℤ := (hensel_sqrt_neg_one hp h1 e he).choose
  have hsZ : (p : ℤ) ^ e ∣ sZ ^ 2 + 1 := (hensel_sqrt_neg_one hp h1 e he).choose_spec
  let s : ZMod (p ^ e) := (sZ : ZMod (p ^ e))
  have hs2 : s ^ 2 = -1 := by
    have hz : ((sZ ^ 2 + 1 : ℤ) : ZMod (p ^ e)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).2 (by simpa using hsZ)
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h2u : IsUnit (2 : ZMod (p ^ e)) := by
    rw [show (2 : ZMod (p ^ e)) = ((2 : ℕ) : ZMod (p ^ e)) from rfl, ZMod.isUnit_iff_coprime,
        Nat.coprime_pow_right_iff (by omega : 0 < e)]
    have hne2 : p ≠ 2 := by omega
    exact (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hne2)
  have hsu : IsUnit s := isUnit_iff_exists_inv.2 ⟨-s, by rw [mul_neg, ← sq, hs2, neg_neg]⟩
  have h2su : IsUnit (2 * s) := h2u.mul hsu
  let inv2 : ZMod (p ^ e) := (h2u.unit⁻¹ : (ZMod (p ^ e))ˣ)
  let inv2s : ZMod (p ^ e) := (h2su.unit⁻¹ : (ZMod (p ^ e))ˣ)
  have h2_inv2 : (2 : ZMod (p ^ e)) * inv2 = 1 := by
    simpa [inv2, IsUnit.unit_spec] using Units.mul_inv h2u.unit
  have h2s_inv2s : (2 * s) * inv2s = 1 := by
    simpa [inv2s, IsUnit.unit_spec] using Units.mul_inv h2su.unit
  exact
    { toFun := fun z => (z.re + s * z.im, z.re - s * z.im)
      invFun := fun uv => ⟨(uv.1 + uv.2) * inv2, (uv.1 - uv.2) * inv2s⟩
      left_inv := fun z => by
        ext
        · dsimp
          calc (z.re + s * z.im + (z.re - s * z.im)) * inv2
              = z.re * (2 * inv2) := by ring
            _ = z.re := by rw [h2_inv2, mul_one]
        · dsimp
          calc (z.re + s * z.im - (z.re - s * z.im)) * inv2s
              = z.im * (2 * s * inv2s) := by ring
            _ = z.im := by rw [h2s_inv2s, mul_one]
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext <;> dsimp
        · calc (u + v) * inv2 + s * ((u - v) * inv2s)
              = (u + v) * inv2 + (u - v) * (s * inv2s) := by ring
            _ = (u + v) * inv2 + (u - v) * inv2 := by
                have hseq : s * inv2s = inv2 := by
                  have hmul : (2 : ZMod (p ^ e)) * (s * inv2s) = (2 : ZMod (p ^ e)) * inv2 := by
                    rw [← mul_assoc, h2s_inv2s, h2_inv2]
                  calc s * inv2s = inv2 * ((2 : ZMod (p ^ e)) * (s * inv2s)) := by
                        rw [← mul_assoc, mul_comm inv2, h2_inv2, one_mul]
                    _ = inv2 * ((2 : ZMod (p ^ e)) * inv2) := by rw [hmul]
                    _ = inv2 := by rw [h2_inv2, mul_one]
                rw [hseq]
            _ = u * (2 * inv2) := by ring
            _ = u := by rw [h2_inv2, mul_one]
        · calc (u + v) * inv2 - s * ((u - v) * inv2s)
              = (u + v) * inv2 - (u - v) * (s * inv2s) := by ring
            _ = (u + v) * inv2 - (u - v) * inv2 := by
                have hseq : s * inv2s = inv2 := by
                  have hmul : (2 : ZMod (p ^ e)) * (s * inv2s) = (2 : ZMod (p ^ e)) * inv2 := by
                    rw [← mul_assoc, h2s_inv2s, h2_inv2]
                  calc s * inv2s = inv2 * ((2 : ZMod (p ^ e)) * (s * inv2s)) := by
                        rw [← mul_assoc, mul_comm inv2, h2_inv2, one_mul]
                    _ = inv2 * ((2 : ZMod (p ^ e)) * inv2) := by rw [hmul]
                    _ = inv2 := by rw [h2_inv2, mul_one]
                rw [hseq]
            _ = v * (2 * inv2) := by ring
            _ = v := by rw [h2_inv2, mul_one]
      map_mul' := fun z w => by
        apply Prod.ext
        · change (z.re * w.re - z.im * w.im) + s * (z.re * w.im + z.im * w.re) =
            (z.re + s * z.im) * (w.re + s * w.im)
          symm
          calc (z.re + s * z.im) * (w.re + s * w.im)
              = z.re * w.re + s ^ 2 * (z.im * w.im) + s * (z.re * w.im + z.im * w.re) := by ring
            _ = (z.re * w.re - z.im * w.im) + s * (z.re * w.im + z.im * w.re) := by rw [hs2]; ring
        · change (z.re * w.re - z.im * w.im) - s * (z.re * w.im + z.im * w.re) =
            (z.re - s * z.im) * (w.re - s * w.im)
          symm
          calc (z.re - s * z.im) * (w.re - s * w.im)
              = z.re * w.re + s ^ 2 * (z.im * w.im) - s * (z.re * w.im + z.im * w.re) := by ring
            _ = (z.re * w.re - z.im * w.im) - s * (z.re * w.im + z.im * w.re) := by rw [hs2]; ring
      map_add' := fun z w => by
        apply Prod.ext <;> simp <;> ring }

def units_complexZMod_prime_mod1_pow (p e : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) (he : 1 ≤ e) :
    (ComplexExt (ZMod (p ^ e)))ˣ ≃* (ZMod (p ^ e))ˣ × (ZMod (p ^ e))ˣ :=
  (Units.mapEquiv (complexZMod_prime_mod1_pow_equiv p e hp h1 he).toMulEquiv).trans
    MulEquiv.prodUnits

/-- Odd-prime binomial lifting lemma in `ComplexExt ℤ`:
for any odd prime `p`, `k ≥ 1`, and `w : ComplexExt ℤ`,
`(1 + p^k * w)^p = 1 + p^(k+1) * w + p^(k+2) * q` for some `q : ComplexExt ℤ`. -/
lemma odd_prime_binomial_lift {p : ℕ} (hp : p.Prime) (hodd : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k)
    (w : ComplexExt ℤ) :
    ∃ q : ComplexExt ℤ,
      ((1 : ComplexExt ℤ) + ((p : ℤ) ^ k : ℤ) * w) ^ p =
        1 + ((p : ℤ) ^ (k + 1) : ℤ) * w + ((p : ℤ) ^ (k + 2) : ℤ) * q := by
  rw [add_comm, add_pow]
  have hterm : ∀ j ∈ Finset.range (p + 1), 2 ≤ j →
      ∃ qj : ComplexExt ℤ,
        (((p : ℤ) ^ k : ℤ) * w) ^ j * (1 : ComplexExt ℤ) ^ (p - j) * (p.choose j : ComplexExt ℤ) =
          ((p : ℤ) ^ (k + 2) : ℤ) * qj := by
    intro j hj h2j
    rw [Finset.mem_range] at hj
    simp only [one_pow, mul_one, mul_pow]
    by_cases hjp : j = p
    · subst j
      have hge : k + 2 ≤ k * p := by nlinarith
      refine ⟨((p : ℤ) ^ (k * p - (k + 2)) : ℤ) * w ^ p * (p.choose p : ComplexExt ℤ), ?_⟩
      have hpow : (((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) ^ p =
          ((p : ℤ) ^ (k + 2) : ℤ) * ((p : ℤ) ^ (k * p - (k + 2)) : ℤ) := by
        rw [← Int.cast_pow, ← Int.cast_mul, ← pow_mul, ← pow_add]
        congr 1; congr 1; omega
      rw [hpow]; ring
    · have hlt : j < p := by omega
      have hpdvd : p ∣ p.choose j := by
        have hpfac : ∀ n : ℕ, p ∣ n.factorial ↔ p ≤ n := by
          intro n; induction n with
          | zero =>
            simp only [Nat.factorial_zero, Nat.dvd_one]
            exact ⟨fun h => by have := hp.two_le; omega, fun h => by have := hp.two_le; omega⟩
          | succ n ih =>
            rw [Nat.factorial_succ, hp.dvd_mul, ih]
            constructor
            · rintro (h | h)
              · exact Nat.le_of_dvd (Nat.succ_pos n) h
              · omega
            · intro hle
              by_cases heq : p = n + 1
              · left; exact heq ▸ dvd_rfl
              · right; omega
        have hfac := Nat.choose_mul_factorial_mul_factorial hlt.le
        have hpdvd_lhs : p ∣ p.choose j * j.factorial * (p - j).factorial := by
          rw [hfac]
          exact (hpfac p).2 le_rfl
        have hnd1 : ¬ (p ∣ (p - j).factorial) := fun h => by have := (hpfac (p - j)).1 h; omega
        have hnd2 : ¬ (p ∣ j.factorial) := fun h => by have := (hpfac j).1 h; omega
        have h1 := (hp.dvd_mul.1 hpdvd_lhs).resolve_right hnd1
        exact (hp.dvd_mul.1 h1).resolve_right hnd2
      rcases hpdvd with ⟨c, hc⟩
      have hge : k + 1 ≤ k * j := by nlinarith
      refine ⟨((p : ℤ) ^ (k * j - (k + 1)) : ℤ) * w ^ j * (c : ComplexExt ℤ), ?_⟩
      have hpow : (((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) ^ j * (p.choose j : ComplexExt ℤ) =
          ((p : ℤ) ^ (k + 2) : ℤ) * (((p : ℤ) ^ (k * j - (k + 1)) : ℤ) * (c : ComplexExt ℤ)) := by
        rw [hc, Nat.cast_mul, ← Int.cast_pow]
        have hcastp : (p : ComplexExt ℤ) = ((p : ℤ) : ComplexExt ℤ) := by simp
        rw [hcastp]
        have hpeq : (((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) ^ j * ((p : ℤ) : ComplexExt ℤ) =
            ((p : ℤ) ^ (k + 2) : ℤ) * ((p : ℤ) ^ (k * j - (k + 1)) : ℤ) := by
          rw [← Int.cast_pow, ← Int.cast_mul, ← Int.cast_mul, ← pow_mul, ← pow_succ, ← pow_add]
          congr 1; congr 1; omega
        calc (((p : ℤ) ^ k) ^ j : ℤ) * (((p : ℤ) : ComplexExt ℤ) * (c : ComplexExt ℤ))
            = ((((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) ^ j * ((p : ℤ) : ComplexExt ℤ)) * (c : ComplexExt ℤ) := by
              rw [Int.cast_pow]; ring
          _ = ((p : ℤ) ^ (k + 2) : ℤ) * ((p : ℤ) ^ (k * j - (k + 1)) : ℤ) * (c : ComplexExt ℤ) := by
              rw [hpeq]
          _ = ((p : ℤ) ^ (k + 2) : ℤ) * (((p : ℤ) ^ (k * j - (k + 1)) : ℤ) * (c : ComplexExt ℤ)) := by
              ring
      calc (((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) ^ j * w ^ j * (p.choose j : ComplexExt ℤ)
          = ((((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) ^ j * (p.choose j : ComplexExt ℤ)) * w ^ j := by ring
        _ = ((p : ℤ) ^ (k + 2) : ℤ) * (((p : ℤ) ^ (k * j - (k + 1)) : ℤ) * (c : ComplexExt ℤ)) * w ^ j := by
            rw [hpow]
        _ = ((p : ℤ) ^ (k + 2) : ℤ) * (((p : ℤ) ^ (k * j - (k + 1)) : ℤ) * w ^ j * (c : ComplexExt ℤ)) := by
            ring
  -- Split `range (p + 1)` into `j = 0`, `j = 1`, and `j ≥ 2`
  have hsplit : ∑ j ∈ Finset.range (p + 1),
      (((p : ℤ) ^ k : ℤ) * w) ^ j * (1 : ComplexExt ℤ) ^ (p - j) * (p.choose j : ComplexExt ℤ) =
      1 + ((p : ℤ) ^ (k + 1) : ℤ) * w +
      ∑ j ∈ (Finset.range (p + 1)).filter (fun j => 2 ≤ j),
        (((p : ℤ) ^ k : ℤ) * w) ^ j * (1 : ComplexExt ℤ) ^ (p - j) * (p.choose j : ComplexExt ℤ) := by
    have h01 : Finset.range (p + 1) = {0, 1} ∪ (Finset.range (p + 1)).filter (fun j => 2 ≤ j) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter]; omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (p + 1)).filter (fun j => 2 ≤ j)) := by
      rw [Finset.disjoint_left]; intro j hj h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hj h2; omega
    conv_lhs => rw [h01]
    rw [Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    have h1term : (((p : ℤ) ^ k : ℤ) * w) ^ 1 * (1 : ComplexExt ℤ) ^ (p - 1) * (p.choose 1 : ComplexExt ℤ) =
        ((p : ℤ) ^ (k + 1) : ℤ) * w := by
      simp only [pow_one, one_pow, mul_one, Nat.choose_one_right]
      have hpz : (p : ComplexExt ℤ) = ((p : ℤ) : ComplexExt ℤ) := by simp
      rw [hpz]
      have hpow : (((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) * ((p : ℤ) : ComplexExt ℤ) =
          ((p : ℤ) ^ (k + 1) : ℤ) := by
        rw [← Int.cast_mul, ← pow_succ]
      calc (((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) * w * ((p : ℤ) : ComplexExt ℤ)
          = ((((p : ℤ) ^ k : ℤ) : ComplexExt ℤ) * ((p : ℤ) : ComplexExt ℤ)) * w := by ring
        _ = ((p : ℤ) ^ (k + 1) : ℤ) * w := by rw [hpow]
    rw [h1term]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [hsplit]
  have hsum_dvd : ∃ q : ComplexExt ℤ,
      ∑ j ∈ (Finset.range (p + 1)).filter (fun j => 2 ≤ j),
        (((p : ℤ) ^ k : ℤ) * w) ^ j * (1 : ComplexExt ℤ) ^ (p - j) * (p.choose j : ComplexExt ℤ) =
      ((p : ℤ) ^ (k + 2) : ℤ) * q := by
    have hmem : ∀ j ∈ (Finset.range (p + 1)).filter (fun j => 2 ≤ j),
        ∃ qj : ComplexExt ℤ,
          (((p : ℤ) ^ k : ℤ) * w) ^ j * (1 : ComplexExt ℤ) ^ (p - j) * (p.choose j : ComplexExt ℤ) =
          ((p : ℤ) ^ (k + 2) : ℤ) * qj := by
      intro j hj
      rw [Finset.mem_filter] at hj
      exact hterm j hj.1 hj.2
    choose qf hqf using hmem
    refine ⟨∑ j ∈ ((Finset.range (p + 1)).filter (fun j => 2 ≤ j)).attach, qf j.1 j.2, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach ((Finset.range (p + 1)).filter (fun j => 2 ≤ j))]
    exact Finset.sum_congr rfl fun j _ => hqf j.1 j.2
  rcases hsum_dvd with ⟨q, hq⟩
  exact ⟨q, by rw [hq]⟩

/-- Iterated odd-prime lifting: `(1 + p * w)^(p^r) = 1 + p^(r+1) * w + p^(r+2) * q`. -/
lemma odd_prime_pow_lift {p : ℕ} (hp : p.Prime) (hodd : 3 ≤ p) (w : ComplexExt ℤ) (r : ℕ) :
    ∃ q : ComplexExt ℤ,
      ((1 : ComplexExt ℤ) + (p : ℤ) * w) ^ (p ^ r) =
        1 + ((p : ℤ) ^ (r + 1) : ℤ) * w + ((p : ℤ) ^ (r + 2) : ℤ) * q := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    rcases ih with ⟨q, hq⟩
    have hrewrite : (1 : ComplexExt ℤ) + ((p : ℤ) ^ (r + 1) : ℤ) * w + ((p : ℤ) ^ (r + 2) : ℤ) * q =
        1 + ((p : ℤ) ^ (r + 1) : ℤ) * (w + (p : ℤ) * q) := by
      have hp2 : (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) =
          ((p : ℤ) ^ (r + 1) : ℤ) * ((p : ℤ) : ComplexExt ℤ) := by
        rw [← Int.cast_mul, ← pow_succ]
      rw [hp2]; ring
    rcases odd_prime_binomial_lift hp hodd (r + 1) (by omega) (w + (p : ℤ) * q) with ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    rw [pow_succ, pow_mul, hq, hrewrite, hq']
    have hp3 : (((p : ℤ) ^ (r + 1 + 1) : ℤ) : ComplexExt ℤ) * ((p : ℤ) : ComplexExt ℤ) =
        ((p : ℤ) ^ (r + 1 + 2) : ℤ) := by
      rw [← Int.cast_mul, ← pow_succ]
    calc 1 + ((p : ℤ) ^ (r + 1 + 1) : ℤ) * (w + (p : ℤ) * q) + ((p : ℤ) ^ (r + 1 + 2) : ℤ) * q'
        = 1 + ((p : ℤ) ^ (r + 1 + 1) : ℤ) * w +
          (((p : ℤ) ^ (r + 1 + 1) : ℤ) * (p : ℤ)) * q + ((p : ℤ) ^ (r + 1 + 2) : ℤ) * q' := by ring
      _ = 1 + ((p : ℤ) ^ (r + 1 + 1) : ℤ) * w + ((p : ℤ) ^ (r + 1 + 2) : ℤ) * (q + q') := by
          rw [hp3]; ring

/-- Multiplicative stability `(1 + p^r * w)^m ≡ 1 + m * p^r * w (mod p^(r+1))` for `r ≥ 1`. -/
lemma pow_one_add_prime_pow_mod (p r : ℕ) (hr : 1 ≤ r) (w : ComplexExt ℤ) (m : ℕ) :
    ∃ q : ComplexExt ℤ,
      ((1 : ComplexExt ℤ) + ((p : ℤ) ^ r : ℤ) * w) ^ m =
        1 + (m : ℤ) * ((p : ℤ) ^ r : ℤ) * w + ((p : ℤ) ^ (r + 1) : ℤ) * q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    have hpow : (((p : ℤ) ^ r : ℤ) : ComplexExt ℤ) * (((p : ℤ) ^ r : ℤ) : ComplexExt ℤ) =
        ((p : ℤ) ^ (r + 1) : ℤ) * ((p : ℤ) ^ (r - 1) : ℤ) := by
      rw [← Int.cast_mul, ← Int.cast_mul, ← pow_add, ← pow_add]
      congr 1; congr 1; omega
    refine ⟨q + ((p : ℤ) ^ r : ℤ) * w * q + (m : ℤ) * ((p : ℤ) ^ (r - 1) : ℤ) * (w * w), ?_⟩
    rw [pow_succ, hq]
    have hmsucc : (((m + 1 : ℕ) : ℤ) : ComplexExt ℤ) = (m : ℤ) + 1 := by push_cast; rfl
    rw [hmsucc]
    calc (1 + (m : ℤ) * ((p : ℤ) ^ r : ℤ) * w + ((p : ℤ) ^ (r + 1) : ℤ) * q) *
            (1 + ((p : ℤ) ^ r : ℤ) * w)
        = 1 + ((m : ℤ) + 1) * ((p : ℤ) ^ r : ℤ) * w +
          ((p : ℤ) ^ (r + 1) : ℤ) * (q + ((p : ℤ) ^ r : ℤ) * w * q) +
          (m : ℤ) * ((((p : ℤ) ^ r : ℤ) : ComplexExt ℤ) * (((p : ℤ) ^ r : ℤ) : ComplexExt ℤ)) * (w * w) := by
          ring
      _ = 1 + ((m : ℤ) + 1) * ((p : ℤ) ^ r : ℤ) * w +
          ((p : ℤ) ^ (r + 1) : ℤ) * (q + ((p : ℤ) ^ r : ℤ) * w * q +
            (m : ℤ) * ((p : ℤ) ^ (r - 1) : ℤ) * (w * w)) := by
          rw [hpow]; ring

/-- Exact cardinality of `U(C(ℤ_{p^e}))` for `p ≡ 3 (mod 4), e ≥ 1` is `p^(2*(e-1)) * (p^2 - 1)`. -/
lemma card_units_complexZMod_prime_mod3_pow (p e : ℕ) [NeZero (p ^ e)] (hp : p.Prime)
    (h3 : p % 4 = 3) (he : 1 ≤ e) :
    Fintype.card (ComplexExt (ZMod (p ^ e)))ˣ = (p ^ 2 - 1) * p ^ (e - 1) * p ^ (e - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard_u : Fintype.card (ComplexExt (ZMod (p ^ e)))ˣ =
      Fintype.card {z : ComplexExt (ZMod (p ^ e)) // IsUnit z} :=
    Fintype.card_congr
      { toFun := fun u => ⟨u.val, u.isUnit⟩
        invFun := fun z => z.2.unit
        left_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit)
        right_inv := fun z => Subtype.ext (IsUnit.unit_spec z.2) }
  rw [hcard_u]
  -- `z` is NOT a unit iff `p ∣ z.re.val ∧ p ∣ z.im.val`!
  have hnonunit_iff : ∀ z : ComplexExt (ZMod (p ^ e)),
      ¬ IsUnit z ↔ p ∣ z.re.val ∧ p ∣ z.im.val := by
    intro z
    rw [isUnit_complexZMod_iff, Nat.coprime_pow_right_iff (by omega : 0 < e),
        Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]
    constructor
    · intro hdvd
      have hz0 : ((z.re.val : ZMod p) ^ 2 + (z.im.val : ZMod p) ^ 2) = 0 := by
        have := (ZMod.natCast_eq_zero_iff (z.re.val ^ 2 + z.im.val ^ 2) p).2 hdvd
        simpa using this
      have hre0 : (z.re.val : ZMod p) = 0 := by
        by_contra hne
        have him0 : (z.im.val : ZMod p) ≠ 0 := by
          intro hi; rw [hi] at hz0
          simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, sq_eq_zero_iff] at hz0
          exact hne hz0
        have hsq : ((z.re.val : ZMod p) * (z.im.val : ZMod p)⁻¹) ^ 2 = -1 := by
          have : (z.re.val : ZMod p) ^ 2 = -((z.im.val : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hz0
          rw [mul_pow, this, neg_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 him0)]
        exact (ZMod.exists_sq_eq_neg_one_iff.1 ⟨_, by rw [← sq, hsq]⟩) h3
      have him0 : (z.im.val : ZMod p) = 0 := by
        rw [hre0] at hz0
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, sq_eq_zero_iff] at hz0
        exact hz0
      exact ⟨(ZMod.natCast_eq_zero_iff _ p).1 hre0, (ZMod.natCast_eq_zero_iff _ p).1 him0⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨p * a ^ 2 + p * b ^ 2, by rw [ha, hb]; ring⟩
  -- Count non-units via bijection `{z // ¬ IsUnit z} ≃ Fin (p^(e-1)) × Fin (p^(e-1))`
  have hpow_eq : p ^ e = p * p ^ (e - 1) := by
    cases e with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  let nuEquiv : {z : ComplexExt (ZMod (p ^ e)) // ¬ IsUnit z} ≃
      Fin (p ^ (e - 1)) × Fin (p ^ (e - 1)) :=
    { toFun := fun z =>
        (⟨z.1.re.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt z.1.re) hpow_eq)⟩,
         ⟨z.1.im.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt z.1.im) hpow_eq)⟩)
      invFun := fun q =>
        have h1 : p * q.1.val < p ^ e := by nlinarith [q.1.isLt, hp.pos]
        have h2 : p * q.2.val < p ^ e := by nlinarith [q.2.isLt, hp.pos]
        ⟨⟨((p * q.1.val : ℕ) : ZMod (p ^ e)), ((p * q.2.val : ℕ) : ZMod (p ^ e))⟩,
         (hnonunit_iff _).2 ⟨by rw [ZMod.val_natCast_of_lt h1]; exact dvd_mul_right _ _,
                             by rw [ZMod.val_natCast_of_lt h2]; exact dvd_mul_right _ _⟩⟩
      left_inv := fun z => by
        rcases (hnonunit_iff z.1).1 z.2 with ⟨hr, hi⟩
        ext1; apply ComplexExt.ext <;> dsimp
        · rw [Nat.mul_div_cancel' hr, ZMod.natCast_zmod_val]
        · rw [Nat.mul_div_cancel' hi, ZMod.natCast_zmod_val]
      right_inv := fun ⟨q1, q2⟩ => by
        have h1 : p * q1.val < p ^ e := by nlinarith [q1.isLt, hp.pos]
        have h2 : p * q2.val < p ^ e := by nlinarith [q2.isLt, hp.pos]
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [ZMod.val_natCast_of_lt h1, Nat.mul_div_cancel_left _ hp.pos]
        · rw [ZMod.val_natCast_of_lt h2, Nat.mul_div_cancel_left _ hp.pos] }
  have hnu_card : Fintype.card {z : ComplexExt (ZMod (p ^ e)) // ¬ IsUnit z} =
      p ^ (e - 1) * p ^ (e - 1) := by
    rw [Fintype.card_congr nuEquiv, Fintype.card_prod, Fintype.card_fin]
  have hsum : Fintype.card {z : ComplexExt (ZMod (p ^ e)) // IsUnit z} +
      Fintype.card {z : ComplexExt (ZMod (p ^ e)) // ¬ IsUnit z} =
      Fintype.card (ComplexExt (ZMod (p ^ e))) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  rw [ComplexExt.card_eq, ZMod.card, hnu_card] at hsum
  have htot : p ^ e * p ^ e = p ^ 2 * (p ^ (e - 1) * p ^ (e - 1)) := by
    rw [hpow_eq]; ring
  have hsub : (p ^ 2 - 1) * p ^ (e - 1) * p ^ (e - 1) + p ^ (e - 1) * p ^ (e - 1) =
      p ^ 2 * (p ^ (e - 1) * p ^ (e - 1)) := by
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    zify [h1]; ring
  omega

/-- **Open Problem (25) Case 4 (`p ≡ 3 (mod 4), e ≥ 1`):**
`U(C(ℤ_{p^e})) ≃* Multiplicative (ZMod (p^2 - 1) × ZMod (p^(e-1)) × ZMod (p^(e-1)))`. -/
noncomputable def units_complexZMod_prime_mod3_pow (p e : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (he : 1 ≤ e) :
    (ComplexExt (ZMod (p ^ e)))ˣ ≃*
      Multiplicative (ZMod (p ^ 2 - 1) × ZMod (p ^ (e - 1)) × ZMod (p ^ (e - 1))) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ 2 - 1) := ⟨by have h2 := hp.two_le; have h4 : 4 ≤ p ^ 2 := (by nlinarith); omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have hodd : 3 ≤ p := by have := hp.two_le; omega
  let R := ComplexExt (ZMod (p ^ e))
  let F := ComplexExt (ZMod p)
  -- Reduction homomorphism `red : R →+* F`
  have hpdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
  let red : ComplexExt (ZMod (p ^ e)) →+* ComplexExt (ZMod p) :=
    { toFun := fun z => ⟨ZMod.castHom hpdvd (ZMod p) z.re, ZMod.castHom hpdvd (ZMod p) z.im⟩
      map_one' := by
        apply ComplexExt.ext
        · change ZMod.castHom hpdvd (ZMod p) 1 = 1; exact map_one _
        · change ZMod.castHom hpdvd (ZMod p) 0 = 0; exact map_zero _
      map_mul' := fun z w => by apply ComplexExt.ext <;> simp [map_sub, map_add, map_mul]
      map_zero' := by apply ComplexExt.ext <;> simp
      map_add' := fun z w => by apply ComplexExt.ext <;> simp [map_add] }
  -- `U(F)` is cyclic of order `p^2 - 1` (keep `Field F` strictly local to avoid instance shadowing!)
  have hex_gen : ∃ g0 : Fˣ, orderOf g0 = p ^ 2 - 1 ∧ g0 ^ (p ^ 2 - 1) = 1 := by
    letI : Field F := ((complexZMod_isField_iff p).2 ⟨hp, h3⟩).toField
    have hcardF : Fintype.card Fˣ = p ^ 2 - 1 := by
      have h1 := Fintype.card_units (α := F)
      rw [ComplexExt.card_eq, ZMod.card] at h1
      simpa [sq] using h1
    obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := Fˣ)
    refine ⟨g0, ?_, ?_⟩
    · rw [← hcardF, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg0
    · rw [← hcardF]; exact pow_card_eq_one
  let g0 : Fˣ := hex_gen.choose
  have hg0_ord : orderOf g0 = p ^ 2 - 1 := hex_gen.choose_spec.1
  have hg0_pow_one : g0 ^ (p ^ 2 - 1) = 1 := hex_gen.choose_spec.2
  -- Lift `g0` arbitrarily to `g1 ∈ Rˣ` and project onto the `(p^2 - 1)`-torsion via `g := g1 ^ (p^(e-1))`
  let lift_z : R := ⟨((g0 : F).re.val : ZMod (p ^ e)), ((g0 : F).im.val : ZMod (p ^ e))⟩
  have hred_lift : red lift_z = (g0 : F) := by
    ext <;> simp only [red, lift_z, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                       map_natCast, ZMod.natCast_zmod_val]
  have hlift_u : IsUnit lift_z := by
    rw [isUnit_complexZMod_iff, Nat.coprime_pow_right_iff (by omega : 0 < e),
        Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hz : ComplexExt.norm (g0 : F) = 0 := by
      have h1 : ComplexExt.norm (red lift_z) = ((lift_z.re.val ^ 2 + lift_z.im.val ^ 2 : ℕ) : ZMod p) := by
        simp only [ComplexExt.norm, red, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        have hr : ZMod.castHom hpdvd (ZMod p) lift_z.re = (lift_z.re.val : ZMod p) := by
          have := congrArg (ZMod.castHom hpdvd (ZMod p)) (ZMod.natCast_zmod_val lift_z.re)
          simpa using this.symm
        have hi : ZMod.castHom hpdvd (ZMod p) lift_z.im = (lift_z.im.val : ZMod p) := by
          have := congrArg (ZMod.castHom hpdvd (ZMod p)) (ZMod.natCast_zmod_val lift_z.im)
          simpa using this.symm
        rw [hr, hi]; push_cast; rfl
      rw [← hred_lift, h1, ZMod.natCast_eq_zero_iff]
      exact hdvd
    have hgu := (ComplexExt.isUnit_iff_norm (g0 : F)).1 g0.isUnit
    rw [hz] at hgu
    exact not_isUnit_zero hgu
  let g1 : Rˣ := hlift_u.unit
  let g : Rˣ := g1 ^ (p ^ (e - 1))
  -- Define `uP = 1 + p` and `uPi = 1 + p * i` in `Rˣ`
  let proj : ComplexExt ℤ →+* R :=
    { toFun := fun z => ⟨(z.re : ZMod (p ^ e)), (z.im : ZMod (p ^ e))⟩
      map_one' := by ext <;> simp
      map_mul' := fun z w => by ext <;> (dsimp; push_cast; rfl)
      map_zero' := by ext <;> simp
      map_add' := fun z w => by ext <;> (dsimp; push_cast; rfl) }
  have h1p_red : ∀ w : ComplexExt ℤ, red (proj (1 + ((p : ℤ) : ComplexExt ℤ) * w)) = 1 := by
    intro w
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    ext
    · simp only [red, proj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_intCast,
                 ComplexExt.add_re, ComplexExt.one_re, ComplexExt.mul_re,
                 ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
      push_cast; simp [hp0]
    · simp only [red, proj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_intCast,
                 ComplexExt.add_im, ComplexExt.one_im, ComplexExt.mul_im,
                 ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
      push_cast; simp [hp0]
  have h1p_u : ∀ w : ComplexExt ℤ, IsUnit (proj (1 + ((p : ℤ) : ComplexExt ℤ) * w)) := by
    intro w
    rw [ComplexExt.isUnit_iff_norm, ← ZMod.natCast_zmod_val (ComplexExt.norm _),
        ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < e),
        Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hnorm_cast : ZMod.castHom hpdvd (ZMod p) (ComplexExt.norm (proj (1 + ((p : ℤ) : ComplexExt ℤ) * w))) = 1 := by
      have h1 := congrArg ComplexExt.norm (h1p_red w)
      simp only [ComplexExt.norm, red, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                 ComplexExt.one_re, ComplexExt.one_im] at h1
      simpa [ComplexExt.norm, map_add, map_pow] using h1
    have hzero : ZMod.castHom hpdvd (ZMod p) (ComplexExt.norm (proj (1 + ((p : ℤ) : ComplexExt ℤ) * w))) = 0 := by
      rw [← ZMod.natCast_zmod_val (ComplexExt.norm _), map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdvd
    have h10 : (1 : ZMod p) = 0 := hnorm_cast.symm.trans hzero
    exact one_ne_zero h10
  let uP : Rˣ := (h1p_u 1).unit
  let uPi : Rˣ := (h1p_u ComplexExt.iUnit).unit
  -- Every kernel element `z` with `red z = 1` satisfies `z ^ (p^(e-1)) = 1`!
  have hker_pow : ∀ z : R, red z = 1 → z ^ (p ^ (e - 1)) = 1 := by
    intro z hz
    have hre_p : p ∣ (z.re - 1).val := by
      have h0 : ZMod.castHom hpdvd (ZMod p) (z.re - 1) = 0 := by
        have := congrArg ComplexExt.re hz
        change ZMod.castHom hpdvd (ZMod p) z.re = 1 at this
        rw [map_sub, map_one, this, sub_self]
      rw [← ZMod.natCast_zmod_val (z.re - 1), map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have him_p : p ∣ z.im.val := by
      have h0 : ZMod.castHom hpdvd (ZMod p) z.im = 0 := congrArg ComplexExt.im hz
      rw [← ZMod.natCast_zmod_val z.im, map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    rcases hre_p with ⟨a, ha⟩
    rcases him_p with ⟨b, hb⟩
    have hz_eq : z = proj (1 + ((p : ℤ) : ComplexExt ℤ) * ⟨(a : ℤ), (b : ℤ)⟩) := by
      ext
      · simp only [proj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                   ComplexExt.add_re, ComplexExt.one_re, ComplexExt.mul_re,
                   ComplexExt.intCast_re, ComplexExt.intCast_im]
        push_cast
        have h1 : ((p : ZMod (p ^ e)) * (a : ZMod (p ^ e))) = z.re - 1 := by
          rw [← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]
        rw [h1]; ring
      · simp only [proj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                   ComplexExt.add_im, ComplexExt.one_im, ComplexExt.mul_im,
                   ComplexExt.intCast_re, ComplexExt.intCast_im]
        push_cast
        rw [zero_add, zero_mul, add_zero, ← Nat.cast_mul, ← hb, ZMod.natCast_zmod_val]
    rcases odd_prime_pow_lift hp hodd ⟨(a : ℤ), (b : ℤ)⟩ (e - 1) with ⟨q, hq⟩
    have hexp1 : (e - 1) + 1 = e := by omega
    have hexp2 : (e - 1) + 2 = e + 1 := by omega
    rw [hexp1, hexp2] at hq
    have hp0 : ((p : ZMod (p ^ e)) ^ e) = 0 := by norm_cast; exact ZMod.natCast_self (p ^ e)
    have hp0' : ((p : ZMod (p ^ e)) ^ (e + 1)) = 0 := by rw [pow_succ, hp0, zero_mul]
    rw [hz_eq, ← map_pow, hq]
    ext
    · simp only [proj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                 ComplexExt.add_re, ComplexExt.one_re, ComplexExt.mul_re,
                 ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
      push_cast; simp [hp0, hp0']
    · simp only [proj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                 ComplexExt.add_im, ComplexExt.one_im, ComplexExt.mul_im,
                 ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
      push_cast; simp [hp0, hp0']
  -- Orders of `g`, `uP`, `uPi`:
  have hg_ord : g ^ (p ^ 2 - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change ((g1 : R) ^ (p ^ (e - 1))) ^ (p ^ 2 - 1) = 1
    rw [← pow_mul, mul_comm, pow_mul]
    apply hker_pow
    rw [map_pow]
    have hred1 : red (g1 : R) = (g0 : F) := by
      simpa [g1, IsUnit.unit_spec] using hred_lift
    rw [hred1]
    have hv : ((g0 ^ (p ^ 2 - 1) : Fˣ) : F) = 1 := by rw [hg0_pow_one]; rfl
    rwa [Units.val_pow_eq_pow_val] at hv
  have huP_ord : uP ^ (p ^ (e - 1)) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply hker_pow
    simpa [uP, IsUnit.unit_spec] using h1p_red 1
  have huPi_ord : uPi ^ (p ^ (e - 1)) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply hker_pow
    simpa [uPi, IsUnit.unit_spec] using h1p_red ComplexExt.iUnit
  let G := Multiplicative (ZMod (p ^ 2 - 1) × ZMod (p ^ (e - 1)) × ZMod (p ^ (e - 1)))
  let φ : G →* Rˣ :=
    { toFun := fun x =>
        let t := Multiplicative.toAdd x
        g ^ t.1.val * uP ^ t.2.1.val * uPi ^ t.2.2.val
      map_one' := by simp
      map_mul' := fun x y => by
        have hred : ∀ {M : ℕ} [NeZero M] (u : Rˣ) (hu : u ^ M = 1) (a b : ZMod M),
            u ^ (a + b).val = u ^ a.val * u ^ b.val := by
          intro M _ u hu a b
          have hval : (a + b).val = (a.val + b.val) % M := ZMod.val_add a b
          rw [hval, ← pow_add]
          have hdiv := Nat.div_add_mod (a.val + b.val) M
          conv_rhs => rw [← hdiv, pow_add, pow_mul, hu, one_pow, one_mul]
        change g ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1).val *
               uP ^ ((Multiplicative.toAdd x).2.1 + (Multiplicative.toAdd y).2.1).val *
               uPi ^ ((Multiplicative.toAdd x).2.2 + (Multiplicative.toAdd y).2.2).val =
               (g ^ (Multiplicative.toAdd x).1.val * uP ^ (Multiplicative.toAdd x).2.1.val *
                 uPi ^ (Multiplicative.toAdd x).2.2.val) *
               (g ^ (Multiplicative.toAdd y).1.val * uP ^ (Multiplicative.toAdd y).2.1.val *
                 uPi ^ (Multiplicative.toAdd y).2.2.val)
        rw [hred g hg_ord, hred uP huP_ord, hred uPi huPi_ord]
        ac_rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    set k := (Multiplicative.toAdd x).1
    set a := (Multiplicative.toAdd x).2.1
    set b := (Multiplicative.toAdd x).2.2
    have hk_lt : k.val < p ^ 2 - 1 := ZMod.val_lt k
    have ha_lt : a.val < p ^ (e - 1) := ZMod.val_lt a
    have hb_lt : b.val < p ^ (e - 1) := ZMod.val_lt b
    -- Step 1: reduce mod `p` to get `k.val = 0`!
    have hk0 : k.val = 0 := by
      have hred_eq : red (φ x : R) = 1 := by rw [hx]; simp
      have hred_uP : red (uP : R) = 1 := by simpa [uP, IsUnit.unit_spec] using h1p_red 1
      have hred_uPi : red (uPi : R) = 1 := by simpa [uPi, IsUnit.unit_spec] using h1p_red ComplexExt.iUnit
      have hred_g : red (g : R) = (g0 : F) ^ (p ^ (e - 1)) := by
        change red ((g1 : R) ^ (p ^ (e - 1))) = _
        rw [map_pow]
        have : red (g1 : R) = (g0 : F) := by simpa [g1, IsUnit.unit_spec] using hred_lift
        rw [this]
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_pow_eq_pow_val,
                 map_mul, map_pow, hred_uP, hred_uPi, one_pow, mul_one, hred_g] at hred_eq
      have hg0_pow : g0 ^ (p ^ (e - 1) * k.val) = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul]
        exact hred_eq
      have hdvd : p ^ 2 - 1 ∣ p ^ (e - 1) * k.val :=
        (dvd_of_eq hg0_ord.symm).trans (orderOf_dvd_of_pow_eq_one hg0_pow)
      have hcop : Nat.Coprime (p ^ 2 - 1) (p ^ (e - 1)) := by
        refine Nat.Coprime.pow_right (e - 1) ?_
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hpd
        have h1 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
        have hle : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
        have hsub : p ^ 2 - (p ^ 2 - 1) = 1 := by omega
        have hp1 : p ∣ 1 := hsub ▸ Nat.dvd_sub h1 hpd
        have := Nat.le_of_dvd (by norm_num) hp1
        omega
      have hk_dvd : p ^ 2 - 1 ∣ k.val := hcop.dvd_of_dvd_mul_left hdvd
      exact Nat.eq_zero_of_dvd_of_lt hk_dvd hk_lt
    -- Step 2: prove `a.val = 0 ∧ b.val = 0` using `odd_prime_pow_lift` & `pow_one_add_prime_pow_mod`!
    have hab0 : a.val = 0 ∧ b.val = 0 := by
      by_contra hne
      have hab_ne : a.val ≠ 0 ∨ b.val ≠ 0 := by
        by_contra hboth; push Not at hboth; exact hne hboth
      let r : ℕ :=
        if a.val = 0 then b.val.factorization p
        else if b.val = 0 then a.val.factorization p
        else min (a.val.factorization p) (b.val.factorization p)
      have hr_dvd_a : p ^ r ∣ a.val := by
        by_cases ha0 : a.val = 0
        · simp [ha0]
        · by_cases hb0 : b.val = 0
          · simp only [r, ha0, hb0, ↓reduceIte]; exact Nat.ordProj_dvd a.val p
          · simp only [r, ha0, hb0, ↓reduceIte]
            exact dvd_trans (pow_dvd_pow p (min_le_left _ _)) (Nat.ordProj_dvd a.val p)
      have hr_dvd_b : p ^ r ∣ b.val := by
        by_cases ha0 : a.val = 0
        · simp only [r, ha0, ↓reduceIte]; exact Nat.ordProj_dvd b.val p
        · by_cases hb0 : b.val = 0
          · simp [hb0]
          · simp only [r, ha0, hb0, ↓reduceIte]
            exact dvd_trans (pow_dvd_pow p (min_le_right _ _)) (Nat.ordProj_dvd b.val p)
      have hr_le : r + 2 ≤ e := by
        have hlt_pow : p ^ r < p ^ (e - 1) := by
          by_cases ha0 : a.val = 0
          · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (hab_ne.resolve_left (not_not.2 ha0))
            exact lt_of_le_of_lt (Nat.le_of_dvd hb_pos hr_dvd_b) hb_lt
          · exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hr_dvd_a) ha_lt
        have hr_lt_e1 : r < e - 1 := by
          by_contra hge
          have : p ^ (e - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
          omega
        omega
      let a' := a.val / p ^ r
      let b' := b.val / p ^ r
      have ha_eq : a.val = p ^ r * a' := (Nat.mul_div_cancel' hr_dvd_a).symm
      have hb_eq : b.val = p ^ r * b' := (Nat.mul_div_cancel' hr_dvd_b).symm
      have hnot_both_dvd : ¬ (p ∣ a') ∨ ¬ (p ∣ b') := by
        by_cases ha0 : a.val = 0
        · right
          have hb_ne : b.val ≠ 0 := hab_ne.resolve_left (not_not.2 ha0)
          intro hpb
          have hpow1 : p ^ (r + 1) ∣ b.val := by
            rcases hpb with ⟨t, ht⟩; exact ⟨t, by rw [hb_eq, ht, pow_succ]; ring⟩
          have hle := (hp.pow_dvd_iff_le_factorization hb_ne).1 hpow1
          have hreq : r = b.val.factorization p := by simp [r, ha0]
          omega
        · by_cases hb0 : b.val = 0
          · left
            intro hpa
            have hpow1 : p ^ (r + 1) ∣ a.val := by
              rcases hpa with ⟨t, ht⟩; exact ⟨t, by rw [ha_eq, ht, pow_succ]; ring⟩
            have hle := (hp.pow_dvd_iff_le_factorization ha0).1 hpow1
            have hreq : r = a.val.factorization p := by simp [r, ha0, hb0]
            omega
          · by_cases hmin : a.val.factorization p ≤ b.val.factorization p
            · left
              intro hpa
              have hpow1 : p ^ (r + 1) ∣ a.val := by
                rcases hpa with ⟨t, ht⟩; exact ⟨t, by rw [ha_eq, ht, pow_succ]; ring⟩
              have hle := (hp.pow_dvd_iff_le_factorization ha0).1 hpow1
              have hreq : r = a.val.factorization p := by simp [r, ha0, hb0, hmin]
              omega
            · right
              intro hpb
              have hpow1 : p ^ (r + 1) ∣ b.val := by
                rcases hpb with ⟨t, ht⟩; exact ⟨t, by rw [hb_eq, ht, pow_succ]; ring⟩
              have hle := (hp.pow_dvd_iff_le_factorization hb0).1 hpow1
              have hreq : r = b.val.factorization p := by
                simp only [r, ha0, hb0, ↓reduceIte]; exact min_eq_right (le_of_not_ge hmin)
              omega
      -- Compute `(1 + p)^a * (1 + p*i)^b` in `ComplexExt ℤ` modulo `p^(r + 2)`!
      rcases odd_prime_pow_lift hp hodd 1 r with ⟨q1, hq1⟩
      rcases odd_prime_pow_lift hp hodd ComplexExt.iUnit r with ⟨q2, hq2⟩
      have hp_split : (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) =
          ((p : ℤ) ^ (r + 1) : ℤ) * ((p : ℤ) : ComplexExt ℤ) := by
        rw [← Int.cast_mul, ← pow_succ]
      have h1P_r : ((1 : ComplexExt ℤ) + ((p : ℤ) : ComplexExt ℤ) * 1) ^ (p ^ r) =
          1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (1 + ((p : ℤ) : ComplexExt ℤ) * q1) := by
        rw [hq1, hp_split]; ring
      have h1Pi_r : ((1 : ComplexExt ℤ) + ((p : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) ^ (p ^ r) =
          1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (ComplexExt.iUnit + ((p : ℤ) : ComplexExt ℤ) * q2) := by
        rw [hq2, hp_split]; ring
      rcases pow_one_add_prime_pow_mod p (r + 1) (by omega) (1 + ((p : ℤ) : ComplexExt ℤ) * q1) a' with ⟨s1, hs1⟩
      rcases pow_one_add_prime_pow_mod p (r + 1) (by omega) (ComplexExt.iUnit + ((p : ℤ) : ComplexExt ℤ) * q2) b' with ⟨s2, hs2⟩
      let Z : ComplexExt ℤ :=
        ((1 : ComplexExt ℤ) + ((p : ℤ) : ComplexExt ℤ) * 1) ^ a.val *
        ((1 : ComplexExt ℤ) + ((p : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) ^ b.val
      have hZ_proj : proj Z = 1 := by
        simp only [Z, map_mul, map_pow]
        have hu1 : proj (1 + ((p : ℤ) : ComplexExt ℤ) * 1) = (uP : R) := by
          simp [uP, IsUnit.unit_spec]
        have hu2 : proj (1 + ((p : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) = (uPi : R) := by
          simp [uPi, IsUnit.unit_spec]
        rw [hu1, hu2]
        have hval := congrArg (fun u : Rˣ => (u : R)) hx
        simpa [φ, k, a, b, hk0] using hval
      have hZ_dvd : ((p : ℤ) ^ (r + 2) ∣ Z.re - 1) ∧ ((p : ℤ) ^ (r + 2) ∣ Z.im) := by
        have hre : ((Z.re - 1 : ℤ) : ZMod (p ^ e)) = 0 := by
          have := congrArg ComplexExt.re hZ_proj
          push_cast; simp [proj] at this; rw [this, sub_self]
        have him : ((Z.im : ℤ) : ZMod (p ^ e)) = 0 := by
          have := congrArg ComplexExt.im hZ_proj; simpa [proj] using this
        have hre_e : (p : ℤ) ^ e ∣ Z.re - 1 := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (Z.re - 1) (p ^ e)).1 hre
        have him_e : (p : ℤ) ^ e ∣ Z.im := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd Z.im (p ^ e)).1 him
        exact ⟨dvd_trans (pow_dvd_pow (p : ℤ) hr_le) hre_e,
               dvd_trans (pow_dvd_pow (p : ℤ) hr_le) him_e⟩
      -- Expand `Z = 1 + p^(r+1) * (a' + b' * i) + p^(r+2) * Q`
      have hZ_exp : ∃ Q : ComplexExt ℤ,
          Z = 1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ⟨(a' : ℤ), (b' : ℤ)⟩ +
              (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * Q := by
        have hA : ((1 : ComplexExt ℤ) + ((p : ℤ) : ComplexExt ℤ) * 1) ^ a.val =
            1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((a' : ℤ) : ComplexExt ℤ) +
            (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * (((a' : ℤ) : ComplexExt ℤ) * q1 + s1) := by
          rw [ha_eq, pow_mul, h1P_r, hs1]
          have hp_mul : (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((p : ℤ) : ComplexExt ℤ) =
              ((p : ℤ) ^ (r + 2) : ℤ) := hp_split.symm
          calc 1 + ((a' : ℤ) : ComplexExt ℤ) * (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) *
                  (1 + ((p : ℤ) : ComplexExt ℤ) * q1) + (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * s1
              = 1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((a' : ℤ) : ComplexExt ℤ) +
                ((a' : ℤ) : ComplexExt ℤ) *
                  (((((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((p : ℤ) : ComplexExt ℤ)) * q1) +
                (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * s1 := by ring
            _ = 1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((a' : ℤ) : ComplexExt ℤ) +
                (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * (((a' : ℤ) : ComplexExt ℤ) * q1 + s1) := by
                rw [hp_mul]; ring
        have hB : ((1 : ComplexExt ℤ) + ((p : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) ^ b.val =
            1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) +
            (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * q2 + s2) := by
          rw [hb_eq, pow_mul, h1Pi_r, hs2]
          have hp_mul : (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((p : ℤ) : ComplexExt ℤ) =
              ((p : ℤ) ^ (r + 2) : ℤ) := hp_split.symm
          calc 1 + ((b' : ℤ) : ComplexExt ℤ) * (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) *
                  (ComplexExt.iUnit + ((p : ℤ) : ComplexExt ℤ) * q2) +
                  (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * s2
              = 1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) +
                ((b' : ℤ) : ComplexExt ℤ) *
                  (((((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((p : ℤ) : ComplexExt ℤ)) * q2) +
                (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * s2 := by ring
            _ = 1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) +
                (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * q2 + s2) := by
                rw [hp_mul]; ring
        have hp_sq : (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) =
            ((p : ℤ) ^ (r + 2) : ℤ) * ((p : ℤ) ^ r : ℤ) := by
          rw [← Int.cast_mul, ← Int.cast_mul, ← pow_add, ← pow_add]
          congr 1; congr 1; omega
        set Q1 : ComplexExt ℤ := ((a' : ℤ) : ComplexExt ℤ) * q1 + s1
        set Q2 : ComplexExt ℤ := ((b' : ℤ) : ComplexExt ℤ) * q2 + s2
        refine ⟨Q1 + Q2 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((a' : ℤ) : ComplexExt ℤ) * Q2 +
                (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) * Q1 +
                (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * Q1 * Q2 +
                (((p : ℤ) ^ r : ℤ) : ComplexExt ℤ) * ((a' : ℤ) : ComplexExt ℤ) *
                  (((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit), ?_⟩
        have hpair : (⟨(a' : ℤ), (b' : ℤ)⟩ : ComplexExt ℤ) =
            ((a' : ℤ) : ComplexExt ℤ) + ((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit := by ext <;> simp
        rw [hpair]
        change ((1 : ComplexExt ℤ) + ((p : ℤ) : ComplexExt ℤ) * 1) ^ a.val *
               ((1 : ComplexExt ℤ) + ((p : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) ^ b.val = _
        rw [hA, hB]
        calc (1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((a' : ℤ) : ComplexExt ℤ) +
                (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * Q1) *
             (1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) +
                (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * Q2)
            = 1 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) *
                (((a' : ℤ) : ComplexExt ℤ) + ((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) +
              (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) *
                (Q1 + Q2 + (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * ((a' : ℤ) : ComplexExt ℤ) * Q2 +
                 (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit) * Q1 +
                 (((p : ℤ) ^ (r + 2) : ℤ) : ComplexExt ℤ) * Q1 * Q2) +
              ((((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ) * (((p : ℤ) ^ (r + 1) : ℤ) : ComplexExt ℤ)) *
                (((a' : ℤ) : ComplexExt ℤ) * (((b' : ℤ) : ComplexExt ℤ) * ComplexExt.iUnit)) := by ring
          _ = _ := by rw [hp_sq]; ring
      rcases hZ_exp with ⟨Q, hQ⟩
      have hre_eq : Z.re - 1 = (p : ℤ) ^ (r + 1) * (a' : ℤ) + (p : ℤ) ^ (r + 2) * Q.re := by
        rw [hQ]
        simp only [ComplexExt.add_re, ComplexExt.one_re, ComplexExt.mul_re,
                   ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
        ring
      have him_eq : Z.im = (p : ℤ) ^ (r + 1) * (b' : ℤ) + (p : ℤ) ^ (r + 2) * Q.im := by
        rw [hQ]
        simp only [ComplexExt.add_im, ComplexExt.one_im, ComplexExt.mul_im,
                   ComplexExt.intCast_re, ComplexExt.intCast_im, Int.cast_id]
        ring
      have hpa : p ∣ a' := by
        have hd1 : (p : ℤ) ^ (r + 2) ∣ (p : ℤ) ^ (r + 1) * (a' : ℤ) := by
          have := dvd_sub hZ_dvd.1 (dvd_mul_right ((p : ℤ) ^ (r + 2)) Q.re)
          rw [hre_eq] at this
          convert this using 1; ring
        rcases hd1 with ⟨t, ht⟩
        have hpos : (p : ℤ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
        have hpaZ : (p : ℤ) ∣ (a' : ℤ) := ⟨t, by
          apply mul_left_cancel₀ hpos
          have hp2 : (p : ℤ) ^ (r + 2) = (p : ℤ) ^ (r + 1) * p := by rw [pow_succ]
          calc (p : ℤ) ^ (r + 1) * (a' : ℤ) = (p : ℤ) ^ (r + 2) * t := ht
            _ = (p : ℤ) ^ (r + 1) * (p * t) := by rw [hp2]; ring⟩
        exact Int.natCast_dvd_natCast.1 hpaZ
      have hpb : p ∣ b' := by
        have hd1 : (p : ℤ) ^ (r + 2) ∣ (p : ℤ) ^ (r + 1) * (b' : ℤ) := by
          have := dvd_sub hZ_dvd.2 (dvd_mul_right ((p : ℤ) ^ (r + 2)) Q.im)
          rw [him_eq] at this
          convert this using 1; ring
        rcases hd1 with ⟨t, ht⟩
        have hpos : (p : ℤ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
        have hpbZ : (p : ℤ) ∣ (b' : ℤ) := ⟨t, by
          apply mul_left_cancel₀ hpos
          have hp2 : (p : ℤ) ^ (r + 2) = (p : ℤ) ^ (r + 1) * p := by rw [pow_succ]
          calc (p : ℤ) ^ (r + 1) * (b' : ℤ) = (p : ℤ) ^ (r + 2) * t := ht
            _ = (p : ℤ) ^ (r + 1) * (p * t) := by rw [hp2]; ring⟩
        exact Int.natCast_dvd_natCast.1 hpbZ
      rcases hnot_both_dvd with hna | hnb
      · exact hna hpa
      · exact hnb hpb
    -- Conclude `x = 1`!
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · exact ZMod.val_injective (p ^ 2 - 1) (by simpa [k] using hk0)
    · apply Prod.ext
      · exact ZMod.val_injective (p ^ (e - 1)) (by simpa [a] using hab0.1)
      · exact ZMod.val_injective (p ^ (e - 1)) (by simpa [b] using hab0.2)
  have hcard : Fintype.card G = Fintype.card Rˣ := by
    rw [card_units_complexZMod_prime_mod3_pow p e hp h3 he]
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ _)]
    simp only [Fintype.card_prod, ZMod.card]
    ring
  have hbij : Function.Bijective φ :=
    ⟨hinj, (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩ |>.2⟩
  exact (MulEquiv.ofBijective φ hbij).symm

/-- **Open Problem (18) & (25) — Explicit Group of Units of `C(ℤ_24)`:**
`U(C(ℤ_24)) ≃* Multiplicative (ZMod 4 × ZMod 2 × ZMod 4 × ZMod 8)` of exact order `256`. -/
noncomputable def units_complexZMod_24 :
    (ComplexExt (ZMod 24))ˣ ≃* Multiplicative (ZMod 4 × ZMod 2 × ZMod 4 × ZMod 8) := by
  have hcrt : ComplexExt (ZMod 24) ≃+* ComplexExt (ZMod 8) × ComplexExt (ZMod 3) :=
    complexZModCRT (m := 8) (n := 3) (by decide)
  have e8 : (ComplexExt (ZMod 8))ˣ ≃* Multiplicative (ZMod 4 × ZMod 2 × ZMod 4) :=
    units_complexZMod_two_pow 3 (by omega)
  have e3raw : (ComplexExt (ZMod 3))ˣ ≃* Multiplicative (ZMod 8 × ZMod 1 × ZMod 1) :=
    units_complexZMod_prime_mod3_pow 3 1 (by decide) (by decide) (by omega)
  let e3 : (ComplexExt (ZMod 3))ˣ ≃* Multiplicative (ZMod 8) :=
    e3raw.trans
      { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).1
        invFun := fun a => Multiplicative.ofAdd (Multiplicative.toAdd a, 0, 0)
        left_inv := fun x => by
          apply Multiplicative.toAdd.injective
          rcases h : Multiplicative.toAdd x with ⟨a, b, c⟩
          exact Prod.ext (by simp [h]) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
  let reassoc : Multiplicative (ZMod 4 × ZMod 2 × ZMod 4) × Multiplicative (ZMod 8) ≃*
      Multiplicative (ZMod 4 × ZMod 2 × ZMod 4 × ZMod 8) :=
    { toFun := fun p =>
        let a := Multiplicative.toAdd p.1
        let b := Multiplicative.toAdd p.2
        Multiplicative.ofAdd (a.1, a.2.1, a.2.2, b)
      invFun := fun x =>
        let t := Multiplicative.toAdd x
        (Multiplicative.ofAdd (t.1, t.2.1, t.2.2.1), Multiplicative.ofAdd t.2.2.2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact (Units.mapEquiv hcrt.toMulEquiv).trans
    (MulEquiv.prodUnits.trans ((MulEquiv.prodCongr e8 e3).trans reassoc))

/-- **Open Problem (18) — Exact Counts in `C(ℤ_24)`:**
`576` total elements = `256` units + `319` nonzero zero-divisors + `1` zero. -/
theorem card_complexZMod24 : Fintype.card (ComplexExt (ZMod 24)) = 576 := by
  rw [ComplexExt.card_eq, ZMod.card]

theorem card_units_complexZMod24 : Fintype.card (ComplexExt (ZMod 24))ˣ = 256 := by
  rw [Fintype.card_congr units_complexZMod_24.toEquiv]
  rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 4 × ZMod 2 × ZMod 4 × ZMod 8) ≃ _)]
  simp only [Fintype.card_prod, ZMod.card]

theorem card_nonzero_zerodivisors_complexZMod24 :
    Fintype.card {z : ComplexExt (ZMod 24) // z ≠ 0 ∧ ∃ w : ComplexExt (ZMod 24), w ≠ 0 ∧ z * w = 0} = 319 := by
  classical
  have heq_sub :
      Fintype.card {z : ComplexExt (ZMod 24) // z ≠ 0 ∧ ∃ w : ComplexExt (ZMod 24), w ≠ 0 ∧ z * w = 0} =
      Fintype.card {z : ComplexExt (ZMod 24) // z ≠ 0 ∧ ¬ IsUnit z} := by
    refine Fintype.card_congr
      { toFun := fun z => ⟨z.1, z.2.1, by
            rw [isUnit_complexZMod_iff]; exact ((isZeroDivisor_complexZMod_iff 24 z.1).1 z.2).2⟩
        invFun := fun z => ⟨z.1, (isZeroDivisor_complexZMod_iff 24 z.1).2
            ⟨z.2.1, by rw [← isUnit_complexZMod_iff]; exact z.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq_sub]
  have hcard_u : Fintype.card {z : ComplexExt (ZMod 24) // IsUnit z} = 256 := by
    rw [← card_units_complexZMod24]
    exact Fintype.card_congr
      { toFun := fun z => z.2.unit
        invFun := fun u => ⟨u.val, u.isUnit⟩
        left_inv := fun z => Subtype.ext (IsUnit.unit_spec z.2)
        right_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit) }
  have hsum1 : Fintype.card {z : ComplexExt (ZMod 24) // IsUnit z} +
      Fintype.card {z : ComplexExt (ZMod 24) // ¬ IsUnit z} =
      Fintype.card (ComplexExt (ZMod 24)) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  rw [card_complexZMod24, hcard_u] at hsum1
  have hnonu : Fintype.card {z : ComplexExt (ZMod 24) // ¬ IsUnit z} = 320 := by omega
  have hzero_nu : ¬ IsUnit (0 : ComplexExt (ZMod 24)) := by
    rintro ⟨u, hu⟩
    have hmul : (0 : ComplexExt (ZMod 24)) * u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
    have hre : (0 : ZMod 24) = 1 := by
      have := congrArg ComplexExt.re hmul
      simpa using this
    exact absurd hre (by decide)
  have hsplit : Fintype.card {z : ComplexExt (ZMod 24) // ¬ IsUnit z} =
      Fintype.card {z : ComplexExt (ZMod 24) // z ≠ 0 ∧ ¬ IsUnit z} + 1 := by
    let e : {z : ComplexExt (ZMod 24) // ¬ IsUnit z} ≃
        Option {z : ComplexExt (ZMod 24) // z ≠ 0 ∧ ¬ IsUnit z} :=
      { toFun := fun z => if h : z.1 = 0 then none else some ⟨z.1, h, z.2⟩
        invFun := fun o => match o with
          | none => ⟨0, hzero_nu⟩
          | some z => ⟨z.1, z.2.2⟩
        left_inv := fun z => by
          by_cases h : z.1 = 0
          · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some z => simp [z.2.1] }
    rw [Fintype.card_congr e, Fintype.card_option]
  omega

/-- **Open Problem (21):** Complete group of units structure of `C(⟨ℤ_n ∪ I⟩)`:
`U(C(⟨ℤ_n ∪ I⟩)) ≃* U(C(ℤ_n)) × U(C(ℤ_n))`, combined with the complete CRT + prime-power
classification of `U(C(ℤ_n))` in Open Problem (25). -/
def units_nComplexZMod_equiv (n : ℕ) :
    (NComplex (ZMod n))ˣ ≃* (ComplexExt (ZMod n))ˣ × (ComplexExt (ZMod n))ˣ :=
  (Units.mapEquiv (NComplex.splitEquiv (R := ZMod n)).toMulEquiv).trans MulEquiv.prodUnits

end ModularGaussian

end NeutrosophicRings

