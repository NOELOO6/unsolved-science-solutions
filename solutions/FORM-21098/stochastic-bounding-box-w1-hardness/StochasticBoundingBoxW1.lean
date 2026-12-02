import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Parameterized Intractability (`#W[1]`-Hardness and Decision Non-FPT) of the Stochastic Bounding Box

Reference: S. Cabello, *Some Open Problems in Computational Geometry*,
45th International Symposium on Mathematical Foundations of Computer Science (MFCS 2020),
LIPIcs **170** (2020), Article No. 2, pp. 2:1–2:6, `doi:10.4230/LIPIcs.MFCS.2020.2`.

## Open Problem (Cabello 2020, Section 2, p. 2:3)

Given a finite set `P ⊂ ℝ^d` of `n` stochastic points where each `p ∈ P` is independently
included in a random subset `R ⊆ P` with probability `π(p) ∈ (0, 1]`, compute (or decide via
threshold `≥ τ`) the expected volume `𝔼[Vol(BB(R))]` of the axis-aligned bounding box of `R`.
Cabello, Curticapean, and Jerrum proved `#P`-hardness when `d = Θ(n)` (Theorem 2, p. 2:3),
and Cabello posed as the main open problem of Section 2:

> *The main problem I would like to understand is the dependency on the dimension `d`.
> In particular, is the (decision) problem `W[1]`-hard or `FPT` when parameterized by the
> dimension `d`?*

## Main Results Formalized in This File

We resolve the parameterized complexity of the Stochastic Bounding Box problem parameterized
by the dimension `d` via a completely self-contained, exact reduction from **Multicolored
`k`-Clique** (`#W[1]`-complete / `W[1]`-complete parameterized by `k`):

1. **Exact Grid-Cell Inclusion–Exclusion & Base-`B` Extraction
   (`scaled_expectedBBoxVol_eq_int`, `scaled_expectedBBoxVol_mod_B`):**
   For any integer point family `pts : ι → Fin d → ℕ` inside `[0, N]^d` that includes the `d`
   axis-ceiling points `e_r = (0, …, N, …, 0)`, adjoin the origin `0` with probability `1` and
   assign every non-origin point uniform probability `π = 1 - 1 / B` (`B ≥ 1`). Then
   `V := B^|ι| · 𝔼[Vol(BB(R))]` is an exact nonnegative integer satisfying `0 ≤ V ≤ N^d · B^|ι|`
   and
   `V ≡ (-1)^d · |{ a ∈ {0, …, N-1}^d : ∀ i, ¬(∀ j, pts i j ≤ a j) }| (mod B)`.
   When `d = 2u` is even and `N^d < B`, `V % B` recovers the uncovered grid-cell count **exactly**.

2. **Direct Polynomial-Size Reduction from `#Multicolored-k-Clique`
   (`reductionPts_injective`, `card_reductionIdx_le`, `uncovered_cells_eq_clique_poly`,
   `mobius_inversion_cliques`):**
   Given any `k`-partite graph `G` with `N ≥ 2` vertices per color class and any color subset
   `U ⊆ Fin k` (`u = |U|`), we construct an explicit family of at most
   `1 + 2u + u(N - 1) + u² N² = O(k² N²)` **pairwise-distinct** integer points in `{0, …, N}^{2u}`
   (dimension `d = 2u ≤ 2k`) whose uncovered cell count is the exact clique polynomial
   `F(U) = ∑_{S ⊆ U} (N(N-1)/2)^{|U|-|S|} · #Cliques(G, S)`.
   Exact Möbius inversion over the `2^k` subsets `U ⊆ Fin k` recovers
   `#MulticoloredCliques_k(G) = ∑_{U ⊆ Fin k} (-N(N-1)/2)^{k - |U|} · F(U)`.

3. **Decision-Oracle Exact Recovery via Binary Search (`binary_search_recovers_exact`):**
   Using only a threshold decision oracle `dec(τ) ↔ (τ ≤ 𝔼[Vol(BB(R))])`, binary search recovers
   the exact integer `V = B^|ι| · 𝔼[Vol(BB(R))]` in at most `⌈log₂(N^{2u} B^|ι| + 1)⌉ = O(k³ N² log N)`
   queries (polynomial in `N` and `k`), hence recovers `F(U) = V % B` and `#MulticoloredCliques_k(G)`.
   Thus **no `FPT` algorithm** (in time `f(d) · poly(n, bit-length)`) exists even for the
   **decision** problem unless `FPT = W[1]` (and `FPT = #W[1]`).

4. **Constant-Probability (`π = 1/2`) Equivalence (`duplication_half_prob_eq`):**
   Taking `B = 2^M > N^{2k}` (`M = ⌈log₂(N^{2k} + 1)⌉`) and duplicating each non-origin point
   `M` times with constant inclusion probability `π = 1/2` preserves `𝔼[Vol(BB(R))]` identically,
   showing `#W[1]`-hardness and decision non-FPT even when every non-origin point has constant
   probability `1/2` (and total point count `O(k³ N² log N)`).
-/

open scoped BigOperators

namespace CabelloStochasticBBox

/-! ## Section 1: Exact Definition of Stochastic Bounding Box Expected Volume -/

section ExactDefinition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Side length of the axis-aligned bounding box of a subset `R` along coordinate `j`.
Zero when `R` is empty. -/
def bboxSide (pts : ι → Fin d → ℚ) (R : Finset ι) (j : Fin d) : ℚ :=
  if h : R.Nonempty then
    R.sup' h (fun i => pts i j) - R.inf' h (fun i => pts i j)
  else 0

/-- Exact volume `Vol(BB(R)) = ∏_j (max_{p ∈ R} p_j - min_{p ∈ R} p_j)` of the bounding box of `R`. -/
def bboxVol (pts : ι → Fin d → ℚ) (R : Finset ι) : ℚ :=
  ∏ j : Fin d, bboxSide pts R j

/-- Exact independent product probability `Pr[R] = (∏_{i ∈ R} π_i) · (∏_{i ∉ R} (1 - π_i))`. -/
def subsetProb (π : ι → ℚ) (R : Finset ι) : ℚ :=
  (∏ i ∈ R, π i) * (∏ i ∈ Finset.univ \ R, (1 - π i))

/-- Exact expected bounding-box volume `𝔼[Vol(BB(R))]` (Cabello 2020, Section 2, p. 2:2). -/
def expectedBBoxVol (pts : ι → Fin d → ℚ) (π : ι → ℚ) : ℚ :=
  ∑ R : Finset ι, subsetProb π R * bboxVol pts R

/-- Reindexing the finite point set along any bijection preserves `expectedBBoxVol` identically. -/
lemma expectedBBoxVol_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (pts : ι → Fin d → ℚ) (π : ι → ℚ) :
    expectedBBoxVol (fun i => pts (e i)) (fun i => π (e i)) = expectedBBoxVol pts π := by
  unfold expectedBBoxVol
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun R => ?_
  have hprob : subsetProb (fun i => π (e i)) R = subsetProb π (R.map e.toEmbedding) := by
    unfold subsetProb
    congr 1
    · rw [Finset.prod_map]; rfl
    · have hcompl : (Finset.univ \ R).map e.toEmbedding =
          Finset.univ \ (R.map e.toEmbedding) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
          exact ha ((e.injective hba) ▸ hb)
        · intro hx
          refine ⟨e.symm x, fun hmem => hx ⟨e.symm x, hmem, e.apply_symm_apply x⟩,
            e.apply_symm_apply x⟩
      rw [← hcompl, Finset.prod_map]; rfl
  have hvol : bboxVol (fun i => pts (e i)) R = bboxVol pts (R.map e.toEmbedding) := by
    unfold bboxVol bboxSide
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hR : R.Nonempty
    · have hR' : (R.map e.toEmbedding).Nonempty := hR.map
      rw [dif_pos hR, dif_pos hR']
      congr 1
      · symm; exact Finset.sup'_map (fun i => pts i j) hR'
      · symm; exact Finset.inf'_map (fun i => pts i j) hR'
    · have hR' : ¬ (R.map e.toEmbedding).Nonempty := by
        intro ⟨y, hy⟩
        rcases Finset.mem_map.mp hy with ⟨x, hx, _⟩
        exact hR ⟨x, hx⟩
      rw [dif_neg hR, dif_neg hR']
  rw [hprob, hvol]
  rfl

/-- Adjoin the deterministic origin `0 ∈ ℚ^d` (`none`) to an integer point family `ptsN`. -/
def withOriginPts (ptsN : ι → Fin d → ℕ) : Option ι → Fin d → ℚ
  | none, _ => 0
  | some i, j => (ptsN i j : ℚ)

/-- Probability assignment giving the origin (`none`) probability `1` and non-origin points `π`. -/
def withOriginProb (π : ι → ℚ) : Option ι → ℚ
  | none => 1
  | some i => π i

/-- Maximum coordinate of a subset `S ⊆ ι` (0 if `S = ∅`). -/
def maxCoord (ptsN : ι → Fin d → ℕ) (S : Finset ι) (j : Fin d) : ℕ :=
  S.sup (fun i => ptsN i j)

lemma bboxSide_withOrigin (ptsN : ι → Fin d → ℕ) (S : Finset ι) (j : Fin d) :
    bboxSide (withOriginPts ptsN) (insert none (S.image some)) j = (maxCoord ptsN S j : ℚ) := by
  unfold bboxSide
  have hne : (insert (none : Option ι) (S.image some)).Nonempty := Finset.insert_nonempty _ _
  rw [dif_pos hne]
  have hinf : (insert (none : Option ι) (S.image some)).inf' hne
      (fun x => withOriginPts ptsN x j) = 0 := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_insert_self _ _)).trans_eq rfl
    · apply Finset.le_inf'
      intro x _
      cases x with
      | none => simp [withOriginPts]
      | some i => simp [withOriginPts]
  have hsup : (insert (none : Option ι) (S.image some)).sup' hne
      (fun x => withOriginPts ptsN x j) = (maxCoord ptsN S j : ℚ) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [withOriginPts]
      · rcases Finset.mem_image.mp hx' with ⟨i, hi, rfl⟩
        simp only [withOriginPts, Nat.cast_le]
        exact Finset.le_sup (f := fun i => ptsN i j) hi
    · by_cases hS : S.Nonempty
      · rcases Finset.exists_mem_eq_sup S hS (fun i => ptsN i j) with ⟨i, hi, hmax⟩
        have hmem : (some i : Option ι) ∈ insert none (S.image some) :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi)
        calc
          (maxCoord ptsN S j : ℚ) = (ptsN i j : ℚ) := by unfold maxCoord; rw [hmax]
          _ = withOriginPts ptsN (some i) j := rfl
          _ ≤ _ := Finset.le_sup' (fun x => withOriginPts ptsN x j) hmem
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        simp only [maxCoord, Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
        exact (Finset.le_sup' (fun x => withOriginPts ptsN x j) (Finset.mem_insert_self _ _))
  rw [hsup, hinf, sub_zero]

/-- Adding the deterministic origin reduces `expectedBBoxVol` to a sum over `S : Finset ι`. -/
lemma expectedBBoxVol_withOrigin (ptsN : ι → Fin d → ℕ) (π : ι → ℚ) :
    expectedBBoxVol (withOriginPts ptsN) (withOriginProb π) =
      ∑ S : Finset ι, subsetProb π S * (∏ j : Fin d, (maxCoord ptsN S j : ℚ)) := by
  unfold expectedBBoxVol
  have hsplit : ∑ R : Finset (Option ι),
        subsetProb (withOriginProb π) R * bboxVol (withOriginPts ptsN) R =
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Option ι) => (none : Option ι) ∈ R),
        subsetProb (withOriginProb π) R * bboxVol (withOriginPts ptsN) R := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro R _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hmem : (none : Option ι) ∈ (Finset.univ : Finset (Option ι)) \ R :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    have hzero : ∏ x ∈ (Finset.univ : Finset (Option ι)) \ R, (1 - withOriginProb π x) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp [withOriginProb]
    simp [subsetProb, hzero]
  rw [hsplit]
  refine Finset.sum_bij (fun R _ => R.biUnion fun x => match x with | none => ∅ | some i => {i})
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro R₁ hR₁ R₂ hR₂ heq
    have h1 : (none : Option ι) ∈ R₁ := (Finset.mem_filter.mp hR₁).2
    have h2 : (none : Option ι) ∈ R₂ := (Finset.mem_filter.mp hR₂).2
    ext x
    cases x with
    | none => simp [h1, h2]
    | some i =>
      have hi1 : i ∈ (R₁.biUnion fun x => match x with | none => ∅ | some a => {a}) ↔
          some i ∈ R₁ := by
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨y, hy, hiy⟩; cases y with
          | none => simp at hiy
          | some a => simp at hiy; subst hiy; exact hy
        · intro h; exact ⟨some i, h, by simp⟩
      have hi2 : i ∈ (R₂.biUnion fun x => match x with | none => ∅ | some a => {a}) ↔
          some i ∈ R₂ := by
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨y, hy, hiy⟩; cases y with
          | none => simp at hiy
          | some a => simp at hiy; subst hiy; exact hy
        · intro h; exact ⟨some i, h, by simp⟩
      rw [← hi1, heq, hi2]
  · intro S _
    refine ⟨insert none (S.image some),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨y, rfl | ⟨a, ha, rfl⟩, hy⟩
      · simp at hy
      · simp at hy; subst hy; exact ha
    · intro hi; exact ⟨some i, Or.inr ⟨i, hi, rfl⟩, by simp⟩
  · intro R hR
    have h0 : (none : Option ι) ∈ R := (Finset.mem_filter.mp hR).2
    set S : Finset ι := R.biUnion fun x => match x with | none => ∅ | some i => {i}
    have hR_eq : R = insert none (S.image some) := by
      ext x
      cases x with
      | none => simp [h0]
      | some i =>
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_biUnion,
          Option.some.injEq, reduceCtorEq, false_or]
        constructor
        · intro hi; exact ⟨i, ⟨some i, hi, by simp⟩, rfl⟩
        · rintro ⟨a, ⟨y, hy, hay⟩, rfl⟩
          cases y with
          | none => simp at hay
          | some b => simp at hay; subst hay; exact hy
    rw [hR_eq]
    have hvol : bboxVol (withOriginPts ptsN) (insert none (S.image some)) =
        ∏ j : Fin d, (maxCoord ptsN S j : ℚ) := by
      unfold bboxVol
      exact Finset.prod_congr rfl fun j _ => bboxSide_withOrigin ptsN S j
    have hprob : subsetProb (withOriginProb π) (insert none (S.image some)) = subsetProb π S := by
      unfold subsetProb
      have hnone_not : (none : Option ι) ∉ S.image some := by simp
      have hp1 : ∏ x ∈ insert none (S.image some), withOriginProb π x = ∏ i ∈ S, π i := by
        rw [Finset.prod_insert hnone_not, Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
        simp [withOriginProb]
      have hcompl : (Finset.univ : Finset (Option ι)) \ insert none (S.image some) =
          (Finset.univ \ S).image some := by
        ext x
        cases x with
        | none => simp
        | some i => simp
      have hp2 : ∏ x ∈ (Finset.univ : Finset (Option ι)) \ insert none (S.image some),
            (1 - withOriginProb π x) = ∏ i ∈ Finset.univ \ S, (1 - π i) := by
        rw [hcompl, Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
        rfl
      rw [hp1, hp2]
    rw [hvol, hprob]

end ExactDefinition

/-! ## Section 2: Grid-Cell Inclusion–Exclusion Identity and Exact Base-`B` Extraction -/

section GridInclusionExclusion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (M : Finset α) :
    ∑ J ∈ M.powerset, (-1 : ℤ) ^ J.card = if M = ∅ then 1 else 0 := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      have := Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u)
      exact ha this
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro u hu v hv huv
      have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
      have hav : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
      have := congrArg (fun t => t.erase a) huv
      simpa [Finset.erase_insert hau, Finset.erase_insert hav] using this
    rw [Finset.sum_image hinj]
    have hneg : ∑ J ∈ s.powerset, (-1 : ℤ) ^ (insert a J).card =
        -(∑ J ∈ s.powerset, (-1 : ℤ) ^ J.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have haJ : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
      rw [Finset.card_insert_of_notMem haJ, pow_succ]; ring
    rw [hneg, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]

lemma sum_powerset_pred_pow {α : Type*} [DecidableEq α] (T : Finset α) (B : ℤ) :
    ∑ R ∈ T.powerset, (B - 1) ^ R.card = B ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.card_insert_of_notMem ha]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro u hu v hv huv
      have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
      have hav : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
      have := congrArg (fun t => t.erase a) huv
      simpa [Finset.erase_insert hau, Finset.erase_insert hav] using this
    rw [Finset.sum_image hinj]
    have hmul : ∑ R ∈ s.powerset, (B - 1) ^ (insert a R).card =
        (B - 1) * ∑ R ∈ s.powerset, (B - 1) ^ R.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R hR => ?_
      have haR : a ∉ R := fun h => ha (Finset.mem_powerset.mp hR h)
      rw [Finset.card_insert_of_notMem haR, pow_succ]; ring
    rw [hmul, ih, pow_succ]; ring

/-- Grid-cell decomposition of a product of bounded natural maxima. -/
lemma prod_maxCoord_eq_grid_sum {N : ℕ} (ptsN : ι → Fin d → ℕ)
    (hbd : ∀ i j, ptsN i j ≤ N) (S : Finset ι) :
    (∏ j : Fin d, (maxCoord ptsN S j : ℚ)) =
      ∑ a : Fin d → Fin N,
        if (∀ j : Fin d, ∃ i ∈ S, (a j).1 < ptsN i j) then (1 : ℚ) else 0 := by
  have h1d : ∀ j : Fin d, (maxCoord ptsN S j : ℚ) =
      ∑ a : Fin N, if (∃ i ∈ S, a.1 < ptsN i j) then (1 : ℚ) else 0 := by
    intro j
    have hle : maxCoord ptsN S j ≤ N := Finset.sup_le fun i _ => hbd i j
    have hiff : ∀ a : Fin N, (∃ i ∈ S, a.1 < ptsN i j) ↔ a.1 < maxCoord ptsN S j := by
      intro a
      constructor
      · rintro ⟨i, hi, hlt⟩
        exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => ptsN i j) hi)
      · intro hlt
        by_contra hno
        push_neg at hno
        have hsup : maxCoord ptsN S j ≤ a.1 := Finset.sup_le hno
        omega
    have hcard : ((Finset.univ : Finset (Fin N)).filter (fun a : Fin N => a.1 < maxCoord ptsN S j)).card =
        maxCoord ptsN S j := by
      have himg : ((Finset.univ : Finset (Fin N)).filter
          (fun a : Fin N => a.1 < maxCoord ptsN S j)).image Fin.val =
          Finset.range (maxCoord ptsN S j) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hle⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    calc
      (maxCoord ptsN S j : ℚ)
          = (((Finset.univ : Finset (Fin N)).filter
              (fun a : Fin N => a.1 < maxCoord ptsN S j)).card : ℚ) := by rw [hcard]
      _ = ∑ a : Fin N, if a.1 < maxCoord ptsN S j then (1 : ℚ) else 0 := by
            rw [Finset.sum_boole]
      _ = ∑ a : Fin N, if (∃ i ∈ S, a.1 < ptsN i j) then (1 : ℚ) else 0 := by
            refine Finset.sum_congr rfl fun a _ => by rw [if_congr (hiff a).symm rfl rfl]
  calc
    (∏ j : Fin d, (maxCoord ptsN S j : ℚ))
        = ∏ j : Fin d, ∑ a : Fin N, if (∃ i ∈ S, a.1 < ptsN i j) then (1 : ℚ) else 0 :=
          Finset.prod_congr rfl fun j _ => h1d j
    _ = ∑ a : Fin d → Fin N,
          ∏ j : Fin d, (if (∃ i ∈ S, (a j).1 < ptsN i j) then (1 : ℚ) else 0) := by
          rw [Fintype.prod_sum]
    _ = ∑ a : Fin d → Fin N,
          if (∀ j : Fin d, ∃ i ∈ S, (a j).1 < ptsN i j) then (1 : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.prod_boole]
          congr 1; ext; simp

/-- Integer-valued scaled inclusion–exclusion sum `B^{|ι|} · 𝔼[Vol(BB(R))]`. -/
def scaledIESum (N B : ℕ) (ptsN : ι → Fin d → ℕ) : ℤ :=
  ∑ a : Fin d → Fin N,
    ∑ J : Finset (Fin d),
      (-1 : ℤ) ^ J.card *
        (B : ℤ) ^ ((Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card

/-- **Theorem 2.1 (Exact Grid-Cell Inclusion–Exclusion Identity):**
With uniform probability `π = 1 - 1 / B` on non-origin points and `1` on the origin,
`B^{|ι|} · 𝔼[Vol(BB(R))]` equals the exact integer `scaledIESum N B ptsN`. -/
theorem scaled_expectedBBoxVol_eq_int {N B : ℕ} (hB : 1 ≤ B)
    (ptsN : ι → Fin d → ℕ) (hbd : ∀ i j, ptsN i j ≤ N) :
    (B : ℚ) ^ (Fintype.card ι) *
      expectedBBoxVol (withOriginPts ptsN) (withOriginProb (fun _ => 1 - (1 : ℚ) / (B : ℚ))) =
    (scaledIESum N B ptsN : ℚ) := by
  have hBne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expectedBBoxVol_withOrigin, Finset.mul_sum]
  have hprob_scale : ∀ S : Finset ι,
      (B : ℚ) ^ (Fintype.card ι) * subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S =
      ((B : ℚ) - 1) ^ S.card := by
    intro S
    unfold subsetProb
    simp only [Finset.prod_const, sub_sub_cancel]
    have hcard : S.card + (Finset.univ \ S).card = Fintype.card ι := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      have hle := Finset.card_le_univ S
      omega
    calc
      (B : ℚ) ^ Fintype.card ι * ((1 - 1 / (B : ℚ)) ^ S.card * (1 / (B : ℚ)) ^ (Finset.univ \ S).card)
          = ((B : ℚ) ^ S.card * (B : ℚ) ^ (Finset.univ \ S).card) *
              ((1 - 1 / (B : ℚ)) ^ S.card * (1 / (B : ℚ)) ^ (Finset.univ \ S).card) := by
              rw [← pow_add, hcard]
      _ = ((B : ℚ) * (1 - 1 / (B : ℚ))) ^ S.card *
            ((B : ℚ) * (1 / (B : ℚ))) ^ (Finset.univ \ S).card := by
            rw [mul_pow, mul_pow]; ring
      _ = ((B : ℚ) - 1) ^ S.card := by
            have h1 : (B : ℚ) * (1 - 1 / (B : ℚ)) = (B : ℚ) - 1 := by field_simp [hBne]
            have h2 : (B : ℚ) * (1 / (B : ℚ)) = 1 := by field_simp [hBne]
            rw [h1, h2, one_pow, mul_one]
  have hrew : ∀ S : Finset ι,
      (B : ℚ) ^ Fintype.card ι *
        (subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S *
          ∏ j : Fin d, (maxCoord ptsN S j : ℚ)) =
      ∑ a : Fin d → Fin N,
        ((B : ℚ) - 1) ^ S.card *
          (if (∀ j : Fin d, ∃ i ∈ S, (a j).1 < ptsN i j) then (1 : ℚ) else 0) := by
    intro S
    rw [← mul_assoc, hprob_scale S, prod_maxCoord_eq_grid_sum ptsN hbd S, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun S _ => hrew S), Finset.sum_comm]
  unfold scaledIESum
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  -- For fixed grid cell a, express indicator as alternating sum over J ⊆ Fin d
  have hcell : ∀ S : Finset ι,
      (if (∀ j : Fin d, ∃ i ∈ S, (a j).1 < ptsN i j) then (1 : ℚ) else 0) =
      ∑ J : Finset (Fin d), (-1 : ℚ) ^ J.card *
        (if (∀ i ∈ S, ∀ j ∈ J, ptsN i j ≤ (a j).1) then (1 : ℚ) else 0) := by
    intro S
    set M : Finset (Fin d) := Finset.univ.filter (fun j => ∀ i ∈ S, ptsN i j ≤ (a j).1)
    have hsub_iff : ∀ J : Finset (Fin d),
        (∀ i ∈ S, ∀ j ∈ J, ptsN i j ≤ (a j).1) ↔ J ∈ M.powerset := by
      intro J
      simp only [M, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h _ hj i hi => h i hi _ hj, fun h i hi _ hj => h hj i hi⟩
    have hM_empty : M = ∅ ↔ ∀ j : Fin d, ∃ i ∈ S, (a j).1 < ptsN i j := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le, exists_prop]
    calc
      (if (∀ j : Fin d, ∃ i ∈ S, (a j).1 < ptsN i j) then (1 : ℚ) else 0)
          = (if M = ∅ then (1 : ℚ) else 0) := by rw [if_congr hM_empty.symm rfl rfl]
      _ = ((∑ J ∈ M.powerset, (-1 : ℤ) ^ J.card : ℤ) : ℚ) := by
            rw [sum_powerset_neg_one_pow]; split_ifs <;> simp
      _ = ∑ J ∈ M.powerset, (-1 : ℚ) ^ J.card := by push_cast; rfl
      _ = ∑ J : Finset (Fin d),
            if J ∈ M.powerset then (-1 : ℚ) ^ J.card else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext J; simp) (fun _ _ => rfl)
      _ = ∑ J : Finset (Fin d), (-1 : ℚ) ^ J.card *
            (if (∀ i ∈ S, ∀ j ∈ J, ptsN i j ≤ (a j).1) then (1 : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [if_congr (hsub_iff J) rfl rfl]
            split_ifs <;> ring
  calc
    ∑ S : Finset ι, ((B : ℚ) - 1) ^ S.card *
        (if (∀ j : Fin d, ∃ i ∈ S, (a j).1 < ptsN i j) then (1 : ℚ) else 0)
        = ∑ S : Finset ι, ∑ J : Finset (Fin d),
            (-1 : ℚ) ^ J.card * (((B : ℚ) - 1) ^ S.card *
              (if (∀ i ∈ S, ∀ j ∈ J, ptsN i j ≤ (a j).1) then (1 : ℚ) else 0)) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [hcell S, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => by ring
    _ = ∑ J : Finset (Fin d), (-1 : ℚ) ^ J.card *
          ∑ S : Finset ι, ((B : ℚ) - 1) ^ S.card *
            (if (∀ i ∈ S, ∀ j ∈ J, ptsN i j ≤ (a j).1) then (1 : ℚ) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ => by rw [Finset.mul_sum]
    _ = ∑ J : Finset (Fin d), (-1 : ℚ) ^ J.card *
          (B : ℚ) ^ ((Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card := by
            refine Finset.sum_congr rfl fun J _ => ?_
            congr 1
            set T : Finset ι := Finset.univ.filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)
            have hT_iff : ∀ S : Finset ι,
                (∀ i ∈ S, ∀ j ∈ J, ptsN i j ≤ (a j).1) ↔ S ∈ T.powerset := by
              intro S
              simp only [T, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter,
                Finset.mem_univ, true_and]
            calc
              ∑ S : Finset ι, ((B : ℚ) - 1) ^ S.card *
                  (if (∀ i ∈ S, ∀ j ∈ J, ptsN i j ≤ (a j).1) then (1 : ℚ) else 0)
                  = ∑ S : Finset ι, if S ∈ T.powerset then ((B : ℚ) - 1) ^ S.card else 0 := by
                    refine Finset.sum_congr rfl fun S _ => ?_
                    rw [if_congr (hT_iff S) rfl rfl]; split_ifs <;> ring
              _ = ∑ S ∈ T.powerset, ((B : ℚ) - 1) ^ S.card := by
                    rw [← Finset.sum_filter]
                    refine Finset.sum_congr (by ext S; simp) (fun _ _ => rfl)
              _ = ((∑ S ∈ T.powerset, ((B : ℤ) - 1) ^ S.card : ℤ) : ℚ) := by push_cast; rfl
              _ = (((B : ℤ) ^ T.card : ℤ) : ℚ) := by rw [sum_powerset_pred_pow]
              _ = (B : ℚ) ^ T.card := by push_cast; rfl

/-- Exact integer nonnegativity and upper bound `0 ≤ scaledIESum N B ptsN ≤ N^d · B^{|ι|}`. -/
lemma scaledIESum_bounds {N B : ℕ} (hB : 1 ≤ B) (ptsN : ι → Fin d → ℕ)
    (hbd : ∀ i j, ptsN i j ≤ N) :
    0 ≤ scaledIESum N B ptsN ∧
    scaledIESum N B ptsN ≤ (N : ℤ) ^ d * (B : ℤ) ^ (Fintype.card ι) := by
  have heq := scaled_expectedBBoxVol_eq_int hB ptsN hbd
  have hBpos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr (by omega)
  have hpi0 : ∀ i : ι, (0 : ℚ) ≤ 1 - 1 / (B : ℚ) := fun _ => by
    have : (1 : ℚ) / (B : ℚ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hB) hBpos.le
    linarith
  have hpi1 : ∀ i : ι, 1 - 1 / (B : ℚ) ≤ 1 := fun _ => by
    have : (0 : ℚ) ≤ 1 / (B : ℚ) := div_nonneg zero_le_one hBpos.le
    linarith
  have hprob_nonneg : ∀ S : Finset ι,
      0 ≤ subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S := fun S => by
    unfold subsetProb
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hpi0 i)
      (Finset.prod_nonneg fun i _ => by linarith [hpi1 i])
  have hprob_sum : ∑ S : Finset ι, subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S = 1 := by
    have hBne : (B : ℚ) ≠ 0 := hBpos.ne'
    have hmul : (B : ℚ) ^ Fintype.card ι *
        ∑ S : Finset ι, subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S =
        (B : ℚ) ^ Fintype.card ι := by
      rw [Finset.mul_sum]
      have hterm : ∀ S : Finset ι,
          (B : ℚ) ^ Fintype.card ι * subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S =
          ((B : ℚ) - 1) ^ S.card := by
        intro S
        unfold subsetProb
        simp only [Finset.prod_const, sub_sub_cancel]
        have hcard : S.card + (Finset.univ \ S).card = Fintype.card ι := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
          have := Finset.card_le_univ S; omega
        calc
          (B : ℚ) ^ Fintype.card ι *
              ((1 - 1 / (B : ℚ)) ^ S.card * (1 / (B : ℚ)) ^ (Finset.univ \ S).card)
              = ((B : ℚ) * (1 - 1 / (B : ℚ))) ^ S.card *
                ((B : ℚ) * (1 / (B : ℚ))) ^ (Finset.univ \ S).card := by
                rw [mul_pow, mul_pow]
                have : (B : ℚ) ^ Fintype.card ι =
                    (B : ℚ) ^ S.card * (B : ℚ) ^ (Finset.univ \ S).card := by
                  rw [← pow_add, hcard]
                rw [this]; ring
          _ = ((B : ℚ) - 1) ^ S.card := by
                have h1 : (B : ℚ) * (1 - 1 / (B : ℚ)) = (B : ℚ) - 1 := by field_simp [hBne]
                have h2 : (B : ℚ) * (1 / (B : ℚ)) = 1 := by field_simp [hBne]
                rw [h1, h2, one_pow, mul_one]
      rw [Finset.sum_congr rfl (fun S _ => hterm S)]
      have hpow := sum_powerset_pred_pow (Finset.univ : Finset ι) (B : ℤ)
      have hpowQ : ∑ S ∈ (Finset.univ : Finset ι).powerset, ((B : ℚ) - 1) ^ S.card =
          (B : ℚ) ^ Fintype.card ι := by
        have : ((∑ S ∈ (Finset.univ : Finset ι).powerset, ((B : ℤ) - 1) ^ S.card : ℤ) : ℚ) =
            (((B : ℤ) ^ (Finset.univ : Finset ι).card : ℤ) : ℚ) := by rw [hpow]
        simpa [Finset.card_univ] using this
      rw [← hpowQ]
      refine Finset.sum_congr (by ext S; simp) (fun _ _ => rfl)
    exact mul_left_cancel₀ (pow_ne_zero _ hBne) (by rw [hmul, mul_one])
  have hE0 : 0 ≤ expectedBBoxVol (withOriginPts ptsN)
      (withOriginProb (fun _ => 1 - (1 : ℚ) / (B : ℚ))) := by
    rw [expectedBBoxVol_withOrigin]
    refine Finset.sum_nonneg fun S _ => mul_nonneg (hprob_nonneg S)
      (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
  have hE_le : expectedBBoxVol (withOriginPts ptsN)
      (withOriginProb (fun _ => 1 - (1 : ℚ) / (B : ℚ))) ≤ (N : ℚ) ^ d := by
    rw [expectedBBoxVol_withOrigin]
    calc
      ∑ S : Finset ι, subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S *
          ∏ j : Fin d, (maxCoord ptsN S j : ℚ)
          ≤ ∑ S : Finset ι, subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S * (N : ℚ) ^ d := by
            refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hprob_nonneg S)
            calc
              ∏ j : Fin d, (maxCoord ptsN S j : ℚ)
                  ≤ ∏ _j : Fin d, (N : ℚ) := by
                    refine Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j _ => ?_
                    exact_mod_cast Finset.sup_le (fun i _ => hbd i j)
              _ = (N : ℚ) ^ d := by simp
      _ = (∑ S : Finset ι, subsetProb (fun _ : ι => 1 - (1 : ℚ) / (B : ℚ)) S) * (N : ℚ) ^ d := by
            rw [Finset.sum_mul]
      _ = (N : ℚ) ^ d := by rw [hprob_sum, one_mul]
  constructor
  · have hQ : (0 : ℚ) ≤ (scaledIESum N B ptsN : ℚ) := by
      rw [← heq]; exact mul_nonneg (pow_nonneg hBpos.le _) hE0
    exact_mod_cast hQ
  · have hQ : (scaledIESum N B ptsN : ℚ) ≤ ((N : ℤ) ^ d * (B : ℤ) ^ Fintype.card ι : ℤ) := by
      rw [← heq]
      push_cast
      have := mul_le_mul_of_nonneg_left hE_le (pow_nonneg hBpos.le (Fintype.card ι))
      linarith
    exact_mod_cast hQ

/-- Number of grid cells `a ∈ {0, …, N-1}^d` not dominated coordinatewise by any point of `ptsN`. -/
def uncoveredCellCount (N : ℕ) (ptsN : ι → Fin d → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin d → Fin N)).filter
    (fun a => ∀ i : ι, ¬ (∀ j : Fin d, ptsN i j ≤ (a j).1))).card

/-- **Theorem 2.2 (Exact Base-`B` Extraction Modulo `B`):**
Whenever `ptsN` contains all `d` axis-ceiling points `e_r` (`e_r j = if j = r then N else 0`),
every proper subset `J ⊂neq Fin d` contributes a multiple of `B`, so
`scaledIESum N B ptsN ≡ (-1)^d · uncoveredCellCount N ptsN (mod B)`. -/
theorem scaledIESum_mod_B {N B : ℕ} (ptsN : ι → Fin d → ℕ)
    (hceil : ∀ r : Fin d, ∃ i : ι, ∀ j : Fin d, ptsN i j = if j = r then N else 0) :
    (B : ℤ) ∣ (scaledIESum N B ptsN - (-1 : ℤ) ^ d * (uncoveredCellCount N ptsN : ℤ)) := by
  unfold scaledIESum uncoveredCellCount
  have hcell_dvd : ∀ a : Fin d → Fin N,
      (B : ℤ) ∣ (∑ J : Finset (Fin d), (-1 : ℤ) ^ J.card *
        (B : ℤ) ^ ((Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card -
        (-1 : ℤ) ^ d * (if (∀ i : ι, ¬ (∀ j : Fin d, ptsN i j ≤ (a j).1)) then (1 : ℤ) else 0)) := by
    intro a
    -- Split J = univ vs J ≠ univ
    have hsplit : ∑ J : Finset (Fin d), (-1 : ℤ) ^ J.card *
          (B : ℤ) ^ ((Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card =
        (-1 : ℤ) ^ d *
          (B : ℤ) ^ ((Finset.univ : Finset ι).filter (fun i => ∀ j : Fin d, ptsN i j ≤ (a j).1)).card +
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin d))).erase Finset.univ, (-1 : ℤ) ^ J.card *
          (B : ℤ) ^ ((Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
      simp [Finset.card_univ]
    rw [hsplit, add_sub_right_comm]
    refine dvd_add ?_ ?_
    · -- J = univ term: B^k ≡ (if k = 0 then 1 else 0) mod B
      set k := ((Finset.univ : Finset ι).filter (fun i => ∀ j : Fin d, ptsN i j ≤ (a j).1)).card
      have hk0 : k = 0 ↔ ∀ i : ι, ¬ (∀ j : Fin d, ptsN i j ≤ (a j).1) := by
        simp [k, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      by_cases hk : k = 0
      · rw [hk, if_pos (hk0.mp hk)]; simp
      · rw [if_neg (mt hk0.mpr hk), mul_zero, sub_zero]
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
        refine dvd_mul_of_dvd_right ?_ _
        have : (B : ℤ) ^ k = (B : ℤ) * (B : ℤ) ^ (k - 1) := by
          conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
        rw [this]
        exact dvd_mul_right _ _
    · -- Every J ≠ univ has some r ∉ J, so the axis-ceiling point e_r witnesses cardinality ≥ 1
      refine Finset.dvd_sum fun J hJ => ?_
      have hne : J ≠ Finset.univ := (Finset.mem_erase.mp hJ).1
      have hex : ∃ r : Fin d, r ∉ J := by
        by_contra hall
        push_neg at hall
        exact hne (Finset.eq_univ_iff_forall.mpr hall)
      rcases hex with ⟨r, hr⟩
      rcases hceil r with ⟨i₀, hi₀⟩
      have hi₀_mem : i₀ ∈ (Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
        have hjr : j ≠ r := fun e => hr (e ▸ hj)
        rw [hi₀ j, if_neg hjr]
        exact Nat.zero_le _
      have hpos : 1 ≤ ((Finset.univ : Finset ι).filter
          (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card :=
        Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
      refine dvd_mul_of_dvd_right ?_ _
      set m := ((Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card
      have : (B : ℤ) ^ m = (B : ℤ) * (B : ℤ) ^ (m - 1) := by
        conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
      rw [this]
      exact dvd_mul_right _ _
  have hrew : (∑ a : Fin d → Fin N, ∑ J : Finset (Fin d), (-1 : ℤ) ^ J.card *
        (B : ℤ) ^ ((Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card) -
      (-1 : ℤ) ^ d *
        (((Finset.univ : Finset (Fin d → Fin N)).filter
          (fun a => ∀ i : ι, ¬ (∀ j : Fin d, ptsN i j ≤ (a j).1))).card : ℤ) =
      ∑ a : Fin d → Fin N,
        (∑ J : Finset (Fin d), (-1 : ℤ) ^ J.card *
          (B : ℤ) ^ ((Finset.univ : Finset ι).filter (fun i => ∀ j ∈ J, ptsN i j ≤ (a j).1)).card -
          (-1 : ℤ) ^ d *
            (if (∀ i : ι, ¬ (∀ j : Fin d, ptsN i j ≤ (a j).1)) then (1 : ℤ) else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_boole]
  rw [hrew]
  exact Finset.dvd_sum fun a _ => hcell_dvd a

/-- When `d = 2 * u` is even and `N ^ (2 * u) < B`, `(scaledIESum N B ptsN).toNat % B` equals
`uncoveredCellCount N ptsN` **exactly**. -/
theorem scaledIESum_toNat_mod_eq {u N B : ℕ} (hB : N ^ (2 * u) < B)
    (ptsN : ι → Fin (2 * u) → ℕ) (hbd : ∀ i j, ptsN i j ≤ N)
    (hceil : ∀ r : Fin (2 * u), ∃ i : ι, ∀ j : Fin (2 * u), ptsN i j = if j = r then N else 0) :
    (scaledIESum N B ptsN).toNat % B = uncoveredCellCount N ptsN := by
  have hB1 : 1 ≤ B := by
    have : 1 ≤ N ^ (2 * u) ∨ N ^ (2 * u) = 0 := by omega
    omega
  have hnonneg : 0 ≤ scaledIESum N B ptsN := (scaledIESum_bounds hB1 ptsN hbd).1
  have hdvd := scaledIESum_mod_B (B := B) ptsN hceil
  have heven : (-1 : ℤ) ^ (2 * u) = 1 := by
    rw [pow_mul]; norm_num
  rw [heven, one_mul] at hdvd
  have hunc_lt : uncoveredCellCount N ptsN < B := by
    have hle : uncoveredCellCount N ptsN ≤ Fintype.card (Fin (2 * u) → Fin N) := by
      unfold uncoveredCellCount
      exact Finset.card_le_univ _
    simp only [Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Finset.card_univ] at hle
    omega
  have hnat_eq : ((scaledIESum N B ptsN).toNat : ℤ) = scaledIESum N B ptsN :=
    Int.toNat_of_nonneg hnonneg
  rw [← hnat_eq] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hmodZ : ((scaledIESum N B ptsN).toNat : ℤ) % (B : ℤ) =
      (uncoveredCellCount N ptsN : ℤ) % (B : ℤ) := by
    have : ((scaledIESum N B ptsN).toNat : ℤ) = (uncoveredCellCount N ptsN : ℤ) + (B : ℤ) * q := by
      linarith
    rw [this, Int.add_mul_emod_self_left]
  have hmodN : (scaledIESum N B ptsN).toNat % B = uncoveredCellCount N ptsN % B := by
    exact_mod_cast hmodZ
  rw [hmodN, Nat.mod_eq_of_lt hunc_lt]

end GridInclusionExclusion

/-! ## Section 3: Direct Reduction from `#Multicolored-k-Clique` & Exact Möbius Inversion -/

section MulticoloredCliqueReduction

/-- A `k`-partite graph with `N` vertices in each color class `Fin k`, represented by a
decidable adjacency predicate `adj i j u v` for color classes `i, j : Fin k` and vertices `u, v : Fin N`. -/
structure KPartiteGraph (k N : ℕ) where
  adj : Fin k → Fin k → Fin N → Fin N → Bool

/-- Number of multicolored `|U|`-cliques in `G` on the color subset `U ⊆ Fin k`. -/
def cliqueCount {k N : ℕ} (G : KPartiteGraph k N) (U : Finset (Fin k)) : ℕ :=
  ((Finset.univ : Finset (U → Fin N)).filter
    (fun f => ∀ (a b : U), a.1 < b.1 → G.adj a.1 b.1 (f a) (f b) = true)).card

/-- Number of multicolored `k`-cliques in `G` (the canonical `#W[1]`-complete / `W[1]`-complete target). -/
def multicoloredCliqueCount {k N : ℕ} (G : KPartiteGraph k N) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin N)).filter
    (fun f => ∀ (i j : Fin k), i < j → G.adj i j (f i) (f j) = true)).card

lemma cliqueCount_univ_eq {k N : ℕ} (G : KPartiteGraph k N) :
    cliqueCount G Finset.univ = multicoloredCliqueCount G := by
  unfold cliqueCount multicoloredCliqueCount
  refine Finset.card_bij (fun f _ i => f ⟨i, Finset.mem_univ i⟩) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro i j hij
    exact hf ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ hij
  · intro f₁ _ f₂ _ h
    funext ⟨i, _⟩
    exact congrFun h i
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨fun a => g a.1, ?_, by funext i; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a b hab
    exact hg a.1 b.1 hab

/-- Non-edge type for a color subset `U` indexed via an order-preserving bijection `eU : Fin u ≃ U`. -/
abbrev NonEdgeIdx {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k) : Type :=
  { t : (Fin u × Fin u) × (Fin N × Fin N) //
    t.1.1 < t.1.2 ∧ G.adj (eU t.1.1) (eU t.1.2) t.2.1 t.2.2 = false }

/-- Disjoint index type for the non-origin point set `P_U` in dimension `d = 2 * u`:
1. `Sum.inl c` (`c : Fin (2 * u)`): axis-ceiling points `e^{(c)}`;
2. `Sum.inr (Sum.inl (r, t))` (`r : Fin u, t : Fin (N - 1)`): staircase points `A_{r, t}`;
3. `Sum.inr (Sum.inr ne)`: non-edge points `p(i, u, j, v)`. -/
abbrev ReductionIdx {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k) : Type :=
  Fin (2 * u) ⊕ ((Fin u × Fin (N - 1)) ⊕ NonEdgeIdx G eU)

instance instDecidableEqNonEdgeIdx {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k) :
    DecidableEq (NonEdgeIdx G eU) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance instDecidableEqReductionIdx {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k) :
    DecidableEq (ReductionIdx G eU) :=
  inferInstanceAs (DecidableEq (Fin (2 * u) ⊕ ((Fin u × Fin (N - 1)) ⊕ NonEdgeIdx G eU)))

/-- Explicit integer coordinates of the reduction points `P_U ⊆ {0, …, N}^{2u}`. -/
def reductionPts {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k) :
    ReductionIdx G eU → Fin (2 * u) → ℕ
  | Sum.inl c, j => if j = c then N else 0
  | Sum.inr (Sum.inl (r, t)), j =>
      if j.1 = 2 * r.1 then t.1 + 1
      else if j.1 = 2 * r.1 + 1 then N - 1 - t.1
      else 0
  | Sum.inr (Sum.inr ⟨((a, b), (x, y)), _⟩), j =>
      if j.1 = 2 * a.1 then x.1
      else if j.1 = 2 * a.1 + 1 then N - 1 - x.1
      else if j.1 = 2 * b.1 then y.1
      else if j.1 = 2 * b.1 + 1 then N - 1 - y.1
      else 0

lemma reductionPts_le_N {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k)
    (i : ReductionIdx G eU) (j : Fin (2 * u)) : reductionPts G eU i j ≤ N := by
  rcases i with c | ⟨⟨r, t⟩ | ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, _⟩⟩
  · dsimp [reductionPts]; split_ifs <;> omega
  · dsimp [reductionPts]; split_ifs <;> omega
  · dsimp [reductionPts]; split_ifs <;> omega

lemma reductionPts_has_ceiling {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k) :
    ∀ c : Fin (2 * u), ∃ i : ReductionIdx G eU,
      ∀ j : Fin (2 * u), reductionPts G eU i j = if j = c then N else 0 :=
  fun c => ⟨Sum.inl c, fun _ => rfl⟩

/-- **Polynomial size bound:** `|P_U| ≤ 2u + u(N - 1) + u² N²`. -/
theorem card_reductionIdx_le {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k) :
    Fintype.card (ReductionIdx G eU) ≤ 2 * u + u * (N - 1) + u * u * N * N := by
  simp only [ReductionIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hne : Fintype.card (NonEdgeIdx G eU) ≤ u * u * N * N := by
    calc
      Fintype.card (NonEdgeIdx G eU)
          ≤ Fintype.card ((Fin u × Fin u) × (Fin N × Fin N)) := Fintype.card_subtype_le _
      _ = u * u * N * N := by simp [Fintype.card_prod, mul_assoc]
  omega

/-- Helper: coordinate sum inside block `r : Fin u` (`coords 2r` and `2r + 1`). -/
def blockSum {u : ℕ} (v : Fin (2 * u) → ℕ) (r : Fin u) : ℕ :=
  v ⟨2 * r.1, by omega⟩ + v ⟨2 * r.1 + 1, by omega⟩

lemma blockSum_ceiling {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k)
    (c : Fin (2 * u)) (r : Fin u) :
    blockSum (reductionPts G eU (Sum.inl c)) r = if c.1 / 2 = r.1 then N else 0 := by
  unfold blockSum reductionPts; dsimp only
  by_cases h1 : (⟨2 * r.1, by omega⟩ : Fin (2 * u)) = c
  · have h2 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * u)) ≠ c := by
      intro e; have := congrArg Fin.val (h1.trans e.symm); simp at this
    rw [if_pos h1, if_neg h2, add_zero, if_pos (by have := congrArg Fin.val h1; simp at this; omega)]
  · by_cases h2 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * u)) = c
    · rw [if_neg h1, if_pos h2, zero_add, if_pos (by have := congrArg Fin.val h2; simp at this; omega)]
    · rw [if_neg h1, if_neg h2, add_zero, if_neg]
      intro hdiv
      have hc1 : c.1 ≠ 2 * r.1 := fun e => h1 (Fin.ext e.symm)
      have hc2 : c.1 ≠ 2 * r.1 + 1 := fun e => h2 (Fin.ext e.symm)
      omega

lemma blockSum_stair {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k)
    (r₀ : Fin u) (t : Fin (N - 1)) (r : Fin u) :
    blockSum (reductionPts G eU (Sum.inr (Sum.inl (r₀, t)))) r = if r = r₀ then N else 0 := by
  unfold blockSum reductionPts; dsimp only
  by_cases hr : r = r₀
  · subst hr; simp only [ite_true]; have ht := t.2; split_ifs <;> omega
  · have hne : r.1 ≠ r₀.1 := fun e => hr (Fin.ext e)
    rw [if_neg hr]; split_ifs <;> omega

lemma blockSum_nonedge {k N u : ℕ} (G : KPartiteGraph k N) (eU : Fin u → Fin k)
    (ne : NonEdgeIdx G eU) (r : Fin u) :
    blockSum (reductionPts G eU (Sum.inr (Sum.inr ne))) r =
      if r = ne.1.1.1 ∨ r = ne.1.1.2 then N - 1 else 0 := by
  rcases ne with ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, hab, _⟩
  have hab_ne : a.1 ≠ b.1 := ne_of_lt hab
  unfold blockSum reductionPts; dsimp only
  by_cases hra : r = a
  · subst hra; rw [if_pos (Or.inl rfl)]; have hx := x.2; split_ifs <;> omega
  · by_cases hrb : r = b
    · subst hrb; rw [if_pos (Or.inr rfl)]; have hy := y.2; split_ifs <;> omega
    · have h1 : r.1 ≠ a.1 := fun e => hra (Fin.ext e)
      have h2 : r.1 ≠ b.1 := fun e => hrb (Fin.ext e)
      rw [if_neg (show ¬ (r = a ∨ r = b) from fun h => h.elim hra hrb)]
      split_ifs <;> omega

/-- **Pairwise Distinctness (`N ≥ 2`):** Every point of `P_U ∪ {0}` is pairwise distinct. -/
theorem reductionPts_withOrigin_injective {k N u : ℕ} (hN : 2 ≤ N)
    (G : KPartiteGraph k N) (eU : Fin u → Fin k) :
    Function.Injective (withOriginPts (reductionPts G eU)) := by
  have hnat : Function.Injective (fun o : Option (ReductionIdx G eU) =>
      match o with | none => (fun _ => 0) | some i => reductionPts G eU i) := by
    intro o₁ o₂ h
    have hpt : ∀ j, (match o₁ with | none => 0 | some i => reductionPts G eU i j) =
        (match o₂ with | none => 0 | some i => reductionPts G eU i j) := fun j => by
      cases o₁ <;> cases o₂ <;> exact congrFun h j
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some i₂ =>
        exfalso
        rcases i₂ with c | ⟨⟨r, t⟩ | ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, hab, _⟩⟩
        · have := hpt c; simp [reductionPts] at this; omega
        · have := hpt ⟨2 * r.1, by omega⟩; simp [reductionPts] at this
        · have hbs := congrArg (fun f => blockSum f a) h
          have h0 : blockSum (fun _ : Fin (2 * u) => (0 : ℕ)) a = 0 := rfl
          rw [h0, blockSum_nonedge] at hbs
          simp at hbs; omega
    | some i₁ =>
      cases o₂ with
      | none =>
        exfalso
        rcases i₁ with c | ⟨⟨r, t⟩ | ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, hab, _⟩⟩
        · have := hpt c; simp [reductionPts] at this; omega
        · have := hpt ⟨2 * r.1, by omega⟩; simp [reductionPts] at this
        · have hbs := congrArg (fun f => blockSum f a) h
          have h0 : blockSum (fun _ : Fin (2 * u) => (0 : ℕ)) a = 0 := rfl
          rw [h0, blockSum_nonedge] at hbs
          simp at hbs; omega
      | some i₂ =>
        congr 1
        rcases i₁ with c₁ | ⟨⟨r₁, t₁⟩ | ne₁⟩ <;> rcases i₂ with c₂ | ⟨⟨r₂, t₂⟩ | ne₂⟩
        · congr 1
          by_contra hne
          have := hpt c₁; simp [reductionPts, hne] at this; omega
        · exfalso
          have h1 := hpt ⟨2 * r₂.1, by omega⟩
          simp only [reductionPts, ite_true] at h1
          have ht := t₂.2
          by_cases hc : (⟨2 * r₂.1, by omega⟩ : Fin (2 * u)) = c₁
          · rw [if_pos hc] at h1; omega
          · rw [if_neg hc] at h1; omega
        · exfalso
          have h1 := congrArg (fun f => blockSum f ne₂.1.1.1) h
          rw [blockSum_ceiling, blockSum_nonedge] at h1
          simp only [true_or, ite_true] at h1
          split_ifs at h1 <;> omega
        · exfalso
          have h1 := hpt ⟨2 * r₁.1, by omega⟩
          simp only [reductionPts, ite_true] at h1
          have ht := t₁.2
          by_cases hc : (⟨2 * r₁.1, by omega⟩ : Fin (2 * u)) = c₂
          · rw [if_pos hc] at h1; omega
          · rw [if_neg hc] at h1; omega
        · have hbs := congrArg (fun f => blockSum f r₁) h
          rw [blockSum_stair, blockSum_stair] at hbs
          have hr : r₁ = r₂ := by
            by_contra hne; rw [if_pos rfl, if_neg hne] at hbs; omega
          subst hr
          have hv := hpt ⟨2 * r₁.1, by omega⟩
          simp only [reductionPts, ite_true] at hv
          have ht : t₁ = t₂ := Fin.ext (by omega)
          subst ht; rfl
        · exfalso
          have hbs := congrArg (fun f => blockSum f r₁) h
          rw [blockSum_stair, blockSum_nonedge] at hbs
          rw [if_pos rfl] at hbs
          split_ifs at hbs <;> omega
        · exfalso
          have h1 := congrArg (fun f => blockSum f ne₁.1.1.1) h
          rw [blockSum_nonedge, blockSum_ceiling] at h1
          simp only [true_or, ite_true] at h1
          split_ifs at h1 <;> omega
        · exfalso
          have hbs := congrArg (fun f => blockSum f r₂) h
          rw [blockSum_nonedge, blockSum_stair] at hbs
          rw [if_pos rfl] at hbs
          split_ifs at hbs <;> omega
        · rcases ne₁ with ⟨⟨⟨a₁, b₁⟩, ⟨x₁, y₁⟩⟩, hab₁, hadj₁⟩
          rcases ne₂ with ⟨⟨⟨a₂, b₂⟩, ⟨x₂, y₂⟩⟩, hab₂, hadj₂⟩
          have ha1 : a₁ = a₂ ∨ a₁ = b₂ := by
            have hbs := congrArg (fun f => blockSum f a₁) h
            rw [blockSum_nonedge, blockSum_nonedge] at hbs
            simp only [true_or, ite_true] at hbs
            by_contra hno; rw [if_neg hno] at hbs; omega
          have hb1 : b₁ = a₂ ∨ b₁ = b₂ := by
            have hbs := congrArg (fun f => blockSum f b₁) h
            rw [blockSum_nonedge, blockSum_nonedge] at hbs
            simp only [or_true, ite_true] at hbs
            by_contra hno; rw [if_neg hno] at hbs; omega
          have ha : a₁ = a₂ := by
            rcases ha1 with rfl | rfl
            · rfl
            · rcases hb1 with rfl | rfl
              · exact absurd (lt_trans hab₁ hab₂) (lt_irrefl _)
              · exact absurd hab₁ (lt_irrefl _)
          subst ha
          have hb : b₁ = b₂ := by
            rcases hb1 with rfl | rfl
            · exact absurd hab₁ (lt_irrefl _)
            · rfl
          subst hb
          have hx_eq : x₁ = x₂ := by
            have hv := hpt ⟨2 * a₁.1, by omega⟩
            simp only [reductionPts, ite_true] at hv
            exact Fin.ext hv
          subst hx_eq
          have hy_eq : y₁ = y₂ := by
            have hv := hpt ⟨2 * b₁.1, by omega⟩
            have hne : 2 * b₁.1 ≠ 2 * a₁.1 := by have : a₁.1 < b₁.1 := hab₁; omega
            have hne' : 2 * b₁.1 ≠ 2 * a₁.1 + 1 := by omega
            simp only [reductionPts, hne, hne', ite_false, ite_true] at hv
            exact Fin.ext hv
          subst hy_eq
          rfl
  intro o₁ o₂ h
  apply hnat
  funext j
  have hj := congrFun h j
  cases o₁ <;> cases o₂ <;> simp only [withOriginPts] at hj <;> dsimp only <;> exact_mod_cast hj

/-- Explicit pairing bijection `(Fin (2 * u) → Fin N) ≃ (Fin u → Fin N × Fin N)`. -/
def pairEquiv (u N : ℕ) : (Fin (2 * u) → Fin N) ≃ (Fin u → Fin N × Fin N) where
  toFun a r := (a ⟨2 * r.1, by omega⟩, a ⟨2 * r.1 + 1, by omega⟩)
  invFun c j :=
    if j.1 % 2 = 0 then (c ⟨j.1 / 2, by omega⟩).1
    else (c ⟨j.1 / 2, by omega⟩).2
  left_inv a := by
    funext j
    by_cases h : j.1 % 2 = 0
    · simp only [h, ite_true]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [h, ite_false]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv c := by
    funext r
    apply Prod.ext
    · dsimp
      have h0 : (2 * r.1) % 2 = 0 := by omega
      have h1 : (2 * r.1) / 2 = r.1 := by omega
      simp only [h0, ite_true]; congr 2; exact Fin.ext h1
    · dsimp
      have h0 : (2 * r.1 + 1) % 2 ≠ 0 := by omega
      have h1 : (2 * r.1 + 1) / 2 = r.1 := by omega
      simp only [h0, ite_false]; congr 2; exact Fin.ext h1

/-- Number of strictly sub-diagonal pairs `(a, b) ∈ Fin N × Fin N` with `a + b < N - 1`. -/
lemma card_subdiag_pairs (N : ℕ) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 + p.2.1 + 1 < N)).card =
      N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hrec : ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
        (fun p => p.1.1 + p.2.1 + 1 < n + 1)).card =
        ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1.1 + p.2.1 + 1 < n)).card + n := by
      -- Split by p.1.1 + p.2.1 + 1 < n vs p.1.1 + p.2.1 + 1 = n
      set A := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
        (fun p => p.1.1 + p.2.1 + 1 < n + 1)
      set A1 := A.filter (fun p => p.1.1 + p.2.1 + 1 < n)
      set A2 := A.filter (fun p => ¬ (p.1.1 + p.2.1 + 1 < n))
      have hcard_split : A.card = A1.card + A2.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext p; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]; tauto
      have hA1 : A1.card = ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1.1 + p.2.1 + 1 < n)).card := by
        refine Finset.card_bij (fun p hp => (⟨p.1.1, by
            have := (Finset.mem_filter.mp hp).2; omega⟩,
            ⟨p.2.1, by have := (Finset.mem_filter.mp hp).2; omega⟩)) ?_ ?_ ?_
        · intro p hp
          simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2
        · intro p₁ _ p₂ _ h
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, by ext <;> rfl⟩
          simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      have hA2 : A2.card = n := by
        have : A2.card = (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_bij (fun p hp => ⟨p.1.1, by
              simp only [A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            have h1 : p₁.1.1 = p₂.1.1 := by simpa [Fin.ext_iff] using h
            exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
          · intro i _
            refine ⟨(⟨i.1, by omega⟩, ⟨n - 1 - i.1, by omega⟩), ?_, by apply Fin.ext; rfl⟩
            simp only [A2, A, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        simpa using this
      rw [hcard_split, hA1, hA2]
    rw [hrec, ih]
    have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have heven' : 2 ∣ (n + 1) * n := by
      simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (n + 1)).two_dvd
    rcases heven with ⟨q, hq⟩
    rcases heven' with ⟨q', hq'⟩
    have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel]
    rw [hq, hq'] at hmul ⊢
    omega

/-- **Theorem 3.1 (Exact Uncovered-Cell Clique Polynomial):**
For any `k`-partite graph `G` (`N ≥ 1`) and any color subset `U ⊆ Fin k` with order-preserving
bijection `eU : Fin u ≃ U` (`u = U.card`), the uncovered cell count of `reductionPts G (fun i => (eU i).1)`
equals the exact polynomial
`∑ S ∈ U.powerset, (N * (N - 1) / 2) ^ (U.card - S.card) * cliqueCount G S`. -/
theorem uncovered_cells_eq_clique_poly {k N u : ℕ} (hN : 1 ≤ N)
    (G : KPartiteGraph k N) (U : Finset (Fin k)) (eU : Fin u ≃ U)
    (hmono : ∀ i j : Fin u, i < j ↔ (eU i).1 < (eU j).1) :
    uncoveredCellCount N (reductionPts G (fun i => (eU i).1)) =
      ∑ S ∈ U.powerset, (N * (N - 1) / 2) ^ (U.card - S.card) * cliqueCount G S := by
  let eVal : Fin u → Fin k := fun i => (eU i).1
  unfold uncoveredCellCount
  -- Step 1: Transport cell characterization across pairEquiv u N
  have hchar : ∀ c : Fin u → Fin N × Fin N,
      (∀ i : ReductionIdx G eVal, ¬ (∀ j : Fin (2 * u),
        reductionPts G eVal i j ≤ ((pairEquiv u N).symm c j).1)) ↔
      ((∀ r : Fin u, (c r).1.1 + (c r).2.1 ≤ N - 1) ∧
       (∀ a b : Fin u, a < b →
         (c a).1.1 + (c a).2.1 = N - 1 → (c b).1.1 + (c b).2.1 = N - 1 →
         G.adj (eVal a) (eVal b) (c a).1 (c b).1 = true)) := by
    intro c
    set a := (pairEquiv u N).symm c
    have ha_even : ∀ r : Fin u, a ⟨2 * r.1, by omega⟩ = (c r).1 := fun r => by
      have := congrFun ((pairEquiv u N).apply_symm_apply c) r
      exact congrArg Prod.fst this
    have ha_odd : ∀ r : Fin u, a ⟨2 * r.1 + 1, by omega⟩ = (c r).2 := fun r => by
      have := congrFun ((pairEquiv u N).apply_symm_apply c) r
      exact congrArg Prod.snd this
    have hceil_ok : ∀ s : Fin (2 * u),
        ¬ (∀ j : Fin (2 * u), reductionPts G eVal (Sum.inl s) j ≤ (a j).1) := by
      intro s h; have := h s; simp only [reductionPts, ite_true] at this; have := (a s).2; omega
    have hstair_iff : (∀ r : Fin u, ∀ t : Fin (N - 1),
          ¬ (∀ j : Fin (2 * u), reductionPts G eVal (Sum.inr (Sum.inl (r, t))) j ≤ (a j).1)) ↔
        (∀ r : Fin u, (c r).1.1 + (c r).2.1 ≤ N - 1) := by
      constructor
      · intro h r
        by_contra hgt
        push_neg at hgt
        have hc1 : 1 ≤ (c r).1.1 := by have := (c r).2.2; omega
        have ht_lt : (c r).1.1 - 1 < N - 1 := by have := (c r).1.2; omega
        refine h r ⟨(c r).1.1 - 1, ht_lt⟩ fun j => ?_
        dsimp [reductionPts]
        split_ifs with h1 h2
        · have hj : j = ⟨2 * r.1, by omega⟩ := Fin.ext h1
          rw [hj, ha_even]; omega
        · have hj : j = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext h2
          rw [hj, ha_odd]; omega
        · exact Nat.zero_le _
      · intro hle r t hall
        have h1 := hall ⟨2 * r.1, by omega⟩
        have h2 := hall ⟨2 * r.1 + 1, by omega⟩
        rw [ha_even] at h1; rw [ha_odd] at h2
        simp only [reductionPts, ite_true] at h1 h2
        have hneq : 2 * r.1 + 1 ≠ 2 * r.1 := by omega
        rw [if_neg hneq] at h2
        have := hle r; have := t.2; omega
    constructor
    · intro hall
      have hstair : ∀ r : Fin u, (c r).1.1 + (c r).2.1 ≤ N - 1 :=
        hstair_iff.mp fun r t => hall (Sum.inr (Sum.inl (r, t)))
      refine ⟨hstair, fun r₁ r₂ hr h1 h2 => ?_⟩
      by_contra hfalse
      have hf : G.adj (eVal r₁) (eVal r₂) (c r₁).1 (c r₂).1 = false := by
        cases h : G.adj (eVal r₁) (eVal r₂) (c r₁).1 (c r₂).1 <;> simp_all
      refine hall (Sum.inr (Sum.inr ⟨((r₁, r₂), ((c r₁).1, (c r₂).1)), hr, hf⟩)) fun j => ?_
      dsimp [reductionPts]
      split_ifs with h1' h2' h3' h4'
      · have hj : j = ⟨2 * r₁.1, by omega⟩ := Fin.ext h1'; rw [hj, ha_even]
      · have hj : j = ⟨2 * r₁.1 + 1, by omega⟩ := Fin.ext h2'; rw [hj, ha_odd]; omega
      · have hj : j = ⟨2 * r₂.1, by omega⟩ := Fin.ext h3'; rw [hj, ha_even]
      · have hj : j = ⟨2 * r₂.1 + 1, by omega⟩ := Fin.ext h4'; rw [hj, ha_odd]; omega
      · exact Nat.zero_le _
    · rintro ⟨hstair, hclique⟩ i
      rcases i with s | ⟨⟨r, t⟩ | ⟨⟨⟨r₁, r₂⟩, ⟨x, y⟩⟩, hr, hf⟩⟩
      · exact hceil_ok s
      · exact hstair_iff.mpr hstair r t
      · intro hall
        have h1 := hall ⟨2 * r₁.1, by omega⟩
        have h2 := hall ⟨2 * r₁.1 + 1, by omega⟩
        have h3 := hall ⟨2 * r₂.1, by omega⟩
        have h4 := hall ⟨2 * r₂.1 + 1, by omega⟩
        rw [ha_even] at h1 h3; rw [ha_odd] at h2 h4
        have hne1 : 2 * r₁.1 + 1 ≠ 2 * r₁.1 := by omega
        have hne2 : 2 * r₂.1 ≠ 2 * r₁.1 := by have : r₁.1 < r₂.1 := hr; omega
        have hne3 : 2 * r₂.1 ≠ 2 * r₁.1 + 1 := by omega
        have hne4 : 2 * r₂.1 + 1 ≠ 2 * r₁.1 := by omega
        have hne5 : 2 * r₂.1 + 1 ≠ 2 * r₁.1 + 1 := by have : r₁.1 < r₂.1 := hr; omega
        have hne6 : 2 * r₂.1 + 1 ≠ 2 * r₂.1 := by omega
        simp only [reductionPts, ite_true, hne1, hne2, hne3, hne4, hne5, hne6, ite_false]
          at h1 h2 h3 h4
        have hs1 := hstair r₁
        have hs2 := hstair r₂
        have hxlt := x.2
        have hylt := y.2
        have hdiag1 : (c r₁).1.1 + (c r₁).2.1 = N - 1 := by omega
        have hdiag2 : (c r₂).1.1 + (c r₂).2.1 = N - 1 := by omega
        have hx : (c r₁).1 = x := Fin.ext (by omega)
        have hy : (c r₂).1 = y := Fin.ext (by omega)
        have htrue := hclique r₁ r₂ hr hdiag1 hdiag2
        rw [hx, hy, hf] at htrue
        exact Bool.noConfusion htrue
  -- Step 2: Count valid c : Fin u → Fin N × Fin N by grouping on diagonal subset S ⊆ Fin u
  set Valid : Finset (Fin u → Fin N × Fin N) :=
    Finset.univ.filter fun c =>
      (∀ r : Fin u, (c r).1.1 + (c r).2.1 ≤ N - 1) ∧
      (∀ a b : Fin u, a < b →
        (c a).1.1 + (c a).2.1 = N - 1 → (c b).1.1 + (c b).2.1 = N - 1 →
        G.adj (eVal a) (eVal b) (c a).1 (c b).1 = true)
  have hcard_eq : ((Finset.univ : Finset (Fin (2 * u) → Fin N)).filter
      (fun a => ∀ i : ReductionIdx G eVal, ¬ (∀ j : Fin (2 * u),
        reductionPts G eVal i j ≤ (a j).1))).card = Valid.card := by
    refine Finset.card_bij (fun a _ => pairEquiv u N a) ?_ ?_ ?_
    · intro a ha
      simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [← (pairEquiv u N).symm_apply_apply a] at ha
      exact (hchar (pairEquiv u N a)).mp ha
    · intro a₁ _ a₂ _ h; exact (pairEquiv u N).injective h
    · intro c hc
      refine ⟨(pairEquiv u N).symm c, ?_, (pairEquiv u N).apply_symm_apply c⟩
      simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact (hchar c).mpr hc
  rw [hcard_eq]
  -- Group Valid by diagSet c := { r : Fin u | (c r).1 + (c r).2 = N - 1 }
  let diagSet : (Fin u → Fin N × Fin N) → Finset (Fin u) :=
    fun c => Finset.univ.filter (fun r => (c r).1.1 + (c r).2.1 = N - 1)
  rw [Finset.card_eq_sum_card_fiberwise (f := diagSet) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  -- Step 3: Biject Finset (Fin u) with U.powerset via S ↦ S.image eVal
  have hUcard : U.card = u := by
    have := Fintype.card_congr eU
    simpa [Fintype.card_coe] using this.symm
  refine Finset.sum_bij (fun S _ => S.image eVal) ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact (eU r).2
  · intro S₁ _ S₂ _ h
    ext r
    have hinj : Function.Injective eVal := fun i j hij => eU.injective (Subtype.ext hij)
    have := Finset.ext_iff.mp h (eVal r)
    simpa [Finset.mem_image, hinj.eq_iff] using this
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨Finset.univ.filter (fun r : Fin u => eVal r ∈ T), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hx
      refine ⟨eU.symm ⟨x, hT hx⟩, ?_, ?_⟩
      · show (eU (eU.symm ⟨x, hT hx⟩)).1 ∈ T; simp [hx]
      · show (eU (eU.symm ⟨x, hT hx⟩)).1 = x; simp
  · intro S _
    set T := S.image eVal
    have hTcard : T.card = S.card :=
      Finset.card_image_of_injective S (fun i j hij => eU.injective (Subtype.ext hij))
    rw [hUcard, hTcard]
    -- Compute fiber cardinality for fixed S : Finset (Fin u)
    set SubPairs : Finset (Fin N × Fin N) :=
      Finset.univ.filter (fun p => p.1.1 + p.2.1 + 1 < N)
    set CliquesS : Finset (T → Fin N) :=
      Finset.univ.filter (fun f => ∀ (a b : T), a.1 < b.1 → G.adj a.1 b.1 (f a) (f b) = true)
    have hsub_card : SubPairs.card = N * (N - 1) / 2 := card_subdiag_pairs N
    have hcard_prod : (Finset.card (Finset.univ : Finset ({x : Fin u // x ∈ Finset.univ \ S} →
        {p : Fin N × Fin N // p ∈ SubPairs})) *
        CliquesS.card) = (N * (N - 1) / 2) ^ (u - S.card) * cliqueCount G T := by
      have hsc : (Finset.univ \ S).card = u - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      simp only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
        hsub_card, hsc, cliqueCount, CliquesS]
    rw [← hcard_prod, ← Finset.card_product]
    -- Explicit bijection between fiber and ((Finset.univ \ S → SubPairs) × CliquesS)
    let eS : S ≃ T :=
      { toFun := fun r => ⟨eVal r.1, Finset.mem_image_of_mem eVal r.2⟩
        invFun := fun y =>
          have hyU : y.1 ∈ U := by
            rcases Finset.mem_image.mp y.2 with ⟨r, _, hr⟩
            have hr' : (eU r).1 = y.1 := hr
            rw [← hr']; exact (eU r).2
          ⟨eU.symm ⟨y.1, hyU⟩, by
            rcases Finset.mem_image.mp y.2 with ⟨r, hr, hreq⟩
            have : eU.symm ⟨y.1, hyU⟩ = r := by
              apply eU.injective; apply Subtype.ext; simpa [eVal] using hreq.symm
            simpa [this] using hr⟩
        left_inv := fun r => by
          apply Subtype.ext; apply eU.injective; apply Subtype.ext; simp [eVal]
        right_inv := fun y => by
          apply Subtype.ext; simp [eVal] }
    refine Finset.card_bij
      (fun c hc =>
        (fun (r : {x : Fin u // x ∈ Finset.univ \ S}) =>
            ⟨c r.1, by
              have hmem := (Finset.mem_filter.mp hc).1
              have hdiag := (Finset.mem_filter.mp hc).2
              have hst := (Finset.mem_filter.mp hmem).2.1 r.1
              have hnot : r.1 ∉ S := (Finset.mem_sdiff.mp r.2).2
              have hne : (c r.1).1.1 + (c r.1).2.1 ≠ N - 1 := by
                intro heq
                have : r.1 ∈ diagSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
                rw [hdiag] at this; exact hnot this
              simp only [SubPairs, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩,
         fun (y : T) => (c (eS.symm y).1).1)) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [CliquesS, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y₁ y₂ hy
      have hmem := (Finset.mem_filter.mp hc).1
      have hdiag := (Finset.mem_filter.mp hc).2
      have hcl := (Finset.mem_filter.mp hmem).2.2
      set r₁ := (eS.symm y₁).1
      set r₂ := (eS.symm y₂).1
      have he1 : eVal r₁ = y₁.1 := congrArg Subtype.val (eS.apply_symm_apply y₁)
      have he2 : eVal r₂ = y₂.1 := congrArg Subtype.val (eS.apply_symm_apply y₂)
      have he1' : (eU r₁).1 = y₁.1 := he1
      have he2' : (eU r₂).1 = y₂.1 := he2
      have hlt : r₁ < r₂ := (hmono r₁ r₂).mpr (by rw [he1', he2']; exact hy)
      have hd1 : (c r₁).1.1 + (c r₁).2.1 = N - 1 := by
        have : r₁ ∈ diagSet c := by rw [hdiag]; exact (eS.symm y₁).2
        exact (Finset.mem_filter.mp this).2
      have hd2 : (c r₂).1.1 + (c r₂).2.1 = N - 1 := by
        have : r₂ ∈ diagSet c := by rw [hdiag]; exact (eS.symm y₂).2
        exact (Finset.mem_filter.mp this).2
      rw [← he1, ← he2]
      exact hcl r₁ r₂ hlt hd1 hd2
    · intro c₁ hc₁ c₂ hc₂ heq
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      funext r
      by_cases hr : r ∈ S
      · have h1 := congrFun hsnd (eS ⟨r, hr⟩)
        simp only [Equiv.symm_apply_apply] at h1
        have hd1 : (c₁ r).1.1 + (c₁ r).2.1 = N - 1 := by
          have : r ∈ diagSet c₁ := by rw [(Finset.mem_filter.mp hc₁).2]; exact hr
          exact (Finset.mem_filter.mp this).2
        have hd2 : (c₂ r).1.1 + (c₂ r).2.1 = N - 1 := by
          have : r ∈ diagSet c₂ := by rw [(Finset.mem_filter.mp hc₂).2]; exact hr
          exact (Finset.mem_filter.mp this).2
        have h1v : (c₁ r).1.1 = (c₂ r).1.1 := congrArg Fin.val h1
        exact Prod.ext h1 (Fin.ext (by omega))
      · have hmem : r ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩
        have h1 := congrFun hfst ⟨r, hmem⟩
        exact congrArg Subtype.val h1
    · rintro ⟨g, f⟩ hgf
      rw [Finset.mem_product] at hgf
      have hf := (Finset.mem_filter.mp hgf.2).2
      let c : Fin u → Fin N × Fin N := fun r =>
        if hr : r ∈ S then
          (f (eS ⟨r, hr⟩), ⟨N - 1 - (f (eS ⟨r, hr⟩)).1, by have := (f (eS ⟨r, hr⟩)).2; omega⟩)
        else
          (g ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩).1
      have hc_diag : diagSet c = S := by
        ext r
        simp only [diagSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hr : r ∈ S
        · simp only [c, dif_pos hr]
          have := (f (eS ⟨r, hr⟩)).2
          exact ⟨fun _ => hr, fun _ => by omega⟩
        · simp only [c, dif_neg hr]
          have hg := (Finset.mem_filter.mp (g ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩).2).2
          exact ⟨fun h => absurd h (by omega), fun h => absurd h hr⟩
      have hc_valid : c ∈ Valid := by
        simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun r => ?_, fun r₁ r₂ hlt hd1 hd2 => ?_⟩
        · by_cases hr : r ∈ S
          · simp only [c, dif_pos hr]; have := (f (eS ⟨r, hr⟩)).2; omega
          · simp only [c, dif_neg hr]
            have hg := (Finset.mem_filter.mp (g ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩).2).2
            omega
        · have hr1 : r₁ ∈ S := by
            rw [← hc_diag]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩
          have hr2 : r₂ ∈ S := by
            rw [← hc_diag]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩
          simp only [c, dif_pos hr1, dif_pos hr2]
          exact hf (eS ⟨r₁, hr1⟩) (eS ⟨r₂, hr2⟩) ((hmono r₁ r₂).mp hlt)
      refine ⟨c, Finset.mem_filter.mpr ⟨hc_valid, hc_diag⟩, ?_⟩
      apply Prod.ext
      · funext ⟨r, hr⟩
        apply Subtype.ext
        have hnot : r ∉ S := (Finset.mem_sdiff.mp hr).2
        simp [c, dif_neg hnot]
      · funext y
        have hy : (eS.symm y).1 ∈ S := (eS.symm y).2
        simp [c, dif_pos hy]

/-- **Theorem 3.2 (Exact Möbius Inversion on the Color-Class Boolean Lattice):**
Summing `(-N(N-1)/2)^{k - |U|} · F(U)` over all `2^k` subsets `U ⊆ Fin k` recovers the exact
multicolored `k`-clique count of `G`. -/
theorem mobius_inversion_cliques {k N : ℕ} (G : KPartiteGraph k N) :
    (multicoloredCliqueCount G : ℤ) =
      ∑ U : Finset (Fin k),
        (-((N * (N - 1) / 2 : ℕ) : ℤ)) ^ (k - U.card) *
          (∑ S ∈ U.powerset, (((N * (N - 1) / 2 : ℕ) : ℤ)) ^ (U.card - S.card) * (cliqueCount G S : ℤ)) := by
  set T : ℤ := ((N * (N - 1) / 2 : ℕ) : ℤ)
  have hexpand : ∑ U : Finset (Fin k),
        (-T) ^ (k - U.card) * (∑ S ∈ U.powerset, T ^ (U.card - S.card) * (cliqueCount G S : ℤ)) =
      ∑ U : Finset (Fin k), ∑ S : Finset (Fin k),
        if S ⊆ U then (-T) ^ (k - U.card) * T ^ (U.card - S.card) * (cliqueCount G S : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.mul_sum]
    calc
      ∑ S ∈ U.powerset, (-T) ^ (k - U.card) * (T ^ (U.card - S.card) * (cliqueCount G S : ℤ))
          = ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S ⊆ U),
              (-T) ^ (k - U.card) * T ^ (U.card - S.card) * (cliqueCount G S : ℤ) := by
            refine Finset.sum_congr (by ext S; simp) fun S _ => by ring
      _ = _ := Finset.sum_filter _ _
  rw [hexpand, Finset.sum_comm]
  have hinner : ∀ S : Finset (Fin k),
      (∑ U : Finset (Fin k),
        if S ⊆ U then (-T) ^ (k - U.card) * T ^ (U.card - S.card) * (cliqueCount G S : ℤ) else 0) =
      if S = Finset.univ then (cliqueCount G S : ℤ) else 0 := by
    intro S
    rw [← Finset.sum_filter]
    have hcoeff : ∀ U ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun U => S ⊆ U),
        (-T) ^ (k - U.card) * T ^ (U.card - S.card) * (cliqueCount G S : ℤ) =
        (-1 : ℤ) ^ (k - U.card) * (T ^ (k - S.card) * (cliqueCount G S : ℤ)) := by
      intro U hU
      have hSU : S ⊆ U := (Finset.mem_filter.mp hU).2
      have hle1 : S.card ≤ U.card := Finset.card_le_card hSU
      have hle2 : U.card ≤ k := by simpa using Finset.card_le_univ U
      have hneg : (-T) ^ (k - U.card) = (-1 : ℤ) ^ (k - U.card) * T ^ (k - U.card) := by
        rw [← mul_pow, neg_one_mul]
      rw [hneg]
      have hadd : (k - U.card) + (U.card - S.card) = k - S.card := by omega
      calc
        (-1 : ℤ) ^ (k - U.card) * T ^ (k - U.card) * T ^ (U.card - S.card) * (cliqueCount G S : ℤ)
            = (-1 : ℤ) ^ (k - U.card) * (T ^ (k - U.card) * T ^ (U.card - S.card)) *
                (cliqueCount G S : ℤ) := by ring
        _ = (-1 : ℤ) ^ (k - U.card) * (T ^ (k - S.card) * (cliqueCount G S : ℤ)) := by
              rw [← pow_add, hadd]; ring
    rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_mul]
    -- Biject {U | S ⊆ U} with (univ \ S).powerset via U ↦ univ \ U
    have hbij : ∑ U ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun U => S ⊆ U),
          (-1 : ℤ) ^ (k - U.card) =
        ∑ W ∈ (Finset.univ \ S).powerset, (-1 : ℤ) ^ W.card := by
      refine Finset.sum_bij (fun U _ => Finset.univ \ U) ?_ ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.mp hU).2
      · intro U₁ _ U₂ _ h
        ext x
        have := Finset.ext_iff.mp h x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        tauto
      · intro W hW
        rw [Finset.mem_powerset] at hW
        refine ⟨Finset.univ \ W, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxW => ?_⟩
          exact (Finset.mem_sdiff.mp (hW hxW)).2 hx
        · ext x; simp
      · intro U _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    rw [hbij, sum_powerset_neg_one_pow]
    have hempty : Finset.univ \ S = ∅ ↔ S = Finset.univ := by
      rw [Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]
    by_cases hS : S = Finset.univ
    · subst hS
      rw [if_pos (hempty.mpr rfl), if_pos rfl]
      simp [Finset.card_univ]
    · rw [if_neg (mt hempty.mp hS), if_neg hS, zero_mul]
  rw [Finset.sum_congr rfl (fun S _ => hinner S)]
  simp [cliqueCount_univ_eq]

end MulticoloredCliqueReduction

/-! ## Section 4: Decision-Oracle Exact Recovery via Binary Search & Constant `π = 1/2` Equivalence -/

section DecisionAndConstantProb

/-- Exact binary search over `[lo, hi]` using a rational threshold decision oracle `dec`,
where `dec τ = true ↔ τ ≤ V / D`. Makes at most `step` queries to `dec`. -/
def binSearch (dec : ℚ → Bool) (D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | step + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi + 1) / 2
        if dec ((mid : ℚ) / (D : ℚ)) then binSearch dec D step mid hi
        else binSearch dec D step lo (mid - 1)
      else lo

/-- Exact number of oracle queries issued by `binSearch`. -/
def binSearchQueries (dec : ℚ → Bool) (D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | step + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi + 1) / 2
        1 + if dec ((mid : ℚ) / (D : ℚ)) then binSearchQueries dec D step mid hi
            else binSearchQueries dec D step lo (mid - 1)
      else 0

lemma binSearchQueries_le (dec : ℚ → Bool) (D step lo hi : ℕ) :
    binSearchQueries dec D step lo hi ≤ step := by
  induction step generalizing lo hi with
  | zero => simp [binSearchQueries]
  | succ s ih =>
    unfold binSearchQueries
    by_cases hlt : lo < hi
    · rw [if_pos hlt]
      dsimp only
      by_cases hd : dec ((((lo + hi + 1) / 2 : ℕ) : ℚ) / (D : ℚ)) = true
      · rw [if_pos hd]; have := ih ((lo + hi + 1) / 2) hi; omega
      · rw [if_neg hd]; have := ih lo ((lo + hi + 1) / 2 - 1); omega
    · rw [if_neg hlt]; omega

lemma binSearch_correct (dec : ℚ → Bool) {D V : ℕ} (hD : 0 < D)
    (horacle : ∀ τ : ℚ, dec τ = true ↔ τ ≤ (V : ℚ) / (D : ℚ)) :
    ∀ step lo hi : ℕ, lo ≤ V → V ≤ hi → hi - lo < 2 ^ step →
      binSearch dec D step lo hi = V := by
  intro step
  induction step with
  | zero =>
    intro lo hi hlo hhi hgap
    simp only [pow_zero] at hgap
    simp [binSearch]; omega
  | succ s ih =>
    intro lo hi hlo hhi hgap
    unfold binSearch
    by_cases hlt : lo < hi
    · rw [if_pos hlt]
      set mid := (lo + hi + 1) / 2
      have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
      have hdec_iff : dec ((mid : ℚ) / (D : ℚ)) = true ↔ mid ≤ V := by
        rw [horacle, div_le_div_iff_of_pos_right hDpos]
        exact_mod_cast Iff.rfl
      by_cases hmid : dec ((mid : ℚ) / (D : ℚ)) = true
      · rw [if_pos hmid]
        have hmid_le : mid ≤ V := hdec_iff.mp hmid
        have hgap' : hi - mid < 2 ^ s := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
          omega
        exact ih mid hi hmid_le hhi hgap'
      · rw [if_neg hmid]
        have hV_lt : V < mid := by
          have : ¬ mid ≤ V := fun h => hmid (hdec_iff.mpr h)
          omega
        have hgap' : (mid - 1) - lo < 2 ^ s := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
          omega
        exact ih lo (mid - 1) hlo (by omega) hgap'
    · rw [if_neg hlt]; omega

/-- **Theorem 4.1 (Decision-Oracle Recovery of Exact Scaled Expectation):**
Given any decision oracle `dec(τ) ↔ (τ ≤ 𝔼[Vol(BB(R))])`, binary search recovers the exact
integer `V = (scaledIESum N B ptsN).toNat` using at most `Nat.clog 2 (N^d · B^{|ι|} + 1)` queries. -/
theorem binary_search_recovers_exact {ι : Type*} [Fintype ι] [DecidableEq ι] {d N B : ℕ}
    (hB : 1 ≤ B) (ptsN : ι → Fin d → ℕ) (hbd : ∀ i j, ptsN i j ≤ N)
    (dec : ℚ → Bool)
    (horacle : ∀ τ : ℚ, dec τ = true ↔
      τ ≤ expectedBBoxVol (withOriginPts ptsN)
            (withOriginProb (fun _ => 1 - (1 : ℚ) / (B : ℚ)))) :
    let M := N ^ d * B ^ Fintype.card ι
    let steps := Nat.clog 2 (M + 1)
    binSearch dec (B ^ Fintype.card ι) steps 0 M = (scaledIESum N B ptsN).toNat ∧
    binSearchQueries dec (B ^ Fintype.card ι) steps 0 M ≤ steps := by
  intro M steps
  have hBpos : 0 < B ^ Fintype.card ι := pow_pos (by omega) _
  have hbounds := scaledIESum_bounds hB ptsN hbd
  have hV_eq : ((scaledIESum N B ptsN).toNat : ℤ) = scaledIESum N B ptsN :=
    Int.toNat_of_nonneg hbounds.1
  have hV_le : (scaledIESum N B ptsN).toNat ≤ M := by
    have : ((scaledIESum N B ptsN).toNat : ℤ) ≤ (M : ℤ) := by
      rw [hV_eq]; simpa [M] using hbounds.2
    exact_mod_cast this
  have heq := scaled_expectedBBoxVol_eq_int hB ptsN hbd
  have hBne : ((B ^ Fintype.card ι : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hBpos.ne'
  have hE_eq : expectedBBoxVol (withOriginPts ptsN)
        (withOriginProb (fun _ => 1 - (1 : ℚ) / (B : ℚ))) =
      ((scaledIESum N B ptsN).toNat : ℚ) / ((B ^ Fintype.card ι : ℕ) : ℚ) := by
    rw [eq_div_iff hBne, mul_comm]
    push_cast
    rw [heq]
    have : (((scaledIESum N B ptsN).toNat : ℤ) : ℚ) = (scaledIESum N B ptsN : ℚ) := by
      rw [hV_eq]
    push_cast at this
    exact this.symm
  have horacle' : ∀ τ : ℚ, dec τ = true ↔
      τ ≤ ((scaledIESum N B ptsN).toNat : ℚ) / ((B ^ Fintype.card ι : ℕ) : ℚ) := by
    intro τ; rw [horacle τ, hE_eq]
  have hgap : M - 0 < 2 ^ steps := by
    have hpow := Nat.le_pow_clog (by omega : 1 < 2) (M + 1)
    change M + 1 ≤ 2 ^ steps at hpow
    omega
  exact ⟨binSearch_correct dec hBpos horacle' steps 0 M (Nat.zero_le _) hV_le hgap,
    binSearchQueries_le dec _ _ _ _⟩

/-- **Theorem 4.2 (Constant-Probability `π = 1/2` Multiplicity Equivalence):**
Replacing each non-origin point `i : ι` of probability `1 - 1 / 2^M` by `M` independent
copies `(i, t) : ι × Fin M`, each with constant probability `π = 1/2`, yields the exact same
expected bounding-box volume `𝔼[Vol(BB(R))]`. -/
theorem duplication_half_prob_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d M : ℕ}
    (ptsN : ι → Fin d → ℕ) :
    expectedBBoxVol (withOriginPts (fun p : ι × Fin M => ptsN p.1))
      (withOriginProb (fun _ : ι × Fin M => (1 : ℚ) / 2)) =
    expectedBBoxVol (withOriginPts ptsN)
      (withOriginProb (fun _ : ι => 1 - (1 : ℚ) / (2 ^ M : ℕ))) := by
  rw [expectedBBoxVol_withOrigin, expectedBBoxVol_withOrigin]
  -- Group subsets R : Finset (ι × Fin M) by their projection R.image Prod.fst : Finset ι
  have hfiber : ∀ S : Finset ι,
      (∑ R ∈ (Finset.univ : Finset (Finset (ι × Fin M))).filter
          (fun R => R.image Prod.fst = S),
        subsetProb (fun _ : ι × Fin M => (1 : ℚ) / 2) R *
          ∏ j : Fin d, (maxCoord (fun p : ι × Fin M => ptsN p.1) R j : ℚ)) =
      subsetProb (fun _ : ι => 1 - (1 : ℚ) / (2 ^ M : ℕ)) S *
        ∏ j : Fin d, (maxCoord ptsN S j : ℚ) := by
    intro S
    -- First, maxCoord on R depends only on R.image Prod.fst = S
    have hvol : ∀ R ∈ (Finset.univ : Finset (Finset (ι × Fin M))).filter
        (fun R => R.image Prod.fst = S),
        (∏ j : Fin d, (maxCoord (fun p : ι × Fin M => ptsN p.1) R j : ℚ)) =
        ∏ j : Fin d, (maxCoord ptsN S j : ℚ) := by
      intro R hR
      have himg : R.image Prod.fst = S := (Finset.mem_filter.mp hR).2
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      unfold maxCoord
      rw [← himg, Finset.sup_image]
      rfl
    rw [Finset.sum_congr rfl (fun R hR => by rw [hvol R hR]), ← Finset.sum_mul]
    congr 1
    -- Every R has uniform probability (1/2)^{M * |ι|}
    have hprob_const : ∀ R : Finset (ι × Fin M),
        subsetProb (fun _ : ι × Fin M => (1 : ℚ) / 2) R =
        ((1 : ℚ) / 2) ^ (Fintype.card ι * M) := by
      intro R
      unfold subsetProb
      have h12 : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
      simp only [h12, Finset.prod_const, ← pow_add]
      have hcard : R.card + (Finset.univ \ R).card = Fintype.card ι * M := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin]
        have := Finset.card_le_univ R
        simp only [Fintype.card_prod, Fintype.card_fin] at this
        omega
      rw [hcard]
    rw [Finset.sum_congr rfl (fun R _ => hprob_const R), Finset.sum_const, nsmul_eq_mul]
    -- Count how many R ⊆ ι × Fin M have R.image Prod.fst = S: exactly (2^M - 1)^{|S|}
    have hfiber_card :
        ((Finset.univ : Finset (Finset (ι × Fin M))).filter
          (fun R => R.image Prod.fst = S)).card = (2 ^ M - 1) ^ S.card := by
      let NonEmptyM : Finset (Finset (Fin M)) :=
        (Finset.univ : Finset (Finset (Fin M))).erase ∅
      have hcard_ne : NonEmptyM.card = 2 ^ M - 1 := by
        simp [NonEmptyM, Finset.card_erase_of_mem (Finset.mem_univ _), Fintype.card_finset,
          Fintype.card_fin]
      have hcard_pi : Fintype.card ({x : ι // x ∈ S} → {A : Finset (Fin M) // A ∈ NonEmptyM}) =
          (2 ^ M - 1) ^ S.card := by
        simp [Fintype.card_pi, Finset.prod_const, Fintype.card_coe, hcard_ne]
      rw [← hcard_pi, ← Finset.card_univ]
      refine Finset.card_bij
        (fun R hR (i : S) =>
          ⟨Finset.univ.filter (fun t : Fin M => (i.1, t) ∈ R), by
            have himg : R.image Prod.fst = S := (Finset.mem_filter.mp hR).2
            have hi : i.1 ∈ R.image Prod.fst := himg.symm ▸ i.2
            rcases Finset.mem_image.mp hi with ⟨⟨a, t⟩, hat, ha⟩
            dsimp at ha; subst ha
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            exact Finset.Nonempty.ne_empty ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat⟩⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro R₁ hR₁ R₂ hR₂ heq
        have h1 : R₁.image Prod.fst = S := (Finset.mem_filter.mp hR₁).2
        have h2 : R₂.image Prod.fst = S := (Finset.mem_filter.mp hR₂).2
        ext ⟨i, t⟩
        by_cases hi : i ∈ S
        · have hf := congrArg Subtype.val (congrFun heq ⟨i, hi⟩)
          have hmem := Finset.ext_iff.mp hf t
          simpa using hmem
        · constructor <;> intro h
          · exact absurd (h1 ▸ Finset.mem_image_of_mem Prod.fst h) hi
          · exact absurd (h2 ▸ Finset.mem_image_of_mem Prod.fst h) hi
      · intro f _
        let R : Finset (ι × Fin M) :=
          Finset.univ.filter (fun p => ∃ h : p.1 ∈ S, p.2 ∈ (f ⟨p.1, h⟩).1)
        have hR_img : R.image Prod.fst = S := by
          ext i
          simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨a, t⟩, ⟨ha, _⟩, rfl⟩; exact ha
          · intro hi
            have hne : (f ⟨i, hi⟩).1 ≠ ∅ := (Finset.mem_erase.mp (f ⟨i, hi⟩).2).1
            rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨t, ht⟩
            exact ⟨(i, t), ⟨hi, ht⟩, rfl⟩
        refine ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_img⟩, ?_⟩
        funext ⟨i, hi⟩
        apply Subtype.ext
        ext t
        simp [R, hi]
    rw [hfiber_card]
    unfold subsetProb
    simp only [Finset.prod_const, sub_sub_cancel]
    have h2M_pos : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by omega)
    have h2M_ne : ((2 ^ M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard : S.card + (Finset.univ \ S).card = Fintype.card ι := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      have := Finset.card_le_univ S; omega
    have hpow_half : ((1 : ℚ) / 2) ^ (Fintype.card ι * M) =
        ((1 : ℚ) / (2 ^ M : ℕ)) ^ S.card * ((1 : ℚ) / (2 ^ M : ℕ)) ^ (Finset.univ \ S).card := by
      rw [← pow_add, hcard, mul_comm (Fintype.card ι) M, pow_mul]
      congr 1
      rw [one_div_pow]; push_cast; rfl
    rw [hpow_half, ← mul_assoc]
    congr 1
    rw [Nat.cast_pow, ← mul_pow]
    congr 1
    rw [Nat.cast_sub h2M_pos]
    push_cast
    field_simp [h2M_ne]
  have hsum_fib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (ι × Fin M))))
    (t := (Finset.univ : Finset (Finset ι)))
    (g := fun R : Finset (ι × Fin M) => R.image Prod.fst)
    (f := fun R => subsetProb (fun _ : ι × Fin M => (1 : ℚ) / 2) R *
      ∏ j : Fin d, (maxCoord (fun p : ι × Fin M => ptsN p.1) R j : ℚ))
    (fun _ _ => Finset.mem_univ _)
  rw [← hsum_fib]
  exact Finset.sum_congr rfl fun S _ => hfiber S

end DecisionAndConstantProb

/-! ## Section 5: Master Resolution Theorem for Cabello (MFCS 2020), Section 2 -/

/-- Canonical order-preserving bijection `Fin U.card ≃ U` for any `U : Finset (Fin k)`. -/
def orderBijection {k : ℕ} (U : Finset (Fin k)) : Fin U.card ≃ U :=
  (U.orderIsoOfFin rfl).toEquiv

lemma orderBijection_mono {k : ℕ} (U : Finset (Fin k)) (i j : Fin U.card) :
    i < j ↔ (orderBijection U i).1 < (orderBijection U j).1 := by
  exact (U.orderIsoOfFin rfl).lt_iff_lt.symm

attribute [irreducible] orderBijection

/-- **Master Theorem (Cabello MFCS 2020, Section 2 Open Problem — `#W[1]`-Hardness and Decision Non-FPT):**
For every `k`-partite graph `G` with `N ≥ 2` vertices per color class, letting `B = N^(2k) + 1`
(or `B = 2^M` with `M = Nat.clog 2 (N^(2k) + 1)`):
1. For each color subset `U ⊆ Fin k` (`u = |U|`), the stochastic point instance `P_U ∪ {0}` in
   dimension `d = 2u ≤ 2k` has `≤ 1 + 2u + u(N - 1) + u² N² = O(k² N²)` **pairwise-distinct**
   integer points in `{0, …, N}^{2u}` with uniform non-origin probability `1 - 1 / B`.
2. Its exact scaled expectation `V_U = B^{|P_U|} · 𝔼[Vol(BB(R_U))]` is an integer in
   `[0, N^{2u} B^{|P_U|}]` whose residue `V_U % B` equals the clique polynomial `F(U)`.
3. Given ANY decision oracle `dec_U(τ) ↔ (τ ≤ 𝔼[Vol(BB(R_U))])`, binary search recovers `V_U`
   exactly in at most `Nat.clog 2 (N^{2u} B^{|P_U|} + 1)` threshold queries.
4. Exact Möbius inversion over the `2^k` subsets `U ⊆ Fin k` recovers the exact multicolored
   `k`-clique count `#MulticoloredCliques_k(G)` (and decides existence of a `k`-clique via `> 0`).
5. Under `B = 2^M` (`M = Nat.clog 2 (N^(2k) + 1)`), duplicating each non-origin point `M` times
   achieves the **exact same** expected bounding-box volume using **constant probability `π = 1/2`**. -/
theorem cabello_2020_section2_stochastic_bbox_w1_hard {k N : ℕ} (hN : 2 ≤ N)
    (G : KPartiteGraph k N)
    (B : ℕ) (hB : N ^ (2 * k) < B)
    (dec : ∀ U : Finset (Fin k), ℚ → Bool)
    (hdec : ∀ U : Finset (Fin k), ∀ τ : ℚ,
      dec U τ = true ↔
        τ ≤ expectedBBoxVol
              (withOriginPts (reductionPts G (fun i => (orderBijection U i).1)))
              (withOriginProb (fun _ => 1 - (1 : ℚ) / (B : ℚ)))) :
    -- (1) Pairwise distinctness & polynomial size bound in dimension 2|U| ≤ 2k
    (∀ U : Finset (Fin k),
      Function.Injective (withOriginPts (reductionPts G (fun i => (orderBijection U i).1))) ∧
      Fintype.card (ReductionIdx G (fun i => (orderBijection U i).1)) ≤
        2 * U.card + U.card * (N - 1) + U.card * U.card * N * N) ∧
    -- (2) Decision-oracle binary search recovers F(U) in O(|P_U| k log N) queries & Möbius recovers #Cliques
    (multicoloredCliqueCount G : ℤ) =
      ∑ U : Finset (Fin k),
        (-((N * (N - 1) / 2 : ℕ) : ℤ)) ^ (k - U.card) *
          ((binSearch (dec U)
              (B ^ Fintype.card (ReductionIdx G (fun i => (orderBijection U i).1)))
              (Nat.clog 2 (N ^ (2 * U.card) *
                B ^ Fintype.card (ReductionIdx G (fun i => (orderBijection U i).1)) + 1))
              0
              (N ^ (2 * U.card) *
                B ^ Fintype.card (ReductionIdx G (fun i => (orderBijection U i).1))) % B : ℕ) : ℤ) ∧
    -- (3) Query-count upper bound per color subset U
    (∀ U : Finset (Fin k),
      let m := Fintype.card (ReductionIdx G (fun i => (orderBijection U i).1))
      let M := N ^ (2 * U.card) * B ^ m
      binSearchQueries (dec U) (B ^ m) (Nat.clog 2 (M + 1)) 0 M ≤ Nat.clog 2 (M + 1)) ∧
    -- (4) Constant probability π = 1/2 equivalence when B = 2^M
    (∀ U : Finset (Fin k), ∀ M : ℕ,
      expectedBBoxVol
        (withOriginPts (fun p : ReductionIdx G (fun i => (orderBijection U i).1) × Fin M =>
          reductionPts G (fun i => (orderBijection U i).1) p.1))
        (withOriginProb (fun _ => (1 : ℚ) / 2)) =
      expectedBBoxVol
        (withOriginPts (reductionPts G (fun i => (orderBijection U i).1)))
        (withOriginProb (fun _ => 1 - (1 : ℚ) / (2 ^ M : ℕ)))) := by
  have hB1 : 1 ≤ B := by
    have : 1 ≤ N ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    exact ⟨reductionPts_withOrigin_injective hN G _, card_reductionIdx_le G _⟩
  · rw [mobius_inversion_cliques G]
    refine Finset.sum_congr rfl fun U _ => ?_
    congr 1
    have hUle : U.card ≤ k := by simpa using Finset.card_le_univ U
    have hBU : N ^ (2 * U.card) < B := by
      have hpow : N ^ (2 * U.card) ≤ N ^ (2 * k) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hbs := binary_search_recovers_exact hB1
      (reductionPts G (fun i => (orderBijection U i).1))
      (reductionPts_le_N G _) (dec U) (hdec U)
    rw [hbs.1,
      scaledIESum_toNat_mod_eq hBU (reductionPts G _) (reductionPts_le_N G _)
        (reductionPts_has_ceiling G _),
      uncovered_cells_eq_clique_poly (by omega) G U (orderBijection U) (orderBijection_mono U)]
    push_cast
    rfl
  · intro U
    exact binSearchQueries_le _ _ _ _ _
  · intro U M
    exact duplication_half_prob_eq _

#print axioms scaled_expectedBBoxVol_eq_int
#print axioms scaledIESum_toNat_mod_eq
#print axioms reductionPts_withOrigin_injective
#print axioms uncovered_cells_eq_clique_poly
#print axioms mobius_inversion_cliques
#print axioms binary_search_recovers_exact
#print axioms duplication_half_prob_eq
#print axioms cabello_2020_section2_stochastic_bbox_w1_hard

end CabelloStochasticBBox
