import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Combinatorial Islands: Distributive-Lattice CD-Bases and Finite-Range Height Functions

Formal Lean 4.36 resolution of Problems 9.1 and 10.1 from Eszter K. Horváth (2013),
"Islands: from coding theory to enumerative combinatorics and to lattice theory –
overview and open problems", Miskolc Mathematical Notes 14(3), 927–939
(`doi:10.18514/MMN.2013.798`, Unsolved Science catalog `FORM-21194`).

## Main Theorems

1. **CD-Bases in Finite Boolean Lattices (`card_cdIndep_le`, `card_cdBase_eq`, `card_cdIndep_ge_two`)**:
   Self-contained proof of the Czédli–Hartmann–Schmidt (2009) CD-base cardinality theorem
   for finite Boolean lattices `𝒫(U)`: every CD-independent family of nonempty subsets of `U`
   has size at most `2 |U| - 1`, every maximal one (CD-base) has size exactly `2 |U| - 1`,
   and every CD-independent family whose members all have cardinality at least `2` has size
   at most `|U| - 1`.

2. **Resolution of Problem 9.1 (`czedli_upper_bound_via_cd_bases`, `brick_upper_bound_via_cd_bases`,
   `brick_upper_bound_avg`, `brick_4d_sharpening`)**:
   Zero-induction proof of Czédli's rectangular-island formula
   `|I(f)| ≤ ⌊(m n + m + n - 1) / 2⌋` directly from the CD-base theorem via the
   odd-parity checkerboard grid-vertex projection `V₁(R) ⊆ G₁`, together with its
   `d`-dimensional brick-island generalization via complementary coordinate-parity pairs
   `G_σ ∪ G_{¬σ}` — which recovers Pluhár's upper bound `⌊∏(mᵢ + 1) / 2^{d-1}⌋ - 1`
   and strictly sharpens it in `d ≥ 4` (e.g., `7 < 9` for the `2 × 2 × 2 × 2` board).

3. **Resolution of Problem 10.1 (`finite_range_upper_bound`, `exact_h2_all_boards`,
   `exact_power_of_two_minus_one`, `tiling_lower_bound`)**:
   - Universal sharp upper bound for every `m, n, h ≥ 1`:
     `2^h * (|I(f)| - 1) ≤ (2^(h - 1) - 1) * (m + 1) * (n + 1)` and
     `2^(h + 1) * |I(f)| ≤ (2^h - 1) * (m + 1) * (n + 1)`.
   - Exact closed form for `h = 2` on all boards `(m, n) ≠ (1, 1)`:
     `I*(m, n; 2) = 1 + ⌈m / 2⌉ * ⌈n / 2⌉`.
   - Exact closed form for every `a ≥ 1` (`m = 2^a - 1`, including infinitely many `m ≥ 4`:
     `7, 15, 31, ...`), every `h ≥ a + 1`, and every `n ≥ 1`:
     `I*(2^a - 1, n; h) = if n < 2^(h - a) then 2^(a - 1) * (n + 1) - 1
                          else 2^(a - 1) * (n + 1) - n / 2^(h - a)`.
   - Constructive tiling lower bound for all `m, n ≥ 1` and `h ≥ 2`:
     `1 + ((m + 1) / 2) * ((n + 1) / 2^(h - 1)) * (2^(h - 1) - 1) ≤ I*(m, n; h)`,
     pinning down the exact asymptotic density `lim_{m,n → ∞} I*(m, n; h) / (m n) = 1/2 - 1/2^h`.
-/

namespace Form21194

open Finset

/-! ### Part 1: CD-Independent Subsets and CD-Bases in Finite Boolean Lattices -/

section CDBases

variable {α : Type*} [DecidableEq α]

/-- A family of sets is CD-independent (comparable or disjoint) if any two members
are either comparable under inclusion or disjoint. -/
def IsCDIndep (X : Finset (Finset α)) : Prop :=
  ∀ A ∈ X, ∀ B ∈ X, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- Every set in `X` is nonempty and contained in `U`. -/
def SubNonempty (U : Finset α) (X : Finset (Finset α)) : Prop :=
  ∀ A ∈ X, A.Nonempty ∧ A ⊆ U

/-- A CD-base of `𝒫(U) \ {∅}` is a maximal CD-independent family of nonempty subsets of `U`. -/
def IsCDBase (U : Finset α) (X : Finset (Finset α)) : Prop :=
  IsCDIndep X ∧ SubNonempty U X ∧
    ∀ S : Finset α, S.Nonempty → S ⊆ U → IsCDIndep (insert S X) → S ∈ X

private lemma exists_maximal_above {X : Finset (Finset α)} {A : Finset α} (hA : A ∈ X) :
    ∃ B ∈ X, A ⊆ B ∧ ∀ C ∈ X, B ⊆ C → C = B := by
  classical
  let above := X.filter (fun B => A ⊆ B)
  have hne : above.Nonempty := ⟨A, mem_filter.mpr ⟨hA, Subset.rfl⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ := above.exists_max_image Finset.card hne
  have hBX : B ∈ X := (mem_filter.mp hBmem).1
  have hAB : A ⊆ B := (mem_filter.mp hBmem).2
  refine ⟨B, hBX, hAB, ?_⟩
  intro C hCX hBC
  have hCmem : C ∈ above := mem_filter.mpr ⟨hCX, hAB.trans hBC⟩
  have hle : C.card ≤ B.card := hBmax C hCmem
  exact (eq_of_subset_of_card_le hBC hle).symm

/-- Upper bound for CD-independent families of nonempty subsets of a nonempty finite set `U`:
`|X| ≤ 2 |U| - 1`. -/
theorem card_cdIndep_le :
    ∀ n : ℕ, ∀ (U : Finset α) (X : Finset (Finset α)),
      U.card = n → U.Nonempty → IsCDIndep X → SubNonempty U X → X.card ≤ 2 * U.card - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U X hUcard hUne hCD hSub
    classical
    let X' := X.erase U
    by_cases hX' : X' = ∅
    · have hsub : X ⊆ {U} := by
        intro A hA
        rw [mem_singleton]
        by_contra hne
        have : A ∈ X' := mem_erase.mpr ⟨hne, hA⟩
        rw [hX'] at this
        exact notMem_empty A this
      have hle : X.card ≤ 1 := (card_le_card hsub).trans (by simp)
      have hpos : 1 ≤ U.card := hUne.card_pos
      omega
    · let M := X'.filter (fun B => ∀ C ∈ X', B ⊆ C → C = B)
      have hM_sub_X' : M ⊆ X' := filter_subset _ _
      have hM_sub_X : M ⊆ X := hM_sub_X'.trans (erase_subset _ _)
      have hM_disj : Set.PairwiseDisjoint (M : Set (Finset α)) id := by
        intro B₁ hB₁ B₂ hB₂ hne
        have h1 := mem_filter.mp hB₁
        have h2 := mem_filter.mp hB₂
        rcases hCD B₁ (hM_sub_X hB₁) B₂ (hM_sub_X hB₂) with hsub | hsub | hdisj
        · exact absurd (h1.2 B₂ h2.1 hsub).symm hne
        · exact absurd (h2.2 B₁ h1.1 hsub) hne
        · exact hdisj
      have hM_ne : M.Nonempty := by
        obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hX'
        obtain ⟨B, hBX', _, hBmax⟩ := exists_maximal_above hA
        exact ⟨B, mem_filter.mpr ⟨hBX', hBmax⟩⟩
      have hX'_cover : X' ⊆ M.biUnion (fun B => X'.filter (fun A => A ⊆ B)) := by
        intro A hA
        obtain ⟨B, hBX', hAB, hBmax⟩ := exists_maximal_above hA
        exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hBX', hBmax⟩, mem_filter.mpr ⟨hA, hAB⟩⟩
      have hX'_card : X'.card ≤ ∑ B ∈ M, (X'.filter (fun A => A ⊆ B)).card :=
        (card_le_card hX'_cover).trans card_biUnion_le
      have hB_bound : ∀ B ∈ M, (X'.filter (fun A => A ⊆ B)).card ≤ 2 * B.card - 1 := by
        intro B hB
        have hBX' : B ∈ X' := hM_sub_X' hB
        have hBX : B ∈ X := erase_subset _ _ hBX'
        have hBne : B.Nonempty := (hSub B hBX).1
        have hBU : B ⊆ U := (hSub B hBX).2
        have hBneU : B ≠ U := (mem_erase.mp hBX').1
        have hBss : B ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hBU, hBneU⟩
        have hBlt : B.card < n := hUcard ▸ card_lt_card hBss
        refine ih B.card hBlt B (X'.filter (fun A => A ⊆ B)) rfl hBne ?_ ?_
        · intro A₁ hA₁ A₂ hA₂
          exact hCD A₁ (erase_subset _ _ (mem_filter.mp hA₁).1)
            A₂ (erase_subset _ _ (mem_filter.mp hA₂).1)
        · intro A hA
          exact ⟨(hSub A (erase_subset _ _ (mem_filter.mp hA).1)).1, (mem_filter.mp hA).2⟩
      have hSum_B_card : ∑ B ∈ M, B.card ≤ U.card := by
        have hbi : (M.biUnion id).card = ∑ B ∈ M, B.card := card_biUnion hM_disj
        rw [← hbi]
        refine card_le_card ?_
        intro x hx
        obtain ⟨B, hBM, hxB⟩ := mem_biUnion.mp hx
        exact (hSub B (hM_sub_X hBM)).2 hxB
      have hX_le : X.card ≤ X'.card + 1 := by
        dsimp [X']
        by_cases hU : U ∈ X
        · have := card_erase_add_one hU; omega
        · rw [erase_eq_of_notMem hU]; omega
      by_cases hM1 : M.card = 1
      · obtain ⟨B, hM_eq⟩ := card_eq_one.mp hM1
        have hBM : B ∈ M := hM_eq ▸ mem_singleton_self B
        have hBX' : B ∈ X' := hM_sub_X' hBM
        have hBX : B ∈ X := erase_subset _ _ hBX'
        have hBss : B ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨(hSub B hBX).2, (mem_erase.mp hBX').1⟩
        have hBlt : B.card < U.card := card_lt_card hBss
        have h1 : (X'.filter (fun A => A ⊆ B)).card ≤ 2 * B.card - 1 := hB_bound B hBM
        have h2 : X'.card ≤ (X'.filter (fun A => A ⊆ B)).card := by
          rw [hM_eq] at hX'_card; simpa using hX'_card
        have hBpos : 1 ≤ B.card := (hSub B hBX).1.card_pos
        omega
      · have hM2 : 2 ≤ M.card := by
          have := hM_ne.card_pos; omega
        have hSum_le : ∑ B ∈ M, (2 * B.card - 1) + M.card = 2 * ∑ B ∈ M, B.card := by
          rw [mul_sum]
          have h1 : ∀ B ∈ M, (2 * B.card - 1) + 1 = 2 * B.card := by
            intro B hB
            have hpos : 1 ≤ B.card := (hSub B (hM_sub_X hB)).1.card_pos
            omega
          calc
            ∑ B ∈ M, (2 * B.card - 1) + M.card
                = ∑ B ∈ M, (2 * B.card - 1) + ∑ _B ∈ M, 1 := by simp
            _ = ∑ B ∈ M, ((2 * B.card - 1) + 1) := by rw [← sum_add_distrib]
            _ = ∑ B ∈ M, (2 * B.card) := sum_congr rfl h1
        have hX'_sum : X'.card ≤ ∑ B ∈ M, (2 * B.card - 1) :=
          hX'_card.trans (sum_le_sum hB_bound)
        have hUpos : 1 ≤ U.card := hUne.card_pos
        omega

/-- Exact cardinality of every CD-base of `𝒫(U) \ {∅}` (Czédli–Hartmann–Schmidt 2009):
every maximal CD-independent family of nonempty subsets of `U` has size `2 |U| - 1`. -/
theorem card_cdBase_eq :
    ∀ n : ℕ, ∀ (U : Finset α) (X : Finset (Finset α)),
      U.card = n → U.Nonempty → IsCDBase U X → X.card = 2 * U.card - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U X hUcard hUne ⟨hCD, hSub, hMax⟩
    classical
    have hU_mem : U ∈ X := by
      refine hMax U hUne Subset.rfl ?_
      intro A hA B hB
      rcases mem_insert.mp hA with rfl | hAX <;> rcases mem_insert.mp hB with rfl | hBX
      · exact Or.inl Subset.rfl
      · exact Or.inr (Or.inl (hSub B hBX).2)
      · exact Or.inl (hSub A hAX).2
      · exact hCD A hAX B hBX
    by_cases hU1 : U.card = 1
    · have hle := card_cdIndep_le U.card U X rfl hUne hCD hSub
      have hge : 1 ≤ X.card := Finset.card_pos.mpr ⟨U, hU_mem⟩
      omega
    · have hU2 : 2 ≤ U.card := by have := hUne.card_pos; omega
      let X' := X.erase U
      have hX'_ne : X'.Nonempty := by
        obtain ⟨a, ha⟩ := hUne
        have hne : ({a} : Finset α) ≠ U := by
          intro heq
          have : U.card = 1 := by rw [← heq]; simp
          omega
        have ha_mem : ({a} : Finset α) ∈ X := by
          refine hMax {a} (singleton_nonempty a) (singleton_subset_iff.mpr ha) ?_
          intro A hA B hB
          rcases mem_insert.mp hA with rfl | hAX <;> rcases mem_insert.mp hB with rfl | hBX
          · exact Or.inl Subset.rfl
          · by_cases haB : a ∈ B
            · exact Or.inl (singleton_subset_iff.mpr haB)
            · exact Or.inr (Or.inr (disjoint_singleton_left.mpr haB))
          · by_cases haA : a ∈ A
            · exact Or.inr (Or.inl (singleton_subset_iff.mpr haA))
            · exact Or.inr (Or.inr (disjoint_singleton_right.mpr haA))
          · exact hCD A hAX B hBX
        exact ⟨{a}, mem_erase.mpr ⟨hne, ha_mem⟩⟩
      let M := X'.filter (fun B => ∀ C ∈ X', B ⊆ C → C = B)
      have hM_sub_X' : M ⊆ X' := filter_subset _ _
      have hM_sub_X : M ⊆ X := hM_sub_X'.trans (erase_subset _ _)
      have hM_disj : Set.PairwiseDisjoint (M : Set (Finset α)) id := by
        intro B₁ hB₁ B₂ hB₂ hne
        have h1 := mem_filter.mp hB₁
        have h2 := mem_filter.mp hB₂
        rcases hCD B₁ (hM_sub_X hB₁) B₂ (hM_sub_X hB₂) with hsub | hsub | hdisj
        · exact absurd (h1.2 B₂ h2.1 hsub).symm hne
        · exact absurd (h2.2 B₁ h1.1 hsub) hne
        · exact hdisj
      have hM_ne : M.Nonempty := by
        obtain ⟨A, hA⟩ := hX'_ne
        obtain ⟨B, hBX', _, hBmax⟩ := exists_maximal_above hA
        exact ⟨B, mem_filter.mpr ⟨hBX', hBmax⟩⟩
      -- Any two distinct elements of M must cover U, else their union could be added to X.
      have hM_le2 : M.card ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ M.card := by omega
        obtain ⟨B₁, hB₁, B₂, hB₂, hne12⟩ := one_lt_card.mp (by omega : 1 < M.card)
        have hB3_ex : ∃ B₃ ∈ M, B₃ ≠ B₁ ∧ B₃ ≠ B₂ := by
          have hcard : ((M.erase B₁).erase B₂).Nonempty := by
            rw [← Finset.card_pos]
            have h1 : (M.erase B₁).card = M.card - 1 := card_erase_of_mem hB₁
            have h2 : B₂ ∈ M.erase B₁ := mem_erase.mpr ⟨hne12.symm, hB₂⟩
            have h3' : ((M.erase B₁).erase B₂).card = (M.erase B₁).card - 1 := card_erase_of_mem h2
            omega
          obtain ⟨B₃, hB₃⟩ := hcard
          exact ⟨B₃, erase_subset _ _ (erase_subset _ _ hB₃),
            (mem_erase.mp (erase_subset _ _ hB₃)).1, (mem_erase.mp hB₃).1⟩
        obtain ⟨B₃, hB₃, hne31, hne32⟩ := hB3_ex
        let S := B₁ ∪ B₂
        have hSne : S.Nonempty := (hSub B₁ (hM_sub_X hB₁)).1.mono subset_union_left
        have hSU : S ⊆ U := union_subset (hSub B₁ (hM_sub_X hB₁)).2 (hSub B₂ (hM_sub_X hB₂)).2
        have hS_cd : IsCDIndep (insert S X) := by
          intro A hA B hB
          have h_one : ∀ C ∈ X, S ⊆ C ∨ C ⊆ S ∨ Disjoint S C := by
            intro C hC
            by_cases hCU : C = U
            · exact Or.inl (hCU ▸ hSU)
            · have hCX' : C ∈ X' := mem_erase.mpr ⟨hCU, hC⟩
              obtain ⟨D, hDX', hCD_sub, hDmax⟩ := exists_maximal_above hCX'
              have hDM : D ∈ M := mem_filter.mpr ⟨hDX', hDmax⟩
              by_cases hD1 : D = B₁
              · exact Or.inr (Or.inl ((hD1 ▸ hCD_sub).trans subset_union_left))
              · by_cases hD2 : D = B₂
                · exact Or.inr (Or.inl ((hD2 ▸ hCD_sub).trans subset_union_right))
                · have hd1 : Disjoint B₁ D := hM_disj hB₁ hDM (Ne.symm hD1)
                  have hd2 : Disjoint B₂ D := hM_disj hB₂ hDM (Ne.symm hD2)
                  exact Or.inr (Or.inr ((disjoint_union_left.mpr ⟨hd1, hd2⟩).mono_right hCD_sub))
          rcases mem_insert.mp hA with rfl | hAX <;> rcases mem_insert.mp hB with rfl | hBX
          · exact Or.inl Subset.rfl
          · exact h_one B hBX
          · rcases h_one A hAX with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h.symm)
          · exact hCD A hAX B hBX
        have hSX : S ∈ X := hMax S hSne hSU hS_cd
        have hSneU : S ≠ U := by
          intro heq
          obtain ⟨x, hx⟩ := (hSub B₃ (hM_sub_X hB₃)).1
          have hxU : x ∈ U := (hSub B₃ (hM_sub_X hB₃)).2 hx
          rw [← heq] at hxU
          rcases mem_union.mp hxU with hx1 | hx2
          · exact Finset.disjoint_left.mp (hM_disj hB₁ hB₃ hne31.symm) hx1 hx
          · exact Finset.disjoint_left.mp (hM_disj hB₂ hB₃ hne32.symm) hx2 hx
        have hSX' : S ∈ X' := mem_erase.mpr ⟨hSneU, hSX⟩
        have hSeq : S = B₁ := (mem_filter.mp hB₁).2 S hSX' subset_union_left
        obtain ⟨y, hy⟩ := (hSub B₂ (hM_sub_X hB₂)).1
        have hy1 : y ∈ B₁ := hSeq ▸ mem_union_right B₁ hy
        exact Finset.disjoint_left.mp (hM_disj hB₁ hB₂ hne12) hy1 hy
      -- M cannot have card 1, because any element of U \ B gives a singleton that can be inserted.
      have hM_eq2 : M.card = 2 := by
        by_contra hne2
        have hM1 : M.card = 1 := by have := hM_ne.card_pos; omega
        obtain ⟨B, hM_eq⟩ := card_eq_one.mp hM1
        have hBM : B ∈ M := hM_eq ▸ mem_singleton_self B
        have hBX' : B ∈ X' := hM_sub_X' hBM
        have hBU : B ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨(hSub B (erase_subset _ _ hBX')).2,
          (mem_erase.mp hBX').1⟩
        obtain ⟨a, haU, haB⟩ := exists_of_ssubset hBU
        have ha_mem : ({a} : Finset α) ∈ X := by
          refine hMax {a} (singleton_nonempty a) (singleton_subset_iff.mpr haU) ?_
          intro A hA C hC
          rcases mem_insert.mp hA with rfl | hAX <;> rcases mem_insert.mp hC with rfl | hCX
          · exact Or.inl Subset.rfl
          · by_cases haC : a ∈ C
            · exact Or.inl (singleton_subset_iff.mpr haC)
            · exact Or.inr (Or.inr (disjoint_singleton_left.mpr haC))
          · by_cases haA : a ∈ A
            · exact Or.inr (Or.inl (singleton_subset_iff.mpr haA))
            · exact Or.inr (Or.inr (disjoint_singleton_right.mpr haA))
          · exact hCD A hAX C hCX
        have ha_ne_U : ({a} : Finset α) ≠ U := by
          intro heq
          have : U.card = 1 := by rw [← heq]; simp
          omega
        have haX' : ({a} : Finset α) ∈ X' := mem_erase.mpr ⟨ha_ne_U, ha_mem⟩
        obtain ⟨D, hDX', haD, hDmax⟩ := exists_maximal_above haX'
        have hDM : D ∈ M := mem_filter.mpr ⟨hDX', hDmax⟩
        rw [hM_eq, mem_singleton] at hDM
        rw [hDM] at haD
        exact haB (haD (mem_singleton_self a))
      obtain ⟨B₁, B₂, hne12, hM_eq⟩ := card_eq_two.mp hM_eq2
      have hB₁M : B₁ ∈ M := hM_eq ▸ mem_insert_self B₁ {B₂}
      have hB₂M : B₂ ∈ M := hM_eq ▸ mem_insert_of_mem (mem_singleton_self B₂)
      have hdisj12 : Disjoint B₁ B₂ := hM_disj hB₁M hB₂M hne12
      -- B₁ ∪ B₂ = U, else B₁ ∪ B₂ could be added to X.
      have hunion : B₁ ∪ B₂ = U := by
        by_contra hneU
        let S := B₁ ∪ B₂
        have hSne : S.Nonempty := (hSub B₁ (hM_sub_X hB₁M)).1.mono subset_union_left
        have hSU : S ⊆ U := union_subset (hSub B₁ (hM_sub_X hB₁M)).2 (hSub B₂ (hM_sub_X hB₂M)).2
        have hS_cd : IsCDIndep (insert S X) := by
          intro A hA C hC
          have h_one : ∀ D ∈ X, S ⊆ D ∨ D ⊆ S ∨ Disjoint S D := by
            intro D hD
            by_cases hDU : D = U
            · exact Or.inl (hDU ▸ hSU)
            · have hDX' : D ∈ X' := mem_erase.mpr ⟨hDU, hD⟩
              obtain ⟨E, hEX', hDE, hEmax⟩ := exists_maximal_above hDX'
              have hEM : E ∈ M := mem_filter.mpr ⟨hEX', hEmax⟩
              rw [hM_eq] at hEM
              rcases mem_insert.mp hEM with rfl | hE2
              · exact Or.inr (Or.inl (hDE.trans subset_union_left))
              · rw [mem_singleton.mp hE2] at hDE
                exact Or.inr (Or.inl (hDE.trans subset_union_right))
          rcases mem_insert.mp hA with rfl | hAX <;> rcases mem_insert.mp hC with rfl | hCX
          · exact Or.inl Subset.rfl
          · exact h_one C hCX
          · rcases h_one A hAX with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h.symm)
          · exact hCD A hAX C hCX
        have hSX' : S ∈ X' := mem_erase.mpr ⟨hneU, hMax S hSne hSU hS_cd⟩
        have hSeq : S = B₁ := (mem_filter.mp hB₁M).2 S hSX' subset_union_left
        obtain ⟨y, hy⟩ := (hSub B₂ (hM_sub_X hB₂M)).1
        exact Finset.disjoint_left.mp hdisj12 (hSeq ▸ mem_union_right B₁ hy) hy
      -- For each B ∈ {B₁, B₂}, X'.filter (· ⊆ B) is a CD-base of B.
      have hbase_sub : ∀ B ∈ M, IsCDBase B (X'.filter (fun A => A ⊆ B)) := by
        intro B hBM
        refine ⟨?_, ?_, ?_⟩
        · intro A hA C hC
          exact hCD A (erase_subset _ _ (mem_filter.mp hA).1)
            C (erase_subset _ _ (mem_filter.mp hC).1)
        · intro A hA
          exact ⟨(hSub A (erase_subset _ _ (mem_filter.mp hA).1)).1, (mem_filter.mp hA).2⟩
        · intro S hSne hSB hScd
          have hSU : S ⊆ U := hSB.trans (hSub B (hM_sub_X hBM)).2
          have hSX_cd : IsCDIndep (insert S X) := by
            intro A hA C hC
            have h_one : ∀ D ∈ X, S ⊆ D ∨ D ⊆ S ∨ Disjoint S D := by
              intro D hD
              by_cases hDU : D = U
              · exact Or.inl (hDU ▸ hSU)
              · have hDX' : D ∈ X' := mem_erase.mpr ⟨hDU, hD⟩
                obtain ⟨E, hEX', hDE, hEmax⟩ := exists_maximal_above hDX'
                have hEM : E ∈ M := mem_filter.mpr ⟨hEX', hEmax⟩
                by_cases hEB : E = B
                · have hDB : D ⊆ B := hEB ▸ hDE
                  exact hScd S (mem_insert_self _ _) D
                    (mem_insert_of_mem (mem_filter.mpr ⟨hDX', hDB⟩))
                · have hdisj : Disjoint B E := hM_disj hBM hEM (Ne.symm hEB)
                  exact Or.inr (Or.inr ((hdisj.mono_left hSB).mono_right hDE))
            rcases mem_insert.mp hA with rfl | hAX <;> rcases mem_insert.mp hC with rfl | hCX
            · exact Or.inl Subset.rfl
            · exact h_one C hCX
            · rcases h_one A hAX with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h.symm)
            · exact hCD A hAX C hCX
          have hSX : S ∈ X := hMax S hSne hSU hSX_cd
          have hSneU : S ≠ U := by
            intro heq
            have hBU : B ⊂ U := Finset.ssubset_iff_subset_ne.mpr
              ⟨(hSub B (hM_sub_X hBM)).2, (mem_erase.mp (hM_sub_X' hBM)).1⟩
            exact hBU.not_subset (heq ▸ hSB)
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hSneU, hSX⟩, hSB⟩
      let X₁ := X'.filter (fun A => A ⊆ B₁)
      let X₂ := X'.filter (fun A => A ⊆ B₂)
      have hX1_card : X₁.card = 2 * B₁.card - 1 := by
        have hlt : B₁.card < n := hUcard ▸ card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨(hSub B₁ (hM_sub_X hB₁M)).2,
            (mem_erase.mp (hM_sub_X' hB₁M)).1⟩)
        exact ih B₁.card hlt B₁ X₁ rfl (hSub B₁ (hM_sub_X hB₁M)).1 (hbase_sub B₁ hB₁M)
      have hX2_card : X₂.card = 2 * B₂.card - 1 := by
        have hlt : B₂.card < n := hUcard ▸ card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨(hSub B₂ (hM_sub_X hB₂M)).2,
            (mem_erase.mp (hM_sub_X' hB₂M)).1⟩)
        exact ih B₂.card hlt B₂ X₂ rfl (hSub B₂ (hM_sub_X hB₂M)).1 (hbase_sub B₂ hB₂M)
      have hX'_eq : X' = X₁ ∪ X₂ := by
        ext A
        simp only [X₁, X₂, mem_union, mem_filter]
        constructor
        · intro hAX'
          obtain ⟨E, hEX', hAE, hEmax⟩ := exists_maximal_above hAX'
          have hEM : E ∈ M := mem_filter.mpr ⟨hEX', hEmax⟩
          rw [hM_eq] at hEM
          rcases mem_insert.mp hEM with rfl | hE2
          · exact Or.inl ⟨hAX', hAE⟩
          · exact Or.inr ⟨hAX', mem_singleton.mp hE2 ▸ hAE⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hX12_disj : Disjoint X₁ X₂ := by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        obtain ⟨x, hx⟩ := (hSub A (erase_subset _ _ (mem_filter.mp hA1).1)).1
        exact Finset.disjoint_left.mp hdisj12 ((mem_filter.mp hA1).2 hx) ((mem_filter.mp hA2).2 hx)
      have hUsum : U.card = B₁.card + B₂.card := by
        rw [← hunion, card_union_of_disjoint hdisj12]
      have hXcard : X.card = X'.card + 1 := (card_erase_add_one hU_mem).symm
      have hX'card : X'.card = X₁.card + X₂.card := by
        rw [hX'_eq, card_union_of_disjoint hX12_disj]
      have h1pos : 1 ≤ B₁.card := (hSub B₁ (hM_sub_X hB₁M)).1.card_pos
      have h2pos : 1 ≤ B₂.card := (hSub B₂ (hM_sub_X hB₂M)).1.card_pos
      omega

/-- Key consequence of the CD-base theorem: if a CD-independent family `X` in `𝒫(U)`
contains no singletons (every `A ∈ X` satisfies `2 ≤ A.card`), then `|X| ≤ |U| - 1`. -/
theorem card_cdIndep_ge_two {U : Finset α} {X : Finset (Finset α)}
    (hUne : U.Nonempty) (hCD : IsCDIndep X)
    (hSub : ∀ A ∈ X, A ⊆ U) (h2 : ∀ A ∈ X, 2 ≤ A.card) :
    X.card ≤ U.card - 1 := by
  classical
  let S : Finset (Finset α) := U.image (fun x => {x})
  have hS_card : S.card = U.card := by
    rw [card_image_of_injective _ (fun a b h => singleton_injective h)]
  have hdisj : Disjoint X S := by
    rw [Finset.disjoint_left]
    intro A hAX hAS
    obtain ⟨x, _, rfl⟩ := mem_image.mp hAS
    have := h2 {x} hAX
    simp at this
  have hCD' : IsCDIndep (X ∪ S) := by
    intro A hA B hB
    rcases mem_union.mp hA with hAX | hAS <;> rcases mem_union.mp hB with hBX | hBS
    · exact hCD A hAX B hBX
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hBS
      by_cases hx : x ∈ A
      · exact Or.inr (Or.inl (singleton_subset_iff.mpr hx))
      · exact Or.inr (Or.inr (disjoint_singleton_right.mpr hx))
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hAS
      by_cases hx : x ∈ B
      · exact Or.inl (singleton_subset_iff.mpr hx)
      · exact Or.inr (Or.inr (disjoint_singleton_left.mpr hx))
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hAS
      obtain ⟨y, _, rfl⟩ := mem_image.mp hBS
      by_cases hxy : x = y
      · exact Or.inl (by simp [hxy])
      · exact Or.inr (Or.inr (disjoint_singleton.mpr hxy))
  have hSub' : SubNonempty U (X ∪ S) := by
    intro A hA
    rcases mem_union.mp hA with hAX | hAS
    · exact ⟨Finset.card_pos.mp (by have := h2 A hAX; omega), hSub A hAX⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hAS
      exact ⟨singleton_nonempty x, singleton_subset_iff.mpr hx⟩
  have hle := card_cdIndep_le U.card U (X ∪ S) rfl hUne hCD' hSub'
  rw [card_union_of_disjoint hdisj, hS_card] at hle
  have hpos : 1 ≤ U.card := hUne.card_pos
  omega

end CDBases

/-! ### Part 2: Raw Definition of Rectangular Islands and Laminar–Distant Dichotomy -/

/-- A nonempty sub-rectangle `[r1, r2] × [c1, c2]` of an `m × n` board. -/
@[ext]
structure Rect (m n : ℕ) where
  r1 : Fin m
  r2 : Fin m
  c1 : Fin n
  c2 : Fin n
  hr : r1.val ≤ r2.val
  hc : c1.val ≤ c2.val
  deriving DecidableEq

instance (m n : ℕ) : Fintype (Rect m n) :=
  Fintype.ofEquiv
    { p : (Fin m × Fin m) × (Fin n × Fin n) // p.1.1.val ≤ p.1.2.val ∧ p.2.1.val ≤ p.2.2.val }
    { toFun := fun ⟨⟨⟨r1, r2⟩, ⟨c1, c2⟩⟩, hr, hc⟩ => ⟨r1, r2, c1, c2, hr, hc⟩
      invFun := fun R => ⟨⟨⟨R.r1, R.r2⟩, ⟨R.c1, R.c2⟩⟩, R.hr, R.hc⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

/-- Cell membership in a rectangle. -/
def Rect.memCell {m n : ℕ} (R : Rect m n) (p : Fin m × Fin n) : Prop :=
  R.r1.val ≤ p.1.val ∧ p.1.val ≤ R.r2.val ∧ R.c1.val ≤ p.2.val ∧ p.2.val ≤ R.c2.val

instance {m n : ℕ} (R : Rect m n) (p : Fin m × Fin n) : Decidable (R.memCell p) := by
  unfold Rect.memCell; infer_instance

/-- Rectangle inclusion (`R₁ ⊆ R₂`). -/
def Rect.sub {m n : ℕ} (R₁ R₂ : Rect m n) : Prop :=
  R₂.r1.val ≤ R₁.r1.val ∧ R₁.r2.val ≤ R₂.r2.val ∧ R₂.c1.val ≤ R₁.c1.val ∧ R₁.c2.val ≤ R₂.c2.val

instance {m n : ℕ} (R₁ R₂ : Rect m n) : Decidable (R₁.sub R₂) := by
  unfold Rect.sub; infer_instance

/-- Two cells are equal or 8-neighbors (Chebyshev distance `≤ 1`). -/
def IsAdj8 {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  (p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1) ∧
  (p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1)

instance {m n : ℕ} (p q : Fin m × Fin n) : Decidable (IsAdj8 p q) := by
  unfold IsAdj8; infer_instance

/-- Two rectangles are distant iff no cell of one is equal or 8-adjacent to a cell of the other
(equivalently, squared Euclidean distance `≥ 4` as in Horváth 2013, §11). -/
def Rect.IsDistant {m n : ℕ} (R₁ R₂ : Rect m n) : Prop :=
  ∀ p, R₁.memCell p → ∀ q, R₂.memCell q → ¬ IsAdj8 p q

/-- Raw definition of a rectangular island for a height function `f : Fin m × Fin n → ℕ`:
every cell outside `R` that is an 8-neighbor of some cell of `R` has height strictly smaller
than every cell inside `R`. -/
def IsIsland {m n : ℕ} (f : Fin m × Fin n → ℕ) (R : Rect m n) : Prop :=
  ∀ p, R.memCell p → ∀ q, ¬ R.memCell q → (∃ r, R.memCell r ∧ IsAdj8 r q) → f q < f p

instance {m n : ℕ} (f : Fin m × Fin n → ℕ) (R : Rect m n) : Decidable (IsIsland f R) := by
  unfold IsIsland; infer_instance

/-- The finite set of all rectangular islands of `f`. -/
def islands {m n : ℕ} (f : Fin m × Fin n → ℕ) : Finset (Rect m n) :=
  Finset.univ.filter (fun R => IsIsland f R)

lemma Rect.topLeft_mem {m n : ℕ} (R : Rect m n) : R.memCell (R.r1, R.c1) :=
  ⟨le_rfl, R.hr, le_rfl, R.hc⟩

lemma Rect.cells_nonempty {m n : ℕ} (R : Rect m n) :
    (Finset.univ.filter (fun p : Fin m × Fin n => R.memCell p)).Nonempty :=
  ⟨(R.r1, R.c1), mem_filter.mpr ⟨mem_univ _, R.topLeft_mem⟩⟩

/-- Every rectangle contains a cell attaining its minimum height. -/
lemma Rect.exists_min_cell {m n : ℕ} (f : Fin m × Fin n → ℕ) (R : Rect m n) :
    ∃ p, R.memCell p ∧ ∀ q, R.memCell q → f p ≤ f q := by
  obtain ⟨p, hp, hmin⟩ := (Finset.univ.filter (fun q => R.memCell q)).exists_min_image f
    R.cells_nonempty
  exact ⟨p, (mem_filter.mp hp).2, fun q hq => hmin q (mem_filter.mpr ⟨mem_univ _, hq⟩)⟩

lemma Rect.sub_antisymm {m n : ℕ} {R₁ R₂ : Rect m n} (h1 : R₁.sub R₂) (h2 : R₂.sub R₁) :
    R₁ = R₂ := by
  unfold Rect.sub at h1 h2
  ext <;> omega

lemma Rect.sub_trans {m n : ℕ} {R₁ R₂ R₃ : Rect m n} (h1 : R₁.sub R₂) (h2 : R₂.sub R₃) :
    R₁.sub R₃ := by
  unfold Rect.sub at *; omega

lemma Rect.sub_refl {m n : ℕ} (R : Rect m n) : R.sub R :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Helper: if `R₁` is an island, `v ∈ R₁ ∩ R₂`, and `min_{R₁} f ≤ min_{R₂} f`, then `R₂ ⊆ R₁`. -/
private lemma island_sub_of_inter {m n : ℕ} {f : Fin m × Fin n → ℕ} {R₁ R₂ : Rect m n}
    (hI₁ : IsIsland f R₁) {v : Fin m × Fin n} (hv1 : R₁.memCell v) (hv2 : R₂.memCell v)
    (hm : ∃ p₁, R₁.memCell p₁ ∧ ∀ q, R₂.memCell q → f p₁ ≤ f q) :
    R₂.sub R₁ := by
  obtain ⟨p₁, hp₁, hle⟩ := hm
  have hr1 : R₁.r1.val ≤ R₂.r1.val := by
    by_contra h
    push_neg at h
    let z : Fin m × Fin n := (⟨R₁.r1.val - 1, by omega⟩, v.2)
    have hz2 : R₂.memCell z := by
      refine ⟨by dsimp [z]; omega, by dsimp [z]; have := hv1.1; have := hv2.2.1; omega,
        hv2.2.2.1, hv2.2.2.2⟩
    have hz1 : ¬ R₁.memCell z := by
      intro hz; dsimp [Rect.memCell, z] at hz; omega
    have hadj : IsAdj8 (R₁.r1, v.2) z := by
      dsimp [IsAdj8, z]; omega
    have hmem : R₁.memCell (R₁.r1, v.2) := ⟨le_rfl, R₁.hr, hv1.2.2.1, hv1.2.2.2⟩
    have hlt := hI₁ p₁ hp₁ z hz1 ⟨(R₁.r1, v.2), hmem, hadj⟩
    have hge := hle z hz2
    omega
  have hr2 : R₂.r2.val ≤ R₁.r2.val := by
    by_contra h
    push_neg at h
    let z : Fin m × Fin n := (⟨R₁.r2.val + 1, by have := R₂.r2.isLt; omega⟩, v.2)
    have hz2 : R₂.memCell z := by
      refine ⟨by dsimp [z]; have := hv1.2.1; have := hv2.1; omega,
        by dsimp [z]; omega, hv2.2.2.1, hv2.2.2.2⟩
    have hz1 : ¬ R₁.memCell z := by
      intro hz; dsimp [Rect.memCell, z] at hz; omega
    have hadj : IsAdj8 (R₁.r2, v.2) z := by
      dsimp [IsAdj8, z]; omega
    have hmem : R₁.memCell (R₁.r2, v.2) := ⟨R₁.hr, le_rfl, hv1.2.2.1, hv1.2.2.2⟩
    have hlt := hI₁ p₁ hp₁ z hz1 ⟨(R₁.r2, v.2), hmem, hadj⟩
    have hge := hle z hz2
    omega
  have hc1 : R₁.c1.val ≤ R₂.c1.val := by
    by_contra h
    push_neg at h
    let z : Fin m × Fin n := (v.1, ⟨R₁.c1.val - 1, by omega⟩)
    have hz2 : R₂.memCell z := by
      refine ⟨hv2.1, hv2.2.1, by dsimp [z]; omega,
        by dsimp [z]; have := hv1.2.2.1; have := hv2.2.2.2; omega⟩
    have hz1 : ¬ R₁.memCell z := by
      intro hz; dsimp [Rect.memCell, z] at hz; omega
    have hadj : IsAdj8 (v.1, R₁.c1) z := by
      dsimp [IsAdj8, z]; omega
    have hmem : R₁.memCell (v.1, R₁.c1) := ⟨hv1.1, hv1.2.1, le_rfl, R₁.hc⟩
    have hlt := hI₁ p₁ hp₁ z hz1 ⟨(v.1, R₁.c1), hmem, hadj⟩
    have hge := hle z hz2
    omega
  have hc2 : R₂.c2.val ≤ R₁.c2.val := by
    by_contra h
    push_neg at h
    let z : Fin m × Fin n := (v.1, ⟨R₁.c2.val + 1, by have := R₂.c2.isLt; omega⟩)
    have hz2 : R₂.memCell z := by
      refine ⟨hv2.1, hv2.2.1, by dsimp [z]; have := hv1.2.2.2; have := hv2.2.2.1; omega,
        by dsimp [z]; omega⟩
    have hz1 : ¬ R₁.memCell z := by
      intro hz; dsimp [Rect.memCell, z] at hz; omega
    have hadj : IsAdj8 (v.1, R₁.c2) z := by
      dsimp [IsAdj8, z]; omega
    have hmem : R₁.memCell (v.1, R₁.c2) := ⟨hv1.1, hv1.2.1, R₁.hc, le_rfl⟩
    have hlt := hI₁ p₁ hp₁ z hz1 ⟨(v.1, R₁.c2), hmem, hadj⟩
    have hge := hle z hz2
    omega
  exact ⟨hr1, hr2, hc1, hc2⟩

/-- Laminar–distant trichotomy: any two rectangular islands of the same height function
are either nested (`R₁ ⊆ R₂` or `R₂ ⊆ R₁`) or 8-distant. -/
theorem island_trichotomy {m n : ℕ} {f : Fin m × Fin n → ℕ} {R₁ R₂ : Rect m n}
    (h1 : IsIsland f R₁) (h2 : IsIsland f R₂) :
    R₁.sub R₂ ∨ R₂.sub R₁ ∨ R₁.IsDistant R₂ := by
  by_cases hd : R₁.IsDistant R₂
  · exact Or.inr (Or.inr hd)
  · unfold Rect.IsDistant at hd
    push_neg at hd
    obtain ⟨u, hu1, v, hv2, huv⟩ := hd
    obtain ⟨p₁, hp₁, hm₁⟩ := R₁.exists_min_cell f
    obtain ⟨p₂, hp₂, hm₂⟩ := R₂.exists_min_cell f
    by_cases hcmp : f p₁ ≤ f p₂
    · have hv1 : R₁.memCell v := by
        by_contra hnot
        have hlt := h1 p₁ hp₁ v hnot ⟨u, hu1, huv⟩
        have hge := hm₂ v hv2
        omega
      exact Or.inr (Or.inl (island_sub_of_inter h1 hv1 hv2 ⟨p₁, hp₁, fun q hq => hcmp.trans (hm₂ q hq)⟩))
    · have hvu : IsAdj8 v u := by unfold IsAdj8 at *; omega
      have hu2 : R₂.memCell u := by
        by_contra hnot
        have hlt := h2 p₂ hp₂ u hnot ⟨v, hv2, hvu⟩
        have hge := hm₁ u hu1
        omega
      exact Or.inl (island_sub_of_inter h2 hu2 hu1 ⟨p₂, hp₂, fun q hq => (by omega : f p₂ ≤ f p₁).trans (hm₁ q hq)⟩)

/-! ### Part 3: Checkerboard Grid-Vertex Projection & Resolution of Problem 9.1 -/

/-- The `(m + 1) × (n + 1)` grid of cell corners. -/
abbrev Grid (m n : ℕ) := Fin (m + 1) × Fin (n + 1)

/-- The odd-parity checkerboard subset `G₁ = {(x, y) : (x + y) % 2 = 1}`. -/
def G1 (m n : ℕ) : Finset (Grid m n) :=
  Finset.univ.filter (fun p => (p.1.val + p.2.val) % 2 = 1)

/-- All grid vertices (corners of cells) of a rectangle `R`. -/
def Rect.gridVerts {m n : ℕ} (R : Rect m n) : Finset (Grid m n) :=
  Finset.univ.filter (fun p =>
    R.r1.val ≤ p.1.val ∧ p.1.val ≤ R.r2.val + 1 ∧ R.c1.val ≤ p.2.val ∧ p.2.val ≤ R.c2.val + 1)

/-- Odd-parity grid vertices of a rectangle `R`: `V₁(R) = V(R) ∩ G₁`. -/
def Rect.oddVerts {m n : ℕ} (R : Rect m n) : Finset (Grid m n) :=
  R.gridVerts ∩ G1 m n

lemma card_filter_mod2 (k b : ℕ) (hb : b < 2) :
    (Finset.univ.filter (fun x : Fin k => x.val % 2 = b)).card =
      if b = 0 then (k + 1) / 2 else k / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (Finset.univ.filter (fun x : Fin (k + 1) => x.val % 2 = b)).card =
        (Finset.univ.filter (fun x : Fin k => x.val % 2 = b)).card +
          (if k % 2 = b then 1 else 0) := by
      have hcard := Fin.sum_univ_castSucc (n := k) (f := fun x : Fin (k + 1) => if x.val % 2 = b then 1 else 0)
      simp only [Finset.card_filter] at *
      simpa using hcard
    rw [hsplit, ih]
    split_ifs <;> omega

/-- Exact cardinality of the odd-parity checkerboard grid: `|G₁(m, n)| = ⌊(m + 1)(n + 1) / 2⌋`. -/
theorem card_G1 (m n : ℕ) : (G1 m n).card = (m + 1) * (n + 1) / 2 := by
  let A := Finset.univ.filter (fun x : Fin (m + 1) => x.val % 2 = 0)
  let B := Finset.univ.filter (fun x : Fin (m + 1) => x.val % 2 = 1)
  let C := Finset.univ.filter (fun y : Fin (n + 1) => y.val % 2 = 0)
  let D := Finset.univ.filter (fun y : Fin (n + 1) => y.val % 2 = 1)
  have hEq : G1 m n = (A ×ˢ D) ∪ (B ×ˢ C) := by
    ext ⟨x, y⟩
    simp only [G1, A, B, C, D, mem_union, mem_product, mem_filter, mem_univ, true_and]
    omega
  have hDisj : Disjoint (A ×ˢ D) (B ×ˢ C) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [A, B, C, D, mem_product, mem_filter, mem_univ, true_and] at h1 h2
    omega
  rw [hEq, card_union_of_disjoint hDisj, card_product, card_product]
  have hA : A.card = (m + 2) / 2 := by
    have := card_filter_mod2 (m + 1) 0 (by omega); simp only [ite_true] at this; simpa [A, Nat.add_assoc] using this
  have hB : B.card = (m + 1) / 2 := by
    have := card_filter_mod2 (m + 1) 1 (by omega); simp only [one_ne_zero, ite_false] at this; simpa [B] using this
  have hC : C.card = (n + 2) / 2 := by
    have := card_filter_mod2 (n + 1) 0 (by omega); simp only [ite_true] at this; simpa [C, Nat.add_assoc] using this
  have hD : D.card = (n + 1) / 2 := by
    have := card_filter_mod2 (n + 1) 1 (by omega); simp only [one_ne_zero, ite_false] at this; simpa [D] using this
  rw [hA, hB, hC, hD]
  have hm : (m + 1) = 2 * ((m + 1) / 2) + (m + 1) % 2 := (Nat.div_add_mod (m + 1) 2).symm
  have hn : (n + 1) = 2 * ((n + 1) / 2) + (n + 1) % 2 := (Nat.div_add_mod (n + 1) 2).symm
  rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm0 | hm1 <;>
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with hn0 | hn1
  · have h1 : (m + 2) / 2 = (m + 1) / 2 := by omega
    have h2 : (n + 2) / 2 = (n + 1) / 2 := by omega
    rw [h1, h2]
    have hmul : (m + 1) * (n + 1) = 4 * (((m + 1) / 2) * ((n + 1) / 2)) := by
      have hm' : m + 1 = 2 * ((m + 1) / 2) := by omega
      have hn' : n + 1 = 2 * ((n + 1) / 2) := by omega
      conv_lhs => rw [hm', hn']
      ring
    rw [hmul]; omega
  · have h1 : (m + 2) / 2 = (m + 1) / 2 := by omega
    have h2 : (n + 2) / 2 = (n + 1) / 2 + 1 := by omega
    rw [h1, h2]
    have hmul : (m + 1) * (n + 1) = 2 * ((m + 1) / 2 * ((n + 1) / 2) + (m + 1) / 2 * ((n + 1) / 2 + 1)) := by
      have hm' : m + 1 = 2 * ((m + 1) / 2) := by omega
      have hn' : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
      conv_lhs => rw [hm', hn']
      ring
    rw [hmul]; omega
  · have h1 : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
    have h2 : (n + 2) / 2 = (n + 1) / 2 := by omega
    rw [h1, h2]
    have hmul : (m + 1) * (n + 1) = 2 * (((m + 1) / 2 + 1) * ((n + 1) / 2) + (m + 1) / 2 * ((n + 1) / 2)) := by
      have hm' : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
      have hn' : n + 1 = 2 * ((n + 1) / 2) := by omega
      conv_lhs => rw [hm', hn']
      ring
    rw [hmul]; omega
  · have h1 : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
    have h2 : (n + 2) / 2 = (n + 1) / 2 + 1 := by omega
    rw [h1, h2]
    have hmul : (m + 1) * (n + 1) =
        2 * (((m + 1) / 2 + 1) * ((n + 1) / 2) + (m + 1) / 2 * ((n + 1) / 2 + 1)) + 1 := by
      have hm' : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
      have hn' : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
      conv_lhs => rw [hm', hn']
      ring
    rw [hmul]; omega

/-- Full grid-vertex count of a rectangle `R` is `(r2 - r1 + 2) * (c2 - c1 + 2)`. -/
lemma card_gridVerts {m n : ℕ} (R : Rect m n) :
    R.gridVerts.card = (R.r2.val - R.r1.val + 2) * (R.c2.val - R.c1.val + 2) := by
  let A := Finset.univ.filter (fun x : Fin (m + 1) => R.r1.val ≤ x.val ∧ x.val ≤ R.r2.val + 1)
  let B := Finset.univ.filter (fun y : Fin (n + 1) => R.c1.val ≤ y.val ∧ y.val ≤ R.c2.val + 1)
  have hEq : R.gridVerts = A ×ˢ B := by
    ext ⟨x, y⟩
    simp only [Rect.gridVerts, A, B, mem_product, mem_filter, mem_univ, true_and]
    tauto
  rw [hEq, card_product]
  have hA : A.card = R.r2.val - R.r1.val + 2 := by
    have h1 : A = (Finset.Icc R.r1.val (R.r2.val + 1)).attach.image
        (fun x => (⟨x.1, by have := (mem_Icc.mp x.2).2; have := R.r2.isLt; omega⟩ : Fin (m + 1))) := by
      ext x
      simp only [A, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_Icc]
      constructor
      · intro hx; exact ⟨x.val, hx, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    rw [h1, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      card_attach, Nat.card_Icc]
    have := R.hr; omega
  have hB : B.card = R.c2.val - R.c1.val + 2 := by
    have h1 : B = (Finset.Icc R.c1.val (R.c2.val + 1)).attach.image
        (fun y => (⟨y.1, by have := (mem_Icc.mp y.2).2; have := R.c2.isLt; omega⟩ : Fin (n + 1))) := by
      ext y
      simp only [B, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_Icc]
      constructor
      · intro hy; exact ⟨y.val, hy, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    rw [h1, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      card_attach, Nat.card_Icc]
    have := R.hc; omega
  rw [hA, hB]

/-- Two 8-distant rectangles have disjoint grid-vertex sets. -/
theorem gridVerts_disjoint_of_distant {m n : ℕ} {R₁ R₂ : Rect m n} (hd : R₁.IsDistant R₂) :
    Disjoint R₁.gridVerts R₂.gridVerts := by
  rw [Finset.disjoint_left]
  intro ⟨x, y⟩ hx1 hx2
  simp only [Rect.gridVerts, mem_filter, mem_univ, true_and] at hx1 hx2
  let r1' : Fin m := ⟨min x.val R₁.r2.val, by have := R₁.r2.isLt; omega⟩
  let c1' : Fin n := ⟨min y.val R₁.c2.val, by have := R₁.c2.isLt; omega⟩
  let r2' : Fin m := ⟨min x.val R₂.r2.val, by have := R₂.r2.isLt; omega⟩
  let c2' : Fin n := ⟨min y.val R₂.c2.val, by have := R₂.c2.isLt; omega⟩
  have hm1 : R₁.memCell (r1', c1') := by
    dsimp [Rect.memCell, r1', c1']; have := R₁.hr; have := R₁.hc; omega
  have hm2 : R₂.memCell (r2', c2') := by
    dsimp [Rect.memCell, r2', c2']; have := R₂.hr; have := R₂.hc; omega
  have hadj : IsAdj8 (r1', c1') (r2', c2') := by
    dsimp [IsAdj8, r1', c1', r2', c2']; omega
  exact hd (r1', c1') hm1 (r2', c2') hm2 hadj

lemma oddVerts_disjoint_of_distant {m n : ℕ} {R₁ R₂ : Rect m n} (hd : R₁.IsDistant R₂) :
    Disjoint R₁.oddVerts R₂.oddVerts :=
  (gridVerts_disjoint_of_distant hd).mono inter_subset_left inter_subset_left

lemma oddVerts_mono {m n : ℕ} {R₁ R₂ : Rect m n} (hs : R₁.sub R₂) :
    R₁.oddVerts ⊆ R₂.oddVerts := by
  intro p hp
  simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hp ⊢
  unfold Rect.sub at hs
  omega

/-- Every nonempty rectangle contains at least two odd-parity grid vertices. -/
lemma two_le_card_oddVerts {m n : ℕ} (R : Rect m n) : 2 ≤ R.oddVerts.card := by
  have hrlt : R.r1.val + 1 < m + 1 := by have := R.r1.isLt; omega
  have hclt : R.c1.val + 1 < n + 1 := by have := R.c1.isLt; omega
  have hr0 : R.r1.val < m + 1 := by omega
  have hc0 : R.c1.val < n + 1 := by omega
  have hhr := R.hr
  have hhc := R.hc
  rcases Nat.mod_two_eq_zero_or_one (R.r1.val + R.c1.val) with h0 | h1
  · let p₁ : Grid m n := (⟨R.r1.val, hr0⟩, ⟨R.c1.val + 1, hclt⟩)
    let p₂ : Grid m n := (⟨R.r1.val + 1, hrlt⟩, ⟨R.c1.val, hc0⟩)
    have hne : p₁ ≠ p₂ := by intro h; have := congrArg (fun q => q.1.val) h; dsimp [p₁, p₂] at this; omega
    have h1m : p₁ ∈ R.oddVerts := by
      simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and, p₁]; omega
    have h2m : p₂ ∈ R.oddVerts := by
      simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and, p₂]; omega
    calc 2 = ({p₁, p₂} : Finset (Grid m n)).card := (card_pair hne).symm
      _ ≤ R.oddVerts.card := card_le_card (by intro x hx; rcases mem_insert.mp hx with rfl | hx; exact h1m; rw [mem_singleton.mp hx]; exact h2m)
  · let p₁ : Grid m n := (⟨R.r1.val, hr0⟩, ⟨R.c1.val, hc0⟩)
    let p₂ : Grid m n := (⟨R.r1.val + 1, hrlt⟩, ⟨R.c1.val + 1, hclt⟩)
    have hne : p₁ ≠ p₂ := by intro h; have := congrArg (fun q => q.1.val) h; dsimp [p₁, p₂] at this; omega
    have h1m : p₁ ∈ R.oddVerts := by
      simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and, p₁]; omega
    have h2m : p₂ ∈ R.oddVerts := by
      simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and, p₂]; omega
    calc 2 = ({p₁, p₂} : Finset (Grid m n)).card := (card_pair hne).symm
      _ ≤ R.oddVerts.card := card_le_card (by intro x hx; rcases mem_insert.mp hx with rfl | hx; exact h1m; rw [mem_singleton.mp hx]; exact h2m)

/-- The checkerboard projection `R ↦ V₁(R)` is injective on all rectangles. -/
lemma oddVerts_injective {m n : ℕ} : Function.Injective (@Rect.oddVerts m n) := by
  have hsub : ∀ R₁ R₂ : Rect m n, R₁.oddVerts ⊆ R₂.oddVerts → R₁.sub R₂ := by
    intro R₁ R₂ h
    have hr1 : R₂.r1.val ≤ R₁.r1.val := by
      have h0 : R₁.r1.val < m + 1 := by have := R₁.r1.isLt; omega
      have hc0 : R₁.c1.val < n + 1 := by have := R₁.c1.isLt; omega
      have hc1 : R₁.c1.val + 1 < n + 1 := by have := R₁.c1.isLt; omega
      rcases Nat.mod_two_eq_zero_or_one (R₁.r1.val + R₁.c1.val) with hp | hp
      · have hm : ((⟨R₁.r1.val, h0⟩, ⟨R₁.c1.val + 1, hc1⟩) : Grid m n) ∈ R₁.oddVerts := by
          simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and]
          have := R₁.hr; have := R₁.hc; omega
        have hm2 := h hm
        simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hm2
        omega
      · have hm : ((⟨R₁.r1.val, h0⟩, ⟨R₁.c1.val, hc0⟩) : Grid m n) ∈ R₁.oddVerts := by
          simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and]
          have := R₁.hr; have := R₁.hc; omega
        have hm2 := h hm
        simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hm2
        omega
    have hr2 : R₁.r2.val ≤ R₂.r2.val := by
      have h0 : R₁.r2.val + 1 < m + 1 := by have := R₁.r2.isLt; omega
      have hc0 : R₁.c1.val < n + 1 := by have := R₁.c1.isLt; omega
      have hc1 : R₁.c1.val + 1 < n + 1 := by have := R₁.c1.isLt; omega
      rcases Nat.mod_two_eq_zero_or_one (R₁.r2.val + 1 + R₁.c1.val) with hp | hp
      · have hm : ((⟨R₁.r2.val + 1, h0⟩, ⟨R₁.c1.val + 1, hc1⟩) : Grid m n) ∈ R₁.oddVerts := by
          simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and]
          have := R₁.hr; have := R₁.hc; omega
        have hm2 := h hm
        simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hm2
        omega
      · have hm : ((⟨R₁.r2.val + 1, h0⟩, ⟨R₁.c1.val, hc0⟩) : Grid m n) ∈ R₁.oddVerts := by
          simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and]
          have := R₁.hr; have := R₁.hc; omega
        have hm2 := h hm
        simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hm2
        omega
    have hc1 : R₂.c1.val ≤ R₁.c1.val := by
      have h0 : R₁.c1.val < n + 1 := by have := R₁.c1.isLt; omega
      have hr0 : R₁.r1.val < m + 1 := by have := R₁.r1.isLt; omega
      have hr1 : R₁.r1.val + 1 < m + 1 := by have := R₁.r1.isLt; omega
      rcases Nat.mod_two_eq_zero_or_one (R₁.r1.val + R₁.c1.val) with hp | hp
      · have hm : ((⟨R₁.r1.val + 1, hr1⟩, ⟨R₁.c1.val, h0⟩) : Grid m n) ∈ R₁.oddVerts := by
          simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and]
          have := R₁.hr; have := R₁.hc; omega
        have hm2 := h hm
        simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hm2
        omega
      · have hm : ((⟨R₁.r1.val, hr0⟩, ⟨R₁.c1.val, h0⟩) : Grid m n) ∈ R₁.oddVerts := by
          simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and]
          have := R₁.hr; have := R₁.hc; omega
        have hm2 := h hm
        simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hm2
        omega
    have hc2 : R₁.c2.val ≤ R₂.c2.val := by
      have h0 : R₁.c2.val + 1 < n + 1 := by have := R₁.c2.isLt; omega
      have hr0 : R₁.r1.val < m + 1 := by have := R₁.r1.isLt; omega
      have hr1 : R₁.r1.val + 1 < m + 1 := by have := R₁.r1.isLt; omega
      rcases Nat.mod_two_eq_zero_or_one (R₁.r1.val + (R₁.c2.val + 1)) with hp | hp
      · have hm : ((⟨R₁.r1.val + 1, hr1⟩, ⟨R₁.c2.val + 1, h0⟩) : Grid m n) ∈ R₁.oddVerts := by
          simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and]
          have := R₁.hr; have := R₁.hc; omega
        have hm2 := h hm
        simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hm2
        omega
      · have hm : ((⟨R₁.r1.val, hr0⟩, ⟨R₁.c2.val + 1, h0⟩) : Grid m n) ∈ R₁.oddVerts := by
          simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and]
          have := R₁.hr; have := R₁.hc; omega
        have hm2 := h hm
        simp only [Rect.oddVerts, Rect.gridVerts, G1, mem_inter, mem_filter, mem_univ, true_and] at hm2
        omega
    exact ⟨hr1, hr2, hc1, hc2⟩
  intro R₁ R₂ heq
  exact Rect.sub_antisymm (hsub R₁ R₂ heq.subset) (hsub R₂ R₁ heq.symm.subset)

/-- **Resolution of Horváth (2013) Problem 9.1 (2D Rectangular Islands)**:
Zero-induction proof of Czédli's upper bound `|I(f)| ≤ ⌊(m n + m + n - 1) / 2⌋` directly from
the CD-base cardinality theorem (`card_cdIndep_ge_two`) in the Boolean lattice `𝒫(G₁)`. -/
theorem czedli_upper_bound_via_cd_bases {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Fin m × Fin n → ℕ) :
    (islands f).card ≤ (m * n + m + n - 1) / 2 := by
  have hG1_card : (G1 m n).card = (m + 1) * (n + 1) / 2 := card_G1 m n
  have hG1_ne : (G1 m n).Nonempty := by
    rw [← Finset.card_pos, hG1_card]
    have : 4 ≤ (m + 1) * (n + 1) := by nlinarith
    omega
  let X := (islands f).image Rect.oddVerts
  have hX_card : X.card = (islands f).card := card_image_of_injective _ oddVerts_injective
  have hCD : IsCDIndep X := by
    intro A hA B hB
    obtain ⟨R₁, hR₁, rfl⟩ := mem_image.mp hA
    obtain ⟨R₂, hR₂, rfl⟩ := mem_image.mp hB
    have hI₁ : IsIsland f R₁ := (mem_filter.mp hR₁).2
    have hI₂ : IsIsland f R₂ := (mem_filter.mp hR₂).2
    rcases island_trichotomy hI₁ hI₂ with hsub | hsub | hdist
    · exact Or.inl (oddVerts_mono hsub)
    · exact Or.inr (Or.inl (oddVerts_mono hsub))
    · exact Or.inr (Or.inr (oddVerts_disjoint_of_distant hdist))
  have hSub : ∀ A ∈ X, A ⊆ G1 m n := by
    intro A hA
    obtain ⟨R, _, rfl⟩ := mem_image.mp hA
    exact inter_subset_right
  have h2 : ∀ A ∈ X, 2 ≤ A.card := by
    intro A hA
    obtain ⟨R, _, rfl⟩ := mem_image.mp hA
    exact two_le_card_oddVerts R
  have hle := card_cdIndep_ge_two hG1_ne hCD hSub h2
  rw [hX_card, hG1_card] at hle
  have hmul : (m + 1) * (n + 1) = m * n + m + n + 1 := by ring
  rw [hmul] at hle
  have hpos : 1 ≤ m * n + m + n := by nlinarith
  omega

/-- Equivalent multiplicative form of Czédli's bound: `2 * (|I(f)| + 1) ≤ (m + 1) * (n + 1)`. -/
theorem czedli_mul_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Fin m × Fin n → ℕ) :
    2 * ((islands f).card + 1) ≤ (m + 1) * (n + 1) := by
  have h := czedli_upper_bound_via_cd_bases hm hn f
  have hmul : (m + 1) * (n + 1) = m * n + m + n + 1 := by ring
  have hpos : 1 ≤ m * n + m + n := by nlinarith
  omega

/-! ### Part 3B: Higher-Dimensional Brick Islands & Strict Sharpening of Pluhár (2009) -/

section BrickIslands

/-- A nonempty axis-aligned `d`-dimensional brick inside `∏ i, Fin (dims i)`. -/
@[ext]
structure Brick {d : ℕ} (dims : Fin d → ℕ) where
  lo : ∀ i : Fin d, Fin (dims i)
  hi : ∀ i : Fin d, Fin (dims i)
  hle : ∀ i : Fin d, (lo i).val ≤ (hi i).val
  deriving DecidableEq

/-- Grid vertices of a `d`-dimensional cuboid `∏ i, Fin (dims i + 1)`. -/
abbrev GridD {d : ℕ} (dims : Fin d → ℕ) := ∀ i : Fin d, Fin (dims i + 1)

/-- Parity class `G_σ = {p : ∀ i, (p i).val % 2 = (if σ i then 1 else 0)}`. -/
def parityClass {d : ℕ} (dims : Fin d → ℕ) (σ : Fin d → Bool) : Finset (GridD dims) :=
  Finset.univ.filter (fun p => ∀ i, (p i).val % 2 = if σ i then 1 else 0)

/-- Complementary parity union `G_σ ∪ G_{¬σ}`. -/
def compParityPair {d : ℕ} (dims : Fin d → ℕ) (σ : Fin d → Bool) : Finset (GridD dims) :=
  parityClass dims σ ∪ parityClass dims (fun i => !(σ i))

/-- Grid vertices of a `d`-brick. -/
def Brick.gridVerts {d : ℕ} {dims : Fin d → ℕ} (R : Brick dims) : Finset (GridD dims) :=
  Finset.univ.filter (fun p => ∀ i, (R.lo i).val ≤ (p i).val ∧ (p i).val ≤ (R.hi i).val + 1)

/-- Projection of a `d`-brick onto a complementary parity pair `G_σ ∪ G_{¬σ}`. -/
def Brick.pairVerts {d : ℕ} {dims : Fin d → ℕ} (σ : Fin d → Bool) (R : Brick dims) :
    Finset (GridD dims) :=
  R.gridVerts ∩ compParityPair dims σ

/-- `d`-brick inclusion. -/
def Brick.sub {d : ℕ} {dims : Fin d → ℕ} (R₁ R₂ : Brick dims) : Prop :=
  ∀ i, (R₂.lo i).val ≤ (R₁.lo i).val ∧ (R₁.hi i).val ≤ (R₂.hi i).val

/-- Two `d`-bricks are Chebyshev-distant iff their grid-vertex sets are disjoint. -/
def Brick.IsDistant {d : ℕ} {dims : Fin d → ℕ} (R₁ R₂ : Brick dims) : Prop :=
  Disjoint R₁.gridVerts R₂.gridVerts

/-- A family of `d`-bricks is a laminar–distant brick island system if any two bricks
are nested or distant. -/
def IsBrickIslandSystem {d : ℕ} {dims : Fin d → ℕ} (F : Finset (Brick dims)) : Prop :=
  ∀ R₁ ∈ F, ∀ R₂ ∈ F, R₁.sub R₂ ∨ R₂.sub R₁ ∨ R₁.IsDistant R₂

/-- For any brick `R` and any parity vector `σ`, `R.gridVerts` contains a point in `parityClass dims σ`. -/
lemma Brick.exists_in_parityClass {d : ℕ} {dims : Fin d → ℕ} (σ : Fin d → Bool) (R : Brick dims) :
    ∃ p ∈ R.gridVerts, p ∈ parityClass dims σ := by
  let p : GridD dims := fun i =>
    if (R.lo i).val % 2 = (if σ i then 1 else 0) then
      ⟨(R.lo i).val, by have := (R.lo i).isLt; omega⟩
    else
      ⟨(R.lo i).val + 1, by have := (R.lo i).isLt; omega⟩
  refine ⟨p, ?_, ?_⟩
  · simp only [Brick.gridVerts, mem_filter, mem_univ, true_and]
    intro i
    dsimp [p]
    split_ifs <;> dsimp only <;> have := R.hle i <;> omega
  · simp only [parityClass, mem_filter, mem_univ, true_and]
    intro i
    dsimp [p]
    split_ifs with h <;> cases σ i <;> simp_all <;> omega

lemma Brick.two_le_card_pairVerts {d : ℕ} (hd : 1 ≤ d) {dims : Fin d → ℕ}
    (σ : Fin d → Bool) (R : Brick dims) :
    2 ≤ (R.pairVerts σ).card := by
  obtain ⟨p₁, hp1g, hp1c⟩ := R.exists_in_parityClass σ
  obtain ⟨p₂, hp2g, hp2c⟩ := R.exists_in_parityClass (fun i => !(σ i))
  have hne : p₁ ≠ p₂ := by
    intro heq
    let i0 : Fin d := ⟨0, hd⟩
    have h1 := (mem_filter.mp hp1c).2 i0
    have h2 := (mem_filter.mp hp2c).2 i0
    rw [heq] at h1
    cases hσ : σ i0 <;> simp_all
  have h1m : p₁ ∈ R.pairVerts σ := mem_inter.mpr ⟨hp1g, mem_union_left _ hp1c⟩
  have h2m : p₂ ∈ R.pairVerts σ := mem_inter.mpr ⟨hp2g, mem_union_right _ hp2c⟩
  calc 2 = ({p₁, p₂} : Finset (GridD dims)).card := (card_pair hne).symm
    _ ≤ (R.pairVerts σ).card := card_le_card (by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact h1m
        · rw [mem_singleton.mp hx]; exact h2m)

/-- Helper: fix coordinate `i` to `v` matching parity `τ i`, and complete all other coordinates
inside `R.gridVerts` with parity `τ`. -/
private lemma Brick.exists_coord_in_parityClass {d : ℕ} {dims : Fin d → ℕ}
    (R : Brick dims) (i : Fin d) (v : Fin (dims i + 1))
    (hv : (R.lo i).val ≤ v.val ∧ v.val ≤ (R.hi i).val + 1)
    (τ : Fin d → Bool) (hτ : v.val % 2 = if τ i then 1 else 0) :
    ∃ p ∈ R.gridVerts, p ∈ parityClass dims τ ∧ p i = v := by
  let p : GridD dims := fun j =>
    if hj : j = i then hj ▸ v
    else if (R.lo j).val % 2 = (if τ j then 1 else 0) then
      ⟨(R.lo j).val, by have := (R.lo j).isLt; omega⟩
    else ⟨(R.lo j).val + 1, by have := (R.lo j).isLt; omega⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · simp only [Brick.gridVerts, mem_filter, mem_univ, true_and]
    intro j; dsimp only [p]
    by_cases hj : j = i
    · subst hj; rw [dif_pos rfl]; exact hv
    · rw [dif_neg hj]; split_ifs <;> dsimp only <;> have := R.hle j <;> omega
  · simp only [parityClass, mem_filter, mem_univ, true_and]
    intro j; dsimp only [p]
    by_cases hj : j = i
    · subst hj; rw [dif_pos rfl]; exact hτ
    · rw [dif_neg hj]; split_ifs with h' <;> cases τ j <;> simp_all <;> omega
  · dsimp only [p]; rw [dif_pos rfl]

/-- For any complementary parity pair, `R ↦ R.pairVerts σ` is injective on all `d`-bricks. -/
lemma Brick.pairVerts_injective {d : ℕ} {dims : Fin d → ℕ} (σ : Fin d → Bool) :
    Function.Injective (Brick.pairVerts (dims := dims) σ) := by
  have hsub : ∀ R₁ R₂ : Brick dims, R₁.pairVerts σ ⊆ R₂.pairVerts σ → R₁.sub R₂ := by
    intro R₁ R₂ h i
    have hlo : (R₂.lo i).val ≤ (R₁.lo i).val := by
      let v : Fin (dims i + 1) := ⟨(R₁.lo i).val, by have := (R₁.lo i).isLt; omega⟩
      have hv : (R₁.lo i).val ≤ v.val ∧ v.val ≤ (R₁.hi i).val + 1 := by
        dsimp [v]; have := R₁.hle i; omega
      by_cases hmatch : v.val % 2 = (if σ i then 1 else 0)
      · obtain ⟨p, hpg, hpc, hpi⟩ := R₁.exists_coord_in_parityClass i v hv σ hmatch
        have hp2 := (mem_filter.mp (mem_inter.mp (h (mem_inter.mpr ⟨hpg, mem_union_left _ hpc⟩))).1).2 i
        rw [hpi] at hp2; exact hp2.1
      · have hmatch' : v.val % 2 = (if !(σ i) then 1 else 0) := by
          cases hσ : σ i <;> simp_all <;> omega
        obtain ⟨p, hpg, hpc, hpi⟩ := R₁.exists_coord_in_parityClass i v hv (fun j => !(σ j)) hmatch'
        have hp2 := (mem_filter.mp (mem_inter.mp (h (mem_inter.mpr ⟨hpg, mem_union_right _ hpc⟩))).1).2 i
        rw [hpi] at hp2; exact hp2.1
    have hhi : (R₁.hi i).val ≤ (R₂.hi i).val := by
      let v : Fin (dims i + 1) := ⟨(R₁.hi i).val + 1, by have := (R₁.hi i).isLt; omega⟩
      have hv : (R₁.lo i).val ≤ v.val ∧ v.val ≤ (R₁.hi i).val + 1 := by
        dsimp [v]; have := R₁.hle i; omega
      by_cases hmatch : v.val % 2 = (if σ i then 1 else 0)
      · obtain ⟨p, hpg, hpc, hpi⟩ := R₁.exists_coord_in_parityClass i v hv σ hmatch
        have hp2 := (mem_filter.mp (mem_inter.mp (h (mem_inter.mpr ⟨hpg, mem_union_left _ hpc⟩))).1).2 i
        rw [hpi] at hp2; dsimp [v] at hp2; omega
      · have hmatch' : v.val % 2 = (if !(σ i) then 1 else 0) := by
          cases hσ : σ i <;> simp_all <;> omega
        obtain ⟨p, hpg, hpc, hpi⟩ := R₁.exists_coord_in_parityClass i v hv (fun j => !(σ j)) hmatch'
        have hp2 := (mem_filter.mp (mem_inter.mp (h (mem_inter.mpr ⟨hpg, mem_union_right _ hpc⟩))).1).2 i
        rw [hpi] at hp2; dsimp [v] at hp2; omega
    exact ⟨hlo, hhi⟩
  intro R₁ R₂ heq
  have h1 := hsub R₁ R₂ heq.subset
  have h2 := hsub R₂ R₁ heq.symm.subset
  ext i
  · exact le_antisymm (h2 i).1 (h1 i).1
  · exact le_antisymm (h1 i).2 (h2 i).2

/-- Exact cardinality of a single coordinate-parity class `parityClass dims σ`. -/
lemma card_parityClass {d : ℕ} (dims : Fin d → ℕ) (σ : Fin d → Bool) :
    (parityClass dims σ).card =
      ∏ i : Fin d, (if σ i then (dims i + 1) / 2 else (dims i + 2) / 2) := by
  let S : ∀ i : Fin d, Finset (Fin (dims i + 1)) := fun i =>
    Finset.univ.filter (fun x => x.val % 2 = if σ i then 1 else 0)
  have hEq : parityClass dims σ = Fintype.piFinset S := by
    ext p
    simp only [parityClass, S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl ?_
  intro i _
  dsimp [S]
  cases hσ : σ i
  · have := card_filter_mod2 (dims i + 1) 0 (by omega)
    simp only [ite_true] at this
    simpa [Nat.add_assoc] using this
  · have := card_filter_mod2 (dims i + 1) 1 (by omega)
    simp only [one_ne_zero, ite_false] at this
    simpa using this

/-- Exact cardinality of a complementary parity pair `G_σ ∪ G_{¬σ}` for `d ≥ 1`. -/
lemma card_compParityPair {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) (σ : Fin d → Bool) :
    (compParityPair dims σ).card =
      (∏ i : Fin d, (if σ i then (dims i + 1) / 2 else (dims i + 2) / 2)) +
      (∏ i : Fin d, (if !(σ i) then (dims i + 1) / 2 else (dims i + 2) / 2)) := by
  have hdisj : Disjoint (parityClass dims σ) (parityClass dims (fun i => !(σ i))) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    let i0 : Fin d := ⟨0, hd⟩
    have hp1 := (mem_filter.mp h1).2 i0
    have hp2 := (mem_filter.mp h2).2 i0
    cases hσ : σ i0 <;> simp_all
  rw [compParityPair, card_union_of_disjoint hdisj, card_parityClass, card_parityClass]

/-- **Resolution of Problem 9.1 for `d`-Dimensional Brick Islands via CD-Bases**:
For every dimension `d ≥ 1`, every parity vector `σ : Fin d → Bool`, and every
laminar–distant brick island system `F`, `|F| ≤ |G_σ| + |G_{¬σ}| - 1`. -/
theorem brick_upper_bound_via_cd_bases {d : ℕ} (hd : 1 ≤ d) {dims : Fin d → ℕ}
    (hdims : ∀ i, 1 ≤ dims i) (σ : Fin d → Bool)
    (F : Finset (Brick dims)) (hF : IsBrickIslandSystem F) :
    F.card ≤ (compParityPair dims σ).card - 1 := by
  have hne : (compParityPair dims σ).Nonempty := by
    let R0 : Brick dims :=
      ⟨fun i => ⟨0, hdims i⟩, fun i => ⟨0, hdims i⟩, fun _ => le_rfl⟩
    obtain ⟨p, _, hp⟩ := R0.exists_in_parityClass σ
    exact ⟨p, mem_union_left _ hp⟩
  let X := F.image (Brick.pairVerts σ)
  have hX_card : X.card = F.card := card_image_of_injective _ (Brick.pairVerts_injective σ)
  have hCD : IsCDIndep X := by
    intro A hA B hB
    obtain ⟨R₁, hR₁, rfl⟩ := mem_image.mp hA
    obtain ⟨R₂, hR₂, rfl⟩ := mem_image.mp hB
    rcases hF R₁ hR₁ R₂ hR₂ with hs | hs | hdist
    · refine Or.inl ?_
      intro p hp
      simp only [Brick.pairVerts, Brick.gridVerts, mem_inter, mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨fun i => ⟨(hs i).1.trans (hp.1 i).1, (hp.1 i).2.trans (Nat.add_le_add_right (hs i).2 1)⟩, hp.2⟩
    · refine Or.inr (Or.inl ?_)
      intro p hp
      simp only [Brick.pairVerts, Brick.gridVerts, mem_inter, mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨fun i => ⟨(hs i).1.trans (hp.1 i).1, (hp.1 i).2.trans (Nat.add_le_add_right (hs i).2 1)⟩, hp.2⟩
    · exact Or.inr (Or.inr (hdist.mono inter_subset_left inter_subset_left))
  have hSub : ∀ A ∈ X, A ⊆ compParityPair dims σ := by
    intro A hA; obtain ⟨R, _, rfl⟩ := mem_image.mp hA; exact inter_subset_right
  have h2 : ∀ A ∈ X, 2 ≤ A.card := by
    intro A hA; obtain ⟨R, _, rfl⟩ := mem_image.mp hA; exact R.two_le_card_pairVerts hd σ
  rw [← hX_card]
  exact card_cdIndep_ge_two hne hCD hSub h2

/-- Averaging `brick_upper_bound_via_cd_bases` over all `2^d` parity vectors yields
Pluhár's upper bound `2^(d - 1) * (|F| + 1) ≤ ∏ (dims i + 1)` directly from CD-bases. -/
theorem brick_upper_bound_avg {d : ℕ} (hd : 1 ≤ d) {dims : Fin d → ℕ}
    (hdims : ∀ i, 1 ≤ dims i) (F : Finset (Brick dims)) (hF : IsBrickIslandSystem F) :
    2 ^ (d - 1) * (F.card + 1) ≤ ∏ i : Fin d, (dims i + 1) := by
  have hsum_single : ∑ σ : Fin d → Bool, (parityClass dims σ).card = ∏ i : Fin d, (dims i + 1) := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Bool)) (parityClass dims) := by
      intro σ₁ _ σ₂ _ hne
      change Disjoint (parityClass dims σ₁) (parityClass dims σ₂)
      rw [Finset.disjoint_left]
      intro p h1 h2
      apply hne
      ext i
      have hp1 := (mem_filter.mp h1).2 i
      have hp2 := (mem_filter.mp h2).2 i
      cases hσ1 : σ₁ i <;> cases hσ2 : σ₂ i <;> simp_all
    have hcover : (Finset.univ : Finset (Fin d → Bool)).biUnion (parityClass dims) = Finset.univ := by
      ext p
      simp only [mem_biUnion, mem_univ, true_and, parityClass, mem_filter, iff_true]
      refine ⟨fun i => decide ((p i).val % 2 = 1), fun i => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one (p i).val with hm | hm <;> simp [hm]
    have hcard := card_biUnion hdisj
    rw [hcover, Finset.card_univ, Fintype.card_pi] at hcard
    simpa [Fintype.card_fin] using hcard.symm
  have hsum_comp : ∑ σ : Fin d → Bool, (parityClass dims (fun i => !(σ i))).card =
      ∑ σ : Fin d → Bool, (parityClass dims σ).card := by
    refine Fintype.sum_equiv
      { toFun := fun σ i => !(σ i)
        invFun := fun σ i => !(σ i)
        left_inv := fun σ => by ext i; simp
        right_inv := fun σ => by ext i; simp } _ _ (fun _ => rfl)
  have hbound : ∀ σ : Fin d → Bool, F.card + 1 ≤ (compParityPair dims σ).card := by
    intro σ
    have h := brick_upper_bound_via_cd_bases hd hdims σ F hF
    have hpos : 1 ≤ (compParityPair dims σ).card := by
      let R0 : Brick dims := ⟨fun i => ⟨0, hdims i⟩, fun i => ⟨0, hdims i⟩, fun _ => le_rfl⟩
      obtain ⟨p, _, hp⟩ := R0.exists_in_parityClass σ
      exact Finset.card_pos.mpr ⟨p, mem_union_left _ hp⟩
    omega
  have hsum_le : ∑ _σ : Fin d → Bool, (F.card + 1) ≤ ∑ σ : Fin d → Bool, (compParityPair dims σ).card :=
    Finset.sum_le_sum (fun σ _ => hbound σ)
  have hpair_eq : ∀ σ : Fin d → Bool,
      (compParityPair dims σ).card =
        (parityClass dims σ).card + (parityClass dims (fun i => !(σ i))).card := by
    intro σ
    rw [card_compParityPair hd, card_parityClass, card_parityClass]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, hpair_eq, Finset.sum_add_distrib, hsum_comp, hsum_single] at hsum_le
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [hpow, mul_assoc] at hsum_le
  omega

/-- **Strict Sharpening over Pluhár (2009) in `d = 4`**:
On the `2 × 2 × 2 × 2` hypercube, Pluhár's average bound gives `⌊3^4 / 2^3⌋ - 1 = 9`,
whereas our complementary-parity CD-base bound with `σ = ![false, false, true, true]`
proves `|F| ≤ 7`. -/
theorem brick_4d_sharpening (F : Finset (Brick (fun _ : Fin 4 => (2 : ℕ))))
    (hF : IsBrickIslandSystem F) :
    F.card ≤ 7 := by
  let σ : Fin 4 → Bool := ![false, false, true, true]
  have h := brick_upper_bound_via_cd_bases (d := 4) (by omega) (fun _ => by omega) σ F hF
  have hcard : (compParityPair (fun _ : Fin 4 => (2 : ℕ)) σ).card = 8 := by
    rw [card_compParityPair (by omega)]
    decide
  omega

end BrickIslands

/-! ### Part 4: Resolution of Problem 10.1 (Finite-Range Height Functions) -/

/-- The full board `[0, m - 1] × [0, n - 1]` as a rectangle. -/
def fullRect {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : Rect m n :=
  ⟨⟨0, hm⟩, ⟨m - 1, by omega⟩, ⟨0, hn⟩, ⟨n - 1, by omega⟩, Nat.zero_le _, Nat.zero_le _⟩

lemma fullRect_isIsland {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Fin m × Fin n → ℕ) :
    IsIsland f (fullRect hm hn) := by
  intro p _ q hnq
  exfalso
  apply hnq
  dsimp [Rect.memCell, fullRect]
  have := q.1.isLt; have := q.2.isLt; omega

lemma fullRect_sub {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (R : Rect m n) :
    R.sub (fullRect hm hn) := by
  dsimp [Rect.sub, fullRect]
  have := R.r2.isLt; have := R.c2.isLt; omega

/-- Strict sub-island height drop: if `R₁, R₂` are islands of `f` with `R₁ ⊊ R₂`,
then `R₂` contains a cell strictly lower than every cell of `R₁`. -/
lemma island_strict_drop {m n : ℕ} {f : Fin m × Fin n → ℕ} {R₁ R₂ : Rect m n}
    (h1 : IsIsland f R₁) (hsub : R₁.sub R₂) (hne : R₁ ≠ R₂) :
    ∃ z, R₂.memCell z ∧ ∀ p, R₁.memCell p → f z < f p := by
  have hdiff : R₂.r1.val < R₁.r1.val ∨ R₁.r2.val < R₂.r2.val ∨
      R₂.c1.val < R₁.c1.val ∨ R₁.c2.val < R₂.c2.val := by
    by_contra hall
    push_neg at hall
    apply hne
    ext <;> unfold Rect.sub at hsub <;> omega
  rcases hdiff with h | h | h | h
  · let z : Fin m × Fin n := (⟨R₁.r1.val - 1, by have := R₁.r1.isLt; omega⟩, R₁.c1)
    refine ⟨z, ?_, fun p hp => h1 p hp z ?_ ⟨(R₁.r1, R₁.c1), R₁.topLeft_mem, ?_⟩⟩
    · dsimp [Rect.memCell, z]; unfold Rect.sub at hsub; have := R₁.hr; have := R₁.hc; omega
    · intro hz; dsimp [Rect.memCell, z] at hz; omega
    · dsimp [IsAdj8, z]; omega
  · let z : Fin m × Fin n := (⟨R₁.r2.val + 1, by have := R₂.r2.isLt; omega⟩, R₁.c1)
    refine ⟨z, ?_, fun p hp => h1 p hp z ?_ ⟨(R₁.r2, R₁.c1), ⟨R₁.hr, le_rfl, le_rfl, R₁.hc⟩, ?_⟩⟩
    · dsimp [Rect.memCell, z]; unfold Rect.sub at hsub; have := R₁.hr; have := R₁.hc; omega
    · intro hz; dsimp [Rect.memCell, z] at hz; omega
    · dsimp [IsAdj8, z]; omega
  · let z : Fin m × Fin n := (R₁.r1, ⟨R₁.c1.val - 1, by have := R₁.c1.isLt; omega⟩)
    refine ⟨z, ?_, fun p hp => h1 p hp z ?_ ⟨(R₁.r1, R₁.c1), R₁.topLeft_mem, ?_⟩⟩
    · dsimp [Rect.memCell, z]; unfold Rect.sub at hsub; have := R₁.hr; have := R₁.hc; omega
    · intro hz; dsimp [Rect.memCell, z] at hz; omega
    · dsimp [IsAdj8, z]; omega
  · let z : Fin m × Fin n := (R₁.r1, ⟨R₁.c2.val + 1, by have := R₂.c2.isLt; omega⟩)
    refine ⟨z, ?_, fun p hp => h1 p hp z ?_ ⟨(R₁.r1, R₁.c2), ⟨le_rfl, R₁.hr, R₁.hc, le_rfl⟩, ?_⟩⟩
    · dsimp [Rect.memCell, z]; unfold Rect.sub at hsub; have := R₁.hr; have := R₁.hc; omega
    · intro hz; dsimp [Rect.memCell, z] at hz; omega
    · dsimp [IsAdj8, z]; omega

/-- Restrict a sub-rectangle `S ⊆ R` to the coordinate frame of `R`. -/
def Rect.restrictTo {m n : ℕ} (R : Rect m n) (S : Rect m n) (hs : S.sub R) :
    Rect (R.r2.val - R.r1.val + 1) (R.c2.val - R.c1.val + 1) where
  r1 := ⟨S.r1.val - R.r1.val, by unfold Rect.sub at hs; have := S.hr; omega⟩
  r2 := ⟨S.r2.val - R.r1.val, by unfold Rect.sub at hs; omega⟩
  c1 := ⟨S.c1.val - R.c1.val, by unfold Rect.sub at hs; have := S.hc; omega⟩
  c2 := ⟨S.c2.val - R.c1.val, by unfold Rect.sub at hs; omega⟩
  hr := by dsimp; unfold Rect.sub at hs; have := S.hr; omega
  hc := by dsimp; unfold Rect.sub at hs; have := S.hc; omega

/-- Embed a cell of `R` back into `Fin m × Fin n`. -/
def Rect.embedCell {m n : ℕ} (R : Rect m n)
    (p : Fin (R.r2.val - R.r1.val + 1) × Fin (R.c2.val - R.c1.val + 1)) : Fin m × Fin n :=
  (⟨R.r1.val + p.1.val, by have := p.1.isLt; have := R.r2.isLt; omega⟩,
   ⟨R.c1.val + p.2.val, by have := p.2.isLt; have := R.c2.isLt; omega⟩)

lemma Rect.embedCell_mem {m n : ℕ} (R : Rect m n)
    (p : Fin (R.r2.val - R.r1.val + 1) × Fin (R.c2.val - R.c1.val + 1)) :
    R.memCell (R.embedCell p) := by
  dsimp [Rect.memCell, Rect.embedCell]
  have := p.1.isLt; have := p.2.isLt; have := R.hr; have := R.hc; omega

lemma Rect.restrictTo_isIsland {m n : ℕ} {f : Fin m × Fin n → ℕ} {R S : Rect m n}
    (hs : S.sub R) (hS : IsIsland f S) (hf : ∀ p, R.memCell p → 1 ≤ f p) :
    IsIsland (fun p => f (R.embedCell p) - 1) (R.restrictTo S hs) := by
  intro p hp q hnq ⟨r, hr, hadj⟩
  have hp' : S.memCell (R.embedCell p) := by
    dsimp [Rect.memCell, Rect.embedCell, Rect.restrictTo] at hp ⊢
    unfold Rect.sub at hs; have := S.hr; have := S.hc; omega
  have hnq' : ¬ S.memCell (R.embedCell q) := by
    intro hq'
    apply hnq
    dsimp [Rect.memCell, Rect.embedCell, Rect.restrictTo] at hq' ⊢
    unfold Rect.sub at hs; have := S.hr; have := S.hc; omega
  have hr' : S.memCell (R.embedCell r) := by
    dsimp [Rect.memCell, Rect.embedCell, Rect.restrictTo] at hr ⊢
    unfold Rect.sub at hs; have := S.hr; have := S.hc; omega
  have hadj' : IsAdj8 (R.embedCell r) (R.embedCell q) := by
    dsimp [IsAdj8, Rect.embedCell] at hadj ⊢; omega
  have hlt := hS (R.embedCell p) hp' (R.embedCell q) hnq' ⟨R.embedCell r, hr', hadj'⟩
  have hge := hf (R.embedCell q) (R.embedCell_mem q)
  dsimp only
  omega

/-- **Universal Finite-Range Upper Bound (Horváth 2013, Problem 10.1 — all `m, n, h ≥ 1`)**:
For every `h ≥ 1`, every `m, n ≥ 1`, and every height function `f : Fin m × Fin n → ℕ`
with values in `{1, ..., h}`:
1. `2 ^ h * ((islands f).card - 1) ≤ (2 ^ (h - 1) - 1) * (m + 1) * (n + 1)`
   (equivalently `|I(f)| ≤ 1 + ⌊(1/2 - 1/2^h)(m+1)(n+1)⌋`), and
2. `2 ^ (h + 1) * (islands f).card ≤ (2 ^ h - 1) * (m + 1) * (n + 1)`. -/
theorem finite_range_upper_bound :
    ∀ h : ℕ, 1 ≤ h →
    ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
    ∀ f : Fin m × Fin n → ℕ, (∀ p, 1 ≤ f p ∧ f p ≤ h) →
      2 ^ h * ((islands f).card - 1) ≤ (2 ^ (h - 1) - 1) * ((m + 1) * (n + 1)) ∧
      2 ^ (h + 1) * (islands f).card ≤ (2 ^ h - 1) * ((m + 1) * (n + 1)) := by
  intro h
  induction h with
  | zero => intro hh; omega
  | succ k ih =>
    intro _ m n hm hn f hf
    let B := fullRect hm hn
    have hB_mem : B ∈ islands f := mem_filter.mpr ⟨mem_univ _, fullRect_isIsland hm hn f⟩
    cases k with
    | zero =>
      -- h = 1: every cell has height 1, so only the full board is an island.
      have hcard : (islands f).card = 1 := by
        have heq : islands f = {B} := by
          ext R
          simp only [mem_singleton]
          constructor
          · intro hR
            by_contra hne
            have hI : IsIsland f R := (mem_filter.mp hR).2
            obtain ⟨z, _, hlt⟩ := island_strict_drop hI (fullRect_sub hm hn R) hne
            have h1 := hlt (R.r1, R.c1) R.topLeft_mem
            have hfz := hf z
            have hfr := hf (R.r1, R.c1)
            omega
          · rintro rfl; exact hB_mem
        rw [heq]; simp
      rw [hcard]
      have hA : 4 ≤ (m + 1) * (n + 1) := by nlinarith
      constructor <;> norm_num <;> omega
    | succ k' =>
      -- h = k' + 2 ≥ 2.
      let h' := k' + 1
      have hh' : 1 ≤ h' := by omega
      let I' := (islands f).erase B
      -- Maximal elements of I' under Rect.sub.
      let M := I'.filter (fun R => ∀ S ∈ I', R.sub S → S = R)
      have hM_sub_I' : M ⊆ I' := filter_subset _ _
      have hM_sub_I : M ⊆ islands f := hM_sub_I'.trans (erase_subset _ _)
      -- Every S ∈ I' is contained in some R ∈ M.
      have hcover : I' ⊆ M.biUnion (fun R => I'.filter (fun S => S.sub R)) := by
        intro S hS
        let above := I'.filter (fun R => S.sub R)
        have hne : above.Nonempty := ⟨S, mem_filter.mpr ⟨hS, Rect.sub_refl S⟩⟩
        obtain ⟨R, hRmem, hRmax⟩ := above.exists_max_image (fun R => R.gridVerts.card) hne
        have hRI' : R ∈ I' := (mem_filter.mp hRmem).1
        have hSR : S.sub R := (mem_filter.mp hRmem).2
        have hRM : R ∈ M := by
          refine mem_filter.mpr ⟨hRI', ?_⟩
          intro T hTI' hRT
          have hTmem : T ∈ above := mem_filter.mpr ⟨hTI', Rect.sub_trans hSR hRT⟩
          have hle : T.gridVerts.card ≤ R.gridVerts.card := hRmax T hTmem
          have hsubV : R.gridVerts ⊆ T.gridVerts := by
            intro p hp
            simp only [Rect.gridVerts, mem_filter, mem_univ, true_and] at hp ⊢
            unfold Rect.sub at hRT; omega
          have heqV : R.gridVerts = T.gridVerts := eq_of_subset_of_card_le hsubV hle
          have heqO : R.oddVerts = T.oddVerts := by simp [Rect.oddVerts, heqV]
          exact (oddVerts_injective heqO).symm
        exact mem_biUnion.mpr ⟨R, hRM, mem_filter.mpr ⟨hS, hSR⟩⟩
      -- Distinct elements of M are pairwise 8-distant, so their grid-vertex sets are pairwise disjoint.
      have hM_disj : Set.PairwiseDisjoint (M : Set (Rect m n)) Rect.gridVerts := by
        intro R₁ hR₁ R₂ hR₂ hne
        have h1 := mem_filter.mp hR₁
        have h2 := mem_filter.mp hR₂
        have hI1 : IsIsland f R₁ := (mem_filter.mp (hM_sub_I hR₁)).2
        have hI2 : IsIsland f R₂ := (mem_filter.mp (hM_sub_I hR₂)).2
        rcases island_trichotomy hI1 hI2 with hs | hs | hd
        · exact absurd (h1.2 R₂ h2.1 hs).symm hne
        · exact absurd (h2.2 R₁ h1.1 hs) hne
        · exact gridVerts_disjoint_of_distant hd
      -- For each R ∈ M, all cells of R have height ≥ 2, so shifting by -1 gives height in [1, h'].
      have hsub_bound : ∀ R ∈ M,
          2 ^ (h' + 1) * (I'.filter (fun S => S.sub R)).card ≤ (2 ^ h' - 1) * R.gridVerts.card := by
        intro R hRM
        have hRI' : R ∈ I' := hM_sub_I' hRM
        have hRI : IsIsland f R := (mem_filter.mp (erase_subset _ _ hRI')).2
        have hRneB : R ≠ B := (mem_erase.mp hRI').1
        obtain ⟨z, _, hzlt⟩ := island_strict_drop hRI (fullRect_sub hm hn R) hRneB
        have hRge2 : ∀ p, R.memCell p → 2 ≤ f p := by
          intro p hp
          have := hzlt p hp
          have := (hf z).1
          omega
        let mR := R.r2.val - R.r1.val + 1
        let nR := R.c2.val - R.c1.val + 1
        let fR : Fin mR × Fin nR → ℕ := fun p => f (R.embedCell p) - 1
        have hfR : ∀ p, 1 ≤ fR p ∧ fR p ≤ h' := by
          intro p
          have h2 := hRge2 (R.embedCell p) (R.embedCell_mem p)
          have hhi := (hf (R.embedCell p)).2
          dsimp [fR, h']
          omega
        have hIH := (ih hh' (by dsimp [mR]; omega) (by dsimp [nR]; omega) fR hfR).2
        -- Inject `I'.filter (·.sub R)` into `islands fR`.
        let SubR := I'.filter (fun S => S.sub R)
        have hcard_le : SubR.card ≤ (islands fR).card := by
          have hinj : ∀ S₁ (h1 : S₁ ∈ SubR), ∀ S₂ (h2 : S₂ ∈ SubR),
              R.restrictTo S₁ (mem_filter.mp h1).2 =
              R.restrictTo S₂ (mem_filter.mp h2).2 → S₁ = S₂ := by
            intro S₁ h1 S₂ h2 heq
            have hs1 := (mem_filter.mp h1).2
            have hs2 := (mem_filter.mp h2).2
            have hr1 := congrArg (fun T => T.r1.val) heq
            have hr2 := congrArg (fun T => T.r2.val) heq
            have hc1 := congrArg (fun T => T.c1.val) heq
            have hc2 := congrArg (fun T => T.c2.val) heq
            dsimp [Rect.restrictTo] at hr1 hr2 hc1 hc2
            unfold Rect.sub at hs1 hs2
            have := S₁.hr; have := S₂.hr; have := S₁.hc; have := S₂.hc
            ext <;> omega
          have hmap : SubR.card = (SubR.attach.image
              (fun x => R.restrictTo x.1 (mem_filter.mp (show x.1 ∈ I'.filter (fun S => S.sub R) from x.2)).2)).card := by
            rw [card_image_of_injective]
            · exact card_attach.symm
            · intro a b hab
              exact Subtype.ext (hinj a.1 a.2 b.1 b.2 hab)
          rw [hmap]
          refine card_le_card ?_
          intro T hT
          obtain ⟨⟨S, hS⟩, _, rfl⟩ := mem_image.mp hT
          have hSI : IsIsland f S := (mem_filter.mp (erase_subset _ _ (mem_filter.mp hS).1)).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          exact Rect.restrictTo_isIsland (mem_filter.mp hS).2 hSI (fun p hp => by have := hRge2 p hp; omega)
        have hgrid : (mR + 1) * (nR + 1) = R.gridVerts.card := by
          dsimp [mR, nR]; rw [card_gridVerts]
        rw [hgrid] at hIH
        exact (Nat.mul_le_mul_left _ hcard_le).trans hIH
      -- Sum over all R ∈ M.
      have hI'_card_eq : I'.card = (islands f).card - 1 := card_erase_of_mem hB_mem
      have hI'_le : I'.card ≤ ∑ R ∈ M, (I'.filter (fun S => S.sub R)).card :=
        (card_le_card hcover).trans card_biUnion_le
      have hsum_grid : ∑ R ∈ M, R.gridVerts.card ≤ (m + 1) * (n + 1) := by
        rw [← card_biUnion hM_disj]
        calc (M.biUnion Rect.gridVerts).card ≤ (Finset.univ : Finset (Grid m n)).card :=
              card_le_card (subset_univ _)
          _ = (m + 1) * (n + 1) := by simp [Fintype.card_prod]
      have hpart1 : 2 ^ (h' + 1) * ((islands f).card - 1) ≤ (2 ^ h' - 1) * ((m + 1) * (n + 1)) := by
        rw [← hI'_card_eq]
        calc 2 ^ (h' + 1) * I'.card
            ≤ 2 ^ (h' + 1) * ∑ R ∈ M, (I'.filter (fun S => S.sub R)).card :=
              Nat.mul_le_mul_left _ hI'_le
          _ = ∑ R ∈ M, 2 ^ (h' + 1) * (I'.filter (fun S => S.sub R)).card := mul_sum _ _ _
          _ ≤ ∑ R ∈ M, (2 ^ h' - 1) * R.gridVerts.card := sum_le_sum hsub_bound
          _ = (2 ^ h' - 1) * ∑ R ∈ M, R.gridVerts.card := (mul_sum _ _ _).symm
          _ ≤ (2 ^ h' - 1) * ((m + 1) * (n + 1)) := Nat.mul_le_mul_left _ hsum_grid
      -- Deduce Part 2 by splitting on whether `(m + 1) * (n + 1) ≥ 2 ^ (h' + 2)`.
      have hpart2 : 2 ^ (h' + 2) * (islands f).card ≤ (2 ^ (h' + 1) - 1) * ((m + 1) * (n + 1)) := by
        let A := (m + 1) * (n + 1)
        have hIpos : 1 ≤ (islands f).card := Finset.card_pos.mpr ⟨B, hB_mem⟩
        have hp1 : 1 ≤ 2 ^ h' := Nat.one_le_two_pow
        have hp2 : 2 ^ (h' + 1) = 2 * 2 ^ h' := by rw [pow_succ, mul_comm]
        have hp3 : 2 ^ (h' + 2) = 2 * 2 ^ (h' + 1) := by rw [pow_succ, mul_comm]
        by_cases hA : 2 ^ (h' + 2) ≤ A
        · have hmul2 : 2 ^ (h' + 2) * ((islands f).card - 1) ≤ 2 * (2 ^ h' - 1) * A := by
            rw [hp3, mul_assoc, mul_assoc]
            exact Nat.mul_le_mul_left 2 hpart1
          have hsub_add : 2 ^ (h' + 2) * (islands f).card =
              2 ^ (h' + 2) * ((islands f).card - 1) + 2 ^ (h' + 2) := by
            conv_lhs => rw [← Nat.sub_add_cancel hIpos]
            rw [Nat.mul_add, mul_one]
          have hcoef : 2 * (2 ^ h' - 1) * A + A = (2 ^ (h' + 1) - 1) * A := by
            have : 2 * (2 ^ h' - 1) + 1 = 2 ^ (h' + 1) - 1 := by omega
            calc 2 * (2 ^ h' - 1) * A + A = (2 * (2 ^ h' - 1) + 1) * A := by ring
              _ = (2 ^ (h' + 1) - 1) * A := by rw [this]
          dsimp [A] at hmul2 hA hcoef
          omega
        · -- Case A < 2^(h' + 2): use Czédli's unconditional bound!
          have hCz : 2 * ((islands f).card + 1) ≤ A := czedli_mul_bound hm hn f
          have hCz' : 2 ^ (h' + 2) * (islands f).card + 2 ^ (h' + 2) ≤ 2 ^ (h' + 1) * A := by
            have h1 : 2 ^ (h' + 1) * (2 * ((islands f).card + 1)) ≤ 2 ^ (h' + 1) * A :=
              Nat.mul_le_mul_left _ hCz
            have h2 : 2 ^ (h' + 1) * (2 * ((islands f).card + 1)) =
                2 ^ (h' + 2) * (islands f).card + 2 ^ (h' + 2) := by
              rw [hp3]; ring
            omega
          have hcoef : (2 ^ (h' + 1) - 1) * A + A = 2 ^ (h' + 1) * A := by
            have hge1 : 1 ≤ 2 ^ (h' + 1) := Nat.one_le_two_pow
            calc (2 ^ (h' + 1) - 1) * A + A = (2 ^ (h' + 1) - 1 + 1) * A := by ring
              _ = 2 ^ (h' + 1) * A := by rw [Nat.sub_add_cancel hge1]
          dsimp [A] at hA hCz' hcoef
          omega
      exact ⟨by simpa [h'] using hpart1, by simpa [h'] using hpart2⟩

/-! ### Part 4B: Exact Formula for `h = 2` on All Boards `(m, n) ≠ (1, 1)` -/

/-- Exact formula for `h = 2` (heights in `{1, 2}`):
1. Upper bound: `|I(f)| ≤ 1 + ((m + 1) / 2) * ((n + 1) / 2)` for every `f : Fin m × Fin n → {1, 2}`.
2. Attainment: for every `(m, n) ≠ (1, 1)`, there exists `f` achieving exact equality. -/
theorem exact_h2_upper {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Fin m × Fin n → ℕ) (hf : ∀ p, 1 ≤ f p ∧ f p ≤ 2) :
    (islands f).card ≤ 1 + ((m + 1) / 2) * ((n + 1) / 2) := by
  let B := fullRect hm hn
  let I' := (islands f).erase B
  have hB_mem : B ∈ islands f := mem_filter.mpr ⟨mem_univ _, fullRect_isIsland hm hn f⟩
  -- Every proper island has all cells of height 2, so no two proper islands can be nested.
  have hge2 : ∀ R ∈ I', ∀ p, R.memCell p → f p = 2 := by
    intro R hR p hp
    have hRI : IsIsland f R := (mem_filter.mp (erase_subset _ _ hR)).2
    have hne : R ≠ B := (mem_erase.mp hR).1
    obtain ⟨z, _, hlt⟩ := island_strict_drop hRI (fullRect_sub hm hn R) hne
    have := hlt p hp; have := (hf z).1; have := (hf p).2; omega
  -- Map each proper island R to `(R.r1.val / 2, R.c1.val / 2)` in `Fin ((m+1)/2) × Fin ((n+1)/2)`.
  let φ : Rect m n → Fin ((m + 1) / 2) × Fin ((n + 1) / 2) := fun R =>
    (⟨R.r1.val / 2, by have := R.r1.isLt; omega⟩,
     ⟨R.c1.val / 2, by have := R.c1.isLt; omega⟩)
  have hinj : Set.InjOn φ (I' : Set (Rect m n)) := by
    intro R₁ hR₁ R₂ hR₂ heq
    by_contra hne
    have hI1 : IsIsland f R₁ := (mem_filter.mp (erase_subset _ _ hR₁)).2
    have hI2 : IsIsland f R₂ := (mem_filter.mp (erase_subset _ _ hR₂)).2
    rcases island_trichotomy hI1 hI2 with hs | hs | hd
    · obtain ⟨z, hz2, hlt⟩ := island_strict_drop hI1 hs hne
      have h1 := hlt (R₁.r1, R₁.c1) R₁.topLeft_mem
      have h2 := hge2 R₂ hR₂ z hz2
      have h3 := hge2 R₁ hR₁ (R₁.r1, R₁.c1) R₁.topLeft_mem
      omega
    · obtain ⟨z, hz1, hlt⟩ := island_strict_drop hI2 hs (Ne.symm hne)
      have h1 := hlt (R₂.r1, R₂.c1) R₂.topLeft_mem
      have h2 := hge2 R₁ hR₁ z hz1
      have h3 := hge2 R₂ hR₂ (R₂.r1, R₂.c1) R₂.topLeft_mem
      omega
    · have hr := congrArg (fun q => q.1.val) heq
      have hc := congrArg (fun q => q.2.val) heq
      dsimp [φ] at hr hc
      have hadj : IsAdj8 (R₁.r1, R₁.c1) (R₂.r1, R₂.c1) := by dsimp [IsAdj8]; omega
      exact hd (R₁.r1, R₁.c1) R₁.topLeft_mem (R₂.r1, R₂.c1) R₂.topLeft_mem hadj
  have hI'_le : I'.card ≤ ((m + 1) / 2) * ((n + 1) / 2) := by
    calc I'.card = (I'.image φ).card := (card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin ((m + 1) / 2) × Fin ((n + 1) / 2))).card :=
            card_le_card (subset_univ _)
      _ = ((m + 1) / 2) * ((n + 1) / 2) := by simp [Fintype.card_prod]
  have hcard : I'.card + 1 = (islands f).card := card_erase_add_one hB_mem
  omega

theorem exact_h2_attained {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne11 : ¬ (m = 1 ∧ n = 1)) :
    ∃ f : Fin m × Fin n → ℕ, (∀ p, 1 ≤ f p ∧ f p ≤ 2) ∧
      (islands f).card = 1 + ((m + 1) / 2) * ((n + 1) / 2) := by
  let f : Fin m × Fin n → ℕ := fun p => if p.1.val % 2 = 0 ∧ p.2.val % 2 = 0 then 2 else 1
  have hf : ∀ p, 1 ≤ f p ∧ f p ≤ 2 := by
    intro p; dsimp [f]; split_ifs <;> omega
  refine ⟨f, hf, le_antisymm (exact_h2_upper hm hn f hf) ?_⟩
  let B := fullRect hm hn
  let peaks : Finset (Rect m n) :=
    (Finset.univ : Finset (Fin ((m + 1) / 2) × Fin ((n + 1) / 2))).image (fun ij =>
      ⟨⟨2 * ij.1.val, by have := ij.1.isLt; omega⟩,
       ⟨2 * ij.1.val, by have := ij.1.isLt; omega⟩,
       ⟨2 * ij.2.val, by have := ij.2.isLt; omega⟩,
       ⟨2 * ij.2.val, by have := ij.2.isLt; omega⟩, le_rfl, le_rfl⟩)
  have hpeaks_card : peaks.card = ((m + 1) / 2) * ((n + 1) / 2) := by
    rw [card_image_of_injective]
    · simp [Fintype.card_prod]
    · intro a b hab
      have h1 := congrArg (fun R => R.r1.val) hab
      have h2 := congrArg (fun R => R.c1.val) hab
      dsimp at h1 h2
      ext <;> omega
  have hB_not : B ∉ peaks := by
    intro hmem
    obtain ⟨ij, _, heq⟩ := mem_image.mp hmem
    have h1 := congrArg (fun R => R.r1.val) heq
    have h2 := congrArg (fun R => R.r2.val) heq
    have h3 := congrArg (fun R => R.c1.val) heq
    have h4 := congrArg (fun R => R.c2.val) heq
    dsimp [B, fullRect] at h1 h2 h3 h4
    omega
  have hsub : insert B peaks ⊆ islands f := by
    intro R hR
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hR with rfl | hP
    · exact fullRect_isIsland hm hn f
    · obtain ⟨ij, _, rfl⟩ := mem_image.mp hP
      intro p hp q hnq ⟨r, hr, hadj⟩
      dsimp [Rect.memCell] at hp hr
      have hp1 : p.1.val = 2 * ij.1.val := by omega
      have hp2 : p.2.val = 2 * ij.2.val := by omega
      have hr1 : r.1.val = 2 * ij.1.val := by omega
      have hr2 : r.2.val = 2 * ij.2.val := by omega
      have hfp : f p = 2 := by dsimp [f]; rw [if_pos ⟨by omega, by omega⟩]
      have hfq : f q = 1 := by
        dsimp [f]
        rw [if_neg]
        intro ⟨hq1, hq2⟩
        apply hnq
        dsimp [Rect.memCell]
        dsimp [IsAdj8] at hadj
        omega
      omega
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hB_not, hpeaks_card] at hle
  omega

/-! ### Part 4C: Constructive Exact Solution for All `m = 2^a - 1`, `h ≥ a + 1`, `n ≥ 1` -/

/-- A certified island configuration on `m × n` with heights in `[lo, hi]`
and at least `cnt` distinct islands. -/
structure CertConfig (m n lo hi : ℕ) where
  f : Fin m × Fin n → ℕ
  S : Finset (Rect m n)
  hlo : ∀ p, lo ≤ f p
  hhi : ∀ p, f p ≤ hi
  hS : ∀ R ∈ S, IsIsland f R

/-- Base `1 × 1` configuration with 1 island at height `lo`. -/
def certOne (lo hi : ℕ) (h : lo ≤ hi) : CertConfig 1 1 lo hi where
  f := fun _ => lo
  S := {fullRect le_rfl le_rfl}
  hlo := fun _ => le_rfl
  hhi := fun _ => h
  hS := fun R hR => by rw [mem_singleton.mp hR]; exact fullRect_isIsland le_rfl le_rfl _

/-- Cast a rectangle across equal board dimensions without dependent elimination overhead. -/
def Rect.cast {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (R : Rect m n) : Rect m' n' :=
  ⟨R.r1.cast hm, R.r2.cast hm, R.c1.cast hn, R.c2.cast hn, by simpa using R.hr, by simpa using R.hc⟩

lemma Rect.cast_injective {m m' n n' : ℕ} (hm : m = m') (hn : n = n') :
    Function.Injective (Rect.cast (m := m) (m' := m') (n := n) (n' := n') hm hn) := by
  intro a b h
  have h1 := congrArg (fun R => R.r1.val) h
  have h2 := congrArg (fun R => R.r2.val) h
  have h3 := congrArg (fun R => R.c1.val) h
  have h4 := congrArg (fun R => R.c2.val) h
  dsimp [Rect.cast] at h1 h2 h3 h4
  ext <;> omega

/-- Cast a `CertConfig` across equal board dimensions. -/
def CertConfig.cast {m m' n n' lo hi : ℕ} (hm : m = m') (hn : n = n')
    (C : CertConfig m n lo hi) : CertConfig m' n' lo hi where
  f := fun p => C.f (p.1.cast hm.symm, p.2.cast hn.symm)
  S := C.S.image (Rect.cast hm hn)
  hlo := fun p => C.hlo _
  hhi := fun p => C.hhi _
  hS := by
    intro R hR
    obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hR
    intro p hp q hnq ⟨r, hr, hadj⟩
    refine C.hS R₀ hR₀ (p.1.cast hm.symm, p.2.cast hn.symm)
      (by dsimp [Rect.memCell, Rect.cast] at hp ⊢; omega)
      (q.1.cast hm.symm, q.2.cast hn.symm) ?_
      ⟨(r.1.cast hm.symm, r.2.cast hn.symm),
       by dsimp [Rect.memCell, Rect.cast] at hr ⊢; omega,
       by dsimp [IsAdj8] at hadj ⊢; omega⟩
    intro hq0; apply hnq; dsimp [Rect.memCell, Rect.cast] at hq0 ⊢; omega

lemma CertConfig.cast_card {m m' n n' lo hi : ℕ} (hm : m = m') (hn : n = n')
    (C : CertConfig m n lo hi) : (C.cast hm hn).S.card = C.S.card :=
  card_image_of_injective _ (Rect.cast_injective hm hn)

lemma CertConfig.cast_strict {m m' n n' lo hi : ℕ} (hm : m = m') (hn : n = n')
    (C : CertConfig m n lo hi)
    (hs : ∀ R ∈ C.S, ∀ p, R.memCell p → lo < C.f p) :
    ∀ R ∈ (C.cast hm hn).S, ∀ p, R.memCell p → lo < (C.cast hm hn).f p := by
  intro R hR p hp
  obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hR
  exact hs R₀ hR₀ (p.1.cast hm.symm, p.2.cast hn.symm)
    (by dsimp [Rect.memCell, Rect.cast] at hp ⊢; omega)

lemma CertConfig.cast_ne_fullRect {m m' n n' lo hi : ℕ} (hm : m = m') (hn : n = n')
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hm1' : 1 ≤ m') (hn1' : 1 ≤ n')
    (C : CertConfig m n lo hi) (hne : ∀ R ∈ C.S, R ≠ fullRect hm1 hn1) :
    ∀ R ∈ (C.cast hm hn).S, R ≠ fullRect hm1' hn1' := by
  intro R hR heq
  obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hR
  apply hne R₀ hR₀
  have h1 := congrArg (fun T => T.r1.val) heq
  have h2 := congrArg (fun T => T.r2.val) heq
  have h3 := congrArg (fun T => T.c1.val) heq
  have h4 := congrArg (fun T => T.c2.val) heq
  dsimp [Rect.cast, fullRect] at h1 h2 h3 h4
  ext <;> dsimp [fullRect] <;> omega

/-- Base `1 × 2` configuration with 2 islands using heights `lo` and `lo + 1`. -/
def certOneTwo (lo hi : ℕ) (h : lo + 1 ≤ hi) : CertConfig 1 2 lo hi where
  f := fun p => if p.2.val = 0 then lo + 1 else lo
  S := {fullRect le_rfl (by omega), ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, le_rfl, le_rfl⟩}
  hlo := fun p => by split_ifs <;> omega
  hhi := fun p => by split_ifs <;> omega
  hS := by
    intro R hR
    rcases mem_insert.mp hR with rfl | h2
    · exact fullRect_isIsland le_rfl (by omega) _
    · rw [mem_singleton.mp h2]
      intro p hp q hnq _
      dsimp [Rect.memCell] at hp hnq
      have hp0 : p.2.val = 0 := by omega
      have hq0 : q.2.val ≠ 0 := by intro heq; apply hnq; omega
      dsimp only; rw [if_pos hp0, if_neg hq0]; omega

lemma certOneTwo_card (lo hi : ℕ) (h : lo + 1 ≤ hi) : (certOneTwo lo hi h).S.card = 2 := by
  dsimp [certOneTwo]
  rw [card_pair]
  intro heq
  have := congrArg (fun R => R.c2.val) heq
  dsimp [fullRect] at this
  omega

/-- Glue two configurations vertically across a separating barrier row of height `lo`:
`(m₁ × n) + (1 × n barrier) + (m₂ × n) → ((m₁ + 1 + m₂) × n)` with `1 + |S₁| + |S₂|` islands. -/
def glueVert {m₁ m₂ n lo hi : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hn : 1 ≤ n)
    (C₁ : CertConfig m₁ n (lo + 1) hi) (C₂ : CertConfig m₂ n (lo + 1) hi) :
    CertConfig (m₁ + 1 + m₂) n lo hi := by
  let M := m₁ + 1 + m₂
  let f : Fin M × Fin n → ℕ := fun p =>
    if h1 : p.1.val < m₁ then C₁.f (⟨p.1.val, h1⟩, p.2)
    else if h2 : p.1.val = m₁ then lo
    else C₂.f (⟨p.1.val - (m₁ + 1), by have := p.1.isLt; omega⟩, p.2)
  let lift₁ : Rect m₁ n → Rect M n := fun R =>
    ⟨⟨R.r1.val, by have := R.r1.isLt; omega⟩, ⟨R.r2.val, by have := R.r2.isLt; omega⟩,
     R.c1, R.c2, R.hr, R.hc⟩
  let lift₂ : Rect m₂ n → Rect M n := fun R =>
    ⟨⟨R.r1.val + m₁ + 1, by have := R.r1.isLt; omega⟩,
     ⟨R.r2.val + m₁ + 1, by have := R.r2.isLt; omega⟩,
     R.c1, R.c2, by dsimp; have := R.hr; omega, R.hc⟩
  let B : Rect M n := fullRect (by omega) hn
  refine ⟨f, insert B (C₁.S.image lift₁ ∪ C₂.S.image lift₂), ?_, ?_, ?_⟩
  · intro p; dsimp [f]
    split_ifs with h1 h2
    · have := C₁.hlo (⟨p.1.val, h1⟩, p.2); omega
    · exact le_rfl
    · have := C₂.hlo (⟨p.1.val - (m₁ + 1), by have := p.1.isLt; omega⟩, p.2); omega
  · intro p; dsimp [f]
    split_ifs with h1 h2
    · exact C₁.hhi _
    · have := C₁.hlo (⟨0, hm₁⟩, ⟨0, hn⟩); have := C₁.hhi (⟨0, hm₁⟩, ⟨0, hn⟩); omega
    · exact C₂.hhi _
  · intro R hR
    rcases mem_insert.mp hR with rfl | hU
    · exact fullRect_isIsland (by omega) hn f
    · rcases mem_union.mp hU with hL1 | hL2
      · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hL1
        intro p hp q hnq ⟨r, hr, hadj⟩
        dsimp [Rect.memCell, lift₁] at hp hr
        have hp_lt : p.1.val < m₁ := by have := R₀.r2.isLt; omega
        have hr_lt : r.1.val < m₁ := by have := R₀.r2.isLt; omega
        have hfp : f p = C₁.f (⟨p.1.val, hp_lt⟩, p.2) := by dsimp [f]; rw [dif_pos hp_lt]
        have hq_le : q.1.val ≤ m₁ := by dsimp [IsAdj8] at hadj; omega
        by_cases hq_lt : q.1.val < m₁
        · have hfq : f q = C₁.f (⟨q.1.val, hq_lt⟩, q.2) := by dsimp [f]; rw [dif_pos hq_lt]
          rw [hfp, hfq]
          refine C₁.hS R₀ hR₀ (⟨p.1.val, hp_lt⟩, p.2) hp (⟨q.1.val, hq_lt⟩, q.2) ?_
            ⟨(⟨r.1.val, hr_lt⟩, r.2), hr, hadj⟩
          intro hq0; exact hnq hq0
        · have hq_eq : q.1.val = m₁ := by omega
          have hfq : f q = lo := by dsimp [f]; rw [dif_neg hq_lt, if_pos hq_eq]
          rw [hfp, hfq]
          have := C₁.hlo (⟨p.1.val, hp_lt⟩, p.2); omega
      · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hL2
        intro p hp q hnq ⟨r, hr, hadj⟩
        dsimp [Rect.memCell, lift₂] at hp hr
        have hp_gt : m₁ + 1 ≤ p.1.val := by omega
        have hr_gt : m₁ + 1 ≤ r.1.val := by omega
        have hfp : f p = C₂.f (⟨p.1.val - (m₁ + 1), by have := p.1.isLt; omega⟩, p.2) := by
          dsimp [f]; rw [dif_neg (by omega), if_neg (by omega)]
        have hq_ge : m₁ ≤ q.1.val := by dsimp [IsAdj8] at hadj; omega
        by_cases hq_eq : q.1.val = m₁
        · have hfq : f q = lo := by dsimp [f]; rw [dif_neg (by omega), if_pos hq_eq]
          rw [hfp, hfq]
          have := C₂.hlo (⟨p.1.val - (m₁ + 1), by have := p.1.isLt; omega⟩, p.2); omega
        · have hq_gt : m₁ + 1 ≤ q.1.val := by omega
          have hfq : f q = C₂.f (⟨q.1.val - (m₁ + 1), by have := q.1.isLt; omega⟩, q.2) := by
            dsimp [f]; rw [dif_neg (by omega), if_neg hq_eq]
          rw [hfp, hfq]
          refine C₂.hS R₀ hR₀ (⟨p.1.val - (m₁ + 1), by have := p.1.isLt; omega⟩, p.2)
            (by dsimp [Rect.memCell]; omega)
            (⟨q.1.val - (m₁ + 1), by have := q.1.isLt; omega⟩, q.2) ?_
            ⟨(⟨r.1.val - (m₁ + 1), by have := r.1.isLt; omega⟩, r.2),
             by dsimp [Rect.memCell]; omega, by dsimp [IsAdj8] at hadj ⊢; omega⟩
          intro hq0; apply hnq; dsimp [Rect.memCell, lift₂] at hq0 ⊢; omega

lemma glueVert_card {m₁ m₂ n lo hi : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hn : 1 ≤ n)
    (C₁ : CertConfig m₁ n (lo + 1) hi) (C₂ : CertConfig m₂ n (lo + 1) hi) :
    (glueVert hm₁ hm₂ hn C₁ C₂).S.card = 1 + C₁.S.card + C₂.S.card := by
  dsimp [glueVert]
  have hinj1 : Function.Injective (fun R : Rect m₁ n =>
      (⟨⟨R.r1.val, by have := R.r1.isLt; omega⟩, ⟨R.r2.val, by have := R.r2.isLt; omega⟩,
        R.c1, R.c2, R.hr, R.hc⟩ : Rect (m₁ + 1 + m₂) n)) := by
    intro a b h
    have h1 := congrArg (fun R => R.r1.val) h
    have h2 := congrArg (fun R => R.r2.val) h
    have h3 := congrArg (fun R => R.c1.val) h
    have h4 := congrArg (fun R => R.c2.val) h
    ext <;> simpa using ‹_›
  have hinj2 : Function.Injective (fun R : Rect m₂ n =>
      (⟨⟨R.r1.val + m₁ + 1, by have := R.r1.isLt; omega⟩,
        ⟨R.r2.val + m₁ + 1, by have := R.r2.isLt; omega⟩,
        R.c1, R.c2, by dsimp; have := R.hr; omega, R.hc⟩ : Rect (m₁ + 1 + m₂) n)) := by
    intro a b h
    have h1 := congrArg (fun R => R.r1.val) h
    have h2 := congrArg (fun R => R.r2.val) h
    have h3 := congrArg (fun R => R.c1.val) h
    have h4 := congrArg (fun R => R.c2.val) h
    dsimp at h1 h2 h3 h4
    ext <;> omega
  have hdisj : Disjoint
      (C₁.S.image (fun R : Rect m₁ n =>
        (⟨⟨R.r1.val, by have := R.r1.isLt; omega⟩, ⟨R.r2.val, by have := R.r2.isLt; omega⟩,
          R.c1, R.c2, R.hr, R.hc⟩ : Rect (m₁ + 1 + m₂) n)))
      (C₂.S.image (fun R : Rect m₂ n =>
        (⟨⟨R.r1.val + m₁ + 1, by have := R.r1.isLt; omega⟩,
          ⟨R.r2.val + m₁ + 1, by have := R.r2.isLt; omega⟩,
          R.c1, R.c2, by dsimp; have := R.hr; omega, R.hc⟩ : Rect (m₁ + 1 + m₂) n))) := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    obtain ⟨R₁, _, rfl⟩ := mem_image.mp h1
    obtain ⟨R₂, _, heq⟩ := mem_image.mp h2
    have hr := congrArg (fun T => T.r1.val) heq
    have := R₁.r1.isLt
    dsimp at hr; omega
  have hBnot : fullRect (m := m₁ + 1 + m₂) (n := n) (by omega) hn ∉
      (C₁.S.image (fun R : Rect m₁ n =>
        (⟨⟨R.r1.val, by have := R.r1.isLt; omega⟩, ⟨R.r2.val, by have := R.r2.isLt; omega⟩,
          R.c1, R.c2, R.hr, R.hc⟩ : Rect (m₁ + 1 + m₂) n)) ∪
       C₂.S.image (fun R : Rect m₂ n =>
        (⟨⟨R.r1.val + m₁ + 1, by have := R.r1.isLt; omega⟩,
          ⟨R.r2.val + m₁ + 1, by have := R.r2.isLt; omega⟩,
          R.c1, R.c2, by dsimp; have := R.hr; omega, R.hc⟩ : Rect (m₁ + 1 + m₂) n))) := by
    intro hmem
    rcases mem_union.mp hmem with h1 | h2
    · obtain ⟨R₁, _, heq⟩ := mem_image.mp h1
      have hr2 := congrArg (fun T => T.r2.val) heq
      have := R₁.r2.isLt
      dsimp [fullRect] at hr2; omega
    · obtain ⟨R₂, _, heq⟩ := mem_image.mp h2
      have hr1 := congrArg (fun T => T.r1.val) heq
      dsimp [fullRect] at hr1; omega
  rw [card_insert_of_notMem hBnot, card_union_of_disjoint hdisj,
    card_image_of_injective _ hinj1, card_image_of_injective _ hinj2]
  omega

/-- Glue two configurations horizontally across a separating barrier column of height `lo`:
`(m × n₁) + (m × 1 barrier) + (m × n₂) → (m × (n₁ + 1 + n₂))` with `|S₁| + |S₂|` proper
islands (excluding the full board) when `includeRoot = false`, or `1 + |S₁| + |S₂|` when `true`. -/
def glueHorizCore {m n₁ n₂ lo hi : ℕ} (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (C₁ : CertConfig m n₁ lo hi) (C₂ : CertConfig m n₂ lo hi)
    (h1strict : ∀ R ∈ C₁.S, ∀ p, R.memCell p → lo < C₁.f p)
    (h2strict : ∀ R ∈ C₂.S, ∀ p, R.memCell p → lo < C₂.f p) :
    { C : CertConfig m (n₁ + 1 + n₂) lo hi //
        C.S.card = C₁.S.card + C₂.S.card ∧
        (∀ R ∈ C.S, ∀ p, R.memCell p → lo < C.f p) ∧
        (∀ R ∈ C.S, R ≠ fullRect hm (by omega)) } := by
  let N := n₁ + 1 + n₂
  let f : Fin m × Fin N → ℕ := fun p =>
    if h1 : p.2.val < n₁ then C₁.f (p.1, ⟨p.2.val, h1⟩)
    else if h2 : p.2.val = n₁ then lo
    else C₂.f (p.1, ⟨p.2.val - (n₁ + 1), by have := p.2.isLt; omega⟩)
  let lift₁ : Rect m n₁ → Rect m N := fun R =>
    ⟨R.r1, R.r2, ⟨R.c1.val, by have := R.c1.isLt; omega⟩,
     ⟨R.c2.val, by have := R.c2.isLt; omega⟩, R.hr, R.hc⟩
  let lift₂ : Rect m n₂ → Rect m N := fun R =>
    ⟨R.r1, R.r2, ⟨R.c1.val + n₁ + 1, by have := R.c1.isLt; omega⟩,
     ⟨R.c2.val + n₁ + 1, by have := R.c2.isLt; omega⟩, R.hr, by dsimp; have := R.hc; omega⟩
  have hlo_hi : lo ≤ hi := (C₁.hlo (⟨0, hm⟩, ⟨0, hn₁⟩)).trans (C₁.hhi _)
  let C : CertConfig m N lo hi :=
    { f := f
      S := C₁.S.image lift₁ ∪ C₂.S.image lift₂
      hlo := fun p => by
        dsimp [f]
        split_ifs with h1 h2
        · exact C₁.hlo _
        · exact le_rfl
        · exact C₂.hlo _
      hhi := fun p => by
        dsimp [f]
        split_ifs with h1 h2
        · exact C₁.hhi _
        · exact hlo_hi
        · exact C₂.hhi _
      hS := by
        intro R hR
        rcases mem_union.mp hR with hL1 | hL2
        · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hL1
          intro p hp q hnq ⟨r, hr, hadj⟩
          dsimp [Rect.memCell, lift₁] at hp hr
          have hp_lt : p.2.val < n₁ := by have := R₀.c2.isLt; omega
          have hr_lt : r.2.val < n₁ := by have := R₀.c2.isLt; omega
          have hfp : f p = C₁.f (p.1, ⟨p.2.val, hp_lt⟩) := by dsimp [f]; rw [dif_pos hp_lt]
          have hq_le : q.2.val ≤ n₁ := by dsimp [IsAdj8] at hadj; omega
          by_cases hq_lt : q.2.val < n₁
          · have hfq : f q = C₁.f (q.1, ⟨q.2.val, hq_lt⟩) := by dsimp [f]; rw [dif_pos hq_lt]
            rw [hfp, hfq]
            refine C₁.hS R₀ hR₀ (p.1, ⟨p.2.val, hp_lt⟩) hp (q.1, ⟨q.2.val, hq_lt⟩) ?_
              ⟨(r.1, ⟨r.2.val, hr_lt⟩), hr, hadj⟩
            intro hq0; exact hnq hq0
          · have hq_eq : q.2.val = n₁ := by omega
            have hfq : f q = lo := by dsimp [f]; rw [dif_neg hq_lt, if_pos hq_eq]
            rw [hfp, hfq]
            exact h1strict R₀ hR₀ (p.1, ⟨p.2.val, hp_lt⟩) hp
        · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hL2
          intro p hp q hnq ⟨r, hr, hadj⟩
          dsimp [Rect.memCell, lift₂] at hp hr
          have hp_gt : n₁ + 1 ≤ p.2.val := by omega
          have hr_gt : n₁ + 1 ≤ r.2.val := by omega
          have hfp : f p = C₂.f (p.1, ⟨p.2.val - (n₁ + 1), by have := p.2.isLt; omega⟩) := by
            dsimp [f]; rw [dif_neg (by omega), if_neg (by omega)]
          have hq_ge : n₁ ≤ q.2.val := by dsimp [IsAdj8] at hadj; omega
          by_cases hq_eq : q.2.val = n₁
          · have hfq : f q = lo := by dsimp [f]; rw [dif_neg (by omega), if_pos hq_eq]
            rw [hfp, hfq]
            exact h2strict R₀ hR₀ (p.1, ⟨p.2.val - (n₁ + 1), by have := p.2.isLt; omega⟩)
              (by dsimp [Rect.memCell]; omega)
          · have hq_gt : n₁ + 1 ≤ q.2.val := by omega
            have hfq : f q = C₂.f (q.1, ⟨q.2.val - (n₁ + 1), by have := q.2.isLt; omega⟩) := by
              dsimp [f]; rw [dif_neg (by omega), if_neg hq_eq]
            rw [hfp, hfq]
            refine C₂.hS R₀ hR₀ (p.1, ⟨p.2.val - (n₁ + 1), by have := p.2.isLt; omega⟩)
              (by dsimp [Rect.memCell]; omega)
              (q.1, ⟨q.2.val - (n₁ + 1), by have := q.2.isLt; omega⟩) ?_
              ⟨(r.1, ⟨r.2.val - (n₁ + 1), by have := r.2.isLt; omega⟩),
               by dsimp [Rect.memCell]; omega, by dsimp [IsAdj8] at hadj ⊢; omega⟩
            intro hq0; apply hnq; dsimp [Rect.memCell, lift₂] at hq0 ⊢; omega }
  refine ⟨C, ?_, ?_, ?_⟩
  · have hinj1 : Function.Injective lift₁ := by
      intro a b h
      have h1 := congrArg (fun R => R.r1.val) h
      have h2 := congrArg (fun R => R.r2.val) h
      have h3 := congrArg (fun R => R.c1.val) h
      have h4 := congrArg (fun R => R.c2.val) h
      dsimp [lift₁] at h1 h2 h3 h4; ext <;> omega
    have hinj2 : Function.Injective lift₂ := by
      intro a b h
      have h1 := congrArg (fun R => R.r1.val) h
      have h2 := congrArg (fun R => R.r2.val) h
      have h3 := congrArg (fun R => R.c1.val) h
      have h4 := congrArg (fun R => R.c2.val) h
      dsimp [lift₂] at h1 h2 h3 h4; ext <;> omega
    have hdisj : Disjoint (C₁.S.image lift₁) (C₂.S.image lift₂) := by
      rw [Finset.disjoint_left]
      intro R h1 h2
      obtain ⟨R₁, _, rfl⟩ := mem_image.mp h1
      obtain ⟨R₂, _, heq⟩ := mem_image.mp h2
      have hc := congrArg (fun T => T.c1.val) heq
      have := R₁.c1.isLt; dsimp [lift₁, lift₂] at hc; omega
    dsimp [C]
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj1, card_image_of_injective _ hinj2]
  · intro R hR p hp
    dsimp [C] at hR ⊢
    rcases mem_union.mp hR with hL1 | hL2
    · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hL1
      dsimp [Rect.memCell, lift₁] at hp
      have hp_lt : p.2.val < n₁ := by have := R₀.c2.isLt; omega
      have hfp : f p = C₁.f (p.1, ⟨p.2.val, hp_lt⟩) := by dsimp [f]; rw [dif_pos hp_lt]
      rw [hfp]; exact h1strict R₀ hR₀ _ hp
    · obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hL2
      dsimp [Rect.memCell, lift₂] at hp
      have hfp : f p = C₂.f (p.1, ⟨p.2.val - (n₁ + 1), by have := p.2.isLt; omega⟩) := by
        dsimp [f]; rw [dif_neg (by omega), if_neg (by omega)]
      rw [hfp]; exact h2strict R₀ hR₀ _ (by dsimp [Rect.memCell]; omega)
  · intro R hR heq
    rcases mem_union.mp hR with hL1 | hL2
    · obtain ⟨R₀, _, rfl⟩ := mem_image.mp hL1
      have hc2 := congrArg (fun T => T.c2.val) heq
      have := R₀.c2.isLt; dsimp [lift₁, fullRect] at hc2; omega
    · obtain ⟨R₀, _, rfl⟩ := mem_image.mp hL2
      have hc1 := congrArg (fun T => T.c1.val) heq
      dsimp [lift₂, fullRect] at hc1; omega

/-- Relax the lower height bound of a `CertConfig` from `lo + 1` to `lo`. -/
def CertConfig.widenLo {m n lo hi : ℕ} (C : CertConfig m n (lo + 1) hi) :
    CertConfig m n lo hi where
  f := C.f
  S := C.S
  hlo := fun p => by have := C.hlo p; omega
  hhi := C.hhi
  hS := C.hS

/-- 1D full-attainment construction: for every `1 ≤ n ≤ 2 ^ (hi - lo + 1) - 1`,
there exists a `1 × n` configuration with heights in `[lo, hi]` and `n` islands. -/
theorem buildFull1D :
    ∀ k : ℕ, ∀ n lo hi : ℕ, hi - lo + 1 = k → lo ≤ hi → 1 ≤ n → n ≤ 2 ^ k - 1 →
      ∃ C : CertConfig 1 n lo hi, C.S.card = n := by
  intro k
  induction k with
  | zero => intro n lo hi hk; omega
  | succ k' ih =>
    intro n lo hi hk hle hn1 hn_ub
    by_cases h1 : n = 1
    · subst h1; exact ⟨certOne lo hi hle, by simp [certOne]⟩
    · by_cases h2 : n = 2
      · subst h2
        have hlo1 : lo + 1 ≤ hi := by
          have : 2 ≤ 2 ^ (k' + 1) - 1 := by omega
          have : 1 ≤ k' := by
            by_contra hk0
            have hk0' : k' = 0 := by omega
            subst hk0'; simp at this
          omega
        exact ⟨certOneTwo lo hi hlo1, certOneTwo_card lo hi hlo1⟩
      · have h3 : 3 ≤ n := by omega
        have hk'pos : 1 ≤ k' := by
          by_contra hk0
          have hk0' : k' = 0 := by omega
          subst hk0'; simp at hn_ub; omega
        have hlo1 : lo + 1 ≤ hi := by omega
        let n₁ := n / 2
        let n₂ := n - 1 - n₁
        have hn₁_pos : 1 ≤ n₁ := by omega
        have hn₂_pos : 1 ≤ n₂ := by omega
        have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ, mul_comm]
        have hn₁_ub : n₁ ≤ 2 ^ k' - 1 := by omega
        have hn₂_ub : n₂ ≤ 2 ^ k' - 1 := by omega
        obtain ⟨C₁, hC₁⟩ := ih n₁ (lo + 1) hi (by omega) hlo1 hn₁_pos hn₁_ub
        obtain ⟨C₂, hC₂⟩ := ih n₂ (lo + 1) hi (by omega) hlo1 hn₂_pos hn₂_ub
        obtain ⟨Cmid, hmid_card, _, hmid_ne⟩ :=
          glueHorizCore (m := 1) le_rfl hn₁_pos hn₂_pos C₁.widenLo C₂.widenLo
            (fun _ _ p _ => C₁.hlo p) (fun _ _ p _ => C₂.hlo p)
        have hsum : n₁ + 1 + n₂ = n := by omega
        let B := fullRect (m := 1) (n := n₁ + 1 + n₂) le_rfl (by omega)
        let Cfull : CertConfig 1 (n₁ + 1 + n₂) lo hi :=
          ⟨Cmid.f, insert B Cmid.S, Cmid.hlo, Cmid.hhi, fun R hR => by
            rcases mem_insert.mp hR with rfl | hM
            · exact fullRect_isIsland le_rfl (by omega) _
            · exact Cmid.hS R hM⟩
        have hBnot : B ∉ Cmid.S := fun hB => hmid_ne B hB rfl
        have hcard : Cfull.S.card = n := by
          dsimp [Cfull]
          rw [card_insert_of_notMem hBnot, hmid_card]
          have h1c : C₁.widenLo.S.card = n₁ := hC₁
          have h2c : C₂.widenLo.S.card = n₂ := hC₂
          omega
        exact ⟨Cfull.cast rfl hsum, by rw [CertConfig.cast_card, hcard]⟩

/-- 2D full-attainment construction: for every `a ≥ 1`, `hi - lo + 1 ≥ a`, and
`1 ≤ n ≤ 2 ^ (hi - lo + 2 - a) - 1`, there exists a `(2^a - 1) × n` configuration with
heights in `[lo, hi]` and `2^(a - 1) * (n + 1) - 1` islands. -/
theorem buildFull2D :
    ∀ a : ℕ, 1 ≤ a → ∀ n lo hi : ℕ,
      lo + a ≤ hi + 1 → 1 ≤ n → n ≤ 2 ^ (hi - lo + 2 - a) - 1 →
      ∃ C : CertConfig (2 ^ a - 1) n lo hi, C.S.card = 2 ^ (a - 1) * (n + 1) - 1 := by
  intro a
  induction a with
  | zero => intro ha; omega
  | succ a' ih =>
    intro _ n lo hi hrange hn1 hn_ub
    cases a' with
    | zero =>
      -- a = 1: m = 1.
      obtain ⟨C, hC⟩ := buildFull1D (hi - lo + 1) n lo hi rfl (by omega) hn1
        (by simpa using hn_ub)
      exact ⟨C, by simpa using hC⟩
    | succ a'' =>
      -- a = a'' + 2 ≥ 2.
      let a1 := a'' + 1
      have ha1 : 1 ≤ a1 := by omega
      have hlo1 : lo + 1 + a1 ≤ hi + 1 := by omega
      have hexp : hi - (lo + 1) + 2 - a1 = hi - lo + 2 - (a'' + 2) := by omega
      obtain ⟨C₁, hC₁⟩ := ih ha1 n (lo + 1) hi hlo1 hn1 (hexp ▸ hn_ub)
      have hm1 : 1 ≤ 2 ^ a1 - 1 := by
        have : 2 ^ 1 ≤ 2 ^ a1 := Nat.pow_le_pow_right (by omega) ha1
        simp only [pow_one] at this; omega
      let Cg := glueVert hm1 hm1 hn1 C₁ C₁
      have hdim : (2 ^ a1 - 1) + 1 + (2 ^ a1 - 1) = 2 ^ (a'' + 2) - 1 := by
        have hpow : 2 ^ (a'' + 2) = 2 * 2 ^ a1 := by dsimp [a1]; rw [pow_succ, mul_comm]
        omega
      have hcard : Cg.S.card = 2 ^ (a'' + 2 - 1) * (n + 1) - 1 := by
        rw [glueVert_card, hC₁]
        have hpow : 2 ^ (a'' + 1) = 2 * 2 ^ a'' := by rw [pow_succ, mul_comm]
        have hge : 1 ≤ 2 ^ a'' * (n + 1) := Nat.mul_pos Nat.one_le_two_pow (by omega)
        have h1 : a'' + 2 - 1 = a'' + 1 := by omega
        have h2 : a1 - 1 = a'' := rfl
        rw [h1, h2, hpow, mul_assoc]
        omega
      exact ⟨Cg.cast hdim rfl, by rw [CertConfig.cast_card, hcard]⟩

/-- Helper: pack `q ≥ 1` copies of a `(2^a - 1) × (K - 1)` block separated by barrier columns
of height `1` plus a tail block of width `w ≥ 1` with `T_card` strict-height-`≥ 2` islands. -/
private lemma packHorizBlocks {m K lo hi : ℕ} (hm : 1 ≤ m) (hK : 2 ≤ K)
    (Bblk : CertConfig m (K - 1) (lo + 1) hi) :
    ∀ q : ℕ, ∀ {w : ℕ} (hw : 1 ≤ w) (Tail : CertConfig m w lo hi),
      (∀ R ∈ Tail.S, ∀ p, R.memCell p → lo < Tail.f p) →
      (∀ R ∈ Tail.S, R ≠ fullRect hm hw) →
      ∃ C : CertConfig m (q * K + w) lo hi,
        C.S.card = q * Bblk.S.card + Tail.S.card ∧
        (∀ R ∈ C.S, ∀ p, R.memCell p → lo < C.f p) ∧
        (∀ R ∈ C.S, R ≠ fullRect hm (by omega)) := by
  intro q
  induction q with
  | zero =>
    intro w hw Tail hstrict hne
    have hw0 : w = 0 * K + w := by omega
    refine ⟨Tail.cast rfl hw0, ?_, ?_, ?_⟩
    · rw [CertConfig.cast_card]; simp
    · exact Tail.cast_strict rfl hw0 hstrict
    · exact Tail.cast_ne_fullRect rfl hw0 hm hw hm (by omega) hne
  | succ q' ih =>
    intro w hw Tail hstrict hne
    obtain ⟨Ctail, hct_card, hct_strict, hct_ne⟩ := ih hw Tail hstrict hne
    obtain ⟨Cnew, hnew_card, hnew_strict, hnew_ne⟩ :=
      glueHorizCore hm (by omega : 1 ≤ K - 1) (by omega : 1 ≤ q' * K + w)
        Bblk.widenLo Ctail (fun _ _ p _ => Bblk.hlo p) hct_strict
    have hdim : (K - 1) + 1 + (q' * K + w) = (q' + 1) * K + w := by
      rw [Nat.add_mul, one_mul]; omega
    refine ⟨Cnew.cast rfl hdim, ?_, ?_, ?_⟩
    · rw [CertConfig.cast_card, hnew_card, hct_card]
      have hbw : Bblk.widenLo.S.card = Bblk.S.card := rfl
      rw [hbw, Nat.add_mul, one_mul]; omega
    · exact Cnew.cast_strict rfl hdim hnew_strict
    · exact Cnew.cast_ne_fullRect rfl hdim hm (by omega) hm (by omega) hnew_ne

/-- **Exact Closed-Form Resolution of Horváth (2013) Problem 10.1 for All `m = 2^a - 1`
(`m = 1, 3, 7, 15, 31, ...`), All `h ≥ a + 1`, and All `n ≥ 1`**:
1. Upper bound: for EVERY `f : Fin (2^a - 1) × Fin n → {1, ..., h}`,
   `|I(f)| ≤ if n < 2^(h - a) then 2^(a - 1) * (n + 1) - 1 else 2^(a - 1) * (n + 1) - n / 2^(h - a)`.
2. Matching lower bound: there EXISTS `f : Fin (2^a - 1) × Fin n → {1, ..., h}` attaining
   EXACT equality. -/
theorem exact_power_of_two_minus_one_upper {a h n : ℕ} (ha : 1 ≤ a) (hh : a + 1 ≤ h) (hn : 1 ≤ n)
    (f : Fin (2 ^ a - 1) × Fin n → ℕ) (hf : ∀ p, 1 ≤ f p ∧ f p ≤ h) :
    (islands f).card ≤
      if n < 2 ^ (h - a) then 2 ^ (a - 1) * (n + 1) - 1
      else 2 ^ (a - 1) * (n + 1) - n / 2 ^ (h - a) := by
  have hm : 1 ≤ 2 ^ a - 1 := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    simp only [pow_one] at this; omega
  have hm1 : (2 ^ a - 1) + 1 = 2 ^ a := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow; omega
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    cases a with
    | zero => omega
    | succ a' => simp [pow_succ, mul_comm]
  split_ifs with hlt
  · -- Czédli unconstrained bound!
    have hCz : 2 * ((islands f).card + 1) ≤ 2 * (2 ^ (a - 1) * (n + 1)) := by
      calc 2 * ((islands f).card + 1)
          ≤ ((2 ^ a - 1) + 1) * (n + 1) := czedli_mul_bound hm hn f
        _ = 2 ^ a * (n + 1) := by rw [hm1]
        _ = 2 * (2 ^ (a - 1) * (n + 1)) := by rw [h2a, mul_assoc]
    omega
  · -- Finite-range upper bound!
    have hFR : 2 ^ h * ((islands f).card - 1) ≤ (2 ^ (h - 1) - 1) * (2 ^ a * (n + 1)) := by
      calc 2 ^ h * ((islands f).card - 1)
          ≤ (2 ^ (h - 1) - 1) * (((2 ^ a - 1) + 1) * (n + 1)) :=
            (finite_range_upper_bound h (by omega) hm hn f hf).1
        _ = (2 ^ (h - 1) - 1) * (2 ^ a * (n + 1)) := by rw [hm1]
    have hpow_split : 2 ^ h = 2 ^ a * 2 ^ (h - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hpow_hm1 : 2 ^ (h - 1) = 2 ^ (a - 1) * 2 ^ (h - a) := by
      rw [← pow_add]
      congr 1; omega
    let K := 2 ^ (h - a)
    have hKpos : 1 ≤ K := Nat.one_le_two_pow
    have hdiv := Nat.div_add_mod n K
    have hmod_lt : n % K < K := Nat.mod_lt n hKpos
    have hB : 1 ≤ (islands f).card :=
      Finset.card_pos.mpr ⟨fullRect hm hn, mem_filter.mpr ⟨mem_univ _, fullRect_isIsland hm hn f⟩⟩
    have hred : 2 ^ a * (K * ((islands f).card - 1)) ≤ 2 ^ a * ((2 ^ (h - 1) - 1) * (n + 1)) := by
      calc 2 ^ a * (K * ((islands f).card - 1))
          = 2 ^ h * ((islands f).card - 1) := by rw [← mul_assoc, ← hpow_split]
        _ ≤ (2 ^ (h - 1) - 1) * (2 ^ a * (n + 1)) := hFR
        _ = 2 ^ a * ((2 ^ (h - 1) - 1) * (n + 1)) := by ring
    have h2apos : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
    have hstep : K * ((islands f).card - 1) ≤ (2 ^ (h - 1) - 1) * (n + 1) :=
      Nat.le_of_mul_le_mul_left hred h2apos
    have hrhs : (2 ^ (h - 1) - 1) * (n + 1) + (n + 1) = K * (2 ^ (a - 1) * (n + 1)) := by
      have hge1 : 1 ≤ 2 ^ (h - 1) := Nat.one_le_two_pow
      calc (2 ^ (h - 1) - 1) * (n + 1) + (n + 1)
          = (2 ^ (h - 1) - 1 + 1) * (n + 1) := by ring
        _ = 2 ^ (h - 1) * (n + 1) := by rw [Nat.sub_add_cancel hge1]
        _ = K * (2 ^ (a - 1) * (n + 1)) := by rw [hpow_hm1]; ring
    have hstep2 : K * ((islands f).card - 1) + (n + 1) ≤ K * (2 ^ (a - 1) * (n + 1)) := by omega
    have hstep3 : K * ((islands f).card - 1 + n / K) < K * (2 ^ (a - 1) * (n + 1)) := by
      have h1 : K * ((islands f).card - 1 + n / K) + 1 ≤ K * ((islands f).card - 1) + (n + 1) := by
        have : K * ((islands f).card - 1 + n / K) = K * ((islands f).card - 1) + K * (n / K) := by ring
        omega
      omega
    have hlt' : (islands f).card - 1 + n / K < 2 ^ (a - 1) * (n + 1) :=
      Nat.lt_of_mul_lt_mul_left hstep3
    dsimp [K] at hlt'
    omega

theorem exact_power_of_two_minus_one {a h n : ℕ} (ha : 1 ≤ a) (hh : a + 1 ≤ h) (hn : 1 ≤ n) :
    ∃ f : Fin (2 ^ a - 1) × Fin n → ℕ, (∀ p, 1 ≤ f p ∧ f p ≤ h) ∧
      (islands f).card =
        if n < 2 ^ (h - a) then 2 ^ (a - 1) * (n + 1) - 1
        else 2 ^ (a - 1) * (n + 1) - n / 2 ^ (h - a) := by
  let m := 2 ^ a - 1
  let K := 2 ^ (h - a)
  have hm : 1 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    simp only [pow_one] at this; dsimp [m]; omega
  have hK2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ (h - a) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [pow_one] at this; dsimp [K]; omega
  by_cases hlt : n < K
  · -- Full attainment using `buildFull2D` on `[1, h]`.
    have hub : n ≤ 2 ^ (h - 1 + 2 - a) - 1 := by
      have : K ≤ 2 ^ (h - 1 + 2 - a) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨C, hC⟩ := buildFull2D a ha n 1 h (by omega) hn hub
    refine ⟨C.f, fun p => ⟨C.hlo p, C.hhi p⟩, le_antisymm
      (exact_power_of_two_minus_one_upper ha hh hn C.f (fun p => ⟨C.hlo p, C.hhi p⟩)) ?_⟩
    rw [if_pos hlt]
    have hle := card_le_card (show C.S ⊆ islands C.f from fun R hR => mem_filter.mpr ⟨mem_univ _, C.hS R hR⟩)
    omega
  · -- `n ≥ K`: divide `n = q * K + r` with `q ≥ 1`.
    let q := n / K
    let r := n % K
    have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
    have hr_lt : r < K := Nat.mod_lt n (by omega)
    have hdiv : q * K + r = n := by rw [mul_comm]; exact Nat.div_add_mod n K
    have hexp : h - 2 + 2 - a = h - a := by omega
    obtain ⟨Bblk, hBblk⟩ := buildFull2D a ha (K - 1) 2 h (by omega) (by omega) (by rw [hexp])
    by_cases hr0 : r = 0
    · -- Case `r = 0`, so `n = q * K`.
      cases a with
      | zero => omega
      | succ a' =>
        cases a' with
        | zero =>
          have hKm1 : 1 ≤ K - 1 := by omega
          let fTail : Fin 1 × Fin K → ℕ := fun p =>
            if h : p.2.val < K - 1 then Bblk.f (p.1, ⟨p.2.val, h⟩) else 1
          let liftT : Rect 1 (K - 1) → Rect 1 K := fun R =>
            ⟨R.r1, R.r2, ⟨R.c1.val, by have := R.c1.isLt; omega⟩,
             ⟨R.c2.val, by have := R.c2.isLt; omega⟩, R.hr, R.hc⟩
          let TailK : CertConfig 1 K 1 h :=
            { f := fTail
              S := Bblk.S.image liftT
              hlo := fun p => by
                dsimp [fTail]; split_ifs with h'
                · have := Bblk.hlo (p.1, ⟨p.2.val, h'⟩); omega
                · exact le_rfl
              hhi := fun p => by
                dsimp [fTail]; split_ifs with h'
                · exact Bblk.hhi _
                · omega
              hS := by
                intro R hR
                obtain ⟨R₀, hR₀, rfl⟩ := mem_image.mp hR
                intro p hp q' hnq ⟨r', hr', hadj⟩
                dsimp [Rect.memCell, liftT] at hp hr'
                have hp_lt : p.2.val < K - 1 := by have := R₀.c2.isLt; omega
                have hr_lt' : r'.2.val < K - 1 := by have := R₀.c2.isLt; omega
                have hfp : fTail p = Bblk.f (p.1, ⟨p.2.val, hp_lt⟩) := by dsimp [fTail]; rw [dif_pos hp_lt]
                by_cases hq_lt : q'.2.val < K - 1
                · have hfq : fTail q' = Bblk.f (q'.1, ⟨q'.2.val, hq_lt⟩) := by dsimp [fTail]; rw [dif_pos hq_lt]
                  rw [hfp, hfq]
                  exact Bblk.hS R₀ hR₀ (p.1, ⟨p.2.val, hp_lt⟩) hp (q'.1, ⟨q'.2.val, hq_lt⟩)
                    (fun hq0 => hnq hq0) ⟨(r'.1, ⟨r'.2.val, hr_lt'⟩), hr', hadj⟩
                · have hfq : fTail q' = 1 := by dsimp [fTail]; rw [dif_neg hq_lt]
                  rw [hfp, hfq]; have := Bblk.hlo (p.1, ⟨p.2.val, hp_lt⟩); omega }
          have hTailK_card : TailK.S.card = Bblk.S.card := by
            refine card_image_of_injective _ ?_
            intro x y hxy
            have h1 := congrArg (fun R => R.r1.val) hxy
            have h2 := congrArg (fun R => R.r2.val) hxy
            have h3 := congrArg (fun R => R.c1.val) hxy
            have h4 := congrArg (fun R => R.c2.val) hxy
            dsimp [liftT] at h1 h2 h3 h4; ext <;> omega
          have hTailK_strict : ∀ R ∈ TailK.S, ∀ p, R.memCell p → 1 < TailK.f p := by
            intro R hR p hp
            obtain ⟨R₀, _, rfl⟩ := mem_image.mp hR
            dsimp [Rect.memCell, liftT] at hp
            have hp_lt : p.2.val < K - 1 := by have := R₀.c2.isLt; omega
            dsimp [TailK, fTail]; rw [dif_pos hp_lt]
            have := Bblk.hlo (p.1, ⟨p.2.val, hp_lt⟩); omega
          have hTailK_ne : ∀ R ∈ TailK.S, R ≠ fullRect (m := 1) (n := K) le_rfl (by omega) := by
            intro R hR heq
            obtain ⟨R₀, _, rfl⟩ := mem_image.mp hR
            have hc2 := congrArg (fun T => T.c2.val) heq
            have := R₀.c2.isLt; dsimp [liftT, fullRect] at hc2; omega
          obtain ⟨Cmid, hmid_card, _, hmid_ne⟩ :=
            packHorizBlocks (m := 1) le_rfl hK2 Bblk (q - 1) (by omega : 1 ≤ K) TailK hTailK_strict hTailK_ne
          have hdim : (q - 1) * K + K = n := by
            have : (q - 1) * K + K = q * K := by
              conv_rhs => rw [← Nat.sub_add_cancel hq1]
              rw [Nat.add_mul, one_mul]
            omega
          let Cfin : CertConfig 1 n 1 h := Cmid.cast rfl hdim
          refine ⟨Cfin.f, fun p => ⟨Cfin.hlo p, Cfin.hhi p⟩, le_antisymm
            (exact_power_of_two_minus_one_upper ha hh hn Cfin.f (fun p => ⟨Cfin.hlo p, Cfin.hhi p⟩)) ?_⟩
          rw [if_neg hlt]
          have hBnot : fullRect (m := 1) (n := n) le_rfl hn ∉ Cfin.S :=
            fun hB => Cmid.cast_ne_fullRect rfl hdim le_rfl (by omega) le_rfl hn hmid_ne _ hB rfl
          have hsub : insert (fullRect le_rfl hn) Cfin.S ⊆ islands Cfin.f := by
            intro R hR
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases mem_insert.mp hR with rfl | hM
            · exact fullRect_isIsland le_rfl hn _
            · exact Cfin.hS R hM
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hBnot, CertConfig.cast_card, hmid_card, hTailK_card, hBblk] at hle
          have hqK : (q - 1) * (K - 1) + (K - 1) = q * (K - 1) := by
            conv_rhs => rw [← Nat.sub_add_cancel hq1]
            rw [Nat.add_mul, one_mul]
          have hqK2 : q * (K - 1) + q = q * K := by
            calc q * (K - 1) + q = q * (K - 1 + 1) := by ring
              _ = q * K := by rw [Nat.sub_add_cancel (by omega : 1 ≤ K)]
          have hK1 : K - 1 + 1 = K := by omega
          simp only [Nat.sub_self, pow_zero, one_mul, hK1] at hle ⊢
          rw [hqK] at hle
          have hqK_n : q * K = n := by omega
          have hq_def : q = n / 2 ^ (h - 1) := rfl
          rw [← hq_def]
          omega
        | succ a'' =>
          let a1 := a'' + 1
          have ha1 : 1 ≤ a1 := by omega
          have hK_ub : K ≤ 2 ^ (h - 2 + 2 - a1) - 1 := by
            have h1 : 2 ^ (h - 2 + 2 - a1) = 2 * K := by
              dsimp [K, a1]
              have : h - 2 + 2 - (a'' + 1) = (h - (a'' + 2)) + 1 := by omega
              rw [this, pow_succ, mul_comm]
            omega
          obtain ⟨Half, hHalf⟩ := buildFull2D a1 ha1 K 2 h (by omega) (by omega) hK_ub
          have hm1 : 1 ≤ 2 ^ a1 - 1 := by
            have : 2 ^ 1 ≤ 2 ^ a1 := Nat.pow_le_pow_right (by omega) ha1
            simp only [pow_one] at this; omega
          let Gv := glueVert hm1 hm1 (by omega : 1 ≤ K) Half Half
          have hm_eq : (2 ^ a1 - 1) + 1 + (2 ^ a1 - 1) = m := by
            dsimp only [m, a1]
            have hpow : 2 ^ (a'' + 1 + 1) = 2 * 2 ^ (a'' + 1) := by rw [pow_succ, mul_comm]
            have hge1 : 1 ≤ 2 ^ (a'' + 1) := Nat.one_le_two_pow
            omega
          let Bv := fullRect (m := (2 ^ a1 - 1) + 1 + (2 ^ a1 - 1)) (n := K) (by omega) (by omega)
          let TailV : CertConfig ((2 ^ a1 - 1) + 1 + (2 ^ a1 - 1)) K 1 h :=
            ⟨Gv.f, Gv.S.erase Bv, Gv.hlo, Gv.hhi, fun R hR => Gv.hS R (erase_subset _ _ hR)⟩
          have hBv_mem : Bv ∈ Gv.S := mem_insert_self _ _
          have hTailV_card : TailV.S.card = 2 * Half.S.card := by
            dsimp [TailV]
            rw [card_erase_of_mem hBv_mem, glueVert_card]; omega
          have hTailV_strict : ∀ R ∈ TailV.S, ∀ p, R.memCell p → 1 < TailV.f p := by
            intro R hR p hp
            have hRne : R ≠ Bv := (mem_erase.mp hR).1
            have hRmem : R ∈ Gv.S := erase_subset _ _ hR
            have hRsub := mem_insert.mp hRmem
            rcases hRsub with rfl | hU
            · exact absurd rfl hRne
            · dsimp [TailV, Gv, glueVert] at hU ⊢
              rcases mem_union.mp hU with hL1 | hL2
              · obtain ⟨R₀, _, rfl⟩ := mem_image.mp hL1
                dsimp [Rect.memCell] at hp
                have hp_lt : p.1.val < 2 ^ a1 - 1 := by have := R₀.r2.isLt; omega
                rw [dif_pos hp_lt]; have := Half.hlo (⟨p.1.val, hp_lt⟩, p.2); omega
              · obtain ⟨R₀, _, rfl⟩ := mem_image.mp hL2
                dsimp [Rect.memCell] at hp
                rw [dif_neg (by omega), if_neg (by omega)]
                have := Half.hlo (⟨p.1.val - ((2 ^ a1 - 1) + 1), by have := p.1.isLt; omega⟩, p.2); omega
          have hTailV_ne : ∀ R ∈ TailV.S, R ≠ Bv := fun R hR => (mem_erase.mp hR).1
          let TailM : CertConfig m K 1 h := TailV.cast hm_eq rfl
          obtain ⟨Cmid, hmid_card, _, hmid_ne⟩ :=
            packHorizBlocks hm hK2 Bblk (q - 1) (by omega : 1 ≤ K) TailM
              (TailV.cast_strict hm_eq rfl hTailV_strict)
              (TailV.cast_ne_fullRect hm_eq rfl (by omega) (by omega) hm (by omega) hTailV_ne)
          have hdim : (q - 1) * K + K = n := by
            have : (q - 1) * K + K = q * K := by
              conv_rhs => rw [← Nat.sub_add_cancel hq1]
              rw [Nat.add_mul, one_mul]
            omega
          let Cfin : CertConfig m n 1 h := Cmid.cast rfl hdim
          refine ⟨Cfin.f, fun p => ⟨Cfin.hlo p, Cfin.hhi p⟩, le_antisymm
            (exact_power_of_two_minus_one_upper ha hh hn Cfin.f (fun p => ⟨Cfin.hlo p, Cfin.hhi p⟩)) ?_⟩
          rw [if_neg hlt]
          have hBnot : fullRect hm hn ∉ Cfin.S :=
            fun hB => Cmid.cast_ne_fullRect rfl hdim hm (by omega) hm hn hmid_ne _ hB rfl
          have hsub : insert (fullRect hm hn) Cfin.S ⊆ islands Cfin.f := by
            intro R hR
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            rcases mem_insert.mp hR with rfl | hM
            · exact fullRect_isIsland hm hn _
            · exact Cfin.hS R hM
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hBnot, CertConfig.cast_card, hmid_card,
            CertConfig.cast_card, hTailV_card, hBblk, hHalf] at hle
          have hpow1 : 2 ^ (a'' + 1) = 2 * 2 ^ a'' := by rw [pow_succ, mul_comm]
          have hBpos : 1 ≤ 2 ^ (a'' + 1) * K := by
            have : 1 ≤ 2 ^ (a'' + 1) := Nat.one_le_two_pow; nlinarith
          have hHpos : 1 ≤ 2 ^ a'' * (K + 1) := by
            have : 1 ≤ 2 ^ a'' := Nat.one_le_two_pow; nlinarith
          have hsimp1 : (q - 1) * (2 ^ (a'' + 1) * K - 1) + (q - 1) = (q - 1) * (2 ^ (a'' + 1) * K) := by
            calc (q - 1) * (2 ^ (a'' + 1) * K - 1) + (q - 1)
                = (q - 1) * (2 ^ (a'' + 1) * K - 1 + 1) := by ring
              _ = (q - 1) * (2 ^ (a'' + 1) * K) := by rw [Nat.sub_add_cancel hBpos]
          have hsimp2 : 2 * (2 ^ a'' * (K + 1) - 1) + 2 = 2 ^ (a'' + 1) * (K + 1) := by
            calc 2 * (2 ^ a'' * (K + 1) - 1) + 2 = 2 * (2 ^ a'' * (K + 1) - 1 + 1) := by ring
              _ = 2 * (2 ^ a'' * (K + 1)) := by rw [Nat.sub_add_cancel hHpos]
              _ = 2 ^ (a'' + 1) * (K + 1) := by rw [hpow1]; ring
          have hsimp3 : (q - 1) * (2 ^ (a'' + 1) * K) + 2 ^ (a'' + 1) * (K + 1) =
              2 ^ (a'' + 1) * (n + 1) := by
            calc (q - 1) * (2 ^ (a'' + 1) * K) + 2 ^ (a'' + 1) * (K + 1)
                = 2 ^ (a'' + 1) * ((q - 1) * K + K + 1) := by ring
              _ = 2 ^ (a'' + 1) * (n + 1) := by rw [hdim]
          have heq_a1 : a'' + 2 - 1 = a'' + 1 := by omega
          have heq_a2 : a1 - 1 = a'' := rfl
          have heq_K1 : K - 1 + 1 = K := by omega
          rw [heq_a1, heq_a2, heq_K1] at hle
          rw [heq_a1]
          have hq_def : q = n / K := rfl
          dsimp [K] at hq_def
          omega
    · -- Case `r ≥ 1`, so `n = q * K + r` with `1 ≤ r ≤ K - 1`:
      have hr1 : 1 ≤ r := by omega
      obtain ⟨Tr, hTr⟩ := buildFull2D a ha r 2 h (by omega) hr1 (by rw [hexp]; omega)
      obtain ⟨Cbase, hbase_card, hbase_strict, hbase_ne⟩ :=
        glueHorizCore hm (by omega : 1 ≤ K - 1) hr1 Bblk.widenLo Tr.widenLo
          (fun _ _ p _ => Bblk.hlo p) (fun _ _ p _ => Tr.hlo p)
      obtain ⟨Cmid, hmid_card, _, hmid_ne⟩ :=
        packHorizBlocks hm hK2 Bblk (q - 1) (by omega : 1 ≤ (K - 1) + 1 + r) Cbase hbase_strict hbase_ne
      have hdim : (q - 1) * K + ((K - 1) + 1 + r) = n := by
        have : (q - 1) * K + K = q * K := by
          conv_rhs => rw [← Nat.sub_add_cancel hq1]
          rw [Nat.add_mul, one_mul]
        omega
      let Cfin : CertConfig m n 1 h := Cmid.cast rfl hdim
      refine ⟨Cfin.f, fun p => ⟨Cfin.hlo p, Cfin.hhi p⟩, le_antisymm
        (exact_power_of_two_minus_one_upper ha hh hn Cfin.f (fun p => ⟨Cfin.hlo p, Cfin.hhi p⟩)) ?_⟩
      rw [if_neg hlt]
      have hBnot : fullRect hm hn ∉ Cfin.S :=
        fun hB => Cmid.cast_ne_fullRect rfl hdim hm (by omega) hm hn hmid_ne _ hB rfl
      have hsub : insert (fullRect hm hn) Cfin.S ⊆ islands Cfin.f := by
        intro R hR
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases mem_insert.mp hR with rfl | hM
        · exact fullRect_isIsland hm hn _
        · exact Cfin.hS R hM
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hBnot, CertConfig.cast_card, hmid_card, hbase_card] at hle
      have hbw : Bblk.widenLo.S.card = Bblk.S.card := rfl
      have htw : Tr.widenLo.S.card = Tr.S.card := rfl
      rw [hbw, htw, hBblk, hTr] at hle
      have heq_K1 : K - 1 + 1 = K := by omega
      rw [heq_K1] at hle
      have hBpos : 1 ≤ 2 ^ (a - 1) * K := Nat.mul_pos Nat.one_le_two_pow (by omega)
      have hTpos : 1 ≤ 2 ^ (a - 1) * (r + 1) := Nat.mul_pos Nat.one_le_two_pow (by omega)
      have hcomb : (q - 1) * (2 ^ (a - 1) * K - 1) + (2 ^ (a - 1) * K - 1) =
          q * (2 ^ (a - 1) * K - 1) := by
        conv_rhs => rw [← Nat.sub_add_cancel hq1]
        rw [Nat.add_mul, one_mul]
      have hsimp1 : q * (2 ^ (a - 1) * K - 1) + q = q * (2 ^ (a - 1) * K) := by
        calc q * (2 ^ (a - 1) * K - 1) + q = q * (2 ^ (a - 1) * K - 1 + 1) := by ring
          _ = q * (2 ^ (a - 1) * K) := by rw [Nat.sub_add_cancel hBpos]
      have hsimp2 : q * (2 ^ (a - 1) * K) + 2 ^ (a - 1) * (r + 1) = 2 ^ (a - 1) * (n + 1) := by
        calc q * (2 ^ (a - 1) * K) + 2 ^ (a - 1) * (r + 1)
            = 2 ^ (a - 1) * (q * K + r + 1) := by ring
          _ = 2 ^ (a - 1) * (n + 1) := by rw [hdiv]
      have hq_def : q = n / K := rfl
      dsimp [K] at hq_def
      omega

/-! ### Part 4D: Universal Asymptotic Tiling Lower Bound for ALL `m, n ≥ 1`, `h ≥ 2` -/

/-- **Universal Tiling Lower Bound (all `m, n ≥ 1`, all `h ≥ 2`)**:
Tiling the `m × n` board with `((m + 1) / 2)` odd rows and `((n + 1) / 2^(h - 1))`
copies of the optimal 1D strip of length `2^(h - 1) - 1` (heights in `[2, h]`)
produces a height function `f : Fin m × Fin n → {1, ..., h}` with at least
`1 + ((m + 1) / 2) * ((n + 1) / 2^(h - 1)) * (2^(h - 1) - 1)` rectangular islands
(provided `m ≥ 2` or `n ≥ 2^(h - 1)` so at least one barrier cell of height `1` exists).
Combined with `finite_range_upper_bound`, this pins down the exact asymptotic density
`lim_{m,n → ∞} I*(m, n; h) / (m n) = 1/2 - 1/2^h` for every fixed `h ≥ 2`. -/
theorem tiling_lower_bound {m n h : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hbar : 2 ≤ m ∨ 2 ^ (h - 1) ≤ n) :
    ∃ f : Fin m × Fin n → ℕ, (∀ p, 1 ≤ f p ∧ f p ≤ h) ∧
      1 + ((m + 1) / 2) * ((n + 1) / 2 ^ (h - 1)) * (2 ^ (h - 1) - 1) ≤ (islands f).card := by
  let L := 2 ^ (h - 1)
  have hL2 : 2 ≤ L := by
    have : 2 ^ 1 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [pow_one] at this; dsimp [L]; omega
  have hLm1 : 1 ≤ L - 1 := by omega
  obtain ⟨Strip, hStrip⟩ := buildFull1D (h - 1) (L - 1) 2 h (by omega) (by omega) hLm1 (by dsimp [L]; omega)
  let Rcnt := (m + 1) / 2
  let Ccnt := (n + 1) / L
  let f : Fin m × Fin n → ℕ := fun p =>
    if h1 : p.1.val % 2 = 0 ∧ p.2.val / L < Ccnt ∧ p.2.val % L < L - 1 then
      Strip.f (⟨0, Nat.zero_lt_one⟩, ⟨p.2.val % L, h1.2.2⟩)
    else 1
  have hf : ∀ p, 1 ≤ f p ∧ f p ≤ h := by
    intro p; dsimp only [f]
    split_ifs with h1
    · have hlo := Strip.hlo (⟨0, Nat.zero_lt_one⟩, ⟨p.2.val % L, h1.2.2⟩)
      have hhi := Strip.hhi (⟨0, Nat.zero_lt_one⟩, ⟨p.2.val % L, h1.2.2⟩)
      omega
    · omega
  have hcol_lt : ∀ (ci : Fin Ccnt) (x : Fin (L - 1)), ci.val * L + x.val < n := by
    intro ci x
    have h1 : (ci.val + 1) * L ≤ Ccnt * L := Nat.mul_le_mul_right L ci.isLt
    have h2 : Ccnt * L ≤ n + 1 := Nat.div_mul_le_self (n + 1) L
    have h3 : (ci.val + 1) * L = ci.val * L + L := by rw [Nat.add_mul, one_mul]
    have hx := x.isLt
    omega
  let lift : (Fin Rcnt × Fin Ccnt) × Rect 1 (L - 1) → Rect m n := fun ⟨⟨ri, ci⟩, R⟩ =>
    ⟨⟨2 * ri.val, by have := ri.isLt; dsimp [Rcnt] at *; omega⟩,
     ⟨2 * ri.val, by have := ri.isLt; dsimp [Rcnt] at *; omega⟩,
     ⟨ci.val * L + R.c1.val, hcol_lt ci R.c1⟩,
     ⟨ci.val * L + R.c2.val, hcol_lt ci R.c2⟩,
     le_rfl, by dsimp; have := R.hc; omega⟩
  let dom := ((Finset.univ : Finset (Fin Rcnt × Fin Ccnt)) ×ˢ Strip.S)
  let T := dom.image lift
  have hinj : Set.InjOn lift (dom : Set _) := by
    intro ⟨⟨r1, c1⟩, R1⟩ _ ⟨⟨r2, c2⟩, R2⟩ _ heq
    have hr : 2 * r1.val = 2 * r2.val := by simpa [lift] using congrArg (fun R => R.r1.val) heq
    have hc1 := congrArg (fun R => R.c1.val) heq
    have hc2 := congrArg (fun R => R.c2.val) heq
    dsimp [lift] at hc1 hc2
    have hr1lt := R1.c1.isLt; have hr2lt := R2.c1.isLt
    have hr1lt2 := R1.c2.isLt; have hr2lt2 := R2.c2.isLt
    have hc_eq : c1.val = c2.val := by
      have h1 : (c1.val * L + R1.c1.val) / L = c1.val := by
        rw [mul_comm c1.val L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
      have h2 : (c2.val * L + R2.c1.val) / L = c2.val := by
        rw [mul_comm c2.val L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
      rw [← h1, ← h2, hc1]
    rw [hc_eq] at hc1 hc2
    have hR1 : R1 = R2 := by
      ext
      · have := R1.r1.isLt; have := R2.r1.isLt; omega
      · have := R1.r2.isLt; have := R2.r2.isLt; omega
      · omega
      · omega
    have hr_eq : r1.val = r2.val := by omega
    have hpair : (r1, c1) = (r2, c2) := Prod.ext (Fin.ext hr_eq) (Fin.ext hc_eq)
    exact Prod.ext hpair hR1
  have hT_card : T.card = Rcnt * Ccnt * (L - 1) := by
    rw [card_image_of_injOn hinj, card_product, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, hStrip]
  have hBnot : fullRect hm hn ∉ T := by
    intro hmem
    obtain ⟨⟨⟨ri, ci⟩, R₀⟩, _, heq⟩ := mem_image.mp hmem
    have hr1 := congrArg (fun R => R.r1.val) heq
    have hr2 := congrArg (fun R => R.r2.val) heq
    have hc1 := congrArg (fun R => R.c1.val) heq
    have hc2 := congrArg (fun R => R.c2.val) heq
    dsimp [lift, fullRect] at hr1 hr2 hc1 hc2
    have := R₀.c2.isLt
    rcases hbar with hm2 | hnL
    · omega
    · have : ci.val = 0 := by
        by_contra hne
        have : L ≤ ci.val * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      omega
  have hT_sub : insert (fullRect hm hn) T ⊆ islands f := by
    intro R hR
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hR with rfl | hTm
    · exact fullRect_isIsland hm hn f
    · obtain ⟨⟨⟨ri, ci⟩, R₀⟩, hdom, rfl⟩ := mem_image.mp hTm
      have hR₀S : R₀ ∈ Strip.S := (mem_product.mp hdom).2
      intro p hp q hnq ⟨r', hr', hadj⟩
      dsimp [Rect.memCell, lift] at hp hr'
      have hp_r : p.1.val = 2 * ri.val := by omega
      have hr_r : r'.1.val = 2 * ri.val := by omega
      have hR0c2 : R₀.c2.val < L - 1 := R₀.c2.isLt
      have hp_div : p.2.val / L = ci.val := by
        have hlo : ci.val * L ≤ p.2.val := by omega
        have hhi : p.2.val < (ci.val + 1) * L := by rw [Nat.add_mul, one_mul]; omega
        exact Nat.div_eq_of_lt_le hlo hhi
      have hp_mod : p.2.val % L = p.2.val - ci.val * L := by
        have := Nat.div_add_mod p.2.val L; rw [hp_div, mul_comm] at this; omega
      have hp_cond : p.1.val % 2 = 0 ∧ p.2.val / L < Ccnt ∧ p.2.val % L < L - 1 :=
        ⟨by omega, hp_div ▸ ci.isLt, by omega⟩
      have hfp : f p = Strip.f (⟨0, Nat.zero_lt_one⟩, ⟨p.2.val % L, hp_cond.2.2⟩) := by
        dsimp [f]; rw [dif_pos hp_cond]
      by_cases hq_cond : q.1.val % 2 = 0 ∧ q.2.val / L < Ccnt ∧ q.2.val % L < L - 1
      · -- q must be in the same row `2 * ri.val` and same block `ci.val`!
        have hqr : q.1.val = 2 * ri.val := by dsimp [IsAdj8] at hadj; omega
        have hq_block : q.2.val / L = ci.val := by
          dsimp [IsAdj8] at hadj
          have hlo : ci.val * L ≤ q.2.val := by
            by_contra hlt
            have hq_mod_eq : q.2.val % L = L - 1 := by
              have hq_eq : q.2.val = ci.val * L - 1 := by omega
              have hci_pos : 1 ≤ ci.val := by
                by_contra h0
                have h0' : ci.val = 0 := by omega
                rw [h0', zero_mul] at hlt
                omega
              have hdiv_eq : (ci.val - 1) * L + (L - 1) = q.2.val := by
                have : (ci.val - 1) * L + L = ci.val * L := by
                  conv_rhs => rw [← Nat.sub_add_cancel hci_pos]
                  rw [Nat.add_mul, one_mul]
                omega
              rw [← hdiv_eq, mul_comm (ci.val - 1) L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          have hhi : q.2.val < (ci.val + 1) * L := by
            rw [Nat.add_mul, one_mul]
            have : r'.2.val ≤ ci.val * L + (L - 2) := by omega
            omega
          exact Nat.div_eq_of_lt_le hlo hhi
        have hq_mod : q.2.val % L = q.2.val - ci.val * L := by
          have := Nat.div_add_mod q.2.val L; rw [hq_block, mul_comm] at this; omega
        have hr_mod : r'.2.val - ci.val * L < L - 1 := by omega
        have hfq : f q = Strip.f (⟨0, Nat.zero_lt_one⟩, ⟨q.2.val % L, hq_cond.2.2⟩) := by
          dsimp [f]; rw [dif_pos hq_cond]
        rw [hfp, hfq]
        refine Strip.hS R₀ hR₀S (⟨0, Nat.zero_lt_one⟩, ⟨p.2.val % L, hp_cond.2.2⟩)
          (by dsimp [Rect.memCell]; have := R₀.r1.isLt; have := R₀.r2.isLt; omega)
          (⟨0, Nat.zero_lt_one⟩, ⟨q.2.val % L, hq_cond.2.2⟩) ?_
          ⟨(⟨0, Nat.zero_lt_one⟩, ⟨r'.2.val - ci.val * L, hr_mod⟩),
           by dsimp [Rect.memCell]; have := R₀.r1.isLt; have := R₀.r2.isLt; omega,
           by dsimp [IsAdj8] at hadj ⊢; omega⟩
        intro hq0
        apply hnq
        dsimp [Rect.memCell, lift] at hq0 ⊢
        rw [hq_mod] at hq0
        have hq_ge : ci.val * L ≤ q.2.val := by
          have := Nat.div_add_mod q.2.val L; rw [hq_block, mul_comm] at this; omega
        omega
      · have hfq : f q = 1 := by dsimp [f]; rw [dif_neg hq_cond]
        rw [hfp, hfq]
        have := Strip.hlo (⟨0, Nat.zero_lt_one⟩, ⟨p.2.val % L, hp_cond.2.2⟩); omega
  refine ⟨f, hf, ?_⟩
  have hle := card_le_card hT_sub
  rw [card_insert_of_notMem hBnot, hT_card] at hle
  exact by dsimp [Rcnt, Ccnt, L] at hle ⊢; omega

end Form21194
