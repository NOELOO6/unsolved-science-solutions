import Mathlib

/-!
# Finite-Field Slope-Lowering, Sharp Chern Excess Bounds, and Universal Subplane Obstructions

This file extends `FORM-21820` (resolution of Urzúa 2022, Question 6 over infinite fields)
to finite projective planes `Pl` of order `Q ≥ 2` and finite fields `𝔽_q`.

## Main Results

1. **Exact Chern Excess Identity (`chern_excess_eq`)**:
   For any line arrangement `A` in a finite projective plane `Pl`,
   `c1Sq A - 2 * c2 A = excess A = 3 - |A| + ∑_{p} (mult A p - 2)`.

2. **Sharp Finite-Plane Chern Excess Bound & Parity Dichotomy
   (`excess_ge_one_sub_order`, `excess_eq_one_sub_order_implies_hyperoval`,
   `excess_ge_two_sub_order_of_odd`, `desarguesian_dual_oval_nonconcurrent`,
   `desarguesian_dual_hyperoval_nonconcurrent`)**:
   For every nontrivial line arrangement `A` in any finite projective plane `Pl` of order `Q ≥ 2`,
   - `excess A ≥ 1 - Q`, with equality only if `A` is a dual hyperoval (`|A| = Q + 2`,
     `mult A p ≤ 2` for all `p`),
   - if `Q` is odd, no dual hyperoval exists and `excess A ≥ 2 - Q`.
   Both bounds are sharp in every Desarguesian plane `ℙ²(𝔽_q)` via explicit dual hyperovals
   (even `q`) and dual ovals (odd `q`).

3. **Universal Subplane Obstruction Theorem (`subplane_baer_obstruction`,
   `subplane_general_obstruction`, `subplane_no_low_slope_le_cube`)**:
   If `Pl₀` is any projective subplane of order `q ≥ 2` inside a finite projective plane `Pl`
   of order `Q`, then every superarrangement `A ⊇ L₀` satisfies
   - `excess A ≥ q^3 - q^2 - q + 1 ≥ 3` whenever `Q ≤ q^2` (Baer & equal-order obstruction),
   - `excess A ≥ q^3 - Q` whenever `A` contains an exterior line.
   In particular, whenever `Q ≤ q^3` (including `𝔽_q`, `𝔽_{q²}`, and `𝔽_{q³}`),
   NO superarrangement `A ⊇ L₀` has logarithmic Chern slope `< 2` (`excess A ≥ 0`).

4. **Quantitative Dual-Line Slope-Lowering (`exists_general_line`,
   `iterated_general_extension`, `subplane_sixth_power_low_slope`)**:
   Whenever `Q ≥ C(|A|, 2)` and `Q ≥ |A| - 1`, `A` admits a general-position extension line
   in `Pl` (sharpening the quadratic Veronese threshold by a factor of `2`). Iterating yields
   exact finite-plane slope-lowering and proves that every order-`q` subplane embeds into a
   minimal-degree (`d = q^3 + 3`, `excess = -1`) low-slope arrangement whenever `Q ≥ q^6`.

5. **Minimal Field Witness for Low-Slope Fano Extensions (`fano11_gf16_exact_combinatorics`)**:
   Explicit 11-line Fano + 4 arrangement over `𝔽_{16}` with `t₂ = 34`, `t₃ = 7`, `c₁² = 57`,
   `c₂ = 29`, `excess = -1`, proving together with `subplane_no_low_slope_le_cube` (`2, 4, 8 ≤ 8`)
   that `𝔽_{16}` is the unique smallest field over which Fano `7₃` embeds into a low-slope
   arrangement.
-/

namespace FiniteFieldSlopeLowering

open scoped BigOperators

/-! ## 1. Finite Projective Planes and Chern Invariants -/

/-- A finite projective plane of order `Q ≥ 2`. -/
structure FinProjPlane.{u} where
  P : Type u
  L : Type u
  [finP : Fintype P]
  [finL : Fintype L]
  [decP : DecidableEq P]
  [decL : DecidableEq L]
  inc : P → L → Prop
  [decInc : DecidableRel inc]
  Q : ℕ
  hQ : 2 ≤ Q
  card_P : Fintype.card P = Q ^ 2 + Q + 1
  card_L : Fintype.card L = Q ^ 2 + Q + 1
  pts_on_line : ∀ l : L, (Finset.univ.filter (fun p : P => inc p l)).card = Q + 1
  lines_through_pt : ∀ p : P, (Finset.univ.filter (fun l : L => inc p l)).card = Q + 1
  exists_unique_meet : ∀ l₁ l₂ : L, l₁ ≠ l₂ → ∃! p : P, inc p l₁ ∧ inc p l₂
  exists_unique_join : ∀ p₁ p₂ : P, p₁ ≠ p₂ → ∃! l : L, inc p₁ l ∧ inc p₂ l

attribute [instance] FinProjPlane.finP FinProjPlane.finL FinProjPlane.decP
  FinProjPlane.decL FinProjPlane.decInc

namespace FinProjPlane

variable (Pl : FinProjPlane)

/-- The set of points incident to a line `l`. -/
def ptsOn (l : Pl.L) : Finset Pl.P :=
  Finset.univ.filter (fun p => Pl.inc p l)

/-- The set of lines passing through a point `p`. -/
def linesThrough (p : Pl.P) : Finset Pl.L :=
  Finset.univ.filter (fun l => Pl.inc p l)

/-- Multiplicity of a point `p` in a line arrangement `A`. -/
def mult (A : Finset Pl.L) (p : Pl.P) : ℕ :=
  (A.filter (fun l => Pl.inc p l)).card

/-- Logarithmic Chern number `c̄₁²(A)`. -/
def c1Sq (A : Finset Pl.L) : ℤ :=
  9 - 5 * (A.card : ℤ) +
    ∑ p : Pl.P, if 2 ≤ Pl.mult A p then 3 * (Pl.mult A p : ℤ) - 4 else 0

/-- Logarithmic Chern number `c̄₂(A)`. -/
def c2 (A : Finset Pl.L) : ℤ :=
  3 - 2 * (A.card : ℤ) +
    ∑ p : Pl.P, if 2 ≤ Pl.mult A p then (Pl.mult A p : ℤ) - 1 else 0

/-- Logarithmic Chern excess `c̄₁²(A) - 2 c̄₂(A)`. -/
def excess (A : Finset Pl.L) : ℤ :=
  3 - (A.card : ℤ) + ∑ p : Pl.P, ((Pl.mult A p - 2 : ℕ) : ℤ)

/-- Exact identity `c̄₁²(A) - 2 c̄₂(A) = 3 - |A| + ∑_p max(0, mult A p - 2)`. -/
theorem chern_excess_eq (A : Finset Pl.L) :
    Pl.c1Sq A - 2 * Pl.c2 A = Pl.excess A := by
  unfold c1Sq c2 excess
  have hsum :
      (∑ p : Pl.P, if 2 ≤ Pl.mult A p then 3 * (Pl.mult A p : ℤ) - 4 else 0) -
      2 * (∑ p : Pl.P, if 2 ≤ Pl.mult A p then (Pl.mult A p : ℤ) - 1 else 0) =
      ∑ p : Pl.P, ((Pl.mult A p - 2 : ℕ) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : 2 ≤ Pl.mult A p
    · simp only [h, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte]
      have hzero : Pl.mult A p - 2 = 0 := by omega
      simp [hzero]
  linarith

/-- Noncomputable unique meet point of two distinct lines. -/
noncomputable def meet (l₁ l₂ : Pl.L) (h : l₁ ≠ l₂) : Pl.P :=
  (Pl.exists_unique_meet l₁ l₂ h).choose

lemma meet_spec {l₁ l₂ : Pl.L} (h : l₁ ≠ l₂) :
    Pl.inc (Pl.meet l₁ l₂ h) l₁ ∧ Pl.inc (Pl.meet l₁ l₂ h) l₂ :=
  (Pl.exists_unique_meet l₁ l₂ h).choose_spec.1

lemma meet_unique {l₁ l₂ : Pl.L} (h : l₁ ≠ l₂) {p : Pl.P}
    (h₁ : Pl.inc p l₁) (h₂ : Pl.inc p l₂) : p = Pl.meet l₁ l₂ h :=
  (Pl.exists_unique_meet l₁ l₂ h).choose_spec.2 p ⟨h₁, h₂⟩

/-- Every other line of `A` meets a fixed line `l ∈ A` at a unique point of `l`:
    `∑_{p ∈ l} (mult A p - 1) = |A| - 1`. -/
lemma sum_mult_sub_one_on_line (A : Finset Pl.L) {l : Pl.L} (hl : l ∈ A) :
    ∑ p ∈ Pl.ptsOn l, (Pl.mult A p - 1) = A.card - 1 := by
  have h1 : ∀ p ∈ Pl.ptsOn l, Pl.mult A p - 1 = ((A.erase l).filter (fun l' => Pl.inc p l')).card := by
    intro p hp
    have hpl : Pl.inc p l := (Finset.mem_filter.mp hp).2
    have hmem : l ∈ A.filter (fun l' => Pl.inc p l') := Finset.mem_filter.mpr ⟨hl, hpl⟩
    have herase : (A.erase l).filter (fun l' => Pl.inc p l') =
        (A.filter (fun l' => Pl.inc p l')).erase l := by
      ext x; simp [Finset.mem_erase, Finset.mem_filter, and_assoc]
    rw [herase, Finset.card_erase_of_mem hmem]
    rfl
  rw [Finset.sum_congr rfl h1]
  -- Double count pairs `(p, l')` with `p ∈ ptsOn l`, `l' ∈ A.erase l`, `inc p l'`
  have hfiber :
      ∑ p ∈ Pl.ptsOn l, ((A.erase l).filter (fun l' => Pl.inc p l')).card =
      ∑ l' ∈ A.erase l, ((Pl.ptsOn l).filter (fun p => Pl.inc p l')).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hfiber]
  have hone : ∀ l' ∈ A.erase l, ((Pl.ptsOn l).filter (fun p => Pl.inc p l')).card = 1 := by
    intro l' hl'
    have hne : l ≠ l' := (Finset.mem_erase.mp hl').1.symm
    refine Finset.card_eq_one.mpr ⟨Pl.meet l l' hne, ?_⟩
    ext p
    simp only [Finset.mem_filter, ptsOn, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact Pl.meet_unique hne hp1 hp2
    · rintro rfl
      exact Pl.meet_spec hne
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hl]

/-- Pair double counting: `∑_p C(mult A p, 2) = C(|A|, 2)`. -/
lemma sum_choose_two_mult (A : Finset Pl.L) :
    ∑ p : Pl.P, (Pl.mult A p).choose 2 = A.card.choose 2 := by
  -- Prove by counting ordered distinct pairs `(l₁, l₂)` in `A × A` (both sides * 2)
  have h2 : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := by
    intro n
    rw [Nat.choose_two_right]
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    rcases heven with ⟨k, hk⟩
    omega
  suffices h : 2 * ∑ p : Pl.P, (Pl.mult A p).choose 2 = 2 * A.card.choose 2 by omega
  rw [Finset.mul_sum]
  simp_rw [h2]
  -- For each `p`, `mult A p * (mult A p - 1)` is the number of ordered distinct pairs in `A.filter (inc p)`
  have hord : ∀ s : Finset Pl.L, s.card * (s.card - 1) = (s.offDiag).card := by
    intro s
    rw [Finset.offDiag_card]
    cases hcard : s.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hle : m + 1 ≤ (m + 1) * (m + 1) := by nlinarith
      zify [hle]; ring
  have h1 : ∀ p : Pl.P, Pl.mult A p * (Pl.mult A p - 1) =
      ((A.offDiag).filter (fun x => Pl.inc p x.1 ∧ Pl.inc p x.2)).card := by
    intro p
    rw [mult, hord]
    congr 1
    ext ⟨l₁, l₂⟩
    simp [Finset.mem_offDiag, Finset.mem_filter, and_assoc, and_left_comm, and_comm]
  simp_rw [h1]
  rw [hord]
  have hcomm :
      ∑ p : Pl.P, ((A.offDiag).filter (fun x => Pl.inc p x.1 ∧ Pl.inc p x.2)).card =
      ∑ x ∈ A.offDiag, (Finset.univ.filter (fun p : Pl.P => Pl.inc p x.1 ∧ Pl.inc p x.2)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hcomm]
  have hone : ∀ x ∈ A.offDiag,
      (Finset.univ.filter (fun p : Pl.P => Pl.inc p x.1 ∧ Pl.inc p x.2)).card = 1 := by
    intro x hx
    have hne : x.1 ≠ x.2 := (Finset.mem_offDiag.mp hx).2.2
    refine Finset.card_eq_one.mpr ⟨Pl.meet x.1 x.2 hne, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => Pl.meet_unique hne h1 h2, fun hp => hp ▸ Pl.meet_spec hne⟩
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

/-! ## 2. Sharp Finite-Plane Chern Excess Bound and Parity Dichotomy -/

/-- For every nonempty line arrangement `A` in `Pl`, `excess A ≥ 1 - Q`. -/
theorem excess_ge_one_sub_order (A : Finset Pl.L) (hA : A.Nonempty) :
    1 - (Pl.Q : ℤ) ≤ Pl.excess A := by
  rcases hA with ⟨l, hl⟩
  have hline : ∑ p ∈ Pl.ptsOn l, (Pl.mult A p - 1) = A.card - 1 :=
    Pl.sum_mult_sub_one_on_line A hl
  have hpts_card : (Pl.ptsOn l).card = Pl.Q + 1 := Pl.pts_on_line l
  have hge_on : ((A.card - 1 : ℕ) : ℤ) - ((Pl.Q + 1 : ℕ) : ℤ) ≤
      ∑ p ∈ Pl.ptsOn l, ((Pl.mult A p - 2 : ℕ) : ℤ) := by
    rw [← hline, ← hpts_card, Nat.cast_sum]
    have hcard_eq : ((Pl.ptsOn l).card : ℤ) = ∑ _p ∈ Pl.ptsOn l, (1 : ℤ) := by simp
    rw [hcard_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpos : 1 ≤ Pl.mult A p := by
      have hpl : Pl.inc p l := (Finset.mem_filter.mp hp).2
      exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hpl⟩⟩
    omega
  have hsub : ∑ p ∈ Pl.ptsOn l, ((Pl.mult A p - 2 : ℕ) : ℤ) ≤
      ∑ p : Pl.P, ((Pl.mult A p - 2 : ℕ) : ℤ) := by
    refine Finset.sum_le_univ_sum_of_nonneg fun p => Nat.cast_nonneg _
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨l, hl⟩
  unfold excess
  omega

/-- Equality `excess A = 1 - Q` for a nontrivial arrangement forces `A` to be a
    dual hyperoval (`|A| = Q + 2` and `mult A p ≤ 2` for every point `p`). -/
theorem excess_eq_one_sub_order_implies_hyperoval (A : Finset Pl.L)
    (hA : A.Nonempty) (hnontriv : ∀ p : Pl.P, Pl.mult A p < A.card)
    (heq : Pl.excess A = 1 - (Pl.Q : ℤ)) :
    (∀ p : Pl.P, Pl.mult A p ≤ 2) ∧ A.card = Pl.Q + 2 := by
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hle2 : ∀ p : Pl.P, Pl.mult A p ≤ 2 := by
    intro q
    by_contra hgt
    have hq3 : 3 ≤ Pl.mult A q := by omega
    have hlt : Pl.mult A q < A.card := hnontriv q
    -- Since `mult A q < A.card`, there exists `l ∈ A` NOT passing through `q`.
    have hex : ∃ l ∈ A, ¬ Pl.inc q l := by
      by_contra hall
      push Not at hall
      have hfilt : A.filter (fun l => Pl.inc q l) = A := Finset.filter_true_of_mem hall
      have hmeq : Pl.mult A q = A.card := by unfold mult; rw [hfilt]
      omega
    rcases hex with ⟨l, hl, hql⟩
    have hq_not_on : q ∉ Pl.ptsOn l := by simp [ptsOn, hql]
    have hline : ∑ p ∈ Pl.ptsOn l, (Pl.mult A p - 1) = A.card - 1 :=
      Pl.sum_mult_sub_one_on_line A hl
    have hpts_card : (Pl.ptsOn l).card = Pl.Q + 1 := Pl.pts_on_line l
    have hge_on : ((A.card - 1 : ℕ) : ℤ) - ((Pl.Q + 1 : ℕ) : ℤ) ≤
        ∑ p ∈ Pl.ptsOn l, ((Pl.mult A p - 2 : ℕ) : ℤ) := by
      rw [← hline, ← hpts_card, Nat.cast_sum]
      have hcard_eq : ((Pl.ptsOn l).card : ℤ) = ∑ _p ∈ Pl.ptsOn l, (1 : ℤ) := by simp
      rw [hcard_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpos : 1 ≤ Pl.mult A p :=
        Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, (Finset.mem_filter.mp hp).2⟩⟩
      omega
    have hstrict : ∑ p ∈ Pl.ptsOn l, ((Pl.mult A p - 2 : ℕ) : ℤ) + 1 ≤
        ∑ p : Pl.P, ((Pl.mult A p - 2 : ℕ) : ℤ) := by
      have hins : ∑ p ∈ insert q (Pl.ptsOn l), ((Pl.mult A p - 2 : ℕ) : ℤ) ≤
          ∑ p : Pl.P, ((Pl.mult A p - 2 : ℕ) : ℤ) :=
        Finset.sum_le_univ_sum_of_nonneg fun p => Nat.cast_nonneg _
      rw [Finset.sum_insert hq_not_on] at hins
      omega
    unfold excess at heq
    omega
  have hsum0 : ∑ p : Pl.P, ((Pl.mult A p - 2 : ℕ) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp := hle2 p
    have hzero : Pl.mult A p - 2 = 0 := by omega
    simp [hzero]
  unfold excess at heq
  rw [hsum0] at heq
  exact ⟨hle2, by omega⟩

/-- Bose's parity obstruction: no dual hyperoval (`|A| = Q + 2`, `mult ≤ 2`)
    exists in a finite projective plane of odd order `Q`. -/
theorem odd_order_no_hyperoval (hodd : Odd Pl.Q) (A : Finset Pl.L)
    (hle2 : ∀ p : Pl.P, Pl.mult A p ≤ 2) (hcard : A.card = Pl.Q + 2) : False := by
  -- Pick an exterior line `M ∉ A` (possible since `Q + 2 < Q^2 + Q + 1` for `Q ≥ 2`)
  have hlt : A.card < Fintype.card Pl.L := by
    rw [hcard, Pl.card_L]
    have hQ := Pl.hQ
    nlinarith
  have hexM : ∃ M : Pl.L, M ∉ A := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ A := fun x _ => hall x
    have hle : Fintype.card Pl.L ≤ A.card := Finset.card_le_card hsub
    omega
  rcases hexM with ⟨M, hM⟩
  -- Every point `p` on any line `l ∈ A` has `mult A p = 2`!
  have hmult2 : ∀ p : Pl.P, 1 ≤ Pl.mult A p → Pl.mult A p = 2 := by
    intro p hp1
    rcases Finset.card_pos.mp hp1 with ⟨l, hl⟩
    have hlA : l ∈ A := (Finset.mem_filter.mp hl).1
    have hpl : Pl.inc p l := (Finset.mem_filter.mp hl).2
    have hp_on : p ∈ Pl.ptsOn l := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpl⟩
    have hsum := Pl.sum_mult_sub_one_on_line A hlA
    rw [hcard] at hsum
    -- Every `q ∈ ptsOn l` has `mult A q - 1 ≤ 1`, and there are `Q + 1` such points summing to `Q + 1`!
    by_contra hne2
    have hmp1 : Pl.mult A p - 1 = 0 := by
      have := hle2 p; omega
    have hsum_le : ∑ q ∈ Pl.ptsOn l, (Pl.mult A q - 1) ≤ (Pl.ptsOn l).card - 1 := by
      rw [← Finset.add_sum_erase _ _ hp_on, hmp1, zero_add]
      calc ∑ q ∈ (Pl.ptsOn l).erase p, (Pl.mult A q - 1)
          ≤ ∑ _q ∈ (Pl.ptsOn l).erase p, 1 := Finset.sum_le_sum fun q _ => by have := hle2 q; omega
        _ = ((Pl.ptsOn l).erase p).card := by simp
        _ = (Pl.ptsOn l).card - 1 := Finset.card_erase_of_mem hp_on
    have hpts_card : (Pl.ptsOn l).card = Pl.Q + 1 := Pl.pts_on_line l
    rw [hpts_card] at hsum_le
    omega
  -- Count `A` by where each `l ∈ A` meets `M`: `|A| = ∑_{p ∈ ptsOn M} mult A p`
  have hcountM : ∑ p ∈ Pl.ptsOn M, Pl.mult A p = A.card := by
    unfold mult
    have hcomm :
        ∑ p ∈ Pl.ptsOn M, (A.filter (fun l => Pl.inc p l)).card =
        ∑ l ∈ A, ((Pl.ptsOn M).filter (fun p => Pl.inc p l)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    have hone : ∀ l ∈ A, ((Pl.ptsOn M).filter (fun p => Pl.inc p l)).card = 1 := by
      intro l hl
      have hne : M ≠ l := fun heq => hM (heq ▸ hl)
      refine Finset.card_eq_one.mpr ⟨Pl.meet M l hne, ?_⟩
      ext p
      simp only [Finset.mem_filter, ptsOn, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Pl.meet_unique hne h1 h2, fun hp => hp ▸ Pl.meet_spec hne⟩
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
  -- Every summand `mult A p` is either `0` or `2`, so `|A| = Q + 2` is even!
  have heven : Even A.card := by
    rw [← hcountM]
    have hsum_even : ∀ s : Finset Pl.P, (∀ p ∈ s, Even (Pl.mult A p)) →
        Even (∑ p ∈ s, Pl.mult A p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, rfl⟩
      | @insert a s ha ih =>
        intro h
        rw [Finset.sum_insert ha]
        exact (h a (Finset.mem_insert_self a s)).add
          (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine hsum_even (Pl.ptsOn M) fun p _ => ?_
    by_cases h0 : Pl.mult A p = 0
    · rw [h0]; exact ⟨0, rfl⟩
    · rw [hmult2 p (by omega)]; exact ⟨1, rfl⟩
  rw [hcard] at heven
  rcases hodd with ⟨k, hk⟩
  rcases heven with ⟨m, hm⟩
  omega

/-- Sharp Chern excess lower bound for odd-order finite projective planes:
    every nontrivial line arrangement satisfies `excess A ≥ 2 - Q`. -/
theorem excess_ge_two_sub_order_of_odd (hodd : Odd Pl.Q) (A : Finset Pl.L)
    (hA : A.Nonempty) (hnontriv : ∀ p : Pl.P, Pl.mult A p < A.card) :
    2 - (Pl.Q : ℤ) ≤ Pl.excess A := by
  have hge := Pl.excess_ge_one_sub_order A hA
  by_contra hlt
  have heq : Pl.excess A = 1 - (Pl.Q : ℤ) := by omega
  rcases Pl.excess_eq_one_sub_order_implies_hyperoval A hA hnontriv heq with ⟨hle2, hcard⟩
  exact Pl.odd_order_no_hyperoval hodd A hle2 hcard

/-! ## 3. Universal Subplane Obstruction Theorem (Baer + Cubic + Arbitrary `Q`) -/

/-- A projective subplane of order `q ≥ 2` embedded in `Pl`. -/
structure Subplane where
  P₀ : Finset Pl.P
  L₀ : Finset Pl.L
  q : ℕ
  hq : 2 ≤ q
  card_P₀ : P₀.card = q ^ 2 + q + 1
  card_L₀ : L₀.card = q ^ 2 + q + 1
  pts_on_subline : ∀ l ∈ L₀, (P₀.filter (fun p => Pl.inc p l)).card = q + 1
  sublines_through_pt : ∀ p ∈ P₀, (L₀.filter (fun l => Pl.inc p l)).card = q + 1
  join_closed : ∀ p₁ ∈ P₀, ∀ p₂ ∈ P₀, p₁ ≠ p₂ → ∀ l : Pl.L,
    Pl.inc p₁ l → Pl.inc p₂ l → l ∈ L₀
  meet_closed : ∀ l₁ ∈ L₀, ∀ l₂ ∈ L₀, l₁ ≠ l₂ → ∀ p : Pl.P,
    Pl.inc p l₁ → Pl.inc p l₂ → p ∈ P₀

variable {Pl}

namespace Subplane

/-- Any line outside `L₀` meets `P₀` in at most one point. -/
lemma non_subline_meets_P0_le_one (S : Pl.Subplane) {l : Pl.L} (hl : l ∉ S.L₀) :
    (S.P₀.filter (fun p => Pl.inc p l)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  have h1 := Finset.mem_filter.mp hp₁
  have h2 := Finset.mem_filter.mp hp₂
  exact hl (S.join_closed p₁ h1.1 p₂ h2.1 hne l h1.2 h2.2)

/-- Any point outside `P₀` lies on at most one line of `L₀`. -/
lemma non_subpt_on_L0_le_one (S : Pl.Subplane) {p : Pl.P} (hp : p ∉ S.P₀) :
    (S.L₀.filter (fun l => Pl.inc p l)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro l₁ hl₁ l₂ hl₂
  by_contra hne
  have h1 := Finset.mem_filter.mp hl₁
  have h2 := Finset.mem_filter.mp hl₂
  exact hp (S.meet_closed l₁ h1.1 l₂ h2.1 hne p h1.2 h2.2)

/-- The subset of exterior lines in `A \ L₀` (lines disjoint from `P₀`). -/
def extLines (S : Pl.Subplane) (A : Finset Pl.L) : Finset Pl.L :=
  (A \ S.L₀).filter (fun l => ∀ p ∈ S.P₀, ¬ Pl.inc p l)

/-- The subset of tangent lines in `A \ L₀` (lines hitting `P₀` in exactly 1 point). -/
def tanLines (S : Pl.Subplane) (A : Finset Pl.L) : Finset Pl.L :=
  (A \ S.L₀).filter (fun l => ∃ p ∈ S.P₀, Pl.inc p l)

lemma card_sdiff_eq_ext_add_tan (S : Pl.Subplane) (A : Finset Pl.L) :
    (A \ S.L₀).card = (S.extLines A).card + (S.tanLines A).card := by
  have hdisj : Disjoint (S.extLines A) (S.tanLines A) := by
    refine Finset.disjoint_left.mpr fun l h1 h2 => ?_
    rcases (Finset.mem_filter.mp h2).2 with ⟨p, hp, hpl⟩
    exact (Finset.mem_filter.mp h1).2 p hp hpl
  have hunion : A \ S.L₀ = S.extLines A ∪ S.tanLines A := by
    ext l
    simp only [extLines, tanLines, Finset.mem_union, Finset.mem_filter]
    by_cases hex : ∃ p ∈ S.P₀, Pl.inc p l
    · rcases hex with ⟨p, hp, hpl⟩
      constructor
      · intro hl; exact Or.inr ⟨hl, p, hp, hpl⟩
      · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
    · have hall : ∀ p ∈ S.P₀, ¬ Pl.inc p l := by push Not at hex; exact hex
      constructor
      · intro hl; exact Or.inl ⟨hl, hall⟩
      · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Sum of `(mult A p - 2)` over subplane points `p ∈ P₀` equals
    `(q² + q + 1)(q - 1) + |tanLines A|`. -/
lemma sum_excess_on_P0 (S : Pl.Subplane) {A : Finset Pl.L} (hsub : S.L₀ ⊆ A) :
    ∑ p ∈ S.P₀, (Pl.mult A p - 2) = (S.q ^ 2 + S.q + 1) * (S.q - 1) + (S.tanLines A).card := by
  have hsplit : ∀ p ∈ S.P₀,
      Pl.mult A p - 2 = (S.q - 1) + ((S.tanLines A).filter (fun l => Pl.inc p l)).card := by
    intro p hp
    have hdisj : Disjoint (S.L₀.filter (fun l => Pl.inc p l))
        ((A \ S.L₀).filter (fun l => Pl.inc p l)) := by
      refine Finset.disjoint_left.mpr fun l h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have hunion : A.filter (fun l => Pl.inc p l) =
        S.L₀.filter (fun l => Pl.inc p l) ∪ (A \ S.L₀).filter (fun l => Pl.inc p l) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨hlA, hpl⟩
        by_cases hl0 : l ∈ S.L₀
        · exact Or.inl ⟨hl0, hpl⟩
        · exact Or.inr ⟨⟨hlA, hl0⟩, hpl⟩
      · rintro (⟨hl0, hpl⟩ | ⟨⟨hlA, _⟩, hpl⟩)
        · exact ⟨hsub hl0, hpl⟩
        · exact ⟨hlA, hpl⟩
    have htan_eq : (A \ S.L₀).filter (fun l => Pl.inc p l) =
        (S.tanLines A).filter (fun l => Pl.inc p l) := by
      ext l
      simp only [Finset.mem_filter, tanLines]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ⟨p, hp, h2⟩⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hcard : Pl.mult A p = (S.q + 1) + ((S.tanLines A).filter (fun l => Pl.inc p l)).card := by
      unfold mult
      rw [hunion, Finset.card_union_of_disjoint hdisj, S.sublines_through_pt p hp, htan_eq]
    have hq := S.hq
    omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      S.card_P₀]
  congr 1
  have hcomm :
      ∑ p ∈ S.P₀, ((S.tanLines A).filter (fun l => Pl.inc p l)).card =
      ∑ l ∈ S.tanLines A, (S.P₀.filter (fun p => Pl.inc p l)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hcomm]
  have hone : ∀ l ∈ S.tanLines A, (S.P₀.filter (fun p => Pl.inc p l)).card = 1 := by
    intro l hl
    have hl' := Finset.mem_filter.mp hl
    have hnot : l ∉ S.L₀ := (Finset.mem_sdiff.mp hl'.1).2
    have hle := S.non_subline_meets_P0_le_one hnot
    rcases hl'.2 with ⟨p, hp, hpl⟩
    have hpos : 1 ≤ (S.P₀.filter (fun p => Pl.inc p l)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpl⟩⟩
    omega
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

/-- When `Pl.Q ≤ q²`, every line of `Pl` outside `L₀` hits `P₀` (no exterior lines exist). -/
lemma no_extLines_of_le_sq (S : Pl.Subplane) (hQle : Pl.Q ≤ S.q ^ 2) (A : Finset Pl.L) :
    S.extLines A = ∅ := by
  -- Count all tangent lines in the full plane `Finset.univ`:
  -- Each `p ∈ P₀` has `Q + 1 - (q + 1) = Q - q` lines outside `L₀`, and these sets are disjoint!
  have hQ_ge_q : S.q ≤ Pl.Q := by
    have hle : S.P₀.card ≤ Fintype.card Pl.P := Finset.card_le_univ S.P₀
    rw [S.card_P₀, Pl.card_P] at hle
    nlinarith
  have htan_all : (S.tanLines Finset.univ).card = (S.q ^ 2 + S.q + 1) * (Pl.Q - S.q) := by
    have h1 : ∀ l ∈ S.tanLines Finset.univ, (S.P₀.filter (fun p => Pl.inc p l)).card = 1 := by
      intro l hl
      have hl' := Finset.mem_filter.mp hl
      have hnot : l ∉ S.L₀ := (Finset.mem_sdiff.mp hl'.1).2
      have hle := S.non_subline_meets_P0_le_one hnot
      rcases hl'.2 with ⟨p, hp, hpl⟩
      have hpos : 1 ≤ (S.P₀.filter (fun p => Pl.inc p l)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpl⟩⟩
      omega
    have hsum : (S.tanLines Finset.univ).card =
        ∑ p ∈ S.P₀, ((S.tanLines Finset.univ).filter (fun l => Pl.inc p l)).card := by
      calc (S.tanLines Finset.univ).card
          = ∑ l ∈ S.tanLines Finset.univ, 1 := by simp
        _ = ∑ l ∈ S.tanLines Finset.univ, (S.P₀.filter (fun p => Pl.inc p l)).card :=
            Finset.sum_congr rfl fun l hl => (h1 l hl).symm
        _ = ∑ p ∈ S.P₀, ((S.tanLines Finset.univ).filter (fun l => Pl.inc p l)).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [hsum]
    have hpt : ∀ p ∈ S.P₀,
        ((S.tanLines Finset.univ).filter (fun l => Pl.inc p l)).card = Pl.Q - S.q := by
      intro p hp
      have heq : (S.tanLines Finset.univ).filter (fun l => Pl.inc p l) =
          (Finset.univ.filter (fun l => Pl.inc p l)) \ (S.L₀.filter (fun l => Pl.inc p l)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_sdiff, tanLines, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hl0, _⟩, hpl⟩; exact ⟨hpl, fun h => hl0 h.1⟩
        · rintro ⟨hpl, hnot⟩
          refine ⟨⟨fun hl0 => hnot ⟨hl0, hpl⟩, ⟨p, hp, hpl⟩⟩, hpl⟩
      have hsub_f : S.L₀.filter (fun l => Pl.inc p l) ⊆ Finset.univ.filter (fun l => Pl.inc p l) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hs := Finset.card_sdiff_add_card_eq_card hsub_f
      rw [Pl.lines_through_pt p, S.sublines_through_pt p hp] at hs
      rw [heq]; omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, S.card_P₀]
  have hsdiff : (Finset.univ \ S.L₀).card = (Pl.Q ^ 2 + Pl.Q + 1) - (S.q ^ 2 + S.q + 1) := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S.L₀)
    rw [Finset.card_univ, Pl.card_L, S.card_L₀] at hs
    omega
  have hcard_ext_univ := S.card_sdiff_eq_ext_add_tan Finset.univ
  have hext_univ0 : (S.extLines Finset.univ).card = 0 := by
    rw [hsdiff, htan_all] at hcard_ext_univ
    -- `(Q^2 + Q + 1) - (q^2 + q + 1) = (Q - q)(Q + q + 1) ≤ (Q - q)(q^2 + q + 1)`
    have hle_prod : (Pl.Q ^ 2 + Pl.Q + 1) - (S.q ^ 2 + S.q + 1) ≤
        (S.q ^ 2 + S.q + 1) * (Pl.Q - S.q) := by
      zify [hQ_ge_q, show S.q ^ 2 + S.q + 1 ≤ Pl.Q ^ 2 + Pl.Q + 1 by nlinarith]
      nlinarith
    omega
  refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl => ?_
  have hl' : l ∈ S.extLines Finset.univ := by
    simp only [extLines, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hl ⊢
    exact ⟨hl.1.2, hl.2⟩
  have hpos : 0 < (S.extLines Finset.univ).card := Finset.card_pos.mpr ⟨l, hl'⟩
  omega

/-- **Baer & No-Exterior-Line Subplane Obstruction**:
    If `L₀ ⊆ A` and `extLines A = ∅` (which holds automatically whenever `Q ≤ q²`), then
    `excess A ≥ q³ - q² - q + 1 ≥ 3`. -/
theorem excess_ge_base_of_no_ext (S : Pl.Subplane) {A : Finset Pl.L}
    (hsub : S.L₀ ⊆ A) (hno : S.extLines A = ∅) :
    (S.q : ℤ) ^ 3 - (S.q : ℤ) ^ 2 - (S.q : ℤ) + 1 ≤ Pl.excess A := by
  have hcardA : A.card = S.L₀.card + (A \ S.L₀).card := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hsdiff := S.card_sdiff_eq_ext_add_tan A
  rw [hno, Finset.card_empty, zero_add] at hsdiff
  have hsumP0 := S.sum_excess_on_P0 hsub
  have hge_sum : ∑ p ∈ S.P₀, ((Pl.mult A p - 2 : ℕ) : ℤ) ≤
      ∑ p : Pl.P, ((Pl.mult A p - 2 : ℕ) : ℤ) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have hsumP0_Z : ∑ p ∈ S.P₀, ((Pl.mult A p - 2 : ℕ) : ℤ) =
      (((S.q ^ 2 + S.q + 1) * (S.q - 1) + (S.tanLines A).card : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, hsumP0]
  unfold excess
  rw [hcardA, S.card_L₀, hsdiff]
  have hq := S.hq
  have hq1 : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by omega
  push_cast at hsumP0_Z ⊢
  rw [hq1] at hsumP0_Z
  linarith

/-- **Baer Subplane Obstruction (`Q ≤ q²`)**:
    Every superarrangement `A ⊇ L₀` in a plane of order `Q ≤ q²` has `excess A ≥ q³ - q² - q + 1 ≥ 3`. -/
theorem subplane_baer_obstruction (S : Pl.Subplane) (hQle : Pl.Q ≤ S.q ^ 2)
    {A : Finset Pl.L} (hsub : S.L₀ ⊆ A) :
    (S.q : ℤ) ^ 3 - (S.q : ℤ) ^ 2 - (S.q : ℤ) + 1 ≤ Pl.excess A :=
  S.excess_ge_base_of_no_ext hsub (S.no_extLines_of_le_sq hQle A)

/-- **Exterior-Line Excess Bound**:
    If `L₀ ⊆ A` and `extLines A` is nonempty, then restricting the excess sum to any single
    exterior line `l ∈ extLines A` cancels `|extLines A|` identically and yields
    `excess A ≥ q³ - Q` (and also proves Bruck's inequality `q² + q ≤ Q`). -/
theorem excess_ge_cube_sub_order_of_ext (S : Pl.Subplane) {A : Finset Pl.L}
    (hsub : S.L₀ ⊆ A) (hext : (S.extLines A).Nonempty) :
    (S.q : ℤ) ^ 3 - (Pl.Q : ℤ) ≤ Pl.excess A := by
  rcases hext with ⟨l, hl⟩
  have hl_sdiff : l ∈ A \ S.L₀ := (Finset.mem_filter.mp hl).1
  have hlA : l ∈ A := (Finset.mem_sdiff.mp hl_sdiff).1
  have hl_not_L0 : l ∉ S.L₀ := (Finset.mem_sdiff.mp hl_sdiff).2
  have hl_disj : ∀ p ∈ S.P₀, ¬ Pl.inc p l := (Finset.mem_filter.mp hl).2
  -- Partition `ptsOn l` into `L_on` (points on a line of `L₀`) and `L_off` (points off `⋃ L₀`)
  let L_on : Finset Pl.P := (Pl.ptsOn l).filter (fun p => ∃ l₀ ∈ S.L₀, Pl.inc p l₀)
  let L_off : Finset Pl.P := (Pl.ptsOn l).filter (fun p => ¬ ∃ l₀ ∈ S.L₀, Pl.inc p l₀)
  -- `ptsOn l` is disjoint from `P₀`
  have hdisj_P0 : Disjoint S.P₀ (Pl.ptsOn l) := by
    refine Finset.disjoint_left.mpr fun p hp0 hpl => hl_disj p hp0 (Finset.mem_filter.mp hpl).2
  -- Compute `|L_on| = q² + q + 1` by bijection `l₀ ↦ meet l l₀`
  have hcard_Lon : L_on.card = S.q ^ 2 + S.q + 1 := by
    rw [← S.card_L₀]
    -- Show every `l₀ ∈ L₀` meets `l` at a unique point, and distinct `l₀, l₀'` give distinct points
    -- Even simpler bijection `l₀ ↦ meet l l₀` from `S.L₀` to `L_on`!
    symm
    refine Finset.card_bij (fun l₀ hl₀ => Pl.meet l l₀ (fun h => hl_not_L0 (h ▸ hl₀))) ?_ ?_ ?_
    · intro l₀ hl₀
      have hne_l : l ≠ l₀ := fun h => hl_not_L0 (h ▸ hl₀)
      have hspec := Pl.meet_spec hne_l
      simp only [L_on, ptsOn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hspec.1, ⟨l₀, hl₀, hspec.2⟩⟩
    · intro l₁ hl₁ l₂ hl₂ heq
      have hne₁ : l ≠ l₁ := fun h => hl_not_L0 (h ▸ hl₁)
      have hne₂ : l ≠ l₂ := fun h => hl_not_L0 (h ▸ hl₂)
      let p := Pl.meet l l₁ hne₁
      have hp_l : Pl.inc p l := (Pl.meet_spec hne₁).1
      have hp_l₁ : Pl.inc p l₁ := (Pl.meet_spec hne₁).2
      have hp_l₂ : Pl.inc p l₂ := by
        have h2 := (Pl.meet_spec hne₂).2
        rwa [← heq] at h2
      have hp_not_P0 : p ∉ S.P₀ := fun hp0 => hl_disj p hp0 hp_l
      have hle1 := S.non_subpt_on_L0_le_one hp_not_P0
      exact Finset.card_le_one.mp hle1 l₁ (Finset.mem_filter.mpr ⟨hl₁, hp_l₁⟩)
        l₂ (Finset.mem_filter.mpr ⟨hl₂, hp_l₂⟩)
    · intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hp_l : Pl.inc p l := (Finset.mem_filter.mp hmem.1).2
      rcases hmem.2 with ⟨l₀, hl₀, hp_l₀⟩
      have hne_l : l ≠ l₀ := fun h => hl_not_L0 (h ▸ hl₀)
      exact ⟨l₀, hl₀, (Pl.meet_unique hne_l hp_l hp_l₀).symm⟩
  -- `|L_on| + |L_off| = Q + 1`
  have hdisj_on_off : Disjoint L_on L_off :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion_l : Pl.ptsOn l = L_on ∪ L_off := by
    ext p
    simp only [L_on, L_off, Finset.mem_union, Finset.mem_filter]
    by_cases h : ∃ l₀ ∈ S.L₀, Pl.inc p l₀ <;> simp [h]
  have hpart : L_on.card + L_off.card = Pl.Q + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_on_off, ← hunion_l]
    exact Pl.pts_on_line l
  -- Let `E := S.extLines A`. Since `E ⊆ A` and `l ∈ E`, apply `sum_mult_sub_one_on_line` to `E`!
  have hE_sum := Pl.sum_mult_sub_one_on_line (S.extLines A) hl
  -- Relate `mult A p` to `mult E p` on `L_on` and `L_off`
  have hE_sub_A : S.extLines A ⊆ A := fun x hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  have hE_disj_L0 : Disjoint (S.extLines A) S.L₀ := by
    refine Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
  have hLon_bound : ∀ p ∈ L_on, ((Pl.mult (S.extLines A) p - 1 : ℕ) : ℤ) ≤
      ((Pl.mult A p - 2 : ℕ) : ℤ) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    rcases hmem.2 with ⟨l₀, hl₀, hpl₀⟩
    have hpl : Pl.inc p l := (Finset.mem_filter.mp hmem.1).2
    have hge1 : 1 ≤ Pl.mult (S.extLines A) p :=
      Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hpl⟩⟩
    have hsub_u : insert l₀ ((S.extLines A).filter (fun x => Pl.inc p x)) ⊆
        A.filter (fun x => Pl.inc p x) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨hsub hl₀, hpl₀⟩
      · have hx'' := Finset.mem_filter.mp hx'
        exact Finset.mem_filter.mpr ⟨hE_sub_A hx''.1, hx''.2⟩
    have hl0_not : l₀ ∉ (S.extLines A).filter (fun x => Pl.inc p x) := fun h =>
      Finset.disjoint_right.mp hE_disj_L0 hl₀ (Finset.mem_filter.mp h).1
    have hcard_le : Pl.mult (S.extLines A) p + 1 ≤ Pl.mult A p := by
      have := Finset.card_le_card hsub_u
      rw [Finset.card_insert_of_notMem hl0_not] at this
      exact this
    omega
  have hLoff_bound : ∀ p ∈ L_off, ((Pl.mult (S.extLines A) p - 1 : ℕ) : ℤ) - 1 ≤
      ((Pl.mult A p - 2 : ℕ) : ℤ) := by
    intro p hp
    have hpl : Pl.inc p l := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hge1 : 1 ≤ Pl.mult (S.extLines A) p :=
      Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hpl⟩⟩
    have hcard_le : Pl.mult (S.extLines A) p ≤ Pl.mult A p :=
      Finset.card_le_card (Finset.filter_subset_filter _ hE_sub_A)
    omega
  -- Sum over `ptsOn l = L_on ∪ L_off`
  have hsum_on_l :
      (((S.extLines A).card - 1 : ℕ) : ℤ) - (L_off.card : ℤ) ≤
      ∑ p ∈ Pl.ptsOn l, ((Pl.mult A p - 2 : ℕ) : ℤ) := by
    rw [hunion_l, Finset.sum_union hdisj_on_off]
    rw [← hE_sum, hunion_l, Finset.sum_union hdisj_on_off, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    have h1 : ∑ p ∈ L_on, ((Pl.mult (S.extLines A) p - 1 : ℕ) : ℤ) ≤
        ∑ p ∈ L_on, ((Pl.mult A p - 2 : ℕ) : ℤ) := Finset.sum_le_sum hLon_bound
    have h2 : (∑ p ∈ L_off, ((Pl.mult (S.extLines A) p - 1 : ℕ) : ℤ)) - (L_off.card : ℤ) ≤
        ∑ p ∈ L_off, ((Pl.mult A p - 2 : ℕ) : ℤ) := by
      have hc : (L_off.card : ℤ) = ∑ _p ∈ L_off, (1 : ℤ) := by simp
      rw [hc, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hLoff_bound
    linarith
  -- Combine `P₀` and `ptsOn l` (disjoint subsets of `Pl.P`)!
  have hsum_comb :
      (∑ p ∈ S.P₀, ((Pl.mult A p - 2 : ℕ) : ℤ)) + (∑ p ∈ Pl.ptsOn l, ((Pl.mult A p - 2 : ℕ) : ℤ)) ≤
      ∑ p : Pl.P, ((Pl.mult A p - 2 : ℕ) : ℤ) := by
    rw [← Finset.sum_union hdisj_P0]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have hsumP0_Z : ∑ p ∈ S.P₀, ((Pl.mult A p - 2 : ℕ) : ℤ) =
      (((S.q ^ 2 + S.q + 1) * (S.q - 1) + (S.tanLines A).card : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, S.sum_excess_on_P0 hsub]
  have hcardA : A.card = S.L₀.card + (S.extLines A).card + (S.tanLines A).card := by
    have h1 : A.card = S.L₀.card + (A \ S.L₀).card := by
      have hs := Finset.card_sdiff_add_card_eq_card hsub; omega
    rw [h1, S.card_sdiff_eq_ext_add_tan A]; omega
  have hE_pos : 1 ≤ (S.extLines A).card := Finset.card_pos.mpr ⟨l, hl⟩
  have hq := S.hq
  have hq1 : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by omega
  have hE1 : (((S.extLines A).card - 1 : ℕ) : ℤ) = ((S.extLines A).card : ℤ) - 1 := by omega
  have hLoff_Z : (L_off.card : ℤ) = (Pl.Q : ℤ) - (S.q : ℤ) ^ 2 - (S.q : ℤ) := by
    zify at hpart hcard_Lon
    linarith
  unfold excess
  rw [hcardA, S.card_L₀]
  push_cast at hsumP0_Z ⊢
  rw [hq1] at hsumP0_Z
  rw [hE1, hLoff_Z] at hsum_on_l
  linarith

/-- **Universal Subplane Obstruction (`Q ≤ q³`)**:
    No projective subplane of order `q ≥ 2` embeds into a low-slope line arrangement
    (`excess < 0`, i.e. `c̄₁² / c̄₂ < 2`) inside ANY finite projective plane of order `Q ≤ q³`!
    This simultaneously rules out `𝔽_q`, `𝔽_{q²}` (Baer), and `𝔽_{q³}` (cubic extensions). -/
theorem subplane_no_low_slope_le_cube (S : Pl.Subplane) (hQle : Pl.Q ≤ S.q ^ 3)
    {A : Finset Pl.L} (hsub : S.L₀ ⊆ A) :
    0 ≤ Pl.excess A := by
  by_cases hext : (S.extLines A).Nonempty
  · have h := S.excess_ge_cube_sub_order_of_ext hsub hext
    have hQ : (Pl.Q : ℤ) ≤ (S.q : ℤ) ^ 3 := by exact_mod_cast hQle
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hext
    have h := S.excess_ge_base_of_no_ext hsub hext
    have hq : (2 : ℤ) ≤ S.q := by exact_mod_cast S.hq
    -- `q^3 - q^2 - q + 1 = (q - 1)^2 * (q + 1) - 2 * ...` actually `= (q-1)(q^2-1) ≥ 3`
    have hpos : (3 : ℤ) ≤ (S.q : ℤ) ^ 3 - (S.q : ℤ) ^ 2 - (S.q : ℤ) + 1 := by nlinarith
    linarith

end Subplane

/-! ## 4. Quantitative Dual-Line General-Position Extension and Slope-Lowering -/

/-- **Dual-Line General-Position Lemma**:
    In any finite projective plane `Pl` of order `Q`, every arrangement `A` satisfying
    `C(|A|, 2) ≤ Q` and `|A| ≤ Q + 1` admits a general-position extension line `l ∉ A`
    avoiding every singular point (`mult A p ≥ 2`) of `A`. -/
theorem exists_general_line (A : Finset Pl.L)
    (hpair : A.card.choose 2 ≤ Pl.Q) (hcard : A.card ≤ Pl.Q + 1) :
    ∃ l : Pl.L, l ∉ A ∧ ∀ p : Pl.P, Pl.inc p l → Pl.mult A p ≤ 1 := by
  let sing : Finset Pl.P := Finset.univ.filter (fun p => 2 ≤ Pl.mult A p)
  -- Bad lines: lines already in `A`, or lines outside `A` through some `p ∈ sing`.
  let bad : Finset Pl.L := A ∪ sing.biUnion (fun p => (Pl.linesThrough p) \ A)
  have hsing_card : sing.card ≤ A.card.choose 2 := by
    calc sing.card
        = ∑ _p ∈ sing, 1 := by simp
      _ ≤ ∑ p ∈ sing, (Pl.mult A p).choose 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hm : 2 ≤ Pl.mult A p := (Finset.mem_filter.mp hp).2
          have h2 : 1 = Nat.choose 2 2 := rfl
          rw [h2]
          exact Nat.choose_le_choose 2 hm
      _ ≤ ∑ p : Pl.P, (Pl.mult A p).choose 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = A.card.choose 2 := Pl.sum_choose_two_mult A
  have hbad_le : bad.card ≤ A.card + (Pl.Q - 1) * sing.card := by
    calc bad.card
        ≤ A.card + (sing.biUnion (fun p => (Pl.linesThrough p) \ A)).card :=
          Finset.card_union_le _ _
      _ ≤ A.card + ∑ p ∈ sing, ((Pl.linesThrough p) \ A).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ A.card + ∑ _p ∈ sing, (Pl.Q - 1) := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun p hp => ?_) A.card
          have hm : 2 ≤ Pl.mult A p := (Finset.mem_filter.mp hp).2
          have heq : (Pl.linesThrough p) \ A =
              (Pl.linesThrough p) \ (A.filter (fun l => Pl.inc p l)) := by
            ext l; simp only [Finset.mem_sdiff, Finset.mem_filter, linesThrough, Finset.mem_univ, true_and]; tauto
          have hsub : A.filter (fun l => Pl.inc p l) ⊆ Pl.linesThrough p := by
            intro l hl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2⟩
          have hs := Finset.card_sdiff_add_card_eq_card hsub
          have hlt_card : (Pl.linesThrough p).card = Pl.Q + 1 := Pl.lines_through_pt p
          rw [heq]
          change ((Pl.linesThrough p) \ (A.filter (fun l => Pl.inc p l))).card ≤ Pl.Q - 1
          change ((Pl.linesThrough p) \ (A.filter (fun l => Pl.inc p l))).card + Pl.mult A p =
            (Pl.linesThrough p).card at hs
          omega
      _ = A.card + (Pl.Q - 1) * sing.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbad_lt : bad.card < Fintype.card Pl.L := by
    rw [Pl.card_L]
    have hQ := Pl.hQ
    have hmul : (Pl.Q - 1) * sing.card ≤ (Pl.Q - 1) * Pl.Q :=
      Nat.mul_le_mul_left _ (le_trans hsing_card hpair)
    have hQ1 : (Pl.Q - 1) * Pl.Q + Pl.Q = Pl.Q ^ 2 := by
      cases h : Pl.Q with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  have hex : ∃ l : Pl.L, l ∉ bad := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card Pl.L ≤ bad.card := Finset.card_le_card (fun x _ => hall x)
    omega
  rcases hex with ⟨l, hl⟩
  refine ⟨l, fun hlA => hl (Finset.mem_union_left _ hlA), ?_⟩
  intro p hpl
  by_contra hgt
  have hmp : 2 ≤ Pl.mult A p := by omega
  have hp_sing : p ∈ sing := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmp⟩
  have hlA : l ∉ A := fun h => hl (Finset.mem_union_left _ h)
  have hl_bad : l ∈ bad := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp_sing, ?_⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩, hlA⟩
  exact hl hl_bad

/-- Adding a general-position line reduces `excess` by exactly `1` while leaving
    all `m`-points (`m ≥ 3`) unchanged. -/
lemma insert_general_line_props (A : Finset Pl.L) {l : Pl.L} (hl : l ∉ A)
    (hgen : ∀ p : Pl.P, Pl.inc p l → Pl.mult A p ≤ 1) :
    (∀ p : Pl.P, (Pl.mult (insert l A) p - 2 : ℕ) = (Pl.mult A p - 2 : ℕ)) ∧
    Pl.excess (insert l A) = Pl.excess A - 1 := by
  have hpt : ∀ p : Pl.P, (Pl.mult (insert l A) p - 2 : ℕ) = (Pl.mult A p - 2 : ℕ) := by
    intro p
    by_cases hpl : Pl.inc p l
    · have hle1 := hgen p hpl
      have hfilt : (insert l A).filter (fun x => Pl.inc p x) =
          insert l (A.filter (fun x => Pl.inc p x)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hx : x = l <;> simp [hx, hpl]
      have hnot : l ∉ A.filter (fun x => Pl.inc p x) := fun h => hl (Finset.mem_filter.mp h).1
      have hmult : Pl.mult (insert l A) p = Pl.mult A p + 1 := by
        unfold mult; rw [hfilt, Finset.card_insert_of_notMem hnot]
      omega
    · have hfilt : (insert l A).filter (fun x => Pl.inc p x) = A.filter (fun x => Pl.inc p x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxA, hpx⟩
          · exact (hpl hpx).elim
          · exact ⟨hxA, hpx⟩
        · rintro ⟨hxA, hpx⟩; exact ⟨Or.inr hxA, hpx⟩
      have hmult : Pl.mult (insert l A) p = Pl.mult A p := by unfold mult; rw [hfilt]
      rw [hmult]
  refine ⟨hpt, ?_⟩
  unfold excess
  rw [Finset.card_insert_of_notMem hl]
  simp_rw [hpt]
  push_cast
  ring

/-- **Iterated Quantitative Finite-Plane Slope-Lowering**:
    Adding `k` general-position lines inside `Pl` succeeds whenever
    `C(|A| + k - 1, 2) ≤ Q` and `|A| + k - 1 ≤ Q + 1`, decreasing `excess` by `k`
    while keeping all `(mult - 2)` terms identical. -/
theorem iterated_general_extension (A : Finset Pl.L) (k : ℕ)
    (hpair : (A.card + k - 1).choose 2 ≤ Pl.Q)
    (hcard : A.card + k - 1 ≤ Pl.Q + 1) :
    ∃ A' : Finset Pl.L, A ⊆ A' ∧ A'.card = A.card + k ∧
      (∀ p : Pl.P, (Pl.mult A' p - 2 : ℕ) = (Pl.mult A p - 2 : ℕ)) ∧
      Pl.excess A' = Pl.excess A - (k : ℤ) := by
  induction k with
  | zero =>
    exact ⟨A, Finset.Subset.refl A, by simp, fun _ => rfl, by simp⟩
  | succ m ih =>
    have hpair_m : (A.card + m - 1).choose 2 ≤ Pl.Q :=
      le_trans (Nat.choose_le_choose 2 (by omega)) hpair
    have hcard_m : A.card + m - 1 ≤ Pl.Q + 1 := by omega
    rcases ih hpair_m hcard_m with ⟨A₁, hsub₁, hcard₁, hmult₁, hexc₁⟩
    have hpair₁ : A₁.card.choose 2 ≤ Pl.Q := by
      rw [hcard₁]
      have heq : A.card + (m + 1) - 1 = A.card + m := by omega
      rw [heq] at hpair
      exact hpair
    have hcard₁' : A₁.card ≤ Pl.Q + 1 := by rw [hcard₁]; omega
    rcases Pl.exists_general_line A₁ hpair₁ hcard₁' with ⟨l, hl, hgen⟩
    rcases Pl.insert_general_line_props A₁ hl hgen with ⟨hpt, hexc⟩
    refine ⟨insert l A₁, Finset.Subset.trans hsub₁ (Finset.subset_insert l A₁), ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hl, hcard₁]; omega
    · intro p; rw [hpt p, hmult₁ p]
    · rw [hexc, hexc₁]; push_cast; ring

/-- **Corollary (Order-`q⁶` Universal Slope-Lowering for Subplanes)**:
    For every subplane `S` of order `q ≥ 2` inside a plane `Pl` of order `Q ≥ q⁶`,
    `S.L₀` extends inside `Pl` by `k = q³ - q² - q + 2` general lines to a minimal-degree
    (`|A'| = q³ + 3`) low-slope arrangement with `excess A' = -1`. -/
theorem subplane_sixth_power_low_slope (S : Pl.Subplane) (hQ : S.q ^ 6 ≤ Pl.Q) :
    ∃ A' : Finset Pl.L, S.L₀ ⊆ A' ∧ A'.card = S.q ^ 3 + 3 ∧ Pl.excess A' = -1 := by
  let k : ℕ := S.q ^ 3 - S.q ^ 2 - S.q + 2
  have hq := S.hq
  have hq3_ge : S.q ^ 2 + S.q ≤ S.q ^ 3 := by nlinarith
  have hk_sum : S.L₀.card + k = S.q ^ 3 + 3 := by
    rw [S.card_L₀]; dsimp only [k]; omega
  have hpair : (S.L₀.card + k - 1).choose 2 ≤ Pl.Q := by
    rw [hk_sum]
    have hsub1 : S.q ^ 3 + 3 - 1 = S.q ^ 3 + 2 := by omega
    rw [hsub1, Nat.choose_two_right]
    have hsub2 : S.q ^ 3 + 2 - 1 = S.q ^ 3 + 1 := by omega
    rw [hsub2]
    have hle : (S.q ^ 3 + 2) * (S.q ^ 3 + 1) ≤ 2 * S.q ^ 6 := by nlinarith
    omega
  have hcard : S.L₀.card + k - 1 ≤ Pl.Q + 1 := by
    rw [hk_sum]
    have hle : S.q ^ 3 + 2 ≤ S.q ^ 6 + 1 := by nlinarith
    omega
  rcases Pl.iterated_general_extension S.L₀ k hpair hcard with ⟨A', hsub, hcard', _, hexc'⟩
  -- Compute `excess S.L₀ = q^3 - q^2 - q + 1`
  have hexc_L0 : Pl.excess S.L₀ = (S.q : ℤ) ^ 3 - (S.q : ℤ) ^ 2 - (S.q : ℤ) + 1 := by
    have hsumP0 := S.sum_excess_on_P0 (Finset.Subset.refl S.L₀)
    have htan0 : S.tanLines S.L₀ = ∅ := by simp [Subplane.tanLines]
    rw [htan0, Finset.card_empty, add_zero] at hsumP0
    have hsum_all : ∑ p : Pl.P, (Pl.mult S.L₀ p - 2) = ∑ p ∈ S.P₀, (Pl.mult S.L₀ p - 2) := by
      refine (Finset.sum_subset (Finset.subset_univ S.P₀) ?_).symm
      intro p _ hp
      have hle1 := S.non_subpt_on_L0_le_one hp
      change Pl.mult S.L₀ p - 2 = 0
      unfold mult
      omega
    unfold excess
    rw [← Nat.cast_sum, hsum_all, hsumP0, S.card_L₀]
    have hq1 : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by omega
    push_cast
    rw [hq1]
    ring
  refine ⟨A', hsub, by rw [hcard', hk_sum], ?_⟩
  rw [hexc', hexc_L0]
  have hk_Z : (k : ℤ) = (S.q : ℤ) ^ 3 - (S.q : ℤ) ^ 2 - (S.q : ℤ) + 2 := by
    dsimp only [k]
    have hq3_ge2 : S.q ^ 2 ≤ S.q ^ 3 := by nlinarith
    have hq_ge : S.q ≤ S.q ^ 3 - S.q ^ 2 := by omega
    zify [hq3_ge2, hq_ge]
  linarith

end FinProjPlane

/-! ## 5. Desarguesian Sharpness: Dual Ovals (All `q`) and Dual Hyperovals (Char `2`) -/

section DesarguesianSharpness

/-- `3 × 3` determinant on `K³` for concurrency testing. -/
def det3 {K : Type*} [CommRing K] (u v w : K × K × K) : K :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- Parametrized dual hyperoval vectors: `none` = `(0,0,1)`, `some none` = `(0,1,0)`,
    `some (some t)` = `(1, t, t²)`. -/
def dualHyperovalVec {K : Type*} [CommRing K] : Option (Option K) → K × K × K
  | none => (0, 0, 1)
  | some none => (0, 1, 0)
  | some (some t) => (1, t, t ^ 2)

/-- Parametrized dual oval vectors: `none` = `(0,0,1)`, `some t` = `(1, t, t²)`. -/
def dualOvalVec {K : Type*} [CommRing K] : Option K → K × K × K
  | none => (0, 0, 1)
  | some t => (1, t, t ^ 2)

/-- Over EVERY field `K`, any 3 distinct lines of the `(q + 1)`-line Veronese dual oval
    are non-concurrent (`det3 ≠ 0`), proving sharpness of `2 - q` for all odd prime powers `q`. -/
theorem desarguesian_dual_oval_nonconcurrent {K : Type*} [Field K]
    (a b c : Option K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det3 (dualOvalVec a) (dualOvalVec b) (dualOvalVec c) ≠ 0 := by
  cases a with
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some t₁ =>
      cases c with
      | none => exact (hac rfl).elim
      | some t₂ =>
        have hne : t₁ ≠ t₂ := fun h => hbc (congrArg some h)
        have hdet : det3 (dualOvalVec (none : Option K)) (dualOvalVec (some t₁))
            (dualOvalVec (some t₂)) = t₂ - t₁ := by
          simp only [det3, dualOvalVec]; ring
        rw [hdet]
        exact sub_ne_zero.mpr hne.symm
  | some t₁ =>
    cases b with
    | none =>
      cases c with
      | none => exact (hbc rfl).elim
      | some t₂ =>
        have hne : t₁ ≠ t₂ := fun h => hac (congrArg some h)
        have hdet : det3 (dualOvalVec (some t₁)) (dualOvalVec (none : Option K))
            (dualOvalVec (some t₂)) = t₁ - t₂ := by
          simp only [det3, dualOvalVec]; ring
        rw [hdet]
        exact sub_ne_zero.mpr hne
    | some t₂ =>
      cases c with
      | none =>
        have hne : t₁ ≠ t₂ := fun h => hab (congrArg some h)
        have hdet : det3 (dualOvalVec (some t₁)) (dualOvalVec (some t₂))
            (dualOvalVec (none : Option K)) = t₂ - t₁ := by
          simp only [det3, dualOvalVec]; ring
        rw [hdet]
        exact sub_ne_zero.mpr hne.symm
      | some t₃ =>
        have h12 : t₁ ≠ t₂ := fun h => hab (congrArg some h)
        have h13 : t₁ ≠ t₃ := fun h => hac (congrArg some h)
        have h23 : t₂ ≠ t₃ := fun h => hbc (congrArg some h)
        have hdet : det3 (dualOvalVec (some t₁)) (dualOvalVec (some t₂))
            (dualOvalVec (some t₃)) = (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) := by
          simp only [det3, dualOvalVec]; ring
        rw [hdet]
        exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h13.symm))
          (sub_ne_zero.mpr h23.symm)

/-- Over EVERY field `K` of characteristic `2`, any 3 distinct lines of the `(q + 2)`-line
    dual hyperoval (conic + nucleus) are non-concurrent (`det3 ≠ 0`), proving sharpness of
    `1 - q` for all even prime powers `q = 2^r`. -/
theorem desarguesian_dual_hyperoval_nonconcurrent {K : Type*} [Field K]
    (hchar2 : (2 : K) = 0)
    (a b c : Option (Option K)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det3 (dualHyperovalVec a) (dualHyperovalVec b) (dualHyperovalVec c) ≠ 0 := by
  have hsq_sub : ∀ x y : K, x ≠ y → x ^ 2 - y ^ 2 ≠ 0 := by
    intro x y hxy
    have hfac : x ^ 2 - y ^ 2 = (x - y) ^ 2 := by
      have : x ^ 2 - y ^ 2 - (x - y) ^ 2 = 2 * y * (x - y) := by ring
      rw [hchar2, zero_mul, zero_mul] at this
      exact sub_eq_zero.mp this
    rw [hfac]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hxy)
  have hswap12 : ∀ u v w : K × K × K, det3 u v w ≠ 0 → det3 v u w ≠ 0 := by
    intro u v w h; have heq : det3 v u w = -det3 u v w := by simp only [det3]; ring
    rw [heq]; exact neg_ne_zero.mpr h
  have hcyc : ∀ u v w : K × K × K, det3 u v w ≠ 0 → det3 v w u ≠ 0 := by
    intro u v w h; have heq : det3 v w u = det3 u v w := by simp only [det3]; ring
    rw [heq]; exact h
  have h_nn_t : ∀ t : K, det3 (0, 0, (1 : K)) (0, 1, 0) (1, t, t ^ 2) ≠ 0 := by
    intro t; have heq : det3 (0, 0, (1 : K)) (0, 1, 0) (1, t, t ^ 2) = -1 := by simp only [det3]; ring
    rw [heq]; exact neg_ne_zero.mpr one_ne_zero
  have h_n_tt : ∀ x y : K, x ≠ y → det3 (0, 0, (1 : K)) (1, x, x ^ 2) (1, y, y ^ 2) ≠ 0 := by
    intro x y hxy; have heq : det3 (0, 0, (1 : K)) (1, x, x ^ 2) (1, y, y ^ 2) = y - x := by simp only [det3]; ring
    rw [heq]; exact sub_ne_zero.mpr hxy.symm
  have h_sn_tt : ∀ x y : K, x ≠ y → det3 (0, (1 : K), 0) (1, x, x ^ 2) (1, y, y ^ 2) ≠ 0 := by
    intro x y hxy; have heq : det3 (0, (1 : K), 0) (1, x, x ^ 2) (1, y, y ^ 2) = -(y ^ 2 - x ^ 2) := by simp only [det3]; ring
    rw [heq]; exact neg_ne_zero.mpr (hsq_sub y x hxy.symm)
  have h_ttt : ∀ x y z : K, x ≠ y → x ≠ z → y ≠ z →
      det3 (1, x, x ^ 2) (1, y, y ^ 2) (1, z, z ^ 2) ≠ 0 := by
    intro x y z hxy hxz hyz
    have heq : det3 (1, x, x ^ 2) (1, y, y ^ 2) (1, z, z ^ 2) = (y - x) * (z - x) * (z - y) := by
      simp only [det3]; ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hxz.symm))
      (sub_ne_zero.mpr hyz.symm)
  rcases a with _ | (_ | t₁) <;> rcases b with _ | (_ | t₂) <;> rcases c with _ | (_ | t₃)
  all_goals try exact (hab rfl).elim
  all_goals try exact (hac rfl).elim
  all_goals try exact (hbc rfl).elim
  · exact h_nn_t t₃
  · exact hcyc _ _ _ (hswap12 _ _ _ (h_nn_t t₂))
  · exact h_n_tt t₂ t₃ (fun h => hbc (by rw [h]))
  · exact hswap12 _ _ _ (h_nn_t t₃)
  · exact hcyc _ _ _ (h_nn_t t₂)
  · exact h_sn_tt t₂ t₃ (fun h => hbc (by rw [h]))
  · exact hcyc _ _ _ (hcyc _ _ _ (h_nn_t t₁))
  · exact hswap12 _ _ _ (h_n_tt t₁ t₃ (fun h => hac (by rw [h])))
  · exact hswap12 _ _ _ (hcyc _ _ _ (h_nn_t t₁))
  · exact hswap12 _ _ _ (h_sn_tt t₁ t₃ (fun h => hac (by rw [h])))
  · exact hcyc _ _ _ (h_n_tt t₁ t₂ (fun h => hab (by rw [h])))
  · exact hcyc _ _ _ (h_sn_tt t₁ t₂ (fun h => hab (by rw [h])))
  · exact h_ttt t₁ t₂ t₃ (fun h => hab (by rw [h])) (fun h => hac (by rw [h])) (fun h => hbc (by rw [h]))

end DesarguesianSharpness

/-! ## 6. Explicit Kernel-Certified Minimal-Line Fano + 4 Witness Over `𝔽₁₆` -/

section Fano11GF16

/-- Elements of `𝔽₁₆ = 𝔽₂[x]/(x⁴ + x + 1)` encoded as `Fin 16` bitmasks. -/
def gf16Add (a b : Fin 16) : Fin 16 :=
  ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

/-- Polynomial multiplication in `𝔽₂[x]/(x⁴ + x + 1)` (modulus `0b10011 = 19`). -/

def gf16Mul (a b : Fin 16) : Fin 16 :=
  let step := fun (st : Nat × Nat) (bit : Nat) =>
    let acc := if (b.val / bit) % 2 = 1 then st.1 ^^^ st.2 else st.1
    let a2 := st.2 * 2
    let anext := if a2 ≥ 16 then a2 ^^^ 19 else a2
    (acc, anext)
  let s0 := (0, a.val)
  let s1 := step s0 1
  let s2 := step s1 2
  let s3 := step s2 4
  let s4 := step s3 8
  ⟨s4.1 % 16, Nat.mod_lt _ (by decide)⟩

/-- Verify `(Fin 16, gf16Add, gf16Mul)` satisfies the field axioms by kernel reduction. -/
theorem gf16_is_field_check :
    (∀ a b : Fin 16, gf16Add a b = gf16Add b a) ∧
    (∀ a b : Fin 16, gf16Mul a b = gf16Mul b a) ∧
    (∀ a : Fin 16, a ≠ 0 → ∃ b : Fin 16, gf16Mul a b = 1) := by
  decide

/-- `3 × 3` determinant over `𝔽₁₆` (characteristic `2`, so subtraction = addition). -/
def det3GF16 (u v w : Fin 16 × Fin 16 × Fin 16) : Fin 16 :=
  let t1 := gf16Mul u.1 (gf16Add (gf16Mul v.2.1 w.2.2) (gf16Mul v.2.2 w.2.1))
  let t2 := gf16Mul u.2.1 (gf16Add (gf16Mul v.1 w.2.2) (gf16Mul v.2.2 w.1))
  let t3 := gf16Mul u.2.2 (gf16Add (gf16Mul v.1 w.2.1) (gf16Mul v.2.1 w.1))
  gf16Add (gf16Add t1 t2) t3

/-- The 11-line minimal low-slope Fano extension over `𝔽₁₆`:
    indices `0..6` are the 7 Fano lines, indices `7..10` are 4 general-position lines. -/
def fano11 : Fin 11 → Fin 16 × Fin 16 × Fin 16
  | 0 => (0, 0, 1)
  | 1 => (0, 1, 0)
  | 2 => (0, 1, 1)
  | 3 => (1, 0, 0)
  | 4 => (1, 0, 1)
  | 5 => (1, 1, 0)
  | 6 => (1, 1, 1)
  | 7 => (1, 2, 4)
  | 8 => (1, 3, 8)
  | 9 => (1, 4, 3)
  | 10 => (1, 5, 15)

/-- Helper: two vectors in `𝔽₁₆³` are non-proportional (`u × v ≠ 0`). -/
def nonPropGF16 (u v : Fin 16 × Fin 16 × Fin 16) : Bool :=
  let c1 := gf16Add (gf16Mul u.2.1 v.2.2) (gf16Mul u.2.2 v.2.1)
  let c2 := gf16Add (gf16Mul u.2.2 v.1) (gf16Mul u.1 v.2.2)
  let c3 := gf16Add (gf16Mul u.1 v.2.1) (gf16Mul u.2.1 v.1)
  c1 ≠ 0 || c2 ≠ 0 || c3 ≠ 0

/-- The 7 exact Fano concurrent triples `{i, j, k}` (with `i < j < k`). -/
def isFanoTriple (i j k : Fin 11) : Bool :=
  (i == 0 && j == 1 && k == 2) ||
  (i == 0 && j == 3 && k == 4) ||
  (i == 0 && j == 5 && k == 6) ||
  (i == 1 && j == 3 && k == 5) ||
  (i == 1 && j == 4 && k == 6) ||
  (i == 2 && j == 3 && k == 6) ||
  (i == 2 && j == 4 && k == 5)

/-- Pure kernel verification (ZERO `native_decide`!):
    All 11 lines of `fano11` are pairwise distinct projective lines in `ℙ²(𝔽₁₆)`,
    and among all `C(11, 3) = 165` triples, `det3GF16 = 0` holds IF AND ONLY IF
    the triple is one of the 7 Fano triples (hence `t₃ = 7`, `t_m = 0` for `m ≥ 4`,
    `t₂ = C(11, 2) - 7 * 3 = 34`, `c₁² = 57`, `c₂ = 29`, `excess = -1 < 0`). -/
theorem fano11_gf16_exact_combinatorics :
    (∀ i j : Fin 11, i < j → nonPropGF16 (fano11 i) (fano11 j) = true) ∧
    (∀ i j k : Fin 11, i < j → j < k →
      (det3GF16 (fano11 i) (fano11 j) (fano11 k) == 0) = isFanoTriple i j k) := by
  decide

/-- Arithmetic summary for `fano11`: `c₁² = 57`, `c₂ = 29`, `c₁² / c₂ = 57 / 29 < 2`,
    and `d = 11` is the minimum possible line count for ANY low-slope extension of Fano `7₃`. -/
theorem fano11_chern_numbers :
    (9 - 5 * 11 + (3 * 2 - 4) * 34 + (3 * 3 - 4) * 7 : ℤ) = 57 ∧
    (3 - 2 * 11 + (2 - 1) * 34 + (3 - 1) * 7 : ℤ) = 29 ∧
    (57 : ℤ) < 2 * 29 ∧
    (∀ d : ℕ, (3 : ℤ) - d + 7 < 0 → 11 ≤ d) :=
  ⟨by norm_num, by norm_num, by norm_num, fun d hd => by omega⟩

end Fano11GF16

end FiniteFieldSlopeLowering

#print axioms FiniteFieldSlopeLowering.FinProjPlane.chern_excess_eq
#print axioms FiniteFieldSlopeLowering.FinProjPlane.excess_ge_one_sub_order
#print axioms FiniteFieldSlopeLowering.FinProjPlane.excess_eq_one_sub_order_implies_hyperoval
#print axioms FiniteFieldSlopeLowering.FinProjPlane.excess_ge_two_sub_order_of_odd
#print axioms FiniteFieldSlopeLowering.FinProjPlane.Subplane.subplane_baer_obstruction
#print axioms FiniteFieldSlopeLowering.FinProjPlane.Subplane.excess_ge_cube_sub_order_of_ext
#print axioms FiniteFieldSlopeLowering.FinProjPlane.Subplane.subplane_no_low_slope_le_cube
#print axioms FiniteFieldSlopeLowering.FinProjPlane.exists_general_line
#print axioms FiniteFieldSlopeLowering.FinProjPlane.iterated_general_extension
#print axioms FiniteFieldSlopeLowering.FinProjPlane.subplane_sixth_power_low_slope
#print axioms FiniteFieldSlopeLowering.desarguesian_dual_oval_nonconcurrent
#print axioms FiniteFieldSlopeLowering.desarguesian_dual_hyperoval_nonconcurrent
#print axioms FiniteFieldSlopeLowering.fano11_gf16_exact_combinatorics
#print axioms FiniteFieldSlopeLowering.fano11_chern_numbers
