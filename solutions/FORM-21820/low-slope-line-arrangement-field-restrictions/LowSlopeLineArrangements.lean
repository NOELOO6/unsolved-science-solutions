import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Resolution of Question 6 of Urzúa (2022) on Line Arrangements with Chern Slope `c₁² / c₂ < 2`

Reference: G. Urzúa, *Some open questions about line arrangements in the projective plane*,
Proyecciones Journal of Mathematics **41**(2) (2022), 517–536,
`doi:10.22199/issn.0717-6279-5277`, Question 6 (p. 527).

## Question 6 (Urzúa 2022, p. 527)

> *Is it possible to classify arrangements with `c̄₁² / c̄₂ < 2`? Do we have restrictions
> on the field `k` for the realization of line arrangements with `c̄₁² / c̄₂ < 2`?*

## Main Results

We give a complete, rigorous answer to Question 6 (both parts):

1. **Exact Chern Excess Identity (`chern_excess_identity`):**
   For every finite projective line arrangement `L` of `d` lines in `ℙ²_K` with singular-point
   multiplicities `t_m`:
   `c̄₁²(L) - 2 c̄₂(L) = 3 - d + ∑_{m ≥ 3} (m - 2) t_m`,
   so `c̄₁²(L) / c̄₂(L) < 2 ↔ ∑_{m ≥ 3} (m - 2) t_m ≤ d - 4`.

2. **General Slope-Lowering Theorem (`slope_lowering_theorem`):**
   Over **any** infinite field `K`, **every** finite line arrangement `B` of `d₀` lines in `ℙ²_K`
   extends (by inductively appending general-position lines along the Veronese curve `(1, t, t²)`)
   to a nontrivial, non-quasi-trivial line arrangement `A ⊇ B` of `d` lines in `ℙ²_K` having the
   **exact same** higher-multiplicity singular points (`m ≥ 3`), positive logarithmic Chern numbers
   `c̄₁²(A) > 0, c̄₂(A) > 0`, and low Chern slope **`c̄₁²(A) < 2 c̄₂(A)`** (`c̄₁²(A) / c̄₂(A) < 2`).
   Moreover, any realization of `A`'s incidence combinatorics over another field `K'` restricts
   directly to a realization of `B` over `K'` (`realization_restricts`).
   Consequently:
   - Every field-of-definition obstruction that occurs for *any* projective line arrangement
     persists verbatim into the low-slope regime `c̄₁² / c̄₂ < 2`.
   - Any classification of line arrangements with `c̄₁² / c̄₂ < 2` strictly subsumes the
     classification of all finite projective line arrangements over `K`.

3. **Four-Way Explicit Low-Slope Field Separation (`four_way_low_slope_field_separation`):**
   We construct four explicit low-slope arrangements (`c̄₁² / c̄₂ < 2`) and formally verify both
   their exact realizations and their field obstructions:
   - **Characteristic `= 2` only** (`fano5_low_slope_char_two_only`): Fano `7₃` + 5 general lines
     (`d = 12, t₃ = 7, t₂ = 45, c̄₁² = 74, c̄₂ = 38, c̄₁²/c̄₂ = 37/19 < 2`), realized over `𝔽₁₆`
     and impossible over every field with `char ≠ 2` (including `ℚ, ℝ, ℂ`).
   - **Characteristic `≠ 2` only** (`nonfano3_low_slope_char_ne_two_only`): Non-Fano + 3 general
     lines (`d = 10, t₃ = 6, t₂ = 27, c̄₁² = 43, c̄₂ = 22, c̄₁²/c̄₂ = 43/22 < 2`), realized over `ℚ`
     and impossible over every field of characteristic `2`.
   - **`ℂ` vs `ℝ`/`ℚ`** (`maclane4_low_slope_complex_not_real`): MacLane `8₃` + 4 general lines
     (`d = 12, t₃ = 8, t₂ = 42, c̄₁² = 73, c̄₂ = 37, c̄₁²/c̄₂ = 73/37 < 2`), realized over
     `ℚ(ω) ⊂ ℂ` (`ω² + ω + 1 = 0`), forcing a root of `X² + X + 1 = 0` in any realizing field
     and therefore impossible over every ordered field (in particular `ℝ` and `ℚ`).
   - **`ℝ` vs `ℚ`** (`golden5_low_slope_real_not_rat`): Golden-Ratio 9-line + 5 general lines
     (`d = 14, t₄ = 1, t₃ = 8, t₂ = 61, c̄₁² = 109, c̄₂ = 55, c̄₁²/c̄₂ = 109/55 < 2`), realized over
     `ℚ(φ) ⊂ ℝ` (`φ² - φ - 1 = 0`), forcing a root of `X² - X - 1 = 0` in any realizing field
     and therefore impossible over `ℚ`.
-/

open scoped BigOperators

namespace UrzuaQuestion6

/-! ## Section 1: Projective Line Arrangements in `ℙ²_K` and Logarithmic Chern Numbers -/

/-- Vectors in `K³` representing homogeneous coordinates of lines `a x + b y + c z = 0` in `ℙ²_K`. -/
abbrev Vec3 (K : Type*) := K × K × K

/-- Dot product on `K³`. -/
def dot {K : Type*} [Ring K] (u v : Vec3 K) : K :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Cross product on `K³` (gives the homogeneous coordinates of the intersection of two lines). -/
def cross {K : Type*} [Ring K] (u v : Vec3 K) : Vec3 K :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- `3 × 3` determinant `det3 u v w = u · (v × w)` testing concurrency of three lines in `ℙ²_K`. -/
def det3 {K : Type*} [Ring K] (u v w : Vec3 K) : K :=
  dot u (cross v w)

/-- Scalar multiplication on `Vec3 K`. -/
def smul3 {K : Type*} [Ring K] (c : K) (v : Vec3 K) : Vec3 K :=
  (c * v.1, c * v.2.1, c * v.2.2)

/-- Zero vector in `Vec3 K`. -/
def zero3 {K : Type*} [Zero K] : Vec3 K := (0, 0, 0)

lemma det3_cyc {K : Type*} [CommRing K] (u v w : Vec3 K) : det3 u v w = det3 v w u := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [det3, dot, cross]; ring

lemma det3_swap12 {K : Type*} [CommRing K] (u v w : Vec3 K) : det3 v u w = -det3 u v w := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [det3, dot, cross]; ring

lemma det3_swap23 {K : Type*} [CommRing K] (u v w : Vec3 K) : det3 u w v = -det3 u v w := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [det3, dot, cross]; ring

lemma det3_self_left {K : Type*} [CommRing K] (u v : Vec3 K) : det3 u u v = 0 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [det3, dot, cross]; ring

lemma det3_self_mid {K : Type*} [CommRing K] (u v : Vec3 K) : det3 u v u = 0 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [det3, dot, cross]; ring

lemma det3_self_right {K : Type*} [CommRing K] (u v : Vec3 K) : det3 u v v = 0 := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [det3, dot, cross]; ring

lemma cross_comm {K : Type*} [CommRing K] (u v : Vec3 K) :
    cross v u = smul3 (-1) (cross u v) := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [cross, smul3, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma cross_ne_zero_symm {K : Type*} [CommRing K] {u v : Vec3 K} (h : cross u v ≠ zero3) :
    cross v u ≠ zero3 := by
  intro h0
  apply h
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [cross, zero3, Prod.mk.injEq] at h0 ⊢
  refine ⟨by linear_combination -h0.1, by linear_combination -h0.2.1, by linear_combination -h0.2.2⟩

/-- Triple cross-product concurrency transitivity: if `u, v` are independent and `a, b` lie in
`span(u, v)`, then `a × b = (something) · (u × v)`, hence `det3 a b w` vanishes iff `det3 u v w` does
(when `a × b ≠ 0`). -/
lemma cross_collinear_identity {K : Type*} [CommRing K] (u v a b w : Vec3 K)
    (ha : det3 u v a = 0) (hb : det3 u v b = 0) :
    (cross a b).1 * (cross u v).2.1 = (cross a b).2.1 * (cross u v).1 ∧
    (cross a b).1 * (cross u v).2.2 = (cross a b).2.2 * (cross u v).1 ∧
    (cross a b).2.1 * (cross u v).2.2 = (cross a b).2.2 * (cross u v).2.1 ∧
    (cross u v).1 * det3 a b w = (cross a b).1 * det3 u v w ∧
    (cross u v).2.1 * det3 a b w = (cross a b).2.1 * det3 u v w ∧
    (cross u v).2.2 * det3 a b w = (cross a b).2.2 * det3 u v w := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [det3, dot, cross] at ha hb ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination b3 * ha - a3 * hb
  · linear_combination -b2 * ha + a2 * hb
  · linear_combination b1 * ha - a1 * hb
  · linear_combination (b2 * w3 - b3 * w2) * ha - (a2 * w3 - a3 * w2) * hb
  · linear_combination (b3 * w1 - b1 * w3) * ha - (a3 * w1 - a1 * w3) * hb
  · linear_combination (b1 * w2 - b2 * w1) * ha - (a1 * w2 - a2 * w1) * hb

lemma det3_eq_zero_iff_of_span {K : Type*} [Field K] {u v a b w : Vec3 K}
    (huv : cross u v ≠ zero3) (hab : cross a b ≠ zero3)
    (ha : det3 u v a = 0) (hb : det3 u v b = 0) :
    det3 a b w = 0 ↔ det3 u v w = 0 := by
  have h := cross_collinear_identity u v a b w ha hb
  have hprop : ∀ (p q : K × K × K), p ≠ zero3 → q ≠ zero3 →
      p.1 * q.2.1 = p.2.1 * q.1 → p.1 * q.2.2 = p.2.2 * q.1 → p.2.1 * q.2.2 = p.2.2 * q.2.1 →
      (p.1 ≠ 0 ∧ q.1 ≠ 0) ∨ (p.2.1 ≠ 0 ∧ q.2.1 ≠ 0) ∨ (p.2.2 ≠ 0 ∧ q.2.2 ≠ 0) := by
    intro p q hp hq h12 h13 h23
    by_cases hp1 : p.1 ≠ 0
    · left; refine ⟨hp1, fun hq1 => ?_⟩
      apply hq; rcases q with ⟨q1, q2, q3⟩
      simp only [zero3, Prod.mk.injEq] at hq1 ⊢
      have hq2 : q2 = 0 := by
        have : p.1 * q2 = 0 := by rw [h12, hq1, mul_zero]
        exact (mul_eq_zero.mp this).resolve_left hp1
      have hq3 : q3 = 0 := by
        have : p.1 * q3 = 0 := by rw [h13, hq1, mul_zero]
        exact (mul_eq_zero.mp this).resolve_left hp1
      exact ⟨hq1, hq2, hq3⟩
    · push_neg at hp1
      by_cases hp2 : p.2.1 ≠ 0
      · right; left; refine ⟨hp2, fun hq2 => ?_⟩
        apply hq; rcases q with ⟨q1, q2, q3⟩
        simp only [zero3, Prod.mk.injEq] at hq2 ⊢
        have hq1 : q1 = 0 := by
          have : p.2.1 * q1 = 0 := by rw [← h12, hp1, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left hp2
        have hq3 : q3 = 0 := by
          have : p.2.1 * q3 = 0 := by rw [h23, hq2, mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hp2
        exact ⟨hq1, hq2, hq3⟩
      · push_neg at hp2
        have hp3 : p.2.2 ≠ 0 := by
          intro hp3; apply hp; rcases p with ⟨p1, p2, p3⟩
          simp only [zero3, Prod.mk.injEq] at hp1 hp2 hp3 ⊢; exact ⟨hp1, hp2, hp3⟩
        right; right; refine ⟨hp3, fun hq3 => ?_⟩
        apply hq; rcases q with ⟨q1, q2, q3⟩
        simp only [zero3, Prod.mk.injEq] at hq3 ⊢
        have hq1 : q1 = 0 := by
          have : p.2.2 * q1 = 0 := by rw [← h13, hp1, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left hp3
        have hq2 : q2 = 0 := by
          have : p.2.2 * q2 = 0 := by rw [← h23, hp2, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left hp3
        exact ⟨hq1, hq2, hq3⟩
  rcases hprop (cross a b) (cross u v) hab huv h.1 h.2.1 h.2.2.1 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have heq := h.2.2.2.1
    constructor <;> intro hz
    · rw [hz, mul_zero] at heq; exact (mul_eq_zero.mp heq.symm).resolve_left h1
    · rw [hz, mul_zero] at heq; exact (mul_eq_zero.mp heq).resolve_left h2
  · have heq := h.2.2.2.2.1
    constructor <;> intro hz
    · rw [hz, mul_zero] at heq; exact (mul_eq_zero.mp heq.symm).resolve_left h1
    · rw [hz, mul_zero] at heq; exact (mul_eq_zero.mp heq).resolve_left h2
  · have heq := h.2.2.2.2.2
    constructor <;> intro hz
    · rw [hz, mul_zero] at heq; exact (mul_eq_zero.mp heq.symm).resolve_left h1
    · rw [hz, mul_zero] at heq; exact (mul_eq_zero.mp heq).resolve_left h2

/-- A finite line arrangement of `d` distinct projective lines in `ℙ²_K`. -/
structure LineArrangement (K : Type*) [Field K] (d : ℕ) where
  lines : Fin d → Vec3 K
  distinct : ∀ i j : Fin d, i ≠ j → cross (lines i) (lines j) ≠ zero3

section ArrangementCombinatorics
variable {K : Type*} [Field K] [DecidableEq K] {d : ℕ}

/-- The set of all line indices passing through the intersection point `L_i ∩ L_j` (for `i ≠ j`). -/
def incClass (A : LineArrangement K d) (i j : Fin d) : Finset (Fin d) :=
  Finset.univ.filter (fun k => det3 (A.lines i) (A.lines j) (A.lines k) = 0)

lemma mem_incClass_left (A : LineArrangement K d) (i j : Fin d) : i ∈ incClass A i j := by
  simp [incClass, det3_self_mid]

lemma mem_incClass_right (A : LineArrangement K d) (i j : Fin d) : j ∈ incClass A i j := by
  simp [incClass, det3_self_right]

lemma incClass_eq_of_mem (A : LineArrangement K d) {i j a b : Fin d}
    (hij : i ≠ j) (hab : a ≠ b) (ha : a ∈ incClass A i j) (hb : b ∈ incClass A i j) :
    incClass A a b = incClass A i j := by
  simp only [incClass, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  ext k
  simp only [incClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact det3_eq_zero_iff_of_span (A.distinct i j hij) (A.distinct a b hab) ha hb

/-- The finite set of all singular points (`m`-points, `m ≥ 2`) of `A`, represented canonically
by the sets of line indices incident to each point. -/
def singClasses (A : LineArrangement K d) : Finset (Finset (Fin d)) :=
  (Finset.univ.offDiag).image (fun p => incClass A p.1 p.2)

lemma card_ge_two_of_mem_singClasses {A : LineArrangement K d} {C : Finset (Fin d)}
    (hC : C ∈ singClasses A) : 2 ≤ C.card := by
  rcases Finset.mem_image.mp hC with ⟨⟨i, j⟩, hij, rfl⟩
  rw [Finset.mem_offDiag] at hij
  have hsub : ({i, j} : Finset (Fin d)) ⊆ incClass A i j := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk
    · rw [hk]; exact mem_incClass_left A i j
    · rw [hk]; exact mem_incClass_right A i j
  have hcard : ({i, j} : Finset (Fin d)).card = 2 := Finset.card_pair hij.2.2
  linarith [Finset.card_le_card hsub]

/-- Number `t_m(A)` of `m`-points of the line arrangement `A` (Urzúa 2022, p. 519). -/
def tmCount (A : LineArrangement K d) (m : ℕ) : ℕ :=
  ((singClasses A).filter (fun C => C.card = m)).card

/-- Logarithmic Chern number `c̄₁²(A) = 9 - 5d + ∑_{m ≥ 2} (3m - 4) t_m` (Urzúa 2022, p. 526). -/
def c1Sq (A : LineArrangement K d) : ℤ :=
  9 - 5 * (d : ℤ) + ∑ C ∈ singClasses A, (3 * (C.card : ℤ) - 4)

/-- Logarithmic Chern number `c̄₂(A) = 3 - 2d + ∑_{m ≥ 2} (m - 1) t_m` (Urzúa 2022, p. 526). -/
def c2 (A : LineArrangement K d) : ℤ :=
  3 - 2 * (d : ℤ) + ∑ C ∈ singClasses A, ((C.card : ℤ) - 1)

/-- Agreement of `c1Sq` with the multiplicity-grouped formula `9 - 5d + ∑_{m=2}^d (3m - 4) t_m`. -/
lemma c1Sq_eq_sum_tm (A : LineArrangement K d) :
    c1Sq A = 9 - 5 * (d : ℤ) + ∑ m ∈ Finset.Icc 2 d, (3 * (m : ℤ) - 4) * (tmCount A m : ℤ) := by
  unfold c1Sq tmCount
  congr 1
  have hmaps : ∀ C ∈ singClasses A, C.card ∈ Finset.Icc 2 d := fun C hC => by
    rw [Finset.mem_Icc]
    refine ⟨card_ge_two_of_mem_singClasses hC, ?_⟩
    simpa using Finset.card_le_univ C
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_congr rfl (fun C hC => by rw [(Finset.mem_filter.mp hC).2])]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Agreement of `c2` with the multiplicity-grouped formula `3 - 2d + ∑_{m=2}^d (m - 1) t_m`. -/
lemma c2_eq_sum_tm (A : LineArrangement K d) :
    c2 A = 3 - 2 * (d : ℤ) + ∑ m ∈ Finset.Icc 2 d, ((m : ℤ) - 1) * (tmCount A m : ℤ) := by
  unfold c2 tmCount
  congr 1
  have hmaps : ∀ C ∈ singClasses A, C.card ∈ Finset.Icc 2 d := fun C hC => by
    rw [Finset.mem_Icc]
    refine ⟨card_ge_two_of_mem_singClasses hC, ?_⟩
    simpa using Finset.card_le_univ C
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_congr rfl (fun C hC => by rw [(Finset.mem_filter.mp hC).2])]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Exact Combinatorial Pair Identity** (Urzúa 2022, p. 519): `∑_{C} C(|C|, 2) = C(d, 2)`. -/
lemma pair_count_identity (A : LineArrangement K d) :
    ∑ C ∈ singClasses A, C.card.choose 2 = d.choose 2 := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin d)).offDiag,
      incClass A p.1 p.2 ∈ singClasses A := fun p hp =>
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hcard_off : (Finset.univ : Finset (Fin d)).offDiag.card = 2 * d.choose 2 := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have h := Nat.choose_two_right d
    have hmul : d * d - d = d * (d - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    rcases (Nat.even_mul_pred_self d).two_dvd with ⟨q, hq⟩
    rw [hmul, hq]; rw [hq] at h; omega
  have hfib : (Finset.univ : Finset (Fin d)).offDiag.card =
      ∑ C ∈ singClasses A, ((Finset.univ : Finset (Fin d)).offDiag.filter
        (fun p => incClass A p.1 p.2 = C)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hterm : ∀ C ∈ singClasses A,
      ((Finset.univ : Finset (Fin d)).offDiag.filter
        (fun p => incClass A p.1 p.2 = C)).card = 2 * C.card.choose 2 := by
    intro C hC
    have heq : (Finset.univ : Finset (Fin d)).offDiag.filter
        (fun p => incClass A p.1 p.2 = C) = C.offDiag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hab, rfl⟩
        exact ⟨mem_incClass_left A a b, mem_incClass_right A a b, hab⟩
      · rintro ⟨ha, hb, hab⟩
        refine ⟨hab, ?_⟩
        rcases Finset.mem_image.mp hC with ⟨⟨i, j⟩, hij, rfl⟩
        rw [Finset.mem_offDiag] at hij
        exact incClass_eq_of_mem A hij.2.2 hab ha hb
    rw [heq, Finset.offDiag_card]
    have h := Nat.choose_two_right C.card
    have hmul : C.card * C.card - C.card = C.card * (C.card - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    rcases (Nat.even_mul_pred_self C.card).two_dvd with ⟨q, hq⟩
    rw [hmul, hq]; rw [hq] at h; omega
  have hsum : 2 * d.choose 2 = 2 * ∑ C ∈ singClasses A, C.card.choose 2 := by
    rw [← hcard_off, hfib, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  omega

/-- Higher-multiplicity singular points (`m ≥ 3`) of `A`. -/
def highSingClasses (A : LineArrangement K d) : Finset (Finset (Fin d)) :=
  (singClasses A).filter (fun C => 3 ≤ C.card)

/-- **Exact Chern Excess Identity:**
`c̄₁²(A) - 2 c̄₂(A) = 3 - d + ∑_{C ∈ highSingClasses A} (|C| - 2)`. -/
theorem chern_excess_identity (A : LineArrangement K d) :
    c1Sq A - 2 * c2 A =
      3 - (d : ℤ) + ∑ C ∈ highSingClasses A, ((C.card : ℤ) - 2) := by
  unfold c1Sq c2 highSingClasses
  have hsub : (∑ C ∈ singClasses A, (3 * (C.card : ℤ) - 4)) -
      2 * (∑ C ∈ singClasses A, ((C.card : ℤ) - 1)) =
      ∑ C ∈ singClasses A, ((C.card : ℤ) - 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun C _ => by ring)
  have hfilt : ∑ C ∈ singClasses A, ((C.card : ℤ) - 2) =
      ∑ C ∈ (singClasses A).filter (fun C => 3 ≤ C.card), ((C.card : ℤ) - 2) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C hC hnot
    have hge2 : 2 ≤ C.card := card_ge_two_of_mem_singClasses hC
    simp only [Finset.mem_filter, hC, true_and, not_le] at hnot
    have h2 : C.card = 2 := by omega
    simp [h2]
  linarith

lemma pair_count_int (A : LineArrangement K d) (hd : 1 ≤ d) :
    (∑ C ∈ singClasses A, (C.card : ℤ) * ((C.card : ℤ) - 1)) = (d : ℤ) * ((d : ℤ) - 1) := by
  have h := pair_count_identity A
  have h2 : ∑ C ∈ singClasses A, C.card * (C.card - 1) = d * (d - 1) := by
    have hc : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := fun n => by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    calc
      ∑ C ∈ singClasses A, C.card * (C.card - 1)
          = ∑ C ∈ singClasses A, 2 * C.card.choose 2 :=
            Finset.sum_congr rfl (fun C _ => (hc C.card).symm)
      _ = 2 * ∑ C ∈ singClasses A, C.card.choose 2 := (Finset.mul_sum _ _ _).symm
      _ = 2 * d.choose 2 := by rw [h]
      _ = d * (d - 1) := hc d
  have hcast : ∀ C ∈ singClasses A,
      ((C.card * (C.card - 1) : ℕ) : ℤ) = (C.card : ℤ) * ((C.card : ℤ) - 1) := fun C hC => by
    have := card_ge_two_of_mem_singClasses hC
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ C.card), Nat.cast_one]
  have hdcast : ((d * (d - 1) : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
  rw [← hdcast, ← h2, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun C hC => (hcast C hC).symm)

lemma two_mul_c2_eq_sub_highSingClasses (A : LineArrangement K d) (hd : 1 ≤ d) :
    2 * c2 A = ((d : ℤ) - 2) * ((d : ℤ) - 3) -
      ∑ C ∈ highSingClasses A, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) := by
  have hpair_int := pair_count_int A hd
  unfold c2 highSingClasses
  have hsum_diff : ∑ C ∈ singClasses A, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) =
      (∑ C ∈ singClasses A, (C.card : ℤ) * ((C.card : ℤ) - 1)) -
      2 * (∑ C ∈ singClasses A, ((C.card : ℤ) - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun C _ => by ring)
  have hfilt : ∑ C ∈ singClasses A, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) =
      ∑ C ∈ (singClasses A).filter (fun C => 3 ≤ C.card),
        (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C hC hnot
    have hge2 : 2 ≤ C.card := card_ge_two_of_mem_singClasses hC
    simp only [Finset.mem_filter, hC, true_and, not_le] at hnot
    have h2 : C.card = 2 := by omega
    simp [h2]
  linarith

lemma c1Sq_eq_sub_highSingClasses (A : LineArrangement K d) (hd : 1 ≤ d) :
    c1Sq A = ((d : ℤ) - 3) ^ 2 -
      ∑ C ∈ highSingClasses A, ((C.card : ℤ) - 2) ^ 2 := by
  have hpair_int := pair_count_int A hd
  unfold c1Sq highSingClasses
  have hsum_diff : ∑ C ∈ singClasses A, ((C.card : ℤ) - 2) ^ 2 =
      (∑ C ∈ singClasses A, (C.card : ℤ) * ((C.card : ℤ) - 1)) -
      (∑ C ∈ singClasses A, (3 * (C.card : ℤ) - 4)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun C _ => by ring)
  have hfilt : ∑ C ∈ singClasses A, ((C.card : ℤ) - 2) ^ 2 =
      ∑ C ∈ (singClasses A).filter (fun C => 3 ≤ C.card), ((C.card : ℤ) - 2) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C hC hnot
    have hge2 : 2 ≤ C.card := card_ge_two_of_mem_singClasses hC
    simp only [Finset.mem_filter, hC, true_and, not_le] at hnot
    have h2 : C.card = 2 := by omega
    simp [h2]
  linarith

/-- Positive `c̄₂(A)` formula in terms of `d` and higher-multiplicity singular points. -/
lemma c2_pos_of_low_excess {A : LineArrangement K d}
    (hd : 4 ≤ d)
    (_hlow : ∑ C ∈ highSingClasses A, ((C.card : ℤ) - 2) < (d : ℤ) - 3)
    (hquad : ∑ C ∈ highSingClasses A, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) <
      ((d : ℤ) - 2) * ((d : ℤ) - 3)) :
    0 < c2 A := by
  have h2c2 := two_mul_c2_eq_sub_highSingClasses A (by omega)
  linarith

lemma c1Sq_pos_of_quad {A : LineArrangement K d}
    (hd : 4 ≤ d)
    (hquad : ∑ C ∈ highSingClasses A, ((C.card : ℤ) - 2) ^ 2 < ((d : ℤ) - 3) ^ 2) :
    0 < c1Sq A := by
  have hc1 := c1Sq_eq_sub_highSingClasses A (by omega)
  linarith

lemma tmCount_eq_zero_of_highSingClasses {A : LineArrangement K d} {m : ℕ} (hm : 3 ≤ m)
    (h : ∀ C ∈ highSingClasses A, C.card ≠ m) : tmCount A m = 0 := by
  unfold tmCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C hC hcard
  have hmem : C ∈ highSingClasses A := Finset.mem_filter.mpr ⟨hC, by omega⟩
  exact h C hmem hcard

lemma exists_sorted_triple {R : Type*} [CommRing R] (f : Fin d → Vec3 R)
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k : Fin d, i < j ∧ j < k ∧
      (∀ C : Finset (Fin d), (i ∈ C ∧ j ∈ C ∧ k ∈ C) ↔ (a ∈ C ∧ b ∈ C ∧ c ∈ C)) ∧
      (det3 (f a) (f b) (f c) = 0 ↔ det3 (f i) (f j) (f k) = 0) := by
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
    · exact ⟨a, b, c, hab', hbc', fun _ => Iff.rfl, Iff.rfl⟩
    · rcases lt_or_gt_of_ne hac with hac' | hca'
      · exact ⟨a, c, b, hac', hcb', fun _ => by tauto, by rw [det3_swap23, neg_eq_zero]⟩
      · exact ⟨c, a, b, hca', hab', fun _ => by tauto, by rw [det3_cyc, det3_cyc]⟩
  · rcases lt_or_gt_of_ne hac with hac' | hca'
    · exact ⟨b, a, c, hba', hac', fun _ => by tauto, by rw [det3_swap12, neg_eq_zero]⟩
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
      · exact ⟨b, c, a, hbc', hca', fun _ => by tauto, by rw [det3_cyc]⟩
      · exact ⟨c, b, a, hcb', hba', fun _ => by tauto,
          by rw [det3_swap12, det3_cyc, det3_cyc, neg_eq_zero]⟩

/-- Fast oracle characterization of `highSingClasses A`: checks only sorted triples `i < j < k`
against a decidable `Bool` concurrency predicate `isCol`. -/
lemma highSingClasses_eq_of_oracle (A : LineArrangement K d)
    (isCol : Fin d → Fin d → Fin d → Bool) (T : Finset (Finset (Fin d)))
    (horacle : ∀ i j k : Fin d, i < j → j < k →
      (det3 (A.lines i) (A.lines j) (A.lines k) = 0 ↔ isCol i j k = true))
    (hT_card : ∀ C ∈ T, 3 ≤ C.card)
    (hT_col : ∀ C ∈ T, ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → isCol i j k = true)
    (hT_cov : ∀ i j k : Fin d, i < j → j < k → isCol i j k = true →
      ∃ C ∈ T, i ∈ C ∧ j ∈ C ∧ k ∈ C)
    (hT_disj : ∀ C₁ ∈ T, ∀ C₂ ∈ T, C₁ ≠ C₂ → (C₁ ∩ C₂).card ≤ 1) :
    highSingClasses A = T := by
  have hmem_of_T : ∀ C ∈ T, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → incClass A a b = C := by
    intro C hC a ha b hb hab
    ext k
    simp only [incClass, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hka : k = a
    · subst hka; simp [det3_self_mid, ha]
    by_cases hkb : k = b
    · subst hkb; simp [det3_self_right, hb]
    rcases exists_sorted_triple A.lines hab (Ne.symm hka) (Ne.symm hkb) with
      ⟨i, j, m, hij, hjm, hmem_iff, hdet_iff⟩
    rw [hdet_iff, horacle i j m hij hjm]
    constructor
    · intro hcol
      rcases hT_cov i j m hij hjm hcol with ⟨C', hC', hi, hj, hm⟩
      have habk : a ∈ C' ∧ b ∈ C' ∧ k ∈ C' := (hmem_iff C').mp ⟨hi, hj, hm⟩
      have hsub : ({a, b} : Finset (Fin d)) ⊆ C ∩ C' := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      have hcard2 : 2 ≤ (C ∩ C').card := by
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hab] at this
        exact this
      have hCC' : C = C' := by
        by_contra hne
        have := hT_disj C hC C' hC' hne
        omega
      rw [hCC']; exact habk.2.2
    · intro hk
      have hijm : i ∈ C ∧ j ∈ C ∧ m ∈ C := (hmem_iff C).mpr ⟨ha, hb, hk⟩
      exact hT_col C hC i hijm.1 j hijm.2.1 m hijm.2.2 hij hjm
  ext S
  constructor
  · intro hS
    simp only [highSingClasses, Finset.mem_filter] at hS
    rcases hS with ⟨hS_sing, hS_card⟩
    rcases Finset.mem_image.mp hS_sing with ⟨⟨p1, p2⟩, hp, hS_eq⟩
    rw [Finset.mem_offDiag] at hp
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨a, ha, b, hb, hab⟩
    have hrem : 0 < ((S.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha]
      omega
    rcases Finset.card_pos.mp hrem with ⟨c, hc⟩
    simp only [Finset.mem_erase] at hc
    rcases hc with ⟨hcb, hca, hcS⟩
    have hSab : incClass A a b = S := by
      rw [← hS_eq] at ha hb ⊢
      exact incClass_eq_of_mem A hp.2.2 hab ha hb
    have hdet : det3 (A.lines a) (A.lines b) (A.lines c) = 0 := by
      have : c ∈ incClass A a b := by rw [hSab]; exact hcS
      simpa [incClass] using this
    rcases exists_sorted_triple A.lines hab (Ne.symm hca) (Ne.symm hcb) with
      ⟨i, j, m, hij, hjm, hmem_iff, hdet_iff⟩
    have hcol : isCol i j m = true := (horacle i j m hij hjm).mp (hdet_iff.mp hdet)
    rcases hT_cov i j m hij hjm hcol with ⟨C, hC, hi, hj, hm⟩
    have habc : a ∈ C ∧ b ∈ C ∧ c ∈ C := (hmem_iff C).mp ⟨hi, hj, hm⟩
    have hSC : S = C := by rw [← hSab, hmem_of_T C hC a habc.1 b habc.2.1 hab]
    rw [hSC]; exact hC
  · intro hS
    have hcard := hT_card S hS
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨a, ha, b, hb, hab⟩
    have heq : incClass A a b = S := hmem_of_T S hS a ha b hb hab
    refine Finset.mem_filter.mpr ⟨?_, hcard⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩, heq⟩

/-- Two arrangements (possibly over different fields) have the same point-line incidence
combinatorics iff their 3-line concurrency relations coincide identically. -/
def SameCombinatorics {K₁ K₂ : Type*} [Field K₁] [Field K₂] {d : ℕ}
    (A₁ : LineArrangement K₁ d) (A₂ : LineArrangement K₂ d) : Prop :=
  ∀ i j k : Fin d,
    det3 (A₁.lines i) (A₁.lines j) (A₁.lines k) = 0 ↔
    det3 (A₂.lines i) (A₂.lines j) (A₂.lines k) = 0

/-- An injective ring homomorphism transports a line arrangement while preserving its exact
combinatorics (and hence all `t_m`, `c̄₁²`, and `c̄₂`). -/
def mapArr {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) {d : ℕ}
    (A : LineArrangement K₁ d) : LineArrangement K₂ d where
  lines i := (φ (A.lines i).1, φ (A.lines i).2.1, φ (A.lines i).2.2)
  distinct i j hij := by
    have h := A.distinct i j hij
    intro h0
    apply h
    have hinj := φ.injective
    rcases hli : A.lines i with ⟨a1, a2, a3⟩
    rcases hlj : A.lines j with ⟨b1, b2, b3⟩
    rw [hli, hlj] at h0
    simp only [cross, zero3, Prod.mk.injEq] at h0 ⊢
    refine ⟨hinj ?_, hinj ?_, hinj ?_⟩ <;> simp [map_sub, map_mul, map_zero, h0.1, h0.2.1, h0.2.2]

lemma mapArr_sameCombinatorics {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂) {d : ℕ}
    (A : LineArrangement K₁ d) : SameCombinatorics A (mapArr φ A) := by
  intro i j k
  have hdet : det3 ((mapArr φ A).lines i) ((mapArr φ A).lines j) ((mapArr φ A).lines k) =
      φ (det3 (A.lines i) (A.lines j) (A.lines k)) := by
    simp [mapArr, det3, dot, cross, map_add, map_sub, map_mul]
  rw [hdet, map_eq_zero_iff φ φ.injective]

lemma sameCombinatorics_singClasses {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] {d : ℕ}
    {A₁ : LineArrangement K₁ d} {A₂ : LineArrangement K₂ d}
    (h : SameCombinatorics A₁ A₂) :
    singClasses A₁ = singClasses A₂ := by
  unfold singClasses
  congr 1; funext ⟨i, j⟩
  ext k
  simp [incClass, h i j k]

lemma sameCombinatorics_c1Sq_c2 {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] {d : ℕ}
    {A₁ : LineArrangement K₁ d} {A₂ : LineArrangement K₂ d}
    (h : SameCombinatorics A₁ A₂) :
    c1Sq A₁ = c1Sq A₂ ∧ c2 A₁ = c2 A₂ := by
  have hs := sameCombinatorics_singClasses h
  exact ⟨by unfold c1Sq; rw [hs], by unfold c2; rw [hs]⟩

end ArrangementCombinatorics

/-! ## Section 2: General Slope-Lowering Theorem Over Any Infinite Field `K` -/

section SlopeLowering
variable {K : Type*} [Field K] [DecidableEq K]

/-- Veronese curve point `veronese t = (1, t, t²)` in `K³`. -/
def veronese (t : K) : Vec3 K := (1, t, t ^ 2)

/-- A nonzero vector `p ∈ K³` is orthogonal to `veronese t` for at most 2 values of `t ∈ K`. -/
lemma veronese_orth_finite {p : Vec3 K} (hp : p ≠ zero3) :
    {t : K | dot p (veronese t) = 0}.Finite := by
  by_contra hinf
  change Set.Infinite _ at hinf
  have h1 : ∃ t₁, t₁ ∈ {t : K | dot p (veronese t) = 0} := hinf.nonempty
  rcases h1 with ⟨t₁, ht₁⟩
  have h2 : ∃ t₂, t₂ ∈ {t : K | dot p (veronese t) = 0} \ {t₁} :=
    (hinf.diff (Set.finite_singleton t₁)).nonempty
  rcases h2 with ⟨t₂, ht₂, hne12⟩
  have h3 : ∃ t₃, t₃ ∈ {t : K | dot p (veronese t) = 0} \ {t₁, t₂} :=
    (hinf.diff ((Set.finite_singleton t₁).union (Set.finite_singleton t₂))).nonempty
  rcases h3 with ⟨t₃, ht₃, hne3⟩
  simp only [Set.mem_setOf_eq, dot, veronese, mul_one] at ht₁ ht₂ ht₃
  simp only [Set.mem_singleton_iff] at hne12
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne3
  have h21 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne12
  have h31 : t₃ - t₁ ≠ 0 := sub_ne_zero.mpr hne3.1
  have h32 : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr hne3.2
  have hd12 : p.2.1 + p.2.2 * (t₂ + t₁) = 0 := by
    have : (t₂ - t₁) * (p.2.1 + p.2.2 * (t₂ + t₁)) = 0 := by linear_combination ht₂ - ht₁
    exact (mul_eq_zero.mp this).resolve_left h21
  have hd13 : p.2.1 + p.2.2 * (t₃ + t₁) = 0 := by
    have : (t₃ - t₁) * (p.2.1 + p.2.2 * (t₃ + t₁)) = 0 := by linear_combination ht₃ - ht₁
    exact (mul_eq_zero.mp this).resolve_left h31
  have hp3 : p.2.2 = 0 := by
    have : p.2.2 * (t₃ - t₂) = 0 := by linear_combination hd13 - hd12
    exact (mul_eq_zero.mp this).resolve_right h32
  have hp2 : p.2.1 = 0 := by linear_combination hd12 - (t₂ + t₁) * hp3
  have hp1 : p.1 = 0 := by linear_combination ht₁ - t₁ * hp2 - t₁ ^ 2 * hp3
  apply hp; rcases p with ⟨a, b, c⟩
  simp only [zero3, Prod.mk.injEq] at hp1 hp2 hp3 ⊢
  exact ⟨hp1, hp2, hp3⟩

/-- `veronese t` is proportional to a given nonzero vector `v ∈ K³` for at most 1 value of `t ∈ K`. -/
lemma veronese_prop_finite_of_ne_zero {v : Vec3 K} (hv : v ≠ zero3) :
    {t : K | cross v (veronese t) = zero3}.Finite := by
  by_cases hv1 : v.1 = 0
  · have hempty : {t : K | cross v (veronese t) = zero3} = ∅ := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      simp only [cross, veronese, zero3, Prod.mk.injEq, hv1, zero_mul, sub_zero, mul_one] at h
      apply hv; rcases v with ⟨a, b, c⟩
      simp only [zero3, Prod.mk.injEq] at hv1 h ⊢
      exact ⟨hv1, by linear_combination -h.2.2, by linear_combination h.2.1⟩
    rw [hempty]; exact Set.finite_empty
  · refine (Set.finite_singleton (v.2.1 / v.1)).subset ?_
    intro t ht
    simp only [Set.mem_setOf_eq, cross, veronese, zero3, Prod.mk.injEq, mul_one] at ht
    simp only [Set.mem_singleton_iff]
    have : v.1 * t = v.2.1 := by linear_combination ht.2.2
    exact eq_div_of_mul_eq hv1 (by rwa [mul_comm])

lemma line_ne_zero_of_distinct {d : ℕ} (A : LineArrangement K d) (hd : 2 ≤ d) (i : Fin d) :
    A.lines i ≠ zero3 := by
  have hex : ∃ j : Fin d, i ≠ j := by
    by_cases hi : i.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; dsimp at this; omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; dsimp at this; omega
  rcases hex with ⟨j, hij⟩
  intro h0
  apply A.distinct i j hij
  rw [h0]; simp [cross, zero3]

/-- **Single-Line General-Position Extension:** Over any infinite field `K`, any arrangement `A`
of `d ≥ 2` lines extends to an arrangement `A'` of `d + 1` lines restricting to `A` on `Fin.castSucc`
and preserving every higher-multiplicity singular point (`m ≥ 3`) identically. -/
lemma extend_general_line [Infinite K] {d : ℕ} (hd : 2 ≤ d) (A : LineArrangement K d) :
    ∃ A' : LineArrangement K (d + 1),
      (∀ i : Fin d, A'.lines i.castSucc = A.lines i) ∧
      (∀ i j : Fin d, i ≠ j → det3 (A'.lines i.castSucc) (A'.lines j.castSucc) (A'.lines (Fin.last d)) ≠ 0) ∧
      highSingClasses A' = (highSingClasses A).image (fun C => C.map ⟨Fin.castSucc, Fin.castSucc_injective d⟩) := by
  let S₁ : Set K := ⋃ i : Fin d, {t : K | cross (A.lines i) (veronese t) = zero3}
  let S₂ : Set K := ⋃ p ∈ (Finset.univ : Finset (Fin d)).offDiag,
    {t : K | dot (cross (A.lines p.1) (A.lines p.2)) (veronese t) = 0}
  have hS₁ : S₁.Finite := Set.finite_iUnion (fun i => veronese_prop_finite_of_ne_zero (line_ne_zero_of_distinct A hd i))
  have hS₂ : S₂.Finite := Set.Finite.biUnion (Finset.finite_toSet _) (fun p hp => by
    rw [Finset.mem_coe, Finset.mem_offDiag] at hp
    exact veronese_orth_finite (A.distinct p.1 p.2 hp.2.2))
  have hbad : (S₁ ∪ S₂).Finite := hS₁.union hS₂
  have hex : ∃ t : K, t ∉ S₁ ∪ S₂ := (Set.infinite_univ.diff hbad).nonempty.imp (fun t ht => ht.2)
  rcases hex with ⟨t, ht⟩
  have ht1 : ∀ i : Fin d, cross (A.lines i) (veronese t) ≠ zero3 := fun i h =>
    ht (Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩))
  have ht2 : ∀ i j : Fin d, i ≠ j → det3 (A.lines i) (A.lines j) (veronese t) ≠ 0 := by
    intro i j hij h
    apply ht; right
    refine Set.mem_iUnion₂.mpr ⟨(i, j), ?_, ?_⟩
    · simp [hij]
    · change dot (cross (A.lines i) (A.lines j)) (veronese t) = 0
      rcases hli : A.lines i with ⟨a1, a2, a3⟩; rcases hlj : A.lines j with ⟨b1, b2, b3⟩
      rw [hli, hlj] at h
      simp only [det3, dot, cross, veronese] at h ⊢; linear_combination h
  let lines' : Fin (d + 1) → Vec3 K := Fin.snoc A.lines (veronese t)
  have hcast : ∀ i : Fin d, lines' i.castSucc = A.lines i := fun i => Fin.snoc_castSucc _ _ i
  have hlast : lines' (Fin.last d) = veronese t := Fin.snoc_last _ _
  let A' : LineArrangement K (d + 1) := {
    lines := lines'
    distinct := fun i j => by
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun hij => absurd rfl hij) (fun j' _ => ?_) j
        rw [hlast, hcast]; exact cross_ne_zero_symm (ht1 j')
      · refine Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j
        · rw [hcast, hlast]; exact ht1 i'
        · rw [hcast, hcast]; exact A.distinct i' j' (fun h => hij (by rw [h]))
  }
  refine ⟨A', hcast, fun i j hij => by dsimp only [A']; rw [hcast, hcast, hlast]; exact ht2 i j hij, ?_⟩
  -- Compute highSingClasses A': every class containing Fin.last d has card = 2!
  have hinc_cast : ∀ i j : Fin d, i ≠ j →
      incClass A' i.castSucc j.castSucc =
        (incClass A i j).map ⟨Fin.castSucc, Fin.castSucc_injective d⟩ := by
    intro i j hij
    ext k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp only [incClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro h; exfalso; rw [show A'.lines = lines' from rfl, hcast, hcast, hlast] at h
        exact ht2 i j hij h
      · rintro ⟨a, _, ha⟩; exact absurd ha (Fin.castSucc_ne_last a)
    · simp only [incClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rw [show A'.lines = lines' from rfl, hcast, hcast, hcast]
      constructor
      · intro h; exact ⟨k', h, rfl⟩
      · rintro ⟨a, ha, hka⟩
        have := Fin.castSucc_injective d hka; subst this; exact ha
  have hinc_last : ∀ i : Fin d,
      incClass A' i.castSucc (Fin.last d) = {i.castSucc, Fin.last d} := by
    intro i
    ext k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp [incClass, det3_self_right]
    · simp only [incClass, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rw [show A'.lines = lines' from rfl, hcast, hlast, hcast]
      constructor
      · intro h
        left
        by_contra hne
        have hne' : i ≠ k' := fun e => hne (by rw [e])
        rw [det3_swap23, neg_eq_zero] at h
        exact ht2 i k' hne' h
      · rintro (heq | hfl)
        · have := Fin.castSucc_injective d heq; subst this; exact det3_self_mid _ _
        · exact absurd hfl (Fin.castSucc_ne_last k')
  ext C
  simp only [highSingClasses, Finset.mem_filter, Finset.mem_image, singClasses]
  constructor
  · rintro ⟨⟨⟨i, j⟩, hij, rfl⟩, hcard⟩
    rw [Finset.mem_offDiag] at hij
    have hij_ne : i ≠ j := hij.2.2
    clear hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij_ne
      | cast j' =>
        have hcomm : incClass A' (Fin.last d) j'.castSucc = incClass A' j'.castSucc (Fin.last d) := by
          ext k; simp only [incClass, Finset.mem_filter, Finset.mem_univ, true_and]; rw [det3_swap12, neg_eq_zero]
        rw [hcomm, hinc_last j', Finset.card_pair (Fin.castSucc_ne_last j')] at hcard
        omega
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        rw [hinc_last i', Finset.card_pair (Fin.castSucc_ne_last i')] at hcard
        omega
      | cast j' =>
        have hij' : i' ≠ j' := fun e => hij_ne (by rw [e])
        refine ⟨incClass A i' j', ⟨⟨(i', j'), by simp [hij'], rfl⟩, ?_⟩, (hinc_cast i' j' hij').symm⟩
        rw [hinc_cast i' j' hij', Finset.card_map] at hcard
        exact hcard
  · rintro ⟨C₀, ⟨⟨⟨i, j⟩, hij, rfl⟩, hcard⟩, rfl⟩
    rw [Finset.mem_offDiag] at hij
    refine ⟨⟨(i.castSucc, j.castSucc), ?_, hinc_cast i j hij.2.2⟩, ?_⟩
    · simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact fun e => hij.2.2 (Fin.castSucc_injective d e)
    · rw [Finset.card_map]; exact hcard

/-- Inductive `k`-line general-position extension preserving all `m`-points (`m ≥ 3`). -/
lemma extend_general_lines [Infinite K] {d₀ : ℕ} (hd₀ : 2 ≤ d₀) (A₀ : LineArrangement K d₀)
    (k : ℕ) :
    ∃ A : LineArrangement K (d₀ + k),
      (∀ i : Fin d₀, A.lines (Fin.castLE (by omega) i) = A₀.lines i) ∧
      (∑ C ∈ highSingClasses A, ((C.card : ℤ) - 2) =
        ∑ C ∈ highSingClasses A₀, ((C.card : ℤ) - 2)) ∧
      (∑ C ∈ highSingClasses A, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) =
        ∑ C ∈ highSingClasses A₀, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2))) ∧
      (∑ C ∈ highSingClasses A, ((C.card : ℤ) - 2) ^ 2 =
        ∑ C ∈ highSingClasses A₀, ((C.card : ℤ) - 2) ^ 2) ∧
      (∀ C ∈ highSingClasses A, C.card ≤ d₀) := by
  induction k with
  | zero =>
    refine ⟨A₀, fun i => rfl, rfl, rfl, rfl, fun C hC => ?_⟩
    simpa using Finset.card_le_univ C
  | succ k ih =>
    rcases ih with ⟨Ak, hres, hs1, hs2, hs3, hmax⟩
    rcases extend_general_line (by omega : 2 ≤ d₀ + k) Ak with ⟨A', hcast, _, hhigh⟩
    refine ⟨A', ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have heq : (Fin.castLE (by omega : d₀ ≤ d₀ + (k + 1)) i) =
          (Fin.castLE (by omega : d₀ ≤ d₀ + k) i).castSucc := by ext; rfl
      rw [heq, hcast, hres]
    · rw [hhigh, Finset.sum_image]
      · simp only [Finset.card_map]; exact hs1
      · intro C₁ _ C₂ _ h; exact Finset.map_injective _ h
    · rw [hhigh, Finset.sum_image]
      · simp only [Finset.card_map]; exact hs2
      · intro C₁ _ C₂ _ h; exact Finset.map_injective _ h
    · rw [hhigh, Finset.sum_image]
      · simp only [Finset.card_map]; exact hs3
      · intro C₁ _ C₂ _ h; exact Finset.map_injective _ h
    · intro C hC
      rw [hhigh] at hC
      rcases Finset.mem_image.mp hC with ⟨C₀, hC₀, rfl⟩
      rw [Finset.card_map]
      exact hmax C₀ hC₀

/-- **General Slope-Lowering Theorem (Answering Urzúa 2022, Question 6):**
Over ANY infinite field `K`, EVERY finite line arrangement `A₀` of `d₀ ≥ 2` lines embeds as a
subarrangement of a nontrivial, non-quasi-trivial line arrangement `A` of `d` lines over `K` with
positive logarithmic Chern numbers `c̄₁²(A) > 0, c̄₂(A) > 0` and Chern slope strictly below `2`
(`c̄₁²(A) < 2 c̄₂(A)`), such that ANY realization of `A`'s combinatorics over another field `K'`
restricts directly to a realization of `A₀` over `K'`. -/
theorem slope_lowering_theorem [Infinite K] {d₀ : ℕ} (hd₀ : 2 ≤ d₀) (A₀ : LineArrangement K d₀) :
    ∃ (d : ℕ) (hd : d₀ ≤ d) (A : LineArrangement K d),
      (∀ i : Fin d₀, A.lines (Fin.castLE hd i) = A₀.lines i) ∧
      tmCount A d = 0 ∧
      tmCount A (d - 1) = 0 ∧
      0 < c1Sq A ∧
      0 < c2 A ∧
      c1Sq A < 2 * c2 A ∧
      (∀ (K' : Type*) [Field K'] (B : LineArrangement K' d),
        SameCombinatorics A B →
        ∃ B₀ : LineArrangement K' d₀, SameCombinatorics A₀ B₀) := by
  let S1 : ℕ := (∑ C ∈ highSingClasses A₀, ((C.card : ℤ) - 2)).toNat
  let S2 : ℕ := (∑ C ∈ highSingClasses A₀, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2))).toNat
  let S3 : ℕ := (∑ C ∈ highSingClasses A₀, ((C.card : ℤ) - 2) ^ 2).toNat
  let k : ℕ := S1 + S2 + S3 + 5
  rcases extend_general_lines hd₀ A₀ k with ⟨A, hres, hs1, hs2, hs3, hmax⟩
  have hS1_nn : 0 ≤ ∑ C ∈ highSingClasses A₀, ((C.card : ℤ) - 2) :=
    Finset.sum_nonneg (fun C hC => by
      have := (Finset.mem_filter.mp hC).2; omega)
  have hS2_nn : 0 ≤ ∑ C ∈ highSingClasses A₀, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) :=
    Finset.sum_nonneg (fun C hC => by
      have := (Finset.mem_filter.mp hC).2
      have h1 : (0 : ℤ) ≤ (C.card : ℤ) - 1 := by omega
      have h2 : (0 : ℤ) ≤ (C.card : ℤ) - 2 := by omega
      exact mul_nonneg h1 h2)
  have hS3_nn : 0 ≤ ∑ C ∈ highSingClasses A₀, ((C.card : ℤ) - 2) ^ 2 :=
    Finset.sum_nonneg (fun C _ => sq_nonneg _)
  have hS1_eq : (S1 : ℤ) = ∑ C ∈ highSingClasses A₀, ((C.card : ℤ) - 2) := Int.toNat_of_nonneg hS1_nn
  have hS2_eq : (S2 : ℤ) = ∑ C ∈ highSingClasses A₀, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) :=
    Int.toNat_of_nonneg hS2_nn
  have hS3_eq : (S3 : ℤ) = ∑ C ∈ highSingClasses A₀, ((C.card : ℤ) - 2) ^ 2 := Int.toNat_of_nonneg hS3_nn
  have hlow : ∑ C ∈ highSingClasses A, ((C.card : ℤ) - 2) < ((d₀ + k : ℕ) : ℤ) - 3 := by
    rw [hs1, ← hS1_eq]; push_cast [k]; omega
  have hquad2 : ∑ C ∈ highSingClasses A, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2)) <
      (((d₀ + k : ℕ) : ℤ) - 2) * (((d₀ + k : ℕ) : ℤ) - 3) := by
    rw [hs2, ← hS2_eq]
    have hd_ge : (S2 : ℤ) + 4 ≤ ((d₀ + k : ℕ) : ℤ) - 3 := by push_cast [k]; omega
    nlinarith
  have hquad1 : ∑ C ∈ highSingClasses A, ((C.card : ℤ) - 2) ^ 2 <
      (((d₀ + k : ℕ) : ℤ) - 3) ^ 2 := by
    rw [hs3, ← hS3_eq]
    have hd_ge : (S3 : ℤ) + 4 ≤ ((d₀ + k : ℕ) : ℤ) - 3 := by push_cast [k]; omega
    nlinarith
  have htm_hi : ∀ m, d₀ + 1 ≤ m → tmCount A m = 0 := by
    intro m hm
    unfold tmCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C hC hcm
    have hge3 : 3 ≤ C.card := by omega
    have hle := hmax C (Finset.mem_filter.mpr ⟨hC, hge3⟩)
    omega
  refine ⟨d₀ + k, by omega, A, hres, htm_hi _ (by omega), htm_hi _ (by omega),
    c1Sq_pos_of_quad (by omega) hquad1,
    c2_pos_of_low_excess (by omega) hlow hquad2, ?_, ?_⟩
  · have hex := chern_excess_identity A
    linarith
  · intro K' _ B hsame
    let B₀ : LineArrangement K' d₀ := {
      lines := fun i => B.lines (Fin.castLE (by omega) i)
      distinct := fun i j hij => B.distinct _ _ (fun e => hij (Fin.ext (by simpa using congrArg Fin.val e)))
    }
    refine ⟨B₀, fun i j r => ?_⟩
    have h1 := hsame (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) (Fin.castLE (by omega) r)
    simpa [B₀, hres] using h1

end SlopeLowering

/-! ## Section 3: Projective-Frame Normalization Lemma (Zero Heavy Linear Algebra!) -/

section FrameNormalization
variable {K : Type*} [Field K]

/-- Cramer's rule projective coordinate map sending a basis `(e₀, e₁, e₂)` to multiples of the
standard unit vectors `(1,0,0), (0,1,0), (0,0,1)`. -/
def frameMap (e₀ e₁ e₂ v : Vec3 K) : Vec3 K :=
  (det3 v e₁ e₂, det3 e₀ v e₂, det3 e₀ e₁ v)

lemma det3_frameMap (e₀ e₁ e₂ u v w : Vec3 K) :
    det3 (frameMap e₀ e₁ e₂ u) (frameMap e₀ e₁ e₂ v) (frameMap e₀ e₁ e₂ w) =
      (det3 e₀ e₁ e₂) ^ 2 * det3 u v w := by
  rcases e₀ with ⟨a1, a2, a3⟩; rcases e₁ with ⟨b1, b2, b3⟩; rcases e₂ with ⟨c1, c2, c3⟩
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [frameMap, det3, dot, cross]; ring

lemma frameMap_zero_iff {e₀ e₁ e₂ v : Vec3 K} (hD : det3 e₀ e₁ e₂ ≠ 0) :
    frameMap e₀ e₁ e₂ v = zero3 ↔ v = zero3 := by
  constructor
  · intro h
    have hcramer : smul3 (det3 e₀ e₁ e₂) v =
        (det3 v e₁ e₂ * e₀.1 + det3 e₀ v e₂ * e₁.1 + det3 e₀ e₁ v * e₂.1,
         det3 v e₁ e₂ * e₀.2.1 + det3 e₀ v e₂ * e₁.2.1 + det3 e₀ e₁ v * e₂.2.1,
         det3 v e₁ e₂ * e₀.2.2 + det3 e₀ v e₂ * e₁.2.2 + det3 e₀ e₁ v * e₂.2.2) := by
      rcases e₀ with ⟨a1, a2, a3⟩; rcases e₁ with ⟨b1, b2, b3⟩; rcases e₂ with ⟨c1, c2, c3⟩
      rcases v with ⟨v1, v2, v3⟩
      simp only [smul3, det3, dot, cross, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    simp only [frameMap, zero3, Prod.mk.injEq] at h
    rw [h.1, h.2.1, h.2.2] at hcramer
    simp only [zero_mul, add_zero, smul3, Prod.mk.injEq] at hcramer
    rcases v with ⟨v1, v2, v3⟩
    simp only [zero3, Prod.mk.injEq]
    exact ⟨(mul_eq_zero.mp hcramer.1).resolve_left hD,
      (mul_eq_zero.mp hcramer.2.1).resolve_left hD,
      (mul_eq_zero.mp hcramer.2.2).resolve_left hD⟩
  · rintro rfl
    simp [frameMap, det3, dot, cross, zero3]

lemma cross_frameMap_ne_zero {e₀ e₁ e₂ u v : Vec3 K}
    (hD : det3 e₀ e₁ e₂ ≠ 0) (huv : cross u v ≠ zero3) :
    cross (frameMap e₀ e₁ e₂ u) (frameMap e₀ e₁ e₂ v) ≠ zero3 := by
  intro h0
  have h1 : ∀ w, det3 u v w = 0 := by
    intro w
    have hdet := det3_frameMap e₀ e₁ e₂ u v w
    have hzero : det3 (frameMap e₀ e₁ e₂ u) (frameMap e₀ e₁ e₂ v) (frameMap e₀ e₁ e₂ w) = 0 := by
      rw [det3_cyc, det3_cyc]; unfold det3; rw [h0]; simp [dot, zero3]
    rw [hzero] at hdet
    exact (mul_eq_zero.mp hdet.symm).resolve_left (pow_ne_zero 2 hD)
  apply huv
  have h100 := h1 (1, 0, 0)
  have h010 := h1 (0, 1, 0)
  have h001 := h1 (0, 0, 1)
  rcases hcv : cross u v with ⟨c1, c2, c3⟩
  rw [det3_cyc, det3_cyc] at h100 h010 h001
  simp only [det3, hcv, dot, zero3, Prod.mk.injEq, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h100 h010 h001 ⊢
  exact ⟨h100, h010, h001⟩

/-- Diagonal coordinate scaling `diagMap s₀ s₁ s₂ (x, y, z) = (s₀ x, s₁ y, s₂ z)`. -/
def diagMap (s₀ s₁ s₂ : K) (v : Vec3 K) : Vec3 K := (s₀ * v.1, s₁ * v.2.1, s₂ * v.2.2)

lemma det3_diagMap (s₀ s₁ s₂ : K) (u v w : Vec3 K) :
    det3 (diagMap s₀ s₁ s₂ u) (diagMap s₀ s₁ s₂ v) (diagMap s₀ s₁ s₂ w) =
      s₀ * s₁ * s₂ * det3 u v w := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; rcases w with ⟨w1, w2, w3⟩
  simp only [diagMap, det3, dot, cross]; ring

lemma cross_diagMap_ne_zero {s₀ s₁ s₂ : K} (hs0 : s₀ ≠ 0) (hs1 : s₁ ≠ 0) (hs2 : s₂ ≠ 0)
    {u v : Vec3 K} (huv : cross u v ≠ zero3) :
    cross (diagMap s₀ s₁ s₂ u) (diagMap s₀ s₁ s₂ v) ≠ zero3 := by
  intro h0
  apply huv
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp only [diagMap, cross, zero3, Prod.mk.injEq] at h0 ⊢
  refine ⟨?_, ?_, ?_⟩
  · have : s₁ * s₂ * (u2 * v3 - u3 * v2) = 0 := by linear_combination h0.1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs1 hs2)
  · have : s₂ * s₀ * (u3 * v1 - u1 * v3) = 0 := by linear_combination h0.2.1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs2 hs0)
  · have : s₀ * s₁ * (u1 * v2 - u2 * v1) = 0 := by linear_combination h0.2.2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs0 hs1)

/-- Normalized Fano/Non-Fano 7-line theorem: any 7 distinct lines obeying the 6 Non-Fano triples
`{0,1,3}, {0,2,4}, {1,2,5}, {0,5,6}, {1,4,6}, {2,3,6}` with `{0,1,2}` non-concurrent satisfy
`det3 l₃ l₄ l₅ = 0 ↔ (2 : K) = 0`. -/
lemma fano_core_det_iff {l : Fin 7 → Vec3 K}
    (hdist : ∀ i j : Fin 7, i ≠ j → cross (l i) (l j) ≠ zero3)
    (h012 : det3 (l 0) (l 1) (l 2) ≠ 0)
    (h013 : det3 (l 0) (l 1) (l 3) = 0)
    (h024 : det3 (l 0) (l 2) (l 4) = 0)
    (h125 : det3 (l 1) (l 2) (l 5) = 0)
    (h056 : det3 (l 0) (l 5) (l 6) = 0)
    (h146 : det3 (l 1) (l 4) (l 6) = 0)
    (h236 : det3 (l 2) (l 3) (l 6) = 0) :
    det3 (l 3) (l 4) (l 5) = 0 ↔ (2 : K) = 0 := by
  let D : K := det3 (l 0) (l 1) (l 2)
  let v : Fin 7 → Vec3 K := fun i => frameMap (l 0) (l 1) (l 2) (l i)
  have hv_det : ∀ i j k, det3 (v i) (v j) (v k) = 0 ↔ det3 (l i) (l j) (l k) = 0 := fun i j k => by
    rw [det3_frameMap, mul_eq_zero, or_iff_right_iff_imp]
    intro h; exact absurd h (pow_ne_zero 2 h012)
  have hv_dist : ∀ i j, i ≠ j → cross (v i) (v j) ≠ zero3 :=
    fun i j hij => cross_frameMap_ne_zero h012 (hdist i j hij)
  have hv0 : v 0 = (D, 0, 0) := by simp [v, frameMap, D, det3_self_left, det3_self_mid]
  have hv1 : v 1 = (0, D, 0) := by simp [v, frameMap, D, det3_self_left, det3_self_right]
  have hv2 : v 2 = (0, 0, D) := by simp [v, frameMap, D, det3_self_mid, det3_self_right]
  have hv3_z : (v 3).2.2 = 0 := by
    have h := (hv_det 0 1 3).mpr h013
    rw [hv0, hv1] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination h : D * D * (v 3).2.2 = 0)).resolve_left (mul_ne_zero h012 h012)
  have hv4_y : (v 4).2.1 = 0 := by
    have h := (hv_det 0 2 4).mpr h024
    rw [hv0, hv2] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination -h : D * D * (v 4).2.1 = 0)).resolve_left (mul_ne_zero h012 h012)
  have hv5_x : (v 5).1 = 0 := by
    have h := (hv_det 1 2 5).mpr h125
    rw [hv1, hv2] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination h : D * D * (v 5).1 = 0)).resolve_left (mul_ne_zero h012 h012)
  have hv3_x : (v 3).1 ≠ 0 := by
    intro h0; apply hv_dist 1 3 (by decide)
    rw [hv1]; rcases hv : v 3 with ⟨a, b, c⟩
    simp only [hv] at h0 hv3_z; simp [cross, zero3, h0, hv3_z]
  have hv3_y : (v 3).2.1 ≠ 0 := by
    intro h0; apply hv_dist 0 3 (by decide)
    rw [hv0]; rcases hv : v 3 with ⟨a, b, c⟩
    simp only [hv] at h0 hv3_z; simp [cross, zero3, h0, hv3_z]
  have hv4_x : (v 4).1 ≠ 0 := by
    intro h0; apply hv_dist 2 4 (by decide)
    rw [hv2]; rcases hv : v 4 with ⟨a, b, c⟩
    simp only [hv] at h0 hv4_y; simp [cross, zero3, h0, hv4_y]
  have hv4_z : (v 4).2.2 ≠ 0 := by
    intro h0; apply hv_dist 0 4 (by decide)
    rw [hv0]; rcases hv : v 4 with ⟨a, b, c⟩
    simp only [hv] at h0 hv4_y; simp [cross, zero3, h0, hv4_y]
  have hv5_y : (v 5).2.1 ≠ 0 := by
    intro h0; apply hv_dist 2 5 (by decide)
    rw [hv2]; rcases hv : v 5 with ⟨a, b, c⟩
    simp only [hv] at h0 hv5_x; simp [cross, zero3, h0, hv5_x]
  have hv5_z : (v 5).2.2 ≠ 0 := by
    intro h0; apply hv_dist 1 5 (by decide)
    rw [hv1]; rcases hv : v 5 with ⟨a, b, c⟩
    simp only [hv] at h0 hv5_x; simp [cross, zero3, h0, hv5_x]
  have h6_a : (v 3).1 * (v 6).2.1 = (v 3).2.1 * (v 6).1 := by
    have h := (hv_det 2 3 6).mpr h236
    rw [hv2] at h; simp only [det3, dot, cross, hv3_z, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    have : D * ((v 3).1 * (v 6).2.1 - (v 3).2.1 * (v 6).1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h012)
  have h6_b : (v 4).1 * (v 6).2.2 = (v 4).2.2 * (v 6).1 := by
    have h := (hv_det 1 4 6).mpr h146
    rw [hv1] at h; simp only [det3, dot, cross, hv4_y, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    have : D * ((v 4).2.2 * (v 6).1 - (v 4).1 * (v 6).2.2) = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h012)).symm
  have h6_c : (v 5).2.1 * (v 6).2.2 = (v 5).2.2 * (v 6).2.1 := by
    have h := (hv_det 0 5 6).mpr h056
    rw [hv0] at h; simp only [det3, dot, cross, hv5_x, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    have : D * ((v 5).2.1 * (v 6).2.2 - (v 5).2.2 * (v 6).2.1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h012)
  have hv6_x : (v 6).1 ≠ 0 := by
    intro h0
    have hy : (v 6).2.1 = 0 := by
      rw [h0, mul_zero] at h6_a; exact (mul_eq_zero.mp h6_a).resolve_left hv3_x
    have hz : (v 6).2.2 = 0 := by
      rw [h0, mul_zero] at h6_b; exact (mul_eq_zero.mp h6_b).resolve_left hv4_x
    apply hv_dist 0 6 (by decide)
    rcases hv : v 6 with ⟨a, b, c⟩
    simp only [hv] at h0 hy hz; simp [cross, zero3, h0, hy, hz]
  -- Combine h6_a, h6_b, h6_c to get (v 3).1 * (v 4).2.2 * (v 5).2.1 = (v 3).2.1 * (v 4).1 * (v 5).2.2
  have hrel : (v 3).1 * (v 4).2.2 * (v 5).2.1 = (v 3).2.1 * (v 4).1 * (v 5).2.2 := by
    have hmul : (v 6).1 * ((v 3).1 * (v 4).2.2 * (v 5).2.1 - (v 3).2.1 * (v 4).1 * (v 5).2.2) = 0 := by
      linear_combination -(v 3).1 * (v 5).2.1 * h6_b + (v 3).1 * (v 4).1 * h6_c + (v 4).1 * (v 5).2.2 * h6_a
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hv6_x)
  -- Now det3 (v 3) (v 4) (v 5) = -2 * ((v 3).1 * (v 4).2.2 * (v 5).2.1)!
  have hdet345 : det3 (v 3) (v 4) (v 5) = -2 * ((v 3).1 * (v 4).2.2 * (v 5).2.1) := by
    simp only [det3, dot, cross, hv3_z, hv4_y, hv5_x]
    linear_combination hrel
  have hnz : (v 3).1 * (v 4).2.2 * (v 5).2.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hv3_x hv4_z) hv5_y
  rw [← hv_det 3 4 5, hdet345, mul_eq_zero]
  simp only [hnz, or_false, neg_eq_zero]

/-- Normalized MacLane `8₃` obstruction: any 8 distinct lines obeying the 8 MacLane triples
with `{0,3,4}` non-concurrent force a root `c : K` of `c² + c + 1 = 0`. -/
lemma maclane_core_forces_root {l : Fin 8 → Vec3 K}
    (hdist : ∀ i j : Fin 8, i ≠ j → cross (l i) (l j) ≠ zero3)
    (h034 : det3 (l 0) (l 3) (l 4) ≠ 0)
    (h012 : det3 (l 0) (l 1) (l 2) = 0)
    (h036 : det3 (l 0) (l 3) (l 6) = 0)
    (h047 : det3 (l 0) (l 4) (l 7) = 0)
    (h146 : det3 (l 1) (l 4) (l 6) = 0)
    (h157 : det3 (l 1) (l 5) (l 7) = 0)
    (h237 : det3 (l 2) (l 3) (l 7) = 0)
    (h256 : det3 (l 2) (l 5) (l 6) = 0)
    (h345 : det3 (l 3) (l 4) (l 5) = 0) :
    ∃ c : K, c ^ 2 + c + 1 = 0 := by
  let D : K := det3 (l 0) (l 3) (l 4)
  let v : Fin 8 → Vec3 K := fun i => frameMap (l 0) (l 3) (l 4) (l i)
  have hv_det : ∀ i j k, det3 (v i) (v j) (v k) = 0 ↔ det3 (l i) (l j) (l k) = 0 := fun i j k => by
    rw [det3_frameMap, mul_eq_zero, or_iff_right_iff_imp]
    intro h; exact absurd h (pow_ne_zero 2 h034)
  have hv_dist : ∀ i j, i ≠ j → cross (v i) (v j) ≠ zero3 :=
    fun i j hij => cross_frameMap_ne_zero h034 (hdist i j hij)
  have hv0 : v 0 = (D, 0, 0) := by simp [v, frameMap, D, det3_self_left, det3_self_mid]
  have hv3 : v 3 = (0, D, 0) := by simp [v, frameMap, D, det3_self_left, det3_self_right]
  have hv4 : v 4 = (0, 0, D) := by simp [v, frameMap, D, det3_self_mid, det3_self_right]
  have hv5_x : (v 5).1 = 0 := by
    have h := (hv_det 3 4 5).mpr h345
    rw [hv3, hv4] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination h : D * D * (v 5).1 = 0)).resolve_left (mul_ne_zero h034 h034)
  have hv6_z : (v 6).2.2 = 0 := by
    have h := (hv_det 0 3 6).mpr h036
    rw [hv0, hv3] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination h : D * D * (v 6).2.2 = 0)).resolve_left (mul_ne_zero h034 h034)
  have hv7_y : (v 7).2.1 = 0 := by
    have h := (hv_det 0 4 7).mpr h047
    rw [hv0, hv4] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination -h : D * D * (v 7).2.1 = 0)).resolve_left (mul_ne_zero h034 h034)
  have hv5_y : (v 5).2.1 ≠ 0 := by
    intro h0; apply hv_dist 4 5 (by decide)
    rw [hv4]; rcases hv : v 5 with ⟨a, b, c⟩; simp only [hv] at h0 hv5_x; simp [cross, zero3, h0, hv5_x]
  have hv5_z : (v 5).2.2 ≠ 0 := by
    intro h0; apply hv_dist 3 5 (by decide)
    rw [hv3]; rcases hv : v 5 with ⟨a, b, c⟩; simp only [hv] at h0 hv5_x; simp [cross, zero3, h0, hv5_x]
  have hv6_x : (v 6).1 ≠ 0 := by
    intro h0; apply hv_dist 3 6 (by decide)
    rw [hv3]; rcases hv : v 6 with ⟨a, b, c⟩; simp only [hv] at h0 hv6_z; simp [cross, zero3, h0, hv6_z]
  have hv6_y : (v 6).2.1 ≠ 0 := by
    intro h0; apply hv_dist 0 6 (by decide)
    rw [hv0]; rcases hv : v 6 with ⟨a, b, c⟩; simp only [hv] at h0 hv6_z; simp [cross, zero3, h0, hv6_z]
  have hv7_x : (v 7).1 ≠ 0 := by
    intro h0; apply hv_dist 4 7 (by decide)
    rw [hv4]; rcases hv : v 7 with ⟨a, b, c⟩; simp only [hv] at h0 hv7_y; simp [cross, zero3, h0, hv7_y]
  have hv7_z : (v 7).2.2 ≠ 0 := by
    intro h0; apply hv_dist 0 7 (by decide)
    rw [hv0]; rcases hv : v 7 with ⟨a, b, c⟩; simp only [hv] at h0 hv7_y; simp [cross, zero3, h0, hv7_y]
  -- Apply diagonal scaling so w 5 = (0, 1, 1) and w 6 = (1, 1, 0) and w 7 = (a, 0, b):
  let s₀ : K := (v 6).1⁻¹
  let s₁ : K := (v 6).2.1⁻¹
  let s₂ : K := (v 5).2.1 * ((v 6).2.1 * (v 5).2.2)⁻¹
  have hs0 : s₀ ≠ 0 := inv_ne_zero hv6_x
  have hs1 : s₁ ≠ 0 := inv_ne_zero hv6_y
  have hs2 : s₂ ≠ 0 := mul_ne_zero hv5_y (inv_ne_zero (mul_ne_zero hv6_y hv5_z))
  let w : Fin 8 → Vec3 K := fun i => diagMap s₀ s₁ s₂ (v i)
  have hw_det : ∀ i j k, det3 (w i) (w j) (w k) = 0 ↔ det3 (l i) (l j) (l k) = 0 := fun i j k => by
    rw [det3_diagMap, mul_eq_zero, or_iff_right_iff_imp.mpr (fun h =>
      absurd h (mul_ne_zero (mul_ne_zero hs0 hs1) hs2)), hv_det]
  have hw_dist : ∀ i j, i ≠ j → cross (w i) (w j) ≠ zero3 :=
    fun i j hij => cross_diagMap_ne_zero hs0 hs1 hs2 (hv_dist i j hij)
  have hw0 : w 0 = (s₀ * D, 0, 0) := by simp [w, diagMap, hv0]
  have hw3 : w 3 = (0, s₁ * D, 0) := by simp [w, diagMap, hv3]
  have hw4 : w 4 = (0, 0, s₂ * D) := by simp [w, diagMap, hv4]
  have hw5 : w 5 = (0, s₁ * (v 5).2.1, s₁ * (v 5).2.1) := by
    simp only [w, diagMap, hv5_x, mul_zero, s₁, s₂, Prod.mk.injEq, true_and]
    field_simp [hv6_y, hv5_z]
  have hw6 : w 6 = (1, 1, 0) := by
    simp only [w, diagMap, hv6_z, mul_zero, s₀, s₁, Prod.mk.injEq]
    exact ⟨inv_mul_cancel₀ hv6_x, inv_mul_cancel₀ hv6_y, trivial⟩
  have hw7_y : (w 7).2.1 = 0 := by simp [w, diagMap, hv7_y]
  have hw7_x : (w 7).1 ≠ 0 := mul_ne_zero hs0 hv7_x
  let c : K := (w 7).2.2 / (w 7).1
  have hw7_z : (w 7).2.2 = c * (w 7).1 := (div_mul_cancel₀ _ hw7_x).symm
  -- Relations on w 1 from {1,4,6} and {1,5,7}:
  have h1_xy : (w 1).2.1 = (w 1).1 := by
    have h := (hw_det 1 4 6).mpr h146
    rw [hw4, hw6] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add, mul_one, one_mul] at h
    have : s₂ * D * ((w 1).2.1 - (w 1).1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hs2 h034))
  have h1_z : (w 1).2.2 = (c + 1) * (w 1).1 := by
    have h := (hw_det 1 5 7).mpr h157
    rw [hw5] at h; simp only [det3, dot, cross, hw7_y, hw7_z, h1_xy] at h
    have : (s₁ * (v 5).2.1) * (w 7).1 * ((c + 1) * (w 1).1 - (w 1).2.2) = 0 := by linear_combination h
    have hne : (s₁ * (v 5).2.1) * (w 7).1 ≠ 0 := mul_ne_zero (mul_ne_zero hs1 hv5_y) hw7_x
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)).symm
  have hw1_x : (w 1).1 ≠ 0 := by
    intro h0; apply hw_dist 0 1 (by decide)
    rcases hw : w 1 with ⟨a, b, d'⟩; simp only [hw] at h0 h1_xy h1_z
    simp [cross, zero3, h0, h1_xy, h1_z]
  -- Relations on w 2 from {2,3,7} and {2,5,6}:
  have h2_z : (w 2).2.2 = c * (w 2).1 := by
    have h := (hw_det 2 3 7).mpr h237
    rw [hw3] at h; simp only [det3, dot, cross, hw7_y, hw7_z, mul_zero, zero_mul, sub_zero,
      zero_sub, add_zero, zero_add] at h
    have : (s₁ * D) * (w 7).1 * (c * (w 2).1 - (w 2).2.2) = 0 := by linear_combination h
    have hne : (s₁ * D) * (w 7).1 ≠ 0 := mul_ne_zero (mul_ne_zero hs1 h034) hw7_x
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)).symm
  have h2_y : (w 2).2.1 = (c + 1) * (w 2).1 := by
    have h := (hw_det 2 5 6).mpr h256
    rw [hw5, hw6] at h; simp only [det3, dot, cross, h2_z] at h
    have : (s₁ * (v 5).2.1) * ((w 2).2.1 - (c + 1) * (w 2).1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hs1 hv5_y))
  have hw2_x : (w 2).1 ≠ 0 := by
    intro h0; apply hw_dist 0 2 (by decide)
    rcases hw : w 2 with ⟨a, b, d'⟩; simp only [hw] at h0 h2_y h2_z
    simp [cross, zero3, h0, h2_y, h2_z]
  -- Final concurrency {0,1,2} forces c² + c + 1 = 0!
  refine ⟨c, ?_⟩
  have hfin := (hw_det 0 1 2).mpr h012
  rw [hw0] at hfin; simp only [det3, dot, cross, h1_xy, h1_z, h2_y, h2_z] at hfin
  have : (s₀ * D) * (w 1).1 * (w 2).1 * (c ^ 2 + c + 1) = 0 := by linear_combination -hfin
  have hne : (s₀ * D) * (w 1).1 * (w 2).1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 h034) hw1_x) hw2_x
  exact (mul_eq_zero.mp this).resolve_left hne

/-- Normalized Golden-Ratio 9-line obstruction: any 9 distinct lines obeying the 9 Golden triples
with `{0,3,4}` non-concurrent force a root `c : K` of `c² - c - 1 = 0`. -/
lemma golden_core_forces_root {l : Fin 9 → Vec3 K}
    (hdist : ∀ i j : Fin 9, i ≠ j → cross (l i) (l j) ≠ zero3)
    (h034 : det3 (l 0) (l 3) (l 4) ≠ 0)
    (h012 : det3 (l 0) (l 1) (l 2) = 0)
    (h036 : det3 (l 0) (l 3) (l 6) = 0)
    (h047 : det3 (l 0) (l 4) (l 7) = 0)
    (h058 : det3 (l 0) (l 5) (l 8) = 0)
    (h146 : det3 (l 1) (l 4) (l 6) = 0)
    (h157 : det3 (l 1) (l 5) (l 7) = 0)
    (h238 : det3 (l 2) (l 3) (l 8) = 0)
    (h267 : det3 (l 2) (l 6) (l 7) = 0)
    (h345 : det3 (l 3) (l 4) (l 5) = 0)
    (h468 : det3 (l 4) (l 6) (l 8) = 0) :
    ∃ c : K, c ^ 2 - c - 1 = 0 := by
  let D : K := det3 (l 0) (l 3) (l 4)
  let v : Fin 9 → Vec3 K := fun i => frameMap (l 0) (l 3) (l 4) (l i)
  have hv_det : ∀ i j k, det3 (v i) (v j) (v k) = 0 ↔ det3 (l i) (l j) (l k) = 0 := fun i j k => by
    rw [det3_frameMap, mul_eq_zero, or_iff_right_iff_imp]
    intro h; exact absurd h (pow_ne_zero 2 h034)
  have hv_dist : ∀ i j, i ≠ j → cross (v i) (v j) ≠ zero3 :=
    fun i j hij => cross_frameMap_ne_zero h034 (hdist i j hij)
  have hv0 : v 0 = (D, 0, 0) := by simp [v, frameMap, D, det3_self_left, det3_self_mid]
  have hv3 : v 3 = (0, D, 0) := by simp [v, frameMap, D, det3_self_left, det3_self_right]
  have hv4 : v 4 = (0, 0, D) := by simp [v, frameMap, D, det3_self_mid, det3_self_right]
  have hv5_x : (v 5).1 = 0 := by
    have h := (hv_det 3 4 5).mpr h345
    rw [hv3, hv4] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination h : D * D * (v 5).1 = 0)).resolve_left (mul_ne_zero h034 h034)
  have hv6_z : (v 6).2.2 = 0 := by
    have h := (hv_det 0 3 6).mpr h036
    rw [hv0, hv3] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination h : D * D * (v 6).2.2 = 0)).resolve_left (mul_ne_zero h034 h034)
  have hv7_y : (v 7).2.1 = 0 := by
    have h := (hv_det 0 4 7).mpr h047
    rw [hv0, hv4] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add] at h
    exact (mul_eq_zero.mp (by linear_combination -h : D * D * (v 7).2.1 = 0)).resolve_left (mul_ne_zero h034 h034)
  have hv5_y : (v 5).2.1 ≠ 0 := by
    intro h0; apply hv_dist 4 5 (by decide)
    rw [hv4]; rcases hv : v 5 with ⟨a, b, c⟩; simp only [hv] at h0 hv5_x; simp [cross, zero3, h0, hv5_x]
  have hv5_z : (v 5).2.2 ≠ 0 := by
    intro h0; apply hv_dist 3 5 (by decide)
    rw [hv3]; rcases hv : v 5 with ⟨a, b, c⟩; simp only [hv] at h0 hv5_x; simp [cross, zero3, h0, hv5_x]
  have hv6_x : (v 6).1 ≠ 0 := by
    intro h0; apply hv_dist 3 6 (by decide)
    rw [hv3]; rcases hv : v 6 with ⟨a, b, c⟩; simp only [hv] at h0 hv6_z; simp [cross, zero3, h0, hv6_z]
  have hv6_y : (v 6).2.1 ≠ 0 := by
    intro h0; apply hv_dist 0 6 (by decide)
    rw [hv0]; rcases hv : v 6 with ⟨a, b, c⟩; simp only [hv] at h0 hv6_z; simp [cross, zero3, h0, hv6_z]
  have hv7_x : (v 7).1 ≠ 0 := by
    intro h0; apply hv_dist 4 7 (by decide)
    rw [hv4]; rcases hv : v 7 with ⟨a, b, c⟩; simp only [hv] at h0 hv7_y; simp [cross, zero3, h0, hv7_y]
  have hv7_z : (v 7).2.2 ≠ 0 := by
    intro h0; apply hv_dist 0 7 (by decide)
    rw [hv0]; rcases hv : v 7 with ⟨a, b, c⟩; simp only [hv] at h0 hv7_y; simp [cross, zero3, h0, hv7_y]
  let s₀ : K := (v 6).1⁻¹
  let s₁ : K := (v 6).2.1⁻¹
  let s₂ : K := (v 5).2.1 * ((v 6).2.1 * (v 5).2.2)⁻¹
  have hs0 : s₀ ≠ 0 := inv_ne_zero hv6_x
  have hs1 : s₁ ≠ 0 := inv_ne_zero hv6_y
  have hs2 : s₂ ≠ 0 := mul_ne_zero hv5_y (inv_ne_zero (mul_ne_zero hv6_y hv5_z))
  let w : Fin 9 → Vec3 K := fun i => diagMap s₀ s₁ s₂ (v i)
  have hw_det : ∀ i j k, det3 (w i) (w j) (w k) = 0 ↔ det3 (l i) (l j) (l k) = 0 := fun i j k => by
    rw [det3_diagMap, mul_eq_zero, or_iff_right_iff_imp.mpr (fun h =>
      absurd h (mul_ne_zero (mul_ne_zero hs0 hs1) hs2)), hv_det]
  have hw_dist : ∀ i j, i ≠ j → cross (w i) (w j) ≠ zero3 :=
    fun i j hij => cross_diagMap_ne_zero hs0 hs1 hs2 (hv_dist i j hij)
  have hw0 : w 0 = (s₀ * D, 0, 0) := by simp [w, diagMap, hv0]
  have hw3 : w 3 = (0, s₁ * D, 0) := by simp [w, diagMap, hv3]
  have hw4 : w 4 = (0, 0, s₂ * D) := by simp [w, diagMap, hv4]
  have hw5 : w 5 = (0, s₁ * (v 5).2.1, s₁ * (v 5).2.1) := by
    simp only [w, diagMap, hv5_x, mul_zero, s₁, s₂, Prod.mk.injEq, true_and]
    field_simp [hv6_y, hv5_z]
  have hw6 : w 6 = (1, 1, 0) := by
    simp only [w, diagMap, hv6_z, mul_zero, s₀, s₁, Prod.mk.injEq]
    exact ⟨inv_mul_cancel₀ hv6_x, inv_mul_cancel₀ hv6_y, trivial⟩
  have hw7_y : (w 7).2.1 = 0 := by simp [w, diagMap, hv7_y]
  have hw7_x : (w 7).1 ≠ 0 := mul_ne_zero hs0 hv7_x
  have hw7_z_ne : (w 7).2.2 ≠ 0 := mul_ne_zero hs2 hv7_z
  let c : K := (w 7).2.2 / (w 7).1
  have hc_ne : c ≠ 0 := div_ne_zero hw7_z_ne hw7_x
  have hw7_z : (w 7).2.2 = c * (w 7).1 := (div_mul_cancel₀ _ hw7_x).symm
  -- Relations on w 8 from {4,6,8} and {0,5,8}: w 8 ∝ (1, 1, 1)
  have h8_xy : (w 8).2.1 = (w 8).1 := by
    have h := (hw_det 4 6 8).mpr h468
    rw [hw4, hw6] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add, mul_one, one_mul] at h
    have : s₂ * D * ((w 8).2.1 - (w 8).1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hs2 h034))
  have h8_yz : (w 8).2.2 = (w 8).1 := by
    have h := (hw_det 0 5 8).mpr h058
    rw [hw0, hw5] at h; simp only [det3, dot, cross, h8_xy, mul_zero, zero_mul, sub_zero,
      zero_sub, add_zero, zero_add] at h
    have : (s₀ * D) * (s₁ * (v 5).2.1) * ((w 8).2.2 - (w 8).1) = 0 := by linear_combination h
    have hne : (s₀ * D) * (s₁ * (v 5).2.1) ≠ 0 := mul_ne_zero (mul_ne_zero hs0 h034) (mul_ne_zero hs1 hv5_y)
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
  have hw8_x : (w 8).1 ≠ 0 := by
    intro h0; apply hw_dist 0 8 (by decide)
    rcases hw : w 8 with ⟨a, b, d'⟩; simp only [hw] at h0 h8_xy h8_yz
    simp [cross, zero3, h0, h8_xy, h8_yz]
  -- Relations on w 1 from {1,4,6} and {1,5,7}: w 1 ∝ (1, 1, c + 1)
  have h1_xy : (w 1).2.1 = (w 1).1 := by
    have h := (hw_det 1 4 6).mpr h146
    rw [hw4, hw6] at h; simp only [det3, dot, cross, mul_zero, zero_mul, sub_zero, zero_sub,
      add_zero, zero_add, mul_one, one_mul] at h
    have : s₂ * D * ((w 1).2.1 - (w 1).1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hs2 h034))
  have h1_z : (w 1).2.2 = (c + 1) * (w 1).1 := by
    have h := (hw_det 1 5 7).mpr h157
    rw [hw5] at h; simp only [det3, dot, cross, hw7_y, hw7_z, h1_xy] at h
    have : (s₁ * (v 5).2.1) * (w 7).1 * ((c + 1) * (w 1).1 - (w 1).2.2) = 0 := by linear_combination h
    have hne : (s₁ * (v 5).2.1) * (w 7).1 ≠ 0 := mul_ne_zero (mul_ne_zero hs1 hv5_y) hw7_x
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)).symm
  have hw1_x : (w 1).1 ≠ 0 := by
    intro h0; apply hw_dist 0 1 (by decide)
    rcases hw : w 1 with ⟨a, b, d'⟩; simp only [hw] at h0 h1_xy h1_z
    simp [cross, zero3, h0, h1_xy, h1_z]
  -- Relations on w 2 from {2,3,8} and {2,6,7}: w 2 ∝ (c, c - 1, c)
  have h2_z : (w 2).2.2 = (w 2).1 := by
    have h := (hw_det 2 3 8).mpr h238
    rw [hw3] at h; simp only [det3, dot, cross, h8_xy, h8_yz, mul_zero, zero_mul, sub_zero,
      zero_sub, add_zero, zero_add] at h
    have : (s₁ * D) * (w 8).1 * ((w 2).1 - (w 2).2.2) = 0 := by linear_combination h
    have hne : (s₁ * D) * (w 8).1 ≠ 0 := mul_ne_zero (mul_ne_zero hs1 h034) hw8_x
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)).symm
  have h2_y : c * (w 2).2.1 = (c - 1) * (w 2).1 := by
    have h := (hw_det 2 6 7).mpr h267
    rw [hw6] at h; simp only [det3, dot, cross, hw7_y, hw7_z, h2_z] at h
    have : (w 7).1 * ((c - 1) * (w 2).1 - c * (w 2).2.1) = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw7_x)).symm
  have hw2_x : (w 2).1 ≠ 0 := by
    intro h0; apply hw_dist 0 2 (by decide)
    have hy : (w 2).2.1 = 0 := by
      rw [h0, mul_zero] at h2_y; exact (mul_eq_zero.mp h2_y).resolve_left hc_ne
    rcases hw : w 2 with ⟨a, b, d'⟩; simp only [hw] at h0 hy h2_z
    simp [cross, zero3, h0, hy, h2_z]
  -- Final concurrency {0,1,2} forces c² - c - 1 = 0!
  refine ⟨c, ?_⟩
  have hfin := (hw_det 0 1 2).mpr h012
  rw [hw0] at hfin; simp only [det3, dot, cross, h1_xy, h1_z, h2_z] at hfin
  have : (s₀ * D) * (w 1).1 * (w 2).1 * (c ^ 2 - c - 1) = 0 := by
    linear_combination -c * hfin - (s₀ * D) * (w 1).1 * (c + 1) * h2_y
  have hne : (s₀ * D) * (w 1).1 * (w 2).1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 h034) hw1_x) hw2_x
  exact (mul_eq_zero.mp this).resolve_left hne

end FrameNormalization

/-! ## Section 4: Explicit Concrete Realization Fields (`F16`, `QOmega ↪ ℂ`, `QPhi ↪ ℝ`) -/

/-- Explicit 16-element field `𝔽₁₆ = 𝔽₂[X]/(X⁴ + X + 1)` represented on `Fin 16`. -/
def F16 := Fin 16

instance : DecidableEq F16 := inferInstanceAs (DecidableEq (Fin 16))
instance : Fintype F16 := inferInstanceAs (Fintype (Fin 16))

def f16Add (a b : F16) : F16 := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

def f16MulAux (a b : ℕ) : ℕ :=
  let p0 := if (b &&& 1) ≠ 0 then a else 0
  let p1 := if (b &&& 2) ≠ 0 then a <<< 1 else 0
  let p2 := if (b &&& 4) ≠ 0 then a <<< 2 else 0
  let p3 := if (b &&& 8) ≠ 0 then a <<< 3 else 0
  let r0 := p0 ^^^ p1 ^^^ p2 ^^^ p3
  let r1 := if (r0 &&& 64) ≠ 0 then r0 ^^^ (19 <<< 2) else r0
  let r2 := if (r1 &&& 32) ≠ 0 then r1 ^^^ (19 <<< 1) else r1
  let r3 := if (r2 &&& 16) ≠ 0 then r2 ^^^ 19 else r2
  r3 % 16

def f16Mul (a b : F16) : F16 := ⟨f16MulAux a.val b.val, Nat.mod_lt _ (by decide)⟩

def f16InvTable : F16 → F16
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨9, by decide⟩
  | ⟨3, _⟩ => ⟨14, by decide⟩
  | ⟨4, _⟩ => ⟨13, by decide⟩
  | ⟨5, _⟩ => ⟨11, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨6, by decide⟩
  | ⟨8, _⟩ => ⟨15, by decide⟩
  | ⟨9, _⟩ => ⟨2, by decide⟩
  | ⟨10, _⟩ => ⟨12, by decide⟩
  | ⟨11, _⟩ => ⟨5, by decide⟩
  | ⟨12, _⟩ => ⟨10, by decide⟩
  | ⟨13, _⟩ => ⟨4, by decide⟩
  | ⟨14, _⟩ => ⟨3, by decide⟩
  | ⟨15, _⟩ => ⟨8, by decide⟩
  | ⟨_ + 16, h⟩ => absurd h (by omega)

instance : Field F16 where
  add := f16Add
  zero := (⟨0, by decide⟩ : Fin 16)
  neg := id
  sub := f16Add
  mul := f16Mul
  one := (⟨1, by decide⟩ : Fin 16)
  inv := f16InvTable
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := @nsmulRec F16 ⟨(⟨0, by decide⟩ : Fin 16)⟩ ⟨f16Add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec F16 ⟨(⟨0, by decide⟩ : Fin 16)⟩ ⟨f16Add⟩ ⟨id⟩
    (@nsmulRec F16 ⟨(⟨0, by decide⟩ : Fin 16)⟩ ⟨f16Add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨(⟨0, by decide⟩ : Fin 16), (⟨1, by decide⟩ : Fin 16), fun h => by cases h⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Explicit quadratic field `ℚ(ω)` with `ω² + ω + 1 = 0`, represented as `ℚ × ℚ`. -/
@[ext]
structure QOmega where
  re : ℚ
  im : ℚ
deriving DecidableEq

def QOmega.add (x y : QOmega) : QOmega := ⟨x.re + y.re, x.im + y.im⟩
def QOmega.neg (x : QOmega) : QOmega := ⟨-x.re, -x.im⟩
def QOmega.mul (x y : QOmega) : QOmega :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
def QOmega.norm (x : QOmega) : ℚ := x.re ^ 2 - x.re * x.im + x.im ^ 2
def QOmega.inv (x : QOmega) : QOmega :=
  if x = ⟨0, 0⟩ then ⟨0, 0⟩ else ⟨(x.re - x.im) / x.norm, (-x.im) / x.norm⟩

lemma QOmega.norm_ne_zero {x : QOmega} (hx : x ≠ ⟨0, 0⟩) : x.norm ≠ 0 := by
  intro h
  apply hx
  unfold QOmega.norm at h
  have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by linarith
  have hi : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
  have hr : x.re = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im)]
  ext <;> assumption

instance : Zero QOmega := ⟨⟨0, 0⟩⟩
instance : One QOmega := ⟨⟨1, 0⟩⟩
instance : Add QOmega := ⟨QOmega.add⟩
instance : Neg QOmega := ⟨QOmega.neg⟩
instance : Sub QOmega := ⟨fun x y => QOmega.add x (QOmega.neg y)⟩
instance : Mul QOmega := ⟨QOmega.mul⟩
instance : Inv QOmega := ⟨QOmega.inv⟩

@[simp] lemma QOmega.zero_re : (0 : QOmega).re = 0 := rfl
@[simp] lemma QOmega.zero_im : (0 : QOmega).im = 0 := rfl
@[simp] lemma QOmega.one_re : (1 : QOmega).re = 1 := rfl
@[simp] lemma QOmega.one_im : (1 : QOmega).im = 0 := rfl
@[simp] lemma QOmega.add_re (x y : QOmega) : (x + y).re = x.re + y.re := rfl
@[simp] lemma QOmega.add_im (x y : QOmega) : (x + y).im = x.im + y.im := rfl
@[simp] lemma QOmega.neg_re (x : QOmega) : (-x).re = -x.re := rfl
@[simp] lemma QOmega.neg_im (x : QOmega) : (-x).im = -x.im := rfl
@[simp] lemma QOmega.mul_re (x y : QOmega) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma QOmega.mul_im (x y : QOmega) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

instance : Field QOmega where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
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
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg QOmega.re h; norm_num at this⟩
  inv_zero := by change QOmega.inv ⟨0, 0⟩ = ⟨0, 0⟩; exact if_pos rfl
  mul_inv_cancel a ha := by
    have hne : a ≠ ⟨0, 0⟩ := ha
    have hn : a.norm ≠ 0 := QOmega.norm_ne_zero hne
    have hinv : a⁻¹ = ⟨(a.re - a.im) / a.norm, (-a.im) / a.norm⟩ := by
      change QOmega.inv a = _; simp [QOmega.inv, hne]
    apply QOmega.ext
    · rw [QOmega.mul_re, hinv, QOmega.one_re]
      dsimp only
      calc a.re * ((a.re - a.im) / a.norm) - a.im * (-a.im / a.norm)
          = a.norm / a.norm := by unfold QOmega.norm; ring
        _ = 1 := div_self hn
    · rw [QOmega.mul_im, hinv, QOmega.one_im]
      dsimp only
      ring
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Field embedding `ℚ(ω) ↪ ℂ` sending `ω ↦ -1/2 + (√3/2) i`. -/
noncomputable def qOmegaToComplex : QOmega →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ) * ((-1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I)
  map_one' := by change ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * _ = 1; norm_num
  map_zero' := by change ((0 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * _ = 0; norm_num
  map_add' x y := by
    change ((x.re + y.re : ℚ) : ℂ) + ((x.im + y.im : ℚ) : ℂ) * _ = _
    push_cast; ring
  map_mul' x y := by
    change ((x.re * y.re - x.im * y.im : ℚ) : ℂ) +
      ((x.re * y.im + x.im * y.re - x.im * y.im : ℚ) : ℂ) * _ = _
    have hω : ((-1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I) ^ 2 +
        ((-1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I) + 1 = 0 := by
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * hsq3 + (3 / 4 : ℂ) * hI
    push_cast
    linear_combination -((x.im : ℂ) * (y.im : ℂ)) * hω

/-- No rational number satisfies `q² = 5`. -/
lemma no_rat_sq_eq_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro h
  have h1 : (q.num : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at h
    exact h
  have hint : q.num ^ 2 = 5 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hnat : q.num.natAbs ^ 2 = 5 * q.den ^ 2 := by
    have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((5 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact hint
    exact_mod_cast this
  have h5p : Nat.Prime 5 := by decide
  have hdvd_num : 5 ∣ q.num.natAbs :=
    h5p.dvd_of_dvd_pow (⟨q.den ^ 2, hnat⟩ : 5 ∣ q.num.natAbs ^ 2)
  rcases hdvd_num with ⟨k, hk⟩
  have hden_eq : q.den ^ 2 = 5 * k ^ 2 := by
    rw [hk] at hnat; nlinarith
  have hdvd_den : 5 ∣ q.den :=
    h5p.dvd_of_dvd_pow (⟨k ^ 2, hden_eq⟩ : 5 ∣ q.den ^ 2)
  have hcop := q.reduced
  have hdvd_gcd : 5 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd (⟨k, hk⟩) hdvd_den
  rw [hcop] at hdvd_gcd
  omega

/-- No rational number satisfies `c² - c - 1 = 0`. -/
lemma no_rat_golden_root (c : ℚ) : c ^ 2 - c - 1 ≠ 0 := by
  intro h
  exact no_rat_sq_eq_five (2 * c - 1) (by linear_combination 4 * h)

/-- Explicit quadratic field `ℚ(φ)` with `φ² - φ - 1 = 0`, represented as `ℚ × ℚ`. -/
@[ext]
structure QPhi where
  re : ℚ
  im : ℚ
deriving DecidableEq

def QPhi.add (x y : QPhi) : QPhi := ⟨x.re + y.re, x.im + y.im⟩
def QPhi.neg (x : QPhi) : QPhi := ⟨-x.re, -x.im⟩
def QPhi.mul (x y : QPhi) : QPhi :=
  ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩
def QPhi.norm (x : QPhi) : ℚ := x.re ^ 2 + x.re * x.im - x.im ^ 2
def QPhi.inv (x : QPhi) : QPhi :=
  if x = ⟨0, 0⟩ then ⟨0, 0⟩ else ⟨(x.re + x.im) / x.norm, (-x.im) / x.norm⟩

lemma QPhi.norm_ne_zero {x : QPhi} (hx : x ≠ ⟨0, 0⟩) : x.norm ≠ 0 := by
  intro h
  apply hx
  unfold QPhi.norm at h
  by_cases hi : x.im = 0
  · rw [hi] at h
    have hr : x.re = 0 := by nlinarith
    ext <;> assumption
  · exfalso
    have hq : ((2 * x.re + x.im) / x.im) ^ 2 = 5 := by
      field_simp [hi]; linarith
    exact no_rat_sq_eq_five _ hq

instance : Zero QPhi := ⟨⟨0, 0⟩⟩
instance : One QPhi := ⟨⟨1, 0⟩⟩
instance : Add QPhi := ⟨QPhi.add⟩
instance : Neg QPhi := ⟨QPhi.neg⟩
instance : Sub QPhi := ⟨fun x y => QPhi.add x (QPhi.neg y)⟩
instance : Mul QPhi := ⟨QPhi.mul⟩
instance : Inv QPhi := ⟨QPhi.inv⟩

@[simp] lemma QPhi.zero_re : (0 : QPhi).re = 0 := rfl
@[simp] lemma QPhi.zero_im : (0 : QPhi).im = 0 := rfl
@[simp] lemma QPhi.one_re : (1 : QPhi).re = 1 := rfl
@[simp] lemma QPhi.one_im : (1 : QPhi).im = 0 := rfl
@[simp] lemma QPhi.add_re (x y : QPhi) : (x + y).re = x.re + y.re := rfl
@[simp] lemma QPhi.add_im (x y : QPhi) : (x + y).im = x.im + y.im := rfl
@[simp] lemma QPhi.neg_re (x : QPhi) : (-x).re = -x.re := rfl
@[simp] lemma QPhi.neg_im (x : QPhi) : (-x).im = -x.im := rfl
@[simp] lemma QPhi.mul_re (x y : QPhi) : (x * y).re = x.re * y.re + x.im * y.im := rfl
@[simp] lemma QPhi.mul_im (x y : QPhi) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

instance : Field QPhi where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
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
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg QPhi.re h; norm_num at this⟩
  inv_zero := by change QPhi.inv ⟨0, 0⟩ = ⟨0, 0⟩; exact if_pos rfl
  mul_inv_cancel a ha := by
    have hne : a ≠ ⟨0, 0⟩ := ha
    have hn : a.norm ≠ 0 := QPhi.norm_ne_zero hne
    have hinv : a⁻¹ = ⟨(a.re + a.im) / a.norm, (-a.im) / a.norm⟩ := by
      change QPhi.inv a = _; simp [QPhi.inv, hne]
    apply QPhi.ext
    · rw [QPhi.mul_re, hinv, QPhi.one_re]
      dsimp only
      calc a.re * ((a.re + a.im) / a.norm) + a.im * (-a.im / a.norm)
          = a.norm / a.norm := by unfold QPhi.norm; ring
        _ = 1 := div_self hn
    · rw [QPhi.mul_im, hinv, QPhi.one_im]
      dsimp only
      ring
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Field embedding `ℚ(φ) ↪ ℝ` sending `φ ↦ (1 + √5) / 2`. -/
noncomputable def qPhiToReal : QPhi →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * ((1 + Real.sqrt 5) / 2)
  map_one' := by change ((1 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * _ = 1; norm_num
  map_zero' := by change ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * _ = 0; norm_num
  map_add' x y := by
    change ((x.re + y.re : ℚ) : ℝ) + ((x.im + y.im : ℚ) : ℝ) * _ = _
    push_cast; ring
  map_mul' x y := by
    change ((x.re * y.re + x.im * y.im : ℚ) : ℝ) +
      ((x.re * y.im + x.im * y.re + x.im * y.im : ℚ) : ℝ) * _ = _
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination -((x.im : ℝ) * (y.im : ℝ) / 4) * hsq5

/-! ## Section 5: The Four Explicit Low-Slope Arrangements (`c̄₁² / c̄₂ < 2`) -/

/-- Lift a line family from a computable integral subring `R` along an injective homomorphism `φ : R →+* K`. -/
def liftLines {R K : Type*} [CommRing R] [Field K] {d : ℕ}
    (φ : R →+* K) (L : Fin d → Vec3 R) (i : Fin d) : Vec3 K :=
  (φ (L i).1, φ (L i).2.1, φ (L i).2.2)

lemma liftLines_distinct {R K : Type*} [CommRing R] [Field K] {d : ℕ}
    (φ : R →+* K) (hφ : Function.Injective φ) (L : Fin d → Vec3 R)
    (hdist : ∀ i j : Fin d, i ≠ j → cross (L i) (L j) ≠ zero3) :
    ∀ i j : Fin d, i ≠ j → cross (liftLines φ L i) (liftLines φ L j) ≠ zero3 := by
  intro i j hij h0
  apply hdist i j hij
  simp only [liftLines] at h0
  rcases hli : L i with ⟨a1, a2, a3⟩
  rcases hlj : L j with ⟨b1, b2, b3⟩
  rw [hli, hlj] at h0
  simp only [cross, zero3, Prod.mk.injEq] at h0 ⊢
  refine ⟨hφ ?_, hφ ?_, hφ ?_⟩ <;> simp [map_sub, map_mul, map_zero, h0.1, h0.2.1, h0.2.2]

lemma liftLines_det3_eq_zero_iff {R K : Type*} [CommRing R] [Field K] {d : ℕ}
    (φ : R →+* K) (hφ : Function.Injective φ) (L : Fin d → Vec3 R) (i j k : Fin d) :
    det3 (liftLines φ L i) (liftLines φ L j) (liftLines φ L k) = 0 ↔
    det3 (L i) (L j) (L k) = 0 := by
  have hdet : det3 (liftLines φ L i) (liftLines φ L j) (liftLines φ L k) =
      φ (det3 (L i) (L j) (L k)) := by
    simp [liftLines, det3, dot, cross, map_add, map_sub, map_mul]
  rw [hdet, map_eq_zero_iff φ hφ]

/-- Integral subring `ℤ[ω] ⊂ ℚ(ω)` (`ω² + ω + 1 = 0`) for fast exact integer determinant evaluation. -/
@[ext]
structure ZOmega where
  re : ℤ
  im : ℤ
deriving DecidableEq

instance : Zero ZOmega := ⟨⟨0, 0⟩⟩
instance : One ZOmega := ⟨⟨1, 0⟩⟩
instance : Add ZOmega := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg ZOmega := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub ZOmega := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul ZOmega := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] lemma ZOmega.zero_re : (0 : ZOmega).re = 0 := rfl
@[simp] lemma ZOmega.zero_im : (0 : ZOmega).im = 0 := rfl
@[simp] lemma ZOmega.one_re : (1 : ZOmega).re = 1 := rfl
@[simp] lemma ZOmega.one_im : (1 : ZOmega).im = 0 := rfl
@[simp] lemma ZOmega.add_re (x y : ZOmega) : (x + y).re = x.re + y.re := rfl
@[simp] lemma ZOmega.add_im (x y : ZOmega) : (x + y).im = x.im + y.im := rfl
@[simp] lemma ZOmega.neg_re (x : ZOmega) : (-x).re = -x.re := rfl
@[simp] lemma ZOmega.neg_im (x : ZOmega) : (-x).im = -x.im := rfl
@[simp] lemma ZOmega.sub_re (x y : ZOmega) : (x - y).re = x.re - y.re := rfl
@[simp] lemma ZOmega.sub_im (x y : ZOmega) : (x - y).im = x.im - y.im := rfl
@[simp] lemma ZOmega.mul_re (x y : ZOmega) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma ZOmega.mul_im (x y : ZOmega) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

instance : CommRing ZOmega where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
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

def zOmegaToQOmega : ZOmega →+* QOmega where
  toFun x := ⟨x.re, x.im⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by
    change (⟨((x.re + y.re : ℤ) : ℚ), ((x.im + y.im : ℤ) : ℚ)⟩ : QOmega) =
      QOmega.add ⟨x.re, x.im⟩ ⟨y.re, y.im⟩
    ext <;> dsimp [QOmega.add] <;> push_cast <;> ring
  map_mul' x y := by
    change (⟨((x.re * y.re - x.im * y.im : ℤ) : ℚ),
      ((x.re * y.im + x.im * y.re - x.im * y.im : ℤ) : ℚ)⟩ : QOmega) =
      QOmega.mul ⟨x.re, x.im⟩ ⟨y.re, y.im⟩
    ext <;> dsimp [QOmega.mul] <;> push_cast <;> ring

lemma zOmegaToQOmega_injective : Function.Injective zOmegaToQOmega := by
  intro a b h
  have h1 : (a.re : ℚ) = (b.re : ℚ) := congrArg QOmega.re h
  have h2 : (a.im : ℚ) = (b.im : ℚ) := congrArg QOmega.im h
  ext
  · exact Int.cast_injective h1
  · exact Int.cast_injective h2

/-- Integral subring `ℤ[φ] ⊂ ℚ(φ)` (`φ² - φ - 1 = 0`) for fast exact integer determinant evaluation. -/
@[ext]
structure ZPhi where
  re : ℤ
  im : ℤ
deriving DecidableEq

instance : Zero ZPhi := ⟨⟨0, 0⟩⟩
instance : One ZPhi := ⟨⟨1, 0⟩⟩
instance : Add ZPhi := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg ZPhi := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub ZPhi := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul ZPhi := ⟨fun x y => ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

@[simp] lemma ZPhi.zero_re : (0 : ZPhi).re = 0 := rfl
@[simp] lemma ZPhi.zero_im : (0 : ZPhi).im = 0 := rfl
@[simp] lemma ZPhi.one_re : (1 : ZPhi).re = 1 := rfl
@[simp] lemma ZPhi.one_im : (1 : ZPhi).im = 0 := rfl
@[simp] lemma ZPhi.add_re (x y : ZPhi) : (x + y).re = x.re + y.re := rfl
@[simp] lemma ZPhi.add_im (x y : ZPhi) : (x + y).im = x.im + y.im := rfl
@[simp] lemma ZPhi.neg_re (x : ZPhi) : (-x).re = -x.re := rfl
@[simp] lemma ZPhi.neg_im (x : ZPhi) : (-x).im = -x.im := rfl
@[simp] lemma ZPhi.sub_re (x y : ZPhi) : (x - y).re = x.re - y.re := rfl
@[simp] lemma ZPhi.sub_im (x y : ZPhi) : (x - y).im = x.im - y.im := rfl
@[simp] lemma ZPhi.mul_re (x y : ZPhi) : (x * y).re = x.re * y.re + x.im * y.im := rfl
@[simp] lemma ZPhi.mul_im (x y : ZPhi) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

instance : CommRing ZPhi where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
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

def zPhiToQPhi : ZPhi →+* QPhi where
  toFun x := ⟨x.re, x.im⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by
    change (⟨((x.re + y.re : ℤ) : ℚ), ((x.im + y.im : ℤ) : ℚ)⟩ : QPhi) =
      QPhi.add ⟨x.re, x.im⟩ ⟨y.re, y.im⟩
    ext <;> dsimp [QPhi.add] <;> push_cast <;> ring
  map_mul' x y := by
    change (⟨((x.re * y.re + x.im * y.im : ℤ) : ℚ),
      ((x.re * y.im + x.im * y.re + x.im * y.im : ℤ) : ℚ)⟩ : QPhi) =
      QPhi.mul ⟨x.re, x.im⟩ ⟨y.re, y.im⟩
    ext <;> dsimp [QPhi.mul] <;> push_cast <;> ring

lemma zPhiToQPhi_injective : Function.Injective zPhiToQPhi := by
  intro a b h
  have h1 : (a.re : ℚ) = (b.re : ℚ) := congrArg QPhi.re h
  have h2 : (a.im : ℚ) = (b.im : ℚ) := congrArg QPhi.im h
  ext
  · exact Int.cast_injective h1
  · exact Int.cast_injective h2

/-- Helper constructor for `F16` literals. -/
def f16 (n : ℕ) (h : n < 16 := by decide) : F16 := (⟨n, h⟩ : Fin 16)

/-- **Arrangement 1 (Char `= 2` only):** Fano `7₃` + 5 general lines over `𝔽₁₆`
(`d = 12, t₃ = 7, t₂ = 45, c̄₁² = 74, c̄₂ = 38, c̄₁²/c̄₂ = 37/19 < 2`). -/
def fano5Lines : Fin 12 → Vec3 F16
  | ⟨0, _⟩ => (f16 1, f16 0, f16 0)
  | ⟨1, _⟩ => (f16 0, f16 1, f16 0)
  | ⟨2, _⟩ => (f16 0, f16 0, f16 1)
  | ⟨3, _⟩ => (f16 1, f16 1, f16 0)
  | ⟨4, _⟩ => (f16 1, f16 0, f16 1)
  | ⟨5, _⟩ => (f16 0, f16 1, f16 1)
  | ⟨6, _⟩ => (f16 1, f16 1, f16 1)
  | ⟨7, _⟩ => (f16 1, f16 2, f16 4)
  | ⟨8, _⟩ => (f16 1, f16 3, f16 8)
  | ⟨9, _⟩ => (f16 1, f16 4, f16 3)
  | ⟨10, _⟩ => (f16 1, f16 5, f16 15)
  | ⟨11, _⟩ => (f16 1, f16 10, f16 9)
  | ⟨_ + 12, h⟩ => absurd h (by omega)

def fano5Arr : LineArrangement F16 12 where
  lines := fano5Lines
  distinct := by decide

def fano5High : Finset (Finset (Fin 12)) :=
  {{0, 1, 3}, {0, 2, 4}, {0, 5, 6}, {1, 2, 5}, {1, 4, 6}, {2, 3, 6}, {3, 4, 5}}

lemma fano5_highSingClasses : highSingClasses fano5Arr = fano5High :=
  highSingClasses_eq_of_oracle fano5Arr
    (fun i j k => decide (det3 (fano5Lines i) (fano5Lines j) (fano5Lines k) = 0))
    fano5High
    (fun i j k _ _ => by simp [fano5Arr])
    (by simp only [fano5High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; decide)
    (by simp only [fano5High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; repeat' (first | refine ⟨?_, ?_⟩ | decide))
    (by decide)
    (by simp only [fano5High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; repeat' (first | refine ⟨?_, ?_⟩ | decide))

lemma fano5_invariants :
    tmCount fano5Arr 12 = 0 ∧ tmCount fano5Arr 11 = 0 ∧
    c1Sq fano5Arr = 74 ∧ c2 fano5Arr = 38 := by
  have hh := fano5_highSingClasses
  have h12 : tmCount fano5Arr 12 = 0 :=
    tmCount_eq_zero_of_highSingClasses (by omega)
      (by rw [hh]; simp only [fano5High, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  have h11 : tmCount fano5Arr 11 = 0 :=
    tmCount_eq_zero_of_highSingClasses (by omega)
      (by rw [hh]; simp only [fano5High, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  have hc1 : c1Sq fano5Arr = 74 := by
    rw [c1Sq_eq_sub_highSingClasses fano5Arr (by omega), hh]; decide
  have hc2 : c2 fano5Arr = 38 := by
    have h2 := two_mul_c2_eq_sub_highSingClasses fano5Arr (by omega)
    have hsum : (∑ C ∈ fano5High, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2))) = 14 := by decide
    rw [hh, hsum] at h2; norm_num at h2; linarith
  exact ⟨h12, h11, hc1, hc2⟩

/-- **Theorem 5.1 (Char `= 2` restriction at `c̄₁²/c̄₂ < 2`):**
`fano5Arr` is realized over `𝔽₁₆` with `c̄₁² = 74, c̄₂ = 38` (`c̄₁²/c̄₂ = 37/19 < 2`),
and ANY field `K` realizing its combinatorics MUST have characteristic `2` (`(2 : K) = 0`). -/
theorem fano5_low_slope_char_two_only :
    c1Sq fano5Arr = 74 ∧ c2 fano5Arr = 38 ∧ c1Sq fano5Arr < 2 * c2 fano5Arr ∧
    ∀ (K : Type*) [Field K] (B : LineArrangement K 12),
      SameCombinatorics fano5Arr B → (2 : K) = 0 := by
  have hi := fano5_invariants
  refine ⟨hi.2.2.1, hi.2.2.2, by omega, ?_⟩
  intro K _ B hsame
  let l : Fin 7 → Vec3 K := fun i => B.lines (Fin.castLE (by omega) i)
  have hdist : ∀ i j : Fin 7, i ≠ j → cross (l i) (l j) ≠ zero3 :=
    fun i j hij => B.distinct _ _ (fun e => hij (Fin.ext (by simpa using congrArg Fin.val e)))
  have h012 : det3 (l 0) (l 1) (l 2) ≠ 0 := by
    intro h; exact absurd ((hsame 0 1 2).mpr h) (by decide)
  have h013 : det3 (l 0) (l 1) (l 3) = 0 := (hsame 0 1 3).mp (by decide)
  have h024 : det3 (l 0) (l 2) (l 4) = 0 := (hsame 0 2 4).mp (by decide)
  have h125 : det3 (l 1) (l 2) (l 5) = 0 := (hsame 1 2 5).mp (by decide)
  have h056 : det3 (l 0) (l 5) (l 6) = 0 := (hsame 0 5 6).mp (by decide)
  have h146 : det3 (l 1) (l 4) (l 6) = 0 := (hsame 1 4 6).mp (by decide)
  have h236 : det3 (l 2) (l 3) (l 6) = 0 := (hsame 2 3 6).mp (by decide)
  have h345 : det3 (l 3) (l 4) (l 5) = 0 := (hsame 3 4 5).mp (by decide)
  exact (fano_core_det_iff hdist h012 h013 h024 h125 h056 h146 h236).mp h345

/-- **Arrangement 2 (Char `≠ 2` only):** Non-Fano + 3 general lines over `ℚ`
(`d = 10, t₃ = 6, t₂ = 27, c̄₁² = 43, c̄₂ = 22, c̄₁²/c̄₂ = 43/22 < 2`). -/
def nonfano3LinesZ : Fin 10 → Vec3 ℤ
  | ⟨0, _⟩ => (1, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0)
  | ⟨2, _⟩ => (0, 0, 1)
  | ⟨3, _⟩ => (1, 1, 0)
  | ⟨4, _⟩ => (1, 0, 1)
  | ⟨5, _⟩ => (0, 1, 1)
  | ⟨6, _⟩ => (1, 1, 1)
  | ⟨7, _⟩ => (1, 3, 5)
  | ⟨8, _⟩ => (1, 4, 9)
  | ⟨9, _⟩ => (2, 5, 11)
  | ⟨_ + 10, h⟩ => absurd h (by omega)

def nonfano3Lines : Fin 10 → Vec3 ℚ := liftLines (Int.castRingHom ℚ) nonfano3LinesZ

def nonfano3Arr : LineArrangement ℚ 10 where
  lines := nonfano3Lines
  distinct := liftLines_distinct (Int.castRingHom ℚ) Int.cast_injective nonfano3LinesZ (by decide)

def nonfano3High : Finset (Finset (Fin 10)) :=
  {{0, 1, 3}, {0, 2, 4}, {0, 5, 6}, {1, 2, 5}, {1, 4, 6}, {2, 3, 6}}

lemma nonfano3_highSingClasses : highSingClasses nonfano3Arr = nonfano3High :=
  highSingClasses_eq_of_oracle nonfano3Arr
    (fun i j k => decide (det3 (nonfano3LinesZ i) (nonfano3LinesZ j) (nonfano3LinesZ k) = 0))
    nonfano3High
    (fun i j k _ _ => by
      change det3 (liftLines (Int.castRingHom ℚ) nonfano3LinesZ i)
        (liftLines (Int.castRingHom ℚ) nonfano3LinesZ j)
        (liftLines (Int.castRingHom ℚ) nonfano3LinesZ k) = 0 ↔ _
      rw [liftLines_det3_eq_zero_iff (Int.castRingHom ℚ) Int.cast_injective]
      simp)
    (by simp only [nonfano3High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; decide)
    (by simp only [nonfano3High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; repeat' (first | refine ⟨?_, ?_⟩ | decide))
    (by decide)
    (by simp only [nonfano3High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; repeat' (first | refine ⟨?_, ?_⟩ | decide))

lemma nonfano3_invariants :
    tmCount nonfano3Arr 10 = 0 ∧ tmCount nonfano3Arr 9 = 0 ∧
    c1Sq nonfano3Arr = 43 ∧ c2 nonfano3Arr = 22 := by
  have hh := nonfano3_highSingClasses
  have h10 : tmCount nonfano3Arr 10 = 0 :=
    tmCount_eq_zero_of_highSingClasses (by omega)
      (by rw [hh]; simp only [nonfano3High, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  have h9 : tmCount nonfano3Arr 9 = 0 :=
    tmCount_eq_zero_of_highSingClasses (by omega)
      (by rw [hh]; simp only [nonfano3High, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  have hc1 : c1Sq nonfano3Arr = 43 := by
    rw [c1Sq_eq_sub_highSingClasses nonfano3Arr (by omega), hh]; decide
  have hc2 : c2 nonfano3Arr = 22 := by
    have h2 := two_mul_c2_eq_sub_highSingClasses nonfano3Arr (by omega)
    have hsum : (∑ C ∈ nonfano3High, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2))) = 12 := by decide
    rw [hh, hsum] at h2; norm_num at h2; linarith
  exact ⟨h10, h9, hc1, hc2⟩

/-- **Theorem 5.2 (Char `≠ 2` restriction at `c̄₁²/c̄₂ < 2`):**
`nonfano3Arr` is realized over `ℚ` with `c̄₁² = 43, c̄₂ = 22` (`c̄₁²/c̄₂ = 43/22 < 2`),
and ANY field `K` realizing its combinatorics MUST have `(2 : K) ≠ 0` (`char K ≠ 2`). -/
theorem nonfano3_low_slope_char_ne_two_only :
    c1Sq nonfano3Arr = 43 ∧ c2 nonfano3Arr = 22 ∧ c1Sq nonfano3Arr < 2 * c2 nonfano3Arr ∧
    ∀ (K : Type*) [Field K] (B : LineArrangement K 10),
      SameCombinatorics nonfano3Arr B → (2 : K) ≠ 0 := by
  have hi := nonfano3_invariants
  refine ⟨hi.2.2.1, hi.2.2.2, by omega, ?_⟩
  intro K _ B hsame h2
  let l : Fin 7 → Vec3 K := fun i => B.lines (Fin.castLE (by omega) i)
  have hdist : ∀ i j : Fin 7, i ≠ j → cross (l i) (l j) ≠ zero3 :=
    fun i j hij => B.distinct _ _ (fun e => hij (Fin.ext (by simpa using congrArg Fin.val e)))
  have hZ : ∀ i j k : Fin 10,
      det3 (nonfano3Arr.lines i) (nonfano3Arr.lines j) (nonfano3Arr.lines k) = 0 ↔
      det3 (nonfano3LinesZ i) (nonfano3LinesZ j) (nonfano3LinesZ k) = 0 :=
    fun i j k => liftLines_det3_eq_zero_iff (Int.castRingHom ℚ) Int.cast_injective nonfano3LinesZ i j k
  have h012 : det3 (l 0) (l 1) (l 2) ≠ 0 := by
    intro h; exact absurd ((hZ 0 1 2).mp ((hsame 0 1 2).mpr h)) (by decide)
  have h013 : det3 (l 0) (l 1) (l 3) = 0 := (hsame 0 1 3).mp ((hZ 0 1 3).mpr (by decide))
  have h024 : det3 (l 0) (l 2) (l 4) = 0 := (hsame 0 2 4).mp ((hZ 0 2 4).mpr (by decide))
  have h125 : det3 (l 1) (l 2) (l 5) = 0 := (hsame 1 2 5).mp ((hZ 1 2 5).mpr (by decide))
  have h056 : det3 (l 0) (l 5) (l 6) = 0 := (hsame 0 5 6).mp ((hZ 0 5 6).mpr (by decide))
  have h146 : det3 (l 1) (l 4) (l 6) = 0 := (hsame 1 4 6).mp ((hZ 1 4 6).mpr (by decide))
  have h236 : det3 (l 2) (l 3) (l 6) = 0 := (hsame 2 3 6).mp ((hZ 2 3 6).mpr (by decide))
  have h345 : det3 (l 3) (l 4) (l 5) = 0 :=
    (fano_core_det_iff hdist h012 h013 h024 h125 h056 h146 h236).mpr h2
  exact absurd ((hZ 3 4 5).mp ((hsame 3 4 5).mpr h345)) (by decide)

/-- **Arrangement 3 (`ℂ` vs `ℝ`/`ℚ`):** MacLane `8₃` + 4 general lines over `ℚ(ω) ↪ ℂ`
(`d = 12, t₃ = 8, t₂ = 42, c̄₁² = 73, c̄₂ = 37, c̄₁²/c̄₂ = 73/37 < 2`). -/
def maclane4LinesZ : Fin 12 → Vec3 ZOmega
  | ⟨0, _⟩ => (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)
  | ⟨1, _⟩ => (⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩)
  | ⟨2, _⟩ => (⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩)
  | ⟨3, _⟩ => (⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)
  | ⟨4, _⟩ => (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩)
  | ⟨5, _⟩ => (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩)
  | ⟨6, _⟩ => (⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)
  | ⟨7, _⟩ => (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩)
  | ⟨8, _⟩ => (⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩)
  | ⟨9, _⟩ => (⟨1, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩)
  | ⟨10, _⟩ => (⟨1, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩)
  | ⟨11, _⟩ => (⟨1, 0⟩, ⟨7, 0⟩, ⟨19, 0⟩)
  | ⟨_ + 12, h⟩ => absurd h (by omega)

def maclane4Lines : Fin 12 → Vec3 QOmega := liftLines zOmegaToQOmega maclane4LinesZ

def maclane4Arr : LineArrangement QOmega 12 where
  lines := maclane4Lines
  distinct := liftLines_distinct zOmegaToQOmega zOmegaToQOmega_injective maclane4LinesZ (by decide)

/-- Literal realization of `maclane4Arr` over `ℂ`. -/
noncomputable def maclane4ComplexArr : LineArrangement ℂ 12 :=
  mapArr qOmegaToComplex maclane4Arr

def maclane4High : Finset (Finset (Fin 12)) :=
  {{0, 1, 2}, {0, 3, 6}, {0, 4, 7}, {1, 4, 6}, {1, 5, 7}, {2, 3, 7}, {2, 5, 6}, {3, 4, 5}}

lemma maclane4_highSingClasses : highSingClasses maclane4Arr = maclane4High :=
  highSingClasses_eq_of_oracle maclane4Arr
    (fun i j k => decide (det3 (maclane4LinesZ i) (maclane4LinesZ j) (maclane4LinesZ k) = 0))
    maclane4High
    (fun i j k _ _ => by
      change det3 (liftLines zOmegaToQOmega maclane4LinesZ i)
        (liftLines zOmegaToQOmega maclane4LinesZ j)
        (liftLines zOmegaToQOmega maclane4LinesZ k) = 0 ↔ _
      rw [liftLines_det3_eq_zero_iff zOmegaToQOmega zOmegaToQOmega_injective]
      simp)
    (by simp only [maclane4High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; decide)
    (by simp only [maclane4High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; repeat' (first | refine ⟨?_, ?_⟩ | decide))
    (by decide)
    (by simp only [maclane4High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; repeat' (first | refine ⟨?_, ?_⟩ | decide))

lemma maclane4_invariants :
    tmCount maclane4Arr 12 = 0 ∧ tmCount maclane4Arr 11 = 0 ∧
    c1Sq maclane4Arr = 73 ∧ c2 maclane4Arr = 37 := by
  have hh := maclane4_highSingClasses
  have h12 : tmCount maclane4Arr 12 = 0 :=
    tmCount_eq_zero_of_highSingClasses (by omega)
      (by rw [hh]; simp only [maclane4High, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  have h11 : tmCount maclane4Arr 11 = 0 :=
    tmCount_eq_zero_of_highSingClasses (by omega)
      (by rw [hh]; simp only [maclane4High, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  have hc1 : c1Sq maclane4Arr = 73 := by
    rw [c1Sq_eq_sub_highSingClasses maclane4Arr (by omega), hh]; decide
  have hc2 : c2 maclane4Arr = 37 := by
    have h2 := two_mul_c2_eq_sub_highSingClasses maclane4Arr (by omega)
    have hsum : (∑ C ∈ maclane4High, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2))) = 16 := by decide
    rw [hh, hsum] at h2; norm_num at h2; linarith
  exact ⟨h12, h11, hc1, hc2⟩

private lemma maclane4_forces_root {K : Type*} [Field K] (B : LineArrangement K 12)
    (hsame : SameCombinatorics maclane4Arr B) : ∃ c : K, c ^ 2 + c + 1 = 0 := by
  let l : Fin 8 → Vec3 K := fun i => B.lines (Fin.castLE (by omega) i)
  have hdist : ∀ i j : Fin 8, i ≠ j → cross (l i) (l j) ≠ zero3 :=
    fun i j hij => B.distinct _ _ (fun e => hij (Fin.ext (by simpa using congrArg Fin.val e)))
  have hZ : ∀ i j k : Fin 12,
      det3 (maclane4Arr.lines i) (maclane4Arr.lines j) (maclane4Arr.lines k) = 0 ↔
      det3 (maclane4LinesZ i) (maclane4LinesZ j) (maclane4LinesZ k) = 0 :=
    fun i j k => liftLines_det3_eq_zero_iff zOmegaToQOmega zOmegaToQOmega_injective maclane4LinesZ i j k
  have h034 : det3 (l 0) (l 3) (l 4) ≠ 0 := by
    intro h; exact absurd ((hZ 0 3 4).mp ((hsame 0 3 4).mpr h)) (by decide)
  exact maclane_core_forces_root hdist h034
    ((hsame 0 1 2).mp ((hZ 0 1 2).mpr (by decide)))
    ((hsame 0 3 6).mp ((hZ 0 3 6).mpr (by decide)))
    ((hsame 0 4 7).mp ((hZ 0 4 7).mpr (by decide)))
    ((hsame 1 4 6).mp ((hZ 1 4 6).mpr (by decide)))
    ((hsame 1 5 7).mp ((hZ 1 5 7).mpr (by decide)))
    ((hsame 2 3 7).mp ((hZ 2 3 7).mpr (by decide)))
    ((hsame 2 5 6).mp ((hZ 2 5 6).mpr (by decide)))
    ((hsame 3 4 5).mp ((hZ 3 4 5).mpr (by decide)))

/-- **Theorem 5.3 (`ℂ` vs `ℝ`/`ℚ` separation at `c̄₁²/c̄₂ < 2`):**
`maclane4ComplexArr` is realized over `ℂ` with `c̄₁² = 73, c̄₂ = 37` (`c̄₁²/c̄₂ = 73/37 < 2`),
and ANY field `K` realizing its combinatorics must contain a root of `c² + c + 1 = 0`;
in particular, it is **impossible over `ℝ` and `ℚ`** (and every ordered field). -/
theorem maclane4_low_slope_complex_not_real :
    c1Sq maclane4Arr = 73 ∧ c2 maclane4Arr = 37 ∧ c1Sq maclane4Arr < 2 * c2 maclane4Arr ∧
    SameCombinatorics maclane4Arr maclane4ComplexArr ∧
    (∀ (K : Type*) [Field K] (B : LineArrangement K 12),
      SameCombinatorics maclane4Arr B → ∃ c : K, c ^ 2 + c + 1 = 0) ∧
    (¬ ∃ B : LineArrangement ℝ 12, SameCombinatorics maclane4Arr B) ∧
    (¬ ∃ B : LineArrangement ℚ 12, SameCombinatorics maclane4Arr B) := by
  have hi := maclane4_invariants
  refine ⟨hi.2.2.1, hi.2.2.2, by omega,
    mapArr_sameCombinatorics qOmegaToComplex maclane4Arr,
    fun K _ B hB => maclane4_forces_root B hB, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    rcases maclane4_forces_root B hB with ⟨c, hc⟩
    have h1 : (2 * c + 1) ^ 2 + 3 = 0 := by linear_combination 4 * hc
    have h2 : (0 : ℝ) ≤ (2 * c + 1) ^ 2 := sq_nonneg (2 * c + 1)
    linarith
  · rintro ⟨B, hB⟩
    rcases maclane4_forces_root B hB with ⟨c, hc⟩
    have h1 : (2 * c + 1) ^ 2 + 3 = 0 := by linear_combination 4 * hc
    have h2 : (0 : ℚ) ≤ (2 * c + 1) ^ 2 := sq_nonneg (2 * c + 1)
    linarith

/-- **Arrangement 4 (`ℝ` vs `ℚ`):** Golden-Ratio 9-line + 5 general lines over `ℚ(φ) ↪ ℝ`
(`d = 14, t₄ = 1, t₃ = 8, t₂ = 61, c̄₁² = 109, c̄₂ = 55, c̄₁²/c̄₂ = 109/55 < 2`). -/
def golden5LinesZ : Fin 14 → Vec3 ZPhi
  | ⟨0, _⟩ => (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)
  | ⟨1, _⟩ => (⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩)
  | ⟨2, _⟩ => (⟨0, 1⟩, ⟨-1, 1⟩, ⟨0, 1⟩)
  | ⟨3, _⟩ => (⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)
  | ⟨4, _⟩ => (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩)
  | ⟨5, _⟩ => (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩)
  | ⟨6, _⟩ => (⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)
  | ⟨7, _⟩ => (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩)
  | ⟨8, _⟩ => (⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩)
  | ⟨9, _⟩ => (⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩)
  | ⟨10, _⟩ => (⟨1, 0⟩, ⟨3, 0⟩, ⟨11, 0⟩)
  | ⟨11, _⟩ => (⟨1, 0⟩, ⟨7, 0⟩, ⟨17, 0⟩)
  | ⟨12, _⟩ => (⟨1, 0⟩, ⟨5, 0⟩, ⟨29, 0⟩)
  | ⟨13, _⟩ => (⟨1, 0⟩, ⟨11, 0⟩, ⟨43, 0⟩)
  | ⟨_ + 14, h⟩ => absurd h (by omega)

def golden5Lines : Fin 14 → Vec3 QPhi := liftLines zPhiToQPhi golden5LinesZ

def golden5Arr : LineArrangement QPhi 14 where
  lines := golden5Lines
  distinct := liftLines_distinct zPhiToQPhi zPhiToQPhi_injective golden5LinesZ (by decide)

/-- Literal realization of `golden5Arr` over `ℝ`. -/
noncomputable def golden5RealArr : LineArrangement ℝ 14 :=
  mapArr qPhiToReal golden5Arr

def golden5High : Finset (Finset (Fin 14)) :=
  {{0, 1, 2}, {0, 3, 6}, {0, 4, 7}, {0, 5, 8},
   {1, 4, 6, 8}, {1, 5, 7}, {2, 3, 8}, {2, 6, 7}, {3, 4, 5}}

lemma golden5_highSingClasses : highSingClasses golden5Arr = golden5High :=
  highSingClasses_eq_of_oracle golden5Arr
    (fun i j k => decide (det3 (golden5LinesZ i) (golden5LinesZ j) (golden5LinesZ k) = 0))
    golden5High
    (fun i j k _ _ => by
      change det3 (liftLines zPhiToQPhi golden5LinesZ i)
        (liftLines zPhiToQPhi golden5LinesZ j)
        (liftLines zPhiToQPhi golden5LinesZ k) = 0 ↔ _
      rw [liftLines_det3_eq_zero_iff zPhiToQPhi zPhiToQPhi_injective]
      simp)
    (by simp only [golden5High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; decide)
    (by simp only [golden5High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; repeat' (first | refine ⟨?_, ?_⟩ | decide))
    (by decide)
    (by simp only [golden5High, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; repeat' (first | refine ⟨?_, ?_⟩ | decide))

lemma golden5_invariants :
    tmCount golden5Arr 14 = 0 ∧ tmCount golden5Arr 13 = 0 ∧
    c1Sq golden5Arr = 109 ∧ c2 golden5Arr = 55 := by
  have hh := golden5_highSingClasses
  have h14 : tmCount golden5Arr 14 = 0 :=
    tmCount_eq_zero_of_highSingClasses (by omega)
      (by rw [hh]; simp only [golden5High, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  have h13 : tmCount golden5Arr 13 = 0 :=
    tmCount_eq_zero_of_highSingClasses (by omega)
      (by rw [hh]; simp only [golden5High, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  have hc1 : c1Sq golden5Arr = 109 := by
    rw [c1Sq_eq_sub_highSingClasses golden5Arr (by omega), hh]; decide
  have hc2 : c2 golden5Arr = 55 := by
    have h2 := two_mul_c2_eq_sub_highSingClasses golden5Arr (by omega)
    have hsum : (∑ C ∈ golden5High, (((C.card : ℤ) - 1) * ((C.card : ℤ) - 2))) = 22 := by decide
    rw [hh, hsum] at h2; norm_num at h2; linarith
  exact ⟨h14, h13, hc1, hc2⟩

private lemma golden5_forces_root {K : Type*} [Field K] (B : LineArrangement K 14)
    (hsame : SameCombinatorics golden5Arr B) : ∃ c : K, c ^ 2 - c - 1 = 0 := by
  let l : Fin 9 → Vec3 K := fun i => B.lines (Fin.castLE (by omega) i)
  have hdist : ∀ i j : Fin 9, i ≠ j → cross (l i) (l j) ≠ zero3 :=
    fun i j hij => B.distinct _ _ (fun e => hij (Fin.ext (by simpa using congrArg Fin.val e)))
  have hZ : ∀ i j k : Fin 14,
      det3 (golden5Arr.lines i) (golden5Arr.lines j) (golden5Arr.lines k) = 0 ↔
      det3 (golden5LinesZ i) (golden5LinesZ j) (golden5LinesZ k) = 0 :=
    fun i j k => liftLines_det3_eq_zero_iff zPhiToQPhi zPhiToQPhi_injective golden5LinesZ i j k
  have h034 : det3 (l 0) (l 3) (l 4) ≠ 0 := by
    intro h; exact absurd ((hZ 0 3 4).mp ((hsame 0 3 4).mpr h)) (by decide)
  exact golden_core_forces_root hdist h034
    ((hsame 0 1 2).mp ((hZ 0 1 2).mpr (by decide)))
    ((hsame 0 3 6).mp ((hZ 0 3 6).mpr (by decide)))
    ((hsame 0 4 7).mp ((hZ 0 4 7).mpr (by decide)))
    ((hsame 0 5 8).mp ((hZ 0 5 8).mpr (by decide)))
    ((hsame 1 4 6).mp ((hZ 1 4 6).mpr (by decide)))
    ((hsame 1 5 7).mp ((hZ 1 5 7).mpr (by decide)))
    ((hsame 2 3 8).mp ((hZ 2 3 8).mpr (by decide)))
    ((hsame 2 6 7).mp ((hZ 2 6 7).mpr (by decide)))
    ((hsame 3 4 5).mp ((hZ 3 4 5).mpr (by decide)))
    ((hsame 4 6 8).mp ((hZ 4 6 8).mpr (by decide)))

/-- **Theorem 5.4 (`ℝ` vs `ℚ` separation at `c̄₁²/c̄₂ < 2`):**
`golden5RealArr` is realized over `ℝ` with `c̄₁² = 109, c̄₂ = 55` (`c̄₁²/c̄₂ = 109/55 < 2`),
and ANY field `K` realizing its combinatorics must contain a root of `c² - c - 1 = 0`;
in particular, it is **impossible over `ℚ`**. -/
theorem golden5_low_slope_real_not_rat :
    c1Sq golden5Arr = 109 ∧ c2 golden5Arr = 55 ∧ c1Sq golden5Arr < 2 * c2 golden5Arr ∧
    SameCombinatorics golden5Arr golden5RealArr ∧
    (∀ (K : Type*) [Field K] (B : LineArrangement K 14),
      SameCombinatorics golden5Arr B → ∃ c : K, c ^ 2 - c - 1 = 0) ∧
    (¬ ∃ B : LineArrangement ℚ 14, SameCombinatorics golden5Arr B) := by
  have hi := golden5_invariants
  refine ⟨hi.2.2.1, hi.2.2.2, by omega,
    mapArr_sameCombinatorics qPhiToReal golden5Arr,
    fun K _ B hB => golden5_forces_root B hB, ?_⟩
  rintro ⟨B, hB⟩
  rcases golden5_forces_root B hB with ⟨c, hc⟩
  exact no_rat_golden_root c hc

/-! ## Section 6: Combined Master Theorem for Urzúa (2022), Question 6 -/

/-- **Combined Main Theorem for Question 6 of Urzúa (2022):**
Bundles the four-way strict field separation at Chern slope `c̄₁² / c̄₂ < 2`:
1. Char `= 2` only (`fano5Arr` over `𝔽₁₆`, slope `37/19 < 2`, impossible when `char ≠ 2`).
2. Char `≠ 2` only (`nonfano3Arr` over `ℚ`, slope `43/22 < 2`, impossible when `char = 2`).
3. `ℂ` but not `ℝ`/`ℚ` (`maclane4ComplexArr` over `ℂ`, slope `73/37 < 2`).
4. `ℝ` but not `ℚ` (`golden5RealArr` over `ℝ`, slope `109/55 < 2`). -/
theorem urzua_2022_question6_field_separation :
    (c1Sq fano5Arr < 2 * c2 fano5Arr ∧
      ∀ (K : Type*) [Field K] (B : LineArrangement K 12), SameCombinatorics fano5Arr B → (2 : K) = 0) ∧
    (c1Sq nonfano3Arr < 2 * c2 nonfano3Arr ∧
      ∀ (K : Type*) [Field K] (B : LineArrangement K 10), SameCombinatorics nonfano3Arr B → (2 : K) ≠ 0) ∧
    (c1Sq maclane4Arr < 2 * c2 maclane4Arr ∧
      SameCombinatorics maclane4Arr maclane4ComplexArr ∧
      ¬ ∃ B : LineArrangement ℝ 12, SameCombinatorics maclane4Arr B) ∧
    (c1Sq golden5Arr < 2 * c2 golden5Arr ∧
      SameCombinatorics golden5Arr golden5RealArr ∧
      ¬ ∃ B : LineArrangement ℚ 14, SameCombinatorics golden5Arr B) :=
  ⟨⟨fano5_low_slope_char_two_only.{0}.2.2.1, fano5_low_slope_char_two_only.2.2.2⟩,
   ⟨nonfano3_low_slope_char_ne_two_only.{0}.2.2.1, nonfano3_low_slope_char_ne_two_only.2.2.2⟩,
   ⟨maclane4_low_slope_complex_not_real.{0}.2.2.1,
    maclane4_low_slope_complex_not_real.{0}.2.2.2.1,
    maclane4_low_slope_complex_not_real.{0}.2.2.2.2.2.1⟩,
   ⟨golden5_low_slope_real_not_rat.{0}.2.2.1,
    golden5_low_slope_real_not_rat.{0}.2.2.2.1,
    golden5_low_slope_real_not_rat.{0}.2.2.2.2.2⟩⟩

#print axioms chern_excess_identity
#print axioms slope_lowering_theorem
#print axioms fano5_low_slope_char_two_only
#print axioms nonfano3_low_slope_char_ne_two_only
#print axioms maclane4_low_slope_complex_not_real
#print axioms golden5_low_slope_real_not_rat
#print axioms urzua_2022_question6_field_separation

end UrzuaQuestion6
