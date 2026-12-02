import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Tactic

/-!
# Disproof of De Koninck and Kátai's (2015) Conjecture on `q`-Normal Numbers and Additive Functions

Reference: J.-M. De Koninck and I. Kátai,
*About an unsolved problem involving normal numbers*,
*Annales Univ. Sci. Budapest., Sect. Comp.* **44** (2015), 227–232,
DOI `10.71352/ac.44.227`.

## Problem Statement (De Koninck & Kátai 2015, p. 229)

Fix an integer base `q ≥ 2`. Let `𝒜` be the set of all real-valued additive arithmetic functions
`h : ℕ → ℝ` (`h(mn) = h(m) + h(n)` whenever `m, n ≥ 1` and `Nat.Coprime m n`).
A real number `α` is **`q`-normal** if `({q^n α})_{n ≥ 1}` is uniformly distributed modulo `1`.
Setting `z_n(h, α) = h(n) + q^n α`, De Koninck and Kátai conjectured:

> **Conjecture (p. 229).** *If `α` is a `q`-normal number, then*
> `lim_{N → ∞} sup_{h ∈ 𝒜} D(z_1(h, α), ..., z_N(h, α)) = 0.`

## Main Theorem (`de_koninck_katai_conjecture_disproved`)

We **disprove** this conjecture for **every** integer base `q ≥ 2`: there exist an irrational
`q`-normal number `α ∈ (0, 1)` and a **single fixed** additive function `h ∈ 𝒜` such that:
1. `α` is irrational and `q`-normal (with `D(q^1 α, ..., q^N α) → 0`),
2. `{h(n) + q^n α} ∈ [0, 1/q)` for every `n ≥ 1`, and
3. `D(z_1(h, α), ..., z_N(h, α)) ≥ 1 - 1/q ≥ 1/2` for every `N ≥ 1`, so
   `sup_{h' ∈ 𝒜} D(z_1(h', α), ..., z_N(h', α))` does **not** tend to `0`.
-/

open scoped BigOperators
open Filter Topology

namespace DeKoninckKataiDisproof

/-! ## Section 1: Exact Definitions and Prime-Power Algebraic Coupling -/

section Definitions

/-- Exact textbook definition of a real-valued additive arithmetic function `h ∈ 𝒜`:
`h(1) = 0` and `h(m * n) = h(m) + h(n)` for all coprime positive integers `m, n ≥ 1`. -/
def IsAdditive (h : ℕ → ℝ) : Prop :=
  h 1 = 0 ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → h (m * n) = h m + h n

/-- Discrepancy `D(y_1, ..., y_N)` of `N` real numbers modulo `1` (De Koninck & Kátai 2015, p. 227):
`sup_{0 ≤ a ≤ b ≤ 1} | (1/N) · #{1 ≤ n ≤ N : {y_n} ∈ [a, b)} - (b - a) |`. -/
noncomputable def discrepancy (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    r = |(((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) /
      (N : ℝ) - (b - a)| }

/-- Exact definition of a **`q`-normal** real number: the sequence `({q^n α})_{n ≥ 1}` is
uniformly distributed modulo `1` on every subinterval `[a, b) ⊆ [0, 1]`. -/
def IsQNormal (q : ℕ) (α : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n =>
        a ≤ Int.fract ((q : ℝ) ^ n * α) ∧ Int.fract ((q : ℝ) ^ n * α) < b)).card : ℝ) / (N : ℝ))
      atTop (nhds (b - a))

lemma discrepancy_bddAbove (y : ℕ → ℝ) (N : ℕ) :
    BddAbove { r : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      r = |(((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) /
        (N : ℝ) - (b - a)| } := by
  refine ⟨2, ?_⟩
  rintro r ⟨a, b, ha, hab, hb, rfl⟩
  have hcard : (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) ≤
      (N : ℝ) := by
    have hle : ((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card ≤
        (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at hle
    exact_mod_cast (hle.trans (by omega))
  have hdiv_le : (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) /
      (N : ℝ) ≤ 1 := by
    by_cases hN : N = 0
    · simp [hN]
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      exact (div_le_one hNpos).mpr hcard
  have hdiv_nonneg : 0 ≤ (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) /
      (N : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma le_discrepancy (y : ℕ → ℝ) (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) /
      (N : ℝ) - (b - a)| ≤ discrepancy y N :=
  le_csSup (discrepancy_bddAbove y N) ⟨a, b, ha, hab, hb, rfl⟩

lemma discrepancy_le_two (y : ℕ → ℝ) (N : ℕ) : discrepancy y N ≤ 2 := by
  unfold discrepancy
  refine csSup_le ⟨|(((Finset.Icc 1 N).filter (fun n => (0 : ℝ) ≤ Int.fract (y n) ∧
      Int.fract (y n) < 0)).card : ℝ) / (N : ℝ) - (0 - 0)|, 0, 0, le_rfl, le_rfl, by norm_num, rfl⟩ ?_
  rintro r ⟨a, b, ha, hab, hb, rfl⟩
  have hcard : (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) ≤
      (N : ℝ) := by
    have hle : ((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card ≤
        (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at hle
    exact_mod_cast (hle.trans (by omega))
  have hdiv_le : (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) /
      (N : ℝ) ≤ 1 := by
    by_cases hN : N = 0
    · simp [hN]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr hcard
  have hdiv_nonneg : 0 ≤ (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (y n) ∧ Int.fract (y n) < b)).card : ℝ) /
      (N : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Raw prime-power digit sum `∑_{p^e ∥ n} c(p^e)` associated to `c : ℕ → Fin q`. -/
def rawSum (q : ℕ) (c : ℕ → Fin q) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (c (p ^ n.factorization p)).1

lemma rawSum_one (q : ℕ) (c : ℕ → Fin q) : rawSum q c 1 = 0 := by
  simp [rawSum]

lemma rawSum_mul_coprime (q : ℕ) (c : ℕ → Fin q) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    rawSum q c (m * n) = rawSum q c m + rawSum q c n := by
  unfold rawSum
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors := Nat.primeFactors_mul hm hn
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  rw [hpf, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hnotn : p ∉ n.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hfn : n.factorization p = 0 := by
      by_contra hne
      exact hnotn (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, (Nat.Prime.dvd_iff_one_le_factorization
          (Nat.prime_of_mem_primeFactors hp) hn).mpr (Nat.pos_of_ne_zero hne), hn⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfn, add_zero]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hnotm : p ∉ m.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hfm : m.factorization p = 0 := by
      by_contra hne
      exact hnotm (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, (Nat.Prime.dvd_iff_one_le_factorization
          (Nat.prime_of_mem_primeFactors hp) hm).mpr (Nat.pos_of_ne_zero hne), hm⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfm, zero_add]

/-- The additive function `h_c(n) = (1 / q) · ∑_{p^e ∥ n} c(p^e)`. -/
noncomputable def hAdd (q : ℕ) (c : ℕ → Fin q) (n : ℕ) : ℝ :=
  (rawSum q c n : ℝ) / (q : ℝ)

theorem hAdd_isAdditive (q : ℕ) (c : ℕ → Fin q) : IsAdditive (hAdd q c) := by
  refine ⟨by simp [hAdd, rawSum_one], fun m n hm hn hcop => ?_⟩
  unfold hAdd
  rw [rawSum_mul_coprime q c (by omega) (by omega) hcop, Nat.cast_add, add_div]

/-- Base-`q` digit `d_k(c) ∈ {0, ..., q - 1}` cancelling `h_c(k)` modulo `1` for `k ≥ 1`. -/
def digit (q : ℕ) (c : ℕ → Fin q) (k : ℕ) : ℕ :=
  if k = 0 then 0 else (q - rawSum q c k % q) % q

lemma digit_lt (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Fin q) (k : ℕ) : digit q c k < q := by
  unfold digit
  split_ifs
  · omega
  · exact Nat.mod_lt _ (by omega)

lemma rawSum_add_digit_dvd (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Fin q) {k : ℕ} (hk : k ≠ 0) :
    q ∣ rawSum q c k + digit q c k := by
  simp only [digit, if_neg hk]
  have hmod : rawSum q c k % q < q := Nat.mod_lt _ (by omega)
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 : (rawSum q c k + (q - rawSum q c k % q) % q) % q =
      (rawSum q c k % q + (q - rawSum q c k % q) % q) % q := by
    rw [Nat.add_mod, Nat.mod_mod]
  have h2 : (rawSum q c k % q + (q - rawSum q c k % q)) % q =
      (rawSum q c k % q + (q - rawSum q c k % q) % q) % q := by
    rw [Nat.add_mod (rawSum q c k % q), Nat.mod_mod]
  rw [h1, ← h2]
  have hsum : rawSum q c k % q + (q - rawSum q c k % q) = q := by omega
  rw [hsum, Nat.mod_self]

/-- Base-`q` real number `α(c) = ∑_{k=0}^∞ d_k(c) / q^{k + 1} ∈ [0, 1]`. -/
noncomputable def alpha (q : ℕ) (c : ℕ → Fin q) : ℝ :=
  ∑' k : ℕ, (digit q c k : ℝ) / (q : ℝ) ^ (k + 1)

/-- Tail series after shifting by `q^n`: `tail(c, n) = ∑_{j=0}^∞ d_{n + j + 1}(c) / q^{j + 2}`. -/
noncomputable def alphaTail (q : ℕ) (c : ℕ → Fin q) (n : ℕ) : ℝ :=
  ∑' j : ℕ, (digit q c (n + j + 1) : ℝ) / (q : ℝ) ^ (j + 2)

lemma summable_q_inv_pow (q : ℕ) (hq : 2 ≤ q) :
    Summable (fun k : ℕ => ((1 : ℝ) / (q : ℝ)) ^ k) := by
  apply summable_geometric_of_lt_one (by positivity)
  rw [div_lt_one (by exact_mod_cast (by omega : 0 < q))]
  exact_mod_cast (by omega : 1 < q)

lemma summable_alpha_terms (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Fin q) :
    Summable (fun k : ℕ => (digit q c k : ℝ) / (q : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_q_inv_pow q hq).mul_left ((q : ℝ) * ((1 : ℝ) / (q : ℝ))))
  have hlt : (digit q c k : ℝ) ≤ (q : ℝ) := by exact_mod_cast (digit_lt q hq c k).le
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [pow_succ, ← div_div, div_pow, one_pow]
  have hstep : (digit q c k : ℝ) / (q : ℝ) ^ k / (q : ℝ) ≤ (q : ℝ) / (q : ℝ) ^ k / (q : ℝ) := by
    gcongr
  calc
    (digit q c k : ℝ) / (q : ℝ) ^ k / (q : ℝ)
        ≤ (q : ℝ) / (q : ℝ) ^ k / (q : ℝ) := hstep
    _ = (q : ℝ) * (1 / (q : ℝ)) * (1 / (q : ℝ) ^ k) := by field_simp

lemma summable_alphaTail_terms (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Fin q) (n : ℕ) :
    Summable (fun j : ℕ => (digit q c (n + j + 1) : ℝ) / (q : ℝ) ^ (j + 2)) := by
  have hshift := (summable_alpha_terms q hq c).comp_injective
    (fun a b (h : a + (n + 1) = b + (n + 1)) => by omega)
  have hmul := hshift.mul_left ((q : ℝ) ^ n)
  refine hmul.congr fun j => ?_
  dsimp only [Function.comp_apply]
  have hqpos : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hidx : j + (n + 1) = n + j + 1 := by omega
  have hpow : (q : ℝ) ^ (j + (n + 1) + 1) = (q : ℝ) ^ n * (q : ℝ) ^ (j + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, hidx]
  field_simp

lemma alphaTail_nonneg (q : ℕ) (c : ℕ → Fin q) (n : ℕ) : 0 ≤ alphaTail q c n :=
  tsum_nonneg fun _ => by positivity

lemma alphaTail_lt_inv_q (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Fin q) (n : ℕ)
    (hex : ∃ j : ℕ, digit q c (n + j + 1) < q - 1) :
    alphaTail q c n < 1 / (q : ℝ) := by
  rcases hex with ⟨j₀, hj₀⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hgeom_sum : ∑' j : ℕ, ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ (j + 2) = 1 / (q : ℝ) := by
    have hrew : (fun j : ℕ => ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ (j + 2)) =
        fun j => (((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ)) ^ j := by
      ext j
      rw [div_pow, one_pow, pow_add]
      field_simp
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
      (by rw [div_lt_one hqpos]; exact_mod_cast (by omega : 1 < q))]
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hq1]
    have hne : (q : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
      linarith
    field_simp
  have hsumm_ub : Summable (fun j : ℕ => ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ (j + 2)) := by
    have hrew : (fun j : ℕ => ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ (j + 2)) =
        fun j => (((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ)) ^ j := by
      ext j; rw [div_pow, one_pow, pow_add]; field_simp
    rw [hrew]
    exact (summable_q_inv_pow q hq).mul_left _
  rw [← hgeom_sum]
  exact (summable_alphaTail_terms q hq c n).tsum_lt_tsum (i := j₀)
    (fun j => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_sub_one_of_lt (digit_lt q hq c _)) (by positivity))
    (div_lt_div_of_pos_right (by exact_mod_cast hj₀) (by positivity))
    hsumm_ub

lemma q_pow_mul_alpha_eq (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Fin q) (n : ℕ) :
    ∃ m : ℤ, (q : ℝ) ^ n * alpha q c = (m : ℝ) + (digit q c n : ℝ) / (q : ℝ) + alphaTail q c n := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hsplit := (summable_alpha_terms q hq c).sum_add_tsum_nat_add (n + 1)
  have h1 : (q : ℝ) ^ n * alpha q c =
      (q : ℝ) ^ n * (∑ k ∈ Finset.range (n + 1), (digit q c k : ℝ) / (q : ℝ) ^ (k + 1)) +
      (q : ℝ) ^ n * (∑' j : ℕ, (digit q c (j + (n + 1)) : ℝ) / (q : ℝ) ^ (j + (n + 1) + 1)) := by
    unfold alpha; rw [← hsplit, mul_add]
  have htail : (q : ℝ) ^ n * (∑' j : ℕ, (digit q c (j + (n + 1)) : ℝ) / (q : ℝ) ^ (j + (n + 1) + 1)) =
      alphaTail q c n := by
    rw [← tsum_mul_left]
    unfold alphaTail
    refine tsum_congr fun j => ?_
    have hidx : j + (n + 1) = n + j + 1 := by omega
    have hpow : (q : ℝ) ^ (j + (n + 1) + 1) = (q : ℝ) ^ n * (q : ℝ) ^ (j + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, hidx]
    field_simp
  rw [Finset.sum_range_succ, mul_add] at h1
  have hmid : (q : ℝ) ^ n * ((digit q c n : ℝ) / (q : ℝ) ^ (n + 1)) = (digit q c n : ℝ) / (q : ℝ) := by
    rw [pow_succ]; field_simp
  let mNat : ℕ := ∑ k ∈ Finset.range n, digit q c k * q ^ (n - 1 - k)
  have hfront : (q : ℝ) ^ n * (∑ k ∈ Finset.range n, (digit q c k : ℝ) / (q : ℝ) ^ (k + 1)) =
      (mNat : ℝ) := by
    rw [Finset.mul_sum]
    simp only [mNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (k + 1) * (q : ℝ) ^ (n - 1 - k) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp
  refine ⟨(mNat : ℤ), ?_⟩
  rw [h1, hfront, hmid, htail]
  push_cast
  ring

/-- **Exact Fractional-Part Collapse:** If `d` has a digit `< q - 1` beyond position `n`,
then `{h_c(n) + q^n · α(c)} = alphaTail(c, n) ∈ [0, 1/q)`. -/
lemma fract_z_eq_tail (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Fin q) {n : ℕ} (hn : n ≠ 0)
    (hex : ∃ j : ℕ, digit q c (n + j + 1) < q - 1) :
    Int.fract (hAdd q c n + (q : ℝ) ^ n * alpha q c) = alphaTail q c n := by
  rcases q_pow_mul_alpha_eq q hq c n with ⟨m, hm⟩
  rcases rawSum_add_digit_dvd q hq c hn with ⟨t, ht⟩
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hcancel : hAdd q c n + (digit q c n : ℝ) / (q : ℝ) = (t : ℝ) := by
    unfold hAdd
    rw [← add_div, ← Nat.cast_add, ht, Nat.cast_mul]
    field_simp
  have hsum : hAdd q c n + (q : ℝ) ^ n * alpha q c = alphaTail q c n + ((m + (t : ℤ) : ℤ) : ℝ) := by
    rw [hm]
    push_cast
    linarith
  rw [hsum, Int.fract_add_intCast, Int.fract_eq_self]
  have hlt := alphaTail_lt_inv_q q hq c n hex
  have hqgt1 : (1 : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < q))]
    exact_mod_cast (by omega : 1 ≤ q)
  exact ⟨alphaTail_nonneg q c n, lt_of_lt_of_le hlt hqgt1⟩

/-- **Persistent Discrepancy Lower Bound:** Whenever `d` is not eventually `q - 1`,
for EVERY `N ≥ 1`, `D(z_1(h_c, α_c), ..., z_N(h_c, α_c)) ≥ 1 - 1 / q`. -/
theorem discrepancy_z_ge (q : ℕ) (hq : 2 ≤ q) (c : ℕ → Fin q)
    (hinf : ∀ n : ℕ, ∃ j : ℕ, digit q c (n + j + 1) < q - 1)
    {N : ℕ} (hN : 1 ≤ N) :
    1 - 1 / (q : ℝ) ≤ discrepancy (fun n => hAdd q c n + (q : ℝ) ^ n * alpha q c) N := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hinv_le : 1 / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast (by omega : 1 ≤ q))
  have hbound := le_discrepancy (fun n => hAdd q c n + (q : ℝ) ^ n * alpha q c) N
    (a := 0) (b := 1 / (q : ℝ)) le_rfl (by positivity) hinv_le
  have hall : (Finset.Icc 1 N).filter (fun n =>
      0 ≤ Int.fract (hAdd q c n + (q : ℝ) ^ n * alpha q c) ∧
      Int.fract (hAdd q c n + (q : ℝ) ^ n * alpha q c) < 1 / (q : ℝ)) = Finset.Icc 1 N := by
    rw [Finset.filter_eq_self]
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [fract_z_eq_tail q hq c hn0 (hinf n)]
    exact ⟨alphaTail_nonneg q c n, alphaTail_lt_inv_q q hq c n (hinf n)⟩
  rw [hall, Nat.card_Icc] at hbound
  have hNsub : N + 1 - 1 = N := by omega
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [hNsub, div_self hNne, sub_zero] at hbound
  have hnonneg : 0 ≤ 1 - 1 / (q : ℝ) := by linarith
  rwa [abs_of_nonneg hnonneg] at hbound

end Definitions

/-! ## Section 2: Root-of-Unity Orthogonality & Exact Finite Second-Moment Identity -/

section SecondMoment

/-- Primitive `q`-th root of unity `ζ_q = exp(2πi / q)`. -/
noncomputable def zeta (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

lemma zeta_zpow (q : ℕ) (k : ℤ) :
    (zeta q) ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ))) := by
  unfold zeta
  rw [← Complex.exp_int_mul]

lemma norm_zeta_zpow (q : ℕ) (k : ℤ) : ‖(zeta q) ^ k‖ = 1 := by
  rw [zeta_zpow]
  have harg : (k : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) =
      (((k : ℝ) * (2 * Real.pi) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma star_zeta_zpow (q : ℕ) (k : ℤ) :
    star ((zeta q) ^ k) = (zeta q) ^ (-k) := by
  rw [zeta_zpow, zeta_zpow, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

lemma zeta_zpow_eq_one_iff (q : ℕ) (hq : 2 ≤ q) (k : ℤ) :
    (zeta q) ^ k = 1 ↔ (q : ℤ) ∣ k := by
  rw [zeta_zpow, Complex.exp_eq_one_iff]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  constructor
  · rintro ⟨m, hm⟩
    have h1 : (k : ℂ) = (m : ℂ) * (q : ℂ) := by
      have hmul : (k : ℂ) * (2 * Real.pi * Complex.I) = (m : ℂ) * (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have := congrArg (· * (q : ℂ)) hm
        field_simp at this ⊢
        linear_combination this
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) hmul
    refine ⟨m, ?_⟩
    have h2 : (k : ℂ) = ((q * m : ℤ) : ℂ) := by push_cast; rw [h1]; ring
    exact Int.cast_injective h2
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp

lemma zeta_zpow_q_eq_one (q : ℕ) (hq : 2 ≤ q) : (zeta q) ^ (q : ℤ) = 1 :=
  (zeta_zpow_eq_one_iff q hq (q : ℤ)).mpr dvd_rfl

lemma zeta_zpow_mod_eq (q : ℕ) (hq : 2 ≤ q) (a b : ℤ) (h : (q : ℤ) ∣ a - b) :
    (zeta q) ^ a = (zeta q) ^ b := by
  have h1 : (zeta q) ^ (a - b) = 1 := (zeta_zpow_eq_one_iff q hq (a - b)).mpr h
  calc
    (zeta q) ^ a = (zeta q) ^ (a - b + b) := by ring_nf
    _ = (zeta q) ^ (a - b) * (zeta q) ^ b := zpow_add₀ (Complex.exp_ne_zero _) (a - b) b
    _ = (zeta q) ^ b := by rw [h1, one_mul]

/-- Exact finite character orthogonality over `Fin q`. -/
lemma sum_fin_zeta_zpow (q : ℕ) (hq : 2 ≤ q) (k : ℤ) :
    (∑ a : Fin q, (zeta q) ^ (k * (a.1 : ℤ))) = if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hne0 : zeta q ≠ 0 := Complex.exp_ne_zero _
  by_cases hdvd : (q : ℤ) ∣ k
  · rw [if_pos hdvd]
    have h1 : ∀ a : Fin q, (zeta q) ^ (k * (a.1 : ℤ)) = 1 := fun a =>
      (zeta_zpow_eq_one_iff q hq _).mpr (dvd_mul_of_dvd_left hdvd _)
    simp [h1]
  · rw [if_neg hdvd]
    let w : ℂ := (zeta q) ^ k
    have hw_ne1 : w ≠ 1 := fun h => hdvd ((zeta_zpow_eq_one_iff q hq k).mp h)
    have hw_pow : w ^ q = 1 := by
      dsimp [w]
      rw [← zpow_natCast, ← zpow_mul]
      exact (zeta_zpow_eq_one_iff q hq _).mpr (dvd_mul_left _ _)
    have hsum_eq : (∑ a : Fin q, (zeta q) ^ (k * (a.1 : ℤ))) = ∑ a ∈ Finset.range q, w ^ a := by
      rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (zeta q) ^ (k * (a : ℤ)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [w]
      rw [zpow_mul, zpow_natCast]
    rw [hsum_eq]
    have hgeom : (w - 1) * (∑ a ∈ Finset.range q, w ^ a) = w ^ q - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hw_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne1)

/-- Multiplicative block character `χ_t(c, n) = ∏_{j < L} ζ_q^{-t_j · rawSum(c, n + j)}`. -/
noncomputable def charTerm {L : ℕ} (q : ℕ) (t : Fin L → Fin q) (c : ℕ → Fin q) (n : ℕ) : ℂ :=
  ∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * (rawSum q c (n + j.1) : ℤ))

/-- Equivalence with the base-`q` digits: `χ_t(c, n) = ∏_{j < L} ζ_q^{t_j · digit(c, n + j)}` for `n ≥ 1`. -/
lemma charTerm_eq_digit_prod {L : ℕ} (q : ℕ) (hq : 2 ≤ q) (t : Fin L → Fin q) (c : ℕ → Fin q)
    {n : ℕ} (hn : 1 ≤ n) :
    charTerm q t c n = ∏ j : Fin L, (zeta q) ^ (((t j).1 : ℤ) * (digit q c (n + j.1) : ℤ)) := by
  unfold charTerm
  refine Finset.prod_congr rfl fun j _ => ?_
  apply zeta_zpow_mod_eq q hq
  have hne : n + j.1 ≠ 0 := by omega
  rcases rawSum_add_digit_dvd q hq c hne with ⟨u, hu⟩
  refine ⟨-((t j).1 : ℤ) * (u : ℤ), ?_⟩
  have huZ : (rawSum q c (n + j.1) : ℤ) + (digit q c (n + j.1) : ℤ) = (q : ℤ) * (u : ℤ) := by
    exact_mod_cast hu
  linear_combination -((t j).1 : ℤ) * huZ

lemma norm_charTerm {L : ℕ} (q : ℕ) (t : Fin L → Fin q) (c : ℕ → Fin q) (n : ℕ) :
    ‖charTerm q t c n‖ = 1 := by
  unfold charTerm
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => norm_zeta_zpow q _

/-- Partial character sum `S_t(N, c) = ∑_{n=1}^N χ_t(c, n)`. -/
noncomputable def charSum {L : ℕ} (q : ℕ) (t : Fin L → Fin q) (N : ℕ) (c : ℕ → Fin q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, charTerm q t c n

/-- Extend a finite assignment `f : Fin M → Fin q` by `0` outside `Fin M`. -/
def extendFin {M q : ℕ} (hq : 2 ≤ q) (f : Fin M → Fin q) : ℕ → Fin q :=
  fun k => if hk : k < M then f ⟨k, hk⟩ else ⟨0, by omega⟩

/-- Net exponent of `c(k)` inside `χ_t(c, m) · conj(χ_t(c, n))`. -/
def netExp {L : ℕ} (q : ℕ) (t : Fin L → Fin q) (m n k : ℕ) : ℤ :=
  (∑ j : Fin L, if ∃ p ∈ (n + j.1).primeFactors, p ^ (n + j.1).factorization p = k
      then ((t j).1 : ℤ) else 0) -
  (∑ j : Fin L, if ∃ p ∈ (m + j.1).primeFactors, p ^ (m + j.1).factorization p = k
      then ((t j).1 : ℤ) else 0)

lemma prime_power_unique {p₁ p₂ e₁ e₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) (heq : p₁ ^ e₁ = p₂ ^ e₂) : p₁ = p₂ := by
  have hdvd : p₁ ∣ p₂ ^ e₂ := heq ▸ dvd_pow_self p₁ (by omega)
  have hdvd2 : p₁ ∣ p₂ := hp₁.dvd_of_dvd_pow hdvd
  exact (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd2

lemma primePower_lt_bound {x p M : ℕ} (hx1 : 1 ≤ x) (hxM : x < M) (hp : p ∈ x.primeFactors) :
    p ^ x.factorization p < M := by
  have hdvd : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
  have hle : p ^ x.factorization p ≤ x := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Helper: `z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ (f i)` for nonzero `z : ℂ`. -/
lemma zpow_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {z : ℂ} (hz : z ≠ 0) (f : ι → ℤ) :
    z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hz, ih]

/-- Factor `χ_t(extendFin f, m) · conj(χ_t(extendFin f, n))` over `k : Fin M`. -/
lemma charTerm_mul_conj_eq_prod {L M q : ℕ} (hq : 2 ≤ q) (t : Fin L → Fin q)
    (f : Fin M → Fin q) {m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hmM : m + L ≤ M) (hnM : n + L ≤ M) :
    charTerm q t (extendFin hq f) m * star (charTerm q t (extendFin hq f) n) =
      ∏ k : Fin M, (zeta q) ^ (netExp q t m n k.1 * ((f k).1 : ℤ)) := by
  have hne0 : zeta q ≠ 0 := Complex.exp_ne_zero _
  -- Rewrite a single charTerm as a product over k : Fin M
  have hsingle : ∀ (x : ℕ), 1 ≤ x → x + L ≤ M →
      ∀ (sgn : ℤ),
      (∏ j : Fin L, (zeta q) ^ (sgn * ((t j).1 : ℤ) * (rawSum q (extendFin hq f) (x + j.1) : ℤ))) =
      ∏ k : Fin M, (zeta q) ^ (sgn * (∑ j : Fin L,
        if ∃ p ∈ (x + j.1).primeFactors, p ^ (x + j.1).factorization p = k.1
        then ((t j).1 : ℤ) else 0) * ((f k).1 : ℤ)) := by
    intro x hx1 hxM sgn
    have hinner : ∀ j : Fin L,
        (zeta q) ^ (sgn * ((t j).1 : ℤ) * (rawSum q (extendFin hq f) (x + j.1) : ℤ)) =
        ∏ k : Fin M, (zeta q) ^ (sgn *
          (if ∃ p ∈ (x + j.1).primeFactors, p ^ (x + j.1).factorization p = k.1
           then ((t j).1 : ℤ) else 0) * ((f k).1 : ℤ)) := by
      intro j
      unfold rawSum
      rw [Nat.cast_sum, Finset.mul_sum]
      have hprod_p : (zeta q) ^ (∑ p ∈ (x + j.1).primeFactors,
            sgn * ((t j).1 : ℤ) * ((extendFin hq f (p ^ (x + j.1).factorization p)).1 : ℤ)) =
          ∏ p ∈ (x + j.1).primeFactors,
            (zeta q) ^ (sgn * ((t j).1 : ℤ) * ((extendFin hq f (p ^ (x + j.1).factorization p)).1 : ℤ)) :=
        zpow_finset_sum _ hne0 _
      rw [hprod_p]
      -- Match each p ∈ (x + j.1).primeFactors with its unique k = p ^ factorization ∈ Fin M
      let emb : ℕ → Fin M := fun p =>
        if hp : p ∈ (x + j.1).primeFactors then
          ⟨p ^ (x + j.1).factorization p, primePower_lt_bound (by omega) (by have := j.2; omega) hp⟩
        else ⟨0, by have := j.2; omega⟩
      have hinj : Set.InjOn emb ((x + j.1).primeFactors : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe] at hp₁ hp₂
        simp only [emb, dif_pos hp₁, dif_pos hp₂, Fin.mk.injEq] at heq
        have hprime1 := Nat.prime_of_mem_primeFactors hp₁
        have hprime2 := Nat.prime_of_mem_primeFactors hp₂
        have he1 : 1 ≤ (x + j.1).factorization p₁ :=
          (hprime1.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp₁)
        have he2 : 1 ≤ (x + j.1).factorization p₂ :=
          (hprime2.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp₂)
        exact prime_power_unique hprime1 hprime2 he1 he2 heq
      symm
      rw [← Finset.prod_subset (Finset.subset_univ ((x + j.1).primeFactors.image emb))]
      · rw [Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hlt : p ^ (x + j.1).factorization p < M :=
          primePower_lt_bound (by omega) (by have := j.2; omega) hp
        simp only [emb, dif_pos hp, extendFin, dif_pos hlt]
        rw [if_pos ⟨p, hp, rfl⟩]
      · intro k _ hk_not
        have hno : ¬ ∃ p ∈ (x + j.1).primeFactors, p ^ (x + j.1).factorization p = k.1 := by
          rintro ⟨p, hp, hpk⟩
          apply hk_not
          refine Finset.mem_image.mpr ⟨p, hp, Fin.ext ?_⟩
          dsimp [emb]; rw [dif_pos hp]; exact hpk
        simp [if_neg hno, mul_zero, zero_mul]
    simp_rw [hinner]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_finset_sum _ hne0]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
  -- Combine m (sgn = -1) and conj n (sgn = +1)
  have hm_eq := hsingle m hm1 hmM (-1)
  have hn_eq := hsingle n hn1 hnM 1
  have hcm : charTerm q t (extendFin hq f) m =
      ∏ k : Fin M, (zeta q) ^ ((-1) * (∑ j : Fin L,
        if ∃ p ∈ (m + j.1).primeFactors, p ^ (m + j.1).factorization p = k.1
        then ((t j).1 : ℤ) else 0) * ((f k).1 : ℤ)) := by
    unfold charTerm
    rw [← hm_eq]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; ring
  have hcn : star (charTerm q t (extendFin hq f) n) =
      ∏ k : Fin M, (zeta q) ^ ((1 : ℤ) * (∑ j : Fin L,
        if ∃ p ∈ (n + j.1).primeFactors, p ^ (n + j.1).factorization p = k.1
        then ((t j).1 : ℤ) else 0) * ((f k).1 : ℤ)) := by
    unfold charTerm
    rw [star_prod, ← hn_eq]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [star_zeta_zpow]
    congr 1; ring
  rw [hcm, hcn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← zpow_add₀ hne0]
  congr 1
  unfold netExp
  ring

/-- **Theorem 2.1 (Exact Finite Second-Moment Identity):**
Averaging `‖charSum q t N (extendFin f)‖²` over ALL `f : Fin M → Fin q` (`M ≥ N + L`) equals
`q^M` times the number of surviving pairs `(m, n) ∈ [1, N]²` where `q ∣ netExp q t m n k`
for every `k < M`. -/
theorem sum_norm_sq_charSum_eq {L M q : ℕ} (hq : 2 ≤ q) (t : Fin L → Fin q)
    (N : ℕ) (hNM : N + L ≤ M) :
    (∑ f : Fin M → Fin q, ‖charSum q t N (extendFin hq f)‖ ^ 2) =
      (q : ℝ) ^ M *
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun p => ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1)).card : ℝ) := by
  -- Work in ℂ via ‖z‖^2 = (z * conj z).re, then take real parts
  have hcomplex :
      (∑ f : Fin M → Fin q, charSum q t N (extendFin hq f) * star (charSum q t N (extendFin hq f))) =
      ((q : ℂ) ^ M) *
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun p => ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1)).card : ℂ) := by
    -- Expand |∑_n χ(n)|^2 = ∑_m ∑_n χ(m) conj(χ(n))
    have hexpand : ∀ f : Fin M → Fin q,
        charSum q t N (extendFin hq f) * star (charSum q t N (extendFin hq f)) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          charTerm q t (extendFin hq f) p.1 * star (charTerm q t (extendFin hq f) p.2) := by
      intro f
      unfold charSum
      rw [star_sum, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    -- Evaluate inner sum over f : Fin M → Fin q using Fintype.prod_sum and sum_fin_zeta_zpow
    have hinner : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        (∑ f : Fin M → Fin q,
          charTerm q t (extendFin hq f) p.1 * star (charTerm q t (extendFin hq f) p.2)) =
        if ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1 then (q : ℂ) ^ M else 0 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hm, hn⟩
      have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hm).1
      have hmN : p.1 ≤ N := (Finset.mem_Icc.mp hm).2
      have hn1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hn).1
      have hnN : p.2 ≤ N := (Finset.mem_Icc.mp hn).2
      have hfac : (∑ f : Fin M → Fin q,
          charTerm q t (extendFin hq f) p.1 * star (charTerm q t (extendFin hq f) p.2)) =
          ∑ f : Fin M → Fin q, ∏ k : Fin M, (zeta q) ^ (netExp q t p.1 p.2 k.1 * ((f k).1 : ℤ)) :=
        Finset.sum_congr rfl fun f _ =>
          charTerm_mul_conj_eq_prod hq t f hm1 hn1 (by omega) (by omega)
      rw [hfac, ← Fintype.prod_sum (fun (k : Fin M) (a : Fin q) =>
        (zeta q) ^ (netExp q t p.1 p.2 k.1 * (a.1 : ℤ)))]
      simp_rw [sum_fin_zeta_zpow q hq]
      by_cases hall : ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1
      · rw [if_pos hall]
        have : ∀ k : Fin M, (if (q : ℤ) ∣ netExp q t p.1 p.2 k.1 then (q : ℂ) else 0) = (q : ℂ) :=
          fun k => if_pos (hall k)
        simp [this]
      · rw [if_neg hall]
        push_neg at hall
        rcases hall with ⟨k₀, hk₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (if_neg hk₀)
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Take real parts of hcomplex
  have hre := congrArg Complex.re hcomplex
  have hlhs : (∑ f : Fin M → Fin q,
      charSum q t N (extendFin hq f) * star (charSum q t N (extendFin hq f))).re =
      ∑ f : Fin M → Fin q, ‖charSum q t N (extendFin hq f)‖ ^ 2 := by
    change Complex.reAddGroupHom (∑ f : Fin M → Fin q,
      charSum q t N (extendFin hq f) * star (charSum q t N (extendFin hq f))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    change (charSum q t N (extendFin hq f) * star (charSum q t N (extendFin hq f))).re = _
    have hmul : charSum q t N (extendFin hq f) * star (charSum q t N (extendFin hq f)) =
        ((‖charSum q t N (extendFin hq f)‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.ofReal_re]
  rw [hlhs] at hre
  have hrhs : (((q : ℂ) ^ M) *
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        (fun p => ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1)).card : ℂ)).re =
      (q : ℝ) ^ M *
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun p => ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1)).card : ℝ) := by
    have hcast : ((q : ℂ) ^ M) *
        (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun p => ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1)).card : ℂ) =
        (((q : ℝ) ^ M *
          (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
            (fun p => ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1)).card : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  exact hre.trans hrhs

/-- **Large Prime Killing Lemma:** If `(t s).1 ≠ 0` and `m + s.1` has a prime factor `p > L`,
then any surviving pair `(m, n)` must satisfy `∃ j : Fin L, p ∣ n + j.1`. -/
lemma surviving_pair_dvd_of_large_prime {L M q : ℕ} (hq : 2 ≤ q) (t : Fin L → Fin q)
    (s : Fin L) (hts : (t s).1 ≠ 0) {m n p : ℕ}
    (hm1 : 1 ≤ m) (hmM : m + L ≤ M)
    (hp : p ∈ (m + s.1).primeFactors) (hpL : L < p)
    (hsurv : ∀ k : Fin M, (q : ℤ) ∣ netExp q t m n k.1) :
    ∃ j : Fin L, p ∣ n + j.1 := by
  by_contra hno
  push_neg at hno
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdvd_ms : p ∣ m + s.1 := Nat.dvd_of_mem_primeFactors hp
  have he_pos : 1 ≤ (m + s.1).factorization p :=
    (hprime.dvd_iff_one_le_factorization (by omega)).mp hpdvd_ms
  let kVal : ℕ := p ^ (m + s.1).factorization p
  have hk_lt : kVal < M := primePower_lt_bound (by omega) (by have := s.2; omega) hp
  have hdiv := hsurv ⟨kVal, hk_lt⟩
  -- In the n-sum, NO j satisfies ∃ p' ∈ (n + j.1).primeFactors, p' ^ e' = kVal (since p ∤ n + j.1)
  have hnsum : (∑ j : Fin L, if ∃ p' ∈ (n + j.1).primeFactors,
      p' ^ (n + j.1).factorization p' = kVal then ((t j).1 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨p', hp', hpeq⟩
    have hprime' := Nat.prime_of_mem_primeFactors hp'
    have hpdvd' : p' ∣ n + j.1 := Nat.dvd_of_mem_primeFactors hp'
    have he' : 1 ≤ (n + j.1).factorization p' :=
      (hprime'.dvd_iff_one_le_factorization (by
        intro hz; simp [hz] at hp')).mp hpdvd'
    have hp_eq : p' = p := prime_power_unique hprime' hprime he' he_pos hpeq
    exact hno j (hp_eq ▸ hpdvd')
  -- In the m-sum, ONLY j = s matches (since p > L cannot divide m + j.1 for j ≠ s)
  have hmsum : (∑ j : Fin L, if ∃ p' ∈ (m + j.1).primeFactors,
      p' ^ (m + j.1).factorization p' = kVal then ((t j).1 : ℤ) else 0) = ((t s).1 : ℤ) := by
    rw [Finset.sum_eq_single s]
    · exact if_pos ⟨p, hp, rfl⟩
    · intro j _ hjs
      rw [if_neg]
      rintro ⟨p', hp', hpeq⟩
      have hprime' := Nat.prime_of_mem_primeFactors hp'
      have hpdvd' : p' ∣ m + j.1 := Nat.dvd_of_mem_primeFactors hp'
      have he' : 1 ≤ (m + j.1).factorization p' :=
        (hprime'.dvd_iff_one_le_factorization (by omega)).mp hpdvd'
      have hp_eq : p' = p := prime_power_unique hprime' hprime he' he_pos hpeq
      have hpdvd_mj : p ∣ m + j.1 := hp_eq ▸ hpdvd'
      have hne_val : j.1 ≠ s.1 := fun h => hjs (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hdiff : p ∣ s.1 - j.1 := by
          have : (m + s.1) - (m + j.1) = s.1 - j.1 := by omega
          rw [← this]; exact Nat.dvd_sub hpdvd_ms hpdvd_mj
        have hle := Nat.le_of_dvd (by omega) hdiff
        have := s.2; omega
      · have hdiff : p ∣ j.1 - s.1 := by
          have : (m + j.1) - (m + s.1) = j.1 - s.1 := by omega
          rw [← this]; exact Nat.dvd_sub hpdvd_mj hpdvd_ms
        have hle := Nat.le_of_dvd (by omega) hdiff
        have := j.2; omega
    · intro h; exact absurd (Finset.mem_univ s) h
  unfold netExp at hdiv
  rw [hnsum, hmsum, zero_sub] at hdiv
  have hdiv_pos : (q : ℤ) ∣ ((t s).1 : ℤ) := dvd_neg.mp hdiv
  have hdiv_nat : q ∣ (t s).1 := Int.ofNat_dvd.mp hdiv_pos
  have hle : q ≤ (t s).1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hts) hdiv_nat
  have hlt : (t s).1 < q := (t s).2
  omega

end SecondMoment

/-! ## Section 3: Elementary Rankin Smooth-Number Bound & Uniform Second-Moment Estimate -/

section RankinBound

/-- Elementary telescoping bound `∑_{k=1}^K 1/√k ≤ 2 √K`. -/
lemma sum_inv_sqrt_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hs1_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsn_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hle_s : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
      have hdiff_sq : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      have hsum_le : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by linarith
      have hsum_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by linarith
      have hdiv_le : (1 : ℝ) / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
          Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hhalf : (1 : ℝ) / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) =
          (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) / 2 := by ring
      linarith
    linarith

/-- Elementary inequality `(1 - 1/√p)⁻¹ ≤ exp(4 / √p)` for every prime `p ≥ 2`. -/
lemma inv_one_sub_inv_sqrt_le_exp {p : ℕ} (hp : 2 ≤ p) :
    (1 - (1 : ℝ) / Real.sqrt (p : ℝ))⁻¹ ≤ Real.exp (4 / Real.sqrt (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsp_ge : (4 : ℝ) / 3 ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    apply Real.sqrt_le_sqrt
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hx_le : (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 3 / 4 := by
    rw [div_le_iff₀ hsp_pos]; linarith
  have hden_pos : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt (p : ℝ) := by linarith
  have h1 : (1 - (1 : ℝ) / Real.sqrt (p : ℝ))⁻¹ ≤ 1 + 4 / Real.sqrt (p : ℝ) := by
    rw [inv_le_iff_one_le_mul₀' (by linarith)]
    have hmul : (1 - (1 : ℝ) / Real.sqrt (p : ℝ)) * (1 + 4 / Real.sqrt (p : ℝ)) =
        1 + (1 / Real.sqrt (p : ℝ)) * (4 * (1 - 1 / Real.sqrt (p : ℝ)) - 1) := by ring
    rw [hmul]
    have hpos_term : 0 ≤ (1 / Real.sqrt (p : ℝ)) * (4 * (1 - 1 / Real.sqrt (p : ℝ)) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp (4 / Real.sqrt (p : ℝ)))

/-- **Rankin Smooth-Number Bound:** The number of `K`-smooth integers in `[1, B]` is at most
`√B · exp(8 √K)`. -/
theorem card_smooth_le_rankin (B K : ℕ) :
    (((Finset.Icc 1 B).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ) ≤
      Real.sqrt (B : ℝ) * Real.exp (8 * Real.sqrt (K : ℝ)) := by
  by_cases hB : B = 0
  · subst hB; simp
  set Smooth := (Finset.Icc 1 B).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)
  set PrimesK := (Finset.Icc 1 K).filter Nat.Prime
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
  -- Step 1: |Smooth| ≤ √B · ∑_{x ∈ Smooth} 1/√x
  have hstep1 : (Smooth.card : ℝ) ≤ Real.sqrt (B : ℝ) * ∑ x ∈ Smooth, (1 : ℝ) / Real.sqrt (x : ℝ) := by
    rw [Finset.mul_sum]
    have h1 : (Smooth.card : ℝ) = ∑ _x ∈ Smooth, (1 : ℝ) := by simp
    rw [h1]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    have hx_pos : (0 : ℝ) < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < x))
    rw [mul_one_div, one_le_div hx_pos]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hxIcc.2)
  -- Step 2: ∑_{x ∈ Smooth} 1/√x ≤ ∏_{p ∈ PrimesK} (1 - 1/√p)⁻¹ via exponent injection
  have hstep2 : (∑ x ∈ Smooth, (1 : ℝ) / Real.sqrt (x : ℝ)) ≤
      ∏ p ∈ PrimesK, (1 - (1 : ℝ) / Real.sqrt (p : ℝ))⁻¹ := by
    -- Inject x ∈ Smooth into e : PrimesK → Fin (B + 1) by e(p) = x.factorization p
    let toExp : ℕ → ({ p : ℕ // p ∈ PrimesK } → Fin (B + 1)) := fun x p =>
      if hx : x ∈ Smooth then
        ⟨x.factorization p.1, by
          have hxIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
          have hprime : Nat.Prime p.1 := (Finset.mem_filter.mp p.2).2
          have hpow : 2 ^ x.factorization p.1 ≤ x := by
            calc
              2 ^ x.factorization p.1 ≤ p.1 ^ x.factorization p.1 :=
                Nat.pow_le_pow_left hprime.two_le _
              _ ≤ x := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x p.1)
          have hlt : x.factorization p.1 < 2 ^ x.factorization p.1 := Nat.lt_two_pow_self
          omega⟩
      else ⟨0, Nat.succ_pos B⟩
    have hrecon : ∀ x ∈ Smooth, x = ∏ p ∈ PrimesK, p ^ x.factorization p := by
      intro x hx
      have hxIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hsm := (Finset.mem_filter.mp hx).2
      have hsub : x.primeFactors ⊆ PrimesK := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_le, hsm p hp⟩, hprime⟩
      have hfac := Nat.prod_factorization_pow_eq_self (by omega : x ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_lhs => rw [← hfac]
      refine Finset.prod_subset hsub fun p _ hpnot => ?_
      have hzero : x.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hzero, pow_zero]
    have hinj : Set.InjOn toExp (Smooth : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ Smooth := Finset.mem_coe.mp hx₁
      have hx₂' : x₂ ∈ Smooth := Finset.mem_coe.mp hx₂
      rw [hrecon x₁ hx₁', hrecon x₂ hx₂']
      refine Finset.prod_congr rfl fun p hp => ?_
      have hv := congrArg Fin.val (congrFun heq ⟨p, hp⟩)
      simp only [toExp, dif_pos hx₁', dif_pos hx₂'] at hv
      rw [hv]
    have hsqrt_pow : ∀ (a : ℝ), 0 ≤ a → ∀ k : ℕ, Real.sqrt (a ^ k) = Real.sqrt a ^ k := by
      intro a ha k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih]
    have hterm_eq : ∀ x ∈ Smooth,
        (1 : ℝ) / Real.sqrt (x : ℝ) =
        ∏ p : { p : ℕ // p ∈ PrimesK }, ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ ((toExp x p).1) := by
      intro x hx
      conv_lhs => rw [hrecon x hx]
      rw [Nat.cast_prod, Real.sqrt_prod PrimesK (fun p _ => by positivity), one_div, ← Finset.prod_inv_distrib]
      rw [← Finset.prod_attach PrimesK]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [toExp, dif_pos hx, Nat.cast_pow, hsqrt_pow _ (Nat.cast_nonneg _), one_div, inv_pow]
    have hsum_le_all : (∑ x ∈ Smooth, (1 : ℝ) / Real.sqrt (x : ℝ)) ≤
        ∑ e : ({ p : ℕ // p ∈ PrimesK } → Fin (B + 1)),
          ∏ p : { p : ℕ // p ∈ PrimesK }, ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (e p).1 := by
      calc
        (∑ x ∈ Smooth, (1 : ℝ) / Real.sqrt (x : ℝ))
            = ∑ x ∈ Smooth, ∏ p : { p : ℕ // p ∈ PrimesK },
                ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (toExp x p).1 :=
              Finset.sum_congr rfl hterm_eq
        _ = ∑ e ∈ Smooth.image toExp, ∏ p : { p : ℕ // p ∈ PrimesK },
                ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (e p).1 := by
              rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        _ ≤ ∑ e : ({ p : ℕ // p ∈ PrimesK } → Fin (B + 1)),
                ∏ p : { p : ℕ // p ∈ PrimesK }, ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (e p).1 :=
              Finset.sum_le_univ_sum_of_nonneg fun e => Finset.prod_nonneg fun _ _ => by positivity
    rw [← Fintype.prod_sum (fun (p : { p : ℕ // p ∈ PrimesK }) (a : Fin (B + 1)) =>
      ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ a.1)] at hsum_le_all
    refine hsum_le_all.trans ?_
    rw [← Finset.prod_attach PrimesK]
    have hprod_le : ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro ι s f g hf hfg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (le_trans (hf a (Finset.mem_insert_self _ _)) (hfg a (Finset.mem_insert_self _ _)))
    have hattach_univ : PrimesK.attach = (Finset.univ : Finset { p : ℕ // p ∈ PrimesK }) := by
      ext x; simp
    rw [hattach_univ]
    refine hprod_le Finset.univ _ _ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
    have hprime : Nat.Prime p.1 := (Finset.mem_filter.mp p.2).2
    have hr_nonneg : (0 : ℝ) ≤ (1 : ℝ) / Real.sqrt (p.1 : ℝ) := by positivity
    have hr_lt1 : (1 : ℝ) / Real.sqrt (p.1 : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hprime.pos))]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hprime.one_lt)
    rw [Fin.sum_univ_eq_sum_range (fun j => ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ j)]
    have hgeom : (∑ j ∈ Finset.range (B + 1), ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ j) =
        (1 - ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (B + 1)) / (1 - (1 : ℝ) / Real.sqrt (p.1 : ℝ)) := by
      rw [geom_sum_eq (ne_of_lt hr_lt1)]
      have hne : (1 : ℝ) / Real.sqrt (p.1 : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr_lt1)
      field_simp
      ring
    rw [hgeom, div_eq_mul_inv]
    have hnum_le : 1 - ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (B + 1) ≤ 1 := by
      have : 0 ≤ ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (B + 1) := by positivity
      linarith
    calc
      (1 - ((1 : ℝ) / Real.sqrt (p.1 : ℝ)) ^ (B + 1)) * (1 - (1 : ℝ) / Real.sqrt (p.1 : ℝ))⁻¹
          ≤ 1 * (1 - (1 : ℝ) / Real.sqrt (p.1 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr (by linarith))
      _ = (1 - (1 : ℝ) / Real.sqrt (p.1 : ℝ))⁻¹ := one_mul _
  -- Step 3: ∏_{p ∈ PrimesK} (1 - 1/√p)⁻¹ ≤ exp(8 √K)
  have hstep3 : (∏ p ∈ PrimesK, (1 - (1 : ℝ) / Real.sqrt (p : ℝ))⁻¹) ≤
      Real.exp (8 * Real.sqrt (K : ℝ)) := by
    have hprod_le_exp : (∏ p ∈ PrimesK, (1 - (1 : ℝ) / Real.sqrt (p : ℝ))⁻¹) ≤
        ∏ p ∈ PrimesK, Real.exp (4 / Real.sqrt (p : ℝ)) := by
      have haux : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
          ∏ p ∈ s, (1 - (1 : ℝ) / Real.sqrt (p : ℝ))⁻¹ ≤ ∏ p ∈ s, Real.exp (4 / Real.sqrt (p : ℝ)) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hpa := hs a (Finset.mem_insert_self _ _)
          have ha_nonneg : 0 ≤ (1 - (1 : ℝ) / Real.sqrt (a : ℝ))⁻¹ := inv_nonneg.mpr (by
            have : (1 : ℝ) / Real.sqrt (a : ℝ) ≤ 1 :=
              (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hpa.pos))).mpr
                (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hpa.one_le))
            linarith)
          exact mul_le_mul (inv_one_sub_inv_sqrt_le_exp hpa.two_le)
            (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
            (Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by
              have hpp := hs p (Finset.mem_insert_of_mem hp)
              have : (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 1 :=
                (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hpp.pos))).mpr
                  (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hpp.one_le))
              linarith))
            (le_of_lt (Real.exp_pos _))
      exact haux PrimesK fun p hp => (Finset.mem_filter.mp hp).2
    calc
      (∏ p ∈ PrimesK, (1 - (1 : ℝ) / Real.sqrt (p : ℝ))⁻¹)
          ≤ ∏ p ∈ PrimesK, Real.exp (4 / Real.sqrt (p : ℝ)) := hprod_le_exp
      _ = Real.exp (∑ p ∈ PrimesK, 4 / Real.sqrt (p : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (4 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / Real.sqrt (k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hsub : PrimesK ⊆ Finset.Icc 1 K := Finset.filter_subset _ _
            have h4 : (∑ p ∈ PrimesK, 4 / Real.sqrt (p : ℝ)) =
                4 * ∑ p ∈ PrimesK, (1 : ℝ) / Real.sqrt (p : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
            rw [h4]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
              (by norm_num)
      _ ≤ Real.exp (8 * Real.sqrt (K : ℝ)) := by
            apply Real.exp_le_exp.mpr
            linarith [sum_inv_sqrt_le K]
  exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (Real.sqrt_nonneg _))

/-- Elementary bound `u² / 2 ≤ exp u` for `u ≥ 0`. -/
lemma sq_div_two_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Count of `n ∈ [1, N]` with `p ∣ n + j` is at most `N / p + 1`. -/
lemma card_multiples_shift_le (N j p : ℕ) (hp : 1 ≤ p) :
    ((Finset.Icc 1 N).filter (fun n => p ∣ n + j)).card ≤ N / p + 1 := by
  -- Inject n ∈ [1, N] with p ∣ n + j into [0, N / p] via n ↦ (n - 1) / p
  let f : ℕ → ℕ := fun n => (n - 1) / p
  have hinj : Set.InjOn f (((Finset.Icc 1 N).filter (fun n => p ∣ n + j)) : Set ℕ) := by
    intro a ha b hb heq
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hda : p ∣ a + j := (Finset.mem_filter.mp ha).2
    have hdb : p ∣ b + j := (Finset.mem_filter.mp hb).2
    have hda_div := Nat.div_add_mod (a - 1) p
    have hdb_div := Nat.div_add_mod (b - 1) p
    have hma : (a - 1) % p < p := Nat.mod_lt _ (by omega)
    have hmb : (b - 1) % p < p := Nat.mod_lt _ (by omega)
    have hfeq : (a - 1) / p = (b - 1) / p := heq
    rw [hfeq] at hda_div
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd_diff : p ∣ b - a := by
        have : (b + j) - (a + j) = b - a := by omega
        rw [← this]; exact Nat.dvd_sub hdb hda
      have hle := Nat.le_of_dvd (by omega) hdvd_diff
      omega
    · have hdvd_diff : p ∣ a - b := by
        have : (a + j) - (b + j) = a - b := by omega
        rw [← this]; exact Nat.dvd_sub hda hdb
      have hle := Nat.le_of_dvd (by omega) hdvd_diff
      omega
  have hmaps : Set.MapsTo f (((Finset.Icc 1 N).filter (fun n => p ∣ n + j)) : Set ℕ)
      ((Finset.Icc 0 (N / p) : Finset ℕ) : Set ℕ) := by
    intro n hn
    have hnIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    simp only [Finset.mem_coe, Finset.mem_Icc, f]
    exact ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Icc] at hle
  omega

/-- **Theorem 3.1 (Uniform Finite Second-Moment Upper Bound):**
For `L ≥ 1`, any nonzero `t : Fin L → Fin q`, and `N ≥ 1` with `Real.log N ≥ 46` and
`(Real.log N)² ≥ 1024 * (L + 1)`, averaging `‖S_t(N, f) / N‖²` over `Fin (N + L + 1) → Fin q`
is bounded above by `4096 * L / (Real.log N)²`. -/
theorem second_moment_bound {L M q : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (t : Fin L → Fin q)
    (ht : ∃ s : Fin L, (t s).1 ≠ 0) {N : ℕ} (hN : 1 ≤ N) (hNM : N + L ≤ M)
    (hlog1 : (46 : ℝ) ≤ Real.log (N : ℝ))
    (hlog2 : 1024 * ((L : ℝ) + 1) ≤ (Real.log (N : ℝ)) ^ 2) :
    (∑ f : Fin M → Fin q,
      ‖charSum q t N (extendFin hq f) / (N : ℂ)‖ ^ 2) / (q : ℝ) ^ M ≤
      (4096 * (L : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by
  rcases ht with ⟨s, hts⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Choose smooth threshold K = ⌊(log N)² / 1024⌋ ≥ L + 1
  let K : ℕ := Nat.floor ((Real.log (N : ℝ)) ^ 2 / 1024)
  have hK_ge_L : L + 1 ≤ K := by
    refine Nat.le_floor ?_
    push_cast; linarith
  have hK_le : (K : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 / 1024 :=
    Nat.floor_le (by positivity)
  have hK_ge : (Real.log (N : ℝ)) ^ 2 / 2048 ≤ (K : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 2 / 1024)
    have hbig : (2048 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    linarith
  have hKpos : 1 ≤ K := by omega
  -- Bound the number of surviving pairs (m, n) ∈ [1, N]²
  set Surv := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun p => ∀ k : Fin M, (q : ℤ) ∣ netExp q t p.1 p.2 k.1)
  -- Split Surv into (A) m + s is K-smooth, and (B) m + s has a prime factor p > K
  let isSmoothM : ℕ → Prop := fun m => ∀ p ∈ (m + s.1).primeFactors, p ≤ K
  have hSurv_split : (Surv.card : ℝ) ≤
      (N : ℝ) * (((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ) +
      (N : ℝ) * ((L : ℝ) * ((N : ℝ) / (K : ℝ) + 1)) := by
    -- Partition Surv by isSmoothM p.1
    have hcard_le : Surv.card ≤
        (Surv.filter (fun p => isSmoothM p.1)).card +
        (Surv.filter (fun p => ¬ isSmoothM p.1)).card := by
      have hunion : Surv ⊆ Surv.filter (fun p => isSmoothM p.1) ∪ Surv.filter (fun p => ¬ isSmoothM p.1) := by
        intro p hp
        by_cases h : isSmoothM p.1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    -- Bound part A: m ∈ [1, N] with isSmoothM m injects via m ↦ m + s.1 into Smooth(N + L), and n ∈ [1, N]
    have hPartA : (Surv.filter (fun p => isSmoothM p.1)).card ≤
        ((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card * N := by
      have hsub : Surv.filter (fun p => isSmoothM p.1) ⊆
          ((Finset.Icc 1 N).filter isSmoothM) ×ˢ Finset.Icc 1 N := by
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hpIcc := Finset.mem_product.mp (Finset.mem_filter.mp hpS).1
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpIcc.1, (Finset.mem_filter.mp hp).2⟩, hpIcc.2⟩
      have h1 : (Surv.filter (fun p => isSmoothM p.1)).card ≤
          ((Finset.Icc 1 N).filter isSmoothM).card * N := by
        have h := Finset.card_le_card hsub
        rw [Finset.card_product, Nat.card_Icc] at h
        have hNsub : N + 1 - 1 = N := by omega
        rwa [hNsub] at h
      have hshift : ((Finset.Icc 1 N).filter isSmoothM).card ≤
          ((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m + s.1) ?_
          (fun a _ b _ (h : a + s.1 = b + s.1) => by omega)
        intro m hm
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        have hms := (Finset.mem_filter.mp hm).2
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by have := s.2; omega⟩, hms⟩
      exact h1.trans (Nat.mul_le_mul_right N hshift)
    -- Bound part B: for each m ∈ [1, N] with ¬ isSmoothM m, pick p > K dividing m + s.1;
    -- every surviving n must satisfy ∃ j : Fin L, p ∣ n + j.1, giving ≤ L * (N / K + 1) choices!
    have hPartB : (Surv.filter (fun p => ¬ isSmoothM p.1)).card ≤ N * (L * (N / K + 1)) := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Surv.filter (fun p => ¬ isSmoothM p.1))
        (t := Finset.Icc 1 N) (f := Prod.fst) (fun p hp => by
          have hpS := (Finset.mem_filter.mp hp).1
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).1)
      rw [hfib]
      have hper_m : ∀ m ∈ Finset.Icc 1 N,
          ((Surv.filter (fun p => ¬ isSmoothM p.1)).filter (fun p => p.1 = m)).card ≤
          L * (N / K + 1) := by
        intro m hm
        by_cases hsm : isSmoothM m
        · have hemp : (Surv.filter (fun p => ¬ isSmoothM p.1)).filter (fun p => p.1 = m) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp hpm
            exact (Finset.mem_filter.mp hp).2 (hpm.symm ▸ hsm)
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · unfold isSmoothM at hsm
          push_neg at hsm
          rcases hsm with ⟨p, hp, hpK⟩
          have hpL : L < p := by omega
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
          have hsub_n : ((Surv.filter (fun pair => ¬ isSmoothM pair.1)).filter
              (fun pair => pair.1 = m)).image Prod.snd ⊆
              (Finset.univ : Finset (Fin L)).biUnion (fun j =>
                (Finset.Icc 1 N).filter (fun n => p ∣ n + j.1)) := by
            intro n hn
            rcases Finset.mem_image.mp hn with ⟨pair, hpair, rfl⟩
            have hpm : pair.1 = m := (Finset.mem_filter.mp hpair).2
            have hpS := (Finset.mem_filter.mp (Finset.mem_filter.mp hpair).1).1
            have hsurv := (Finset.mem_filter.mp hpS).2
            have hnI := (Finset.mem_product.mp (Finset.mem_filter.mp hpS).1).2
            rw [hpm] at hsurv
            rcases surviving_pair_dvd_of_large_prime hq t s hts hm1 (by omega) hp hpL hsurv with ⟨j, hj⟩
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hnI, hj⟩⟩
          have hinj_snd : Set.InjOn Prod.snd
              ((((Surv.filter (fun pair => ¬ isSmoothM pair.1)).filter
                (fun pair => pair.1 = m)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
            intro a ha b hb heq
            have ha1 : a.1 = m := (Finset.mem_filter.mp ha).2
            have hb1 : b.1 = m := (Finset.mem_filter.mp hb).2
            exact Prod.ext (ha1.trans hb1.symm) heq
          calc
            ((Surv.filter (fun pair => ¬ isSmoothM pair.1)).filter (fun pair => pair.1 = m)).card
                = (((Surv.filter (fun pair => ¬ isSmoothM pair.1)).filter
                    (fun pair => pair.1 = m)).image Prod.snd).card :=
                  (Finset.card_image_of_injOn hinj_snd).symm
            _ ≤ ((Finset.univ : Finset (Fin L)).biUnion (fun j =>
                    (Finset.Icc 1 N).filter (fun n => p ∣ n + j.1))).card :=
                  Finset.card_le_card hsub_n
            _ ≤ ∑ j : Fin L, ((Finset.Icc 1 N).filter (fun n => p ∣ n + j.1)).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ _j : Fin L, (N / K + 1) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have h1 := card_multiples_shift_le N j.1 p (by omega)
                  have h2 : N / p ≤ N / K := Nat.div_le_div_left (by omega) (by omega)
                  omega
            _ = L * (N / K + 1) := by simp
      calc
        (∑ m ∈ Finset.Icc 1 N,
            ((Surv.filter (fun p => ¬ isSmoothM p.1)).filter (fun p => p.1 = m)).card)
            ≤ ∑ _m ∈ Finset.Icc 1 N, (L * (N / K + 1)) := Finset.sum_le_sum hper_m
        _ = (Finset.Icc 1 N).card * (L * (N / K + 1)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = N * (L * (N / K + 1)) := by rw [Nat.card_Icc]; simp
    have hnat : (Surv.card : ℝ) ≤
        ((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card * (N : ℝ) +
        (N : ℝ) * ((L : ℝ) * (((N / K : ℕ) : ℝ) + 1)) := by
      exact_mod_cast (hcard_le.trans (Nat.add_le_add hPartA hPartB))
    have hdiv_cast : ((N / K : ℕ) : ℝ) ≤ (N : ℝ) / (K : ℝ) := Nat.cast_div_le
    have hNL_nonneg : 0 ≤ (N : ℝ) * (L : ℝ) := by positivity
    nlinarith
  -- Step 2: Combine exact second-moment identity with Rankin bound and numerical log bounds
  have hsum_eq := sum_norm_sq_charSum_eq hq t N (M := M) hNM
  have hnorm_div : (∑ f : Fin M → Fin q,
      ‖charSum q t N (extendFin hq f) / (N : ℂ)‖ ^ 2) / (q : ℝ) ^ M =
      (Surv.card : ℝ) / (N : ℝ) ^ 2 := by
    have hrew : (∑ f : Fin M → Fin q,
        ‖charSum q t N (extendFin hq f) / (N : ℂ)‖ ^ 2) =
        (∑ f : Fin M → Fin q, ‖charSum q t N (extendFin hq f)‖ ^ 2) / (N : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [norm_div, norm_natCast, div_pow]
    rw [hrew, hsum_eq]
    have hqpow_ne : (q : ℝ) ^ M ≠ 0 := by positivity
    field_simp
    rfl
  rw [hnorm_div]
  -- Bound Smooth(N + L) ≤ √(N + L) * exp(8 √K) ≤ √(2N) * N^{1/4}
  have hN_ge_L : (L : ℝ) ≤ (N : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (N : ℝ) := by
      have := sq_div_two_le_exp (le_of_lt hlog_pos)
      rwa [Real.exp_log hNpos] at this
    linarith
  have hNL_le : ((N + L : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
  have hsqrtK : 8 * Real.sqrt (K : ℝ) ≤ Real.log (N : ℝ) / 4 := by
    have h1 : Real.sqrt (K : ℝ) ≤ Real.log (N : ℝ) / 32 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.log (N : ℝ) / 32)]
      apply Real.sqrt_le_sqrt
      linarith
    linarith
  have hSmooth_ub : (((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ) ≤
      2 * Real.exp (3 * Real.log (N : ℝ) / 4) := by
    have hr := card_smooth_le_rankin (N + L) K
    have hsqrt_NL : Real.sqrt ((N + L : ℕ) : ℝ) ≤ 2 * Real.exp (Real.log (N : ℝ) / 2) := by
      have hsq : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos]; ring_nf
      calc
        Real.sqrt ((N + L : ℕ) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hNL_le
        _ = Real.sqrt 2 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * Real.sqrt (N : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
              exact Real.sqrt_le_sqrt (by norm_num)
        _ = 2 * Real.exp (Real.log (N : ℝ) / 2) := by rw [hsq]
    have hexp_K : Real.exp (8 * Real.sqrt (K : ℝ)) ≤ Real.exp (Real.log (N : ℝ) / 4) :=
      Real.exp_le_exp.mpr hsqrtK
    calc
      (((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ)
          ≤ Real.sqrt ((N + L : ℕ) : ℝ) * Real.exp (8 * Real.sqrt (K : ℝ)) := hr
      _ ≤ (2 * Real.exp (Real.log (N : ℝ) / 2)) * Real.exp (Real.log (N : ℝ) / 4) :=
            mul_le_mul hsqrt_NL hexp_K (by positivity) (by positivity)
      _ = 2 * Real.exp (3 * Real.log (N : ℝ) / 4) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Bound (2 * exp(3 log N / 4)) / N = 2 / exp(log N / 4) ≤ 64 / (log N)²
  have hterm1 : (((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ) / (N : ℝ) ≤
      64 / (Real.log (N : ℝ)) ^ 2 := by
    have hNexp : (N : ℝ) = Real.exp (3 * Real.log (N : ℝ) / 4) * Real.exp (Real.log (N : ℝ) / 4) := by
      rw [← Real.exp_add, show 3 * Real.log (N : ℝ) / 4 + Real.log (N : ℝ) / 4 = Real.log (N : ℝ) by ring,
        Real.exp_log hNpos]
    have hq_exp : (Real.log (N : ℝ)) ^ 2 / 32 ≤ Real.exp (Real.log (N : ℝ) / 4) := by
      have := sq_div_two_le_exp (u := Real.log (N : ℝ) / 4) (by positivity)
      linarith
    calc
      (((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ) / (N : ℝ)
          ≤ (2 * Real.exp (3 * Real.log (N : ℝ) / 4)) / (N : ℝ) := by gcongr
      _ = 2 / Real.exp (Real.log (N : ℝ) / 4) := by
            conv_lhs => rhs; rw [hNexp]
            have : Real.exp (3 * Real.log (N : ℝ) / 4) ≠ 0 := (Real.exp_pos _).ne'
            field_simp
      _ ≤ 2 / ((Real.log (N : ℝ)) ^ 2 / 32) := by
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hq_exp
      _ = 64 / (Real.log (N : ℝ)) ^ 2 := by ring
  -- Bound L / K ≤ 2048 * L / (log N)² and L / N ≤ 2 * L / (log N)²
  have hterm2 : (L : ℝ) / (K : ℝ) ≤ 2048 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    calc
      (L : ℝ) / (K : ℝ) ≤ (L : ℝ) / ((Real.log (N : ℝ)) ^ 2 / 2048) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hK_ge
      _ = 2048 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  have hterm3 : (L : ℝ) / (N : ℝ) ≤ 2 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hNge : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (N : ℝ) := by
      have := sq_div_two_le_exp (le_of_lt hlog_pos)
      rwa [Real.exp_log hNpos] at this
    calc
      (L : ℝ) / (N : ℝ) ≤ (L : ℝ) / ((Real.log (N : ℝ)) ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hNge
      _ = 2 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  have hdiv_step : (Surv.card : ℝ) / (N : ℝ) ^ 2 ≤
      (((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ) / (N : ℝ) +
      (L : ℝ) / (K : ℝ) + (L : ℝ) / (N : ℝ) := by
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    have hrew : ((N : ℝ) * (((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ) +
        (N : ℝ) * ((L : ℝ) * ((N : ℝ) / (K : ℝ) + 1))) / (N : ℝ) ^ 2 =
        (((Finset.Icc 1 (N + L)).filter (fun x => ∀ p ∈ x.primeFactors, p ≤ K)).card : ℝ) / (N : ℝ) +
        (L : ℝ) / (K : ℝ) + (L : ℝ) / (N : ℝ) := by
      field_simp
      ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right hSurv_split (by positivity)
  have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h64 : 64 / (Real.log (N : ℝ)) ^ 2 ≤ 64 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have htot : 64 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      2048 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      2 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      4096 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have : 64 * (L : ℝ) + 2048 * (L : ℝ) + 2 * (L : ℝ) ≤ 4096 * (L : ℝ) := by linarith
    calc
      64 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 +
          2048 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 +
          2 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2
          = (64 * (L : ℝ) + 2048 * (L : ℝ) + 2 * (L : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ 4096 * (L : ℝ) / (Real.log (N : ℝ)) ^ 2 := div_le_div_of_nonneg_right this (by positivity)
  linarith

end RankinBound

/-! ## Section 4: Geometric Grid, Finite Union Bound, and Tychonoff Compactness (`∃ c*`) -/

section Compactness

/-- Geometric grid `gridN m j = ⌈((m + 1) / m)^j⌉`. -/
noncomputable def gridN (m j : ℕ) : ℕ :=
  Nat.ceil (((m + 1 : ℝ) / (m : ℝ)) ^ j)

lemma gridN_pos {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : 1 ≤ gridN m j := by
  unfold gridN
  have hge1 : (1 : ℝ) ≤ ((m + 1 : ℝ) / (m : ℝ)) ^ j := by
    apply one_le_pow₀
    rw [one_le_div (by exact_mod_cast (by omega : 0 < m))]
    linarith
  have := Nat.le_ceil (((m + 1 : ℝ) / (m : ℝ)) ^ j)
  have hcast : (1 : ℝ) ≤ (Nat.ceil (((m + 1 : ℝ) / (m : ℝ)) ^ j) : ℝ) := hge1.trans this
  exact_mod_cast hcast

lemma gridN_mono_j {m : ℕ} (hm : 1 ≤ m) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    gridN m j₁ ≤ gridN m j₂ := by
  unfold gridN
  apply Nat.ceil_mono
  apply pow_le_pow_right₀
  · rw [one_le_div (by exact_mod_cast (by omega : 0 < m))]; linarith
  · exact hj

lemma gridN_le_gridN_one {m j R : ℕ} (hm : 1 ≤ m) (hj : j ≤ R) :
    gridN m j ≤ gridN 1 R := by
  unfold gridN
  apply Nat.ceil_mono
  have hbase : ((m + 1 : ℝ) / (m : ℝ)) ≤ ((1 + 1 : ℝ) / (1 : ℝ)) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [div_le_div_iff₀ hmpos (by norm_num)]
    linarith
  calc
    ((m + 1 : ℝ) / (m : ℝ)) ^ j ≤ ((1 + 1 : ℝ) / (1 : ℝ)) ^ j :=
      pow_le_pow_left₀ (by positivity) hbase j
    _ ≤ ((1 + 1 : ℝ) / (1 : ℝ)) ^ R := pow_le_pow_right₀ (by norm_num) hj

/-- Elementary log lower bound `j / (2m) ≤ log(gridN m j)` for `m ≥ 1`. -/
lemma log_gridN_ge {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (j : ℝ) / (2 * (m : ℝ)) ≤ Real.log (gridN m j : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  -- Prove exp(1 / (2m)) ≤ (m + 1) / m via 1 - 1/(2m) ≤ exp(-1/(2m))
  have hexp_base : Real.exp (1 / (2 * (m : ℝ))) ≤ (m + 1 : ℝ) / (m : ℝ) := by
    have h1 := Real.add_one_le_exp (-(1 / (2 * (m : ℝ))))
    have hden_pos : 0 < 1 - 1 / (2 * (m : ℝ)) := by
      have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hprod : 1 ≤ (1 - 1 / (2 * (m : ℝ))) * ((m + 1 : ℝ) / (m : ℝ)) := by
      have hrew : (1 - 1 / (2 * (m : ℝ))) * ((m + 1 : ℝ) / (m : ℝ)) =
          1 + ((m : ℝ) - 1) / (2 * (m : ℝ) ^ 2) := by field_simp; ring
      rw [hrew]
      have : 0 ≤ ((m : ℝ) - 1) / (2 * (m : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    rw [Real.exp_neg] at h1
    have hle_inv : (Real.exp (1 / (2 * (m : ℝ))))⁻¹ ≥ 1 - 1 / (2 * (m : ℝ)) := by linarith
    have hexp_le : Real.exp (1 / (2 * (m : ℝ))) ≤ (1 - 1 / (2 * (m : ℝ)))⁻¹ := by
      rw [← inv_inv (Real.exp (1 / (2 * (m : ℝ))))]
      exact inv_anti₀ hden_pos hle_inv
    have hinv_le : (1 - 1 / (2 * (m : ℝ)))⁻¹ ≤ (m + 1 : ℝ) / (m : ℝ) := by
      rw [inv_le_iff_one_le_mul₀' hden_pos]
      exact hprod
    exact hexp_le.trans hinv_le
  have hexp_pow : Real.exp ((j : ℝ) / (2 * (m : ℝ))) ≤ (gridN m j : ℝ) := by
    calc
      Real.exp ((j : ℝ) / (2 * (m : ℝ)))
          = Real.exp ((j : ℝ) * (1 / (2 * (m : ℝ)))) := by congr 1; ring
      _ = (Real.exp (1 / (2 * (m : ℝ)))) ^ j := by rw [Real.exp_nat_mul]
      _ ≤ ((m + 1 : ℝ) / (m : ℝ)) ^ j := pow_le_pow_left₀ (by positivity) hexp_base j
      _ ≤ (gridN m j : ℝ) := Nat.le_ceil _
  rw [← Real.log_exp ((j : ℝ) / (2 * (m : ℝ)))]
  exact Real.log_le_log (Real.exp_pos _) hexp_pow

/-- Elementary telescoping bound `∑_{j=a}^b 1/j² ≤ 2/a` for `a ≥ 2`. -/
lemma sum_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    (∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 2 / (a : ℝ) := by
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  push_neg at hab
  have hterm : ∀ j ∈ Finset.Icc a b,
      (1 : ℝ) / (j : ℝ) ^ 2 ≤ (1 : ℝ) / ((j - 1 : ℕ) : ℝ) - (1 : ℝ) / (j : ℝ) := by
    intro j hj
    have hj_ge2 : 2 ≤ j := le_trans ha (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    have hj1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hj1_cast]
    have hdiff : (1 : ℝ) / ((j : ℝ) - 1) - (1 : ℝ) / (j : ℝ) = 1 / ((j : ℝ) * ((j : ℝ) - 1)) := by
      have hne1 : (j : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj_ge2]
      field_simp; ring
    rw [hdiff]
    apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith)
    nlinarith
  have htelesc : (∑ j ∈ Finset.Icc a b, ((1 : ℝ) / ((j - 1 : ℕ) : ℝ) - (1 : ℝ) / (j : ℝ))) =
      (1 : ℝ) / ((a - 1 : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ) := by
    clear hterm
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hka ih =>
      have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]; ring
  have h1 : (∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ^ 2) ≤
      (1 : ℝ) / ((a - 1 : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ) :=
    (Finset.sum_le_sum hterm).trans (le_of_eq htelesc)
  have h2 : (1 : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ 2 / (a : ℝ) := by
    have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := Nat.cast_sub (by omega)
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rw [ha1, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hb_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by positivity
  linarith

/-- Explicit starting index `J0 q m L` making the total finite union bound `< 1/16`. -/
def J0 (q m L : ℕ) : ℕ :=
  2 ^ (m + L + 20) * q ^ L * L * m ^ 4 + 100 * m * (L + 100)

/-- Finite cutoff good set `GoodSet q R ⊆ (ℕ → Fin q)` of assignments satisfying all character
sum bounds for `1 ≤ m, L ≤ R`, nonzero `t : Fin L → Fin q`, and `J0 q m L ≤ j ≤ R`. -/
def GoodSet (q R : ℕ) : Set (ℕ → Fin q) :=
  { c | ∀ m ∈ Finset.Icc 1 R, ∀ L ∈ Finset.Icc 1 R,
      ∀ t : Fin L → Fin q, (∃ s : Fin L, (t s).1 ≠ 0) →
      ∀ j ∈ Finset.Icc (J0 q m L) R,
        ‖charSum q t (gridN m j) c / (gridN m j : ℂ)‖ ≤ 1 / (m : ℝ) }

lemma GoodSet_antitone (q R : ℕ) : GoodSet q (R + 1) ⊆ GoodSet q R := by
  intro c hc m hm L hL t ht j hj
  have hm' : m ∈ Finset.Icc 1 (R + 1) := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩
  have hL' : L ∈ Finset.Icc 1 (R + 1) := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hL).1, by have := (Finset.mem_Icc.mp hL).2; omega⟩
  have hj' : j ∈ Finset.Icc (J0 q m L) (R + 1) := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩
  exact hc m hm' L hL' t ht j hj'

/-- `charSum q t N c` is continuous on `ℕ → Fin q` (product of discrete spaces), as it depends
only on finitely many coordinates of `c`. -/
lemma continuous_charSum {L q : ℕ} (t : Fin L → Fin q) (N : ℕ) :
    Continuous (fun c : ℕ → Fin q => charSum q t N c) := by
  have hcont_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (ℕ → Fin q) → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun c => ∑ i ∈ s, f i c) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hrew : (fun c => ∑ i ∈ insert a s, f i c) = fun c => f a c + ∑ i ∈ s, f i c := by
        funext c; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hcont_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → (ℕ → Fin q) → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun c => ∏ i ∈ s, f i c) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hrew : (fun c => ∏ i ∈ insert a s, f i c) = fun c => f a c * ∏ i ∈ s, f i c := by
        funext c; exact Finset.prod_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hne0 : zeta q ≠ 0 := Complex.exp_ne_zero _
  unfold charSum charTerm rawSum
  refine hcont_sum _ _ fun n _ => hcont_prod _ _ fun j _ => ?_
  have hrew : (fun c : ℕ → Fin q =>
      (zeta q) ^ (-((t j).1 : ℤ) * ((∑ p ∈ (n + j.1).primeFactors, (c (p ^ (n + j.1).factorization p)).1 : ℕ) : ℤ))) =
      fun c => ∏ p ∈ (n + j.1).primeFactors,
        (zeta q) ^ (-((t j).1 : ℤ) * ((c (p ^ (n + j.1).factorization p)).1 : ℤ)) := by
    funext c
    rw [Nat.cast_sum, Finset.mul_sum, zpow_finset_sum _ hne0]
  rw [hrew]
  refine hcont_prod _ _ fun p _ => ?_
  exact (continuous_of_discreteTopology (f := fun a : Fin q =>
    (zeta q) ^ (-((t j).1 : ℤ) * (a.1 : ℤ)))).comp (continuous_apply (p ^ (n + j.1).factorization p))

lemma GoodSet_isClosed (q R : ℕ) : IsClosed (GoodSet q R) := by
  have heq : GoodSet q R =
      ⋂ m ∈ Finset.Icc 1 R, ⋂ L ∈ Finset.Icc 1 R,
      ⋂ t : { t : Fin L → Fin q // ∃ s : Fin L, (t s).1 ≠ 0 },
      ⋂ j ∈ Finset.Icc (J0 q m L) R,
        { c : ℕ → Fin q | ‖charSum q t.1 (gridN m j) c / (gridN m j : ℂ)‖ ≤ 1 / (m : ℝ) } := by
    ext c
    simp only [GoodSet, Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall]
  rw [heq]
  refine isClosed_biInter fun m _ => isClosed_biInter fun L _ =>
    isClosed_iInter fun t => isClosed_biInter fun j _ => ?_
  have hcont : Continuous (fun c : ℕ → Fin q => ‖charSum q t.1 (gridN m j) c / (gridN m j : ℂ)‖) :=
    ((continuous_charSum t.1 (gridN m j)).div_const _).norm
  exact isClosed_le hcont continuous_const

/-- Finite geometric sum `∑_{k=1}^R (1/2)^k ≤ 1`. -/
lemma sum_half_pow_le_one (R : ℕ) :
    (∑ k ∈ Finset.Icc 1 R, ((1 : ℝ) / 2) ^ k) ≤ 1 := by
  induction R with
  | zero => simp
  | succ n ih =>
    have h1 : (∑ k ∈ Finset.Icc 1 (n + 1), ((1 : ℝ) / 2) ^ k) =
        1 - ((1 : ℝ) / 2) ^ (n + 1) := by
      clear ih
      induction n with
      | zero => norm_num
      | succ k ihk =>
        have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ihk]
        ring
    rw [h1]
    have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (n + 1) := by positivity
    linarith

/-- **Finite Union Bound:** For every cutoff `R : ℕ`, `GoodSet q R` is nonempty. -/
theorem GoodSet_nonempty (q : ℕ) (hq : 2 ≤ q) (R : ℕ) : (GoodSet q R).Nonempty := by
  let M : ℕ := gridN 1 R + R
  let UnivF : Finset (Fin M → Fin q) := Finset.univ
  have hUniv_card : (UnivF.card : ℝ) = (q : ℝ) ^ M := by
    simp [UnivF, Fintype.card_fun, Fintype.card_fin]
  have hqM_pos : (0 : ℝ) < (q : ℝ) ^ M := by positivity
  -- Define the set of bad finite assignments f : Fin M → Fin q failing at least one constraint
  let BadSingle (m L : ℕ) (t : Fin L → Fin q) (j : ℕ) : Finset (Fin M → Fin q) :=
    UnivF.filter (fun f => 1 / (m : ℝ) < ‖charSum q t (gridN m j) (extendFin hq f) / (gridN m j : ℂ)‖)
  -- Markov bound on a single constraint (m, L, t, j)
  have hMarkov : ∀ m ∈ Finset.Icc 1 R, ∀ L ∈ Finset.Icc 1 R,
      ∀ t : Fin L → Fin q, (∃ s : Fin L, (t s).1 ≠ 0) →
      ∀ j ∈ Finset.Icc (J0 q m L) R,
        ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M ≤
          (16384 * (L : ℝ) * (m : ℝ) ^ 4) / (j : ℝ) ^ 2 := by
    intro m hm L hL t ht j hj
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
    have hLR : L ≤ R := (Finset.mem_Icc.mp hL).2
    have hjJ0 : J0 q m L ≤ j := (Finset.mem_Icc.mp hj).1
    have hjR : j ≤ R := (Finset.mem_Icc.mp hj).2
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hN1 : 1 ≤ gridN m j := gridN_pos hm1 j
    have hNM : gridN m j + L ≤ M := by
      have := gridN_le_gridN_one hm1 hjR
      omega
    have hj_ge_big : 100 * m * (L + 100) ≤ j := by
      unfold J0 at hjJ0; omega
    have hlog_ge : (j : ℝ) / (2 * (m : ℝ)) ≤ Real.log (gridN m j : ℝ) := log_gridN_ge hm1 j
    have hlog1 : (46 : ℝ) ≤ Real.log (gridN m j : ℝ) := by
      have hj_r : (100 : ℝ) * (m : ℝ) * ((L : ℝ) + 100) ≤ (j : ℝ) := by exact_mod_cast hj_ge_big
      have hdiv : (50 : ℝ) * ((L : ℝ) + 100) ≤ (j : ℝ) / (2 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
      linarith
    have hlog2 : 1024 * ((L : ℝ) + 1) ≤ (Real.log (gridN m j : ℝ)) ^ 2 := by
      have hj_r : (100 : ℝ) * (m : ℝ) * ((L : ℝ) + 100) ≤ (j : ℝ) := by exact_mod_cast hj_ge_big
      have hdiv : (50 : ℝ) * ((L : ℝ) + 100) ≤ (j : ℝ) / (2 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      nlinarith
    have hsm := second_moment_bound hq hL1 t ht hN1 hNM hlog1 hlog2
    -- Markov: |Bad| * (1/m)^2 ≤ ∑_{f ∈ Bad} ‖...‖^2 ≤ ∑_f ‖...‖^2
    have hmark : ((BadSingle m L t j).card : ℝ) * (1 / (m : ℝ)) ^ 2 ≤
        ∑ f : Fin M → Fin q, ‖charSum q t (gridN m j) (extendFin hq f) / (gridN m j : ℂ)‖ ^ 2 := by
      calc
        ((BadSingle m L t j).card : ℝ) * (1 / (m : ℝ)) ^ 2
            = ∑ _f ∈ BadSingle m L t j, (1 / (m : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ BadSingle m L t j,
              ‖charSum q t (gridN m j) (extendFin hq f) / (gridN m j : ℂ)‖ ^ 2 := by
              refine Finset.sum_le_sum fun f hf => ?_
              have hlt := (Finset.mem_filter.mp hf).2
              exact pow_le_pow_left₀ (by positivity) (le_of_lt hlt) 2
        _ ≤ ∑ f : Fin M → Fin q,
              ‖charSum q t (gridN m j) (extendFin hq f) / (gridN m j : ℂ)‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hj_pos_nat : 0 < j := by nlinarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos_nat
    have hlog_sq_ge : ((j : ℝ) / (2 * (m : ℝ))) ^ 2 ≤ (Real.log (gridN m j : ℝ)) ^ 2 := by
      exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ (j : ℝ) / (2 * (m : ℝ)) by positivity]) hlog_ge
    have hstep1 : ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M ≤
        (m : ℝ) ^ 2 * ((4096 * (L : ℝ)) / (Real.log (gridN m j : ℝ)) ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right hmark (le_of_lt hqM_pos)
      have hcomb := (by simpa [mul_div_right_comm] using hdiv :
          ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M * (1 / (m : ℝ)) ^ 2 ≤ _).trans hsm
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hm2_pos)
      have hcancel : (m : ℝ) ^ 2 * (((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M * (1 / (m : ℝ)) ^ 2) =
          ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M := by field_simp
      rwa [hcancel] at hmul
    have hstep2 : (4096 * (L : ℝ)) / (Real.log (gridN m j : ℝ)) ^ 2 ≤
        (4096 * (L : ℝ)) / ((j : ℝ) / (2 * (m : ℝ))) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_sq_ge
    calc
      ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M
          ≤ (m : ℝ) ^ 2 * ((4096 * (L : ℝ)) / (Real.log (gridN m j : ℝ)) ^ 2) := hstep1
      _ ≤ (m : ℝ) ^ 2 * ((4096 * (L : ℝ)) / ((j : ℝ) / (2 * (m : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = (16384 * (L : ℝ) * (m : ℝ) ^ 4) / (j : ℝ) ^ 2 := by field_simp; ring
  -- Union of all BadSingle sets has cardinality strictly less than q^M!
  let BadAll : Finset (Fin M → Fin q) :=
    (Finset.Icc 1 R).biUnion fun m =>
      (Finset.Icc 1 R).biUnion fun L =>
        ((Finset.univ : Finset (Fin L → Fin q)).filter (fun t => ∃ s : Fin L, (t s).1 ≠ 0)).biUnion fun t =>
          (Finset.Icc (J0 q m L) R).biUnion fun j => BadSingle m L t j
  have hBad_lt : (BadAll.card : ℝ) < (q : ℝ) ^ M := by
    have hcard_union : (BadAll.card : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 R, ∑ L ∈ Finset.Icc 1 R,
          ∑ t ∈ (Finset.univ : Finset (Fin L → Fin q)).filter (fun t => ∃ s : Fin L, (t s).1 ≠ 0),
            ∑ j ∈ Finset.Icc (J0 q m L) R, ((BadSingle m L t j).card : ℝ) := by
      have hnat : BadAll.card ≤
          ∑ m ∈ Finset.Icc 1 R, ∑ L ∈ Finset.Icc 1 R,
            ∑ t ∈ (Finset.univ : Finset (Fin L → Fin q)).filter (fun t => ∃ s : Fin L, (t s).1 ≠ 0),
              ∑ j ∈ Finset.Icc (J0 q m L) R, (BadSingle m L t j).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun L _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => Finset.card_biUnion_le)
      exact_mod_cast hnat
    have hfrac_le : (BadAll.card : ℝ) / (q : ℝ) ^ M ≤ 1 / 16 := by
      calc
        (BadAll.card : ℝ) / (q : ℝ) ^ M
            ≤ (∑ m ∈ Finset.Icc 1 R, ∑ L ∈ Finset.Icc 1 R,
                ∑ t ∈ (Finset.univ : Finset (Fin L → Fin q)).filter (fun t => ∃ s : Fin L, (t s).1 ≠ 0),
                  ∑ j ∈ Finset.Icc (J0 q m L) R, ((BadSingle m L t j).card : ℝ)) / (q : ℝ) ^ M :=
              div_le_div_of_nonneg_right hcard_union (le_of_lt hqM_pos)
        _ = ∑ m ∈ Finset.Icc 1 R, ∑ L ∈ Finset.Icc 1 R,
              ∑ t ∈ (Finset.univ : Finset (Fin L → Fin q)).filter (fun t => ∃ s : Fin L, (t s).1 ≠ 0),
                ∑ j ∈ Finset.Icc (J0 q m L) R, ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M := by
              simp only [Finset.sum_div]
        _ ≤ ∑ m ∈ Finset.Icc 1 R, ∑ L ∈ Finset.Icc 1 R,
              ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ L := by
              refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun L hL => ?_
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
              have hJ0_ge2 : 2 ≤ J0 q m L := by
                unfold J0
                have h1 : 100 * 1 * (0 + 100) ≤ 100 * m * (L + 100) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 100 hm1) (by omega)
                omega
              have hinner_t : ∀ t ∈ (Finset.univ : Finset (Fin L → Fin q)).filter
                    (fun t => ∃ s : Fin L, (t s).1 ≠ 0),
                  (∑ j ∈ Finset.Icc (J0 q m L) R, ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M) ≤
                    (1 / (16 * (q : ℝ) ^ L)) * ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ L := by
                intro t htF
                have ht := (Finset.mem_filter.mp htF).2
                have hsum_j : (∑ j ∈ Finset.Icc (J0 q m L) R,
                      ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M) ≤
                    (16384 * (L : ℝ) * (m : ℝ) ^ 4) * (2 / (J0 q m L : ℝ)) := by
                  calc
                    (∑ j ∈ Finset.Icc (J0 q m L) R, ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M)
                        ≤ ∑ j ∈ Finset.Icc (J0 q m L) R, (16384 * (L : ℝ) * (m : ℝ) ^ 4) / (j : ℝ) ^ 2 :=
                          Finset.sum_le_sum fun j hj => hMarkov m hm L hL t ht j hj
                    _ = (16384 * (L : ℝ) * (m : ℝ) ^ 4) *
                          ∑ j ∈ Finset.Icc (J0 q m L) R, (1 : ℝ) / (j : ℝ) ^ 2 := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
                    _ ≤ (16384 * (L : ℝ) * (m : ℝ) ^ 4) * (2 / (J0 q m L : ℝ)) :=
                          mul_le_mul_of_nonneg_left (sum_inv_sq_le hJ0_ge2) (by positivity)
                refine hsum_j.trans ?_
                have hJ0_ge : (2 : ℝ) ^ (m + L + 20) * (q : ℝ) ^ L * (L : ℝ) * (m : ℝ) ^ 4 ≤
                    (J0 q m L : ℝ) := by
                  unfold J0
                  exact_mod_cast Nat.le_add_right _ _
                have hJ0_pos : (0 : ℝ) < (J0 q m L : ℝ) := by exact_mod_cast (by omega : 0 < J0 q m L)
                have hpow_split : (2 : ℝ) ^ (m + L + 20) = 2 ^ m * 2 ^ L * 2 ^ 20 := by
                  rw [pow_add, pow_add]
                rw [show (1 / (16 * (q : ℝ) ^ L)) * ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ L =
                    1 / (16 * (q : ℝ) ^ L * 2 ^ m * 2 ^ L) by rw [div_pow, div_pow, one_pow]; ring]
                rw [← mul_div_assoc, div_le_div_iff₀ hJ0_pos (by positivity)]
                have hconst : (16384 : ℝ) * 2 * 16 ≤ 2 ^ 20 := by norm_num
                have hpos_fac : (0 : ℝ) ≤ (L : ℝ) * (m : ℝ) ^ 4 * (q : ℝ) ^ L * 2 ^ m * 2 ^ L := by positivity
                rw [hpow_split] at hJ0_ge
                have hmul := mul_le_mul_of_nonneg_right hconst hpos_fac
                linarith
              have hcard_t : (((Finset.univ : Finset (Fin L → Fin q)).filter
                    (fun t => ∃ s : Fin L, (t s).1 ≠ 0)).card : ℝ) ≤ (q : ℝ) ^ L := by
                have hle : ((Finset.univ : Finset (Fin L → Fin q)).filter
                      (fun t : Fin L → Fin q => ∃ s : Fin L, (t s).1 ≠ 0)).card ≤
                    (Finset.univ : Finset (Fin L → Fin q)).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
                rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
                exact_mod_cast hle
              calc
                (∑ t ∈ (Finset.univ : Finset (Fin L → Fin q)).filter
                      (fun t => ∃ s : Fin L, (t s).1 ≠ 0),
                    ∑ j ∈ Finset.Icc (J0 q m L) R, ((BadSingle m L t j).card : ℝ) / (q : ℝ) ^ M)
                    ≤ ∑ _t ∈ (Finset.univ : Finset (Fin L → Fin q)).filter
                        (fun t => ∃ s : Fin L, (t s).1 ≠ 0),
                      (1 / (16 * (q : ℝ) ^ L)) * ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ L :=
                      Finset.sum_le_sum hinner_t
                _ = (((Finset.univ : Finset (Fin L → Fin q)).filter
                      (fun t : Fin L → Fin q => ∃ s : Fin L, (t s).1 ≠ 0)).card : ℝ) *
                      ((1 / (16 * (q : ℝ) ^ L)) * ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ L) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (q : ℝ) ^ L * ((1 / (16 * (q : ℝ) ^ L)) * ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ L) :=
                      mul_le_mul_of_nonneg_right hcard_t (by positivity)
                _ = ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ L := by
                      have : (q : ℝ) ^ L ≠ 0 := by positivity
                      field_simp
        _ = (1 / 16) * (∑ m ∈ Finset.Icc 1 R, ((1 : ℝ) / 2) ^ m) *
              (∑ L ∈ Finset.Icc 1 R, ((1 : ℝ) / 2) ^ L) := by
              have hinner_m : ∀ m ∈ Finset.Icc 1 R,
                  (∑ L ∈ Finset.Icc 1 R, ((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ L) =
                  (((1 : ℝ) / 16) * ((1 : ℝ) / 2) ^ m) * ∑ L ∈ Finset.Icc 1 R, ((1 : ℝ) / 2) ^ L :=
                fun m _ => (Finset.mul_sum _ _ _).symm
              rw [Finset.sum_congr rfl hinner_m, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (1 / 16) * 1 * 1 := by
              have h1 := sum_half_pow_le_one R
              have h0 : 0 ≤ ∑ m ∈ Finset.Icc 1 R, ((1 : ℝ) / 2) ^ m := Finset.sum_nonneg fun _ _ => by positivity
              nlinarith
        _ = 1 / 16 := by ring
    have hlt1 : (BadAll.card : ℝ) / (q : ℝ) ^ M < 1 := by linarith
    exact (div_lt_one hqM_pos).mp hlt1
  -- Therefore ∃ f ∈ UnivF \ BadAll; extendFin hq f belongs to GoodSet q R!
  have hne : (UnivF \ BadAll).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : BadAll ⊆ UnivF := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub]
    have hlt_nat : BadAll.card < UnivF.card := by
      have : (BadAll.card : ℝ) < (UnivF.card : ℝ) := by rwa [hUniv_card]
      exact_mod_cast this
    omega
  rcases hne with ⟨f, hf⟩
  have hf_notBad : f ∉ BadAll := (Finset.mem_sdiff.mp hf).2
  refine ⟨extendFin hq f, fun m hm L hL t ht j hj => ?_⟩
  by_contra hgt
  push_neg at hgt
  apply hf_notBad
  refine Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr ⟨L, hL,
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩,
    Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hgt⟩⟩⟩⟩⟩

/-- **Theorem 4.1 (Existence of a `q`-Normalizing Prime-Power Assignment `c*`):**
By Tychonoff compactness of `ℕ → Fin q`, there exists `c* : ℕ → Fin q` whose character sums
`S_t(N, c*) / N → 0` for EVERY `L ≥ 1` and EVERY nonzero `t : Fin L → Fin q`. -/
theorem exists_equidistributed_assignment (q : ℕ) (hq : 2 ≤ q) :
    ∃ c : ℕ → Fin q, ∀ (L : ℕ) (_ : 1 ≤ L) (t : Fin L → Fin q),
      (∃ s : Fin L, (t s).1 ≠ 0) →
      Tendsto (fun N : ℕ => charSum q t N c / (N : ℂ)) atTop (nhds 0) := by
  have hne_inter : (⋂ R : ℕ, GoodSet q R).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (GoodSet q) (GoodSet_antitone q) (GoodSet_nonempty q hq)
      (GoodSet_isClosed q 0).isCompact (GoodSet_isClosed q)
  rcases hne_inter with ⟨c, hc⟩
  have hc_all : ∀ R : ℕ, c ∈ GoodSet q R := Set.mem_iInter.mp hc
  refine ⟨c, fun L hL t ht => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick m ≥ 1 with 5 / m < ε
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (5 / ε)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < 5 / ε := by positivity
    have : (0 : ℝ) < (m : ℝ) := lt_trans this hm_gt
    exact_mod_cast (by
      by_contra h0; have hm0 : m = 0 := by omega
      subst hm0; simp at this)
  have hm_eps : 5 / (m : ℝ) < ε := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_lt_iff₀ hmpos]; rw [div_lt_iff₀ hε] at hm_gt; linarith
  let jStart : ℕ := max (J0 q m L) (max m L)
  let N₀ : ℕ := max (gridN m jStart) (2 * m)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_zero_right]
  have hN_ge_grid : gridN m jStart ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_2m : 2 * m ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Find the largest j ≥ jStart such that gridN m j ≤ N
  have hex_above : ∃ j : ℕ, N < gridN m j := by
    -- Since (1 + 1/m)^j ≥ 1 + j/m (Bernoulli!), pick j = (N + 1) * m
    refine ⟨(N + 1) * m, ?_⟩
    have hm_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    have hbern : 1 + ((N + 1) * m : ℕ) * (1 / (m : ℝ)) ≤ (1 + 1 / (m : ℝ)) ^ ((N + 1) * m) :=
      one_add_mul_le_pow (by linarith) ((N + 1) * m)
    have hbase : (1 : ℝ) + 1 / (m : ℝ) = (m + 1 : ℝ) / (m : ℝ) := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp
    rw [hbase] at hbern
    have hleft : (N : ℝ) + 2 ≤ 1 + ((N + 1) * m : ℕ) * (1 / (m : ℝ)) := by
      push_cast
      have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp; linarith
    have hceil := Nat.le_ceil (((m + 1 : ℝ) / (m : ℝ)) ^ ((N + 1) * m))
    have hgt : (N : ℝ) < (gridN m ((N + 1) * m) : ℝ) := by unfold gridN; linarith
    exact_mod_cast hgt
  let jNext : ℕ := Nat.find hex_above
  have hjNext_gt : N < gridN m jNext := Nat.find_spec hex_above
  have hjStart_lt : jStart < jNext := by
    by_contra hle
    push_neg at hle
    have := gridN_mono_j hm1 hle
    omega
  let j : ℕ := jNext - 1
  have hj_succ : j + 1 = jNext := by omega
  have hj_ge_start : jStart ≤ j := by omega
  have hNj_le : gridN m j ≤ N := by
    have hnot : ¬ N < gridN m j := Nat.find_min hex_above (by omega)
    omega
  have hN_lt_next : N < gridN m (j + 1) := by rwa [hj_succ]
  -- Evaluate the bound from c ∈ GoodSet q (max j (max m L))
  let R := max j (max m L)
  have hgood : ‖charSum q t (gridN m j) c / (gridN m j : ℂ)‖ ≤ 1 / (m : ℝ) := by
    apply hc_all R m (Finset.mem_Icc.mpr ⟨hm1, le_trans (le_max_left _ _) (le_max_right _ _)⟩)
      L (Finset.mem_Icc.mpr ⟨hL, le_trans (le_max_right _ _) (le_max_right _ _)⟩)
      t ht j (Finset.mem_Icc.mpr ⟨le_trans (le_max_left _ _) hj_ge_start, le_max_left _ _⟩)
  -- Interpolation: |S(N)/N| ≤ |S(Nj)/Nj| + 2*(N - Nj)/N
  set Nj := gridN m j
  have hNj_pos : (0 : ℝ) < (Nj : ℝ) := by exact_mod_cast gridN_pos hm1 j
  have hdiff_sum : ‖charSum q t N c - charSum q t Nj c‖ ≤ ((N - Nj : ℕ) : ℝ) := by
    have hsplit : charSum q t N c - charSum q t Nj c =
        ∑ n ∈ Finset.Icc (Nj + 1) N, charTerm q t c n := by
      unfold charSum
      have hunion : Finset.Icc 1 N = Finset.Icc 1 Nj ∪ Finset.Icc (Nj + 1) N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 Nj) (Finset.Icc (Nj + 1) N) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hsplit]
    calc
      ‖∑ n ∈ Finset.Icc (Nj + 1) N, charTerm q t c n‖
          ≤ ∑ n ∈ Finset.Icc (Nj + 1) N, ‖charTerm q t c n‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc (Nj + 1) N, (1 : ℝ) := Finset.sum_congr rfl fun n _ => norm_charTerm q t c n
      _ = ((Finset.Icc (Nj + 1) N).card : ℝ) := by simp
      _ = ((N - Nj : ℕ) : ℝ) := by rw [Nat.card_Icc]; congr 1; omega
  have hSNj_le : ‖charSum q t Nj c‖ ≤ (Nj : ℝ) / (m : ℝ) := by
    rw [norm_div, norm_natCast, div_le_iff₀ hNj_pos] at hgood
    have hmul_eq : 1 / (m : ℝ) * (Nj : ℝ) = (Nj : ℝ) / (m : ℝ) := by ring
    linarith
  have hN_gap : ((N - Nj : ℕ) : ℝ) ≤ (Nj : ℝ) / (m : ℝ) + 2 := by
    have hnext_le : (gridN m (j + 1) : ℝ) < ((m + 1 : ℝ) / (m : ℝ)) ^ (j + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpow_next : ((m + 1 : ℝ) / (m : ℝ)) ^ (j + 1) =
        ((m + 1 : ℝ) / (m : ℝ)) ^ j * ((m + 1 : ℝ) / (m : ℝ)) := pow_succ _ _
    have hpow_le : ((m + 1 : ℝ) / (m : ℝ)) ^ j ≤ (Nj : ℝ) := Nat.le_ceil _
    have hNj_mul : (Nj : ℝ) * ((m + 1 : ℝ) / (m : ℝ)) = (Nj : ℝ) + (Nj : ℝ) / (m : ℝ) := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp
    have hN_lt_r : (N : ℝ) < (gridN m (j + 1) : ℝ) := by exact_mod_cast hN_lt_next
    have hbase_pos : (0 : ℝ) ≤ (m + 1 : ℝ) / (m : ℝ) := by positivity
    have hsub_cast : ((N - Nj : ℕ) : ℝ) = (N : ℝ) - (Nj : ℝ) := Nat.cast_sub hNj_le
    rw [hsub_cast]
    nlinarith
  have htri : ‖charSum q t N c‖ ≤ ‖charSum q t Nj c‖ + ‖charSum q t N c - charSum q t Nj c‖ := by
    have : charSum q t N c = charSum q t Nj c + (charSum q t N c - charSum q t Nj c) := by ring
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have hnorm_bound : ‖charSum q t N c / (N : ℂ)‖ ≤ 5 / (m : ℝ) := by
    rw [norm_div, norm_natCast, div_le_iff₀ hNpos]
    have hNj_le_N : (Nj : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNj_le
    have h2m_le_N : 2 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_2m
    have h2_le : (2 : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m))]; linarith
    have hNj_div : (Nj : ℝ) / (m : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right hNj_le_N (by positivity)
    have h5N : 5 / (m : ℝ) * (N : ℝ) = 5 * ((N : ℝ) / (m : ℝ)) := by ring
    rw [h5N]
    linarith
  exact lt_of_le_of_lt hnorm_bound hm_eps

end Compactness

/-! ## Section 5: Fourier Inversion, `q`-Normality, Discrepancy Convergence & Irrationality -/

section Normality

/-- Exact finite Fourier inversion on `Fin L → Fin q`:
`(1 / q^L) ∑_t (∏_j ζ^{-t_j w_j}) χ_t(c, n) = 1` iff `∀ j, digit(n + j) = w j`, else `0`. -/
lemma fourier_block_indicator {L q : ℕ} (hq : 2 ≤ q) (c : ℕ → Fin q)
    (w : Fin L → Fin q) {n : ℕ} (hn : 1 ≤ n) :
    (∑ t : Fin L → Fin q,
      (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * charTerm q t c n) =
    if ∀ j : Fin L, digit q c (n + j.1) = (w j).1 then ((q : ℂ) ^ L) else 0 := by
  have hne0 : zeta q ≠ 0 := Complex.exp_ne_zero _
  have hterm : ∀ t : Fin L → Fin q,
      (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * charTerm q t c n =
      ∏ j : Fin L, (zeta q) ^ (((digit q c (n + j.1) : ℤ) - ((w j).1 : ℤ)) * ((t j).1 : ℤ)) := by
    intro t
    rw [charTerm_eq_digit_prod q hq t c hn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_add₀ hne0]
    congr 1; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin L) (a : Fin q) =>
    (zeta q) ^ (((digit q c (n + j.1) : ℤ) - ((w j).1 : ℤ)) * (a.1 : ℤ)))]
  simp_rw [sum_fin_zeta_zpow q hq]
  -- For 0 ≤ d < q and 0 ≤ w < q, q ∣ (d - w : ℤ) ↔ d = w!
  have hdvd_iff : ∀ j : Fin L,
      ((q : ℤ) ∣ (digit q c (n + j.1) : ℤ) - ((w j).1 : ℤ)) ↔ digit q c (n + j.1) = (w j).1 := by
    intro j
    have hd := digit_lt q hq c (n + j.1)
    have hw := (w j).2
    constructor
    · rintro ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · nlinarith
        · nlinarith
      subst hk0; omega
    · intro h; rw [h, sub_self]; exact dvd_zero _
  by_cases hall : ∀ j : Fin L, digit q c (n + j.1) = (w j).1
  · rw [if_pos hall]
    have h1 : ∀ j : Fin L,
        (if (q : ℤ) ∣ (digit q c (n + j.1) : ℤ) - ((w j).1 : ℤ) then (q : ℂ) else 0) = (q : ℂ) :=
      fun j => if_pos ((hdvd_iff j).mpr (hall j))
    simp [h1]
  · rw [if_neg hall]
    push_neg at hall
    rcases hall with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg (mt (hdvd_iff j₀).mp hj₀))

/-- If all nonzero character sums `S_t(N, c)/N → 0`, then every length-`L` block `w` occurs with
exact asymptotic density `1 / q^L`. -/
theorem tendsto_block_freq {q : ℕ} (hq : 2 ≤ q) {c : ℕ → Fin q}
    (hchar : ∀ (L : ℕ) (_ : 1 ≤ L) (t : Fin L → Fin q),
      (∃ s : Fin L, (t s).1 ≠ 0) →
      Tendsto (fun N : ℕ => charSum q t N c / (N : ℂ)) atTop (nhds 0))
    {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Fin q) :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => ∀ j : Fin L, digit q c (n + j.1) = (w j).1)).card : ℝ) / (N : ℝ))
      atTop (nhds (1 / (q : ℝ) ^ L)) := by
  let tZero : Fin L → Fin q := fun _ => ⟨0, by omega⟩
  have hqL_ne : ((q : ℂ) ^ L) ≠ 0 := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    exact pow_ne_zero L this
  -- Exact complex formula for block frequency when N ≥ 1
  have hfreq_eq : ∀ N : ℕ, 1 ≤ N →
      ((((Finset.Icc 1 N).filter (fun n => ∀ j : Fin L, digit q c (n + j.1) = (w j).1)).card : ℝ) / (N : ℝ) : ℂ) =
      (1 / (q : ℂ) ^ L) +
      (1 / (q : ℂ) ^ L) * ∑ t ∈ (Finset.univ : Finset (Fin L → Fin q)).erase tZero,
        (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * (charSum q t N c / (N : ℂ)) := by
    intro N hN
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    -- Sum fourier_block_indicator over n ∈ Icc 1 N
    have hsum_n : ∑ n ∈ Finset.Icc 1 N, ∑ t : Fin L → Fin q,
          (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * charTerm q t c n =
        (((Finset.Icc 1 N).filter (fun n => ∀ j : Fin L, digit q c (n + j.1) = (w j).1)).card : ℂ) *
          (q : ℂ) ^ L := by
      have h1 := Finset.sum_congr rfl fun n (hn : n ∈ Finset.Icc 1 N) =>
        fourier_block_indicator hq c w (Finset.mem_Icc.mp hn).1
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_comm] at hsum_n
    have hpull : ∑ t : Fin L → Fin q, ∑ n ∈ Finset.Icc 1 N,
          (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * charTerm q t c n =
        ∑ t : Fin L → Fin q,
          (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * charSum q t N c := by
      refine Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum]; rfl
    rw [hpull] at hsum_n
    -- Split off t = tZero (which gives N)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tZero)] at hsum_n
    have ht0 : (∏ j : Fin L, (zeta q) ^ (-((tZero j).1 : ℤ) * ((w j).1 : ℤ))) * charSum q tZero N c =
        (N : ℂ) := by
      have hp1 : (∏ j : Fin L, (zeta q) ^ (-((tZero j).1 : ℤ) * ((w j).1 : ℤ))) = 1 := by
        simp [tZero]
      have hs1 : charSum q tZero N c = (N : ℂ) := by
        unfold charSum charTerm
        simp [tZero, Nat.card_Icc]
      rw [hp1, one_mul, hs1]
    rw [ht0] at hsum_n
    -- Divide both sides by N * q^L
    have hdiv := congrArg (· / ((N : ℂ) * (q : ℂ) ^ L)) hsum_n.symm
    push_cast
    calc
      (((Finset.Icc 1 N).filter (fun n => ∀ j : Fin L, digit q c (n + j.1) = (w j).1)).card : ℂ) / (N : ℂ)
          = ((((Finset.Icc 1 N).filter (fun n => ∀ j : Fin L, digit q c (n + j.1) = (w j).1)).card : ℂ) *
              (q : ℂ) ^ L) / ((N : ℂ) * (q : ℂ) ^ L) := by field_simp
      _ = ((N : ℂ) + ∑ t ∈ Finset.univ.erase tZero,
              (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * charSum q t N c) /
              ((N : ℂ) * (q : ℂ) ^ L) := hdiv
      _ = (1 / (q : ℂ) ^ L) + (1 / (q : ℂ) ^ L) * ∑ t ∈ Finset.univ.erase tZero,
              (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * (charSum q t N c / (N : ℂ)) := by
            rw [add_div, Finset.sum_div, Finset.mul_sum]
            congr 1
            · field_simp
            · refine Finset.sum_congr rfl fun t _ => by field_simp
  -- Tendsto in ℂ, then take real parts via Complex.continuous_re
  have htend_C : Tendsto (fun N : ℕ =>
      (1 / (q : ℂ) ^ L) +
      (1 / (q : ℂ) ^ L) * ∑ t ∈ (Finset.univ : Finset (Fin L → Fin q)).erase tZero,
        (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * (charSum q t N c / (N : ℂ)))
      atTop (nhds (1 / (q : ℂ) ^ L)) := by
    have hsum0 : Tendsto (fun N : ℕ =>
        ∑ t ∈ (Finset.univ : Finset (Fin L → Fin q)).erase tZero,
          (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ))) * (charSum q t N c / (N : ℂ)))
        atTop (nhds 0) := by
      have htend_sum : ∀ (s : Finset (Fin L → Fin q)) (f : (Fin L → Fin q) → ℕ → ℂ),
          (∀ t ∈ s, Tendsto (f t) atTop (nhds 0)) →
          Tendsto (fun N => ∑ t ∈ s, f t N) atTop (nhds 0) := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | insert a s ha ih =>
          have hrew : (fun N => ∑ t ∈ insert a s, f t N) = fun N => f a N + ∑ t ∈ s, f t N := by
            funext N; exact Finset.sum_insert ha
          rw [hrew]
          simpa using (hf a (Finset.mem_insert_self _ _)).add
            (ih fun t ht => hf t (Finset.mem_insert_of_mem ht))
      refine htend_sum _ _ fun t ht_er => ?_
      have hne : t ≠ tZero := Finset.ne_of_mem_erase ht_er
      have hex_s : ∃ s : Fin L, (t s).1 ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hne; funext j; exact Fin.ext (hall j)
      simpa using (hchar L hL t hex_s).const_mul (∏ j : Fin L, (zeta q) ^ (-((t j).1 : ℤ) * ((w j).1 : ℤ)))
    simpa using tendsto_const_nhds.add (hsum0.const_mul (1 / (q : ℂ) ^ L))
  have htend_R := (Complex.continuous_re.tendsto _).comp htend_C
  have hlim_re : (1 / (q : ℂ) ^ L).re = 1 / (q : ℝ) ^ L := by
    have : (1 / (q : ℂ) ^ L) = (((1 / (q : ℝ) ^ L : ℝ) : ℂ)) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hlim_re] at htend_R
  refine htend_R.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  change ((1 / (q : ℂ) ^ L) + _).re = _
  rw [← hfreq_eq N hN, ← Complex.ofReal_div, Complex.ofReal_re]

/-- If every single digit occurs with density `1/q > 0`, then `digit q c` is never eventually `q - 1`. -/
lemma exists_digit_lt_q_sub_one_of_freq {q : ℕ} (hq : 2 ≤ q) {c : ℕ → Fin q}
    (hfreq0 : Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => digit q c n = 0)).card : ℝ) / (N : ℝ))
      atTop (nhds (1 / (q : ℝ)))) :
    ∀ n : ℕ, ∃ j : ℕ, digit q c (n + j + 1) < q - 1 := by
  intro n
  by_contra hno
  push_neg at hno
  -- Then for every m > n, digit q c m ≥ q - 1 > 0, so the count of zeros in [1, N] is ≤ n!
  have h0_le : ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun m => digit q c m = 0)).card : ℝ) / (N : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
    intro N hN
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : (Finset.Icc 1 N).filter (fun m => digit q c m = 0) ⊆ Finset.Icc 1 n := by
      intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hdm := (Finset.mem_filter.mp hm).2
      refine Finset.mem_Icc.mpr ⟨hm1, ?_⟩
      by_contra hgt
      have hge := hno (m - n - 1)
      have hidx : n + (m - n - 1) + 1 = m := by omega
      rw [hidx, hdm] at hge
      omega
    have hcard : ((Finset.Icc 1 N).filter (fun m => digit q c m = 0)).card ≤ n := by
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      omega
    exact_mod_cast hcard
  have hzero : Tendsto (fun N : ℕ => (n : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle0 : 1 / (q : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' hfreq0 hzero (fun N => by
    by_cases hN : N = 0
    · subst hN; simp
    · exact h0_le N (Nat.pos_of_ne_zero hN))
  have hpos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
  linarith

/-- Integer value `∑_{j=0}^{L-1} w_j · q^{L - 1 - j} ∈ {0, ..., q^L - 1}` of a length-`L` block. -/
def blockVal {L : ℕ} (q : ℕ) (w : Fin L → Fin q) : ℕ :=
  ∑ j : Fin L, (w j).1 * q ^ (L - 1 - j.1)

lemma blockVal_lt {L : ℕ} (q : ℕ) (hq : 2 ≤ q) (w : Fin L → Fin q) :
    blockVal q w < q ^ L := by
  induction L with
  | zero => simp [blockVal]
  | succ L ih =>
    unfold blockVal
    rw [Fin.sum_univ_succ]
    have hrest : (∑ x : Fin L, (w x.succ).1 * q ^ (L + 1 - 1 - x.succ.1)) =
        blockVal q (fun x : Fin L => w x.succ) := by
      unfold blockVal
      refine Finset.sum_congr rfl fun x _ => by congr 2; simp; omega
    rw [hrest]
    have hlt := ih (fun x : Fin L => w x.succ)
    have hw0 : (w 0).1 ≤ q - 1 := Nat.le_sub_one_of_lt (w 0).2
    have hsub0 : L + 1 - 1 - (0 : Fin (L + 1)).1 = L := by simp
    rw [hsub0, pow_succ']
    have h1 : (w 0).1 * q ^ L + blockVal q (fun x => w x.succ) < (w 0).1 * q ^ L + q ^ L := by omega
    have h2 : (w 0).1 * q ^ L + q ^ L = ((w 0).1 + 1) * q ^ L := by ring
    have h3 : ((w 0).1 + 1) * q ^ L ≤ q * q ^ L := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Exact correspondence between length-`L` digit blocks and `q`-adic intervals
`[blockVal(w)/q^L, (blockVal(w)+1)/q^L)`. -/
lemma fract_q_pow_alpha_in_qadic_iff {L q : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (c : ℕ → Fin q)
    (hinf : ∀ m : ℕ, ∃ j : ℕ, digit q c (m + j + 1) < q - 1)
    (w : Fin L → Fin q) (n : ℕ) :
    (∀ j : Fin L, digit q c (n + j.1) = (w j).1) ↔
      ((blockVal q w : ℝ) / (q : ℝ) ^ L ≤ Int.fract ((q : ℝ) ^ n * alpha q c) ∧
       Int.fract ((q : ℝ) ^ n * alpha q c) < ((blockVal q w + 1 : ℕ) : ℝ) / (q : ℝ) ^ L) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  -- Express Int.fract (q^n * alpha q c) as blockVal(d) / q^L + tailL
  let dBlk : Fin L → Fin q := fun j => ⟨digit q c (n + j.1), digit_lt q hq c (n + j.1)⟩
  have hfract_eq : Int.fract ((q : ℝ) ^ n * alpha q c) =
      (blockVal q dBlk : ℝ) / (q : ℝ) ^ L + alphaTail q c (n + L - 1) / (q : ℝ) ^ (L - 1) := by
    rcases q_pow_mul_alpha_eq q hq c n with ⟨m, hm⟩
    -- Split ∑_{j=0}^∞ digit(n+j) / q^{j+1} at L
    have hsplit : (digit q c n : ℝ) / (q : ℝ) + alphaTail q c n =
        (blockVal q dBlk : ℝ) / (q : ℝ) ^ L + alphaTail q c (n + L - 1) / (q : ℝ) ^ (L - 1) := by
      have hshift_sum : Summable (fun j : ℕ => (digit q c (n + j) : ℝ) / (q : ℝ) ^ (j + 1)) := by
        have h1 := (summable_alpha_terms q hq c).comp_injective (fun a b (h : a + n = b + n) => by omega)
        refine (h1.mul_left ((q : ℝ) ^ n)).congr fun j => ?_
        dsimp only [Function.comp_apply]
        have hpow : (q : ℝ) ^ (j + n + 1) = (q : ℝ) ^ n * (q : ℝ) ^ (j + 1) := by rw [← pow_add]; congr 1; omega
        rw [hpow, show j + n = n + j by omega]; field_simp
      have hlhs : (digit q c n : ℝ) / (q : ℝ) + alphaTail q c n =
          ∑' j : ℕ, (digit q c (n + j) : ℝ) / (q : ℝ) ^ (j + 1) := by
        rw [hshift_sum.tsum_eq_zero_add]
        simp only [add_zero, zero_add, pow_one]
        rfl
      have hrhs_split := hshift_sum.sum_add_tsum_nat_add L
      rw [hlhs, ← hrhs_split]
      congr 1
      · unfold blockVal dBlk
        rw [Fin.sum_univ_eq_sum_range (fun j => digit q c (n + j) * q ^ (L - 1 - j)),
          Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjL : j < L := Finset.mem_range.mp hj
        have hpow : (q : ℝ) ^ L = (q : ℝ) ^ (j + 1) * (q : ℝ) ^ (L - 1 - j) := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.cast_mul, Nat.cast_pow, hpow]; field_simp
      · unfold alphaTail
        rw [div_eq_mul_inv, ← tsum_mul_right]
        refine tsum_congr fun j => ?_
        have hidx2 : n + (j + L) = n + L - 1 + j + 1 := by omega
        have hpow : (q : ℝ) ^ (j + L + 1) = (q : ℝ) ^ (j + 2) * (q : ℝ) ^ (L - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, hidx2, div_mul_eq_div_div, div_eq_mul_inv]
    have hrem_nonneg : 0 ≤ alphaTail q c (n + L - 1) / (q : ℝ) ^ (L - 1) :=
      div_nonneg (alphaTail_nonneg q c _) (by positivity)
    have hrem_lt : alphaTail q c (n + L - 1) / (q : ℝ) ^ (L - 1) < 1 / (q : ℝ) ^ L := by
      have h1 := alphaTail_lt_inv_q q hq c (n + L - 1) (hinf (n + L - 1))
      have h2 := div_lt_div_of_pos_right h1 (by positivity : (0 : ℝ) < (q : ℝ) ^ (L - 1))
      have hpow : (q : ℝ) * (q : ℝ) ^ (L - 1) = (q : ℝ) ^ L := by
        rw [← pow_succ']; congr 1; omega
      rwa [div_div, hpow] at h2
    have hval_lt1 : (blockVal q dBlk : ℝ) / (q : ℝ) ^ L +
        alphaTail q c (n + L - 1) / (q : ℝ) ^ (L - 1) < 1 := by
      have hbl : blockVal q dBlk + 1 ≤ q ^ L := Nat.succ_le_of_lt (blockVal_lt q hq dBlk)
      have hbl_r : ((blockVal q dBlk : ℝ) + 1) / (q : ℝ) ^ L ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hbl
      rw [add_div] at hbl_r
      linarith
    have htotal : (q : ℝ) ^ n * alpha q c =
        ((blockVal q dBlk : ℝ) / (q : ℝ) ^ L + alphaTail q c (n + L - 1) / (q : ℝ) ^ (L - 1)) +
        (m : ℝ) := by
      rw [hm, add_assoc, hsplit]; ring
    rw [htotal, Int.fract_add_intCast, Int.fract_eq_self]
    exact ⟨add_nonneg (by positivity) hrem_nonneg, hval_lt1⟩
  have hrem_nonneg : 0 ≤ alphaTail q c (n + L - 1) / (q : ℝ) ^ (L - 1) :=
    div_nonneg (alphaTail_nonneg q c _) (by positivity)
  have hrem_lt : alphaTail q c (n + L - 1) / (q : ℝ) ^ (L - 1) < 1 / (q : ℝ) ^ L := by
    have h1 := alphaTail_lt_inv_q q hq c (n + L - 1) (hinf (n + L - 1))
    have h2 := div_lt_div_of_pos_right h1 (by positivity : (0 : ℝ) < (q : ℝ) ^ (L - 1))
    have hpow : (q : ℝ) * (q : ℝ) ^ (L - 1) = (q : ℝ) ^ L := by rw [← pow_succ']; congr 1; omega
    rwa [div_div, hpow] at h2
  -- Prove blockVal is injective on Fin L → Fin q
  have hbv_inj : ∀ u v : Fin L → Fin q, blockVal q u = blockVal q v → u = v := by
    clear hfract_eq hrem_nonneg hrem_lt dBlk hL w c hinf n
    induction L with
    | zero => intro u v _; funext j; exact Fin.elim0 j
    | succ k ih =>
      intro u v heq
      unfold blockVal at heq
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
      have hrew : ∀ f : Fin (k + 1) → Fin q,
          (∑ x : Fin k, (f x.succ).1 * q ^ (k + 1 - 1 - x.succ.1)) =
          blockVal q (fun x => f x.succ) := fun f => by
        unfold blockVal; refine Finset.sum_congr rfl fun x _ => by congr 2; simp; omega
      rw [hrew u, hrew v] at heq
      have hsub0 : k + 1 - 1 - (0 : Fin (k + 1)).1 = k := by simp
      rw [hsub0] at heq
      have hu_lt := blockVal_lt q hq (fun x => u x.succ)
      have hv_lt := blockVal_lt q hq (fun x => v x.succ)
      have hdiv_eq : (u 0).1 = (v 0).1 := by
        have h1 := congrArg (· / q ^ k) heq
        have hqkp : 0 < q ^ k := by positivity
        rw [mul_comm (u 0).1, mul_comm (v 0).1, Nat.mul_add_div hqkp, Nat.mul_add_div hqkp,
          Nat.div_eq_of_lt hu_lt, Nat.div_eq_of_lt hv_lt] at h1
        simpa using h1
      have hrem_eq : blockVal q (fun x => u x.succ) = blockVal q (fun x => v x.succ) := by
        rw [hdiv_eq] at heq; omega
      have htail_eq := ih (fun x => u x.succ) (fun x => v x.succ) hrem_eq
      funext j
      refine Fin.cases (Fin.ext hdiv_eq) (fun i => congrFun htail_eq i) j
  rw [hfract_eq]
  constructor
  · intro hall
    have heq_fn : dBlk = w := by funext j; exact Fin.ext (hall j)
    rw [heq_fn]
    push_cast
    rw [add_div]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    have hqLpos : (0 : ℝ) < (q : ℝ) ^ L := by positivity
    have h1 : (blockVal q w : ℝ) < (blockVal q dBlk : ℝ) + 1 := by
      have : (blockVal q w : ℝ) / (q : ℝ) ^ L < ((blockVal q dBlk : ℝ) + 1) / (q : ℝ) ^ L := by
        rw [add_div]; linarith
      exact (div_lt_div_iff_of_pos_right hqLpos).mp this
    have h2 : (blockVal q dBlk : ℝ) < (blockVal q w : ℝ) + 1 := by
      have : (blockVal q dBlk : ℝ) / (q : ℝ) ^ L < ((blockVal q w : ℝ) + 1) / (q : ℝ) ^ L := by
        have hcast : ((blockVal q w + 1 : ℕ) : ℝ) = (blockVal q w : ℝ) + 1 := by push_cast; rfl
        rw [← hcast]; linarith
      exact (div_lt_div_iff_of_pos_right hqLpos).mp this
    have hbv_eq : blockVal q dBlk = blockVal q w := by
      have h1n : blockVal q w < blockVal q dBlk + 1 := by exact_mod_cast h1
      have h2n : blockVal q dBlk < blockVal q w + 1 := by exact_mod_cast h2
      omega
    have heq_fn := hbv_inj dBlk w hbv_eq
    intro j
    exact congrArg Fin.val (congrFun heq_fn j)

/-- Bijection between `Fin (q ^ L)` and `Fin L → Fin q` via `blockVal`. -/
lemma exists_block_of_lt {L q : ℕ} (hq : 2 ≤ q) :
    ∀ m : ℕ, m < q ^ L → ∃ w : Fin L → Fin q, blockVal q w = m := by
  induction L with
  | zero =>
    intro m hm
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    simp only [pow_zero] at hm
    simp [blockVal]; omega
  | succ k ih =>
    intro m hm
    have hqkp : 0 < q ^ k := by positivity
    have hdiv_lt : m / q ^ k < q := by
      rw [Nat.div_lt_iff_lt_mul hqkp]; rw [pow_succ'] at hm; linarith
    have hmod_lt : m % q ^ k < q ^ k := Nat.mod_lt m hqkp
    rcases ih (m % q ^ k) hmod_lt with ⟨w', hw'⟩
    let w : Fin (k + 1) → Fin q := Fin.cons ⟨m / q ^ k, hdiv_lt⟩ w'
    refine ⟨w, ?_⟩
    unfold blockVal
    rw [Fin.sum_univ_succ]
    have h0 : (w 0).1 = m / q ^ k := rfl
    have hsub0 : k + 1 - 1 - (0 : Fin (k + 1)).1 = k := by simp
    have hrest : (∑ x : Fin k, (w x.succ).1 * q ^ (k + 1 - 1 - x.succ.1)) = blockVal q w' := by
      unfold blockVal
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [w]
      simp only [Fin.cons_succ, Fin.val_succ]
      congr 2
      omega
    rw [h0, hsub0, hrest, hw']
    have := Nat.div_add_mod m (q ^ k)
    linarith

/-- **Theorem 5.1 (`q`-Normality & Zero Discrepancy of `α(c)`):**
If all nonzero character sums `S_t(N, c)/N → 0`, then `alpha q c` is `q`-normal AND
`discrepancy (fun n => q^n * alpha q c) N → 0`. -/
theorem isQNormal_and_discrepancy_zero_of_charSum {q : ℕ} (hq : 2 ≤ q) {c : ℕ → Fin q}
    (hchar : ∀ (L : ℕ) (_ : 1 ≤ L) (t : Fin L → Fin q),
      (∃ s : Fin L, (t s).1 ≠ 0) →
      Tendsto (fun N : ℕ => charSum q t N c / (N : ℂ)) atTop (nhds 0)) :
    IsQNormal q (alpha q c) ∧
    Tendsto (fun N : ℕ => discrepancy (fun n => (q : ℝ) ^ n * alpha q c) N) atTop (nhds 0) ∧
    (∀ n : ℕ, ∃ j : ℕ, digit q c (n + j + 1) < q - 1) := by
  -- Step 1: digit 0 has frequency 1/q > 0, so digit is never eventually q - 1
  have hfreq0 : Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => digit q c n = 0)).card : ℝ) / (N : ℝ))
      atTop (nhds (1 / (q : ℝ))) := by
    have h := tendsto_block_freq hq hchar (L := 1) le_rfl (fun _ => ⟨0, by omega⟩)
    simpa [Fin.forall_fin_one] using h
  have hinf := exists_digit_lt_q_sub_one_of_freq hq hfreq0
  -- Step 2: Every q-adic interval [m/q^L, (m+1)/q^L) has exact asymptotic frequency 1/q^L
  have hqadic_freq : ∀ (L : ℕ) (_ : 1 ≤ L) (m : ℕ) (_ : m < q ^ L),
      Tendsto (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n =>
          (m : ℝ) / (q : ℝ) ^ L ≤ Int.fract ((q : ℝ) ^ n * alpha q c) ∧
          Int.fract ((q : ℝ) ^ n * alpha q c) < ((m + 1 : ℕ) : ℝ) / (q : ℝ) ^ L)).card : ℝ) / (N : ℝ))
        atTop (nhds (1 / (q : ℝ) ^ L)) := by
    intro L hL m hm
    rcases exists_block_of_lt hq m hm with ⟨w, rfl⟩
    have hbf := tendsto_block_freq hq hchar hL w
    refine hbf.congr fun N => ?_
    congr 3
    ext n
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact fract_q_pow_alpha_in_qadic_iff hq hL c hinf w n
  -- Step 3: Uniform discrepancy → 0 (via finite q-adic grid of mesh 1/q^L)
  have hdisc0 : Tendsto (fun N : ℕ => discrepancy (fun n => (q : ℝ) ^ n * alpha q c) N) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose L ≥ 1 such that 4 / q^L < ε
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (4 / ε)
    let L : ℕ := max 1 L₀
    have hL1 : 1 ≤ L := le_max_left _ _
    have hqL_gt : 4 / ε < (q : ℝ) ^ L := by
      have h2L : L < 2 ^ L := Nat.lt_two_pow_self
      have hqpow : 2 ^ L ≤ q ^ L := Nat.pow_le_pow_left hq L
      have hL_ge : L₀ ≤ L := le_max_right _ _
      have hcast : (L₀ : ℝ) < (q : ℝ) ^ L := by exact_mod_cast (by omega : L₀ < q ^ L)
      exact lt_trans hL₀ hcast
    have h4qL : 4 / (q : ℝ) ^ L < ε := by
      have hqLp : (0 : ℝ) < (q : ℝ) ^ L := by positivity
      rw [div_lt_iff₀ hqLp]; rw [div_lt_iff₀ hε] at hqL_gt; linarith
    -- Uniformly over all m ∈ Fin (q^L), eventually the q-adic cell error is < 1 / q^(2L)
    have hev_all : ∀ᶠ N : ℕ in atTop, ∀ m : Fin (q ^ L),
        |(((Finset.Icc 1 N).filter (fun n =>
          (m.1 : ℝ) / (q : ℝ) ^ L ≤ Int.fract ((q : ℝ) ^ n * alpha q c) ∧
          Int.fract ((q : ℝ) ^ n * alpha q c) < ((m.1 + 1 : ℕ) : ℝ) / (q : ℝ) ^ L)).card : ℝ) / (N : ℝ) -
          1 / (q : ℝ) ^ L| < 1 / ((q : ℝ) ^ L * (q : ℝ) ^ L) := by
      rw [Filter.eventually_all]
      intro m
      have hconv := Metric.tendsto_atTop.mp (hqadic_freq L hL1 m.1 m.2)
        (1 / ((q : ℝ) ^ L * (q : ℝ) ^ L)) (by positivity)
      rcases hconv with ⟨N_m, hN_m⟩
      filter_upwards [Filter.eventually_ge_atTop N_m] with N hN
      simpa [Real.dist_eq] using hN_m N hN
    rcases Filter.eventually_atTop.mp hev_all with ⟨N₁, hN₁⟩
    refine ⟨max N₁ 1, fun N hN => ?_⟩
    have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_geN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [Real.dist_eq, sub_zero]
    have hdisc_nonneg : 0 ≤ discrepancy (fun n => (q : ℝ) ^ n * alpha q c) N := by
      have h0 := le_discrepancy (fun n => (q : ℝ) ^ n * alpha q c) N (a := 0) (b := 0) le_rfl le_rfl (by norm_num)
      exact le_trans (abs_nonneg _) h0
    rw [abs_of_nonneg hdisc_nonneg]
    -- Show every interval [a, b) ⊆ [0, 1] has error ≤ 3 / q^L < 4 / q^L < ε!
    have hsup_le : discrepancy (fun n => (q : ℝ) ^ n * alpha q c) N ≤ 3 / (q : ℝ) ^ L := by
      unfold discrepancy
      refine csSup_le ⟨|(((Finset.Icc 1 N).filter (fun n => (0 : ℝ) ≤ Int.fract ((q : ℝ) ^ n * alpha q c) ∧
          Int.fract ((q : ℝ) ^ n * alpha q c) < 0)).card : ℝ) / (N : ℝ) - (0 - 0)|,
          0, 0, le_rfl, le_rfl, by norm_num, rfl⟩ ?_
      rintro r ⟨a, b, ha, hab, hb, rfl⟩
      -- Partition cells into inner cells (⊆ [a, b)) and outer cells (covering [a, b))
      let cell (m : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun n =>
        (m : ℝ) / (q : ℝ) ^ L ≤ Int.fract ((q : ℝ) ^ n * alpha q c) ∧
        Int.fract ((q : ℝ) ^ n * alpha q c) < ((m + 1 : ℕ) : ℝ) / (q : ℝ) ^ L)
      let S_ab : Finset ℕ := (Finset.Icc 1 N).filter (fun n =>
        a ≤ Int.fract ((q : ℝ) ^ n * alpha q c) ∧ Int.fract ((q : ℝ) ^ n * alpha q c) < b)
      let kA : ℕ := Nat.floor (a * (q : ℝ) ^ L)
      let kB : ℕ := Nat.ceil (b * (q : ℝ) ^ L)
      have hkA_le : (kA : ℝ) / (q : ℝ) ^ L ≤ a := by
        rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
      have ha_lt : a < ((kA + 1 : ℕ) : ℝ) / (q : ℝ) ^ L := by
        rw [lt_div_iff₀ (by positivity)]; push_cast; exact Nat.lt_floor_add_one _
      have hb_le : b ≤ (kB : ℝ) / (q : ℝ) ^ L := by
        rw [le_div_iff₀ (by positivity)]; exact Nat.le_ceil _
      have hkB_le_qL : kB ≤ q ^ L := by
        refine Nat.ceil_le.mpr ?_
        have : b * (q : ℝ) ^ L ≤ 1 * (q : ℝ) ^ L := mul_le_mul_of_nonneg_right hb (by positivity)
        simpa using this
      have hkB_lt : (kB : ℝ) / (q : ℝ) ^ L < b + 1 / (q : ℝ) ^ L := by
        have hb0 : 0 ≤ b := le_trans ha hab
        have h1 : (kB : ℝ) < b * (q : ℝ) ^ L + 1 := Nat.ceil_lt_add_one (by positivity)
        have hqLp : (0 : ℝ) < (q : ℝ) ^ L := by positivity
        rw [div_lt_iff₀ hqLp, add_mul, one_div_mul_cancel hqLp.ne']
        exact h1
      have hcell_disj : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (cell m₁) (cell m₂) := by
        intro m₁ m₂ hne
        rw [Finset.disjoint_left]
        intro n h1 h2
        have h1f := (Finset.mem_filter.mp h1).2
        have h2f := (Finset.mem_filter.mp h2).2
        have hqLp : (0 : ℝ) < (q : ℝ) ^ L := by positivity
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((m₁ + 1 : ℕ) : ℝ) / (q : ℝ) ^ L ≤ (m₂ : ℝ) / (q : ℝ) ^ L :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (le_of_lt hqLp)
          linarith
        · have : ((m₂ + 1 : ℕ) : ℝ) / (q : ℝ) ^ L ≤ (m₁ : ℝ) / (q : ℝ) ^ L :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (le_of_lt hqLp)
          linarith
      -- Upper bound: S_ab ⊆ ⋃_{m ∈ Ico kA kB} cell m
      have hSab_sub : S_ab ⊆ (Finset.Ico kA kB).biUnion cell := by
        intro n hn
        have hnI := (Finset.mem_filter.mp hn).1
        have hnf := (Finset.mem_filter.mp hn).2
        let m := Nat.floor (Int.fract ((q : ℝ) ^ n * alpha q c) * (q : ℝ) ^ L)
        have hm_lo : (m : ℝ) / (q : ℝ) ^ L ≤ Int.fract ((q : ℝ) ^ n * alpha q c) := by
          rw [div_le_iff₀ (by positivity)]
          exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (by positivity))
        have hm_hi : Int.fract ((q : ℝ) ^ n * alpha q c) < ((m + 1 : ℕ) : ℝ) / (q : ℝ) ^ L := by
          rw [lt_div_iff₀ (by positivity)]; push_cast; exact Nat.lt_floor_add_one _
        have hm_ge : kA ≤ m := Nat.floor_mono (mul_le_mul_of_nonneg_right hnf.1 (by positivity))
        have hm_lt : m < kB := by
          have : (m : ℝ) < (kB : ℝ) := by
            have : (m : ℝ) / (q : ℝ) ^ L < (kB : ℝ) / (q : ℝ) ^ L := by linarith
            exact (div_lt_div_iff_of_pos_right (by positivity)).mp this
          exact_mod_cast this
        exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm_ge, hm_lt⟩,
          Finset.mem_filter.mpr ⟨hnI, hm_lo, hm_hi⟩⟩
      -- Lower bound: ⋃_{m ∈ Ico (kA + 1) (kB - 1)} cell m ⊆ S_ab
      have hsub_Sab : (Finset.Ico (kA + 1) (kB - 1)).biUnion cell ⊆ S_ab := by
        intro n hn
        rcases Finset.mem_biUnion.mp hn with ⟨m, hm, hnc⟩
        have hmI := Finset.mem_Ico.mp hm
        have hnI := (Finset.mem_filter.mp hnc).1
        have hnf := (Finset.mem_filter.mp hnc).2
        have hlo : a ≤ (m : ℝ) / (q : ℝ) ^ L := by
          have : ((kA + 1 : ℕ) : ℝ) / (q : ℝ) ^ L ≤ (m : ℝ) / (q : ℝ) ^ L :=
            div_le_div_of_nonneg_right (by exact_mod_cast hmI.1) (by positivity)
          linarith
        have hhi : ((m + 1 : ℕ) : ℝ) / (q : ℝ) ^ L ≤ b := by
          have hm1_le : m + 1 ≤ kB - 1 := Nat.succ_le_of_lt hmI.2
          have hkB_pos : 1 ≤ kB := by omega
          have h1 : ((kB - 1 : ℕ) : ℝ) ≤ b * (q : ℝ) ^ L := by
            have hlt_b : (kB : ℝ) - 1 < b * (q : ℝ) ^ L := by
              have hnot : ¬ b * (q : ℝ) ^ L ≤ ((kB - 1 : ℕ) : ℝ) := by
                intro hle
                have := Nat.ceil_le.mpr hle
                omega
              push_neg at hnot
              rwa [Nat.cast_sub hkB_pos, Nat.cast_one] at hnot
            rw [Nat.cast_sub hkB_pos, Nat.cast_one]; linarith
          have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((kB - 1 : ℕ) : ℝ) := by exact_mod_cast hm1_le
          rw [div_le_iff₀ (by positivity)]; linarith
        exact Finset.mem_filter.mpr ⟨hnI, le_trans hlo hnf.1, lt_of_lt_of_le hnf.2 hhi⟩
      -- Sum cell bounds over any interval Ico u v with v ≤ q^L
      have hIco_bound : ∀ u v : ℕ, v ≤ q ^ L →
          |((((Finset.Ico u v).biUnion cell).card : ℝ) / (N : ℝ)) -
            (((v - u : ℕ) : ℝ) / (q : ℝ) ^ L)| ≤ 1 / (q : ℝ) ^ L := by
        intro u v hv
        rw [Finset.card_biUnion (fun m₁ _ m₂ _ hne => hcell_disj m₁ m₂ hne),
          Nat.cast_sum, Finset.sum_div]
        have hlen : (((v - u : ℕ) : ℝ) / (q : ℝ) ^ L) =
            ∑ _m ∈ Finset.Ico u v, (1 : ℝ) / (q : ℝ) ^ L := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
        rw [hlen, ← Finset.sum_sub_distrib]
        calc
          |∑ m ∈ Finset.Ico u v, (((cell m).card : ℝ) / (N : ℝ) - 1 / (q : ℝ) ^ L)|
              ≤ ∑ m ∈ Finset.Ico u v, |((cell m).card : ℝ) / (N : ℝ) - 1 / (q : ℝ) ^ L| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.Ico u v, (1 / ((q : ℝ) ^ L * (q : ℝ) ^ L)) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm_lt : m < q ^ L := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hv
                exact le_of_lt (hN₁ N hN_geN1 ⟨m, hm_lt⟩)
          _ = ((Finset.Ico u v).card : ℝ) * (1 / ((q : ℝ) ^ L * (q : ℝ) ^ L)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (q : ℝ) ^ L * (1 / ((q : ℝ) ^ L * (q : ℝ) ^ L)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                rw [Nat.card_Ico]; exact_mod_cast (by omega : v - u ≤ q ^ L)
          _ = 1 / (q : ℝ) ^ L := by
                have : (q : ℝ) ^ L ≠ 0 := by positivity
                field_simp
      have hub_card : (S_ab.card : ℝ) / (N : ℝ) ≤
          (((Finset.Ico kA kB).biUnion cell).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSab_sub) (le_of_lt hNpos)
      have hlb_card : (((Finset.Ico (kA + 1) (kB - 1)).biUnion cell).card : ℝ) / (N : ℝ) ≤
          (S_ab.card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_Sab) (le_of_lt hNpos)
      have hub_err := (abs_le.mp (hIco_bound kA kB hkB_le_qL)).2
      have hlb_err := (abs_le.mp (hIco_bound (kA + 1) (kB - 1) (by omega))).1
      have hkA_le_kB : kA ≤ kB := by
        have : (kA : ℝ) ≤ (kB : ℝ) := by
          have : (kA : ℝ) / (q : ℝ) ^ L ≤ (kB : ℝ) / (q : ℝ) ^ L := by linarith
          exact (div_le_div_iff_of_pos_right (by positivity)).mp this
        exact_mod_cast this
      have hdiff_ub : ((kB - kA : ℕ) : ℝ) / (q : ℝ) ^ L ≤ (b - a) + 2 / (q : ℝ) ^ L := by
        rw [Nat.cast_sub hkA_le_kB, sub_div]
        have ha_ge : (kA : ℝ) / (q : ℝ) ^ L > a - 1 / (q : ℝ) ^ L := by
          have : ((kA + 1 : ℕ) : ℝ) / (q : ℝ) ^ L = (kA : ℝ) / (q : ℝ) ^ L + 1 / (q : ℝ) ^ L := by
            push_cast; rw [add_div]
          linarith
        have h2div : 2 / (q : ℝ) ^ L = 1 / (q : ℝ) ^ L + 1 / (q : ℝ) ^ L := by ring
        linarith
      have hdiff_lb : (b - a) - 2 / (q : ℝ) ^ L ≤ (((kB - 1) - (kA + 1) : ℕ) : ℝ) / (q : ℝ) ^ L := by
        by_cases hsmall : kB - 1 ≤ kA + 1
        · have hsub0 : (kB - 1) - (kA + 1) = 0 := by omega
          rw [hsub0, Nat.cast_zero, zero_div]
          have : (kB : ℝ) ≤ (kA : ℝ) + 2 := by exact_mod_cast (by omega : kB ≤ kA + 2)
          have hdiv : (kB : ℝ) / (q : ℝ) ^ L ≤ (kA : ℝ) / (q : ℝ) ^ L + 2 / (q : ℝ) ^ L := by
            rw [← add_div]; exact div_le_div_of_nonneg_right this (by positivity)
          linarith
        · push_neg at hsmall
          have hcast : (((kB - 1) - (kA + 1) : ℕ) : ℝ) = (kB : ℝ) - (kA : ℝ) - 2 := by
            have hkB2 : 2 ≤ kB := by omega
            have h1 : (kB - 1) - (kA + 1) = kB - (kA + 2) := by omega
            rw [h1, Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast]
          have hdiv : ((kB : ℝ) - (kA : ℝ) - 2) / (q : ℝ) ^ L =
              (kB : ℝ) / (q : ℝ) ^ L - (kA : ℝ) / (q : ℝ) ^ L - 2 / (q : ℝ) ^ L := by ring
          rw [hdiv]
          have ha_lt' : a - 1 / (q : ℝ) ^ L < (kA : ℝ) / (q : ℝ) ^ L := by
            have : ((kA + 1 : ℕ) : ℝ) / (q : ℝ) ^ L = (kA : ℝ) / (q : ℝ) ^ L + 1 / (q : ℝ) ^ L := by
              push_cast; rw [add_div]
            linarith
          have : (kA : ℝ) / (q : ℝ) ^ L ≤ a := hkA_le
          linarith
      have h3div : 3 / (q : ℝ) ^ L = 2 / (q : ℝ) ^ L + 1 / (q : ℝ) ^ L := by ring
      rw [abs_le]
      constructor <;> linarith
    have h3lt4 : 3 / (q : ℝ) ^ L < 4 / (q : ℝ) ^ L := by
      apply div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  -- Step 4: Discrepancy → 0 immediately implies IsQNormal!
  have hnorm : IsQNormal q (alpha q c) := by
    intro a b ha hab hb
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hdisc0 ε hε with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    have hle := le_discrepancy (fun n => (q : ℝ) ^ n * alpha q c) N ha hab hb
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at hlt
    have hd_nonneg : 0 ≤ discrepancy (fun n => (q : ℝ) ^ n * alpha q c) N :=
      le_trans (abs_nonneg _) hle
    rw [abs_of_nonneg hd_nonneg] at hlt
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hle hlt
  exact ⟨hnorm, hdisc0, hinf⟩

/-- Every `q`-normal real number is irrational! -/
theorem irrational_of_isQNormal {q : ℕ} {α : ℝ} (hnorm : IsQNormal q α) :
    Irrational α := by
  rintro ⟨r, rfl⟩
  -- For r = r.num / r.den, every {q^n * r} is an integer multiple of 1 / r.den,
  -- so NO point falls in [1 / (2 * r.den), 1 / r.den)!
  let d : ℕ := r.den
  have hd_pos : 0 < d := r.pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let a : ℝ := 1 / (2 * (d : ℝ))
  let b : ℝ := 1 / (d : ℝ)
  have ha : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]; rw [div_le_div_iff₀ (by positivity) hd_posR]; linarith
  have hb : b ≤ 1 := by
    dsimp [b]; rw [div_le_one hd_posR]; exact_mod_cast hd_pos
  have hEmpty : ∀ n : ℕ, ¬ (a ≤ Int.fract ((q : ℝ) ^ n * (r : ℝ)) ∧
      Int.fract ((q : ℝ) ^ n * (r : ℝ)) < b) := by
    intro n ⟨hlo, hhi⟩
    have hr_eq : (r : ℝ) = (r.num : ℝ) / (d : ℝ) := Rat.cast_def r
    have hprod : (q : ℝ) ^ n * (r : ℝ) = (((q : ℤ) ^ n * r.num : ℤ) : ℝ) / (d : ℝ) := by
      rw [hr_eq]; push_cast; ring
    have hdmul : Int.fract ((q : ℝ) ^ n * (r : ℝ)) * (d : ℝ) =
        (((q : ℤ) ^ n * r.num - ⌊(q : ℝ) ^ n * (r : ℝ)⌋ * (d : ℤ) : ℤ) : ℝ) := by
      rw [Int.fract, sub_mul, hprod]
      have hdne : (d : ℝ) ≠ 0 := hd_posR.ne'
      push_cast; field_simp
    have hlo_d : (1 : ℝ) / 2 ≤ Int.fract ((q : ℝ) ^ n * (r : ℝ)) * (d : ℝ) := by
      have := mul_le_mul_of_nonneg_right hlo (le_of_lt hd_posR)
      have ha_mul : a * (d : ℝ) = 1 / 2 := by dsimp [a]; field_simp
      linarith
    have hhi_d : Int.fract ((q : ℝ) ^ n * (r : ℝ)) * (d : ℝ) < 1 := by
      have := mul_lt_mul_of_pos_right hhi hd_posR
      have hb_mul : b * (d : ℝ) = 1 := by dsimp [b]; field_simp
      linarith
    rw [hdmul] at hlo_d hhi_d
    set k : ℤ := (q : ℤ) ^ n * r.num - ⌊(q : ℝ) ^ n * (r : ℝ)⌋ * (d : ℤ)
    have hk_pos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk_lt1 : k < 1 := by exact_mod_cast hhi_d
    omega
  have htend := hnorm a b ha hab hb
  have hconst0 : (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n =>
        a ≤ Int.fract ((q : ℝ) ^ n * (r : ℝ)) ∧ Int.fract ((q : ℝ) ^ n * (r : ℝ)) < b)).card : ℝ) / (N : ℝ)) =
      fun _ => (0 : ℝ) := by
    funext N
    have hemp : (Finset.Icc 1 N).filter (fun n =>
        a ≤ Int.fract ((q : ℝ) ^ n * (r : ℝ)) ∧ Int.fract ((q : ℝ) ^ n * (r : ℝ)) < b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun n _ => hEmpty n
    simp [hemp]
  rw [hconst0] at htend
  have heq0 : (0 : ℝ) = b - a := tendsto_nhds_unique tendsto_const_nhds htend
  have hpos : 0 < b - a := by
    dsimp [a, b]
    have : 1 / (d : ℝ) - 1 / (2 * (d : ℝ)) = 1 / (2 * (d : ℝ)) := by field_simp; ring
    rw [this]; positivity
  linarith

end Normality

/-! ## Section 6: Master Resolution Theorem (`de_koninck_katai_conjecture_disproved`) -/

section MainTheorem

/-- **Main Theorem (`de_koninck_katai_conjecture_disproved`):**
Complete disproof of the Conjecture on p. 229 of De Koninck & Kátai (2015,
*Annales Univ. Sci. Budapest., Sect. Comp.* **44**, 227–232) for **every** integer base `q ≥ 2`:

For every `q ≥ 2`, there exist an irrational `q`-normal real number `α` (with
`D(q^1 α, ..., q^N α) → 0`) and a **single fixed** additive arithmetic function `h ∈ 𝒜` such that:
1. `{h(n) + q^n α} ∈ [0, 1/q)` for every `n ≥ 1`,
2. `D(h(1) + q^1 α, ..., h(N) + q^N α) ≥ 1 - 1/q ≥ 1/2` for every `N ≥ 1`, and
3. `sup_{h' ∈ 𝒜} D(h'(1) + q^1 α, ..., h'(N) + q^N α)` does **not** tend to `0` as `N → ∞`. -/
theorem de_koninck_katai_conjecture_disproved (q : ℕ) (hq : 2 ≤ q) :
    ∃ α : ℝ, Irrational α ∧ IsQNormal q α ∧
      Tendsto (fun N : ℕ => discrepancy (fun n => (q : ℝ) ^ n * α) N) atTop (nhds 0) ∧
      ∃ h : ℕ → ℝ, IsAdditive h ∧
        (∀ n : ℕ, 1 ≤ n →
          0 ≤ Int.fract (h n + (q : ℝ) ^ n * α) ∧ Int.fract (h n + (q : ℝ) ^ n * α) < 1 / (q : ℝ)) ∧
        (∀ N : ℕ, 1 ≤ N →
          1 - 1 / (q : ℝ) ≤ discrepancy (fun n => h n + (q : ℝ) ^ n * α) N) ∧
        ¬ Tendsto (fun N : ℕ =>
            sSup { r : ℝ | ∃ h' : ℕ → ℝ, IsAdditive h' ∧
              r = discrepancy (fun n => h' n + (q : ℝ) ^ n * α) N })
          atTop (nhds 0) := by
  rcases exists_equidistributed_assignment q hq with ⟨c, hc⟩
  rcases isQNormal_and_discrepancy_zero_of_charSum hq hc with ⟨hnorm, hdisc0, hinf⟩
  refine ⟨alpha q c, irrational_of_isQNormal hnorm, hnorm, hdisc0,
    hAdd q c, hAdd_isAdditive q c, ?_, ?_, ?_⟩
  · intro n hn
    rw [fract_z_eq_tail q hq c (by omega) (hinf n)]
    exact ⟨alphaTail_nonneg q c n, alphaTail_lt_inv_q q hq c n (hinf n)⟩
  · intro N hN
    exact discrepancy_z_ge q hq c hinf hN
  · intro htend0
    -- For every N ≥ 1, the supremum over h' ∈ 𝒜 is ≥ D(z_1(h, α), ..., z_N(h, α)) ≥ 1 - 1/q ≥ 1/2
    have hge_half : ∀ N : ℕ, 1 ≤ N →
        (1 : ℝ) / 2 ≤ sSup { r : ℝ | ∃ h' : ℕ → ℝ, IsAdditive h' ∧
          r = discrepancy (fun n => h' n + (q : ℝ) ^ n * alpha q c) N } := by
      intro N hN
      have hbdd : BddAbove { r : ℝ | ∃ h' : ℕ → ℝ, IsAdditive h' ∧
          r = discrepancy (fun n => h' n + (q : ℝ) ^ n * alpha q c) N } := by
        refine ⟨2, ?_⟩
        rintro r ⟨h', _, rfl⟩
        exact discrepancy_le_two _ N
      have hle_sup := le_csSup hbdd ⟨hAdd q c, hAdd_isAdditive q c, rfl⟩
      have hdisc_ge := discrepancy_z_ge q hq c hinf hN
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hinv_le : 1 / (q : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hlim_ge : (1 : ℝ) / 2 ≤ 0 :=
      ge_of_tendsto htend0 (Filter.eventually_atTop.mpr ⟨1, hge_half⟩)
    linarith

end MainTheorem

end DeKoninckKataiDisproof

#print axioms DeKoninckKataiDisproof.hAdd_isAdditive
#print axioms DeKoninckKataiDisproof.discrepancy_z_ge
#print axioms DeKoninckKataiDisproof.sum_norm_sq_charSum_eq
#print axioms DeKoninckKataiDisproof.card_smooth_le_rankin
#print axioms DeKoninckKataiDisproof.second_moment_bound
#print axioms DeKoninckKataiDisproof.exists_equidistributed_assignment
#print axioms DeKoninckKataiDisproof.de_koninck_katai_conjecture_disproved
