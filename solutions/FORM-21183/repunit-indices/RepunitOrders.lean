import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace RepunitIndices

/-- The length-m repunit in base b, including the empty sum. -/
def rep (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => rep b m + b^m

theorem geometric (b m : ℕ) (hb : 0 < b) :
    b^m = 1 + (b-1)*rep b m := by
  cases b with
  | zero => omega
  | succ t =>
    induction m with
    | zero => simp [rep]
    | succ m ih =>
      simp only [rep, pow_succ, Nat.succ_sub_one] at *
      nlinarith

theorem rep_add (b m n : ℕ) : rep b (m+n) = rep b m + b^m*rep b n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [Nat.add_succ, rep, ih, rep, pow_add]
    ring

theorem rep_divides {m n : ℕ} (h : m ∣ n) (b : ℕ) : rep b m ∣ rep b n := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [Nat.mul_succ, rep_add]
    exact dvd_add ih (dvd_mul_left _ _)

/-- A base-a repunit read in blocks of L digits has multiplicative order
    exactly L times its number of blocks, for every length of at least two. -/
theorem rep_order (a L k : ℕ) (ha : 1 < a) (hL : 0 < L) :
    orderOf (a : ZMod (rep (a^L) (k+2))) = L*(k+2) := by
  let N := rep (a^L) (k+2)
  let d := orderOf (a : ZMod N)
  change d = L*(k+2)
  have apos : 0 < a := by omega
  have bpos := pow_pos apos L
  have hprev : 0 < rep (a^L) (k+1) := by
    change 0 < rep (a^L) k + (a^L)^k
    have := pow_pos bpos k
    omega
  have hlast : a^(L*(k+1)) < N := by
    change a^(L*(k+1)) < rep (a^L) (k+1) + (a^L)^(k+1)
    rw [pow_mul]
    omega
  have hN : 1 < N := lt_of_le_of_lt (Nat.one_le_pow _ _ apos) hlast
  have period : a^(L*(k+2)) = 1+(a^L-1)*N := by
    rw [pow_mul]
    exact geometric _ _ bpos
  have hp : (a : ZMod N)^(L*(k+2)) = 1 := by
    have h := congrArg (fun t : ℕ => (t : ZMod N)) period
    simpa using h
  have hd : d ∣ L*(k+2) := orderOf_dvd_of_pow_eq_one hp
  have hpos : 0 < L*(k+2) := Nat.mul_pos hL (by omega)
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
  obtain ⟨q, hq⟩ := hd
  by_contra hn
  have qbig : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp_all
  have hbound := Nat.mul_le_mul_left d qbig
  have de : d ≤ L*(k+1) := by
    simp only [Nat.mul_add, Nat.mul_one] at hq ⊢
    omega
  have hsmall := lt_of_le_of_lt (Nat.pow_le_pow_right apos de) hlast
  have heq : ((a^d : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
    simpa [d] using pow_orderOf_eq_one (a : ZMod N)
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hN] at hmod
  exact (ne_of_gt (one_lt_pow₀ ha dpos.ne')) hmod

theorem fermat_test (a L k : ℕ) (ha : 1 < a) (hL : 0 < L) :
    let N := rep (a^L) (k+2)
    (a : ZMod N)^(N-1) = 1 ↔ L*(k+2) ∣ N-1 := by
  dsimp only
  rw [← orderOf_dvd_iff_pow_eq_one, rep_order _ _ _ ha hL]

private theorem repeat_period {d e : ℕ} (f : ℕ) (hd : 1 < d)
    (h : 2^e % d = 1) : 2^(e*f) % d = 1 := by
  have H : Nat.ModEq d (2^e) 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hd] using h
  simpa only [Nat.ModEq, ← pow_mul, one_pow, Nat.mod_eq_of_lt hd] using H.pow f

set_option maxRecDepth 8192

/-- Seed certificates for all composite minimal indices of the divisor theorem. -/
theorem nine_seed : 1387 ∣ rep 4 9 ∧ 1387 = 19*73 ∧ 2^1386 % 1387 = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have H := @repeat_period 1387 18 77 (by decide) (by decide)
  norm_num only [Nat.reduceMul] at H
  exact H

theorem eight_seed : 4369 ∣ rep 4 8 ∧ 4369 = 17*257 ∧ 2^4368 % 4369 = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have H := @repeat_period 4369 16 273 (by decide) (by decide)
  norm_num only [Nat.reduceMul] at H
  exact H

theorem twelve_seed : 1105 ∣ rep 4 12 ∧ 1105 = 5*13*17 ∧ 2^1104 % 1105 = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have H := @repeat_period 1105 24 46 (by decide) (by decide)
  norm_num only [Nat.reduceMul] at H
  exact H

theorem nine_multiples (m : ℕ) (hm : 9 ∣ m) : 1387 ∣ rep 4 m :=
  dvd_trans nine_seed.1 (rep_divides hm 4)

end RepunitIndices
