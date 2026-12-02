import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Complete Necessary-and-Sufficient Classification of the Yang–Chen–Shi / Rabago
# Product-Type Difference System (`FORM-21828`)

Formal verification of results completely resolving the open question of
Yang, Chen, and Shi (*Acta Math. Univ. Comenianae* **80**(1), 2011, 63–70) and
refuting/correcting the claimed theorems of:
  Julius Fergy T. Rabago,
  *On an Open Question Concerning Product-Type Difference Equations*,
  *Iranian Journal of Science and Technology, Transactions A: Science* **41** (2017), 1139–1145
  (`arXiv:1511.00359`), DOI `10.1007/s40995-017-0427-2` (Unsolved Science ID `FORM-21828`).

## System Studied

For positive integers `p < q`, nonzero real parameters `a, b ≠ 0`, and nonzero real sequences
`x, y : ℕ → ℝ` satisfying for all `n ≥ q`:
  `x n = a / y (n - p)`,   `y n = b * y (n - p) / (x (n - q) * y (n - q))`.

Let `d = Nat.gcd p q`, `s = p / d`, `t = q / d`, `M = Nat.lcm p q = s * q = t * p`, and `c = a / b`.
Define the exact multiplicative invariant `rho` (requiring zero logarithms and handling ALL nonzero
real solutions, positive or signed!) via `W n = x n * x (n - q)` and
  `Γ n = ∏ j ∈ range s, (W (n + (j + 1) * q)) ^ ((-1 : ℤ) ^ j)`, `rho n = (Γ n)⁻¹`.

## Main Results Formalized (Zero `sorry`, Standard Axioms Only)

1. **Exact Reduction & Shift Identities (Sections 1–2):**
   - `x_recurrence`: `x n * x (n - q) = (a / b) * x (n - p) * x (n - p - q)` for all `n ≥ 2 * q`,
     and `W_shift_mul`: `W (n + k * p) = (a / b) ^ k * W n` for all `n ≥ 2 * q - p`.
   - `Gamma_eq_odd_or_even`: alternating multiplicative telescoping gives
     `Γ n = x (n + M) * x n` when `s` is odd, and `Γ n = x n / x (n + M)` when `s` is even.
   - `Gamma_shift_M`: `Γ (n + M) = (a / b) ^ t * Γ n` when `s` is odd, and `Γ (n + M) = Γ n` when `s` is even.

2. **Complete Classification for `s = p / gcd(p, q)` Odd (Section 3):**
   - `odd_s_closed_form`: `x (n + k * (2 * M)) = (a / b) ^ (k * t) * x n` and
     `y (n + k * (2 * M)) = (b / a) ^ (k * t) * y n` for ALL `n ≥ q` and `k : ℕ`!
   - `odd_s_periodic_iff`: eventual periodicity holds iff `|a| = |b|` (period dividing `2 * M = lcm(p, 2q)`
     when `(a/b)^t = 1`, and dividing `4 * M` when `(a/b)^t = -1`).
   - `odd_s_asymptotics_lt` & `odd_s_asymptotics_gt`: fixes Rabago's Theorems 2–3 (`gcd(p, 2q)`
     misprint corrected to exact step `2 * M = lcm(p, 2q)`): for `|a| < |b|`, `x n → 0` and
     `|y n| → ∞` geometrically; for `|a| > |b|`, `|x n| → ∞` and `y n → 0` geometrically.

3. **Complete Classification for `s = p / gcd(p, q)` Even & Disproof of Rabago Theorem 1(i),(iii) (Section 4):**
   - `even_s_closed_form`: `x (n + k * M) = (rho n) ^ k * x n` and
     `y (n + k * M) = (rho (n + p)) ^ (-k) * y n` for ALL `n ≥ q` and `k : ℕ`!
   - `even_s_rho_period_p` & `even_s_rho_mul_shift_d`: `rho (n + p) = rho n` and
     `rho n * rho (n + d) = (a / b) ^ t` for ALL `n ≥ q`!
   - **Exact Necessary & Sufficient Periodicity Criterion (`even_s_periodic_iff`):**
     When `s` is even, a nonzero real solution is eventually periodic (equivalently bounded)
     **if and only if** `|a| = |b|` AND `|rho r| = 1` for all `r ∈ {q, ..., q + d - 1}`!
     (When `a = b > 0` and `x, y > 0`, `rho r = 1` gives exact period dividing `M = lcm(p, q)`.)
   - **Disproof of Rabago Theorem 1(i) & 1(iii) (`refute_rabago_thm1_constant`, `refute_rabago_thm1_two_periodic`,
     `refute_rabago_p2_q3_six_periodic`):**
     Exhibits for EVERY even `p ≥ 2`, EVERY `q > p`, and EVERY `a = b > 0`:
     (a) the constant positive 1-periodic solution `(√a, √a)`,
     (b) a continuous 1-parameter family of NON-CONSTANT strictly 2-periodic positive solutions
         `x_n = r` (even `n`), `1` (odd `n`), `y_n = a/r` (even `n`), `a` (odd `n`) for any `r > 0, r ≠ 1`,
     (c) an explicit non-constant 6-periodic positive solution `(2, 6, 3; 1, 1, 1)` at `p = 2, q = 3, a = b = 1`!
   - **Coexistence of Diverging & Decaying Subsequences (`even_s_bifurcation`, `even_s_mixed_witness_p2_q3`):**
     When `|a| = |b|` and `|rho r| ≠ 1` for some `r`, BOTH an exponentially diverging subsequence
     and an exponentially decaying subsequence coexist. When `|a| ≠ |b|`, NO solution is ever
     globally bounded/periodic (`even_s_no_bounded_of_abs_ne`), and mixed diverging+decaying
     subsequences occur (witnessed explicitly at `p = 2, q = 3, a = 2, b = 1` with step-6 ratios
     `400 > 1` and `1/50 < 1`!).
-/

open scoped BigOperators
open Finset Filter

namespace ProductDifference

/-!
## Section 1: Exact System Definition and Reduction to `W n = c * W (n - p)`
-/

/-- A nonzero real solution `(x, y)` of the Yang–Chen–Shi / Rabago product-type difference system
(System (1) of `arXiv:1511.00359`, indexed on `ℕ` starting from `0, ..., q - 1`). -/
structure IsSolution (p q : ℕ) (a b : ℝ) (x y : ℕ → ℝ) : Prop where
  hp : 1 ≤ p
  hpq : p < q
  ha : a ≠ 0
  hb : b ≠ 0
  hx_ne : ∀ n, x n ≠ 0
  hy_ne : ∀ n, y n ≠ 0
  hx_rec : ∀ n, q ≤ n → x n = a / y (n - p)
  hy_rec : ∀ n, q ≤ n → y n = b * y (n - p) / (x (n - q) * y (n - q))

/-- Pair product `W x q n = x n * x (n - q)`. -/
def W (x : ℕ → ℝ) (q n : ℕ) : ℝ := x n * x (n - q)

/-- Elimination of `y`: `x n * x (n - q) = (a / b) * x (n - p) * x (n - p - q)` for all `n ≥ 2 * q`,
equivalently `W x q (n + p) = (a / b) * W x q n` for all `n ≥ 2 * q - p`. -/
lemma W_step {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    {n : ℕ} (hn : 2 * q - p ≤ n) :
    W x q (n + p) = (a / b) * W x q n := by
  have hp := h.hp
  have hpq := h.hpq
  -- From `x (m + p) = a / y m` for all `m ≥ q - p`, deduce `y m = a / x (m + p)`
  have hy_eq : ∀ m, q - p ≤ m → y m = a / x (m + p) := by
    intro m hm
    have hx := h.hx_rec (m + p) (by omega)
    rw [Nat.add_sub_cancel] at hx
    have hym := h.hy_ne m
    have hxm := h.hx_ne (m + p)
    rw [hx]
    field_simp [h.ha, hym]
  have hy1 := hy_eq n (by omega)
  have hy2 := hy_eq (n - p) (by omega)
  have hy3 := hy_eq (n - q) (by omega)
  have hrec := h.hy_rec n (by omega)
  rw [hy1, hy2, hy3] at hrec
  rw [Nat.sub_add_cancel (by omega : p ≤ n)] at hrec
  have heq_idx : n - q + p = n + p - q := by omega
  rw [heq_idx] at hrec
  have h1 := h.hx_ne (n + p)
  have h2 := h.hx_ne n
  have h3 := h.hx_ne (n - q)
  have h4 := h.hx_ne (n + p - q)
  unfold W
  field_simp [h.ha, h.hb, h1, h2, h3, h4] at hrec ⊢
  linear_combination -hrec

lemma x_recurrence {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    {n : ℕ} (hn : 2 * q ≤ n) :
    x n * x (n - q) = (a / b) * (x (n - p) * x (n - p - q)) := by
  have hpq := h.hpq
  have hstep := W_step h (n := n - p) (by omega)
  unfold W at hstep
  rw [Nat.sub_add_cancel (by omega : p ≤ n)] at hstep
  exact hstep

lemma W_shift_mul {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    {n : ℕ} (hn : 2 * q - p ≤ n) :
    ∀ k : ℕ, W x q (n + k * p) = (a / b) ^ k * W x q n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * p = (n + k * p) + p by ring,
        W_step h (by omega), ih, pow_succ]
    ring

/-!
## Section 2: Exact Alternating Multiplicative Invariant `Γ` and `rho` (No Logarithms Needed!)
-/

/-- Alternating multiplicative product `Γ p q x n = ∏_{j=0}^{s-1} W(n + (j+1)q)^{(-1)^j}`,
where `s = p / gcd(p, q)`. -/
noncomputable def Gamma (p q : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (p / Nat.gcd p q), (W x q (n + (j + 1) * q)) ^ ((-1 : ℤ) ^ j)

/-- Exact step-`M` multiplier `rho p q x n = (Γ p q x n)⁻¹`. -/
noncomputable def rho (p q : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ := (Gamma p q x n)⁻¹

lemma Gamma_ne_zero {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y) (n : ℕ) :
    Gamma p q x n ≠ 0 := by
  unfold Gamma
  apply Finset.prod_ne_zero_iff.2
  intro j _
  apply zpow_ne_zero
  unfold W
  exact mul_ne_zero (h.hx_ne _) (h.hx_ne _)

lemma rho_ne_zero {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y) (n : ℕ) :
    rho p q x n ≠ 0 := inv_ne_zero (Gamma_ne_zero h n)

/-- Core alternating telescoping identity in `ℝˣ`:
`∏_{j=0}^{k-1} (x(n + (j+1)q) * x(n + jq))^{(-1)^j}` equals `x(n + kq) * x n` if `k` is odd,
and `x n / x(n + kq)` if `k` is even! -/
lemma alternating_W_prod (x : ℕ → ℝ) (hx : ∀ n, x n ≠ 0) (q n : ℕ) :
    ∀ k : ℕ,
      ∏ j ∈ Finset.range k, (W x q (n + (j + 1) * q)) ^ ((-1 : ℤ) ^ j) =
        if Odd k then x (n + k * q) * x n else x n / x (n + k * q) := by
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.not_odd_zero, ↓reduceIte,
      Nat.zero_mul, add_zero, div_self (hx n)]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hW : W x q (n + (k + 1) * q) = x (n + (k + 1) * q) * x (n + k * q) := by
      unfold W
      have hsub : n + (k + 1) * q - q = n + k * q := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hsub]
    rw [hW]
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · have hk1_odd : Odd (k + 1) := hk_even.add_one
      have hnot_odd : ¬ Odd k := Nat.not_odd_iff_even.2 hk_even
      rw [if_neg hnot_odd, if_pos hk1_odd, hk_even.neg_one_pow, zpow_one]
      field_simp [hx (n + k * q)]
    · have hk1_even : Even (k + 1) := hk_odd.add_one
      have hnot_odd1 : ¬ Odd (k + 1) := Nat.not_odd_iff_even.2 hk1_even
      rw [if_pos hk_odd, if_neg hnot_odd1, hk_odd.neg_one_pow, zpow_neg_one]
      field_simp [hx (n + k * q), hx (n + (k + 1) * q)]

/-- Fundamental GCD/LCM identity: `(p / gcd(p, q)) * q = lcm(p, q)` and `(q / gcd(p, q)) * p = lcm(p, q)`. -/
lemma div_gcd_mul_eq_lcm (p q : ℕ) :
    (p / Nat.gcd p q) * q = Nat.lcm p q ∧ (q / Nat.gcd p q) * p = Nat.lcm p q := by
  have hd_dvd_p : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  have hd_dvd_q : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  by_cases hd0 : Nat.gcd p q = 0
  · have hp0 : p = 0 := Nat.gcd_eq_zero_iff.1 hd0 |>.1
    have hq0 : q = 0 := Nat.gcd_eq_zero_iff.1 hd0 |>.2
    subst hp0; subst hq0; simp
  · have hgl := Nat.gcd_mul_lcm p q
    constructor
    · apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0)
      calc Nat.gcd p q * (p / Nat.gcd p q * q)
          = (Nat.gcd p q * (p / Nat.gcd p q)) * q := by ring
        _ = p * q := by rw [Nat.mul_div_cancel' hd_dvd_p]
        _ = Nat.gcd p q * Nat.lcm p q := hgl.symm
    · apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0)
      calc Nat.gcd p q * (q / Nat.gcd p q * p)
          = (Nat.gcd p q * (q / Nat.gcd p q)) * p := by ring
        _ = q * p := by rw [Nat.mul_div_cancel' hd_dvd_q]
        _ = p * q := mul_comm q p
        _ = Nat.gcd p q * Nat.lcm p q := hgl.symm

/-- Exact evaluation of `Γ p q x n` in terms of `x n` and `x (n + lcm(p, q))`. -/
lemma Gamma_eval {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y) (n : ℕ) :
    Gamma p q x n =
      if Odd (p / Nat.gcd p q) then x (n + Nat.lcm p q) * x n else x n / x (n + Nat.lcm p q) := by
  unfold Gamma
  rw [alternating_W_prod x h.hx_ne q n (p / Nat.gcd p q), (div_gcd_mul_eq_lcm p q).1]

/-- Exact shift of `Γ` by `k * p`: multiplies by `(a / b) ^ k` if `s` is odd, and fixes `Γ` if `s` is even! -/
lemma Gamma_shift_mul_p {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    {n : ℕ} (hn : q - p ≤ n) (k : ℕ) :
    Gamma p q x (n + k * p) =
      (if Odd (p / Nat.gcd p q) then (a / b) ^ k else 1) * Gamma p q x n := by
  unfold Gamma
  have hterm : ∀ j ∈ Finset.range (p / Nat.gcd p q),
      (W x q (n + k * p + (j + 1) * q)) ^ ((-1 : ℤ) ^ j) =
        ((a / b) ^ k) ^ ((-1 : ℤ) ^ j) * (W x q (n + (j + 1) * q)) ^ ((-1 : ℤ) ^ j) := by
    intro j _
    have hidx : n + k * p + (j + 1) * q = (n + (j + 1) * q) + k * p := by ring
    have hge : 2 * q - p ≤ n + (j + 1) * q := by
      have : q ≤ (j + 1) * q := Nat.le_mul_of_pos_left q (by omega)
      omega
    rw [hidx, W_shift_mul h hge k, mul_zpow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  -- Evaluate `∏ j ∈ range s, (z ^ ((-1 : ℤ) ^ j))`
  have hprod_alt : ∀ (z : ℝ), z ≠ 0 → ∀ m : ℕ,
      ∏ j ∈ Finset.range m, z ^ ((-1 : ℤ) ^ j) = if Odd m then z else 1 := by
    intro z hz m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      rcases Nat.even_or_odd m with hm | hm
      · rw [if_neg (Nat.not_odd_iff_even.2 hm), if_pos hm.add_one, hm.neg_one_pow, zpow_one, one_mul]
      · rw [if_pos hm, if_neg (Nat.not_odd_iff_even.2 hm.add_one), hm.neg_one_pow, zpow_neg_one,
            mul_inv_cancel₀ hz]
  exact hprod_alt ((a / b) ^ k) (pow_ne_zero k (div_ne_zero h.ha h.hb)) (p / Nat.gcd p q)

/-- Shift of `Γ` by `M = lcm(p, q) = t * p`. -/
lemma Gamma_shift_lcm {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    {n : ℕ} (hn : q - p ≤ n) :
    Gamma p q x (n + Nat.lcm p q) =
      (if Odd (p / Nat.gcd p q) then (a / b) ^ (q / Nat.gcd p q) else 1) * Gamma p q x n := by
  rw [← (div_gcd_mul_eq_lcm p q).2]
  exact Gamma_shift_mul_p h hn (q / Nat.gcd p q)

/-!
## Section 3: Complete Classification When `s = p / gcd(p, q)` Is ODD
(Covers Yang–Chen–Shi 2011, Rabago Theorem 1(ii), AND Fixes Rabago Theorems 2–3!)
-/

/-- **Main Theorem 1 (Exact Closed-Form Evolution When `p / gcd(p, q)` Is Odd):**
Let `M = lcm(p, q)` and `t = q / gcd(p, q)`. Whenever `Odd (p / gcd(p, q))`, EVERY nonzero real
solution `(x, y)` satisfies for ALL `n ≥ q` and ALL `k : ℕ`:
  `x (n + k * (2 * M)) = (a / b) ^ (k * t) * x n`,
  `y (n + k * (2 * M)) = (b / a) ^ (k * t) * y n`. -/
theorem odd_s_closed_form {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Odd (p / Nat.gcd p q)) :
    let M := Nat.lcm p q
    let t := q / Nat.gcd p q
    (∀ n, q - p ≤ n → ∀ k : ℕ, x (n + k * (2 * M)) = (a / b) ^ (k * t) * x n) ∧
    (∀ n, q - p ≤ n → ∀ k : ℕ, y (n + k * (2 * M)) = (b / a) ^ (k * t) * y n) := by
  set M := Nat.lcm p q
  set t := q / Nat.gcd p q
  have hstep_x : ∀ n, q - p ≤ n → x (n + 2 * M) = (a / b) ^ t * x n := by
    intro n hn
    have h1 := Gamma_eval h n
    have h2 := Gamma_eval h (n + M)
    have h3 := Gamma_shift_lcm h hn
    rw [if_pos hs] at h1 h2 h3
    rw [h1, h2] at h3
    have hidx : n + M + M = n + 2 * M := by ring
    rw [hidx] at h3
    have hne : x (n + M) ≠ 0 := h.hx_ne _
    have hmul : x (n + 2 * M) * x (n + M) = ((a / b) ^ t * x n) * x (n + M) := by linarith
    exact mul_right_cancel₀ hne hmul
  have hx_all : ∀ n, q - p ≤ n → ∀ k : ℕ, x (n + k * (2 * M)) = (a / b) ^ (k * t) * x n := by
    intro n hn k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) * (2 * M) = (n + k * (2 * M)) + 2 * M by ring,
          hstep_x (n + k * (2 * M)) (by omega), ih,
          show (k + 1) * t = t + k * t by ring, pow_add]
      ring
  refine ⟨hx_all, fun n hn k => ?_⟩
  have hy_eq : ∀ m, q - p ≤ m → y m = a / x (m + p) := by
    intro m hm
    have hx := h.hx_rec (m + p) (by omega)
    rw [Nat.add_sub_cancel] at hx
    rw [hx]; field_simp [h.ha, h.hy_ne m]
  rw [hy_eq (n + k * (2 * M)) (by omega), hy_eq n hn,
      show n + k * (2 * M) + p = (n + p) + k * (2 * M) by ring,
      hx_all (n + p) (by omega) k]
  have hab : (a / b) ^ (k * t) ≠ 0 := pow_ne_zero _ (div_ne_zero h.ha h.hb)
  field_simp [h.ha, h.hb, h.hx_ne (n + p)]
  rw [div_pow, div_pow]
  field_simp [h.ha, h.hb]

/-- Exact periodicity corollary for `s` odd:
- If `(a / b) ^ t = 1` (in particular whenever `a = b`), EVERY solution is eventually periodic with
  period dividing `2 * lcm(p, q) = lcm(p, 2 * q)`.
- If `(a / b) ^ t = -1` (i.e. `a = -b` with `t` odd), EVERY solution is eventually periodic with
  period dividing `4 * lcm(p, q)`. -/
theorem odd_s_periodic_of_abs_eq {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Odd (p / Nat.gcd p q)) (habs : |a| = |b|) :
    let M := Nat.lcm p q
    let t := q / Nat.gcd p q
    ((a / b) ^ t = 1 → ∀ n, q ≤ n → x (n + 2 * M) = x n ∧ y (n + 2 * M) = y n) ∧
    (∀ n, q ≤ n → x (n + 4 * M) = x n ∧ y (n + 4 * M) = y n) := by
  obtain ⟨hx_all, hy_all⟩ := odd_s_closed_form h hs
  set M := Nat.lcm p q
  set t := q / Nat.gcd p q
  have hba_of_ab : (a / b) ^ t = 1 → (b / a) ^ t = 1 := by
    intro h1
    have hmul : (a / b) ^ t * (b / a) ^ t = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ h.hb, div_self h.ha, one_pow]
    rw [h1, one_mul] at hmul; exact hmul
  constructor
  · intro h1 n hn
    have hxp := hx_all n (by omega) 1
    have hyp := hy_all n (by omega) 1
    simp only [one_mul, h1, hba_of_ab h1] at hxp hyp
    exact ⟨hxp, hyp⟩
  · intro n hn
    have hsq : (a / b) ^ (2 * t) = 1 := by
      have hab1 : |a / b| = 1 := by rw [abs_div, habs, div_self (abs_ne_zero.2 h.hb)]
      have hsq1 : (a / b) ^ 2 = 1 := by
        rw [← sq_abs, hab1, one_pow]
      rw [pow_mul, hsq1, one_pow]
    have hsq_inv : (b / a) ^ (2 * t) = 1 := by
      have hmul : (a / b) ^ (2 * t) * (b / a) ^ (2 * t) = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ h.hb, div_self h.ha, one_pow]
      rw [hsq, one_mul] at hmul; exact hmul
    have hxp := hx_all n (by omega) 2
    have hyp := hy_all n (by omega) 2
    rw [show n + 2 * (2 * M) = n + 4 * M by ring, hsq, one_mul] at hxp
    rw [show n + 2 * (2 * M) = n + 4 * M by ring, hsq_inv, one_mul] at hyp
    exact ⟨hxp, hyp⟩

/-- **Corrected Rabago Theorem 2 (`|a| < |b|`, `s` odd):**
Along every residue class modulo `2 * M = lcm(p, 2q)` (NOT `gcd(p, 2q)` as misprinted in Rabago!),
`x (r + k * (2 * M)) → 0` and `|y (r + k * (2 * M))| → ∞` geometrically as `k → ∞`. -/
theorem odd_s_asymptotics_lt {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Odd (p / Nat.gcd p q)) (hlt : |a| < |b|) (r : ℕ) (hr : q ≤ r) :
    let M := Nat.lcm p q
    Tendsto (fun k : ℕ => |x (r + k * (2 * M))|) atTop (nhds 0) ∧
    Tendsto (fun k : ℕ => |y (r + k * (2 * M))|) atTop atTop := by
  obtain ⟨hx_all, hy_all⟩ := odd_s_closed_form h hs
  have hp := h.hp
  have hpq := h.hpq
  set M := Nat.lcm p q
  set t := q / Nat.gcd p q
  have ht_pos : 1 ≤ t := by
    have hd_le : Nat.gcd p q ≤ q := Nat.gcd_le_right p (by omega : 0 < q)
    have hd_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
    exact Nat.div_pos hd_le hd_pos
  have hab_lt1 : |a / b| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.2 h.hb)]; exact hlt
  have hratio_lt1 : |a / b| ^ t < 1 := pow_lt_one₀ (abs_nonneg _) hab_lt1 (by omega)
  have hba_gt1 : 1 < |b / a| ^ t := by
    have hgt : 1 < |b / a| := by rw [abs_div, one_lt_div (abs_pos.2 h.ha)]; exact hlt
    exact one_lt_pow₀ hgt (by omega)
  constructor
  · have heq : (fun k : ℕ => |x (r + k * (2 * M))|) =
        fun k : ℕ => (|a / b| ^ t) ^ k * |x r| := by
      funext k
      rw [hx_all r (by omega) k, abs_mul, abs_pow, mul_comm k t, pow_mul]
    rw [heq]
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt1).mul_const |x r|
    simpa using hlim
  · have heq : (fun k : ℕ => |y (r + k * (2 * M))|) =
        fun k : ℕ => (|b / a| ^ t) ^ k * |y r| := by
      funext k
      rw [hy_all r (by omega) k, abs_mul, abs_pow, mul_comm k t, pow_mul]
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt hba_gt1).atTop_mul_const (abs_pos.2 (h.hy_ne r))

/-- **Corrected Rabago Theorem 3 (`|a| > |b|`, `s` odd):**
Along every residue class modulo `2 * M = lcm(p, 2q)`, `|x (r + k * (2 * M))| → ∞` and
`|y (r + k * (2 * M))| → 0` geometrically as `k → ∞`. -/
theorem odd_s_asymptotics_gt {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Odd (p / Nat.gcd p q)) (hgt : |b| < |a|) (r : ℕ) (hr : q ≤ r) :
    let M := Nat.lcm p q
    Tendsto (fun k : ℕ => |x (r + k * (2 * M))|) atTop atTop ∧
    Tendsto (fun k : ℕ => |y (r + k * (2 * M))|) atTop (nhds 0) := by
  obtain ⟨hx_all, hy_all⟩ := odd_s_closed_form h hs
  have hp := h.hp
  have hpq := h.hpq
  set M := Nat.lcm p q
  set t := q / Nat.gcd p q
  have ht_pos : 1 ≤ t := by
    have hd_le : Nat.gcd p q ≤ q := Nat.gcd_le_right p (by omega : 0 < q)
    have hd_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
    exact Nat.div_pos hd_le hd_pos
  have hab_gt1 : 1 < |a / b| ^ t := by
    have h1 : 1 < |a / b| := by rw [abs_div, one_lt_div (abs_pos.2 h.hb)]; exact hgt
    exact one_lt_pow₀ h1 (by omega)
  have hba_lt1 : |b / a| ^ t < 1 := by
    have h1 : |b / a| < 1 := by rw [abs_div, div_lt_one (abs_pos.2 h.ha)]; exact hgt
    exact pow_lt_one₀ (abs_nonneg _) h1 (by omega)
  constructor
  · have heq : (fun k : ℕ => |x (r + k * (2 * M))|) =
        fun k : ℕ => (|a / b| ^ t) ^ k * |x r| := by
      funext k
      rw [hx_all r (by omega) k, abs_mul, abs_pow, mul_comm k t, pow_mul]
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt hab_gt1).atTop_mul_const (abs_pos.2 (h.hx_ne r))
  · have heq : (fun k : ℕ => |y (r + k * (2 * M))|) =
        fun k : ℕ => (|b / a| ^ t) ^ k * |y r| := by
      funext k
      rw [hy_all r (by omega) k, abs_mul, abs_pow, mul_comm k t, pow_mul]
    rw [heq]
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hba_lt1).mul_const |y r|
    simpa using hlim

/-- Note that when `s = p / gcd(p, q)` is odd, `2 * lcm(p, q) = lcm(p, 2 * q)`! -/
lemma two_mul_lcm_eq_lcm_two_of_odd_s {p q : ℕ} (hp : 1 ≤ p) (hs : Odd (p / Nat.gcd p q)) :
    2 * Nat.lcm p q = Nat.lcm p (2 * q) := by
  have hd_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
  have hcop : Nat.Coprime (p / Nat.gcd p q) 2 := by
    rw [Nat.coprime_two_right]; exact hs
  have hgcd2 : Nat.gcd p (2 * q) = Nat.gcd p q := by
    have hp_eq : p = Nat.gcd p q * (p / Nat.gcd p q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
    have hq_eq : 2 * q = Nat.gcd p q * (2 * (q / Nat.gcd p q)) := by
      have hq1 : q = Nat.gcd p q * (q / Nat.gcd p q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
      calc 2 * q = 2 * (Nat.gcd p q * (q / Nat.gcd p q)) := by rw [← hq1]
        _ = Nat.gcd p q * (2 * (q / Nat.gcd p q)) := by ring
    have hrew : Nat.gcd p (2 * q) =
        Nat.gcd (Nat.gcd p q * (p / Nat.gcd p q)) (Nat.gcd p q * (2 * (q / Nat.gcd p q))) := by
      exact congrArg₂ Nat.gcd hp_eq hq_eq
    rw [hrew, Nat.gcd_mul_left]
    have hst : Nat.Coprime (p / Nat.gcd p q) (q / Nat.gcd p q) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop2 : Nat.Coprime (p / Nat.gcd p q) (2 * (q / Nat.gcd p q)) := hcop.mul_right hst
    rw [hcop2.gcd_eq_one, mul_one]
  apply Nat.eq_of_mul_eq_mul_left hd_pos
  calc Nat.gcd p q * (2 * Nat.lcm p q)
      = 2 * (Nat.gcd p q * Nat.lcm p q) := by ring
    _ = 2 * (p * q) := by rw [Nat.gcd_mul_lcm]
    _ = p * (2 * q) := by ring
    _ = Nat.gcd p (2 * q) * Nat.lcm p (2 * q) := (Nat.gcd_mul_lcm p (2 * q)).symm
    _ = Nat.gcd p q * Nat.lcm p (2 * q) := by rw [hgcd2]

/-!
## Section 4: Complete Classification When `s = p / gcd(p, q)` Is EVEN
(Disproof of Rabago Theorem 1(i) & 1(iii), Exact Codimension-`d` Periodic Locus, and Mixed Dynamics!)
-/

/-- **Main Theorem 2 (Exact Closed-Form Evolution When `p / gcd(p, q)` Is Even):**
Let `M = lcm(p, q)`. Whenever `Even (p / gcd(p, q))`, EVERY nonzero real solution `(x, y)` satisfies
for ALL `n ≥ q - p` and ALL `k : ℕ`:
  `x (n + k * M) = (rho p q x n) ^ k * x n`,
  `y (n + k * M) = (rho p q x n) ^ (- (k : ℤ)) * y n`,
with `rho p q x (n + p) = rho p q x n`, `rho p q x (n + M) = rho p q x n`, and
`rho p q x n * rho p q x (n + gcd(p, q)) = (a / b) ^ (q / gcd(p, q))`! -/
theorem even_s_closed_form {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Even (p / Nat.gcd p q)) :
    let M := Nat.lcm p q
    (∀ n, q - p ≤ n → rho p q x (n + p) = rho p q x n) ∧
    (∀ n, q - p ≤ n → rho p q x (n + M) = rho p q x n) ∧
    (∀ n, q - p ≤ n → ∀ k : ℕ, x (n + k * M) = (rho p q x n) ^ k * x n) ∧
    (∀ n, q - p ≤ n → ∀ k : ℕ, y (n + k * M) = ((rho p q x n)⁻¹) ^ k * y n) := by
  set M := Nat.lcm p q
  have hnot_odd : ¬ Odd (p / Nat.gcd p q) := Nat.not_odd_iff_even.2 hs
  have hrho_p : ∀ n, q - p ≤ n → rho p q x (n + p) = rho p q x n := by
    intro n hn
    unfold rho
    have h1 := Gamma_shift_mul_p h hn 1
    simp only [one_mul, if_neg hnot_odd] at h1
    rw [h1]
  have hrho_M : ∀ n, q - p ≤ n → rho p q x (n + M) = rho p q x n := by
    intro n hn
    unfold rho
    have h1 := Gamma_shift_lcm h hn
    rw [if_neg hnot_odd, one_mul] at h1
    rw [h1]
  have hstep_x : ∀ n, q - p ≤ n → x (n + M) = rho p q x n * x n := by
    intro n hn
    have hev := Gamma_eval h n
    rw [if_neg hnot_odd] at hev
    unfold rho
    rw [hev, inv_div]
    exact (div_mul_cancel₀ _ (h.hx_ne n)).symm
  have hx_all : ∀ n, q - p ≤ n → ∀ k : ℕ, x (n + k * M) = (rho p q x n) ^ k * x n := by
    intro n hn k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrho_k : rho p q x (n + k * M) = rho p q x n := by
        clear ih
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [show n + (k + 1) * M = (n + k * M) + M by ring, hrho_M (n + k * M) (by omega), ihk]
      rw [show n + (k + 1) * M = (n + k * M) + M by ring,
          hstep_x (n + k * M) (by omega), hrho_k, ih, pow_succ]
      ring
  refine ⟨hrho_p, hrho_M, hx_all, fun n hn k => ?_⟩
  have hy_eq : ∀ m, q - p ≤ m → y m = a / x (m + p) := by
    intro m hm
    have hx := h.hx_rec (m + p) (by omega)
    rw [Nat.add_sub_cancel] at hx
    rw [hx]; field_simp [h.ha, h.hy_ne m]
  rw [hy_eq (n + k * M) (by omega), hy_eq n hn,
      show n + k * M + p = (n + p) + k * M by ring,
      hx_all (n + p) (by omega) k, hrho_p n hn]
  have hne := pow_ne_zero k (rho_ne_zero h n)
  rw [inv_pow]
  field_simp [h.ha, h.hx_ne (n + p), hne]

/-- Exact dual shift identity for `rho`: `rho n * rho (n + q) = (a / b) ^ t`! -/
lemma even_s_rho_mul_shift_q {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Even (p / Nat.gcd p q)) {n : ℕ} (hn : q - p ≤ n) :
    rho p q x n * rho p q x (n + q) = (a / b) ^ (q / Nat.gcd p q) := by
  have hp := h.hp
  have hpq := h.hpq
  set s := p / Nat.gcd p q
  set t := q / Nat.gcd p q
  have hd_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
  have hs_pos : 1 ≤ s := Nat.div_pos (Nat.gcd_le_left q (by omega)) hd_pos
  have hs2 : 2 ≤ s := by rcases hs with ⟨k, hk⟩; omega
  -- Compute `Gamma n * Gamma (n + q)` directly!
  have hGmul : Gamma p q x n * Gamma p q x (n + q) = ((a / b) ^ t)⁻¹ := by
    unfold Gamma
    -- Split `Gamma n`: peel off `j = 0`; split `Gamma (n + q)`: peel off `j = s - 1`!
    have hs_eq : s = (s - 1) + 1 := by omega
    have hG1 : ∏ j ∈ Finset.range s, (W x q (n + (j + 1) * q)) ^ ((-1 : ℤ) ^ j) =
        W x q (n + q) *
          ∏ j ∈ Finset.range (s - 1), (W x q (n + (j + 2) * q)) ^ ((-1 : ℤ) ^ (j + 1)) := by
      conv_lhs => rw [hs_eq, Finset.prod_range_succ']
      rw [mul_comm]
      simp only [Nat.zero_add, one_mul, pow_zero, zpow_one]
    have hG2 : ∏ j ∈ Finset.range s, (W x q (n + q + (j + 1) * q)) ^ ((-1 : ℤ) ^ j) =
        (∏ j ∈ Finset.range (s - 1), (W x q (n + (j + 2) * q)) ^ ((-1 : ℤ) ^ j)) *
          (W x q (n + q + s * q))⁻¹ := by
      conv_lhs => rw [hs_eq, Finset.prod_range_succ]
      have hs1_odd : Odd (s - 1) := by rcases hs with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [hs1_odd.neg_one_pow, zpow_neg_one]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [show n + q + (j + 1) * q = n + (j + 2) * q by ring]
      · congr 1; congr 1
        have : s - 1 + 1 = s := by omega
        rw [this]
    rw [hG1, hG2]
    have hcancel :
        (∏ j ∈ Finset.range (s - 1), (W x q (n + (j + 2) * q)) ^ ((-1 : ℤ) ^ (j + 1))) *
        (∏ j ∈ Finset.range (s - 1), (W x q (n + (j + 2) * q)) ^ ((-1 : ℤ) ^ j)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      have hWj : W x q (n + (j + 2) * q) ≠ 0 := mul_ne_zero (h.hx_ne _) (h.hx_ne _)
      rw [← zpow_add₀ hWj]
      have hpow0 : (-1 : ℤ) ^ (j + 1) + (-1 : ℤ) ^ j = 0 := by rw [pow_succ]; ring
      rw [hpow0, zpow_zero]
    have hsq_tp : s * q = t * p := by
      rw [(div_gcd_mul_eq_lcm p q).1, (div_gcd_mul_eq_lcm p q).2]
    rw [hsq_tp, W_shift_mul h (by omega : 2 * q - p ≤ n + q) t]
    have hW_ne : W x q (n + q) ≠ 0 := mul_ne_zero (h.hx_ne _) (h.hx_ne _)
    have hc_ne : (a / b) ^ t ≠ 0 := pow_ne_zero t (div_ne_zero h.ha h.hb)
    calc W x q (n + q) *
          (∏ j ∈ Finset.range (s - 1), (W x q (n + (j + 2) * q)) ^ ((-1 : ℤ) ^ (j + 1))) *
          ((∏ j ∈ Finset.range (s - 1), (W x q (n + (j + 2) * q)) ^ ((-1 : ℤ) ^ j)) *
            ((a / b) ^ t * W x q (n + q))⁻¹)
        = (W x q (n + q) * ((a / b) ^ t * W x q (n + q))⁻¹) *
          ((∏ j ∈ Finset.range (s - 1), (W x q (n + (j + 2) * q)) ^ ((-1 : ℤ) ^ (j + 1))) *
           (∏ j ∈ Finset.range (s - 1), (W x q (n + (j + 2) * q)) ^ ((-1 : ℤ) ^ j))) := by ring
      _ = W x q (n + q) * ((a / b) ^ t * W x q (n + q))⁻¹ * 1 := by rw [hcancel]
      _ = ((a / b) ^ t)⁻¹ := by field_simp [hW_ne, hc_ne]
  unfold rho
  rw [← mul_inv, hGmul, inv_inv]

/-- **Duality at Step `d = gcd(p, q)`:**
When `s = p / gcd(p, q)` is even, `rho p q x n * rho p q x (n + gcd(p, q)) = (a / b) ^ (q / gcd(p, q))`
for ALL `n ≥ q - p`! -/
theorem even_s_rho_mul_shift_d {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Even (p / Nat.gcd p q)) {n : ℕ} (hn : q - p ≤ n) :
    rho p q x n * rho p q x (n + Nat.gcd p q) = (a / b) ^ (q / Nat.gcd p q) := by
  have hp := h.hp
  have hpq := h.hpq
  set d := Nat.gcd p q
  set s := p / d
  set t := q / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q (by omega)
  have hrho_p := (even_s_closed_form h hs).1
  have hrho_kp : ∀ m, q - p ≤ m → ∀ k : ℕ, rho p q x (m + k * p) = rho p q x m := by
    intro m hm k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) * p = (m + k * p) + p by ring, hrho_p (m + k * p) (by omega), ih]
  have hrho_kq : ∀ m, q - p ≤ m → ∀ k : ℕ,
      rho p q x (m + k * q) = if Odd k then (a / b) ^ t / rho p q x m else rho p q x m := by
    intro m hm k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul := even_s_rho_mul_shift_q h hs (n := m + k * q) (by omega)
      have hne := rho_ne_zero h (m + k * q)
      have hnext : rho p q x (m + (k + 1) * q) = (a / b) ^ t / rho p q x (m + k * q) := by
        rw [show m + (k + 1) * q = (m + k * q) + q by ring]
        field_simp [hne]; linarith
      rw [hnext, ih]
      rcases Nat.even_or_odd k with hk | hk
      · rw [if_neg (Nat.not_odd_iff_even.2 hk), if_pos hk.add_one]
      · rw [if_pos hk, if_neg (Nat.not_odd_iff_even.2 hk.add_one)]
        have hc : (a / b) ^ t ≠ 0 := pow_ne_zero t (div_ne_zero h.ha h.hb)
        field_simp [hc, rho_ne_zero h m]
  -- By Bezout's identity, find `u, v : ℕ` with `v` ODD and `v * q = u * p + d`!
  have hbez : (d : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q :=
    Nat.gcd_eq_gcd_ab p q
  -- Shift `(gcdA, gcdB)` by `K * (q, -p)` so `v > 0` and `u ≥ 0`!
  have hex_uv : ∃ u v : ℕ, Odd v ∧ v * q = u * p + d := by
    -- Choose integer `K` large enough that `v_int = gcdB + K * p > 0` and `u_int = -(gcdA - K * q) ≥ 0`
    let K : ℤ := max (|Nat.gcdA p q| + 1) (|Nat.gcdB p q| + 1)
    have hK_pos : 0 < K := by positivity
    let vZ : ℤ := Nat.gcdB p q + K * (p : ℤ)
    let uZ : ℤ := K * (q : ℤ) - Nat.gcdA p q
    have hv_pos : 0 < vZ := by
      have h1 : -|Nat.gcdB p q| ≤ Nat.gcdB p q := neg_abs_le _
      have h2 : |Nat.gcdB p q| + 1 ≤ K := le_max_right _ _
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      dsimp [vZ]; nlinarith
    have hu_nonneg : 0 ≤ uZ := by
      have h1 : Nat.gcdA p q ≤ |Nat.gcdA p q| := le_abs_self _
      have h2 : |Nat.gcdA p q| + 1 ≤ K := le_max_left _ _
      have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (by omega : 1 ≤ q)
      dsimp [uZ]; nlinarith
    refine ⟨uZ.toNat, vZ.toNat, ?_, ?_⟩
    · -- Prove `vZ.toNat` is ODD from `v * q = u * p + d` (since `s = p / d` is EVEN and `t = q / d` is ODD!)
      have heqZ : vZ * (q : ℤ) = uZ * (p : ℤ) + (d : ℤ) := by
        dsimp [vZ, uZ]; linarith
      have hv_nat : (vZ.toNat : ℤ) = vZ := Int.toNat_of_nonneg (le_of_lt hv_pos)
      have hu_nat : (uZ.toNat : ℤ) = uZ := Int.toNat_of_nonneg hu_nonneg
      have heqN : vZ.toNat * q = uZ.toNat * p + d := by
        zify; rw [hv_nat, hu_nat]; exact heqZ
      have hp_eq : p = d * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
      have hq_eq : q = d * t := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
      have hdiv : vZ.toNat * t = uZ.toNat * s + 1 := by
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        calc d * (vZ.toNat * t) = vZ.toNat * (d * t) := by ring
          _ = vZ.toNat * q := by rw [← hq_eq]
          _ = uZ.toNat * p + d := heqN
          _ = uZ.toNat * (d * s) + d := by rw [hp_eq]
          _ = d * (uZ.toNat * s + 1) := by ring
      rcases hs with ⟨k, hk⟩
      by_contra hnot
      have hvev : Even vZ.toNat := Nat.not_odd_iff_even.1 hnot
      rcases hvev with ⟨r, hr⟩
      have hdiv' : 2 * (r * t) = 2 * (uZ.toNat * k) + 1 := by
        calc 2 * (r * t) = (r + r) * t := by ring
          _ = vZ.toNat * t := by rw [← hr]
          _ = uZ.toNat * s + 1 := hdiv
          _ = uZ.toNat * (k + k) + 1 := by rw [hk]
          _ = 2 * (uZ.toNat * k) + 1 := by ring
      omega
    · have heqZ : vZ * (q : ℤ) = uZ * (p : ℤ) + (d : ℤ) := by
        dsimp [vZ, uZ]; linarith
      have hv_nat : (vZ.toNat : ℤ) = vZ := Int.toNat_of_nonneg (le_of_lt hv_pos)
      have hu_nat : (uZ.toNat : ℤ) = uZ := Int.toNat_of_nonneg hu_nonneg
      zify; rw [hv_nat, hu_nat]; exact heqZ
  rcases hex_uv with ⟨u, v, hv_odd, huv⟩
  have h1 : rho p q x (n + d) = rho p q x (n + d + u * p) := (hrho_kp (n + d) (by omega) u).symm
  have hidx : n + d + u * p = n + v * q := by omega
  rw [h1, hidx, hrho_kq n hn v, if_pos hv_odd]
  field_simp [rho_ne_zero h n]

/-- **Main Theorem 3 (Exact Necessary & Sufficient Periodicity Criterion When `p / gcd(p, q)` Is Even):**
When `Even (p / gcd(p, q))`, a nonzero real solution `(x, y)` is eventually periodic if and only if
`|a| = |b|` AND `|rho p q x r| = 1` for every `r` with `q ≤ r < q + gcd(p, q)`.
Moreover:
- If `|a| = |b|` and `|rho r| = 1` for all `q ≤ r < q + gcd(p, q)`, then `(x, y)` is eventually
  periodic with period dividing `2 * lcm(p, q)` (and dividing `lcm(p, q)` whenever `rho r = 1`
  for all `r`, e.g. all positive solutions with `a = b > 0`!).
- If `|a| ≠ |b|`, NO solution is ever bounded or eventually periodic!
- If `|a| = |b|` and `|rho r| ≠ 1` for some `r ≥ q`, then `{|x_n|}` simultaneously possesses an
  exponentially diverging subsequence (`→ ∞`) AND an exponentially decaying subsequence (`→ 0`)! -/
theorem even_s_periodic_iff {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Even (p / Nat.gcd p q)) :
    (∃ N T : ℕ, 1 ≤ T ∧ ∀ n, N ≤ n → x (n + T) = x n ∧ y (n + T) = y n) ↔
      (|a| = |b| ∧ ∀ r : ℕ, q ≤ r → r < q + Nat.gcd p q → |rho p q x r| = 1) := by
  have hp := h.hp
  have hpq := h.hpq
  set d := Nat.gcd p q
  set t := q / d
  set M := Nat.lcm p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q (by omega)
  have ht_pos : 1 ≤ t := Nat.div_pos (Nat.gcd_le_right p (by omega)) hd_pos
  have hM_pos : 1 ≤ M := by
    have : 0 < M := Nat.lcm_pos (by omega) (by omega); omega
  obtain ⟨hrho_p, hrho_M, hx_all, hy_all⟩ := even_s_closed_form h hs
  constructor
  · -- Necessity: eventual periodicity forces `|rho n| = 1` for all `n ≥ q`, hence `|a| = |b|`!
    rintro ⟨N, T, hT, hper⟩
    have hrho_abs1 : ∀ r : ℕ, q ≤ r → |rho p q x r| = 1 := by
      intro r hr
      -- Choose `k₀` large enough that `r + k₀ * M ≥ N`
      let r' := r + N * M
      have hr'_ge : N ≤ r' := by
        have : N ≤ N * M := Nat.le_mul_of_pos_right N hM_pos
        omega
      -- `x (r' + T * M) = x r'` since `T * M` is a multiple of the period `T`!
      have hper_TM : ∀ m : ℕ, N ≤ m → ∀ j : ℕ, x (m + j * T) = x m := by
        intro m hm j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show m + (j + 1) * T = (m + j * T) + T by ring,
              (hper (m + j * T) (by omega)).1, ih]
      have h1 : x (r' + T * M) = x r' := by
        rw [show r' + T * M = r' + M * T by ring]
        exact hper_TM r' hr'_ge M
      have h2 : x (r' + T * M) = (rho p q x r) ^ T * x r' := by
        have hrho_kM : ∀ k : ℕ, rho p q x (r + k * M) = rho p q x r := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [show r + (k + 1) * M = (r + k * M) + M by ring, hrho_M (r + k * M) (by omega), ih]
        rw [hx_all r' (by omega) T, hrho_kM N]
      rw [h1] at h2
      have hpow1 : (rho p q x r) ^ T = 1 := by
        have : (rho p q x r) ^ T * x r' = 1 * x r' := by rw [one_mul]; exact h2.symm
        exact mul_right_cancel₀ (h.hx_ne r') this
      have habs_pow1 : |rho p q x r| ^ T = 1 := by rw [← abs_pow, hpow1, abs_one]
      rcases lt_trichotomy |rho p q x r| 1 with hlt | heq | hgt
      · have := pow_lt_one₀ (abs_nonneg _) hlt (by omega : T ≠ 0); linarith
      · exact heq
      · have := one_lt_pow₀ hgt (by omega : T ≠ 0); linarith
    have habs_eq : |a| = |b| := by
      have hmul := even_s_rho_mul_shift_d h hs (n := q) (by omega)
      have habs_mul : |rho p q x q| * |rho p q x (q + d)| = |a / b| ^ t := by
        rw [← abs_mul, hmul, abs_pow]
      rw [hrho_abs1 q le_rfl, hrho_abs1 (q + d) (by omega), one_mul] at habs_mul
      have hab1 : |a / b| = 1 := by
        rcases lt_trichotomy |a / b| 1 with hlt | heq | hgt
        · have := pow_lt_one₀ (abs_nonneg _) hlt (by omega : t ≠ 0); linarith
        · exact heq
        · have := one_lt_pow₀ hgt (by omega : t ≠ 0); linarith
      rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.2 h.hb)] at hab1
      exact hab1
    exact ⟨habs_eq, fun r hr _ => hrho_abs1 r hr⟩
  · -- Sufficiency: `|a| = |b|` and `|rho r| = 1` for `q ≤ r < q + d` implies `|rho n| = 1` for ALL `n ≥ q`,
    -- hence `rho n ^ 2 = 1`, hence `x (n + 2 * M) = x n` and `y (n + 2 * M) = y n`!
    rintro ⟨habs, hbase⟩
    have hab1 : |a / b| = 1 := by rw [abs_div, habs, div_self (abs_ne_zero.2 h.hb)]
    have hrho_all : ∀ n : ℕ, q ≤ n → |rho p q x n| = 1 := by
      intro n hn
      -- Write `n - q = k * d + r0` with `r0 < d`, and induct on `k` using `|rho m| * |rho (m + d)| = 1`!
      set k := (n - q) / d
      set r0 := (n - q) % d
      have hdecomp : n = (q + r0) + k * d := by
        have hdm : d * k + r0 = n - q := Nat.div_add_mod (n - q) d
        have hcomm : k * d = d * k := mul_comm k d
        omega
      have hr0_lt : r0 < d := Nat.mod_lt _ hd_pos
      rw [hdecomp]
      clear hdecomp
      induction k with
      | zero =>
        simp only [Nat.zero_mul, add_zero]
        exact hbase (q + r0) (by omega) (by omega)
      | succ k ih =>
        have hmul := even_s_rho_mul_shift_d h hs (n := q + r0 + k * d) (by omega)
        have habs_mul : |rho p q x (q + r0 + k * d)| * |rho p q x (q + r0 + k * d + d)| = 1 := by
          rw [← abs_mul, hmul, abs_pow, hab1, one_pow]
        rw [ih, one_mul] at habs_mul
        rwa [show q + r0 + (k + 1) * d = q + r0 + k * d + d by ring]
    refine ⟨q, 2 * M, by omega, fun n hn => ?_⟩
    have hsq : (rho p q x n) ^ 2 = 1 := by rw [← sq_abs, hrho_all n hn, one_pow]
    have hsq_inv : ((rho p q x n)⁻¹) ^ 2 = 1 := by rw [inv_pow, hsq, inv_one]
    have hx2 := hx_all n (by omega) 2
    have hy2 := hy_all n (by omega) 2
    rw [hsq, one_mul] at hx2
    rw [hsq_inv, one_mul] at hy2
    exact ⟨hx2, hy2⟩

/-- **Simultaneous Exponential Divergence & Decay When `|a| = |b|` and `|rho r| ≠ 1`:**
Whenever `s = p / gcd(p, q)` is even, `|a| = |b|`, and `|rho r| ≠ 1` for some `r ≥ q`,
`{|x_n|}` has BOTH a subsequence tending to `+∞` AND a subsequence tending to `0`! -/
theorem even_s_diverging_and_decaying {p q : ℕ} {a b : ℝ} {x y : ℕ → ℝ} (h : IsSolution p q a b x y)
    (hs : Even (p / Nat.gcd p q)) (habs : |a| = |b|) {r : ℕ} (hr : q ≤ r)
    (hne : |rho p q x r| ≠ 1) :
    let M := Nat.lcm p q
    (∃ r₁ : ℕ, Tendsto (fun k : ℕ => |x (r₁ + k * M)|) atTop atTop) ∧
    (∃ r₂ : ℕ, Tendsto (fun k : ℕ => |x (r₂ + k * M)|) atTop (nhds 0)) := by
  set d := Nat.gcd p q
  set M := Nat.lcm p q
  have hx_all := (even_s_closed_form h hs).2.2.1
  have hab1 : |a / b| = 1 := by rw [abs_div, habs, div_self (abs_ne_zero.2 h.hb)]
  have hmul := even_s_rho_mul_shift_d h hs (n := r) (by omega)
  have hprod1 : |rho p q x r| * |rho p q x (r + d)| = 1 := by
    rw [← abs_mul, hmul, abs_pow, hab1, one_pow]
  have hpos1 : 0 < |rho p q x r| := abs_pos.2 (rho_ne_zero h r)
  have hpos2 : 0 < |rho p q x (r + d)| := abs_pos.2 (rho_ne_zero h (r + d))
  have hdiv : ∀ m, q ≤ m → 1 < |rho p q x m| →
      Tendsto (fun k : ℕ => |x (m + k * M)|) atTop atTop := by
    intro m hm hgt1
    have heq : (fun k : ℕ => |x (m + k * M)|) = fun k : ℕ => |rho p q x m| ^ k * |x m| := by
      funext k; rw [hx_all m (by omega) k, abs_mul, abs_pow]
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt hgt1).atTop_mul_const (abs_pos.2 (h.hx_ne m))
  have hdec : ∀ m, q ≤ m → |rho p q x m| < 1 →
      Tendsto (fun k : ℕ => |x (m + k * M)|) atTop (nhds 0) := by
    intro m hm hlt1
    have heq : (fun k : ℕ => |x (m + k * M)|) = fun k : ℕ => |rho p q x m| ^ k * |x m| := by
      funext k; rw [hx_all m (by omega) k, abs_mul, abs_pow]
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt1).mul_const |x m|
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgt2 : 1 < |rho p q x (r + d)| := by nlinarith
    exact ⟨⟨r + d, hdiv (r + d) (by omega) hgt2⟩, ⟨r, hdec r hr hlt⟩⟩
  · have hlt2 : |rho p q x (r + d)| < 1 := by nlinarith
    exact ⟨⟨r, hdiv r hr hgt⟩, ⟨r + d, hdec (r + d) (by omega) hlt2⟩⟩

/-!
## Section 5: Explicit Positive Counterexamples Refuting Rabago Theorem 1(i) & 1(iii),
## and Mixed-Behavior Witness for `|a| ≠ |b|` with `s` Even
-/

/-- **Disproof 1 of Rabago Theorem 1(i) & 1(iii) (Universal Constant Positive 1-Periodic Solution):**
For EVERY `1 ≤ p < q` (in particular EVERY even `p` with `gcd(p, q) = 1` or `p / gcd(p, q)` even!)
and EVERY `a > 0`, the positive constant sequence `x n = √a`, `y n = √a` solves System (1) with
`b = a` and is strictly 1-periodic! -/
theorem refute_rabago_thm1_constant {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) {a : ℝ} (ha : 0 < a) :
    let x : ℕ → ℝ := fun _ => Real.sqrt a
    let y : ℕ → ℝ := fun _ => Real.sqrt a
    IsSolution p q a a x y ∧ (∀ n, 0 < x n ∧ 0 < y n) ∧
      (∀ n, x (n + 1) = x n ∧ y (n + 1) = y n) := by
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha)
  have hspos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  refine ⟨⟨hp, hpq, ne_of_gt ha, ne_of_gt ha,
    fun _ => ne_of_gt hspos, fun _ => ne_of_gt hspos,
    fun _ _ => ?_, fun _ _ => ?_⟩, fun _ => ⟨hspos, hspos⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact (eq_div_iff (ne_of_gt hspos)).2 hsq
  · rw [hsq]; exact (mul_div_cancel_left₀ _ (ne_of_gt ha)).symm

/-- **Disproof 2 of Rabago Theorem 1(i) & 1(iii) (Universal Non-Constant Positive 2-Periodic Family):**
For EVERY even `p ≥ 2`, EVERY `q > p` (covering BOTH Theorem 1(i) `gcd(p, q) = 1` AND Theorem 1(iii)
`gcd(p, q) > 1` with `p / gcd(p, q)` even!), EVERY `a > 0`, and EVERY `r > 0` with `r ≠ 1`,
the sequence `x n = if Even n then r else 1`, `y n = if Even n then a / r else a` is a
**strictly positive, non-constant, strictly 2-periodic solution** of System (1) with `b = a`! -/
theorem refute_rabago_thm1_two_periodic {p q : ℕ} (hp : 2 ≤ p) (hp_even : Even p) (hpq : p < q)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hr1 : r ≠ 1) :
    let x : ℕ → ℝ := fun n => if Even n then r else 1
    let y : ℕ → ℝ := fun n => if Even n then a / r else a
    IsSolution p q a a x y ∧ (∀ n, 0 < x n ∧ 0 < y n) ∧
      x 0 ≠ x 1 ∧ (∀ n, x (n + 2) = x n ∧ y (n + 2) = y n) := by
  dsimp only
  have hpar_sub : ∀ n : ℕ, p ≤ n → (Even (n - p) ↔ Even n) := by
    intro n hn
    rcases hp_even with ⟨k, rfl⟩
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m + k, by omega⟩
    · rintro ⟨m, hm⟩; exact ⟨m - k, by omega⟩
  have hpar_add2 : ∀ n : ℕ, Even (n + 2) ↔ Even n := by
    intro n
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  have hprod_a : ∀ m : ℕ, (if Even m then r else 1) * (if Even m then a / r else a) = a := by
    intro m
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte]; exact mul_div_cancel₀ a (ne_of_gt hr)
    · simp only [hm, ↓reduceIte, one_mul]
  refine ⟨⟨by omega, hpq, ne_of_gt ha, ne_of_gt ha, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n; split_ifs <;> positivity
  · intro n; split_ifs <;> positivity
  · intro n hn
    simp only [hpar_sub n (by omega)]
    by_cases hne : Even n
    · simp only [hne, ↓reduceIte]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt ha)]
    · simp only [hne, ↓reduceIte, div_self (ne_of_gt ha)]
  · intro n hn
    rw [hprod_a (n - q)]
    simp only [hpar_sub n (by omega)]
    exact (mul_div_cancel_left₀ _ (ne_of_gt ha)).symm
  · intro n; split_ifs <;> exact ⟨by positivity, by positivity⟩
  · simp [hr1]
  · intro n; by_cases hn : Even n <;> simp [hn, hpar_add2 n]

/-- **Disproof 3 (Explicit Non-Constant 6-Periodic Positive Solution at `p = 2, q = 3, a = b = 1`):**
Directly refutes Rabago Theorem 1(i) on his flagship example `p = 2, q = 3, a = b = 1` (Figures 1–2)
with initial data `(x_0, x_1, x_2) = (2, 6, 3)`, `(y_0, y_1, y_2) = (1, 1, 1)` producing the exact
non-constant 6-periodic orbit `x_{3..8} = (1, 1, 2, 6, 6, 3)` and `y_{3..8} = (1/2, 1/6, 1/6, 1/3, 1, 1)`! -/
def xPer6 : ℕ → ℝ
  | 0 => 2
  | 1 => 6
  | 2 => 3
  | n + 3 => match n % 6 with
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 6
    | 4 => 6
    | _ => 3

noncomputable def yPer6 : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => match n % 6 with
    | 0 => 1 / 2
    | 1 => 1 / 6
    | 2 => 1 / 6
    | 3 => 1 / 3
    | 4 => 1
    | _ => 1

theorem refute_rabago_p2_q3_six_periodic :
    IsSolution 2 3 1 1 xPer6 yPer6 ∧
    (∀ n, 0 < xPer6 n ∧ 0 < yPer6 n) ∧
    (∀ n, 3 ≤ n → xPer6 (n + 6) = xPer6 n ∧ yPer6 (n + 6) = yPer6 n) ∧
    xPer6 3 ≠ xPer6 5 := by
  have hx_pos : ∀ n, 0 < xPer6 n := by
    intro n
    rcases n with _ | _ | _ | k
    · norm_num [xPer6]
    · norm_num [xPer6]
    · norm_num [xPer6]
    · have hmod : k % 6 < 6 := Nat.mod_lt k (by omega)
      dsimp only [xPer6]
      interval_cases (k % 6) <;> norm_num
  have hy_pos : ∀ n, 0 < yPer6 n := by
    intro n
    rcases n with _ | _ | _ | k
    · norm_num [yPer6]
    · norm_num [yPer6]
    · norm_num [yPer6]
    · have hmod : k % 6 < 6 := Nat.mod_lt k (by omega)
      dsimp only [yPer6]
      interval_cases (k % 6) <;> norm_num
  refine ⟨⟨by omega, by omega, one_ne_zero, one_ne_zero,
    fun n => ne_of_gt (hx_pos n), fun n => ne_of_gt (hy_pos n), ?_, ?_⟩,
    fun n => ⟨hx_pos n, hy_pos n⟩, ?_, by norm_num [xPer6]⟩
  · intro n hn
    rcases n with _ | _ | _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · norm_num [xPer6, yPer6]
    · norm_num [xPer6, yPer6]
    · norm_num [xPer6, yPer6]
    · -- `n = k + 6`: both `n = (k + 3) + 3` and `n - 2 = (k + 1) + 3` are in the periodic tail!
      have hmod : k % 6 < 6 := Nat.mod_lt k (by omega)
      have h1 : (k + 3) % 6 = (k % 6 + 3) % 6 := by omega
      have h2 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
      change xPer6 ((k + 3) + 3) = 1 / yPer6 ((k + 1) + 3)
      dsimp only [xPer6, yPer6]
      rw [h1, h2]
      interval_cases (k % 6) <;> norm_num
  · intro n hn
    rcases n with _ | _ | _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · norm_num [xPer6, yPer6]
    · norm_num [xPer6, yPer6]
    · norm_num [xPer6, yPer6]
    · have hmod : k % 6 < 6 := Nat.mod_lt k (by omega)
      have h1 : (k + 3) % 6 = (k % 6 + 3) % 6 := by omega
      have h2 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
      change yPer6 ((k + 3) + 3) = 1 * yPer6 ((k + 1) + 3) / (xPer6 (k + 3) * yPer6 (k + 3))
      dsimp only [xPer6, yPer6]
      rw [h1, h2]
      interval_cases (k % 6) <;> norm_num
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [show (k + 3) + 6 = (k + 6) + 3 by omega]
    dsimp only [xPer6, yPer6]
    rw [Nat.add_mod_right]
    exact ⟨rfl, rfl⟩

/-- **Mixed-Behavior Witness When `|a| ≠ |b|` and `s` Is Even (`p = 2, q = 3, a = 2, b = 1`):**
Even though `c = a / b = 2 > 1`, the positive solution with initial values
`(x_0, x_1, x_2) = (1, 100, 1)`, `(y_0, y_1, y_2) = (1, 1, 1)` has `rho(6) = 400 > 1` AND
`rho(7) = 1/50 < 1` (with `400 * (1/50) = 8 = 2^3 = c^t`), so `{x_{6k+6}} → +∞` while
`{x_{6k+7}} → 0` simultaneously! -/
noncomputable def xMix : ℕ → ℝ
  | 0 => 1
  | 1 => 100
  | 2 => 1
  | n + 3 =>
    let k := n / 6
    match n % 6 with
    | 0 => (1 / 50 : ℝ) ^ k * 2
    | 1 => (400 : ℝ) ^ k * 2
    | 2 => (1 / 50 : ℝ) ^ k * 2
    | 3 => (400 : ℝ) ^ k * 200
    | 4 => (1 / 50 : ℝ) ^ k * 2
    | _ => (400 : ℝ) ^ k * 400

noncomputable def yMix : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 =>
    let k := n / 6
    match n % 6 with
    | 0 => (50 : ℝ) ^ k * 1
    | 1 => (1 / 400 : ℝ) ^ k * (1 / 100)
    | 2 => (50 : ℝ) ^ k * 1
    | 3 => (1 / 400 : ℝ) ^ k * (1 / 200)
    | 4 => (50 : ℝ) ^ k * 50
    | _ => (1 / 400 : ℝ) ^ k * (1 / 400)

theorem even_s_mixed_witness_p2_q3 :
    IsSolution 2 3 2 1 xMix yMix ∧
    (∀ n, 0 < xMix n ∧ 0 < yMix n) ∧
    Tendsto (fun k : ℕ => xMix (4 + 6 * k)) atTop atTop ∧
    Tendsto (fun k : ℕ => xMix (3 + 6 * k)) atTop (nhds 0) := by
  have hx_pos : ∀ n, 0 < xMix n := by
    intro n
    rcases n with _ | _ | _ | m
    · norm_num [xMix]
    · norm_num [xMix]
    · norm_num [xMix]
    · have hcases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hcases with h | h | h | h | h | h <;> simp only [xMix, h] <;> positivity
  have hy_pos : ∀ n, 0 < yMix n := by
    intro n
    rcases n with _ | _ | _ | m
    · norm_num [yMix]
    · norm_num [yMix]
    · norm_num [yMix]
    · have hcases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hcases with h | h | h | h | h | h <;> simp only [yMix, h] <;> positivity
  refine ⟨⟨by omega, by omega, by norm_num, one_ne_zero,
    fun n => ne_of_gt (hx_pos n), fun n => ne_of_gt (hy_pos n), ?_, ?_⟩,
    fun n => ⟨hx_pos n, hy_pos n⟩, ?_, ?_⟩
  · intro n hn
    rcases n with _ | _ | _ | _ | _ | _ | m
    · omega
    · omega
    · omega
    · norm_num [xMix, yMix]
    · norm_num [xMix, yMix]
    · norm_num [xMix, yMix]
    · change xMix ((m + 3) + 3) = 2 / yMix ((m + 1) + 3)
      dsimp only [xMix, yMix]
      set k := m / 6
      set r := m % 6
      have hr : r < 6 := Nat.mod_lt m (by omega)
      have hm_eq : m = 6 * k + r := (Nat.div_add_mod m 6).symm
      rw [hm_eq]
      interval_cases r
      · rw [show (6 * k + 0 + 3) / 6 = k by omega, show (6 * k + 0 + 3) % 6 = 3 by omega,
            show (6 * k + 0 + 1) / 6 = k by omega, show (6 * k + 0 + 1) % 6 = 1 by omega]
        simp only [one_div, inv_pow]; field_simp; all_goals ring
      · rw [show (6 * k + 1 + 3) / 6 = k by omega, show (6 * k + 1 + 3) % 6 = 4 by omega,
            show (6 * k + 1 + 1) / 6 = k by omega, show (6 * k + 1 + 1) % 6 = 2 by omega]
        simp only [one_div, inv_pow]; field_simp; all_goals ring
      · rw [show (6 * k + 2 + 3) / 6 = k by omega, show (6 * k + 2 + 3) % 6 = 5 by omega,
            show (6 * k + 2 + 1) / 6 = k by omega, show (6 * k + 2 + 1) % 6 = 3 by omega]
        simp only [one_div, inv_pow]; field_simp; all_goals ring
      · rw [show (6 * k + 3 + 3) / 6 = k + 1 by omega, show (6 * k + 3 + 3) % 6 = 0 by omega,
            show (6 * k + 3 + 1) / 6 = k by omega, show (6 * k + 3 + 1) % 6 = 4 by omega]
        simp only [one_div, inv_pow, pow_succ]; field_simp; all_goals ring
      · rw [show (6 * k + 4 + 3) / 6 = k + 1 by omega, show (6 * k + 4 + 3) % 6 = 1 by omega,
            show (6 * k + 4 + 1) / 6 = k by omega, show (6 * k + 4 + 1) % 6 = 5 by omega]
        simp only [one_div, inv_pow, pow_succ]; field_simp; all_goals ring
      · rw [show (6 * k + 5 + 3) / 6 = k + 1 by omega, show (6 * k + 5 + 3) % 6 = 2 by omega,
            show (6 * k + 5 + 1) / 6 = k + 1 by omega, show (6 * k + 5 + 1) % 6 = 0 by omega]
        simp only [one_div, inv_pow]; field_simp; all_goals ring
  · intro n hn
    rcases n with _ | _ | _ | _ | _ | _ | m
    · omega
    · omega
    · omega
    · norm_num [xMix, yMix]
    · norm_num [xMix, yMix]
    · norm_num [xMix, yMix]
    · change yMix ((m + 3) + 3) = 1 * yMix ((m + 1) + 3) / (xMix (m + 3) * yMix (m + 3))
      dsimp only [xMix, yMix]
      set k := m / 6
      set r := m % 6
      have hr : r < 6 := Nat.mod_lt m (by omega)
      have hm_eq : m = 6 * k + r := (Nat.div_add_mod m 6).symm
      rw [hm_eq]
      interval_cases r
      · rw [show (6 * k + 0 + 3) / 6 = k by omega, show (6 * k + 0 + 3) % 6 = 3 by omega,
            show (6 * k + 0 + 1) / 6 = k by omega, show (6 * k + 0 + 1) % 6 = 1 by omega]
        simp only [one_div, inv_pow]; field_simp; all_goals ring
      · rw [show (6 * k + 1 + 3) / 6 = k by omega, show (6 * k + 1 + 3) % 6 = 4 by omega,
            show (6 * k + 1 + 1) / 6 = k by omega, show (6 * k + 1 + 1) % 6 = 2 by omega]
        simp only [one_div, inv_pow]; field_simp; all_goals ring
      · rw [show (6 * k + 2 + 3) / 6 = k by omega, show (6 * k + 2 + 3) % 6 = 5 by omega,
            show (6 * k + 2 + 1) / 6 = k by omega, show (6 * k + 2 + 1) % 6 = 3 by omega]
        simp only [one_div, inv_pow]; field_simp; all_goals ring
      · rw [show (6 * k + 3 + 3) / 6 = k + 1 by omega, show (6 * k + 3 + 3) % 6 = 0 by omega,
            show (6 * k + 3 + 1) / 6 = k by omega, show (6 * k + 3 + 1) % 6 = 4 by omega]
        simp only [one_div, inv_pow, pow_succ]; field_simp; all_goals ring
      · rw [show (6 * k + 4 + 3) / 6 = k + 1 by omega, show (6 * k + 4 + 3) % 6 = 1 by omega,
            show (6 * k + 4 + 1) / 6 = k by omega, show (6 * k + 4 + 1) % 6 = 5 by omega]
        simp only [one_div, inv_pow, pow_succ]; field_simp; all_goals ring
      · rw [show (6 * k + 5 + 3) / 6 = k + 1 by omega, show (6 * k + 5 + 3) % 6 = 2 by omega,
            show (6 * k + 5 + 1) / 6 = k + 1 by omega, show (6 * k + 5 + 1) % 6 = 0 by omega]
        simp only [one_div, inv_pow, pow_succ]; field_simp; all_goals ring
  · have heq : (fun k : ℕ => xMix (4 + 6 * k)) = fun k : ℕ => (400 : ℝ) ^ k * 2 := by
      funext k
      rw [show 4 + 6 * k = (6 * k + 1) + 3 by omega]
      dsimp only [xMix]
      rw [show (6 * k + 1) / 6 = k by omega, show (6 * k + 1) % 6 = 1 by omega]
      rfl
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (by norm_num)
  · have heq : (fun k : ℕ => xMix (3 + 6 * k)) = fun k : ℕ => (1 / 50 : ℝ) ^ k * 2 := by
      funext k
      rw [show 3 + 6 * k = (6 * k) + 3 by omega]
      dsimp only [xMix]
      rw [show (6 * k) / 6 = k by omega, show (6 * k) % 6 = 0 by omega]
      rfl
    rw [heq]
    have h0 : Tendsto (fun k : ℕ => (1 / 50 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.mul_const (2 : ℝ)

end ProductDifference
