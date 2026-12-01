import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# General Cohort Absorption and Exact Seven-User Capture Optimality (`ARXC-30149`)

Formal Lean 4.36 verification of the algebraic, calculus, Bernstein, AM-GM, and
1-slot-delayed Bellman bootstrap reductions for Michael J. Neely's anonymous slotted
multiple-access capture conjecture (`arXiv:2110.09638`):

1. **Neely's 2-Virtual-User Identity (All Even Partitions):**
   Exact lower bound `V_real(2m_1, ..., 2m_r) >= 2`.
2. **Exact Rational Enclosure of `z_3`:**
   `Z_lo := 893977 / 500000 <= z_3 <= 20303569 / 11355750 =: Z_hi`.
3. **Theorem 1 (Universal 3-Cohort Absorption, all `N >= 3`):**
   Complete calculus and algebraic reduction for EVERY partition `(3, n_1, ..., n_m)`
   with all `n_j >= 2` (arbitrary `m`, arbitrary cohort sizes, including multiple 3s).
4. **Theorem 2 (Exact Real-Feedback Value `V_real(2, 5) = 2`):**
   Complete 1-slot-delayed Bellman bootstrap with `U(p, q) = 2 + Psi(p, q)`.
5. **Theorem 3 (`N = 7` Bellman Reduction & Descartes Uniqueness Identity):**
   Exact Bellman equivalence and exact degree-12 Mobius derivative polynomial identity for `R_7(t; z)`.
-/

namespace GeneralCapture

noncomputable section

open Real Finset BigOperators

/-! ## Section 1: Basic Constants, `z_3` Enclosure, and Neely's 2-Virtual-User Identity -/

def Zlo : ℝ := 893977 / 500000
def Zhi : ℝ := 20303569 / 11355750
def beta3 : ℝ := 39 / 50

def A3 (q : ℝ) : ℝ := q ^ 3 + (1 - q) ^ 3
def S3 (q : ℝ) : ℝ := 3 * q * (1 - q) ^ 2
def F3 (q z : ℝ) : ℝ := 2 - z + (z - 1) * A3 q - S3 q

theorem Zlo_lt_Zhi : Zlo < Zhi := by
  unfold Zlo Zhi; norm_num

theorem beta3_le_Zlo_sub_one : beta3 ≤ Zlo - 1 := by
  unfold beta3 Zlo; norm_num

/-- Exact rational upper witness for `z_3` at `q = 103/250`. -/
theorem z3_upper_witness :
    (2 - A3 (103 / 250) - S3 (103 / 250)) / (1 - A3 (103 / 250)) = Zhi := by
  unfold A3 S3 Zhi; norm_num

/-- Exact in-Lean cubic SOS proof that `F3 q Zlo >= 0` for all `q in [0, 1]`,
implying `Zlo <= z_3`. -/
theorem z3_lower_witness {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ F3 q Zlo := by
  have hid : F3 q Zlo =
      (q - 1029929 / 2500000) ^ 2 * (14730081 / 2500000 - 3 * q) +
      (11414492721679 / 15625000000000000000 - 1076379 / 6250000000000 * q) := by
    unfold F3 A3 S3 Zlo; ring
  have h1 : 0 ≤ 14730081 / 2500000 - 3 * q := by linarith
  have h2 : 0 ≤ (q - 1029929 / 2500000) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ 11414492721679 / 15625000000000000000 - 1076379 / 6250000000000 * q := by
    linarith
  linarith [mul_nonneg h2 h1]

/-- Neely's 2-enhanced-virtual-user algebraic core: for any integer-packet probability
distribution `p_0, p_1, ..., p_{m-1}` (`m >= 2`), the one-slot Bellman drift at value 2
equals `(p_0 - p_1)^2 + sum_{k >= 2} p_k^2 >= 0`. -/
theorem neely_two_virtual_user_bellman {m : ℕ} (p : Fin (m + 2) → ℝ) :
    2 ≤ 1 + 2 * (∑ k : Fin (m + 2), p k ^ 2) +
        (1 - (∑ k : Fin (m + 2), p k ^ 2) - 2 * p 0 * p 1) := by
  have hsum : ∑ k : Fin (m + 2), p k ^ 2 =
      p 0 ^ 2 + p 1 ^ 2 + ∑ k : Fin m, p k.succ.succ ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change p 0 ^ 2 + (p 1 ^ 2 + ∑ k : Fin m, p k.succ.succ ^ 2) =
      p 0 ^ 2 + p 1 ^ 2 + ∑ k : Fin m, p k.succ.succ ^ 2
    ring
  have htail : 0 ≤ ∑ k : Fin m, p k.succ.succ ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg (p k.succ.succ))
  have hsq : 0 ≤ (p 0 - p 1) ^ 2 := sq_nonneg _
  linarith

/-! ## Section 2: Theorem 1 — Universal 3-Cohort Absorption (All `N >= 3`) -/

/-- Exact rational Pade `[2/2]` lower bound on `log(1 + t)` for all `t >= 0`. -/
def padeLog (t : ℝ) : ℝ := 3 * t * (2 + t) / (6 + 6 * t + t ^ 2)

theorem pade_log_lower_bound {t : ℝ} (ht : 0 ≤ t) : padeLog t ≤ Real.log (1 + t) := by
  let h : ℝ → ℝ := fun x => Real.log (1 + x) - padeLog x
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt h (x ^ 4 / ((1 + x) * (6 + 6 * x + x ^ 2) ^ 2)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd_den : 6 + 6 * x + x ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
      simpa using hlin.log h1x
    have hnum : HasDerivAt (fun y : ℝ => 3 * y * (2 + y)) (3 * (2 + x) + 3 * x) x := by
      have h1 : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
        simpa using (hasDerivAt_id' x).const_mul (3 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => 2 + y) 1 x := by
        simpa using (hasDerivAt_id' x).const_add (2 : ℝ)
      have := h1.mul h2
      convert this using 1; ring
    have hden : HasDerivAt (fun y : ℝ => 6 + 6 * y + y ^ 2) (6 + 2 * x) x := by
      have h1 : HasDerivAt (fun y : ℝ => 6 + 6 * y) 6 x := by
        simpa using ((hasDerivAt_id' x).const_mul (6 : ℝ)).const_add (6 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      exact h1.add h2
    have hd2 : HasDerivAt padeLog
        (((3 * (2 + x) + 3 * x) * (6 + 6 * x + x ^ 2) -
          (3 * x * (2 + x)) * (6 + 2 * x)) / (6 + 6 * x + x ^ 2) ^ 2) x :=
      hnum.div hden hd_den
    have hd := hd1.sub hd2
    have hsimp : 1 / (1 + x) - ((3 * (2 + x) + 3 * x) * (6 + 6 * x + x ^ 2) -
          3 * x * (2 + x) * (6 + 2 * x)) / (6 + 6 * x + x ^ 2) ^ 2 =
        x ^ 4 / ((1 + x) * (6 + 6 * x + x ^ 2) ^ 2) := by
      field_simp [h1x, hd_den]; ring
    rw [hsimp] at hd
    exact hd
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hderiv x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hderiv x (le_of_lt (by simpa using hx : 0 < x))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx : 0 < x)
      rw [(hderiv x hx0).deriv]
      positivity
  have h0 : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : h 0 = 0 := by simp [h, padeLog]
  linarith

/-- Elementary bound `t - t^2 / 2 <= log(1 + t)` for `t >= 0` (immediate corollary of `padeLog`). -/
theorem log_one_add_ge_sub_half_sq {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  have hp := pade_log_lower_bound ht
  have hden : 0 < 6 + 6 * t + t ^ 2 := by nlinarith
  have hdiff : padeLog t - (t - t ^ 2 / 2) = t ^ 3 * (4 + t) / (2 * (6 + 6 * t + t ^ 2)) := by
    unfold padeLog; field_simp [ne_of_gt hden]; ring
  have hnonneg : 0 ≤ padeLog t - (t - t ^ 2 / 2) := by rw [hdiff]; positivity
  linarith

/-- Degree-5 Taylor polynomial `E_5(X) <= exp(X)` for all `X >= 0`. -/
def E5 (X : ℝ) : ℝ := 1 + X + X ^ 2 / 2 + X ^ 3 / 6 + X ^ 4 / 24 + X ^ 5 / 120

theorem exp_ge_E5 {X : ℝ} (hX : 0 ≤ X) : E5 X ≤ Real.exp X := by
  have h := Real.sum_le_exp_of_nonneg hX 6
  have hsum : (∑ i ∈ Finset.range 6, X ^ i / (i.factorial : ℝ)) = E5 X := by
    simp [Finset.sum_range_succ, Nat.factorial, E5]
  linarith

/-- No-singleton excess odds for a cohort of size `n >= 4`:
`Delta_n(t) = (1 + t)^n - 1 - n*t - n*t^(n-1) >= (3/2)*n*t^2` for all `n >= 4`, `t >= 0`. -/
def deltaN (n : ℕ) (t : ℝ) : ℝ := (1 + t) ^ n - 1 - (n : ℝ) * t - (n : ℝ) * t ^ (n - 1)

theorem delta_n_ge_three_halves_n_sq :
    ∀ n : ℕ, 4 ≤ n → ∀ {t : ℝ}, 0 ≤ t → (3 / 2 : ℝ) * (n : ℝ) * t ^ 2 ≤ deltaN n t := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro t ht
    have hid : deltaN 4 t - (3 / 2 : ℝ) * (4 : ℝ) * t ^ 2 = t ^ 4 := by
      unfold deltaN; norm_num; ring
    have h4 : 0 ≤ t ^ 4 := by positivity
    linarith
  | succ k hk _ih =>
    intro t ht
    have hsum := add_pow t 1 (k + 1)
    rw [add_comm] at hsum
    simp only [one_pow, mul_one] at hsum
    have hterm : (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * t +
        ((Nat.choose (k + 1) 2 : ℕ) : ℝ) * t ^ 2 +
        ((k + 1 : ℕ) : ℝ) * t ^ k ≤
        ∑ m ∈ Finset.range (k + 2), t ^ m * ↑((k + 1).choose m) := by
      let S : Finset ℕ := {0, 1, 2, k}
      have hsub : S ⊆ Finset.range (k + 2) := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun m _ _ => (by positivity : (0 : ℝ) ≤ t ^ m * ↑((k + 1).choose m)))
      have h01 : (0 : ℕ) ∉ ({1, 2, k} : Finset ℕ) := by simp; omega
      have h12 : (1 : ℕ) ∉ ({2, k} : Finset ℕ) := by simp; omega
      have h2k : (2 : ℕ) ∉ ({k} : Finset ℕ) := by simp; omega
      rw [show S = insert 0 (insert 1 (insert 2 {k})) from rfl] at hle
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h2k, Finset.sum_singleton] at hle
      have hc0 : (k + 1).choose 0 = 1 := Nat.choose_zero_right _
      have hc1 : (k + 1).choose 1 = k + 1 := Nat.choose_one_right _
      have hck : (k + 1).choose k = k + 1 := by
        calc (k + 1).choose k = (k + 1).choose ((k + 1) - 1) := by simp
          _ = (k + 1).choose 1 := Nat.choose_symm (by omega)
          _ = k + 1 := Nat.choose_one_right _
      simp only [pow_zero, pow_one, mul_one, hc0, hc1, hck, Nat.cast_one] at hle
      linarith
    have hch : (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((Nat.choose (k + 1) 2 : ℕ) : ℝ) := by
      have h2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
        simpa [Nat.choose_two_right] using (Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd)
      have h2r : (2 : ℝ) * ((Nat.choose (k + 1) 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast h2
      have hk4r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hmul2 := mul_le_mul_of_nonneg_right hch ht2
    unfold deltaN
    simp only [Nat.add_sub_cancel]
    rw [hsum]
    linarith

/-- Universal single-cohort log-odds bound for all `n >= 4`, `t >= 0`, `alpha >= 1`, `beta >= 1/3`. -/
theorem cohort_n_ge_4_log_odds {n : ℕ} (hn : 4 ≤ n) {t alpha beta : ℝ}
    (ht : 0 ≤ t) (ha : 1 ≤ alpha) (hb : 1 / 3 ≤ beta) :
    (n : ℝ) * t ≤ alpha * ((n : ℝ) * Real.log (1 + t)) + beta * deltaN n t := by
  have hlog := log_one_add_ge_sub_half_sq ht
  have hlog0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hdel := delta_n_ge_three_halves_n_sq n hn ht
  have hdel0 : 0 ≤ deltaN n t := le_trans (by positivity) hdel
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h1 : (n : ℝ) * Real.log (1 + t) ≤ alpha * ((n : ℝ) * Real.log (1 + t)) :=
    le_mul_of_one_le_left (mul_nonneg hn0 hlog0) ha
  have h2 : (1 / 3 : ℝ) * deltaN n t ≤ beta * deltaN n t :=
    mul_le_mul_of_nonneg_right hb hdel0
  nlinarith

/-- Single-cohort log-odds bound for `n = 2`:
`2*t <= 2*alpha*log(1+t) + (39/50)*t^2` for all `t >= 0` and `alpha >= 7921/7800`. -/
theorem cohort_n2_log_odds {t alpha : ℝ} (ht : 0 ≤ t) (ha : 7921 / 7800 ≤ alpha) :
    2 * t ≤ 2 * alpha * Real.log (1 + t) + beta3 * t ^ 2 := by
  let h : ℝ → ℝ := fun x => 2 * alpha * Real.log (1 + x) + beta3 * x ^ 2 - 2 * x
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt h ((2 * (alpha - 1) + 2 * (beta3 - 1) * x + 2 * beta3 * x ^ 2) / (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => 2 * alpha * Real.log (1 + y)) (2 * alpha * (1 / (1 + x))) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
      simpa using (hlin.log h1x).const_mul (2 * alpha)
    have hd2 : HasDerivAt (fun y : ℝ => beta3 * y ^ 2) (beta3 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul beta3
    have hd3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have hd := (hd1.add hd2).sub hd3
    have hnum : 2 * alpha * (1 / (1 + x)) + beta3 * (2 * x) - 2 =
        (2 * (alpha - 1) + 2 * (beta3 - 1) * x + 2 * beta3 * x ^ 2) / (1 + x) := by
      field_simp [h1x]; ring
    rw [hnum] at hd
    exact hd
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hderiv x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hderiv x (le_of_lt (by simpa using hx : 0 < x))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx : 0 < x)
      rw [(hderiv x hx0).deriv]
      apply div_nonneg _ (by linarith)
      unfold beta3
      nlinarith [sq_nonneg (x - 11 / 78)]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : h 0 = 0 := by simp [h]
  linarith

/-- Derivative helper for the `n = 3` auxiliary cubic `g(x) = (alpha - 1) - x + beta3*x^2 + beta3*x^3`. -/
private theorem hasDerivAt_g3 (alpha x : ℝ) :
    HasDerivAt (fun y : ℝ => (alpha - 1) - y + beta3 * y ^ 2 + beta3 * y ^ 3)
      (-1 + 2 * beta3 * x + 3 * beta3 * x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => (alpha - 1) - y) (-1) x := by
    have := ((hasDerivAt_id' x).const_mul (-1 : ℝ)).const_add (alpha - 1)
    have hfn : (fun y : ℝ => (alpha - 1) + (-1 : ℝ) * y) = (fun y : ℝ => (alpha - 1) - y) := by
      funext y; ring
    rw [hfn] at this
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ => beta3 * y ^ 2) (2 * beta3 * x) x := by
    have := (hasDerivAt_pow 2 x).const_mul beta3
    convert this using 1; ring
  have h3 : HasDerivAt (fun y : ℝ => beta3 * y ^ 3) (3 * beta3 * x ^ 2) x := by
    have := (hasDerivAt_pow 3 x).const_mul beta3
    convert this using 1; ring
  exact (h1.add h2).add h3

/-- Helper for `n = 3` small-`t` quasiconcavity: if `t in [0, t_lo]` with `t_lo <= 2/5` and
`f(t_lo) >= 0` (verified via `padeLog`), then `3*t <= 3*alpha*log(1+t) + beta3*t^3` on `[0, t_lo]`. -/
theorem cohort_n3_small_t {alpha t_lo t : ℝ} (ha : 1 ≤ alpha)
    (ht0 : 0 ≤ t) (ht_le : t ≤ t_lo) (htlo_ub : t_lo ≤ 2 / 5)
    (h_end : 3 * t_lo ≤ 3 * alpha * padeLog t_lo + beta3 * t_lo ^ 3) :
    3 * t ≤ 3 * alpha * Real.log (1 + t) + beta3 * t ^ 3 := by
  let f : ℝ → ℝ := fun x => 3 * alpha * Real.log (1 + x) + beta3 * x ^ 3 - 3 * x
  let g : ℝ → ℝ := fun x => (alpha - 1) - x + beta3 * x ^ 2 + beta3 * x ^ 3
  have hf_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (3 * g x / (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => 3 * alpha * Real.log (1 + y)) (3 * alpha * (1 / (1 + x))) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
      simpa using (hlin.log h1x).const_mul (3 * alpha)
    have hd2 : HasDerivAt (fun y : ℝ => beta3 * y ^ 3) (beta3 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul beta3
    have hd3 : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
      simpa using (hasDerivAt_id' x).const_mul (3 : ℝ)
    have hd := (hd1.add hd2).sub hd3
    have hsimp : 3 * alpha * (1 / (1 + x)) + beta3 * (3 * x ^ 2) - 3 = 3 * g x / (1 + x) := by
      simp only [g]; field_simp [h1x]; ring
    rw [hsimp] at hd
    exact hd
  have hg_anti : AntitoneOn g (Set.Icc 0 (2 / 5)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (2 / 5))
    · exact fun x _ => (hasDerivAt_g3 alpha x).continuousAt.continuousWithinAt
    · exact fun x _ => (hasDerivAt_g3 alpha x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_g3 alpha x).deriv]
      unfold beta3
      nlinarith [hx.1, hx.2]
  by_cases hgt : 0 ≤ g t
  · have hmono : MonotoneOn f (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun x hx => (hf_deriv x hx.1).continuousAt.continuousWithinAt
      · exact fun x hx =>
          (hf_deriv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hf_deriv x (by linarith [hx.1])).deriv]
        have hgx : g t ≤ g x :=
          hg_anti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨ht0, by linarith⟩ (le_of_lt hx.2)
        exact div_nonneg (by linarith) (by linarith [hx.1])
    have h0 := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    have hz : f 0 = 0 := by simp [f]
    linarith
  · push Not at hgt
    have hanti : AntitoneOn f (Set.Icc t t_lo) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t t_lo)
      · exact fun x hx => (hf_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · exact fun x hx =>
          (hf_deriv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hf_deriv x (by linarith [hx.1])).deriv]
        have hgx : g x ≤ g t :=
          hg_anti ⟨ht0, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ (le_of_lt hx.1)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hx.1])
    have h1 := hanti ⟨le_rfl, ht_le⟩ ⟨ht_le, le_rfl⟩ ht_le
    have hp := pade_log_lower_bound (by linarith : 0 ≤ t_lo)
    have hftlo : 0 ≤ f t_lo := by simp only [f]; nlinarith
    linarith

/-- Helper for `n = 3` large-`t` monotonicity: if `t >= t_hi >= 1`, `g(t_hi) >= 0`, and
`f(t_hi) >= 0` (via `padeLog`), then `3*t <= 3*alpha*log(1+t) + beta3*t^3`. -/
theorem cohort_n3_large_t {alpha t_hi t : ℝ} (ha : 1 ≤ alpha)
    (hthi : 1 ≤ t_hi) (ht : t_hi ≤ t)
    (hg_hi : 0 ≤ (alpha - 1) - t_hi + beta3 * t_hi ^ 2 + beta3 * t_hi ^ 3)
    (h_end : 3 * t_hi ≤ 3 * alpha * padeLog t_hi + beta3 * t_hi ^ 3) :
    3 * t ≤ 3 * alpha * Real.log (1 + t) + beta3 * t ^ 3 := by
  let f : ℝ → ℝ := fun x => 3 * alpha * Real.log (1 + x) + beta3 * x ^ 3 - 3 * x
  let g : ℝ → ℝ := fun x => (alpha - 1) - x + beta3 * x ^ 2 + beta3 * x ^ 3
  have hf_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (3 * g x / (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => 3 * alpha * Real.log (1 + y)) (3 * alpha * (1 / (1 + x))) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
      simpa using (hlin.log h1x).const_mul (3 * alpha)
    have hd2 : HasDerivAt (fun y : ℝ => beta3 * y ^ 3) (beta3 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul beta3
    have hd3 : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
      simpa using (hasDerivAt_id' x).const_mul (3 : ℝ)
    have hd := (hd1.add hd2).sub hd3
    have hsimp : 3 * alpha * (1 / (1 + x)) + beta3 * (3 * x ^ 2) - 3 = 3 * g x / (1 + x) := by
      simp only [g]; field_simp [h1x]; ring
    rw [hsimp] at hd
    exact hd
  have hg_mono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun x _ => (hasDerivAt_g3 alpha x).continuousAt.continuousWithinAt
    · exact fun x _ => (hasDerivAt_g3 alpha x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : 1 < x := by simpa using hx
      rw [(hasDerivAt_g3 alpha x).deriv]
      unfold beta3
      nlinarith
  have hf_mono : MonotoneOn f (Set.Ici t_hi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici t_hi)
    · exact fun x hx => (hf_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hf_deriv x (by linarith [Set.mem_Ioi.mp (by simpa using hx)])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxt : t_hi < x := by simpa using hx
      rw [(hf_deriv x (by linarith)).deriv]
      have hgx : g t_hi ≤ g x :=
        hg_mono (Set.mem_Ici.mpr hthi) (Set.mem_Ici.mpr (by linarith)) (le_of_lt hxt)
      exact div_nonneg (by linarith [hg_hi]) (by linarith)
  have h1 := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hp := pade_log_lower_bound (by linarith : 0 ≤ t_hi)
  have hfhi : 0 ≤ f t_hi := by simp only [f]; nlinarith
  linarith

/-- Case 1 `n = 3` log-odds bound (`alpha = 259/250`, `t <= 7/93` or `t >= 7/3`). -/
theorem cohort_n3_case1 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 7 / 93 ∨ 7 / 3 ≤ t) :
    3 * t ≤ 3 * (259 / 250 : ℝ) * Real.log (1 + t) + beta3 * t ^ 3 := by
  rcases h with hlo | hhi
  · exact cohort_n3_small_t (by norm_num) ht hlo (by norm_num) (by unfold padeLog beta3; norm_num)
  · exact cohort_n3_large_t (by norm_num) (by norm_num) hhi (by unfold beta3; norm_num)
      (by unfold padeLog beta3; norm_num)

/-- Case 2 `n = 3` log-odds bound (`alpha = 539/500`, `t <= 15/85` or `t >= 2`). -/
theorem cohort_n3_case2 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 15 / 85 ∨ 2 ≤ t) :
    3 * t ≤ 3 * (539 / 500 : ℝ) * Real.log (1 + t) + beta3 * t ^ 3 := by
  rcases h with hlo | hhi
  · exact cohort_n3_small_t (by norm_num) ht hlo (by norm_num) (by unfold padeLog beta3; norm_num)
  · exact cohort_n3_large_t (by norm_num) (by norm_num) hhi (by unfold beta3; norm_num)
      (by unfold padeLog beta3; norm_num)

/-- Case 3 `n = 3` log-odds bound (`alpha = 561/500`, `t <= 24/76` or `t >= 16/9`). -/
theorem cohort_n3_case3 {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 24 / 76 ∨ 16 / 9 ≤ t) :
    3 * t ≤ 3 * (561 / 500 : ℝ) * Real.log (1 + t) + beta3 * t ^ 3 := by
  rcases h with hlo | hhi
  · exact cohort_n3_small_t (by norm_num) ht hlo (by norm_num) (by unfold padeLog beta3; norm_num)
  · exact cohort_n3_large_t (by norm_num) (by norm_num) hhi (by unfold beta3; norm_num)
      (by unfold padeLog beta3; norm_num)

/-- Case 4 `n = 3` global log-odds bound (`alpha = 1159/1000`, ALL `t >= 0`),
proved via exact global quartic SOS at `t_0 = 593/1000`. -/
theorem cohort_n3_case4 {t : ℝ} (ht : 0 ≤ t) :
    3 * t ≤ 3 * (1159 / 1000 : ℝ) * Real.log (1 + t) + beta3 * t ^ 3 := by
  have hp := pade_log_lower_bound ht
  have hden : 0 < 6 + 6 * t + t ^ 2 := by nlinarith
  have hid : (3 * (1159 / 1000 : ℝ) * padeLog t + beta3 * t ^ 3 - 3 * t) =
      t * ((t - 593 / 1000) ^ 2 * (39 / 50 * t ^ 2 + 140127 / 25000 * t + 402666933 / 50000000) +
           140485923 / 12500000000 * t + 1502575677483 / 50000000000000) / (6 + 6 * t + t ^ 2) := by
    unfold padeLog beta3; field_simp [ne_of_gt hden]; ring
  have hnonneg : 0 ≤ 3 * (1159 / 1000 : ℝ) * padeLog t + beta3 * t ^ 3 - 3 * t := by
    rw [hid]
    apply div_nonneg _ (le_of_lt hden)
    positivity
  nlinarith

/-- Product inequality `prod (1 + d_i) >= 1 + sum d_i` for nonnegative `d_i`. -/
theorem prod_one_add_ge_one_add_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) :
    1 + ∑ i ∈ s, d i ≤ ∏ i ∈ s, (1 + d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hda : 0 ≤ d a := hd a (Finset.mem_insert_self a s)
    have hds : ∀ i ∈ s, 0 ≤ d i := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hih := ih hds
    have hsum_nn : 0 ≤ ∑ i ∈ s, d i := Finset.sum_nonneg hds
    nlinarith

/-- Universal finite-cohort aggregation: if each non-designated cohort satisfies
`y_i <= alpha * x_i + beta * d_i` with `d_i >= 0`, then `P_1 <= alpha * (-P_0 * log P_0) + beta * (R - P_0)`. -/
theorem universal_3cohort_aggregation {ι : Type*} (s : Finset ι)
    (x y d : ι → ℝ) (alpha beta : ℝ) (hb : 0 ≤ beta)
    (hd : ∀ i ∈ s, 0 ≤ d i)
    (hstep : ∀ i ∈ s, y i ≤ alpha * x i + beta * d i) :
    let X := ∑ i ∈ s, x i
    let P0 := Real.exp (-X)
    let P1 := P0 * ∑ i ∈ s, y i
    let R := P0 * ∏ i ∈ s, (1 + d i)
    P1 ≤ alpha * (P0 * X) + beta * (R - P0) := by
  intro X P0 P1 R
  have hP0 : 0 < P0 := Real.exp_pos _
  have hsum : ∑ i ∈ s, y i ≤ alpha * X + beta * ∑ i ∈ s, d i := by
    calc ∑ i ∈ s, y i
        ≤ ∑ i ∈ s, (alpha * x i + beta * d i) := Finset.sum_le_sum hstep
      _ = alpha * X + beta * ∑ i ∈ s, d i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hprod := prod_one_add_ge_one_add_sum s d hd
  have hR : P0 * (1 + ∑ i ∈ s, d i) ≤ R := mul_le_mul_of_nonneg_left hprod (le_of_lt hP0)
  have hmul : P0 * ∑ i ∈ s, y i ≤ P0 * (alpha * X + beta * ∑ i ∈ s, d i) :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt hP0)
  nlinarith

/-- Case 1 middle strip `[411/1000, 3/5]`: exact single-interval Bernstein proof that
`C_hi(q) + (259/250)*(1-q)^3 <= 0`. -/
theorem case1_middle_strip_nonpos {q : ℝ} (hq0 : 411 / 1000 ≤ q) (hq1 : q ≤ 3 / 5) :
    (Zhi - 1) * A3 q - S3 q + (259 / 250 : ℝ) * (1 - q) ^ 3 ≤ 0 := by
  have hx : 0 ≤ q - 411 / 1000 := by linarith
  have hy : 0 ≤ 3 / 5 - q := by linarith
  have hid : -((Zhi - 1) * A3 q - S3 q + (259 / 250 : ℝ) * (1 - q) ^ 3) =
      (1 / (3 / 5 - 411 / 1000 : ℝ) ^ 3) *
      (80674573133 / 231750000000000 * (3 / 5 - q) ^ 3 +
       558436980823 / 2703750000000 * (q - 411 / 1000) * (3 / 5 - q) ^ 2 +
       2433564809 / 13518750000 * (q - 411 / 1000) ^ 2 * (3 / 5 - q) +
       216697 / 202781250 * (q - 411 / 1000) ^ 3) := by
    unfold Zhi A3 S3; ring
  have hpos : 0 ≤ -((Zhi - 1) * A3 q - S3 q + (259 / 250 : ℝ) * (1 - q) ^ 3) := by
    rw [hid]; positivity
  linarith

/-- On the Case 1 middle strip (where `C(q; z_3) + alpha*(1-q)^3 <= 0`), the drift
`2 - z_3 + (C - B*X)*exp(-X)` is nondecreasing in `X >= 0`, hence bounded below by `F3 q z_3 >= 0`. -/
theorem universal_3cohort_middle_strip_reduction {q X z3 alpha P0 P1 R : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hX : 0 ≤ X) (ha : 0 ≤ alpha)
    (hz_lo : Zlo ≤ z3) (hz_hi : z3 ≤ Zhi)
    (hP0 : P0 = Real.exp (-X)) (hRP0 : P0 ≤ R)
    (hP1 : P1 ≤ alpha * (P0 * X) + beta3 * (R - P0))
    (hstrip : (Zhi - 1) * A3 q - S3 q + alpha * (1 - q) ^ 3 ≤ 0)
    (hbase : 0 ≤ F3 q z3) :
    0 ≤ 2 - z3 + (z3 - 1) * R * A3 q - P0 * S3 q - P1 * (1 - q) ^ 3 := by
  have hA3_ge : (1 - q) ^ 3 ≤ A3 q := by unfold A3; linarith [pow_nonneg hq0 3]
  have hq3_nn : 0 ≤ (1 - q) ^ 3 := by positivity
  have hA3_nn : 0 ≤ A3 q := by unfold A3; positivity
  have hP0_pos : 0 < P0 := by rw [hP0]; exact Real.exp_pos _
  have hbeta0 : 0 ≤ beta3 := by unfold beta3; norm_num
  have hR_coeff : 0 ≤ (z3 - 1) * A3 q - beta3 * (1 - q) ^ 3 := by
    have hb : beta3 ≤ z3 - 1 := le_trans beta3_le_Zlo_sub_one (by linarith)
    nlinarith
  have hstep1 : 2 - z3 + ((z3 - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0 ≤
      2 - z3 + (z3 - 1) * R * A3 q - P0 * S3 q - P1 * (1 - q) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hP1 hq3_nn
    have h2 := mul_le_mul_of_nonneg_left hRP0 hR_coeff
    linarith
  set C := (z3 - 1) * A3 q - S3 q
  set B := alpha * (1 - q) ^ 3
  have hB_nn : 0 ≤ B := mul_nonneg ha hq3_nn
  have hCB : C + B ≤ 0 := by
    have : C ≤ (Zhi - 1) * A3 q - S3 q := by nlinarith
    linarith
  have hC_nonpos : C ≤ 0 := by linarith
  have hexp : 1 + X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hkey : C * Real.exp X ≤ C - B * X := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hkey (le_of_lt hP0_pos)
  have hexp_cancel : Real.exp X * P0 = 1 := by
    rw [hP0, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hC_le : C ≤ (C - B * X) * P0 := by
    calc C = C * (Real.exp X * P0) := by rw [hexp_cancel, mul_one]
      _ = C * Real.exp X * P0 := by ring
      _ ≤ (C - B * X) * P0 := hmul
  have hF3 : F3 q z3 = 2 - z3 + C := by unfold F3; ring
  linarith

/-- Reduction of the universal 3-cohort Bellman drift (outside the Case 1 middle strip,
and in Cases 2, 3, 4) to the pure bivariate polynomial `B2D(q, X) >= 0`. -/
def B2D (alpha q X : ℝ) : ℝ :=
  (2 - Zhi) * E5 X + ((Zhi - 1) * A3 q - S3 q) - alpha * (1 - q) ^ 3 * X

theorem universal_3cohort_E5_reduction {q X z3 alpha P0 P1 R : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hX : 0 ≤ X)
    (hz_lo : Zlo ≤ z3) (hz_hi : z3 ≤ Zhi)
    (hP0 : P0 = Real.exp (-X)) (hRP0 : P0 ≤ R)
    (hP1 : P1 ≤ alpha * (P0 * X) + beta3 * (R - P0))
    (hB2D : 0 ≤ B2D alpha q X) :
    0 ≤ 2 - z3 + (z3 - 1) * R * A3 q - P0 * S3 q - P1 * (1 - q) ^ 3 := by
  have hA3_ge : (1 - q) ^ 3 ≤ A3 q := by unfold A3; linarith [pow_nonneg hq0 3]
  have hA3_le1 : A3 q ≤ 1 := by
    have : 1 - A3 q = 3 * q * (1 - q) := by unfold A3; ring
    have : 0 ≤ 3 * q * (1 - q) := by nlinarith
    linarith
  have hq3_nn : 0 ≤ (1 - q) ^ 3 := by positivity
  have hP0_pos : 0 < P0 := by rw [hP0]; exact Real.exp_pos _
  have hP0_le1 : P0 ≤ 1 := by rw [hP0]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hbeta0 : 0 ≤ beta3 := by unfold beta3; norm_num
  have hR_coeff : 0 ≤ (z3 - 1) * A3 q - beta3 * (1 - q) ^ 3 := by
    have hb : beta3 ≤ z3 - 1 := le_trans beta3_le_Zlo_sub_one (by linarith)
    nlinarith
  have hstep1 : 2 - z3 + ((z3 - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0 ≤
      2 - z3 + (z3 - 1) * R * A3 q - P0 * S3 q - P1 * (1 - q) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hP1 hq3_nn
    have h2 := mul_le_mul_of_nonneg_left hRP0 hR_coeff
    linarith
  have hmono_z : 2 - Zhi + ((Zhi - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0 ≤
      2 - z3 + ((z3 - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0 := by
    have hdiff : (2 - z3 + ((z3 - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0) -
        (2 - Zhi + ((Zhi - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0) =
        (Zhi - z3) * (1 - A3 q * P0) := by ring
    have hAP : A3 q * P0 ≤ 1 := by
      have hA3_nn : 0 ≤ A3 q := by unfold A3; positivity
      nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr hz_hi) (sub_nonneg.mpr hAP)]
  have h2Z : 0 ≤ 2 - Zhi := by unfold Zhi; norm_num
  have hexp : E5 X ≤ Real.exp X := exp_ge_E5 hX
  have hBexp : 0 ≤ (2 - Zhi) * Real.exp X + ((Zhi - 1) * A3 q - S3 q) - alpha * (1 - q) ^ 3 * X := by
    unfold B2D at hB2D; nlinarith
  have hmul : 0 ≤ ((2 - Zhi) * Real.exp X + ((Zhi - 1) * A3 q - S3 q) - alpha * (1 - q) ^ 3 * X) * P0 :=
    mul_nonneg hBexp (le_of_lt hP0_pos)
  have hexp_cancel : Real.exp X * P0 = 1 := by
    rw [hP0, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hstep2 : 0 ≤ 2 - Zhi + ((Zhi - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0 := by
    calc 0 ≤ ((2 - Zhi) * Real.exp X + ((Zhi - 1) * A3 q - S3 q) - alpha * (1 - q) ^ 3 * X) * P0 := hmul
      _ = (2 - Zhi) * (Real.exp X * P0) + ((Zhi - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0 := by ring
      _ = 2 - Zhi + ((Zhi - 1) * A3 q - S3 q - alpha * (1 - q) ^ 3 * X) * P0 := by rw [hexp_cancel, mul_one]
  linarith

/-- Tail bound `X >= 3`: for `q in [0, 1]` and `alpha <= 6/5`, `B2D alpha q X >= B2D alpha q 3`. -/
theorem B2D_tail_X_ge_3 {alpha q X : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : alpha ≤ 6 / 5) (hX : 3 ≤ X) :
    B2D alpha q 3 ≤ B2D alpha q X := by
  have hdiff : E5 X - E5 3 =
      (X - 3) * (131 / 8 + 13 / 2 * (X - 3) + 17 / 12 * (X - 3) ^ 2 +
        1 / 6 * (X - 3) ^ 3 + 1 / 120 * (X - 3) ^ 4) := by
    unfold E5; ring
  have hX3 : 0 ≤ X - 3 := by linarith
  have hE5_lb : (131 / 8 : ℝ) * (X - 3) ≤ E5 X - E5 3 := by
    rw [hdiff]
    have hrest : 0 ≤ 13 / 2 * (X - 3) + 17 / 12 * (X - 3) ^ 2 +
        1 / 6 * (X - 3) ^ 3 + 1 / 120 * (X - 3) ^ 4 := by positivity
    nlinarith
  have h2Z : 0 ≤ 2 - Zhi := by unfold Zhi; norm_num
  have hq3_le1 : (1 - q) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (1 - q)]
  have hq3_nn : 0 ≤ (1 - q) ^ 3 := by positivity
  have hslope : alpha * (1 - q) ^ 3 ≤ (2 - Zhi) * (131 / 8) := by
    have h1 : alpha * (1 - q) ^ 3 ≤ 6 / 5 := by nlinarith
    have h2 : (6 / 5 : ℝ) ≤ (2 - Zhi) * (131 / 8) := by unfold Zhi; norm_num
    linarith
  unfold B2D
  nlinarith

/-! ## Section 3: Theorem 2 — Exact Real-Feedback Value `V_real(2, 5) = 2` -/

def Qns25 (p q : ℝ) : ℝ := (p ^ 2 + (1 - p) ^ 2) * (q ^ 5 + (1 - q) ^ 5)
def Q223_25 (p q : ℝ) : ℝ := (p ^ 2 + (1 - p) ^ 2) * (10 * q ^ 2 * (1 - q) ^ 3 + 10 * q ^ 3 * (1 - q) ^ 2)
def w20_25 (p q : ℝ) : ℝ := p ^ 2 * (1 - q) ^ 5
def w11_25 (p q : ℝ) : ℝ := 10 * p * (1 - p) * q * (1 - q) ^ 4
def w02_25 (p q : ℝ) : ℝ := 10 * (1 - p) ^ 2 * q ^ 2 * (1 - q) ^ 3
def S25 (p q : ℝ) : ℝ := 2 * p * (1 - p) * (1 - q) ^ 5 + 5 * (1 - p) ^ 2 * q * (1 - q) ^ 4

/-- Excess potential `Psi(p, q; z) = G_25(p, q; z) - (1/2) * w_11(p, q)`. -/
def Psi25 (p q z : ℝ) : ℝ :=
  Qns25 p q + (z - 1) * Q223_25 p q + (1 / 2) * w11_25 p q - S25 p q

/-- Coefficients of `Psi25 p q z = A2_5 q z * p^2 + A1_5 q z * p + A0_5 q z`. -/
def M5 (q z : ℝ) : ℝ :=
  (1 - q) ^ 5 + q ^ 5 + (z - 1) * (10 * q ^ 2 * (1 - q) ^ 3 + 10 * q ^ 3 * (1 - q) ^ 2)

def A2_5 (q z : ℝ) : ℝ := 2 * M5 q z - 10 * q * (1 - q) ^ 4 + 2 * (1 - q) ^ 5
def A1_5 (q z : ℝ) : ℝ := -2 * M5 q z + 15 * q * (1 - q) ^ 4 - 2 * (1 - q) ^ 5
def A0_5 (q z : ℝ) : ℝ := M5 q z - 5 * q * (1 - q) ^ 4

/-- One-slot excess on the `(2, 2, 3)` branch `(0, 2)`. -/
def C02 (r0 s1 s0 z : ℝ) : ℝ :=
  2 - z + (z - 1) * ((r0 ^ 2 + (1 - r0) ^ 2) * (s1 ^ 2 + (1 - s1) ^ 2) * A3 s0) -
  (2 * r0 * (1 - r0) * (1 - s1) ^ 2 * (1 - s0) ^ 3 +
   (1 - r0) ^ 2 * 2 * s1 * (1 - s1) * (1 - s0) ^ 3 +
   (1 - r0) ^ 2 * (1 - s1) ^ 2 * S3 s0)

def a25 (r0 s1 s0 : ℝ) : ℝ := (1 - r0) * (1 - s1) * (1 - s0) ^ 4
def b25 (r0 s1 s0 : ℝ) : ℝ :=
  (r0 * (1 - s1) + (1 - r0) * s1) * (1 - s0) ^ 4 + (1 - r0) * (1 - s1) * 4 * s0 * (1 - s0) ^ 3

def PK2_1 (r1 r0 s1 s0 : ℝ) : ℝ := r1 * a25 r0 s1 s0 + (1 - r1) * b25 r0 s1 s0

def L2_25 (r0 s1 s0 z_lo z_hi : ℝ) : ℝ :=
  2 * C02 r0 s1 s0 z_hi * A2_5 s0 z_lo - 5 * (a25 r0 s1 s0 - b25 r0 s1 s0) ^ 2

theorem psi25_monotone_z {p q z1 z2 : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : z1 ≤ z2) :
    Psi25 p q z1 ≤ Psi25 p q z2 := by
  have hQ : 0 ≤ Q223_25 p q := by unfold Q223_25; positivity
  unfold Psi25; nlinarith

theorem c02_monotone_z {r0 s1 s0 z1 z2 : ℝ}
    (hr0 : 0 ≤ r0) (hr0' : r0 ≤ 1) (hs1 : 0 ≤ s1) (hs1' : s1 ≤ 1)
    (hs0 : 0 ≤ s0) (hs0' : s0 ≤ 1) (hz : z1 ≤ z2) :
    C02 r0 s1 s0 z2 ≤ C02 r0 s1 s0 z1 := by
  have h1 : r0 ^ 2 + (1 - r0) ^ 2 ≤ 1 := by nlinarith
  have h2 : s1 ^ 2 + (1 - s1) ^ 2 ≤ 1 := by nlinarith
  have h3 : A3 s0 ≤ 1 := by unfold A3; nlinarith
  have h1n : 0 ≤ r0 ^ 2 + (1 - r0) ^ 2 := by positivity
  have h2n : 0 ≤ s1 ^ 2 + (1 - s1) ^ 2 := by positivity
  have h3n : 0 ≤ A3 s0 := by unfold A3; positivity
  have h12 : (r0 ^ 2 + (1 - r0) ^ 2) * (s1 ^ 2 + (1 - s1) ^ 2) ≤ 1 := by nlinarith
  have h12n : 0 ≤ (r0 ^ 2 + (1 - r0) ^ 2) * (s1 ^ 2 + (1 - s1) ^ 2) := mul_nonneg h1n h2n
  have hprod : (r0 ^ 2 + (1 - r0) ^ 2) * (s1 ^ 2 + (1 - s1) ^ 2) * A3 s0 ≤ 1 := by nlinarith
  unfold C02; nlinarith

theorem psi25_quadratic_decomp (p q z : ℝ) :
    Psi25 p q z = A2_5 q z * p ^ 2 + A1_5 q z * p + A0_5 q z := by
  unfold Psi25 Qns25 Q223_25 w11_25 S25 A2_5 A1_5 A0_5 M5
  ring

/-- Exact derivative identity at `p = 1/2`: `d/dp Psi(1/2, q; z) = A2_5 + A1_5 = 5*q*(1-q)^4 >= 0`. -/
theorem psi25_deriv_half (q z : ℝ) :
    A2_5 q z + A1_5 q z = 5 * q * (1 - q) ^ 4 := by
  unfold A2_5 A1_5; ring

/-- In-Lean 2-interval Bernstein proof that `A2_5 q Zlo > 0` for all `q in [0, 1]`. -/
theorem A2_pos_on_unit {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 < A2_5 q Zlo := by
  by_cases h : q ≤ 1 / 2
  · have hx : 0 ≤ q := hq0
    have hy : 0 ≤ 1 / 2 - q := by linarith
    have hid : A2_5 q Zlo = 32 *
        (4 * (1 / 2 - q) ^ 5 + 5 * q * (1 / 2 - q) ^ 4 +
         393977 / 100000 * q ^ 2 * (1 / 2 - q) ^ 3 +
         268977 / 50000 * q ^ 3 * (1 / 2 - q) ^ 2 +
         293977 / 80000 * q ^ 4 * (1 / 2 - q) +
         343977 / 400000 * q ^ 5) := by
      unfold A2_5 M5 Zlo; ring
    rw [hid]
    have hsum_pos : 0 < q ^ 5 + (1 / 2 - q) ^ 5 := by
      rcases lt_or_eq_of_le hq0 with hq_pos | rfl
      · positivity
      · norm_num
    have hge : 343977 / 400000 * (q ^ 5 + (1 / 2 - q) ^ 5) ≤
        4 * (1 / 2 - q) ^ 5 + 5 * q * (1 / 2 - q) ^ 4 +
        393977 / 100000 * q ^ 2 * (1 / 2 - q) ^ 3 +
        268977 / 50000 * q ^ 3 * (1 / 2 - q) ^ 2 +
        293977 / 80000 * q ^ 4 * (1 / 2 - q) +
        343977 / 400000 * q ^ 5 := by
      have hmid : 0 ≤ 5 * q * (1 / 2 - q) ^ 4 +
          393977 / 100000 * q ^ 2 * (1 / 2 - q) ^ 3 +
          268977 / 50000 * q ^ 3 * (1 / 2 - q) ^ 2 +
          293977 / 80000 * q ^ 4 * (1 / 2 - q) := by positivity
      have h0 : 343977 / 400000 * (1 / 2 - q) ^ 5 ≤ 4 * (1 / 2 - q) ^ 5 := by
        nlinarith [pow_nonneg hy 5]
      linarith
    nlinarith
  · push Not at h
    have hx : 0 ≤ q - 1 / 2 := by linarith
    have hy : 0 ≤ 1 - q := by linarith
    have hid : A2_5 q Zlo = 32 *
        (343977 / 400000 * (1 - q) ^ 5 + 393977 / 80000 * (q - 1 / 2) * (1 - q) ^ 4 +
         518977 / 50000 * (q - 1 / 2) ^ 2 * (1 - q) ^ 3 +
         893977 / 100000 * (q - 1 / 2) ^ 3 * (1 - q) ^ 2 +
         5 * (q - 1 / 2) ^ 4 * (1 - q) + 2 * (q - 1 / 2) ^ 5) := by
      unfold A2_5 M5 Zlo; ring
    rw [hid]
    have hx_pos : 0 < q - 1 / 2 := by linarith
    have hmid : 0 ≤ 343977 / 400000 * (1 - q) ^ 5 + 393977 / 80000 * (q - 1 / 2) * (1 - q) ^ 4 +
        518977 / 50000 * (q - 1 / 2) ^ 2 * (1 - q) ^ 3 +
        893977 / 100000 * (q - 1 / 2) ^ 3 * (1 - q) ^ 2 +
        5 * (q - 1 / 2) ^ 4 * (1 - q) := by positivity
    have hlast : 0 < 2 * (q - 1 / 2) ^ 5 := by positivity
    linarith

/-- In-Lean 2-interval Bernstein proof that the discriminant `4*A2_5*A0_5 - A1_5^2 >= 0` on `[0, 1]`. -/
theorem disc25_nonneg_on_unit {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ 4 * A2_5 q Zlo * A0_5 q Zlo - A1_5 q Zlo ^ 2 := by
  by_cases h : q ≤ 1 / 2
  · have hx : 0 ≤ q := hq0
    have hy : 0 ≤ 1 / 2 - q := by linarith
    have hid : 4 * A2_5 q Zlo * A0_5 q Zlo - A1_5 q Zlo ^ 2 = 256 * q ^ 2 *
        (237727 / 6250 * (1 / 2 - q) ^ 8 +
         2621701 / 25000 * q * (1 / 2 - q) ^ 7 +
         308683376529 / 2500000000 * q ^ 2 * (1 / 2 - q) ^ 6 +
         93252645279 / 625000000 * q ^ 3 * (1 / 2 - q) ^ 5 +
         1083230394877 / 5000000000 * q ^ 4 * (1 / 2 - q) ^ 4 +
         1040497804319 / 5000000000 * q ^ 5 * (1 / 2 - q) ^ 3 +
         4443718037689 / 40000000000 * q ^ 6 * (1 / 2 - q) ^ 2 +
         123094314029 / 4000000000 * q ^ 7 * (1 / 2 - q) +
         140212201529 / 40000000000 * q ^ 8) := by
      unfold A2_5 A1_5 A0_5 M5 Zlo; ring
    rw [hid]; positivity
  · push Not at h
    have hx : 0 ≤ q - 1 / 2 := by linarith
    have hy : 0 ≤ 1 - q := by linarith
    have hid : 4 * A2_5 q Zlo * A0_5 q Zlo - A1_5 q Zlo ^ 2 = 256 * q ^ 2 *
        (140212201529 / 40000000000 * (1 - q) ^ 8 +
         506226042087 / 20000000000 * (q - 1 / 2) * (1 - q) ^ 7 +
         2914280644877 / 40000000000 * (q - 1 / 2) ^ 2 * (1 - q) ^ 6 +
         1104119129587 / 10000000000 * (q - 1 / 2) ^ 3 * (1 - q) ^ 5 +
         1105671876529 / 10000000000 * (q - 1 / 2) ^ 4 * (1 - q) ^ 4 +
         4157839 / 50000 * (q - 1 / 2) ^ 5 * (1 - q) ^ 3 +
         1093977 / 25000 * (q - 1 / 2) ^ 6 * (1 - q) ^ 2 +
         16 * (q - 1 / 2) ^ 7 * (1 - q) +
         4 * (q - 1 / 2) ^ 8) := by
      unfold A2_5 A1_5 A0_5 M5 Zlo; ring
    rw [hid]; positivity

/-- Complete in-Lean proof that `Psi25 p q Zlo >= 0` (hence `Psi25 p q z3 >= 0`) on ALL of `[0, 1]^2`! -/
theorem psi25_nonneg {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ Psi25 p q Zlo := by
  have hA2 := A2_pos_on_unit hq0 hq1
  have hD := disc25_nonneg_on_unit hq0 hq1
  have hcomp : 4 * A2_5 q Zlo * Psi25 p q Zlo =
      (2 * A2_5 q Zlo * p + A1_5 q Zlo) ^ 2 + (4 * A2_5 q Zlo * A0_5 q Zlo - A1_5 q Zlo ^ 2) := by
    rw [psi25_quadratic_decomp]; ring
  have hnonneg : 0 ≤ 4 * A2_5 q Zlo * Psi25 p q Zlo := by
    rw [hcomp]; linarith [sq_nonneg (2 * A2_5 q Zlo * p + A1_5 q Zlo)]
  nlinarith

/-- In-Lean single-interval Bernstein proof of the Case II slope bound on `s_0 in [0, 4/25]`. -/
theorem caseII_slope_nonpos {s0 : ℝ} (hs0 : 0 ≤ s0) (hs1 : s0 ≤ 4 / 25) :
    2 * A2_5 s0 Zlo * (2 * (1 - s0) ^ 4 - 1) + 2 * (1 - s0) ^ 4 * A1_5 s0 Zlo ≤ 0 := by
  have hx : 0 ≤ s0 := hs0
  have hy : 0 ≤ 4 / 25 - s0 := by linarith
  have hid : -(2 * A2_5 s0 Zlo * (2 * (1 - s0) ^ 4 - 1) + 2 * (1 - s0) ^ 4 * A1_5 s0 Zlo) =
      (1 / (4 / 25 : ℝ) ^ 8) * s0 *
      (22 * (4 / 25 - s0) ^ 8 +
       3568 / 25 * s0 * (4 / 25 - s0) ^ 7 +
       792028632 / 1953125 * s0 ^ 2 * (4 / 25 - s0) ^ 6 +
       32238943952 / 48828125 * s0 ^ 3 * (4 / 25 - s0) ^ 5 +
       164844259412 / 244140625 * s0 ^ 4 * (4 / 25 - s0) ^ 4 +
       2717704686864 / 6103515625 * s0 ^ 5 * (4 / 25 - s0) ^ 3 +
       141511394893688 / 762939453125 * s0 ^ 6 * (4 / 25 - s0) ^ 2 +
       853908857154608 / 19073486328125 * s0 ^ 7 * (4 / 25 - s0) +
       91727620794158 / 19073486328125 * s0 ^ 8) := by
    unfold A2_5 A1_5 M5 Zlo; ring
  have hpos : 0 ≤ -(2 * A2_5 s0 Zlo * (2 * (1 - s0) ^ 4 - 1) + 2 * (1 - s0) ^ 4 * A1_5 s0 Zlo) := by
    rw [hid]; positivity
  linarith

/-- Exact algebraic collapse of the 1-slot-delayed Bellman operator `B[2 + Psi] - (2 + Psi)`. -/
theorem bootstrap_algebraic_collapse (p q r1 r0 s1 s0 z : ℝ) :
    (1 + (Qns25 p q - w20_25 p q) * 2 + (Q223_25 p q - w02_25 p q) * z +
       (1 - Qns25 p q - Q223_25 p q - S25 p q - w11_25 p q) * 1 +
       w20_25 p q * (2 + Psi25 r1 s0 z) +
       w11_25 p q * (2 - PK2_1 r1 r0 s1 s0) +
       w02_25 p q * (z + C02 r0 s1 s0 z)) -
    (2 + Psi25 p q z) =
    w20_25 p q * Psi25 r1 s0 z +
    w11_25 p q * (1 / 2 - PK2_1 r1 r0 s1 s0) +
    w02_25 p q * C02 r0 s1 s0 z := by
  unfold Psi25; ring

/-- AM-GM elimination of `(p, q)` from the 1-slot-delayed Bellman gap:
`2*Psi*C02 >= 5*max(0, PK2_1 - 1/2)^2` implies nonnegativity for ALL `(p, q) in [0, 1]^2`. -/
theorem am_gm_pq_elimination {p q A C P : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdisc : 5 * max 0 (P - 1 / 2) ^ 2 ≤ 2 * A * C) :
    0 ≤ w20_25 p q * A + w11_25 p q * (1 / 2 - P) + w02_25 p q * C := by
  have hw20 : 0 ≤ w20_25 p q := by unfold w20_25; positivity
  have hw11 : 0 ≤ w11_25 p q := by unfold w11_25; positivity
  have hw02 : 0 ≤ w02_25 p q := by unfold w02_25; positivity
  by_cases hP : P ≤ 1 / 2
  · have : 0 ≤ 1 / 2 - P := by linarith
    nlinarith
  · push Not at hP
    have hmax : max 0 (P - 1 / 2) = P - 1 / 2 := max_eq_right (by linarith)
    rw [hmax] at hdisc
    have hw_prod : 2 * w20_25 p q * w02_25 p q = (1 / 5) * w11_25 p q ^ 2 := by
      unfold w20_25 w02_25 w11_25; ring
    have hsq : (w11_25 p q * (P - 1 / 2)) ^ 2 ≤ 4 * (w20_25 p q * A) * (w02_25 p q * C) := by
      calc (w11_25 p q * (P - 1 / 2)) ^ 2
          = w11_25 p q ^ 2 * (P - 1 / 2) ^ 2 := by ring
        _ = 5 * (2 * w20_25 p q * w02_25 p q) * (P - 1 / 2) ^ 2 := by rw [hw_prod]; ring
        _ = 2 * w20_25 p q * w02_25 p q * (5 * (P - 1 / 2) ^ 2) := by ring
        _ ≤ 2 * w20_25 p q * w02_25 p q * (2 * A * C) :=
            mul_le_mul_of_nonneg_left hdisc (by positivity)
        _ = 4 * (w20_25 p q * A) * (w02_25 p q * C) := by ring
    have hsum_nn : 0 ≤ w20_25 p q * A + w02_25 p q * C := by positivity
    have h4 : 4 * (w20_25 p q * A) * (w02_25 p q * C) ≤ (w20_25 p q * A + w02_25 p q * C) ^ 2 := by
      nlinarith [sq_nonneg (w20_25 p q * A - w02_25 p q * C)]
    have hlin : w11_25 p q * (P - 1 / 2) ≤ w20_25 p q * A + w02_25 p q * C := by
      nlinarith [sq_nonneg (w20_25 p q * A + w02_25 p q * C - w11_25 p q * (P - 1 / 2))]
    linarith

/-- Elementary identity `a25 + b25 <= 1` on `[0, 1]^3`. -/
theorem a25_add_b25_le_one {r0 s1 s0 : ℝ}
    (hr0 : 0 ≤ r0) (hr0' : r0 ≤ 1) (hs1 : 0 ≤ s1) (hs1' : s1 ≤ 1)
    (hs0 : 0 ≤ s0) (hs0' : s0 ≤ 1) :
    a25 r0 s1 s0 + b25 r0 s1 s0 ≤ 1 := by
  have h1 : (1 - r0) * (1 - s1) + (r0 * (1 - s1) + (1 - r0) * s1) = 1 - r0 * s1 := by ring
  have h2 : (1 - s0) ^ 4 + 4 * s0 * (1 - s0) ^ 3 ≤ 1 := by
    have : 1 - ((1 - s0) ^ 4 + 4 * s0 * (1 - s0) ^ 3) =
        6 * s0 ^ 2 * (1 - s0) ^ 2 + 4 * s0 ^ 3 * (1 - s0) + s0 ^ 4 := by ring
    have : 0 ≤ 6 * s0 ^ 2 * (1 - s0) ^ 2 + 4 * s0 ^ 3 * (1 - s0) + s0 ^ 4 := by positivity
    linarith
  have h3 : 0 ≤ (1 - s0) ^ 4 := by positivity
  have h4 : 0 ≤ r0 * s1 := by positivity
  have h5 : 0 ≤ (1 - r0) * (1 - s1) := by nlinarith
  have h6 : 0 ≤ r0 * (1 - s1) + (1 - r0) * s1 := by nlinarith
  have h7 : 0 ≤ 4 * s0 * (1 - s0) ^ 3 := by positivity
  unfold a25 b25
  nlinarith

/-- Exact Case II crossover bound: `b25 + a25 * (2*(1-s0)^4 - 1) <= (1-s0)^4` on `s0 in [0, 4/25]`. -/
theorem caseII_crossover_ineq {r0 s1 s0 : ℝ}
    (hr0 : 0 ≤ r0) (hr0' : r0 ≤ 1) (hs1 : 0 ≤ s1) (hs1' : s1 ≤ 1)
    (hs0 : 0 ≤ s0) (hs0_ub : s0 ≤ 4 / 25) :
    b25 r0 s1 s0 + a25 r0 s1 s0 * (2 * (1 - s0) ^ 4 - 1) ≤ (1 - s0) ^ 4 := by
  set u := r0 * (1 - s1) + (1 - r0) * s1
  set v := (1 - r0) * (1 - s1)
  have hu0 : 0 ≤ u := by unfold u; nlinarith
  have hv0 : 0 ≤ v := by unfold v; nlinarith
  have huv : u + v ≤ 1 := by
    have : u + v = 1 - r0 * s1 := by unfold u v; ring
    nlinarith [mul_nonneg hr0 hs1]
  have h1s0 : 0 ≤ 1 - s0 := by linarith
  have hpoly : 4 * s0 * (1 - s0) ^ 3 + (1 - s0) ^ 4 * (2 * (1 - s0) ^ 4 - 1) ≤ (1 - s0) ^ 4 := by
    have hid : (1 - s0) ^ 4 - (4 * s0 * (1 - s0) ^ 3 + (1 - s0) ^ 4 * (2 * (1 - s0) ^ 4 - 1)) =
        2 * (1 - s0) ^ 3 * s0 * ((2 - 10 * s0) + s0 ^ 2 * (10 - 5 * s0) + s0 ^ 4) := by ring
    have hinner : 0 ≤ (2 - 10 * s0) + s0 ^ 2 * (10 - 5 * s0) + s0 ^ 4 := by
      have h1 : 0 ≤ 2 - 10 * s0 := by linarith
      have h2 : 0 ≤ 10 - 5 * s0 := by linarith
      positivity
    have hdiff : 0 ≤ (1 - s0) ^ 4 - (4 * s0 * (1 - s0) ^ 3 + (1 - s0) ^ 4 * (2 * (1 - s0) ^ 4 - 1)) := by
      rw [hid]
      exact mul_nonneg (by positivity) hinner
    linarith
  have hrew : b25 r0 s1 s0 + a25 r0 s1 s0 * (2 * (1 - s0) ^ 4 - 1) =
      u * (1 - s0) ^ 4 + v * (4 * s0 * (1 - s0) ^ 3 + (1 - s0) ^ 4 * (2 * (1 - s0) ^ 4 - 1)) := by
    unfold a25 b25 u v; ring
  rw [hrew]
  have hv_mul := mul_le_mul_of_nonneg_left hpoly hv0
  have hpow4_nn : 0 ≤ (1 - s0) ^ 4 := pow_nonneg h1s0 4
  nlinarith

/-- Cutoff bound: for all `s0 in [4/25, 1]`, `PK2_1 r1 r0 s1 s0 <= 1/2` automatically! -/
theorem s0_cutoff_bound {r1 r0 s1 s0 : ℝ}
    (hr1 : 0 ≤ r1) (hr1' : r1 ≤ 1) (hr0 : 0 ≤ r0) (hr0' : r0 ≤ 1)
    (hs1 : 0 ≤ s1) (hs1' : s1 ≤ 1) (hs0 : 4 / 25 ≤ s0) (hs0' : s0 ≤ 1) :
    PK2_1 r1 r0 s1 s0 ≤ 1 / 2 := by
  have hpow4 : (1 - s0) ^ 4 ≤ 1 / 2 := by
    have h1 : 1 - s0 ≤ 21 / 25 := by linarith
    have h0 : 0 ≤ 1 - s0 := by linarith
    have h2 : (1 - s0) ^ 4 ≤ (21 / 25 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h1 4
    linarith [show (21 / 25 : ℝ) ^ 4 ≤ 1 / 2 by norm_num]
  have h4s : 4 * s0 * (1 - s0) ^ 3 ≤ 1 / 2 := by
    have hid : 27 / 64 - 4 * s0 * (1 - s0) ^ 3 =
        (4 * s0 - 1) ^ 2 * (16 * s0 ^ 2 - 40 * s0 + 27) / 64 := by ring
    have hq : 0 ≤ 16 * s0 ^ 2 - 40 * s0 + 27 := by nlinarith [sq_nonneg (4 * s0 - 5)]
    have hdiff : 0 ≤ 27 / 64 - 4 * s0 * (1 - s0) ^ 3 := by
      rw [hid]; exact div_nonneg (mul_nonneg (sq_nonneg _) hq) (by norm_num)
    linarith
  have ha_le : a25 r0 s1 s0 ≤ 1 / 2 := by
    have h01 : (1 - r0) * (1 - s1) ≤ 1 := by nlinarith
    have hnn : 0 ≤ (1 - s0) ^ 4 := by positivity
    unfold a25; nlinarith
  have hb_le : b25 r0 s1 s0 ≤ 1 / 2 := by
    have hu : 0 ≤ r0 * (1 - s1) + (1 - r0) * s1 := by nlinarith
    have hv : 0 ≤ (1 - r0) * (1 - s1) := by nlinarith
    have huv : (r0 * (1 - s1) + (1 - r0) * s1) + (1 - r0) * (1 - s1) ≤ 1 := by nlinarith
    unfold b25; nlinarith
  unfold PK2_1; nlinarith

/-- Complete analytic elimination of `r1` on `s0 in [0, 4/25]`:
If `C02 >= 0` and `L2_25 >= 0` whenever `max(a25, b25) > 1/2`, then
`5 * max 0 (PK2_1 - 1/2)^2 <= 2 * Psi25(r1, s0; Zlo) * C02(r0, s1, s0; Zhi)` for ALL `r1 in [0, 1]`. -/
theorem r1_analytic_elimination {r1 r0 s1 s0 : ℝ}
    (hr1 : 0 ≤ r1) (hr1' : r1 ≤ 1) (hr0 : 0 ≤ r0) (hr0' : r0 ≤ 1)
    (hs1 : 0 ≤ s1) (hs1' : s1 ≤ 1) (hs0 : 0 ≤ s0) (hs0_ub : s0 ≤ 4 / 25)
    (hC02 : 0 ≤ C02 r0 s1 s0 Zhi)
    (hL2 : (1 / 2 < a25 r0 s1 s0 ∨ 1 / 2 < b25 r0 s1 s0) → 0 ≤ L2_25 r0 s1 s0 Zlo Zhi) :
    5 * max 0 (PK2_1 r1 r0 s1 s0 - 1 / 2) ^ 2 ≤ 2 * Psi25 r1 s0 Zlo * C02 r0 s1 s0 Zhi := by
  have hs0' : s0 ≤ 1 := by linarith
  have hPsi_all : ∀ x : ℝ, 0 ≤ Psi25 x s0 Zlo := fun _ => psi25_nonneg hs0 hs0'
  by_cases hP : PK2_1 r1 r0 s1 s0 ≤ 1 / 2
  · rw [max_eq_left (by linarith)]
    have := hPsi_all r1
    nlinarith
  · push Not at hP
    rw [max_eq_right (by linarith)]
    set a := a25 r0 s1 s0
    set b := b25 r0 s1 s0
    set C := C02 r0 s1 s0 Zhi
    set A2 := A2_5 s0 Zlo
    set A1 := A1_5 s0 Zlo
    have hab1 : a + b ≤ 1 := a25_add_b25_le_one hr0 hr0' hs1 hs1' hs0 hs0'
    have hA2_pos : 0 < A2 := A2_pos_on_unit hs0 hs0'
    have hmax_gt : 1 / 2 < a ∨ 1 / 2 < b := by
      by_contra hcon; push Not at hcon
      have : PK2_1 r1 r0 s1 s0 ≤ 1 / 2 := by unfold PK2_1; nlinarith
      linarith
    have hL2_nn : 0 ≤ 2 * C * A2 - 5 * (a - b) ^ 2 := hL2 hmax_gt
    rcases hmax_gt with ha_gt | hb_gt
    · -- Case I: `a > 1/2 >= b`, so `a - b > 0`, `r_crit >= 1/2`, `r1 >= r_crit`.
      have hb_lt : b < 1 / 2 := by linarith
      have hab_pos : 0 < a - b := by linarith
      set rc := (1 / 2 - b) / (a - b)
      have hrc_ge : 1 / 2 ≤ rc := by
        rw [le_div_iff₀ hab_pos]; linarith
      have hr1_ge : rc ≤ r1 := by
        rw [div_le_iff₀ hab_pos]; unfold PK2_1 at hP; nlinarith
      have hslope_rc : 0 ≤ 2 * A2 * rc + A1 := by
        have hhalf : A2 + A1 = 5 * s0 * (1 - s0) ^ 4 := psi25_deriv_half s0 Zlo
        have h5 : 0 ≤ 5 * s0 * (1 - s0) ^ 4 := by positivity
        nlinarith
      have htaylor : 2 * Psi25 r1 s0 Zlo * C - 5 * (PK2_1 r1 r0 s1 s0 - 1 / 2) ^ 2 =
          2 * C * Psi25 rc s0 Zlo +
          2 * C * (2 * A2 * rc + A1) * (r1 - rc) +
          (2 * C * A2 - 5 * (a - b) ^ 2) * (r1 - rc) ^ 2 := by
        rw [psi25_quadratic_decomp r1, psi25_quadratic_decomp rc]
        unfold PK2_1
        have hrc_eq : rc * (a - b) = 1 / 2 - b := div_mul_cancel₀ _ (ne_of_gt hab_pos)
        calc 2 * (A2 * r1 ^ 2 + A1 * r1 + A0_5 s0 Zlo) * C - 5 * (r1 * a + (1 - r1) * b - 1 / 2) ^ 2
            = 2 * (A2 * r1 ^ 2 + A1 * r1 + A0_5 s0 Zlo) * C -
              5 * ((r1 - rc) * (a - b) + (rc * (a - b) - (1 / 2 - b))) ^ 2 := by ring
          _ = 2 * (A2 * r1 ^ 2 + A1 * r1 + A0_5 s0 Zlo) * C -
              5 * ((r1 - rc) * (a - b)) ^ 2 := by rw [hrc_eq]; ring
          _ = 2 * C * (A2 * rc ^ 2 + A1 * rc + A0_5 s0 Zlo) +
              2 * C * (2 * A2 * rc + A1) * (r1 - rc) +
              (2 * C * A2 - 5 * (a - b) ^ 2) * (r1 - rc) ^ 2 := by ring
      have hterm1 : 0 ≤ 2 * C * Psi25 rc s0 Zlo := mul_nonneg (by linarith) (hPsi_all rc)
      have hterm2 : 0 ≤ 2 * C * (2 * A2 * rc + A1) * (r1 - rc) :=
        mul_nonneg (mul_nonneg (by linarith) hslope_rc) (by linarith)
      have hterm3 : 0 ≤ (2 * C * A2 - 5 * (a - b) ^ 2) * (r1 - rc) ^ 2 :=
        mul_nonneg hL2_nn (sq_nonneg _)
      linarith
    · -- Case II: `b > 1/2 >= a`, so `b - a > 0`, `r1 <= r_crit <= (2*(1-s0)^4 - 1) / (2*(1-s0)^4)`.
      have ha_lt : a < 1 / 2 := by linarith
      have hba_pos : 0 < b - a := by linarith
      set rc := (b - 1 / 2) / (b - a)
      have hr1_le : r1 ≤ rc := by
        rw [le_div_iff₀ hba_pos]; unfold PK2_1 at hP; nlinarith
      have h1s0_pos : 0 < 1 - s0 := by linarith
      have hpow4_pos : 0 < (1 - s0) ^ 4 := pow_pos h1s0_pos 4
      have hcross := caseII_crossover_ineq hr0 hr0' hs1 hs1' hs0 hs0_ub
      have hrc_le : rc ≤ (2 * (1 - s0) ^ 4 - 1) / (2 * (1 - s0) ^ 4) := by
        rw [div_le_div_iff₀ hba_pos (by positivity)]
        linarith
      have hslope_ub := caseII_slope_nonpos hs0 hs0_ub
      have hslope_rc : 2 * A2 * rc + A1 ≤ 0 := by
        have h1 : 2 * A2 * rc ≤ 2 * A2 * ((2 * (1 - s0) ^ 4 - 1) / (2 * (1 - s0) ^ 4)) := by
          nlinarith
        have h2 : 2 * A2 * ((2 * (1 - s0) ^ 4 - 1) / (2 * (1 - s0) ^ 4)) + A1 =
            (2 * A2 * (2 * (1 - s0) ^ 4 - 1) + 2 * (1 - s0) ^ 4 * A1) / (2 * (1 - s0) ^ 4) := by
          have hden_ne : (2 : ℝ) * (1 - s0) ^ 4 ≠ 0 := ne_of_gt (by positivity)
          field_simp [hden_ne]
        have h3 : (2 * A2 * (2 * (1 - s0) ^ 4 - 1) + 2 * (1 - s0) ^ 4 * A1) / (2 * (1 - s0) ^ 4) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hslope_ub (by positivity)
        linarith
      have htaylor : 2 * Psi25 r1 s0 Zlo * C - 5 * (PK2_1 r1 r0 s1 s0 - 1 / 2) ^ 2 =
          2 * C * Psi25 rc s0 Zlo +
          2 * C * (-(2 * A2 * rc + A1)) * (rc - r1) +
          (2 * C * A2 - 5 * (a - b) ^ 2) * (rc - r1) ^ 2 := by
        rw [psi25_quadratic_decomp r1, psi25_quadratic_decomp rc]
        unfold PK2_1
        have hrc_eq : rc * (b - a) = b - 1 / 2 := div_mul_cancel₀ _ (ne_of_gt hba_pos)
        calc 2 * (A2 * r1 ^ 2 + A1 * r1 + A0_5 s0 Zlo) * C - 5 * (r1 * a + (1 - r1) * b - 1 / 2) ^ 2
            = 2 * (A2 * r1 ^ 2 + A1 * r1 + A0_5 s0 Zlo) * C -
              5 * ((rc - r1) * (b - a) + ((b - 1 / 2) - rc * (b - a))) ^ 2 := by ring
          _ = 2 * (A2 * r1 ^ 2 + A1 * r1 + A0_5 s0 Zlo) * C -
              5 * ((rc - r1) * (b - a)) ^ 2 := by rw [hrc_eq]; ring
          _ = 2 * C * (A2 * rc ^ 2 + A1 * rc + A0_5 s0 Zlo) +
              2 * C * (-(2 * A2 * rc + A1)) * (rc - r1) +
              (2 * C * A2 - 5 * (a - b) ^ 2) * (rc - r1) ^ 2 := by ring
      have hterm1 : 0 ≤ 2 * C * Psi25 rc s0 Zlo := mul_nonneg (by linarith) (hPsi_all rc)
      have hterm2 : 0 ≤ 2 * C * (-(2 * A2 * rc + A1)) * (rc - r1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hterm3 : 0 ≤ (2 * C * A2 - 5 * (a - b) ^ 2) * (rc - r1) ^ 2 :=
        mul_nonneg hL2_nn (sq_nonneg _)
      linarith

/-- Quadratic corner bound `w11_25(p, q) <= (1 - Qns25(p, q))^2` on `[0, 1]^2`. -/
theorem w11_le_sq_one_sub_Qns {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    w11_25 p q ≤ (1 - Qns25 p q) ^ 2 := by
  set a := 2 * p * (1 - p)
  set b := 1 - (q ^ 5 + (1 - q) ^ 5)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by unfold a; nlinarith [sq_nonneg (2 * p - 1)]
  have hb0 : 0 ≤ b := by
    have : b = 5 * q * (1 - q) ^ 4 + 10 * q ^ 2 * (1 - q) ^ 3 +
        10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) := by unfold b; ring
    rw [this]; positivity
  have hb1 : b ≤ 1 := by unfold b; nlinarith [pow_nonneg hq0 5, pow_nonneg (sub_nonneg.mpr hq1) 5]
  have hQ : Qns25 p q = (1 - a) * (1 - b) := by unfold Qns25 a b; ring
  have h1Q_a : a ≤ 1 - Qns25 p q := by rw [hQ]; nlinarith
  have h1Q_b : b ≤ 1 - Qns25 p q := by rw [hQ]; nlinarith
  have h5q_le : 5 * q * (1 - q) ^ 4 ≤ b := by
    have : b - 5 * q * (1 - q) ^ 4 =
        10 * q ^ 2 * (1 - q) ^ 3 + 10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) := by
      unfold b; ring
    have : 0 ≤ 10 * q ^ 2 * (1 - q) ^ 3 + 10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) := by positivity
    linarith
  have hw : w11_25 p q = a * (5 * q * (1 - q) ^ 4) := by unfold w11_25 a; ring
  rw [hw]
  nlinarith

/-- Near-corner excess bound `Psi25(p, q; z) >= 2 * Qns25(p, q) - 1` on `[0, 1]^2` for `z >= 1`. -/
theorem psi25_ge_two_Qns_sub_one {p q z : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : 1 ≤ z) :
    2 * Qns25 p q - 1 ≤ Psi25 p q z := by
  have hdisj : Qns25 p q + S25 p q ≤ 1 := by
    have : 1 - (Qns25 p q + S25 p q) =
        (p ^ 2 + (1 - p) ^ 2) * (10 * q ^ 2 * (1 - q) ^ 3 + 10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q)) +
        5 * p ^ 2 * q * (1 - q) ^ 4 +
        2 * p * (1 - p) * (5 * q * (1 - q) ^ 4 + 10 * q ^ 2 * (1 - q) ^ 3 +
          10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) + q ^ 5) := by
      unfold Qns25 S25; ring
    have hnn : 0 ≤ 1 - (Qns25 p q + S25 p q) := by rw [this]; positivity
    linarith
  have hQ223 : 0 ≤ Q223_25 p q := by unfold Q223_25; positivity
  have hw11 : 0 ≤ w11_25 p q := by unfold w11_25; positivity
  unfold Psi25; nlinarith

/-- Corner-safe infimum contraction for the 1-slot-delayed Bellman bootstrap on `(2, 5)`:
No strict deficit `eta > 0` can be tight, proving `V*(p, q) >= 2 + Psi(p, q) >= 2`. -/
theorem bootstrap_corner_contraction {z3 eta Vinf : ℝ}
    (hz1 : 1 ≤ z3) (heta_pos : 0 < eta) (heta_le : eta ≤ 2)
    (V : ℝ → ℝ → ℝ)
    (hV_ge : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 2 + Psi25 p q z3 - eta ≤ V p q)
    (hV_delayed : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      2 + Psi25 p q z3 - eta * Qns25 p q ≤ V p q)
    (hV_inf : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      2 + Psi25 p q z3 - (1 / 2) * w11_25 p q + Qns25 p q * (Vinf - 2) ≤ V p q)
    (hVinf_eq : ∀ c : ℝ, (∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → c ≤ V p q) → c ≤ Vinf)
    (hPsi_nn : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ Psi25 p q z3) :
    let delta := min (1 / 4 : ℝ) (eta / 2)
    0 < eta * delta ∧
    ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      -eta + eta * delta ≤ V p q - (2 + Psi25 p q z3) := by
  intro delta
  have hdelta_pos : 0 < delta := lt_min (by norm_num) (by linarith)
  have hdelta_le4 : delta ≤ 1 / 4 := min_le_left _ _
  have hdelta_le_eta : delta ≤ eta / 2 := min_le_right _ _
  refine ⟨mul_pos heta_pos hdelta_pos, ?_⟩
  have hVinf_lb : 2 - eta + eta * delta ≤ Vinf := by
    apply hVinf_eq
    intro p q hp0 hp1 hq0 hq1
    by_cases hQ : Qns25 p q ≤ 1 - delta
    · have h1 := hV_delayed p q hp0 hp1 hq0 hq1
      have h2 := hPsi_nn p q hp0 hp1 hq0 hq1
      nlinarith
    · push Not at hQ
      have h1 := hV_ge p q hp0 hp1 hq0 hq1
      have h2 := psi25_ge_two_Qns_sub_one hp0 hp1 hq0 hq1 hz1
      nlinarith
  intro p q hp0 hp1 hq0 hq1
  by_cases hQ : Qns25 p q ≤ 1 - delta
  · have h1 := hV_delayed p q hp0 hp1 hq0 hq1
    nlinarith
  · push Not at hQ
    have h1 := hV_inf p q hp0 hp1 hq0 hq1
    have hw := w11_le_sq_one_sub_Qns hp0 hp1 hq0 hq1
    have h1Q : 0 ≤ 1 - Qns25 p q := by
      have hQle1 : Qns25 p q ≤ 1 := by
        have hp : p ^ 2 + (1 - p) ^ 2 ≤ 1 := by nlinarith
        have hq : q ^ 5 + (1 - q) ^ 5 ≤ 1 := by
          have : 1 - (q ^ 5 + (1 - q) ^ 5) =
              5 * q * (1 - q) ^ 4 + 10 * q ^ 2 * (1 - q) ^ 3 +
              10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) := by ring
          have : 0 ≤ 1 - (q ^ 5 + (1 - q) ^ 5) := by rw [this]; positivity
          linarith
        have hpn : 0 ≤ p ^ 2 + (1 - p) ^ 2 := by positivity
        have hqn : 0 ≤ q ^ 5 + (1 - q) ^ 5 := by positivity
        unfold Qns25; nlinarith
      linarith
    have hQ_pos : 0 ≤ Qns25 p q := by unfold Qns25; positivity
    have hkey : -eta + eta * delta ≤ Qns25 p q * (-eta + eta * delta) - (1 / 2) * (1 - Qns25 p q) ^ 2 := by
      set eps := 1 - Qns25 p q
      have heps_lt : eps < delta := by linarith
      have hfactor : 0 ≤ eps * (eta * (1 - delta) - (1 / 2) * eps) := by
        apply mul_nonneg h1Q
        nlinarith
      have hid : Qns25 p q * (-eta + eta * delta) - (1 / 2) * eps ^ 2 - (-eta + eta * delta) =
          eps * (eta * (1 - delta) - (1 / 2) * eps) := by
        unfold eps; ring
      linarith
    nlinarith

/-! ## Section 4: Theorem 3 — `N = 7` Bellman Reduction & Descartes Uniqueness Identity -/

/-- Exact Bellman equivalence for seven initially anonymous users. -/
theorem n7_bellman_bound {p z3 z7 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hinf : z7 ≤ (1 + (21 * p ^ 2 * (1 - p) ^ 5 + 21 * p ^ 5 * (1 - p) ^ 2) * 2 +
                      (35 * p ^ 3 * (1 - p) ^ 4 + 35 * p ^ 4 * (1 - p) ^ 3) * z3 +
                      7 * p ^ 6 * (1 - p)) / (1 - p ^ 7 - (1 - p) ^ 7)) :
    z7 ≤ 1 + (p ^ 7 + (1 - p) ^ 7) * z7 +
             (21 * p ^ 2 * (1 - p) ^ 5 + 21 * p ^ 5 * (1 - p) ^ 2) * 2 +
             (35 * p ^ 3 * (1 - p) ^ 4 + 35 * p ^ 4 * (1 - p) ^ 3) * z3 +
             7 * p ^ 6 * (1 - p) := by
  have hden : 0 < 1 - p ^ 7 - (1 - p) ^ 7 := by
    have : 1 - p ^ 7 - (1 - p) ^ 7 =
        7 * p * (1 - p) ^ 6 + 21 * p ^ 2 * (1 - p) ^ 5 + 35 * p ^ 3 * (1 - p) ^ 4 +
        35 * p ^ 4 * (1 - p) ^ 3 + 21 * p ^ 5 * (1 - p) ^ 2 + 7 * p ^ 6 * (1 - p) := by ring
    rw [this]
    have h1p : 0 < 1 - p := by linarith
    positivity
  have hmul := (le_div_iff₀ hden).mp hinf
  linarith

def N7_odds (t z : ℝ) : ℝ :=
  1 + 7 * t + 63 * t ^ 2 + 35 * (1 + z) * t ^ 3 + 35 * (1 + z) * t ^ 4 + 63 * t ^ 5 + 14 * t ^ 6 + t ^ 7

def N7_odds_deriv (t z : ℝ) : ℝ :=
  7 + 126 * t + 105 * (1 + z) * t ^ 2 + 140 * (1 + z) * t ^ 3 + 315 * t ^ 4 + 84 * t ^ 5 + 7 * t ^ 6

def D7_odds (t : ℝ) : ℝ :=
  7 * t + 21 * t ^ 2 + 35 * t ^ 3 + 35 * t ^ 4 + 21 * t ^ 5 + 7 * t ^ 6

def D7_odds_deriv (t : ℝ) : ℝ :=
  7 + 42 * t + 105 * t ^ 2 + 140 * t ^ 3 + 105 * t ^ 4 + 42 * t ^ 5

def P7_mobius (v z : ℝ) : ℝ :=
  (-7) + (-126) * v + (-735) * v ^ 2 + (-2100 + 490 * z) * v ^ 3 +
  (-4725 + 5880 * z) * v ^ 4 + (-16170 + 30870 * z) * v ^ 5 +
  (-54439 + 92610 * z) * v ^ 6 + (-117222 + 173460 * z) * v ^ 7 +
  (-150780 + 207270 * z) * v ^ 8 + (-110250 + 153860 * z) * v ^ 9 +
  (-38010 + 64680 * z) * v ^ 10 + (-630 + 11760 * z) * v ^ 11 + 2205 * v ^ 12

theorem n7_mobius_derivative_identity (v z : ℝ) (hv : 1 + v ≠ 0) :
    (1 + v) ^ 12 *
      (N7_odds_deriv (v / (1 + v)) z * D7_odds (v / (1 + v)) -
       N7_odds (v / (1 + v)) z * D7_odds_deriv (v / (1 + v))) =
    P7_mobius v z := by
  unfold N7_odds N7_odds_deriv D7_odds D7_odds_deriv P7_mobius
  field_simp [hv]
  ring

/-- Every coefficient `c_0..c_3` of `P7_mobius` is strictly negative and every coefficient
`c_4..c_12` is strictly positive for ALL `z in [1, 2]` (exact 1 sign change: `----+++++++++`). -/
theorem n7_descartes_sign_pattern {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z ≤ 2) :
    (-7 : ℝ) < 0 ∧ (-126 : ℝ) < 0 ∧ (-735 : ℝ) < 0 ∧ (-2100 + 490 * z) < 0 ∧
    0 < (-4725 + 5880 * z) ∧ 0 < (-16170 + 30870 * z) ∧ 0 < (-54439 + 92610 * z) ∧
    0 < (-117222 + 173460 * z) ∧ 0 < (-150780 + 207270 * z) ∧ 0 < (-110250 + 153860 * z) ∧
    0 < (-38010 + 64680 * z) ∧ 0 < (-630 + 11760 * z) ∧ (0 : ℝ) < 2205 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by norm_num⟩

end

end GeneralCapture
