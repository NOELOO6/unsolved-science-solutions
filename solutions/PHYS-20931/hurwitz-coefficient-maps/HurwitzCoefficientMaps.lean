import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Disproof and Complete Classification for Blondel–Megretski Problem 1.1 (PHYS-20931)

This file formally resolves **Problem 1.1, Problem 3 (Conjecture)** posed by
Guillermo Fernández-Anaya and Juan Carlos Martínez-García in
*Unsolved Problems in Mathematical Systems and Control Theory*
(V. D. Blondel & A. Megretski, eds., Princeton University Press, 2004;
reviewed in *IEEE Trans. Automat. Control* 50(4), 2005, `doi:10.1109/tac.2005.846593`).

## Main Results Formalized (Zero `sorry`, Standard Axioms Only)

1. **Real Factorization & Universal Top/Bottom Hurwitz Minor Obstruction**
   (`hurwitz_pos_invariants`, `hurwitz_coeff_pos`, `hurwitz_top_minor_pos`,
   `hurwitz_bottom_minor_pos`):
   Every strictly Hurwitz-stable real polynomial `p(s) = ∑_{k=0}^n a_k s^k` with `a_n > 0`
   has strictly positive coefficients `a_k > 0` (`0 ≤ k ≤ n`) and, whenever `n ≥ 3`,
   strictly satisfies both `a_{n-1} a_{n-2} > a_n a_{n-3}` and `a_1 a_2 > a_0 a_3`.

2. **Exact Routh–Hurwitz Characterizations for Degrees `n = 1, 2, 3, 4`**
   (`isHurwitzPos_iff_deg1`, `isHurwitzPos_iff_deg2`, `isHurwitzPos_iff_deg3`,
   `isHurwitzPos_iff_deg4`).

3. **Concrete Counterexamples & Disproof of Problem 1.1, Problem 3 (Conjecture)**
   (`counterexample_quad_q`, `counterexample_linear_q`,
   `disproof_blondel_megretski_problem_1_1_conjecture_3`):
   - `p(s) = s^3 + 2 s^2 + 10 s + 19` is strictly Hurwitz stable (`2·10 = 20 > 19`),
     `q(x) = x^2 + x` has strictly positive coefficients on `x, x^2` with `q(0) = 0`,
     yet `T_q(p)(s) = 2 s^3 + 6 s^2 + 110 s + 380` fails Hurwitz stability
     (`6·110 = 660 < 760 = 2·380`) and has an open right-half-plane root (`Re(z) > 0`).
   - `p₂(s) = 10 s^3 + 20 s^2 + 20 s + 39` with degree-1 `q₂(x) = x + 2` likewise fails.

4. **Complete Classification of Hurwitz-Preserving Non-Negative Polynomials**
   (`lagrange_nonmonomial_strict`, `hurwitz_preserving_implies_monomial_all_deg`,
   `hurwitz_preserving_iff_deg1`, `deg2`, `deg3`, `deg4`):
   - For **every** degree `n ≥ 3` and every `q ∈ ℝ_{≥0}[x]`, if `T_q` preserves Hurwitz stability
     on all degree-`n` Hurwitz polynomials, then `q` MUST be a non-constant positive monomial
     `q(x) = c x^m` (`c > 0, m ≥ 1`).
   - Exact necessary-and-sufficient iff characterizations are proved directly for `n = 1, 2, 3, 4`.

5. **Discrete-Time Schur Stability Fails Even for Monomials**
   (`schur_monomial_fails_all_powers`):
   `p(z) = 3 z^2 + 4 z + 2` is strictly Schur stable (`|z|^2 = 2/3 < 1`), yet for every
   `m ≥ 2` and `c > 0`, `T_{c x^m}(p)` has an explicit real root `r < -1`.

6. **Problem 1.1 (Problems 1 & 2): `SPR_0` Rational Composition Stability & Degree Divisibility**
   (`spr0_composition_preserves_hurwitz`, `spr0_example_shift`, `composition_degree_divides`):
   Composing any Hurwitz polynomial `p` of degree `n ≥ 1` with any strictly positive real
   rational function `H(s) = P(s)/Q(s)` of relative degree `0` (`deg P = deg Q = k ≥ 1`)
   yields a strictly Hurwitz numerator polynomial of exact degree `n · k`.
-/

namespace HurwitzCoefficientMaps

open Polynomial Finset Filter Topology
open scoped BigOperators

/-! ## Section 1: Core Definitions and Basic Lemmas -/

private lemma algebraMap_real_complex (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma aeval_ofReal_eq (p : Polynomial ℝ) (r : ℝ) :
    Polynomial.aeval (r : ℂ) p = ((p.eval r : ℝ) : ℂ) := by
  simpa [algebraMap_real_complex] using Polynomial.aeval_algebraMap_apply ℂ r p

/-- A real polynomial `p` is strictly Hurwitz stable if `p ≠ 0` and every complex root of `p`
    lies in the open left half-plane `Re(z) < 0`. -/
def IsHurwitz (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0

/-- Strictly Hurwitz stable with positive leading coefficient (standard convention `a_n > 0`). -/
def IsHurwitzPos (p : Polynomial ℝ) : Prop :=
  IsHurwitz p ∧ 0 < p.leadingCoeff

/-- A real polynomial `p` is strictly Schur stable if `p ≠ 0` and every complex root lies in the
    open unit disk `‖z‖ < 1`. -/
def IsSchur (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ < 1

/-- Strictly Schur stable with positive leading coefficient. -/
def IsSchurPos (p : Polynomial ℝ) : Prop :=
  IsSchur p ∧ 0 < p.leadingCoeff

/-- A real polynomial `q` has non-negative coefficients. -/
def HasNonnegCoeffs (q : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, 0 ≤ q.coeff k

/-- Coefficient-wise polynomial mapping `T_q(p)(s) = ∑_{k=0}^n q(a_k) s^k` from Problem 1.1,
    Problem 3 (Conjecture) of Fernández-Anaya & Martínez-García (Blondel & Megretski, 2004). -/
noncomputable def coeffMap (q p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (q.eval (p.coeff k)) * X ^ k

lemma coeffMap_coeff (q p : Polynomial ℝ) (k : ℕ) :
    (coeffMap q p).coeff k = if k ≤ p.natDegree then q.eval (p.coeff k) else 0 := by
  unfold coeffMap
  rw [coeff_finset_sum]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp [Finset.mem_range, Nat.lt_succ_iff]

lemma eval_pos_of_hasNonnegCoeffs {q : Polynomial ℝ} (hq : HasNonnegCoeffs q) (hq0 : q ≠ 0)
    {x : ℝ} (hx : 0 < x) : 0 < q.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  have hmem : q.natDegree ∈ Finset.range (q.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hlead_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hlead_pos : 0 < q.coeff q.natDegree :=
    lt_of_le_of_ne (hq q.natDegree) (Ne.symm hlead_ne)
  have hterm_pos : 0 < q.coeff q.natDegree * x ^ q.natDegree :=
    mul_pos hlead_pos (pow_pos hx _)
  have hle : q.coeff q.natDegree * x ^ q.natDegree ≤
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * x ^ i := by
    refine Finset.single_le_sum (fun i _ => mul_nonneg (hq i) (pow_nonneg hx.le i)) hmem
  linarith

lemma eval_nonneg_of_hasNonnegCoeffs {q : Polynomial ℝ} (hq : HasNonnegCoeffs q)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ q.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (pow_nonneg hx i)

lemma coeffMap_natDegree_eq {q p : Polynomial ℝ} (hq : HasNonnegCoeffs q) (hq0 : q ≠ 0)
    (hp : 0 < p.leadingCoeff) : (coeffMap q p).natDegree = p.natDegree := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeffMap_coeff]; simp only [not_le.mpr hk, ↓reduceIte]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeffMap_coeff]; simp only [le_rfl, ↓reduceIte]
    exact (eval_pos_of_hasNonnegCoeffs hq hq0 hp).ne'

lemma coeffMap_leadingCoeff_eq {q p : Polynomial ℝ} (hq : HasNonnegCoeffs q) (hq0 : q ≠ 0)
    (hp : 0 < p.leadingCoeff) : (coeffMap q p).leadingCoeff = q.eval p.leadingCoeff := by
  rw [Polynomial.leadingCoeff, coeffMap_natDegree_eq hq hq0 hp, coeffMap_coeff]
  simp only [le_rfl, ↓reduceIte]
  rfl

lemma isHurwitzPos_C {c : ℝ} (hc : 0 < c) : IsHurwitzPos (C c) := by
  refine ⟨⟨C_ne_zero.mpr hc.ne', fun z hz => ?_⟩, ?_⟩
  · simp [hc.ne'] at hz
  · simpa using hc

lemma isHurwitzPos_mul {p q : Polynomial ℝ} (hp : IsHurwitzPos p) (hq : IsHurwitzPos q) :
    IsHurwitzPos (p * q) := by
  refine ⟨⟨mul_ne_zero hp.1.1 hq.1.1, fun z hz => ?_⟩, ?_⟩
  · rw [map_mul, mul_eq_zero] at hz
    rcases hz with h | h
    · exact hp.1.2 z h
    · exact hq.1.2 z h
  · rw [leadingCoeff_mul]
    exact mul_pos hp.2 hq.2

lemma isHurwitzPos_pow {p : Polynomial ℝ} (hp : IsHurwitzPos p) (k : ℕ) :
    IsHurwitzPos (p ^ k) := by
  induction k with
  | zero => simpa using isHurwitzPos_C zero_lt_one
  | succ k ih => rw [pow_succ]; exact isHurwitzPos_mul ih hp

lemma isHurwitzPos_X_add_C {α : ℝ} (hα : 0 < α) : IsHurwitzPos (X + C α) := by
  have hmon : (X + C α).Monic := monic_X_add_C α
  refine ⟨⟨hmon.ne_zero, fun z hz => ?_⟩, ?_⟩
  · simp only [map_add, aeval_X, aeval_C, algebraMap_real_complex] at hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  · rw [hmon.leadingCoeff]; exact zero_lt_one

lemma isHurwitzPos_quad {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IsHurwitzPos (X ^ 2 + C u * X + C v) := by
  have hmon : (X ^ 2 + C u * X + C v).Monic := by
    have hdeg1 : (C u * X + C v).degree < (X ^ 2 : Polynomial ℝ).degree := by
      have h1 : (C u * X + C v).degree ≤ 1 := by
        refine le_trans (degree_add_le _ _) (max_le ?_ ?_)
        · exact le_trans (degree_C_mul_X_le u) le_rfl
        · exact le_trans degree_C_le (by decide)
      have h2 : (X ^ 2 : Polynomial ℝ).degree = 2 := degree_X_pow 2
      rw [h2]
      exact lt_of_le_of_lt h1 (by decide)
    rw [add_assoc]
    exact (monic_X_pow 2).add_of_left hdeg1
  refine ⟨⟨hmon.ne_zero, fun z hz => ?_⟩, ?_⟩
  · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_real_complex] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hre him
    by_contra hge
    push Not at hge
    by_cases hy : z.im = 0
    · rw [hy] at hre; nlinarith
    · have him' : z.im * (2 * z.re + u) = 0 := by linarith
      have h0 : 2 * z.re + u = 0 := (mul_eq_zero.mp him').resolve_left hy
      linarith
  · rw [hmon.leadingCoeff]; exact zero_lt_one

/-! ## Section 2: Real Factorization and Universal Hurwitz Top/Bottom Minor Obstruction -/

/-- If `z ∈ ℂ` with `z.im ≠ 0` is a root of `p : ℝ[X]`, then the monic real quadratic
    `Q = X^2 - 2 Re(z) X + |z|^2` divides `p` in `ℝ[X]`. -/
lemma quad_dvd_of_aeval_zero {p : Polynomial ℝ} {z : ℂ}
    (hz : Polynomial.aeval z p = 0) (him : z.im ≠ 0) :
    (X ^ 2 + C (-2 * z.re) * X + C (Complex.normSq z)) ∣ p := by
  set Q : Polynomial ℝ := X ^ 2 + C (-2 * z.re) * X + C (Complex.normSq z)
  have hQ_monic : Q.Monic := by
    have hdeg1 : (C (-2 * z.re) * X + C (Complex.normSq z)).degree < (X ^ 2 : Polynomial ℝ).degree := by
      have h1 : (C (-2 * z.re) * X + C (Complex.normSq z)).degree ≤ 1 :=
        le_trans (degree_add_le _ _) (max_le (degree_C_mul_X_le _) (le_trans degree_C_le (by decide)))
      rw [degree_X_pow 2]; exact lt_of_le_of_lt h1 (by decide)
    dsimp only [Q]; rw [add_assoc]; exact (monic_X_pow 2).add_of_left hdeg1
  have hQ_deg : Q.degree = 2 := by
    have hdeg1 : (C (-2 * z.re) * X + C (Complex.normSq z)).degree < (X ^ 2 : Polynomial ℝ).degree := by
      have h1 : (C (-2 * z.re) * X + C (Complex.normSq z)).degree ≤ 1 :=
        le_trans (degree_add_le _ _) (max_le (degree_C_mul_X_le _) (le_trans degree_C_le (by decide)))
      rw [degree_X_pow 2]; exact lt_of_le_of_lt h1 (by decide)
    dsimp only [Q]; rw [add_assoc, degree_add_eq_left_of_degree_lt hdeg1, degree_X_pow]; rfl
  have hQz : Polynomial.aeval z Q = 0 := by
    dsimp only [Q]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_real_complex]
    apply Complex.ext
    · simp [sq, Complex.normSq_apply]; ring
    · simp [sq]; ring
  set r : Polynomial ℝ := p %ₘ Q
  have hdiv := Polynomial.modByMonic_add_div p Q
  have hr_deg : r.degree < 2 := by
    rw [← hQ_deg]; exact Polynomial.degree_modByMonic_lt p hQ_monic
  have hr_form : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · have hlt : r.degree < ((k + 2 : ℕ) : WithBot ℕ) :=
        lt_of_lt_of_le hr_deg (by exact_mod_cast (show 2 ≤ k + 2 by omega))
      have hzero : r.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hlt
      simp [hzero]
  have hrz : Polynomial.aeval z r = 0 := by
    have h := congrArg (Polynomial.aeval z) hdiv
    rw [map_add, map_mul, hQz, zero_mul, add_zero, hz] at h
    exact h
  rw [hr_form] at hrz
  simp only [map_add, map_mul, aeval_X, aeval_C, algebraMap_real_complex] at hrz
  have hr1 : r.coeff 1 = 0 := by
    have hi := congrArg Complex.im hrz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, zero_add, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_right him
  have hr0 : r.coeff 0 = 0 := by
    have hr := congrArg Complex.re hrz
    simp only [hr1, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero, add_zero] at hr
    exact hr
  have hr_zero : r = 0 := by rw [hr_form, hr0, hr1]; simp
  refine ⟨p /ₘ Q, ?_⟩
  have h := hdiv
  change r + Q * (p /ₘ Q) = p at h
  rw [hr_zero, zero_add] at h
  exact h.symm

/-- Inductive invariant carried through the real irreducible factorization of any `IsHurwitzPos p`:
    (1) all coefficients `0 ≤ k ≤ n` are strictly positive;
    (2) for `n ≥ 2`, `a_{n-1} a_{n-2} ≥ a_n a_{n-3}` (with `a_{-1} = 0`);
    (3) for `n ≥ 3`, strictly `a_{n-1} a_{n-2} > a_n a_{n-3}`. -/
private def HurwitzInv (p : Polynomial ℝ) : Prop :=
  (∀ k ≤ p.natDegree, 0 < p.coeff k) ∧
  (2 ≤ p.natDegree →
    p.coeff p.natDegree * (if 3 ≤ p.natDegree then p.coeff (p.natDegree - 3) else 0) ≤
    p.coeff (p.natDegree - 1) * p.coeff (p.natDegree - 2)) ∧
  (3 ≤ p.natDegree →
    p.coeff p.natDegree * p.coeff (p.natDegree - 3) <
    p.coeff (p.natDegree - 1) * p.coeff (p.natDegree - 2))

private lemma coeff_mul_X_add_C (p : Polynomial ℝ) (α : ℝ) (k : ℕ) :
    ((X + C α) * p).coeff k = (if k = 0 then 0 else p.coeff (k - 1)) + α * p.coeff k := by
  rw [add_mul, coeff_add, coeff_X_mul_zero_or_pred, coeff_C_mul]
  where
    coeff_X_mul_zero_or_pred (p : Polynomial ℝ) (k : ℕ) :
        (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
      cases k with
      | zero => simp
      | succ k => simp

private lemma coeff_mul_quad (p : Polynomial ℝ) (u v : ℝ) (k : ℕ) :
    ((X ^ 2 + C u * X + C v) * p).coeff k =
      (if k < 2 then 0 else p.coeff (k - 2)) +
      u * (if k = 0 then 0 else p.coeff (k - 1)) +
      v * p.coeff k := by
  have h1 : (X ^ 2 + C u * X + C v) * p = X ^ 2 * p + C u * (X * p) + C v * p := by ring
  rw [h1, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul]
  congr 1; congr 1
  · rw [coeff_X_pow_mul']
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte, show ¬(2 ≤ k) by omega]
    · simp only [hk, ↓reduceIte, show 2 ≤ k by omega]
  · congr 1
    cases k with
    | zero => simp
    | succ k => simp

private lemma hurwitzInv_mul_linear {p : Polynomial ℝ} (hp0 : p ≠ 0) (hp : HurwitzInv p)
    {α : ℝ} (hα : 0 < α) : HurwitzInv ((X + C α) * p) := by
  have hmon : (X + C α).Monic := monic_X_add_C α
  have hdeg : ((X + C α) * p).natDegree = p.natDegree + 1 := by
    rw [hmon.natDegree_mul' hp0, natDegree_X_add_C]; omega
  have hpos_all : ∀ k ≤ ((X + C α) * p).natDegree, 0 < ((X + C α) * p).coeff k := by
    intro k hk
    rw [hdeg] at hk
    rw [coeff_mul_X_add_C]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, zero_add]
      exact mul_pos hα (hp.1 0 (Nat.zero_le _))
    · simp only [hk0, ↓reduceIte]
      have hprev : 0 < p.coeff (k - 1) := hp.1 (k - 1) (by omega)
      have hcurr : 0 ≤ p.coeff k := by
        by_cases hle : k ≤ p.natDegree
        · exact (hp.1 k hle).le
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hle)]
      linarith [mul_nonneg hα.le hcurr]
  have hstrict : 3 ≤ ((X + C α) * p).natDegree →
      ((X + C α) * p).coeff ((X + C α) * p).natDegree *
        ((X + C α) * p).coeff (((X + C α) * p).natDegree - 3) <
      ((X + C α) * p).coeff (((X + C α) * p).natDegree - 1) *
        ((X + C α) * p).coeff (((X + C α) * p).natDegree - 2) := by
    intro h3
    rw [hdeg] at h3 ⊢
    have hge2 : 2 ≤ p.natDegree := by omega
    have hbase := hp.2.1 hge2
    set n := p.natDegree
    have hn0 : 0 < p.coeff n := hp.1 n le_rfl
    have hn1 : 0 < p.coeff (n - 1) := hp.1 (n - 1) (by omega)
    have hc3 : ((X + C α) * p).coeff (n + 1) = p.coeff n := by
      rw [coeff_mul_X_add_C]
      simp only [show n + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 1)]
      ring
    have hc2 : ((X + C α) * p).coeff (n + 1 - 1) = p.coeff (n - 1) + α * p.coeff n := by
      rw [Nat.add_sub_cancel, coeff_mul_X_add_C]
      simp only [show n ≠ 0 by omega, ↓reduceIte]
    have hc1 : ((X + C α) * p).coeff (n + 1 - 2) = p.coeff (n - 2) + α * p.coeff (n - 1) := by
      rw [coeff_mul_X_add_C]; simp only [show n + 1 - 2 ≠ 0 by omega, ↓reduceIte]
      have e1 : n + 1 - 2 - 1 = n - 2 := by omega
      have e2 : n + 1 - 2 = n - 1 := by omega
      rw [e1, e2]
    have hc0 : ((X + C α) * p).coeff (n + 1 - 3) =
        (if 3 ≤ n then p.coeff (n - 3) else 0) + α * p.coeff (n - 2) := by
      rw [coeff_mul_X_add_C]
      by_cases h3n : 3 ≤ n
      · simp only [show n + 1 - 3 ≠ 0 by omega, h3n, ↓reduceIte]
        have e1 : n + 1 - 3 - 1 = n - 3 := by omega
        have e2 : n + 1 - 3 = n - 2 := by omega
        rw [e1, e2]
      · have hn2 : n = 2 := by omega
        rw [hn2]; simp
    rw [hc3, hc2, hc1, hc0]
    set t := if 3 ≤ n then p.coeff (n - 3) else 0
    have hid : (p.coeff (n - 1) + α * p.coeff n) * (p.coeff (n - 2) + α * p.coeff (n - 1)) -
        p.coeff n * (t + α * p.coeff (n - 2)) =
        (p.coeff (n - 1) * p.coeff (n - 2) - p.coeff n * t) +
        α * p.coeff (n - 1) ^ 2 + α ^ 2 * p.coeff n * p.coeff (n - 1) := by ring
    have hpos1 : 0 < α * p.coeff (n - 1) ^ 2 := mul_pos hα (pow_pos hn1 2)
    have hpos2 : 0 < α ^ 2 * p.coeff n * p.coeff (n - 1) :=
      mul_pos (mul_pos (pow_pos hα 2) hn0) hn1
    linarith
  refine ⟨hpos_all, fun h2 => ?_, hstrict⟩
  by_cases h3 : 3 ≤ ((X + C α) * p).natDegree
  · simp only [h3, ↓reduceIte]; exact (hstrict h3).le
  · simp only [h3, ↓reduceIte, mul_zero]
    exact (mul_pos (hpos_all _ (by omega)) (hpos_all _ (by omega))).le

private lemma hurwitzInv_mul_quad {p : Polynomial ℝ} (hp0 : p ≠ 0) (hp : HurwitzInv p)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : HurwitzInv ((X ^ 2 + C u * X + C v) * p) := by
  set Q : Polynomial ℝ := X ^ 2 + C u * X + C v
  have hdeg1 : (C u * X + C v).degree < (X ^ 2 : Polynomial ℝ).degree := by
    have h1 : (C u * X + C v).degree ≤ 1 :=
      le_trans (degree_add_le _ _) (max_le (degree_C_mul_X_le _) (le_trans degree_C_le (by decide)))
    rw [degree_X_pow 2]; exact lt_of_le_of_lt h1 (by decide)
  have hQ_monic : Q.Monic := by dsimp only [Q]; rw [add_assoc]; exact (monic_X_pow 2).add_of_left hdeg1
  have hQ_natDeg : Q.natDegree = 2 := by
    dsimp only [Q]; rw [add_assoc, natDegree_add_eq_left_of_degree_lt hdeg1, natDegree_X_pow]
  have hdeg : (Q * p).natDegree = p.natDegree + 2 := by
    rw [hQ_monic.natDegree_mul' hp0, hQ_natDeg]; omega
  have hpos_all : ∀ k ≤ (Q * p).natDegree, 0 < (Q * p).coeff k := by
    intro k hk
    rw [hdeg] at hk
    dsimp only [Q]; rw [coeff_mul_quad]
    have hnn : ∀ j : ℕ, 0 ≤ p.coeff j := fun j => by
      by_cases hj : j ≤ p.natDegree
      · exact (hp.1 j hj).le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    by_cases hk2 : k < 2
    · simp only [hk2, ↓reduceIte, zero_add]
      rcases k with _ | _ | k
      · simp only [↓reduceIte, mul_zero, zero_add]; exact mul_pos hv (hp.1 0 (Nat.zero_le _))
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h0 := hp.1 0 (Nat.zero_le _); have h1 := hnn 1
        linarith [mul_pos hu h0, mul_nonneg hv.le h1]
      · omega
    · simp only [hk2, ↓reduceIte]
      have h2 := hp.1 (k - 2) (by omega)
      have h1 : 0 ≤ (if k = 0 then 0 else p.coeff (k - 1)) := by split_ifs <;> [exact le_rfl; exact hnn _]
      have h0 := hnn k
      linarith [mul_nonneg hu.le h1, mul_nonneg hv.le h0]
  have hstrict : 3 ≤ (Q * p).natDegree →
      (Q * p).coeff (Q * p).natDegree * (Q * p).coeff ((Q * p).natDegree - 3) <
      (Q * p).coeff ((Q * p).natDegree - 1) * (Q * p).coeff ((Q * p).natDegree - 2) := by
    intro h3
    rw [hdeg] at h3 ⊢
    have hge1 : 1 ≤ p.natDegree := by omega
    set n := p.natDegree with hn_def
    have hnn0 : 0 < p.coeff n := hp.1 n le_rfl
    have hnn1 : 0 < p.coeff (n - 1) := hp.1 (n - 1) (by omega)
    have hc4 : (Q * p).coeff (n + 2) = p.coeff n := by
      dsimp only [Q]; rw [coeff_mul_quad]
      simp only [show ¬(n + 2 < 2) by omega, show n + 2 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2 - 1),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)]
      ring
    have hc3 : (Q * p).coeff (n + 2 - 1) = p.coeff (n - 1) + u * p.coeff n := by
      dsimp only [Q]; rw [coeff_mul_quad]
      simp only [show ¬(n + 2 - 1 < 2) by omega, show n + 2 - 1 ≠ 0 by omega, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2 - 1)]
      have e1 : n + 2 - 1 - 2 = n - 1 := by omega
      have e2 : n + 2 - 1 - 1 = n := by omega
      rw [e1, e2]; ring
    have hc2 : (Q * p).coeff (n + 2 - 2) =
        (if 2 ≤ n then p.coeff (n - 2) else 0) + u * p.coeff (n - 1) + v * p.coeff n := by
      dsimp only [Q]; rw [coeff_mul_quad]
      have e0 : n + 2 - 2 = n := by omega
      rw [e0]
      simp only [show n ≠ 0 by omega, ↓reduceIte]
      by_cases h2n : 2 ≤ n
      · simp only [show ¬(n < 2) by omega, h2n, ↓reduceIte]
      · simp only [show n < 2 by omega, h2n, ↓reduceIte]
    have hc1 : (Q * p).coeff (n + 2 - 3) =
        (if 3 ≤ n then p.coeff (n - 3) else 0) +
        u * (if 2 ≤ n then p.coeff (n - 2) else 0) + v * p.coeff (n - 1) := by
      dsimp only [Q]; rw [coeff_mul_quad]
      have e0 : n + 2 - 3 = n - 1 := by omega
      rw [e0]
      by_cases h3n : 3 ≤ n
      · have h2n : 2 ≤ n := by omega
        simp only [show ¬(n - 1 < 2) by omega, show n - 1 ≠ 0 by omega, h3n, h2n, ↓reduceIte]
        have e1 : n - 1 - 2 = n - 3 := by omega
        have e2 : n - 1 - 1 = n - 2 := by omega
        rw [e1, e2]
      · by_cases h2n : 2 ≤ n
        · have hn2 : n = 2 := by omega
          rw [hn2]; simp
        · have hn1 : n = 1 := by omega
          rw [hn1]; simp
    rw [hc4, hc3, hc2, hc1]
    set s2 := if 2 ≤ n then p.coeff (n - 2) else 0
    set s3 := if 3 ≤ n then p.coeff (n - 3) else 0
    have hid : (p.coeff (n - 1) + u * p.coeff n) * (s2 + u * p.coeff (n - 1) + v * p.coeff n) -
        p.coeff n * (s3 + u * s2 + v * p.coeff (n - 1)) =
        (p.coeff (n - 1) * s2 - p.coeff n * s3) +
        u * p.coeff (n - 1) ^ 2 + u ^ 2 * p.coeff n * p.coeff (n - 1) + u * v * p.coeff n ^ 2 := by
      ring
    have hbase_nn : 0 ≤ p.coeff (n - 1) * s2 - p.coeff n * s3 := by
      by_cases h2n : 2 ≤ n
      · have hbase := hp.2.1 h2n
        dsimp only [s2, s3]; simp only [h2n, ↓reduceIte]; linarith
      · have h3n : ¬(3 ≤ n) := by omega
        dsimp only [s2, s3]; simp only [h2n, h3n, ↓reduceIte]; simp
    have hp1 : 0 < u * p.coeff (n - 1) ^ 2 := mul_pos hu (pow_pos hnn1 2)
    have hp2 : 0 < u ^ 2 * p.coeff n * p.coeff (n - 1) := mul_pos (mul_pos (pow_pos hu 2) hnn0) hnn1
    have hp3 : 0 < u * v * p.coeff n ^ 2 := mul_pos (mul_pos hu hv) (pow_pos hnn0 2)
    linarith
  refine ⟨hpos_all, fun h2 => ?_, hstrict⟩
  by_cases h3 : 3 ≤ (Q * p).natDegree
  · simp only [h3, ↓reduceIte]; exact (hstrict h3).le
  · simp only [h3, ↓reduceIte, mul_zero]
    exact (mul_pos (hpos_all _ (by omega)) (hpos_all _ (by omega))).le

/-- Helper: splitting off one positive linear or quadratic factor from any non-constant
    `IsHurwitzPos p`. -/
lemma hurwitzPos_split_factor {p : Polynomial ℝ} (hp : IsHurwitzPos p) (hdeg : 1 ≤ p.natDegree) :
    (∃ α > 0, ∃ p₁ : Polynomial ℝ, IsHurwitzPos p₁ ∧ p₁.natDegree + 1 = p.natDegree ∧
      p = (X + C α) * p₁) ∨
    (∃ u > 0, ∃ v > 0, ∃ p₁ : Polynomial ℝ, IsHurwitzPos p₁ ∧ p₁.natDegree + 2 = p.natDegree ∧
      p = (X ^ 2 + C u * X + C v) * p₁) := by
  have hmap_deg : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]
    intro h0
    have hnd : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) hmap_deg
  have haev : Polynomial.aeval z p = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hzre : z.re < 0 := hp.1.2 z haev
  by_cases hzim : z.im = 0
  · left
    set r : ℝ := z.re
    have hzr : (r : ℂ) = z := by apply Complex.ext <;> simp [r, hzim]
    have hpeval : p.eval r = 0 := by
      have h1 : ((p.eval r : ℝ) : ℂ) = 0 := by
        rw [← aeval_ofReal_eq, hzr]; exact haev
      exact Complex.ofReal_eq_zero.mp h1
    have hdvd : (X - C r) ∣ p := Polynomial.dvd_iff_isRoot.mpr hpeval
    rcases hdvd with ⟨p₁, hp₁⟩
    set α : ℝ := -r
    have hα : 0 < α := by dsimp only [α, r]; linarith
    have hfac : X - C r = X + C α := by simp [α, sub_eq_add_neg]
    rw [hfac] at hp₁
    have hp₁_ne : p₁ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hp₁; exact hp.1.1 hp₁
    have hmon : (X + C α).Monic := monic_X_add_C α
    have hp₁_hur : IsHurwitzPos p₁ := by
      refine ⟨⟨hp₁_ne, fun w hw => hp.1.2 w ?_⟩, ?_⟩
      · rw [hp₁, map_mul, hw, mul_zero]
      · have hlc := congrArg Polynomial.leadingCoeff hp₁
        rw [leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
        linarith [hp.2]
    have hnd : p₁.natDegree + 1 = p.natDegree := by
      rw [hp₁, hmon.natDegree_mul' hp₁_ne, natDegree_X_add_C]; omega
    exact ⟨α, hα, p₁, hp₁_hur, hnd, hp₁⟩
  · right
    set u : ℝ := -2 * z.re
    set v : ℝ := Complex.normSq z
    have hu : 0 < u := by dsimp only [u]; linarith
    have hv : 0 < v := Complex.normSq_pos.mpr (fun h0 => by rw [h0] at hzim; exact hzim rfl)
    set Q : Polynomial ℝ := X ^ 2 + C u * X + C v
    have hdvd : Q ∣ p := quad_dvd_of_aeval_zero haev hzim
    rcases hdvd with ⟨p₁, hp₁⟩
    have hp₁_ne : p₁ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hp₁; exact hp.1.1 hp₁
    have hQ_monic : Q.Monic := by
      have hdeg1 : (C u * X + C v).degree < (X ^ 2 : Polynomial ℝ).degree := by
        have h1 : (C u * X + C v).degree ≤ 1 :=
          le_trans (degree_add_le _ _) (max_le (degree_C_mul_X_le _) (le_trans degree_C_le (by decide)))
        rw [degree_X_pow 2]; exact lt_of_le_of_lt h1 (by decide)
      dsimp only [Q]; rw [add_assoc]; exact (monic_X_pow 2).add_of_left hdeg1
    have hQ_nd : Q.natDegree = 2 := by
      have hdeg1 : (C u * X + C v).degree < (X ^ 2 : Polynomial ℝ).degree := by
        have h1 : (C u * X + C v).degree ≤ 1 :=
          le_trans (degree_add_le _ _) (max_le (degree_C_mul_X_le _) (le_trans degree_C_le (by decide)))
        rw [degree_X_pow 2]; exact lt_of_le_of_lt h1 (by decide)
      dsimp only [Q]; rw [add_assoc, natDegree_add_eq_left_of_degree_lt hdeg1, natDegree_X_pow]
    have hp₁_hur : IsHurwitzPos p₁ := by
      refine ⟨⟨hp₁_ne, fun w hw => hp.1.2 w ?_⟩, ?_⟩
      · rw [hp₁, map_mul, hw, mul_zero]
      · have hlc := congrArg Polynomial.leadingCoeff hp₁
        rw [leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
        linarith [hp.2]
    have hnd : p₁.natDegree + 2 = p.natDegree := by
      rw [hp₁, hQ_monic.natDegree_mul' hp₁_ne, hQ_nd]; omega
    exact ⟨u, hu, v, hv, p₁, hp₁_hur, hnd, hp₁⟩

/-- **Master Invariant Theorem**: Every strictly Hurwitz-stable polynomial with positive leading
    coefficient has strictly positive coefficients and strictly positive top `2×2` Hurwitz minor
    whenever `deg p ≥ 3`. -/
theorem hurwitz_pos_invariants (p : Polynomial ℝ) (hp : IsHurwitzPos p) :
    (∀ k ≤ p.natDegree, 0 < p.coeff k) ∧
    (3 ≤ p.natDegree →
      p.coeff p.natDegree * p.coeff (p.natDegree - 3) <
      p.coeff (p.natDegree - 1) * p.coeff (p.natDegree - 2)) := by
  suffices h : ∀ n : ℕ, ∀ p : Polynomial ℝ, p.natDegree = n → IsHurwitzPos p → HurwitzInv p by
    have hi := h p.natDegree p rfl hp
    exact ⟨hi.1, hi.2.2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hnd hp
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun k hk => ?_, fun h2 => by omega, fun h3 => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [Polynomial.leadingCoeff, hnd] using hp.2
    · have hge1 : 1 ≤ p.natDegree := by omega
      rcases hurwitzPos_split_factor hp hge1 with
        ⟨α, hα, p₁, hp₁, hnd₁, heq⟩ | ⟨u, hu, v, hv, p₁, hp₁, hnd₁, heq⟩
      · rw [heq]
        exact hurwitzInv_mul_linear hp₁.1.1 (ih p₁.natDegree (by omega) p₁ rfl hp₁) hα
      · rw [heq]
        exact hurwitzInv_mul_quad hp₁.1.1 (ih p₁.natDegree (by omega) p₁ rfl hp₁) hu hv

/-- Every coefficient `a_k` (`0 ≤ k ≤ deg p`) of a strictly Hurwitz polynomial (`a_n > 0`) is positive. -/
theorem hurwitz_coeff_pos {p : Polynomial ℝ} (hp : IsHurwitzPos p) {k : ℕ} (hk : k ≤ p.natDegree) :
    0 < p.coeff k :=
  (hurwitz_pos_invariants p hp).1 k hk

/-- **Universal Top-Minor Hurwitz Obstruction**: For EVERY degree `n ≥ 3` and EVERY strictly Hurwitz
    polynomial `p(s) = ∑_{k=0}^n a_k s^k` with `a_n > 0`, strictly `a_{n-1} a_{n-2} > a_n a_{n-3}`. -/
theorem hurwitz_top_minor_pos {p : Polynomial ℝ} (hp : IsHurwitzPos p) (h3 : 3 ≤ p.natDegree) :
    p.coeff p.natDegree * p.coeff (p.natDegree - 3) <
    p.coeff (p.natDegree - 1) * p.coeff (p.natDegree - 2) :=
  (hurwitz_pos_invariants p hp).2 h3

/-- Reciprocal polynomial `p*(s) = s^n p(1/s)` preserves `IsHurwitzPos`. -/
theorem isHurwitzPos_reverse {p : Polynomial ℝ} (hp : IsHurwitzPos p) :
    IsHurwitzPos p.reverse := by
  have h0pos : 0 < p.coeff 0 := hurwitz_coeff_pos hp (Nat.zero_le _)
  have hnd : p.reverse.natDegree = p.natDegree := by
    apply le_antisymm (Polynomial.reverse_natDegree_le p)
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    exact h0pos.ne'
  have hlc : p.reverse.leadingCoeff = p.coeff 0 := by
    rw [Polynomial.leadingCoeff, hnd, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
  have hne : p.reverse ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hlc; linarith
  refine ⟨⟨hne, fun z hz => ?_⟩, by rw [hlc]; exact h0pos⟩
  have hz0 : z ≠ 0 := by
    intro h0; subst h0
    have hev : Polynomial.aeval (0 : ℂ) p.reverse = ((p.reverse.coeff 0 : ℝ) : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]; rfl
    rw [hev, Polynomial.coeff_zero_reverse] at hz
    have hlc0 : p.leadingCoeff = 0 := Complex.ofReal_eq_zero.mp hz
    linarith [hp.2]
  have hinv_root : Polynomial.aeval z⁻¹ p = 0 := by
    have hsum : Polynomial.aeval z p.reverse = z ^ p.natDegree * Polynomial.aeval z⁻¹ p := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, hnd, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => p.natDegree - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨p.natDegree - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega), algebraMap_real_complex]
        have hpow : z ^ k = z ^ p.natDegree * (z⁻¹) ^ (p.natDegree - k) := by
          rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hz0), ← pow_add,
            show k + (p.natDegree - k) = p.natDegree by omega]
        rw [hpow]; ring
    rw [hsum, mul_eq_zero] at hz
    exact hz.resolve_left (pow_ne_zero _ hz0)
  have hinv_re : (z⁻¹).re < 0 := hp.1.2 z⁻¹ hinv_root
  rw [Complex.inv_re] at hinv_re
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  exact (div_neg_iff.mp hinv_re).resolve_left (fun h => by linarith) |>.1

/-- **Universal Bottom-Minor Hurwitz Obstruction**: For EVERY `n ≥ 3` and `IsHurwitzPos p`,
    strictly `a_1 a_2 > a_0 a_3`. -/
theorem hurwitz_bottom_minor_pos {p : Polynomial ℝ} (hp : IsHurwitzPos p) (h3 : 3 ≤ p.natDegree) :
    p.coeff 0 * p.coeff 3 < p.coeff 1 * p.coeff 2 := by
  have h0pos : 0 < p.coeff 0 := hurwitz_coeff_pos hp (Nat.zero_le _)
  have hnd : p.reverse.natDegree = p.natDegree := by
    apply le_antisymm (Polynomial.reverse_natDegree_le p)
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]; exact h0pos.ne'
  have htop := hurwitz_top_minor_pos (isHurwitzPos_reverse hp) (by omega)
  rw [hnd, Polynomial.coeff_reverse, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
    Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Polynomial.revAt_le (by omega),
    Polynomial.revAt_le (by omega), Polynomial.revAt_le (by omega)] at htop
  have e0 : p.natDegree - p.natDegree = 0 := Nat.sub_self _
  have e1 : p.natDegree - (p.natDegree - 1) = 1 := by omega
  have e2 : p.natDegree - (p.natDegree - 2) = 2 := by omega
  have e3 : p.natDegree - (p.natDegree - 3) = 3 := by omega
  rw [e0, e1, e2, e3] at htop
  exact htop

/-! ## Section 3: Exact Routh–Hurwitz Characterizations for Degrees `n = 1, 2, 3, 4` -/

/-- Construct a linear polynomial `a₁ X + a₀`. -/
noncomputable def poly1 (a₁ a₀ : ℝ) : Polynomial ℝ := C a₁ * X + C a₀

/-- Construct a quadratic polynomial `a₂ X^2 + a₁ X + a₀`. -/
noncomputable def poly2 (a₂ a₁ a₀ : ℝ) : Polynomial ℝ := C a₂ * X ^ 2 + C a₁ * X + C a₀

/-- Construct a cubic polynomial `a₃ X^3 + a₂ X^2 + a₁ X + a₀`. -/
noncomputable def poly3 (a₃ a₂ a₁ a₀ : ℝ) : Polynomial ℝ :=
  C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

/-- Construct a quartic polynomial `a₄ X^4 + a₃ X^3 + a₂ X^2 + a₁ X + a₀`. -/
noncomputable def poly4 (a₄ a₃ a₂ a₁ a₀ : ℝ) : Polynomial ℝ :=
  C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

lemma poly1_coeff (a₁ a₀ : ℝ) :
    (poly1 a₁ a₀).coeff 0 = a₀ ∧ (poly1 a₁ a₀).coeff 1 = a₁ := by
  simp [poly1]

lemma poly1_natDegree {a₁ a₀ : ℝ} (ha₁ : a₁ ≠ 0) : (poly1 a₁ a₀).natDegree = 1 := by
  unfold poly1; compute_degree!

lemma poly2_coeff (a₂ a₁ a₀ : ℝ) :
    (poly2 a₂ a₁ a₀).coeff 0 = a₀ ∧ (poly2 a₂ a₁ a₀).coeff 1 = a₁ ∧ (poly2 a₂ a₁ a₀).coeff 2 = a₂ := by
  simp [poly2]

lemma poly2_natDegree {a₂ a₁ a₀ : ℝ} (ha₂ : a₂ ≠ 0) : (poly2 a₂ a₁ a₀).natDegree = 2 := by
  unfold poly2; compute_degree!

lemma poly3_coeff (a₃ a₂ a₁ a₀ : ℝ) :
    (poly3 a₃ a₂ a₁ a₀).coeff 0 = a₀ ∧ (poly3 a₃ a₂ a₁ a₀).coeff 1 = a₁ ∧
    (poly3 a₃ a₂ a₁ a₀).coeff 2 = a₂ ∧ (poly3 a₃ a₂ a₁ a₀).coeff 3 = a₃ := by
  simp [poly3]

lemma poly3_natDegree {a₃ a₂ a₁ a₀ : ℝ} (ha₃ : a₃ ≠ 0) : (poly3 a₃ a₂ a₁ a₀).natDegree = 3 := by
  unfold poly3; compute_degree!

lemma poly4_coeff (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    (poly4 a₄ a₃ a₂ a₁ a₀).coeff 0 = a₀ ∧ (poly4 a₄ a₃ a₂ a₁ a₀).coeff 1 = a₁ ∧
    (poly4 a₄ a₃ a₂ a₁ a₀).coeff 2 = a₂ ∧ (poly4 a₄ a₃ a₂ a₁ a₀).coeff 3 = a₃ ∧
    (poly4 a₄ a₃ a₂ a₁ a₀).coeff 4 = a₄ := by
  simp [poly4]

lemma poly4_natDegree {a₄ a₃ a₂ a₁ a₀ : ℝ} (ha₄ : a₄ ≠ 0) : (poly4 a₄ a₃ a₂ a₁ a₀).natDegree = 4 := by
  unfold poly4; compute_degree!

lemma poly1_coeff_gt (a₁ a₀ : ℝ) (k : ℕ) : (poly1 a₁ a₀).coeff (k + 2) = 0 := by
  simp [poly1, coeff_X]

lemma poly2_coeff_gt (a₂ a₁ a₀ : ℝ) (k : ℕ) : (poly2 a₂ a₁ a₀).coeff (k + 3) = 0 := by
  simp [poly2, coeff_X]

lemma poly3_coeff_gt (a₃ a₂ a₁ a₀ : ℝ) (k : ℕ) : (poly3 a₃ a₂ a₁ a₀).coeff (k + 4) = 0 := by
  simp [poly3, coeff_X]

lemma poly4_coeff_gt (a₄ a₃ a₂ a₁ a₀ : ℝ) (k : ℕ) : (poly4 a₄ a₃ a₂ a₁ a₀).coeff (k + 5) = 0 := by
  simp [poly4, coeff_X]

/-- Exact Routh–Hurwitz criterion for degree `n = 1`. -/
theorem isHurwitzPos_iff_deg1 {a₁ a₀ : ℝ} (ha₁ : a₁ ≠ 0) :
    IsHurwitzPos (poly1 a₁ a₀) ↔ 0 < a₁ ∧ 0 < a₀ := by
  have hnd := poly1_natDegree (a₀ := a₀) ha₁
  have hc := poly1_coeff a₁ a₀
  constructor
  · intro hp
    exact ⟨by simpa [hc.2] using hurwitz_coeff_pos hp (by omega : 1 ≤ (poly1 a₁ a₀).natDegree),
           by simpa [hc.1] using hurwitz_coeff_pos hp (Nat.zero_le _)⟩
  · rintro ⟨h1, h0⟩
    have hlc : (poly1 a₁ a₀).leadingCoeff = a₁ := by rw [Polynomial.leadingCoeff, hnd, hc.2]
    refine ⟨⟨fun h => by rw [h, leadingCoeff_zero] at hlc; linarith, fun z hz => ?_⟩, by rw [hlc]; exact h1⟩
    simp only [poly1, map_add, map_mul, aeval_X, aeval_C, algebraMap_real_complex] at hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero] at hre
    nlinarith

/-- Exact Routh–Hurwitz criterion for degree `n = 2`. -/
theorem isHurwitzPos_iff_deg2 {a₂ a₁ a₀ : ℝ} (ha₂ : a₂ ≠ 0) :
    IsHurwitzPos (poly2 a₂ a₁ a₀) ↔ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ := by
  have hnd := poly2_natDegree (a₁ := a₁) (a₀ := a₀) ha₂
  have hc := poly2_coeff a₂ a₁ a₀
  constructor
  · intro hp
    exact ⟨by simpa [hc.2.2] using hurwitz_coeff_pos hp (by omega : 2 ≤ (poly2 a₂ a₁ a₀).natDegree),
           by simpa [hc.2.1] using hurwitz_coeff_pos hp (by omega : 1 ≤ (poly2 a₂ a₁ a₀).natDegree),
           by simpa [hc.1] using hurwitz_coeff_pos hp (Nat.zero_le _)⟩
  · rintro ⟨h2, h1, h0⟩
    have hrew : poly2 a₂ a₁ a₀ = C a₂ * (X ^ 2 + C (a₁ / a₂) * X + C (a₀ / a₂)) := by
      unfold poly2
      have h1' : C a₂ * C (a₁ / a₂) = C a₁ := by rw [← map_mul, mul_div_cancel₀ _ h2.ne']
      have h0' : C a₂ * C (a₀ / a₂) = C a₀ := by rw [← map_mul, mul_div_cancel₀ _ h2.ne']
      calc C a₂ * X ^ 2 + C a₁ * X + C a₀
          = C a₂ * X ^ 2 + (C a₂ * C (a₁ / a₂)) * X + (C a₂ * C (a₀ / a₂)) := by rw [h1', h0']
        _ = C a₂ * (X ^ 2 + C (a₁ / a₂) * X + C (a₀ / a₂)) := by ring
    rw [hrew]
    exact isHurwitzPos_mul (isHurwitzPos_C h2) (isHurwitzPos_quad (div_pos h1 h2) (div_pos h0 h2))

/-- Exact Routh–Hurwitz criterion for degree `n = 3`:
    `a₃ s^3 + a₂ s^2 + a₁ s + a₀` (`a₃ ≠ 0`) is strictly Hurwitz (`a₃ > 0`) iff
    `a₃, a₂, a₁, a₀ > 0` and `a₂ a₁ > a₃ a₀`. -/
theorem isHurwitzPos_iff_deg3 {a₃ a₂ a₁ a₀ : ℝ} (ha₃ : a₃ ≠ 0) :
    IsHurwitzPos (poly3 a₃ a₂ a₁ a₀) ↔
      0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧ a₃ * a₀ < a₂ * a₁ := by
  have hnd := poly3_natDegree (a₂ := a₂) (a₁ := a₁) (a₀ := a₀) ha₃
  have hc := poly3_coeff a₃ a₂ a₁ a₀
  constructor
  · intro hp
    have htop := hurwitz_top_minor_pos hp (by omega)
    rw [hnd] at htop
    simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at htop
    exact ⟨by simpa [hc.2.2.2] using hurwitz_coeff_pos hp (by omega : 3 ≤ (poly3 a₃ a₂ a₁ a₀).natDegree),
           by simpa [hc.2.2.1] using hurwitz_coeff_pos hp (by omega : 2 ≤ (poly3 a₃ a₂ a₁ a₀).natDegree),
           by simpa [hc.2.1] using hurwitz_coeff_pos hp (by omega : 1 ≤ (poly3 a₃ a₂ a₁ a₀).natDegree),
           by simpa [hc.1] using hurwitz_coeff_pos hp (Nat.zero_le _),
           htop⟩
  · rintro ⟨h3, h2, h1, h0, hrh⟩
    have hlc : (poly3 a₃ a₂ a₁ a₀).leadingCoeff = a₃ := by rw [Polynomial.leadingCoeff, hnd, hc.2.2.2]
    refine ⟨⟨fun h => by rw [h, leadingCoeff_zero] at hlc; linarith, fun z hz => ?_⟩,
      by rw [hlc]; exact h3⟩
    simp only [poly3, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_real_complex] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    have hre_eq : a₃ * (z.re ^ 3 - 3 * z.re * z.im ^ 2) + a₂ * (z.re ^ 2 - z.im ^ 2) +
        a₁ * z.re + a₀ = 0 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
      linarith
    have him_eq : z.im * (a₃ * (3 * z.re ^ 2 - z.im ^ 2) + 2 * a₂ * z.re + a₁) = 0 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
      linarith
    by_contra hge
    push Not at hge
    by_cases hy : z.im = 0
    · rw [hy] at hre_eq
      have t3 : 0 ≤ a₃ * z.re ^ 3 := mul_nonneg h3.le (pow_nonneg hge 3)
      have t2 : 0 ≤ a₂ * z.re ^ 2 := mul_nonneg h2.le (pow_nonneg hge 2)
      have t1 : 0 ≤ a₁ * z.re := mul_nonneg h1.le hge
      linarith
    · have hy2 : a₃ * z.im ^ 2 = 3 * a₃ * z.re ^ 2 + 2 * a₂ * z.re + a₁ := by
        have h0' := (mul_eq_zero.mp him_eq).resolve_left hy
        linarith
      have helim : -8 * a₃ ^ 2 * z.re ^ 3 - 8 * a₃ * a₂ * z.re ^ 2 -
          2 * (a₃ * a₁ + a₂ ^ 2) * z.re + (a₃ * a₀ - a₂ * a₁) = 0 := by
        have hmul : a₃ * (a₃ * (z.re ^ 3 - 3 * z.re * z.im ^ 2) + a₂ * (z.re ^ 2 - z.im ^ 2) +
            a₁ * z.re + a₀) = 0 := by rw [hre_eq, mul_zero]
        have hsub : a₃ * (a₃ * (z.re ^ 3 - 3 * z.re * z.im ^ 2) + a₂ * (z.re ^ 2 - z.im ^ 2) +
            a₁ * z.re + a₀) =
            a₃ ^ 2 * z.re ^ 3 - 3 * a₃ * z.re * (a₃ * z.im ^ 2) + a₃ * a₂ * z.re ^ 2 -
            a₂ * (a₃ * z.im ^ 2) + a₃ * a₁ * z.re + a₃ * a₀ := by ring
        rw [hsub, hy2] at hmul
        linarith
      have t3 : 0 ≤ 8 * a₃ ^ 2 * z.re ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a₃)) (pow_nonneg hge 3)
      have t2 : 0 ≤ 8 * a₃ * a₂ * z.re ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h3.le) h2.le) (pow_nonneg hge 2)
      have t1 : 0 ≤ 2 * (a₃ * a₁ + a₂ ^ 2) * z.re := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hge
      linarith

/-- Every degree-4 `IsHurwitzPos` polynomial factors over `ℝ[X]` as `C c * Q₁ * Q₂` with
    `c > 0` and two monic positive quadratics `X^2 + u_i X + v_i` (`u_i, v_i > 0`). -/
private lemma hurwitzPos_deg4_factor {p : Polynomial ℝ} (hp : IsHurwitzPos p) (hnd : p.natDegree = 4) :
    ∃ c u₁ v₁ u₂ v₂ : ℝ, 0 < c ∧ 0 < u₁ ∧ 0 < v₁ ∧ 0 < u₂ ∧ 0 < v₂ ∧
      p = C c * (X ^ 2 + C u₁ * X + C v₁) * (X ^ 2 + C u₂ * X + C v₂) := by
  have deg2_factor : ∀ q : Polynomial ℝ, IsHurwitzPos q → q.natDegree = 2 →
      ∃ c u v : ℝ, 0 < c ∧ 0 < u ∧ 0 < v ∧ q = C c * (X ^ 2 + C u * X + C v) := fun q hq hq2 => by
    have hlc : 0 < q.leadingCoeff := hq.2
    have ha2 : q.coeff 2 = q.leadingCoeff := by rw [Polynomial.leadingCoeff, hq2]
    have ha1 : 0 < q.coeff 1 := hurwitz_coeff_pos hq (by omega)
    have ha0 : 0 < q.coeff 0 := hurwitz_coeff_pos hq (by omega)
    refine ⟨q.leadingCoeff, q.coeff 1 / q.leadingCoeff, q.coeff 0 / q.leadingCoeff,
      hlc, div_pos ha1 hlc, div_pos ha0 hlc, ?_⟩
    ext k
    rcases k with _ | _ | _ | k
    · simp [mul_div_cancel₀ _ hlc.ne']
    · simp [mul_div_cancel₀ _ hlc.ne']
    · simp [ha2]
    · have hz : q.coeff (k + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz]; simp [coeff_X_pow]
  rcases hurwitzPos_split_factor hp (by omega) with
    ⟨α₁, hα₁, p₁, hp₁, hnd₁, heq₁⟩ | ⟨u₁, hu₁, v₁, hv₁, p₁, hp₁, hnd₁, heq₁⟩
  · -- Degree 3 remainder `p₁`: split again!
    rcases hurwitzPos_split_factor hp₁ (by omega) with
      ⟨α₂, hα₂, p₂, hp₂, hnd₂, heq₂⟩ | ⟨u₂, hu₂, v₂, hv₂, p₂, hp₂, hnd₂, heq₂⟩
    · -- `p₂` has degree 2, combine `(X + α₁)(X + α₂) = X^2 + (α₁ + α₂) X + α₁ α₂`
      rcases deg2_factor p₂ hp₂ (by omega) with ⟨c, u₂, v₂, hc, hu₂, hv₂, hp₂eq⟩
      refine ⟨c, α₁ + α₂, α₁ * α₂, u₂, v₂, hc, add_pos hα₁ hα₂, mul_pos hα₁ hα₂, hu₂, hv₂, ?_⟩
      rw [heq₁, heq₂, hp₂eq, map_add, map_mul]; ring
    · -- `p₂` has degree 1 (`c₂ * (X + α₂)`), combine `(X + α₁)(X + α₂)` with `Q₂`
      set c₂ : ℝ := p₂.leadingCoeff
      have hlc : 0 < c₂ := hp₂.2
      have ha1 : p₂.coeff 1 = c₂ := by rw [show c₂ = p₂.leadingCoeff from rfl, Polynomial.leadingCoeff, show p₂.natDegree = 1 by omega]
      have ha0 : 0 < p₂.coeff 0 := hurwitz_coeff_pos hp₂ (by omega)
      set α₂ : ℝ := p₂.coeff 0 / c₂
      have hα₂ : 0 < α₂ := div_pos ha0 hlc
      have hp₂eq : p₂ = C c₂ * (X + C α₂) := by
        ext k
        rcases k with _ | _ | k
        · simp [α₂, mul_div_cancel₀ _ hlc.ne']
        · simp [ha1]
        · have hz : p₂.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hz]; simp [coeff_X]
      refine ⟨c₂, α₁ + α₂, α₁ * α₂, u₂, v₂, hlc, add_pos hα₁ hα₂, mul_pos hα₁ hα₂,
        hu₂, hv₂, ?_⟩
      rw [heq₁, heq₂, hp₂eq, map_add, map_mul]; ring
  · -- `p₁` has degree 2 directly!
    rcases deg2_factor p₁ hp₁ (by omega) with ⟨c, u₂, v₂, hc, hu₂, hv₂, hp₁eq⟩
    refine ⟨c, u₁, v₁, u₂, v₂, hc, hu₁, hv₁, hu₂, hv₂, ?_⟩
    rw [heq₁, hp₁eq]; ring

/-- Exact Routh–Hurwitz criterion for degree `n = 4`:
    `a₄ s^4 + a₃ s^3 + a₂ s^2 + a₁ s + a₀` (`a₄ ≠ 0`) is strictly Hurwitz (`a₄ > 0`) iff
    `a₄, a₃, a₂, a₁, a₀ > 0` and `a₃ a₂ a₁ > a₄ a₁^2 + a₃^2 a₀`. -/
theorem isHurwitzPos_iff_deg4 {a₄ a₃ a₂ a₁ a₀ : ℝ} (ha₄ : a₄ ≠ 0) :
    IsHurwitzPos (poly4 a₄ a₃ a₂ a₁ a₀) ↔
      0 < a₄ ∧ 0 < a₃ ∧ 0 < a₂ ∧ 0 < a₁ ∧ 0 < a₀ ∧
      a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁ := by
  have hnd := poly4_natDegree (a₃ := a₃) (a₂ := a₂) (a₁ := a₁) (a₀ := a₀) ha₄
  have hc := poly4_coeff a₄ a₃ a₂ a₁ a₀
  constructor
  · intro hp
    have h4 : 0 < a₄ := by simpa [hc.2.2.2.2] using hurwitz_coeff_pos hp (by omega : 4 ≤ (poly4 a₄ a₃ a₂ a₁ a₀).natDegree)
    have h3 : 0 < a₃ := by simpa [hc.2.2.2.1] using hurwitz_coeff_pos hp (by omega : 3 ≤ (poly4 a₄ a₃ a₂ a₁ a₀).natDegree)
    have h2 : 0 < a₂ := by simpa [hc.2.2.1] using hurwitz_coeff_pos hp (by omega : 2 ≤ (poly4 a₄ a₃ a₂ a₁ a₀).natDegree)
    have h1 : 0 < a₁ := by simpa [hc.2.1] using hurwitz_coeff_pos hp (by omega : 1 ≤ (poly4 a₄ a₃ a₂ a₁ a₀).natDegree)
    have h0 : 0 < a₀ := by simpa [hc.1] using hurwitz_coeff_pos hp (Nat.zero_le _)
    rcases hurwitzPos_deg4_factor hp hnd with ⟨c, u₁, v₁, u₂, v₂, hcpos, hu₁, hv₁, hu₂, hv₂, hfac⟩
    have hexp : C c * (X ^ 2 + C u₁ * X + C v₁) * (X ^ 2 + C u₂ * X + C v₂) =
        poly4 c (c * (u₁ + u₂)) (c * (v₁ + v₂ + u₁ * u₂))
          (c * (u₁ * v₂ + u₂ * v₁)) (c * (v₁ * v₂)) := by
      unfold poly4; simp only [map_add, map_mul]; ring
    rw [hexp] at hfac
    have e4 : a₄ = c := by have := congrArg (fun q => q.coeff 4) hfac; simpa [poly4_coeff] using this
    have e3 : a₃ = c * (u₁ + u₂) := by have := congrArg (fun q => q.coeff 3) hfac; simpa [poly4_coeff] using this
    have e2 : a₂ = c * (v₁ + v₂ + u₁ * u₂) := by have := congrArg (fun q => q.coeff 2) hfac; simpa [poly4_coeff] using this
    have e1 : a₁ = c * (u₁ * v₂ + u₂ * v₁) := by have := congrArg (fun q => q.coeff 1) hfac; simpa [poly4_coeff] using this
    have e0 : a₀ = c * (v₁ * v₂) := by have := congrArg (fun q => q.coeff 0) hfac; simpa [poly4_coeff] using this
    have hsos : a₃ * a₂ * a₁ - (a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀) =
        c ^ 3 * (u₁ * u₂) * ((v₁ - v₂) ^ 2 + (u₁ + u₂) * (u₁ * v₂ + u₂ * v₁)) := by
      rw [e4, e3, e2, e1, e0]; ring
    have hdet : 0 < a₃ * a₂ * a₁ - (a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀) := by
      rw [hsos]
      have hpos1 : 0 < c ^ 3 * (u₁ * u₂) := mul_pos (pow_pos hcpos 3) (mul_pos hu₁ hu₂)
      have hpos2 : 0 < (v₁ - v₂) ^ 2 + (u₁ + u₂) * (u₁ * v₂ + u₂ * v₁) := by
        have hsq : 0 ≤ (v₁ - v₂) ^ 2 := sq_nonneg _
        have htrm : 0 < (u₁ + u₂) * (u₁ * v₂ + u₂ * v₁) :=
          mul_pos (add_pos hu₁ hu₂) (add_pos (mul_pos hu₁ hv₂) (mul_pos hu₂ hv₁))
        linarith
      exact mul_pos hpos1 hpos2
    exact ⟨h4, h3, h2, h1, h0, by linarith⟩
  · rintro ⟨h4, h3, h2, h1, h0, hrh⟩
    have hlc : (poly4 a₄ a₃ a₂ a₁ a₀).leadingCoeff = a₄ := by rw [Polynomial.leadingCoeff, hnd, hc.2.2.2.2]
    refine ⟨⟨fun h => by rw [h, leadingCoeff_zero] at hlc; linarith, fun z hz => ?_⟩,
      by rw [hlc]; exact h4⟩
    simp only [poly4, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_real_complex] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    set x := z.re
    set y := z.im
    have hre_eq : a₄ * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) + a₃ * (x ^ 3 - 3 * x * y ^ 2) +
        a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀ = 0 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
      linarith
    have him_eq : y * ((4 * a₄ * x + a₃) * (x ^ 2 - y ^ 2) + 2 * a₃ * x ^ 2 + 2 * a₂ * x + a₁) = 0 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
      linarith
    by_contra hge
    push Not at hge
    by_cases hy : y = 0
    · rw [hy] at hre_eq
      have t4 : 0 ≤ a₄ * x ^ 4 := mul_nonneg h4.le (pow_nonneg hge 4)
      have t3 : 0 ≤ a₃ * x ^ 3 := mul_nonneg h3.le (pow_nonneg hge 3)
      have t2 : 0 ≤ a₂ * x ^ 2 := mul_nonneg h2.le (pow_nonneg hge 2)
      have t1 : 0 ≤ a₁ * x := mul_nonneg h1.le hge
      linarith
    · set D := 4 * a₄ * x + a₃
      set N := 4 * a₄ * x ^ 3 + 3 * a₃ * x ^ 2 + 2 * a₂ * x + a₁
      have hDy2 : D * y ^ 2 = N := by
        have h0' := (mul_eq_zero.mp him_eq).resolve_left hy
        dsimp only [D, N]; linarith
      have hres_id :
          a₄ * (D ^ 2 * x ^ 4 - 6 * D * N * x ^ 2 + N ^ 2) +
          a₃ * (D ^ 2 * x ^ 3 - 3 * D * N * x) +
          a₂ * (D ^ 2 * x ^ 2 - D * N) +
          a₁ * D ^ 2 * x + a₀ * D ^ 2 =
          (-a₃ * a₂ * a₁ + a₃ ^ 2 * a₀ + a₄ * a₁ ^ 2) +
          (-2 * a₃ * a₂ ^ 2 - 2 * a₃ ^ 2 * a₁ + 8 * a₄ * a₃ * a₀) * x +
          (-8 * a₃ ^ 2 * a₂ - 4 * a₄ * a₂ ^ 2 - 4 * a₄ * a₃ * a₁ + 16 * a₄ ^ 2 * a₀) * x ^ 2 +
          (-8 * a₃ ^ 3 - 32 * a₄ * a₃ * a₂) * x ^ 3 +
          (-48 * a₄ * a₃ ^ 2 - 32 * a₄ ^ 2 * a₂) * x ^ 4 +
          (-96 * a₄ ^ 2 * a₃) * x ^ 5 +
          (-64 * a₄ ^ 3) * x ^ 6 := by
        dsimp only [D, N]; ring
      have hres_zero :
          a₄ * (D ^ 2 * x ^ 4 - 6 * D * N * x ^ 2 + N ^ 2) +
          a₃ * (D ^ 2 * x ^ 3 - 3 * D * N * x) +
          a₂ * (D ^ 2 * x ^ 2 - D * N) +
          a₁ * D ^ 2 * x + a₀ * D ^ 2 = 0 := by
        have h1' : D ^ 2 * (a₄ * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) +
            a₃ * (x ^ 3 - 3 * x * y ^ 2) + a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀) = 0 := by
          rw [hre_eq, mul_zero]
        have hD2y4 : D ^ 2 * y ^ 4 = N ^ 2 := by
          calc D ^ 2 * y ^ 4 = (D * y ^ 2) ^ 2 := by ring
            _ = N ^ 2 := by rw [hDy2]
        have hD2y2 : D ^ 2 * y ^ 2 = D * N := by
          calc D ^ 2 * y ^ 2 = D * (D * y ^ 2) := by ring
            _ = D * N := by rw [hDy2]
        calc a₄ * (D ^ 2 * x ^ 4 - 6 * D * N * x ^ 2 + N ^ 2) +
              a₃ * (D ^ 2 * x ^ 3 - 3 * D * N * x) +
              a₂ * (D ^ 2 * x ^ 2 - D * N) + a₁ * D ^ 2 * x + a₀ * D ^ 2
            = a₄ * (D ^ 2 * x ^ 4 - 6 * (D ^ 2 * y ^ 2) * x ^ 2 + D ^ 2 * y ^ 4) +
              a₃ * (D ^ 2 * x ^ 3 - 3 * (D ^ 2 * y ^ 2) * x) +
              a₂ * (D ^ 2 * x ^ 2 - D ^ 2 * y ^ 2) + a₁ * D ^ 2 * x + a₀ * D ^ 2 := by
                rw [hD2y4, hD2y2]; ring
          _ = D ^ 2 * (a₄ * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) +
              a₃ * (x ^ 3 - 3 * x * y ^ 2) + a₂ * (x ^ 2 - y ^ 2) + a₁ * x + a₀) := by ring
          _ = 0 := h1'
      rw [hres_id] at hres_zero
      -- Key AM-GM bound: 4 a₄ a₀ < a₂^2 from a₄ a₁^2 + a₃^2 a₀ < a₃ a₂ a₁
      have hamgm : 4 * a₄ * a₀ < a₂ ^ 2 := by
        have hsq_id : (a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀) ^ 2 - 4 * (a₄ * a₁ ^ 2) * (a₃ ^ 2 * a₀) =
            (a₄ * a₁ ^ 2 - a₃ ^ 2 * a₀) ^ 2 := by ring
        have hsq : 4 * (a₄ * a₁ ^ 2) * (a₃ ^ 2 * a₀) ≤ (a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀) ^ 2 := by
          linarith [sq_nonneg (a₄ * a₁ ^ 2 - a₃ ^ 2 * a₀)]
        have hposL : 0 < a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀ := by positivity
        have hlt : (a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀) ^ 2 < (a₃ * a₂ * a₁) ^ 2 :=
          pow_lt_pow_left₀ hrh hposL.le (by norm_num)
        have hmul : (a₃ ^ 2 * a₁ ^ 2) * (4 * a₄ * a₀) < (a₃ ^ 2 * a₁ ^ 2) * (a₂ ^ 2) := by
          have e1 : 4 * (a₄ * a₁ ^ 2) * (a₃ ^ 2 * a₀) = (a₃ ^ 2 * a₁ ^ 2) * (4 * a₄ * a₀) := by ring
          have e2 : (a₃ * a₂ * a₁) ^ 2 = (a₃ ^ 2 * a₁ ^ 2) * (a₂ ^ 2) := by ring
          linarith
        exact lt_of_mul_lt_mul_left hmul (by positivity : 0 ≤ a₃ ^ 2 * a₁ ^ 2)
      have hc0 : -a₃ * a₂ * a₁ + a₃ ^ 2 * a₀ + a₄ * a₁ ^ 2 < 0 := by linarith
      have hc1 : -2 * a₃ * a₂ ^ 2 - 2 * a₃ ^ 2 * a₁ + 8 * a₄ * a₃ * a₀ ≤ 0 := by
        have hm := mul_lt_mul_of_pos_left hamgm (by linarith : 0 < 2 * a₃)
        have hp : 0 < 2 * a₃ ^ 2 * a₁ := by positivity
        linarith
      have hc2 : -8 * a₃ ^ 2 * a₂ - 4 * a₄ * a₂ ^ 2 - 4 * a₄ * a₃ * a₁ + 16 * a₄ ^ 2 * a₀ ≤ 0 := by
        have hm := mul_lt_mul_of_pos_left hamgm (by linarith : 0 < 4 * a₄)
        have hp1 : 0 < 8 * a₃ ^ 2 * a₂ := by positivity
        have hp2 : 0 < 4 * a₄ * a₃ * a₁ := by positivity
        linarith
      have hc3 : -8 * a₃ ^ 3 - 32 * a₄ * a₃ * a₂ ≤ 0 := by
        have hp : 0 < 8 * a₃ ^ 3 + 32 * a₄ * a₃ * a₂ := by positivity
        linarith
      have hc4 : -48 * a₄ * a₃ ^ 2 - 32 * a₄ ^ 2 * a₂ ≤ 0 := by
        have hp : 0 < 48 * a₄ * a₃ ^ 2 + 32 * a₄ ^ 2 * a₂ := by positivity
        linarith
      have hc5 : -96 * a₄ ^ 2 * a₃ ≤ 0 := by
        have hp : 0 < 96 * a₄ ^ 2 * a₃ := by positivity
        linarith
      have hc6 : -64 * a₄ ^ 3 ≤ 0 := by
        have hp : 0 < 64 * a₄ ^ 3 := by positivity
        linarith
      have hx1 := mul_nonpos_of_nonpos_of_nonneg hc1 hge
      have hx2 := mul_nonpos_of_nonpos_of_nonneg hc2 (pow_nonneg hge 2)
      have hx3 := mul_nonpos_of_nonpos_of_nonneg hc3 (pow_nonneg hge 3)
      have hx4 := mul_nonpos_of_nonpos_of_nonneg hc4 (pow_nonneg hge 4)
      have hx5 := mul_nonpos_of_nonpos_of_nonneg hc5 (pow_nonneg hge 5)
      have hx6 := mul_nonpos_of_nonpos_of_nonneg hc6 (pow_nonneg hge 6)
      linarith

/-! ## Section 4: Concrete Counterexamples & Disproof of Problem 1.1, Problem 3 (Conjecture) -/

/-- **Concrete Counterexample 1 (Zero Constant Term, Strictly Positive `q(x) = x^2 + x`)**:
    `p(s) = s^3 + 2 s^2 + 10 s + 19` is strictly Hurwitz stable (`2·10 = 20 > 19`),
    `q(x) = x^2 + x` has non-negative coefficients with `q(0) = 0`, yet
    `T_q(p)(s) = 2 s^3 + 6 s^2 + 110 s + 380` is NOT Hurwitz stable (`6·110 = 660 < 760 = 2·380`)
    and in fact possesses a complex root with strictly positive real part `Re(z) > 0`. -/
theorem counterexample_quad_q :
    let p := poly3 1 2 10 19
    let q := X ^ 2 + X
    IsHurwitzPos p ∧ HasNonnegCoeffs q ∧ q ≠ 0 ∧ q.eval 0 = 0 ∧
      coeffMap q p = poly3 2 6 110 380 ∧
      ¬ IsHurwitz (coeffMap q p) ∧
      ∃ z : ℂ, Polynomial.aeval z (coeffMap q p) = 0 ∧ 0 < z.re := by
  intro p q
  have hp : IsHurwitzPos p := by
    rw [isHurwitzPos_iff_deg3 (by norm_num)]
    norm_num
  have hq_nn : HasNonnegCoeffs q := by
    intro k; dsimp only [q]
    rcases k with _ | _ | _ | k <;> simp [coeff_X_pow, coeff_X]
  have hq_ne : q ≠ 0 := by
    intro h0; have := congrArg (fun r => r.coeff 1) h0; simp [q] at this
  have hq0 : q.eval 0 = 0 := by simp [q]
  have hcm : coeffMap q p = poly3 2 6 110 380 := by
    have hnd : p.natDegree = 3 := poly3_natDegree (by norm_num)
    ext k
    rw [coeffMap_coeff, hnd]
    rcases k with _ | _ | _ | _ | k
    · simp [p, q, poly3]; norm_num
    · simp [p, q, poly3]; norm_num
    · simp [p, q, poly3]; norm_num
    · simp [p, q, poly3]; norm_num
    · simp only [show ¬(k + 4 ≤ 3) by omega, ↓reduceIte]
      exact (poly3_coeff_gt 2 6 110 380 k).symm
  have hnot : ¬ IsHurwitz (coeffMap q p) := by
    rw [hcm]
    intro h
    have hpos : IsHurwitzPos (poly3 2 6 110 380) := by
      refine ⟨h, ?_⟩
      rw [Polynomial.leadingCoeff, poly3_natDegree (by norm_num), (poly3_coeff 2 6 110 380).2.2.2]
      norm_num
    have hiff := (isHurwitzPos_iff_deg3 (a₃ := 2) (a₂ := 6) (a₁ := 110) (a₀ := 380) (by norm_num)).mp hpos
    linarith [hiff.2.2.2.2]
  have hrhp : ∃ z : ℂ, Polynomial.aeval z (coeffMap q p) = 0 ∧ 0 < z.re := by
    rw [hcm]
    -- Every root of `2 s^3 + 6 s^2 + 110 s + 380` is either real < -3 or a conjugate pair with Re > 0!
    -- Specifically, since it is a real cubic, it has a real root `r` with `r < -3`, and the
    -- remaining quadratic factor has sum of roots `-3 - r > 0`, so its roots have `Re(z) = (-3 - r)/2 > 0`!
    set P3 := poly3 2 6 110 380
    have hP3_neg : P3.eval (-4) < 0 := by simp [P3, poly3]; norm_num
    have hP3_pos : 0 < P3.eval (-3) := by simp [P3, poly3]; norm_num
    -- Even better: check P3(-4) = 2(-64) + 6(16) + 110(-4) + 380 = -128 + 96 - 440 + 380 = -92 < 0
    -- and P3(-3) = 2(-27) + 6(9) + 110(-3) + 380 = -54 + 54 - 330 + 380 = +50 > 0!
    have hivt := intermediate_value_Icc (by norm_num : (-4 : ℝ) ≤ -3) P3.continuous.continuousOn
    have h0mem : (0 : ℝ) ∈ Set.Icc (P3.eval (-4)) (P3.eval (-3)) := ⟨hP3_neg.le, hP3_pos.le⟩
    rcases hivt h0mem with ⟨r, hrIcc, hr0⟩
    have hr_lt : r < -3 := by
      rcases lt_or_eq_of_le hrIcc.2 with h | rfl
      · exact h
      · linarith
    -- Divide `P3` by `(X - C r)`: `P3 = (X - C r) * (2 X^2 + (6 + 2r) X + (110 + 6r + 2r^2))`
    set b₁ : ℝ := 6 + 2 * r
    set b₀ : ℝ := 110 + 6 * r + 2 * r ^ 2
    have hfac : P3 = (X - C r) * poly2 2 b₁ b₀ := by
      have hr_eq : 2 * r ^ 3 + 6 * r ^ 2 + 110 * r + 380 = 0 := by
        simpa [P3, poly3] using hr0
      have hdiff : P3 - (X - C r) * poly2 2 b₁ b₀ = C (2 * r ^ 3 + 6 * r ^ 2 + 110 * r + 380) := by
        unfold P3 poly3 poly2
        dsimp only [b₁, b₀]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      exact sub_eq_zero.mp (by rw [hdiff, hr_eq, map_zero])
    -- The quadratic `2 X^2 + b₁ X + b₀` has `b₁ = 6 + 2r < 0` and discriminant `b₁^2 - 8 b₀ < 0`
    -- (or simply sum of its two complex roots is `-b₁/2 = -(3+r) > 0`, so at least one has `Re > 0`!).
    have hb₁_neg : b₁ < 0 := by dsimp only [b₁]; linarith
    have hQ_nd : (poly2 2 b₁ b₀).natDegree = 2 := poly2_natDegree (by norm_num)
    have hQ_map_deg : ((poly2 2 b₁ b₀).map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root ((poly2 2 b₁ b₀).map (algebraMap ℝ ℂ)) hQ_map_deg
    have hwa : Polynomial.aeval w (poly2 2 b₁ b₀) = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    -- Note the other root is `w' = -b₁/2 - w`, and `w.re + w'.re = -b₁/2 > 0`!
    set w' : ℂ := ((-b₁ / 2 : ℝ) : ℂ) - w
    have hw'a : Polynomial.aeval w' (poly2 2 b₁ b₀) = 0 := by
      simp only [poly2, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_real_complex] at hwa ⊢
      have hsub : ((2 : ℝ) : ℂ) * w' ^ 2 + (b₁ : ℂ) * w' + (b₀ : ℂ) =
          ((2 : ℝ) : ℂ) * w ^ 2 + (b₁ : ℂ) * w + (b₀ : ℂ) := by
        dsimp only [w']; push_cast; ring
      rw [hsub, hwa]
    have hsum_re : w.re + w'.re = -b₁ / 2 := by
      dsimp only [w']; simp
    have hP3_w : Polynomial.aeval w P3 = 0 := by rw [hfac, map_mul, hwa, mul_zero]
    have hP3_w' : Polynomial.aeval w' P3 = 0 := by rw [hfac, map_mul, hw'a, mul_zero]
    by_cases hwpos : 0 < w.re
    · exact ⟨w, hP3_w, hwpos⟩
    · exact ⟨w', hP3_w', by linarith⟩
  exact ⟨hp, hq_nn, hq_ne, hq0, hcm, hnot, hrhp⟩

/-- **Concrete Counterexample 2 (Degree-1 Affine `q(x) = x + 2`, Strictly Positive Coefficients)**:
    `p(s) = 10 s^3 + 20 s^2 + 20 s + 39` is strictly Hurwitz (`20·20 = 400 > 390`), yet
    `T_{x+2}(p)(s) = 12 s^3 + 22 s^2 + 22 s + 41` fails Hurwitz (`22·22 = 484 < 492 = 12·41`). -/
theorem counterexample_linear_q :
    let p := poly3 10 20 20 39
    let q := X + C 2
    IsHurwitzPos p ∧ HasNonnegCoeffs q ∧ q ≠ 0 ∧
      coeffMap q p = poly3 12 22 22 41 ∧ ¬ IsHurwitz (coeffMap q p) := by
  intro p q
  have hp : IsHurwitzPos p := by rw [isHurwitzPos_iff_deg3 (by norm_num)]; norm_num
  have hq_nn : HasNonnegCoeffs q := fun k => by rcases k with _ | _ | k <;> simp [q, coeff_X]
  have hq_ne : q ≠ 0 := (monic_X_add_C 2).ne_zero
  have hcm : coeffMap q p = poly3 12 22 22 41 := by
    have hnd : p.natDegree = 3 := poly3_natDegree (by norm_num)
    ext k; rw [coeffMap_coeff, hnd]
    rcases k with _ | _ | _ | _ | k
    · simp [p, q, poly3]; norm_num
    · simp [p, q, poly3]; norm_num
    · simp [p, q, poly3]; norm_num
    · simp [p, q, poly3]; norm_num
    · simp only [show ¬(k + 4 ≤ 3) by omega, ↓reduceIte]
      exact (poly3_coeff_gt 12 22 22 41 k).symm
  have hnot : ¬ IsHurwitz (coeffMap q p) := by
    rw [hcm]; intro h
    have hpos : IsHurwitzPos (poly3 12 22 22 41) := ⟨h, by
      rw [Polynomial.leadingCoeff, poly3_natDegree (by norm_num), (poly3_coeff 12 22 22 41).2.2.2]
      norm_num⟩
    have hiff := (isHurwitzPos_iff_deg3 (a₃ := 12) (a₂ := 22) (a₁ := 22) (a₀ := 41) (by norm_num)).mp hpos
    linarith [hiff.2.2.2.2]
  exact ⟨hp, hq_nn, hq_ne, hcm, hnot⟩

/-- **Complete Disproof of Blondel–Megretski Problem 1.1, Problem 3 (Conjecture)**
    (Fernández-Anaya & Martínez-García, 2004). -/
theorem disproof_blondel_megretski_problem_1_1_conjecture_3 :
    ¬ (∀ (p q : Polynomial ℝ), IsHurwitzPos p → HasNonnegCoeffs q → q ≠ 0 →
        IsHurwitz (coeffMap q p)) := by
  intro hall
  rcases counterexample_quad_q with ⟨hp, hq_nn, hq_ne, _, _, hnot, _⟩
  exact hnot (hall _ _ hp hq_nn hq_ne)

/-! ## Section 5: Lagrange Strict Log-Convexity & Complete Classification for All Degrees `n ≥ 1` -/

/-- Exact symmetric Lagrange identity for polynomials:
    `2 (q(1) q(t^2) - q(t)^2) = ∑_{i, j} c_i c_j (t^j - t^i)^2`. -/
lemma lagrange_poly_identity (q : Polynomial ℝ) (t : ℝ) :
    2 * (q.eval 1 * q.eval (t ^ 2) - q.eval t ^ 2) =
    ∑ i ∈ Finset.range (q.natDegree + 1), ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff i * q.coeff j * (t ^ j - t ^ i) ^ 2 := by
  set S := Finset.range (q.natDegree + 1)
  have hq1 : q.eval 1 = ∑ i ∈ S, q.coeff i := by
    rw [Polynomial.eval_eq_sum_range]; simp [S]
  have hqt : q.eval t = ∑ i ∈ S, q.coeff i * t ^ i := Polynomial.eval_eq_sum_range (p := q) t
  have hqt2 : q.eval (t ^ 2) = ∑ j ∈ S, q.coeff j * t ^ (2 * j) := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul]
  have hsplit : ∀ i j : ℕ,
      q.coeff i * q.coeff j * (t ^ j - t ^ i) ^ 2 =
      (q.coeff i * (q.coeff j * t ^ (2 * j))) + (q.coeff j * (q.coeff i * t ^ (2 * i))) -
      2 * ((q.coeff i * t ^ i) * (q.coeff j * t ^ j)) := fun i j => by
    have hp1 : (t ^ j) ^ 2 = t ^ (2 * j) := by rw [← pow_mul, mul_comm]
    have hp2 : (t ^ i) ^ 2 = t ^ (2 * i) := by rw [← pow_mul, mul_comm]
    have hexp : (t ^ j - t ^ i) ^ 2 = t ^ (2 * j) - 2 * (t ^ i * t ^ j) + t ^ (2 * i) := by
      calc (t ^ j - t ^ i) ^ 2 = (t ^ j) ^ 2 - 2 * (t ^ i * t ^ j) + (t ^ i) ^ 2 := by ring
        _ = t ^ (2 * j) - 2 * (t ^ i * t ^ j) + t ^ (2 * i) := by rw [hp1, hp2]
    rw [hexp]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ i ∈ S, ∑ j ∈ S, q.coeff i * (q.coeff j * t ^ (2 * j)) = q.eval 1 * q.eval (t ^ 2) := by
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hq1, hqt2]
  have hB : ∑ i ∈ S, ∑ j ∈ S, q.coeff j * (q.coeff i * t ^ (2 * i)) = q.eval 1 * q.eval (t ^ 2) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hq1, hqt2]
  have hC : ∑ i ∈ S, ∑ j ∈ S, 2 * ((q.coeff i * t ^ i) * (q.coeff j * t ^ j)) = 2 * q.eval t ^ 2 := by
    trans (2 * ∑ i ∈ S, ∑ j ∈ S, (q.coeff i * t ^ i) * (q.coeff j * t ^ j))
    · simp_rw [Finset.mul_sum]
    · simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← hqt, sq]
  rw [hA, hB, hC]; ring

/-- **Strict Log-Convexity for Non-Monomial Non-Negative Polynomials**:
    Whenever `q ∈ ℝ_{≥0}[x]` has at least two strictly positive coefficients (`c_r, c_m > 0`, `r < m`),
    for every `t > 1` strictly `q(t)^2 < q(1) q(t^2)`. -/
theorem lagrange_nonmonomial_strict {q : Polynomial ℝ} (hq : HasNonnegCoeffs q)
    {r m : ℕ} (hrm : r < m) (hr : 0 < q.coeff r) (hm : 0 < q.coeff m)
    {t : ℝ} (ht : 1 < t) : q.eval t ^ 2 < q.eval 1 * q.eval (t ^ 2) := by
  have hid := lagrange_poly_identity q t
  set S := Finset.range (q.natDegree + 1)
  have hr_mem : r ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hr.ne'))
  have hm_mem : m ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hm.ne'))
  have hterm_nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ q.coeff i * q.coeff j * (t ^ j - t ^ i) ^ 2 :=
    fun i _ j _ => mul_nonneg (mul_nonneg (hq i) (hq j)) (sq_nonneg _)
  have hrow_le : ∑ j ∈ S, q.coeff r * q.coeff j * (t ^ j - t ^ r) ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, q.coeff i * q.coeff j * (t ^ j - t ^ i) ^ 2 :=
    Finset.single_le_sum (fun i hi => Finset.sum_nonneg fun j hj => hterm_nn i hi j hj) hr_mem
  have hcell_le : q.coeff r * q.coeff m * (t ^ m - t ^ r) ^ 2 ≤
      ∑ j ∈ S, q.coeff r * q.coeff j * (t ^ j - t ^ r) ^ 2 :=
    Finset.single_le_sum (fun j hj => hterm_nn r hr_mem j hj) hm_mem
  have hpow_lt : t ^ r < t ^ m := pow_lt_pow_right₀ ht hrm
  have hcell_pos : 0 < q.coeff r * q.coeff m * (t ^ m - t ^ r) ^ 2 :=
    mul_pos (mul_pos hr hm) (sq_pos_of_pos (sub_pos.mpr hpow_lt))
  linarith

/-- Continuity of the `j`-th coefficient of `(X + C δ)^k` in `δ`. -/
private lemma coeff_X_add_C_pow_continuous (k j : ℕ) :
    Continuous (fun δ : ℝ => ((X + C δ) ^ k).coeff j) := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero]; exact continuous_const
  | succ k ih =>
    by_cases hj : j = 0
    · have heq : (fun δ : ℝ => ((X + C δ) ^ (k + 1)).coeff j) =
          fun δ => δ * ((X + C δ) ^ k).coeff j := by
        ext δ; rw [pow_succ', coeff_mul_X_add_C]; simp [hj]
      rw [heq]
      exact continuous_id.mul (ih j)
    · have heq : (fun δ : ℝ => ((X + C δ) ^ (k + 1)).coeff j) =
          fun δ => ((X + C δ) ^ k).coeff (j - 1) + δ * ((X + C δ) ^ k).coeff j := by
        ext δ; rw [pow_succ', coeff_mul_X_add_C]; simp [hj]
      rw [heq]
      exact (ih (j - 1)).add (continuous_id.mul (ih j))

/-- Continuity of the `j`-th coefficient of `p₀ * (X + C δ)^k` in `δ`. -/
private lemma coeff_mul_X_add_C_pow_continuous (p₀ : Polynomial ℝ) (k j : ℕ) :
    Continuous (fun δ : ℝ => (p₀ * (X + C δ) ^ k).coeff j) := by
  have heq : (fun δ : ℝ => (p₀ * (X + C δ) ^ k).coeff j) =
      fun δ => ∑ ij ∈ Finset.antidiagonal j, p₀.coeff ij.1 * ((X + C δ) ^ k).coeff ij.2 := by
    ext δ; exact Polynomial.coeff_mul p₀ ((X + C δ) ^ k) j
  rw [heq]
  have hsum_cont : ∀ (s : Finset (ℕ × ℕ)),
      Continuous (fun δ : ℝ => ∑ ij ∈ s, p₀.coeff ij.1 * ((X + C δ) ^ k).coeff ij.2) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ihs =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (coeff_X_add_C_pow_continuous k a.2)).add ihs
  exact hsum_cont _

/-- **Universal All-Degree Necessity Theorem**:
    For EVERY degree `n ≥ 3` and EVERY polynomial `q ∈ ℝ_{≥0}[x]`, if `T_q` maps every degree-`n`
    strictly Hurwitz polynomial to a Hurwitz polynomial, then `q` MUST be a non-constant positive
    monomial `q(x) = c x^m` (`c > 0`, `m ≥ 1`). -/
theorem hurwitz_preserving_implies_monomial_all_deg {n : ℕ} (hn : 3 ≤ n) {q : Polynomial ℝ}
    (hq : HasNonnegCoeffs q)
    (hpres : ∀ p : Polynomial ℝ, IsHurwitzPos p → p.natDegree = n → IsHurwitz (coeffMap q p)) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, 1 ≤ m ∧ q = C c * X ^ m := by
  -- Step 1: `q ≠ 0` (test on `(X + 1)^n`).
  have hq0 : q ≠ 0 := by
    intro h0; subst h0
    have hp : IsHurwitzPos ((X + C 1) ^ n) := isHurwitzPos_pow (isHurwitzPos_X_add_C zero_lt_one) n
    have hnd : ((X + C (1 : ℝ)) ^ n).natDegree = n := by
      rw [Polynomial.natDegree_pow, natDegree_X_add_C, mul_one]
    have hhur := hpres _ hp hnd
    have hcm0 : coeffMap 0 ((X + C (1 : ℝ)) ^ n) = 0 := by
      ext k; rw [coeffMap_coeff]; simp
    exact hhur.1 hcm0
  -- Step 2: `q` cannot be constant (`deg q = 0` gives `c₀ (1 + s + ... + s^n)` violating `Δ₂ > 0`).
  have hdeg_pos : 1 ≤ q.natDegree := by
    by_contra hlt
    have hdeg0 : q.natDegree = 0 := by omega
    set c₀ := q.coeff 0
    have hq_eq : q = C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc₀_pos : 0 < c₀ := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hq0
      rw [Polynomial.leadingCoeff, hdeg0] at this
      exact lt_of_le_of_ne (hq 0) (Ne.symm this)
    have hp : IsHurwitzPos ((X + C 1) ^ n) := isHurwitzPos_pow (isHurwitzPos_X_add_C zero_lt_one) n
    have hnd : ((X + C (1 : ℝ)) ^ n).natDegree = n := by
      rw [Polynomial.natDegree_pow, natDegree_X_add_C, mul_one]
    have hhur := hpres _ hp hnd
    have hcm_nd : (coeffMap q ((X + C 1) ^ n)).natDegree = n := by
      rw [coeffMap_natDegree_eq hq hq0 hp.2, hnd]
    have hcm_lc : 0 < (coeffMap q ((X + C 1) ^ n)).leadingCoeff := by
      rw [coeffMap_leadingCoeff_eq hq hq0 hp.2]
      exact eval_pos_of_hasNonnegCoeffs hq hq0 hp.2
    have htop := hurwitz_top_minor_pos ⟨hhur, hcm_lc⟩ (by omega)
    rw [hcm_nd, coeffMap_coeff, coeffMap_coeff, coeffMap_coeff, coeffMap_coeff, hnd] at htop
    simp only [le_refl, ↓reduceIte, show n - 1 ≤ n by omega, show n - 2 ≤ n by omega,
      show n - 3 ≤ n by omega, hq_eq, eval_C] at htop
    linarith
  -- Step 3: `q` cannot have two distinct indices `r < m` with `q.coeff r > 0` and `q.coeff m > 0`.
  have hunique : ∀ r m : ℕ, r < m → 0 < q.coeff r → 0 < q.coeff m → False := by
    intro r m hrm hr hm
    have hlag : q.eval 2 ^ 2 < q.eval 1 * q.eval 4 := by
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        lagrange_nonmonomial_strict hq hrm hr hm (by norm_num : (1 : ℝ) < 2)
    -- Choose `ε ∈ (0, 4)` such that `q(2)^2 < q(1) * q(4 - ε)` by continuity at `4`.
    have hcont_eps : Continuous (fun ε : ℝ => q.eval 1 * q.eval (4 - ε) - q.eval 2 ^ 2) :=
      (continuous_const.mul (q.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const
    have hpos0 : 0 < q.eval 1 * q.eval (4 - 0) - q.eval 2 ^ 2 := by simpa using sub_pos.mpr hlag
    have hev_eps : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < q.eval 1 * q.eval (4 - ε) - q.eval 2 ^ 2 :=
      hcont_eps.continuousAt.eventually (lt_mem_nhds hpos0)
    rcases Metric.eventually_nhds_iff.mp hev_eps with ⟨ρ₁, hρ₁, hball₁⟩
    set ε : ℝ := min (ρ₁ / 2) 1
    have hε_pos : 0 < ε := lt_min (by linarith) zero_lt_one
    have hε_lt4 : ε < 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε_in : dist ε 0 < ρ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hgap : q.eval 2 ^ 2 < q.eval 1 * q.eval (4 - ε) := sub_pos.mp (hball₁ hε_in)
    -- Build `p₃(X) = X^3 + 2 X^2 + 2 X + (4 - ε)` (strictly Hurwitz!) and `p_δ(X) = p₃(X) (X + δ)^{n-3}`.
    set p₃ : Polynomial ℝ := poly3 1 2 2 (4 - ε)
    have hp₃ : IsHurwitzPos p₃ := by
      rw [isHurwitzPos_iff_deg3 (by norm_num)]
      refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩
    set F : ℝ → ℝ := fun δ =>
      q.eval ((p₃ * (X + C δ) ^ (n - 3)).coeff n) *
        q.eval ((p₃ * (X + C δ) ^ (n - 3)).coeff (n - 3)) -
      q.eval ((p₃ * (X + C δ) ^ (n - 3)).coeff (n - 1)) *
        q.eval ((p₃ * (X + C δ) ^ (n - 3)).coeff (n - 2))
    have hF_cont : Continuous F := by
      dsimp only [F]
      exact ((q.continuous.comp (coeff_mul_X_add_C_pow_continuous p₃ (n - 3) n)).mul
        (q.continuous.comp (coeff_mul_X_add_C_pow_continuous p₃ (n - 3) (n - 3)))).sub
        ((q.continuous.comp (coeff_mul_X_add_C_pow_continuous p₃ (n - 3) (n - 1))).mul
        (q.continuous.comp (coeff_mul_X_add_C_pow_continuous p₃ (n - 3) (n - 2))))
    have hF0 : F 0 = q.eval 1 * q.eval (4 - ε) - q.eval 2 ^ 2 := by
      dsimp only [F]
      have h0p : p₃ * (X + C (0 : ℝ)) ^ (n - 3) = p₃ * X ^ (n - 3) := by simp
      rw [h0p]
      have hcn : (p₃ * X ^ (n - 3)).coeff n = 1 := by
        have h := Polynomial.coeff_mul_X_pow p₃ (n - 3) 3
        rw [show 3 + (n - 3) = n by omega] at h
        rw [h]; exact (poly3_coeff 1 2 2 (4 - ε)).2.2.2
      have hcn1 : (p₃ * X ^ (n - 3)).coeff (n - 1) = 2 := by
        have h := Polynomial.coeff_mul_X_pow p₃ (n - 3) 2
        rw [show 2 + (n - 3) = n - 1 by omega] at h
        rw [h]; exact (poly3_coeff 1 2 2 (4 - ε)).2.2.1
      have hcn2 : (p₃ * X ^ (n - 3)).coeff (n - 2) = 2 := by
        have h := Polynomial.coeff_mul_X_pow p₃ (n - 3) 1
        rw [show 1 + (n - 3) = n - 2 by omega] at h
        rw [h]; exact (poly3_coeff 1 2 2 (4 - ε)).2.1
      have hcn3 : (p₃ * X ^ (n - 3)).coeff (n - 3) = 4 - ε := by
        have h := Polynomial.coeff_mul_X_pow p₃ (n - 3) 0
        rw [show 0 + (n - 3) = n - 3 by omega] at h
        rw [h]; exact (poly3_coeff 1 2 2 (4 - ε)).1
      rw [hcn, hcn1, hcn2, hcn3]; ring
    have hF0_pos : 0 < F 0 := by rw [hF0]; linarith
    rcases Metric.eventually_nhds_iff.mp (hF_cont.continuousAt.eventually (lt_mem_nhds hF0_pos)) with
      ⟨ρ₂, hρ₂, hball₂⟩
    set δ : ℝ := ρ₂ / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hFδ_pos : 0 < F δ := hball₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp only [δ]; linarith)
    set pδ : Polynomial ℝ := p₃ * (X + C δ) ^ (n - 3)
    have hpδ : IsHurwitzPos pδ :=
      isHurwitzPos_mul hp₃ (isHurwitzPos_pow (isHurwitzPos_X_add_C hδ_pos) (n - 3))
    have hpδ_nd : pδ.natDegree = n := by
      have hmon : ((X + C δ) ^ (n - 3)).Monic := (monic_X_add_C δ).pow (n - 3)
      rw [Polynomial.natDegree_mul' (by rw [hmon.leadingCoeff, mul_one]; exact hp₃.2.ne'),
        poly3_natDegree (by norm_num), Polynomial.natDegree_pow, natDegree_X_add_C, mul_one]
      omega
    have hhur := hpres pδ hpδ hpδ_nd
    have hcm_nd : (coeffMap q pδ).natDegree = n := by
      rw [coeffMap_natDegree_eq hq hq0 hpδ.2, hpδ_nd]
    have hcm_lc : 0 < (coeffMap q pδ).leadingCoeff := by
      rw [coeffMap_leadingCoeff_eq hq hq0 hpδ.2]
      exact eval_pos_of_hasNonnegCoeffs hq hq0 hpδ.2
    have htop := hurwitz_top_minor_pos ⟨hhur, hcm_lc⟩ (by omega)
    rw [hcm_nd, coeffMap_coeff, coeffMap_coeff, coeffMap_coeff, coeffMap_coeff, hpδ_nd] at htop
    simp only [le_refl, ↓reduceIte, show n - 1 ≤ n by omega, show n - 2 ≤ n by omega,
      show n - 3 ≤ n by omega] at htop
    dsimp only [F, pδ] at hFδ_pos
    linarith
  -- Step 4: Conclude `q = C c * X^m` with `m = q.natDegree ≥ 1` and `c = q.leadingCoeff > 0`.
  set m := q.natDegree
  set c := q.coeff m
  have hc_pos : 0 < c :=
    lt_of_le_of_ne (hq m) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hq0))
  refine ⟨c, hc_pos, m, hdeg_pos, ?_⟩
  ext k
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs with hkm
  · subst hkm; simp [c]
  · rw [mul_zero]
    by_cases hlt : k < m
    · by_contra hne
      have hk_pos : 0 < q.coeff k := lt_of_le_of_ne (hq k) (Ne.symm hne)
      exact hunique k m hlt hk_pos hc_pos
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Complete IFF classification for degree `n = 1`: EVERY nonzero `q ∈ ℝ_{≥0}[x]` preserves Hurwitz stability. -/
theorem hurwitz_preserving_iff_deg1 {q : Polynomial ℝ} (hq : HasNonnegCoeffs q) :
    (∀ p : Polynomial ℝ, IsHurwitzPos p → p.natDegree = 1 → IsHurwitz (coeffMap q p)) ↔ q ≠ 0 := by
  constructor
  · intro hpres h0; subst h0
    have hp := isHurwitzPos_X_add_C zero_lt_one
    have hcm : coeffMap 0 (X + C (1 : ℝ)) = 0 := by ext k; rw [coeffMap_coeff]; simp
    exact (hpres _ hp (natDegree_X_add_C 1)).1 hcm
  · intro hq0 p hp hnd
    have h1 := hurwitz_coeff_pos hp (by omega : 1 ≤ p.natDegree)
    have h0 := hurwitz_coeff_pos hp (Nat.zero_le _)
    have hcm_eq : coeffMap q p = poly1 (q.eval (p.coeff 1)) (q.eval (p.coeff 0)) := by
      ext k; rw [coeffMap_coeff, hnd]
      rcases k with _ | _ | k
      · rw [(poly1_coeff _ _).1]; simp
      · rw [(poly1_coeff _ _).2]; simp
      · simp only [show ¬(k + 2 ≤ 1) by omega, ↓reduceIte]
        exact (poly1_coeff_gt _ _ k).symm
    rw [hcm_eq]
    have hq1 := eval_pos_of_hasNonnegCoeffs hq hq0 h1
    have hq0' := eval_pos_of_hasNonnegCoeffs hq hq0 h0
    exact ((isHurwitzPos_iff_deg1 hq1.ne').mpr ⟨hq1, hq0'⟩).1

/-- Complete IFF classification for degree `n = 2`: EVERY nonzero `q ∈ ℝ_{≥0}[x]` preserves Hurwitz stability. -/
theorem hurwitz_preserving_iff_deg2 {q : Polynomial ℝ} (hq : HasNonnegCoeffs q) :
    (∀ p : Polynomial ℝ, IsHurwitzPos p → p.natDegree = 2 → IsHurwitz (coeffMap q p)) ↔ q ≠ 0 := by
  constructor
  · intro hpres h0; subst h0
    have hp := isHurwitzPos_pow (isHurwitzPos_X_add_C zero_lt_one) 2
    have hnd : ((X + C (1 : ℝ)) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have hcm : coeffMap 0 ((X + C (1 : ℝ)) ^ 2) = 0 := by ext k; rw [coeffMap_coeff]; simp
    exact (hpres _ hp hnd).1 hcm
  · intro hq0 p hp hnd
    have h2 := hurwitz_coeff_pos hp (by omega : 2 ≤ p.natDegree)
    have h1 := hurwitz_coeff_pos hp (by omega : 1 ≤ p.natDegree)
    have h0 := hurwitz_coeff_pos hp (Nat.zero_le _)
    have hcm_eq : coeffMap q p = poly2 (q.eval (p.coeff 2)) (q.eval (p.coeff 1)) (q.eval (p.coeff 0)) := by
      ext k; rw [coeffMap_coeff, hnd]
      rcases k with _ | _ | _ | k
      · rw [(poly2_coeff _ _ _).1]; simp
      · rw [(poly2_coeff _ _ _).2.1]; simp
      · rw [(poly2_coeff _ _ _).2.2]; simp
      · simp only [show ¬(k + 3 ≤ 2) by omega, ↓reduceIte]
        exact (poly2_coeff_gt _ _ _ k).symm
    rw [hcm_eq]
    have hq2 := eval_pos_of_hasNonnegCoeffs hq hq0 h2
    have hq1 := eval_pos_of_hasNonnegCoeffs hq hq0 h1
    have hq0' := eval_pos_of_hasNonnegCoeffs hq hq0 h0
    exact ((isHurwitzPos_iff_deg2 hq2.ne').mpr ⟨hq2, hq1, hq0'⟩).1

/-- **Complete IFF Classification for Degree `n = 3`**:
    `T_q` preserves degree-3 Hurwitz stability iff `q(x) = c x^m` with `c > 0, m ≥ 1`. -/
theorem hurwitz_preserving_iff_deg3 {q : Polynomial ℝ} (hq : HasNonnegCoeffs q) :
    (∀ p : Polynomial ℝ, IsHurwitzPos p → p.natDegree = 3 → IsHurwitz (coeffMap q p)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, 1 ≤ m ∧ q = C c * X ^ m := by
  constructor
  · exact hurwitz_preserving_implies_monomial_all_deg le_rfl hq
  · rintro ⟨c, hc, m, hm, rfl⟩ p hp hnd
    have h3 := hurwitz_coeff_pos hp (by omega : 3 ≤ p.natDegree)
    have h2 := hurwitz_coeff_pos hp (by omega : 2 ≤ p.natDegree)
    have h1 := hurwitz_coeff_pos hp (by omega : 1 ≤ p.natDegree)
    have h0 := hurwitz_coeff_pos hp (Nat.zero_le _)
    have htop := hurwitz_top_minor_pos hp (by omega)
    rw [hnd] at htop
    have hcm_eq : coeffMap (C c * X ^ m) p =
        poly3 (c * p.coeff 3 ^ m) (c * p.coeff 2 ^ m) (c * p.coeff 1 ^ m) (c * p.coeff 0 ^ m) := by
      ext k; rw [coeffMap_coeff, hnd]
      rcases k with _ | _ | _ | _ | k
      · rw [(poly3_coeff _ _ _ _).1]; simp
      · rw [(poly3_coeff _ _ _ _).2.1]; simp
      · rw [(poly3_coeff _ _ _ _).2.2.1]; simp
      · rw [(poly3_coeff _ _ _ _).2.2.2]; simp
      · simp only [show ¬(k + 4 ≤ 3) by omega, ↓reduceIte]
        exact (poly3_coeff_gt _ _ _ _ k).symm
    rw [hcm_eq]
    have hrh_m : (c * p.coeff 3 ^ m) * (c * p.coeff 0 ^ m) <
        (c * p.coeff 2 ^ m) * (c * p.coeff 1 ^ m) := by
      have hpow : (p.coeff 3 * p.coeff 0) ^ m < (p.coeff 2 * p.coeff 1) ^ m :=
        pow_lt_pow_left₀ htop (mul_pos h3 h0).le (by omega)
      rw [mul_pow, mul_pow] at hpow
      have hmul := mul_lt_mul_of_pos_left hpow (pow_pos hc 2)
      linarith
    exact ((isHurwitzPos_iff_deg3 (mul_pos hc (pow_pos h3 m)).ne').mpr
      ⟨mul_pos hc (pow_pos h3 m), mul_pos hc (pow_pos h2 m),
       mul_pos hc (pow_pos h1 m), mul_pos hc (pow_pos h0 m), hrh_m⟩).1

/-- **Complete IFF Classification for Degree `n = 4`**:
    `T_q` preserves degree-4 Hurwitz stability iff `q(x) = c x^m` with `c > 0, m ≥ 1`. -/
theorem hurwitz_preserving_iff_deg4 {q : Polynomial ℝ} (hq : HasNonnegCoeffs q) :
    (∀ p : Polynomial ℝ, IsHurwitzPos p → p.natDegree = 4 → IsHurwitz (coeffMap q p)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, 1 ≤ m ∧ q = C c * X ^ m := by
  constructor
  · exact hurwitz_preserving_implies_monomial_all_deg (by omega) hq
  · rintro ⟨c, hc, m, hm, rfl⟩ p hp hnd
    have hp_eq : p = poly4 (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
      ext k
      rcases k with _ | _ | _ | _ | _ | k
      · exact (poly4_coeff _ _ _ _ _).1.symm
      · exact (poly4_coeff _ _ _ _ _).2.1.symm
      · exact (poly4_coeff _ _ _ _ _).2.2.1.symm
      · exact (poly4_coeff _ _ _ _ _).2.2.2.1.symm
      · exact (poly4_coeff _ _ _ _ _).2.2.2.2.symm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact (poly4_coeff_gt _ _ _ _ _ k).symm
    have ha4_ne : p.coeff 4 ≠ 0 := (hurwitz_coeff_pos hp (by omega)).ne'
    have hiff := (isHurwitzPos_iff_deg4 ha4_ne).mp (by rwa [← hp_eq])
    rcases hiff with ⟨h4, h3, h2, h1, h0, hrh⟩
    have hcm_eq : coeffMap (C c * X ^ m) p =
        poly4 (c * p.coeff 4 ^ m) (c * p.coeff 3 ^ m) (c * p.coeff 2 ^ m)
              (c * p.coeff 1 ^ m) (c * p.coeff 0 ^ m) := by
      ext k; rw [coeffMap_coeff, hnd]
      rcases k with _ | _ | _ | _ | _ | k
      · rw [(poly4_coeff _ _ _ _ _).1]; simp
      · rw [(poly4_coeff _ _ _ _ _).2.1]; simp
      · rw [(poly4_coeff _ _ _ _ _).2.2.1]; simp
      · rw [(poly4_coeff _ _ _ _ _).2.2.2.1]; simp
      · rw [(poly4_coeff _ _ _ _ _).2.2.2.2]; simp
      · simp only [show ¬(k + 5 ≤ 4) by omega, ↓reduceIte]
        exact (poly4_coeff_gt _ _ _ _ _ k).symm
    rw [hcm_eq]
    -- Normalized ratios `u = a₄ a₁ / (a₃ a₂)`, `v = a₃ a₀ / (a₂ a₁)` satisfy `u, v > 0` and `u + v < 1`,
    -- hence `u^m + v^m ≤ u + v < 1` for all `m ≥ 1`!
    set u := p.coeff 4 * p.coeff 1 / (p.coeff 3 * p.coeff 2)
    set v := p.coeff 3 * p.coeff 0 / (p.coeff 2 * p.coeff 1)
    have hu_pos : 0 < u := div_pos (mul_pos h4 h1) (mul_pos h3 h2)
    have hv_pos : 0 < v := div_pos (mul_pos h3 h0) (mul_pos h2 h1)
    have huv_lt : u + v < 1 := by
      have hden : 0 < p.coeff 3 * p.coeff 2 * p.coeff 1 := by positivity
      have heq : (u + v) * (p.coeff 3 * p.coeff 2 * p.coeff 1) =
          p.coeff 4 * p.coeff 1 ^ 2 + p.coeff 3 ^ 2 * p.coeff 0 := by
        dsimp only [u, v]; field_simp [h3.ne', h2.ne', h1.ne']
      nlinarith
    have hu_le1 : u ≤ 1 := by linarith
    have hv_le1 : v ≤ 1 := by linarith
    have hum_le : u ^ m ≤ u := by
      calc u ^ m ≤ u ^ 1 := pow_le_pow_of_le_one hu_pos.le hu_le1 hm
        _ = u := pow_one u
    have hvm_le : v ^ m ≤ v := by
      calc v ^ m ≤ v ^ 1 := pow_le_pow_of_le_one hv_pos.le hv_le1 hm
        _ = v := pow_one v
    have huvm_lt : u ^ m + v ^ m < 1 := by linarith
    have hrh_m : (c * p.coeff 4 ^ m) * (c * p.coeff 1 ^ m) ^ 2 +
        (c * p.coeff 3 ^ m) ^ 2 * (c * p.coeff 0 ^ m) <
        (c * p.coeff 3 ^ m) * (c * p.coeff 2 ^ m) * (c * p.coeff 1 ^ m) := by
      have hden : 0 < c ^ 3 * (p.coeff 3 ^ m * p.coeff 2 ^ m * p.coeff 1 ^ m) := by positivity
      have heq : (u ^ m + v ^ m) * (c ^ 3 * (p.coeff 3 ^ m * p.coeff 2 ^ m * p.coeff 1 ^ m)) =
          (c * p.coeff 4 ^ m) * (c * p.coeff 1 ^ m) ^ 2 +
          (c * p.coeff 3 ^ m) ^ 2 * (c * p.coeff 0 ^ m) := by
        dsimp only [u, v]
        rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp [(pow_pos h3 m).ne', (pow_pos h2 m).ne', (pow_pos h1 m).ne']
      have hmul := mul_lt_mul_of_pos_right huvm_lt hden
      rw [heq, one_mul] at hmul
      linarith
    exact ((isHurwitzPos_iff_deg4 (mul_pos hc (pow_pos h4 m)).ne').mpr
      ⟨mul_pos hc (pow_pos h4 m), mul_pos hc (pow_pos h3 m), mul_pos hc (pow_pos h2 m),
       mul_pos hc (pow_pos h1 m), mul_pos hc (pow_pos h0 m), hrh_m⟩).1

/-! ## Section 6: Discrete-Time Schur Stability Fails Even for Positive Monomials (`m ≥ 2`) -/

/-- **Discrete-Time Schur Disproof Even for Monomials**:
    `p(z) = 3 z^2 + 4 z + 2` is strictly Schur stable (every root has `‖z‖^2 = 2/3 < 1`),
    yet for EVERY monomial `q(x) = c x^m` with `c > 0` and `m ≥ 2`, `T_q(p)` has an explicit
    real root `r < -1` and is therefore NOT Schur stable! -/
theorem schur_monomial_fails_all_powers :
    let p := poly2 3 4 2
    IsSchurPos p ∧
    ∀ (c : ℝ), 0 < c → ∀ (m : ℕ), 2 ≤ m →
      ¬ IsSchur (coeffMap (C c * X ^ m) p) := by
  intro p
  have hp_nd : p.natDegree = 2 := poly2_natDegree (by norm_num)
  have hp_lc : p.leadingCoeff = 3 := by rw [Polynomial.leadingCoeff, hp_nd, (poly2_coeff 3 4 2).2.2]
  have hp_schur : IsSchurPos p := by
    refine ⟨⟨fun h => by rw [h, leadingCoeff_zero] at hp_lc; norm_num at hp_lc, fun z hz => ?_⟩,
      by rw [hp_lc]; norm_num⟩
    simp only [p, poly2, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_real_complex] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at hre him
    have hns : Complex.normSq z = 2 / 3 := by
      have him' : z.im * (6 * z.re + 4) = 0 := by linarith
      rcases mul_eq_zero.mp him' with hy | hx
      · -- Real root impossible since `3 x^2 + 4 x + 2 = 3(x + 2/3)^2 + 2/3 ≥ 2/3 > 0`!
        rw [hy] at hre; nlinarith [sq_nonneg (3 * z.re + 2)]
      · -- Complex conjugate root: `z.re = -2/3`, hence `3(4/9 - y^2) - 8/3 + 2 = 0 ⇒ y^2 = 2/9`,
        -- so `normSq z = 4/9 + 2/9 = 2/3`!
        rw [Complex.normSq_apply]; nlinarith
    have hnorm_sq : ‖z‖ ^ 2 = 2 / 3 := by rw [Complex.sq_norm, hns]
    nlinarith [norm_nonneg z]
  refine ⟨hp_schur, fun c hc m hm hschur => ?_⟩
  have hcm : coeffMap (C c * X ^ m) p = poly2 (c * 3 ^ m) (c * 4 ^ m) (c * 2 ^ m) := by
    ext k; rw [coeffMap_coeff, hp_nd]
    rcases k with _ | _ | _ | k
    · rw [(poly2_coeff (c * 3 ^ m) (c * 4 ^ m) (c * 2 ^ m)).1,
        show p.coeff 0 = 2 from (poly2_coeff 3 4 2).1]; simp
    · rw [(poly2_coeff (c * 3 ^ m) (c * 4 ^ m) (c * 2 ^ m)).2.1,
        show p.coeff 1 = 4 from (poly2_coeff 3 4 2).2.1]; simp
    · rw [(poly2_coeff (c * 3 ^ m) (c * 4 ^ m) (c * 2 ^ m)).2.2,
        show p.coeff 2 = 3 from (poly2_coeff 3 4 2).2.2]; simp
    · simp only [show ¬(k + 3 ≤ 2) by omega, ↓reduceIte]
      exact (poly2_coeff_gt _ _ _ k).symm
  -- Key elementary exponential inequality for `m ≥ 2`: `3^m + 2^m < 4^m`!
  have hexp_lt : (3 : ℝ) ^ m + 2 ^ m < 4 ^ m := by
    have hind : ∀ k : ℕ, (3 : ℝ) ^ (k + 2) + 2 ^ (k + 2) < 4 ^ (k + 2) := fun k => by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h1 : (3 : ℝ) ^ (k + 3) + 2 ^ (k + 3) = 3 * 3 ^ (k + 2) + 2 * 2 ^ (k + 2) := by ring
        have h2 : (4 : ℝ) ^ (k + 3) = 4 * 4 ^ (k + 2) := by ring
        linarith [pow_pos (by norm_num : (0 : ℝ) < 3) (k + 2),
          pow_pos (by norm_num : (0 : ℝ) < 2) (k + 2)]
    have heq : m = (m - 2) + 2 := by omega
    rw [heq]; exact hind (m - 2)
  -- Explicit real root `r = (-4^m - √(16^m - 4·6^m)) / (2·3^m) < -1`!
  set A : ℝ := 3 ^ m
  set B : ℝ := 4 ^ m
  set C₀ : ℝ := 2 ^ m
  have hA : 0 < A := pow_pos (by norm_num) m
  have hB : 0 < B := pow_pos (by norm_num) m
  have hC₀ : 0 < C₀ := pow_pos (by norm_num) m
  have hdisc_pos : 0 < B ^ 2 - 4 * A * C₀ := by
    have hAB : A + C₀ < B := hexp_lt
    nlinarith [sq_nonneg (A - C₀)]
  set r : ℝ := (-B - Real.sqrt (B ^ 2 - 4 * A * C₀)) / (2 * A)
  have hr_root : Polynomial.aeval (r : ℂ) (coeffMap (C c * X ^ m) p) = 0 := by
    rw [hcm, aeval_ofReal_eq, Complex.ofReal_eq_zero]
    simp only [poly2, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hsq : Real.sqrt (B ^ 2 - 4 * A * C₀) ^ 2 = B ^ 2 - 4 * A * C₀ := Real.sq_sqrt hdisc_pos.le
    have hquad : A * r ^ 2 + B * r + C₀ = 0 := by
      have h2A : (2 * A : ℝ) ≠ 0 := by positivity
      have hmul : (2 * A) ^ 2 * (A * r ^ 2 + B * r + C₀) = 0 := by
        have hr2 : (2 * A) * r = -B - Real.sqrt (B ^ 2 - 4 * A * C₀) := by
          dsimp only [r]; exact mul_div_cancel₀ _ h2A
        calc (2 * A) ^ 2 * (A * r ^ 2 + B * r + C₀)
            = A * ((2 * A) * r) ^ 2 + 2 * A * B * ((2 * A) * r) + 4 * A ^ 2 * C₀ := by ring
          _ = A * (-B - Real.sqrt (B ^ 2 - 4 * A * C₀)) ^ 2 +
              2 * A * B * (-B - Real.sqrt (B ^ 2 - 4 * A * C₀)) + 4 * A ^ 2 * C₀ := by rw [hr2]
          _ = A * (Real.sqrt (B ^ 2 - 4 * A * C₀) ^ 2 - (B ^ 2 - 4 * A * C₀)) := by ring
          _ = 0 := by rw [hsq, sub_self, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2A)
    calc c * A * r ^ 2 + c * B * r + c * C₀ = c * (A * r ^ 2 + B * r + C₀) := by ring
      _ = 0 := by rw [hquad, mul_zero]
  have hr_lt_neg1 : r < -1 := by
    dsimp only [r]
    rw [div_lt_iff₀ (by linarith : 0 < 2 * A)]
    have hsqrt_gt : 2 * A - B < Real.sqrt (B ^ 2 - 4 * A * C₀) := by
      by_cases h2A : 2 * A - B ≤ 0
      · exact lt_of_le_of_lt h2A (Real.sqrt_pos.mpr hdisc_pos)
      · push Not at h2A
        rw [← Real.sqrt_sq h2A.le]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        have hAB : A + C₀ < B := hexp_lt
        nlinarith
    linarith
  have hnorm_lt := hschur.2 (r : ℂ) hr_root
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hnorm_lt
  linarith

/-! ## Section 7: Problem 1.1 (Problems 1 & 2) — `SPR_0` Rational Composition & Degree Divisibility -/

/-- A rational transfer function `H(s) = P(s) / Q(s)` is strictly positive real of relative degree 0
    (`SPR_0`) if `deg P = deg Q ≥ 1`, leading ratio `P.lc / Q.lc > 0`, and for all `Re(z) ≥ 0`,
    `Q(z) ≠ 0` and `Re(P(z) / Q(z)) > 0`. -/
def IsSPR0 (P Q : Polynomial ℝ) : Prop :=
  1 ≤ Q.natDegree ∧ P.natDegree = Q.natDegree ∧
  0 < P.leadingCoeff / Q.leadingCoeff ∧
  ∀ z : ℂ, 0 ≤ z.re →
    Polynomial.aeval z Q ≠ 0 ∧ 0 < (Polynomial.aeval z P / Polynomial.aeval z Q).re

/-- Cleared-denominator numerator of the rational composition `p(P(s) / Q(s))`:
    `polyRatComp p P Q = Q(s)^n p(P(s)/Q(s)) = ∑_{j=0}^n a_j P(s)^j Q(s)^{n-j}`. -/
noncomputable def polyRatComp (p P Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * P ^ j * Q ^ (p.natDegree - j)

/-- Helper: top coefficient of `polyRatComp p P Q` at degree `p.natDegree * Q.natDegree`. -/
lemma polyRatComp_top_coeff {p P Q : Polynomial ℝ} (hPQ : P.natDegree = Q.natDegree)
    (hQ0 : Q ≠ 0) :
    (polyRatComp p P Q).coeff (p.natDegree * Q.natDegree) =
      Q.leadingCoeff ^ p.natDegree * p.eval (P.leadingCoeff / Q.leadingCoeff) := by
  have hQlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  unfold polyRatComp
  rw [coeff_finset_sum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have hdeg_le : (P ^ j * Q ^ (p.natDegree - j)).natDegree ≤ p.natDegree * Q.natDegree := by
    calc (P ^ j * Q ^ (p.natDegree - j)).natDegree
        ≤ (P ^ j).natDegree + (Q ^ (p.natDegree - j)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ j * P.natDegree + (p.natDegree - j) * Q.natDegree :=
            add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
      _ = p.natDegree * Q.natDegree := by rw [hPQ, ← add_mul, Nat.add_sub_of_le hj]
  have hcoeff_prod : (P ^ j * Q ^ (p.natDegree - j)).coeff (p.natDegree * Q.natDegree) =
      P.leadingCoeff ^ j * Q.leadingCoeff ^ (p.natDegree - j) := by
    have hP_le : (P ^ j).natDegree ≤ j * Q.natDegree := by
      rw [← hPQ]; exact Polynomial.natDegree_pow_le
    have hQ_le : (Q ^ (p.natDegree - j)).natDegree ≤ (p.natDegree - j) * Q.natDegree :=
      Polynomial.natDegree_pow_le
    have hsum_deg : j * Q.natDegree + (p.natDegree - j) * Q.natDegree = p.natDegree * Q.natDegree := by
      rw [← add_mul, Nat.add_sub_of_le hj]
    rw [← hsum_deg, coeff_mul_of_natDegree_le hP_le hQ_le]
    have hP_top : (P ^ j).coeff (j * Q.natDegree) = P.leadingCoeff ^ j := by
      rw [← hPQ]; exact coeff_pow_natDegree_mul P j
    have hQ_top : (Q ^ (p.natDegree - j)).coeff ((p.natDegree - j) * Q.natDegree) =
        Q.leadingCoeff ^ (p.natDegree - j) := coeff_pow_natDegree_mul Q (p.natDegree - j)
    rw [hP_top, hQ_top]
  rw [mul_assoc, coeff_C_mul, hcoeff_prod, div_pow]
  have hpow_split : Q.leadingCoeff ^ p.natDegree =
      Q.leadingCoeff ^ j * Q.leadingCoeff ^ (p.natDegree - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hpow_split]
  field_simp [pow_ne_zero j hQlc]
  where
    coeff_pow_natDegree_mul (R : Polynomial ℝ) (m : ℕ) :
        (R ^ m).coeff (m * R.natDegree) = R.leadingCoeff ^ m := by
      by_cases hR : R = 0
      · subst hR
        cases m with
        | zero => simp [Polynomial.coeff_one]
        | succ m => simp
      · have hnd : (R ^ m).natDegree = m * R.natDegree := by rw [Polynomial.natDegree_pow]
        rw [← hnd, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
    coeff_mul_of_natDegree_le {f g : Polynomial ℝ} {a b : ℕ}
        (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
        (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_single (a, b) ?_ ?_
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : a < x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1), zero_mul]
        · have h2 : b < x.2 := by
            rcases x with ⟨x1, x2⟩
            have hneq : x1 ≠ a ∨ x2 ≠ b := by
              by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
            dsimp only at hx h1 ⊢; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg h2), mul_zero]
      · intro hnot
        have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.mpr rfl
        exact absurd hmem hnot

/-- **Problem 1.1 (Problems 1 & 2) — `SPR_0` Rational Composition Preserves Hurwitz Stability**:
    Composing ANY strictly Hurwitz polynomial `p` (`deg p = n ≥ 1`) with ANY `SPR_0` rational
    function `H(s) = P(s)/Q(s)` (`deg P = deg Q = k ≥ 1`) yields a strictly Hurwitz numerator
    `polyRatComp p P Q` of exact degree `n · k`. -/
theorem spr0_composition_preserves_hurwitz {p P Q : Polynomial ℝ}
    (hp : IsHurwitzPos p) (hspr : IsSPR0 P Q) :
    IsHurwitz (polyRatComp p P Q) ∧ (polyRatComp p P Q).natDegree = p.natDegree * Q.natDegree := by
  rcases hspr with ⟨hQdeg, hPQ, hratio, hre_pos⟩
  have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hQdeg; omega
  have hQlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hp_nonneg : HasNonnegCoeffs p := fun k => by
    by_cases hk : k ≤ p.natDegree
    · exact (hurwitz_coeff_pos hp hk).le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
  have htop_ne : (polyRatComp p P Q).coeff (p.natDegree * Q.natDegree) ≠ 0 := by
    rw [polyRatComp_top_coeff hPQ hQ0]
    exact mul_ne_zero (pow_ne_zero _ hQlc) (eval_pos_of_hasNonnegCoeffs hp_nonneg hp.1.1 hratio).ne'
  have hdeg_le : (polyRatComp p P Q).natDegree ≤ p.natDegree * Q.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    unfold polyRatComp
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [mul_assoc, coeff_C_mul]
    have hdj : (P ^ j * Q ^ (p.natDegree - j)).natDegree < k := by
      calc (P ^ j * Q ^ (p.natDegree - j)).natDegree
          ≤ (P ^ j).natDegree + (Q ^ (p.natDegree - j)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ j * P.natDegree + (p.natDegree - j) * Q.natDegree :=
              add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
        _ = p.natDegree * Q.natDegree := by rw [hPQ, ← add_mul, Nat.add_sub_of_le hj]
        _ < k := hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdj, mul_zero]
  have hdeg_eq : (polyRatComp p P Q).natDegree = p.natDegree * Q.natDegree :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero htop_ne)
  have hne : polyRatComp p P Q ≠ 0 := fun h0 => by rw [h0, coeff_zero] at htop_ne; exact htop_ne rfl
  refine ⟨⟨hne, fun z hz => ?_⟩, hdeg_eq⟩
  by_contra hge
  push Not at hge
  obtain ⟨hQz, hre_w⟩ := hre_pos z hge
  set w : ℂ := Polynomial.aeval z P / Polynomial.aeval z Q
  have hcomp_eval : Polynomial.aeval z (polyRatComp p P Q) =
      Polynomial.aeval z Q ^ p.natDegree * Polynomial.aeval w p := by
    unfold polyRatComp
    rw [map_sum]
    nth_rw 2 [Polynomial.aeval_def]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    simp only [map_mul, map_pow, aeval_C, algebraMap_real_complex]
    dsimp only [w]
    rw [div_pow]
    have hpow_split : Polynomial.aeval z Q ^ p.natDegree =
        Polynomial.aeval z Q ^ j * Polynomial.aeval z Q ^ (p.natDegree - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [hpow_split]
    field_simp [pow_ne_zero j hQz]
  rw [hcomp_eval, mul_eq_zero] at hz
  have hwp : Polynomial.aeval w p = 0 := hz.resolve_left (pow_ne_zero _ hQz)
  have hre_neg : w.re < 0 := hp.1.2 w hwp
  linarith

/-- Degree-divisibility obstruction for Problem 1.1 (Problems 1 & 2): the denominator degree
    of an `SPR_0` substitution `H(s) = P(s)/Q(s)` divides the composite degree. -/
theorem composition_degree_divides {p P Q : Polynomial ℝ}
    (hp : IsHurwitzPos p) (hspr : IsSPR0 P Q) :
    Q.natDegree ∣ (polyRatComp p P Q).natDegree := by
  rw [(spr0_composition_preserves_hurwitz hp hspr).2]
  exact dvd_mul_left Q.natDegree p.natDegree

/-- Concrete verified `SPR_0` rational transfer function `H(s) = (s + 2) / (s + 1)`. -/
theorem spr0_example_shift : IsSPR0 (X + C 2) (X + C 1) := by
  refine ⟨by rw [natDegree_X_add_C], by rw [natDegree_X_add_C, natDegree_X_add_C],
    by rw [(monic_X_add_C 2).leadingCoeff, (monic_X_add_C 1).leadingCoeff]; norm_num,
    fun z hz => ?_⟩
  simp only [map_add, aeval_X, aeval_C, algebraMap_real_complex, Complex.ofReal_ofNat, Complex.ofReal_one]
  have hQne : z + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre; linarith
  refine ⟨hQne, ?_⟩
  rw [Complex.div_re, ← add_div]
  have hns : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr hQne
  have hnum : 0 < (z + 2).re * (z + 1).re + (z + 2).im * (z + 1).im := by
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.one_re, Complex.one_im, add_zero]
    nlinarith [sq_nonneg z.im]
  exact div_pos hnum hns

end HurwitzCoefficientMaps
