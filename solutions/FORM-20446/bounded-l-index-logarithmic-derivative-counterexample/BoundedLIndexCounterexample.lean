import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Simultaneous Resolution of Problem 5 (Conjecture 2) and Problem 6 of Skaskiv (2018)

Reference: O. B. Skaskiv, *Progress in the open problems in theory of functions of bounded index*,
Matematychni Studii **49**(1) (2018), 109–112, `doi:10.15330/ms.49.1.109-112`
(originally posed in Bandura–Skaskiv, *Mat. Stud.* **43**(1), 2015, Problem 7 / Conjecture 2,
and Bandura–Skaskiv, *Ukrain. Mat. J.* **69**(3), 2017, Problem 3).

## Main Results

We construct an explicit entire function `F : ℂ → ℂ` (the Jacobi theta infinite product with
simple zeros exactly on the Gaussian integer lattice `ℤ + iℤ`) and an explicit continuous positive
weight `L ∈ Q = Q₁¹` (`1 ≤ L(z) ≤ 10` everywhere, `L(z) = 10` on `|Im z| ≤ 3/2`, `L(z) = 1` on
`|Im z| ≥ 2`) such that:

1. **Refutation of Problem 5 / Conjecture 2 (`problem5_conjecture2_disproved`):**
   - `F` is entire and not identically zero, `L ∈ Q`.
   - At `r₁ = 4/5`, `ℂ \ G_{4/5}(F)` is nonempty (in fact contains the whole horizontal line
     `ℝ + (i/2)`) and there exists `P > 0` with `|F'(z)| / (|F(z)| L(z)) ≤ P` for all
     `z ∈ ℂ \ G_{4/5}(F)`.
   - For every `r > 0`, the multiplicity-weighted zero-counting function `n_z(r / L(z), F)` is
     uniformly bounded over `z ∈ ℂ` (in particular, `n_z(1 / (4 L(z)), F) ≤ 1`).
   - Nevertheless, `F` does **not** have bounded `L`-index (`¬ HasBoundedLIndex F L`).

2. **Affirmative Solution of Problem 6 (`problem6_affirmative`):**
   - The threshold `r₀ = sup_{r > 0} r / (2 n(r) λ(r))` satisfies `1/80 ≤ r₀ ≤ 1/4 < 4/5 = r₁`.
   - On `ℂ \ G_{r₁}(F)` we have `|F'(z)| / (|F(z)| L(z)) ≤ P`.
   - For every `0 < r₂ < r₀`, `n(r₂) = 1 ∈ (0, +∞)` and
     `sup_{z ∈ ℂ \ G_{r₂}(F)} |F'(z)| / (|F(z)| L(z)) = +∞`.
-/

open scoped Topology BigOperators
open Filter Set Complex

namespace SkaskivBoundedLIndex

/-! ## Section 1: Exact Textbook Definitions (Skaskiv 2018, n = 1, b = 1) -/

/-- An entire function `F : ℂ → ℂ` has bounded `L`-index (direction `b = 1`) if there exists
`m₀ ∈ ℕ` such that for every `m ∈ ℕ` and every `z ∈ ℂ`,
`‖F⁽ᵐ⁾(z)‖ / (m! L(z)ᵐ) ≤ max_{0 ≤ k ≤ m₀} ‖F⁽ᵏ⁾(z)‖ / (k! L(z)ᵏ)`. -/
def HasBoundedLIndex (F : ℂ → ℂ) (L : ℂ → ℝ) : Prop :=
  ∃ m₀ : ℕ, ∀ (m : ℕ) (z : ℂ),
    ‖iteratedDeriv m F z‖ / ((m.factorial : ℝ) * L z ^ m) ≤
      (Finset.range (m₀ + 1)).sup' (by simp)
        (fun k => ‖iteratedDeriv k F z‖ / ((k.factorial : ℝ) * L z ^ k))

/-- The set of ratios defining `λ(η)` (Skaskiv 2018, p. 109) for `n = 1, b = 1`. -/
def lambdaSet (L : ℂ → ℝ) (η : ℝ) : Set ℝ :=
  {v : ℝ | ∃ z t₁ t₂ : ℂ,
    ‖t₁ - t₂‖ ≤ η / min (L (z + t₁)) (L (z + t₂)) ∧
    v = L (z + t₁) / L (z + t₂)}

/-- `λ(η) = sup_{z, t₁, t₂} { L(z + t₁) / L(z + t₂) : |t₁ - t₂| ≤ η / min(L(z + t₁), L(z + t₂)) }`. -/
noncomputable def lambdaFunc (L : ℂ → ℝ) (η : ℝ) : ℝ :=
  sSup (lambdaSet L η)

/-- Class `Q = Q₁¹`: continuous positive functions `L : ℂ → (0, ∞)` with finite `λ(η)` for all
`η > 0`. -/
def InClassQ (L : ℂ → ℝ) : Prop :=
  Continuous L ∧ (∀ z : ℂ, 0 < L z) ∧ ∀ η : ℝ, 0 < η → BddAbove (lambdaSet L η)

/-- Exceptional set `G_r(F) = ⋃_{z : F(z) = 0} { w ∈ ℂ : |w - z| < r / L(z) }`. -/
def ExceptionalSetG (F : ℂ → ℂ) (L : ℂ → ℝ) (r : ℝ) : Set ℂ :=
  {w : ℂ | ∃ z : ℂ, F z = 0 ∧ ‖w - z‖ < r / L z}

/-- Multiplicity (vanishing order) of a zero `a` of an entire function `F`, defined as the
smallest `k ∈ ℕ` with `F⁽ᵏ⁾(a) ≠ 0` (equals `0` when `F(a) ≠ 0`, and `1` at every simple zero). -/
noncomputable def zeroMultiplicity (F : ℂ → ℂ) (a : ℂ) : ℕ :=
  sInf {k : ℕ | iteratedDeriv k F a ≠ 0}

lemma zeroMultiplicity_eq_zero_of_ne_zero {F : ℂ → ℂ} {a : ℂ} (h : F a ≠ 0) :
    zeroMultiplicity F a = 0 := by
  unfold zeroMultiplicity
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by simpa using h))

lemma zeroMultiplicity_eq_one_of_simple {F : ℂ → ℂ} {a : ℂ}
    (h0 : F a = 0) (h1 : deriv F a ≠ 0) : zeroMultiplicity F a = 1 := by
  unfold zeroMultiplicity
  apply le_antisymm
  · exact Nat.sInf_le (by simpa [iteratedDeriv_one] using h1)
  · apply le_csInf ⟨1, by simpa [iteratedDeriv_one] using h1⟩
    intro k hk
    cases k with
    | zero => exact absurd h0 (by simpa using hk)
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)

/-- Multiplicity-weighted zero-counting function `n_z(r, F) = ∑_{|a - z| ≤ r} ord_a(F)`. -/
noncomputable def zeroCountInDisc (F : ℂ → ℂ) (z : ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ a : ℂ, if ‖a - z‖ ≤ r then zeroMultiplicity F a else 0

/-- The set `{ n_z(r / L(z), F) : z ∈ ℂ }` whose supremum is `n(r)`. -/
def zeroCountSet (F : ℂ → ℂ) (L : ℂ → ℝ) (r : ℝ) : Set ℝ :=
  {v : ℝ | ∃ z : ℂ, v = (zeroCountInDisc F z (r / L z) : ℝ)}

/-- `n(r) = sup_{z ∈ ℂ} n_z(r / L(z), F)`. -/
noncomputable def supZeroCount (F : ℂ → ℂ) (L : ℂ → ℝ) (r : ℝ) : ℝ :=
  sSup (zeroCountSet F L r)

/-- The set `{ r / (2 n(r) λ(r)) : r > 0 }` defining the threshold `r₀` in Problem 6. -/
def r0Set (F : ℂ → ℂ) (L : ℂ → ℝ) : Set ℝ :=
  {v : ℝ | ∃ r : ℝ, 0 < r ∧ v = r / (2 * supZeroCount F L r * lambdaFunc L r)}

/-- `r₀ = sup_{r > 0} r / (2 n(r) λ(r))` (Skaskiv 2018, Problem 6). -/
noncomputable def r0Sup (F : ℂ → ℂ) (L : ℂ → ℝ) : ℝ :=
  sSup (r0Set F L)

/-- The sufficiency direction of Conjecture 2 (Skaskiv 2018, Problem 5) in dimension `n = 1, b = 1`.
Refuting this implication refutes the "if and only if" statement of Conjecture 2. -/
def Conjecture2_1D : Prop :=
  ∀ (F : ℂ → ℂ) (L : ℂ → ℝ),
    Differentiable ℂ F →
    (∃ z : ℂ, F z ≠ 0) →
    InClassQ L →
    ((∃ r > 0, ∃ P > 0, (Set.univ \ ExceptionalSetG F L r).Nonempty ∧
        ∀ z ∉ ExceptionalSetG F L r, ‖deriv F z‖ / (‖F z‖ * L z) ≤ P) ∧
     (∃ r > 0, ∃ ntilde : ℕ, ∀ z : ℂ, zeroCountInDisc F z (r / L z) ≤ ntilde)) →
    HasBoundedLIndex F L

/-- Problem 6 of Skaskiv (2018) ([11, Problem 3]) in dimension `n = 1, b = 1` (with `L ∈ Q`). -/
def Problem6_1D : Prop :=
  ∃ (F : ℂ → ℂ) (L : ℂ → ℝ),
    Differentiable ℂ F ∧
    (∃ z : ℂ, F z ≠ 0) ∧
    InClassQ L ∧
    (∃ r₁ > r0Sup F L, ∃ P > 0, (Set.univ \ ExceptionalSetG F L r₁).Nonempty ∧
      ∀ z ∉ ExceptionalSetG F L r₁, ‖deriv F z‖ / (‖F z‖ * L z) ≤ P) ∧
    (∀ r₂ : ℝ, 0 < r₂ → r₂ < r0Sup F L →
      0 < supZeroCount F L r₂ ∧ BddAbove (zeroCountSet F L r₂) ∧
      ∀ M : ℝ, ∃ z ∉ ExceptionalSetG F L r₂, M < ‖deriv F z‖ / (‖F z‖ * L z))

/-! ## Section 2: The Entire Function `F(z)` (Jacobi Theta Infinite Product) -/

/-- General factor `qTerm z m = exp(-2π(m + 1) + 2π i z)`. -/
noncomputable def qTerm (z : ℂ) (m : ℕ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * ((m : ℂ) + 1)) + 2 * (Real.pi : ℂ) * Complex.I * z)

/-- One-sided infinite product `qProd z = ∏' m, (1 - qTerm z m)`. -/
noncomputable def qProd (z : ℂ) : ℂ :=
  ∏' m : ℕ, (1 - qTerm z m)

/-- The entire counterexample function
`F(z) = sin(π z) · ∏_{m ≥ 1} (1 - e^{-2πm + 2πiz})(1 - e^{-2πm - 2πiz})`. -/
noncomputable def F (z : ℂ) : ℂ :=
  Complex.sin ((Real.pi : ℂ) * z) * qProd z * qProd (-z)

lemma exp_neg_two_pi_lt_half : Real.exp (-2 * Real.pi) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have h2 : Real.exp 1 < Real.exp (2 * Real.pi) :=
    Real.exp_lt_exp.mpr (by linarith [Real.two_le_pi])
  have h3 : (2 : ℝ) < Real.exp (2 * Real.pi) := lt_trans h1 h2
  rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by positivity) h3

lemma exp_neg_two_pi_lt_one : Real.exp (-2 * Real.pi) < 1 :=
  lt_trans exp_neg_two_pi_lt_half (by norm_num)

lemma qTerm_re (z : ℂ) (m : ℕ) :
    (-(2 * (Real.pi : ℂ) * ((m : ℂ) + 1)) + 2 * (Real.pi : ℂ) * Complex.I * z).re =
      -2 * Real.pi * ((m : ℝ) + 1) - 2 * Real.pi * z.im := by
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma norm_qTerm (z : ℂ) (m : ℕ) :
    ‖qTerm z m‖ = Real.exp (-2 * Real.pi * z.im) * (Real.exp (-2 * Real.pi)) ^ (m + 1) := by
  unfold qTerm
  rw [Complex.norm_exp, qTerm_re, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

lemma norm_qTerm_shift_le {M : ℕ} {z : ℂ} (hz : -(M : ℝ) < z.im) (m : ℕ) :
    ‖qTerm z (m + M)‖ ≤ (Real.exp (-2 * Real.pi)) ^ (m + 1) := by
  unfold qTerm
  rw [Complex.norm_exp, qTerm_re, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hpi : 0 < Real.pi := Real.pi_pos
  push_cast
  nlinarith

lemma norm_qTerm_shift_lt_half {M : ℕ} {z : ℂ} (hz : -(M : ℝ) < z.im) (m : ℕ) :
    ‖qTerm z (m + M)‖ < 1 / 2 := by
  have h1 := norm_qTerm_shift_le hz m
  have h2 : (Real.exp (-2 * Real.pi)) ^ (m + 1) ≤ Real.exp (-2 * Real.pi) := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (Real.exp_nonneg _) exp_neg_two_pi_lt_one.le (Nat.succ_pos m)
  linarith [exp_neg_two_pi_lt_half]

lemma one_sub_qTerm_mem_slitPlane {M : ℕ} {z : ℂ} (hz : -(M : ℝ) < z.im) (m : ℕ) :
    1 - qTerm z (m + M) ∈ Complex.slitPlane := by
  left
  have hlt : ‖qTerm z (m + M)‖ < 1 / 2 := norm_qTerm_shift_lt_half hz m
  have hre : (qTerm z (m + M)).re ≤ ‖qTerm z (m + M)‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma norm_one_sub_qTerm_ge_half {M : ℕ} {z : ℂ} (hz : -(M : ℝ) < z.im) (m : ℕ) :
    (1 : ℝ) / 2 ≤ ‖1 - qTerm z (m + M)‖ := by
  have hlt : ‖qTerm z (m + M)‖ < 1 / 2 := norm_qTerm_shift_lt_half hz m
  have htri : ‖(1 : ℂ)‖ - ‖qTerm z (m + M)‖ ≤ ‖1 - qTerm z (m + M)‖ := norm_sub_norm_le 1 _
  rw [norm_one] at htri
  linarith

lemma summable_norm_qTerm_shift (z : ℂ) (M : ℕ) :
    Summable (fun m : ℕ => ‖qTerm z (m + M)‖) := by
  have hgeom : Summable (fun m : ℕ => (Real.exp (-2 * Real.pi)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) exp_neg_two_pi_lt_one
  have hshift : Summable (fun m : ℕ => (Real.exp (-2 * Real.pi)) ^ (m + M + 1)) := by
    have : (fun m : ℕ => (Real.exp (-2 * Real.pi)) ^ (m + M + 1)) =
        fun m => (Real.exp (-2 * Real.pi)) ^ (M + 1) * (Real.exp (-2 * Real.pi)) ^ m := by
      ext m; rw [← pow_add]; ring_nf
    rw [this]
    exact hgeom.mul_left _
  have heq : (fun m : ℕ => ‖qTerm z (m + M)‖) =
      fun m => Real.exp (-2 * Real.pi * z.im) * (Real.exp (-2 * Real.pi)) ^ (m + M + 1) := by
    ext m; exact norm_qTerm z (m + M)
  rw [heq]
  exact hshift.mul_left _

lemma summable_neg_qTerm_shift (z : ℂ) (M : ℕ) :
    Summable (fun m : ℕ => -qTerm z (m + M)) :=
  Summable.of_norm (by simpa only [norm_neg] using summable_norm_qTerm_shift z M)

lemma multipliable_one_sub_qTerm_shift (z : ℂ) (M : ℕ) :
    Multipliable (fun m : ℕ => 1 - qTerm z (m + M)) := by
  have h := Complex.multipliable_one_add_of_summable (summable_neg_qTerm_shift z M)
  simpa only [sub_eq_add_neg] using h

lemma qProd_eq_prod_mul_tail (z : ℂ) (M : ℕ) :
    qProd z = (∏ m ∈ Finset.range M, (1 - qTerm z m)) * ∏' m : ℕ, (1 - qTerm z (m + M)) :=
  (multipliable_one_sub_qTerm_shift z M).prod_mul_tprod_nat_mul'.symm

lemma qProd_eq_zero_mul_shift (z : ℂ) :
    qProd z = (1 - qTerm z 0) * ∏' m : ℕ, (1 - qTerm z (m + 1)) :=
  tprod_eq_zero_mul' (multipliable_one_sub_qTerm_shift z 1)

lemma qTail_eq_cexp_tsum {M : ℕ} {z : ℂ} (hz : -(M : ℝ) < z.im) :
    (∏' m : ℕ, (1 - qTerm z (m + M))) =
      Complex.exp (∑' m : ℕ, Complex.log (1 - qTerm z (m + M))) := by
  symm
  apply Complex.cexp_tsum_eq_tprod
  · intro m
    exact Complex.slitPlane_ne_zero (one_sub_qTerm_mem_slitPlane hz m)
  · have h := Complex.summable_log_one_add_of_summable (summable_neg_qTerm_shift z M)
    simpa only [sub_eq_add_neg] using h

lemma qTail_ne_zero {M : ℕ} {z : ℂ} (hz : -(M : ℝ) < z.im) :
    (∏' m : ℕ, (1 - qTerm z (m + M))) ≠ 0 := by
  rw [qTail_eq_cexp_tsum hz]
  exact Complex.exp_ne_zero _

lemma hasDerivAt_qTerm (z : ℂ) (m : ℕ) :
    HasDerivAt (fun w => qTerm w m) (2 * (Real.pi : ℂ) * Complex.I * qTerm z m) z := by
  unfold qTerm
  have hlin : HasDerivAt
      (fun w : ℂ => -(2 * (Real.pi : ℂ) * ((m : ℂ) + 1)) + 2 * (Real.pi : ℂ) * Complex.I * w)
      (2 * (Real.pi : ℂ) * Complex.I) z := by
    have h1 := (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)
    simpa using h1.const_add (-(2 * (Real.pi : ℂ) * ((m : ℂ) + 1)))
  have hexp := hlin.cexp
  simpa [mul_comm] using hexp

lemma differentiable_qProd : Differentiable ℂ qProd := by
  intro z₀
  let M : ℕ := ⌈|z₀.im|⌉₊ + 1
  let U : Set ℂ := {z : ℂ | -(M : ℝ) < z.im}
  have hz₀_mem : z₀ ∈ U := by
    change -(M : ℝ) < z₀.im
    have h1 : |z₀.im| ≤ (⌈|z₀.im|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : -|z₀.im| ≤ z₀.im := neg_abs_le _
    have hM : (M : ℝ) = (⌈|z₀.im|⌉₊ : ℝ) + 1 := by simp [M]
    linarith
  have h0_mem : (0 : ℂ) ∈ U := by
    change -(M : ℝ) < (0 : ℂ).im
    simp only [Complex.zero_im]
    have : (0 : ℝ) < (M : ℝ) := by positivity
    linarith
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change -(M : ℝ) < (a • x + b • y).im
    change -(M : ℝ) < x.im at hx
    change -(M : ℝ) < y.im at hy
    have him : (a • x + b • y).im = a * x.im + b * y.im := by
      simp [Complex.add_im, Complex.real_smul]
    rw [him]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  let g : ℕ → ℂ → ℂ := fun m z => Complex.log (1 - qTerm z (m + M))
  let g' : ℕ → ℂ → ℂ := fun m z =>
    -(2 * (Real.pi : ℂ) * Complex.I * qTerm z (m + M)) / (1 - qTerm z (m + M))
  let u : ℕ → ℝ := fun m => 4 * Real.pi * (Real.exp (-2 * Real.pi)) ^ (m + 1)
  have hu : Summable u := by
    have hgeom : Summable (fun m : ℕ => (Real.exp (-2 * Real.pi)) ^ m) :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) exp_neg_two_pi_lt_one
    have : u = fun m => (4 * Real.pi * Real.exp (-2 * Real.pi)) * (Real.exp (-2 * Real.pi)) ^ m := by
      ext m; simp only [u, pow_succ]; ring
    rw [this]
    exact hgeom.mul_left _
  have hg : ∀ m y, y ∈ U → HasDerivAt (g m) (g' m y) y := by
    intro m y hy
    have hsub : HasDerivAt (fun w => 1 - qTerm w (m + M))
        (-(2 * (Real.pi : ℂ) * Complex.I * qTerm y (m + M))) y := by
      simpa using (hasDerivAt_qTerm y (m + M)).const_sub 1
    exact hsub.clog (one_sub_qTerm_mem_slitPlane hy m)
  have hg' : ∀ m y, y ∈ U → ‖g' m y‖ ≤ u m := by
    intro m y hy
    simp only [g', u, norm_div, norm_neg, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hnum : ‖qTerm y (m + M)‖ ≤ (Real.exp (-2 * Real.pi)) ^ (m + 1) :=
      norm_qTerm_shift_le hy m
    have hden : (1 : ℝ) / 2 ≤ ‖1 - qTerm y (m + M)‖ := norm_one_sub_qTerm_ge_half hy m
    have hden_pos : 0 < ‖1 - qTerm y (m + M)‖ := by linarith
    rw [div_le_iff₀ hden_pos]
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hpow : 0 ≤ (Real.exp (-2 * Real.pi)) ^ (m + 1) := by positivity
    calc
      2 * Real.pi * ‖qTerm y (m + M)‖
          ≤ 2 * Real.pi * (Real.exp (-2 * Real.pi)) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 4 * Real.pi * (Real.exp (-2 * Real.pi)) ^ (m + 1) * (1 / 2) := by ring
      _ ≤ 4 * Real.pi * (Real.exp (-2 * Real.pi)) ^ (m + 1) * ‖1 - qTerm y (m + M)‖ :=
            mul_le_mul_of_nonneg_left hden (by positivity)
  have hg0 : Summable (fun m => g m 0) := by
    have h := Complex.summable_log_one_add_of_summable (summable_neg_qTerm_shift 0 M)
    simpa only [g, sub_eq_add_neg] using h
  have htsum : HasDerivAt (fun z => ∑' m, g m z) (∑' m, g' m z₀) z₀ :=
    hasDerivAt_tsum_of_isPreconnected hu hU_open hU_conv.isPreconnected hg hg' h0_mem hg0 hz₀_mem
  have htail_diff : DifferentiableAt ℂ (fun z => Complex.exp (∑' m, g m z)) z₀ :=
    htsum.cexp.differentiableAt
  have hfin_diff : DifferentiableAt ℂ (fun z => ∏ m ∈ Finset.range M, (1 - qTerm z m)) z₀ := by
    clear hg hg' hg0 htsum htail_diff
    induction M with
    | zero =>
      simpa using (differentiableAt_const (1 : ℂ) : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) z₀)
    | succ k ih =>
      have heq : (fun z => ∏ m ∈ Finset.range (k + 1), (1 - qTerm z m)) =
          fun z => (∏ m ∈ Finset.range k, (1 - qTerm z m)) * (1 - qTerm z k) := by
        ext z; exact Finset.prod_range_succ _ k
      rw [heq]
      exact ih.mul ((differentiableAt_const 1).sub (hasDerivAt_qTerm z₀ k).differentiableAt)
  have hprod_diff : DifferentiableAt ℂ
      (fun z => (∏ m ∈ Finset.range M, (1 - qTerm z m)) * Complex.exp (∑' m, g m z)) z₀ :=
    hfin_diff.mul htail_diff
  have hev : (fun z => (∏ m ∈ Finset.range M, (1 - qTerm z m)) * Complex.exp (∑' m, g m z))
      =ᶠ[𝓝 z₀] qProd := by
    filter_upwards [hU_open.mem_nhds hz₀_mem] with z hz
    rw [qProd_eq_prod_mul_tail z M, qTail_eq_cexp_tsum hz]
  exact hprod_diff.congr_of_eventuallyEq hev.symm

lemma differentiable_F : Differentiable ℂ F := by
  unfold F
  refine ((Complex.differentiable_sin.comp
    (differentiable_id.const_mul (Real.pi : ℂ))).mul differentiable_qProd).mul ?_
  exact differentiable_qProd.comp differentiable_neg

lemma contDiff_F : ContDiff ℂ ⊤ F := differentiable_F.contDiff

/-! ### Exact Zero Set of `F` -/

lemma qTerm_eq_one_iff (z : ℂ) (m : ℕ) :
    qTerm z m = 1 ↔ ∃ p : ℤ, z = (p : ℂ) - ((m : ℂ) + 1) * Complex.I := by
  unfold qTerm
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ hpi
    calc
      2 * (Real.pi : ℂ) * Complex.I * z
          = (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) * ((m : ℂ) + 1) := by
            linear_combination hp
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) - ((m : ℂ) + 1) * Complex.I) := by
            ring_nf; simp [Complex.I_sq]
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    ring_nf; simp [Complex.I_sq]

lemma qProd_eq_zero_iff (z : ℂ) :
    qProd z = 0 ↔ ∃ p : ℤ, ∃ m : ℕ, z = (p : ℂ) - ((m : ℂ) + 1) * Complex.I := by
  let M : ℕ := ⌈|z.im|⌉₊ + 1
  have hzM : -(M : ℝ) < z.im := by
    have h1 : |z.im| ≤ (⌈|z.im|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : -|z.im| ≤ z.im := neg_abs_le _
    have hM : (M : ℝ) = (⌈|z.im|⌉₊ : ℝ) + 1 := by simp [M]
    linarith
  rw [qProd_eq_prod_mul_tail z M, mul_eq_zero]
  constructor
  · intro h
    rcases h with hfin | htail
    · rw [Finset.prod_eq_zero_iff] at hfin
      rcases hfin with ⟨m, _, hm⟩
      have h1 : qTerm z m = 1 := sub_eq_zero.mp hm |>.symm
      rcases (qTerm_eq_one_iff z m).mp h1 with ⟨p, hp⟩
      exact ⟨p, m, hp⟩
    · exact absurd htail (qTail_ne_zero hzM)
  · rintro ⟨p, m, rfl⟩
    left
    rw [Finset.prod_eq_zero_iff]
    refine ⟨m, Finset.mem_range.mpr ?_, ?_⟩
    · have him : ((p : ℂ) - ((m : ℂ) + 1) * Complex.I).im = -((m : ℝ) + 1) := by
        simp
      have habs : |((p : ℂ) - ((m : ℂ) + 1) * Complex.I).im| = (m : ℝ) + 1 := by
        rw [him, abs_neg, abs_of_pos (by positivity)]
      have hceil : (m : ℝ) + 1 ≤ (⌈|((p : ℂ) - ((m : ℂ) + 1) * Complex.I).im|⌉₊ : ℝ) := by
        rw [← habs]; exact Nat.le_ceil _
      have hm_lt : (m : ℝ) < (M : ℝ) := by
        have hM : (M : ℝ) = (⌈|((p : ℂ) - ((m : ℂ) + 1) * Complex.I).im|⌉₊ : ℝ) + 1 := by
          simp [M]
        linarith
      exact_mod_cast hm_lt
    · rw [sub_eq_zero]
      exact ((qTerm_eq_one_iff _ m).mpr ⟨p, rfl⟩).symm

lemma F_eq_zero_iff (z : ℂ) :
    F z = 0 ↔ ∃ p q : ℤ, z = (p : ℂ) + (q : ℂ) * Complex.I := by
  unfold F
  rw [mul_eq_zero, mul_eq_zero, Complex.sin_eq_zero_iff, qProd_eq_zero_iff, qProd_eq_zero_iff]
  constructor
  · rintro ((⟨p, hp⟩ | ⟨p, m, rfl⟩) | ⟨p, m, hm⟩)
    · refine ⟨p, 0, ?_⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      apply mul_left_cancel₀ hpi
      simpa [mul_comm] using hp
    · refine ⟨p, -((m : ℤ) + 1), ?_⟩
      push_cast; ring
    · refine ⟨-p, (m : ℤ) + 1, ?_⟩
      have : z = -((p : ℂ) - ((m : ℂ) + 1) * Complex.I) := by
        linear_combination -hm
      rw [this]; push_cast; ring
  · rintro ⟨p, q, rfl⟩
    rcases lt_trichotomy q 0 with hneg | rfl | hpos
    · left; right
      refine ⟨p, Int.toNat (-q - 1), ?_⟩
      have hcast : ((Int.toNat (-q - 1) : ℤ) : ℂ) = (-q - 1 : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      push_cast at hcast ⊢
      rw [show ((Int.toNat (-q - 1) : ℕ) : ℂ) = -(q : ℂ) - 1 by exact_mod_cast hcast]
      ring
    · left; left
      refine ⟨p, ?_⟩
      simp [mul_comm]
    · right
      refine ⟨-p, Int.toNat (q - 1), ?_⟩
      have hcast : ((Int.toNat (q - 1) : ℤ) : ℂ) = (q - 1 : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      push_cast at hcast ⊢
      rw [show ((Int.toNat (q - 1) : ℕ) : ℂ) = (q : ℂ) - 1 by exact_mod_cast hcast]
      ring

lemma F_ne_zero_of_re_half (y : ℝ) : F ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
  intro h
  rw [F_eq_zero_iff] at h
  rcases h with ⟨p, q, hpq⟩
  have hre := congrArg Complex.re hpq
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.div_ofNat_re] at hre
  have h2 : (2 * p : ℤ) = 1 := by
    have : (2 * (p : ℝ)) = 1 := by linarith
    exact_mod_cast this
  omega

/-! ### Exact Quasi-Periodicity and Simplicity of Every Zero -/

lemma qTerm_add_one (z : ℂ) (m : ℕ) : qTerm (z + 1) m = qTerm z m := by
  unfold qTerm
  rw [show -(2 * (Real.pi : ℂ) * ((m : ℂ) + 1)) + 2 * (Real.pi : ℂ) * Complex.I * (z + 1) =
      (-(2 * (Real.pi : ℂ) * ((m : ℂ) + 1)) + 2 * (Real.pi : ℂ) * Complex.I * z) +
      2 * (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma qProd_add_one (z : ℂ) : qProd (z + 1) = qProd z := by
  unfold qProd
  congr 1; ext m; rw [qTerm_add_one]

lemma qProd_sub_one (z : ℂ) : qProd (z - 1) = qProd z := by
  have := qProd_add_one (z - 1)
  simpa using this.symm

lemma F_add_one (z : ℂ) : F (z + 1) = -F z := by
  unfold F
  rw [show (Real.pi : ℂ) * (z + 1) = (Real.pi : ℂ) * z + (Real.pi : ℂ) by ring,
    Complex.sin_add_pi, qProd_add_one,
    show -(z + 1) = -z - 1 by ring, qProd_sub_one]
  ring

lemma qTerm_add_I (z : ℂ) (m : ℕ) : qTerm (z + Complex.I) m = qTerm z (m + 1) := by
  unfold qTerm
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma qTerm_neg_add_I_succ (z : ℂ) (m : ℕ) :
    qTerm (-(z + Complex.I)) (m + 1) = qTerm (-z) m := by
  unfold qTerm
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma qTerm_neg_add_I_zero (z : ℂ) :
    qTerm (-(z + Complex.I)) 0 = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) := by
  unfold qTerm
  congr 1
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma sin_add_pi_I_identity (z : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) *
      (1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z)) =
    -Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * z) *
      Complex.sin ((Real.pi : ℂ) * z) *
      (1 - Complex.exp (-(2 * (Real.pi : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * z)) := by
  rw [Complex.sin, Complex.sin]
  have h1 : ((Real.pi : ℂ) * (z + Complex.I)) * Complex.I =
      -(Real.pi : ℂ) + (Real.pi : ℂ) * z * Complex.I := by
    ring_nf; simp [Complex.I_sq]; ring
  have h2 : -((Real.pi : ℂ) * (z + Complex.I)) * Complex.I =
      (Real.pi : ℂ) - (Real.pi : ℂ) * z * Complex.I := by
    ring_nf; simp [Complex.I_sq]; ring
  rw [h1, h2]
  set E := Complex.exp ((Real.pi : ℂ) * z * Complex.I)
  set P := Complex.exp (Real.pi : ℂ)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hP : P ≠ 0 := Complex.exp_ne_zero _
  have hEinv : Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) = E⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hE2inv : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) = (E * E)⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]; congr 1; ring
  have hPinv : Complex.exp (-(Real.pi : ℂ)) = P⁻¹ := Complex.exp_neg _
  have hP2inv : Complex.exp (-(2 * (Real.pi : ℂ))) = (P * P)⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]; congr 1; ring
  have hE2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) = E * E := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
    hPinv, hEinv, hE2inv, hP2inv, hE2]
  field_simp [hE, hP, Complex.I_ne_zero]
  ring

lemma F_add_I (z : ℂ) :
    F (z + Complex.I) =
      -Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * z) * F z := by
  by_cases h0 : 1 - qTerm z 0 = 0
  · have hq : qTerm z 0 = 1 := (sub_eq_zero.mp h0).symm
    rcases (qTerm_eq_one_iff z 0).mp hq with ⟨p, rfl⟩
    have hFz : F ((p : ℂ) - (((0 : ℕ) : ℂ) + 1) * Complex.I) = 0 :=
      (F_eq_zero_iff _).mpr ⟨p, -1, by push_cast; ring⟩
    have hFzI : F ((p : ℂ) - (((0 : ℕ) : ℂ) + 1) * Complex.I + Complex.I) = 0 :=
      (F_eq_zero_iff _).mpr ⟨p, 0, by push_cast; ring⟩
    rw [hFz, hFzI, mul_zero]
  · apply mul_left_cancel₀ h0
    have hqP : (1 - qTerm z 0) * qProd (z + Complex.I) = qProd z := by
      rw [qProd_eq_zero_mul_shift z]
      exact congrArg ((1 - qTerm z 0) * ·) (tprod_congr (fun m => by rw [qTerm_add_I]))
    have hqM : qProd (-(z + Complex.I)) =
        (1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z)) * qProd (-z) := by
      rw [qProd_eq_zero_mul_shift (-(z + Complex.I)), qTerm_neg_add_I_zero]
      exact congrArg ((1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z)) * ·)
        (tprod_congr (fun m => by rw [qTerm_neg_add_I_succ]))
    have hterm0 : qTerm z 0 =
        Complex.exp (-(2 * (Real.pi : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * z) := by
      unfold qTerm; congr 1; push_cast; ring
    unfold F
    calc
      (1 - qTerm z 0) * (Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) *
          qProd (z + Complex.I) * qProd (-(z + Complex.I)))
          = Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) *
              ((1 - qTerm z 0) * qProd (z + Complex.I)) * qProd (-(z + Complex.I)) := by ring
      _ = Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) * qProd z *
            ((1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z)) * qProd (-z)) := by
            rw [hqP, hqM]
      _ = (Complex.sin ((Real.pi : ℂ) * (z + Complex.I)) *
            (1 - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z))) *
            (qProd z * qProd (-z)) := by ring
      _ = (-Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * z) *
            Complex.sin ((Real.pi : ℂ) * z) *
            (1 - Complex.exp (-(2 * (Real.pi : ℂ)) + 2 * (Real.pi : ℂ) * Complex.I * z))) *
            (qProd z * qProd (-z)) := by rw [sin_add_pi_I_identity]
      _ = (1 - qTerm z 0) *
            (-Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * z) *
              (Complex.sin ((Real.pi : ℂ) * z) * qProd z * qProd (-z))) := by
            rw [← hterm0]; ring

lemma F_add_nat_mul_I (z : ℂ) (m : ℕ) :
    F (z + (m : ℂ) * Complex.I) =
      (-1 : ℂ) ^ m *
        Complex.exp ((Real.pi : ℂ) * (m : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z) *
        F z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : z + ((m + 1 : ℕ) : ℂ) * Complex.I = (z + (m : ℂ) * Complex.I) + Complex.I := by
      push_cast; ring
    rw [hstep, F_add_I, ih]
    have hexp :
        Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (z + (m : ℂ) * Complex.I)) *
        Complex.exp ((Real.pi : ℂ) * (m : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z) =
        Complex.exp ((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 -
          2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℕ) : ℂ) * z) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring_nf
      simp [Complex.I_sq]
    calc
      -Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (z + (m : ℂ) * Complex.I)) *
          ((-1 : ℂ) ^ m *
            Complex.exp ((Real.pi : ℂ) * (m : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z) *
            F z)
          = (-1 : ℂ) ^ (m + 1) *
              (Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (z + (m : ℂ) * Complex.I)) *
               Complex.exp ((Real.pi : ℂ) * (m : ℂ) ^ 2 - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z)) *
              F z := by rw [pow_succ]; ring
      _ = (-1 : ℂ) ^ (m + 1) *
            Complex.exp ((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 -
              2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℕ) : ℂ) * z) *
            F z := by rw [hexp]

lemma deriv_F_add_one (z : ℂ) : deriv F (z + 1) = -deriv F z := by
  have h1 : HasDerivAt (fun w => F (w + 1)) (deriv F (z + 1)) z :=
    (differentiable_F (z + 1)).hasDerivAt.comp_add_const z 1
  have h2 : HasDerivAt (fun w => -F w) (-deriv F z) z :=
    (differentiable_F z).hasDerivAt.neg
  have heq : (fun w => F (w + 1)) = (fun w => -F w) := funext F_add_one
  rw [heq] at h1
  exact h1.unique h2

lemma logDeriv_F_add_one (z : ℂ) : deriv F (z + 1) / F (z + 1) = deriv F z / F z := by
  rw [deriv_F_add_one, F_add_one, neg_div_neg_eq]

lemma logDeriv_F_add_int (z : ℂ) (p : ℤ) :
    deriv F (z + (p : ℂ)) / F (z + (p : ℂ)) = deriv F z / F z := by
  induction p using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have heq : z + (((n : ℤ) + 1 : ℤ) : ℂ) = (z + ((n : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [heq, logDeriv_F_add_one, ih]
  | pred n ih =>
    have h := logDeriv_F_add_one (z + ((-(n : ℤ) - 1 : ℤ) : ℂ))
    have heq : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [heq] at h
    rw [← h, ih]

lemma deriv_F_add_I (z : ℂ) :
    deriv F (z + Complex.I) =
      -Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * z) *
        (deriv F z - 2 * (Real.pi : ℂ) * Complex.I * F z) := by
  have h1 : HasDerivAt (fun w => F (w + Complex.I)) (deriv F (z + Complex.I)) z :=
    (differentiable_F (z + Complex.I)).hasDerivAt.comp_add_const z Complex.I
  have hlin : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * w)
      (-(2 * (Real.pi : ℂ) * Complex.I)) z := by
    have ha := (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)
    simpa using ha.const_sub (Real.pi : ℂ)
  have hexp : HasDerivAt
      (fun w : ℂ => -Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * w))
      (2 * (Real.pi : ℂ) * Complex.I *
        Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * z)) z := by
    have h := hlin.cexp.neg
    convert h using 1; ring
  have h2 := hexp.mul (differentiable_F z).hasDerivAt
  have heq : (fun w => F (w + Complex.I)) =
      (fun w => -Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * w) * F w) :=
    funext F_add_I
  rw [heq] at h1
  have hu := h1.unique h2
  rw [hu]; ring

lemma logDeriv_F_add_I {z : ℂ} (hz : F z ≠ 0) :
    deriv F (z + Complex.I) / F (z + Complex.I) =
      deriv F z / F z - 2 * (Real.pi : ℂ) * Complex.I := by
  rw [deriv_F_add_I, F_add_I]
  have hexp : -Complex.exp ((Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * z) ≠ 0 :=
    neg_ne_zero.mpr (Complex.exp_ne_zero _)
  field_simp [hexp, hz]

lemma logDeriv_F_add_nat_mul_I {z : ℂ} (hz : F z ≠ 0) (m : ℕ) :
    deriv F (z + (m : ℂ) * Complex.I) / F (z + (m : ℂ) * Complex.I) =
      deriv F z / F z - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : F (z + (m : ℂ) * Complex.I) ≠ 0 := by
      rw [F_add_nat_mul_I]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)) hz
    rw [show z + ((m + 1 : ℕ) : ℂ) * Complex.I = (z + (m : ℂ) * Complex.I) + Complex.I by
          push_cast; ring,
      logDeriv_F_add_I hne, ih]
    push_cast; ring

lemma qProd_zero_ne_zero : qProd 0 ≠ 0 := by
  intro h
  rw [qProd_eq_zero_iff] at h
  rcases h with ⟨p, m, hm⟩
  have him := congrArg Complex.im hm
  simp only [Complex.zero_im, Complex.sub_im, Complex.intCast_im, Complex.mul_im,
    Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.I_im,
    Complex.add_im, Complex.natCast_im, Complex.one_im, Complex.I_re,
    mul_one, mul_zero, add_zero, zero_sub] at him
  linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]

lemma deriv_F_zero_ne_zero : deriv F 0 ≠ 0 := by
  have hsin : HasDerivAt (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) (Real.pi : ℂ) 0 := by
    have hlin : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
    simpa [Complex.cos_zero] using hlin.csin
  have hq : DifferentiableAt ℂ (fun w : ℂ => qProd w * qProd (-w)) (0 : ℂ) :=
    (differentiable_qProd.mul (differentiable_qProd.comp differentiable_neg)) (0 : ℂ)
  have hF : HasDerivAt F ((Real.pi : ℂ) * (qProd 0 * qProd 0)) 0 := by
    have h1 : HasDerivAt F ((Real.pi : ℂ) * (qProd 0 * qProd (-0)) +
        Complex.sin ((Real.pi : ℂ) * 0) * deriv (fun w => qProd w * qProd (-w)) 0) 0 :=
      (hsin.mul hq.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp [F, mul_assoc])
    simpa [Complex.sin_zero] using h1
  rw [hF.deriv]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero qProd_zero_ne_zero qProd_zero_ne_zero)

lemma deriv_F_ne_zero_of_eq_zero {z : ℂ} (hz : F z = 0) : deriv F z ≠ 0 := by
  rcases (F_eq_zero_iff z).mp hz with ⟨p, q, rfl⟩
  have hstep_p : ∀ p' : ℤ, deriv F (p' : ℂ) ≠ 0 := by
    intro p'
    induction p' using Int.induction_on with
    | zero => simpa using deriv_F_zero_ne_zero
    | succ n ih =>
      have heq : (((n : ℤ) + 1 : ℤ) : ℂ) = ((n : ℤ) : ℂ) + 1 := by push_cast; ring
      rw [heq, deriv_F_add_one]
      exact neg_ne_zero.mpr ih
    | pred n ih =>
      have h := deriv_F_add_one ((-(n : ℤ) - 1 : ℤ) : ℂ)
      have heq : ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 = ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; ring
      rw [heq] at h
      intro h0
      rw [h0, neg_zero] at h
      exact ih h
  clear hz
  induction q using Int.induction_on with
  | zero => simpa using hstep_p p
  | succ n ih =>
    have hzero : F ((p : ℂ) + ((n : ℤ) : ℂ) * Complex.I) = 0 :=
      (F_eq_zero_iff _).mpr ⟨p, (n : ℤ), rfl⟩
    have heq : (p : ℂ) + (((n : ℤ) + 1 : ℤ) : ℂ) * Complex.I =
        ((p : ℂ) + ((n : ℤ) : ℂ) * Complex.I) + Complex.I := by push_cast; ring
    rw [heq, deriv_F_add_I, hzero, mul_zero, sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (by simpa using ih)
  | pred n ih =>
    have hzero : F ((p : ℂ) + ((-(n : ℤ) - 1 : ℤ) : ℂ) * Complex.I) = 0 :=
      (F_eq_zero_iff _).mpr ⟨p, -(n : ℤ) - 1, rfl⟩
    have h := deriv_F_add_I ((p : ℂ) + ((-(n : ℤ) - 1 : ℤ) : ℂ) * Complex.I)
    have heq : (p : ℂ) + ((-(n : ℤ) - 1 : ℤ) : ℂ) * Complex.I + Complex.I =
        (p : ℂ) + ((-(n : ℤ) : ℤ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, hzero, mul_zero, sub_zero] at h
    intro h0
    rw [h0] at h
    simp only [mul_zero, neg_zero] at h
    exact ih (by simpa using h)

lemma zeroMultiplicity_F_eq_one {z : ℂ} (hz : F z = 0) : zeroMultiplicity F z = 1 :=
  zeroMultiplicity_eq_one_of_simple hz (deriv_F_ne_zero_of_eq_zero hz)

/-! ## Section 3: The Continuous Strip Weight `L ∈ Q` -/

/-- Horizontal-strip continuous weight `L(z) = 1 + 9 · min(1, max(0, 4 - 2|Im z|))`.
Satisfies `L(z) = 10` for `|Im z| ≤ 3/2`, `L(z) = 1` for `|Im z| ≥ 2`, and `1 ≤ L(z) ≤ 10`. -/
def L (z : ℂ) : ℝ :=
  1 + 9 * min 1 (max 0 (4 - 2 * |z.im|))

lemma continuous_L : Continuous L := by
  unfold L
  have h1 : Continuous (fun z : ℂ => 4 - 2 * |z.im|) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_im.abs)
  have h2 : Continuous (fun z : ℂ => max (0 : ℝ) (4 - 2 * |z.im|)) :=
    Continuous.max continuous_const h1
  have h3 : Continuous (fun z : ℂ => min (1 : ℝ) (max (0 : ℝ) (4 - 2 * |z.im|))) :=
    Continuous.min continuous_const h2
  exact continuous_const.add (continuous_const.mul h3)

lemma one_le_L (z : ℂ) : 1 ≤ L z := by
  unfold L
  have h : 0 ≤ min (1 : ℝ) (max 0 (4 - 2 * |z.im|)) := le_min zero_le_one (le_max_left _ _)
  linarith

lemma L_le_ten (z : ℂ) : L z ≤ 10 := by
  unfold L
  have h : min (1 : ℝ) (max 0 (4 - 2 * |z.im|)) ≤ 1 := min_le_left _ _
  linarith

lemma L_pos (z : ℂ) : 0 < L z := lt_of_lt_of_le zero_lt_one (one_le_L z)

lemma L_eq_ten {z : ℂ} (hz : |z.im| ≤ 3 / 2) : L z = 10 := by
  unfold L
  have h1 : 1 ≤ 4 - 2 * |z.im| := by linarith
  rw [max_eq_right (by linarith), min_eq_left h1]
  norm_num

lemma L_eq_one {z : ℂ} (hz : 2 ≤ |z.im|) : L z = 1 := by
  unfold L
  have h1 : 4 - 2 * |z.im| ≤ 0 := by linarith
  rw [max_eq_left h1, min_eq_right (by norm_num)]
  norm_num

lemma L_add_int (z : ℂ) (p : ℤ) : L (z + (p : ℂ)) = L z := by
  unfold L
  simp [Complex.add_im]

lemma one_mem_lambdaSet {η : ℝ} (hη : 0 < η) : (1 : ℝ) ∈ lambdaSet L η := by
  refine ⟨0, 0, 0, ?_, ?_⟩
  · simp only [sub_self, norm_zero, add_zero, min_self]
    exact div_nonneg hη.le (L_pos 0).le
  · rw [add_zero, div_self (L_pos 0).ne']

lemma lambdaSet_bddAbove (η : ℝ) : BddAbove (lambdaSet L η) := by
  refine ⟨10, ?_⟩
  rintro v ⟨z, t₁, t₂, _, rfl⟩
  have h1 : L (z + t₁) ≤ 10 := L_le_ten _
  have h2 : 1 ≤ L (z + t₂) := one_le_L _
  exact (div_le_iff₀ (L_pos _)).mpr (by nlinarith)

lemma L_in_class_Q : InClassQ L :=
  ⟨continuous_L, L_pos, fun η _ => lambdaSet_bddAbove η⟩

lemma one_le_lambdaFunc {η : ℝ} (hη : 0 < η) : 1 ≤ lambdaFunc L η :=
  le_csSup (lambdaSet_bddAbove η) (one_mem_lambdaSet hη)

lemma lambdaFunc_le_ten {η : ℝ} (hη : 0 < η) : lambdaFunc L η ≤ 10 := by
  apply csSup_le ⟨1, one_mem_lambdaSet hη⟩
  rintro v ⟨z, t₁, t₂, _, rfl⟩
  exact (div_le_iff₀ (L_pos _)).mpr (by linarith [L_le_ten (z + t₁), one_le_L (z + t₂)])

/-! ## Section 4: Zero-Counting Function `n_z(r, F)` and Sharp Bounds on `r₀` -/

lemma norm_sq_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma gaussian_inj : Function.Injective (fun pq : ℤ × ℤ => (pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.intCast_im,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add] at hre him
  exact Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him)

lemma gaussian_dist_ge_one {p₁ q₁ p₂ q₂ : ℤ} (h : (p₁, q₁) ≠ (p₂, q₂)) :
    (1 : ℝ) ≤ ‖((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - ((p₂ : ℂ) + (q₂ : ℂ) * Complex.I)‖ := by
  have hsq : (1 : ℝ) ≤ ‖((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - ((p₂ : ℂ) + (q₂ : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sq_eq_re_im]
    simp only [Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.I_re, Complex.intCast_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one, zero_add]
    by_cases hp : p₁ = p₂
    · have hq : q₁ ≠ q₂ := fun hq' => h (Prod.ext hp hq')
      have hq1 : (1 : ℝ) ≤ |(q₁ : ℝ) - (q₂ : ℝ)| := by
        have hz : (1 : ℤ) ≤ |q₁ - q₂| := by
          rcases lt_or_gt_of_ne hq with hlt | hgt
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact_mod_cast hz
      have hqsq : (1 : ℝ) ≤ ((q₁ : ℝ) - (q₂ : ℝ)) ^ 2 := by
        rw [← sq_abs]; nlinarith
      nlinarith [sq_nonneg ((p₁ : ℝ) - (p₂ : ℝ))]
    · have hp1 : (1 : ℝ) ≤ |(p₁ : ℝ) - (p₂ : ℝ)| := by
        have hz : (1 : ℤ) ≤ |p₁ - p₂| := by
          rcases lt_or_gt_of_ne hp with hlt | hgt
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact_mod_cast hz
      have hpsq : (1 : ℝ) ≤ ((p₁ : ℝ) - (p₂ : ℝ)) ^ 2 := by
        rw [← sq_abs]; nlinarith
      nlinarith [sq_nonneg ((q₁ : ℝ) - (q₂ : ℝ))]
  nlinarith [norm_nonneg (((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - ((p₂ : ℂ) + (q₂ : ℂ) * Complex.I))]

/-- Explicit finite set of Gaussian integers inside the closed disc `{a : ‖a - z‖ ≤ r}`. -/
noncomputable def zeroFinsetInDisc (z : ℂ) (r : ℝ) : Finset ℂ :=
  let K : ℤ := (⌈max r 0⌉₊ : ℤ) + 2
  ((Finset.Icc (⌊z.re⌋ - K) (⌊z.re⌋ + K) ×ˢ Finset.Icc (⌊z.im⌋ - K) (⌊z.im⌋ + K)).image
    (fun pq : ℤ × ℤ => (pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I)).filter (fun a => ‖a - z‖ ≤ r)

lemma mem_zeroFinsetInDisc_iff (z : ℂ) (r : ℝ) (a : ℂ) :
    a ∈ zeroFinsetInDisc z r ↔ F a = 0 ∧ ‖a - z‖ ≤ r := by
  unfold zeroFinsetInDisc
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨p, q⟩, _, rfl⟩, hdist⟩
    exact ⟨(F_eq_zero_iff _).mpr ⟨p, q, rfl⟩, hdist⟩
  · rintro ⟨hFa, hdist⟩
    rcases (F_eq_zero_iff a).mp hFa with ⟨p, q, rfl⟩
    refine ⟨⟨⟨p, q⟩, ⟨?_, ?_⟩, rfl⟩, hdist⟩
    · have hre_le : |(p : ℝ) - z.re| ≤ r := by
        have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).re| ≤
            ‖(p : ℂ) + (q : ℂ) * Complex.I - z‖ := Complex.abs_re_le_norm _
        simpa [Complex.sub_re, Complex.add_re] using le_trans h1 hdist
      have hfl1 : (⌊z.re⌋ : ℝ) ≤ z.re := Int.floor_le z.re
      have hfl2 : z.re < (⌊z.re⌋ : ℝ) + 1 := Int.lt_floor_add_one z.re
      have hceil : max r 0 ≤ (⌈max r 0⌉₊ : ℝ) := Nat.le_ceil _
      have hr : r ≤ (⌈max r 0⌉₊ : ℝ) := le_trans (le_max_left r 0) hceil
      rw [abs_le] at hre_le
      have hbd1 : ((⌊z.re⌋ - ((⌈max r 0⌉₊ : ℤ) + 2) : ℤ) : ℝ) ≤ (p : ℝ) := by
        push_cast; linarith
      have hbd2 : (p : ℝ) ≤ ((⌊z.re⌋ + ((⌈max r 0⌉₊ : ℤ) + 2) : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast hbd1, by exact_mod_cast hbd2⟩
    · have him_le : |(q : ℝ) - z.im| ≤ r := by
        have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).im| ≤
            ‖(p : ℂ) + (q : ℂ) * Complex.I - z‖ := Complex.abs_im_le_norm _
        simpa [Complex.sub_im, Complex.add_im] using le_trans h1 hdist
      have hfl1 : (⌊z.im⌋ : ℝ) ≤ z.im := Int.floor_le z.im
      have hfl2 : z.im < (⌊z.im⌋ : ℝ) + 1 := Int.lt_floor_add_one z.im
      have hceil : max r 0 ≤ (⌈max r 0⌉₊ : ℝ) := Nat.le_ceil _
      have hr : r ≤ (⌈max r 0⌉₊ : ℝ) := le_trans (le_max_left r 0) hceil
      rw [abs_le] at him_le
      have hbd1 : ((⌊z.im⌋ - ((⌈max r 0⌉₊ : ℤ) + 2) : ℤ) : ℝ) ≤ (q : ℝ) := by
        push_cast; linarith
      have hbd2 : (q : ℝ) ≤ ((⌊z.im⌋ + ((⌈max r 0⌉₊ : ℤ) + 2) : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast hbd1, by exact_mod_cast hbd2⟩

lemma zeroCountInDisc_F_eq_card (z : ℂ) (r : ℝ) :
    zeroCountInDisc F z r = (zeroFinsetInDisc z r).card := by
  unfold zeroCountInDisc
  have hsupp : Function.support (fun a : ℂ => if ‖a - z‖ ≤ r then zeroMultiplicity F a else 0) ⊆
      (zeroFinsetInDisc z r : Set ℂ) := by
    intro a ha
    simp only [Function.mem_support, ne_eq] at ha
    split_ifs at ha with hdist
    · by_cases hFa : F a = 0
      · exact (mem_zeroFinsetInDisc_iff z r a).mpr ⟨hFa, hdist⟩
      · exact absurd (zeroMultiplicity_eq_zero_of_ne_zero hFa) ha
    · exact absurd rfl ha
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc
    ∑ a ∈ zeroFinsetInDisc z r, (if ‖a - z‖ ≤ r then zeroMultiplicity F a else 0)
        = ∑ _a ∈ zeroFinsetInDisc z r, (1 : ℕ) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          rcases (mem_zeroFinsetInDisc_iff z r a).mp ha with ⟨hFa, hdist⟩
          rw [if_pos hdist, zeroMultiplicity_F_eq_one hFa]
    _ = (zeroFinsetInDisc z r).card := by simp

lemma zeroCountInDisc_F_le_box (z : ℂ) (r : ℝ) :
    zeroCountInDisc F z r ≤ (2 * (⌈max r 0⌉₊ + 2) + 1) ^ 2 := by
  rw [zeroCountInDisc_F_eq_card]
  unfold zeroFinsetInDisc
  set K : ℤ := (⌈max r 0⌉₊ : ℤ) + 2
  calc
    (((Finset.Icc (⌊z.re⌋ - K) (⌊z.re⌋ + K) ×ˢ Finset.Icc (⌊z.im⌋ - K) (⌊z.im⌋ + K)).image
        (fun pq : ℤ × ℤ => (pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I)).filter
          (fun a => ‖a - z‖ ≤ r)).card
        ≤ ((Finset.Icc (⌊z.re⌋ - K) (⌊z.re⌋ + K) ×ˢ
            Finset.Icc (⌊z.im⌋ - K) (⌊z.im⌋ + K)).image _).card := Finset.card_filter_le _ _
    _ ≤ (Finset.Icc (⌊z.re⌋ - K) (⌊z.re⌋ + K) ×ˢ
          Finset.Icc (⌊z.im⌋ - K) (⌊z.im⌋ + K)).card := Finset.card_image_le
    _ = (Finset.Icc (⌊z.re⌋ - K) (⌊z.re⌋ + K)).card *
          (Finset.Icc (⌊z.im⌋ - K) (⌊z.im⌋ + K)).card := Finset.card_product _ _
    _ = (2 * (⌈max r 0⌉₊ + 2) + 1) ^ 2 := by
          simp only [Int.card_Icc, sq]
          have h1 : (⌊z.re⌋ + K + 1 - (⌊z.re⌋ - K)).toNat = 2 * (⌈max r 0⌉₊ + 2) + 1 := by
            dsimp [K]; omega
          have h2 : (⌊z.im⌋ + K + 1 - (⌊z.im⌋ - K)).toNat = 2 * (⌈max r 0⌉₊ + 2) + 1 := by
            dsimp [K]; omega
          rw [h1, h2]

lemma zeroCountInDisc_F_mono {z : ℂ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    zeroCountInDisc F z r₁ ≤ zeroCountInDisc F z r₂ := by
  rw [zeroCountInDisc_F_eq_card, zeroCountInDisc_F_eq_card]
  apply Finset.card_le_card
  intro a ha
  rcases (mem_zeroFinsetInDisc_iff z r₁ a).mp ha with ⟨hFa, hd⟩
  exact (mem_zeroFinsetInDisc_iff z r₂ a).mpr ⟨hFa, le_trans hd h⟩

lemma zeroCountSet_bddAbove (r : ℝ) (hr : 0 < r) : BddAbove (zeroCountSet F L r) := by
  refine ⟨((2 * (⌈max r 0⌉₊ + 2) + 1) ^ 2 : ℕ), ?_⟩
  rintro v ⟨z, rfl⟩
  have hdiv : r / L z ≤ r := div_le_self hr.le (one_le_L z)
  have hle : zeroCountInDisc F z (r / L z) ≤ (2 * (⌈max r 0⌉₊ + 2) + 1) ^ 2 :=
    le_trans (zeroCountInDisc_F_mono hdiv) (zeroCountInDisc_F_le_box z r)
  exact_mod_cast hle

lemma zeroCountInDisc_le_one_of_lt_half {z : ℂ} {r : ℝ} (hr : r < 1 / 2) :
    zeroCountInDisc F z r ≤ 1 := by
  rw [zeroCountInDisc_F_eq_card]
  apply Finset.card_le_one.mpr
  intro a₁ ha₁ a₂ ha₂
  rcases (mem_zeroFinsetInDisc_iff z r a₁).mp ha₁ with ⟨hF₁, hd₁⟩
  rcases (mem_zeroFinsetInDisc_iff z r a₂).mp ha₂ with ⟨hF₂, hd₂⟩
  rcases (F_eq_zero_iff a₁).mp hF₁ with ⟨p₁, q₁, rfl⟩
  rcases (F_eq_zero_iff a₂).mp hF₂ with ⟨p₂, q₂, rfl⟩
  by_contra hne
  have hpq : (p₁, q₁) ≠ (p₂, q₂) := fun h => hne (by cases h; rfl)
  have h1 : (1 : ℝ) ≤ ‖((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - ((p₂ : ℂ) + (q₂ : ℂ) * Complex.I)‖ :=
    gaussian_dist_ge_one hpq
  have htri : ‖((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - ((p₂ : ℂ) + (q₂ : ℂ) * Complex.I)‖ ≤
      ‖((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - z‖ + ‖((p₂ : ℂ) + (q₂ : ℂ) * Complex.I) - z‖ := by
    calc
      ‖((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - ((p₂ : ℂ) + (q₂ : ℂ) * Complex.I)‖
          = ‖(((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - z) - (((p₂ : ℂ) + (q₂ : ℂ) * Complex.I) - z)‖ := by
            congr 1; ring
      _ ≤ ‖((p₁ : ℂ) + (q₁ : ℂ) * Complex.I) - z‖ + ‖((p₂ : ℂ) + (q₂ : ℂ) * Complex.I) - z‖ :=
            norm_sub_le _ _
  linarith

lemma card_le_zeroCountInDisc_of_finset {z : ℂ} {r : ℝ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ pq ∈ S, ‖((pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I) - z‖ ≤ r) :
    S.card ≤ zeroCountInDisc F z r := by
  rw [zeroCountInDisc_F_eq_card]
  calc
    S.card = (S.image (fun pq : ℤ × ℤ => (pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I)).card :=
      (Finset.card_image_of_injective S gaussian_inj).symm
    _ ≤ (zeroFinsetInDisc z r).card := by
      apply Finset.card_le_card
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨pq, hpq, rfl⟩
      exact (mem_zeroFinsetInDisc_iff z r _).mpr ⟨(F_eq_zero_iff _).mpr ⟨pq.1, pq.2, rfl⟩, hS pq hpq⟩

lemma L_ten_I : L ((10 : ℂ) * Complex.I) = 1 := by
  apply L_eq_one
  simp; norm_num

lemma L_half_ten_I : L ((1 / 2 : ℂ) + (10 : ℂ) * Complex.I) = 1 := by
  apply L_eq_one
  simp; norm_num

lemma one_le_supZeroCount {r : ℝ} (hr : 0 < r) : 1 ≤ supZeroCount F L r := by
  have h1 : 1 ≤ zeroCountInDisc F ((10 : ℂ) * Complex.I) (r / L ((10 : ℂ) * Complex.I)) := by
    rw [L_ten_I, div_one]
    have hcard := card_le_zeroCountInDisc_of_finset (z := (10 : ℂ) * Complex.I) (r := r)
      (S := {(0, 10)}) (by
        intro pq hpq
        simp only [Finset.mem_singleton] at hpq
        subst hpq
        simp [hr.le])
    simpa using hcard
  have hmem : (zeroCountInDisc F ((10 : ℂ) * Complex.I) (r / L ((10 : ℂ) * Complex.I)) : ℝ) ∈
      zeroCountSet F L r := ⟨(10 : ℂ) * Complex.I, rfl⟩
  exact le_trans (by exact_mod_cast h1) (le_csSup (zeroCountSet_bddAbove r hr) hmem)

lemma supZeroCount_eq_one_of_lt_half {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    supZeroCount F L r = 1 := by
  apply le_antisymm
  · have hne : (zeroCountSet F L r).Nonempty := ⟨(zeroCountInDisc F 0 (r / L 0) : ℝ), ⟨0, rfl⟩⟩
    apply csSup_le hne
    rintro v ⟨z, rfl⟩
    have hdiv : r / L z < 1 / 2 := lt_of_le_of_lt (div_le_self hr0.le (one_le_L z)) hr
    exact_mod_cast zeroCountInDisc_le_one_of_lt_half hdiv
  · exact one_le_supZeroCount hr0

lemma two_mul_le_supZeroCount {r : ℝ} (hr : 0 < r) : 2 * r ≤ supZeroCount F L r := by
  by_cases h1 : r < 1 / 2
  · linarith [one_le_supZeroCount hr]
  push_neg at h1
  by_cases h2 : r < 1
  · -- Center z = 1/2 + 10i, L(z) = 1, 2 lattice points {(0,10), (1,10)} at distance 1/2 ≤ r
    have hcard : 2 ≤ zeroCountInDisc F ((1 / 2 : ℂ) + (10 : ℂ) * Complex.I)
        (r / L ((1 / 2 : ℂ) + (10 : ℂ) * Complex.I)) := by
      rw [L_half_ten_I, div_one]
      have hc := card_le_zeroCountInDisc_of_finset
        (z := (1 / 2 : ℂ) + (10 : ℂ) * Complex.I) (r := r)
        (S := {(0, 10), (1, 10)}) (by
          intro pq hpq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpq
          rcases hpq with rfl | rfl
          · have hsq : ‖((0 : ℂ) + (10 : ℂ) * Complex.I) -
                ((1 / 2 : ℂ) + (10 : ℂ) * Complex.I)‖ ^ 2 ≤ r ^ 2 := by
              rw [norm_sq_eq_re_im]; simp; nlinarith
            nlinarith [norm_nonneg (((0 : ℂ) + (10 : ℂ) * Complex.I) -
              ((1 / 2 : ℂ) + (10 : ℂ) * Complex.I))]
          · have hsq : ‖((1 : ℂ) + (10 : ℂ) * Complex.I) -
                ((1 / 2 : ℂ) + (10 : ℂ) * Complex.I)‖ ^ 2 ≤ r ^ 2 := by
              rw [norm_sq_eq_re_im]; simp; nlinarith
            nlinarith [norm_nonneg (((1 : ℂ) + (10 : ℂ) * Complex.I) -
              ((1 / 2 : ℂ) + (10 : ℂ) * Complex.I))])
      have hne : ((0 : ℤ), (10 : ℤ)) ≠ (1, 10) := by decide
      simpa [hne] using hc
    have hle : (2 : ℝ) ≤ supZeroCount F L r :=
      le_trans (by exact_mod_cast hcard)
        (le_csSup (zeroCountSet_bddAbove r hr) ⟨_, rfl⟩)
    linarith
  push_neg at h2
  by_cases h3 : r < 5 / 2
  · -- Center z = 10i, L(z) = 1, 5-point cross at distance ≤ 1 ≤ r
    have hcard : 5 ≤ zeroCountInDisc F ((10 : ℂ) * Complex.I)
        (r / L ((10 : ℂ) * Complex.I)) := by
      rw [L_ten_I, div_one]
      let S : Finset (ℤ × ℤ) := {(0, 10), (1, 10), (-1, 10), (0, 11), (0, 9)}
      have hScard : S.card = 5 := by decide
      rw [← hScard]
      apply card_le_zeroCountInDisc_of_finset
      intro pq hpq
      have hpt : ∀ a b : ℤ, (a : ℝ) ^ 2 + ((b : ℝ) - 10) ^ 2 ≤ r ^ 2 →
          ‖((a : ℂ) + (b : ℂ) * Complex.I) - (10 : ℂ) * Complex.I‖ ≤ r := by
        intro a b hab
        have hsq : ‖((a : ℂ) + (b : ℂ) * Complex.I) - (10 : ℂ) * Complex.I‖ ^ 2 ≤ r ^ 2 := by
          rw [norm_sq_eq_re_im]; simp; exact hab
        nlinarith [norm_nonneg (((a : ℂ) + (b : ℂ) * Complex.I) - (10 : ℂ) * Complex.I)]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpq
      rcases hpq with rfl | rfl | rfl | rfl | rfl <;> (apply hpt; push_cast; nlinarith)
    have hle : (5 : ℝ) ≤ supZeroCount F L r :=
      le_trans (by exact_mod_cast hcard)
        (le_csSup (zeroCountSet_bddAbove r hr) ⟨_, rfl⟩)
    linarith
  push_neg at h3
  by_cases h4 : r < 9 / 2
  · -- Center z = 10i, L(z) = 1, 3×3 grid at dist² ≤ 2 < (5/2)² ≤ r²
    have hcard : 9 ≤ zeroCountInDisc F ((10 : ℂ) * Complex.I)
        (r / L ((10 : ℂ) * Complex.I)) := by
      rw [L_ten_I, div_one]
      let S : Finset (ℤ × ℤ) := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (9 : ℤ) 11
      have hScard : S.card = 9 := by decide
      calc
        9 = S.card := hScard.symm
        _ ≤ zeroCountInDisc F ((10 : ℂ) * Complex.I) r := by
          apply card_le_zeroCountInDisc_of_finset
          intro pq hpq
          simp only [S, Finset.mem_product, Finset.mem_Icc] at hpq
          have hp1 : (-1 : ℝ) ≤ (pq.1 : ℝ) := by exact_mod_cast hpq.1.1
          have hp2 : (pq.1 : ℝ) ≤ 1 := by exact_mod_cast hpq.1.2
          have hq1 : (9 : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hpq.2.1
          have hq2 : (pq.2 : ℝ) ≤ 11 := by exact_mod_cast hpq.2.2
          have hsq : ‖((pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I) - (10 : ℂ) * Complex.I‖ ^ 2 ≤ r ^ 2 := by
            rw [norm_sq_eq_re_im]; simp; nlinarith
          nlinarith [norm_nonneg (((pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I) - (10 : ℂ) * Complex.I)]
    have hle : (9 : ℝ) ≤ supZeroCount F L r :=
      le_trans (by exact_mod_cast hcard)
        (le_csSup (zeroCountSet_bddAbove r hr) ⟨_, rfl⟩)
    linarith
  push_neg at h4
  -- Case r ≥ 9/2: M = ⌊r / 2⌋₊, (2M + 1) × (2M + 1) square around 10i has dist² ≤ 2 M² ≤ r²/2 ≤ r²
  let M : ℕ := ⌊r / 2⌋₊
  have hM_le : (M : ℝ) ≤ r / 2 := Nat.floor_le (by linarith)
  have hM_gt : r / 2 - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (r / 2)]
  have hcard : (2 * M + 1) ^ 2 ≤
      zeroCountInDisc F ((10 : ℂ) * Complex.I) (r / L ((10 : ℂ) * Complex.I)) := by
    rw [L_ten_I, div_one]
    let S : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (10 - (M : ℤ)) (10 + (M : ℤ))
    have hScard : S.card = (2 * M + 1) ^ 2 := by
      simp only [S, Finset.card_product, Int.card_Icc, sq]
      have ha : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
      have hb : (10 + (M : ℤ) + 1 - (10 - (M : ℤ))).toNat = 2 * M + 1 := by omega
      rw [ha, hb]
    calc
      (2 * M + 1) ^ 2 = S.card := hScard.symm
      _ ≤ zeroCountInDisc F ((10 : ℂ) * Complex.I) r := by
        apply card_le_zeroCountInDisc_of_finset
        intro pq hpq
        simp only [S, Finset.mem_product, Finset.mem_Icc] at hpq
        have hp1 : -(M : ℝ) ≤ (pq.1 : ℝ) := by exact_mod_cast hpq.1.1
        have hp2 : (pq.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpq.1.2
        have hq1 : 10 - (M : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hpq.2.1
        have hq2 : (pq.2 : ℝ) ≤ 10 + (M : ℝ) := by exact_mod_cast hpq.2.2
        have hsq : ‖((pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I) - (10 : ℂ) * Complex.I‖ ^ 2 ≤ r ^ 2 := by
          rw [norm_sq_eq_re_im]; simp; nlinarith
        nlinarith [norm_nonneg (((pq.1 : ℂ) + (pq.2 : ℂ) * Complex.I) - (10 : ℂ) * Complex.I)]
  have hle : (((2 * M + 1) ^ 2 : ℕ) : ℝ) ≤ supZeroCount F L r :=
    le_trans (by exact_mod_cast hcard)
      (le_csSup (zeroCountSet_bddAbove r hr) ⟨_, rfl⟩)
  have hpoly : 2 * r ≤ (2 * (M : ℝ) + 1) ^ 2 := by
    have : r - 1 < 2 * (M : ℝ) + 1 := by linarith
    nlinarith
  have hcast : (((2 * M + 1) ^ 2 : ℕ) : ℝ) = (2 * (M : ℝ) + 1) ^ 2 := by push_cast; ring
  linarith

lemma r0Set_bddAbove : BddAbove (r0Set F L) := by
  refine ⟨1 / 4, ?_⟩
  rintro v ⟨r, hr, rfl⟩
  have hn : 2 * r ≤ supZeroCount F L r := two_mul_le_supZeroCount hr
  have hl : 1 ≤ lambdaFunc L r := one_le_lambdaFunc hr
  have hden_pos : 0 < 2 * supZeroCount F L r * lambdaFunc L r := by nlinarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

lemma r0Sup_le_quarter : r0Sup F L ≤ 1 / 4 := by
  apply csSup_le
  · exact ⟨_, ⟨1 / 4, by norm_num, rfl⟩⟩
  · rintro v ⟨r, hr, rfl⟩
    have hn : 2 * r ≤ supZeroCount F L r := two_mul_le_supZeroCount hr
    have hl : 1 ≤ lambdaFunc L r := one_le_lambdaFunc hr
    have hden_pos : 0 < 2 * supZeroCount F L r * lambdaFunc L r := by nlinarith
    rw [div_le_iff₀ hden_pos]
    nlinarith

lemma r0Sup_ge_one_eightieth : (1 : ℝ) / 80 ≤ r0Sup F L := by
  have hmem : (1 / 4 : ℝ) / (2 * supZeroCount F L (1 / 4) * lambdaFunc L (1 / 4)) ∈ r0Set F L :=
    ⟨1 / 4, by norm_num, rfl⟩
  have hn : supZeroCount F L (1 / 4) = 1 :=
    supZeroCount_eq_one_of_lt_half (by norm_num) (by norm_num)
  have hl_pos : 0 < lambdaFunc L (1 / 4) := lt_of_lt_of_le zero_lt_one (one_le_lambdaFunc (by norm_num))
  have hl_le : lambdaFunc L (1 / 4) ≤ 10 := lambdaFunc_le_ten (by norm_num)
  have hval : (1 : ℝ) / 80 ≤
      (1 / 4 : ℝ) / (2 * supZeroCount F L (1 / 4) * lambdaFunc L (1 / 4)) := by
    rw [hn, mul_one, le_div_iff₀ (by positivity)]
    linarith
  exact le_trans hval (le_csSup r0Set_bddAbove hmem)

/-! ## Section 5: Geometry of `G_{4/5}(F)` and Uniform Bound on `|F' / (F · L)|` -/

lemma line_not_mem_G (x : ℝ) :
    (x : ℂ) + (1 / 2 : ℂ) * Complex.I ∉ ExceptionalSetG F L (4 / 5) := by
  rintro ⟨a, hFa, hdist⟩
  rcases (F_eq_zero_iff a).mp hFa with ⟨p, q, rfl⟩
  have him : |((x : ℂ) + (1 / 2 : ℂ) * Complex.I - ((p : ℂ) + (q : ℂ) * Complex.I)).im| ≤
      ‖(x : ℂ) + (1 / 2 : ℂ) * Complex.I - ((p : ℂ) + (q : ℂ) * Complex.I)‖ :=
    Complex.abs_im_le_norm _
  have him_eq : ((x : ℂ) + (1 / 2 : ℂ) * Complex.I - ((p : ℂ) + (q : ℂ) * Complex.I)).im =
      1 / 2 - (q : ℝ) := by
    simp [Complex.sub_im, Complex.add_im]
  rw [him_eq] at him
  by_cases hq : |q| ≤ 1
  · have hLq : L ((p : ℂ) + (q : ℂ) * Complex.I) = 10 := by
      apply L_eq_ten
      have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
      simpa using le_trans hq' (by norm_num)
    rw [hLq] at hdist
    have hge : (1 : ℝ) / 2 ≤ |1 / 2 - (q : ℝ)| := by
      rcases abs_le.mp hq with ⟨hq1, hq2⟩
      have : q = -1 ∨ q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    linarith
  · have hq2 : 2 ≤ |q| := by omega
    have hLq : L ((p : ℂ) + (q : ℂ) * Complex.I) = 1 := by
      apply L_eq_one
      have hq' : (2 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast hq2
      simpa using hq'
    rw [hLq, div_one] at hdist
    have hge : (3 : ℝ) / 2 ≤ |1 / 2 - (q : ℝ)| := by
      have : q ≤ -2 ∨ 2 ≤ q := by
        rcases le_or_gt 0 q with hnn | hneg
        · rw [abs_of_nonneg hnn] at hq2; right; omega
        · rw [abs_of_neg hneg] at hq2; left; omega
      rcases this with hle | hge'
      · have hq' : (q : ℝ) ≤ -2 := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge'
        rw [abs_of_nonpos (by linarith)]; linarith
    linarith

lemma not_mem_G_bounds {z : ℂ} (hz : z ∉ ExceptionalSetG F L (4 / 5)) :
    |z.im| < 3 / 2 ∧ ∀ p q : ℤ, (2 : ℝ) / 25 ≤ ‖z - ((p : ℂ) + (q : ℂ) * Complex.I)‖ := by
  constructor
  · by_contra hge
    push_neg at hge
    let p : ℤ := round z.re
    let q : ℤ :=
      if 2 ≤ z.im then round z.im
      else if 3 / 2 ≤ z.im then 2
      else if z.im ≤ -2 then round z.im
      else -2
    have hp : |z.re - (p : ℝ)| ≤ 1 / 2 := abs_sub_round z.re
    have hq_dist : |z.im - (q : ℝ)| ≤ 1 / 2 := by
      dsimp only [q]
      split_ifs with h1 h2 h3
      · exact abs_sub_round z.im
      · push_cast; rw [abs_le]; constructor <;> linarith
      · exact abs_sub_round z.im
      · have hy : z.im ≤ -3 / 2 := by
          rcases le_or_gt 0 z.im with hnn | hneg
          · rw [abs_of_nonneg hnn] at hge; linarith
          · rw [abs_of_neg hneg] at hge; linarith
        push_cast; rw [abs_le]; constructor <;> linarith
    have hq_ge : (2 : ℝ) ≤ |(q : ℝ)| := by
      dsimp only [q]
      split_ifs with h1 h2 h3
      · have hab := abs_sub_round z.im
        rw [abs_le] at hab
        have hgt : (1 : ℝ) < (round z.im : ℝ) := by linarith
        have hgtZ : (1 : ℤ) < round z.im := by exact_mod_cast hgt
        have h2Z : (2 : ℤ) ≤ round z.im := by omega
        have h2R : (2 : ℝ) ≤ (round z.im : ℝ) := by exact_mod_cast h2Z
        rw [abs_of_nonneg (by linarith)]; exact h2R
      · norm_num
      · have hab := abs_sub_round z.im
        rw [abs_le] at hab
        have hlt : (round z.im : ℝ) < -1 := by linarith
        have hltZ : round z.im < -1 := by exact_mod_cast hlt
        have h2Z : round z.im ≤ -2 := by omega
        have h2R : (round z.im : ℝ) ≤ -2 := by exact_mod_cast h2Z
        rw [abs_of_nonpos (by linarith)]; linarith
      · norm_num
    have hLq : L ((p : ℂ) + (q : ℂ) * Complex.I) = 1 := by
      apply L_eq_one; simpa using hq_ge
    have hsq : ‖z - ((p : ℂ) + (q : ℂ) * Complex.I)‖ ^ 2 < ((4 : ℝ) / 5) ^ 2 := by
      rw [norm_sq_eq_re_im]
      simp only [Complex.sub_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
        Complex.I_re, Complex.intCast_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one, zero_add]
      have hp2 : (z.re - (p : ℝ)) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (z.re - (p : ℝ))]
      have hq2 : (z.im - (q : ℝ)) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (z.im - (q : ℝ))]
      nlinarith
    have hlt : ‖z - ((p : ℂ) + (q : ℂ) * Complex.I)‖ < 4 / 5 / L ((p : ℂ) + (q : ℂ) * Complex.I) := by
      rw [hLq, div_one]
      nlinarith [norm_nonneg (z - ((p : ℂ) + (q : ℂ) * Complex.I))]
    exact hz ⟨(p : ℂ) + (q : ℂ) * Complex.I, (F_eq_zero_iff _).mpr ⟨p, q, rfl⟩, hlt⟩
  · intro p q
    by_contra hlt
    push_neg at hlt
    have hLle : L ((p : ℂ) + (q : ℂ) * Complex.I) ≤ 10 := L_le_ten _
    have hrad : (2 : ℝ) / 25 ≤ (4 / 5) / L ((p : ℂ) + (q : ℂ) * Complex.I) := by
      rw [le_div_iff₀ (L_pos _)]; linarith
    exact hz ⟨(p : ℂ) + (q : ℂ) * Complex.I, (F_eq_zero_iff _).mpr ⟨p, q, rfl⟩,
      lt_of_lt_of_le hlt hrad⟩

/-- Compact fundamental tile containing every `1`-period translate of `ℂ \ G_{4/5}(F)`. -/
def fundTile : Set ℂ :=
  {w : ℂ | 0 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ 3 / 2 ∧
    ∀ p ∈ Finset.Icc (-1 : ℤ) 2, ∀ q ∈ Finset.Icc (-2 : ℤ) 2,
      (2 : ℝ) / 25 ≤ ‖w - ((p : ℂ) + (q : ℂ) * Complex.I)‖}

lemma isCompact_fundTile : IsCompact fundTile := by
  refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {w : ℂ | (0 : ℝ) ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {w : ℂ | w.re ≤ (1 : ℝ)} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {w : ℂ | |w.im| ≤ (3 : ℝ) / 2} :=
      isClosed_le Complex.continuous_im.abs continuous_const
    have h4 : IsClosed {w : ℂ | ∀ p ∈ Finset.Icc (-1 : ℤ) 2, ∀ q ∈ Finset.Icc (-2 : ℤ) 2,
        (2 : ℝ) / 25 ≤ ‖w - ((p : ℂ) + (q : ℂ) * Complex.I)‖} := by
      have : {w : ℂ | ∀ p ∈ Finset.Icc (-1 : ℤ) 2, ∀ q ∈ Finset.Icc (-2 : ℤ) 2,
          (2 : ℝ) / 25 ≤ ‖w - ((p : ℂ) + (q : ℂ) * Complex.I)‖} =
        ⋂ p ∈ Finset.Icc (-1 : ℤ) 2, ⋂ q ∈ Finset.Icc (-2 : ℤ) 2,
          {w : ℂ | (2 : ℝ) / 25 ≤ ‖w - ((p : ℂ) + (q : ℂ) * Complex.I)‖} := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [this]
      refine isClosed_biInter (fun p _ => isClosed_biInter (fun q _ => ?_))
      exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact h1.inter (h2.inter (h3.inter h4))
  · intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖w‖ ^ 2 ≤ 3 ^ 2 := by
      rw [norm_sq_eq_re_im]
      have hre : w.re ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2.1]
      have him : w.im ^ 2 ≤ (3 / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [hw.2.2.1, abs_nonneg w.im]
      nlinarith
    nlinarith [norm_nonneg w]

lemma F_ne_zero_on_fundTile {w : ℂ} (hw : w ∈ fundTile) : F w ≠ 0 := by
  intro hF
  rcases (F_eq_zero_iff w).mp hF with ⟨p, q, rfl⟩
  have hre1 : (0 : ℝ) ≤ (p : ℝ) := by simpa using hw.1
  have hre2 : (p : ℝ) ≤ 1 := by simpa using hw.2.1
  have him : |(q : ℝ)| ≤ 3 / 2 := by simpa using hw.2.2.1
  have hp_mem : p ∈ Finset.Icc (-1 : ℤ) 2 := by
    simp only [Finset.mem_Icc]
    have hp1 : (0 : ℤ) ≤ p := by exact_mod_cast hre1
    have hp2 : p ≤ 1 := by exact_mod_cast hre2
    omega
  have hq_mem : q ∈ Finset.Icc (-2 : ℤ) 2 := by
    simp only [Finset.mem_Icc]
    rw [abs_le] at him
    have hq1 : (-2 : ℤ) ≤ q := by exact_mod_cast (by linarith : (-2 : ℝ) ≤ (q : ℝ))
    have hq2 : q ≤ 2 := by exact_mod_cast (by linarith : (q : ℝ) ≤ 2)
    exact ⟨hq1, hq2⟩
  have hge := hw.2.2.2 p hp_mem q hq_mem
  rw [sub_self, norm_zero] at hge
  linarith

lemma uniform_bound_outside_G_four_fifths :
    ∃ P > 0, ∀ z ∉ ExceptionalSetG F L (4 / 5), ‖deriv F z‖ / (‖F z‖ * L z) ≤ P := by
  have hcont : ContinuousOn (fun w : ℂ => ‖deriv F w‖ / (‖F w‖ * L w)) fundTile := by
    have hderiv_cont : Continuous (deriv F) := contDiff_F.continuous_deriv (by simp)
    refine ContinuousOn.div hderiv_cont.norm.continuousOn
      (differentiable_F.continuous.norm.mul continuous_L).continuousOn ?_
    intro w hw
    exact mul_ne_zero (norm_ne_zero_iff.mpr (F_ne_zero_on_fundTile hw)) (L_pos w).ne'
  obtain ⟨C, hC⟩ := isCompact_fundTile.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  intro z hz
  obtain ⟨him, hsep⟩ := not_mem_G_bounds hz
  let p₀ : ℤ := ⌊z.re⌋
  let w : ℂ := z + ((-p₀ : ℤ) : ℂ)
  have hw_re : w.re = z.re - (⌊z.re⌋ : ℝ) := by
    simp only [w, p₀, Complex.add_re, Complex.neg_re, Complex.intCast_re, Int.cast_neg]
    ring
  have hw_mem : w ∈ fundTile := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [Int.floor_le z.re, hw_re]
    · linarith [Int.lt_floor_add_one z.re, hw_re]
    · simp only [w, Complex.add_im, Complex.intCast_im, add_zero]
      exact him.le
    · intro p _ q _
      have heq : w - ((p : ℂ) + (q : ℂ) * Complex.I) =
          z - (((p₀ + p : ℤ) : ℂ) + (q : ℂ) * Complex.I) := by
        simp only [w]; push_cast; ring
      rw [heq]
      exact hsep (p₀ + p) q
  have hlog : ‖deriv F z‖ / (‖F z‖ * L z) = ‖deriv F w‖ / (‖F w‖ * L w) := by
    have h1 : deriv F w / F w = deriv F z / F z := logDeriv_F_add_int z (-p₀)
    have h2 : L w = L z := L_add_int z (-p₀)
    rw [h2, div_mul_eq_div_div, div_mul_eq_div_div, ← norm_div, ← norm_div, h1]
  rw [hlog]
  have hbound : ‖‖deriv F w‖ / (‖F w‖ * L w)‖ ≤ C := hC w hw_mem
  have hnn : 0 ≤ ‖deriv F w‖ / (‖F w‖ * L w) :=
    div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (L_pos w).le)
  rw [Real.norm_of_nonneg hnn] at hbound
  exact le_trans hbound (le_max_left C 1)

/-! ## Section 6: Blowup for Every `0 < r₂ < r₀` and Unbounded `L`-Index -/

/-- Base point `z₀ = 1/2 + (1/2)i` (midpoint of the unit lattice square). -/
noncomputable def z₀ : ℂ := (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I

/-- Vertical ray `zSeq m = 1/2 + (m + 1/2)i` staying maximally far from the lattice `ℤ + iℤ`. -/
noncomputable def zSeq (m : ℕ) : ℂ := z₀ + (m : ℂ) * Complex.I

lemma F_z₀_ne_zero : F z₀ ≠ 0 := by
  simpa [z₀] using F_ne_zero_of_re_half (1 / 2)

lemma F_zSeq_ne_zero (m : ℕ) : F (zSeq m) ≠ 0 := by
  have heq : zSeq m = (1 / 2 : ℂ) + (((m : ℝ) + 1 / 2 : ℝ) : ℂ) * Complex.I := by
    unfold zSeq z₀; push_cast; ring
  rw [heq]
  exact F_ne_zero_of_re_half ((m : ℝ) + 1 / 2)

lemma L_zSeq {m : ℕ} (hm : 2 ≤ m) : L (zSeq m) = 1 := by
  apply L_eq_one
  have him : (zSeq m).im = 1 / 2 + (m : ℝ) := by
    simp [zSeq, z₀]
  rw [him, abs_of_nonneg (by positivity)]
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

lemma zSeq_not_mem_G {r₂ : ℝ} (hr₂ : r₂ < 1 / 4) (m : ℕ) :
    zSeq m ∉ ExceptionalSetG F L r₂ := by
  rintro ⟨a, hFa, hdist⟩
  rcases (F_eq_zero_iff a).mp hFa with ⟨p, q, rfl⟩
  have hhalf_re : (1 : ℝ) / 2 ≤ |1 / 2 - (p : ℝ)| := by
    by_cases hp : p ≤ 0
    · have : (p : ℝ) ≤ 0 := by exact_mod_cast hp
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hhalf_im : (1 : ℝ) / 2 ≤ |(m : ℝ) + 1 / 2 - (q : ℝ)| := by
    by_cases hq : q ≤ (m : ℤ)
    · have : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hq
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show (m : ℤ) + 1 ≤ q by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hsq_ge : (1 : ℝ) / 2 ≤ ‖zSeq m - ((p : ℂ) + (q : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sq_eq_re_im]
    have hre_eq : (zSeq m - ((p : ℂ) + (q : ℂ) * Complex.I)).re = 1 / 2 - (p : ℝ) := by
      simp [zSeq, z₀]
    have him_eq : (zSeq m - ((p : ℂ) + (q : ℂ) * Complex.I)).im = (m : ℝ) + 1 / 2 - (q : ℝ) := by
      simp [zSeq, z₀]; ring
    rw [hre_eq, him_eq]
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 - (p : ℝ)) ^ 2 := by
      rw [← sq_abs (1 / 2 - (p : ℝ))]; nlinarith [abs_nonneg (1 / 2 - (p : ℝ))]
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ ((m : ℝ) + 1 / 2 - (q : ℝ)) ^ 2 := by
      rw [← sq_abs ((m : ℝ) + 1 / 2 - (q : ℝ))]; nlinarith [abs_nonneg ((m : ℝ) + 1 / 2 - (q : ℝ))]
    nlinarith
  have hrad_lt : r₂ / L ((p : ℂ) + (q : ℂ) * Complex.I) < 1 / 4 := by
    have h1 : 1 ≤ L ((p : ℂ) + (q : ℂ) * Complex.I) := one_le_L _
    rw [div_lt_iff₀ (L_pos _)]
    linarith
  have hlt : ‖zSeq m - ((p : ℂ) + (q : ℂ) * Complex.I)‖ < 1 / 4 := lt_trans hdist hrad_lt
  nlinarith [norm_nonneg (zSeq m - ((p : ℂ) + (q : ℂ) * Complex.I))]

lemma logDeriv_unbounded_of_lt_r0 {r₂ : ℝ} (hr₂ : r₂ < r0Sup F L) (M : ℝ) :
    ∃ z ∉ ExceptionalSetG F L r₂, M < ‖deriv F z‖ / (‖F z‖ * L z) := by
  have hr₂_lt : r₂ < 1 / 4 := lt_of_lt_of_le hr₂ r0Sup_le_quarter
  let C₀ : ℝ := ‖deriv F z₀ / F z₀‖
  let m : ℕ := max 2 (⌈(max M 0 + C₀) / (2 * Real.pi)⌉₊ + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  refine ⟨zSeq m, zSeq_not_mem_G hr₂_lt m, ?_⟩
  rw [L_zSeq hm2, mul_one, ← norm_div]
  have hld : deriv F (zSeq m) / F (zSeq m) =
      deriv F z₀ / F z₀ - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) :=
    logDeriv_F_add_nat_mul_I F_z₀_ne_zero m
  rw [hld]
  have htri : ‖(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))‖ - ‖deriv F z₀ / F z₀‖ ≤
      ‖deriv F z₀ / F z₀ - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hterm : ‖(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))‖ = 2 * Real.pi * (m : ℝ) := by
    simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hterm] at htri
  have hm_gt : (max M 0 + C₀) / (2 * Real.pi) < (m : ℝ) := by
    have h1 : (⌈(max M 0 + C₀) / (2 * Real.pi)⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast le_max_right 2 (⌈(max M 0 + C₀) / (2 * Real.pi)⌉₊ + 1)
    have h2 : (max M 0 + C₀) / (2 * Real.pi) ≤ (⌈(max M 0 + C₀) / (2 * Real.pi)⌉₊ : ℝ) :=
      Nat.le_ceil _
    linarith
  have hmul : max M 0 + C₀ < 2 * Real.pi * (m : ℝ) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    linarith [(div_lt_iff₀ hpi).mp hm_gt]
  have hM : M ≤ max M 0 := le_max_left M 0
  linarith

/-! ### Exact Leibniz Expansion of `iteratedDeriv k F (zSeq m)` and Proof of `¬ HasBoundedLIndex F L` -/

lemma iteratedDeriv_cexp_const_mul (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => Complex.exp (c * z)) =
      fun z => c ^ k * Complex.exp (c * z) := by
  induction k with
  | zero => ext z; simp
  | succ k ih =>
    ext z
    rw [iteratedDeriv_succ, ih]
    have h1 : HasDerivAt (fun w : ℂ => c * w) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have h2 : HasDerivAt (fun w : ℂ => c ^ k * Complex.exp (c * w))
        (c ^ k * (Complex.exp (c * z) * c)) z :=
      h1.cexp.const_mul (c ^ k)
    rw [h2.deriv, pow_succ]
    ring

lemma iteratedDeriv_F_zSeq (k m : ℕ) :
    iteratedDeriv k F (zSeq m) / ((k.factorial : ℂ) * F (zSeq m)) =
      ∑ j ∈ Finset.range (k + 1),
        (((-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ j) / (j.factorial : ℂ)) *
          (iteratedDeriv (k - j) F z₀ / (((k - j).factorial : ℂ) * F z₀)) := by
  let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  let A : ℂ := (-1 : ℂ) ^ m * Complex.exp ((Real.pi : ℂ) * (m : ℂ) ^ 2)
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
  have hE : Complex.exp (c * z₀) ≠ 0 := Complex.exp_ne_zero _
  have hF0 : F z₀ ≠ 0 := F_z₀_ne_zero
  have hfun : (fun z : ℂ => F (z + (m : ℂ) * Complex.I)) =
      fun z => A * ((fun w => Complex.exp (c * w)) * F) z := by
    ext z
    simp only [Pi.mul_apply, A, c]
    rw [F_add_nat_mul_I z m, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    have : -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z) =
        -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z := by ring
    rw [this]
    ring
  have hFzm : F (zSeq m) = A * Complex.exp (c * z₀) * F z₀ := by
    have := congrFun hfun z₀
    simpa [zSeq, mul_assoc] using this
  have hderiv : iteratedDeriv k F (zSeq m) =
      A * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) * (c ^ j * Complex.exp (c * z₀)) * iteratedDeriv (k - j) F z₀ := by
    have hshift := congrFun (iteratedDeriv_comp_add_const (n := k) (f := F) (s := (m : ℂ) * Complex.I)) z₀
    change iteratedDeriv k (fun z => F (z + (m : ℂ) * Complex.I)) z₀ = iteratedDeriv k F (zSeq m) at hshift
    rw [← hshift, hfun, iteratedDeriv_const_mul_field]
    congr 1
    have hcd1 : ContDiffAt ℂ k (fun w : ℂ => Complex.exp (c * w)) z₀ :=
      ((Complex.differentiable_exp.comp (differentiable_id.const_mul c)).contDiff).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ k F z₀ := contDiff_F.contDiffAt.of_le le_top
    rw [iteratedDeriv_mul hcd1 hcd2]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [iteratedDeriv_cexp_const_mul c j]
  rw [hderiv, hFzm]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkjf : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  field_simp [hA, hE, hF0, hkf, hjf, hkjf]
  rw [← hchoose]
  ring

lemma not_hasBoundedLIndex_F_L : ¬ HasBoundedLIndex F L := by
  rintro ⟨m₀, hm₀⟩
  let coeff : ℕ → ℝ := fun s => ‖iteratedDeriv s F z₀‖ / ((s.factorial : ℝ) * ‖F z₀‖)
  have hcoeff_nn : ∀ s, 0 ≤ coeff s := fun s => by positivity
  -- Uniform polynomial-coefficient upper bound for all r ≤ m₀:
  let C_top : ℝ := ∑ r ∈ Finset.range (m₀ + 1),
    ∑ j ∈ Finset.range (r + 1), ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (r - j)
  -- Leading coefficient for k = m₀ + 1:
  let A_lead : ℝ := (2 * Real.pi) ^ (m₀ + 1) / (((m₀ + 1).factorial : ℝ))
  have hA_pos : 0 < A_lead := by positivity
  -- Lower-order error coefficient for k = m₀ + 1:
  let D_err : ℝ := ∑ j ∈ Finset.range (m₀ + 1),
    ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (m₀ + 1 - j)
  -- Choose m ≥ 2 large enough so that A_lead * m - D_err > C_top:
  let m : ℕ := max 2 (⌈(C_top + D_err) / A_lead⌉₊ + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hLm : L (zSeq m) = 1 := L_zSeq hm2
  have hFzm_pos : 0 < ‖F (zSeq m)‖ := norm_pos_iff.mpr (F_zSeq_ne_zero m)
  -- General term norm helper
  have hterm_norm : ∀ k j : ℕ,
      ‖(((-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ j) / (j.factorial : ℂ)) *
        (iteratedDeriv (k - j) F z₀ / (((k - j).factorial : ℂ) * F z₀))‖ =
      ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (k - j) * (m : ℝ) ^ j := by
    intro k j
    simp only [coeff, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_natCast]
    rw [mul_pow]
    ring
  -- Step 1: Upper bound for every r ≤ m₀
  have hupper : ∀ r ∈ Finset.range (m₀ + 1),
      ‖iteratedDeriv r F (zSeq m)‖ / ((r.factorial : ℝ) * ‖F (zSeq m)‖) ≤
        C_top * (m : ℝ) ^ m₀ := by
    intro r hr
    have hr_le : r ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hnorm_eq : ‖iteratedDeriv r F (zSeq m)‖ / ((r.factorial : ℝ) * ‖F (zSeq m)‖) =
        ‖iteratedDeriv r F (zSeq m) / ((r.factorial : ℂ) * F (zSeq m))‖ := by
      simp [norm_div, norm_mul, Complex.norm_natCast]
    rw [hnorm_eq, iteratedDeriv_F_zSeq r m]
    calc
      ‖∑ j ∈ Finset.range (r + 1), _‖
          ≤ ∑ j ∈ Finset.range (r + 1), ‖_‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (r + 1),
            ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (r - j) * (m : ℝ) ^ j := by
            refine Finset.sum_congr rfl (fun j _ => hterm_norm r j)
      _ ≤ ∑ j ∈ Finset.range (r + 1),
            ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (r - j) * (m : ℝ) ^ m₀ := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hjm : j ≤ m₀ := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hr_le
            have hpow : (m : ℝ) ^ j ≤ (m : ℝ) ^ m₀ := pow_le_pow_right₀ hm1 hjm
            have hnn : 0 ≤ ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (r - j) := by
              exact mul_nonneg (by positivity) (hcoeff_nn _)
            exact mul_le_mul_of_nonneg_left hpow hnn
      _ = (∑ j ∈ Finset.range (r + 1),
            ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (r - j)) * (m : ℝ) ^ m₀ := by
            rw [Finset.sum_mul]
      _ ≤ C_top * (m : ℝ) ^ m₀ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact Finset.single_le_sum
              (f := fun r' => ∑ j ∈ Finset.range (r' + 1),
                ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (r' - j))
              (fun r' _ => Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (hcoeff_nn _)))
              hr
  -- Step 2: Lower bound for k = m₀ + 1
  have hlower : (A_lead * (m : ℝ) - D_err) * (m : ℝ) ^ m₀ ≤
      ‖iteratedDeriv (m₀ + 1) F (zSeq m)‖ / (((m₀ + 1).factorial : ℝ) * ‖F (zSeq m)‖) := by
    have hnorm_eq :
        ‖iteratedDeriv (m₀ + 1) F (zSeq m)‖ / (((m₀ + 1).factorial : ℝ) * ‖F (zSeq m)‖) =
        ‖iteratedDeriv (m₀ + 1) F (zSeq m) / (((m₀ + 1).factorial : ℂ) * F (zSeq m))‖ := by
      simp [norm_div, norm_mul, Complex.norm_natCast]
    rw [hnorm_eq, iteratedDeriv_F_zSeq (m₀ + 1) m, Finset.sum_range_succ]
    set S_lo : ℂ := ∑ j ∈ Finset.range (m₀ + 1),
      (((-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ j) / (j.factorial : ℂ)) *
        (iteratedDeriv (m₀ + 1 - j) F z₀ / (((m₀ + 1 - j).factorial : ℂ) * F z₀))
    set T_hi : ℂ :=
      (((-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ (m₀ + 1)) / (((m₀ + 1).factorial : ℂ))) *
        (iteratedDeriv (m₀ + 1 - (m₀ + 1)) F z₀ / (((m₀ + 1 - (m₀ + 1)).factorial : ℂ) * F z₀))
    have hT_norm : ‖T_hi‖ = A_lead * (m : ℝ) ^ (m₀ + 1) := by
      have h := hterm_norm (m₀ + 1) (m₀ + 1)
      have hsub : m₀ + 1 - (m₀ + 1) = 0 := Nat.sub_self _
      have hc0 : coeff 0 = 1 := by
        simp only [coeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
        exact div_self (norm_pos_iff.mpr F_z₀_ne_zero).ne'
      dsimp only [T_hi, A_lead] at h ⊢
      rw [h, hsub, hc0, mul_one]
    have hS_norm : ‖S_lo‖ ≤ D_err * (m : ℝ) ^ m₀ := by
      calc
        ‖S_lo‖ ≤ ∑ j ∈ Finset.range (m₀ + 1), ‖_‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (m₀ + 1),
              ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (m₀ + 1 - j) * (m : ℝ) ^ j := by
              refine Finset.sum_congr rfl (fun j _ => hterm_norm (m₀ + 1) j)
        _ ≤ ∑ j ∈ Finset.range (m₀ + 1),
              ((2 * Real.pi) ^ j / (j.factorial : ℝ)) * coeff (m₀ + 1 - j) * (m : ℝ) ^ m₀ := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hjm : j ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 hjm)
                (mul_nonneg (by positivity) (hcoeff_nn _))
        _ = D_err * (m : ℝ) ^ m₀ := by rw [Finset.sum_mul]
    have hrev : ‖T_hi‖ - ‖S_lo‖ ≤ ‖S_lo + T_hi‖ := by
      have h := norm_sub_norm_le T_hi (-S_lo)
      rw [sub_neg_eq_add, add_comm T_hi S_lo, norm_neg] at h
      exact h
    have hpow' : A_lead * (m : ℝ) ^ (m₀ + 1) = (A_lead * (m : ℝ)) * (m : ℝ) ^ m₀ := by
      rw [pow_succ]; ring
    rw [hT_norm, hpow'] at hrev
    linarith
  -- Step 3: Strict violation of the bounded L-index inequality at (m₀ + 1, zSeq m)
  have hspec := hm₀ (m₀ + 1) (zSeq m)
  rw [Finset.le_sup'_iff] at hspec
  rcases hspec with ⟨r, hr, hle⟩
  rw [hLm, one_pow, mul_one, one_pow, mul_one] at hle
  have hdiv_le :
      ‖iteratedDeriv (m₀ + 1) F (zSeq m)‖ / (((m₀ + 1).factorial : ℝ) * ‖F (zSeq m)‖) ≤
      ‖iteratedDeriv r F (zSeq m)‖ / ((r.factorial : ℝ) * ‖F (zSeq m)‖) := by
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hle hFzm_pos.le
  have hm_gt : (C_top + D_err) / A_lead < (m : ℝ) := by
    have h1 : (⌈(C_top + D_err) / A_lead⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast le_max_right 2 (⌈(C_top + D_err) / A_lead⌉₊ + 1)
    have h2 : (C_top + D_err) / A_lead ≤ (⌈(C_top + D_err) / A_lead⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hstrict : C_top < A_lead * (m : ℝ) - D_err := by
    have hmul : C_top + D_err < A_lead * (m : ℝ) := by
      have := (div_lt_iff₀ hA_pos).mp hm_gt
      linarith
    linarith
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ m₀ := pow_pos hm_pos m₀
  have hstrict_mul : C_top * (m : ℝ) ^ m₀ < (A_lead * (m : ℝ) - D_err) * (m : ℝ) ^ m₀ :=
    mul_lt_mul_of_pos_right hstrict hpow_pos
  linarith [hupper r hr]

/-! ## Section 7: Final Resolution Theorems -/

/-- **Refutation of Problem 5 / Conjecture 2 of Skaskiv (2018)** (Bandura–Skaskiv 2015,
Problem 7 / Conjecture 2): the existential logarithmic-derivative bound outside `G_r(F)` together
with a uniform zero-counting bound does **not** imply bounded `L`-index when `r ≥ r₀`. -/
theorem problem5_conjecture2_disproved : ¬ Conjecture2_1D := by
  intro hConj
  obtain ⟨P, hP_pos, hP⟩ := uniform_bound_outside_G_four_fifths
  have hnonempty : (Set.univ \ ExceptionalSetG F L (4 / 5)).Nonempty :=
    ⟨(0 : ℂ) + (1 / 2 : ℂ) * Complex.I, ⟨trivial, by simpa using line_not_mem_G 0⟩⟩
  have hzeros : ∃ r > 0, ∃ ntilde : ℕ, ∀ z : ℂ, zeroCountInDisc F z (r / L z) ≤ ntilde := by
    refine ⟨1 / 4, by norm_num, 1, fun z => ?_⟩
    have hdiv : (1 / 4 : ℝ) / L z < 1 / 2 :=
      lt_of_le_of_lt (div_le_self (by norm_num) (one_le_L z)) (by norm_num)
    exact zeroCountInDisc_le_one_of_lt_half hdiv
  have hbdd : HasBoundedLIndex F L :=
    hConj F L differentiable_F ⟨z₀, F_z₀_ne_zero⟩ L_in_class_Q
      ⟨⟨4 / 5, by norm_num, P, hP_pos, hnonempty, hP⟩, hzeros⟩
  exact not_hasBoundedLIndex_F_L hbdd

/-- **Affirmative Solution of Problem 6 of Skaskiv (2018)** (Bandura–Skaskiv 2017, Problem 3):
there exist an entire function `F` and a continuous positive weight `L ∈ Q` such that
`|F'(z)| / (|F(z)| L(z))` is uniformly bounded outside `G_{r₁}(F)` for some `r₁ > r₀`, yet
unbounded outside `G_{r₂}(F)` with `n(r₂) ∈ (0, +∞)` for every `0 < r₂ < r₀`. -/
theorem problem6_affirmative : Problem6_1D := by
  obtain ⟨P, hP_pos, hP⟩ := uniform_bound_outside_G_four_fifths
  refine ⟨F, L, differentiable_F, ⟨z₀, F_z₀_ne_zero⟩, L_in_class_Q, ?_, ?_⟩
  · refine ⟨4 / 5, lt_of_le_of_lt r0Sup_le_quarter (by norm_num), P, hP_pos, ?_, hP⟩
    exact ⟨(0 : ℂ) + (1 / 2 : ℂ) * Complex.I, ⟨trivial, by simpa using line_not_mem_G 0⟩⟩
  · intro r₂ hr₂_pos hr₂_lt
    exact ⟨lt_of_lt_of_le zero_lt_one (one_le_supZeroCount hr₂_pos),
      zeroCountSet_bddAbove r₂ hr₂_pos,
      logDeriv_unbounded_of_lt_r0 hr₂_lt⟩

/-- **Combined Main Theorem:** Simultaneous refutation of Problem 5 (Conjecture 2) and affirmative
resolution of Problem 6 from O. B. Skaskiv (*Mat. Stud.* 49(1), 2018, pp. 109–112). -/
theorem skaskiv_2018_problems_5_and_6 : ¬ Conjecture2_1D ∧ Problem6_1D :=
  ⟨problem5_conjecture2_disproved, problem6_affirmative⟩

#print axioms problem5_conjecture2_disproved
#print axioms problem6_affirmative
#print axioms skaskiv_2018_problems_5_and_6

end SkaskivBoundedLIndex
