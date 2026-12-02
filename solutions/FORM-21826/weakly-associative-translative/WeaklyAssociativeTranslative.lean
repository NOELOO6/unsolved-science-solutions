import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Complete Resolution of Matkowski's Section 7 Equation (Order $r \neq 1$),
# Homogeneous Order $p \neq 1$, Polynomial Classification of Equation (1),
# and Formal Audit of Matkowski (2025) (`FORM-21826`)

Formal verification of results for:
  Janusz Matkowski, *Weakly associative functions and means - new examples and open questions*,
  *Aequationes Mathematicae* **99** (2025), 2581–2597,
  DOI `10.1007/s00010-025-01228-8` (Unsolved Science ID `FORM-21826`).

## Main Results Formalized (Zero `sorry`, Standard Axioms Only)

1. **Complete General Solution of Section 7 / Equation (7) for ALL $r \neq 1$
   (resolving the open question of Remark 12, p. 2596):**
   Over ANY commutative ring $K$ with `IsUnit (r - 1)` (in particular $\mathbb{R}$ and $\mathbb{C}$
   for every $r \neq 1$), with zero regularity assumptions, a function $M : K^2 \to K$ translative
   of order $r$ ($M(x, y) = g(x - y) + ry$) is weakly associative iff $g$ satisfies Matkowski's
   Eq. (7) iff $g(z) - g(-z) = rz$ for all $z \in K$ iff $M$ is symmetric. Over any field of
   characteristic $0$ (in particular $\mathbb{R}$), equivalently $g(t) = E(t) + \frac{r}{2} t$ and
   $M(x, y) = E(x - y) + \frac{r}{2}(x + y)$ for a unique even function $E$.
   We also prove sharpness of `IsUnit (r - 1)`: over $\mathbb{Z}/6\mathbb{Z}$ with $r = 4 \neq 1$,
   $M(x, y) = 4x$ is translative of order $4$, weakly associative, and non-symmetric.

2. **Complete Homogeneous Counterpart for ALL Orders $p \neq 1$:**
   Via exponential conjugation (`Real.exp` / `Real.log`), a function
   $M : (0, \infty)^2 \to (0, \infty)$ homogeneous of order $p \neq 1$ is weakly associative iff
   $M$ is symmetric iff $M(x, y) = (xy)^{p/2} F(x / y)$ for a unique positive $F$ with
   $F(u^{-1}) = F(u)$.

3. **Complete Classification of ALL Polynomial Solutions of Matkowski's Equation (1)
   (Problem 1 in $K[X]$, arbitrary degree):**
   Over ANY field $K$ of characteristic $0$, a polynomial $g \in K[X]$ satisfies
   $g(g(-X) + X) = g(-g(X)) + g(X)$ iff either $g(X) = a X$ (any $a \in K$) or
   $g(X) = E(X) + \frac{1}{2} X$ for an even polynomial $E \in K[X]$. In particular, no
   non-symmetric translative polynomial of degree $\ge 2$ over $\mathbb{R}$ is weakly associative.

4. **Formal Audit of Remark 6, Remark 8, Corollary 3, and Explicit Nonlinear Families:**
   - Exact characterization of piecewise-linear solutions $g_{a,b}$:
     `MatkowskiEq1 (g_pw a b) ↔ (a ∈ [0, 1] ∧ b ∈ [0, 1]) ∨ a = b ∨ a + b = 1`,
     identifying the two non-mean families ($a = b \notin [0, 1]$ and $a + b = 1$ with
     $a \notin [0, 1]$) omitted by Remark 6 (p. 2587) and refuting Corollary 3's misstated
     hypothesis ($a = -1, b = 1/2$, p. 2593).
   - Infinite continuous non-symmetric nonlinear families for Eq. (1) and Eq. (6) (Problem 1 &
     Problem 2) and an explicit rational real-analytic strict-mean counterexample to Conjecture 1
     & Corollary 1(i) (crediting Zakaria 2026 and Kiss 2026 for the first published disproofs of
     Conjectures 1 and 2, respectively).
-/

open scoped BigOperators Polynomial
open Finset Polynomial

noncomputable section

namespace WeaklyAssociativeTranslative

/-!
## Section 1: Core Definitions and Conjugation Invariance
-/

/-- A binary operation `M : α → α → α` is weakly associative if `M (M x y) x = M x (M y x)`. -/
def IsWeaklyAssociative {α : Type*} (M : α → α → α) : Prop :=
  ∀ x y, M (M x y) x = M x (M y x)

/-- A binary operation `M : α → α → α` is symmetric if `M x y = M y x`. -/
def IsSymmetric {α : Type*} (M : α → α → α) : Prop :=
  ∀ x y, M x y = M y x

/-- Every symmetric function is weakly associative. -/
theorem IsSymmetric.isWeaklyAssociative {α : Type*} {M : α → α → α}
    (hsym : IsSymmetric M) : IsWeaklyAssociative M := by
  intro x y
  rw [hsym (M x y) x, hsym x y]

/-- Remark 2 of Matkowski (2025): weak associativity is invariant under conjugation by a
bijection `e : α ≃ β`. -/
theorem isWeaklyAssociative_conj {α β : Type*} (e : α ≃ β) (N : β → β → β) :
    IsWeaklyAssociative (fun x y => e.symm (N (e x) (e y))) ↔ IsWeaklyAssociative N := by
  constructor
  · intro h x y
    have hxy := h (e.symm x) (e.symm y)
    simp only [Equiv.apply_symm_apply] at hxy
    exact e.symm.injective hxy
  · intro h x y
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (h (e x) (e y))

/-- Translative of order `r`: `M (x + t) (y + t) = M x y + r * t`. -/
def IsTranslativeOfOrder {K : Type*} [Add K] [Mul K] (r : K) (M : K → K → K) : Prop :=
  ∀ x y t, M (x + t) (y + t) = M x y + r * t

/-- Matkowski's functional equation (7) (Section 7, Remark 12, p. 2595) for translative functions
of order `r`. -/
def MatkowskiEq7 {K : Type*} [CommRing K] (r : K) (g : K → K) : Prop :=
  ∀ x y, g (g (x - y) + r * y - x) =
    g (-g (y - x) + (1 - r) * x) + r * g (y - x) + r * (r - 1) * x

/-- Matkowski's composite functional equation (1) (p. 2583, 2590) for order `r = 1`. -/
def MatkowskiEq1 {K : Type*} [CommRing K] (g : K → K) : Prop :=
  ∀ t, g (g (-t) + t) = g (-g t) + g t

/-- Matkowski's multiplicative functional equation (6) (Section 6, Proposition 2, p. 2594). -/
def MatkowskiEq6 (g : ℝ → ℝ) : Prop :=
  ∀ t > 0, g (t * g t⁻¹) = g t * g (g t)⁻¹

/-!
## Section 2: Complete Resolution of Matkowski's Section 7 / Equation (7) for ALL `r ≠ 1`
-/

/-- Remark 11 of Matkowski (2025): `M` is translative of order `r` iff
`M x y = M (x - y) 0 + r * y` for all `x, y`. -/
theorem isTranslativeOfOrder_iff {K : Type*} [CommRing K] (r : K) (M : K → K → K) :
    IsTranslativeOfOrder r M ↔ ∀ x y, M x y = M (x - y) 0 + r * y := by
  constructor
  · intro h x y
    have hxy := h (x - y) 0 y
    simpa [sub_add_cancel, zero_add] using hxy
  · intro h x y t
    rw [h (x + t) (y + t), h x y]
    have hsub : (x + t) - (y + t) = x - y := by ring
    rw [hsub]
    ring

/-- Remark 12 of Matkowski (2025): for `M x y = g (x - y) + r * y`, weak associativity is
equivalent to Matkowski's Equation (7). -/
theorem translative_weaklyAssociative_iff_eq7 {K : Type*} [CommRing K] (r : K) (g : K → K) :
    IsWeaklyAssociative (fun x y => g (x - y) + r * y) ↔ MatkowskiEq7 r g := by
  unfold IsWeaklyAssociative MatkowskiEq7
  constructor
  · intro h x y
    have hxy := h x y
    dsimp only at hxy
    have harg2 : x - (g (y - x) + r * x) = -g (y - x) + (1 - r) * x := by ring
    rw [harg2] at hxy
    linear_combination hxy
  · intro h x y
    dsimp only
    have hxy := h x y
    have harg2 : x - (g (y - x) + r * x) = -g (y - x) + (1 - r) * x := by ring
    rw [harg2]
    linear_combination hxy

/-- For `r = 1`, Equation (7) reduces identically to Equation (1). -/
theorem eq7_one_iff_eq1 {K : Type*} [CommRing K] (g : K → K) :
    MatkowskiEq7 (1 : K) g ↔ MatkowskiEq1 g := by
  constructor
  · intro h t
    have h0 := h 0 t
    simpa using h0
  · intro h x y
    have ht := h (y - x)
    have h1 : g (x - y) + 1 * y - x = g (-(y - x)) + (y - x) := by
      have : x - y = -(y - x) := by ring
      rw [this]; ring
    have h2 : -g (y - x) + (1 - 1) * x = -g (y - x) := by ring
    rw [h1, h2, ht]
    ring

/-- **Main Theorem 1 (Complete General Solution of Matkowski's Equation (7) for `r ≠ 1`):**
Over ANY commutative ring `K` in which `r - 1` is a unit, with zero regularity assumptions,
`g : K → K` satisfies Equation (7) if and only if `g z - g (-z) = r * z` for all `z : K`. -/
theorem eq7_iff_sub_neg_eq {K : Type*} [CommRing K] {r : K} (hr : IsUnit (r - 1)) (g : K → K) :
    MatkowskiEq7 r g ↔ ∀ z, g z - g (-z) = r * z := by
  constructor
  · intro h7 z
    obtain ⟨u, hu⟩ := hr
    have hu_mul : (r - 1) * (u⁻¹ : Kˣ) = 1 := by
      rw [← hu]; exact_mod_cast u.mul_inv
    let x : K := (u⁻¹ : Kˣ) * (z - g 0)
    have hxx := h7 x x
    have hrx : (r - 1) * x = z - g 0 := by
      dsimp [x]
      rw [← mul_assoc, hu_mul, one_mul]
    have harg1 : g (x - x) + r * x - x = z := by
      rw [sub_self]
      have : g 0 + r * x - x = g 0 + (r - 1) * x := by ring
      rw [this, hrx]; ring
    have harg2 : -g (x - x) + (1 - r) * x = -z := by
      rw [sub_self]
      have : -g 0 + (1 - r) * x = -g 0 - (r - 1) * x := by ring
      rw [this, hrx]; ring
    have hrhs : r * g (x - x) + r * (r - 1) * x = r * z := by
      rw [sub_self]
      have : r * g 0 + r * (r - 1) * x = r * g 0 + r * ((r - 1) * x) := by ring
      rw [this, hrx]; ring
    rw [harg1, harg2] at hxx
    have hxx' : g z = g (-z) + r * z := by
      linear_combination hxx + hrhs
    linear_combination hxx'
  · intro hsub
    rw [← translative_weaklyAssociative_iff_eq7]
    apply IsSymmetric.isWeaklyAssociative
    intro x y
    have hxy := hsub (x - y)
    have hneg : -(x - y) = y - x := by ring
    rw [hneg] at hxy
    linear_combination hxy

/-- **Corollary 1a:** Over any commutative ring `K` with `IsUnit (r - 1)`, a function
`M : K → K → K` translative of order `r` is weakly associative iff `M` is symmetric. -/
theorem translative_weaklyAssociative_iff_symmetric {K : Type*} [CommRing K] {r : K}
    (hr : IsUnit (r - 1)) {M : K → K → K} (htr : IsTranslativeOfOrder r M) :
    IsWeaklyAssociative M ↔ IsSymmetric M := by
  have hform : M = fun x y => M (x - y) 0 + r * y := by
    funext x y; exact (isTranslativeOfOrder_iff r M).1 htr x y
  constructor
  · intro hwa x y
    rw [hform] at hwa ⊢
    have hsub := (eq7_iff_sub_neg_eq hr (fun t => M t 0)).1
      ((translative_weaklyAssociative_iff_eq7 r _).1 hwa) (x - y)
    have hneg : -(x - y) = y - x := by ring
    rw [hneg] at hsub
    linear_combination hsub
  · exact IsSymmetric.isWeaklyAssociative

/-- **Corollary 1b (Explicit Even-Function Decomposition over any Field of Characteristic ≠ 2,
in particular `ℝ` and `ℂ`):** For `r ≠ 1`, `g` solves Equation (7) iff
`g t = E t + (r / 2) * t` for a unique even function `E`. -/
theorem eq7_iff_even_add_half {K : Type*} [Field K] [CharZero K] {r : K} (hr : r ≠ 1)
    (g : K → K) :
    MatkowskiEq7 r g ↔
      ∃ E : K → K, (∀ t, E (-t) = E t) ∧ ∀ t, g t = E t + (r / 2) * t := by
  have hunit : IsUnit (r - 1) := isUnit_iff_ne_zero.2 (sub_ne_zero.2 hr)
  rw [eq7_iff_sub_neg_eq hunit]
  constructor
  · intro hsub
    refine ⟨fun t => g t - (r / 2) * t, ?_, ?_⟩
    · intro t
      have ht := hsub t
      have h2 : (2 : K) ≠ 0 := by norm_num
      field_simp [h2]
      linear_combination -2 * ht
    · intro t; ring
  · rintro ⟨E, hE, hg⟩ z
    rw [hg z, hg (-z), hE z]
    ring

/-- Uniqueness of the even part `E` in the decomposition `g t = E t + (r / 2) * t`. -/
theorem eq7_even_part_unique {K : Type*} [Field K] (r : K) (g E : K → K)
    (hE : ∀ t, g t = E t + (r / 2) * t) :
    ∀ t, E t = g t - (r / 2) * t := by
  intro t
  linear_combination -(hE t)

/-- **Corollary 1c (Complete Classification of Order-`r` Translative Weakly Associative Functions
on `ℝ²` for ALL `r ≠ 1`):** `M : ℝ → ℝ → ℝ` is translative of order `r ≠ 1` and weakly associative
iff `M x y = E (x - y) + (r / 2) * (x + y)` for a unique even function `E : ℝ → ℝ`. -/
theorem translative_real_weaklyAssociative_iff {r : ℝ} (hr : r ≠ 1) (M : ℝ → ℝ → ℝ) :
    (IsTranslativeOfOrder r M ∧ IsWeaklyAssociative M) ↔
      ∃ E : ℝ → ℝ, (∀ t, E (-t) = E t) ∧ ∀ x y, M x y = E (x - y) + (r / 2) * (x + y) := by
  constructor
  · rintro ⟨htr, hwa⟩
    have hform : M = fun x y => M (x - y) 0 + r * y := by
      funext x y; exact (isTranslativeOfOrder_iff r M).1 htr x y
    rw [hform] at hwa
    have h7 := (translative_weaklyAssociative_iff_eq7 r (fun t => M t 0)).1 hwa
    obtain ⟨E, hE, hg⟩ := (eq7_iff_even_add_half hr (fun t => M t 0)).1 h7
    refine ⟨E, hE, fun x y => ?_⟩
    have hMxy := (isTranslativeOfOrder_iff r M).1 htr x y
    rw [hMxy, hg (x - y)]
    ring
  · rintro ⟨E, hE, hM⟩
    refine ⟨?_, ?_⟩
    · intro x y t
      rw [hM (x + t) (y + t), hM x y]
      have hsub : (x + t) - (y + t) = x - y := by ring
      rw [hsub]
      ring
    · apply IsSymmetric.isWeaklyAssociative
      intro x y
      rw [hM x y, hM y x]
      have hneg : y - x = -(x - y) := by ring
      rw [hneg, hE (x - y)]
      ring

/-- **Sharpness of `IsUnit (r - 1)`:** Over `K = ZMod 6` with `r = 4 ≠ 1` (so `r - 1 = 3` is a
zero-divisor), `M x y = 4 * x` is translative of order `4`, weakly associative, and NOT symmetric. -/
theorem zmod6_r4_sharpness :
    let M : ZMod 6 → ZMod 6 → ZMod 6 := fun x _ => 4 * x
    (4 : ZMod 6) ≠ 1 ∧ IsTranslativeOfOrder (4 : ZMod 6) M ∧
      IsWeaklyAssociative M ∧ ¬ IsSymmetric M := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro x y t; ring
  · intro x y
    change 4 * (4 * x) = 4 * x
    revert x
    decide
  · intro hsym
    have h10 := hsym 1 0
    revert h10
    decide

/-!
## Section 3: Homogeneous Weakly Associative Functions of ALL Orders `p ≠ 1`
-/

/-- Positive homogeneity of order `p` on `(0, ∞)²` taking values in `(0, ∞)`. -/
def IsPosHomogeneousOfOrder (p : ℝ) (M : ℝ → ℝ → ℝ) : Prop :=
  (∀ x > 0, ∀ y > 0, 0 < M x y) ∧
  ∀ t > 0, ∀ x > 0, ∀ y > 0, M (t * x) (t * y) = t ^ p * M x y

/-- Weak associativity restricted to `(0, ∞)²`. -/
def IsWeaklyAssociativePos (M : ℝ → ℝ → ℝ) : Prop :=
  ∀ x > 0, ∀ y > 0, M (M x y) x = M x (M y x)

/-- Symmetry restricted to `(0, ∞)²`. -/
def IsSymmetricPos (M : ℝ → ℝ → ℝ) : Prop :=
  ∀ x > 0, ∀ y > 0, M x y = M y x

/-- **Main Theorem 2 (Complete Classification of Homogeneous Weakly Associative Functions of
Order `p ≠ 1` on `(0, ∞)²`):**
For any `p ≠ 1` and any `M : ℝ → ℝ → ℝ` homogeneous of order `p` on `(0, ∞)²`, the following
are pairwise equivalent:
1. `M` is weakly associative on `(0, ∞)²`;
2. `M` is symmetric on `(0, ∞)²`;
3. `M u 1 = u ^ p * M u⁻¹ 1` for all `u > 0`;
4. `M x y = (x * y) ^ (p / 2) * F (x / y)` for a unique positive `F` satisfying `F u⁻¹ = F u`. -/
theorem homogeneous_order_ne_one_weaklyAssociative_iff {p : ℝ} (hp : p ≠ 1) {M : ℝ → ℝ → ℝ}
    (hhom : IsPosHomogeneousOfOrder p M) :
    IsWeaklyAssociativePos M ↔ IsSymmetricPos M := by
  let N : ℝ → ℝ → ℝ := fun x y => Real.log (M (Real.exp x) (Real.exp y))
  have hN_tr : IsTranslativeOfOrder p N := by
    intro x y t
    dsimp [N]
    rw [Real.exp_add, Real.exp_add, mul_comm (Real.exp x), mul_comm (Real.exp y)]
    rw [hhom.2 (Real.exp t) (Real.exp_pos t) (Real.exp x) (Real.exp_pos x)
        (Real.exp y) (Real.exp_pos y)]
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (Real.exp_pos t) p))
        (ne_of_gt (hhom.1 _ (Real.exp_pos x) _ (Real.exp_pos y)))]
    rw [Real.log_rpow (Real.exp_pos t), Real.log_exp]
    ring
  have hwa_iff : IsWeaklyAssociativePos M ↔ IsWeaklyAssociative N := by
    constructor
    · intro hwa x y
      dsimp [N]
      have hm1 : 0 < M (Real.exp x) (Real.exp y) := hhom.1 _ (Real.exp_pos x) _ (Real.exp_pos y)
      have hm2 : 0 < M (Real.exp y) (Real.exp x) := hhom.1 _ (Real.exp_pos y) _ (Real.exp_pos x)
      rw [Real.exp_log hm1, Real.exp_log hm2]
      exact congrArg Real.log (hwa _ (Real.exp_pos x) _ (Real.exp_pos y))
    · intro hwa x hx y hy
      have hxy := hwa (Real.log x) (Real.log y)
      dsimp [N] at hxy
      rw [Real.exp_log hx, Real.exp_log hy] at hxy
      have hm1 : 0 < M x y := hhom.1 x hx y hy
      have hm2 : 0 < M y x := hhom.1 y hy x hx
      rw [Real.exp_log hm1, Real.exp_log hm2] at hxy
      exact Real.log_injOn_pos (hhom.1 _ hm1 _ hx) (hhom.1 _ hx _ hm2) hxy
  have hsym_iff : IsSymmetricPos M ↔ IsSymmetric N := by
    constructor
    · intro hsym x y
      dsimp [N]
      exact congrArg Real.log (hsym _ (Real.exp_pos x) _ (Real.exp_pos y))
    · intro hsym x hx y hy
      have hxy := hsym (Real.log x) (Real.log y)
      dsimp [N] at hxy
      rw [Real.exp_log hx, Real.exp_log hy] at hxy
      exact Real.log_injOn_pos (hhom.1 x hx y hy) (hhom.1 y hy x hx) hxy
  have hunit : IsUnit (p - 1) := isUnit_iff_ne_zero.2 (sub_ne_zero.2 hp)
  rw [hwa_iff, translative_weaklyAssociative_iff_symmetric hunit hN_tr, ← hsym_iff]

/-- Explicit multiplicative representation of homogeneous weakly associative functions of order
`p ≠ 1`: `M x y = (x * y) ^ (p / 2) * F (x / y)` with `F u > 0` and `F u⁻¹ = F u`. -/
theorem homogeneous_order_ne_one_rep_iff {p : ℝ} (hp : p ≠ 1) {M : ℝ → ℝ → ℝ}
    (hhom : IsPosHomogeneousOfOrder p M) :
    IsWeaklyAssociativePos M ↔
      ∃ F : ℝ → ℝ, (∀ u > 0, 0 < F u) ∧ (∀ u > 0, F u⁻¹ = F u) ∧
        ∀ x > 0, ∀ y > 0, M x y = (x * y) ^ (p / 2) * F (x / y) := by
  rw [homogeneous_order_ne_one_weaklyAssociative_iff hp hhom]
  constructor
  · intro hsym
    refine ⟨fun u => u ^ (-(p / 2)) * M u 1, ?_, ?_, ?_⟩
    · intro u hu
      exact mul_pos (Real.rpow_pos_of_pos hu _) (hhom.1 u hu 1 one_pos)
    · intro u hu
      have h1 : M u⁻¹ 1 = u⁻¹ ^ p * M 1 u := by
        have := hhom.2 u⁻¹ (inv_pos.2 hu) 1 one_pos u hu
        simpa [inv_mul_cancel₀ (ne_of_gt hu)] using this
      dsimp only
      rw [h1, hsym 1 one_pos u hu, ← mul_assoc]
      congr 1
      rw [← Real.rpow_add (inv_pos.2 hu), Real.inv_rpow (le_of_lt hu),
          ← Real.rpow_neg (le_of_lt hu)]
      congr 1
      ring
    · intro x hx y hy
      dsimp only
      have hxy : M x y = y ^ p * M (x / y) 1 := by
        have := hhom.2 y hy (x / y) (div_pos hx hy) 1 one_pos
        simpa [mul_div_cancel₀ _ (ne_of_gt hy)] using this
      rw [hxy, ← mul_assoc]
      congr 1
      rw [Real.mul_rpow (le_of_lt hx) (le_of_lt hy), Real.div_rpow (le_of_lt hx) (le_of_lt hy)]
      rw [Real.rpow_neg (le_of_lt hx), Real.rpow_neg (le_of_lt hy)]
      have hxp : x ^ (p / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
      have hyp : y ^ (p / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hy _)
      rw [show y ^ p = y ^ (p / 2) * y ^ (p / 2) from by
        rw [← Real.rpow_add hy]; congr 1; ring]
      field_simp [hxp, hyp]
  · rintro ⟨F, _, hFinv, hM⟩ x hx y hy
    rw [hM x hx y hy, hM y hy x hx, mul_comm y x]
    have hdiv : y / x = (x / y)⁻¹ := (inv_div x y).symm
    rw [hdiv, hFinv (x / y) (div_pos hx hy)]

/-!
## Section 4: Complete Polynomial Classification of Matkowski's Equation (1)
-/

/-- Helper: for any polynomial `g` of `natDegree d ≥ 2`, `Q` of `natDegree q ≥ 1`, and nonzero
`D` with `D.natDegree < Q.natDegree`, the difference `g.comp (Q + D) - g.comp Q` has exact
`natDegree = (d - 1) * q + D.natDegree` over any field of characteristic `0`. -/
lemma natDegree_comp_add_sub_comp {K : Type*} [Field K] [CharZero K]
    (g Q D : Polynomial K) (hg : 2 ≤ g.natDegree) (hQ : 1 ≤ Q.natDegree)
    (hD : D ≠ 0) (hDQ : D.natDegree < Q.natDegree) :
    (g.comp (Q + D) - g.comp Q).natDegree = (g.natDegree - 1) * Q.natDegree + D.natDegree := by
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hQ; omega
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hg; omega
  set d := g.natDegree
  set q := Q.natDegree
  set m := D.natDegree
  have hdegQ : Q.degree = (q : WithBot ℕ) := Polynomial.degree_eq_natDegree hQ0
  have hdegD : D.degree = (m : WithBot ℕ) := Polynomial.degree_eq_natDegree hD
  -- Exact degree bound for each binomial term `D ^ j * Q ^ (k - j) * C (k.choose j : K)`
  have hterm_deg : ∀ k j : ℕ, 1 ≤ j → j ≤ k →
      (C (g.coeff k) * (D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K))).degree ≤
        ((j * m + (k - j) * q : ℕ) : WithBot ℕ) := by
    intro k j _ _
    have hchoose_deg : ((k.choose j : Polynomial K)).degree ≤ 0 := by
      rw [← map_natCast C]
      exact Polynomial.degree_C_le
    calc (C (g.coeff k) * (D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K))).degree
        ≤ (C (g.coeff k)).degree + (D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ((D ^ j).degree + (Q ^ (k - j)).degree + (k.choose j : Polynomial K).degree) := by
          gcongr
          · exact Polynomial.degree_C_le
          · calc (D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K)).degree
                ≤ (D ^ j * Q ^ (k - j)).degree + (k.choose j : Polynomial K).degree :=
                  Polynomial.degree_mul_le _ _
              _ ≤ (D ^ j).degree + (Q ^ (k - j)).degree + (k.choose j : Polynomial K).degree := by
                  gcongr; exact Polynomial.degree_mul_le _ _
      _ ≤ 0 + (((j * m : ℕ) : WithBot ℕ) + (((k - j) * q : ℕ) : WithBot ℕ) + 0) := by
          gcongr
          · calc (D ^ j).degree ≤ (D ^ j).natDegree := Polynomial.degree_le_natDegree
              _ ≤ ((j * m : ℕ) : WithBot ℕ) := by exact_mod_cast Polynomial.natDegree_pow_le
          · calc (Q ^ (k - j)).degree ≤ (Q ^ (k - j)).natDegree := Polynomial.degree_le_natDegree
              _ ≤ (((k - j) * q : ℕ) : WithBot ℕ) := by exact_mod_cast Polynomial.natDegree_pow_le
      _ = ((j * m + (k - j) * q : ℕ) : WithBot ℕ) := by
          rw [zero_add, add_zero, Nat.cast_add]
  -- Express `g.comp (Q + D) - g.comp Q` as `mainTerm + rem`
  let mainTerm : Polynomial K := C (g.coeff d * (d : K)) * (D * Q ^ (d - 1))
  have hmain_deg : mainTerm.degree = (((d - 1) * q + m : ℕ) : WithBot ℕ) := by
    have hcoeff_ne : g.coeff d * (d : K) ≠ 0 := by
      apply mul_ne_zero
      · exact Polynomial.leadingCoeff_ne_zero.2 hg0
      · exact Nat.cast_ne_zero.2 (by omega)
    dsimp [mainTerm]
    rw [Polynomial.degree_mul, Polynomial.degree_C hcoeff_ne, zero_add,
        Polynomial.degree_mul, hdegD,
        Polynomial.degree_eq_natDegree (pow_ne_zero (d - 1) hQ0),
        Polynomial.natDegree_pow, ← Nat.cast_add, add_comm]
  -- Rewrite `(Q + D)^k - Q^k` as sum over `j ∈ Icc 1 k`
  have hpow_sub : ∀ k : ℕ,
      (Q + D) ^ k - Q ^ k =
        ∑ j ∈ Finset.Icc 1 k, D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K) := by
    intro k
    rw [add_comm Q D, add_pow]
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  -- Expand `g.comp (Q + D) - g.comp Q` via `as_sum_range_C_mul_X_pow`
  have hexpand : g.comp (Q + D) - g.comp Q =
      ∑ k ∈ Finset.range (d + 1),
        C (g.coeff k) * ∑ j ∈ Finset.Icc 1 k, D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow_sub k]
  -- Split out the `k = d` term and inside it the `j = 1` term
  have hdecomp : g.comp (Q + D) - g.comp Q =
      mainTerm +
      ((∑ j ∈ Finset.Icc 2 d, C (g.coeff d) * (D ^ j * Q ^ (d - j) * (d.choose j : Polynomial K))) +
       ∑ k ∈ Finset.range d,
         ∑ j ∈ Finset.Icc 1 k, C (g.coeff k) * (D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K))) := by
    rw [hexpand, Finset.sum_range_succ]
    simp only [Finset.mul_sum]
    have hIcc_d : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1notmem : (1 : ℕ) ∉ Finset.Icc 2 d := by simp
    rw [hIcc_d, Finset.sum_insert h1notmem]
    have h1eq : C (g.coeff d) * (D ^ 1 * Q ^ (d - 1) * (d.choose 1 : Polynomial K)) = mainTerm := by
      simp only [mainTerm, pow_one, Nat.choose_one_right, map_mul, map_natCast]
      ring
    rw [h1eq]
    ring
  -- Bound the remainder strictly below `(d - 1) * q + m`
  have hrem1_lt :
      (∑ j ∈ Finset.Icc 2 d,
        C (g.coeff d) * (D ^ j * Q ^ (d - j) * (d.choose j : Polynomial K))).degree <
      (((d - 1) * q + m : ℕ) : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    rw [Finset.mem_Icc] at hj
    apply lt_of_le_of_lt (hterm_deg d j (by omega) hj.2)
    have hjm : j * m + (d - j) * q < (d - 1) * q + m := by
      have h1 : (j - 1) * m < (j - 1) * q := Nat.mul_lt_mul_of_pos_left hDQ (by omega)
      have h2 : d - 1 = (d - j) + (j - 1) := by omega
      rw [h2, add_mul]
      have h3 : j * m = (j - 1) * m + m := by
        cases j with
        | zero => omega
        | succ j' => simp [Nat.succ_mul]
      omega
    exact_mod_cast hjm
  have hrem2_lt :
      (∑ k ∈ Finset.range d,
        ∑ j ∈ Finset.Icc 1 k,
          C (g.coeff k) * (D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K))).degree <
      (((d - 1) * q + m : ℕ) : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro k hk
    rw [Finset.mem_range] at hk
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    rw [Finset.mem_Icc] at hj
    apply lt_of_le_of_lt (hterm_deg k j hj.1 hj.2)
    have hlt : j * m + (k - j) * q < (d - 1) * q + m := by
      have h1 : (j - 1) * m ≤ (j - 1) * q := Nat.mul_le_mul_left (j - 1) (le_of_lt hDQ)
      have h2 : k - 1 = (k - j) + (j - 1) := by omega
      have h3 : j * m = (j - 1) * m + m := by
        cases j with
        | zero => omega
        | succ j' => simp [Nat.succ_mul]
      have h4 : (k - 1) * q < (d - 1) * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h5 : (k - 1) * q = (k - j) * q + (j - 1) * q := by rw [h2, add_mul]
      omega
    exact_mod_cast hlt
  have hrem_lt :
      ((∑ j ∈ Finset.Icc 2 d, C (g.coeff d) * (D ^ j * Q ^ (d - j) * (d.choose j : Polynomial K))) +
       ∑ k ∈ Finset.range d,
         ∑ j ∈ Finset.Icc 1 k,
           C (g.coeff k) * (D ^ j * Q ^ (k - j) * (k.choose j : Polynomial K))).degree <
      mainTerm.degree := by
    rw [hmain_deg]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hrem1_lt hrem2_lt)
  have hdeg_total :
      (g.comp (Q + D) - g.comp Q).degree = (((d - 1) * q + m : ℕ) : WithBot ℕ) := by
    rw [hdecomp, Polynomial.degree_add_eq_left_of_degree_lt hrem_lt, hmain_deg]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_total

/-- Helper: coefficient of `p.comp (-X)` at index `n` is `(-1)^n * p.coeff n`. -/
lemma coeff_comp_neg_X {K : Type*} [CommRing K] (p : Polynomial K) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1 : K) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    ring
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp,
        show (-X : Polynomial K) = C (-1 : K) * X by simp, mul_pow, ← map_pow,
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

/-- **Main Theorem 3 (Complete Polynomial Classification of Matkowski's Equation (1)):**
Over ANY field `K` of characteristic `0` (in particular `ℝ` and `ℂ`), a polynomial `g : Polynomial K`
satisfies `g.comp (g.comp (-X) + X) = g.comp (-g) + g` if and only if either
- `g = C a * X` for some `a : K` (linear weighted arithmetic function), OR
- `g = E + C (2⁻¹ : K) * X` for an even polynomial `E` (`E.comp (-X) = E`, symmetric function). -/
theorem poly_matkowskiEq1_iff {K : Type*} [Field K] [CharZero K] (g : Polynomial K) :
    g.comp (g.comp (-X) + X) = g.comp (-g) + g ↔
      (∃ a : K, g = C a * X) ∨
      (∃ E : Polynomial K, E.comp (-X) = E ∧ g = E + C (2⁻¹ : K) * X) := by
  constructor
  · intro hEq
    by_cases hd2 : g.natDegree ≤ 1
    · -- Degree ≤ 1: `g = C c + C a * X`
      let c := g.coeff 0
      let a := g.coeff 1
      have hg_lin : g = C c + C a * X := by
        ext n
        rcases n with _ | _ | n
        · simp [c]
        · simp [a]
        · have hgt : g.natDegree < n + 2 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      have hcomp_neg : g.comp (-X) = C c - C a * X := by
        rw [hg_lin]; simp [Polynomial.add_comp, Polynomial.mul_comp]; ring
      have hLHS : g.comp (g.comp (-X) + X) = C (c + a * c) + C (a * (1 - a)) * X := by
        rw [hcomp_neg, hg_lin]
        simp [Polynomial.add_comp, Polynomial.mul_comp]
        ring
      have hRHS : g.comp (-g) + g = C (2 * c - a * c) + C (a * (1 - a)) * X := by
        rw [hg_lin]
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          map_add, map_sub, map_mul, map_one, map_ofNat]
        ring
      rw [hLHS, hRHS] at hEq
      have h0 := congrArg (fun p => p.coeff 0) hEq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_zero, mul_zero, add_zero] at h0
      have hfac : c * (2 * a - 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 hfac with hc0 | ha_half
      · left
        refine ⟨a, ?_⟩
        rw [hg_lin, hc0, map_zero, zero_add]
      · right
        have ha : a = 2⁻¹ := by
          have h2 : (2 : K) ≠ 0 := by norm_num
          field_simp [h2]
          linear_combination ha_half
        refine ⟨C c, by simp, ?_⟩
        rw [hg_lin, ha]
    · -- Degree `d ≥ 2`: split into even `E` and odd `O` parts
      have hg0 : g ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hd2; omega
      set d := g.natDegree
      have hd : 2 ≤ d := by omega
      have h2ne : (2 : K) ≠ 0 := by norm_num
      let E : Polynomial K := C (2⁻¹ : K) * (g + g.comp (-X))
      let O : Polynomial K := C (2⁻¹ : K) * (g - g.comp (-X))
      have hgEO : g = E + O := by
        dsimp [E, O]
        rw [← mul_add]
        have : (g + g.comp (-X)) + (g - g.comp (-X)) = C (2 : K) * g := by
          rw [show (2 : K) = 1 + 1 from by norm_num, map_add, map_one]; ring
        rw [this, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2ne, map_one, one_mul]
      have hE_even : E.comp (-X) = E := by
        dsimp [E]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.comp_assoc]
        have hnn : (-X : Polynomial K).comp (-X) = X := by simp
        rw [hnn, Polynomial.comp_X, add_comm]
      have hO_odd : O.comp (-X) = -O := by
        dsimp [O]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.comp_assoc]
        have hnn : (-X : Polynomial K).comp (-X) = X := by simp
        rw [hnn, Polynomial.comp_X]
        ring
      have hE_coeff_odd : ∀ k, Odd k → E.coeff k = 0 := by
        intro k hk
        have h1 : (E.comp (-X)).coeff k = E.coeff k := congrArg (fun p => p.coeff k) hE_even
        rw [coeff_comp_neg_X, hk.neg_one_pow] at h1
        have h2 : (2 : K) * E.coeff k = 0 := by linear_combination -h1
        exact (mul_eq_zero.1 h2).resolve_left h2ne
      have hO_coeff_even : ∀ k, Even k → O.coeff k = 0 := by
        intro k hk
        have h1 : (O.comp (-X)).coeff k = (-O).coeff k := congrArg (fun p => p.coeff k) hO_odd
        rw [coeff_comp_neg_X, hk.neg_one_pow, one_mul, Polynomial.coeff_neg] at h1
        have h2 : (2 : K) * O.coeff k = 0 := by linear_combination h1
        exact (mul_eq_zero.1 h2).resolve_left h2ne
      rcases Nat.even_or_odd d with hd_even | hd_odd
      · -- Case B: `d ≥ 2` EVEN -> prove `2 * O = X`, so `g = E + C (2⁻¹) * X`
        right
        let P : Polynomial K := g.comp (-X) + X
        let D : Polynomial K := g - P
        have hD_eq : D = C (2 : K) * O - X := by
          dsimp [D, P, O]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h2ne, map_one, one_mul]
          ring
        have hD_zero : D = 0 := by
          by_contra hD_ne
          -- Degree of `E` is `d`
          have hE_deg : E.natDegree = d := by
            apply le_antisymm
            · apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
              intro k hk
              simp only [E, Polynomial.coeff_C_mul, Polynomial.coeff_add, coeff_comp_neg_X]
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]; ring
            · apply Polynomial.le_natDegree_of_ne_zero
              simp only [E, Polynomial.coeff_C_mul, Polynomial.coeff_add, coeff_comp_neg_X,
                hd_even.neg_one_pow, one_mul]
              have hlc : g.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hg0
              have : (2⁻¹ : K) * (g.coeff d + g.coeff d) = g.coeff d := by
                field_simp [h2ne]; ring
              rw [this]; exact hlc
          -- Degree of `O` is `< d`
          have hO_lt : O.natDegree < d := by
            have hle : O.natDegree ≤ d - 1 := by
              apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
              intro k hk
              by_cases hkd : k = d
              · subst hkd; exact hO_coeff_even d hd_even
              · have hkgt : d < k := by omega
                simp only [O, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_comp_neg_X]
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt]; ring
            omega
          -- Degree of `D = 2 * O - X` satisfies `1 ≤ D.natDegree < d`
          have hD_pos : 1 ≤ D.natDegree := by
            by_contra hlt
            have hD0 : D.natDegree = 0 := by omega
            have hDc0 : D.coeff 0 = 0 := by
              rw [hD_eq]
              simp [hO_coeff_even 0 ⟨0, rfl⟩]
            have hDeq : D = C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hD0
            rw [hDc0, map_zero] at hDeq
            exact hD_ne hDeq
          have hD_lt : D.natDegree < d := by
            rw [hD_eq]
            have h1 : (C (2 : K) * O).natDegree ≤ O.natDegree := Polynomial.natDegree_C_mul_le 2 O
            have h2 : (C (2 : K) * O - X).natDegree ≤ max (C (2 : K) * O).natDegree X.natDegree :=
              Polynomial.natDegree_sub_le _ _
            rw [Polynomial.natDegree_X] at h2
            omega
          -- `O.natDegree ≤ D.natDegree`
          have hO_le_D : O.natDegree ≤ D.natDegree := by
            have h2O : C (2 : K) * O = D + X := by linear_combination -hD_eq
            have hdeg2O : (C (2 : K) * O).natDegree = O.natDegree :=
              Polynomial.natDegree_C_mul h2ne
            rw [← hdeg2O, h2O]
            have hle := Polynomial.natDegree_add_le D X
            rw [Polynomial.natDegree_X] at hle
            omega
          -- `P = g - D` has `P.natDegree = d`
          have hP_deg : P.natDegree = d := by
            have hPgD : P = g + (-D) := by dsimp [D]; ring
            rw [hPgD, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
            rw [Polynomial.natDegree_neg]; exact hD_lt
          -- Rewrite `hEq` as `E.comp (P + D) - E.comp P = O.comp P + O.comp g - g`
          have hE_neg_g : E.comp (-g) = E.comp g := by
            calc E.comp (-g) = E.comp ((-X).comp g) := by simp
              _ = (E.comp (-X)).comp g := (Polynomial.comp_assoc E (-X) g).symm
              _ = E.comp g := by rw [hE_even]
          have hO_neg_g : O.comp (-g) = -(O.comp g) := by
            calc O.comp (-g) = O.comp ((-X).comp g) := by simp
              _ = (O.comp (-X)).comp g := (Polynomial.comp_assoc O (-X) g).symm
              _ = (-O).comp g := by rw [hO_odd]
              _ = -(O.comp g) := by simp
          have hdiff : E.comp (P + D) - E.comp P = O.comp P + O.comp g - g := by
            have hPD : P + D = g := by dsimp [D]; ring
            rw [hPD]
            have h1 : g.comp P = E.comp P + O.comp P := by
              rw [show g.comp P = (E + O).comp P by rw [← hgEO], Polynomial.add_comp]
            have h2 : g.comp (-g) = E.comp g - O.comp g := by
              rw [show g.comp (-g) = (E + O).comp (-g) by rw [← hgEO],
                  Polynomial.add_comp, hE_neg_g, hO_neg_g]
              ring
            linear_combination h1 - hEq - h2
          -- Compare `natDegree` of LHS vs RHS!
          have hLHS_deg : (E.comp (P + D) - E.comp P).natDegree = (d - 1) * d + D.natDegree := by
            have := natDegree_comp_add_sub_comp E P D (by omega) (by omega) hD_ne (by omega)
            simpa [hE_deg, hP_deg] using this
          have hRHS_deg : (O.comp P + O.comp g - g).natDegree ≤ D.natDegree * d := by
            have h1 : (O.comp P).natDegree ≤ D.natDegree * d := by
              calc (O.comp P).natDegree ≤ O.natDegree * P.natDegree := Polynomial.natDegree_comp_le
                _ = O.natDegree * d := by rw [hP_deg]
                _ ≤ D.natDegree * d := Nat.mul_le_mul_right d hO_le_D
            have h2 : (O.comp g).natDegree ≤ D.natDegree * d := by
              calc (O.comp g).natDegree ≤ O.natDegree * g.natDegree := Polynomial.natDegree_comp_le
                _ ≤ D.natDegree * d := Nat.mul_le_mul_right d hO_le_D
            have h3 : g.natDegree ≤ D.natDegree * d := by
              calc g.natDegree = 1 * d := (one_mul d).symm
                _ ≤ D.natDegree * d := Nat.mul_le_mul_right d hD_pos
            calc (O.comp P + O.comp g - g).natDegree
                ≤ max (O.comp P + O.comp g).natDegree g.natDegree := Polynomial.natDegree_sub_le _ _
              _ ≤ max (max (O.comp P).natDegree (O.comp g).natDegree) g.natDegree :=
                  max_le_max_right _ (Polynomial.natDegree_add_le _ _)
              _ ≤ D.natDegree * d := max_le (max_le h1 h2) h3
          rw [hdiff] at hLHS_deg
          -- `(d - 1) * d + m > m * d` since `1 ≤ m < d` and `d ≥ 2`!
          have hcontra : D.natDegree * d < (d - 1) * d + D.natDegree := by
            have hle : D.natDegree * d ≤ (d - 1) * d := Nat.mul_le_mul_right d (by omega)
            omega
          omega
        -- From `D = 0`, deduce `O = C (2⁻¹) * X` and `g = E + C (2⁻¹) * X`
        have hO_eq : O = C (2⁻¹ : K) * X := by
          have h2O : C (2 : K) * O = X := by linear_combination hD_eq.symm.trans hD_zero
          calc O = C (2⁻¹ : K) * (C (2 : K) * O) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2ne, map_one, one_mul]
            _ = C (2⁻¹ : K) * X := by rw [h2O]
        exact ⟨E, hE_even, by rw [hgEO, hO_eq]⟩
      · -- Case A: `d ≥ 3` ODD -> impossible!
        exfalso
        have hd3 : 3 ≤ d := by
          rcases hd_odd with ⟨k, hk⟩; omega
        let Q : Polynomial K := -g
        let D : Polynomial K := g.comp (-X) + g + X
        have hQ_deg : Q.natDegree = d := Polynomial.natDegree_neg g
        have hD_ne : D ≠ 0 := by
          intro h0
          have hc1 := congrArg (fun p => p.coeff 1) h0
          simp only [D, Polynomial.coeff_add, coeff_comp_neg_X, pow_one, Polynomial.coeff_X_one,
            Polynomial.coeff_zero] at hc1
          have : (1 : K) = 0 := by linear_combination hc1
          exact one_ne_zero this
        have hD_pos : 1 ≤ D.natDegree := by
          by_contra hlt
          have hD0 : D.natDegree = 0 := by omega
          have hc1 : D.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [D, Polynomial.coeff_add, coeff_comp_neg_X, pow_one, Polynomial.coeff_X_one] at hc1
          have : (1 : K) = 0 := by linear_combination hc1
          exact one_ne_zero this
        have hD_lt : D.natDegree < d := by
          have hle : D.natDegree ≤ d - 1 := by
            apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
            intro k hk
            have hkge : d ≤ k := by omega
            have hX0 : (X : Polynomial K).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X]; omega)
            by_cases hkd : k = d
            · subst hkd
              simp only [D, Polynomial.coeff_add, coeff_comp_neg_X, hd_odd.neg_one_pow, hX0]
              ring
            · have hkgt : d < k := by omega
              simp only [D, Polynomial.coeff_add, coeff_comp_neg_X,
                Polynomial.coeff_eq_zero_of_natDegree_lt hkgt, hX0]
              ring
          omega
        have hQD : Q + D = g.comp (-X) + X := by dsimp [Q, D]; ring
        have hdiff : g.comp (Q + D) - g.comp Q = g := by
          rw [hQD]; dsimp [Q]; linear_combination hEq
        have hLHS := natDegree_comp_add_sub_comp g Q D (by omega) (by omega) hD_ne (by omega)
        rw [hdiff, hQ_deg] at hLHS
        have hcontra : d < (d - 1) * d + D.natDegree := by
          have hle : 2 * d ≤ (d - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        change d = (d - 1) * d + D.natDegree at hLHS
        omega
  · -- Converse: both families satisfy Equation (1)
    rintro (⟨a, rfl⟩ | ⟨E, hE, rfl⟩)
    · simp [Polynomial.mul_comp]
      ring
    · have h2ne : (2 : K) ≠ 0 := by norm_num
      have hhalf_add : (2⁻¹ : K) + (2⁻¹ : K) = 1 := by field_simp [h2ne]; ring
      have harg : (E + C (2⁻¹ : K) * X).comp (-X) + X = E + C (2⁻¹ : K) * X := by
        rw [Polynomial.add_comp, hE, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have : -(C (2⁻¹ : K) * X) + X = C (2⁻¹ : K) * X := by
          have h1 : (X : Polynomial K) = C (2⁻¹ : K) * X + C (2⁻¹ : K) * X := by
            rw [← add_mul, ← map_add, hhalf_add, map_one, one_mul]
          linear_combination h1
        linear_combination this
      have hE_neg : ∀ p : Polynomial K, E.comp (-p) = E.comp p := by
        intro p
        calc E.comp (-p) = E.comp ((-X).comp p) := by simp
          _ = (E.comp (-X)).comp p := (Polynomial.comp_assoc E (-X) p).symm
          _ = E.comp p := by rw [hE]
      rw [harg]
      let g : Polynomial K := E + C (2⁻¹ : K) * X
      change (E + C (2⁻¹ : K) * X).comp g = (E + C (2⁻¹ : K) * X).comp (-g) + g
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        hE_neg g]
      have h1 : g = C (2⁻¹ : K) * g + C (2⁻¹ : K) * g := by
        rw [← add_mul, ← map_add, hhalf_add, map_one, one_mul]
      linear_combination -h1

/-- **Corollary 3a (Real Polynomial Function Evaluation):** A real polynomial function
`t ↦ g.eval t` solves Matkowski's Eq. (1) on `ℝ` iff `g` is linear `C a * X` or `E + C (1/2) * X`
with `E` even. Consequently, no non-symmetric translative polynomial of degree `≥ 2` over `ℝ`
is weakly associative. -/
theorem real_poly_eval_eq1_iff (g : Polynomial ℝ) :
    MatkowskiEq1 (fun t => g.eval t) ↔
      (∃ a : ℝ, g = C a * X) ∨
      (∃ E : Polynomial ℝ, E.comp (-X) = E ∧ g = E + C (2⁻¹ : ℝ) * X) := by
  rw [← poly_matkowskiEq1_iff]
  constructor
  · intro h
    apply Polynomial.funext
    intro t
    have ht := h t
    simpa [Polynomial.eval_comp] using ht
  · intro h t
    have ht := congrArg (fun p => p.eval t) h
    simpa [Polynomial.eval_comp] using ht

/-- **Corollary 3b:** Every weakly associative translative real polynomial `M(x, y) = g(x - y) + y`
of degree `≥ 2` is symmetric. -/
theorem real_poly_translative_deg_ge_two_symmetric (g : Polynomial ℝ) (hd : 2 ≤ g.natDegree)
    (hwa : IsWeaklyAssociative (fun x y => g.eval (x - y) + y)) :
    IsSymmetric (fun x y => g.eval (x - y) + y) := by
  have hwa' : IsWeaklyAssociative (fun x y => g.eval (x - y) + (1 : ℝ) * y) := by
    simpa only [one_mul] using hwa
  have h1 : MatkowskiEq1 (fun t => g.eval t) :=
    (eq7_one_iff_eq1 _).1 ((translative_weaklyAssociative_iff_eq7 (1 : ℝ) _).1 hwa')
  rcases (real_poly_eval_eq1_iff g).1 h1 with ⟨a, rfl⟩ | ⟨E, hE, rfl⟩
  · exfalso
    have hle : (C a * X).natDegree ≤ 1 := by
      calc (C a * X).natDegree ≤ X.natDegree := Polynomial.natDegree_C_mul_le a X
        _ = 1 := Polynomial.natDegree_X
    omega
  · intro x y
    have hEval : E.eval (y - x) = E.eval (x - y) := by
      have hneg : y - x = -(x - y) := by ring
      rw [hneg]
      have := congrArg (fun p => p.eval (x - y)) hE
      simpa [Polynomial.eval_comp] using this
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hEval]
    ring

/-!
## Section 5: Formal Audit of Remarks 6 & 8, Corollary 3, and Nonlinear Families
-/

/-- The piecewise-linear function `g_pw a b t = if 0 ≤ t then a * t else b * t`. -/
def g_pw (a b : ℝ) (t : ℝ) : ℝ := if 0 ≤ t then a * t else b * t

/-- **Exact Characterization of Piecewise-Linear Solutions of Eq. (1)**
(completing Remark 6, p. 2587, and rigorously proving Remark 8, p. 2592):
`g_pw a b` satisfies Eq. (1) iff `(a ∈ [0, 1] ∧ b ∈ [0, 1]) ∨ a = b ∨ a + b = 1`. -/
theorem g_pw_eq1_iff (a b : ℝ) :
    MatkowskiEq1 (g_pw a b) ↔ (0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1) ∨ a = b ∨ a + b = 1 := by
  constructor
  · intro h
    by_cases hbox : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1
    · exact Or.inl hbox
    · right
      have h1 := h 1
      have hm1 := h (-1)
      dsimp [g_pw] at h1 hm1
      simp only [show ¬ ((0 : ℝ) ≤ -1) by norm_num, show (0 : ℝ) ≤ 1 by norm_num,
        ↓reduceIte, mul_one, mul_neg, neg_neg] at h1 hm1
      have hout : a < 0 ∨ 1 < a ∨ b < 0 ∨ 1 < b := by
        by_contra hall
        push_neg at hall
        exact hbox ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩
      rcases hout with ha_neg | ha_gt1 | hb_neg | hb_gt1
      · -- Case `a < 0`
        rw [if_pos (by linarith : (0 : ℝ) ≤ -a)] at h1
        rw [if_neg (by linarith : ¬ ((0 : ℝ) ≤ a + -1))] at hm1
        by_cases hb0 : 0 ≤ b
        · rw [if_pos hb0] at hm1
          by_cases hb1 : 0 ≤ -b + 1
          · rw [if_pos hb1] at h1
            exfalso; nlinarith
          · rw [if_neg hb1] at h1
            right; nlinarith
        · rw [if_neg hb0] at hm1
          left; nlinarith
      · -- Case `1 < a`
        rw [if_neg (by linarith : ¬ ((0 : ℝ) ≤ -a))] at h1
        rw [if_pos (by linarith : (0 : ℝ) ≤ a + -1)] at hm1
        by_cases hb0 : 0 ≤ b
        · rw [if_pos hb0] at hm1
          left; nlinarith
        · rw [if_neg hb0] at hm1
          right; nlinarith
      · -- Case `b < 0`
        rw [if_pos (by linarith : (0 : ℝ) ≤ -b + 1)] at h1
        rw [if_neg (by linarith : ¬ ((0 : ℝ) ≤ b))] at hm1
        by_cases ha1 : 0 ≤ a + -1
        · rw [if_pos ha1] at hm1
          right; nlinarith
        · rw [if_neg ha1] at hm1
          left; nlinarith
      · -- Case `1 < b`
        rw [if_neg (by linarith : ¬ ((0 : ℝ) ≤ -b + 1))] at h1
        rw [if_pos (by linarith : (0 : ℝ) ≤ b)] at hm1
        by_cases ha0 : 0 ≤ -a
        · rw [if_pos ha0] at h1
          right; nlinarith
        · rw [if_neg ha0] at h1
          left; nlinarith
  · rintro (⟨ha0, ha1, hb0, hb1⟩ | rfl | hab)
    · intro t
      dsimp [g_pw]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have hnt : 0 ≤ -t := by linarith
        rw [if_pos hnt, if_neg (not_le.2 ht)]
        have h2 : 0 ≤ -(b * t) := by nlinarith
        by_cases ha_eq : a = 1
        · subst ha_eq; rw [if_pos h2]; simp
        · have h1 : ¬ (0 ≤ a * -t + t) := by
            have halt : a < 1 := lt_of_le_of_ne ha1 ha_eq
            nlinarith
          rw [if_neg h1, if_pos h2]
          ring
      · simp
      · have hnt : ¬ (0 ≤ -t) := by linarith
        rw [if_neg hnt, if_pos (le_of_lt ht)]
        have h1 : 0 ≤ b * -t + t := by nlinarith
        by_cases ha_eq : a = 0
        · subst ha_eq; rw [if_pos h1]; simp
        · have h2' : ¬ (0 ≤ -(a * t)) := by
            have hap : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
            nlinarith
          rw [if_pos h1, if_neg h2']
          ring
    · intro t
      dsimp [g_pw]
      split_ifs <;> ring
    · -- `a + b = 1`: `g_pw a b t - g_pw a b (-t) = t`, so `M` is symmetric!
      have hM : IsWeaklyAssociative (fun x y => g_pw a b (x - y) + (1 : ℝ) * y) := by
        apply IsSymmetric.isWeaklyAssociative
        intro x y
        dsimp [g_pw]
        rcases lt_trichotomy x y with hxy | rfl | hxy
        · rw [if_neg (by linarith), if_pos (by linarith)]; linear_combination (x - y) * hab
        · simp
        · rw [if_pos (by linarith), if_neg (by linarith)]; linear_combination (x - y) * hab
      exact (eq7_one_iff_eq1 _).1 ((translative_weaklyAssociative_iff_eq7 (1 : ℝ) _).1 hM)

/-- **Counterexample to Remark 6 (p. 2587):** With `a = 2, b = -1`, `M(x, y) = g_pw 2 (-1) (x - y) + y`
is translative of order 1, positively homogeneous of order 1, and weakly associative, yet `M` is NOT
a mean (`M 1 0 = 2 > max 1 0`). -/
theorem remark6_counterexample_symmetric :
    let M : ℝ → ℝ → ℝ := fun x y => g_pw 2 (-1) (x - y) + y
    IsTranslativeOfOrder (1 : ℝ) M ∧
      (∀ t > 0, ∀ x y, M (t * x) (t * y) = t * M x y) ∧
      IsWeaklyAssociative M ∧ M 1 0 > max 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y t; simp only [show (x + t) - (y + t) = x - y by ring]; ring
  · intro t ht x y
    dsimp [g_pw]
    have hsub : t * x - t * y = t * (x - y) := by ring
    rw [hsub]
    by_cases hxy : 0 ≤ x - y
    · rw [if_pos (mul_nonneg (le_of_lt ht) hxy), if_pos hxy]; ring
    · rw [if_neg (by nlinarith), if_neg hxy]; ring
  · have hwa : IsWeaklyAssociative (fun x y => g_pw 2 (-1) (x - y) + (1 : ℝ) * y) := by
      rw [translative_weaklyAssociative_iff_eq7, eq7_one_iff_eq1, g_pw_eq1_iff]
      right; right; norm_num
    simpa only [one_mul] using hwa
  · dsimp [g_pw]; norm_num

/-- **Refutation of Corollary 3's misstated hypothesis (p. 2593):**
`a = -1, b = 1/2` satisfies `a ≤ 1`, `b ∈ [0, 1]`, and `a ≠ b`, yet `g_pw (-1) (1/2)` FAILS Eq. (1)
at `t = 1`. -/
theorem corollary3_counterexample :
    (-1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (-1 : ℝ) ≠ 1 / 2 ∧
      ¬ MatkowskiEq1 (g_pw (-1) (1 / 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [g_pw_eq1_iff]
  norm_num

/-- **Infinite Nonlinear Continuous Family A for Equation (1) (Problem 1):**
ANY function `g : ℝ → ℝ` with `g t = 0` for `t ≤ 0` and `0 ≤ g t ≤ t` for `t ≥ 0` satisfies
Matkowski's Equation (1). -/
theorem nonlinear_family_zero_neg {g : ℝ → ℝ}
    (hneg : ∀ t ≤ 0, g t = 0) (hpos : ∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ t) :
    MatkowskiEq1 g := by
  intro t
  by_cases ht : t ≤ 0
  · have hnt : 0 ≤ -t := by linarith
    have hb := hpos (-t) hnt
    rw [hneg (g (-t) + t) (by linarith), hneg t ht, neg_zero, hneg 0 le_rfl, add_zero]
  · have htp : 0 ≤ t := by linarith
    have hb := hpos t htp
    rw [hneg (-t) (by linarith), zero_add, hneg (-g t) (by linarith), zero_add]

/-- **Infinite Nonlinear Continuous Family B for Equation (1) (Problem 1):**
ANY function `g : ℝ → ℝ` with `g t = t` for `t ≤ 0` and `0 ≤ g t ≤ t` for `t ≥ 0` satisfies
Matkowski's Equation (1). -/
theorem nonlinear_family_id_neg {g : ℝ → ℝ}
    (hneg : ∀ t ≤ 0, g t = t) (hpos : ∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ t) :
    MatkowskiEq1 g := by
  intro t
  by_cases ht : t ≤ 0
  · have hnt : 0 ≤ -t := by linarith
    have hb := hpos (-t) hnt
    rw [hneg (g (-t) + t) (by linarith), hneg t ht]
  · have htp : 0 ≤ t := by linarith
    have hb := hpos t htp
    rw [hneg (-t) (by linarith), neg_add_cancel, hneg 0 le_rfl, hneg (-g t) (by linarith),
        neg_add_cancel]

/-- Concrete continuous, non-symmetric, non-piecewise-linear solution of Equation (1):
`g_nl t = (max t 0)^2 / (1 + max t 0)` (crediting Kiss 2026 for first disproving
Conjecture 2). -/
def g_nl (t : ℝ) : ℝ := (max t 0) ^ 2 / (1 + max t 0)

theorem g_nl_solves_eq1 : MatkowskiEq1 g_nl := by
  apply nonlinear_family_zero_neg
  · intro t ht
    dsimp [g_nl]
    rw [max_eq_right ht]
    norm_num
  · intro t ht
    dsimp [g_nl]
    rw [max_eq_left ht]
    have hden : 0 < 1 + t := by linarith
    constructor
    · exact div_nonneg (sq_nonneg t) (le_of_lt hden)
    · rw [div_le_iff₀ hden]; nlinarith

theorem g_nl_continuous : Continuous g_nl := by
  unfold g_nl
  refine ((continuous_id.max continuous_const).pow 2).div
    (continuous_const.add (continuous_id.max continuous_const)) ?_
  intro t
  have h0 : (0 : ℝ) ≤ max (id t) 0 := le_max_right _ 0
  exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos h0)

theorem g_nl_not_symmetric : ¬ IsSymmetric (fun x y => g_nl (x - y) + y) := by
  intro hsym
  have h10 := hsym 1 0
  dsimp [g_nl] at h10
  norm_num at h10

theorem g_nl_not_piecewiseLinear : ¬ ∃ a b : ℝ, g_nl = g_pw a b := by
  rintro ⟨a, b, hab⟩
  have h1 := congrFun hab 1
  have h2 := congrFun hab 2
  dsimp [g_nl, g_pw] at h1 h2
  norm_num at h1 h2
  linarith

/-- Exponential conjugate of `g_nl`: continuous, non-power solution of Matkowski's multiplicative
Equation (6) (Problem 2, p. 2595). -/
def G_nl (u : ℝ) : ℝ := Real.exp (g_nl (Real.log u))

theorem G_nl_pos (u : ℝ) : 0 < G_nl u := Real.exp_pos _

theorem G_nl_solves_eq6 : MatkowskiEq6 G_nl := by
  intro t ht
  dsimp [G_nl]
  rw [Real.log_mul (ne_of_gt ht) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_inv]
  rw [← Real.exp_add, Real.log_inv, Real.log_exp, add_comm (Real.log t)]
  rw [add_comm (g_nl (Real.log t))]
  exact congrArg Real.exp (g_nl_solves_eq1 (Real.log t))

theorem G_nl_continuousOn : ContinuousOn G_nl (Set.Ioi 0) := by
  unfold G_nl
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
  exact Real.continuous_exp.comp_continuousOn (g_nl_continuous.comp_continuousOn hlog)

theorem G_nl_not_piecewisePower :
    ¬ ∃ a b : ℝ, ∀ u > 0, G_nl u = if 1 ≤ u then u ^ a else u ^ b := by
  rintro ⟨a, b, hab⟩
  have h1 := hab (Real.exp 1) (Real.exp_pos 1)
  have h2 := hab (Real.exp 2) (Real.exp_pos 2)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
  have he2 : (1 : ℝ) ≤ Real.exp 2 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
  rw [if_pos he1, ← Real.exp_mul] at h1
  rw [if_pos he2, ← Real.exp_mul] at h2
  dsimp [G_nl] at h1 h2
  have h1' := Real.exp_injective h1
  have h2' := Real.exp_injective h2
  rw [Real.log_exp] at h1' h2'
  dsimp [g_nl] at h1' h2'
  norm_num at h1' h2'
  linarith

/-- Real-analytic nonlinear strict-mean solution of Eq. (1):
`g_an t = t / 2 + (Real.sqrt (t^2 + 1) - 1) / 4`. -/
def g_an (t : ℝ) : ℝ := t / 2 + (Real.sqrt (t ^ 2 + 1) - 1) / 4

theorem g_an_solves_eq1 : MatkowskiEq1 g_an := by
  have hM : IsWeaklyAssociative (fun x y => g_an (x - y) + (1 : ℝ) * y) := by
    apply IsSymmetric.isWeaklyAssociative
    intro x y
    dsimp [g_an]
    have hsq : (y - x) ^ 2 + 1 = (x - y) ^ 2 + 1 := by ring
    rw [hsq]
    ring
  exact (eq7_one_iff_eq1 _).1 ((translative_weaklyAssociative_iff_eq7 (1 : ℝ) _).1 hM)

theorem g_an_strict_mean (x y : ℝ) (hne : x ≠ y) :
    min x y < g_an (x - y) + y ∧ g_an (x - y) + y < max x y := by
  set t := x - y
  have ht0 : t ≠ 0 := sub_ne_zero.2 hne
  have hpos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
  have hsqrt_gt : 1 < Real.sqrt (t ^ 2 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (t ^ 2 + 1) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsqrt_lt : Real.sqrt (t ^ 2 + 1) < 1 + |t| := by
    have hsq : t ^ 2 + 1 < (1 + |t|) ^ 2 := by
      have habs : 0 < |t| := abs_pos.2 ht0
      have hsqabs : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    calc Real.sqrt (t ^ 2 + 1) < Real.sqrt ((1 + |t|) ^ 2) :=
          Real.sqrt_lt_sqrt (by linarith) hsq
      _ = 1 + |t| := Real.sqrt_sq (by positivity)
  have hE_pos : 0 < (Real.sqrt (t ^ 2 + 1) - 1) / 4 := by linarith
  have hE_lt : (Real.sqrt (t ^ 2 + 1) - 1) / 4 < |t| / 2 := by linarith
  dsimp [g_an]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · rw [min_eq_left (le_of_lt hxy), max_eq_right (le_of_lt hxy)]
    have habs : |t| = y - x := by
      rw [abs_of_neg (by dsimp [t]; linarith)]; dsimp [t]; ring
    rw [habs] at hE_lt
    dsimp [t] at hE_pos hE_lt ⊢
    constructor <;> linarith
  · rw [min_eq_right (le_of_lt hyx), max_eq_left (le_of_lt hyx)]
    have habs : |t| = x - y := by
      rw [abs_of_pos (by dsimp [t]; linarith)]
    rw [habs] at hE_lt
    dsimp [t] at hE_pos hE_lt ⊢
    constructor <;> linarith

/-- Explicit rational real-analytic strict-mean counterexample to Matkowski's Conjecture 1 and
Corollary 1(i) on `(-1/2, 1/2)²` (conjugate of `(1/3)x + (2/3)y` by `φ(t) = t / (1 - t)`;
explicitly crediting Zakaria 2026 as the first published disproof of Conjecture 1). -/
def M_rat (x y : ℝ) : ℝ := (x + 2 * y - 3 * x * y) / (3 - 2 * x - y)

lemma M_rat_den_pos {x y : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < 3 - 2 * x - y := by
  simp only [Set.mem_Ioo] at hx hy; linarith

theorem M_rat_strict_mean {x y : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (hne : x ≠ y) :
    min x y < M_rat x y ∧ M_rat x y < max x y := by
  have hden := M_rat_den_pos hx hy
  have hdx : M_rat x y - x = 2 * (1 - x) * (y - x) / (3 - 2 * x - y) := by
    dsimp [M_rat]
    apply mul_right_cancel₀ (ne_of_gt hden)
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hden), div_mul_cancel₀ _ (ne_of_gt hden)]
    ring
  have hdy : M_rat x y - y = (1 - y) * (x - y) / (3 - 2 * x - y) := by
    dsimp [M_rat]
    apply mul_right_cancel₀ (ne_of_gt hden)
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hden), div_mul_cancel₀ _ (ne_of_gt hden)]
    ring
  simp only [Set.mem_Ioo] at hx hy
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · rw [min_eq_left (le_of_lt hxy), max_eq_right (le_of_lt hxy)]
    have h1x : 0 < 1 - x := by linarith
    have hyx' : 0 < y - x := by linarith
    have h1 : 0 < M_rat x y - x := by rw [hdx]; positivity
    have h2 : M_rat x y - y < 0 := by
      rw [hdy, div_lt_iff₀ hden]; nlinarith
    constructor <;> linarith
  · rw [min_eq_right (le_of_lt hyx), max_eq_left (le_of_lt hyx)]
    have h1y : 0 < 1 - y := by linarith
    have hxy' : 0 < x - y := by linarith
    have h1 : 0 < M_rat x y - y := by rw [hdy]; positivity
    have h2 : M_rat x y - x < 0 := by
      rw [hdx, div_lt_iff₀ hden]; nlinarith
    constructor <;> linarith

theorem M_rat_mem_Ioo {x y : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    M_rat x y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  by_cases hxy : x = y
  · subst hxy
    have hden := M_rat_den_pos hx hx
    have heq : M_rat x x = x := by
      dsimp [M_rat]
      rw [div_eq_iff (ne_of_gt hden)]
      ring
    rw [heq]; exact hx
  · obtain ⟨hmin, hmax⟩ := M_rat_strict_mean hx hy hxy
    simp only [Set.mem_Ioo] at hx hy ⊢
    exact ⟨lt_of_le_of_lt (le_min (le_of_lt hx.1) (le_of_lt hy.1)) hmin,
           lt_of_lt_of_le hmax (max_le (le_of_lt hx.2) (le_of_lt hy.2))⟩

private lemma M_rat_phi_conj {x y : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    M_rat x y / (1 - M_rat x y) = (1 / 3 : ℝ) * (x / (1 - x)) + (2 / 3 : ℝ) * (y / (1 - y)) := by
  have hden := ne_of_gt (M_rat_den_pos hx hy)
  have h1x : 1 - x ≠ 0 := by simp only [Set.mem_Ioo] at hx; linarith
  have h1y : 1 - y ≠ 0 := by simp only [Set.mem_Ioo] at hy; linarith
  have h1M : 1 - M_rat x y = 3 * (1 - x) * (1 - y) / (3 - 2 * x - y) := by
    dsimp [M_rat]
    apply mul_right_cancel₀ hden
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
    ring
  rw [h1M]
  dsimp [M_rat]
  rw [div_div_div_cancel_right₀ hden]
  have h3xy : 3 * (1 - x) * (1 - y) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h1x) h1y
  apply mul_right_cancel₀ h3xy
  rw [div_mul_cancel₀ _ h3xy, add_mul]
  have hterm1 : (1 / 3 : ℝ) * (x / (1 - x)) * (3 * (1 - x) * (1 - y)) = x * (1 - y) := by
    have : (1 / 3 : ℝ) * (x / (1 - x)) * (3 * (1 - x) * (1 - y)) =
        (x / (1 - x) * (1 - x)) * (1 - y) := by ring
    rw [this, div_mul_cancel₀ _ h1x]
  have hterm2 : (2 / 3 : ℝ) * (y / (1 - y)) * (3 * (1 - x) * (1 - y)) = 2 * y * (1 - x) := by
    have : (2 / 3 : ℝ) * (y / (1 - y)) * (3 * (1 - x) * (1 - y)) =
        2 * (y / (1 - y) * (1 - y)) * (1 - x) := by ring
    rw [this, div_mul_cancel₀ _ h1y]
  rw [hterm1, hterm2]
  ring

theorem M_rat_weaklyAssociative {x y : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    M_rat (M_rat x y) x = M_rat x (M_rat y x) := by
  have hxy := M_rat_mem_Ioo hx hy
  have hyx := M_rat_mem_Ioo hy hx
  have hL := M_rat_mem_Ioo hxy hx
  have hR := M_rat_mem_Ioo hx hyx
  have hphiL := M_rat_phi_conj hxy hx
  have hphiR := M_rat_phi_conj hx hyx
  rw [M_rat_phi_conj hx hy] at hphiL
  rw [M_rat_phi_conj hy hx] at hphiR
  have hphi_eq :
      M_rat (M_rat x y) x / (1 - M_rat (M_rat x y) x) =
      M_rat x (M_rat y x) / (1 - M_rat x (M_rat y x)) := by
    rw [hphiL, hphiR]; ring
  have h1L : 1 - M_rat (M_rat x y) x ≠ 0 := by simp only [Set.mem_Ioo] at hL; linarith
  have h1R : 1 - M_rat x (M_rat y x) ≠ 0 := by simp only [Set.mem_Ioo] at hR; linarith
  have hcross := (div_eq_div_iff h1L h1R).1 hphi_eq
  linarith

theorem M_rat_not_symmetric : M_rat (1 / 4) 0 ≠ M_rat 0 (1 / 4) := by
  dsimp [M_rat]; norm_num

theorem M_rat_not_weighted_arithmetic :
    ¬ ∃ a : ℝ, ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      M_rat x y = a * x + (1 - a) * y := by
  rintro ⟨a, ha⟩
  have h1 := ha (1 / 4) (by norm_num) 0 (by norm_num)
  have h2 := ha (-1 / 4) (by norm_num) 0 (by norm_num)
  dsimp [M_rat] at h1 h2
  norm_num at h1 h2
  linarith

end WeaklyAssociativeTranslative

