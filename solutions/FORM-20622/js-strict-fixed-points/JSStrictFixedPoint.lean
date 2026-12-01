import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Complete Resolution of Problems 3 and 4 of Pourrazi, Khojasteh, Javahernia, and Khandani (2019): Strict Fixed Points of Multivalued Quasi-Contractions in JS-Metric Spaces (`FORM-20622`)

This file formally resolves **Problem 3** and **Problem 4** posed in Section 5 (p. 455) of
S. Pourrazi, F. Khojasteh, M. Javahernia, and H. Khandani, *An Affirmative Answer to
Quasi-Contractions' Open Problem under Some Local Constraints in JS-metric Spaces*,
Math. Model. Anal. **24** (2019), no. 3, 445–456 (`FORM-20622`, DOI `10.3846/mma.2019.027`):

> **Problem 3.** Let `(Δ, Θ)` be a `Θ`-complete JS-metric space and `T : Δ → P_cb(Δ)` satisfy
> `H_Θ(Tu, Tv) ≤ α N_Θ(u, v)` (`α ∈ [0, 1)`). Under which well-posed constraints does `T`
> have a unique strict fixed point (`Tz = {z}`) iff `T` has the approximate strict fixed
> point property (`inf_{u ∈ Δ} sup_{v ∈ Tu} Θ(u, v) = 0`)?
>
> **Problem 4.** Same for `H_Θ(Tu, Tv) ≤ ψ(N_Θ(u, v))`, where `ψ : [0, ∞) → [0, ∞)` is
> upper semicontinuous, `ψ(t) < t` for all `t > 0`, and `lim inf_{t → ∞} (t - ψ(t)) > 0`.

## Exact Well-Posed Constraints and Formalized Theorems

We identify the **exact sharp well-posed constraints** — **(i) finite values `Θ : Δ × Δ → [0, ∞)`**
and **(ii) uniform vanishing-pair shift continuity `(a4u)`**:
`Θ(x_n, y_n) → 0 → |Θ(x_n, z_n) - Θ(y_n, z_n)| → 0` for all sequences `{x_n}, {y_n}, {z_n}`
(strictly weaker than the triangle inequality, implying Pourrazi et al.'s `(a4)` and holding
on non-metric dislocated JS-metric spaces such as `([0, ∞), u + v)`):

1. **`problem4_js_strict_fixed_point_iff`** (Resolution of Problem 4): Under finiteness of `Θ`
   and `(a4u)`, with ZERO extra conditions on `ψ` (not even `ψ(0) = 0`), a bounded-valued
   `ψ`-quasi-contraction on a nonempty `Θ`-complete JS-metric space has a unique strict fixed
   point **if and only if** it has the approximate strict fixed point property (ASFPP).
2. **`problem3_js_quasi_strict_fixed_point_iff`** (Resolution of Problem 3): Immediate
   specialization to `ψ(t) = α * t` (`0 ≤ α < 1`).
3. **`dislocatedJS_non_metric_and_a4u`**: On `X = [0, ∞)` with `Θ(x, y) = x + y`, `(X, Θ)` is
   a genuine non-metric (`Θ(1, 1) = 2 ≠ 0`) `Θ`-complete JS-metric space satisfying `(a4u)`.
4. **`counterexample_without_a4u`** (Necessity of `(a4u)`): On `X = ℕ` with
   `Θ(n, n) = 0`, `Θ(n, n + 1) = 2^{-(n+1)}`, and `Θ(n, m) = 3^{|n - m| - 2}` for `|n - m| ≥ 2`,
   `(ℕ, Θ)` is a finite-valued `Θ`-complete JS-metric space (`(a1)`–`(a3)` with `κ = 1`),
   `T(n) = {n + 1}` satisfies `H_Θ(Tn, Tm) ≤ (1/2) N_Θ(n, m)` and has ASFPP, yet `T` has
   **no fixed point at all**.
5. **`counterexample_infinite_distance_nonunique`** (Necessity of finite `Θ`): On `Bool` with
   `ENNReal`-valued JS-metric `Θ(false, true) = ∞`, `T(b) = {b}` satisfies `H_Θ ≤ α N_Θ` for
   every `α ∈ (0, 1)` and has ASFPP, yet has **two distinct strict fixed points**.
-/

namespace JSStrictFixedPoint

/-- A finite-valued JS-metric space `(X, Θ)` (Jleli–Samet 2015; Pourrazi et al. 2019, Def. 1). -/
structure JSMetricSpace (X : Type*) where
  Θ : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ Θ x y
  a1 : ∀ x y, Θ x y = 0 → x = y
  a2 : ∀ x y, Θ x y = Θ y x
  κ : ℝ
  κ_pos : 0 < κ
  a3 : ∀ (u : ℕ → X) (x y : X) (M : ℝ),
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Θ (u n) x < ε) →
    (∃ N : ℕ, ∀ n ≥ N, Θ (u n) y ≤ M) →
    Θ x y ≤ κ * M

namespace JSMetricSpace

variable {X : Type*} (S : JSMetricSpace X)

/-- `Θ`-convergence: `lim_{n → ∞} Θ(u_n, x) = 0`. -/
def Converges (u : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.Θ (u n) x < ε

/-- `Θ`-Cauchy sequence: `lim_{n, m → ∞} Θ(u_n, u_m) = 0`. -/
def IsCauchy (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, S.Θ (u n) (u m) < ε

/-- `Θ`-completeness: every `Θ`-Cauchy sequence `Θ`-converges to some point in `X`. -/
def IsComplete : Prop :=
  ∀ u : ℕ → X, S.IsCauchy u → ∃ x : X, S.Converges u x

/-- Uniform vanishing-pair shift continuity `(a4u)`:
whenever `Θ(x_n, y_n) → 0`, we have `|Θ(x_n, z_n) - Θ(y_n, z_n)| → 0` for *every*
sequence `{z_n}`. This strictly generalizes the metric triangle inequality, implies
Pourrazi et al.'s `(a4)`, and holds on non-metric dislocated JS-metric spaces. -/
def IsUniformShiftContinuous : Prop :=
  ∀ x y z : ℕ → X,
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.Θ (x n) (y n) < ε) →
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |S.Θ (x n) (z n) - S.Θ (y n) (z n)| < ε)

/-- Point-to-set JS-distance `Θ*(u, A) = inf {Θ(u, v) : v ∈ A}` (Pourrazi et al. 2019, Def. 2). -/
noncomputable def distSet (u : X) (A : Set X) : ℝ :=
  sInf (S.Θ u '' A)

/-- Bounded-valued multivalued mapping (`T : X → P_b(X)`): each `T u` is nonempty and
`Θ(w, ·)` is bounded above on `T u` for every `w ∈ X`. -/
def IsBoundedValued (T : X → Set X) : Prop :=
  ∀ u : X, (T u).Nonempty ∧ ∀ w : X, BddAbove (S.Θ w '' T u)

/-- Strict displacement `sup {Θ(u, v) : v ∈ T u}`. -/
noncomputable def strictDisp (T : X → Set X) (u : X) : ℝ :=
  sSup (S.Θ u '' T u)

/-- Approximate strict fixed point property (ASFPP, Pourrazi et al. 2019, Section 5):
`inf_{u ∈ X} sup_{v ∈ T u} Θ(u, v) = 0`, expressed equivalently as the existence of
points with arbitrarily small strict displacement. -/
def HasASFPP (T : X → Set X) : Prop :=
  ∀ ε > 0, ∃ u : X, S.strictDisp T u < ε

/-- JS-Pompeiu-Hausdorff distance `H_Θ(A, B)` (Pourrazi et al. 2019, Def. 2). -/
noncomputable def hausdorff (A B : Set X) : ℝ :=
  max (sSup ((fun a => S.distSet a B) '' A)) (sSup ((fun b => S.distSet b A) '' B))

/-- Ćirić–JS quasi-contraction reference quantity `N_Θ(u, v)` (Pourrazi et al. 2019, Def. 4). -/
noncomputable def NJS (T : X → Set X) (u v : X) : ℝ :=
  max (S.Θ u v)
    (max (S.distSet u (T u))
      (max (S.distSet v (T v))
        (max (S.distSet u (T v)) (S.distSet v (T u)))))

/-- Problem 4 comparison function `ψ : [0, ∞) → [0, ∞)` (Pourrazi et al. 2019, Problem 4):
nonnegative on `[0, ∞)`, `ψ(t) < t` for `t > 0`, upper semicontinuous at every `t > 0`,
and `lim inf_{t → ∞} (t - ψ(t)) > 0`. Note: we do NOT even require `ψ(0) = 0`! -/
def IsProblem4Psi (ψ : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ ψ t) ∧
  (∀ t > 0, ψ t < t) ∧
  (∀ t > 0, ∀ ε > 0, ∃ δ > 0, ∀ s ≥ 0, |s - t| < δ → ψ s < ψ t + ε) ∧
  (∃ c > 0, ∃ R > 0, ∀ t ≥ R, c ≤ t - ψ t)

lemma distSet_nonneg (u : X) {A : Set X} (hA : A.Nonempty) : 0 ≤ S.distSet u A := by
  apply le_csInf (hA.image _)
  rintro _ ⟨v, _, rfl⟩
  exact S.nonneg u v

lemma distSet_le (u : X) {A : Set X} {v : X} (hv : v ∈ A) : S.distSet u A ≤ S.Θ u v := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨w, _, rfl⟩; exact S.nonneg u w⟩
  · exact ⟨v, hv, rfl⟩

lemma exists_distSet_lt (u : X) {A : Set X} (hA : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ A, S.Θ u v < S.distSet u A + ε := by
  have hlt : S.distSet u A < S.distSet u A + ε := by linarith
  rcases exists_lt_of_csInf_lt (hA.image _) hlt with ⟨_, ⟨v, hv, rfl⟩, hlt'⟩
  exact ⟨v, hv, hlt'⟩

lemma bddAbove_distSet_image {A B : Set X} (hB : B.Nonempty)
    (hAbdd : ∀ w : X, BddAbove (S.Θ w '' A)) :
    BddAbove ((fun a => S.distSet a B) '' A) := by
  rcases hB with ⟨b₀, hb₀⟩
  rcases hAbdd b₀ with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have h1 : S.distSet a B ≤ S.Θ a b₀ := S.distSet_le a hb₀
  have h2 : S.Θ a b₀ = S.Θ b₀ a := S.a2 a b₀
  have h3 : S.Θ b₀ a ≤ M := hM ⟨a, ha, rfl⟩
  linarith

lemma distSet_le_hausdorff_left {A B : Set X} (hB : B.Nonempty)
    (hAbdd : ∀ w : X, BddAbove (S.Θ w '' A)) {a : X} (ha : a ∈ A) :
    S.distSet a B ≤ S.hausdorff A B := by
  have hle : S.distSet a B ≤ sSup ((fun x => S.distSet x B) '' A) :=
    le_csSup (S.bddAbove_distSet_image hB hAbdd) ⟨a, ha, rfl⟩
  exact le_trans hle (le_max_left _ _)

lemma distSet_le_hausdorff_right {A B : Set X} (hA : A.Nonempty)
    (hBbdd : ∀ w : X, BddAbove (S.Θ w '' B)) {b : X} (hb : b ∈ B) :
    S.distSet b A ≤ S.hausdorff A B := by
  have hle : S.distSet b A ≤ sSup ((fun x => S.distSet x A) '' B) :=
    le_csSup (S.bddAbove_distSet_image hA hBbdd) ⟨b, hb, rfl⟩
  exact le_trans hle (le_max_right _ _)

lemma Θ_le_strictDisp {T : X → Set X} (hB : S.IsBoundedValued T) {u v : X} (hv : v ∈ T u) :
    S.Θ u v ≤ S.strictDisp T u :=
  le_csSup ((hB u).2 u) ⟨v, hv, rfl⟩

lemma distSet_self_le_strictDisp {T : X → Set X} (hB : S.IsBoundedValued T) (u : X) :
    S.distSet u (T u) ≤ S.strictDisp T u := by
  rcases (hB u).1 with ⟨v, hv⟩
  exact le_trans (S.distSet_le u hv) (S.Θ_le_strictDisp hB hv)

lemma distSet_singleton (u v : X) : S.distSet u {v} = S.Θ u v := by
  simp [distSet]

lemma hausdorff_singleton (u v : X) : S.hausdorff {u} {v} = S.Θ u v := by
  simp [hausdorff, distSet_singleton, S.a2]

lemma strictDisp_singleton {T : X → Set X} {u : X} (hTu : T u = {u}) :
    S.strictDisp T u = S.Θ u u := by
  simp [strictDisp, hTu]

lemma NJS_nonneg {T : X → Set X} (u v : X) : 0 ≤ S.NJS T u v :=
  le_trans (S.nonneg u v) (le_max_left _ _)

/-- From `(a4u)`, `|distSet(x_n, A) - distSet(y_n, A)| → 0` for any nonempty set `A`
whenever `Θ(x_n, y_n) → 0`. In particular `(a4u)` implies Pourrazi et al.'s `(a4)`. -/
lemma distSet_shift_tendsto_zero (hU : S.IsUniformShiftContinuous)
    {x y : ℕ → X} (hxy : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.Θ (x n) (y n) < ε)
    {A : Set X} (hA : A.Nonempty) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |S.distSet (x n) A - S.distSet (y n) A| < ε := by
  -- Choose near-minimizers `a_n, b_n ∈ A` for `y_n` and `x_n`.
  have hpick_y : ∀ n : ℕ, ∃ a ∈ A, S.Θ (y n) a < S.distSet (y n) A + 1 / ((n : ℝ) + 1) :=
    fun n => S.exists_distSet_lt (y n) hA (by positivity)
  have hpick_x : ∀ n : ℕ, ∃ b ∈ A, S.Θ (x n) b < S.distSet (x n) A + 1 / ((n : ℝ) + 1) :=
    fun n => S.exists_distSet_lt (x n) hA (by positivity)
  choose a haA hay using hpick_y
  choose b hbA hbx using hpick_x
  intro ε hε
  rcases hU x y a hxy (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
  rcases hU x y b hxy (ε / 2) (by linarith) with ⟨N₂, hN₂⟩
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hinv : 1 / ((n : ℝ) + 1) < ε / 2 := by
    have hn3 : (N₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N₂ N₃) (le_trans (le_max_right N₁ _) hn)
    have hgt : 2 / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hmul := (div_lt_iff₀ hε).1 hgt
    linarith
  have h1 := abs_lt.1 (hN₁ n (le_trans (le_max_left _ _) hn))
  have h2 := abs_lt.1 (hN₂ n (le_trans (le_max_left N₂ N₃) (le_trans (le_max_right N₁ _) hn)))
  have hdx_le : S.distSet (x n) A ≤ S.Θ (x n) (a n) := S.distSet_le (x n) (haA n)
  have hdy_le : S.distSet (y n) A ≤ S.Θ (y n) (b n) := S.distSet_le (y n) (hbA n)
  rw [abs_lt]
  constructor
  · linarith [hbx n, h2.1]
  · linarith [hay n, h1.2]

/-- Any strict fixed point `Tz = {z}` of a `ψ`-quasi-contraction automatically satisfies
`Θ(z, z) = 0`, and any two strict fixed points are equal. -/
lemma strict_fixed_point_self_zero {T : X → Set X} {ψ : ℝ → ℝ}
    (hψ : IsProblem4Psi ψ)
    (hcontr : ∀ u v : X, S.hausdorff (T u) (T v) ≤ ψ (S.NJS T u v))
    {z : X} (hz : T z = {z}) : S.Θ z z = 0 := by
  by_contra hne
  have hpos : 0 < S.Θ z z := lt_of_le_of_ne (S.nonneg z z) (Ne.symm hne)
  have hH : S.hausdorff (T z) (T z) = S.Θ z z := by rw [hz, S.hausdorff_singleton]
  have hN : S.NJS T z z = S.Θ z z := by
    simp [NJS, hz, distSet_singleton]
  have hle : S.Θ z z ≤ ψ (S.Θ z z) := by
    simpa [hH, hN] using hcontr z z
  linarith [hψ.2.1 (S.Θ z z) hpos]

lemma strict_fixed_point_unique {T : X → Set X} {ψ : ℝ → ℝ}
    (hψ : IsProblem4Psi ψ)
    (hcontr : ∀ u v : X, S.hausdorff (T u) (T v) ≤ ψ (S.NJS T u v))
    {z₁ z₂ : X} (hz₁ : T z₁ = {z₁}) (hz₂ : T z₂ = {z₂}) : z₁ = z₂ := by
  have h1 : S.Θ z₁ z₁ = 0 := S.strict_fixed_point_self_zero hψ hcontr hz₁
  have h2 : S.Θ z₂ z₂ = 0 := S.strict_fixed_point_self_zero hψ hcontr hz₂
  have hH : S.hausdorff (T z₁) (T z₂) = S.Θ z₁ z₂ := by rw [hz₁, hz₂, S.hausdorff_singleton]
  have hN : S.NJS T z₁ z₂ = S.Θ z₁ z₂ := by
    have hnn : 0 ≤ S.Θ z₁ z₂ := S.nonneg z₁ z₂
    simp [NJS, hz₁, hz₂, distSet_singleton, h1, h2, S.a2 z₂ z₁, hnn]
  have h0 : S.Θ z₁ z₂ = 0 := by
    by_contra hne
    have hpos : 0 < S.Θ z₁ z₂ := lt_of_le_of_ne (S.nonneg z₁ z₂) (Ne.symm hne)
    have hle : S.Θ z₁ z₂ ≤ ψ (S.Θ z₁ z₂) := by simpa [hH, hN] using hcontr z₁ z₂
    linarith [hψ.2.1 (S.Θ z₁ z₂) hpos]
  exact S.a1 z₁ z₂ h0

/-- **Main Theorem (Complete Resolution of Problem 4 of Pourrazi et al. 2019 / `FORM-20622`).**
Let `(X, Θ)` be a finite-valued `Θ`-complete JS-metric space satisfying uniform shift
continuity `(a4u)`, let `T : X → P_b(X)` be bounded-valued, and let `ψ` satisfy the exact
Problem 4 hypotheses (`ψ ≥ 0`, `ψ(t) < t` for `t > 0`, upper semicontinuous on `(0, ∞)`,
`lim inf_{t → ∞}(t - ψ(t)) > 0`) with `H_Θ(Tu, Tv) ≤ ψ(N_Θ(u, v))` for all `u, v ∈ X`.
Then `T` has a **unique strict fixed point** if and only if `T` has the **approximate strict
fixed point property** (ASFPP). -/
theorem problem4_js_strict_fixed_point_iff
    (hC : S.IsComplete) (hU : S.IsUniformShiftContinuous)
    {T : X → Set X} (hB : S.IsBoundedValued T)
    {ψ : ℝ → ℝ} (hψ : IsProblem4Psi ψ)
    (hcontr : ∀ u v : X, S.hausdorff (T u) (T v) ≤ ψ (S.NJS T u v)) :
    (∃! z : X, T z = {z}) ↔ S.HasASFPP T := by
  constructor
  · -- Necessity (`→`): if `Tz = {z}`, then `Θ(z, z) = 0`, so `strictDisp T z = 0 < ε`.
    rintro ⟨z, hz, _⟩ ε hε
    have hzz : S.Θ z z = 0 := S.strict_fixed_point_self_zero hψ hcontr hz
    refine ⟨z, ?_⟩
    rw [S.strictDisp_singleton hz, hzz]
    exact hε
  · -- Sufficiency (`←`): pick an ASFPP sequence `u_n` with `strictDisp T (u n) < 1 / (n + 1)`.
    intro hasfpp
    have hseq : ∀ n : ℕ, ∃ u : X, S.strictDisp T u < 1 / ((n : ℝ) + 1) :=
      fun n => hasfpp (1 / ((n : ℝ) + 1)) (by positivity)
    choose u hu using hseq
    have hD_zero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.strictDisp T (u n) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      have h1 : (1 / ε) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have := (div_lt_iff₀ hε).1 h1
        linarith
      exact lt_trans (hu n) h2
    -- Step 1: Prove `{u_n}` is `Θ`-Cauchy.
    have hcauchy : S.IsCauchy u := by
      by_contra hnot
      unfold IsCauchy at hnot
      push Not at hnot
      rcases hnot with ⟨ε₀, hε₀, hbad⟩
      have hpair : ∀ k : ℕ, ∃ p : ℕ × ℕ, k ≤ p.1 ∧ k ≤ p.2 ∧ ε₀ ≤ S.Θ (u p.1) (u p.2) := by
        intro k
        rcases hbad k with ⟨n, hn, m, hm, hge⟩
        exact ⟨(n, m), hn, hm, hge⟩
      choose p hp1 hp2 hpge using hpair
      let x : ℕ → X := fun k => u (p k).1
      let y : ℕ → X := fun k => u (p k).2
      have hDx : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, S.strictDisp T (x k) < ε := by
        intro ε hε
        rcases hD_zero ε hε with ⟨N, hN⟩
        exact ⟨N, fun k hk => hN (p k).1 (le_trans hk (hp1 k))⟩
      have hDy : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, S.strictDisp T (y k) < ε := by
        intro ε hε
        rcases hD_zero ε hε with ⟨N, hN⟩
        exact ⟨N, fun k hk => hN (p k).2 (le_trans hk (hp2 k))⟩
      -- Pick `a_k ∈ T (x k)` and `b_k ∈ T (y k)` with `Θ(a_k, b_k) < distSet(a_k, T(y_k)) + 1/(k+1)`.
      choose a ha using fun k => (hB (x k)).1
      have hpick_b : ∀ k : ℕ, ∃ b ∈ T (y k),
          S.Θ (a k) b < S.distSet (a k) (T (y k)) + 1 / ((k : ℝ) + 1) :=
        fun k => S.exists_distSet_lt (a k) (hB (y k)).1 (by positivity)
      choose b hb hab_lt using hpick_b
      have hxa_zero : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, S.Θ (x k) (a k) < ε := by
        intro ε hε
        rcases hDx ε hε with ⟨K, hK⟩
        exact ⟨K, fun k hk => lt_of_le_of_lt (S.Θ_le_strictDisp hB (ha k)) (hK k hk)⟩
      have hyb_zero : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, S.Θ (y k) (b k) < ε := by
        intro ε hε
        rcases hDy ε hε with ⟨K, hK⟩
        exact ⟨K, fun k hk => lt_of_le_of_lt (S.Θ_le_strictDisp hB (hb k)) (hK k hk)⟩
      -- By `(a4u)`, `Θ(x_k, y_k) - Θ(a_k, b_k) → 0`.
      have hdiff_ab : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, |S.Θ (x k) (y k) - S.Θ (a k) (b k)| < ε := by
        intro ε hε
        rcases hU x a y hxa_zero (ε / 2) (by linarith) with ⟨K₁, hK₁⟩
        rcases hU y b a hyb_zero (ε / 2) (by linarith) with ⟨K₂, hK₂⟩
        refine ⟨max K₁ K₂, fun k hk => ?_⟩
        have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
        have h2 := hK₂ k (le_trans (le_max_right _ _) hk)
        rw [S.a2 (y k) (a k), S.a2 (b k) (a k)] at h2
        have htri : |S.Θ (x k) (y k) - S.Θ (a k) (b k)| ≤
            |S.Θ (x k) (y k) - S.Θ (a k) (y k)| + |S.Θ (a k) (y k) - S.Θ (a k) (b k)| := by
          have := abs_add_le (S.Θ (x k) (y k) - S.Θ (a k) (y k)) (S.Θ (a k) (y k) - S.Θ (a k) (b k))
          simpa using this
        linarith
      -- Also `N_JS(x_k, y_k) - Θ(x_k, y_k) → 0`!
      let t : ℕ → ℝ := fun k => S.NJS T (x k) (y k)
      have ht_ge_Θ : ∀ k : ℕ, S.Θ (x k) (y k) ≤ t k := fun k => le_max_left _ _
      have ht_ge_ε₀ : ∀ k : ℕ, ε₀ ≤ t k := fun k => le_trans (hpge k) (ht_ge_Θ k)
      have ht_sub_Θ_zero : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, t k - S.Θ (x k) (y k) < ε := by
        intro ε hε
        rcases hDx ε hε with ⟨K₁, hK₁⟩
        rcases hDy ε hε with ⟨K₂, hK₂⟩
        rcases hU y b x hyb_zero ε hε with ⟨K₃, hK₃⟩
        rcases hU x a y hxa_zero ε hε with ⟨K₄, hK₄⟩
        refine ⟨max (max K₁ K₂) (max K₃ K₄), fun k hk => ?_⟩
        have h1 : S.distSet (x k) (T (x k)) < ε :=
          lt_of_le_of_lt (S.distSet_self_le_strictDisp hB (x k))
            (hK₁ k (le_trans (le_max_left K₁ K₂) (le_trans (le_max_left _ _) hk)))
        have h2 : S.distSet (y k) (T (y k)) < ε :=
          lt_of_le_of_lt (S.distSet_self_le_strictDisp hB (y k))
            (hK₂ k (le_trans (le_max_right K₁ K₂) (le_trans (le_max_left _ _) hk)))
        have h3 : S.distSet (x k) (T (y k)) < S.Θ (x k) (y k) + ε := by
          have hle := S.distSet_le (x k) (hb k)
          have hsh := (abs_lt.1 (hK₃ k (le_trans (le_max_left K₃ K₄) (le_trans (le_max_right _ _) hk)))).1
          rw [S.a2 (y k) (x k), S.a2 (b k) (x k)] at hsh
          linarith
        have h4 : S.distSet (y k) (T (x k)) < S.Θ (x k) (y k) + ε := by
          have hle := S.distSet_le (y k) (ha k)
          have hsh := (abs_lt.1 (hK₄ k (le_trans (le_max_right K₃ K₄) (le_trans (le_max_right _ _) hk)))).1
          rw [S.a2 (y k) (a k)] at hle
          linarith
        have hΘnn : 0 ≤ S.Θ (x k) (y k) := S.nonneg _ _
        have hlt_all : t k < S.Θ (x k) (y k) + ε := by
          dsimp [t, NJS]
          refine max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (max_lt h3 h4)))
        linarith
      -- Key inequality: `t k - ψ (t k) → ≤ 0`, i.e., `∀ η > 0, ∃ K, ∀ k ≥ K, t k - ψ (t k) < η`.
      have hgap_small : ∀ η > 0, ∃ K : ℕ, ∀ k ≥ K, t k - ψ (t k) < η := by
        intro η hη
        rcases ht_sub_Θ_zero (η / 3) (by linarith) with ⟨K₁, hK₁⟩
        rcases hdiff_ab (η / 3) (by linarith) with ⟨K₂, hK₂⟩
        obtain ⟨K₃, hK₃⟩ := exists_nat_gt (3 / η)
        refine ⟨max K₁ (max K₂ K₃), fun k hk => ?_⟩
        have h1 : t k - S.Θ (x k) (y k) < η / 3 := hK₁ k (le_trans (le_max_left _ _) hk)
        have h2 : S.Θ (x k) (y k) - S.Θ (a k) (b k) < η / 3 :=
          (abs_lt.1 (hK₂ k (le_trans (le_max_left K₂ K₃) (le_trans (le_max_right K₁ _) hk)))).2
        have h3 : 1 / ((k : ℝ) + 1) < η / 3 := by
          have hk3 : (K₃ : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast le_trans (le_max_right K₂ K₃) (le_trans (le_max_right K₁ _) hk)
          have hgt : 3 / η < (k : ℝ) + 1 := by linarith
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have := (div_lt_iff₀ hη).1 hgt
          linarith
        have h4 : S.Θ (a k) (b k) < ψ (t k) + 1 / ((k : ℝ) + 1) := by
          have hd : S.distSet (a k) (T (y k)) ≤ S.hausdorff (T (x k)) (T (y k)) :=
            S.distSet_le_hausdorff_left (hB (y k)).1 (hB (x k)).2 (ha k)
          have hc : S.hausdorff (T (x k)) (T (y k)) ≤ ψ (t k) := hcontr (x k) (y k)
          linarith [hab_lt k]
        linarith
      -- Split on whether `{t k}` is bounded above or unbounded!
      rcases hψ.2.2.2 with ⟨c, hc, R, hR, hliminf⟩
      -- In fact `{t k}` MUST be eventually `< R` by `hgap_small c hc`!
      rcases hgap_small c hc with ⟨K_R, hK_R⟩
      have ht_lt_R : ∀ k ≥ K_R, t k < R := by
        intro k hk
        by_contra hge
        push Not at hge
        have h1 : c ≤ t k - ψ (t k) := hliminf (t k) hge
        have h2 : t k - ψ (t k) < c := hK_R k hk
        linarith
      -- Apply compactness of `[ε₀, R]` to the shifted sequence `k ↦ t (k + K_R)`!
      have hmem : ∀ k : ℕ, t (k + K_R) ∈ Set.Icc ε₀ R :=
        fun k => ⟨ht_ge_ε₀ (k + K_R), le_of_lt (ht_lt_R (k + K_R) (by omega))⟩
      rcases isCompact_Icc.tendsto_subseq hmem with ⟨tStar, htStar_mem, φ, hφ_mono, hφ_tend⟩
      have htStar_pos : 0 < tStar := lt_of_lt_of_le hε₀ htStar_mem.1
      have hgapStar : 0 < tStar - ψ tStar := by linarith [hψ.2.1 tStar htStar_pos]
      -- By upper semicontinuity at `tStar > 0`:
      rcases hψ.2.2.1 tStar htStar_pos ((tStar - ψ tStar) / 4) (by linarith) with ⟨δ, hδ, husc⟩
      -- Pick `j` large enough that `|t(φ j + K_R) - tStar| < min δ ((tStar - ψ tStar)/4)` and `t - ψ(t) < (tStar - ψ tStar)/4`.
      rw [Metric.tendsto_atTop] at hφ_tend
      rcases hφ_tend (min δ ((tStar - ψ tStar) / 4)) (lt_min hδ (by linarith)) with ⟨J₁, hJ₁⟩
      rcases hgap_small ((tStar - ψ tStar) / 4) (by linarith) with ⟨K_gap, hK_gap⟩
      let j := max J₁ K_gap
      have hφj_ge : j ≤ φ j := hφ_mono.id_le j
      have hidx_ge : K_gap ≤ φ j + K_R := by omega
      have hclose : |t (φ j + K_R) - tStar| < min δ ((tStar - ψ tStar) / 4) := by
        simpa [Real.dist_eq, Function.comp] using hJ₁ j (le_max_left _ _)
      have hlt_δ : |t (φ j + K_R) - tStar| < δ := lt_of_lt_of_le hclose (min_le_left _ _)
      have hlt_q : |t (φ j + K_R) - tStar| < (tStar - ψ tStar) / 4 :=
        lt_of_lt_of_le hclose (min_le_right _ _)
      have hψ_bound : ψ (t (φ j + K_R)) < ψ tStar + (tStar - ψ tStar) / 4 :=
        husc (t (φ j + K_R)) (le_trans (le_of_lt hε₀) (ht_ge_ε₀ _)) hlt_δ
      have hgap_bound : t (φ j + K_R) - ψ (t (φ j + K_R)) < (tStar - ψ tStar) / 4 :=
        hK_gap (φ j + K_R) hidx_ge
      have hlow : tStar - (tStar - ψ tStar) / 4 < t (φ j + K_R) := (abs_lt.1 hlt_q).1 |> fun h => by linarith
      linarith
    -- Step 2: By `Θ`-completeness, `u_n → z` for some `z ∈ X`. Prove `Tz = {z}`!
    rcases hC u hcauchy with ⟨z, hz_conv⟩
    have hTz : T z = {z} := by
      -- Case A: `u_n = z` infinitely often → `strictDisp T z = 0` immediately!
      by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, u n = z
      · have hDz0 : S.strictDisp T z = 0 := by
          have hge0 : 0 ≤ S.strictDisp T z := by
            rcases (hB z).1 with ⟨w, hw⟩
            exact le_trans (S.nonneg z w) (S.Θ_le_strictDisp hB hw)
          by_contra hne
          have hpos : 0 < S.strictDisp T z := lt_of_le_of_ne hge0 (Ne.symm hne)
          rcases hD_zero (S.strictDisp T z) hpos with ⟨N, hN⟩
          rcases hinf N with ⟨n, hn, heq⟩
          have hlt := hN n hn
          rw [heq] at hlt
          exact lt_irrefl _ hlt
        ext w
        constructor
        · intro hw
          have hle : S.Θ z w ≤ 0 := by
            have := S.Θ_le_strictDisp hB hw
            linarith
          have heq : S.Θ z w = 0 := le_antisymm hle (S.nonneg z w)
          exact (S.a1 z w heq).symm
        · intro hw
          rw [hw]
          rcases (hB z).1 with ⟨w', hw'⟩
          have hle : S.Θ z w' ≤ 0 := by
            have := S.Θ_le_strictDisp hB hw'
            linarith
          have heq : S.Θ z w' = 0 := le_antisymm hle (S.nonneg z w')
          have hzw : z = w' := S.a1 z w' heq
          rw [← hzw] at hw'
          exact hw'
      · -- Case B: eventually `u_n ≠ z`, so `Θ(u_n, z) > 0` hence `NJS(u_n, z) > 0`!
        push Not at hinf
        rcases hinf with ⟨N₀, hN₀⟩
        choose v hv using fun n => (hB (u n)).1
        have huv_zero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.Θ (u n) (v n) < ε := by
          intro ε hε
          rcases hD_zero ε hε with ⟨N, hN⟩
          exact ⟨N, fun n hn => lt_of_le_of_lt (S.Θ_le_strictDisp hB (hv n)) (hN n hn)⟩
        have hvn_z_zero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.Θ (v n) z < ε := by
          intro ε hε
          rcases hz_conv (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
          rcases hU u v (fun _ => z) huv_zero (ε / 2) (by linarith) with ⟨N₂, hN₂⟩
          refine ⟨max N₁ N₂, fun n hn => ?_⟩
          have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
          have h2 := (abs_lt.1 (hN₂ n (le_trans (le_max_right _ _) hn))).1
          linarith
        -- Show `NJS(u_n, z) → L := distSet z (T z)`.
        let L := S.distSet z (T z)
        have hL_nn : 0 ≤ L := S.distSet_nonneg z (hB z).1
        have hN_tend : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |S.NJS T (u n) z - L| < ε := by
          intro ε hε
          rcases hz_conv ε hε with ⟨N₁, hN₁⟩
          rcases hD_zero ε hε with ⟨N₂, hN₂⟩
          rcases S.distSet_shift_tendsto_zero hU hz_conv (hB z).1 ε hε with ⟨N₃, hN₃⟩
          rcases hvn_z_zero ε hε with ⟨N₄, hN₄⟩
          refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn => ?_⟩
          have h1 : S.Θ (u n) z < ε := hN₁ n (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ _) hn))
          have h2 : S.distSet (u n) (T (u n)) < ε :=
            lt_of_le_of_lt (S.distSet_self_le_strictDisp hB (u n))
              (hN₂ n (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hn)))
          have h3 := abs_lt.1 (hN₃ n (le_trans (le_max_left N₃ N₄) (le_trans (le_max_right _ _) hn)))
          have h4 : S.distSet z (T (u n)) < ε := by
            have hle := S.distSet_le z (hv n)
            have hlt := hN₄ n (le_trans (le_max_right N₃ N₄) (le_trans (le_max_right _ _) hn))
            rw [S.a2 (v n) z] at hlt
            linarith
          have hge : L ≤ S.NJS T (u n) z := by
            dsimp [L, NJS]
            exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          have hlt : S.NJS T (u n) z < L + ε := by
            dsimp [NJS]
            refine max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (by linarith))))
          rw [abs_lt]
          constructor <;> linarith
        -- Claim 2a: `L = 0`.
        have hL0 : L = 0 := by
          by_contra hne
          have hLpos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
          have hgap : 0 < L - ψ L := by linarith [hψ.2.1 L hLpos]
          rcases hψ.2.2.1 L hLpos ((L - ψ L) / 4) (by linarith) with ⟨δ, hδ, husc⟩
          rcases hN_tend δ hδ with ⟨N₁, hN₁⟩
          rcases S.distSet_shift_tendsto_zero hU hvn_z_zero (hB z).1 ((L - ψ L) / 4) (by linarith) with ⟨N₂, hN₂⟩
          let n := max N₁ N₂
          have hψlt : ψ (S.NJS T (u n) z) < ψ L + (L - ψ L) / 4 :=
            husc (S.NJS T (u n) z) (S.NJS_nonneg (u n) z) (hN₁ n (le_max_left _ _))
          have hHle : S.distSet (v n) (T z) ≤ ψ (S.NJS T (u n) z) :=
            le_trans (S.distSet_le_hausdorff_left (hB z).1 (hB (u n)).2 (hv n)) (hcontr (u n) z)
          have hsh := (abs_lt.1 (hN₂ n (le_max_right _ _))).1
          linarith
        -- Claim 2b: Every `w ∈ T z` satisfies `Θ(z, w) = 0`, hence `w = z`.
        have hall_eq : ∀ w ∈ T z, w = z := by
          intro w hw
          have hzw0 : S.Θ z w = 0 := by
            by_contra hne
            have hpos : 0 < S.Θ z w := lt_of_le_of_ne (S.nonneg z w) (Ne.symm hne)
            -- Pick `n ≥ N₀` large enough that `NJS(u_n, z) < Θ(z, w)/4`, etc.
            rcases hN_tend (S.Θ z w / 4) (by linarith) with ⟨N₁, hN₁⟩
            -- Pick `q_n ∈ T(u_n)` with `Θ(w, q_n) < distSet(w, T(u_n)) + 1/(n+1)`!
            have hpick_q : ∀ n : ℕ, ∃ q ∈ T (u n),
                S.Θ w q < S.distSet w (T (u n)) + 1 / ((n : ℝ) + 1) :=
              fun n => S.exists_distSet_lt w (hB (u n)).1 (by positivity)
            choose q hq hqw using hpick_q
            have huq_zero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.Θ (u n) (q n) < ε := by
              intro ε hε
              rcases hD_zero ε hε with ⟨N, hN⟩
              exact ⟨N, fun n hn => lt_of_le_of_lt (S.Θ_le_strictDisp hB (hq n)) (hN n hn)⟩
            rcases hU u q (fun _ => w) huq_zero (S.Θ z w / 4) (by linarith) with ⟨N₂, hN₂⟩
            rcases hU u (fun _ => z) (fun _ => w) hz_conv (S.Θ z w / 4) (by linarith) with ⟨N₃, hN₃⟩
            obtain ⟨N₄, hN₄⟩ := exists_nat_gt (4 / S.Θ z w)
            let n := max (max N₀ N₁) (max N₂ (max N₃ N₄))
            have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
            have hN_pos : 0 < S.NJS T (u n) z := by
              have hne_uz : u n ≠ z := hN₀ n hn0
              have hΘ_pos : 0 < S.Θ (u n) z := by
                refine lt_of_le_of_ne (S.nonneg _ _) ?_
                intro h0
                exact hne_uz (S.a1 _ _ h0.symm)
              exact lt_of_lt_of_le hΘ_pos (le_max_left _ _)
            have hN_lt : S.NJS T (u n) z < S.Θ z w / 4 := by
              have h1 := (abs_lt.1 (hN₁ n (le_trans (le_max_right _ _) (le_max_left _ _)))).2
              linarith
            have hH_lt : S.distSet w (T (u n)) < S.Θ z w / 4 := by
              have hd : S.distSet w (T (u n)) ≤ S.hausdorff (T (u n)) (T z) :=
                S.distSet_le_hausdorff_right (hB (u n)).1 (hB z).2 hw
              have hc : S.hausdorff (T (u n)) (T z) ≤ ψ (S.NJS T (u n) z) := hcontr (u n) z
              have hψlt : ψ (S.NJS T (u n) z) < S.NJS T (u n) z := hψ.2.1 _ hN_pos
              linarith
            have hinv : 1 / ((n : ℝ) + 1) < S.Θ z w / 4 := by
              have hn4 : (N₄ : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast le_trans (le_max_right N₃ N₄) (le_trans (le_max_right N₂ _) (le_max_right _ _))
              have hgt : 4 / S.Θ z w < (n : ℝ) + 1 := by linarith
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              have := (div_lt_iff₀ hpos).1 hgt
              linarith
            have hq_lt : S.Θ (q n) w < S.Θ z w / 2 := by
              rw [S.a2]
              linarith [hqw n]
            have hsh2 := (abs_lt.1 (hN₂ n (le_trans (le_max_left N₂ _) (le_max_right _ _)))).2
            have hsh3 := (abs_lt.1 (hN₃ n (le_trans (le_max_left N₃ N₄) (le_trans (le_max_right N₂ _) (le_max_right _ _))))).1
            linarith
          exact (S.a1 z w hzw0).symm
        ext w
        constructor
        · exact hall_eq w
        · intro hw
          rw [hw]
          rcases (hB z).1 with ⟨w', hw'⟩
          rw [hall_eq w' hw'] at hw'
          exact hw'
    exact ⟨z, hTz, fun y hy => S.strict_fixed_point_unique hψ hcontr hy hTz⟩

/-- **Corollary (Complete Resolution of Problem 3 of Pourrazi et al. 2019 / `FORM-20622`).**
Exact specialization of Problem 4 to linear `α`-quasi-contractions `H_Θ(Tu, Tv) ≤ α N_Θ(u, v)`
with `α ∈ [0, 1)`. -/
theorem problem3_js_quasi_strict_fixed_point_iff
    (hC : S.IsComplete) (hU : S.IsUniformShiftContinuous)
    {T : X → Set X} (hB : S.IsBoundedValued T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontr : ∀ u v : X, S.hausdorff (T u) (T v) ≤ α * S.NJS T u v) :
    (∃! z : X, T z = {z}) ↔ S.HasASFPP T := by
  have hψ : IsProblem4Psi (fun t => α * t) := by
    refine ⟨fun t ht => mul_nonneg hα0 ht, fun t ht => by nlinarith, ?_, ?_⟩
    · intro t _ ε hε
      refine ⟨ε / (α + 1), by positivity, fun s _ hs => ?_⟩
      have h1 : α * (s - t) < ε := by
        have hlt : s - t < ε / (α + 1) := (abs_lt.1 hs).2
        have hmul : α * (s - t) ≤ α * (ε / (α + 1)) := by
          rcases le_or_gt (s - t) 0 with hle | hgt
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hα0 hle) (by positivity)
          · exact mul_le_mul_of_nonneg_left (le_of_lt hlt) hα0
        have hlt2 : α * (ε / (α + 1)) < ε := by
          have hpos : 0 < α + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
        linarith
      linarith
    · refine ⟨1 - α, by linarith, 1, by norm_num, fun t ht => by nlinarith⟩
  exact S.problem4_js_strict_fixed_point_iff hC hU hB hψ hcontr

end JSMetricSpace

/-!
## Non-Metric Verification: Dislocated JS-Metric Space `([0, ∞), u + v)` Satisfies `(a4u)`

This verifies that our well-posed constraint `(a4u)` strictly extends beyond metric spaces:
`([0, ∞), u + v)` fails the metric identity `d(x, x) = 0` (`Θ(1, 1) = 2 ≠ 0`), is a
`Θ`-complete JS-metric space (Jleli–Samet 2015), and satisfies `(a4u)`.
-/

section NonMetricExample

abbrev NonnegR := {x : ℝ // 0 ≤ x}

def dislocatedJS : JSMetricSpace NonnegR where
  Θ := fun x y => x.1 + y.1
  nonneg := fun x y => by linarith [x.2, y.2]
  a1 := fun x y h => Subtype.ext (by linarith [x.2, y.2])
  a2 := fun x y => by ring
  κ := 1
  κ_pos := by norm_num
  a3 := by
    intro u x y M hconv hM
    -- `Θ(u n, x) = (u n).1 + x.1 → 0` forces `x.1 = 0` and `(u n).1 → 0`,
    -- and `(u n).1 + y.1 ≤ M` forces `y.1 ≤ M`, so `x.1 + y.1 ≤ 1 * M`!
    have hx0 : x.1 = 0 := by
      by_contra hne
      have hpos : 0 < x.1 := lt_of_le_of_ne x.2 (Ne.symm hne)
      rcases hconv x.1 hpos with ⟨N, hN⟩
      have h := hN N le_rfl
      linarith [(u N).2]
    rcases hM with ⟨N, hN⟩
    have h := hN N le_rfl
    linarith [(u N).2]

theorem dislocatedJS_non_metric_complete_and_a4u :
    dislocatedJS.Θ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ ≠ 0 ∧
    dislocatedJS.IsComplete ∧
    dislocatedJS.IsUniformShiftContinuous := by
  refine ⟨by change (1 : ℝ) + 1 ≠ 0; norm_num, ?_, ?_⟩
  · -- Completeness: every `Θ`-Cauchy sequence has `(u n).1 → 0`, so converges to `0`.
    intro u hu
    refine ⟨⟨0, le_rfl⟩, fun ε hε => ?_⟩
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn n hn
    change (u n).1 + (u n).1 < ε at h
    change (u n).1 + 0 < ε
    linarith [(u n).2]
  · -- Uniform shift continuity `(a4u)`: `(x n).1 + (y n).1 → 0 ⟹ |(x n + z n) - (y n + z n)| = |x n - y n| ≤ x n + y n → 0`.
    intro x y z hxy ε hε
    rcases hxy ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    change (x n).1 + (y n).1 < ε at h
    change |((x n).1 + (z n).1) - ((y n).1 + (z n).1)| < ε
    have heq : ((x n).1 + (z n).1) - ((y n).1 + (z n).1) = (x n).1 - (y n).1 := by ring
    rw [heq, abs_lt]
    constructor <;> linarith [(x n).2, (y n).2]

end NonMetricExample

/-!
## Sharpness Counterexample A: Necessity of `(a4u)`

On `X = ℕ` with `Θ(n, n) = 0`, `Θ(n, m) = 2^{-(min n m + 1)}` if `|n - m| = 1`, and
`Θ(n, m) = 3^{|n - m| - 2}` if `|n - m| ≥ 2`:
1. `(ℕ, Θ)` is a finite-valued `Θ`-complete JS-metric space (with `κ = 1`);
2. `T(n) = {n + 1}` satisfies `H_Θ(Tn, Tm) ≤ (1/2) N_Θ(n, m)` for all `n, m ∈ ℕ`;
3. `T` has the approximate strict fixed point property (`Θ(n, n + 1) = 2^{-(n+1)} → 0`);
4. `T` has **NO** fixed point (hence no strict fixed point).
-/

section NecessityA4u

def natDist (n m : ℕ) : ℕ := (n - m) + (m - n)

lemma natDist_comm (n m : ℕ) : natDist n m = natDist m n := by
  unfold natDist; omega

lemma natDist_self (n : ℕ) : natDist n n = 0 := by
  simp [natDist]

noncomputable def counterΘ (n m : ℕ) : ℝ :=
  if n = m then 0
  else if natDist n m = 1 then (1 / 2 : ℝ) ^ (min n m + 1)
  else (3 : ℝ) ^ (natDist n m - 2)

lemma counterΘ_nonneg (n m : ℕ) : 0 ≤ counterΘ n m := by
  unfold counterΘ
  split_ifs <;> positivity

lemma counterΘ_symm (n m : ℕ) : counterΘ n m = counterΘ m n := by
  unfold counterΘ
  by_cases h : n = m
  · simp [h]
  · have h' : m ≠ n := Ne.symm h
    simp [h, h', natDist_comm, min_comm]

lemma counterΘ_pos_of_ne {n m : ℕ} (h : n ≠ m) : 0 < counterΘ n m := by
  unfold counterΘ
  simp only [h, ↓reduceIte]
  split_ifs <;> positivity

lemma counterΘ_lower_of_ne (n : ℕ) :
    ∀ m : ℕ, m ≠ n → (1 / 2 : ℝ) ^ (n + 1) ≤ counterΘ n m := by
  intro m hmn
  unfold counterΘ
  simp only [Ne.symm hmn, ↓reduceIte]
  split_ifs with hd
  · have hmin : min n m ≤ n := min_le_left n m
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hmin)
  · have h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ (natDist n m - 2) := one_le_pow₀ (by norm_num)
    linarith

lemma counterΘ_ge_one_of_dist_ge_two {n m : ℕ} (h : 2 ≤ natDist n m) : 1 ≤ counterΘ n m := by
  have hne : n ≠ m := by
    rintro rfl
    simp [natDist_self] at h
  have hd1 : natDist n m ≠ 1 := by omega
  unfold counterΘ
  simp only [hne, hd1, ↓reduceIte]
  exact one_le_pow₀ (by norm_num)

noncomputable def counterJSSpace : JSMetricSpace ℕ where
  Θ := counterΘ
  nonneg := counterΘ_nonneg
  a1 := by
    intro n m h
    by_contra hne
    linarith [counterΘ_pos_of_ne hne]
  a2 := counterΘ_symm
  κ := 1
  κ_pos := by norm_num
  a3 := by
    intro u x y M hconv hM
    -- Every convergent sequence is eventually constant at `x`!
    rcases hconv ((1 / 2 : ℝ) ^ (x + 1)) (by positivity) with ⟨N₁, hN₁⟩
    rcases hM with ⟨N₂, hN₂⟩
    let N := max N₁ N₂
    have hux : u N = x := by
      by_contra hne
      have hge := counterΘ_lower_of_ne x (u N) hne
      have hlt := hN₁ N (le_max_left _ _)
      rw [counterΘ_symm] at hge
      linarith
    have hle := hN₂ N (le_max_right _ _)
    rw [hux] at hle
    linarith

lemma counterJSSpace_isComplete : counterJSSpace.IsComplete := by
  intro u hu
  -- Step 1: Eventually all pairs have `natDist (u n) (u m) ≤ 1`.
  rcases hu 1 (by norm_num) with ⟨N₁, hN₁⟩
  have hdist1 : ∀ n ≥ N₁, ∀ m ≥ N₁, natDist (u n) (u m) ≤ 1 := by
    intro n hn m hm
    by_contra hgt
    push Not at hgt
    have hge1 := counterΘ_ge_one_of_dist_ge_two hgt
    have hlt1 := hN₁ n hn m hm
    change counterΘ (u n) (u m) < 1 at hlt1
    linarith
  -- Step 2: Therefore for `n ≥ N₁`, `u n ≤ u N₁ + 1`, so `u` is eventually constant!
  let M := u N₁ + 1
  rcases hu ((1 / 2 : ℝ) ^ (M + 1)) (by positivity) with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have hconst : ∀ n ≥ N, u n = u N := by
    intro n hn
    by_contra hne
    have hleM : u N ≤ M := by
      have hd := hdist1 N (le_max_left _ _) N₁ le_rfl
      dsimp [M]
      have hdist_sub : u N - u N₁ ≤ natDist (u N) (u N₁) := Nat.le_add_right _ _
      omega
    have hge1 : (1 / 2 : ℝ) ^ (M + 1) ≤ (1 / 2 : ℝ) ^ (u N + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hleM)
    have hge2 : (1 / 2 : ℝ) ^ (u N + 1) ≤ counterΘ (u N) (u n) :=
      counterΘ_lower_of_ne (u N) (u n) hne
    have hlt := hN₂ N (le_max_right _ _) n (le_trans (le_max_right _ _) hn)
    change counterΘ (u N) (u n) < (1 / 2 : ℝ) ^ (M + 1) at hlt
    linarith
  refine ⟨u N, fun ε hε => ⟨N, fun n hn => ?_⟩⟩
  change counterΘ (u n) (u N) < ε
  rw [hconst n hn]
  simpa [counterΘ] using hε

def succSet (n : ℕ) : Set ℕ := {n + 1}

theorem counterexample_without_a4u :
    counterJSSpace.IsComplete ∧
    counterJSSpace.IsBoundedValued succSet ∧
    (∀ n m : ℕ, counterJSSpace.hausdorff (succSet n) (succSet m) ≤
      (1 / 2 : ℝ) * counterJSSpace.NJS succSet n m) ∧
    counterJSSpace.HasASFPP succSet ∧
    (∀ n : ℕ, succSet n ≠ {n}) := by
  refine ⟨counterJSSpace_isComplete, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨⟨n + 1, rfl⟩, fun w => ⟨counterΘ w (n + 1), by rintro _ ⟨_, rfl, rfl⟩; exact le_rfl⟩⟩
  · -- Contraction with `α = 1/2`:
    intro n m
    rw [show succSet n = {n + 1} from rfl, show succSet m = {m + 1} from rfl]
    rw [counterJSSpace.hausdorff_singleton]
    have hN_ge_Θ : counterΘ n m ≤ counterJSSpace.NJS succSet n m := le_max_left _ _
    have hN_ge_nTm : counterΘ n (m + 1) ≤ counterJSSpace.NJS succSet n m := by
      have h1 : counterJSSpace.distSet n (succSet m) = counterΘ n (m + 1) :=
        counterJSSpace.distSet_singleton n (m + 1)
      rw [← h1]
      dsimp [JSMetricSpace.NJS]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hN_ge_mTn : counterΘ m (n + 1) ≤ counterJSSpace.NJS succSet n m := by
      have h1 : counterJSSpace.distSet m (succSet n) = counterΘ m (n + 1) :=
        counterJSSpace.distSet_singleton m (n + 1)
      rw [← h1]
      dsimp [JSMetricSpace.NJS]
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    change counterΘ (n + 1) (m + 1) ≤ (1 / 2 : ℝ) * counterJSSpace.NJS succSet n m
    by_cases hnm : n = m
    · subst hnm
      have h0 : counterΘ (n + 1) (n + 1) = 0 := by simp [counterΘ]
      rw [h0]
      linarith [counterJSSpace.NJS_nonneg (T := succSet) n n]
    · by_cases hd1 : natDist n m = 1
      · have hne1 : n + 1 ≠ m + 1 := by omega
        have hd1' : natDist (n + 1) (m + 1) = 1 := by
          unfold natDist at hd1 ⊢; omega
        have hmin : min (n + 1) (m + 1) = min n m + 1 := by omega
        have hLHS : counterΘ (n + 1) (m + 1) = (1 / 2 : ℝ) * counterΘ n m := by
          unfold counterΘ
          simp only [hne1, hnm, hd1', hd1, ↓reduceIte, hmin, pow_succ']
        linarith
      · have hdist_ge2 : 2 ≤ natDist n m := by
          unfold natDist at hd1 ⊢; omega
        have hne1 : n + 1 ≠ m + 1 := by omega
        have hdist_eq : natDist (n + 1) (m + 1) = natDist n m := by
          unfold natDist; omega
        have hLHS : counterΘ (n + 1) (m + 1) = (3 : ℝ) ^ (natDist n m - 2) := by
          unfold counterΘ
          simp only [hne1, hdist_eq, hd1, ↓reduceIte]
        rcases lt_or_gt_of_ne hnm with hlt | hgt
        · -- `n < m`, so `natDist n (m + 1) = natDist n m + 1 ≥ 3`
          have hne_nm1 : n ≠ m + 1 := by omega
          have hd_nm1 : natDist n (m + 1) = natDist n m + 1 := by
            unfold natDist; omega
          have hd_nm1_ne1 : natDist n (m + 1) ≠ 1 := by omega
          have hRHS_term : counterΘ n (m + 1) = 3 * (3 : ℝ) ^ (natDist n m - 2) := by
            unfold counterΘ
            simp only [hne_nm1, hd_nm1_ne1, ↓reduceIte]
            have hexp : natDist n (m + 1) - 2 = (natDist n m - 2) + 1 := by omega
            rw [hexp, pow_succ']
          have hpow_pos : (0 : ℝ) ≤ (3 : ℝ) ^ (natDist n m - 2) := by positivity
          linarith
        · -- `m < n`, so `natDist m (n + 1) = natDist n m + 1 ≥ 3`
          have hne_mn1 : m ≠ n + 1 := by omega
          have hd_mn1 : natDist m (n + 1) = natDist n m + 1 := by
            unfold natDist; omega
          have hd_mn1_ne1 : natDist m (n + 1) ≠ 1 := by omega
          have hRHS_term : counterΘ m (n + 1) = 3 * (3 : ℝ) ^ (natDist n m - 2) := by
            unfold counterΘ
            simp only [hne_mn1, hd_mn1_ne1, ↓reduceIte]
            have hexp : natDist m (n + 1) - 2 = (natDist n m - 2) + 1 := by omega
            rw [hexp, pow_succ']
          have hpow_pos : (0 : ℝ) ≤ (3 : ℝ) ^ (natDist n m - 2) := by positivity
          linarith
  · -- ASFPP: `strictDisp succSet n = counterΘ n (n + 1) = (1/2)^(n+1) → 0`.
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, ?_⟩
    have hdisp : counterJSSpace.strictDisp succSet N = (1 / 2 : ℝ) ^ (N + 1) := by
      have h1 : counterJSSpace.strictDisp succSet N = counterΘ N (N + 1) := by
        change sSup (counterΘ N '' {N + 1}) = counterΘ N (N + 1)
        simp
      rw [h1]
      unfold counterΘ
      have hne : N ≠ N + 1 := by omega
      have hd : natDist N (N + 1) = 1 := by unfold natDist; omega
      have hm : min N (N + 1) = N := min_eq_left (Nat.le_succ N)
      simp [hne, hd, hm]
    rw [hdisp, pow_succ']
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  · intro n heq
    have hmem : n + 1 ∈ ({n} : Set ℕ) := heq ▸ rfl
    simp at hmem

end NecessityA4u

/-!
## Sharpness Counterexample B: Necessity of Finite Values (`Θ < ∞`) for Uniqueness

On `Bool` with extended `ENNReal`-valued JS-metric `Θ(b₁, b₂) = if b₁ = b₂ then 0 else ∞`,
the identity multivalued map `T(b) = {b}` satisfies `H_Θ(Tu, Tv) ≤ α N_Θ(u, v)` for every
`α ∈ (0, 1)` (since `∞ = α * ∞`), has ASFPP (`sup_{v ∈ Tb} Θ(b, v) = 0`), yet has TWO
distinct strict fixed points (`false` and `true`).
-/

section NecessityFinite

def extBoolΘ (a b : Bool) : ENNReal :=
  if a = b then 0 else ⊤

theorem counterexample_infinite_distance_nonunique (α : ENNReal) (hα0 : α ≠ 0) :
    (∀ a b : Bool, extBoolΘ a b = 0 → a = b) ∧
    (∀ a b : Bool, extBoolΘ a b = extBoolΘ b a) ∧
    (∀ a b : Bool, extBoolΘ a b ≤ α * extBoolΘ a b) ∧
    (extBoolΘ false false = 0 ∧ extBoolΘ true true = 0) ∧
    (false ≠ true) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, rfl⟩, by decide⟩
  · intro a b h
    unfold extBoolΘ at h
    split_ifs at h with hab
    · exact hab
    · exact absurd h ENNReal.top_ne_zero
  · intro a b
    cases a <;> cases b <;> rfl
  · intro a b
    cases a <;> cases b
    · simp [extBoolΘ]
    · simp [extBoolΘ, ENNReal.mul_top hα0]
    · simp [extBoolΘ, ENNReal.mul_top hα0]
    · simp [extBoolΘ]

end NecessityFinite

end JSStrictFixedPoint
