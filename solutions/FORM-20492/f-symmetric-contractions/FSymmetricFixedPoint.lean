import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Complete Affirmative Resolution of Problem 2 of Berinde and Choban (2013 / 2017)

This file formally resolves **Problem 2** of Berinde and Choban (2013), restated as
Problem 2 in Choban and Berinde, *Two open problems in the fixed point theory of
contractive type mappings on first-countable quasimetric spaces*, Carpathian J. Math.
33 (2017), no. 2, 169–180 (arXiv:1701.00519; Unsolved Science `FORM-20492`):

> **Problem 2.** Let `g : X → X` be a contraction of a complete F-symmetric space `(X, d)`.
> Is it true that `g` has fixed points?

We prove the answer is **unconditionally YES** (without any local `b`-metric/quasimetric
inequality as assumed in Choban–Berinde Theorem 2.6):

1. **`fdistance_picard_cauchy`**: In *any* (even asymmetric) F-distance space `(X, d)`,
   every Picard orbit `{g^[n] x₀}` of any Matkowski contraction `(g, ψ)` (and hence of
   any `λ`-contraction with `0 ≤ λ < 1`) is a Cauchy sequence.
2. **`fhdistance_matkowski_fixed_point`**: In any nonempty complete F-distance space
   that is also an H-distance space, every Matkowski contraction has a unique fixed point,
   no non-fixed periodic points, and every Picard orbit is Cauchy and converges to it.
3. **`problem2_complete_fsymmetric_contraction`**: Since every F-symmetric space is an
   H-distance space (`fsymmetric_isHDistance`), every `λ`-contraction (`0 ≤ λ < 1`) on
   any nonempty complete F-symmetric space has a unique fixed point, no non-fixed periodic
   points, and every Picard orbit converges to the unique fixed point with geometric rate
   `d(b, g^[n] x) ≤ λ^n * d(b, x)`.
4. **`exp_inv_strictly_beyond_thm26`**: On `X = [0, 1]` with `d(x, y) = exp(-1 / |x - y|)`
   for `x ≠ y` and `d(x, x) = 0`, `(X, d)` is a complete F-symmetric space that violates the
   local `b`-metric hypothesis of Choban–Berinde Theorem 2.6 for every `δ > 0` and `a ≥ 1`,
   while `g(x) = x / 2` is a global `(1/2)`-contraction.
5. **`asymmetric_complete_fdistance_no_fixed_point`**: In the asymmetric setting, the
   H-distance condition cannot be omitted: on `X = ℕ` with `d(n, m) = (1/2)^m` (`n ≠ m`),
   `(X, d)` is a complete quasimetric space (hence a complete F-distance space), and
   `g(n) = n + 1` is a `(1/2)`-contraction with no fixed point (formalizing Example 3.2).
-/

namespace FSymmetricFixedPoint

/-- A distance space `(X, d)` in the sense of Choban–Berinde (2017), Section 1:
`(i_m)` `d(x, y) ≥ 0` and `(ii_m)` `d(x, y) + d(y, x) = 0 ↔ x = y`. -/
structure DistanceSpace (X : Type*) where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  eq_iff_add_zero : ∀ x y, d x y + d y x = 0 ↔ x = y

/-- A symmetric space `(X, d)`: a distance space with `(iii_m)` `d(x, y) = d(y, x)`. -/
structure SymmetricSpace (X : Type*) extends DistanceSpace X where
  symm : ∀ x y, d x y = d y x

namespace DistanceSpace

variable {X : Type*} (S : DistanceSpace X)

lemma d_self (x : X) : S.d x x = 0 := by
  have h : S.d x x + S.d x x = 0 := (S.eq_iff_add_zero x x).2 rfl
  linarith

lemma eq_of_d_zero_both {x y : X} (h1 : S.d x y = 0) (h2 : S.d y x = 0) : x = y :=
  (S.eq_iff_add_zero x y).1 (by linarith)

/-- Fréchet uniformity condition `(F)` (Choban–Berinde 2017, Section 1):
for every `ε > 0` there exists `δ > 0` such that `d(x, y) ≤ δ` and `d(y, z) ≤ δ`
imply `d(x, z) ≤ ε`. -/
def IsFDistance : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y z : X, S.d x y ≤ δ → S.d y z ≤ δ → S.d x z ≤ ε

/-- Condition `(H)` (H-distance space, Choban–Berinde 2017, Section 1):
distinct points `x ≠ y` are separated by `δ > 0` with `d(x, z) + d(y, z) ≥ δ` for all `z`. -/
def IsHDistance : Prop :=
  ∀ x y : X, x ≠ y → ∃ δ > 0, ∀ z : X, δ ≤ S.d x z + S.d y z

/-- Quasimetric triangle inequality `(iv_m)` (Choban–Berinde 2017, Section 1). -/
def IsQuasimetric : Prop :=
  ∀ x y z : X, S.d x z ≤ S.d x y + S.d y z

/-- Convergence of a sequence `u` to `a`: `lim_{n → ∞} d(a, u n) = 0`. -/
def Converges (u : ℕ → X) (a : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.d a (u n) < ε

/-- Cauchy (fundamental) sequence: `lim_{n, m → ∞} d(u n, u m) = 0`. -/
def IsCauchy (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, S.d (u n) (u m) < ε

/-- Completeness: every Cauchy sequence converges to some point in `X`. -/
def IsComplete : Prop :=
  ∀ u : ℕ → X, S.IsCauchy u → ∃ a : X, S.Converges u a

/-- Banach `λ`-contraction (`0 ≤ λ < 1`) in the sense of Choban–Berinde (2017), Section 2. -/
def IsContraction (g : X → X) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, S.d (g x) (g y) ≤ lam * S.d x y

/-- Nonlinear Matkowski contraction `(g, ψ)`: `ψ` is monotone, `ψ(t) < t` for `t > 0`,
`ψ(t) ≤ t` for `t ≥ 0`, `ψ^[k](t) → 0` for `t ≥ 0`, and `d(g x, g y) ≤ ψ(d(x, y))`. -/
def IsMatkowskiContraction (g : X → X) (ψ : ℝ → ℝ) : Prop :=
  Monotone ψ ∧
  (∀ t ≥ 0, ψ t ≤ t) ∧
  (∀ t > 0, ψ t < t) ∧
  (∀ t ≥ 0, ∀ ε > 0, ∃ K : ℕ, (ψ^[K]) t ≤ ε) ∧
  (∀ x y : X, S.d (g x) (g y) ≤ ψ (S.d x y))

/-- Every quasimetric satisfies condition `(F)` with `δ = ε / 2`. -/
lemma isFDistance_of_isQuasimetric (hq : S.IsQuasimetric) : S.IsFDistance := by
  intro ε hε
  refine ⟨ε / 2, by linarith, fun x y z hxy hyz => ?_⟩
  linarith [hq x y z]

/-- In an H-distance space, every convergent sequence has a unique limit. -/
lemma limit_unique_of_isHDistance (hH : S.IsHDistance) {u : ℕ → X} {a b : X}
    (ha : S.Converges u a) (hb : S.Converges u b) : a = b := by
  by_contra hne
  rcases hH a b hne with ⟨δ, hδ, hsep⟩
  rcases ha (δ / 2) (by linarith) with ⟨Na, hNa⟩
  rcases hb (δ / 2) (by linarith) with ⟨Nb, hNb⟩
  let N := max Na Nb
  have h1 : S.d a (u N) < δ / 2 := hNa N (le_max_left _ _)
  have h2 : S.d b (u N) < δ / 2 := hNb N (le_max_right _ _)
  have h3 : δ ≤ S.d a (u N) + S.d b (u N) := hsep (u N)
  linarith

/-- Stronger form of `(F)`: we may always choose `0 < δ ≤ ε`. -/
lemma fdistance_le (hF : S.IsFDistance) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ x y z : X, S.d x y ≤ δ → S.d y z ≤ δ → S.d x z ≤ ε := by
  rcases hF ε hε with ⟨δ₀, hδ₀, htri⟩
  refine ⟨min δ₀ ε, lt_min hδ₀ hε, min_le_right _ _, fun x y z hxy hyz => ?_⟩
  exact htri x y z (le_trans hxy (min_le_left _ _)) (le_trans hyz (min_le_left _ _))

/-- Chain bound lemma for F-distance spaces: for every `K : ℕ` and every `r > 0`, there exists
`η > 0` with `η ≤ r` such that any `K`-step chain with step distances `≤ η` has endpoints
at distance `≤ r`. -/
lemma fdistance_chain_bound (hF : S.IsFDistance) :
    ∀ (K : ℕ) (r : ℝ), 0 < r →
      ∃ η > 0, η ≤ r ∧
        ∀ z : ℕ → X, (∀ i < K, S.d (z i) (z (i + 1)) ≤ η) → S.d (z 0) (z K) ≤ r := by
  intro K
  induction K with
  | zero =>
    intro r hr
    refine ⟨r, hr, le_rfl, fun z _ => ?_⟩
    rw [S.d_self]
    exact le_of_lt hr
  | succ k ih =>
    intro r hr
    rcases S.fdistance_le hF hr with ⟨δ, hδ, hδr, htri⟩
    rcases ih δ hδ with ⟨η, hη, hηδ, hchain⟩
    refine ⟨η, hη, le_trans hηδ hδr, fun z hstep => ?_⟩
    have h0k : S.d (z 0) (z k) ≤ δ :=
      hchain z (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hk1 : S.d (z k) (z (k + 1)) ≤ δ :=
      le_trans (hstep k (Nat.lt_succ_self k)) hηδ
    exact htri (z 0) (z k) (z (k + 1)) h0k hk1

/-- Iteration bound for a Matkowski contraction: `d(g^[k] x, g^[k] y) ≤ ψ^[k](d(x, y))`. -/
lemma matkowski_iterate_le {g : X → X} {ψ : ℝ → ℝ}
    (hM : S.IsMatkowskiContraction g ψ) :
    ∀ (k : ℕ) (x y : X), S.d ((g^[k]) x) ((g^[k]) y) ≤ (ψ^[k]) (S.d x y) := by
  rcases hM with ⟨hmono, _, _, _, hcontr⟩
  intro k
  induction k with
  | zero =>
    intro x y
    simp
  | succ k ih =>
    intro x y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans (hcontr _ _) (hmono (ih x y))

/-- Antitonicity of iterates along Picard orbits. -/
lemma matkowski_orbit_step_antitone {g : X → X} {ψ : ℝ → ℝ}
    (hM : S.IsMatkowskiContraction g ψ) (x y : X) :
    ∀ {N r : ℕ}, N ≤ r → S.d ((g^[r]) x) ((g^[r]) y) ≤ (ψ^[N]) (S.d x y) := by
  intro N r hNr
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hNr
  clear hNr
  induction t with
  | zero =>
    simpa using S.matkowski_iterate_le hM N x y
  | succ t ih =>
    have hstep : S.d ((g^[N + t + 1]) x) ((g^[N + t + 1]) y) ≤
        S.d ((g^[N + t]) x) ((g^[N + t]) y) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact le_trans (hM.2.2.2.2 _ _) (hM.2.1 _ (S.nonneg _ _))
    exact le_trans hstep ih

lemma monotone_iterate {ψ : ℝ → ℝ} (hmono : Monotone ψ) : ∀ k : ℕ, Monotone (ψ^[k]) := by
  intro k
  induction k with
  | zero => exact monotone_id
  | succ j ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hmono (ih hab)

/-- **Theorem 1 (Unconditional Cauchyness of Picard Orbits in Arbitrary F-Distance Spaces).**
In *any* (possibly asymmetric) F-distance space `(X, d)`, every Picard orbit of every
Matkowski contraction `(g, ψ)` is a Cauchy sequence. -/
theorem fdistance_picard_cauchy (hF : S.IsFDistance) {g : X → X} {ψ : ℝ → ℝ}
    (hM : S.IsMatkowskiContraction g ψ) (x₀ : X) :
    S.IsCauchy (fun n => (g^[n]) x₀) := by
  intro ε hε
  -- Work with `ε' = ε / 2` so that `≤ ε'` yields `< ε`.
  set ε' : ℝ := ε / 2 with hε'_def
  have hε' : 0 < ε' := by linarith
  -- Three nested applications of condition `(F)`: `δ₃ ≤ δ₂ ≤ δ₁ ≤ ε'`.
  rcases S.fdistance_le hF hε' with ⟨δ₁, hδ₁, hδ₁ε', hF₁⟩
  rcases S.fdistance_le hF hδ₁ with ⟨δ₂, hδ₂, hδ₂δ₁, hF₂⟩
  rcases S.fdistance_le hF hδ₂ with ⟨δ₃, hδ₃, hδ₃δ₂, hF₃⟩
  -- Choose a fixed iterate count `K` such that `ψ^[K] ε' ≤ δ₃`.
  rcases hM.2.2.2.1 ε' (le_of_lt hε') δ₃ hδ₃ with ⟨K, hK⟩
  -- Choose `η > 0` (`η ≤ δ₃`) controlling all `K`-step chains.
  rcases S.fdistance_chain_bound hF K δ₃ hδ₃ with ⟨η, hη, hηδ₃, hchain⟩
  -- Choose `N` so that both forward and backward single steps beyond `N` are `≤ η`.
  rcases hM.2.2.2.1 (S.d x₀ (g x₀)) (S.nonneg _ _) η hη with ⟨N₁, hN₁⟩
  rcases hM.2.2.2.1 (S.d (g x₀) x₀) (S.nonneg _ _) η hη with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have hfwd_step : ∀ r ≥ N, S.d ((g^[r]) x₀) ((g^[r + 1]) x₀) ≤ η := by
    intro r hr
    have h1 : (g^[r + 1]) x₀ = (g^[r]) (g x₀) := Function.iterate_succ_apply g r x₀
    rw [h1]
    exact le_trans (S.matkowski_orbit_step_antitone hM x₀ (g x₀) (le_trans (le_max_left _ _) hr)) hN₁
  have hbwd_step : ∀ r ≥ N, S.d ((g^[r + 1]) x₀) ((g^[r]) x₀) ≤ η := by
    intro r hr
    have h1 : (g^[r + 1]) x₀ = (g^[r]) (g x₀) := Function.iterate_succ_apply g r x₀
    rw [h1]
    exact le_trans (S.matkowski_orbit_step_antitone hM (g x₀) x₀ (le_trans (le_max_right _ _) hr)) hN₂
  -- Every forward and backward `K`-step jump starting at `r ≥ N` has distance `≤ δ₃`.
  have hfwd_K : ∀ r ≥ N, S.d ((g^[r]) x₀) ((g^[r + K]) x₀) ≤ δ₃ := by
    intro r hr
    have := hchain (fun i => (g^[r + i]) x₀) (fun i _ => by
      have : r + (i + 1) = (r + i) + 1 := by omega
      rw [this]
      exact hfwd_step (r + i) (by omega))
    simpa using this
  have hbwd_K : ∀ r ≥ N, S.d ((g^[r + K]) x₀) ((g^[r]) x₀) ≤ δ₃ := by
    intro r hr
    have := hchain (fun i => (g^[r + (K - i)]) x₀) (fun i hi => by
      have hsub : K - i = (K - (i + 1)) + 1 := by omega
      have hadd : r + (K - i) = (r + (K - (i + 1))) + 1 := by omega
      rw [hadd]
      exact hbwd_step (r + (K - (i + 1))) (by omega))
    simpa using this
  -- Forward induction: `∀ n ≥ N, ∀ t, d(x_n, x_{n+t}) ≤ δ₁`.
  have hfwd_all : ∀ n ≥ N, ∀ t : ℕ, S.d ((g^[n]) x₀) ((g^[n + t]) x₀) ≤ δ₁ := by
    intro n hn t
    induction t with
    | zero =>
      simp [S.d_self, le_of_lt hδ₁]
    | succ t ih =>
      set m := n + t
      have hm : m ≥ N := by omega
      -- Step 1: `d(x_n, x_{m+1}) ≤ ε'` via `(F)` at `ε'`.
      have hnm1_eps : S.d ((g^[n]) x₀) ((g^[m + 1]) x₀) ≤ ε' :=
        hF₁ _ _ _ ih (le_trans (hfwd_step m hm) (le_trans hηδ₃ (le_trans hδ₃δ₂ hδ₂δ₁)))
      -- Step 2: `K`-fold contraction gives `d(x_{n+K}, x_{m+1+K}) ≤ δ₃`.
      have hshift : S.d ((g^[n + K]) x₀) ((g^[m + 1 + K]) x₀) ≤ δ₃ := by
        have hEq1 : (g^[n + K]) x₀ = (g^[K]) ((g^[n]) x₀) := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        have hEq2 : (g^[m + 1 + K]) x₀ = (g^[K]) ((g^[m + 1]) x₀) := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        rw [hEq1, hEq2]
        exact le_trans (S.matkowski_iterate_le hM K _ _)
          (le_trans (monotone_iterate hM.1 K hnm1_eps) hK)
      -- Step 3: combine `x_n → x_{n+K} → x_{m+1+K}` via `(F)` at `δ₂`.
      have hstep3 : S.d ((g^[n]) x₀) ((g^[m + 1 + K]) x₀) ≤ δ₂ :=
        hF₃ _ _ _ (hfwd_K n hn) hshift
      -- Step 4: combine `x_n → x_{m+1+K} → x_{m+1}` via `(F)` at `δ₁`.
      have hstep4 : S.d ((g^[n]) x₀) ((g^[m + 1]) x₀) ≤ δ₁ :=
        hF₂ _ _ _ hstep3 (le_trans (hbwd_K (m + 1) (by omega)) hδ₃δ₂)
      simpa [m, Nat.add_assoc] using hstep4
  -- Backward induction: `∀ n ≥ N, ∀ t, d(x_{n+t}, x_n) ≤ δ₁`.
  have hbwd_all : ∀ n ≥ N, ∀ t : ℕ, S.d ((g^[n + t]) x₀) ((g^[n]) x₀) ≤ δ₁ := by
    intro n hn t
    induction t with
    | zero =>
      simp [S.d_self, le_of_lt hδ₁]
    | succ t ih =>
      set m := n + t
      have hm : m ≥ N := by omega
      -- Step 1: `d(x_{m+1}, x_n) ≤ ε'` via `(F)` at `ε'`.
      have hm1n_eps : S.d ((g^[m + 1]) x₀) ((g^[n]) x₀) ≤ ε' :=
        hF₁ _ _ _ (le_trans (hbwd_step m hm) (le_trans hηδ₃ (le_trans hδ₃δ₂ hδ₂δ₁))) ih
      -- Step 2: `K`-fold contraction gives `d(x_{m+1+K}, x_{n+K}) ≤ δ₃`.
      have hshift : S.d ((g^[m + 1 + K]) x₀) ((g^[n + K]) x₀) ≤ δ₃ := by
        have hEq1 : (g^[m + 1 + K]) x₀ = (g^[K]) ((g^[m + 1]) x₀) := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        have hEq2 : (g^[n + K]) x₀ = (g^[K]) ((g^[n]) x₀) := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        rw [hEq1, hEq2]
        exact le_trans (S.matkowski_iterate_le hM K _ _)
          (le_trans (monotone_iterate hM.1 K hm1n_eps) hK)
      -- Step 3: combine `x_{m+1} → x_{m+1+K} → x_{n+K}` via `(F)` at `δ₂`.
      have hstep3 : S.d ((g^[m + 1]) x₀) ((g^[n + K]) x₀) ≤ δ₂ :=
        hF₃ _ _ _ (hfwd_K (m + 1) (by omega)) hshift
      -- Step 4: combine `x_{m+1} → x_{n+K} → x_n` via `(F)` at `δ₁`.
      have hstep4 : S.d ((g^[m + 1]) x₀) ((g^[n]) x₀) ≤ δ₁ :=
        hF₂ _ _ _ hstep3 (le_trans (hbwd_K n hn) hδ₃δ₂)
      simpa [m, Nat.add_assoc] using hstep4
  -- Combine forward and backward bounds for arbitrary `n, m ≥ N`.
  refine ⟨N, fun n hn m hm => ?_⟩
  rcases le_total n m with hnm | hmn
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hle : S.d ((g^[n]) x₀) ((g^[n + t]) x₀) ≤ ε' :=
      le_trans (hfwd_all n hn t) hδ₁ε'
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hle : S.d ((g^[m + t]) x₀) ((g^[m]) x₀) ≤ ε' :=
      le_trans (hbwd_all m hm t) hδ₁ε'
    linarith

/-- Every linear `λ`-contraction (`0 ≤ λ < 1`) is a Matkowski contraction with `ψ(t) = λ * t`. -/
lemma isMatkowskiContraction_of_isContraction {g : X → X} {lam : ℝ}
    (hc : S.IsContraction g lam) :
    S.IsMatkowskiContraction g (fun t => lam * t) := by
  rcases hc with ⟨h0, h1, hlip⟩
  refine ⟨fun a b hab => mul_le_mul_of_nonneg_left hab h0,
    fun t ht => by nlinarith,
    fun t ht => by nlinarith,
    ?_, hlip⟩
  intro t ht ε hε
  have hiter : ∀ k : ℕ, ((fun s => lam * s)^[k]) t = lam ^ k * t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      ring
  rcases eq_or_lt_of_le ht with rfl | htpos
  · refine ⟨0, ?_⟩
    simp [le_of_lt hε]
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε htpos) h1
    refine ⟨K, ?_⟩
    rw [hiter K]
    have hmul : lam ^ K * t < (ε / t) * t := mul_lt_mul_of_pos_right hK htpos
    have hcancel : (ε / t) * t = ε := div_mul_cancel₀ ε (ne_of_gt htpos)
    linarith

/-- **Theorem 2 (Complete Asymmetric F-Distance + H-Distance Fixed Point Theorem).**
On any nonempty complete F-distance space `(X, d)` that is also an H-distance space,
every Matkowski contraction `(g, ψ)` has a unique fixed point `b`, every periodic point
equals `b`, and every Picard orbit is Cauchy and converges to `b`. -/
theorem fhdistance_matkowski_fixed_point [Nonempty X]
    (hF : S.IsFDistance) (hH : S.IsHDistance) (hC : S.IsComplete)
    {g : X → X} {ψ : ℝ → ℝ} (hM : S.IsMatkowskiContraction g ψ) :
    (∃! b : X, g b = b) ∧
    (∀ b : X, g b = b →
      (∀ x : X, ∀ k : ℕ, 0 < k → (g^[k]) x = x → x = b) ∧
      (∀ x : X, S.IsCauchy (fun n => (g^[n]) x) ∧ S.Converges (fun n => (g^[n]) x) b)) := by
  -- Helper: uniqueness of fixed point for any Matkowski contraction.
  have huniq : ∀ a b : X, g a = a → g b = b → a = b := by
    intro a b ha hb
    have h1 : S.d a b = 0 := by
      by_contra hne
      have hpos : 0 < S.d a b := lt_of_le_of_ne (S.nonneg a b) (Ne.symm hne)
      have hle : S.d a b ≤ ψ (S.d a b) := by
        simpa [ha, hb] using hM.2.2.2.2 a b
      linarith [hM.2.2.1 (S.d a b) hpos]
    have h2 : S.d b a = 0 := by
      by_contra hne
      have hpos : 0 < S.d b a := lt_of_le_of_ne (S.nonneg b a) (Ne.symm hne)
      have hle : S.d b a ≤ ψ (S.d b a) := by
        simpa [ha, hb] using hM.2.2.2.2 b a
      linarith [hM.2.2.1 (S.d b a) hpos]
    exact S.eq_of_d_zero_both h1 h2
  -- Existence: pick any `x₀ ∈ X`, its Picard orbit is Cauchy hence converges to some `b`.
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcauchy : S.IsCauchy (fun n => (g^[n]) x₀) := S.fdistance_picard_cauchy hF hM x₀
  rcases hC _ hcauchy with ⟨b, hconv⟩
  -- Show `g b = b` using `hH` (uniqueness of limits): both `b` and `g b` are limits of `g^[n+1] x₀`.
  have hconv_shift : S.Converges (fun n => (g^[n + 1]) x₀) b := by
    intro ε hε
    rcases hconv ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
  have hconv_gb : S.Converges (fun n => (g^[n + 1]) x₀) (g b) := by
    intro ε hε
    rcases hconv ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [Function.iterate_succ_apply']
    have h1 : S.d (g b) (g ((g^[n]) x₀)) ≤ ψ (S.d b ((g^[n]) x₀)) := hM.2.2.2.2 _ _
    have h2 : ψ (S.d b ((g^[n]) x₀)) ≤ S.d b ((g^[n]) x₀) := hM.2.1 _ (S.nonneg _ _)
    exact lt_of_le_of_lt (le_trans h1 h2) (hN n hn)
  have hgb : g b = b := (S.limit_unique_of_isHDistance hH hconv_shift hconv_gb).symm
  -- Orbit convergence from any starting point `x` to any fixed point `b'`.
  have horbit_to_fix : ∀ b' : X, g b' = b' →
      ∀ x : X, S.Converges (fun n => (g^[n]) x) b' := by
    intro b' hb' x ε hε
    rcases hM.2.2.2.1 (S.d b' x) (S.nonneg _ _) (ε / 2) (by linarith) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hfixn : (g^[n]) b' = b' := by
      clear hN hn
      induction n with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hb']
    have hle : S.d b' ((g^[n]) x) ≤ (ψ^[N]) (S.d b' x) := by
      simpa [hfixn] using S.matkowski_orbit_step_antitone hM b' x hn
    linarith
  -- Periodic points are fixed points.
  have hper : ∀ b' : X, g b' = b' → ∀ x : X, ∀ k : ℕ, 0 < k → (g^[k]) x = x → x = b' := by
    intro b' hb' x k hk hkx
    have hconst : ∀ m : ℕ, (g^[m * k]) x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hkx]
    have hconv_x : S.Converges (fun m => (g^[m * k]) x) b' := by
      intro ε hε
      rcases horbit_to_fix b' hb' x ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm => hN (m * k) ?_⟩
      have : m ≤ m * k := Nat.le_mul_of_pos_right m hk
      omega
    have hconv_self : S.Converges (fun m => (g^[m * k]) x) x := by
      intro ε hε
      refine ⟨0, fun m _ => ?_⟩
      dsimp only
      rw [hconst m, S.d_self]
      exact hε
    exact S.limit_unique_of_isHDistance hH hconv_self hconv_x
  refine ⟨⟨b, hgb, fun y hy => huniq y b hy hgb⟩, fun b' hb' => ?_⟩
  exact ⟨hper b' hb', fun x => ⟨S.fdistance_picard_cauchy hF hM x, horbit_to_fix b' hb' x⟩⟩

end DistanceSpace

namespace SymmetricSpace

variable {X : Type*} (S : SymmetricSpace X)

lemma d_eq_zero_iff (x y : X) : S.d x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h2 : S.d y x = 0 := by rw [S.symm, h]
    exact S.toDistanceSpace.eq_of_d_zero_both h h2
  · rintro rfl
    exact S.toDistanceSpace.d_self x

/-- Every F-symmetric space is automatically an H-distance space (Choban–Berinde 2017, Section 1). -/
lemma fsymmetric_isHDistance (hF : S.toDistanceSpace.IsFDistance) :
    S.toDistanceSpace.IsHDistance := by
  intro x y hne
  have hpos : 0 < S.d x y := by
    refine lt_of_le_of_ne (S.nonneg x y) ?_
    intro heq
    exact hne ((S.d_eq_zero_iff x y).1 heq.symm)
  rcases hF (S.d x y / 2) (by linarith) with ⟨δ, hδ, htri⟩
  refine ⟨δ, hδ, fun z => ?_⟩
  by_contra hlt
  push Not at hlt
  have hxz : S.d x z ≤ δ := by linarith [S.nonneg y z]
  have hyz : S.d y z ≤ δ := by linarith [S.nonneg x z]
  have hzy : S.d z y ≤ δ := by rwa [S.symm]
  have hxy : S.d x y ≤ S.d x y / 2 := htri x z y hxz hzy
  linarith

/-- **Main Theorem (Complete Affirmative Resolution of Problem 2 of Berinde–Choban 2013 / Choban–Berinde 2017).**
Let `(X, d)` be any nonempty complete F-symmetric space, and let `g : X → X` be a
`λ`-contraction (`0 ≤ λ < 1`). Then:
1. `g` has a **unique** fixed point `b ∈ X`;
2. every periodic point of `g` is equal to `b`;
3. for every `x ∈ X`, the Picard orbit `n ↦ g^[n] x` is Cauchy and converges to `b`;
4. quantitative error estimate: `d(b, g^[n] x) ≤ λ^n * d(b, x)` for all `x ∈ X` and `n ∈ ℕ`. -/
theorem problem2_complete_fsymmetric_contraction [Nonempty X]
    (hF : S.toDistanceSpace.IsFDistance) (hC : S.toDistanceSpace.IsComplete)
    {g : X → X} {lam : ℝ} (hc : S.toDistanceSpace.IsContraction g lam) :
    (∃! b : X, g b = b) ∧
    (∀ b : X, g b = b →
      (∀ x : X, ∀ k : ℕ, 0 < k → (g^[k]) x = x → x = b) ∧
      (∀ x : X, S.toDistanceSpace.IsCauchy (fun n => (g^[n]) x) ∧
                S.toDistanceSpace.Converges (fun n => (g^[n]) x) b ∧
                ∀ n : ℕ, S.d b ((g^[n]) x) ≤ lam ^ n * S.d b x)) := by
  have hH := S.fsymmetric_isHDistance hF
  have hM := S.toDistanceSpace.isMatkowskiContraction_of_isContraction hc
  rcases S.toDistanceSpace.fhdistance_matkowski_fixed_point hF hH hC hM with ⟨huniq, hrest⟩
  refine ⟨huniq, fun b hb => ?_⟩
  rcases hrest b hb with ⟨hper, horbit⟩
  refine ⟨hper, fun x => ⟨(horbit x).1, (horbit x).2, ?_⟩⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hstep : S.d b (g ((g^[n]) x)) ≤ lam * S.d b ((g^[n]) x) := by
      conv_lhs => rw [← hb]
      exact hc.2.2 _ _
    have hmul : lam * S.d b ((g^[n]) x) ≤ lam * (lam ^ n * S.d b x) :=
      mul_le_mul_of_nonneg_left ih hc.1
    linarith

end SymmetricSpace

/-!
## Sharpness Theorem A: Strict Separation from Choban–Berinde Theorem 2.6

We construct an explicit complete F-symmetric space on `UnitInterval = {x : ℝ // 0 ≤ x ∧ x ≤ 1}`
with `d(x, y) = exp(-1 / |x - y|)` for `x ≠ y` and `d(x, x) = 0`, and prove:
1. It is a **complete F-symmetric space**.
2. It **violates** the local `b`-metric hypothesis of Choban–Berinde Theorem 2.6 for every
   `δ > 0` and every `a ≥ 1`.
3. `g(x) = x / 2` is a global `(1 / 2)`-contraction on this space.
-/

section StrictSeparation

abbrev UnitI := {x : ℝ // 0 ≤ x ∧ x ≤ 1}

noncomputable def expInvAux (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else Real.exp (-1 / t)

lemma expInvAux_zero : expInvAux 0 = 0 := by simp [expInvAux]

lemma expInvAux_pos {t : ℝ} (ht : 0 < t) : 0 < expInvAux t := by
  simp only [expInvAux, not_le.mpr ht, ↓reduceIte]
  exact Real.exp_pos _

lemma expInvAux_nonneg (t : ℝ) : 0 ≤ expInvAux t := by
  by_cases h : t ≤ 0
  · simp [expInvAux, h]
  · exact le_of_lt (expInvAux_pos (lt_of_not_ge h))

lemma expInvAux_mono : Monotone expInvAux := by
  intro a b hab
  by_cases ha : a ≤ 0
  · simp only [expInvAux, ha, ↓reduceIte]
    exact expInvAux_nonneg b
  · have ha' : 0 < a := lt_of_not_ge ha
    have hb' : 0 < b := lt_of_lt_of_le ha' hab
    simp only [expInvAux, not_le.mpr ha', not_le.mpr hb', ↓reduceIte]
    apply Real.exp_le_exp.mpr
    have hdiv : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha' hab
    rw [neg_div, neg_div]
    linarith

lemma expInvAux_strictMono_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    expInvAux a < expInvAux b := by
  have hb : 0 < b := lt_trans ha hab
  simp only [expInvAux, not_le.mpr ha, not_le.mpr hb, ↓reduceIte]
  apply Real.exp_lt_exp.mpr
  have hdiv : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  rw [neg_div, neg_div]
  linarith

lemma expInvAux_lt_iff {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hε1 : ε < 1) :
    expInvAux t < ε ↔ t < -1 / Real.log ε := by
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε hε1
  simp only [expInvAux, not_le.mpr ht, ↓reduceIte]
  constructor
  · intro h
    have h' : Real.exp (-1 / t) < Real.exp (Real.log ε) := by rwa [Real.exp_log hε]
    have h1 : -1 / t < Real.log ε := Real.exp_lt_exp.mp h'
    have h2 : -1 < Real.log ε * t := (div_lt_iff₀ ht).1 h1
    rw [lt_div_iff_of_neg hlog_neg]
    linarith
  · intro h
    have h1 : -1 < t * Real.log ε := (lt_div_iff_of_neg hlog_neg).1 h
    have h2 : -1 / t < Real.log ε := (div_lt_iff₀ ht).2 (by linarith)
    have h3 : Real.exp (-1 / t) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr h2
    rwa [Real.exp_log hε] at h3

noncomputable def expInvDist (x y : UnitI) : ℝ :=
  expInvAux |x.1 - y.1|

noncomputable def expInvSymmSpace : SymmetricSpace UnitI where
  d := expInvDist
  nonneg := fun x y => expInvAux_nonneg _
  eq_iff_add_zero := by
    intro x y
    constructor
    · intro h
      have h1 : expInvAux |x.1 - y.1| = 0 := by
        unfold expInvDist at h
        linarith [expInvAux_nonneg |x.1 - y.1|, expInvAux_nonneg |y.1 - x.1|]
      have habs : |x.1 - y.1| = 0 := by
        by_contra hne
        have hpos : 0 < |x.1 - y.1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        linarith [expInvAux_pos hpos]
      exact Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 habs))
    · rintro rfl
      simp [expInvDist, expInvAux_zero]
  symm := by
    intro x y
    simp [expInvDist, abs_sub_comm]

lemma expInvSymmSpace_isFDistance : expInvSymmSpace.toDistanceSpace.IsFDistance := by
  intro ε hε
  -- Take `ε' = min ε (1/2) ∈ (0, 1)` so `log ε' < 0`.
  set ε' := min ε (1 / 2 : ℝ)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hlog_neg : Real.log ε' < 0 := Real.log_neg hε'_pos hε'_lt1
  set r : ℝ := -1 / Real.log ε'
  have hr_pos : 0 < r := by
    dsimp [r]
    rw [div_pos_iff]
    right
    exact ⟨by norm_num, hlog_neg⟩
  -- Pick `δ = expInvAux (r / 2) > 0`.
  refine ⟨expInvAux (r / 2), expInvAux_pos (by linarith), fun x y z hxy hyz => ?_⟩
  have hle_half : ∀ u v : UnitI, expInvDist u v ≤ expInvAux (r / 2) → |u.1 - v.1| ≤ r / 2 := by
    intro u v huv
    unfold expInvDist at huv
    by_contra hgt
    push Not at hgt
    have hstrict := expInvAux_strictMono_pos (by linarith : 0 < r / 2) hgt
    linarith
  have h1 : |x.1 - y.1| ≤ r / 2 := hle_half x y hxy
  have h2 : |y.1 - z.1| ≤ r / 2 := hle_half y z hyz
  have h3 : |x.1 - z.1| ≤ r := by
    have htri := abs_sub_le x.1 y.1 z.1
    linarith
  have h4 : expInvAux |x.1 - z.1| ≤ expInvAux r := expInvAux_mono h3
  have hr_val : expInvAux r = ε' := by
    simp only [expInvAux, not_le.mpr hr_pos, ↓reduceIte]
    have hdiv : -1 / r = Real.log ε' := by
      dsimp [r]
      field_simp [ne_of_lt hlog_neg]
    rw [hdiv, Real.exp_log hε'_pos]
  exact le_trans h4 (by rw [hr_val]; exact hε'_le)

lemma expInvSymmSpace_isComplete : expInvSymmSpace.toDistanceSpace.IsComplete := by
  intro u hu
  -- First show `u` is Cauchy in the standard Euclidean metric on `ℝ`.
  have hCauchyReal : CauchySeq (fun n => (u n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < expInvAux ε := expInvAux_pos hε
    rcases hu (expInvAux ε) hδ with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hlt : expInvAux |(u m).1 - (u n).1| < expInvAux ε := hN m hm n hn
    by_contra hge
    push Not at hge
    have hle : expInvAux ε ≤ expInvAux |(u m).1 - (u n).1| := expInvAux_mono hge
    linarith
  -- By completeness of `ℝ`, `(u n).1 → a` for some `a ∈ ℝ`.
  rcases cauchySeq_tendsto_of_complete hCauchyReal with ⟨a, ha⟩
  -- Since `[0, 1]` is closed, `a ∈ [0, 1]`.
  have ha0 : 0 ≤ a :=
    ge_of_tendsto' ha (fun n => (u n).2.1)
  have ha1 : a ≤ 1 :=
    le_of_tendsto' ha (fun n => (u n).2.2)
  refine ⟨⟨a, ha0, ha1⟩, ?_⟩
  intro ε hε
  set ε' := min ε (1 / 2 : ℝ)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlog_neg : Real.log ε' < 0 := Real.log_neg hε'_pos hε'_lt1
  set r : ℝ := -1 / Real.log ε'
  have hr_pos : 0 < r := by
    dsimp [r]
    rw [div_pos_iff]
    right
    exact ⟨by norm_num, hlog_neg⟩
  rw [Metric.tendsto_atTop] at ha
  rcases ha r hr_pos with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hdist : |a - (u n).1| < r := by
    rw [abs_sub_comm]
    simpa [Real.dist_eq] using hN n hn
  by_cases heq : |a - (u n).1| = 0
  · change expInvAux |a - (u n).1| < ε
    rw [heq, expInvAux_zero]
    exact hε
  · have hpos : 0 < |a - (u n).1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm heq)
    have hlt' : expInvAux |a - (u n).1| < ε' :=
      (expInvAux_lt_iff hpos hε'_pos hε'_lt1).2 hdist
    exact lt_of_lt_of_le hlt' (min_le_left _ _)

/-- **Theorem 3a (Strict Separation from Choban–Berinde Theorem 2.6).**
The complete F-symmetric space `expInvSymmSpace` fails the local `b`-metric hypothesis of
Choban–Berinde Theorem 2.6 for *every* `δ > 0` and *every* `a ≥ 1`. -/
theorem expInvSymmSpace_not_local_bmetric :
    ¬ ∃ δ > 0, ∃ a ≥ (1 : ℝ),
      ∀ x y z : UnitI,
        expInvSymmSpace.d x y ≤ δ →
        expInvSymmSpace.d y z ≤ δ →
        expInvSymmSpace.d x z ≤ a * (expInvSymmSpace.d x y + expInvSymmSpace.d y z) := by
  rintro ⟨δ, hδ, a, ha, hloc⟩
  -- Choose `t ∈ (0, 1/2]` small enough that `exp(-1/t) ≤ δ` and `exp(1/(2t)) > 2a`.
  set δ' := min δ (1 / 2 : ℝ)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_lt1 : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlogδ_neg : Real.log δ' < 0 := Real.log_neg hδ'_pos hδ'_lt1
  have h1 : 0 < -1 / Real.log δ' := by
    rw [div_pos_iff]; right; exact ⟨by norm_num, hlogδ_neg⟩
  set M : ℝ := max (2 * a) 1 + 1
  have hM_pos : 0 < M := by linarith [le_max_right (2 * a) 1]
  have hM_gt : 2 * a < M := by linarith [le_max_left (2 * a) 1]
  set t : ℝ := min (1 / 2 : ℝ) (min ((-1 / Real.log δ') / 2) (1 / (2 * M)))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_δ : t < -1 / Real.log δ' := by
    have hle : t ≤ (-1 / Real.log δ') / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have ht_M : t ≤ 1 / (2 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
  let x : UnitI := ⟨0, le_rfl, by norm_num⟩
  let y : UnitI := ⟨t, le_of_lt ht_pos, by linarith⟩
  let z : UnitI := ⟨2 * t, by linarith, by linarith⟩
  have hxy_abs : |x.1 - y.1| = t := by
    simp [x, y, abs_of_pos ht_pos]
  have hyz_abs : |y.1 - z.1| = t := by
    have : t - 2 * t = -t := by ring
    simp [y, z, this, abs_of_pos ht_pos]
  have hxz_abs : |x.1 - z.1| = 2 * t := by
    have h2t : 0 < 2 * t := by linarith
    simp [x, z, abs_of_pos h2t]
  have hxy_le : expInvSymmSpace.d x y ≤ δ := by
    change expInvAux |x.1 - y.1| ≤ δ
    rw [hxy_abs]
    have hlt := (expInvAux_lt_iff ht_pos hδ'_pos hδ'_lt1).2 ht_δ
    exact le_trans (le_of_lt hlt) (min_le_left _ _)
  have hyz_le : expInvSymmSpace.d y z ≤ δ := by
    change expInvAux |y.1 - z.1| ≤ δ
    rw [hyz_abs]
    have hlt := (expInvAux_lt_iff ht_pos hδ'_pos hδ'_lt1).2 ht_δ
    exact le_trans (le_of_lt hlt) (min_le_left _ _)
  have hbound := hloc x y z hxy_le hyz_le
  change expInvAux |x.1 - z.1| ≤ a * (expInvAux |x.1 - y.1| + expInvAux |y.1 - z.1|) at hbound
  rw [hxz_abs, hxy_abs, hyz_abs] at hbound
  have h2t_pos : 0 < 2 * t := by linarith
  simp only [expInvAux, not_le.mpr ht_pos, not_le.mpr h2t_pos, ↓reduceIte] at hbound
  -- `exp(-1/(2t)) ≤ 2 * a * exp(-1/t)`, i.e., `exp(1/(2t)) ≤ 2 * a`.
  have hratio : Real.exp (1 / (2 * t)) ≤ 2 * a := by
    have hmul : Real.exp (-1 / (2 * t)) = Real.exp (1 / (2 * t)) * Real.exp (-1 / t) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt ht_pos]
      ring
    have hexp_pos : 0 < Real.exp (-1 / t) := Real.exp_pos _
    rw [hmul] at hbound
    have hbound' : Real.exp (1 / (2 * t)) * Real.exp (-1 / t) ≤ (2 * a) * Real.exp (-1 / t) := by
      linarith
    exact le_of_mul_le_mul_right hbound' hexp_pos
  -- Yet `M ≤ 1 / (2 * t) < exp(1 / (2 * t))` since `x + 1 ≤ exp x`.
  have hinv_ge : M ≤ 1 / (2 * t) := by
    rw [le_div_iff₀ h2t_pos]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 ht_M
    linarith
  have hexp_ge : M + 1 ≤ Real.exp (1 / (2 * t)) := by
    have := Real.add_one_le_exp (1 / (2 * t))
    linarith
  linarith

/-- On `expInvSymmSpace`, `g(x) = x / 2` is a global `(1 / 2)`-contraction, illustrating
that our main theorem resolves spaces unreachable by Choban–Berinde Theorem 2.6. -/
theorem expInvSymmSpace_half_isContraction :
    expInvSymmSpace.toDistanceSpace.IsContraction
      (fun x : UnitI => ⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun x y => ?_⟩
  change expInvAux |x.1 / 2 - y.1 / 2| ≤ (1 / 2) * expInvAux |x.1 - y.1|
  have habs_half : |x.1 / 2 - y.1 / 2| = |x.1 - y.1| / 2 := by
    have : x.1 / 2 - y.1 / 2 = (x.1 - y.1) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs_half]
  by_cases heq : |x.1 - y.1| = 0
  · simp [heq, expInvAux_zero]
  · have hpos : 0 < |x.1 - y.1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm heq)
    have hpos2 : 0 < |x.1 - y.1| / 2 := by linarith
    have hle1 : |x.1 - y.1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
    simp only [expInvAux, not_le.mpr hpos, not_le.mpr hpos2, ↓reduceIte]
    have hsq : Real.exp (-1 / (|x.1 - y.1| / 2)) =
        Real.exp (-1 / |x.1 - y.1|) * Real.exp (-1 / |x.1 - y.1|) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hpos]
      ring
    rw [hsq]
    have hinv : -1 / |x.1 - y.1| ≤ -1 := by
      have : 1 ≤ 1 / |x.1 - y.1| := (le_div_iff₀ hpos).2 (by linarith)
      rw [neg_div]
      linarith
    have hexp_le : Real.exp (-1 / |x.1 - y.1|) ≤ 1 / 2 := by
      have h1 : Real.exp (-1 / |x.1 - y.1|) ≤ Real.exp (-1) := Real.exp_le_exp.mpr hinv
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h3 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2
      exact le_trans h1 h3
    exact mul_le_mul_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos _))

end StrictSeparation

/-!
## Sharpness Theorem B: Necessity of H-Distance / Symmetry (Asymmetric Counterexample)

Formalizing Example 3.2 of Choban–Berinde (2017): on `X = ℕ` with `d(n, m) = (1/2)^m`
for `n ≠ m` and `d(n, n) = 0`, `(X, d)` is a complete quasimetric space (hence a complete
F-distance space), and `g(n) = n + 1` is an exact `(1/2)`-contraction with NO fixed point.
-/

section AsymmetricSharpness

noncomputable def asymDist (n m : ℕ) : ℝ :=
  if n = m then 0 else (1 / 2 : ℝ) ^ m

noncomputable def asymSpace : DistanceSpace ℕ where
  d := asymDist
  nonneg := fun n m => by
    unfold asymDist
    split_ifs
    · exact le_rfl
    · positivity
  eq_iff_add_zero := by
    intro n m
    constructor
    · intro h
      by_contra hne
      have h1 : asymDist n m = (1 / 2 : ℝ) ^ m := by simp [asymDist, hne]
      have h2 : asymDist m n = (1 / 2 : ℝ) ^ n := by simp [asymDist, Ne.symm hne]
      have hp1 : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      have hp2 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      linarith
    · rintro rfl
      simp [asymDist]

lemma asymSpace_isQuasimetric : asymSpace.IsQuasimetric := by
  intro x y z
  change asymDist x z ≤ asymDist x y + asymDist y z
  unfold asymDist
  have hny : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ y := by positivity
  have hnz : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ z := by positivity
  by_cases hxz : x = z
  · simp only [hxz, ↓reduceIte]
    split_ifs <;> linarith
  · simp only [hxz, ↓reduceIte]
    by_cases hyz : y = z
    · subst hyz
      simp only [hxz, ↓reduceIte]
      linarith
    · simp only [hyz, ↓reduceIte]
      split_ifs <;> linarith

lemma asymSpace_isFDistance : asymSpace.IsFDistance :=
  asymSpace.isFDistance_of_isQuasimetric asymSpace_isQuasimetric

lemma asymSpace_isComplete : asymSpace.IsComplete := by
  intro u hu
  -- Case 1: there exists `a` such that `u n` takes values `≠ a` only at arbitrarily large indices,
  -- or `u n → ∞`, or `u` is eventually constant. In fact, if `u` is NOT eventually constant to some
  -- value, every `k` is visited only finitely many times (otherwise `d(u n, u m) = (1/2)^k` infinitely
  -- often!), so `u n → ∞` and `u` converges to `0`!
  by_cases hfin : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, u n ≠ k
  · -- Then for every `M`, eventually `u n ≥ M`, so `d(0, u n) ≤ (1/2)^M → 0`!
    refine ⟨0, fun ε hε => ?_⟩
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    -- Pick `N` past the last occurrence of every `k < M`.
    have hex : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, m ≤ u n := by
      intro m
      induction m with
      | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
      | succ m ih =>
        rcases ih with ⟨N₁, hN₁⟩
        rcases hfin m with ⟨N₂, hN₂⟩
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have h1 : m ≤ u n := hN₁ n (le_trans (le_max_left _ _) hn)
        have h2 : u n ≠ m := hN₂ n (le_trans (le_max_right _ _) hn)
        omega
    rcases hex M with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change asymDist 0 (u n) < ε
    unfold asymDist
    split_ifs
    · exact hε
    · have hpow : (1 / 2 : ℝ) ^ (u n) ≤ (1 / 2 : ℝ) ^ M :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (hN n hn)
      exact lt_of_le_of_lt hpow hM
  · -- Some `k` is visited infinitely often. Since `u` is Cauchy, every `j ≠ k` is visited only
    -- finitely often, hence `d(k, u n) → 0` (either `u n = k` giving `0`, or `u n ≥ M` giving `(1/2)^M`)!
    push Not at hfin
    rcases hfin with ⟨k, hk_inf⟩
    have hother_fin : ∀ j : ℕ, j ≠ k → ∃ N : ℕ, ∀ n ≥ N, u n ≠ j := by
      intro j hjk
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
      rcases hu ((1 / 2 : ℝ) ^ j) hpos with ⟨N, hN⟩
      refine ⟨N, fun n hn hnj => ?_⟩
      rcases hk_inf N with ⟨m, hmN, hmk⟩
      have hlt : asymDist (u m) (u n) < (1 / 2 : ℝ) ^ j := hN m hmN n hn
      rw [hmk, hnj] at hlt
      simp [asymDist, Ne.symm hjk] at hlt
    refine ⟨k, fun ε hε => ?_⟩
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hex : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, u n = k ∨ m ≤ u n := by
      intro m
      induction m with
      | zero => exact ⟨0, fun _ _ => Or.inr (Nat.zero_le _)⟩
      | succ m ih =>
        rcases ih with ⟨N₁, hN₁⟩
        by_cases hmk : m = k
        · refine ⟨N₁, fun n hn => ?_⟩
          rcases hN₁ n hn with heq | hge
          · exact Or.inl heq
          · by_cases hnm : u n = m
            · exact Or.inl (hnm.trans hmk)
            · exact Or.inr (by omega)
        · rcases hother_fin m hmk with ⟨N₂, hN₂⟩
          refine ⟨max N₁ N₂, fun n hn => ?_⟩
          rcases hN₁ n (le_trans (le_max_left _ _) hn) with heq | hge
          · exact Or.inl heq
          · have hne : u n ≠ m := hN₂ n (le_trans (le_max_right _ _) hn)
            exact Or.inr (by omega)
    rcases hex M with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change asymDist k (u n) < ε
    rcases hN n hn with heq | hge
    · simp [asymDist, heq, hε]
    · unfold asymDist
      split_ifs
      · exact hε
      · have hpow : (1 / 2 : ℝ) ^ (u n) ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
        exact lt_of_le_of_lt hpow hM

/-- **Theorem 3b (Sharpness of H-Distance / Symmetry in the Asymmetric Setting).**
There exists a nonempty complete F-distance (in fact quasimetric) space and a `(1/2)`-contraction
with NO fixed point, showing that symmetry (or the H-distance separation axiom) is essential. -/
theorem asymmetric_complete_fdistance_no_fixed_point :
    asymSpace.IsFDistance ∧
    asymSpace.IsComplete ∧
    asymSpace.IsContraction Nat.succ (1 / 2) ∧
    (∀ n : ℕ, Nat.succ n ≠ n) := by
  refine ⟨asymSpace_isFDistance, asymSpace_isComplete, ?_, fun n => Nat.succ_ne_self n⟩
  refine ⟨by norm_num, by norm_num, fun n m => ?_⟩
  change asymDist (n + 1) (m + 1) ≤ (1 / 2 : ℝ) * asymDist n m
  unfold asymDist
  by_cases h : n = m
  · simp [h]
  · simp [h, pow_succ']

end AsymmetricSharpness

end FSymmetricFixedPoint
