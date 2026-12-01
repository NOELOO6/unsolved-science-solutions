import Mathlib.Tactic

/-!
# Complete Affirmative Resolution of Asadi–Karapınar–Salimi's Open Question on Chatterjea Contractions in M-Metric Spaces (`FORM-21822`)

This file formally resolves the open theorem (**Theorem 3.3**) posed by M. Asadi,
E. Karapınar, and P. Salimi, *New extension of p-metric spaces with some fixed-point
results on M-metric spaces*, J. Inequal. Appl. **2014**, 2014:18, and partially
addressed in P. Kumrod and W. Sintunavarat, *Partial answers of the Asadi et al.'s
open question on M-metric spaces with numerical results*, Arab J. Math. Sci. **24**
(2018), 116–130 (`FORM-21822`, DOI `10.1016/j.ajmsc.2018.02.001`):

> **Open Theorem (Asadi–Karapınar–Salimi 2014, Theorem 3.3).**
> Let `(X, m)` be a complete M-metric space and let `T : X → X` satisfy
> `m(Tx, Ty) ≤ k * (m(x, Ty) + m(Tx, y))` for all `x, y ∈ X`, for some `k ∈ [0, 1/2)`.
> Then `T` has a unique fixed point.

## Key Breakthrough & Formalized Theorems

Prior partial answers relied on one-step triangle estimates for `m(x_n, x_{n+1})`,
which stall at `k < (√3 - 1) / 2 ≈ 0.3660` (or require extra hypotheses). Instead, we
prove an **exact uniform orbit-diameter bound** on every finite prefix `D_N = max_{0 ≤ i, j ≤ N} m(x_i, x_j)`:
- **`chatterjea_orbit_diameter_bound`**: For all `i, j ∈ ℕ`,
  `m(T^[i] x₀, T^[j] x₀) ≤ (m(x₀, T x₀) + m(x₀, x₀)) / (1 - 2k)`.
- **`chatterjea_tail_diameter_geometric`**: By a 3-line induction on `n`,
  `m(T^[i] x₀, T^[j] x₀) ≤ (2k)^n * C` for all `i, j ≥ n`.
- **`chatterjea_orbit_mCauchy`**: Every Picard orbit is `m`-Cauchy (and `0`-`m`-Cauchy,
  with both `m(x_i, x_j) → 0` and `M_{x_i, x_j} → 0`).
- **`asadi_chatterjea_fixed_point`** (Main Theorem — Exact Resolution of Asadi et al. Theorem 3.3):
  For every nonempty complete M-metric space `(X, m)` and every Chatterjea contraction `T`
  with `0 ≤ k < 1/2`:
  1. `T` has a **unique fixed point** `b ∈ X`;
  2. `m(b, b) = 0`;
  3. every periodic point of `T` equals `b`;
  4. every Picard orbit `(T^[n] x)` converges to `b` in both `τ_m` and `m^w`
     (i.e. `m(T^[n] x, b) → 0`, `m(T^[n] x, T^[n] x) → 0`, and `m^w(T^[n] x, b) → 0`).
- **`asadi_chatterjea_weak_complete_fixed_point`**: Even under *weak* completeness
  (assuming only `lim (m(x_n, x*) - m_{x_n, x*}) = 0`, without `M_{x_n, x*} - m_{x_n, x*} → 0`),
  `b = T x*` is still the unique fixed point of `T` for all `k ∈ [0, 1/2)`.
- **`sharpness_at_half`**: At `k = 1/2`, the theorem fails even on the complete metric
  (hence complete M-metric) space `(ℕ, |i - j|)` with `T(n) = n + 1`.
- **`non_partial_beyond_sqrt3_minus_1_over_2`**: On the complete non-partial M-metric
  space `([0, ∞), (x + y) / 2)`, `T(x) = (4 / 5) * x` is a Chatterjea contraction with
  optimal constant `k = 4 / 9 ∈ ((√3 - 1) / 2, 1 / 2)` (strictly outside earlier
  partial ranges).
-/

namespace MMetricChatterjea

/-- An M-metric space `(X, m)` in the exact sense of Asadi–Karapınar–Salimi (2014),
Definition 1.2: `m : X × X → [0, ∞)` satisfying `(m1)`, `(m2)`, `(m3)`, `(m4)`. -/
structure MMetricSpace (X : Type*) where
  m : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ m x y
  m1 : ∀ x y, (m x x = m y y ∧ m y y = m x y) ↔ x = y
  m2 : ∀ x y, min (m x x) (m y y) ≤ m x y
  m3 : ∀ x y, m x y = m y x
  m4 : ∀ x y z,
    m x y - min (m x x) (m y y) ≤
      (m x z - min (m x x) (m z z)) + (m z y - min (m z z) (m y y))

namespace MMetricSpace

variable {X : Type*} (S : MMetricSpace X)

/-- `m_{xy} := min {m(x, x), m(y, y)}` (Asadi et al. 2014, Notation 1). -/
def mMin (x y : X) : ℝ := min (S.m x x) (S.m y y)

/-- `M_{xy} := max {m(x, x), m(y, y)}` (Asadi et al. 2014, Notation 2). -/
def mMax (x y : X) : ℝ := max (S.m x x) (S.m y y)

/-- The canonical associated ordinary metric `m^w(x, y) = m(x, y) - 2 m_{xy} + M_{xy}`
(Asadi et al. 2014, Example 1.2(1)). -/
def mw (x y : X) : ℝ := S.m x y - 2 * S.mMin x y + S.mMax x y

lemma mMin_nonneg (x y : X) : 0 ≤ S.mMin x y :=
  le_min (S.nonneg x x) (S.nonneg y y)

lemma mMin_le_left (x y : X) : S.mMin x y ≤ S.m x x :=
  min_le_left _ _

lemma mMin_le_right (x y : X) : S.mMin x y ≤ S.m y y :=
  min_le_right _ _

lemma mMin_le_m (x y : X) : S.mMin x y ≤ S.m x y :=
  S.m2 x y

lemma mMin_le_mMax (x y : X) : S.mMin x y ≤ S.mMax x y :=
  min_le_max

lemma mMin_symm (x y : X) : S.mMin x y = S.mMin y x :=
  min_comm _ _

lemma mMax_symm (x y : X) : S.mMax x y = S.mMax y x :=
  max_comm _ _

lemma m_le_add_mMin (x y z : X) :
    S.m x y ≤ S.m x z + S.m z y + S.mMin x y := by
  have h4 := S.m4 x y z
  have h1 : 0 ≤ S.mMin x z := S.mMin_nonneg x z
  have h2 : 0 ≤ S.mMin z y := S.mMin_nonneg z y
  dsimp [mMin] at h1 h2 ⊢
  linarith

lemma eq_of_m_eq_zero {x y : X} (hx : S.m x x = 0) (hy : S.m y y = 0) (hxy : S.m x y = 0) :
    x = y :=
  (S.m1 x y).1 ⟨by linarith, by linarith⟩

/-- `m`-Cauchy sequence in the sense of Asadi–Karapınar–Salimi (2014), Definition 2.1(2):
both `m(x_n, x_m) - m_{x_n, x_m}` and `M_{x_n, x_m} - m_{x_n, x_m}` converge as `n, m → ∞`. -/
def IsMCauchy (u : ℕ → X) : Prop :=
  (∃ L₁ : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
    |(S.m (u n) (u k) - S.mMin (u n) (u k)) - L₁| < ε) ∧
  (∃ L₂ : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
    |(S.mMax (u n) (u k) - S.mMin (u n) (u k)) - L₂| < ε)

/-- `τ_m`-convergence (Definition 2.1(1)): `lim_{n → ∞} (m(u_n, a) - m_{u_n, a}) = 0`. -/
def MConverges (u : ℕ → X) (a : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.m (u n) a - S.mMin (u n) a < ε

/-- Full `m`-convergence (Definition 2.1(3) / Lemma 2.1(2), equivalent to `m^w(u_n, a) → 0`):
both `m(u_n, a) - m_{u_n, a} → 0` and `M_{u_n, a} - m_{u_n, a} → 0`. -/
def MCompleteConverges (u : ℕ → X) (a : X) : Prop :=
  S.MConverges u a ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.mMax (u n) a - S.mMin (u n) a < ε

/-- Completeness of `(X, m)` (Asadi–Karapınar–Salimi 2014, Definition 2.1(3)). -/
def IsComplete : Prop :=
  ∀ u : ℕ → X, S.IsMCauchy u → ∃ a : X, S.MCompleteConverges u a

/-- Weak completeness: every `m`-Cauchy sequence merely `τ_m`-converges to some `a ∈ X`
(without requiring `M_{u_n, a} - m_{u_n, a} → 0`). -/
def IsWeaklyComplete : Prop :=
  ∀ u : ℕ → X, S.IsMCauchy u → ∃ a : X, S.MConverges u a

lemma isWeaklyComplete_of_isComplete (hC : S.IsComplete) : S.IsWeaklyComplete :=
  fun u hu => let ⟨a, ha⟩ := hC u hu; ⟨a, ha.1⟩

/-- Chatterjea contraction condition (Asadi–Karapınar–Salimi 2014, Theorem 3.3 / eq. (8)):
`0 ≤ k < 1/2` and `m(Tx, Ty) ≤ k * (m(x, Ty) + m(Tx, y))` for all `x, y ∈ X`. -/
def IsChatterjea (T : X → X) (k : ℝ) : Prop :=
  0 ≤ k ∧ k < 1 / 2 ∧ ∀ x y : X, S.m (T x) (T y) ≤ k * (S.m x (T y) + S.m (T x) y)

/-- Helper: finite maximum over `Fin (N + 1) × Fin (N + 1)` of `m(T^[i] x₀, T^[j] x₀)`. -/
lemma exists_prefix_max (T : X → X) (x₀ : X) (N : ℕ) :
    ∃ D : ℝ,
      (∀ i ≤ N, ∀ j ≤ N, S.m ((T^[i]) x₀) ((T^[j]) x₀) ≤ D) ∧
      (∃ i ≤ N, ∃ j ≤ N, S.m ((T^[i]) x₀) ((T^[j]) x₀) = D) := by
  let s : Finset (ℕ × ℕ) := (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))
  have hs : s.Nonempty := ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ N),
    Finset.mem_range.2 (Nat.zero_lt_succ N)⟩⟩
  let f : ℕ × ℕ → ℝ := fun p => S.m ((T^[p.1]) x₀) ((T^[p.2]) x₀)
  obtain ⟨⟨i₀, j₀⟩, hmem, hmax⟩ := Finset.exists_max_image s f hs
  refine ⟨f (i₀, j₀), ?_, ?_⟩
  · intro i hi j hj
    exact hmax (i, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi),
      Finset.mem_range.2 (Nat.lt_succ_of_le hj)⟩)
  · rcases Finset.mem_product.1 hmem with ⟨hi₀, hj₀⟩
    exact ⟨i₀, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀),
           j₀, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₀), rfl⟩

/-- **Lemma 1 (Exact Uniform Diameter Bound for Chatterjea Orbits in M-Metric Spaces).**
For any Chatterjea contraction `(T, k)` with `0 ≤ k < 1/2` and any starting point `x₀ ∈ X`,
the entire Picard orbit has uniformly bounded `m`-values:
`m(T^[i] x₀, T^[j] x₀) ≤ (m(x₀, T x₀) + m(x₀, x₀)) / (1 - 2k)` for all `i, j ∈ ℕ`. -/
theorem chatterjea_orbit_diameter_bound {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) (x₀ : X) :
    ∀ i j : ℕ, S.m ((T^[i]) x₀) ((T^[j]) x₀) ≤ (S.m x₀ (T x₀) + S.m x₀ x₀) / (1 - 2 * k) := by
  rcases hT with ⟨hk0, hk12, hchat⟩
  have h12k : 0 < 1 - 2 * k := by linarith
  intro i j
  let N := max i j
  obtain ⟨D, hDle, i₀, hi₀, j₀, hj₀, hDeq⟩ := S.exists_prefix_max T x₀ N
  have hD_bound : (1 - 2 * k) * D ≤ S.m x₀ (T x₀) + S.m x₀ x₀ := by
    cases i₀ with
    | zero =>
      cases j₀ with
      | zero =>
        -- `D = m(x₀, x₀)`
        have hD0 : D = S.m x₀ x₀ := by simpa using hDeq.symm
        have h01 : 0 ≤ S.m x₀ (T x₀) := S.nonneg _ _
        have h00 : 0 ≤ S.m x₀ x₀ := S.nonneg _ _
        rw [hD0]
        nlinarith
      | succ j' =>
        -- `D = m(x₀, x_{j'+1}) ≤ m(x₀, x₁) + m(x₁, x_{j'+1}) + m(x₀, x₀)` and
        -- `m(x₁, x_{j'+1}) = m(T x₀, T x_{j'}) ≤ k (m(x₀, x_{j'+1}) + m(x₁, x_{j'})) ≤ 2k D`.
        have htri : S.m x₀ ((T^[j' + 1]) x₀) ≤
            S.m x₀ (T x₀) + S.m (T x₀) ((T^[j' + 1]) x₀) + S.m x₀ x₀ := by
          have h1 := S.m_le_add_mMin x₀ ((T^[j' + 1]) x₀) (T x₀)
          have h2 : S.mMin x₀ ((T^[j' + 1]) x₀) ≤ S.m x₀ x₀ := S.mMin_le_left _ _
          linarith
        have hj'_le : j' ≤ N := by omega
        have h1_le : 1 ≤ N := by omega
        have hchat1 : S.m (T x₀) ((T^[j' + 1]) x₀) ≤ 2 * k * D := by
          rw [Function.iterate_succ_apply']
          have hc := hchat x₀ ((T^[j']) x₀)
          have hb1 : S.m x₀ (T ((T^[j']) x₀)) ≤ D := by
            simpa [Function.iterate_succ_apply'] using hDle 0 (Nat.zero_le N) (j' + 1) hj₀
          have hb2 : S.m (T x₀) ((T^[j']) x₀) ≤ D := by
            simpa using hDle 1 h1_le j' hj'_le
          nlinarith
        have hDval : D = S.m x₀ ((T^[j' + 1]) x₀) := by simpa using hDeq.symm
        linarith
    | succ i' =>
      cases j₀ with
      | zero =>
        -- Symmetric to `i₀ = 0, j₀ = succ i'` via `(m3)`.
        have htri : S.m x₀ ((T^[i' + 1]) x₀) ≤
            S.m x₀ (T x₀) + S.m (T x₀) ((T^[i' + 1]) x₀) + S.m x₀ x₀ := by
          have h1 := S.m_le_add_mMin x₀ ((T^[i' + 1]) x₀) (T x₀)
          have h2 : S.mMin x₀ ((T^[i' + 1]) x₀) ≤ S.m x₀ x₀ := S.mMin_le_left _ _
          linarith
        have hi'_le : i' ≤ N := by omega
        have h1_le : 1 ≤ N := by omega
        have hchat1 : S.m (T x₀) ((T^[i' + 1]) x₀) ≤ 2 * k * D := by
          rw [Function.iterate_succ_apply']
          have hc := hchat x₀ ((T^[i']) x₀)
          have hb1 : S.m x₀ (T ((T^[i']) x₀)) ≤ D := by
            simpa [Function.iterate_succ_apply'] using hDle 0 (Nat.zero_le N) (i' + 1) hi₀
          have hb2 : S.m (T x₀) ((T^[i']) x₀) ≤ D := by
            simpa using hDle 1 h1_le i' hi'_le
          nlinarith
        have hDval : D = S.m x₀ ((T^[i' + 1]) x₀) := by
          rw [S.m3]
          simpa using hDeq.symm
        linarith
      | succ j' =>
        -- `D = m(T x_{i'}, T x_{j'}) ≤ k (m(x_{i'}, x_{j'+1}) + m(x_{i'+1}, x_{j'})) ≤ 2k D`
        have hi'_le : i' ≤ N := by omega
        have hj'_le : j' ≤ N := by omega
        have hchat2 : S.m ((T^[i' + 1]) x₀) ((T^[j' + 1]) x₀) ≤ 2 * k * D := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hc := hchat ((T^[i']) x₀) ((T^[j']) x₀)
          have hb1 : S.m ((T^[i']) x₀) (T ((T^[j']) x₀)) ≤ D := by
            simpa [Function.iterate_succ_apply'] using hDle i' hi'_le (j' + 1) hj₀
          have hb2 : S.m (T ((T^[i']) x₀)) ((T^[j']) x₀) ≤ D := by
            simpa [Function.iterate_succ_apply'] using hDle (i' + 1) hi₀ j' hj'_le
          nlinarith
        have hDval : D ≤ 2 * k * D := by linarith
        have h01 : 0 ≤ S.m x₀ (T x₀) := S.nonneg _ _
        have h00 : 0 ≤ S.m x₀ x₀ := S.nonneg _ _
        linarith
  have hD_div : D ≤ (S.m x₀ (T x₀) + S.m x₀ x₀) / (1 - 2 * k) :=
    (le_div_iff₀ h12k).2 (by linarith)
  exact le_trans (hDle i (le_max_left i j) j (le_max_right i j)) hD_div

/-- **Lemma 2 (Geometric Contraction of Tail Diameters).**
For all `n ∈ ℕ` and all `i, j ≥ n`,
`m(T^[i] x₀, T^[j] x₀) ≤ (2k)^n * ((m(x₀, T x₀) + m(x₀, x₀)) / (1 - 2k))`. -/
theorem chatterjea_tail_diameter_geometric {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) (x₀ : X) :
    ∀ n : ℕ, ∀ i ≥ n, ∀ j ≥ n,
      S.m ((T^[i]) x₀) ((T^[j]) x₀) ≤
        (2 * k) ^ n * ((S.m x₀ (T x₀) + S.m x₀ x₀) / (1 - 2 * k)) := by
  set C := (S.m x₀ (T x₀) + S.m x₀ x₀) / (1 - 2 * k)
  intro n
  induction n with
  | zero =>
    intro i _ j _
    simpa using S.chatterjea_orbit_diameter_bound hT x₀ i j
  | succ n ih =>
    intro i hi j hj
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hi' : i' ≥ n := by omega
    have hj' : j' ≥ n := by omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hc := hT.2.2 ((T^[i']) x₀) ((T^[j']) x₀)
    have h1 : S.m ((T^[i']) x₀) (T ((T^[j']) x₀)) ≤ (2 * k) ^ n * C := by
      simpa [Function.iterate_succ_apply'] using ih i' hi' (j' + 1) (by omega)
    have h2 : S.m (T ((T^[i']) x₀)) ((T^[j']) x₀) ≤ (2 * k) ^ n * C := by
      simpa [Function.iterate_succ_apply'] using ih (i' + 1) (by omega) j' hj'
    have hk0 : 0 ≤ k := hT.1
    calc
      S.m (T ((T^[i']) x₀)) (T ((T^[j']) x₀))
          ≤ k * (S.m ((T^[i']) x₀) (T ((T^[j']) x₀)) + S.m (T ((T^[i']) x₀)) ((T^[j']) x₀)) := hc
      _ ≤ k * ((2 * k) ^ n * C + (2 * k) ^ n * C) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk0
      _ = (2 * k) ^ (n + 1) * C := by rw [pow_succ']; ring

/-- Corollary: `m(T^[i] x₀, T^[j] x₀) → 0` uniformly as `i, j → ∞`. -/
lemma chatterjea_orbit_m_tendsto_zero {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) (x₀ : X) :
    ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, S.m ((T^[i]) x₀) ((T^[j]) x₀) < ε := by
  intro ε hε
  set C := (S.m x₀ (T x₀) + S.m x₀ x₀) / (1 - 2 * k)
  have h12k : 0 < 1 - 2 * k := by linarith [hT.2.1]
  have hC : 0 ≤ C := div_nonneg (add_nonneg (S.nonneg _ _) (S.nonneg _ _)) (le_of_lt h12k)
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · refine ⟨0, fun i _ j _ => ?_⟩
    have hle := S.chatterjea_tail_diameter_geometric hT x₀ 0 i (Nat.zero_le _) j (Nat.zero_le _)
    have : S.m ((T^[i]) x₀) ((T^[j]) x₀) ≤ 0 := by simpa [C, ← hC0] using hle
    linarith
  · have h2k_lt : 2 * k < 1 := by linarith [hT.2.1]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hCpos) h2k_lt
    refine ⟨N, fun i hi j hj => ?_⟩
    have hle := S.chatterjea_tail_diameter_geometric hT x₀ N i hi j hj
    have hmul : (2 * k) ^ N * C < (ε / C) * C := mul_lt_mul_of_pos_right hN hCpos
    have hcancel : (ε / C) * C = ε := div_mul_cancel₀ ε (ne_of_gt hCpos)
    linarith

/-- **Lemma 3 (`m`-Cauchyness of Every Chatterjea Picard Orbit).**
For every `0 ≤ k < 1/2` and every `x₀ ∈ X`, `(T^[n] x₀)` is an `m`-Cauchy sequence
with both limits equal to `0`. -/
theorem chatterjea_orbit_mCauchy {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) (x₀ : X) :
    S.IsMCauchy (fun n => (T^[n]) x₀) := by
  have hzero := S.chatterjea_orbit_m_tendsto_zero hT x₀
  constructor
  · refine ⟨0, fun ε hε => ?_⟩
    rcases hzero ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn j hj => ?_⟩
    have hge : 0 ≤ S.m ((T^[n]) x₀) ((T^[j]) x₀) - S.mMin ((T^[n]) x₀) ((T^[j]) x₀) :=
      sub_nonneg.2 (S.mMin_le_m _ _)
    have hlt : S.m ((T^[n]) x₀) ((T^[j]) x₀) - S.mMin ((T^[n]) x₀) ((T^[j]) x₀) < ε := by
      linarith [hN n hn j hj, S.mMin_nonneg ((T^[n]) x₀) ((T^[j]) x₀)]
    simpa [abs_of_nonneg hge] using hlt
  · refine ⟨0, fun ε hε => ?_⟩
    rcases hzero ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn j hj => ?_⟩
    have hge : 0 ≤ S.mMax ((T^[n]) x₀) ((T^[j]) x₀) - S.mMin ((T^[n]) x₀) ((T^[j]) x₀) :=
      sub_nonneg.2 (S.mMin_le_mMax _ _)
    have hmax : S.mMax ((T^[n]) x₀) ((T^[j]) x₀) < ε :=
      max_lt (hN n hn n hn) (hN j hj j hj)
    have hlt : S.mMax ((T^[n]) x₀) ((T^[j]) x₀) - S.mMin ((T^[n]) x₀) ((T^[j]) x₀) < ε := by
      linarith [S.mMin_nonneg ((T^[n]) x₀) ((T^[j]) x₀)]
    simpa [abs_of_nonneg hge] using hlt

/-- Any fixed point `b` of a Chatterjea contraction (`k < 1/2`) satisfies `m(b, b) = 0`,
and any two fixed points are equal. -/
lemma chatterjea_fixed_point_self_zero {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) {b : X} (hb : T b = b) : S.m b b = 0 := by
  have h1 : S.m b b ≤ k * (S.m b b + S.m b b) := by
    simpa [hb] using hT.2.2 b b
  have h0 : 0 ≤ S.m b b := S.nonneg b b
  nlinarith [hT.2.1]

lemma chatterjea_fixed_point_unique {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) {a b : X} (ha : T a = a) (hb : T b = b) : a = b := by
  have ha0 : S.m a a = 0 := S.chatterjea_fixed_point_self_zero hT ha
  have hb0 : S.m b b = 0 := S.chatterjea_fixed_point_self_zero hT hb
  have hab : S.m a b ≤ k * (S.m a b + S.m a b) := by
    simpa [ha, hb, S.m3] using hT.2.2 a b
  have h0 : 0 ≤ S.m a b := S.nonneg a b
  have hab0 : S.m a b = 0 := by nlinarith [hT.2.1]
  exact S.eq_of_m_eq_zero ha0 hb0 hab0

/-- Any periodic point `T^[p] x = x` (`p ≥ 1`) of a Chatterjea contraction equals the fixed point. -/
lemma chatterjea_periodic_eq_fixed {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) {b : X} (hb : T b = b)
    {x : X} {p : ℕ} (hp : 0 < p) (hpx : (T^[p]) x = x) : x = b := by
  have hconst : ∀ q : ℕ, (T^[q * p]) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hpx]
  have hxx : S.m x x = 0 := by
    by_contra hne
    have hpos : 0 < S.m x x := lt_of_le_of_ne (S.nonneg x x) (Ne.symm hne)
    rcases S.chatterjea_orbit_m_tendsto_zero hT x (S.m x x) hpos with ⟨N, hN⟩
    have hle : N ≤ N * p := Nat.le_mul_of_pos_right N hp
    have hlt := hN (N * p) hle (N * p) hle
    rw [hconst N] at hlt
    exact lt_irrefl _ hlt
  have hxt : S.m x (T x) = 0 := by
    by_contra hne
    have hpos : 0 < S.m x (T x) := lt_of_le_of_ne (S.nonneg x (T x)) (Ne.symm hne)
    rcases S.chatterjea_orbit_m_tendsto_zero hT x (S.m x (T x)) hpos with ⟨N, hN⟩
    have hle : N ≤ N * p := Nat.le_mul_of_pos_right N hp
    have hlt := hN (N * p) hle (N * p + 1) (by omega)
    have h1 : (T^[N * p + 1]) x = T x := by rw [Function.iterate_succ_apply', hconst N]
    rw [hconst N, h1] at hlt
    exact lt_irrefl _ hlt
  have htxtx : S.m (T x) (T x) = 0 := by
    have h1 : S.m (T x) (T x) ≤ k * (S.m x (T x) + S.m (T x) x) := hT.2.2 x x
    rw [S.m3 (T x) x, hxt] at h1
    linarith [S.nonneg (T x) (T x)]
  have htx : T x = x := (S.eq_of_m_eq_zero hxx htxtx hxt).symm
  exact S.chatterjea_fixed_point_unique hT htx hb

/-- Convergence of *every* Picard orbit `(T^[n] x)` to the fixed point `b` in both `m` and `m^w`. -/
lemma chatterjea_all_orbits_converge {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) {b : X} (hb : T b = b) (x : X) :
    S.MCompleteConverges (fun n => (T^[n]) x) b ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.m ((T^[n]) x) b < ε) ∧
    (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.mw ((T^[n]) x) b < ε) := by
  have hb0 : S.m b b = 0 := S.chatterjea_fixed_point_self_zero hT hb
  -- First prove `m(T^[n] x, b) → 0` by comparing with the orbit diameter bound!
  -- Actually, directly: `m(T^[n+1] x, b) = m(T (T^[n] x), T b) ≤ k (m(T^[n] x, b) + m(T^[n+1] x, b))`,
  -- wait: `m(T^[n+1] x, b) ≤ (k / (1 - k)) * m(T^[n] x, b)`!!
  have hstep : ∀ n : ℕ, S.m ((T^[n + 1]) x) b ≤ (k / (1 - k)) * S.m ((T^[n]) x) b := by
    intro n
    have h1k : 0 < 1 - k := by linarith [hT.2.1]
    have hc : S.m ((T^[n + 1]) x) b ≤ k * (S.m ((T^[n]) x) b + S.m ((T^[n + 1]) x) b) := by
      rw [Function.iterate_succ_apply']
      conv_lhs => rw [← hb]
      have := hT.2.2 ((T^[n]) x) b
      simpa [hb] using this
    have hmul : (1 - k) * S.m ((T^[n + 1]) x) b ≤ k * S.m ((T^[n]) x) b := by linarith
    have hdiv := (le_div_iff₀ h1k).2 (by linarith : S.m ((T^[n + 1]) x) b * (1 - k) ≤ k * S.m ((T^[n]) x) b)
    rwa [mul_div_right_comm] at hdiv
  set r := k / (1 - k)
  have hr0 : 0 ≤ r := div_nonneg hT.1 (by linarith [hT.2.1])
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by linarith [hT.2.1])]
    linarith [hT.2.1]
  have hpow : ∀ n : ℕ, S.m ((T^[n]) x) b ≤ r ^ n * S.m x b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        S.m ((T^[n + 1]) x) b ≤ r * S.m ((T^[n]) x) b := hstep n
        _ ≤ r * (r ^ n * S.m x b) := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (n + 1) * S.m x b := by rw [pow_succ']; ring
  have hm_zero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.m ((T^[n]) x) b < ε := by
    intro ε hε
    rcases eq_or_lt_of_le (S.nonneg x b) with hxb0 | hxbpos
    · refine ⟨0, fun n _ => ?_⟩
      have hle := hpow n
      rw [← hxb0, mul_zero] at hle
      linarith
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hxbpos) hr1
      refine ⟨N, fun n hn => ?_⟩
      have h1 : r ^ n ≤ r ^ N := pow_le_pow_of_le_one hr0 (le_of_lt hr1) hn
      have h2 : r ^ N * S.m x b < ε := by
        have := mul_lt_mul_of_pos_right hN hxbpos
        rwa [div_mul_cancel₀ ε (ne_of_gt hxbpos)] at this
      have h3 : r ^ n * S.m x b ≤ r ^ N * S.m x b :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hxbpos)
      linarith [hpow n]
  have hself_zero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.m ((T^[n]) x) ((T^[n]) x) < ε := by
    intro ε hε
    rcases S.chatterjea_orbit_m_tendsto_zero hT x ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => hN n hn n hn⟩
  have hcomp : S.MCompleteConverges (fun n => (T^[n]) x) b := by
    constructor
    · intro ε hε
      rcases hm_zero ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hmin : S.mMin ((T^[n]) x) b = 0 := by
        simp [mMin, hb0, S.nonneg]
      linarith [hN n hn]
    · intro ε hε
      rcases hself_zero ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hmin : S.mMin ((T^[n]) x) b = 0 := by
        simp [mMin, hb0, S.nonneg]
      have hmax : S.mMax ((T^[n]) x) b = S.m ((T^[n]) x) ((T^[n]) x) := by
        simp [mMax, hb0, S.nonneg]
      linarith [hN n hn]
  have hmw : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.mw ((T^[n]) x) b < ε := by
    intro ε hε
    rcases hm_zero (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
    rcases hself_zero (ε / 2) (by linarith) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    have hmin : S.mMin ((T^[n]) x) b = 0 := by simp [mMin, hb0, S.nonneg]
    have hmax : S.mMax ((T^[n]) x) b = S.m ((T^[n]) x) ((T^[n]) x) := by simp [mMax, hb0, S.nonneg]
    dsimp [mw]
    linarith
  exact ⟨hcomp, hm_zero, hmw⟩

/-- **Theorem (Weak Completeness Version).**
Even assuming only `IsWeaklyComplete` (`m(x_n, a) - m_{x_n, a} → 0` without
`M_{x_n, a} - m_{x_n, a} → 0`), every Chatterjea contraction `(T, k)` with `0 ≤ k < 1/2`
still has a unique fixed point `b = T a` with `m(b, b) = 0`. -/
theorem asadi_chatterjea_weak_complete_fixed_point [Nonempty X]
    (hWC : S.IsWeaklyComplete) {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) :
    (∃! b : X, T b = b) ∧
    (∀ b : X, T b = b →
      S.m b b = 0 ∧
      (∀ x : X, ∀ p : ℕ, 0 < p → (T^[p]) x = x → x = b) ∧
      (∀ x : X, S.MCompleteConverges (fun n => (T^[n]) x) b)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcauchy := S.chatterjea_orbit_mCauchy hT x₀
  rcases hWC _ hcauchy with ⟨a, ha⟩
  -- Since `m(x_n, x_n) → 0`, `m_{x_n, a} ≤ m(x_n, x_n) → 0`, hence `m(x_n, a) → 0`.
  have hma_zero : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.m ((T^[n]) x₀) a < ε := by
    intro ε hε
    rcases ha (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
    rcases S.chatterjea_orbit_m_tendsto_zero hT x₀ (ε / 2) (by linarith) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn) n (le_trans (le_max_right _ _) hn)
    have h3 : S.mMin ((T^[n]) x₀) a ≤ S.m ((T^[n]) x₀) ((T^[n]) x₀) := S.mMin_le_left _ _
    linarith
  -- Step 1: Prove `m(a, T a) - m_{a, T a} = 0`.
  have hdiff_zero : S.m a (T a) - S.mMin a (T a) = 0 := by
    have hge : 0 ≤ S.m a (T a) - S.mMin a (T a) := sub_nonneg.2 (S.mMin_le_m _ _)
    by_contra hne
    have hpos : 0 < S.m a (T a) - S.mMin a (T a) := lt_of_le_of_ne hge (Ne.symm hne)
    -- Let `δ = (1 - k) * (m(a, T a) - m_{a, T a}) > 0`.
    have h1k : 0 < 1 - k := by linarith [hT.2.1]
    set δ := (1 - k) * (S.m a (T a) - S.mMin a (T a))
    have hδ : 0 < δ := mul_pos h1k hpos
    rcases hma_zero (δ / 4) (by linarith) with ⟨N₁, hN₁⟩
    rcases S.chatterjea_orbit_m_tendsto_zero hT x₀ (δ / 4) (by linarith) with ⟨N₂, hN₂⟩
    let n := max N₁ N₂
    have hxn_a : S.m ((T^[n]) x₀) a < δ / 4 := hN₁ n (le_max_left _ _)
    have hxn1_a : S.m ((T^[n + 1]) x₀) a < δ / 4 := hN₁ (n + 1) (by omega)
    have hxn_self : S.m ((T^[n]) x₀) ((T^[n]) x₀) < δ / 4 :=
      hN₂ n (le_max_right _ _) n (le_max_right _ _)
    -- By `(m4)` on `(a, T a)` via `x_{n+1}`:
    have htri1 : S.m a (T a) - S.mMin a (T a) ≤
        S.m a ((T^[n + 1]) x₀) + S.m ((T^[n + 1]) x₀) (T a) := by
      have h := S.m4 a (T a) ((T^[n + 1]) x₀)
      have h1 : 0 ≤ min (S.m a a) (S.m ((T^[n + 1]) x₀) ((T^[n + 1]) x₀)) :=
        le_min (S.nonneg _ _) (S.nonneg _ _)
      have h2 : 0 ≤ min (S.m ((T^[n + 1]) x₀) ((T^[n + 1]) x₀)) (S.m (T a) (T a)) :=
        le_min (S.nonneg _ _) (S.nonneg _ _)
      change S.m a (T a) - min (S.m a a) (S.m (T a) (T a)) ≤ _
      linarith
    -- By Chatterjea on `(x_n, a)`:
    have hchat_na : S.m ((T^[n + 1]) x₀) (T a) ≤
        k * (S.m ((T^[n]) x₀) (T a) + S.m ((T^[n + 1]) x₀) a) := by
      rw [Function.iterate_succ_apply']
      exact hT.2.2 ((T^[n]) x₀) a
    -- By `(m4)` on `(x_n, T a)` via `a`:
    have htri2 : S.m ((T^[n]) x₀) (T a) ≤
        S.m ((T^[n]) x₀) a + (S.m a (T a) - S.mMin a (T a)) + S.m ((T^[n]) x₀) ((T^[n]) x₀) := by
      have h := S.m4 ((T^[n]) x₀) (T a) a
      have h1 := S.mMin_nonneg ((T^[n]) x₀) a
      have h2 : S.mMin ((T^[n]) x₀) (T a) ≤ S.m ((T^[n]) x₀) ((T^[n]) x₀) := S.mMin_le_left _ _
      dsimp [mMin] at h1 h2 ⊢
      linarith
    have ha_xn1 : S.m a ((T^[n + 1]) x₀) < δ / 4 := by rwa [S.m3]
    have hk0 : 0 ≤ k := hT.1
    have hk12 : k < 1 / 2 := hT.2.1
    -- Combine: `m(a, Ta) - m_{a, Ta} < (1 + 3k)(δ/4) + k(m(a, Ta) - m_{a, Ta}) < δ + k(...)`, contradiction!
    nlinarith
  -- Step 2: Deduce `m(T a, T a) = 0` and `m(a, T a) = 0`.
  have hTa_self : S.m (T a) (T a) = 0 := by
    have h1 : S.m (T a) (T a) ≤ k * (S.m a (T a) + S.m (T a) a) := hT.2.2 a a
    rw [S.m3 (T a) a] at h1
    have h2 : S.m a (T a) = S.mMin a (T a) := by linarith
    have h3 : S.mMin a (T a) ≤ S.m (T a) (T a) := S.mMin_le_right _ _
    have h4 : 0 ≤ S.m (T a) (T a) := S.nonneg _ _
    nlinarith [hT.1, hT.2.1]
  have ha_Ta : S.m a (T a) = 0 := by
    have h1 : S.m a (T a) = S.mMin a (T a) := by linarith
    have h2 : S.mMin a (T a) ≤ S.m (T a) (T a) := S.mMin_le_right _ _
    linarith [S.nonneg a (T a)]
  -- Step 3: Show `b := T a` satisfies `T b = b`!
  let b := T a
  have hb_self : S.m b b = 0 := hTa_self
  have ha_b : S.m a b = 0 := ha_Ta
  have hb_Tb : S.m b (T b) = 0 := by
    have h1 : S.m b (T b) ≤ k * (S.m a (T b) + S.m b b) := by
      dsimp [b]
      exact hT.2.2 a (T a)
    have h2 : S.m a (T b) ≤ S.m a b + S.m b (T b) + S.mMin a (T b) := S.m_le_add_mMin a (T b) b
    have h3 : S.mMin a (T b) ≤ S.m (T b) (T b) := S.mMin_le_right _ _
    have h4 : S.m (T b) (T b) ≤ 2 * k * S.m b (T b) := by
      have := hT.2.2 b b
      rw [S.m3 (T b) b] at this
      linarith
    have h5 : S.m b (T b) ≤ k * (1 + 2 * k) * S.m b (T b) := by
      have hk0 : 0 ≤ k := hT.1
      nlinarith
    have hcoeff : k * (1 + 2 * k) < 1 := by nlinarith [hT.1, hT.2.1]
    have hnn : 0 ≤ S.m b (T b) := S.nonneg _ _
    nlinarith
  have hTb_self : S.m (T b) (T b) = 0 := by
    have h1 : S.m (T b) (T b) ≤ k * (S.m b (T b) + S.m (T b) b) := hT.2.2 b b
    rw [S.m3 (T b) b, hb_Tb] at h1
    linarith [S.nonneg (T b) (T b)]
  have hTb : T b = b := (S.eq_of_m_eq_zero hb_self hTb_self hb_Tb).symm
  refine ⟨⟨b, hTb, fun y hy => S.chatterjea_fixed_point_unique hT hy hTb⟩, fun b' hb' => ?_⟩
  exact ⟨S.chatterjea_fixed_point_self_zero hT hb',
         fun x p hp hpx => S.chatterjea_periodic_eq_fixed hT hb' hp hpx,
         fun x => (S.chatterjea_all_orbits_converge hT hb' x).1⟩

/-- **Main Theorem (Complete Affirmative Resolution of Asadi–Karapınar–Salimi 2014, Theorem 3.3 / `FORM-21822`).**
Let `(X, m)` be any nonempty complete M-metric space and let `T : X → X` satisfy the
Chatterjea contraction condition `m(Tx, Ty) ≤ k * (m(x, Ty) + m(Tx, y))` for all `x, y ∈ X`
with `k ∈ [0, 1/2)`. Then:
1. `T` has a **unique fixed point** `b ∈ X`;
2. `m(b, b) = 0`;
3. every periodic point of `T` equals `b`;
4. for every `x ∈ X`, the Picard orbit `(T^[n] x)` is `m`-Cauchy and converges to `b`
   in `τ_m`, in `m`, and in the associated metric `m^w` (`m(T^[n] x, b) → 0` and
   `m^w(T^[n] x, b) → 0`). -/
theorem asadi_chatterjea_fixed_point [Nonempty X]
    (hC : S.IsComplete) {T : X → X} {k : ℝ}
    (hT : S.IsChatterjea T k) :
    (∃! b : X, T b = b) ∧
    (∀ b : X, T b = b →
      S.m b b = 0 ∧
      (∀ x : X, ∀ p : ℕ, 0 < p → (T^[p]) x = x → x = b) ∧
      (∀ x : X, S.IsMCauchy (fun n => (T^[n]) x) ∧
                S.MCompleteConverges (fun n => (T^[n]) x) b ∧
                (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.m ((T^[n]) x) b < ε) ∧
                (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, S.mw ((T^[n]) x) b < ε))) := by
  rcases S.asadi_chatterjea_weak_complete_fixed_point (S.isWeaklyComplete_of_isComplete hC) hT with
    ⟨huniq, hrest⟩
  refine ⟨huniq, fun b hb => ?_⟩
  rcases hrest b hb with ⟨hb0, hper, _⟩
  refine ⟨hb0, hper, fun x => ?_⟩
  rcases S.chatterjea_all_orbits_converge hT hb x with ⟨hcomp, hm0, hmw0⟩
  exact ⟨S.chatterjea_orbit_mCauchy hT x, hcomp, hm0, hmw0⟩

end MMetricSpace

/-!
## Sharpness Theorem A: Failure at the Endpoint `k = 1/2`

On `(ℕ, |i - j|)` (a complete ordinary metric space, hence a complete M-metric space with
zero self-distances), `T(n) = n + 1` satisfies the Chatterjea inequality at `k = 1/2`
and has NO fixed point. Thus `k < 1/2` in Asadi–Karapınar–Salimi Theorem 3.3 is sharp.
-/

section SharpnessHalf

def natMetricM : MMetricSpace ℕ where
  m := fun i j => |(i : ℝ) - (j : ℝ)|
  nonneg := fun _ _ => abs_nonneg _
  m1 := by
    intro x y
    constructor
    · rintro ⟨_, h2⟩
      have h0 : |(x : ℝ) - (y : ℝ)| = 0 := by simpa using h2.symm
      have heq : (x : ℝ) = (y : ℝ) := sub_eq_zero.1 (abs_eq_zero.1 h0)
      exact Nat.cast_injective heq
    · rintro rfl
      simp
  m2 := fun x y => by simp [abs_nonneg]
  m3 := fun x y => abs_sub_comm _ _
  m4 := fun x y z => by
    simp only [sub_self, abs_zero, min_self, sub_zero]
    exact abs_sub_le (x : ℝ) (z : ℝ) (y : ℝ)

lemma natMetricM_isComplete : natMetricM.IsComplete := by
  intro u hu
  rcases hu.1 with ⟨L, hL⟩
  -- For `n, k` large, `|(u n : ℝ) - (u k : ℝ)|` is close to `L`, hence for `n = k` we get `|0 - L| < 1/4`,
  -- so `L = 0` and eventually `|u n - u k| < 1/2`, meaning `u` is eventually constant!
  rcases hL (1 / 4) (by norm_num) with ⟨N, hN⟩
  have hL_small : |L| < 1 / 4 := by
    have h := hN N le_rfl N le_rfl
    simpa [natMetricM, MMetricSpace.mMin] using h
  have hconst : ∀ n ≥ N, u n = u N := by
    intro n hn
    have h := hN n hn N le_rfl
    have hdiff : |(u n : ℝ) - (u N : ℝ)| < 1 / 2 := by
      have h1 : |(u n : ℝ) - (u N : ℝ)| - L < 1 / 4 := (abs_lt.1 (by simpa [natMetricM, MMetricSpace.mMin] using h)).2
      have h2 : L < 1 / 4 := (abs_lt.1 hL_small).2
      linarith
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (u n : ℝ) + 1 ≤ (u N : ℝ) := by exact_mod_cast hlt
      have : 1 ≤ |(u n : ℝ) - (u N : ℝ)| := by
        rw [abs_of_neg (by linarith)]; linarith
      linarith
    · have : (u N : ℝ) + 1 ≤ (u n : ℝ) := by exact_mod_cast hgt
      have : 1 ≤ |(u n : ℝ) - (u N : ℝ)| := by
        rw [abs_of_pos (by linarith)]; linarith
      linarith
  refine ⟨u N, ?_, ?_⟩
  · intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    simp [natMetricM, MMetricSpace.mMin, hconst n hn, hε]
  · intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    simp [natMetricM, MMetricSpace.mMin, MMetricSpace.mMax, hε]

/-- **Sharpness at `k = 1/2`**: `(ℕ, |i - j|)` is a complete M-metric space where
`T(n) = n + 1` satisfies `m(Tx, Ty) ≤ (1/2) * (m(x, Ty) + m(Tx, y))` with no fixed point. -/
theorem sharpness_at_half :
    natMetricM.IsComplete ∧
    (∀ x y : ℕ, natMetricM.m (x + 1) (y + 1) ≤
      (1 / 2 : ℝ) * (natMetricM.m x (y + 1) + natMetricM.m (x + 1) y)) ∧
    (∀ x : ℕ, x + 1 ≠ x) := by
  refine ⟨natMetricM_isComplete, fun x y => ?_, fun x => Nat.succ_ne_self x⟩
  change |((x + 1 : ℕ) : ℝ) - ((y + 1 : ℕ) : ℝ)| ≤
    (1 / 2 : ℝ) * (|(x : ℝ) - ((y + 1 : ℕ) : ℝ)| + |((x + 1 : ℕ) : ℝ) - (y : ℝ)|)
  push_cast
  have h1 : ((x : ℝ) + 1) - ((y : ℝ) + 1) = (x : ℝ) - (y : ℝ) := by ring
  rw [h1]
  have htri : 2 * ((x : ℝ) - (y : ℝ)) = ((x : ℝ) - ((y : ℝ) + 1)) + (((x : ℝ) + 1) - (y : ℝ)) := by ring
  have habs := abs_add_le ((x : ℝ) - ((y : ℝ) + 1)) (((x : ℝ) + 1) - (y : ℝ))
  rw [← htri, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  linarith

end SharpnessHalf

/-!
## Sharpness Theorem B: Genuine Non-Partial M-Metric Space Beyond Earlier Partial Ranges

On `X = {x : ℝ // 0 ≤ x}` with Asadi et al.'s canonical non-partial M-metric
`m(x, y) = (x + y) / 2` (Example 1.1 of Asadi–Karapınar–Salimi 2014):
1. `(X, m)` is a complete M-metric space;
2. `(X, m)` is NOT a partial metric space (`m(1, 1) = 1 > 1/2 = m(1, 0)`);
3. `T(x) = (4 / 5) * x` is a Chatterjea contraction with optimal constant
   `k = 4 / 9 ∈ ((√3 - 1) / 2, 1 / 2)` (not a Chatterjea contraction for any `k' < 4 / 9`,
   so strictly outside earlier partial bounds such as `k < (√3 - 1) / 2 ≈ 0.3660`).
-/

section StrictSeparationNonPartial

abbrev NonnegReal := {x : ℝ // 0 ≤ x}

noncomputable def avgMMetric : MMetricSpace NonnegReal where
  m := fun x y => (x.1 + y.1) / 2
  nonneg := fun x y => by linarith [x.2, y.2]
  m1 := by
    intro x y
    constructor
    · rintro ⟨h1, _⟩
      exact Subtype.ext (by linarith)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  m2 := fun x y => by
    have h1 : min x.1 y.1 ≤ x.1 := min_le_left _ _
    have h2 : min x.1 y.1 ≤ y.1 := min_le_right _ _
    have hmin : min ((x.1 + x.1) / 2) ((y.1 + y.1) / 2) = min x.1 y.1 := by
      congr 1 <;> ring
    rw [hmin]
    linarith
  m3 := fun x y => by ring
  m4 := fun x y z => by
    have h1 : min ((x.1 + x.1) / 2) ((y.1 + y.1) / 2) = min x.1 y.1 := by congr 1 <;> ring
    have h2 : min ((x.1 + x.1) / 2) ((z.1 + z.1) / 2) = min x.1 z.1 := by congr 1 <;> ring
    have h3 : min ((z.1 + z.1) / 2) ((y.1 + y.1) / 2) = min z.1 y.1 := by congr 1 <;> ring
    rw [h1, h2, h3]
    -- `(x + y)/2 - min(x, y) = |x - y| / 2`, so `(m4)` is the triangle inequality for `|x - y| / 2`!
    have hid : ∀ a b : ℝ, (a + b) / 2 - min a b = |a - b| / 2 := by
      intro a b
      rcases le_total a b with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    rw [hid x.1 y.1, hid x.1 z.1, hid z.1 y.1]
    have htri := abs_sub_le x.1 z.1 y.1
    linarith

lemma avgMMetric_isComplete : avgMMetric.IsComplete := by
  intro u hu
  rcases hu.1 with ⟨L₁, hL₁⟩
  -- For `avgMMetric`, `m(x, y) - m_{xy} = |x - y| / 2`!
  have hid : ∀ a b : NonnegReal, avgMMetric.m a b - avgMMetric.mMin a b = |a.1 - b.1| / 2 := by
    intro a b
    have hmin : avgMMetric.mMin a b = min a.1 b.1 := by
      dsimp [MMetricSpace.mMin, avgMMetric]
      congr 1 <;> ring
    rw [hmin]
    change (a.1 + b.1) / 2 - min a.1 b.1 = |a.1 - b.1| / 2
    rcases le_total a.1 b.1 with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  -- Since `|u n - u n| / 2 = 0`, we must have `L₁ = 0`.
  have hL₁0 : L₁ = 0 := by
    by_contra hne
    have hpos : 0 < |L₁| := abs_pos.2 hne
    rcases hL₁ |L₁| hpos with ⟨N, hN⟩
    have h := hN N le_rfl N le_rfl
    rw [hid (u N) (u N)] at h
    simp at h
  -- Thus `(u n).1` is a Cauchy sequence in `ℝ`.
  have hCauchy : CauchySeq (fun n => (u n).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hL₁ (ε / 2) (by linarith) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h := hN m hm n hn
    rw [hid (u m) (u n), hL₁0, sub_zero, abs_of_nonneg (by positivity)] at h
    linarith
  rcases cauchySeq_tendsto_of_complete hCauchy with ⟨a, ha⟩
  have ha0 : 0 ≤ a := ge_of_tendsto' ha (fun n => (u n).2)
  refine ⟨⟨a, ha0⟩, ?_, ?_⟩
  · intro ε hε
    rw [Metric.tendsto_atTop] at ha
    rcases ha (2 * ε) (by linarith) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [hid (u n) ⟨a, ha0⟩]
    have h := hN n hn
    rw [Real.dist_eq] at h
    linarith
  · intro ε hε
    rw [Metric.tendsto_atTop] at ha
    rcases ha ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hmaxmin : avgMMetric.mMax (u n) ⟨a, ha0⟩ - avgMMetric.mMin (u n) ⟨a, ha0⟩ = |(u n).1 - a| := by
      dsimp [MMetricSpace.mMax, MMetricSpace.mMin, avgMMetric]
      have hx : ((u n).1 + (u n).1) / 2 = (u n).1 := by ring
      have hy : (a + a) / 2 = a := by ring
      rw [hx, hy]
      rcases le_total (u n).1 a with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    rw [hmaxmin]
    simpa [Real.dist_eq] using hN n hn

noncomputable def fourFifthsMap (x : NonnegReal) : NonnegReal :=
  ⟨(4 / 5 : ℝ) * x.1, by linarith [x.2]⟩

/-- **Strict Separation Theorem**: `avgMMetric` is a complete M-metric space that is NOT
a partial metric space, and `T(x) = (4/5) * x` is a Chatterjea contraction with sharp
constant `k = 4/9` (strictly greater than `(√3 - 1) / 2` and strictly less than `1/2`). -/
theorem non_partial_beyond_sqrt3_minus_1_over_2 :
    avgMMetric.IsComplete ∧
    (∃ x y : NonnegReal, avgMMetric.m x y < avgMMetric.m x x) ∧
    avgMMetric.IsChatterjea fourFifthsMap (4 / 9) ∧
    (∀ k' : ℝ, avgMMetric.IsChatterjea fourFifthsMap k' → 4 / 9 ≤ k') ∧
    (3661 / 10000 : ℝ) < 4 / 9 := by
  refine ⟨avgMMetric_isComplete, ?_, ?_, ?_, by norm_num⟩
  · refine ⟨⟨1, by norm_num⟩, ⟨0, le_rfl⟩, ?_⟩
    change ((1 : ℝ) + 0) / 2 < ((1 : ℝ) + 1) / 2
    norm_num
  · refine ⟨by norm_num, by norm_num, fun x y => ?_⟩
    change ((4 / 5 : ℝ) * x.1 + (4 / 5 : ℝ) * y.1) / 2 ≤
      (4 / 9 : ℝ) * ((x.1 + (4 / 5 : ℝ) * y.1) / 2 + ((4 / 5 : ℝ) * x.1 + y.1) / 2)
    linarith
  · intro k' hk'
    have h11 := hk'.2.2 ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
    change ((4 / 5 : ℝ) * 1 + (4 / 5 : ℝ) * 1) / 2 ≤
      k' * ((1 + (4 / 5 : ℝ) * 1) / 2 + ((4 / 5 : ℝ) * 1 + 1) / 2) at h11
    linarith

end StrictSeparationNonPartial

end MMetricChatterjea
