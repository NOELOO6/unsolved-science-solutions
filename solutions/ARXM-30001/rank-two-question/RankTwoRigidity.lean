import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace RankTwoRigidity

/-!
# Algebraic Certificates for the Rank-2 Agrachev Question V

This file formalizes the core algebraic theorems underlying our analysis of
Agrachev's Question V (`arXiv:1304.2590`, §V) in horizontal rank 2:

1. **Rank-2 Graded Nilpotent Lie Algebra Dichotomy** (`rank2_dim3_two_no_weak_char`,
   `rank2_weak_char_derived_abelian`):
   - Any rank-2 symbol with `dim g_{-3} = 2` (growth starting `(2, 3, 5, ...)`)
     admits no nonzero (real or complex) weak characteristic: every nonzero
     horizontal vector has nonzero adjoint image in both `g_{-2}` and `g_{-3}`.
   - Conversely, any rank-2 fundamental graded nilpotent Lie algebra admitting a
     weak characteristic `e₂` annihilating `g_{-k}` for all `k ≥ 2` has an
     abelian derived subalgebra (filiform / Goursat structure `f_{μ+1}`).
2. **Example 1 (`ℝ⁴` Polynomial Singularly Transitive Distribution)**:
   - Global bracket-generation (`martinet_nondegenerate`);
   - Explicit abnormal concatenations reaching every point of `ℝ⁴` in ≤ 9
     segments (`example1_abnormal_connect_generic`,
     `example1_abnormal_connect_degenerate`);
   - Exact polynomial lift factorization certifying the 8-dimensional `sl(3, ℝ)`
     smooth symmetry algebra (`example1_sl3_lift_factorization`,
     `example1_pde_reduction`).
3. **Example 3 (`ℝ⁵` π-Periodic Real-Analytic Distribution & Flat `(2,3,5)` Loops)**:
   - Exact trigonometric-polynomial identities for `A(s)` and `B(s)`
     (`example3_trig_A`, `example3_trig_B`);
   - Exact Hermite-cubic abnormal `±24 u²` central loops in flat `(2, 3, 5)`
     (`flat235_z_loop_pos`, `flat235_z_loop_neg`).
-/

section RankTwoSymbols

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Iterated adjoint action `(ad x)^n y`. -/
def adPow (x : L) : ℕ → L → L
  | 0, y => y
  | n + 1, y => ⁅x, adPow x n y⁆

/-- **Absence of weak characteristics for `(2, 3, 5, ...)` symbols:**
If `e₃ = ⁅e₁, e₂⁆ ≠ 0` and `e₄ = ⁅e₁, e₃⁆`, `e₅ = ⁅e₂, e₃⁆` are linearly independent
over `K` (e.g. `K = ℂ`), then for every nonzero `v = a • e₁ + b • e₂` (`a ≠ 0 ∨ b ≠ 0`),
the adjoint operator `ad v` has nonzero image both in `g_{-2}` (`⁅v, e₁⁆ ≠ 0 ∨ ⁅v, e₂⁆ ≠ 0`)
and in `g_{-3}` (`⁅v, e₃⁆ ≠ 0`). Because `g_{-2}` and `g_{-3}` are distinct graded layers,
`rank(ad v) ≥ 2`, obstructing any complex weak characteristic. -/
theorem rank2_dim3_two_no_weak_char
    (e₁ e₂ : L)
    (he₃ : ⁅e₁, e₂⁆ ≠ 0)
    (h_indep : ∀ a b : K, a • ⁅e₁, ⁅e₁, e₂⁆⁆ + b • ⁅e₂, ⁅e₁, e₂⁆⁆ = 0 → a = 0 ∧ b = 0)
    (a b : K) (hv : a ≠ 0 ∨ b ≠ 0) :
    (⁅a • e₁ + b • e₂, e₁⁆ ≠ 0 ∨ ⁅a • e₁ + b • e₂, e₂⁆ ≠ 0) ∧
    ⁅a • e₁ + b • e₂, ⁅e₁, e₂⁆⁆ ≠ 0 := by
  constructor
  · rcases hv with ha | hb
    · right
      rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero]
      intro h0
      apply he₃
      have h1 := congrArg (a⁻¹ • ·) h0
      simpa [inv_smul_smul₀ ha] using h1
    · left
      rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, zero_add, ← lie_skew e₂ e₁, smul_neg]
      intro h0
      apply he₃
      have h1 := congrArg (b⁻¹ • ·) (neg_eq_zero.mp h0)
      simpa [inv_smul_smul₀ hb] using h1
  · intro hzero
    rw [add_lie, smul_lie, smul_lie] at hzero
    have ⟨ha, hb⟩ := h_indep a b hzero
    rcases hv with h | h
    · exact h ha
    · exact h hb

/-- **Weak characteristic forces abelian derived subalgebra (filiform / Goursat structure):**
If `e₂` annihilates `adPow e₁ k e₂` for every `k ≥ 1` (the weak characteristic
annihilation condition `[e₂, g_{-m}] = 0` for all `m ≥ 2`), then by induction
using the Jacobi identity, `[adPow e₁ i e₂, adPow e₁ j e₂] = 0` for ALL `i, j ≥ 1`. -/
theorem rank2_weak_char_derived_abelian
    (e₁ e₂ : L)
    (h_wc : ∀ k : ℕ, 1 ≤ k → ⁅e₂, adPow e₁ k e₂⁆ = 0) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ⁅adPow e₁ i e₂, adPow e₁ j e₂⁆ = 0 := by
  intro i
  induction i with
  | zero =>
    intro _ hi _
    exact absurd hi (by omega)
  | succ m ih =>
    intro j _ hj
    cases m with
    | zero =>
      -- Base case i = 1: adPow e₁ 1 e₂ = ⁅e₁, e₂⁆
      change ⁅⁅e₁, e₂⁆, adPow e₁ j e₂⁆ = 0
      rw [lie_lie]
      have h1 : ⁅e₂, adPow e₁ j e₂⁆ = 0 := h_wc j hj
      have h2 : ⁅e₂, ⁅e₁, adPow e₁ j e₂⁆⁆ = 0 := h_wc (j + 1) (by omega)
      rw [h1, lie_zero, h2, sub_self]
    | succ k =>
      -- Inductive step i = k + 2 ≥ 2: adPow e₁ (k+2) e₂ = ⁅e₁, adPow e₁ (k+1) e₂⁆
      change ⁅⁅e₁, adPow e₁ (k + 1) e₂⁆, adPow e₁ j e₂⁆ = 0
      rw [lie_lie]
      have h1 : ⁅adPow e₁ (k + 1) e₂, adPow e₁ j e₂⁆ = 0 := ih j (by omega) hj
      have h2 : ⁅adPow e₁ (k + 1) e₂, ⁅e₁, adPow e₁ j e₂⁆⁆ = 0 :=
        ih (j + 1) (by omega) (by omega)
      rw [h1, lie_zero, h2, sub_self]

end RankTwoSymbols

section Example1

/-- Nondegeneracy of the cubic Martinet profile `f(y) = 3y² - 2y³`:
its first and second derivatives never vanish simultaneously, ensuring global
bracket-generation of `X₁ = ∂ₓ + (3y² - 2y³)∂_z + z ∂_w`, `X₂ = ∂_y` on `ℝ⁴`. -/
theorem martinet_nondegenerate (y : ℝ) (h1 : 6 * y * (1 - y) = 0) :
    6 * (1 - 2 * y) ≠ 0 := by
  have hy : y = 0 ∨ 1 - y = 0 := by
    have : y * (1 - y) = 0 := by linarith
    exact mul_eq_zero.mp this
  rcases hy with rfl | h
  · norm_num
  · have hy1 : y = 1 := by linarith
    subst hy1
    norm_num

/-- Abnormal flows of Example 1 on `ℝ⁴`:
vertical `V`, Martinet sheet `y = 0` flow `A`, and Martinet sheet `y = 1` flow `B`. -/
def flowV (p : ℝ × ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1, p.2.1 + s, p.2.2.1, p.2.2.2)

def flowA (p : ℝ × ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 + t, 0, p.2.2.1, p.2.2.2 + p.2.2.1 * t)

noncomputable def flowB (p : ℝ × ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 + t, 1, p.2.2.1 + t, p.2.2.2 + p.2.2.1 * t + t ^ 2 / 2)

/-- Generic 7-segment abnormal concatenation connecting any two points of `ℝ⁴`
with `x₁ - x₀ ≠ z₁ - z₀`. -/
theorem example1_abnormal_connect_generic
    (x₀ y₀ z₀ w₀ x₁ y₁ z₁ w₁ : ℝ) (hne : x₁ - x₀ ≠ z₁ - z₀) :
    let X := x₁ - x₀
    let Z := z₁ - z₀
    let W := w₁ - w₀ - z₀ * X
    let t₂ := X - Z
    let t₁ := (W - Z ^ 2 / 2) / t₂
    let t₃ := Z - t₁
    let p₁ := flowV (x₀, y₀, z₀, w₀) (1 - y₀)
    let p₂ := flowB p₁ t₁
    let p₃ := flowV p₂ (-1)
    let p₄ := flowA p₃ t₂
    let p₅ := flowV p₄ 1
    let p₆ := flowB p₅ t₃
    flowV p₆ (y₁ - 1) = (x₁, y₁, z₁, w₁) := by
  dsimp only [flowV, flowA, flowB]
  have ht2 : x₁ - x₀ - (z₁ - z₀) ≠ 0 := sub_ne_zero.mpr hne
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ring
  · ring
  · ring
  · field_simp [ht2]
    ring

/-- Degenerate 9-segment abnormal concatenation connecting any two points of `ℝ⁴`
with `x₁ - x₀ = z₁ - z₀`. -/
theorem example1_abnormal_connect_degenerate
    (x₀ y₀ z₀ w₀ x₁ y₁ z₁ w₁ : ℝ) (heq : x₁ - x₀ = z₁ - z₀) :
    let X := x₁ - x₀
    let Z := z₁ - z₀
    let W := w₁ - w₀ - z₀ * X
    let t₁ := Z ^ 2 / 2 - W
    let t₃ := Z - t₁
    let p₁ := flowV (x₀, y₀, z₀, w₀) (-y₀)
    let p₂ := flowA p₁ 1
    let p₃ := flowV p₂ 1
    let p₄ := flowB p₃ t₁
    let p₅ := flowV p₄ (-1)
    let p₆ := flowA p₅ (-1)
    let p₇ := flowV p₆ 1
    let p₈ := flowB p₇ t₃
    flowV p₈ (y₁ - 1) = (x₁, y₁, z₁, w₁) := by
  dsimp only [flowV, flowA, flowB]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · linarith
  · ring
  · ring
  · have hx : x₁ = x₀ + (z₁ - z₀) := by linarith
    subst hx
    ring

/-- Exact polynomial lift identity showing every `(L₀, L₁)`-preserving contact
symmetry `X_F` in `sl(3, ℝ)` lifts polynomially and smoothly across both
Martinet sheets `y = 0` and `y = 1`. -/
theorem example1_sl3_lift_factorization (y : ℝ) :
    let f := 3 * y ^ 2 - 2 * y ^ 3
    let fp := 6 * y * (1 - y)
    f * (f - 1) = -(1 / 6 : ℝ) * fp * y * (1 - y) * (3 - 2 * y) * (1 + 2 * y) := by
  dsimp only
  ring

/-- Algebraic core of the 8-dimensional `sl(3, ℝ)` contact 2-web PDE reduction:
cancelling the `s`-linear terms in `B_zz - 2 A_sz - 3 B_s = 0` and
`A_zz - A_s + 2 B_z = 0` forces `b₁'' = 0` and `a₁'' = 0`. -/
theorem example1_pde_reduction (a₁'' b₁' b₁'' : ℝ)
    (hB : b₁'' - 4 * b₁'' = 0)
    (hA : a₁'' - 2 * b₁' + 2 * b₁' = 0) :
    b₁'' = 0 ∧ a₁'' = 0 := by
  constructor <;> linarith

end Example1

section Example3

/-- Exact denominator-cleared trigonometric-polynomial identity for `A(s)` in Example 3
with `s = sin(t)`, `c = cos(t)`, `c² + s² = 1`, `c₂ = s⁶`, and `L = 2c/s³`.
With `c₁ = 2 c₂' - 2 c₂ L = 12 s⁵ c - 4 s³ c` and
`s⁴ c₀ = s⁴(c₂'' - 2 c₂' L + (3/4) c₂ L² - (3/2) c₂ L')`, we check
`A(s) = 10 s⁶ - 40 s⁸ - 28 s¹⁰ + 72 s¹²` identically. -/
theorem example3_trig_A (s c : ℝ) (hsc : c ^ 2 + s ^ 2 = 1) :
    let c2 := s ^ 6
    let c2' := 6 * s ^ 5 * c
    let c2'' := 30 * s ^ 4 * c ^ 2 - 6 * s ^ 6
    let c1 := 12 * s ^ 5 * c - 4 * s ^ 3 * c
    -- (c₂ c₁)' = (12 s¹¹ c - 4 s⁹ c)'
    let dc2c1 := 132 * s ^ 10 * c ^ 2 - 12 * s ^ 12 - 36 * s ^ 8 * c ^ 2 + 4 * s ^ 10
    -- c₀ = c₂'' - 2 c₂' L + (3/4) c₂ L² - (3/2) c₂ L'
    -- where L = 2c/s³, L' = -2/s² - 6c²/s⁴
    -- so c₀ = c₂'' - 24 s² c² + 3 c² + 3 s⁴ + 9 s² c²
    let c0 := c2'' - 24 * s ^ 2 * c ^ 2 + 3 * c ^ 2 + 3 * s ^ 4 + 9 * s ^ 2 * c ^ 2
    c1 ^ 2 - dc2c1 - 2 * c2 * c0 =
      10 * s ^ 6 - 40 * s ^ 8 - 28 * s ^ 10 + 72 * s ^ 12 := by
  dsimp only
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  calc
    (12 * s ^ 5 * c - 4 * s ^ 3 * c) ^ 2 -
        (132 * s ^ 10 * c ^ 2 - 12 * s ^ 12 - 36 * s ^ 8 * c ^ 2 + 4 * s ^ 10) -
        2 * s ^ 6 *
          (30 * s ^ 4 * c ^ 2 - 6 * s ^ 6 - 24 * s ^ 2 * c ^ 2 + 3 * c ^ 2 + 3 * s ^ 4 +
            9 * s ^ 2 * c ^ 2)
      = (144 * s ^ 10 - 96 * s ^ 8 + 16 * s ^ 6) * c ^ 2 -
          (132 * s ^ 10 * c ^ 2 - 12 * s ^ 12 - 36 * s ^ 8 * c ^ 2 + 4 * s ^ 10) -
          2 * s ^ 6 *
            (30 * s ^ 4 * c ^ 2 - 6 * s ^ 6 - 15 * s ^ 2 * c ^ 2 + 3 * c ^ 2 + 3 * s ^ 4) := by
          ring
    _ = 10 * s ^ 6 - 40 * s ^ 8 - 28 * s ^ 10 + 72 * s ^ 12 := by
          rw [hc2]
          ring

/-- Exact trigonometric-polynomial identity for `B(s) = c₀² - (c₁ c₀ - (c₂ c₀)')'` in
Example 3, certifying that `c₀ = 3 - 18 s² + 48 s⁴ - 36 s⁶` and that `B(s)` is an
integer polynomial in `s²` with `B(0) = 9`. -/
theorem example3_trig_B (s c : ℝ) (hsc : c ^ 2 + s ^ 2 = 1) :
    let c2'' := 30 * s ^ 4 * c ^ 2 - 6 * s ^ 6
    let c0_raw := c2'' - 24 * s ^ 2 * c ^ 2 + 3 * c ^ 2 + 3 * s ^ 4 + 9 * s ^ 2 * c ^ 2
    let c0 := 3 - 18 * s ^ 2 + 48 * s ^ 4 - 36 * s ^ 6
    let c1 := (12 * s ^ 5 - 4 * s ^ 3) * c
    -- c₂ c₀ = 3 s⁶ - 18 s⁸ + 48 s¹⁰ - 36 s¹²
    -- (c₂ c₀)' = (18 s⁵ - 144 s⁷ + 480 s⁹ - 432 s¹¹) c
    let dc2c0 := (18 * s ^ 5 - 144 * s ^ 7 + 480 * s ^ 9 - 432 * s ^ 11) * c
    let c3_poly := -12 * s ^ 3 + 90 * s ^ 5 - 264 * s ^ 7 + 240 * s ^ 9
    c0_raw = c0 ∧
    -- Verify c₃ = c₁ c₀ - (c₂ c₀)' = c3_poly * c
    c1 * c0 - dc2c0 = c3_poly * c ∧
    -- Verify B = c₀² - (c3_poly * c)'
    c0 ^ 2 - ((-36 * s ^ 2 + 450 * s ^ 4 - 1848 * s ^ 6 + 2160 * s ^ 8) * c ^ 2 -
        c3_poly * s) =
      9 - 72 * s ^ 2 + 114 * s ^ 4 + 444 * s ^ 6 - 672 * s ^ 8 -
        1056 * s ^ 10 + 1296 * s ^ 12 := by
  dsimp only
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hc2]; ring
  · ring
  · rw [hc2]; ring

/-- Hermite-cubic abnormal segment in flat Cartan `(2, 3, 5)` (`dY = P dx`, `dP = Q dx`,
`dZ = Q² dx`), advancing `(x₀, Y₀, P₀, Z₀)` over step `dx ≠ 0` to `(x₀ + dx, Y₁, P₁, Z_new)`. -/
noncomputable def flat235CubicZ (Y₀ P₀ dx Y₁ P₁ : ℝ) : ℝ :=
  let a₂ := (3 * (Y₁ - Y₀) - dx * (2 * P₀ + P₁)) / dx ^ 2
  let a₃ := (2 * (Y₀ - Y₁) + dx * (P₀ + P₁)) / dx ^ 3
  4 * a₂ ^ 2 * dx + 12 * a₂ * a₃ * dx ^ 2 + 12 * a₃ ^ 2 * dx ^ 3

/-- Exact `+24 u²` central `Z`-loop in flat `(2, 3, 5)` around an arbitrary
starting point `(Y₀, P₀)` via three Hermite-cubic abnormal legs (`dx = 1, 1, -2`). -/
theorem flat235_z_loop_pos (Y₀ P₀ u : ℝ) :
    flat235CubicZ Y₀ P₀ 1 (Y₀ + P₀ + u) P₀ +
    flat235CubicZ (Y₀ + P₀ + u) P₀ 1 (Y₀ + 2 * P₀) P₀ +
    flat235CubicZ (Y₀ + 2 * P₀) P₀ (-2) Y₀ P₀ = 24 * u ^ 2 := by
  dsimp only [flat235CubicZ]
  ring

/-- Exact `-24 u²` central `Z`-loop in flat `(2, 3, 5)` via the reversed three-leg
Hermite-cubic abnormal loop (`dx = 2, -1, -1`). -/
theorem flat235_z_loop_neg (Y₀ P₀ u : ℝ) :
    flat235CubicZ Y₀ P₀ 2 (Y₀ + 2 * P₀) P₀ +
    flat235CubicZ (Y₀ + 2 * P₀) P₀ (-1) (Y₀ + P₀ + u) P₀ +
    flat235CubicZ (Y₀ + P₀ + u) P₀ (-1) Y₀ P₀ = -24 * u ^ 2 := by
  dsimp only [flat235CubicZ]
  ring

end Example3

end RankTwoRigidity
