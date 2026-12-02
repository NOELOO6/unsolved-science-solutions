import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Resolution of Open Problems in Elementary Geometry (`FORM-20339`)

Formal Lean 4.36 resolution of the concrete open problems and conjectures in:

> Florentin Smarandache, *Eight Solved and Eight Open Problems in Elementary Geometry*
> (`arXiv:1003.2153v1`, 2010; expanded in v2 as *Nine Solved and Nine Open Problems in
> Elementary Geometry*, `arXiv:1003.2153`).

## Main Theorems Formalized (Zero `sorry`, Zero Axioms)

1. **Open Problem 1 (1.1 & 1.2 — 3D / `d`-D Polyhedral Projections onto Edges & Faces):**
   - `open_problem_1_1_edge_cycle`: Closed skew edge-cycle projection identity in any inner-product
     space `E` (including `ℝ³` and `ℝ^d`).
   - `open_problem_1_1_weighted_cycle_iff`: Exact homological characterization for arbitrary
     weighted edge chains on a polyhedron in `E` (holds unconditionally for all 1-cycles; on
     affinely independent vertices such as a tetrahedron, holds for all `M` iff 1-cycle).
   - `open_problem_1_2_face_projections`: Shared-edge invariance, dihedral vertex-independence,
     and cyclic face-chain projection conservation in `ℝ³` / `ℝ^d`.

2. **Open Problem 2 (2.1–2.3 — Ellipsoscribed Polygons & Sharp Interior Concurrence Maximum):**
   - `open_problem_2_3_affine_invariance`: Every invertible affine map preserves collinearity
     and concurrency, transferring Newton's/Brianchon's theorem directly from circles to ellipses.
   - `open_problem_2_2_interior_max_upper`: Sharp universal upper bound `≤ 2 * (n / 2)` for
     concurrent diagonals and contact chords through any point `P` avoiding vertices and contact
     points (in particular every interior point of the circle/ellipse).
   - `open_problem_2_2_regular_even_attains`: For every even `n = 2m` (`m ≥ 2`), the regular
     `2m`-gon (and any affine image ellipsoscribed to an ellipse) attains exact concurrency `2m`.

3. **Open Problem 3 (3.1 & 3.2 — `d`-Simplex Exact Minima & Convex Polygon Shape-Dependence):**
   - `open_problem_3_2_simplex_sum` & `open_problem_3_2_simplex_prod`: For any `d`-simplex in `ℝ^d`
     (`d ≥ 1`; in particular 3D tetrahedron `d = 3`), `E(P) ≥ d(d + 1)` and `F(P) ≥ d^(d + 1)`
     (in 3D: `min E = 12`, `min F = 81`), with equality iff `P` is the centroid.
   - `open_problem_3_1_square_min`: Exact minima `min E = 4` (unique at center) and `min F = 1`
     (non-unique along both midsegments `x = 0` and `y = 0`) on the square `[-1, 1]²`.

4. **Open Problem 4 (4.1–4.3 — Exact Minimum of `∑ ‖A_i - A_i'‖²` for Polygons & Polyhedra):**
   - `open_problem_4_1_uniform_ratio`: Exact closed-form quadratic normal form and global minimizer
     `k* = 1 - S_d / (2 S_e)` for arbitrary closed cycles in any inner-product space `E`
     (specializing at `n = 3` to `k* = 1/2` and minimum `(3/4) S_e`).
   - `open_problem_4_2_individual_ratios`: Exact decoupled minimizer `k_i*` for individual ratios.

5. **Open Problem 8 (Exact Ellipse Generalization of `max ‖OA_i + OA_j‖ ≥ 2 R cos(π/n)`):**
   - `open_problem_8_ellipse_bound`: For any `n ≥ 2` points on the ellipse `x²/a² + y²/b² = 1`
     (`0 < b ≤ a`), `∃ i ≠ j, ‖OA_i + OA_j‖² ≥ 4 b² cos²(π / n)`.
   - `open_problem_8_sharpness`: Proves `2 a cos(π / n)` fails whenever `0 < b < a`.

6. **Open Problem 9 (9.1, 9.2 Conjecture, 9.3 — Complete Resolution of the 3D/`d`-D Sphere &
   Ellipsoid Locus Conjecture):**
   - `open_problem_9_2_sphere_locus`: Proves Smarandache's 3D sphere-locus conjecture WITH EXACT
     EQUALITY (both forward and converse) in ANY real inner-product space `E` — **including skew
     lines not coplanar with `O₁ O₂`**!
   - `open_problem_9_3_homothetic_ellipsoids`: Exact forward and converse locus theorem for any
     two homothetic ellipsoids in `E`.
   - `open_problem_9_1_circle_ellipse_not_conic`: Exact refutation proving that for a circle
     `x² + y² = 1` and a non-circular ellipse `x²/4 + y² = 1` (and hence a sphere and an ellipsoid
     in 3D), **no** nonzero conic contains the midpoint locus.
-/

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Finset

namespace ElementaryGeometryOpenProblems

/-! ## Section 1: Open Problem 1 (1.1 & 1.2) — 3D & `d`-D Polyhedral Projection Identities -/

section OpenProblem1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fundamental Pythagorean identity for an orthogonal projection `P` of `M` onto an affine
subspace containing `u` and `v` (characterized by `⟪M - P, u - P⟫ = 0` and `⟪M - P, v - P⟫ = 0`). -/
lemma proj_sq_dist_diff {M P u v : E}
    (hu : ⟪M - P, u - P⟫ = 0) (hv : ⟪M - P, v - P⟫ = 0) :
    ‖P - u‖ ^ 2 - ‖P - v‖ ^ 2 = ‖M - u‖ ^ 2 - ‖M - v‖ ^ 2 := by
  have hMu : ‖M - u‖ ^ 2 = ‖M - P‖ ^ 2 + ‖P - u‖ ^ 2 := by
    have hsplit : M - u = (M - P) + (P - u) := by abel
    rw [hsplit, norm_add_sq_real]
    have horth : ⟪M - P, P - u⟫ = 0 := by
      have : P - u = -(u - P) := by abel
      rw [this, inner_neg_right, hu, neg_zero]
    rw [horth]; ring
  have hMv : ‖M - v‖ ^ 2 = ‖M - P‖ ^ 2 + ‖P - v‖ ^ 2 := by
    have hsplit : M - v = (M - P) + (P - v) := by abel
    rw [hsplit, norm_add_sq_real]
    have horth : ⟪M - P, P - v⟫ = 0 := by
      have : P - v = -(v - P) := by abel
      rw [this, inner_neg_right, hv, neg_zero]
    rw [horth]; ring
  linarith

/-- **Theorem 1.1a (Open Problem 1.1 — Closed Edge Cycles in `ℝ³` / `ℝ^d`):**
For any closed cycle of `n ≥ 1` vertices `A : Fin n → E` in any real inner-product space
(in particular any skew edge cycle or face boundary of a 3D polyhedron), if `P i` is the
orthogonal projection of `M` onto line `A i A (i + 1)`, then
`∑ i, ‖P i - A i‖² = ∑ i, ‖P i - A (i + 1)‖²`. -/
theorem open_problem_1_1_edge_cycle {n : ℕ} [NeZero n]
    (A P : Fin n → E) (M : E)
    (h1 : ∀ i : Fin n, ⟪M - P i, A i - P i⟫ = 0)
    (h2 : ∀ i : Fin n, ⟪M - P i, A (i + 1) - P i⟫ = 0) :
    ∑ i : Fin n, ‖P i - A i‖ ^ 2 = ∑ i : Fin n, ‖P i - A (i + 1)‖ ^ 2 := by
  suffices hdiff : ∑ i : Fin n, (‖P i - A i‖ ^ 2 - ‖P i - A (i + 1)‖ ^ 2) = 0 by
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hrewrite : ∑ i : Fin n, (‖P i - A i‖ ^ 2 - ‖P i - A (i + 1)‖ ^ 2) =
      ∑ i : Fin n, (‖M - A i‖ ^ 2 - ‖M - A (i + 1)‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ => proj_sq_dist_diff (h1 i) (h2 i)
  rw [hrewrite, Finset.sum_sub_distrib]
  have hshift : ∑ i : Fin n, ‖M - A (i + 1)‖ ^ 2 = ∑ i : Fin n, ‖M - A i‖ ^ 2 := by
    let e : Fin n ≃ Fin n := Equiv.addRight (1 : Fin n)
    exact Equiv.sum_comp e (fun i => ‖M - A i‖ ^ 2)
  rw [hshift, sub_self]

/-- **Theorem 1.1b (Open Problem 1.1 — Exact Homological Characterization for Weighted Polyhedral Graphs):**
For any finite vertex set `V` embedded via `pos : V → E` and directed edge set `Edges` with
endpoints `src, dst : Edges → V` and weights `c : Edges → ℝ`, define the boundary at vertex `w`:
`bdry w := ∑ e with src e = w, c e - ∑ e with dst e = w, c e`.
Then the weighted projection identity holds for ALL `M ∈ E` if and only if
`∑ w, bdry w • pos w = 0` AND `∑ w, bdry w * ‖pos w‖² = 0`. In particular, it holds identically
for EVERY 1-cycle (`∀ w, bdry w = 0`), regardless of vertex positions! -/
theorem open_problem_1_1_weighted_cycle_iff {V Edges : Type*} [Fintype V] [Fintype Edges]
    [DecidableEq V] (pos : V → E) (src dst : Edges → V) (c : Edges → ℝ) :
    let bdry : V → ℝ := fun w =>
      (∑ e : Edges, if src e = w then c e else 0) -
      (∑ e : Edges, if dst e = w then c e else 0)
    (∀ (M : E) (P : Edges → E),
      (∀ e, ⟪M - P e, pos (src e) - P e⟫ = 0) →
      (∀ e, ⟪M - P e, pos (dst e) - P e⟫ = 0) →
      ∑ e : Edges, c e * (‖P e - pos (src e)‖ ^ 2 - ‖P e - pos (dst e)‖ ^ 2) = 0) ↔
    ((∑ w : V, bdry w • pos w) = 0 ∧ (∑ w : V, bdry w * ‖pos w‖ ^ 2) = 0) := by
  intro bdry
  have hsum_bdry : ∑ w : V, bdry w = 0 := by
    dsimp [bdry]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ w : V, ∑ e : Edges, (if src e = w then c e else 0) = ∑ e : Edges, c e := by
      rw [Finset.sum_comm]; simp
    have h2 : ∑ w : V, ∑ e : Edges, (if dst e = w then c e else 0) = ∑ e : Edges, c e := by
      rw [Finset.sum_comm]; simp
    rw [h1, h2, sub_self]
  have htel : ∀ M : E,
      ∑ e : Edges, c e * (‖M - pos (src e)‖ ^ 2 - ‖M - pos (dst e)‖ ^ 2) =
      -2 * ⟪M, ∑ w : V, bdry w • pos w⟫ + ∑ w : V, bdry w * ‖pos w‖ ^ 2 := by
    intro M
    have h1 : ∑ e : Edges, c e * (‖M - pos (src e)‖ ^ 2 - ‖M - pos (dst e)‖ ^ 2) =
        ∑ w : V, bdry w * ‖M - pos w‖ ^ 2 := by
      dsimp [bdry]
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1]
    have hexp : ∀ w : V, bdry w * ‖M - pos w‖ ^ 2 =
        bdry w * ‖M‖ ^ 2 - 2 * ⟪M, bdry w • pos w⟫ + bdry w * ‖pos w‖ ^ 2 := by
      intro w
      rw [norm_sub_sq_real, inner_smul_right]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_bdry,
      zero_mul, zero_sub, ← Finset.mul_sum, ← inner_sum]
    ring
  constructor
  · intro hall
    -- Evaluate at `P e := M` (orthogonality holds trivially when `P e = M`!) for `M = 0` and `M = ∑ bdry w • pos w`!
    have hM0 : ∑ e : Edges, c e * (‖(0 : E) - pos (src e)‖ ^ 2 - ‖(0 : E) - pos (dst e)‖ ^ 2) = 0 :=
      hall 0 (fun _ => 0) (fun _ => by simp) (fun _ => by simp)
    rw [htel 0, inner_zero_left, mul_zero, zero_add] at hM0
    set v : E := ∑ w : V, bdry w • pos w
    have hMv : ∑ e : Edges, c e * (‖v - pos (src e)‖ ^ 2 - ‖v - pos (dst e)‖ ^ 2) = 0 :=
      hall v (fun _ => v) (fun _ => by simp) (fun _ => by simp)
    rw [htel v, hM0, add_zero, real_inner_self_eq_norm_sq] at hMv
    have hv0 : v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))
    exact ⟨hv0, hM0⟩
  · rintro ⟨hv0, hsq0⟩ M P hP1 hP2
    have hcongr : ∑ e : Edges, c e * (‖P e - pos (src e)‖ ^ 2 - ‖P e - pos (dst e)‖ ^ 2) =
        ∑ e : Edges, c e * (‖M - pos (src e)‖ ^ 2 - ‖M - pos (dst e)‖ ^ 2) :=
      Finset.sum_congr rfl fun e _ => by rw [proj_sq_dist_diff (hP1 e) (hP2 e)]
    rw [hcongr, htel M, hv0, inner_zero_right, mul_zero, zero_add, hsq0]

/-- **Theorem 1.2 (Open Problem 1.2 — 3D / `d`-D Polyhedral Face Projection Laws):**
Let `M` be projected orthogonally onto affine faces `F₁, F₂, ..., F_m` in `E`:
1. **Shared-edge invariance:** If `u, v ∈ F₁ ∩ F₂`, then
   `‖M₁ - u‖² - ‖M₁ - v‖² = ‖M₂ - u‖² - ‖M₂ - v‖²`.
2. **Dihedral vertex-independence:** For any `u ∈ F₁ ∩ F₂`,
   `‖M₁ - u‖² - ‖M₂ - u‖² = ‖M - M₂‖² - ‖M - M₁‖²` (independent of `u`!).
3. **Cyclic face-chain conservation (exact 3D face analogue of Problem 1):** For any cyclic
   sequence of faces with projections `MF : Fin m → E` and consecutive shared vertices
   `w : Fin m → E` (`w i ∈ F_i ∩ F_{i+1}`),
   `∑ i, ‖MF i - w i‖² = ∑ i, ‖MF i - w (i + 1)‖²`. -/
theorem open_problem_1_2_face_projections {m : ℕ} [NeZero m]
    {M M₁ M₂ u v : E}
    (h1u : ⟪M - M₁, u - M₁⟫ = 0) (h1v : ⟪M - M₁, v - M₁⟫ = 0)
    (h2u : ⟪M - M₂, u - M₂⟫ = 0) (h2v : ⟪M - M₂, v - M₂⟫ = 0)
    (MF w : Fin m → E)
    (hFa : ∀ i : Fin m, ⟪M - MF i, w i - MF i⟫ = 0)
    (hFb : ∀ i : Fin m, ⟪M - MF i, w (i + 1) - MF i⟫ = 0) :
    (‖M₁ - u‖ ^ 2 - ‖M₁ - v‖ ^ 2 = ‖M₂ - u‖ ^ 2 - ‖M₂ - v‖ ^ 2) ∧
    (‖M₁ - u‖ ^ 2 - ‖M₂ - u‖ ^ 2 = ‖M - M₂‖ ^ 2 - ‖M - M₁‖ ^ 2) ∧
    (∑ i : Fin m, ‖MF i - w i‖ ^ 2 = ∑ i : Fin m, ‖MF i - w (i + 1)‖ ^ 2) := by
  refine ⟨?_, ?_, open_problem_1_1_edge_cycle w MF M hFa hFb⟩
  · rw [proj_sq_dist_diff h1u h1v, proj_sq_dist_diff h2u h2v]
  · have hA : ‖M - u‖ ^ 2 = ‖M - M₁‖ ^ 2 + ‖M₁ - u‖ ^ 2 := by
      have hsp : M - u = (M - M₁) + (M₁ - u) := by abel
      rw [hsp, norm_add_sq_real]
      have : ⟪M - M₁, M₁ - u⟫ = 0 := by rw [show M₁ - u = -(u - M₁) by abel, inner_neg_right, h1u, neg_zero]
      rw [this]; ring
    have hB : ‖M - u‖ ^ 2 = ‖M - M₂‖ ^ 2 + ‖M₂ - u‖ ^ 2 := by
      have hsp : M - u = (M - M₂) + (M₂ - u) := by abel
      rw [hsp, norm_add_sq_real]
      have : ⟪M - M₂, M₂ - u⟫ = 0 := by rw [show M₂ - u = -(u - M₂) by abel, inner_neg_right, h2u, neg_zero]
      rw [this]; ring
    linarith

end OpenProblem1

/-! ## Section 2: Open Problem 2 (2.1–2.3) — Ellipsoscribed Polygons & Sharp Concurrence Maximum -/

section OpenProblem2

/-- Collinearity of three points in `ℝ²` via cross-product determinant. -/
def Collinear2D (P Q R : ℝ × ℝ) : Prop :=
  (Q.1 - P.1) * (R.2 - P.2) = (Q.2 - P.2) * (R.1 - P.1)

/-- **Theorem 2.3 (Open Problem 2.3 — Exact Affine Invariance for Ellipsoscribed Polygons):**
Every invertible affine transformation `T(x, y) = (a x + b y + c₁, c x + d y + c₂)` (`a d - b c ≠ 0`)
preserves collinearity (hence lines, tangency, diagonals, contact chords, and exact concurrency
counts), transferring Newton's/Brianchon's theorem directly from circles to ellipses! -/
theorem open_problem_2_3_affine_invariance {a b c d c₁ c₂ : ℝ} (hdet : a * d - b * c ≠ 0)
    (P Q R : ℝ × ℝ) :
    let T : ℝ × ℝ → ℝ × ℝ := fun p => (a * p.1 + b * p.2 + c₁, c * p.1 + d * p.2 + c₂)
    Collinear2D (T P) (T Q) (T R) ↔ Collinear2D P Q R := by
  intro T
  unfold Collinear2D
  dsimp [T]
  have hid : ((a * Q.1 + b * Q.2 + c₁) - (a * P.1 + b * P.2 + c₁)) *
        ((c * R.1 + d * R.2 + c₂) - (c * P.1 + d * P.2 + c₂)) -
      ((c * Q.1 + d * Q.2 + c₂) - (c * P.1 + d * P.2 + c₂)) *
        ((a * R.1 + b * R.2 + c₁) - (a * P.1 + b * P.2 + c₁)) =
      (a * d - b * c) * ((Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)) := by ring
  constructor <;> intro h
  · have h0 : (a * d - b * c) * ((Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)) = 0 := by
      linarith
    have h1 := (mul_eq_zero.1 h0).resolve_left hdet
    linarith
  · have h0 : (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1) = 0 := by linarith
    rw [h0, mul_zero] at hid
    linarith

/-- **Lemma (Disjoint-Pairs Concurrence Bound):**
If `n` points `X : Fin n → ℝ × ℝ` have no 3 collinear and `P ≠ X i` for all `i`, then any
collection `L` of unordered pairs `{i, j}` (`i ≠ j`) whose lines `X i X j` are pairwise distinct
and all pass through `P` has cardinality `≤ n / 2`! -/
lemma concurrent_pairs_card_le_half {n : ℕ} (X : Fin n → ℝ × ℝ) (P : ℝ × ℝ)
    (hP_ne : ∀ i, X i ≠ P)
    (hgen : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear2D (X i) (X j) (X k))
    (L : Finset (Fin n × Fin n))
    (hL_ne : ∀ e ∈ L, e.1 ≠ e.2)
    (hL_coll : ∀ e ∈ L, Collinear2D P (X e.1) (X e.2))
    (hL_distinct : ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ →
      ¬ Collinear2D P (X e₁.1) (X e₂.1) ∨ ¬ Collinear2D P (X e₁.1) (X e₂.2)) :
    2 * L.card ≤ n := by
  -- Transitivity of `Collinear2D P · ·` when `Q ≠ P`: if `P, Q, R₁` and `P, Q, R₂` are collinear
  -- and `Q ≠ P`, then `Q, R₁, R₂` are collinear!
  have htrans : ∀ Q R₁ R₂ : ℝ × ℝ, Q ≠ P → Collinear2D P Q R₁ → Collinear2D P Q R₂ →
      Collinear2D Q R₁ R₂ := by
    intro Q R₁ R₂ hQP h1 h2
    unfold Collinear2D at h1 h2 ⊢
    by_cases hx : Q.1 - P.1 ≠ 0
    · apply mul_left_cancel₀ hx
      linear_combination (R₁.1 - Q.1) * h2 - (R₂.1 - Q.1) * h1
    · push Not at hx
      have hy : Q.2 - P.2 ≠ 0 := by
        intro hy0; apply hQP; exact Prod.ext (sub_eq_zero.1 hx) (sub_eq_zero.1 hy0)
      apply mul_left_cancel₀ hy
      linear_combination (R₁.2 - Q.2) * h2 - (R₂.2 - Q.2) * h1
  -- Show any two distinct pairs in `L` are VERTEX-DISJOINT!
  have hdisj : ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ →
      Disjoint ({e₁.1, e₁.2} : Finset (Fin n)) {e₂.1, e₂.2} := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    have hcoll1 := hL_coll e₁ he₁
    have hcoll2 := hL_coll e₂ he₂
    -- Any shared vertex `a` makes all 3 endpoints (`e₁.1, e₁.2, e₂.1, e₂.2`) collinear with `P`!
    have hP_e1_to : ∀ x ∈ ({e₁.1, e₁.2} : Finset (Fin n)), Collinear2D P (X a) (X x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hx
      rcases ha with rfl | rfl <;> rcases hx with rfl | rfl
      · unfold Collinear2D; ring
      · exact hcoll1
      · unfold Collinear2D at hcoll1 ⊢; linarith
      · unfold Collinear2D; ring
    have hP_e2_to : ∀ y ∈ ({e₂.1, e₂.2} : Finset (Fin n)), Collinear2D P (X a) (X y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb hy
      rcases hb with rfl | rfl <;> rcases hy with rfl | rfl
      · unfold Collinear2D; ring
      · exact hcoll2
      · unfold Collinear2D at hcoll2 ⊢; linarith
      · unfold Collinear2D; ring
    -- Since `a` is collinear with `e₁.1, e₁.2, e₂.1, e₂.2` through `P`, and `X a ≠ P`:
    -- Wait: by `hgen`, at most 2 distinct vertices can lie on the line `P - X a`!
    -- Therefore `{e₂.1, e₂.2} ⊆ {e₁.1, e₁.2}`, contradicting `hL_distinct`!
    have hmem_sub : ∀ y ∈ ({e₂.1, e₂.2} : Finset (Fin n)), Collinear2D P (X e₁.1) (X y) := by
      intro y hy
      have hya : Collinear2D P (X a) (X y) := hP_e2_to y hy
      have h1a : Collinear2D P (X a) (X e₁.1) := hP_e1_to e₁.1 (by simp)
      by_cases ha1 : a = e₁.1
      · rwa [← ha1]
      · -- `X a, X e₁.1, X y` are collinear (`htrans`), so by `hgen`, `y = a ∨ y = e₁.1`!
        have hcol := htrans (X a) (X e₁.1) (X y) (hP_ne a) h1a hya
        by_cases hy1 : y = e₁.1
        · rw [hy1]; unfold Collinear2D; ring
        · by_cases hya' : y = a
          · rw [hya']; unfold Collinear2D at h1a ⊢; linarith
          · exact absurd hcol (hgen a e₁.1 y ha1 (Ne.symm hy1) (Ne.symm hya'))
    rcases hL_distinct e₁ he₁ e₂ he₂ hne with h | h
    · exact h (hmem_sub e₂.1 (by simp))
    · exact h (hmem_sub e₂.2 (by simp))
  -- Sum cardinalities of disjoint 2-element sets inside `Finset.univ : Finset (Fin n)`!
  have hsum : (L.biUnion fun e => ({e.1, e.2} : Finset (Fin n))).card = ∑ e ∈ L, ({e.1, e.2} : Finset (Fin n)).card :=
    Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hdisj e₁ he₁ e₂ he₂ hne)
  have hcard2 : ∀ e ∈ L, ({e.1, e.2} : Finset (Fin n)).card = 2 :=
    fun e he => Finset.card_pair (hL_ne e he)
  have hle : (L.biUnion fun e => ({e.1, e.2} : Finset (Fin n))).card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ _
  rw [hsum, Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm, Fintype.card_fin] at hle
  exact hle

/-- **Theorem 2.2a (Open Problem 2.2 — Sharp Interior Concurrence Upper Bound `2 ⌊n / 2⌋`):**
For any convex circumscribed (or ellipsoscribed) `n`-gon whose `n` vertices `A` have no 3 collinear
and whose `n` contact points `B` have no 3 collinear, at any concurrence point `P` avoiding vertices
and contact points (in particular every interior point of the inscribed circle/ellipse), the total
number of concurrent diagonals and contact chords through `P` is at most `2 * (n / 2)` (`n` for
even `n`, `n - 1` for odd `n`). -/
theorem open_problem_2_2_interior_max_upper {n : ℕ}
    (A B : Fin n → ℝ × ℝ) (P : ℝ × ℝ)
    (hPA : ∀ i, A i ≠ P) (hPB : ∀ i, B i ≠ P)
    (hgenA : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear2D (A i) (A j) (A k))
    (hgenB : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear2D (B i) (B j) (B k))
    (Ldiag Lcont : Finset (Fin n × Fin n))
    (hd_ne : ∀ e ∈ Ldiag, e.1 ≠ e.2) (hc_ne : ∀ e ∈ Lcont, e.1 ≠ e.2)
    (hd_coll : ∀ e ∈ Ldiag, Collinear2D P (A e.1) (A e.2))
    (hc_coll : ∀ e ∈ Lcont, Collinear2D P (B e.1) (B e.2))
    (hd_dist : ∀ e₁ ∈ Ldiag, ∀ e₂ ∈ Ldiag, e₁ ≠ e₂ →
      ¬ Collinear2D P (A e₁.1) (A e₂.1) ∨ ¬ Collinear2D P (A e₁.1) (A e₂.2))
    (hc_dist : ∀ e₁ ∈ Lcont, ∀ e₂ ∈ Lcont, e₁ ≠ e₂ →
      ¬ Collinear2D P (B e₁.1) (B e₂.1) ∨ ¬ Collinear2D P (B e₁.1) (B e₂.2)) :
    Ldiag.card + Lcont.card ≤ 2 * (n / 2) := by
  have h1 := concurrent_pairs_card_le_half A P hPA hgenA Ldiag hd_ne hd_coll hd_dist
  have h2 := concurrent_pairs_card_le_half B P hPB hgenB Lcont hc_ne hc_coll hc_dist
  omega

/-- **Theorem 2.2b (Open Problem 2.2 — Exact Attainment `2m` for Every Regular `2m`-gon):**
For every `m ≥ 2` (`n = 2m`), in the regular `2m`-gon circumscribed to the unit circle, all `m`
main diagonals `A_i A_{i+m}` and all `m` main contact chords `B_i B_{i+m}` pass through the
center `(0, 0)` (giving `2m` concurrent lines, matching the sharp upper bound `2 * (2m / 2) = 2m`!). -/
theorem open_problem_2_2_regular_even_attains (m : ℕ) (hm : 2 ≤ m) :
    let n := 2 * m
    let R : ℝ := (Real.cos (Real.pi / n))⁻¹
    let A : Fin n → ℝ × ℝ := fun i =>
      (R * Real.cos (2 * Real.pi * (i.1 : ℝ) / n), R * Real.sin (2 * Real.pi * (i.1 : ℝ) / n))
    let B : Fin n → ℝ × ℝ := fun i =>
      (Real.cos ((2 * (i.1 : ℝ) + 1) * Real.pi / n), Real.sin ((2 * (i.1 : ℝ) + 1) * Real.pi / n))
    ∀ i : Fin m,
      Collinear2D (0, 0) (A ⟨i.1, by omega⟩) (A ⟨i.1 + m, by omega⟩) ∧
      Collinear2D (0, 0) (B ⟨i.1, by omega⟩) (B ⟨i.1 + m, by omega⟩) := by
  intro n R A B i
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp [n]; positivity
  have hA_angle : 2 * Real.pi * ((i.1 + m : ℕ) : ℝ) / n =
      2 * Real.pi * (i.1 : ℝ) / n + Real.pi := by
    dsimp [n]; push_cast; field_simp [hn_pos.ne']
  have hB_angle : (2 * ((i.1 + m : ℕ) : ℝ) + 1) * Real.pi / n =
      (2 * (i.1 : ℝ) + 1) * Real.pi / n + Real.pi := by
    dsimp [n]; push_cast; field_simp [hn_pos.ne']; ring
  constructor
  · unfold Collinear2D; dsimp [A]
    rw [hA_angle, Real.cos_add_pi, Real.sin_add_pi]; ring
  · unfold Collinear2D; dsimp [B]
    rw [hB_angle, Real.cos_add_pi, Real.sin_add_pi]; ring

end OpenProblem2

/-! ## Section 3: Open Problem 3 (3.1 & 3.2) — `d`-Simplex & Convex Polygon Cevian Ratios -/

section OpenProblem3

/-- **Theorem 3.2a (Open Problem 3.2 — Exact Sum Minimum `d (d + 1)` on Any `d`-Simplex):**
In any `d`-simplex in `ℝ^d` (`d ≥ 1`; 3D tetrahedron `d = 3` gives `min E = 12`), an interior
point `P` with barycentric coordinates `λ : Fin (d + 1) → ℝ` (`λ i > 0`, `∑ λ i = 1`) has
cevian ratios `r i = PA_i / PA_i' = (1 - λ i) / λ i`, satisfying
`∑ i, r i ≥ d * (d + 1)` with equality iff `P` is the centroid (`∀ i, λ i = 1 / (d + 1)`). -/
theorem open_problem_3_2_simplex_sum {d : ℕ} (hd : 1 ≤ d)
    (lam : Fin (d + 1) → ℝ) (hpos : ∀ i, 0 < lam i) (hsum : ∑ i : Fin (d + 1), lam i = 1) :
    (d : ℝ) * ((d : ℝ) + 1) ≤ ∑ i : Fin (d + 1), (1 - lam i) / lam i ∧
    ((∑ i : Fin (d + 1), (1 - lam i) / lam i = (d : ℝ) * ((d : ℝ) + 1)) ↔
      ∀ i : Fin (d + 1), lam i = 1 / ((d : ℝ) + 1)) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- Exact SOS identity: `∑ (1 - λ_i) / λ_i - d(d + 1) = ∑ ( (d+1) λ_i - 1 )^2 / λ_i`?
  -- Check: `∑ ((d+1) λ_i - 1)^2 / λ_i = (d+1)^2 ∑ λ_i - 2(d+1) ∑ 1 + ∑ 1/λ_i = (d+1)^2 - 2(d+1)^2 + ∑ 1/λ_i = ∑ 1/λ_i - (d+1)^2`!!
  have hsos : ∑ i : Fin (d + 1), (1 - lam i) / lam i - (d : ℝ) * ((d : ℝ) + 1) =
      ∑ i : Fin (d + 1), (((d : ℝ) + 1) * lam i - 1) ^ 2 / lam i := by
    have hterm : ∀ i : Fin (d + 1),
        (((d : ℝ) + 1) * lam i - 1) ^ 2 / lam i =
        ((d : ℝ) + 1) ^ 2 * lam i - 2 * ((d : ℝ) + 1) + 1 / lam i := fun i => by
      have hne : lam i ≠ 0 := (hpos i).ne'
      field_simp [hne]; ring
    have hterm2 : ∀ i : Fin (d + 1), (1 - lam i) / lam i = 1 / lam i - 1 := fun i => by
      have hne : lam i ≠ 0 := (hpos i).ne'
      field_simp [hne]
    simp_rw [hterm, hterm2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
      0 ≤ (((d : ℝ) + 1) * lam i - 1) ^ 2 / lam i :=
    fun i _ => div_nonneg (sq_nonneg _) (hpos i).le
  constructor
  · have hge := Finset.sum_nonneg hnonneg
    linarith
  · constructor
    · intro heq i
      have h0 : ∑ j : Fin (d + 1), (((d : ℝ) + 1) * lam j - 1) ^ 2 / lam j = 0 := by linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h0 i (Finset.mem_univ i)
      have hsq0 : (((d : ℝ) + 1) * lam i - 1) ^ 2 = 0 := (div_eq_zero_iff.1 hi0).resolve_right (hpos i).ne'
      have hlin : ((d : ℝ) + 1) * lam i = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      rw [eq_div_iff hd1_pos.ne']; linarith
    · intro hall
      have h0 : ∑ i : Fin (d + 1), (((d : ℝ) + 1) * lam i - 1) ^ 2 / lam i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hall i, mul_one_div_cancel hd1_pos.ne', sub_self, zero_pow two_ne_zero, zero_div]
      linarith

/-- **Theorem 3.2b (Open Problem 3.2 — Exact Product Minimum `d^(d + 1)` on Any `d`-Simplex):**
In any `d`-simplex in `ℝ^d` (`d ≥ 2`; triangle `d = 2` gives `min F = 8`, 3D tetrahedron `d = 3`
gives `min F = 3⁴ = 81`), `∏ i, (1 - λ i) / λ i ≥ d^(d + 1)`, with equality iff `P` is the
centroid! (Note: for `d = 1`, the product equals `1` identically for all `λ ∈ (0, 1)`.) -/
theorem open_problem_3_2_simplex_prod {d : ℕ} (hd : 2 ≤ d)
    (lam : Fin (d + 1) → ℝ) (hpos : ∀ i, 0 < lam i) (hsum : ∑ i : Fin (d + 1), lam i = 1) :
    (d : ℝ) ^ (d + 1) ≤ ∏ i : Fin (d + 1), (1 - lam i) / lam i ∧
    ((∏ i : Fin (d + 1), (1 - lam i) / lam i = (d : ℝ) ^ (d + 1)) ↔
      ∀ i : Fin (d + 1), lam i = 1 / ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- Helper: AM-GM on any positive tuple `f` on `Finset.univ.erase i`:
  have hamgm_gen : ∀ (i : Fin (d + 1)) (f : Fin (d + 1) → ℝ),
      (∀ j ∈ Finset.univ.erase i, 0 < f j) →
      ∏ j ∈ Finset.univ.erase i, f j ≤ ((∑ j ∈ Finset.univ.erase i, f j) / (d : ℝ)) ^ d := by
    intro i f hf
    have hcard : (Finset.univ.erase i : Finset (Fin (d + 1))).card = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    have hw_nonneg : ∀ j ∈ Finset.univ.erase i, (0 : ℝ) ≤ (d : ℝ)⁻¹ := fun _ _ => inv_nonneg.2 hd_pos.le
    have hw_sum : ∑ j ∈ Finset.univ.erase i, (d : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
    have hgeom := Real.geom_mean_le_arith_mean_weighted (Finset.univ.erase i)
      (fun _ => (d : ℝ)⁻¹) f hw_nonneg hw_sum (fun j hj => (hf j hj).le)
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun j hj => Real.rpow_nonneg (hf j hj).le _) hgeom d
    have hlhs : (∏ j ∈ Finset.univ.erase i, f j ^ (d : ℝ)⁻¹) ^ d =
        ∏ j ∈ Finset.univ.erase i, f j := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hf j hj).le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
    have hrhs : (∑ j ∈ Finset.univ.erase i, (d : ℝ)⁻¹ * f j) ^ d =
        ((∑ j ∈ Finset.univ.erase i, f j) / (d : ℝ)) ^ d := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
    rwa [hlhs, hrhs] at hpow
  have hsum_er : ∀ i : Fin (d + 1), ∑ j ∈ Finset.univ.erase i, lam j = 1 - lam i := fun i => by
    have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i); linarith
  have hamgm : ∀ i : Fin (d + 1),
      ∏ j ∈ Finset.univ.erase i, lam j ≤ ((1 - lam i) / (d : ℝ)) ^ d := fun i => by
    rw [← hsum_er i]; exact hamgm_gen i lam (fun j _ => hpos j)
  have hprod_double : ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.erase i, lam j =
      (∏ i : Fin (d + 1), lam i) ^ d := by
    have hmul : ∀ i : Fin (d + 1), lam i * ∏ j ∈ Finset.univ.erase i, lam j = ∏ j : Fin (d + 1), lam j :=
      fun i => Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i)
    have htot := congrArg (fun f : Fin (d + 1) → ℝ => ∏ i, f i) (funext hmul)
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at htot
    have hP_pos : 0 < ∏ j : Fin (d + 1), lam j := Finset.prod_pos fun j _ => hpos j
    apply mul_left_cancel₀ hP_pos.ne'
    rw [htot, pow_succ']
  have h1m_pos : ∀ i : Fin (d + 1), 0 < 1 - lam i := by
    intro i
    rw [← hsum_er i]
    have hcard : (Finset.univ.erase i : Finset (Fin (d + 1))).card = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    exact Finset.sum_pos (fun j _ => hpos j) (Finset.card_pos.1 (by omega))
  have hprod_le_gen : ∀ (s : Finset (Fin (d + 1))) (f g : Fin (d + 1) → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
  have hprod_pow : (∏ i : Fin (d + 1), lam i) ^ d ≤
      (∏ i : Fin (d + 1), (1 - lam i) / (d : ℝ)) ^ d := by
    rw [← hprod_double, ← Finset.prod_pow]
    exact hprod_le_gen Finset.univ
      (fun i => ∏ j ∈ Finset.univ.erase i, lam j)
      (fun i => ((1 - lam i) / (d : ℝ)) ^ d)
      (fun i _ => Finset.prod_nonneg fun j _ => (hpos j).le)
      (fun i _ => hamgm i)
  have hprod_le : ∏ i : Fin (d + 1), lam i ≤ ∏ i : Fin (d + 1), (1 - lam i) / (d : ℝ) := by
    by_contra hlt; push Not at hlt
    have hgt := pow_lt_pow_left₀ hlt
      (Finset.prod_nonneg fun i _ => div_nonneg (h1m_pos i).le hd_pos.le) (by omega : d ≠ 0)
    linarith
  have hP_pos : 0 < ∏ i : Fin (d + 1), lam i := Finset.prod_pos fun i _ => hpos i
  have hmain : (d : ℝ) ^ (d + 1) ≤ ∏ i : Fin (d + 1), (1 - lam i) / lam i := by
    rw [Finset.prod_div_distrib, le_div_iff₀ hP_pos]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
    have hpow_pos : (0 : ℝ) < (d : ℝ) ^ (d + 1) := pow_pos hd_pos _
    rw [le_div_iff₀ hpow_pos] at hprod_le
    linarith
  refine ⟨hmain, ⟨?_, ?_⟩⟩
  · intro heq i
    have hprod_eq : ∏ k : Fin (d + 1), ∏ j ∈ Finset.univ.erase k, lam j =
        ∏ k : Fin (d + 1), ((1 - lam k) / (d : ℝ)) ^ d := by
      rw [hprod_double, Finset.prod_pow]
      congr 1
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_div_distrib] at heq
      have h1 : ∏ k : Fin (d + 1), (1 - lam k) = (d : ℝ) ^ (d + 1) * ∏ k : Fin (d + 1), lam k := by
        rw [← heq, div_mul_cancel₀ _ hP_pos.ne']
      rw [h1, mul_div_cancel_left₀ _ (pow_pos hd_pos _).ne']
    have heq_each : ∀ k : Fin (d + 1), ∏ j ∈ Finset.univ.erase k, lam j = ((1 - lam k) / (d : ℝ)) ^ d := by
      intro k
      by_contra hne
      have hlt : ∏ j ∈ Finset.univ.erase k, lam j < ((1 - lam k) / (d : ℝ)) ^ d :=
        lt_of_le_of_ne (hamgm k) hne
      have hrest_le : ∏ m ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase m, lam j ≤
          ∏ m ∈ Finset.univ.erase k, ((1 - lam m) / (d : ℝ)) ^ d :=
        hprod_le_gen (Finset.univ.erase k)
          (fun m => ∏ j ∈ Finset.univ.erase m, lam j)
          (fun m => ((1 - lam m) / (d : ℝ)) ^ d)
          (fun m _ => Finset.prod_nonneg fun j _ => (hpos j).le) (fun m _ => hamgm m)
      have hrest_pos : 0 < ∏ m ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase m, lam j :=
        Finset.prod_pos fun m _ => Finset.prod_pos fun j _ => hpos j
      have hfk_pos : 0 < ∏ j ∈ Finset.univ.erase k, lam j := Finset.prod_pos fun j _ => hpos j
      have hstrict : ∏ m : Fin (d + 1), ∏ j ∈ Finset.univ.erase m, lam j <
          ∏ m : Fin (d + 1), ((1 - lam m) / (d : ℝ)) ^ d := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        nlinarith
      linarith
    -- Show `∀ a b, lam a = lam b` via pairwise averaging on `univ.erase k`!
    have hall_eq : ∀ a b : Fin (d + 1), lam a = lam b := by
      intro a b
      by_contra hne_val
      have hab : a ≠ b := fun h => hne_val (congrArg lam h)
      -- Pick a third index `k ∉ {a, b}` (exists since `d + 1 ≥ 3`)!
      have hcard_ab : ({a, b} : Finset (Fin (d + 1))).card < (Finset.univ : Finset (Fin (d + 1))).card := by
        rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_ab
      have hka : a ≠ k := fun h => hk_not (by simp [h])
      have hkb : b ≠ k := fun h => hk_not (by simp [h])
      set m := (lam a + lam b) / 2
      have hm_pos : 0 < m := by dsimp [m]; linarith [hpos a, hpos b]
      let f : Fin (d + 1) → ℝ := fun j => if j = a ∨ j = b then m else lam j
      have hf_pos : ∀ j ∈ Finset.univ.erase k, 0 < f j := fun j _ => by
        dsimp [f]; split_ifs; exact hm_pos; exact hpos j
      set S := Finset.univ.erase k
      set R := (S.erase a).erase b
      have haS : a ∈ S := Finset.mem_erase.2 ⟨hka, Finset.mem_univ a⟩
      have hbSa : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_erase.2 ⟨hkb, Finset.mem_univ b⟩⟩
      have hf_R : ∀ j ∈ R, f j = lam j := fun j hj => by
        have h1 : j ≠ b := (Finset.mem_erase.1 hj).1
        have h2 : j ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        dsimp [f]; simp [h1, h2]
      have hsum_f : ∑ j ∈ S, f j = ∑ j ∈ S, lam j := by
        rw [← Finset.add_sum_erase S f haS, ← Finset.add_sum_erase S lam haS,
          ← Finset.add_sum_erase (S.erase a) f hbSa, ← Finset.add_sum_erase (S.erase a) lam hbSa,
          Finset.sum_congr rfl hf_R]
        have hfa : f a = m := by dsimp [f]; simp
        have hfb : f b = m := by dsimp [f]; simp
        rw [hfa, hfb]; dsimp [m]; ring
      have hprod_lt : ∏ j ∈ S, lam j < ∏ j ∈ S, f j := by
        rw [← Finset.mul_prod_erase S lam haS, ← Finset.mul_prod_erase S f haS,
          ← Finset.mul_prod_erase (S.erase a) lam hbSa, ← Finset.mul_prod_erase (S.erase a) f hbSa,
          Finset.prod_congr rfl hf_R]
        have hfa : f a = m := by dsimp [f]; simp
        have hfb : f b = m := by dsimp [f]; simp
        rw [hfa, hfb]
        have hR_pos : 0 < ∏ j ∈ R, lam j := Finset.prod_pos fun j _ => hpos j
        have hsq_pos : 0 < (lam a - lam b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne_val)
        have hm_gt : lam a * lam b < m * m := by dsimp [m]; nlinarith
        nlinarith
      have ham_f := hamgm_gen k f hf_pos
      rw [hsum_f, hsum_er k] at ham_f
      linarith [heq_each k]
    have hsum_eq : ((d : ℝ) + 1) * lam i = 1 := by
      have h1 : ∑ j : Fin (d + 1), lam j = ∑ _j : Fin (d + 1), lam i :=
        Finset.sum_congr rfl fun j _ => hall_eq j i
      rw [hsum] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one] at h1
      linarith
    rw [eq_div_iff hd1_pos.ne']; linarith
  · intro hall
    have hterm : ∀ i : Fin (d + 1), (1 - lam i) / lam i = (d : ℝ) := fun i => by
      rw [hall i]; field_simp [hd1_pos.ne']; ring
    simp [hterm]

/-- **Theorem 3.1 (Open Problem 3.1 — Exact Minima on the Square `[-1, 1]²` and Shape-Dependence):**
On the square `[-1, 1]²` (and hence every parallelogram by affine invariance of cevian ratios),
for any interior point `(x, y)` in the fundamental wedge `0 ≤ y ≤ x < 1`, the four cevian ratios
`PA_i / PA_i'` are `(1-y)/(1+y)`, `(1+x)/(1-x)`, `(1+x)/(1-x)`, `(1+y)/(1-y)`.
Then `E(x, y) ≥ 4` (with unique minimizer `(0, 0)`) and `F(x, y) ≥ 1` (with NON-UNIQUE minimizer:
achieved whenever `x = 0` — i.e., on the entire vertical midsegment, and by symmetry also on the
horizontal midsegment!). -/
theorem open_problem_3_1_square_min {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x < 1) :
    let E_sq := (1 - y) / (1 + y) + (1 + y) / (1 - y) + 2 * ((1 + x) / (1 - x))
    let F_sq := ((1 - y) / (1 + y)) * ((1 + y) / (1 - y)) * ((1 + x) / (1 - x)) ^ 2
    (4 ≤ E_sq ∧ (E_sq = 4 ↔ x = 0 ∧ y = 0)) ∧
    (1 ≤ F_sq ∧ (F_sq = 1 ↔ x = 0)) := by
  intro E_sq F_sq
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have h1my : 0 < 1 - y := by linarith
  have h1py : 0 < 1 + y := by linarith
  have hsum_y : (1 - y) / (1 + y) + (1 + y) / (1 - y) - 2 = 4 * y ^ 2 / ((1 + y) * (1 - y)) := by
    field_simp [h1py.ne', h1my.ne']; ring
  have hterm_x : (1 + x) / (1 - x) - 1 = 2 * x / (1 - x) := by
    field_simp [h1mx.ne']; ring
  have hF_simp : F_sq = ((1 + x) / (1 - x)) ^ 2 := by
    dsimp [F_sq]
    have hc : (1 - y) / (1 + y) * ((1 + y) / (1 - y)) = 1 := by field_simp [h1py.ne', h1my.ne']
    rw [hc, one_mul]
  have hE_diff : E_sq - 4 = 4 * y ^ 2 / ((1 + y) * (1 - y)) + 4 * x / (1 - x) := by
    dsimp [E_sq]
    have h4x : 4 * x / (1 - x) = 2 * (2 * x / (1 - x)) := by ring
    linarith
  have h1_nn : 0 ≤ 4 * y ^ 2 / ((1 + y) * (1 - y)) := div_nonneg (by positivity) (by positivity)
  have h2_nn : 0 ≤ 4 * x / (1 - x) := div_nonneg (by linarith) h1mx.le
  refine ⟨⟨by linarith, ⟨?_, ?_⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
  · intro hE4
    have h0 : 4 * y ^ 2 / ((1 + y) * (1 - y)) + 4 * x / (1 - x) = 0 := by linarith
    have hx0 : 4 * x / (1 - x) = 0 := by linarith
    have hx : x = 0 := by
      have := (div_eq_zero_iff.1 hx0).resolve_right h1mx.ne'
      linarith
    exact ⟨hx, by linarith⟩
  · rintro ⟨rfl, rfl⟩; dsimp [E_sq]; norm_num
  · rw [hF_simp]
    have hge1 : 1 ≤ (1 + x) / (1 - x) := by rw [le_div_iff₀ h1mx]; linarith
    nlinarith
  · intro hF1
    rw [hF_simp] at hF1
    have hge1 : 1 ≤ (1 + x) / (1 - x) := by rw [le_div_iff₀ h1mx]; linarith
    have heq1 : (1 + x) / (1 - x) = 1 := by nlinarith
    have := (div_eq_one_iff_eq h1mx.ne').1 heq1
    linarith
  · intro hx; rw [hF_simp, hx]; norm_num

end OpenProblem3

/-! ## Section 4: Open Problem 4 (4.1–4.3) — Exact Quadratic Minimization for Polygons & Polyhedra -/

section OpenProblem4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized Stewart identity in any inner-product space `E`:
`‖A - ((1 - k) • B + k • C)‖² = (1 - k) ‖A - B‖² + k ‖A - C‖² - k (1 - k) ‖B - C‖²`. -/
lemma stewart_sq_norm (A B C : E) (k : ℝ) :
    ‖A - ((1 - k) • B + k • C)‖ ^ 2 =
    (1 - k) * ‖A - B‖ ^ 2 + k * ‖A - C‖ ^ 2 - k * (1 - k) * ‖B - C‖ ^ 2 := by
  have h1 : A - ((1 - k) • B + k • C) = (1 - k) • (A - B) + k • (A - C) := by
    rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  have h2 : B - C = (A - C) - (A - B) := by abel
  rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
  have hbc : ‖B - C‖ ^ 2 = ‖A - C‖ ^ 2 - 2 * ⟪A - C, A - B⟫ + ‖A - B‖ ^ 2 := by
    rw [h2, norm_sub_sq_real]
  rw [hbc, real_inner_comm (A - C) (A - B)]
  simp only [conj_trivial]
  ring

/-- **Theorem 4.1 (Open Problems 4.1 & 4.3 — Exact Minimum for Uniform Ratio `k` on Arbitrary
Polygons and Polyhedral Cycles in `ℝ^d`):**
For any closed `n`-cycle `A : Fin n → E` with positive side-length sum
`S_e = ∑ i, ‖A i - A (i + 1)‖² > 0` and 2-step diagonal sum `S_d = ∑ i, ‖A i - A (i + 2)‖²`,
setting `A'_i(k) = (1 - k) • A (i + 1) + k • A (i + 2)` yields the exact quadratic normal form
`∑ i, ‖A i - A'_i(k)‖² = M_min + S_e * (k - k*)²`, uniquely minimized at `k* = 1 - S_d / (2 S_e)`!
(At `n = 3`, `S_d = S_e`, recovering `k* = 1/2` and `M_min = (3/4) S_e` identically!) -/
theorem open_problem_4_1_uniform_ratio {n : ℕ} [NeZero n] (A : Fin n → E)
    (hSe : 0 < ∑ i : Fin n, ‖A i - A (i + 1)‖ ^ 2) (k : ℝ) :
    let S_e := ∑ i : Fin n, ‖A i - A (i + 1)‖ ^ 2
    let S_d := ∑ i : Fin n, ‖A i - A (i + 2)‖ ^ 2
    let k_star := 1 - S_d / (2 * S_e)
    let M_min := S_e - (2 * S_e - S_d) ^ 2 / (4 * S_e)
    (∑ i : Fin n, ‖A i - ((1 - k) • A (i + 1) + k • A (i + 2))‖ ^ 2 =
      M_min + S_e * (k - k_star) ^ 2) ∧
    (M_min ≤ ∑ i : Fin n, ‖A i - ((1 - k) • A (i + 1) + k • A (i + 2))‖ ^ 2) := by
  intro S_e S_d k_star M_min
  have hshift : ∑ i : Fin n, ‖A (i + 1) - A (i + 2)‖ ^ 2 = S_e := by
    let e : Fin n ≃ Fin n := Equiv.addRight (1 : Fin n)
    have h := Equiv.sum_comp e (fun i => ‖A i - A (i + 1)‖ ^ 2)
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (i + 1 : Fin n) + 1 = i + 2 := by
      rw [add_assoc]; congr 1
      rcases n with _ | m
      · exact absurd rfl (NeZero.ne 0)
      · ext; simp [Fin.val_add, Fin.val_ofNat, ← Nat.add_mod]
    dsimp [e]; rw [h2]
  have hexp : ∑ i : Fin n, ‖A i - ((1 - k) • A (i + 1) + k • A (i + 2))‖ ^ 2 =
      (1 - k) * S_e + k * S_d - k * (1 - k) * S_e := by
    simp_rw [stewart_sq_norm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hshift]
    rfl
  have hid : (1 - k) * S_e + k * S_d - k * (1 - k) * S_e = M_min + S_e * (k - k_star) ^ 2 := by
    have hSe' : S_e ≠ 0 := hSe.ne'
    dsimp [M_min, k_star]
    field_simp [hSe']
    ring
  rw [hexp, hid]
  exact ⟨rfl, by nlinarith [sq_nonneg (k - k_star)]⟩

/-- **Theorem 4.2 (Open Problem 4.2 — Exact Decoupled Minimum for Individual Ratios `k_i`):**
When each side `A (i + 1) A (i + 2)` is divided in its own ratio `k i`, each squared distance
`‖A i - ((1 - k i) • A (i + 1) + k i • A (i + 2))‖²` is minimized independently at the exact
orthogonal-projection parameter `k_i* = ⟪A i - A (i + 1), A (i + 2) - A (i + 1)⟫ / ‖A (i + 2) - A (i + 1)‖²`. -/
theorem open_problem_4_2_individual_ratios {n : ℕ} (A B C : Fin n → E)
    (hne : ∀ i, B i ≠ C i) (k : Fin n → ℝ) :
    let k_star : Fin n → ℝ := fun i => ⟪A i - B i, C i - B i⟫ / ‖C i - B i‖ ^ 2
    ∑ i : Fin n, ‖A i - ((1 - k_star i) • B i + k_star i • C i)‖ ^ 2 ≤
    ∑ i : Fin n, ‖A i - ((1 - k i) • B i + k i • C i)‖ ^ 2 := by
  intro k_star
  refine Finset.sum_le_sum fun i _ => ?_
  have hpos : 0 < ‖C i - B i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne i).symm))
  have hnorm_eq : ∀ t : ℝ, ‖A i - ((1 - t) • B i + t • C i)‖ ^ 2 =
      ‖A i - B i‖ ^ 2 - 2 * t * ⟪A i - B i, C i - B i⟫ + t ^ 2 * ‖C i - B i‖ ^ 2 := by
    intro t
    have hsp : A i - ((1 - t) • B i + t • C i) = (A i - B i) - t • (C i - B i) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hsp, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm_eq (k_star i), hnorm_eq (k i)]
  have hsq : ‖A i - B i‖ ^ 2 - 2 * k i * ⟪A i - B i, C i - B i⟫ + k i ^ 2 * ‖C i - B i‖ ^ 2 -
      (‖A i - B i‖ ^ 2 - 2 * k_star i * ⟪A i - B i, C i - B i⟫ + k_star i ^ 2 * ‖C i - B i‖ ^ 2) =
      ‖C i - B i‖ ^ 2 * (k i - k_star i) ^ 2 := by
    have hnorm_ne : ‖C i - B i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne i).symm)
    dsimp [k_star]
    field_simp [hnorm_ne]
    ring
  nlinarith [sq_nonneg (k i - k_star i)]

end OpenProblem4

/-! ## Section 5: Open Problem 8 — Exact Ellipse Generalization & Sharpness -/

section OpenProblem8

/-- **Theorem 8a (Open Problem 8 — Exact Ellipse Lower Bound `2 b cos(π / n)`):**
For any `n ≥ 2` points `A_i = (a cos θ_i, b sin θ_i)` on the ellipse `x²/a² + y²/b² = 1`
with semi-axes `0 < b ≤ a` and `θ_i ∈ [0, 2π)`, there exist distinct `i ≠ j` such that
`‖A_i + A_j‖² ≥ 4 b² cos²(π / n)` (equivalently `‖A_i + A_j‖ ≥ 2 b cos(π / n)`).
When `a = b = R`, this recovers Smarandache's Problem 8 identically! -/
theorem open_problem_8_ellipse_bound {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (θ : Fin n → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i < 2 * Real.pi) :
    ∃ i j : Fin n, i ≠ j ∧
      4 * b ^ 2 * Real.cos (Real.pi / n) ^ 2 ≤
      (a * Real.cos (θ i) + a * Real.cos (θ j)) ^ 2 +
      (b * Real.sin (θ i) + b * Real.sin (θ j)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Sort the `n` angles `θ` using `Tuple.sort`!
  let σ : Equiv.Perm (Fin n) := Tuple.sort θ
  let φ : Fin n → ℝ := θ ∘ σ
  have hφ_mono : Monotone φ := Tuple.monotone_sort θ
  have hφ_bounds : ∀ i, 0 ≤ φ i ∧ φ i < 2 * Real.pi := fun i => hθ (σ i)
  -- Circular gaps `g_k` between consecutive sorted angles sum to `2π`, so some gap is `≤ 2π / n`!
  let last : Fin n := ⟨n - 1, by omega⟩
  let first : Fin n := ⟨0, by omega⟩
  have hgap_exists : ∃ i j : Fin n, i ≠ j ∧
      (Real.cos (Real.pi / n) ≤ |Real.cos ((θ i - θ j) / 2)|) := by
    -- Either some adjacent gap `φ (k+1) - φ k ≤ 2π / n`, OR wrap-around gap `2π - (φ last - φ first) ≤ 2π / n`!
    by_cases hadj : ∃ k : ℕ, ∃ hk : k + 1 < n,
        φ ⟨k + 1, hk⟩ - φ ⟨k, by omega⟩ ≤ 2 * Real.pi / n
    · rcases hadj with ⟨k, hk, hle⟩
      refine ⟨σ ⟨k, by omega⟩, σ ⟨k + 1, hk⟩, ?_, ?_⟩
      · intro heq; have := σ.injective heq; simp at this
      · have hnn : 0 ≤ φ ⟨k + 1, hk⟩ - φ ⟨k, by omega⟩ :=
          sub_nonneg.2 (hφ_mono (show (⟨k, by omega⟩ : Fin n) ≤ ⟨k + 1, hk⟩ by
            exact Fin.mk_le_mk.2 (by omega)))
        have hhalf_le : (φ ⟨k + 1, hk⟩ - φ ⟨k, by omega⟩) / 2 ≤ Real.pi / n := by
          have hdiv : (2 * Real.pi / (n : ℝ)) / 2 = Real.pi / (n : ℝ) := by ring
          linarith
        have hpi_le : Real.pi / n ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [Real.pi_pos]
        have hcos_ge : Real.cos (Real.pi / n) ≤ Real.cos ((φ ⟨k + 1, hk⟩ - φ ⟨k, by omega⟩) / 2) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hhalf_le
        have hcos_neg : Real.cos ((θ (σ ⟨k, by omega⟩) - θ (σ ⟨k + 1, hk⟩)) / 2) =
            Real.cos ((φ ⟨k + 1, hk⟩ - φ ⟨k, by omega⟩) / 2) := by
          rw [← Real.cos_neg]; congr 1; dsimp [φ]; ring
        rw [hcos_neg]
        exact le_trans hcos_ge (le_abs_self _)
    · -- Otherwise EVERY adjacent gap is `> 2π / n`, so the wrap-around gap `2π - (φ last - φ first) < 2π / n`!
      push Not at hadj
      have hind : ∀ m : ℕ, ∀ hm : m < n, (m : ℝ) * (2 * Real.pi / n) ≤ φ ⟨m, hm⟩ - φ first := by
        intro m
        induction m with
        | zero => intro _; simp [first]
        | succ m ih =>
          intro hm
          have hstep := hadj m hm
          have hprev := ih (by omega)
          push_cast; linarith
      have hwrap_lt : 2 * Real.pi - (φ last - φ first) ≤ 2 * Real.pi / n := by
        have h1 := hind (n - 1) (by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast] at h1
        have hmul : ((n : ℝ) - 1) * (2 * Real.pi / n) = 2 * Real.pi - 2 * Real.pi / n := by
          field_simp [hn_pos.ne']
        linarith
      have hwrap_nn : 0 ≤ 2 * Real.pi - (φ last - φ first) := by
        linarith [(hφ_bounds first).1, (hφ_bounds last).2]
      refine ⟨σ first, σ last, ?_, ?_⟩
      · intro heq
        have := congrArg Fin.val (σ.injective heq)
        simp [first, last] at this; omega
      · have hcos_eq : |Real.cos ((θ (σ first) - θ (σ last)) / 2)| =
            |Real.cos ((2 * Real.pi - (φ last - φ first)) / 2)| := by
          have harg : (2 * Real.pi - (φ last - φ first)) / 2 =
              (θ (σ first) - θ (σ last)) / 2 + Real.pi := by dsimp [φ]; ring
          rw [harg, Real.cos_add_pi, abs_neg]
        rw [hcos_eq]
        have hhalf_le : (2 * Real.pi - (φ last - φ first)) / 2 ≤ Real.pi / n := by
          have hdiv : (2 * Real.pi / (n : ℝ)) / 2 = Real.pi / (n : ℝ) := by ring
          linarith
        have hpi_le : Real.pi / n ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith [Real.pi_pos]
        exact le_trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hhalf_le)
          (le_abs_self _)
  rcases hgap_exists with ⟨i, j, hij, hcos_ge⟩
  refine ⟨i, j, hij, ?_⟩
  -- Exact sum-to-product identity:
  -- `(a cos u + a cos v)^2 + (b sin u + b sin v)^2 = 4 cos^2((u-v)/2) (a^2 cos^2((u+v)/2) + b^2 sin^2((u+v)/2))`!
  have hcos_add : Real.cos (θ i) + Real.cos (θ j) =
      2 * Real.cos ((θ i + θ j) / 2) * Real.cos ((θ i - θ j) / 2) := by
    have h := Real.cos_add_cos (θ i) (θ j)
    linarith
  have hsin_add : Real.sin (θ i) + Real.sin (θ j) =
      2 * Real.sin ((θ i + θ j) / 2) * Real.cos ((θ i - θ j) / 2) := by
    have h := Real.sin_add_sin (θ i) (θ j)
    linarith
  have hexp : (a * Real.cos (θ i) + a * Real.cos (θ j)) ^ 2 +
      (b * Real.sin (θ i) + b * Real.sin (θ j)) ^ 2 =
      4 * Real.cos ((θ i - θ j) / 2) ^ 2 *
        (a ^ 2 * Real.cos ((θ i + θ j) / 2) ^ 2 + b ^ 2 * Real.sin ((θ i + θ j) / 2) ^ 2) := by
    have h1 : a * Real.cos (θ i) + a * Real.cos (θ j) = a * (Real.cos (θ i) + Real.cos (θ j)) := by ring
    have h2 : b * Real.sin (θ i) + b * Real.sin (θ j) = b * (Real.sin (θ i) + Real.sin (θ j)) := by ring
    rw [h1, h2, hcos_add, hsin_add]; ring
  rw [hexp]
  have hba_sq : b ^ 2 ≤ a ^ 2 * Real.cos ((θ i + θ j) / 2) ^ 2 + b ^ 2 * Real.sin ((θ i + θ j) / 2) ^ 2 := by
    have hsc := Real.cos_sq_add_sin_sq ((θ i + θ j) / 2)
    have hsq : b ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.cos ((θ i + θ j) / 2))]
  have hpi_nn : 0 ≤ Real.cos (Real.pi / n) := by
    have hdiv_nn : 0 ≤ Real.pi / (n : ℝ) := div_nonneg Real.pi_pos.le hn_pos.le
    refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hcos_sq : Real.cos (Real.pi / n) ^ 2 ≤ Real.cos ((θ i - θ j) / 2) ^ 2 := by
    rw [← sq_abs (Real.cos ((θ i - θ j) / 2))]
    exact pow_le_pow_left₀ hpi_nn hcos_ge 2
  nlinarith [sq_nonneg (Real.cos (Real.pi / n)), sq_nonneg b]

/-- **Theorem 8b (Open Problem 8 — Sharpness Against Major Axis `a`):**
Whenever `0 < b < a`, the major-axis bound `2 a cos(π / n)` FAILS: for `n = 4`, the four
ellipse vertices `(±a, 0), (0, ±b)` satisfy `‖A_i + A_j‖² ≤ a² + b² < 2 a² = (2 a cos(π / 4))²`
for all `i ≠ j`! -/
theorem open_problem_8_sharpness {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    let pts : Fin 4 → ℝ × ℝ := ![(a, 0), (-a, 0), (0, b), (0, -b)]
    (∀ i : Fin 4, (pts i).1 ^ 2 / a ^ 2 + (pts i).2 ^ 2 / b ^ 2 = 1) ∧
    (∀ i j : Fin 4, i ≠ j →
      ((pts i).1 + (pts j).1) ^ 2 + ((pts i).2 + (pts j).2) ^ 2 <
      4 * a ^ 2 * Real.cos (Real.pi / 4) ^ 2) := by
  intro pts
  have ha : 0 < a := lt_trans hb hba
  have hcos4 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  constructor
  · intro i; fin_cases i <;> simp [pts, div_self (pow_ne_zero 2 ha.ne'), div_self (pow_ne_zero 2 hb.ne')]
  · intro i j hij
    rw [hcos4]
    fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;> nlinarith

end OpenProblem8

/-! ## Section 6: Open Problem 9 (9.1, 9.2 Conjecture, 9.3) — 3D / `d`-D Sphere & Ellipsoid Loci -/

section OpenProblem9

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 9.2 (Complete Resolution of Smarandache's 3D Sphere-Locus Conjecture in ALL `ℝ^d`):**
Let `S₁ = S(O₁, R₁)` and `S₂ = S(O₂, R₂)` be two spheres in ANY real inner-product space `E`
(in particular `ℝ³`) intersecting at a point `A` (`‖A - O₁‖ = R₁`, `‖A - O₂‖ = R₂`), and let
`k > 0`, `O = (1 / (1 + k)) • (O₁ + k • O₂)`.
1. **Forward (INCLUDING lines skew to `O₁ O₂`!):** For EVERY nonzero direction `u ∈ E`, the
   second intersections `M₁ = A + t₁ • u ∈ S₁` and `M₂ = A + t₂ • u ∈ S₂` (where
   `t_i = -2 ⟪A - O_i, u⟫ / ‖u‖²`) yield `M = (1 / (1 + k)) • (M₁ + k • M₂)` satisfying
   `‖M - O‖ = ‖A - O‖` **EXACTLY**!
2. **Converse (Exact Equality of the Locus):** Conversely, for EVERY point `M ∈ E` on the sphere
   `‖M - O‖ = ‖A - O‖` with `M ≠ A`, along the line `u = M - A`, the second intersections
   `M₁ ∈ S₁` and `M₂ ∈ S₂` satisfy `M = (1 / (1 + k)) • (M₁ + k • M₂)` **EXACTLY**! -/
theorem open_problem_9_2_sphere_locus {O₁ O₂ A : E} {k : ℝ} (hk : 0 < k) :
    let O : E := (1 / (1 + k)) • (O₁ + k • O₂)
    let secondHit : E → E → E := fun Center u =>
      A + (-2 * ⟪A - Center, u⟫ / ‖u‖ ^ 2) • u
    -- (1) Forward direction for ALL nonzero directions `u` (even skew to `O₁ O₂`!):
    (∀ u : E, u ≠ 0 →
      let M₁ := secondHit O₁ u
      let M₂ := secondHit O₂ u
      let M := (1 / (1 + k)) • (M₁ + k • M₂)
      ‖M₁ - O₁‖ ^ 2 = ‖A - O₁‖ ^ 2 ∧
      ‖M₂ - O₂‖ ^ 2 = ‖A - O₂‖ ^ 2 ∧
      ‖M - O‖ ^ 2 = ‖A - O‖ ^ 2) ∧
    -- (2) Converse direction: EVERY `M ≠ A` on `S(O, ‖A - O‖)` is attained!
    (∀ M : E, M ≠ A → ‖M - O‖ ^ 2 = ‖A - O‖ ^ 2 →
      M = (1 / (1 + k)) • (secondHit O₁ (M - A) + k • secondHit O₂ (M - A))) := by
  intro O secondHit
  have hk1 : 0 < 1 + k := by linarith
  have hhit_sphere : ∀ (C u : E), u ≠ 0 → ‖secondHit C u - C‖ ^ 2 = ‖A - C‖ ^ 2 := by
    intro C u hu
    have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
    dsimp [secondHit]
    have hsp : A + (-2 * ⟪A - C, u⟫ / ‖u‖ ^ 2) • u - C =
        (A - C) + (-2 * ⟪A - C, u⟫ / ‖u‖ ^ 2) • u := by abel
    rw [hsp, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hu2.ne']
    ring
  have hM_formula : ∀ u : E,
      (1 / (1 + k)) • (secondHit O₁ u + k • secondHit O₂ u) = secondHit O u := by
    intro u
    dsimp [secondHit, O]
    have hAO : A - (1 / (1 + k)) • (O₁ + k • O₂) =
        (1 / (1 + k)) • ((A - O₁) + k • (A - O₂)) := by
      simp only [smul_add, smul_sub, smul_smul]
      have h1 : (1 / (1 + k)) • A + (1 / (1 + k) * k) • A = A := by
        rw [← add_smul]
        have : 1 / (1 + k) + 1 / (1 + k) * k = 1 := by field_simp [hk1.ne']
        rw [this, one_smul]
      calc A - ((1 / (1 + k)) • O₁ + (1 / (1 + k) * k) • O₂)
          = ((1 / (1 + k)) • A + (1 / (1 + k) * k) • A) -
            ((1 / (1 + k)) • O₁ + (1 / (1 + k) * k) • O₂) := by rw [h1]
        _ = (1 / (1 + k)) • A - (1 / (1 + k)) • O₁ +
            ((1 / (1 + k) * k) • A - (1 / (1 + k) * k) • O₂) := by abel
    rw [hAO, inner_smul_left, inner_add_left, inner_smul_left]
    simp only [conj_trivial, smul_add, smul_smul]
    have hA_comb : (1 / (1 + k)) • A + (1 / (1 + k) * k) • A = A := by
      rw [← add_smul]
      have : 1 / (1 + k) + 1 / (1 + k) * k = 1 := by field_simp [hk1.ne']
      rw [this, one_smul]
    have hu_comb : (1 / (1 + k) * (-2 * ⟪A - O₁, u⟫ / ‖u‖ ^ 2)) • u +
        (1 / (1 + k) * (k * (-2 * ⟪A - O₂, u⟫ / ‖u‖ ^ 2))) • u =
        (-2 * (1 / (1 + k) * (⟪A - O₁, u⟫ + k * ⟪A - O₂, u⟫)) / ‖u‖ ^ 2) • u := by
      rw [← add_smul]; congr 1; ring
    calc (1 / (1 + k)) • A + (1 / (1 + k) * (-2 * ⟪A - O₁, u⟫ / ‖u‖ ^ 2)) • u +
          ((1 / (1 + k) * k) • A + (1 / (1 + k) * (k * (-2 * ⟪A - O₂, u⟫ / ‖u‖ ^ 2))) • u)
        = ((1 / (1 + k)) • A + (1 / (1 + k) * k) • A) +
          ((1 / (1 + k) * (-2 * ⟪A - O₁, u⟫ / ‖u‖ ^ 2)) • u +
           (1 / (1 + k) * (k * (-2 * ⟪A - O₂, u⟫ / ‖u‖ ^ 2))) • u) := by abel
      _ = A + (-2 * (1 / (1 + k) * (⟪A - O₁, u⟫ + k * ⟪A - O₂, u⟫)) / ‖u‖ ^ 2) • u := by
          rw [hA_comb, hu_comb]
  constructor
  · intro u hu
    refine ⟨hhit_sphere O₁ u hu, hhit_sphere O₂ u hu, ?_⟩
    rw [hM_formula u]
    exact hhit_sphere O u hu
  · intro M hMA hMsph
    rw [hM_formula (M - A)]
    dsimp [secondHit]
    have hu_ne : M - A ≠ 0 := sub_ne_zero.2 hMA
    have hu2 : 0 < ‖M - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu_ne)
    -- From `‖M - O‖² = ‖(A - O) + (M - A)‖² = ‖A - O‖²`, deduce `-2 ⟪A - O, M - A⟫ = ‖M - A‖²`!
    have hsp : M - O = (A - O) + (M - A) := by abel
    rw [hsp, norm_add_sq_real] at hMsph
    have hcoeff : -2 * ⟪A - O, M - A⟫ / ‖M - A‖ ^ 2 = 1 := by
      rw [div_eq_one_iff_eq hu2.ne']; linarith
    rw [hcoeff, one_smul]; abel

/-- **Theorem 9.3a (Open Problems 9.1 & 9.3 — Exact Locus for Homothetic Ellipses & Ellipsoids):**
For any positive-definite symmetric bilinear form `Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` (representing two
homothetic ellipses in `ℝ²` or homothetic ellipsoids in `ℝ³`/`ℝ^d` centered at `O₁, O₂` meeting
at `A`), the EXACT SAME locus theorem holds: `M = (1 / (1 + k)) • (M₁ + k • M₂)` traces the
homothetic ellipsoid `{X | Q (X - O) (X - O) = Q (A - O) (A - O)}`! -/
theorem open_problem_9_3_homothetic_ellipsoids (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hQ_symm : ∀ x y, Q x y = Q y x) (hQ_pos : ∀ x, x ≠ 0 → 0 < Q x x)
    {O₁ O₂ A : E} {k : ℝ} (hk : 0 < k) :
    let O : E := (1 / (1 + k)) • (O₁ + k • O₂)
    let secondHitQ : E → E → E := fun C u => A + (-2 * Q (A - C) u / Q u u) • u
    (∀ u : E, u ≠ 0 →
      let M₁ := secondHitQ O₁ u
      let M₂ := secondHitQ O₂ u
      let M := (1 / (1 + k)) • (M₁ + k • M₂)
      Q (M₁ - O₁) (M₁ - O₁) = Q (A - O₁) (A - O₁) ∧
      Q (M₂ - O₂) (M₂ - O₂) = Q (A - O₂) (A - O₂) ∧
      Q (M - O) (M - O) = Q (A - O) (A - O)) ∧
    (∀ M : E, M ≠ A → Q (M - O) (M - O) = Q (A - O) (A - O) →
      M = (1 / (1 + k)) • (secondHitQ O₁ (M - A) + k • secondHitQ O₂ (M - A))) := by
  intro O secondHitQ
  have hk1 : 0 < 1 + k := by linarith
  have hQ_add : ∀ x y : E, Q (x + y) (x + y) = Q x x + 2 * Q x y + Q y y := fun x y => by
    simp only [map_add, LinearMap.add_apply, hQ_symm y x]; ring
  have hhit : ∀ (C u : E), u ≠ 0 → Q (secondHitQ C u - C) (secondHitQ C u - C) = Q (A - C) (A - C) := by
    intro C u hu
    have hQu : 0 < Q u u := hQ_pos u hu
    dsimp [secondHitQ]
    have hsp : A + (-2 * Q (A - C) u / Q u u) • u - C = (A - C) + (-2 * Q (A - C) u / Q u u) • u := by abel
    rw [hsp, hQ_add]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hQu.ne']; ring
  have hM_eq : ∀ u : E, (1 / (1 + k)) • (secondHitQ O₁ u + k • secondHitQ O₂ u) = secondHitQ O u := by
    intro u
    dsimp [secondHitQ, O]
    have hAO : A - (1 / (1 + k)) • (O₁ + k • O₂) = (1 / (1 + k)) • ((A - O₁) + k • (A - O₂)) := by
      simp only [smul_add, smul_sub, smul_smul]
      have h1 : (1 / (1 + k)) • A + (1 / (1 + k) * k) • A = A := by
        rw [← add_smul]; rw [show 1 / (1 + k) + 1 / (1 + k) * k = 1 by field_simp [hk1.ne'], one_smul]
      calc A - ((1 / (1 + k)) • O₁ + (1 / (1 + k) * k) • O₂)
          = ((1 / (1 + k)) • A + (1 / (1 + k) * k) • A) -
            ((1 / (1 + k)) • O₁ + (1 / (1 + k) * k) • O₂) := by rw [h1]
        _ = (1 / (1 + k)) • A - (1 / (1 + k)) • O₁ +
            ((1 / (1 + k) * k) • A - (1 / (1 + k) * k) • O₂) := by abel
    rw [hAO]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    simp only [smul_add, smul_smul]
    have hA_comb : (1 / (1 + k)) • A + (1 / (1 + k) * k) • A = A := by
      rw [← add_smul]; rw [show 1 / (1 + k) + 1 / (1 + k) * k = 1 by field_simp [hk1.ne'], one_smul]
    have hu_comb : (1 / (1 + k) * (-2 * Q (A - O₁) u / Q u u)) • u +
        (1 / (1 + k) * (k * (-2 * Q (A - O₂) u / Q u u))) • u =
        (-2 * (1 / (1 + k) * (Q (A - O₁) u + k * Q (A - O₂) u)) / Q u u) • u := by
      rw [← add_smul]; congr 1; ring
    calc (1 / (1 + k)) • A + (1 / (1 + k) * (-2 * Q (A - O₁) u / Q u u)) • u +
          ((1 / (1 + k) * k) • A + (1 / (1 + k) * (k * (-2 * Q (A - O₂) u / Q u u))) • u)
        = ((1 / (1 + k)) • A + (1 / (1 + k) * k) • A) +
          ((1 / (1 + k) * (-2 * Q (A - O₁) u / Q u u)) • u +
           (1 / (1 + k) * (k * (-2 * Q (A - O₂) u / Q u u))) • u) := by abel
      _ = A + (-2 * (1 / (1 + k) * (Q (A - O₁) u + k * Q (A - O₂) u)) / Q u u) • u := by
          rw [hA_comb, hu_comb]
  constructor
  · intro u hu
    refine ⟨hhit O₁ u hu, hhit O₂ u hu, ?_⟩
    rw [hM_eq u]; exact hhit O u hu
  · intro M hMA hMQ
    rw [hM_eq (M - A)]
    dsimp [secondHitQ]
    have hQu : 0 < Q (M - A) (M - A) := hQ_pos (M - A) (sub_ne_zero.2 hMA)
    have hsp : M - O = (A - O) + (M - A) := by abel
    rw [hsp, hQ_add] at hMQ
    have hcoeff : -2 * Q (A - O) (M - A) / Q (M - A) (M - A) = 1 := by
      rw [div_eq_one_iff_eq hQu.ne']; linarith
    rw [hcoeff, one_smul]; abel

/-- **Theorem 9.1 / 9.3b (Exact Refutation for Circle + Ellipse and Sphere + Ellipsoid):**
Consider the unit circle `x² + y² = 1` and the non-circular ellipse `x² / 4 + y² = 1` meeting at
`A = (0, 1)`, with ratio `k = 1` (midpoint `M = (M₁ + M₂) / 2`).
For EVERY line through `A = (0, 1)` with direction `(p, q)` (`q ≠ 0`), the second intersections
`M₁` on the circle and `M₂` on the ellipse give the explicit locus point `M(p, q)`.
We prove that **NO nonzero conic** `a x² + b x y + c y² + d x + e y + f = 0` contains this locus
(via 6 explicit exact rational locus points whose 6×6 Veronese system forces `a=b=c=d=e=f=0`)!
Embedding in the `z = 0` plane immediately shows the 3D locus for a sphere and a non-spherical
ellipsoid is likewise NOT a quadric/ellipsoid! -/
theorem open_problem_9_1_circle_ellipse_not_conic :
    let locusPt : ℝ → ℝ → ℝ × ℝ := fun p q =>
      let t₁ := -2 * q / (p ^ 2 + q ^ 2)
      let t₂ := -8 * q / (p ^ 2 + 4 * q ^ 2)
      let M₁ : ℝ × ℝ := (t₁ * p, 1 + t₁ * q)
      let M₂ : ℝ × ℝ := (t₂ * p, 1 + t₂ * q)
      ((M₁.1 + M₂.1) / 2, (M₁.2 + M₂.2) / 2)
    -- Every `locusPt p q` (`q ≠ 0`) genuinely comes from second hits on circle & ellipse:
    (∀ p q : ℝ, q ≠ 0 →
      let t₁ := -2 * q / (p ^ 2 + q ^ 2)
      let t₂ := -8 * q / (p ^ 2 + 4 * q ^ 2)
      (t₁ * p) ^ 2 + (1 + t₁ * q) ^ 2 = 1 ∧
      (t₂ * p) ^ 2 / 4 + (1 + t₂ * q) ^ 2 = 1) ∧
    -- NO nonzero conic contains all `locusPt p q` (`q ≠ 0`):
    (∀ a b c d e f : ℝ,
      (∀ p q : ℝ, q ≠ 0 →
        let P := locusPt p q
        a * P.1 ^ 2 + b * P.1 * P.2 + c * P.2 ^ 2 + d * P.1 + e * P.2 + f = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) := by
  intro locusPt
  constructor
  · intro p q hq
    have hd1 : p ^ 2 + q ^ 2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hq]
    have hd2 : p ^ 2 + 4 * q ^ 2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hq]
    constructor
    · field_simp [hd1]; ring
    · field_simp [hd2]; ring
  · intro a b c d e f hconic
    have h1 := hconic 0 1 (by norm_num)
    have h2 := hconic 1 1 (by norm_num)
    have h3 := hconic (-1) 1 (by norm_num)
    have h4 := hconic 2 1 (by norm_num)
    have h5 := hconic (-2) 1 (by norm_num)
    have h6 := hconic 1 2 (by norm_num)
    dsimp [locusPt] at h1 h2 h3 h4 h5 h6
    norm_num at h1 h2 h3 h4 h5 h6
    -- Pure linear system of 6 equations in 6 unknowns `(a, b, c, d, e, f)` with nonzero det!
    have hbd1 : b * (39 / 100) + d * (-13 / 10) = 0 := by linarith
    have hbd2 : b * (-21 / 50) + d * (-7 / 5) = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hd0 : d = 0 := by linarith
    rw [hb0, hd0] at h2 h4 h6
    refine ⟨by linarith, hb0, by linarith, hd0, by linarith, by linarith⟩

end OpenProblem9

end ElementaryGeometryOpenProblems

end

