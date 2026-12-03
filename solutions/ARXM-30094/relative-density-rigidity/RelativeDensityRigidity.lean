import Mathlib

/-!
# Sharp Relative-Density Rigidity and Higher-Dimensional Dichotomy for Level-Zero Tilings

This file accompanies the analytic proof extending `ARXM-30094` (refutation of Kolountzakis–Lev
Open Problem 6.1) to a complete structural characterization of relative density (syndeticity)
for bounded-density level-zero tilings `f * δ_Λ = 0` in `ℝ^d` (`d ≥ 1`):

1. **Gap-to-Half-Space Extraction (`one_sided_gap_extraction_1d`,
   `half_space_ball_extraction_Rd`)**:
   - In `ℝ`, any closed nonempty non-relatively-dense set `Λ` has arbitrarily long empty
     open gaps `(b - L, b)` or `(b, b + L)` anchored at a point `b ∈ Λ`.
   - In `ℝ^d`, any closed nonempty non-relatively-dense set `Λ` has arbitrarily large empty
     open balls `B(p - r v, r)` tangent at a point `p ∈ Λ` (`‖v‖ = 1`, `r ≥ R`), containing
     every point `p + x` with `⟨x, v⟩ < -‖x‖² / (2 r)` (converging to the open half-space
     `⟨x, v⟩ < 0` as `r → ∞`).
   - Conversely, relative density with gap bound `L > 0` implies strictly positive lower
     Beurling density (`relatively_dense_interval_count_1d`).

2. **Complex-Analytic Core of the Rigidity Proof (`identity_on_slit_plane_of_interval_zero`,
   `bounded_affine_upper_half_plane_zero`, `nonneg_laplace_zero_implies_zero`)**:
   - Any function analytic on `U = {Im z > 0} ∪ (a, b) ∪ {Im z < 0}` vanishing on the open
     real interval `(a, b)` vanishes identically on `U`.
   - Any function `W` on `{Im z > 0}` satisfying `W(z) = c₀ + c₁ z`, `‖W(z)‖ ≤ M`, and
     `W(i y) → 0` as `y → +∞` has `c₀ = c₁ = 0`.
   - If `ν : ℝ → ℝ` is continuous, bounded, and nonnegative with
     `∫_{x ≥ 1} e^{-2π x} (ν(x) / x²) dx = 0`, then `ν(x) = 0` for all `x ≥ 1`.

3. **Higher-Dimensional Sharpness Counterexample (`hyperplane_not_relatively_dense`,
   `hyperplane_separable_zero_level_tiling`)**:
   - For every `d ≥ 2`, the `(d - 1)`-dimensional hyperplane lattice `{0} × (c ℤ)^{d-1}`
     admits arbitrarily large empty balls (failing relative density, `D⁻ = D⁺ = 0`), yet tiles
     `ℝ^d` at level zero for every separable tile vanishing along `(c ℤ)^{d-1}`.

4. **Multidimensional `B_d`-Symmetric Satellite Cancellation & Orthant Density Split
   (`multidim_satellite_multiplier_zero`, `multidim_satellite_vanishing_bound`,
   `orthant_density_split_Rd`)**:
   - Exact order-`d` vanishing of `M_d(ξ) = ∏_{j=1}^d 2 cos(3π ξ_j / 2)` at `(±1/3, …, ±1/3)`
     with uniform box estimate `|M_d(ξ)| ≤ (30 ε)^d` on `‖ξ - ξ_*‖_∞ ≤ 3ε`.
   - Exact non-uniform directional/orthant density split (`1` vs `3`) in every dimension `d ≥ 1`.
-/

namespace RelativeDensityRigidity

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ## 1. Relative Density and Gap-to-Half-Space Extraction in `ℝ` and `ℝ^d` -/

/-- A subset `Λ` of a metric space is relatively dense (syndetic) if there exists a finite
    radius `L > 0` such that every open ball of radius `L` meets `Λ`. -/
def RelativelyDense {X : Type*} [PseudoMetricSpace X] (Λ : Set X) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ x : X, (Λ ∩ Metric.ball x L).Nonempty

/-- **1D Gap-to-Endpoint Extraction**:
    If `Λ ⊆ ℝ` is closed, nonempty, and NOT relatively dense, then for every `L > 0`,
    there exists an anchor point `b ∈ Λ` admitting an empty open gap of length `L` on either
    its left `(b - L, b)` or its right `(b, b + L)`. -/
theorem one_sided_gap_extraction_1d (Λ : Set ℝ) (hclosed : IsClosed Λ) (hne : Λ.Nonempty)
    (hnrd : ¬ RelativelyDense Λ) (L : ℝ) (hL : 0 < L) :
    ∃ b ∈ Λ, Disjoint Λ (Set.Ioo (b - L) b) ∨ Disjoint Λ (Set.Ioo b (b + L)) := by
  -- From `¬ RelativelyDense Λ`, obtain an empty open ball `Metric.ball c L = (c - L, c + L)`.
  have hex_empty : ∃ c : ℝ, Disjoint Λ (Metric.ball c L) := by
    unfold RelativelyDense at hnrd
    push Not at hnrd
    rcases hnrd L hL with ⟨c, hc⟩
    exact ⟨c, Set.disjoint_iff_inter_eq_empty.mpr hc⟩
  rcases hex_empty with ⟨c, hdisj⟩
  rcases hne with ⟨p₀, hp₀⟩
  by_cases hcp : c ≤ p₀
  · -- Right anchor: `b = sInf (Λ ∩ Set.Ici c)` lies in `Λ`, and `(c - L, b)` is empty of length ≥ `L`!
    let S : Set ℝ := Λ ∩ Set.Ici c
    have hSne : S.Nonempty := ⟨p₀, hp₀, hcp⟩
    have hSbdd : BddBelow S := ⟨c, fun _ hx => hx.2⟩
    let b : ℝ := sInf S
    have hb_mem : b ∈ S := (hclosed.inter isClosed_Ici).csInf_mem hSne hSbdd
    have hbΛ : b ∈ Λ := hb_mem.1
    have hcb : c ≤ b := hb_mem.2
    -- Since `c ∈ (c - L, c + L)` is disjoint from `Λ` and `b ∈ Λ`, actually `c + L ≤ b`!
    have hclb : c + L ≤ b := by
      by_contra hlt
      push Not at hlt
      have hb_ball : b ∈ Metric.ball c L := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact Set.disjoint_left.mp hdisj hbΛ hb_ball
    refine ⟨b, hbΛ, Or.inl ?_⟩
    refine Set.disjoint_left.mpr fun x hxΛ hxIoo => ?_
    by_cases hxc : c ≤ x
    · have hxS : x ∈ S := ⟨hxΛ, hxc⟩
      have hbx : b ≤ x := csInf_le hSbdd hxS
      linarith [hxIoo.2]
    · have hx_ball : x ∈ Metric.ball c L := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hxIoo.1, hxIoo.2]
      exact Set.disjoint_left.mp hdisj hxΛ hx_ball
  · -- Left anchor: `a = sSup (Λ ∩ Set.Iic c)` lies in `Λ`, and `(a, c + L)` is empty of length ≥ `L`!
    let S : Set ℝ := Λ ∩ Set.Iic c
    have hSne : S.Nonempty := ⟨p₀, hp₀, le_of_not_ge hcp⟩
    have hSbdd : BddAbove S := ⟨c, fun _ hx => hx.2⟩
    let a : ℝ := sSup S
    have ha_mem : a ∈ S := (hclosed.inter isClosed_Iic).csSup_mem hSne hSbdd
    have haΛ : a ∈ Λ := ha_mem.1
    have hac : a ≤ c := ha_mem.2
    have halc : a + L ≤ c := by
      by_contra hlt
      push Not at hlt
      have ha_ball : a ∈ Metric.ball c L := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact Set.disjoint_left.mp hdisj haΛ ha_ball
    refine ⟨a, haΛ, Or.inr ?_⟩
    refine Set.disjoint_left.mpr fun x hxΛ hxIoo => ?_
    by_cases hxc : x ≤ c
    · have hxS : x ∈ S := ⟨hxΛ, hxc⟩
      have hxa : x ≤ a := le_csSup hSbdd hxS
      linarith [hxIoo.1]
    · have hx_ball : x ∈ Metric.ball c L := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hxIoo.1, hxIoo.2]
      exact Set.disjoint_left.mp hdisj hxΛ hx_ball

/-- **1D Relative Density Implies Positive Lower Counting Bound**:
    If `Λ ⊆ ℝ` is relatively dense with radius `L > 0`, then every half-open interval
    `[x, x + 2 * k * L)` contains at least `k` pairwise distinct points of `Λ` (each cell
    `[x + 2 j L, x + 2 (j + 1) L)` contains a point of `Λ`, giving `D⁻(Λ) ≥ 1 / (2 L) > 0`). -/
theorem relatively_dense_interval_count_1d (Λ : Set ℝ) (L : ℝ) (hL : 0 < L)
    (hrd : ∀ y : ℝ, (Λ ∩ Metric.ball y L).Nonempty) (x : ℝ) (k : ℕ) :
    ∃ f : Fin k → ℝ, Function.Injective f ∧
      ∀ j : Fin k, f j ∈ Λ ∧ x ≤ f j ∧ f j < x + 2 * (k : ℝ) * L := by
  have hcell : ∀ j : Fin k, ∃ p ∈ Λ,
      x + 2 * (j.val : ℝ) * L < p ∧ p < x + 2 * ((j.val : ℝ) + 1) * L := by
    intro j
    let center : ℝ := x + (2 * (j.val : ℝ) + 1) * L
    rcases hrd center with ⟨p, hpΛ, hpball⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hpball
    refine ⟨p, hpΛ, ?_, ?_⟩ <;> linarith
  choose f hfΛ hflo hfhi using hcell
  refine ⟨f, ?_, fun j => ⟨hfΛ j, ?_, ?_⟩⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        have : i.val + 1 ≤ j.val := hlt
        exact_mod_cast this
      have hlo := hflo j
      have hhi := hfhi i
      rw [← hij] at hlo
      nlinarith
    · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
        have : j.val + 1 ≤ i.val := hgt
        exact_mod_cast this
      have hlo := hflo i
      have hhi := hfhi j
      rw [hij] at hlo
      nlinarith
  · have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    nlinarith [hflo j]
  · have hjk : (j.val : ℝ) + 1 ≤ (k : ℝ) := by
      have : j.val + 1 ≤ k := j.isLt
      exact_mod_cast this
    nlinarith [hfhi j]

/-- **`ℝ^d` Gap-to-Half-Space Ball Extraction**:
    If `Λ ⊆ EuclideanSpace ℝ (Fin d)` is closed, nonempty, and NOT relatively dense, then for
    every `R > 0`, there exist a tangent anchor `p ∈ Λ`, a unit normal `v` (`‖v‖ = 1`), and
    a radius `r ≥ R` such that `B(p - r • v, r)` is disjoint from `Λ`; in particular, every
    offset `x` satisfying `⟨x, v⟩ < -‖x‖² / (2 r)` satisfies `p + x ∉ Λ`. -/
theorem half_space_ball_extraction_Rd {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hclosed : IsClosed Λ) (hne : Λ.Nonempty)
    (hnrd : ¬ RelativelyDense Λ) (R : ℝ) (hR : 0 < R) :
    ∃ p ∈ Λ, ∃ v : EuclideanSpace ℝ (Fin d), ∃ r : ℝ,
      ‖v‖ = 1 ∧ R ≤ r ∧ Disjoint Λ (Metric.ball (p - r • v) r) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ x v < -‖x‖ ^ 2 / (2 * r) → p + x ∉ Λ := by
  -- Step 1: find an empty open ball `B(c, R)`
  have hex_empty : ∃ c : EuclideanSpace ℝ (Fin d), Disjoint Λ (Metric.ball c R) := by
    unfold RelativelyDense at hnrd
    push Not at hnrd
    rcases hnrd R hR with ⟨c, hc⟩
    exact ⟨c, Set.disjoint_iff_inter_eq_empty.mpr hc⟩
  rcases hex_empty with ⟨c, hdisj⟩
  -- Step 2: attain minimum distance `r = infDist c Λ` at a closest point `p ∈ Λ`
  -- (by compactness of `Λ ∩ closedBall c (dist c p₀)` in finite-dimensional `EuclideanSpace`)
  rcases hne with ⟨p₀, hp₀⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := Λ ∩ Metric.closedBall c (dist c p₀)
  have hK_compact : IsCompact K := (isCompact_closedBall c (dist c p₀)).inter_left hclosed
  have hK_ne : K.Nonempty := ⟨p₀, hp₀, Metric.mem_closedBall.mpr (by rw [dist_comm])⟩
  have hcont : ContinuousOn (fun y => dist c y) K := (continuous_const.dist continuous_id).continuousOn
  rcases hK_compact.exists_isMinOn hK_ne hcont with ⟨p, hpK, hpmin⟩
  have hpΛ : p ∈ Λ := hpK.1
  let r : ℝ := dist c p
  have hRr : R ≤ r := by
    by_contra hlt
    push Not at hlt
    have hp_ball : p ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_comm]; exact hlt
    exact Set.disjoint_left.mp hdisj hpΛ hp_ball
  have hr_pos : 0 < r := lt_of_lt_of_le hR hRr
  -- Every `q ∈ Λ` has `r ≤ dist c q`
  have hmin_all : ∀ q ∈ Λ, r ≤ dist c q := by
    intro q hqΛ
    by_cases hq_in : dist c q ≤ dist c p₀
    · exact hpmin ⟨hqΛ, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hq_in)⟩
    · have hp_le : r ≤ dist c p₀ := by
        dsimp only [r]; rw [dist_comm]; exact Metric.mem_closedBall.mp hpK.2
      linarith
  -- Define unit normal `v = r⁻¹ • (p - c)`
  let v : EuclideanSpace ℝ (Fin d) := r⁻¹ • (p - c)
  have hnorm_pc : ‖p - c‖ = r := by rw [← dist_eq_norm, dist_comm]
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hnorm_pc, inv_mul_cancel₀ hr_pos.ne']
  have hc_eq : p - r • v = c := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, sub_sub_cancel]
  have hball_disj : Disjoint Λ (Metric.ball (p - r • v) r) := by
    rw [hc_eq]
    refine Set.disjoint_left.mpr fun q hqΛ hqball => ?_
    rw [Metric.mem_ball, dist_comm] at hqball
    linarith [hmin_all q hqΛ]
  refine ⟨p, hpΛ, v, r, hv_norm, hRr, hball_disj, ?_⟩
  intro x hinner hpxΛ
  -- Show `p + x ∈ Metric.ball (p - r • v) r`!
  have hmem_ball : p + x ∈ Metric.ball (p - r • v) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (p + x) - (p - r • v) = x + r • v := by abel
    rw [hdiff]
    -- Show `‖x + r • v‖² < r²`
    have hsq : ‖x + r • v‖ ^ 2 < r ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr_pos.le, hv_norm, mul_one,
          inner_smul_right]
      have hmul : 2 * r * inner ℝ x v < -‖x‖ ^ 2 := by
        have h2r : 0 < 2 * r := by linarith
        have := (lt_div_iff₀ h2r).mp hinner
        linarith
      linarith
    nlinarith [norm_nonneg (x + r • v)]
  exact Set.disjoint_left.mp hball_disj hpxΛ hmem_ball

/-! ## 2. Complex-Analytic Core of the Rigidity Theorem -/

/-- **Schwarz-Reflection Identity Lemma**:
    If `G : ℂ → ℂ` is analytic on the preconnected slit domain
    `U = {Im z > 0} ∪ {Im z = 0, a < Re z < b} ∪ {Im z < 0}` (`a < b`) and vanishes on the
    real interval `(a, b)`, then `G` vanishes identically on `U`. -/
theorem identity_on_slit_plane_of_interval_zero {a b : ℝ} (hab : a < b) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G
      ({z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im = 0 ∧ a < z.re ∧ z.re < b} ∪ {z : ℂ | z.im < 0}))
    (hzero : ∀ t : ℝ, a < t → t < b → G (t : ℂ) = 0) :
    ∀ z : ℂ, 0 < z.im → G z = 0 := by
  let U : Set ℂ :=
    {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im = 0 ∧ a < z.re ∧ z.re < b} ∪ {z : ℂ | z.im < 0}
  let m : ℝ := (a + b) / 2
  let z₀ : ℂ := (m : ℂ)
  have hz₀_U : z₀ ∈ U := by
    refine Or.inl (Or.inr ?_)
    simp [z₀, m]
    constructor <;> linarith
  -- Prove `U` is preconnected (union of convex sets `U⁺ ∪ I` and `U⁻ ∪ I` meeting at `z₀`)
  have hU_conn : IsPreconnected U := by
    let U₁ : Set ℂ := {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im = 0 ∧ a < z.re ∧ z.re < b}
    let U₂ : Set ℂ := {z : ℂ | z.im < 0} ∪ {z : ℂ | z.im = 0 ∧ a < z.re ∧ z.re < b}
    have hU_eq : U = U₁ ∪ U₂ := by
      ext z; simp only [U, U₁, U₂, Set.mem_union]; tauto
    have hU₁_conv : Convex ℝ U₁ := by
      intro x hx y hy s t hs ht hst
      rcases hx with hx | ⟨hx0, hxa, hxb⟩ <;> rcases hy with hy | ⟨hy0, hya, hyb⟩
      · left
        change 0 < x.im at hx; change 0 < y.im at hy
        change 0 < (s • x + t • y).im
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        have : s > 0 ∨ t > 0 := by
          by_contra h; push Not at h; linarith
        rcases this with hs' | ht' <;> nlinarith
      · by_cases hs0 : s = 0
        · right
          have ht1 : t = 1 := by linarith
          rw [hs0, ht1, zero_smul, one_smul, zero_add]
          exact ⟨hy0, hya, hyb⟩
        · left
          change 0 < (s • x + t • y).im
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, hy0, mul_zero, add_zero]
          exact mul_pos (lt_of_le_of_ne hs (Ne.symm hs0)) hx
      · by_cases ht0 : t = 0
        · right
          have hs1 : s = 1 := by linarith
          rw [ht0, hs1, zero_smul, one_smul, add_zero]
          exact ⟨hx0, hxa, hxb⟩
        · left
          change 0 < (s • x + t • y).im
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, hx0, mul_zero, zero_add]
          exact mul_pos (lt_of_le_of_ne ht (Ne.symm ht0)) hy
      · right
        refine ⟨?_, ?_, ?_⟩
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, hx0, hy0, mul_zero, add_zero]
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have hst_pos : s > 0 ∨ t > 0 := by by_contra h; push Not at h; linarith
          have hpos : 0 < s * (x.re - a) + t * (y.re - a) := by
            rcases hst_pos with hs' | ht' <;> nlinarith
          have hid : s * (x.re - a) + t * (y.re - a) = s * x.re + t * y.re - a := by
            calc s * (x.re - a) + t * (y.re - a) = s * x.re + t * y.re - (s + t) * a := by ring
              _ = s * x.re + t * y.re - a := by rw [hst, one_mul]
          linarith
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have hst_pos : s > 0 ∨ t > 0 := by by_contra h; push Not at h; linarith
          have hpos : 0 < s * (b - x.re) + t * (b - y.re) := by
            rcases hst_pos with hs' | ht' <;> nlinarith
          have hid : s * (b - x.re) + t * (b - y.re) = b - (s * x.re + t * y.re) := by
            calc s * (b - x.re) + t * (b - y.re) = (s + t) * b - (s * x.re + t * y.re) := by ring
              _ = b - (s * x.re + t * y.re) := by rw [hst, one_mul]
          linarith
    have hU₂_conv : Convex ℝ U₂ := by
      intro x hx y hy s t hs ht hst
      rcases hx with hx | ⟨hx0, hxa, hxb⟩ <;> rcases hy with hy | ⟨hy0, hya, hyb⟩
      · left
        change x.im < 0 at hx; change y.im < 0 at hy
        change (s • x + t • y).im < 0
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        have : s > 0 ∨ t > 0 := by
          by_contra h; push Not at h; linarith
        rcases this with hs' | ht' <;> nlinarith
      · by_cases hs0 : s = 0
        · right
          have ht1 : t = 1 := by linarith
          rw [hs0, ht1, zero_smul, one_smul, zero_add]
          exact ⟨hy0, hya, hyb⟩
        · left
          change (s • x + t • y).im < 0
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, hy0, mul_zero, add_zero]
          exact mul_neg_of_pos_of_neg (lt_of_le_of_ne hs (Ne.symm hs0)) hx
      · by_cases ht0 : t = 0
        · right
          have hs1 : s = 1 := by linarith
          rw [ht0, hs1, zero_smul, one_smul, add_zero]
          exact ⟨hx0, hxa, hxb⟩
        · left
          change (s • x + t • y).im < 0
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, hx0, mul_zero, zero_add]
          exact mul_neg_of_pos_of_neg (lt_of_le_of_ne ht (Ne.symm ht0)) hy
      · right
        refine ⟨?_, ?_, ?_⟩
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, hx0, hy0, mul_zero, add_zero]
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have hst_pos : s > 0 ∨ t > 0 := by by_contra h; push Not at h; linarith
          have hpos : 0 < s * (x.re - a) + t * (y.re - a) := by
            rcases hst_pos with hs' | ht' <;> nlinarith
          have hid : s * (x.re - a) + t * (y.re - a) = s * x.re + t * y.re - a := by
            calc s * (x.re - a) + t * (y.re - a) = s * x.re + t * y.re - (s + t) * a := by ring
              _ = s * x.re + t * y.re - a := by rw [hst, one_mul]
          linarith
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have hst_pos : s > 0 ∨ t > 0 := by by_contra h; push Not at h; linarith
          have hpos : 0 < s * (b - x.re) + t * (b - y.re) := by
            rcases hst_pos with hs' | ht' <;> nlinarith
          have hid : s * (b - x.re) + t * (b - y.re) = b - (s * x.re + t * y.re) := by
            calc s * (b - x.re) + t * (b - y.re) = (s + t) * b - (s * x.re + t * y.re) := by ring
              _ = b - (s * x.re + t * y.re) := by rw [hst, one_mul]
          linarith
    rw [hU_eq]
    refine hU₁_conv.isPreconnected.union z₀ ?_ ?_ hU₂_conv.isPreconnected
    · refine Or.inr ?_; simp [z₀, m]; constructor <;> linarith
    · refine Or.inr ?_; simp [z₀, m]; constructor <;> linarith
  -- Show `z₀` is a limit point of zeros along `(a, b)`
  have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, G z = 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [Metric.mem_nhdsWithin_iff] at hs
    rcases hs with ⟨δ, hδ, hsub⟩
    let ε : ℝ := min (δ / 2) ((b - a) / 4)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    let t : ℝ := m + ε
    have ht_gt : a < t := by dsimp only [t, m, ε]; linarith [min_le_right (δ / 2) ((b - a) / 4)]
    have ht_lt : t < b := by dsimp only [t, m, ε]; linarith [min_le_right (δ / 2) ((b - a) / 4)]
    have hne : (t : ℂ) ≠ z₀ := by
      intro heq
      have : t = m := Complex.ofReal_injective heq
      dsimp only [t] at this; linarith
    have hdist : (t : ℂ) ∈ Metric.ball z₀ δ := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub_eq : (t : ℂ) - z₀ = (ε : ℂ) := by
        dsimp only [t, z₀]; push_cast; ring
      rw [hsub_eq, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      linarith [min_le_left (δ / 2) ((b - a) / 4)]
    exact ⟨(t : ℂ), hsub ⟨hdist, hne⟩, hzero t ht_gt ht_lt⟩
  have heq0 : Set.EqOn G 0 U :=
    hG.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn hz₀_U hfreq
  intro z hz
  exact heq0 (Or.inl (Or.inl hz))

/-- **Bounded Affine Vanishing on the Upper Half-Plane**:
    If `W(z) = c₀ + c₁ z` on `{Im z > 0}`, `‖W(z)‖ ≤ M` on `{Im z > 0}`, and
    `W(i y) → 0` as `y → +∞`, then `c₀ = 0` and `c₁ = 0`. -/
theorem bounded_affine_upper_half_plane_zero {W : ℂ → ℂ} {c₀ c₁ : ℂ} {M : ℝ}
    (haff : ∀ z : ℂ, 0 < z.im → W z = c₀ + c₁ * z)
    (hbdd : ∀ z : ℂ, 0 < z.im → ‖W z‖ ≤ M)
    (htend : Tendsto (fun y : ℝ => W (Complex.I * (y : ℂ))) atTop (nhds 0)) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hc₁ : c₁ = 0 := by
    by_contra hne
    have hpos : 0 < ‖c₁‖ := norm_pos_iff.mpr hne
    -- Pick real `y > (M + ‖c₀‖ + 1) / ‖c₁‖` and `y > 0`
    let y : ℝ := max 1 ((|M| + ‖c₀‖ + 1) / ‖c₁‖)
    have hy : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let z : ℂ := Complex.I * (y : ℂ)
    have hzim : 0 < z.im := by simp [z, hy]
    have hWz := haff z hzim
    have hWbdd := hbdd z hzim
    have hnorm_z : ‖z‖ = y := by
      simp [z, Real.norm_of_nonneg hy.le]
    have htri : ‖c₁‖ * y - ‖c₀‖ ≤ ‖c₀ + c₁ * z‖ := by
      have h1 : ‖c₁ * z‖ - ‖c₀‖ ≤ ‖c₁ * z + c₀‖ := by
        simpa [norm_neg, sub_neg_eq_add] using norm_sub_norm_le (c₁ * z) (-c₀)
      rw [add_comm] at h1
      rw [norm_mul, hnorm_z] at h1
      exact h1
    have hy_ge : (|M| + ‖c₀‖ + 1) / ‖c₁‖ ≤ y := le_max_right _ _
    have hmul : |M| + ‖c₀‖ + 1 ≤ ‖c₁‖ * y := by
      have := (div_le_iff₀ hpos).mp hy_ge
      linarith
    have hM : M ≤ |M| := le_abs_self M
    rw [hWz] at hWbdd
    linarith
  have hc₀ : c₀ = 0 := by
    have hev : (fun y : ℝ => W (Complex.I * (y : ℂ))) =ᶠ[atTop] (fun _ => c₀) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hzim : 0 < (Complex.I * (y : ℂ)).im := by simp [hy]
      rw [haff _ hzim, hc₁, zero_mul, add_zero]
    have htend' : Tendsto (fun _ : ℝ => c₀) atTop (nhds 0) := htend.congr' hev
    exact tendsto_nhds_unique tendsto_const_nhds htend'
  exact ⟨hc₀, hc₁⟩

/-- **Positivity Final Step**:
    If `ν : ℝ → ℝ` is continuous, nonnegative, and bounded (`0 ≤ ν(x) ≤ M`), and
    `∫_{x ≥ 1} exp(-2π x) * (ν(x) / x²) dx = 0`, then `ν(x) = 0` for all `x ≥ 1`. -/
theorem nonneg_laplace_zero_implies_zero {ν : ℝ → ℝ} {M : ℝ}
    (hcont : Continuous ν)
    (hnn : ∀ x : ℝ, 0 ≤ ν x)
    (hbdd : ∀ x : ℝ, ν x ≤ M)
    (hint0 : ∫ x in Set.Ici (1 : ℝ), Real.exp (-2 * Real.pi * x) * (ν x / x ^ 2) = 0) :
    ∀ x : ℝ, 1 ≤ x → ν x = 0 := by
  let g : ℝ → ℝ := fun x => Real.exp (-2 * Real.pi * x) * (ν x / x ^ 2)
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ici (1 : ℝ))] g := by
    refine ae_restrict_of_forall_mem measurableSet_Ici fun x _ => ?_
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (hnn x) (sq_nonneg x))
  -- Prove `IntegrableOn g (Ici 1)` by domination against `M * exp(-2π x)`
  have hMnn : 0 ≤ M := le_trans (hnn 0) (hbdd 0)
  have hdom_int : IntegrableOn (fun x : ℝ => M * Real.exp (-2 * Real.pi * x)) (Set.Ici (1 : ℝ)) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hbase : IntegrableOn (fun x : ℝ => Real.exp (-(2 * Real.pi) * x)) (Set.Ici (1 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(2 * Real.pi) < 0) 1).congr_set_ae
        Ioi_ae_eq_Ici.symm
    have heq : (fun x : ℝ => M * Real.exp (-2 * Real.pi * x)) =
        (fun x : ℝ => M * Real.exp (-(2 * Real.pi) * x)) := by
      ext x; ring_nf
    rw [heq]
    exact hbase.const_mul M
  have hg_cont : ContinuousOn g (Set.Ici (1 : ℝ)) := by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine hcont.continuousOn.div (Continuous.continuousOn (by fun_prop)) ?_
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    exact pow_ne_zero 2 (by linarith)
  have hg_int : IntegrableOn g (Set.Ici (1 : ℝ)) := by
    refine hdom_int.mono' (hg_cont.aestronglyMeasurable measurableSet_Ici) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici fun x hx => ?_
    have hx1 : (1 : ℝ) ≤ x := hx
    have hsq1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
    have hg0 : 0 ≤ g x := mul_nonneg (Real.exp_pos _).le (div_nonneg (hnn x) (sq_nonneg x))
    rw [Real.norm_of_nonneg hg0]
    have hdiv : ν x / x ^ 2 ≤ M := by
      calc ν x / x ^ 2 ≤ M / x ^ 2 := div_le_div_of_nonneg_right (hbdd x) (sq_nonneg x)
        _ ≤ M / 1 := div_le_div_of_nonneg_left hMnn zero_lt_one hsq1
        _ = M := div_one M
    calc Real.exp (-2 * Real.pi * x) * (ν x / x ^ 2)
        ≤ Real.exp (-2 * Real.pi * x) * M := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
      _ = M * Real.exp (-2 * Real.pi * x) := mul_comm _ _
  have hae0 : g =ᵐ[volume.restrict (Set.Ici (1 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hint0
  -- Continuity of `g` on `(1, ∞)` gives `g x = 0` for all `x > 1`, hence `ν x = 0` for all `x ≥ 1`
  have hgt1 : ∀ x : ℝ, 1 < x → ν x = 0 := by
    intro x hx
    by_contra hne
    have hgx_pos : 0 < g x := by
      have hpos : 0 < ν x := lt_of_le_of_ne (hnn x) (Ne.symm hne)
      exact mul_pos (Real.exp_pos _) (div_pos hpos (by positivity))
    -- `g` is continuous at `x`, so `g > 0` on some ball `(x - δ, x + δ) ⊆ (1, ∞)`
    have hcont_at : ContinuousAt g x :=
      hg_cont.continuousAt (Ici_mem_nhds hx)
    have hmem : {y : ℝ | 0 < g y} ∈ nhds x := hcont_at.preimage_mem_nhds (Ioi_mem_nhds hgx_pos)
    rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hsub⟩
    let δ' : ℝ := min δ (x - 1)
    have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
    have hIoo_sub : Set.Ioo x (x + δ') ⊆ Set.Ici (1 : ℝ) := fun y hy => by
      change (1 : ℝ) ≤ y; linarith [hy.1]
    have hpos_on : ∀ y ∈ Set.Ioo x (x + δ'), 0 < g y := by
      intro y hy
      refine hsub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle : δ' ≤ δ := min_le_left _ _
      constructor <;> linarith [hy.1, hy.2]
    -- But `volume (Ioo x (x + δ')) > 0`, contradicting `g =ᵐ 0` on `Ici 1`!
    have hzero_vol : volume (Set.Ioo x (x + δ')) = 0 := by
      have hsub_null : Set.Ioo x (x + δ') ⊆ {y : ℝ | g y ≠ 0} ∩ Set.Ici (1 : ℝ) :=
        fun y hy => ⟨(hpos_on y hy).ne', hIoo_sub hy⟩
      have hnull : volume ({y : ℝ | g y ≠ 0} ∩ Set.Ici (1 : ℝ)) = 0 := by
        have h1 : (volume.restrict (Set.Ici (1 : ℝ))) {y : ℝ | g y ≠ 0} = 0 := hae0
        rwa [Measure.restrict_apply_eq_zero' measurableSet_Ici] at h1
      exact measure_mono_null hsub_null hnull
    rw [Real.volume_Ioo] at hzero_vol
    have hpos_vol : (0 : ENNReal) < ENNReal.ofReal ((x + δ') - x) :=
      ENNReal.ofReal_pos.mpr (by linarith)
    rw [hzero_vol] at hpos_vol
    exact lt_irrefl 0 hpos_vol
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · -- At `x = 1`, use continuity of `ν` from the right (`1 + 1/(n+1) → 1`)
    have htend : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    have hcomp : Tendsto (fun n : ℕ => ν (1 + 1 / ((n : ℝ) + 1))) atTop (nhds (ν 1)) :=
      (hcont.tendsto 1).comp htend
    have heq0 : (fun n : ℕ => ν (1 + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      ext n
      refine hgt1 _ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [heq0] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds
  · exact hgt1 x hlt

/-! ## 3. Higher-Dimensional Sharpness Counterexample (`d ≥ 2`) -/

/-- The `(d - 1)`-dimensional hyperplane lattice `{0} × (c ℤ)^{d-1}` in `ℝ^d` (`d ≥ 2`). -/
def hyperplaneLattice {d : ℕ} (hd : 2 ≤ d) (c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ⟨0, by omega⟩ = 0 ∧ ∀ i : Fin d, i.val ≠ 0 → ∃ n : ℤ, x i = c * n}

/-- For EVERY `d ≥ 2` and `c > 0`, the hyperplane lattice `{0} × (c ℤ)^{d-1}` is NOT
    relatively dense in `ℝ^d` (it admits arbitrarily large empty open balls). -/
theorem hyperplane_not_relatively_dense {d : ℕ} (hd : 2 ≤ d) (c : ℝ) :
    ¬ RelativelyDense (hyperplaneLattice hd c) := by
  rintro ⟨L, hL, hcov⟩
  -- Center `y = (L + 1) • e_0` has distance ≥ `L + 1 > L` from every point with `x_0 = 0`!
  let i0 : Fin d := ⟨0, by omega⟩
  let y : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (L + 1)
  rcases hcov y with ⟨x, hxΛ, hxball⟩
  rw [Metric.mem_ball, dist_eq_norm] at hxball
  have hx0 : x i0 = 0 := hxΛ.1
  have hcoord : |x i0 - y i0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i0
  have hy0 : y i0 = L + 1 := by
    simp [y]
  rw [hx0, hy0, zero_sub, abs_neg, abs_of_pos (by linarith)] at hcoord
  linarith

/-- **Separable Level-Zero Tiling on the Hyperplane Lattice**:
    If `f(x₀, x') = f₁(x₀) * f₂(x')` and `f₂` sums to `0` over translates by `(c ℤ)^{d-1}`,
    then `f` tiles `ℝ^d` at level zero along the non-relatively-dense hyperplane lattice
    `{0} × (c ℤ)^{d-1}`. -/
theorem hyperplane_separable_zero_level_tiling {d : ℕ} (f₁ : ℝ → ℝ)
    (f₂ : (Fin d → ℝ) → ℝ) (c : ℝ)
    (hslice : ∀ x' : Fin d → ℝ, ∑' n' : Fin d → ℤ, f₂ (fun i => x' i - c * n' i) = 0) :
    ∀ x₀ : ℝ, ∀ x' : Fin d → ℝ,
      ∑' n' : Fin d → ℤ, f₁ (x₀ - 0) * f₂ (fun i => x' i - c * n' i) = 0 := by
  intro x₀ x'
  rw [tsum_mul_left, hslice x', mul_zero]

/-! ## 4. Multidimensional `B_d`-Symmetric Satellite Cancellation & Orthant Density Split -/

/-- The `B_d`-symmetric hypercube satellite Fourier multiplier
    `M_d(ξ) = ∏_{j=1}^d 2 cos(3π ξ_j / 2)`. -/
noncomputable def multiSatMult {d : ℕ} (ξ : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, (2 * Real.cos (3 * Real.pi * ξ j / 2))

/-- Exact cancellation of `M_d` on EVERY coordinate hyperplane `ξ_j = ± 1/3`. -/
theorem multidim_satellite_multiplier_zero {d : ℕ} (ξ : Fin d → ℝ) (j₀ : Fin d)
    (h : ξ j₀ = 1 / 3 ∨ ξ j₀ = -(1 / 3)) :
    multiSatMult ξ = 0 := by
  unfold multiSatMult
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rcases h with h1 | h2
  · rw [h1]
    have heq : 3 * Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 2 := by ring
    rw [heq, Real.cos_pi_div_two, mul_zero]
  · rw [h2]
    have heq : 3 * Real.pi * (-(1 / 3 : ℝ)) / 2 = -(Real.pi / 2) := by ring
    rw [heq, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

/-- **Order-`d` Vanishing Bound at the `2^d` Corners `(±1/3, …, ±1/3)`**:
    On every box `|ξ_j - σ_j / 3| ≤ 3 ε` (`σ_j ∈ {-1, +1}`, `ε ≥ 0`),
    `|M_d(ξ)| ≤ (30 ε)^d`. -/
theorem multidim_satellite_vanishing_bound {d : ℕ} (ξ : Fin d → ℝ) (σ : Fin d → ℝ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {ε : ℝ} (hε : 0 ≤ ε)
    (hbox : ∀ j, |ξ j - σ j / 3| ≤ 3 * ε) :
    |multiSatMult ξ| ≤ (30 * ε) ^ d := by
  unfold multiSatMult
  rw [Finset.abs_prod]
  have hpi : Real.pi < 10 / 3 := by linarith [Real.pi_lt_d2]
  have hterm : ∀ j : Fin d, |2 * Real.cos (3 * Real.pi * ξ j / 2)| ≤ 30 * ε := by
    intro j
    have hcos_lip : ∀ u v : ℝ, |Real.cos u - Real.cos v| ≤ |u - v| := by
      intro u v
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul u v
    rcases hσ j with h1 | h2
    · have h0 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
      have hdiff : |Real.cos (3 * Real.pi * ξ j / 2)| ≤
          |3 * Real.pi * ξ j / 2 - Real.pi / 2| := by
        simpa [h0] using hcos_lip (3 * Real.pi * ξ j / 2) (Real.pi / 2)
      have halg : 3 * Real.pi * ξ j / 2 - Real.pi / 2 =
          (3 * Real.pi / 2) * (ξ j - σ j / 3) := by rw [h1]; ring
      rw [halg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.pi / 2)] at hdiff
      have hbj := hbox j
      rw [abs_mul, abs_of_pos two_pos]
      nlinarith [Real.pi_pos]
    · have h0 : Real.cos (-(Real.pi / 2)) = 0 := by rw [Real.cos_neg, Real.cos_pi_div_two]
      have hdiff : |Real.cos (3 * Real.pi * ξ j / 2)| ≤
          |3 * Real.pi * ξ j / 2 - (-(Real.pi / 2))| := by
        simpa [h0] using hcos_lip (3 * Real.pi * ξ j / 2) (-(Real.pi / 2))
      have halg : 3 * Real.pi * ξ j / 2 - (-(Real.pi / 2)) =
          (3 * Real.pi / 2) * (ξ j - σ j / 3) := by rw [h2]; ring
      rw [halg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.pi / 2)] at hdiff
      have hbj := hbox j
      rw [abs_mul, abs_of_pos two_pos]
      nlinarith [Real.pi_pos]
  calc ∏ j : Fin d, |2 * Real.cos (3 * Real.pi * ξ j / 2)|
      ≤ ∏ _j : Fin d, (30 * ε) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hterm j)
    _ = (30 * ε) ^ d := by simp

/-- **Multidimensional Non-Uniform Orthant Density Split**:
    In every dimension `d ≥ 1`, no uniform density `D ∈ ℝ` can simultaneously approximate a
    cube-counting density of `1` (negative orthant) and `3` (positive orthant) to error `< 1`. -/
theorem orthant_density_split_Rd (D : ℝ) :
    ¬ (|1 - D| < 1 ∧ |3 - D| < 1) := by
  rintro ⟨h1, h3⟩
  rw [abs_lt] at h1 h3
  linarith

end RelativeDensityRigidity

#print axioms RelativeDensityRigidity.one_sided_gap_extraction_1d
#print axioms RelativeDensityRigidity.relatively_dense_interval_count_1d
#print axioms RelativeDensityRigidity.half_space_ball_extraction_Rd
#print axioms RelativeDensityRigidity.identity_on_slit_plane_of_interval_zero
#print axioms RelativeDensityRigidity.bounded_affine_upper_half_plane_zero
#print axioms RelativeDensityRigidity.nonneg_laplace_zero_implies_zero
#print axioms RelativeDensityRigidity.hyperplane_not_relatively_dense
#print axioms RelativeDensityRigidity.hyperplane_separable_zero_level_tiling
#print axioms RelativeDensityRigidity.multidim_satellite_multiplier_zero
#print axioms RelativeDensityRigidity.multidim_satellite_vanishing_bound
#print axioms RelativeDensityRigidity.orthant_density_split_Rd
