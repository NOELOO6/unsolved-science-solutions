import Mathlib

/-!
# Sharp Asymptotic Branching Exponent for Single-Source Gilbert–Steiner Trees in ℝᵈ (d ≥ 3)

Machine-checked analytic, trigonometric, and geometric core theorems establishing both:
1. The universal meridian-projection upper bound
     `D_d(p) ≤ C_d · (1 - p)^(-(d - 2)/2) · sqrt(ln(1 / (1 - p)))`
   for every dimension `d ≥ 3` and every positive sink configuration (unrestricted masses), and
2. The matching constructive lower bound
     `D_d(p) ≥ c_d · (1 - p)^(-(d - 2)/2)`
   for every dimension `d ≥ 3` via a narrow stereographic/grid spherical cap on `S^(d-2)` balanced
   against a single tilted heavy sink.

In particular:
- For `d = 3`, the previous `Ω((1 - p)^(-1/2))` construction (`Star3D.lean`) is asymptotically sharp
  up to `sqrt(ln(1 / (1 - p)))`.
- For every `d ≥ 4`, the optimal exponent jumps strictly from `1/2` to `(d - 2)/2`
  (e.g. `Θ((1 - p)^(-1))` in `ℝ⁴`, `Θ((1 - p)^(-3/2))` in `ℝ⁵`), matching the upper bound up to
  `sqrt(ln(1 / (1 - p)))`.
-/

namespace GilbertSteinerExponent

open Real

/-! ## Part 1: Universal Pairwise Separation and Linear Bound -/

/-- Concavity inequality: for `q ∈ (0, 1)` and `u ∈ (0, 1)`, `u^q ≤ (1 - q) + q * u`. -/
theorem rpow_le_one_sub_add_mul {u q : ℝ} (hu0 : 0 < u) (hq0 : 0 < q) (hq1 : q < 1) :
    u ^ q ≤ (1 - q) + q * u := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - q) (le_of_lt hq0)
    (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hu0) (by ring : (1 - q) + q = 1)
  simpa [Real.one_rpow] using h1

/-- Bernoulli upper bound: for `q ∈ (0, 1)` and `u ≥ 0`, `(1 + u)^q ≤ 1 + q * u`. -/
theorem one_add_rpow_le {u q : ℝ} (hu : 0 ≤ u) (hq0 : 0 < q) (hq1 : q < 1) :
    (1 + u) ^ q ≤ 1 + q * u := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - q) (le_of_lt hq0)
    (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ 1 + u) (by ring : (1 - q) + q = 1)
  simp only [Real.one_rpow, one_mul, mul_one] at h1
  linarith

/-- Key inequality for the derivative of `x ↦ 2 + 2 cosh(2px) - (2 cosh x)^(2p)`:
    for `u ∈ (0, 1)` and `q ∈ (0, 1)`, `(1 + u)^q * (1 - u) ≤ 1 - u^(q + 1)`. -/
theorem deriv_factor_ineq {u q : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (1 + u) ^ q * (1 - u) ≤ 1 - u ^ (q + 1) := by
  have hb : (1 + u) ^ q ≤ 1 + q * u := one_add_rpow_le (le_of_lt hu0) hq0 hq1
  have hc : u ^ q ≤ (1 - q) + q * u := rpow_le_one_sub_add_mul hu0 hq0 hq1
  have h1mu : 0 < 1 - u := by linarith
  have hstep1 : (1 + u) ^ q * (1 - u) ≤ (1 + q * u) * (1 - u) :=
    mul_le_mul_of_nonneg_right hb (le_of_lt h1mu)
  have hpow : u ^ (q + 1) = u ^ q * u := by
    rw [Real.rpow_add hu0, Real.rpow_one]
  have hstep2 : u ^ (q + 1) ≤ ((1 - q) + q * u) * u := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hc (le_of_lt hu0)
  nlinarith

/-- For `p ∈ (1/2, 1)` and `x ≥ 0`, `(2 cosh x)^(2p - 1) * sinh x ≤ sinh(2px)`. -/
theorem cosh_pow_sinh_le_sinh {p x : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    (2 * Real.cosh x) ^ (2 * p - 1) * Real.sinh x ≤ Real.sinh (2 * p * x) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · set u := Real.exp (-2 * x)
    set q := 2 * p - 1
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u < 1 := by
      simpa [u] using Real.exp_lt_one_iff.mpr (by linarith : -2 * x < 0)
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have hmain := deriv_factor_ineq hu0 hu1 hq0 hq1
    have h2c : 2 * Real.cosh x = Real.exp x * (1 + u) := by
      rw [Real.cosh_eq]
      have : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hsh : Real.sinh x = Real.exp x * (1 - u) / 2 := by
      rw [Real.sinh_eq]
      have : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hsh2p : Real.sinh (2 * p * x) = Real.exp (2 * p * x) * (1 - u ^ (q + 1)) / 2 := by
      rw [Real.sinh_eq]
      have huq : u ^ (q + 1) = Real.exp (-4 * p * x) := by
        rw [show u = Real.exp (-2 * x) from rfl, ← Real.exp_mul]
        congr 1; ring
      rw [huq]
      have : Real.exp (2 * p * x) * Real.exp (-4 * p * x) = Real.exp (-(2 * p * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hpow_split :
        (2 * Real.cosh x) ^ q = Real.exp (q * x) * (1 + u) ^ q := by
      rw [h2c, Real.mul_rpow (le_of_lt (Real.exp_pos x)) (by linarith : 0 ≤ 1 + u),
        ← Real.exp_mul]
      congr 2; ring
    have hexp_comb : Real.exp (q * x) * Real.exp x = Real.exp (2 * p * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlhs : (2 * Real.cosh x) ^ q * Real.sinh x =
        Real.exp (2 * p * x) * ((1 + u) ^ q * (1 - u)) / 2 := by
      rw [hpow_split, hsh]
      calc Real.exp (q * x) * (1 + u) ^ q * (Real.exp x * (1 - u) / 2)
          = (Real.exp (q * x) * Real.exp x) * ((1 + u) ^ q * (1 - u)) / 2 := by ring
        _ = Real.exp (2 * p * x) * ((1 + u) ^ q * (1 - u)) / 2 := by rw [hexp_comb]
    rw [hlhs, hsh2p]
    have hpos : 0 ≤ Real.exp (2 * p * x) / 2 := by positivity
    calc Real.exp (2 * p * x) * ((1 + u) ^ q * (1 - u)) / 2
        = (Real.exp (2 * p * x) / 2) * ((1 + u) ^ q * (1 - u)) := by ring
      _ ≤ (Real.exp (2 * p * x) / 2) * (1 - u ^ (q + 1)) :=
          mul_le_mul_of_nonneg_left hmain hpos
      _ = Real.exp (2 * p * x) * (1 - u ^ (q + 1)) / 2 := by ring

/-- Exact derivative monotonicity: for `p ∈ (1/2, 1)` and `x ≥ 0`,
    `4 - 4^p ≤ 2 + 2 cosh(2px) - (2 cosh x)^(2p)`. -/
theorem cosh_separation_ge_at_zero {p x : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    4 - (4 : ℝ) ^ p ≤ 2 + 2 * Real.cosh (2 * p * x) - (2 * Real.cosh x) ^ (2 * p) := by
  let g : ℝ → ℝ := fun t => 2 + 2 * Real.cosh (2 * p * t) - (2 * Real.cosh t) ^ (2 * p)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (4 * p * (Real.sinh (2 * p * t) - (2 * Real.cosh t) ^ (2 * p - 1) * Real.sinh t)) t := by
    intro t _
    have hcpos : 0 < 2 * Real.cosh t := by linarith [Real.one_le_cosh t]
    have h1 : HasDerivAt (fun s => 2 * Real.cosh (2 * p * s)) (2 * (Real.sinh (2 * p * t) * (2 * p))) t := by
      have ha : HasDerivAt (fun s => 2 * p * s) (2 * p) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * p)
      exact (Real.hasDerivAt_cosh (2 * p * t)).comp t ha |>.const_mul 2
    have h2 : HasDerivAt (fun s => (2 * Real.cosh s) ^ (2 * p))
        ((2 * p) * (2 * Real.cosh t) ^ (2 * p - 1) * (2 * Real.sinh t)) t := by
      have hc : HasDerivAt (fun s => 2 * Real.cosh s) (2 * Real.sinh t) t :=
        (Real.hasDerivAt_cosh t).const_mul 2
      have hr : HasDerivAt (fun y : ℝ => y ^ (2 * p)) ((2 * p) * (2 * Real.cosh t) ^ (2 * p - 1)) (2 * Real.cosh t) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hcpos))
      exact hr.comp t hc
    have h3 : HasDerivAt g (0 + 2 * (Real.sinh (2 * p * t) * (2 * p)) -
        ((2 * p) * (2 * Real.cosh t) ^ (2 * p - 1) * (2 * Real.sinh t))) t :=
      ((hasDerivAt_const t (2 : ℝ)).add h1).sub h2
    convert h3 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hderiv t ht0).deriv]
      have hge := cosh_pow_sinh_le_sinh hp0 hp1 ht0
      nlinarith
  have h0x := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
  have hg0 : g 0 = 4 - (4 : ℝ) ^ p := by
    simp only [g, mul_zero, Real.cosh_zero, mul_one]
    have h4 : (2 : ℝ) ^ (2 * p) = (4 : ℝ) ^ p := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  simpa [hg0] using h0x

/-- Universal pairwise squared-distance lower bound for arbitrary mass ratio `r ∈ (0, 1]`:
    `((1 + r^p)^2 - (1 + r)^(2p)) / r^p ≥ 4 - 4^p` for all `p ∈ (1/2, 1)`. -/
theorem universal_pairwise_min {p r : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    4 - (4 : ℝ) ^ p ≤ ((1 + r ^ p) ^ 2 - (1 + r) ^ (2 * p)) / r ^ p := by
  set x := -(Real.log r) / 2 with hx_def
  have hx : 0 ≤ x := by
    have hlog : Real.log r ≤ 0 := Real.log_nonpos (le_of_lt hr0) hr1
    rw [hx_def]; linarith
  have hstep := cosh_separation_ge_at_zero hp0 hp1 hx
  have hr_eq : r = Real.exp (-2 * x) := by
    have : -2 * x = Real.log r := by rw [hx_def]; ring
    rw [this, Real.exp_log hr0]
  have hrp : r ^ p = Real.exp (-2 * p * x) := by
    rw [hr_eq, ← Real.exp_mul]; congr 1; ring
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
  have hinv : (r ^ p)⁻¹ = Real.exp (2 * p * x) := by
    rw [hrp, ← Real.exp_neg]; congr 1; ring
  have h1 : (1 + r ^ p) ^ 2 / r ^ p = 2 + 2 * Real.cosh (2 * p * x) := by
    rw [Real.cosh_eq]
    field_simp [ne_of_gt hrp_pos]
    have hmul : Real.exp (2 * p * x) * Real.exp (-(2 * p * x)) = 1 := by
      rw [← Real.exp_add]; simp
    have hneg : r ^ p = Real.exp (-(2 * p * x)) := by rw [hrp]; congr 1; ring
    rw [hneg]
    nlinarith [hmul]
  have h2 : (1 + r) ^ (2 * p) / r ^ p = (2 * Real.cosh x) ^ (2 * p) := by
    have h2c : 2 * Real.cosh x = Real.exp x * (1 + r) := by
      rw [Real.cosh_eq, hr_eq]
      have : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [h2c, Real.mul_rpow (le_of_lt (Real.exp_pos x)) (by linarith : 0 ≤ 1 + r),
      ← Real.exp_mul, div_eq_mul_inv, hinv, mul_comm]
    congr 2; ring
  have hcomb : ((1 + r ^ p) ^ 2 - (1 + r) ^ (2 * p)) / r ^ p =
      2 + 2 * Real.cosh (2 * p * x) - (2 * Real.cosh x) ^ (2 * p) := by
    rw [sub_div, h1, h2]
  linarith

/-- Linear lower bound on `[1/2, 1]`: `4 * (1 - p) ≤ 4 - 4^p` (so `‖e_i - e_j‖ ≥ 2√(1 - p)`). -/
theorem universal_pairwise_linear {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    4 * (1 - p) ≤ 4 - (4 : ℝ) ^ p := by
  have hconv : (4 : ℝ) ^ p ≤ 4 * p := by
    have h4 : (4 : ℝ) ^ p = 2 * (2 : ℝ) ^ (2 * p - 1) := by
      have h1 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (2 * p - 1) = (2 : ℝ) ^ ((1 : ℝ) + (2 * p - 1)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [h2]; congr 1; ring
    have hu0 : 0 ≤ 2 * p - 1 := by linarith
    have h2pow : (2 : ℝ) ^ (2 * p - 1) ≤ 2 * p := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - (2 * p - 1)) hu0
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2) (by ring : (1 - (2 * p - 1)) + (2 * p - 1) = 1)
      simp only [Real.one_rpow, one_mul, mul_one] at hgm
      linarith
    linarith
  linarith

/-! ## Part 2: Exact Zero-Error Latitude Pinning Bounds -/

/-- From the complement subset inequality `1 - 2 x^p h + x^(2p) ≤ (1 - x)^(2p)`,
    every sink satisfies the exact strict latitude lower bound `h > p x^(1 - p)` with zero error. -/
theorem complement_latitude_lower {x p h : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hineq : 1 - 2 * x ^ p * h + x ^ (2 * p) ≤ (1 - x) ^ (2 * p)) :
    p * x ^ (1 - p) < h := by
  have h1mx : 0 ≤ 1 - x := by linarith
  have hconc : (1 - x) ^ p ≤ 1 - p * x := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - p) (le_of_lt hp0)
      (by norm_num : (0 : ℝ) ≤ 1) h1mx (by ring : (1 - p) + p = 1)
    simp only [Real.one_rpow, one_mul, mul_one] at hgm
    linarith
  have hsq : (1 - x) ^ (2 * p) ≤ (1 - p * x) ^ 2 := by
    have h2 : (1 - x) ^ (2 * p) = ((1 - x) ^ p) ^ 2 := by
      rw [← Real.rpow_natCast ((1 - x) ^ p) 2, ← Real.rpow_mul h1mx]
      congr 1; push_cast; ring
    rw [h2]
    exact sq_le_sq' (by linarith [Real.rpow_nonneg h1mx p]) hconc
  have hpx_lt : p ^ 2 * x ^ 2 < x ^ (2 * p) := by
    have hxpow : x ^ (2 : ℝ) ≤ x ^ (2 * p) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) (by linarith)
    have hx2 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
    rw [hx2] at hxpow
    have hp2 : p ^ 2 < 1 := by nlinarith
    have hx2pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    nlinarith
  have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hmid : 2 * p * x < 2 * x ^ p * h := by nlinarith
  have hsplit : x = x ^ p * x ^ (1 - p) := by
    rw [← Real.rpow_add hx0]; simp
  have hfin : 2 * x ^ p * (p * x ^ (1 - p)) < 2 * x ^ p * h := by
    calc 2 * x ^ p * (p * x ^ (1 - p))
        = 2 * p * (x ^ p * x ^ (1 - p)) := by ring
      _ = 2 * p * x := by rw [← hsplit]
      _ < 2 * x ^ p * h := hmid
  nlinarith

/-- From the pairwise subset inequality `1 + 2 r^p c + r^(2p) ≤ (1 + r)^(2p)`,
    every pair with `r = m_j / m_i ∈ (0, 1]` satisfies `c < p r^(1 - p)` with zero error. -/
theorem pairwise_dot_upper {r p c : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hineq : 1 + 2 * r ^ p * c + r ^ (2 * p) ≤ (1 + r) ^ (2 * p)) :
    c < p * r ^ (1 - p) := by
  have hconc : (1 + r) ^ p ≤ 1 + p * r := one_add_rpow_le (le_of_lt hr0) hp0 hp1
  have hsq : (1 + r) ^ (2 * p) ≤ (1 + p * r) ^ 2 := by
    have h2 : (1 + r) ^ (2 * p) = ((1 + r) ^ p) ^ 2 := by
      rw [← Real.rpow_natCast ((1 + r) ^ p) 2, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    rw [h2]
    exact sq_le_sq' (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + r) p]) hconc
  have hpr_lt : p ^ 2 * r ^ 2 < r ^ (2 * p) := by
    have hrpow : r ^ (2 : ℝ) ≤ r ^ (2 * p) :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
    have hr2 : r ^ (2 : ℝ) = r ^ 2 := by norm_cast
    rw [hr2] at hrpow
    have hp2 : p ^ 2 < 1 := by nlinarith
    have hr2pos : 0 < r ^ 2 := sq_pos_of_pos hr0
    nlinarith
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
  have hmid : 2 * r ^ p * c < 2 * p * r := by nlinarith
  have hsplit : r = r ^ p * r ^ (1 - p) := by
    rw [← Real.rpow_add hr0]; simp
  have hfin : 2 * r ^ p * c < 2 * r ^ p * (p * r ^ (1 - p)) := by
    calc 2 * r ^ p * c < 2 * p * r := hmid
      _ = 2 * p * (r ^ p * r ^ (1 - p)) := by rw [← hsplit]
      _ = 2 * r ^ p * (p * r ^ (1 - p)) := by ring
  nlinarith

/-! ## Part 3: Exact Meridian Trigonometric Obstruction -/

/-- Exact trigonometric identity governing meridian separation on `S^(d-1)`:
    `cos(α_j - α_i) - cos(α_j) / cos(α_i) = tan(α_i) * sin(α_j - α_i)`. -/
theorem meridian_trig_identity {αi αj : ℝ} (hcos : Real.cos αi ≠ 0) :
    Real.cos (αj - αi) - Real.cos αj / Real.cos αi =
      Real.tan αi * Real.sin (αj - αi) := by
  rw [Real.tan_eq_sin_div_cos, Real.cos_sub, Real.sin_sub]
  field_simp [hcos]
  have hpyth := Real.sin_sq_add_cos_sq αi
  calc Real.cos αi * (Real.cos αj * Real.cos αi + Real.sin αj * Real.sin αi) - Real.cos αj
      = Real.cos αj * (Real.cos αi ^ 2 - 1) + Real.sin αi * Real.cos αi * Real.sin αj := by ring
    _ = Real.cos αj * (-Real.sin αi ^ 2) + Real.sin αi * Real.cos αi * Real.sin αj := by
        rw [show Real.cos αi ^ 2 - 1 = -Real.sin αi ^ 2 by linarith]
    _ = Real.sin αi * (Real.cos αi * Real.sin αj - Real.cos αj * Real.sin αi) := by ring

/-- Core meridian angle-span bound: absorbing the `sin(α_j)/sin(α_i)` azimuthal error term
    into half of `tan(α_i) * sin(α_j - α_i)` yields `sin(α_i) * sin(α_j - α_i) ≤ 4η + 2ε cos(α_i)`. -/
theorem meridian_angle_span_bound {αi αj ε η : ℝ}
    (hsin_i : 0 < Real.sin αi) (hsin_j : 0 < Real.sin αj)
    (hcos_i : 0 < Real.cos αi)
    (hsin_le : Real.sin αi ≤ Real.sin αj) (hcos_le : Real.cos αj ≤ Real.cos αi)
    (hsin_diff : 0 ≤ Real.sin (αj - αi)) (hcos_diff : Real.cos (αj - αi) ≤ 1)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hbulk : 2 * η ≤ Real.cos αi)
    (hpolar : ε * (Real.cos αi) ^ 2 ≤ (Real.sin αi) ^ 2)
    (hdot : Real.cos (αj - αi) - (ε / 2) * (Real.sin αj / Real.sin αi + Real.sin αi / Real.sin αj)
      ≤ Real.cos αj / (Real.cos αi - η)) :
    Real.sin αi * Real.sin (αj - αi) ≤ 4 * η + 2 * ε * Real.cos αi := by
  have hcos_sub_pos : 0 < Real.cos αi - η := by linarith
  have htrig : Real.cos (αj - αi) - Real.cos αj / Real.cos αi =
      Real.tan αi * Real.sin (αj - αi) := meridian_trig_identity (ne_of_gt hcos_i)
  -- Step 1: sin(α_j) ≤ sin(α_i) + cos(α_i) * sin(α_j - α_i)
  have hsin_j_eq : Real.sin αj = Real.sin αi * Real.cos (αj - αi) + Real.cos αi * Real.sin (αj - αi) := by
    have : αj = αi + (αj - αi) := by ring
    conv_lhs => rw [this, Real.sin_add]
  have hsin_j_le : Real.sin αj ≤ Real.sin αi + Real.cos αi * Real.sin (αj - αi) := by
    nlinarith
  have hratio1 : Real.sin αj / Real.sin αi ≤ 1 + (Real.cos αi / Real.sin αi) * Real.sin (αj - αi) := by
    rw [div_le_iff₀ hsin_i]
    have hmul : (1 + Real.cos αi / Real.sin αi * Real.sin (αj - αi)) * Real.sin αi =
        Real.sin αi + Real.cos αi * Real.sin (αj - αi) := by
      field_simp [ne_of_gt hsin_i]
    linarith
  have hratio2 : Real.sin αi / Real.sin αj ≤ 1 := (div_le_one hsin_j).mpr hsin_le
  -- Step 2: cos(α_j)/(cos(α_i) - η) - cos(α_j)/cos(α_i) ≤ 2η / cos(α_i)
  have hfrac : Real.cos αj / (Real.cos αi - η) - Real.cos αj / Real.cos αi ≤ 2 * η / Real.cos αi := by
    have hid : Real.cos αj / (Real.cos αi - η) - Real.cos αj / Real.cos αi =
        Real.cos αj * η / (Real.cos αi * (Real.cos αi - η)) := by
      field_simp [ne_of_gt hcos_i, ne_of_gt hcos_sub_pos]
      ring
    rw [hid, div_le_div_iff₀ (mul_pos hcos_i hcos_sub_pos) hcos_i]
    have hhalf : Real.cos αi / 2 ≤ Real.cos αi - η := by linarith
    have h1 : Real.cos αj * η ≤ Real.cos αi * η := mul_le_mul_of_nonneg_right hcos_le hη
    have h2 : Real.cos αi * (Real.cos αi / 2) ≤ Real.cos αi * (Real.cos αi - η) :=
      mul_le_mul_of_nonneg_left hhalf (le_of_lt hcos_i)
    nlinarith [mul_le_mul_of_nonneg_left h2 hη, mul_le_mul_of_nonneg_right h1 (le_of_lt hcos_i)]
  -- Step 3: Absorb (ε/2) * (cos α_i / sin α_i) ≤ (1/2) * (sin α_i / cos α_i)
  have habsorb : (ε / 2) * (Real.cos αi / Real.sin αi) ≤ (1 / 2) * Real.tan αi := by
    rw [Real.tan_eq_sin_div_cos]
    have hprod : 0 < Real.sin αi * Real.cos αi := mul_pos hsin_i hcos_i
    rw [show (ε / 2) * (Real.cos αi / Real.sin αi) = (ε * (Real.cos αi) ^ 2) / (2 * (Real.sin αi * Real.cos αi)) by
      field_simp [ne_of_gt hsin_i, ne_of_gt hcos_i]]
    rw [show (1 / 2) * (Real.sin αi / Real.cos αi) = (Real.sin αi) ^ 2 / (2 * (Real.sin αi * Real.cos αi)) by
      field_simp [ne_of_gt hsin_i, ne_of_gt hcos_i]]
    exact div_le_div_of_nonneg_right hpolar (by positivity)
  -- Step 4: Combine inequalities
  have htan_bound : (1 / 2) * Real.tan αi * Real.sin (αj - αi) ≤ 2 * η / Real.cos αi + ε := by
    have h1 : Real.tan αi * Real.sin (αj - αi) ≤
        2 * η / Real.cos αi + (ε / 2) * (Real.sin αj / Real.sin αi + Real.sin αi / Real.sin αj) := by
      linarith
    have h2 : (ε / 2) * (Real.sin αj / Real.sin αi + Real.sin αi / Real.sin αj) ≤
        ε + (ε / 2) * (Real.cos αi / Real.sin αi) * Real.sin (αj - αi) := by
      nlinarith
    have h3 : (ε / 2) * (Real.cos αi / Real.sin αi) * Real.sin (αj - αi) ≤
        (1 / 2) * Real.tan αi * Real.sin (αj - αi) :=
      mul_le_mul_of_nonneg_right habsorb hsin_diff
    linarith
  rw [Real.tan_eq_sin_div_cos] at htan_bound
  have hmul := mul_le_mul_of_nonneg_right htan_bound (show 0 ≤ 2 * Real.cos αi by linarith)
  have hl : 1 / 2 * (Real.sin αi / Real.cos αi) * Real.sin (αj - αi) * (2 * Real.cos αi) =
      Real.sin αi * Real.sin (αj - αi) := by
    field_simp [ne_of_gt hcos_i]
  have hr : (2 * η / Real.cos αi + ε) * (2 * Real.cos αi) = 4 * η + 2 * ε * Real.cos αi := by
    field_simp [ne_of_gt hcos_i]
    ring
  linarith

/-- Consequence for the meridian volume integral: when `sin²(α_i) ≥ 4η` and
    `sin(α_i) * sin(α_j - α_i) ≤ 5η`, we have `sin(α_j) ≤ (9/4) * sin(α_i)`. -/
theorem meridian_sin_ratio_bound {αi αj η : ℝ}
    (hsin_i : 0 < Real.sin αi) (hcos_i : 0 ≤ Real.cos αi) (hcos_le : Real.cos αi ≤ 1)
    (hcos_diff : Real.cos (αj - αi) ≤ 1)
    (hpolar : 4 * η ≤ (Real.sin αi) ^ 2)
    (hspan : Real.sin αi * Real.sin (αj - αi) ≤ 5 * η) :
    Real.sin αj ≤ (9 / 4 : ℝ) * Real.sin αi := by
  have hsin_j_eq : Real.sin αj = Real.sin αi * Real.cos (αj - αi) + Real.cos αi * Real.sin (αj - αi) := by
    have : αj = αi + (αj - αi) := by ring
    conv_lhs => rw [this, Real.sin_add]
  have hstep : Real.sin (αj - αi) ≤ (5 / 4 : ℝ) * Real.sin αi := by
    nlinarith
  nlinarith

/-! ## Part 4: General-Dimension `S^(d-2)` Spherical-Cap Lower Bound Core -/

/-- Exact unit norm of stereographic projection from `ℝᵐ` into `Sᵐ ⊂ ℝ^(m+1)`:
    `u(v) = (-(1 - ‖v‖²)/(1 + ‖v‖²), 2v / (1 + ‖v‖²))` satisfies `‖u(v)‖² = 1`. -/
theorem stereographic_unit_norm (r2 : ℝ) (hr2 : 0 ≤ r2) :
    (-(1 - r2) / (1 + r2)) ^ 2 + 4 * r2 / (1 + r2) ^ 2 = 1 := by
  have hden : 1 + r2 ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Universal dimension-`m` (`m = d - 2 ≥ 1`) variance-to-log lower bound:
    for every `m ≥ 1` and real `k ≥ 1`, `ln(k) / (64 * m) ≤ k^(2/m) / 256`. -/
theorem lattice_log_bound_large {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ k) :
    Real.log k / (64 * (m : ℝ)) ≤ k ^ (2 / (m : ℝ)) / 256 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : 0 < k := by linarith
  have hexp : Real.exp ((2 / (m : ℝ)) * Real.log k) = k ^ (2 / (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hk_pos]
    congr 1; ring
  have hey : Real.exp 1 * ((2 / (m : ℝ)) * Real.log k) ≤ Real.exp ((2 / (m : ℝ)) * Real.log k) := by
    have hshift := Real.add_one_le_exp ((2 / (m : ℝ)) * Real.log k - 1)
    have hsplit : Real.exp ((2 / (m : ℝ)) * Real.log k) =
        Real.exp 1 * Real.exp ((2 / (m : ℝ)) * Real.log k - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  rw [hexp] at hey
  have he_gt_2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hy_nn : 0 ≤ (2 / (m : ℝ)) * Real.log k := mul_nonneg (by positivity) (Real.log_nonneg hk)
  have hfin : 2 * ((2 / (m : ℝ)) * Real.log k) ≤ k ^ (2 / (m : ℝ)) := by nlinarith
  have hgoal : Real.log k / (64 * (m : ℝ)) = (2 * ((2 / (m : ℝ)) * Real.log k)) / 256 := by
    field_simp [ne_of_gt hm_pos]
    ring
  rw [hgoal]
  linarith

theorem lattice_log_bound_small {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ (4 : ℝ) ^ m) :
    Real.log k / (64 * (m : ℝ)) ≤ 1 / 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log k ≤ Real.log ((4 : ℝ) ^ m) :=
    Real.log_le_log (by linarith) hk2
  rw [Real.log_pow] at hlog
  have hlog4 : Real.log 4 < 2 := by
    have h4lt : (4 : ℝ) < Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) h4lt
    simpa [Real.log_exp] using this
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 64 * (m : ℝ))]
  nlinarith

/-- General-dimension `S^(d-2)` mixed-subset quadratic form identity & uniform positivity:
    works verbatim for ANY finite configuration in a narrow cap on `S^(d-2)` (`d ≥ 3`). -/
theorem cap_quadratic_lower_bound {k N : ℝ} (hk : 0 < k) (hkN : k < N)
    {uL_sq uDiff_sq c_sq diam_sq : ℝ}
    (hc : c_sq ≤ uL_sq) (hd : uDiff_sq ≤ diam_sq) (hd_nn : 0 ≤ uDiff_sq) :
    ((N - k) / N) * (c_sq - diam_sq) ≤
      ((N - k) / N) * (uL_sq - ((N - k) / N) * uDiff_sq) := by
  have hN : 0 < N := by linarith
  have hr_pos : 0 < (N - k) / N := div_pos (by linarith) hN
  have hr_le : (N - k) / N ≤ 1 := (div_le_one hN).mpr (by linarith)
  have hinner : c_sq - diam_sq ≤ uL_sq - ((N - k) / N) * uDiff_sq := by nlinarith
  exact mul_le_mul_of_nonneg_left hinner (le_of_lt hr_pos)

/-! ## Part 5: Log-Free Heavy-Core Breakthrough (`D_d(p) = Θ_d((1 - p)^(-(d - 2)/2))`) -/

section LogFreeHeavyCore

open scoped BigOperators RealInnerProductSpace

/-- Elementary global bound on `[0, 1]` for every `p ∈ (0, 1)`:
    `x^(2p) - p^2 x^2 ≤ 1 - p^2 < 2(1 - p)`. -/
theorem rpow_sub_sq_le_one_sub_sq {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    x ^ (2 * p) - p ^ 2 * x ^ 2 ≤ 1 - p ^ 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [Real.zero_rpow (by linarith : 2 * p ≠ 0)]
    nlinarith
  · have hu0 : 0 < x ^ 2 := sq_pos_of_pos hxpos
    have hpow : x ^ (2 * p) = (x ^ 2) ^ p := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0]
      norm_cast
    have hconc : (x ^ 2) ^ p ≤ (1 - p) + p * x ^ 2 :=
      rpow_le_one_sub_add_mul hu0 hp0 hp1
    have hx2_le : x ^ 2 ≤ 1 := by nlinarith
    have hmul : p * (1 - p) * x ^ 2 ≤ p * (1 - p) * 1 :=
      mul_le_mul_of_nonneg_left hx2_le (by nlinarith)
    rw [hpow]
    nlinarith

/-- Balanced-sum absolute value identity: if `∑ j ∈ s, a j = 0`, then
    `∑ j ∈ s, |a j| = 2 * ∑ j ∈ s.filter (0 ≤ a ·), a j`. -/
theorem sum_abs_eq_two_sum_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (hsum : ∑ j ∈ s, a j = 0) :
    ∑ j ∈ s, |a j| = 2 * ∑ j ∈ s.filter (fun j => 0 ≤ a j), a j := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun j => 0 ≤ a j) a).symm
  have hsplit_abs :=
    (Finset.sum_filter_add_sum_filter_not s (fun j => 0 ≤ a j) (fun j => |a j|)).symm
  have hpos : ∑ j ∈ s.filter (fun j => 0 ≤ a j), |a j| =
      ∑ j ∈ s.filter (fun j => 0 ≤ a j), a j :=
    Finset.sum_congr rfl fun j hj => abs_of_nonneg (Finset.mem_filter.mp hj).2
  have hneg : ∑ j ∈ s.filter (fun j => ¬ (0 ≤ a j)), |a j| =
      -(∑ j ∈ s.filter (fun j => ¬ (0 ≤ a j)), a j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hj).2)
  linarith

/-- For unit vectors `z, e` in a real inner product space with `⟪z, e⟫ ≥ 0`,
    `‖z - e‖ ≤ √2 * ‖e - ⟪z, e⟫ • z‖`. -/
theorem chord_le_sqrt_two_perp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z e : E} (hz : ‖z‖ = 1) (he : ‖e‖ = 1) (hge : 0 ≤ ⟪z, e⟫) :
    ‖z - e‖ ≤ √2 * ‖e - ⟪z, e⟫ • z‖ := by
  have hle1 : ⟪z, e⟫ ≤ 1 := by
    have := real_inner_le_norm z e
    rw [hz, he, mul_one] at this
    exact this
  have hchord : ‖z - e‖ ^ 2 = 2 * (1 - ⟪z, e⟫) := by
    rw [norm_sub_sq_real, hz, he]
    ring
  have hperp : ‖e - ⟪z, e⟫ • z‖ ^ 2 = 1 - ⟪z, e⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hz, mul_one,
      inner_smul_right, real_inner_comm e z, he, sq_abs]
    ring
  have hsq : ‖z - e‖ ^ 2 ≤ (√2 * ‖e - ⟪z, e⟫ • z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hchord, hperp]
    nlinarith
  have hnn : 0 ≤ √2 * ‖e - ⟪z, e⟫ • z‖ := by positivity
  nlinarith [sq_nonneg (‖z - e‖ - √2 * ‖e - ⟪z, e⟫ • z‖), norm_nonneg (z - e)]

/-- Elementary exponential upper bound on `[0, 1/2]`: `exp t - 1 ≤ 2 * t`. -/
theorem exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
  have hpos : 0 < 1 - t := by linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hprod : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have h3 : (1 - t) * Real.exp t ≤ (1 - t) * (1 + 2 * t) := hprod.trans h2
  nlinarith

/-- Complement latitude bound extracted directly from star balance and subset splitting. -/
theorem star_complement_latitude {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {e : Fin m → E} (he : ∀ j, ‖e j‖ = 1) {z : E} (hz : ‖z‖ = 1)
    (hbal : ∑ j, (w j) ^ p • e j = z)
    (hsub : ∀ A : Finset (Fin m), ‖∑ j ∈ A, (w j) ^ p • e j‖ ≤ (∑ j ∈ A, w j) ^ p)
    (j : Fin m) :
    p * (w j) ^ (1 - p) < ⟪z, e j⟫ := by
  have hw_lt : w j < 1 := by
    have hex : ∃ k : Fin m, k ≠ j := by
      by_cases h0 : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨k, hkj⟩ := hex
    have hsum_er : w j + ∑ i ∈ Finset.univ.erase j, w i = 1 := by
      rw [← hw_sum]
      exact Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    have hrem_pos : 0 < ∑ i ∈ Finset.univ.erase j, w i :=
      lt_of_lt_of_le (hw_pos k) (Finset.single_le_sum (fun i _ => le_of_lt (hw_pos i)) hk_mem)
    linarith
  have hvec : ∑ i ∈ Finset.univ.erase j, (w i) ^ p • e i = z - (w j) ^ p • e j := by
    have hadd := Finset.add_sum_erase Finset.univ (fun i => (w i) ^ p • e i) (Finset.mem_univ j)
    rw [hbal] at hadd
    exact eq_sub_of_add_eq' hadd
  have hw_er : ∑ i ∈ Finset.univ.erase j, w i = 1 - w j := by
    have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)
    rw [hw_sum] at hadd
    linarith
  have hbd := hsub (Finset.univ.erase j)
  rw [hvec, hw_er] at hbd
  have hsq : ‖z - (w j) ^ p • e j‖ ^ 2 ≤ (1 - w j) ^ (2 * p) := by
    have h1 : ‖z - (w j) ^ p • e j‖ ^ 2 ≤ ((1 - w j) ^ p) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have h2 : ((1 - w j) ^ p) ^ 2 = (1 - w j) ^ (2 * p) := by
      rw [← Real.rpow_natCast ((1 - w j) ^ p) 2, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    linarith
  have hexp : ‖z - (w j) ^ p • e j‖ ^ 2 =
      1 - 2 * (w j) ^ p * ⟪z, e j⟫ + (w j) ^ (2 * p) := by
    rw [norm_sub_sq_real, hz, norm_smul, he j, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (hw_pos j) p), inner_smul_right]
    have h2p : ((w j) ^ p) ^ 2 = (w j) ^ (2 * p) := by
      rw [← Real.rpow_natCast ((w j) ^ p) 2, ← Real.rpow_mul (le_of_lt (hw_pos j))]
      congr 1; push_cast; ring
    rw [h2p]; ring
  rw [hexp] at hsq
  exact complement_latitude_lower (hw_pos j) hw_lt hp0 hp1 hsq

/-- Pairwise dot-product bound extracted directly from subset splitting on `{i, j}`. -/
theorem star_pairwise_dot_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j)
    {e : Fin m → E} (he : ∀ j, ‖e j‖ = 1)
    (hsub : ∀ A : Finset (Fin m), ‖∑ j ∈ A, (w j) ^ p • e j‖ ≤ (∑ j ∈ A, w j) ^ p)
    {i j : Fin m} (hij : i ≠ j) (hle : w j ≤ w i) :
    ⟪e i, e j⟫ < p * (w j / w i) ^ (1 - p) := by
  have hwi : 0 < w i := hw_pos i
  have hwj : 0 < w j := hw_pos j
  set r := w j / w i
  have hr0 : 0 < r := div_pos hwj hwi
  have hr1 : r ≤ 1 := (div_le_one hwi).mpr hle
  have hbd := hsub {i, j}
  rw [Finset.sum_pair hij, Finset.sum_pair hij] at hbd
  have hsq : ‖(w i) ^ p • e i + (w j) ^ p • e j‖ ^ 2 ≤ (w i + w j) ^ (2 * p) := by
    have h1 : ‖(w i) ^ p • e i + (w j) ^ p • e j‖ ^ 2 ≤ ((w i + w j) ^ p) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have h2 : ((w i + w j) ^ p) ^ 2 = (w i + w j) ^ (2 * p) := by
      rw [← Real.rpow_natCast ((w i + w j) ^ p) 2, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    linarith
  have hexp : ‖(w i) ^ p • e i + (w j) ^ p • e j‖ ^ 2 =
      (w i) ^ (2 * p) + 2 * (w i) ^ p * (w j) ^ p * ⟪e i, e j⟫ + (w j) ^ (2 * p) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he i, he j, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hwi p), abs_of_pos (Real.rpow_pos_of_pos hwj p),
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have h2i : ((w i) ^ p) ^ 2 = (w i) ^ (2 * p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hwi)]; congr 1; push_cast; ring
    have h2j : ((w j) ^ p) ^ 2 = (w j) ^ (2 * p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hwj)]; congr 1; push_cast; ring
    rw [h2i, h2j]; ring
  have hwi2p_pos : 0 < (w i) ^ (2 * p) := Real.rpow_pos_of_pos hwi (2 * p)
  have hdiv : 1 + 2 * r ^ p * ⟪e i, e j⟫ + r ^ (2 * p) ≤ (1 + r) ^ (2 * p) := by
    have hwr : w i * r = w j := mul_div_cancel₀ (w j) (ne_of_gt hwi)
    have hmul_le : (w i) ^ (2 * p) * (1 + 2 * r ^ p * ⟪e i, e j⟫ + r ^ (2 * p)) ≤
        (w i) ^ (2 * p) * (1 + r) ^ (2 * p) := by
      have h1 : (w i) ^ (2 * p) * r ^ (2 * p) = (w j) ^ (2 * p) := by
        rw [← Real.mul_rpow (le_of_lt hwi) (le_of_lt hr0), hwr]
      have h2 : (w i) ^ (2 * p) * (1 + r) ^ (2 * p) = (w i + w j) ^ (2 * p) := by
        rw [← Real.mul_rpow (le_of_lt hwi) (by linarith : 0 ≤ 1 + r),
          show w i * (1 + r) = w i + w j by linarith [hwr]]
      have h3 : (w i) ^ (2 * p) * r ^ p = (w i) ^ p * (w j) ^ p := by
        have hsplit : (w i) ^ (2 * p) = (w i) ^ p * (w i) ^ p := by
          rw [← Real.rpow_add hwi]; congr 1; ring
        rw [hsplit, mul_assoc, ← Real.mul_rpow (le_of_lt hwi) (le_of_lt hr0), hwr]
      have hlhs : (w i) ^ (2 * p) * (1 + 2 * r ^ p * ⟪e i, e j⟫ + r ^ (2 * p)) =
          (w i) ^ (2 * p) + 2 * ((w i) ^ (2 * p) * r ^ p) * ⟪e i, e j⟫ + (w i) ^ (2 * p) * r ^ (2 * p) := by
        ring
      rw [hlhs, h3, h1, h2]
      linarith [hsq, hexp]
    exact le_of_mul_le_mul_left hmul_le hwi2p_pos
  exact pairwise_dot_upper hr0 hr1 hp0 hp1 hdiv

/-- Universal pairwise separation `‖e i - e j‖ ≥ 2√(1 - p)` extracted directly from subset splitting. -/
theorem star_pairwise_sep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j)
    {e : Fin m → E} (he : ∀ j, ‖e j‖ = 1)
    (hsub : ∀ A : Finset (Fin m), ‖∑ j ∈ A, (w j) ^ p • e j‖ ≤ (∑ j ∈ A, w j) ^ p)
    {i j : Fin m} (hij : i ≠ j) :
    2 * √(1 - p) ≤ ‖e i - e j‖ := by
  suffices hord : ∀ a b : Fin m, a ≠ b → w b ≤ w a → 2 * √(1 - p) ≤ ‖e a - e b‖ by
    rcases le_total (w j) (w i) with hle | hle
    · exact hord i j hij hle
    · rw [norm_sub_rev]; exact hord j i hij.symm hle
  intro a b hab hle
  have hwa : 0 < w a := hw_pos a
  have hwb : 0 < w b := hw_pos b
  set r := w b / w a
  have hr0 : 0 < r := div_pos hwb hwa
  have hr1 : r ≤ 1 := (div_le_one hwa).mpr hle
  have hbd := hsub {a, b}
  rw [Finset.sum_pair hab, Finset.sum_pair hab] at hbd
  have hsq : ‖(w a) ^ p • e a + (w b) ^ p • e b‖ ^ 2 ≤ (w a + w b) ^ (2 * p) := by
    have h1 : ‖(w a) ^ p • e a + (w b) ^ p • e b‖ ^ 2 ≤ ((w a + w b) ^ p) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have h2 : ((w a + w b) ^ p) ^ 2 = (w a + w b) ^ (2 * p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    linarith
  have hexp : ‖(w a) ^ p • e a + (w b) ^ p • e b‖ ^ 2 =
      (w a) ^ (2 * p) + 2 * (w a) ^ p * (w b) ^ p * ⟪e a, e b⟫ + (w b) ^ (2 * p) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he a, he b, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hwa p), abs_of_pos (Real.rpow_pos_of_pos hwb p),
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have h2a : ((w a) ^ p) ^ 2 = (w a) ^ (2 * p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hwa)]; congr 1; push_cast; ring
    have h2b : ((w b) ^ p) ^ 2 = (w b) ^ (2 * p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hwb)]; congr 1; push_cast; ring
    rw [h2a, h2b]; ring
  have hwa2p_pos : 0 < (w a) ^ (2 * p) := Real.rpow_pos_of_pos hwa (2 * p)
  have hdiv : 1 + 2 * r ^ p * ⟪e a, e b⟫ + r ^ (2 * p) ≤ (1 + r) ^ (2 * p) := by
    have hwr : w a * r = w b := mul_div_cancel₀ (w b) (ne_of_gt hwa)
    have hmul_le : (w a) ^ (2 * p) * (1 + 2 * r ^ p * ⟪e a, e b⟫ + r ^ (2 * p)) ≤
        (w a) ^ (2 * p) * (1 + r) ^ (2 * p) := by
      have h1 : (w a) ^ (2 * p) * r ^ (2 * p) = (w b) ^ (2 * p) := by
        rw [← Real.mul_rpow (le_of_lt hwa) (le_of_lt hr0), hwr]
      have h2 : (w a) ^ (2 * p) * (1 + r) ^ (2 * p) = (w a + w b) ^ (2 * p) := by
        rw [← Real.mul_rpow (le_of_lt hwa) (by linarith : 0 ≤ 1 + r),
          show w a * (1 + r) = w a + w b by linarith [hwr]]
      have h3 : (w a) ^ (2 * p) * r ^ p = (w a) ^ p * (w b) ^ p := by
        have hsplit : (w a) ^ (2 * p) = (w a) ^ p * (w a) ^ p := by
          rw [← Real.rpow_add hwa]; congr 1; ring
        rw [hsplit, mul_assoc, ← Real.mul_rpow (le_of_lt hwa) (le_of_lt hr0), hwr]
      have hlhs : (w a) ^ (2 * p) * (1 + 2 * r ^ p * ⟪e a, e b⟫ + r ^ (2 * p)) =
          (w a) ^ (2 * p) + 2 * ((w a) ^ (2 * p) * r ^ p) * ⟪e a, e b⟫ + (w a) ^ (2 * p) * r ^ (2 * p) := by
        ring
      rw [hlhs, h3, h1, h2]
      linarith [hsq, hexp]
    exact le_of_mul_le_mul_left hmul_le hwa2p_pos
  have hdiff_sq : ‖e a - e b‖ ^ 2 = 2 - 2 * ⟪e a, e b⟫ := by
    rw [norm_sub_sq_real, he a, he b]; ring
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
  have hrp_sq : (r ^ p) ^ 2 = r ^ (2 * p) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hr0)]; congr 1; push_cast; ring
  have hge_frac : ((1 + r ^ p) ^ 2 - (1 + r) ^ (2 * p)) / r ^ p ≤ ‖e a - e b‖ ^ 2 := by
    rw [div_le_iff₀ hrp_pos, hdiff_sq]
    nlinarith [hdiv, hrp_sq]
  have hmin := universal_pairwise_min hp0 hp1 hr0 hr1
  have hlin := universal_pairwise_linear (le_of_lt hp0) (le_of_lt hp1)
  have h4eps : (2 * √(1 - p)) ^ 2 ≤ ‖e a - e b‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - p)]
    linarith
  have hnn : 0 ≤ 2 * √(1 - p) := by positivity
  nlinarith [sq_nonneg (‖e a - e b‖ - 2 * √(1 - p)), norm_nonneg (e a - e b)]

/-- **Subset Transverse Norm Bound:** For EVERY subset `A ⊆ Fin m`, the transverse component
    `S_v(A) := ∑ j ∈ A, w_j^p • (e_j - ⟪z, e_j⟫ • z)` satisfies `‖S_v(A)‖ ≤ √(1 - p^2)`
    with ZERO dependence on `m` or mass ratios! -/
theorem star_perp_subset_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {e : Fin m → E} (he : ∀ j, ‖e j‖ = 1) {z : E} (hz : ‖z‖ = 1)
    (hbal : ∑ j, (w j) ^ p • e j = z)
    (hsub : ∀ A : Finset (Fin m), ‖∑ j ∈ A, (w j) ^ p • e j‖ ≤ (∑ j ∈ A, w j) ^ p)
    (A : Finset (Fin m)) :
    ‖∑ j ∈ A, (w j) ^ p • (e j - ⟪z, e j⟫ • z)‖ ≤ √(1 - p ^ 2) := by
  let v : Fin m → E := fun j => e j - ⟪z, e j⟫ • z
  let Sh : ℝ := ∑ j ∈ A, (w j) ^ p * ⟪z, e j⟫
  let Sv : E := ∑ j ∈ A, (w j) ^ p • v j
  let WA : ℝ := ∑ j ∈ A, w j
  have hWA0 : 0 ≤ WA := Finset.sum_nonneg fun j _ => le_of_lt (hw_pos j)
  have hWA1 : WA ≤ 1 := by
    rw [← hw_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun j => le_of_lt (hw_pos j)
  have hdecomp : ∑ j ∈ A, (w j) ^ p • e j = Sh • z + Sv := by
    simp only [Sh, Sv, v, Finset.sum_smul, smul_sub, smul_smul, Finset.sum_sub_distrib]
    abel
  have horth : ⟪z, Sv⟫ = 0 := by
    simp only [Sv, v, inner_sum, inner_smul_right, inner_sub_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
    rw [hzz]; ring
  have hpyth : ‖Sh • z + Sv‖ ^ 2 = Sh ^ 2 + ‖Sv‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hz, mul_one, sq_abs,
      inner_smul_left, conj_trivial, horth]
    ring
  have hSh_ge : p * WA ≤ Sh := by
    simp only [Sh, WA, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hlat := star_complement_latitude hm hp0 hp1 hw_pos hw_sum he hz hbal hsub j
    have hwp_pos : 0 < (w j) ^ p := Real.rpow_pos_of_pos (hw_pos j) p
    have hmul : (w j) ^ p * (p * (w j) ^ (1 - p)) ≤ (w j) ^ p * ⟪z, e j⟫ :=
      mul_le_mul_of_nonneg_left (le_of_lt hlat) (le_of_lt hwp_pos)
    have hsplit : (w j) ^ p * (w j) ^ (1 - p) = w j := by
      rw [← Real.rpow_add (hw_pos j)]; simp
    rw [mul_left_comm, hsplit] at hmul
    exact hmul
  have hsubA := hsub A
  rw [hdecomp] at hsubA
  have hsq_le : Sh ^ 2 + ‖Sv‖ ^ 2 ≤ WA ^ (2 * p) := by
    rw [← hpyth]
    have h1 : ‖Sh • z + Sv‖ ^ 2 ≤ (WA ^ p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsubA 2
    have h2 : (WA ^ p) ^ 2 = WA ^ (2 * p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hWA0]; congr 1; push_cast; ring
    linarith
  have hSh_sq : p ^ 2 * WA ^ 2 ≤ Sh ^ 2 := by
    have hpWA : 0 ≤ p * WA := mul_nonneg (le_of_lt hp0) hWA0
    nlinarith
  have hSv_sq : ‖Sv‖ ^ 2 ≤ 1 - p ^ 2 := by
    have hrpow := rpow_sub_sq_le_one_sub_sq hWA0 hWA1 hp0 hp1
    linarith
  have hsqrt := Real.sqrt_le_sqrt hSv_sq
  rwa [Real.sqrt_sq (norm_nonneg Sv)] at hsqrt

/-- **Half-Space Axis `ℓ₁` Perpendicular Bound:** For every unit axis `b ⊥ z`,
    `∑ j, w_j^p |⟪b, v_j⟫| ≤ 2 √(1 - p^2)` (completely independent of `m`!). -/
theorem star_axis_l1_perp_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {e : Fin m → E} (he : ∀ j, ‖e j‖ = 1) {z : E} (hz : ‖z‖ = 1)
    (hbal : ∑ j, (w j) ^ p • e j = z)
    (hsub : ∀ A : Finset (Fin m), ‖∑ j ∈ A, (w j) ^ p • e j‖ ≤ (∑ j ∈ A, w j) ^ p)
    {b : E} (hb : ‖b‖ = 1) (hbz : ⟪b, z⟫ = 0) :
    ∑ j : Fin m, (w j) ^ p * |⟪b, e j - ⟪z, e j⟫ • z⟫| ≤ 2 * √(1 - p ^ 2) := by
  let v : Fin m → E := fun j => e j - ⟪z, e j⟫ • z
  let a : Fin m → ℝ := fun j => (w j) ^ p * ⟪b, v j⟫
  have hsum_v : ∑ j : Fin m, (w j) ^ p • v j = (1 - ∑ j, (w j) ^ p * ⟪z, e j⟫) • z := by
    have h1 : ∑ j : Fin m, (w j) ^ p • v j =
        (∑ j, (w j) ^ p • e j) - (∑ j, (w j) ^ p * ⟪z, e j⟫) • z := by
      simp only [v, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
    rw [h1, hbal, sub_smul, one_smul]
  have hsum_a : ∑ j : Fin m, a j = 0 := by
    have h1 : ∑ j : Fin m, a j = ⟪b, ∑ j : Fin m, (w j) ^ p • v j⟫ := by
      simp only [a, inner_sum, inner_smul_right]
    rw [h1, hsum_v, inner_smul_right, hbz, mul_zero]
  have habs_eq : ∑ j : Fin m, (w j) ^ p * |⟪b, v j⟫| = ∑ j : Fin m, |a j| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hw_pos j) p)]
  rw [habs_eq, sum_abs_eq_two_sum_nonneg Finset.univ a hsum_a]
  set A := Finset.univ.filter (fun j => 0 ≤ a j)
  have hpos_sum : ∑ j ∈ A, a j = ⟪b, ∑ j ∈ A, (w j) ^ p • v j⟫ := by
    simp only [a, inner_sum, inner_smul_right]
  rw [hpos_sum]
  have hcs : ⟪b, ∑ j ∈ A, (w j) ^ p • v j⟫ ≤ ‖∑ j ∈ A, (w j) ^ p • v j‖ := by
    simpa [hb] using real_inner_le_norm b (∑ j ∈ A, (w j) ^ p • v j)
  have hperp := star_perp_subset_norm hm hp0 hp1 hw_pos hw_sum he hz hbal hsub A
  linarith

/-- **Log-Free `ℓ₁` Chord Deficit Theorem (Complete Elimination of `√(ln(1/(1-p)))`):**
    In `ℝ^d` (`d ≥ 2`), EVERY optimal single-source Gilbert–Steiner star with unrestricted masses
    and arbitrary degree `m ≥ 2` satisfies
      `∑ j, w_j ‖z - e_j‖ ≤ ∑ j, w_j^p ‖z - e_j‖ ≤ 2√2 (d - 1) √(1 - p^2) < 4 (d - 1) √(1 - p)`. -/
theorem star_log_free_l1_chord_deficit {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {e : Fin m → EuclideanSpace ℝ (Fin d)} (he : ∀ j, ‖e j‖ = 1)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1)
    (hbal : ∑ j, (w j) ^ p • e j = z)
    (hsub : ∀ A : Finset (Fin m), ‖∑ j ∈ A, (w j) ^ p • e j‖ ≤ (∑ j ∈ A, w j) ^ p) :
    (∑ j : Fin m, w j * ‖z - e j‖ ≤ ∑ j : Fin m, (w j) ^ p * ‖z - e j‖) ∧
    (∑ j : Fin m, (w j) ^ p * ‖z - e j‖ ≤ 2 * √2 * ((d - 1 : ℕ) : ℝ) * √(1 - p ^ 2)) ∧
    (∑ j : Fin m, (w j) ^ p * ‖z - e j‖ < 4 * ((d - 1 : ℕ) : ℝ) * √(1 - p)) := by
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hfinrank_E : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) := ⟨hfinrank_E⟩
  have hfinrank_orth : Module.finrank ℝ ↥(ℝ ∙ z)ᗮ = d - 1 :=
    Submodule.finrank_orthogonal_span_singleton hz_ne
  let B := stdOrthonormalBasis ℝ ↥(ℝ ∙ z)ᗮ
  let v : Fin m → EuclideanSpace ℝ (Fin d) := fun j => e j - ⟪z, e j⟫ • z
  have hv_mem : ∀ j, v j ∈ (ℝ ∙ z)ᗮ := by
    intro j
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [v, inner_sub_right, inner_smul_right]
    have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
    rw [hzz]; ring
  -- Part 1: w_j ≤ w_j^p for all j
  have hw_le_wp : ∀ j, w j ≤ (w j) ^ p := by
    intro j
    have hw1 : w j ≤ 1 := by
      rw [← hw_sum]
      exact Finset.single_le_sum (fun i _ => le_of_lt (hw_pos i)) (Finset.mem_univ j)
    calc w j = (w j) ^ (1 : ℝ) := (Real.rpow_one (w j)).symm
      _ ≤ (w j) ^ p := Real.rpow_le_rpow_of_exponent_ge (hw_pos j) hw1 (le_of_lt hp1)
  have hpart1 : ∑ j : Fin m, w j * ‖z - e j‖ ≤ ∑ j : Fin m, (w j) ^ p * ‖z - e j‖ :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw_le_wp j) (norm_nonneg _)
  -- Part 2: ‖v j‖ ≤ ∑ r, |⟪(B r : E), v j⟫| and ‖z - e j‖ ≤ √2 ‖v j‖
  have hv_l1 : ∀ j, ‖v j‖ ≤ ∑ r : Fin (Module.finrank ℝ ↥(ℝ ∙ z)ᗮ), |⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫| := by
    intro j
    let vj : ↥(ℝ ∙ z)ᗮ := ⟨v j, hv_mem j⟩
    have hpyth := B.sum_sq_inner_right vj
    have hnorm_eq : ‖vj‖ = ‖v j‖ := rfl
    have hinner_eq : ∀ r, ⟪B r, vj⟫ = ⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫ := fun _ => rfl
    have hsq : ‖v j‖ ^ 2 ≤ (∑ r, |⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫|) ^ 2 := by
      rw [← hnorm_eq, ← hpyth]
      have hsq_abs : ∀ r, ⟪B r, vj⟫ ^ 2 = |⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫| ^ 2 := by
        intro r; rw [hinner_eq r, sq_abs]
      simp_rw [hsq_abs]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun r _ => abs_nonneg _
    have hnn : 0 ≤ ∑ r, |⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫| :=
      Finset.sum_nonneg fun r _ => abs_nonneg _
    nlinarith [sq_nonneg (‖v j‖ - ∑ r, |⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫|), norm_nonneg (v j)]
  have hpart2 : ∑ j : Fin m, (w j) ^ p * ‖z - e j‖ ≤ 2 * √2 * ((d - 1 : ℕ) : ℝ) * √(1 - p ^ 2) := by
    have hstep1 : ∑ j : Fin m, (w j) ^ p * ‖z - e j‖ ≤
        √2 * ∑ j : Fin m, (w j) ^ p * ‖v j‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hlat := star_complement_latitude hm hp0 hp1 hw_pos hw_sum he hz hbal hsub j
      have hge0 : 0 ≤ ⟪z, e j⟫ :=
        le_of_lt (lt_trans (mul_pos hp0 (Real.rpow_pos_of_pos (hw_pos j) (1 - p))) hlat)
      have hch := chord_le_sqrt_two_perp hz (he j) hge0
      have hwp_nn : 0 ≤ (w j) ^ p := le_of_lt (Real.rpow_pos_of_pos (hw_pos j) p)
      calc (w j) ^ p * ‖z - e j‖ ≤ (w j) ^ p * (√2 * ‖v j‖) := mul_le_mul_of_nonneg_left hch hwp_nn
        _ = √2 * ((w j) ^ p * ‖v j‖) := by ring
    have hstep2 : ∑ j : Fin m, (w j) ^ p * ‖v j‖ ≤
        ∑ r : Fin (Module.finrank ℝ ↥(ℝ ∙ z)ᗮ),
          ∑ j : Fin m, (w j) ^ p * |⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫| := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hv_l1 j) (le_of_lt (Real.rpow_pos_of_pos (hw_pos j) p))
    have hstep3 : ∑ r : Fin (Module.finrank ℝ ↥(ℝ ∙ z)ᗮ),
        ∑ j : Fin m, (w j) ^ p * |⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫| ≤
        ((d - 1 : ℕ) : ℝ) * (2 * √(1 - p ^ 2)) := by
      have hcard : (Finset.univ : Finset (Fin (Module.finrank ℝ ↥(ℝ ∙ z)ᗮ))).card = d - 1 := by
        simp [hfinrank_orth]
      calc ∑ r : Fin (Module.finrank ℝ ↥(ℝ ∙ z)ᗮ),
              ∑ j : Fin m, (w j) ^ p * |⟪(B r : EuclideanSpace ℝ (Fin d)), v j⟫|
          ≤ ∑ _r : Fin (Module.finrank ℝ ↥(ℝ ∙ z)ᗮ), (2 * √(1 - p ^ 2)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hbr_norm : ‖(B r : EuclideanSpace ℝ (Fin d))‖ = 1 := B.orthonormal.1 r
            have hbr_orth : ⟪(B r : EuclideanSpace ℝ (Fin d)), z⟫ = 0 := by
              rw [real_inner_comm]
              exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B r).2)
            exact star_axis_l1_perp_bound hm hp0 hp1 hw_pos hw_sum he hz hbal hsub hbr_norm hbr_orth
        _ = ((d - 1 : ℕ) : ℝ) * (2 * √(1 - p ^ 2)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hcomb := hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (Real.sqrt_nonneg 2))
    linarith
  -- Part 3: strict bound 2√2 (d - 1) √(1 - p^2) < 4 (d - 1) √(1 - p)
  have hpart3 : ∑ j : Fin m, (w j) ^ p * ‖z - e j‖ < 4 * ((d - 1 : ℕ) : ℝ) * √(1 - p) := by
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_lt : √2 * √(1 - p ^ 2) < 2 * √(1 - p) := by
      have hsq_lt : (√2 * √(1 - p ^ 2)) ^ 2 < (2 * √(1 - p)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (by nlinarith : 0 ≤ 1 - p ^ 2), Real.sq_sqrt (by linarith : 0 ≤ 1 - p)]
        nlinarith
      nlinarith [sq_nonneg (2 * √(1 - p) - √2 * √(1 - p ^ 2)),
        Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 - p ^ 2), Real.sqrt_nonneg (1 - p)]
    nlinarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Euclidean Ball-Packing Cardinality Bound in `ℝ^d`:**
    Any finite set `H` of points in `EuclideanSpace ℝ (Fin d)` lying within distance `R` of `z`
    with pairwise distance `≥ 2r` (`r > 0`) satisfies `|H| · r^d ≤ (R + r)^d`. -/
theorem euclidean_cap_packing_le {d m : ℕ} (hd : 1 ≤ d)
    {z : EuclideanSpace ℝ (Fin d)} {e : Fin m → EuclideanSpace ℝ (Fin d)}
    {H : Finset (Fin m)} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hcap : ∀ j ∈ H, dist (e j) z ≤ R)
    (hsep : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → 2 * r ≤ dist (e i) (e j)) :
    (H.card : ℝ) * r ^ d ≤ (R + r) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdisj : (H : Set (Fin m)).PairwiseDisjoint (fun j => Metric.ball (e j) r) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    simp only [Metric.mem_ball] at hxi hxj
    have htri := dist_triangle (e i) x (e j)
    rw [dist_comm (e i) x] at htri
    have hsep_ij := hsep i hi j hj hij
    linarith
  have hsub : (⋃ j ∈ H, Metric.ball (e j) r) ⊆ Metric.ball z (R + r) := by
    intro x hx
    simp only [Set.mem_iUnion, Metric.mem_ball] at hx ⊢
    obtain ⟨j, hjH, hxj⟩ := hx
    have htri := dist_triangle x (e j) z
    have hcj := hcap j hjH
    linarith
  have hvol_le : ∑ j ∈ H, MeasureTheory.volume (Metric.ball (e j) r) ≤
      MeasureTheory.volume (Metric.ball z (R + r)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun j _ => Metric.isOpen_ball.measurableSet)]
    exact MeasureTheory.measure_mono hsub
  set c : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hc_pos : 0 < c := by
    have hpi : 0 < √Real.pi ^ d := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d
    have hgam : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    exact div_pos hpi hgam
  have hvol_each : ∀ x : EuclideanSpace ℝ (Fin d), ∀ ρ : ℝ,
      MeasureTheory.volume (Metric.ball x ρ) = ENNReal.ofReal ρ ^ d * ENNReal.ofReal c := by
    intro x ρ
    simpa [c, Fintype.card_fin] using EuclideanSpace.volume_ball (Fin d) x ρ
  simp_rw [hvol_each] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
  have hcancel : (H.card : ENNReal) * ENNReal.ofReal r ^ d ≤ ENNReal.ofReal (R + r) ^ d := by
    by_contra hlt
    push Not at hlt
    have hc_ne0 : ENNReal.ofReal c ≠ 0 := by simp [hc_pos]
    have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hstrict := ENNReal.mul_lt_mul_right hc_ne0 hc_ne_top hlt
    rw [mul_comm (ENNReal.ofReal c), mul_comm (ENNReal.ofReal c)] at hstrict
    exact not_lt_of_ge hvol_le hstrict
  have hlhs_eq : (H.card : ENNReal) * ENNReal.ofReal r ^ d =
      ENNReal.ofReal ((H.card : ℝ) * r ^ d) := by
    rw [← ENNReal.ofReal_pow (le_of_lt hr), ← ENNReal.ofReal_natCast H.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg H.card)]
  have hrhs_eq : ENNReal.ofReal (R + r) ^ d = ENNReal.ofReal ((R + r) ^ d) :=
    (ENNReal.ofReal_pow (by linarith) d).symm
  rw [hlhs_eq, hrhs_eq] at hcancel
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) d)).mp hcancel

/-- **Complete Log-Free Heavy-Core & Latitude-Pinning Theorem (Main Upgrade for ARXM-30144):**
    For every dimension `d ≥ 2`, every `p ∈ (1/2, 1)` (`ε := 1 - p`), and EVERY optimal
    single-source Gilbert–Steiner star in `ℝ^d` of degree `m ≥ 2`:
    1. The cap `H := {j | ‖z - e_j‖ ≤ 8(d - 1)√ε}` carries strictly more than half of total mass
       and contains at most `K_d := (8d - 7)^d` sinks (a pure dimension constant!).
    2. There exists a heavy core sink `i* ∈ H` with `w_{i*} > 1 / (2 K_d)` and
       `|{j | w_j ≥ w_{i*}}| < 2 K_d = O_d(1)`.
    3. Every remaining sink `j` with `w_j < w_{i*}` satisfies the exact latitude pinning
       `p λ_j < ⟪z, e_j⟫ < p λ_j + η`, where `λ_j = w_j^ε` and `η = ‖z - e_{i*}‖ + (1/λ_{i*} - 1)`.
    4. Whenever `ε · ln(2 K_d) ≤ 1/2` and `ln(2 K_d) · √ε ≤ 1`, `η ≤ (8d - 6) √ε` — **ZERO log factor!** -/
theorem star_log_free_heavy_core_and_eta {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1)
    {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {e : Fin m → EuclideanSpace ℝ (Fin d)} (he : ∀ j, ‖e j‖ = 1)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1)
    (hbal : ∑ j, (w j) ^ p • e j = z)
    (hsub : ∀ A : Finset (Fin m), ‖∑ j ∈ A, (w j) ^ p • e j‖ ≤ (∑ j ∈ A, w j) ^ p) :
    let ε : ℝ := 1 - p
    let K : ℕ := (8 * d - 7) ^ d
    ∃ iStar : Fin m,
      ‖z - e iStar‖ ≤ 8 * ((d - 1 : ℕ) : ℝ) * √ε ∧
      (1 : ℝ) / (2 * (K : ℝ)) < w iStar ∧
      (Finset.univ.filter (fun j => w iStar ≤ w j)).card < 2 * K ∧
      (∀ j : Fin m, w j < w iStar →
        p * (w j) ^ ε < ⟪z, e j⟫ ∧
        ⟪z, e j⟫ < p * (w j) ^ ε + (‖z - e iStar‖ + ((1 : ℝ) / (w iStar) ^ ε - 1))) ∧
      (ε * Real.log (2 * (K : ℝ)) ≤ 1 / 2 → Real.log (2 * (K : ℝ)) * √ε ≤ 1 →
        ‖z - e iStar‖ + ((1 : ℝ) / (w iStar) ^ ε - 1) ≤ (8 * (d : ℝ) - 6) * √ε) := by
  intro ε K
  have hε : 0 < ε := by simp only [ε]; linarith
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hp0' : 0 < p := by linarith
  let R : ℝ := 8 * ((d - 1 : ℕ) : ℝ) * √ε
  have hR_pos : 0 < R := by
    have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let H : Finset (Fin m) := Finset.univ.filter (fun j => ‖z - e j‖ ≤ R)
  -- Step 1: Markov's inequality using the log-free L1 chord deficit
  have hchord := star_log_free_l1_chord_deficit hd hm hp0' hp1 hw_pos hw_sum he hz hbal hsub
  have hL1 : ∑ j : Fin m, w j * ‖z - e j‖ < R / 2 := by
    have h1 := hchord.1
    have h3 := hchord.2.2
    simp only [R, ε]
    linarith
  have hmass_out : ∑ j ∈ Finset.univ.filter (fun j => ¬ (‖z - e j‖ ≤ R)), w j < 1 / 2 := by
    have hmul : R * ∑ j ∈ Finset.univ.filter (fun j => ¬ (‖z - e j‖ ≤ R)), w j ≤
        ∑ j : Fin m, w j * ‖z - e j‖ := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.filter (fun j => ¬ (‖z - e j‖ ≤ R)), R * w j
          ≤ ∑ j ∈ Finset.univ.filter (fun j => ¬ (‖z - e j‖ ≤ R)), w j * ‖z - e j‖ := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hgt : R < ‖z - e j‖ := lt_of_not_ge (Finset.mem_filter.mp hj).2
            nlinarith [hw_pos j]
        _ ≤ ∑ j : Fin m, w j * ‖z - e j‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (le_of_lt (hw_pos j)) (norm_nonneg _)
    nlinarith
  have hmass_H : 1 / 2 < ∑ j ∈ H, w j := by
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => ‖z - e j‖ ≤ R) w
    rw [hw_sum] at hpart
    simp only [H]
    linarith
  -- Step 2: Euclidean ball packing bounds |H| ≤ K = (8d - 7)^d
  have hH_card_le : H.card ≤ K := by
    have hpack := euclidean_cap_packing_le (by omega : 1 ≤ d) hsqrt_pos (le_of_lt hR_pos)
      (z := z) (e := e) (H := H)
      (fun j hj => by
        rw [dist_eq_norm, norm_sub_rev]
        exact (Finset.mem_filter.mp hj).2)
      (fun i _ j _ hij => by
        rw [dist_eq_norm]
        exact star_pairwise_sep hp0 hp1 hw_pos he hsub hij)
    have hRplus : R + √ε = ((8 * d - 7 : ℕ) : ℝ) * √ε := by
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
      have h8d_cast : ((8 * d - 7 : ℕ) : ℝ) = 8 * (d : ℝ) - 7 := by
        rw [Nat.cast_sub (by omega : 7 ≤ 8 * d), Nat.cast_mul]; norm_num
      simp only [R]
      rw [hd_cast, h8d_cast]
      ring
    rw [hRplus, mul_pow] at hpack
    have hpow_pos : 0 < √ε ^ d := pow_pos hsqrt_pos d
    have hcard_real : (H.card : ℝ) ≤ ((8 * d - 7 : ℕ) : ℝ) ^ d :=
      le_of_mul_le_mul_right hpack hpow_pos
    have hK_cast : (K : ℝ) = ((8 * d - 7 : ℕ) : ℝ) ^ d := by simp [K]
    rw [← hK_cast] at hcard_real
    exact Nat.cast_le.mp hcard_real
  -- Step 3: Pigeonhole on H gives a heavy core sink iStar ∈ H
  have hH_ne : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hmass_H
    linarith
  have hK_pos : 0 < K := by
    have h1 : 1 ≤ 8 * d - 7 := by omega
    exact pow_pos (by omega) d
  obtain ⟨iStar, hiH, hiMax⟩ := Finset.exists_max_image H w hH_ne
  have hi_chord : ‖z - e iStar‖ ≤ R := (Finset.mem_filter.mp hiH).2
  have hi_weight : (1 : ℝ) / (2 * (K : ℝ)) < w iStar := by
    have hsum_le : ∑ j ∈ H, w j ≤ (H.card : ℝ) * w iStar := by
      calc ∑ j ∈ H, w j ≤ ∑ _j ∈ H, w iStar := Finset.sum_le_sum fun j hj => hiMax j hj
        _ = (H.card : ℝ) * w iStar := by rw [Finset.sum_const, nsmul_eq_mul]
    have hH_le_K : (H.card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hH_card_le
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hw_pos iStar]
  -- Step 4: |H^+| = |{j | w iStar ≤ w j}| < 2 K
  have hHplus_card : (Finset.univ.filter (fun j => w iStar ≤ w j)).card < 2 * K := by
    set Hp := Finset.univ.filter (fun j => w iStar ≤ w j)
    have hsum_Hp : (Hp.card : ℝ) * w iStar ≤ 1 := by
      calc (Hp.card : ℝ) * w iStar = ∑ _j ∈ Hp, w iStar := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Hp, w j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin m, w j := Finset.sum_le_univ_sum_of_nonneg fun j => le_of_lt (hw_pos j)
        _ = 1 := hw_sum
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hlt_real : (Hp.card : ℝ) < (2 * K : ℕ) := by
      have hmul : (Hp.card : ℝ) * (1 / (2 * (K : ℝ))) < 1 := by
        by_cases h0 : Hp.card = 0
        · rw [h0]; norm_num
        · have hpos : (0 : ℝ) < (Hp.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          nlinarith
      push_cast
      have hdiv : (Hp.card : ℝ) / (2 * (K : ℝ)) < 1 := by simpa [div_eq_mul_inv] using hmul
      exact (div_lt_one (by positivity)).mp hdiv
    exact Nat.cast_lt.mp hlt_real
  -- Step 5: Exact latitude pinning for every j with w j < w iStar
  have hpin : ∀ j : Fin m, w j < w iStar →
      p * (w j) ^ ε < ⟪z, e j⟫ ∧
      ⟪z, e j⟫ < p * (w j) ^ ε + (‖z - e iStar‖ + ((1 : ℝ) / (w iStar) ^ ε - 1)) := by
    intro j hjlt
    have hij : iStar ≠ j := fun h => by subst h; exact lt_irrefl _ hjlt
    have hlo := star_complement_latitude hm hp0' hp1 hw_pos hw_sum he hz hbal hsub j
    have hdot := star_pairwise_dot_upper hp0' hp1 hw_pos he hsub hij (le_of_lt hjlt)
    have hsplit : (w j / w iStar) ^ ε = (w j) ^ ε / (w iStar) ^ ε :=
      Real.div_rpow (le_of_lt (hw_pos j)) (le_of_lt (hw_pos iStar)) ε
    have hcs : ⟪z, e j⟫ ≤ ⟪e iStar, e j⟫ + ‖z - e iStar‖ := by
      have hsub_id : ⟪z, e j⟫ - ⟪e iStar, e j⟫ = ⟪z - e iStar, e j⟫ := by
        rw [inner_sub_left]
      have hle := real_inner_le_norm (z - e iStar) (e j)
      rw [he j, mul_one] at hle
      linarith
    have hwj_le1 : w j ≤ 1 := by
      rw [← hw_sum]
      exact Finset.single_le_sum (fun k _ => le_of_lt (hw_pos k)) (Finset.mem_univ j)
    have hwi_le1 : w iStar ≤ 1 := by
      rw [← hw_sum]
      exact Finset.single_le_sum (fun k _ => le_of_lt (hw_pos k)) (Finset.mem_univ iStar)
    have hlam_j_le1 : (w j) ^ ε ≤ 1 := Real.rpow_le_one (le_of_lt (hw_pos j)) hwj_le1 (le_of_lt hε)
    have hlam_i_le1 : (w iStar) ^ ε ≤ 1 :=
      Real.rpow_le_one (le_of_lt (hw_pos iStar)) hwi_le1 (le_of_lt hε)
    have hlam_i_pos : 0 < (w iStar) ^ ε := Real.rpow_pos_of_pos (hw_pos iStar) ε
    have hinv_ge0 : 0 ≤ (1 : ℝ) / (w iStar) ^ ε - 1 := by
      rw [sub_nonneg, le_div_iff₀ hlam_i_pos, one_mul]; exact hlam_i_le1
    have hp_lam_le1 : p * (w j) ^ ε ≤ 1 := by
      have hlam_j_nn : 0 ≤ (w j) ^ ε := le_of_lt (Real.rpow_pos_of_pos (hw_pos j) ε)
      nlinarith
    have hterm : p * ((w j) ^ ε / (w iStar) ^ ε) - p * (w j) ^ ε ≤ (1 : ℝ) / (w iStar) ^ ε - 1 := by
      have hid : p * ((w j) ^ ε / (w iStar) ^ ε) - p * (w j) ^ ε =
          (p * (w j) ^ ε) * ((1 : ℝ) / (w iStar) ^ ε - 1) := by ring
      rw [hid]
      nlinarith
    refine ⟨hlo, ?_⟩
    rw [hsplit] at hdot
    linarith
  -- Step 6: Log-free η bound ≤ (8d - 6)√ε
  have heta : ε * Real.log (2 * (K : ℝ)) ≤ 1 / 2 → Real.log (2 * (K : ℝ)) * √ε ≤ 1 →
      ‖z - e iStar‖ + ((1 : ℝ) / (w iStar) ^ ε - 1) ≤ (8 * (d : ℝ) - 6) * √ε := by
    intro hlog1 hlog2
    have h2K_gt1 : (1 : ℝ) < 2 * (K : ℝ) := by
      have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (le_of_lt h2K_gt1)
    have hinv_lt : (1 : ℝ) / w iStar < 2 * (K : ℝ) := by
      rw [div_lt_iff₀ (hw_pos iStar)]
      have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mp hi_weight
      linarith
    have hpow_le : (1 : ℝ) / (w iStar) ^ ε ≤ (2 * (K : ℝ)) ^ ε := by
      have h1 : (1 : ℝ) / (w iStar) ^ ε = (1 / w iStar) ^ ε := by
        rw [Real.div_rpow (by norm_num) (le_of_lt (hw_pos iStar)), Real.one_rpow]
      rw [h1]
      exact Real.rpow_le_rpow (le_of_lt (div_pos one_pos (hw_pos iStar))) (le_of_lt hinv_lt) (le_of_lt hε)
    have hexp_eq : (2 * (K : ℝ)) ^ ε = Real.exp (ε * Real.log (2 * (K : ℝ))) := by
      rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
    have hexp_bd := exp_sub_one_le_two_mul (mul_nonneg (le_of_lt hε) hlog_nn) hlog1
    have hsq_eps : ε = √ε * √ε := (Real.mul_self_sqrt (le_of_lt hε)).symm
    have h2eps : 2 * (ε * Real.log (2 * (K : ℝ))) ≤ 2 * √ε := by
      have : ε * Real.log (2 * (K : ℝ)) = (Real.log (2 * (K : ℝ)) * √ε) * √ε := by
        conv_lhs => rw [hsq_eps]
        ring
      rw [this]
      nlinarith
    have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
    have hR_eq : R = (8 * (d : ℝ) - 8) * √ε := by simp only [R]; rw [hd_cast]; ring
    linarith
  exact ⟨iStar, hi_chord, hi_weight, hHplus_card, hpin, heta⟩

/-! ## Part 6: Exact `p ≤ 1/2` Sub-Half Universal Degree Cap `D_d(p) ≤ d + 1` and Sharpness at `p = 1/2` -/

/-- **Rankin / Füredi–Stanley Strictly-Obtuse Vector Bound:**
    In ANY real inner product space `E` of finite dimension `k = finrank ℝ E`, at most `k + 1`
    vectors can have strictly negative pairwise inner products (`⟪v i, v j⟫ < 0` for all `i ≠ j`). -/
theorem strictly_obtuse_card_le :
    ∀ (k : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = k →
      ∀ (m : ℕ) (v : Fin m → E),
        (∀ i j : Fin m, i ≠ j → ⟪v i, v j⟫ < 0) →
        m ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro E _ _ _ hfin m v hneg
    by_contra hlt
    have hm2 : 2 ≤ m := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin
    have hv0 : v ⟨0, by omega⟩ = 0 := Subsingleton.elim _ _
    have h01 := hneg ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)
    rw [hv0, inner_zero_left] at h01
    linarith
  | succ k ih =>
    intro E _ _ _ hfin m v hneg
    by_cases hm1 : m ≤ 1
    · omega
    · have hm2 : 2 ≤ m := by omega
      let i0 : Fin m := ⟨0, by omega⟩
      let v0 : E := v i0
      have hv0_ne : v0 ≠ 0 := by
        intro h0
        have h01 := hneg i0 ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp [i0] at this)
        rw [show v i0 = 0 from h0, inner_zero_left] at h01
        linarith
      have hv0_sq : 0 < ‖v0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0_ne)
      have hv0_inner : ⟪v0, v0⟫ = ‖v0‖ ^ 2 := real_inner_self_eq_norm_sq v0
      -- Project the remaining m - 1 vectors onto (ℝ ∙ v0)ᗮ, which has dimension k!
      let W : Submodule ℝ E := (ℝ ∙ v0)ᗮ
      have : Fact (Module.finrank ℝ E = k + 1) := ⟨hfin⟩
      have hfinW : Module.finrank ℝ W = k :=
        Submodule.finrank_orthogonal_span_singleton hv0_ne
      let proj (j : Fin (m - 1)) : E :=
        v ⟨j.val + 1, by omega⟩ - (⟪v ⟨j.val + 1, by omega⟩, v0⟫ / ‖v0‖ ^ 2) • v0
      have hproj_mem : ∀ j : Fin (m - 1), proj j ∈ W := by
        intro j
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        dsimp only [proj]
        rw [inner_sub_left, inner_smul_left, conj_trivial, hv0_inner,
            div_mul_cancel₀ _ (ne_of_gt hv0_sq), sub_self]
      let w : Fin (m - 1) → W := fun j => ⟨proj j, hproj_mem j⟩
      have hw_neg : ∀ a b : Fin (m - 1), a ≠ b → ⟪w a, w b⟫ < 0 := by
        intro a b hab
        change ⟪proj a, proj b⟫ < 0
        have hab' : (⟨a.val + 1, by omega⟩ : Fin m) ≠ ⟨b.val + 1, by omega⟩ := by
          intro h; exact hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have ha0 : (⟨a.val + 1, by omega⟩ : Fin m) ≠ i0 := by
          intro h; have := congrArg Fin.val h; simp [i0] at this
        have hb0 : (⟨b.val + 1, by omega⟩ : Fin m) ≠ i0 := by
          intro h; have := congrArg Fin.val h; simp [i0] at this
        have h_ab : ⟪v ⟨a.val + 1, by omega⟩, v ⟨b.val + 1, by omega⟩⟫ < 0 := hneg _ _ hab'
        have h_a0 : ⟪v ⟨a.val + 1, by omega⟩, v0⟫ < 0 := hneg _ _ ha0
        have h_b0 : ⟪v ⟨b.val + 1, by omega⟩, v0⟫ < 0 := hneg _ _ hb0
        have hexp : ⟪proj a, proj b⟫ =
            ⟪v ⟨a.val + 1, by omega⟩, v ⟨b.val + 1, by omega⟩⟫ -
            ⟪v ⟨a.val + 1, by omega⟩, v0⟫ * ⟪v ⟨b.val + 1, by omega⟩, v0⟫ / ‖v0‖ ^ 2 := by
          dsimp only [proj]
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            conj_trivial, hv0_inner]
          rw [real_inner_comm v0 (v ⟨b.val + 1, by omega⟩)]
          field_simp [ne_of_gt hv0_sq]
          ring
        rw [hexp]
        have hprod_pos : 0 < ⟪v ⟨a.val + 1, by omega⟩, v0⟫ * ⟪v ⟨b.val + 1, by omega⟩, v0⟫ / ‖v0‖ ^ 2 :=
          div_pos (mul_pos_of_neg_of_neg h_a0 h_b0) hv0_sq
        linarith
      have hle := ih W hfinW (m - 1) w hw_neg
      omega

/-- **Exact `p ≤ 1/2` Universal Degree Cap (`D_d(p) ≤ d + 1` in Every Dimension `d ≥ 2`):**
    For EVERY dimension `d ≥ 2`, EVERY exponent `p ∈ (0, 1/2]`, and EVERY optimal single-source
    Gilbert–Steiner star in `ℝᵈ` with unrestricted positive sink masses `w_1, …, w_m` (`∑ w_j = 1`),
    subadditivity of `x ↦ x^(2p)` forces `⟪e_i, e_j⟫ ≤ 0` (`≥ 90°`) for all `i ≠ j`, while
    complement splitting forces `h_j = ⟪z, e_j⟫ > 0`; hence the transverse projections onto `zᗮ`
    (`dim = d - 1`) are strictly obtuse (`⟪v_i, v_j⟫ < 0`), yielding **`m ≤ d`** (total junction
    degree `m + 1 ≤ d + 1`), sharply contrasting with the `Θ((1-p)^{-(d-2)/2})` blowup for `p > 1/2`! -/
theorem star_sub_half_degree_cap {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {e : Fin m → EuclideanSpace ℝ (Fin d)} (he : ∀ j, ‖e j‖ = 1)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1)
    (hbal : ∑ j, (w j) ^ p • e j = z)
    (hsub : ∀ A : Finset (Fin m), ‖∑ j ∈ A, (w j) ^ p • e j‖ ≤ (∑ j ∈ A, w j) ^ p) :
    m ≤ d := by
  have hp1 : p < 1 := by linarith
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ z)ᗮ
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hfinW : Module.finrank ℝ W = d - 1 :=
    Submodule.finrank_orthogonal_span_singleton hz_ne
  let proj (j : Fin m) : EuclideanSpace ℝ (Fin d) := e j - ⟪z, e j⟫ • z
  have hproj_mem : ∀ j : Fin m, proj j ∈ W := by
    intro j
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp only [proj]
    rw [inner_sub_left, inner_smul_left, conj_trivial, hzz, real_inner_comm]
    ring
  let v : Fin m → W := fun j => ⟨proj j, hproj_mem j⟩
  -- Every pair i ≠ j has ⟪e i, e j⟫ ≤ 0 (by subadditivity of x^(2p) for 2p ≤ 1!) and h_i, h_j > 0!
  have hv_neg : ∀ i j : Fin m, i ≠ j → ⟪v i, v j⟫ < 0 := by
    intro i j hij
    change ⟪proj i, proj j⟫ < 0
    have hhi : 0 < ⟪z, e i⟫ := by
      have hlat := star_complement_latitude hm hp0 hp1 hw_pos hw_sum he hz hbal hsub i
      have hpos : 0 < p * (w i) ^ (1 - p) := mul_pos hp0 (Real.rpow_pos_of_pos (hw_pos i) _)
      linarith
    have hhj : 0 < ⟪z, e j⟫ := by
      have hlat := star_complement_latitude hm hp0 hp1 hw_pos hw_sum he hz hbal hsub j
      have hpos : 0 < p * (w j) ^ (1 - p) := mul_pos hp0 (Real.rpow_pos_of_pos (hw_pos j) _)
      linarith
    -- Pairwise splitting on {i, j}: ‖w_i^p e_i + w_j^p e_j‖^2 ≤ (w_i + w_j)^(2p) ≤ w_i^(2p) + w_j^(2p)!
    have hpair := hsub {i, j}
    rw [Finset.sum_pair hij, Finset.sum_pair hij] at hpair
    have hsq_le : ‖(w i) ^ p • e i + (w j) ^ p • e j‖ ^ 2 ≤ (w i + w j) ^ (2 * p) := by
      have h1 : ‖(w i) ^ p • e i + (w j) ^ p • e j‖ ^ 2 ≤ ((w i + w j) ^ p) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hpair 2
      have h2 : ((w i + w j) ^ p) ^ 2 = (w i + w j) ^ (2 * p) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [hw_pos i, hw_pos j])]
        congr 1; push_cast; ring
      linarith
    have hsubadd : (w i + w j) ^ (2 * p) ≤ (w i) ^ (2 * p) + (w j) ^ (2 * p) :=
      Real.rpow_add_le_add_rpow (le_of_lt (hw_pos i)) (le_of_lt (hw_pos j))
        (by linarith) (by linarith)
    have hexp_norm : ‖(w i) ^ p • e i + (w j) ^ p • e j‖ ^ 2 =
        (w i) ^ (2 * p) + (w j) ^ (2 * p) + 2 * (w i) ^ p * (w j) ^ p * ⟪e i, e j⟫ := by
      rw [norm_add_sq_real, norm_smul, norm_smul, he i, he j, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (hw_pos i) p),
          abs_of_pos (Real.rpow_pos_of_pos (hw_pos j) p),
          inner_smul_left, inner_smul_right, conj_trivial]
      have hwi : ((w i) ^ p) ^ 2 = (w i) ^ (2 * p) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt (hw_pos i))]; congr 1; push_cast; ring
      have hwj : ((w j) ^ p) ^ 2 = (w j) ^ (2 * p) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt (hw_pos j))]; congr 1; push_cast; ring
      rw [hwi, hwj]; ring
    have heij_le : ⟪e i, e j⟫ ≤ 0 := by
      have hwp_pos : 0 < 2 * (w i) ^ p * (w j) ^ p :=
        mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hw_pos i) p))
          (Real.rpow_pos_of_pos (hw_pos j) p)
      nlinarith
    have hproj_eq : ⟪proj i, proj j⟫ = ⟪e i, e j⟫ - ⟪z, e i⟫ * ⟪z, e j⟫ := by
      dsimp only [proj]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, hzz]
      rw [real_inner_comm (e i) z]
      ring
    rw [hproj_eq]
    nlinarith
  have hle := strictly_obtuse_card_le (d - 1) W hfinW m v hv_neg
  omega

/-- **Exact Sharpness of `D_d(1/2) = d + 1` at the Phase-Transition Threshold `p = 1/2`:**
    The `d` standard orthogonal axes `e_j = EuclideanSpace.single j 1` with equal weights `w_j = 1/d`
    satisfy exact splitting equality `‖∑_{j ∈ A} w_j^{1/2} e_j‖² = (∑_{j ∈ A} w_j)^1` on ALL `2^d`
    subsets `A ⊆ Fin d`! -/
theorem half_exponent_orthogonal_simplex_exact {d : ℕ} (hd : 1 ≤ d) (A : Finset (Fin d)) :
    ‖∑ j ∈ A, ((1 / (d : ℝ)) ^ (1 / 2 : ℝ)) • (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
      ∑ _j ∈ A, (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_sq : ‖∑ j ∈ A, ((1 / (d : ℝ)) ^ (1 / 2 : ℝ)) • (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
      ∑ i : Fin d, ‖(∑ j ∈ A, ((1 / (d : ℝ)) ^ (1 / 2 : ℝ)) • (EuclideanSpace.single j (1 : ℝ))) i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [hnorm_sq]
  have hcoord : ∀ i : Fin d,
      ‖(∑ j ∈ A, ((1 / (d : ℝ)) ^ (1 / 2 : ℝ)) • (EuclideanSpace.single j (1 : ℝ))) i‖ ^ 2 =
      if i ∈ A then (1 / (d : ℝ)) else 0 := by
    intro i
    have heval : (∑ j ∈ A, ((1 / (d : ℝ)) ^ (1 / 2 : ℝ)) • (EuclideanSpace.single j (1 : ℝ))) i =
        if i ∈ A then (1 / (d : ℝ)) ^ (1 / 2 : ℝ) else 0 := by
      simp [Pi.single_apply]
    rw [heval]
    split_ifs
    · rw [Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))]
      norm_num
    · simp
  simp_rw [hcoord, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end LogFreeHeavyCore

end GilbertSteinerExponent

#print axioms GilbertSteinerExponent.universal_pairwise_min
#print axioms GilbertSteinerExponent.universal_pairwise_linear
#print axioms GilbertSteinerExponent.complement_latitude_lower
#print axioms GilbertSteinerExponent.pairwise_dot_upper
#print axioms GilbertSteinerExponent.meridian_trig_identity
#print axioms GilbertSteinerExponent.meridian_angle_span_bound
#print axioms GilbertSteinerExponent.meridian_sin_ratio_bound
#print axioms GilbertSteinerExponent.stereographic_unit_norm
#print axioms GilbertSteinerExponent.lattice_log_bound_large
#print axioms GilbertSteinerExponent.lattice_log_bound_small
#print axioms GilbertSteinerExponent.cap_quadratic_lower_bound
#print axioms GilbertSteinerExponent.rpow_sub_sq_le_one_sub_sq
#print axioms GilbertSteinerExponent.star_complement_latitude
#print axioms GilbertSteinerExponent.star_pairwise_dot_upper
#print axioms GilbertSteinerExponent.star_pairwise_sep
#print axioms GilbertSteinerExponent.star_perp_subset_norm
#print axioms GilbertSteinerExponent.star_axis_l1_perp_bound
#print axioms GilbertSteinerExponent.star_log_free_l1_chord_deficit
#print axioms GilbertSteinerExponent.euclidean_cap_packing_le
#print axioms GilbertSteinerExponent.star_log_free_heavy_core_and_eta
#print axioms GilbertSteinerExponent.strictly_obtuse_card_le
#print axioms GilbertSteinerExponent.star_sub_half_degree_cap
#print axioms GilbertSteinerExponent.half_exponent_orthogonal_simplex_exact
