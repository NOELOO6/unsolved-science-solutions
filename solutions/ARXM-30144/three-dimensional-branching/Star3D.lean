import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Three-Dimensional Unbounded Gilbert–Steiner Branching (`Star3D.lean`)

Formalizes the core algebraic, geometric, convexity, and analytic inequalities
for the 3D single-source Gilbert–Steiner star construction of degree `N + 2`
(one heavy sink of mass `1` and `N` light sinks of mass `t` on a symmetric arc
of half-angle `α = arcsin(2/5)` on `S² ⊂ ℝ³`).
-/

namespace ThreeDimensionalBranching

/-- Exact 3D balance in all three coordinates for one heavy sink `e₀ = (x₀, y₀, 0)`
and `N` light sinks `e_j = (h, -s c_j, s σ_j)` with `∑ c_j = N cbar` and `∑ σ_j = 0`. -/
theorem balance_3d (x₀ y₀ Mp N tp h s cbar sum_c sum_σ : ℝ)
    (hx : x₀ = Mp - N * tp * h)
    (hy : y₀ = N * tp * s * cbar)
    (hc : sum_c = N * cbar)
    (hσ : sum_σ = 0) :
    x₀ + N * tp * h = Mp ∧ y₀ - tp * s * sum_c = 0 ∧ tp * s * sum_σ = 0 := by
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hy, hc]; ring
  · rw [hσ]; ring

/-- Solving the balance quadratic `F(h) = (Mp - N tp h)² + (N tp cbar)² (1 - h²) - 1 = 0`
yields a unit heavy direction `e₀ = (x₀, y₀, 0) ∈ S²`. -/
theorem heavy_unit_from_quad (x₀ y₀ Mp N tp h s cbar : ℝ)
    (hx : x₀ = Mp - N * tp * h)
    (hy : y₀ = N * tp * s * cbar)
    (hs : h ^ 2 + s ^ 2 = 1)
    (hquad : (Mp - N * tp * h) ^ 2 + (N * tp * cbar) ^ 2 * (1 - h ^ 2) - 1 = 0) :
    x₀ ^ 2 + y₀ ^ 2 = 1 := by
  have hs2 : s ^ 2 = 1 - h ^ 2 := by linarith
  rw [hx, hy]
  calc
    (Mp - N * tp * h) ^ 2 + (N * tp * s * cbar) ^ 2
        = (Mp - N * tp * h) ^ 2 + (N * tp * cbar) ^ 2 * s ^ 2 := by ring
    _ = (Mp - N * tp * h) ^ 2 + (N * tp * cbar) ^ 2 * (1 - h ^ 2) := by rw [hs2]
    _ = 1 := by linarith

/-- Every light sink direction `e_j = (h, -s c_j, s σ_j)` lies on `S²`. -/
theorem light_unit (h s c σ : ℝ) (hs : h ^ 2 + s ^ 2 = 1) (hu : c ^ 2 + σ ^ 2 = 1) :
    h ^ 2 + (-s * c) ^ 2 + (s * σ) ^ 2 = 1 := by
  linear_combination hs + s ^ 2 * hu

/-- Exact squared-norm decomposition for any subset containing the heavy sink `e₀`
and `k` light sinks with mean arc coordinates `(cL, σL)`. -/
theorem heavy_subset_norm_sq (x₀ y₀ M2p N k tp h s cbar cL σL : ℝ)
    (hN : N ≠ 0)
    (hu : x₀ ^ 2 + y₀ ^ 2 = 1)
    (hy : y₀ = N * tp * s * cbar)
    (hbal : (x₀ + N * tp * h) ^ 2 = M2p) :
    (x₀ + k * tp * h) ^ 2 + (y₀ - k * tp * s * cL) ^ 2 + (k * tp * s * σL) ^ 2 =
      1 + (k / N) * (M2p - 1)
        - k * N * tp ^ 2 * s ^ 2 * (2 * cbar * cL - cbar ^ 2 - (k / N) * (cL ^ 2 + σL ^ 2))
        - k * (N - k) * tp ^ 2 * h ^ 2 := by
  have hcross : 2 * N * tp * h * x₀ = (M2p - 1) + (N * tp * s * cbar) ^ 2 - (N * tp * h) ^ 2 := by
    linear_combination hbal - hu + (y₀ + N * tp * s * cbar) * hy
  field_simp [hN]
  linear_combination N * hu + k * hcross - 2 * k * N * tp * s * cL * hy

/-- Completion-of-the-square / barycenter identity for the arc quadratic form `Q(L)`. -/
theorem arc_quadratic_decomp (N k cbar cL σL cR σR : ℝ)
    (hN : N ≠ 0)
    (hc : N * cbar = k * cL + (N - k) * cR)
    (hσ : 0 = k * σL + (N - k) * σR) :
    2 * cbar * cL - cbar ^ 2 - (k / N) * (cL ^ 2 + σL ^ 2) =
      ((N - k) / N) * ((cL ^ 2 + σL ^ 2) - ((N - k) / N) * ((cL - cR) ^ 2 + (σL - σR) ^ 2)) := by
  field_simp [hN]
  have h1 : N * (cL - cbar) = (N - k) * (cL - cR) := by linarith
  have h2 : N * σL = (N - k) * (σL - σR) := by linarith
  linear_combination
    -(N * (cL - cbar) + (N - k) * (cL - cR)) * h1
    -(N * σL + (N - k) * (σL - σR)) * h2

/-- Uniform strictly positive lower bound on `Q(L)` for any subset on an arc with
`cos² α > 4 sin² α`. -/
theorem arc_quadratic_lower_bound (N k cbar cL σL cR σR cα sα : ℝ)
    (hN : 0 < N) (hk0 : 0 < k) (hkN : k < N)
    (hc : N * cbar = k * cL + (N - k) * cR)
    (hσ : 0 = k * σL + (N - k) * σR)
    (hnorm : cα ^ 2 ≤ cL ^ 2 + σL ^ 2)
    (hdiam : (cL - cR) ^ 2 + (σL - σR) ^ 2 ≤ 4 * sα ^ 2) :
    ((N - k) / N) * (cα ^ 2 - 4 * sα ^ 2) ≤
      2 * cbar * cL - cbar ^ 2 - (k / N) * (cL ^ 2 + σL ^ 2) := by
  rw [arc_quadratic_decomp N k cbar cL σL cR σR (ne_of_gt hN) hc hσ]
  have hfrac_pos : 0 < (N - k) / N := div_pos (sub_pos.mpr hkN) hN
  have hfrac_lt1 : (N - k) / N < 1 := (div_lt_one hN).mpr (by linarith)
  have hdiff_nonneg : 0 ≤ (cL - cR) ^ 2 + (σL - σR) ^ 2 := by positivity
  have hstep1 : ((N - k) / N) * ((cL - cR) ^ 2 + (σL - σR) ^ 2) ≤ 4 * sα ^ 2 := by
    calc
      ((N - k) / N) * ((cL - cR) ^ 2 + (σL - σR) ^ 2)
          ≤ 1 * ((cL - cR) ^ 2 + (σL - σR) ^ 2) := by
            exact mul_le_mul_of_nonneg_right (le_of_lt hfrac_lt1) hdiff_nonneg
      _ = (cL - cR) ^ 2 + (σL - σR) ^ 2 := one_mul _
      _ ≤ 4 * sα ^ 2 := hdiam
  exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hfrac_pos)

/-- Concrete arc constant for `sin α = 2/5` (`cos² α = 21/25`, `4 sin² α = 16/25`). -/
theorem gamma_two_fifths : (21 / 25 : ℝ) - 4 * (4 / 25) = 1 / 5 := by norm_num

/-- Non-asymptotic positivity of the heavy-subset split margin `(1 + kt)^{2p} - ‖w_I‖² > 0`.
Notice that `(1 - h²) γ + h² = γ + (1 - γ) h² ≥ γ` holds uniformly for all `h ∈ [0, 1]`. -/
theorem heavy_subset_margin_pos (M2p MI2p N k tp h s Q γ τ : ℝ)
    (hN : 0 < N) (hk0 : 0 < k) (hkN : k < N)
    (htp : 0 < tp) (hhs : h ^ 2 + s ^ 2 = 1)
    (hγ1 : γ ≤ 1) (hτ : τ < γ)
    (hQ : ((N - k) / N) * γ ≤ Q)
    (hconv : MI2p - 1 - (k / N) * (M2p - 1) ≥ -k * (N - k) * tp ^ 2 * τ) :
    1 + (k / N) * (M2p - 1) - k * N * tp ^ 2 * s ^ 2 * Q - k * (N - k) * tp ^ 2 * h ^ 2 < MI2p := by
  have hkNk : 0 < k * (N - k) * tp ^ 2 := by
    have : 0 < N - k := sub_pos.mpr hkN
    positivity
  have hQterm : k * (N - k) * tp ^ 2 * (s ^ 2 * γ) ≤ k * N * tp ^ 2 * s ^ 2 * Q := by
    have hcoeff : 0 ≤ k * N * tp ^ 2 * s ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hQ hcoeff
    have heq : k * N * tp ^ 2 * s ^ 2 * (((N - k) / N) * γ) = k * (N - k) * tp ^ 2 * (s ^ 2 * γ) := by
      field_simp [ne_of_gt hN]
    linarith
  have hγ_le : γ ≤ s ^ 2 * γ + h ^ 2 := by
    have hs2 : s ^ 2 = 1 - h ^ 2 := by linarith
    have h1 : 0 ≤ (1 - γ) * h ^ 2 := by nlinarith
    rw [hs2]
    linarith
  have hpos : 0 < k * (N - k) * tp ^ 2 * (s ^ 2 * γ + h ^ 2 - τ) := by
    exact mul_pos hkNk (by linarith)
  linarith

/-- Light-subset (`r = 0`) squared-norm upper bound. -/
theorem light_subset_margin_pos (k h u kp2 : ℝ)
    (hu0 : 0 ≤ u) (hh : 0 ≤ h ^ 2) (hmargin : k ^ 2 * h ^ 2 < kp2 - u) :
    k ^ 2 * h ^ 2 + (1 - h ^ 2) * u < kp2 := by
  have : 0 ≤ h ^ 2 * u := mul_nonneg hh hu0
  linarith

/-- Exact quadratic convexity deficit lemma: if `x ↦ (C/2) x² - g(x)` is convex on `[0, b]`,
then for all `θ ∈ [0, 1]` the secant deficit satisfies
`g(θ b) - g(0) - θ (g(b) - g(0)) ≥ -(C/2) θ (1 - θ) b²`. -/
theorem secant_deficit_from_convex (g : ℝ → ℝ) (C b θ : ℝ)
    (hb : 0 ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hconv : ConvexOn ℝ (Set.Icc 0 b) (fun x => (C / 2) * x ^ 2 - g x)) :
    -(C / 2) * θ * (1 - θ) * b ^ 2 ≤ g (θ * b) - g 0 - θ * (g b - g 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
  have hb_mem : b ∈ Set.Icc 0 b := ⟨hb, le_rfl⟩
  have hineq := hconv.2 h0 hb_mem (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hineq
  linarith

/-- Exact convexity of `x ↦ p (2p - 1) x² - (1 + x)^{2p}` on `[0, ∞)` for `p ∈ (1/2, 1)`,
establishing the non-asymptotic upper bound `g''(x) ≤ 2p(2p-1)` on `(1 + x)^{2p}`. -/
theorem convex_aux_rpow (p : ℝ) (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => p * (2 * p - 1) * x ^ 2 - (1 + x) ^ (2 * p)) := by
  let f : ℝ → ℝ := fun x => p * (2 * p - 1) * x ^ 2 - (1 + x) ^ (2 * p)
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuous_const.mul (continuous_pow 2)).continuousOn
    · refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
      intro x hx
      left
      have : (0 : ℝ) ≤ x := hx
      linarith
  have hd1 : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt f (2 * p * (2 * p - 1) * x - 2 * p * (1 + x) ^ (2 * p - 1)) x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx1 : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun t : ℝ => p * (2 * p - 1) * t ^ 2) (2 * p * (2 * p - 1) * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (p * (2 * p - 1))
      convert this using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (2 * p)) (2 * p * (1 + x) ^ (2 * p - 1)) x := by
      have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hrp := hadd.rpow_const (p := 2 * p) (Or.inl (ne_of_gt hx1))
      convert hrp using 1; ring
    exact h1.sub h2
  have hd2 : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (fun t : ℝ => 2 * p * (2 * p - 1) * t - 2 * p * (1 + t) ^ (2 * p - 1))
        (2 * p * (2 * p - 1) * (1 - (1 + x) ^ (2 * p - 2))) x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx1 : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun t : ℝ => 2 * p * (2 * p - 1) * t) (2 * p * (2 * p - 1)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * p * (2 * p - 1))
    have h2 : HasDerivAt (fun t : ℝ => 2 * p * (1 + t) ^ (2 * p - 1))
        (2 * p * (2 * p - 1) * (1 + x) ^ (2 * p - 2)) x := by
      have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hrp := (hadd.rpow_const (p := 2 * p - 1) (Or.inl (ne_of_gt hx1))).const_mul (2 * p)
      have hexp : (2 * p - 1) - 1 = 2 * p - 2 := by ring
      rw [hexp] at hrp
      convert hrp using 1; ring
    convert h1.sub h2 using 1; ring
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) hf_cont ?_ ?_ ?_
  · intro x hx
    exact (hd1 x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    have hderiv_eq : Set.EqOn (deriv f)
        (fun t : ℝ => 2 * p * (2 * p - 1) * t - 2 * p * (1 + t) ^ (2 * p - 1))
        (interior (Set.Ici 0)) := fun t ht => (hd1 t ht).deriv
    exact ((hd2 x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx) hderiv_eq)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hderiv_eq : Set.EqOn (deriv f)
        (fun t : ℝ => 2 * p * (2 * p - 1) * t - 2 * p * (1 + t) ^ (2 * p - 1))
        (interior (Set.Ici 0)) := fun t ht => (hd1 t ht).deriv
    have hd2_eq : deriv (deriv f) x = 2 * p * (2 * p - 1) * (1 - (1 + x) ^ (2 * p - 2)) :=
      ((hd2 x hx).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx) hderiv_eq)).deriv
    change 0 ≤ deriv (deriv f) x
    rw [hd2_eq]
    rw [interior_Ici, Set.mem_Ioi] at hx
    have h1x : (1 : ℝ) ≤ 1 + x := by linarith
    have hexp : 2 * p - 2 ≤ 0 := by linarith
    have hrpow_le : (1 + x) ^ (2 * p - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1x hexp
    have hcoeff : 0 ≤ 2 * p * (2 * p - 1) := by nlinarith
    exact mul_nonneg hcoeff (sub_nonneg.mpr hrpow_le)

/-- Combined non-asymptotic power secant bound: for all `p ∈ (1/2, 1)`, `N > 0`,
`0 ≤ k ≤ N`, and `t ≥ 0`:
`(1 + k t)^{2p} - 1 - (k/N)((1 + N t)^{2p} - 1) ≥ -p (2p - 1) k (N - k) t²`. -/
theorem rpow_secant_deficit (p N k t : ℝ)
    (hp1 : (1 : ℝ) / 2 < p) (hp2 : p < 1)
    (hN : 0 < N) (hk0 : 0 ≤ k) (hkN : k ≤ N) (ht : 0 ≤ t) :
    -(p * (2 * p - 1)) * k * (N - k) * t ^ 2 ≤
      (1 + k * t) ^ (2 * p) - 1 - (k / N) * ((1 + N * t) ^ (2 * p) - 1) := by
  have hconv_Ici := convex_aux_rpow p hp1 hp2
  have hconv_Icc : ConvexOn ℝ (Set.Icc 0 (N * t))
      (fun x => (2 * p * (2 * p - 1) / 2) * x ^ 2 - (1 + x) ^ (2 * p)) := by
    have hsub : Set.Icc (0 : ℝ) (N * t) ⊆ Set.Ici 0 := fun x hx => hx.1
    convert hconv_Ici.subset hsub (convex_Icc 0 (N * t)) using 1
    ext x; ring
  have hsec := secant_deficit_from_convex (fun x => (1 + x) ^ (2 * p))
    (2 * p * (2 * p - 1)) (N * t) (k / N)
    (mul_nonneg (le_of_lt hN) ht)
    (div_nonneg hk0 (le_of_lt hN))
    ((div_le_one hN).mpr hkN)
    hconv_Icc
  have htheta_b : (k / N) * (N * t) = k * t := by field_simp [ne_of_gt hN]
  have h0 : ((1 : ℝ) + 0) ^ (2 * p) = 1 := by simp
  rw [htheta_b, h0] at hsec
  have hlhs : -(2 * p * (2 * p - 1) / 2) * (k / N) * (1 - k / N) * (N * t) ^ 2 =
      -(p * (2 * p - 1)) * k * (N - k) * t ^ 2 := by
    field_simp [ne_of_gt hN]
  linarith

/-- Exact chord-sum identity `∑_{j=0}^{k-1} (k - j) j² = k² (k² - 1) / 12` (index `j = 0` adds `0`). -/
theorem chord_weight_sum (k : ℕ) :
    ∑ j ∈ Finset.range k, ((k : ℝ) - (j : ℝ)) * (j : ℝ) ^ 2 =
      (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / 12 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range m, (((m + 1 : ℕ) : ℝ) - (j : ℝ)) * (j : ℝ) ^ 2 =
        ∑ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) * (j : ℝ) ^ 2 +
        ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have hsq : ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 =
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
      clear ih hsplit
      induction m with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        push_cast; ring
    rw [hsplit, ih, hsq]
    push_cast; ring

/-- Elementary logarithm inequality: `4 ln x < x² - 1` for all `x ≥ 2`. -/
theorem four_log_lt_sq_sub_one (x : ℝ) (hx : 2 ≤ x) :
    4 * Real.log x < x ^ 2 - 1 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2 : 4 * Real.log 2 < (2 : ℝ) ^ 2 - 1 := by linarith
  have hmono : ∀ y : ℝ, 2 ≤ y → 4 * Real.log 2 - ((2 : ℝ) ^ 2 - 1) ≥
      4 * Real.log y - (y ^ 2 - 1) := by
    intro y hy
    let g : ℝ → ℝ := fun t => t ^ 2 - 1 - 4 * Real.log t
    have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) y,
        HasDerivAt g (2 * t - 4 / t) t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
      have h2' : HasDerivAt (fun u : ℝ => 4 * Real.log u) (4 / t) t := by
        convert (Real.hasDerivAt_log ht0).const_mul 4 using 1; ring
      exact h1.sub h2'
    have hnonneg : ∀ t ∈ interior (Set.Icc (2 : ℝ) y), 0 ≤ deriv g t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Set.Icc (2 : ℝ) y := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv]
      have htpos : 0 < t := by linarith [ht.1]
      rw [sub_nonneg, div_le_iff₀ htpos]
      nlinarith [ht.1]
    have hcont : ContinuousOn g (Set.Icc 2 y) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 2 y)) := by
      intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
    have hmon := monotoneOn_of_deriv_nonneg (convex_Icc 2 y) hcont hdiff hnonneg
    have hle := hmon ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    dsimp [g] at hle
    linarith
  have hstep := hmono x hx
  linarith

/-- Convex quadratic uniqueness: if `A > 0` and `F(h) = A h² + B h + C` satisfies
`F(0) > 0`, `F(h₁) < 0`, and `F(1) < 0` with `0 < h₁ < 1`, then `F` has a unique root
in `[0, 1]`, and that root lies strictly in `(0, h₁)`. -/
theorem balance_quad_unique_root (A B C h₁ : ℝ)
    (hA : 0 < A) (hh1_0 : 0 < h₁) (hh1_1 : h₁ < 1)
    (hF0 : 0 < C)
    (hFh1 : A * h₁ ^ 2 + B * h₁ + C < 0)
    (hF1 : A * 1 ^ 2 + B * 1 + C < 0) :
    (∃! h : ℝ, h ∈ Set.Icc (0 : ℝ) 1 ∧ A * h ^ 2 + B * h + C = 0) ∧
    (∀ h ∈ Set.Icc (0 : ℝ) 1, A * h ^ 2 + B * h + C = 0 → h ∈ Set.Ioo 0 h₁) := by
  let F : ℝ → ℝ := fun h => A * h ^ 2 + B * h + C
  have hcont : ContinuousOn F (Set.Icc 0 h₁) := by fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (F h₁) (F 0) := by
    dsimp [F]; constructor <;> linarith
  have hIcc_sub := intermediate_value_Icc' (le_of_lt hh1_0) hcont h0_mem
  rcases hIcc_sub with ⟨r, ⟨hr0, hrh1⟩, hFr⟩
  have hr_pos : 0 < r := by
    by_contra hle
    have hr_eq : r = 0 := le_antisymm (not_lt.mp hle) hr0
    rw [hr_eq] at hFr
    dsimp [F] at hFr; linarith
  have hr_lt : r < h₁ := by
    by_contra hge
    have hr_eq : r = h₁ := le_antisymm hrh1 (not_lt.mp hge)
    rw [hr_eq] at hFr
    dsimp [F] at hFr; linarith
  have huniq : ∀ y ∈ Set.Icc (0 : ℝ) 1, A * y ^ 2 + B * y + C = 0 → y = r := by
    intro y ⟨_, hy1⟩ hFy
    by_contra hne
    have hfac : (y - r) * (A * (y + r) + B) = 0 := by
      dsimp [F] at hFr
      linear_combination hFy - hFr
    have hsum : A * (y + r) + B = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    have hF1_eq : A * 1 ^ 2 + B * 1 + C = A * (1 - r) * (1 - y) := by
      dsimp [F] at hFr
      linear_combination hFr + (1 - r) * hsum
    have h1r : 0 < 1 - r := by linarith
    have h1y : 0 ≤ 1 - y := by linarith
    have hprod : 0 ≤ A * (1 - r) * (1 - y) := mul_nonneg (mul_nonneg (le_of_lt hA) (le_of_lt h1r)) h1y
    linarith
  refine ⟨⟨r, ⟨⟨hr0, le_of_lt (lt_trans hr_lt hh1_1)⟩, hFr⟩, fun y ⟨hyI, hFy⟩ => huniq y hyI hFy⟩, ?_⟩
  intro h hhI hFh
  rw [huniq h hhI hFh]
  exact ⟨hr_pos, hr_lt⟩

/-- Explicit quantitative gap between `k^{2p}` and `‖U‖²` for any `k`-element subset
of the `N`-point arc with `sin α = 2/5` and `1 - p ≤ 1 / (10 (N - 1)²)`:
if `‖U‖² / k² ≤ 1 - 4 (k² - 1) / (75 (N - 1)²)`, then
`k^{2p} - ‖U‖² > k² * (4 / (500 (N - 1)²))`. -/
theorem arc_subset_quantitative_gap (N k p uSq : ℝ)
    (hN : 2 ≤ N) (hk : 2 ≤ k)
    (hp : 1 - p ≤ 1 / (10 * (N - 1) ^ 2))
    (hu : uSq / k ^ 2 ≤ 1 - 4 * (k ^ 2 - 1) / (75 * (N - 1) ^ 2)) :
    k ^ 2 * (4 / (500 * (N - 1) ^ 2)) < k ^ (2 * p) - uSq := by
  have hk_pos : 0 < k := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hN1_pos : 0 < (N - 1) ^ 2 := by positivity
  have hlog_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlog2 : (3 / 5 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogk : (3 / 5 : ℝ) < Real.log k := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hk)
  have h4log : 4 * Real.log k < k ^ 2 - 1 := four_log_lt_sq_sub_one k hk
  -- k^{-2(1-p)} = exp(-2(1-p) log k) ≥ 1 - 2(1-p) log k
  have hexp_ge : 1 - 2 * (1 - p) * Real.log k ≤ k ^ (2 * p - 2) := by
    rw [Real.rpow_def_of_pos hk_pos]
    have h1 := Real.add_one_le_exp (Real.log k * (2 * p - 2))
    have heq : Real.log k * (2 * p - 2) + 1 = 1 - 2 * (1 - p) * Real.log k := by ring
    linarith
  have h2p_bound : 2 * (1 - p) * Real.log k ≤ 15 * Real.log k / (75 * (N - 1) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hp (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hlog_pos))
    have hrew : 1 / (10 * (N - 1) ^ 2) * (2 * Real.log k) = 15 * Real.log k / (75 * (N - 1) ^ 2) := by
      field_simp [ne_of_gt hN1_pos]; ring
    linarith
  have h16log : 16 * Real.log k / (75 * (N - 1) ^ 2) < 4 * (k ^ 2 - 1) / (75 * (N - 1) ^ 2) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith
  have hgap_norm : 4 / (500 * (N - 1) ^ 2) < Real.log k / (75 * (N - 1) ^ 2) := by
    have hnum : (3 / 5 : ℝ) / (75 * (N - 1) ^ 2) = 4 / (500 * (N - 1) ^ 2) := by
      field_simp [ne_of_gt hN1_pos]; ring
    rw [← hnum]
    exact div_lt_div_of_pos_right hlogk (by positivity)
  have hnorm_gap : 4 / (500 * (N - 1) ^ 2) < k ^ (2 * p - 2) - uSq / k ^ 2 := by
    have hdiff : Real.log k / (75 * (N - 1) ^ 2) =
        16 * Real.log k / (75 * (N - 1) ^ 2) - 15 * Real.log k / (75 * (N - 1) ^ 2) := by
      field_simp [ne_of_gt hN1_pos]; ring
    linarith
  have hmul_k2 := mul_lt_mul_of_pos_left hnorm_gap (by positivity : 0 < k ^ 2)
  have hk2_rpow : k ^ 2 * k ^ (2 * p - 2) = k ^ (2 * p) := by
    rw [← Real.rpow_natCast k 2, ← Real.rpow_add hk_pos]
    congr 1; push_cast; ring
  have hk2_div : k ^ 2 * (uSq / k ^ 2) = uSq := by field_simp [ne_of_gt hk_pos]
  linarith

end ThreeDimensionalBranching
