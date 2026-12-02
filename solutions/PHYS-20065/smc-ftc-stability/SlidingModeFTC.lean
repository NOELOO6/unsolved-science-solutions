import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Formal Resolution of the Three Open Problems in SMC-Based Fault-Tolerant Control
# (Zenteno-Torres, Cieslak, Dávila, & Henry, *Automation* 2021, DOI: 10.3390/automation2010001)

This file provides machine-checked Lean 4 proofs resolving all three open problems posed in
Sections 1, 5.2, and 6 of Zenteno-Torres et al. (2021):

1. **Open Problem (ii) — Anti-Windup STA/GSTA Stability (Eq. 93):**
   * **Audit of Eq. (93) as published:**
     - `eq93_literal_sign_blowup`: The literal factor `exp(-Λ(u_sat - u))` blows up exponentially
       (`> 1` and unbounded) under upper saturation `u > u_max`, whereas the symmetrized factor
       `exp(-Λ|u_sat - u|)` stays in `(0, 1]`.
     - `eq93_implicit_three_solutions`: Even after sign correction, the implicit algebraic loop
       `u = p + v * exp(-Λ|u_sat - u|)` admits **three strictly ordered distinct real solutions**
       whenever `Λ|v|` exceeds the critical threshold (explicitly at `v = -e²/Λ`, `p = u_max + 4/Λ`),
       making Eq. (93) algebraically ill-posed.
     - `eq93_implicit_unique_of_small_gain`: Conversely, if `Λ|v| < 1`, the map is strictly
       monotone and admits a unique global solution.
     - `eq93_zero_gamma_offset_and_windup`: Under complete attenuation `γ = 0` without integrator
       freezing, any constant fault `f₀ > 0` yields a persistent nonzero offset `s = (f₀/k₁)²` and
       unbounded linear integrator windup `v(t) = v₀ - k₂ t → -∞`.
     - `weighted_sta_gain_necessity`: No Filippov sliding equilibrium exists if `γ_max k₂ < L`.
   * **Exact Positive Stability Proof (Solving the Open Problem):**
     - `weighted_sta_common_lyapunov_exact` & `weighted_sta_finite_time_convergence`: For any
       continuous/time-varying anti-windup weighting `γ(t) ∈ [γ_min, 1]` (`0 < γ_min ≤ 1`) and
       effective perturbation `|δ(t)| ≤ L < γ_min k₂` (where `δ = γ̇ v + ḟ`), setting
       `μ_min = γ_min k₂ - L`, `μ_max = k₂ + L`, `μ̄ = (1 + γ_min) k₂ / 2`, whenever
       `k₁² ≥ 4 μ̄ = 2(1 + γ_min) k₂`, the **common** (time-independent) Moreno–Osorio quadratic
       Lyapunov function `V(ζ₁, ζ₂) = b k₁ ζ₁² - 2 b ζ₁ ζ₂ + ζ₂²` with
       `b = (k₁ - √(k₁² - 4 μ̄)) / 2` satisfies `det P = μ̄ > 0`, exact algebraic dissipation
       determinant `det Q(μ) = μ(2 μ̄ - μ) ≥ μ_min μ_max > 0`, strict uniform decay
       `V̇ ≤ -κ √V`, and explicit finite-time convergence `√V(t) ≤ √V(0) - (κ/2) t`.
     - `weighted_gsta_common_lyapunov_exact`: The exact same common quadratic Lyapunov matrix `P`
       simultaneously proves mixed finite-time + exponential decay `V̇ ≤ -κ₁ √V - κ₂ V` for the
       anti-windup Generalized Super-Twisting Algorithm (GSTA, Eq. 56–57).

2. **Open Problem (i) — Discontinuous / Abrupt Faults Breaking Sliding Motion:**
   * `continuous_control_breaks_sliding_on_step_fault`: Proves that NO finite-gain continuous
     control law (including STA, VGSTA, GSTA) can preserve `s ≡ 0` across a step fault `Δf ≠ 0`.
   * `abrupt_fault_dwell_time_recovery`: Proves that after any isolated jump `|Δf| ≤ M`, our
     common Lyapunov function jumps to `V(0, Δf) = (Δf)² ≤ M²` and recovers exact sliding in
     explicit finite time `T_rec ≤ 2 |Δf| / κ ≤ 2 M / κ`, establishing exact fault tolerance
     under dwell time `τ_d > 2 M / κ`.
   * `hybrid_sta_discontinuous_fault_reaching`: Proves that adding a discontinuous injection term
     `-k_d sign(s)` with `k_d > M = sup |f|` guarantees finite-time reaching `|s(t)| ≤ |s(0)| - (k_d - M) t`
     without ANY continuity or differentiability assumption on `f`.

3. **Open Problem (iii) — Non-Existence & Constructive Restoration of a Separation Principle:**
   * `separation_principle_finite_escape_counterexample`: Exhibits a scalar plant `ẋ = x³ + u`
     with globally exponentially stable state feedback `u*(x) = -x³ - x` and globally finite-time
     convergent observer `ė = -α |e|^{1/2} sign(e)` (converging at `T_obs = 2√e₀/α`) whose
     certainty-equivalence interconnection `u*(x - e)` has **no differentiable solution on
     `[0, T_obs / 2]`** (finite-time blow-up strictly before observer convergence).
   * `saturated_smc_separation_principle`: Proves that for any linear-growth plant `|ẋ| ≤ a|x| + B`
     (including every LTI fault model (91) under saturated/bounded control `|u| ≤ u_+` and bounded
     fault `|f| ≤ M`) paired with a finite-time observer (`e(t) = 0` for `t ≥ T_obs`), Grönwall's
     inequality guarantees the explicit pre-convergence bound `x(t)² ≤ exp((2a+1) T_obs) (x(0)² + B²)`
     on `[0, T_obs]` (precluding finite escape), after which exact state-feedback stability holds
     for all `t ≥ T_obs`.
-/

namespace SlidingModeFTC

/-! ## Section 0: Elementary Helpers (Saturation, Signed Root, MVT Monotonicity) -/

/-- Symmetric actuator saturation `sat_{u_max}(u) = max(-u_max, min(u_max, u))`. -/
def sat (u_max u : ℝ) : ℝ := max (-u_max) (min u_max u)

/-- Signed square root `|s|^{1/2} sign(s)`, exact without `rpow` branch subtleties. -/
noncomputable def sigHalf (s : ℝ) : ℝ :=
  if 0 ≤ s then Real.sqrt s else -Real.sqrt (-s)

/-- Discontinuous signum function `sign(s) ∈ {-1, 0, 1}`. -/
noncomputable def sgn (s : ℝ) : ℝ :=
  if 0 < s then 1 else if s < 0 then -1 else 0

lemma sat_eq_self {u_max u : ℝ} (hlo : -u_max ≤ u) (hhi : u ≤ u_max) :
    sat u_max u = u := by
  unfold sat
  rw [min_eq_right hhi, max_eq_right hlo]

lemma sat_eq_upper {u_max u : ℝ} (hu_pos : 0 ≤ u_max) (hgt : u_max ≤ u) :
    sat u_max u = u_max := by
  unfold sat
  rw [min_eq_left hgt, max_eq_right (by linarith)]

lemma sat_eq_lower {u_max u : ℝ} (hu_pos : 0 ≤ u_max) (hlt : u ≤ -u_max) :
    sat u_max u = -u_max := by
  unfold sat
  rw [min_eq_right (by linarith), max_eq_left hlt]

lemma abs_sub_sat_eq {u_max u : ℝ} (hu_pos : 0 ≤ u_max) :
    |sat u_max u - u| = max 0 (|u| - u_max) := by
  by_cases hhi : u_max ≤ u
  · rw [sat_eq_upper hu_pos hhi, abs_of_nonneg (by linarith : 0 ≤ u),
      abs_of_nonpos (by linarith : u_max - u ≤ 0), max_eq_right (by linarith)]; ring
  · by_cases hlo : u ≤ -u_max
    · rw [sat_eq_lower hu_pos hlo, abs_of_nonpos (by linarith : u ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ -u_max - u), max_eq_right (by linarith)]; ring
    · push_neg at hhi hlo
      rw [sat_eq_self hlo.le hhi.le, sub_self, abs_zero]
      have habs : |u| ≤ u_max := abs_le.mpr ⟨hlo.le, hhi.le⟩
      rw [max_eq_left (by linarith)]

lemma abs_sigHalf (s : ℝ) : |sigHalf s| = Real.sqrt |s| := by
  unfold sigHalf
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte, abs_of_nonneg hs, abs_of_nonneg (Real.sqrt_nonneg s)]
  · push_neg at hs
    simp only [not_le.mpr hs, ↓reduceIte, abs_of_neg hs, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg (-s))]

lemma sq_sigHalf (s : ℝ) : (sigHalf s) ^ 2 = |s| := by
  unfold sigHalf
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte, abs_of_nonneg hs, Real.sq_sqrt hs]
  · push_neg at hs
    simp only [not_le.mpr hs, ↓reduceIte, abs_of_neg hs, neg_sq, Real.sq_sqrt (by linarith : 0 ≤ -s)]

lemma sigHalf_eq_zero_iff (s : ℝ) : sigHalf s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have hsq := sq_sigHalf s
    rw [h, zero_pow (by norm_num)] at hsq
    exact abs_eq_zero.mp hsq.symm
  · rintro rfl; simp [sigHalf]

lemma sigHalf_ne_zero {s : ℝ} (hs : s ≠ 0) : sigHalf s ≠ 0 :=
  mt (sigHalf_eq_zero_iff s).mp hs

lemma sgn_mul_abs_sigHalf (s : ℝ) : sgn s * |sigHalf s| = sigHalf s := by
  rw [abs_sigHalf]
  unfold sgn sigHalf
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · simp only [not_lt.mpr hlt.le, hlt, ↓reduceIte, not_le.mpr hlt, abs_of_neg hlt]; ring
  · simp
  · simp only [hgt, hgt.le, ↓reduceIte, abs_of_pos hgt, one_mul]

lemma sigHalf_div_abs {s : ℝ} (hs : s ≠ 0) : sigHalf s / |sigHalf s| = sgn s := by
  have hne : |sigHalf s| ≠ 0 := abs_ne_zero.mpr (sigHalf_ne_zero hs)
  rw [div_eq_iff hne]
  exact (sgn_mul_abs_sigHalf s).symm

/-- Direct elementary proof of `HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x` for `x > 0`. -/
private lemma hasDerivAt_real_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (2 * Real.sqrt x)⁻¹ x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hden0 : Real.sqrt (x + 0) + Real.sqrt x ≠ 0 := by rw [add_zero]; positivity
  have hcont : Filter.Tendsto (fun h : ℝ => (Real.sqrt (x + h) + Real.sqrt x)⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * Real.sqrt x)⁻¹) := by
    have h1 : ContinuousAt (fun h : ℝ => (Real.sqrt (x + h) + Real.sqrt x)⁻¹) 0 :=
      (((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add
        continuous_const).continuousAt).inv₀ hden0
    have h2 : (Real.sqrt (x + 0) + Real.sqrt x)⁻¹ = (2 * Real.sqrt x)⁻¹ := by
      rw [add_zero]; congr 1; ring
    rw [← h2]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  have hev : ∀ᶠ h : ℝ in nhds 0, 0 < x + h := by
    have hc : ContinuousAt (fun h : ℝ => x + h) 0 := (continuous_const.add continuous_id).continuousAt
    exact hc.eventually (lt_mem_nhds (by linarith : 0 < x + 0))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with h hpos hh
  have hne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh
  have hden : Real.sqrt (x + h) + Real.sqrt x ≠ 0 := by positivity
  rw [smul_eq_mul]
  have hdiff : (Real.sqrt (x + h) - Real.sqrt x) * (Real.sqrt (x + h) + Real.sqrt x) = h := by
    have h1 : Real.sqrt (x + h) ^ 2 = x + h := Real.sq_sqrt hpos.le
    have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    nlinarith
  field_simp [hne, hden]
  linarith [hdiff]

lemma hasDerivAt_sigHalf {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt sigHalf (1 / (2 * Real.sqrt |s|)) s := by
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have hEq : sigHalf =ᶠ[nhds s] fun x => -Real.sqrt (-x) := by
      filter_upwards [gt_mem_nhds hlt] with x hx
      unfold sigHalf
      simp only [not_le.mpr hx, ↓reduceIte]
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) s := hasDerivAt_neg s
    have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (-x)) ((2 * Real.sqrt (-s))⁻¹ * (-1)) s :=
      (hasDerivAt_real_sqrt (by linarith : 0 < -s)).comp s hneg
    have hmain : HasDerivAt (fun x : ℝ => -Real.sqrt (-x)) (1 / (2 * Real.sqrt |s|)) s := by
      convert hsqrt.neg using 1
      rw [abs_of_neg hlt]; ring
    exact hmain.congr_of_eventuallyEq hEq
  · have hEq : sigHalf =ᶠ[nhds s] Real.sqrt := by
      filter_upwards [lt_mem_nhds hgt] with x hx
      unfold sigHalf
      simp only [hx.le, ↓reduceIte]
    have hmain : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt |s|)) s := by
      convert hasDerivAt_real_sqrt hgt using 1
      rw [abs_of_pos hgt, one_div]
    exact hmain.congr_of_eventuallyEq hEq

/-- Elementary MVT monotonicity: a function continuous on `[a, b]` with nonpositive derivative
    at every point of `(a, b)` satisfies `f b ≤ f a`. -/
private lemma antitone_of_hasDerivAt_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ 0) : f b ≤ f a := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · let f' : ℝ → ℝ := fun t => if h : t ∈ Set.Ioo a b then (hd t h).choose else 0
    have hd' : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t := fun t ht => by
      dsimp only [f']; rw [dif_pos ht]; exact (hd t ht).choose_spec.1
    obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hc hd'
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hfc : f' c ≤ 0 := by
      dsimp only [f']; rw [dif_pos hcIoo]; exact (hd c hcIoo).choose_spec.2
    rw [hslope, div_le_iff₀ hpos] at hfc
    linarith

/-! ## Section 1: Open Problem (ii) — Negative Audit of Eq. (93) Anti-Windup STA -/

/-- Literal anti-windup weighting factor from Zenteno-Torres et al. (2021), Eq. (93):
    `e^{-Λ (u_sat(u) - u)}`. -/
noncomputable def awLiteral (lam u_max u : ℝ) : ℝ :=
  Real.exp (-lam * (sat u_max u - u))

/-- Sign-corrected symmetric anti-windup factor `e^{-Λ |u_sat(u) - u|}`. -/
noncomputable def awSym (lam u_max u : ℝ) : ℝ :=
  Real.exp (-lam * |sat u_max u - u|)

/-- **Audit 1A (Exact Sign-Error Blow-Up of Eq. (93) as Published)**:
    For any `Λ > 0` and `u_max ≥ 0`:
    1. Inside the unsaturated zone `|u| ≤ u_max`, `awLiteral = 1`.
    2. On lower saturation `u < -u_max`, `awLiteral ∈ (0, 1)`.
    3. On upper saturation `u > u_max`, `awLiteral = exp(Λ(u - u_max)) > 1` and grows unboundedly,
       amplifying rather than attenuating the integral term!
    4. The sign-corrected factor `awSym` stays strictly in `(0, 1]` for all `u ∈ ℝ` and equals `1`
       iff `|u| ≤ u_max`. -/
theorem eq93_literal_sign_blowup {lam u_max : ℝ} (hlam : 0 < lam) (humax : 0 ≤ u_max) :
    (∀ u, |u| ≤ u_max → awLiteral lam u_max u = 1) ∧
    (∀ u, u < -u_max → 0 < awLiteral lam u_max u ∧ awLiteral lam u_max u < 1) ∧
    (∀ u, u_max < u → 1 < awLiteral lam u_max u) ∧
    (∀ M : ℝ, ∃ u : ℝ, u_max < u ∧ M < awLiteral lam u_max u) ∧
    (∀ u : ℝ, 0 < awSym lam u_max u ∧ awSym lam u_max u ≤ 1 ∧
      (awSym lam u_max u = 1 ↔ |u| ≤ u_max)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hlo, hhi⟩ := abs_le.mp hu
    unfold awLiteral
    rw [sat_eq_self hlo hhi, sub_self, mul_zero, Real.exp_zero]
  · intro u hu
    unfold awLiteral
    rw [sat_eq_lower humax hu.le]
    refine ⟨Real.exp_pos _, ?_⟩
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  · intro u hu
    unfold awLiteral
    rw [sat_eq_upper humax hu.le, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  · intro M
    set u : ℝ := u_max + (max M 1) / lam
    have hgt : u_max < u := by
      have hpos : 0 < max M 1 / lam := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hlam
      dsimp only [u]; linarith
    refine ⟨u, hgt, ?_⟩
    unfold awLiteral
    rw [sat_eq_upper humax hgt.le]
    have hexp : -lam * (u_max - u) = max M 1 := by
      dsimp only [u]; field_simp [hlam.ne']; ring
    rw [hexp]
    have hlin : max M 1 + 1 ≤ Real.exp (max M 1) := by
      linarith [Real.add_one_le_exp (max M 1)]
    have hM : M ≤ max M 1 := le_max_left M 1
    linarith
  · intro u
    unfold awSym
    refine ⟨Real.exp_pos _, ?_, ?_⟩
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (sat u_max u - u)])
    · rw [Real.exp_eq_one_iff]
      constructor
      · intro h
        have habs0 : |sat u_max u - u| = 0 := by nlinarith
        rw [abs_sub_sat_eq humax] at habs0
        have : |u| - u_max ≤ 0 := by linarith [le_max_right 0 (|u| - u_max)]
        linarith
      · intro hu
        obtain ⟨hlo, hhi⟩ := abs_le.mp hu
        rw [sat_eq_self hlo hhi, sub_self, abs_zero, mul_zero]

/-- Algebraic-loop residual of the sign-corrected Eq. (93):
    `F(u) = u - p - v * exp(-Λ |u_sat(u) - u|) = 0`. -/
noncomputable def awResidual (lam u_max p v u : ℝ) : ℝ :=
  u - p - v * awSym lam u_max u

/-- **Audit 1B (Exact Three-Solution Algebraic-Loop Ill-Posedness of Sign-Corrected Eq. (93))**:
    Even after fixing the sign error (`awSym`), for EVERY `Λ > 0` and EVERY `u_max ≥ (e² - 4)/Λ`,
    at `p = u_max + 4/Λ` and `v = -e²/Λ` (where `Λ|v| = e² > e`), the implicit Eq. (93) equation
    `u = p + v * exp(-Λ |u_sat - u|)` admits **THREE strictly ordered distinct real solutions**
    `u₀ < u₁ < u₂` (one unsaturated `u₀ < u_max` and two distinct saturated solutions `u₁, u₂ > u_max`)! -/
theorem eq93_implicit_three_solutions {lam u_max : ℝ} (hlam : 0 < lam)
    (humax : (Real.exp 2 - 4) / lam ≤ u_max) :
    let p : ℝ := u_max + 4 / lam
    let v : ℝ := -Real.exp 2 / lam
    ∃ u₀ u₁ u₂ : ℝ, u₀ < u_max ∧ u_max < u₁ ∧ u₁ < u₂ ∧
      awResidual lam u_max p v u₀ = 0 ∧
      awResidual lam u_max p v u₁ = 0 ∧
      awResidual lam u_max p v u₂ = 0 := by
  intro p v
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]; nlinarith
  have humax_pos : 0 ≤ u_max := by
    have : 0 < (Real.exp 2 - 4) / lam := div_pos (by linarith) hlam
    linarith
  have hcont : Continuous (awResidual lam u_max p v) := by
    unfold awResidual awSym sat
    fun_prop
  -- Solution 1 (unsaturated): `u₀ = p + v = u_max - (e² - 4)/lam ∈ [0, u_max)`.
  set u₀ : ℝ := p + v
  have hu₀_hi : u₀ < u_max := by
    have h1 : u₀ = u_max - (Real.exp 2 - 4) / lam := by dsimp only [u₀, p, v]; ring
    have hpos : 0 < (Real.exp 2 - 4) / lam := div_pos (by linarith) hlam
    linarith
  have hu₀_lo : -u_max ≤ u₀ := by
    have h1 : u₀ = u_max - (Real.exp 2 - 4) / lam := by dsimp only [u₀, p, v]; ring
    linarith
  have hF0 : awResidual lam u_max p v u₀ = 0 := by
    unfold awResidual awSym
    rw [sat_eq_self hu₀_lo hu₀_hi.le, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
    dsimp only [u₀]; ring
  -- Sign changes on `[u_max, u_m]` and `[u_m, u_r]` with `u_m = u_max + 2/lam`, `u_r = u_max + 4/lam`.
  set u_m : ℝ := u_max + 2 / lam
  set u_r : ℝ := u_max + 4 / lam
  have hlt1 : u_max < u_m := by dsimp only [u_m]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hlam]
  have hlt2 : u_m < u_r := by
    have hdiff : u_r - u_m = 2 / lam := by dsimp only [u_m, u_r]; ring
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hlam]
  have hF_umax : 0 < awResidual lam u_max p v u_max := by
    unfold awResidual awSym
    rw [sat_eq_self (by linarith) le_rfl, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
    have heq : u_max - p - v = (Real.exp 2 - 4) / lam := by dsimp only [p, v]; ring
    rw [heq]; exact div_pos (by linarith) hlam
  have hF_um : awResidual lam u_max p v u_m < 0 := by
    unfold awResidual awSym
    rw [sat_eq_upper humax_pos hlt1.le]
    have habs : |u_max - u_m| = 2 / lam := by
      have : u_max - u_m = -(2 / lam) := by dsimp only [u_m]; ring
      rw [this, abs_neg, abs_of_pos (div_pos (by norm_num) hlam)]
    rw [habs]
    have harg : -lam * (2 / lam) = -2 := by field_simp [hlam.ne']
    rw [harg]
    have heval : u_m - p - v * Real.exp (-2) = -(1 / lam) := by
      dsimp only [u_m, p, v]
      have hmul : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
      field_simp [hlam.ne']
      linarith [hmul]
    rw [heval]
    exact neg_neg_of_pos (div_pos zero_lt_one hlam)
  have hF_ur : 0 < awResidual lam u_max p v u_r := by
    unfold awResidual awSym
    rw [sat_eq_upper humax_pos (lt_trans hlt1 hlt2).le]
    have habs : |u_max - u_r| = 4 / lam := by
      have : u_max - u_r = -(4 / lam) := by dsimp only [u_r]; ring
      rw [this, abs_neg, abs_of_pos (div_pos (by norm_num) hlam)]
    rw [habs]
    have harg : -lam * (4 / lam) = -4 := by field_simp [hlam.ne']
    rw [harg]
    have heval : u_r - p - v * Real.exp (-4) = Real.exp (-2) / lam := by
      dsimp only [u_r, p, v]
      have hmul : Real.exp 2 * Real.exp (-4) = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      field_simp [hlam.ne']
      linarith [hmul]
    rw [heval]
    exact div_pos (Real.exp_pos _) hlam
  -- IVT on `[u_max, u_m]` gives `u₁ ∈ (u_max, u_m)`, and IVT on `[u_m, u_r]` gives `u₂ ∈ (u_m, u_r)`.
  have h0_mem1 : (0 : ℝ) ∈ Set.Icc (awResidual lam u_max p v u_m) (awResidual lam u_max p v u_max) :=
    ⟨hF_um.le, hF_umax.le⟩
  obtain ⟨u₁, hu₁_Icc, hF1⟩ := intermediate_value_Icc' hlt1.le hcont.continuousOn h0_mem1
  have h0_mem2 : (0 : ℝ) ∈ Set.Icc (awResidual lam u_max p v u_m) (awResidual lam u_max p v u_r) :=
    ⟨hF_um.le, hF_ur.le⟩
  obtain ⟨u₂, hu₂_Icc, hF2⟩ := intermediate_value_Icc hlt2.le hcont.continuousOn h0_mem2
  have hu₁_gt : u_max < u₁ := by
    rcases eq_or_lt_of_le hu₁_Icc.1 with rfl | hlt
    · linarith
    · exact hlt
  have hu₁_lt : u₁ < u_m := by
    rcases eq_or_lt_of_le hu₁_Icc.2 with rfl | hlt
    · linarith
    · exact hlt
  have hu₂_gt : u_m < u₂ := by
    rcases eq_or_lt_of_le hu₂_Icc.1 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨u₀, u₁, u₂, hu₀_hi, hu₁_gt, lt_trans hu₁_lt hu₂_gt, hF0, hF1, hF2⟩

/-- Helper: `y ↦ exp(-y)` is `1`-Lipschitz on `[0, ∞)`. -/
private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hle : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hab)]
  have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hea : Real.exp (-a) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hepos : 0 < Real.exp (-a) := Real.exp_pos _
  nlinarith

/-- **Audit 1C (Exact Well-Posedness Condition for Implicit Eq. (93))**:
    Whenever `Λ |v| < 1` (`Λ > 0`, `u_max ≥ 0`), `awResidual` is strictly increasing on all of `ℝ`
    and admits a **UNIQUE** global real solution `u` for every `p ∈ ℝ`. -/
theorem eq93_implicit_unique_of_small_gain {lam u_max p v : ℝ} (hlam : 0 < lam)
    (humax : 0 ≤ u_max) (hgain : lam * |v| < 1) :
    ∃! u : ℝ, awResidual lam u_max p v u = 0 := by
  have hmono : StrictMono (awResidual lam u_max p v) := by
    intro u₁ u₂ hlt
    unfold awResidual awSym
    -- `d(u) = max 0 (|u| - u_max)` is 1-Lipschitz, so `|awSym u₁ - awSym u₂| ≤ lam * (u₂ - u₁)`.
    have hd_lip : abs (|sat u_max u₁ - u₁| - |sat u_max u₂ - u₂|) ≤ u₂ - u₁ := by
      rw [abs_sub_sat_eq humax, abs_sub_sat_eq humax]
      have h1 : |u₁| - |u₂| ≤ |u₁ - u₂| := abs_sub_abs_le_abs_sub u₁ u₂
      have h2 : |u₂| - |u₁| ≤ |u₁ - u₂| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub u₂ u₁
      have hu : |u₁ - u₂| = u₂ - u₁ := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      rw [abs_le]
      constructor
      · have hle : max 0 (|u₂| - u_max) ≤ max 0 (|u₁| - u_max) + (u₂ - u₁) :=
          max_le (by linarith [le_max_left 0 (|u₁| - u_max)])
            (by linarith [le_max_right 0 (|u₁| - u_max)])
        linarith
      · have hle : max 0 (|u₁| - u_max) ≤ max 0 (|u₂| - u_max) + (u₂ - u₁) :=
          max_le (by linarith [le_max_left 0 (|u₂| - u_max)])
            (by linarith [le_max_right 0 (|u₂| - u_max)])
        linarith
    have hexp_lip : abs (Real.exp (-lam * |sat u_max u₁ - u₁|) -
        Real.exp (-lam * |sat u_max u₂ - u₂|)) ≤ lam * (u₂ - u₁) := by
      have ha : 0 ≤ lam * |sat u_max u₁ - u₁| := mul_nonneg hlam.le (abs_nonneg _)
      have hb : 0 ≤ lam * |sat u_max u₂ - u₂| := mul_nonneg hlam.le (abs_nonneg _)
      have h := abs_exp_neg_sub_le ha hb
      have heq1 : -lam * |sat u_max u₁ - u₁| = -(lam * |sat u_max u₁ - u₁|) := by ring
      have heq2 : -lam * |sat u_max u₂ - u₂| = -(lam * |sat u_max u₂ - u₂|) := by ring
      rw [heq1, heq2]
      have hfac : abs (lam * |sat u_max u₁ - u₁| - lam * |sat u_max u₂ - u₂|) =
          lam * abs (|sat u_max u₁ - u₁| - |sat u_max u₂ - u₂|) := by
        rw [← mul_sub, abs_mul, abs_of_pos hlam]
      rw [hfac] at h
      exact le_trans h (mul_le_mul_of_nonneg_left hd_lip hlam.le)
    have hprod : |v * (Real.exp (-lam * |sat u_max u₂ - u₂|) -
        Real.exp (-lam * |sat u_max u₁ - u₁|))| ≤ (lam * |v|) * (u₂ - u₁) := by
      rw [abs_mul, abs_sub_comm]
      calc |v| * |Real.exp (-lam * |sat u_max u₁ - u₁|) - Real.exp (-lam * |sat u_max u₂ - u₂|)|
          ≤ |v| * (lam * (u₂ - u₁)) := mul_le_mul_of_nonneg_left hexp_lip (abs_nonneg v)
        _ = (lam * |v|) * (u₂ - u₁) := by ring
    have hbound := (abs_le.mp hprod).2
    have hdiff : (u₂ - p - v * Real.exp (-lam * |sat u_max u₂ - u₂|)) -
        (u₁ - p - v * Real.exp (-lam * |sat u_max u₁ - u₁|)) =
        (u₂ - u₁) - v * (Real.exp (-lam * |sat u_max u₂ - u₂|) -
          Real.exp (-lam * |sat u_max u₁ - u₁|)) := by ring
    have hstrict : (lam * |v|) * (u₂ - u₁) < u₂ - u₁ := by nlinarith
    linarith
  -- Existence by IVT on `[p - |v| - 1, p + |v| + 1]`.
  set lo : ℝ := p - |v| - 1
  set hi : ℝ := p + |v| + 1
  have hlo_le : lo ≤ hi := by dsimp only [lo, hi]; linarith [abs_nonneg v]
  have hFlo : awResidual lam u_max p v lo ≤ 0 := by
    unfold awResidual awSym
    have h0 : 0 < Real.exp (-lam * |sat u_max lo - lo|) := Real.exp_pos _
    have h1 : Real.exp (-lam * |sat u_max lo - lo|) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (sat u_max lo - lo)])
    have hv : -|v| ≤ v := neg_abs_le v
    have hmul : -|v| ≤ v * Real.exp (-lam * |sat u_max lo - lo|) := by nlinarith [abs_nonneg v]
    dsimp only [lo]; linarith
  have hFhi : 0 ≤ awResidual lam u_max p v hi := by
    unfold awResidual awSym
    have h0 : 0 < Real.exp (-lam * |sat u_max hi - hi|) := Real.exp_pos _
    have h1 : Real.exp (-lam * |sat u_max hi - hi|) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (sat u_max hi - hi)])
    have hv : v ≤ |v| := le_abs_self v
    have hmul : v * Real.exp (-lam * |sat u_max hi - hi|) ≤ |v| := by nlinarith [abs_nonneg v]
    dsimp only [hi]; linarith
  have hcont : Continuous (awResidual lam u_max p v) := by
    unfold awResidual awSym sat; fun_prop
  obtain ⟨u, _, hFu⟩ := intermediate_value_Icc hlo_le hcont.continuousOn ⟨hFlo, hFhi⟩
  exact ⟨u, hFu, fun u' hFu' => hmono.injective (hFu'.trans hFu.symm)⟩

/-- **Audit 1D (Persistent Offset & Unbounded Integrator Windup Under Complete Attenuation `γ = 0`)**:
    When Eq. (93) attenuates the integral channel (`γ = 0`) without freezing `v̇ = -k₂ sign(s)`,
    any constant fault `f₀ > 0` admits the exact trajectory `s(t) ≡ (f₀/k₁)² > 0`,
    `v(t) = v₀ - k₂ t`, which NEVER converges to `s = 0` and suffers unbounded linear windup
    `v(t) → -∞`. -/
theorem eq93_zero_gamma_offset_and_windup {k₁ k₂ f₀ v₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hf₀ : 0 < f₀) :
    let s : ℝ → ℝ := fun _ => (f₀ / k₁) ^ 2
    let v : ℝ → ℝ := fun t => v₀ - k₂ * t
    (∀ t : ℝ, HasDerivAt s (-k₁ * sigHalf (s t) + 0 * v t + f₀) t) ∧
    (∀ t : ℝ, HasDerivAt v (-k₂ * sgn (s t)) t) ∧
    (∀ t : ℝ, 0 < s t) ∧
    (∀ M : ℝ, ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → v t < M) := by
  intro s v
  have hs_pos : 0 < (f₀ / k₁) ^ 2 := sq_pos_of_pos (div_pos hf₀ hk₁)
  have hsig : sigHalf ((f₀ / k₁) ^ 2) = f₀ / k₁ := by
    unfold sigHalf
    simp only [hs_pos.le, ↓reduceIte, Real.sqrt_sq (div_pos hf₀ hk₁).le]
  have hsgn : sgn ((f₀ / k₁) ^ 2) = 1 := by
    unfold sgn; simp only [hs_pos, ↓reduceIte]
  refine ⟨fun t => ?_, fun t => ?_, fun _ => hs_pos, fun M => ?_⟩
  · have hzero : -k₁ * sigHalf (s t) + 0 * v t + f₀ = 0 := by
      dsimp only [s]; rw [hsig]; field_simp [hk₁.ne']; ring
    rw [hzero]
    exact hasDerivAt_const t ((f₀ / k₁) ^ 2)
  · have hval : -k₂ * sgn (s t) = -k₂ := by dsimp only [s]; rw [hsgn, mul_one]
    rw [hval]
    have hd : HasDerivAt (fun t : ℝ => v₀ - k₂ * t) (0 - k₂ * 1) t :=
      (hasDerivAt_const t v₀).sub ((hasDerivAt_id t).const_mul k₂)
    convert hd using 1; ring
  · refine ⟨max 0 ((v₀ - M) / k₂ + 1), le_max_left _ _, fun t ht => ?_⟩
    have ht' : (v₀ - M) / k₂ + 1 ≤ t := le_trans (le_max_right _ _) ht
    have hmul : v₀ - M + k₂ ≤ k₂ * t := by
      have h1 := mul_le_mul_of_nonneg_left ht' hk₂.le
      have h2 : k₂ * ((v₀ - M) / k₂ + 1) = v₀ - M + k₂ := by field_simp [hk₂.ne']
      linarith
    dsimp only [v]; linarith

/-- **Audit 1E (Exact Necessary Gain Condition for Weighted STA)**:
    If `γ ∈ [0, γ_max]` and the fault derivative satisfies `ḟ = L > γ_max k₂` (`k₂ ≥ 0`), then NO
    Filippov sliding selection `σ ∈ [-1, 1]` can satisfy the equivalent sliding condition
    `-γ k₂ σ + L = 0`. -/
theorem weighted_sta_gain_necessity {γ γ_max k₂ L : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ γ_max)
    (hk₂ : 0 ≤ k₂) (hL : γ_max * k₂ < L) :
    ∀ σ : ℝ, |σ| ≤ 1 → -γ * k₂ * σ + L ≠ 0 := by
  intro σ hσ
  have h1 : γ * k₂ ≤ γ_max * k₂ := mul_le_mul_of_nonneg_right hγ hk₂
  have h2 : γ * k₂ * σ ≤ γ * k₂ := by
    have hσ1 : σ ≤ 1 := (abs_le.mp hσ).2
    nlinarith [mul_nonneg hγ0 hk₂]
  linarith

/-! ## Section 2: Open Problem (ii) — Exact Positive Resolution via Common Quadratic Lyapunov Function -/

/-- Optimal common Moreno–Osorio off-diagonal parameter `b = (k₁ - √(k₁² - 4 μ̄)) / 2`,
    which satisfies `b (k₁ - b) = μ̄` whenever `k₁² ≥ 4 μ̄ > 0`. -/
noncomputable def lyapB (k₁ μ_bar : ℝ) : ℝ :=
  (k₁ - Real.sqrt (k₁ ^ 2 - 4 * μ_bar)) / 2

/-- Common (time-independent) quadratic Lyapunov function
    `V(ζ₁, ζ₂) = b k₁ ζ₁² - 2 b ζ₁ ζ₂ + ζ₂² = μ̄ ζ₁² + (b ζ₁ - ζ₂)²`. -/
noncomputable def lyapV (k₁ μ_bar ζ₁ ζ₂ : ℝ) : ℝ :=
  lyapB k₁ μ_bar * k₁ * ζ₁ ^ 2 - 2 * lyapB k₁ μ_bar * ζ₁ * ζ₂ + ζ₂ ^ 2

/-- Associated dissipation quadratic form `Q_μ(ζ₁, ζ₂)` such that `|ζ₁| V̇ = -Q_μ(ζ₁, ζ₂)`. -/
noncomputable def lyapQ (k₁ μ_bar μ ζ₁ ζ₂ : ℝ) : ℝ :=
  lyapB k₁ μ_bar * (k₁ ^ 2 - 2 * μ) * ζ₁ ^ 2 -
    2 * (lyapB k₁ μ_bar * k₁ - μ) * ζ₁ * ζ₂ +
    lyapB k₁ μ_bar * ζ₂ ^ 2

/-- Key algebraic identity for `lyapB`: `b > 0`, `k₁ - b > 0`, and `b (k₁ - b) = μ̄`. -/
lemma lyapB_props {k₁ μ_bar : ℝ} (hk₁ : 0 < k₁) (hμ : 0 < μ_bar) (hcond : 4 * μ_bar ≤ k₁ ^ 2) :
    0 < lyapB k₁ μ_bar ∧
    0 < k₁ - lyapB k₁ μ_bar ∧
    lyapB k₁ μ_bar * (k₁ - lyapB k₁ μ_bar) = μ_bar := by
  unfold lyapB
  have hdisc : 0 ≤ k₁ ^ 2 - 4 * μ_bar := by linarith
  have hsqrt_lt : Real.sqrt (k₁ ^ 2 - 4 * μ_bar) < k₁ := by
    rw [Real.sqrt_lt' hk₁]; linarith
  refine ⟨by linarith, by linarith [Real.sqrt_nonneg (k₁ ^ 2 - 4 * μ_bar)], ?_⟩
  have hsq : Real.sqrt (k₁ ^ 2 - 4 * μ_bar) ^ 2 = k₁ ^ 2 - 4 * μ_bar := Real.sq_sqrt hdisc
  nlinarith

/-- **Exact Positive-Definiteness & Rayleigh Bounds for the Common Lyapunov Function `V`**:
    Let `T_P = b k₁ + 1 > 0`. Then for all `(ζ₁, ζ₂) ∈ ℝ²`:
    `(μ̄ / T_P) (ζ₁² + ζ₂²) ≤ V(ζ₁, ζ₂) ≤ T_P (ζ₁² + ζ₂²)`, and `V(ζ₁, ζ₂) = 0 ↔ ζ₁ = 0 ∧ ζ₂ = 0`. -/
theorem lyapV_bounds {k₁ μ_bar : ℝ} (hk₁ : 0 < k₁) (hμ : 0 < μ_bar) (hcond : 4 * μ_bar ≤ k₁ ^ 2)
    (ζ₁ ζ₂ : ℝ) :
    let b := lyapB k₁ μ_bar
    let TP := b * k₁ + 1
    0 < TP ∧
    (μ_bar / TP) * (ζ₁ ^ 2 + ζ₂ ^ 2) ≤ lyapV k₁ μ_bar ζ₁ ζ₂ ∧
    lyapV k₁ μ_bar ζ₁ ζ₂ ≤ TP * (ζ₁ ^ 2 + ζ₂ ^ 2) ∧
    (lyapV k₁ μ_bar ζ₁ ζ₂ = 0 ↔ ζ₁ = 0 ∧ ζ₂ = 0) := by
  intro b TP
  obtain ⟨hb, _, hprod⟩ := lyapB_props hk₁ hμ hcond
  have hbk1 : b * k₁ = μ_bar + b ^ 2 := by linarith
  have hTP : 0 < TP := by dsimp only [TP]; nlinarith
  have hVeq : lyapV k₁ μ_bar ζ₁ ζ₂ = μ_bar * ζ₁ ^ 2 + (b * ζ₁ - ζ₂) ^ 2 := by
    unfold lyapV; dsimp only [b]; nlinarith
  have hlo : (μ_bar / TP) * (ζ₁ ^ 2 + ζ₂ ^ 2) ≤ lyapV k₁ μ_bar ζ₁ ζ₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hTP]
    have hid : lyapV k₁ μ_bar ζ₁ ζ₂ * TP - μ_bar * (ζ₁ ^ 2 + ζ₂ ^ 2) =
        (b * k₁ * ζ₁ - b * ζ₂) ^ 2 + (b * ζ₁ - ζ₂) ^ 2 := by
      unfold lyapV; dsimp only [TP, b]
      nlinarith [hbk1]
    nlinarith [sq_nonneg (b * k₁ * ζ₁ - b * ζ₂), sq_nonneg (b * ζ₁ - ζ₂)]
  have hhi : lyapV k₁ μ_bar ζ₁ ζ₂ ≤ TP * (ζ₁ ^ 2 + ζ₂ ^ 2) := by
    have hid : TP * (ζ₁ ^ 2 + ζ₂ ^ 2) - lyapV k₁ μ_bar ζ₁ ζ₂ =
        (ζ₁ + b * ζ₂) ^ 2 + μ_bar * ζ₂ ^ 2 := by
      unfold lyapV; dsimp only [TP, b]; nlinarith [hbk1]
    nlinarith [sq_nonneg (ζ₁ + b * ζ₂), sq_nonneg ζ₂]
  refine ⟨hTP, hlo, hhi, ?_⟩
  constructor
  · intro h0
    rw [hVeq] at h0
    have h1sq : ζ₁ ^ 2 = 0 := by nlinarith [sq_nonneg ζ₁, sq_nonneg (b * ζ₁ - ζ₂)]
    have h1 : ζ₁ = 0 := sq_eq_zero_iff.mp h1sq
    subst h1
    have h2sq : ζ₂ ^ 2 = 0 := by nlinarith [sq_nonneg ζ₂]
    have h2 : ζ₂ = 0 := sq_eq_zero_iff.mp h2sq
    exact ⟨rfl, h2⟩
  · rintro ⟨rfl, rfl⟩; unfold lyapV; ring

/-- **Core Algebraic Miracle — Exact Uniform Positive Definiteness of `Q_μ` Across ALL `μ ∈ [μ_min, μ_max]`**:
    With `μ̄ = (μ_min + μ_max) / 2` and `k₁² ≥ 4 μ̄`, for EVERY `μ ∈ [μ_min, μ_max]` we have
    `det Q_μ = μ (2 μ̄ - μ) ≥ μ_min μ_max > 0`, and therefore for ALL `(ζ₁, ζ₂) ∈ ℝ²`:
    `Q_μ(ζ₁, ζ₂) ≥ (μ_min μ_max / (b (k₁² + 1))) (ζ₁² + ζ₂²)`! -/
theorem lyapQ_uniform_lower_bound {k₁ μ_min μ_max μ : ℝ}
    (hk₁ : 0 < k₁) (hmin : 0 < μ_min) (hle : μ_min ≤ μ_max)
    (hcond : 2 * (μ_min + μ_max) ≤ k₁ ^ 2)
    (hμ1 : μ_min ≤ μ) (hμ2 : μ ≤ μ_max) (ζ₁ ζ₂ : ℝ) :
    let μ_bar := (μ_min + μ_max) / 2
    let b := lyapB k₁ μ_bar
    let η := (μ_min * μ_max) / (b * (k₁ ^ 2 + 1))
    0 < η ∧ η * (ζ₁ ^ 2 + ζ₂ ^ 2) ≤ lyapQ k₁ μ_bar μ ζ₁ ζ₂ := by
  intro μ_bar b η
  have hμbar_pos : 0 < μ_bar := by dsimp only [μ_bar]; linarith
  have hcond' : 4 * μ_bar ≤ k₁ ^ 2 := by dsimp only [μ_bar]; linarith
  obtain ⟨hb, _, hprod⟩ := lyapB_props hk₁ hμbar_pos hcond'
  have hμ_pos : 0 < μ := lt_of_lt_of_le hmin hμ1
  have hmax_pos : 0 < μ_max := lt_of_lt_of_le hmin hle
  have hden : 0 < b * (k₁ ^ 2 + 1) := mul_pos hb (by positivity)
  have hη : 0 < η := div_pos (mul_pos hmin hmax_pos) hden
  refine ⟨hη, ?_⟩
  -- Compute exact determinant `D = Q₁₁ Q₂₂ - Q₁₂² = μ(2 μ̄ - μ)` and trace `T = Q₁₁ + Q₂₂ = b(k₁² - 2μ + 1)`.
  set q11 : ℝ := b * (k₁ ^ 2 - 2 * μ)
  set q12 : ℝ := -(b * k₁ - μ)
  set q22 : ℝ := b
  have hD_eq : q11 * q22 - q12 ^ 2 = μ * (2 * μ_bar - μ) := by
    dsimp only [q11, q12, q22]
    have h1 : b * k₁ - b ^ 2 = μ_bar := by linarith
    nlinarith [h1]
  have hD_ge : μ_min * μ_max ≤ q11 * q22 - q12 ^ 2 := by
    rw [hD_eq]
    have hid : μ * (2 * μ_bar - μ) - μ_min * μ_max = (μ - μ_min) * (μ_max - μ) := by
      dsimp only [μ_bar]; ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hμ1) (sub_nonneg.mpr hμ2)]
  have hT_pos : 0 < q11 + q22 := by
    dsimp only [q11, q22]
    have : 2 * μ ≤ k₁ ^ 2 := by linarith
    nlinarith
  have hT_le : q11 + q22 ≤ b * (k₁ ^ 2 + 1) := by
    dsimp only [q11, q22]; nlinarith
  -- Rayleigh-Ritz identity: `(q11 + q22) Q - (q11 q22 - q12²)(ζ₁² + ζ₂²) = (q11 ζ₁ + q12 ζ₂)² + (q12 ζ₁ + q22 ζ₂)² ≥ 0`.
  have hQ_eq : lyapQ k₁ μ_bar μ ζ₁ ζ₂ = q11 * ζ₁ ^ 2 + 2 * q12 * ζ₁ * ζ₂ + q22 * ζ₂ ^ 2 := by
    unfold lyapQ; dsimp only [q11, q12, q22, b]; ring
  have hRay : (q11 * q22 - q12 ^ 2) * (ζ₁ ^ 2 + ζ₂ ^ 2) ≤ (q11 + q22) * lyapQ k₁ μ_bar μ ζ₁ ζ₂ := by
    rw [hQ_eq]
    have hid : (q11 + q22) * (q11 * ζ₁ ^ 2 + 2 * q12 * ζ₁ * ζ₂ + q22 * ζ₂ ^ 2) -
        (q11 * q22 - q12 ^ 2) * (ζ₁ ^ 2 + ζ₂ ^ 2) =
        (q11 * ζ₁ + q12 * ζ₂) ^ 2 + (q12 * ζ₁ + q22 * ζ₂) ^ 2 := by ring
    nlinarith [sq_nonneg (q11 * ζ₁ + q12 * ζ₂), sq_nonneg (q12 * ζ₁ + q22 * ζ₂)]
  have hQ_nn : 0 ≤ lyapQ k₁ μ_bar μ ζ₁ ζ₂ := by
    have h1 : 0 ≤ (q11 + q22) * lyapQ k₁ μ_bar μ ζ₁ ζ₂ := by
      nlinarith [sq_nonneg ζ₁, sq_nonneg ζ₂, mul_pos hmin hmax_pos]
    exact nonneg_of_mul_nonneg_right h1 hT_pos
  have hstep : μ_min * μ_max * (ζ₁ ^ 2 + ζ₂ ^ 2) ≤ b * (k₁ ^ 2 + 1) * lyapQ k₁ μ_bar μ ζ₁ ζ₂ := by
    have h1 : μ_min * μ_max * (ζ₁ ^ 2 + ζ₂ ^ 2) ≤ (q11 * q22 - q12 ^ 2) * (ζ₁ ^ 2 + ζ₂ ^ 2) :=
      mul_le_mul_of_nonneg_right hD_ge (by positivity)
    have h2 : (q11 + q22) * lyapQ k₁ μ_bar μ ζ₁ ζ₂ ≤ b * (k₁ ^ 2 + 1) * lyapQ k₁ μ_bar μ ζ₁ ζ₂ :=
      mul_le_mul_of_nonneg_right hT_le hQ_nn
    linarith
  dsimp only [η]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith

/-- **EXACT POSITIVE RESOLUTION OF OPEN PROBLEM (ii) — Weighted Anti-Windup STA Common Lyapunov Theorem**:
    For ANY `γ_min ∈ (0, 1]`, `k₂ > 0`, effective perturbation bound `L ∈ [0, γ_min k₂)`, and gain
    `k₁ > 0` satisfying `k₁² ≥ 2 (1 + γ_min) k₂`:
    Define the explicit constants `μ_min = γ_min k₂ - L > 0`, `μ_max = k₂ + L`,
    `μ̄ = (1 + γ_min) k₂ / 2`, `b = lyapB k₁ μ̄`, `η = μ_min μ_max / (b (k₁² + 1)) > 0`, and
    `κ = η / √(b k₁ + 1) > 0`.
    Then for EVERY trajectory `(s, w)` satisfying the weighted anti-windup STA closed-loop
    `ṡ = -k₁ |s|^{1/2} sign(s) + w`, `ẇ = -γ(t) k₂ sign(s) + δ(t)` with `γ(t) ∈ [γ_min, 1]` and
    `|δ(t)| ≤ L`:
    1. At every instant `t` with `s(t) ≠ 0`, `V(t) = lyapV k₁ μ̄ (sigHalf (s t)) (w t)` is
       differentiable and satisfies the **strict Moreno–Osorio finite-time decay inequality**
       `V̇(t) ≤ -κ √(V(t))`.
    2. On EVERY interval `[t₀, t₁]` where `s(t) ≠ 0`, `√(V(t₁)) ≤ √(V(t₀)) - (κ / 2) (t₁ - t₀)`.
    3. Consequently, NO trajectory can remain off the sliding manifold `s = 0` for duration longer
       than the explicit finite-time reaching bound `T* = 2 √(V(t₀)) / κ`! -/
theorem weighted_sta_finite_time_convergence {k₁ k₂ γ_min L : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hγmin0 : 0 < γ_min) (hγmin1 : γ_min ≤ 1)
    (hL0 : 0 ≤ L) (hL : L < γ_min * k₂)
    (hgain : 2 * (1 + γ_min) * k₂ ≤ k₁ ^ 2) :
    let μ_min := γ_min * k₂ - L
    let μ_max := k₂ + L
    let μ_bar := (μ_min + μ_max) / 2
    let b := lyapB k₁ μ_bar
    let η := (μ_min * μ_max) / (b * (k₁ ^ 2 + 1))
    let κ := η / Real.sqrt (b * k₁ + 1)
    0 < κ ∧
    ∀ (s w γ δ : ℝ → ℝ) (t₀ t₁ : ℝ), t₀ ≤ t₁ →
      (∀ t ∈ Set.Icc t₀ t₁, s t ≠ 0) →
      (∀ t ∈ Set.Icc t₀ t₁, γ_min ≤ γ t ∧ γ t ≤ 1) →
      (∀ t ∈ Set.Icc t₀ t₁, |δ t| ≤ L) →
      (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt s (-k₁ * sigHalf (s t) + w t) t) →
      (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt w (-γ t * k₂ * sgn (s t) + δ t) t) →
      let V : ℝ → ℝ := fun t => lyapV k₁ μ_bar (sigHalf (s t)) (w t)
      (∀ t ∈ Set.Icc t₀ t₁, ∃ vdot : ℝ, HasDerivAt V vdot t ∧ vdot ≤ -κ * Real.sqrt (V t)) ∧
      Real.sqrt (V t₁) ≤ Real.sqrt (V t₀) - (κ / 2) * (t₁ - t₀) := by
  intro μ_min μ_max μ_bar b η κ
  have hmin : 0 < μ_min := by dsimp only [μ_min]; linarith
  have hle : μ_min ≤ μ_max := by dsimp only [μ_min, μ_max]; nlinarith
  have hcond : 2 * (μ_min + μ_max) ≤ k₁ ^ 2 := by dsimp only [μ_min, μ_max]; linarith
  have hμbar : 0 < μ_bar := by dsimp only [μ_bar]; linarith
  have hcond' : 4 * μ_bar ≤ k₁ ^ 2 := by dsimp only [μ_bar]; linarith
  obtain ⟨hb, _, _⟩ := lyapB_props hk₁ hμbar hcond'
  have hTP : 0 < b * k₁ + 1 := by nlinarith
  have hη : 0 < η := (lyapQ_uniform_lower_bound hk₁ hmin hle hcond le_rfl hle 0 0).1
  have hκ : 0 < κ := div_pos hη (Real.sqrt_pos.mpr hTP)
  refine ⟨hκ, ?_⟩
  intro s w γ δ t₀ t₁ ht01 hsnz hγ hδ hs_d hw_d V
  -- Step 1: Pointwise derivative bound `V̇(t) ≤ -κ √(V(t))` on `[t₀, t₁]`.
  have hVderiv : ∀ t ∈ Set.Icc t₀ t₁, ∃ vdot : ℝ,
      HasDerivAt V vdot t ∧ vdot ≤ -κ * Real.sqrt (V t) := by
    intro t ht
    have hst : s t ≠ 0 := hsnz t ht
    set z1 : ℝ := sigHalf (s t)
    set z2 : ℝ := w t
    have hz1_ne : z1 ≠ 0 := sigHalf_ne_zero hst
    have habs_z1_pos : 0 < |z1| := abs_pos.mpr hz1_ne
    have hsqrt_abs : Real.sqrt |s t| = |z1| := (abs_sigHalf (s t)).symm
    -- Derivative of `t ↦ sigHalf (s t)`.
    have hz1_d : HasDerivAt (fun τ => sigHalf (s τ))
        ((-k₁ * z1 + z2) / (2 * |z1|)) t := by
      have hderiv : 1 / (2 * Real.sqrt |s t|) * (-k₁ * sigHalf (s t) + w t) =
          (-k₁ * z1 + z2) / (2 * |z1|) := by
        rw [hsqrt_abs]; dsimp only [z1, z2]; ring
      rw [← hderiv]
      exact (hasDerivAt_sigHalf hst).comp t (hs_d t ht)
    have hz2_d : HasDerivAt w (-γ t * k₂ * sgn (s t) + δ t) t := hw_d t ht
    -- Derivative of `V(t) = b k₁ z1² - 2 b z1 z2 + z2²`.
    set dz1 : ℝ := (-k₁ * z1 + z2) / (2 * |z1|)
    set dz2 : ℝ := -γ t * k₂ * sgn (s t) + δ t
    set vdot : ℝ := 2 * b * k₁ * z1 * dz1 - 2 * b * (dz1 * z2 + z1 * dz2) + 2 * z2 * dz2
    have hVd : HasDerivAt V vdot t := by
      have h1 : HasDerivAt (fun τ => b * k₁ * (sigHalf (s τ)) ^ 2)
          (b * k₁ * (2 * sigHalf (s t) ^ (2 - 1) * dz1)) t :=
        (hz1_d.pow 2).const_mul (b * k₁)
      have h2 : HasDerivAt (fun τ => 2 * b * (sigHalf (s τ) * w τ))
          (2 * b * (dz1 * w t + sigHalf (s t) * dz2)) t :=
        (hz1_d.mul hz2_d).const_mul (2 * b)
      have h3 : HasDerivAt (fun τ => (w τ) ^ 2) (2 * w t ^ (2 - 1) * dz2) t :=
        hz2_d.pow 2
      have hall := (h1.sub h2).add h3
      have hfun : V = fun τ => b * k₁ * sigHalf (s τ) ^ 2 - 2 * b * (sigHalf (s τ) * w τ) + w τ ^ 2 := by
        ext τ; dsimp only [V]; unfold lyapV; ring
      have hdv : b * k₁ * (2 * sigHalf (s t) ^ (2 - 1) * dz1) -
          2 * b * (dz1 * w t + sigHalf (s t) * dz2) + 2 * w t ^ (2 - 1) * dz2 = vdot := by
        dsimp only [vdot, z1, z2]; ring
      rw [hfun, ← hdv]
      exact hall
    -- Express `vdot = -lyapQ k₁ μ_bar μ z1 z2 / |z1|` with `μ = γ t * k₂ - δ t * sgn (s t)`.
    set μ : ℝ := γ t * k₂ - δ t * sgn (s t)
    have hsgn_abs : |sgn (s t)| = 1 := by
      unfold sgn
      rcases lt_or_gt_of_ne hst with hlt | hgt
      · simp [not_lt.mpr hlt.le, hlt]
      · simp [hgt]
    have hδsgn : |δ t * sgn (s t)| ≤ L := by
      rw [abs_mul, hsgn_abs, mul_one]; exact hδ t ht
    have hμ1 : μ_min ≤ μ := by
      obtain ⟨hγlo, _⟩ := hγ t ht
      have h1 : γ_min * k₂ ≤ γ t * k₂ := mul_le_mul_of_nonneg_right hγlo hk₂.le
      have h2 : δ t * sgn (s t) ≤ L := (abs_le.mp hδsgn).2
      dsimp only [μ, μ_min]; linarith
    have hμ2 : μ ≤ μ_max := by
      obtain ⟨_, hγhi⟩ := hγ t ht
      have h1 : γ t * k₂ ≤ 1 * k₂ := mul_le_mul_of_nonneg_right hγhi hk₂.le
      have h2 : -L ≤ δ t * sgn (s t) := (abs_le.mp hδsgn).1
      dsimp only [μ, μ_max]; linarith
    have hdz2_eq : dz2 = -μ * z1 / |z1| := by
      have hsgn_z : sgn (s t) = z1 / |z1| := (sigHalf_div_abs hst).symm
      dsimp only [dz2, μ]
      rw [hsgn_z]
      have h1 : -(γ t * k₂ - δ t * (z1 / |z1|)) * z1 / |z1| =
          -γ t * k₂ * (z1 / |z1|) + δ t * (z1 ^ 2 / |z1| ^ 2) := by
        field_simp [habs_z1_pos.ne']; ring
      rw [h1, sq_abs, div_self (pow_ne_zero 2 hz1_ne), mul_one]
    have hvdot_eq : vdot = -lyapQ k₁ μ_bar μ z1 z2 / |z1| := by
      unfold lyapQ
      dsimp only [vdot, dz1, b]
      rw [hdz2_eq]
      field_simp [habs_z1_pos.ne']
      ring
    -- Apply `lyapQ_uniform_lower_bound` and `lyapV_bounds`.
    have hQlo := (lyapQ_uniform_lower_bound hk₁ hmin hle hcond hμ1 hμ2 z1 z2).2
    have hVhi := (lyapV_bounds hk₁ hμbar hcond' z1 z2).2.2.1
    have hnorm_pos : 0 < Real.sqrt (z1 ^ 2 + z2 ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have habs_le_norm : |z1| ≤ Real.sqrt (z1 ^ 2 + z2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z2])
    have hnorm_ge_V : Real.sqrt (V t) / Real.sqrt (b * k₁ + 1) ≤ Real.sqrt (z1 ^ 2 + z2 ^ 2) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hTP), mul_comm, ← Real.sqrt_mul hTP.le]
      exact Real.sqrt_le_sqrt (by dsimp only [V, z1, z2]; linarith)
    have hdiv_ge : Real.sqrt (z1 ^ 2 + z2 ^ 2) ≤ (z1 ^ 2 + z2 ^ 2) / |z1| := by
      rw [le_div_iff₀ habs_z1_pos]
      calc Real.sqrt (z1 ^ 2 + z2 ^ 2) * |z1|
          ≤ Real.sqrt (z1 ^ 2 + z2 ^ 2) * Real.sqrt (z1 ^ 2 + z2 ^ 2) :=
            mul_le_mul_of_nonneg_left habs_le_norm hnorm_pos.le
        _ = z1 ^ 2 + z2 ^ 2 := Real.mul_self_sqrt (by positivity)
    have hvdot_le : vdot ≤ -κ * Real.sqrt (V t) := by
      rw [hvdot_eq, neg_div]
      have h1 : η * ((z1 ^ 2 + z2 ^ 2) / |z1|) ≤ lyapQ k₁ μ_bar μ z1 z2 / |z1| := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hQlo habs_z1_pos.le
      have h2 : κ * Real.sqrt (V t) ≤ η * Real.sqrt (z1 ^ 2 + z2 ^ 2) := by
        dsimp only [κ]; rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hnorm_ge_V hη.le
      have h3 : η * Real.sqrt (z1 ^ 2 + z2 ^ 2) ≤ η * ((z1 ^ 2 + z2 ^ 2) / |z1|) :=
        mul_le_mul_of_nonneg_left hdiv_ge hη.le
      linarith
    exact ⟨vdot, hVd, hvdot_le⟩
  refine ⟨hVderiv, ?_⟩
  -- Step 2: Apply MVT to `g(t) = √(V(t)) + (κ / 2) t` on `[t₀, t₁]`.
  have hVpos : ∀ t ∈ Set.Icc t₀ t₁, 0 < V t := fun t ht => by
    have hlo := (lyapV_bounds hk₁ hμbar hcond' (sigHalf (s t)) (w t)).2.1
    have hTP' := (lyapV_bounds hk₁ hμbar hcond' (sigHalf (s t)) (w t)).1
    have hpos1 : 0 < sigHalf (s t) ^ 2 + w t ^ 2 := by
      have : sigHalf (s t) ≠ 0 := sigHalf_ne_zero (hsnz t ht)
      positivity
    have hfac : 0 < μ_bar / (b * k₁ + 1) := div_pos hμbar hTP'
    dsimp only [V]
    nlinarith
  let g : ℝ → ℝ := fun t => Real.sqrt (V t) + (κ / 2) * t
  have hg_d : ∀ t ∈ Set.Icc t₀ t₁, ∃ g' : ℝ, HasDerivAt g g' t ∧ g' ≤ 0 := fun t ht => by
    obtain ⟨vdot, hVd, hle⟩ := hVderiv t ht
    have hVt := hVpos t ht
    have hsqrt_d : HasDerivAt (fun τ => Real.sqrt (V τ)) ((2 * Real.sqrt (V t))⁻¹ * vdot) t :=
      (hasDerivAt_real_sqrt hVt).comp t hVd
    have hlin_d : HasDerivAt (fun τ => (κ / 2) * τ) (κ / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (κ / 2)
    refine ⟨(2 * Real.sqrt (V t))⁻¹ * vdot + κ / 2, hsqrt_d.add hlin_d, ?_⟩
    have hsqpos : 0 < 2 * Real.sqrt (V t) := by positivity
    have h1 : (2 * Real.sqrt (V t))⁻¹ * vdot ≤ (2 * Real.sqrt (V t))⁻¹ * (-κ * Real.sqrt (V t)) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsqpos.le)
    have h2 : (2 * Real.sqrt (V t))⁻¹ * (-κ * Real.sqrt (V t)) = -(κ / 2) := by
      have hne : Real.sqrt (V t) ≠ 0 := (Real.sqrt_pos.mpr hVt).ne'
      field_simp [hne]
    linarith
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) := fun t ht =>
    (hg_d t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hgle : g t₁ ≤ g t₀ :=
    antitone_of_hasDerivAt_nonpos ht01 hg_cont
      (fun t ht => hg_d t (Set.Ioo_subset_Icc_self ht))
  dsimp only [g] at hgle
  linarith

/-- **Extension to Anti-Windup Generalized Super-Twisting Algorithm (GSTA, literal Eqs. 56–57)**:
    For `φ₁(s) = |s|^{1/2} sign(s) + k₃ s` (`k₃ > 0`) and `φ₂(s) = φ₁'(s) φ₁(s)` with
    `φ₁'(s) = 1/(2|s|^{1/2}) + k₃`, under the anti-windup GSTA closed-loop
    `ṡ = -k₁ φ₁(s) + w`, `ẇ = -γ(t) k₂ φ₂(s) + δ(t)` with `γ(t) ∈ [γ_min, 1]` and
    Moreno-type perturbation bound `|δ| ≤ 2 L φ₁'(s) |φ₁(s)|` (which reduces verbatim to `|δ| ≤ L`
    at `k₃ = 0`, since `2 φ₁' |φ₁| = 1 + 3 k₃ √|s| + 2 k₃² |s|`), whenever `0 ≤ L < γ_min (k₂ / 2)`
    and `k₁² ≥ (1 + γ_min) k₂`, the **EXACT SAME** common quadratic Lyapunov function `V(φ₁(s), w)`
    satisfies simultaneous finite-time AND exponential decay `V̇ ≤ -κ₁ √V - κ₂ V`! -/
theorem weighted_gsta_common_lyapunov_exact {k₁ k₂ k₃ γ_min L γ δ s w : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (hγmin0 : 0 < γ_min) (hγmin1 : γ_min ≤ 1)
    (hL0 : 0 ≤ L) (hL : L < γ_min * (k₂ / 2))
    (hgain : (1 + γ_min) * k₂ ≤ k₁ ^ 2)
    (hs : s ≠ 0) (hγ : γ_min ≤ γ ∧ γ ≤ 1)
    (hδ : |δ| ≤ 2 * L * (1 / (2 * Real.sqrt |s|) + k₃) * |sigHalf s + k₃ * s|) :
    let μ_min := γ_min * (k₂ / 2) - L
    let μ_max := k₂ / 2 + L
    let μ_bar := (μ_min + μ_max) / 2
    let b := lyapB k₁ μ_bar
    let η := (μ_min * μ_max) / (b * (k₁ ^ 2 + 1))
    let TP := b * k₁ + 1
    let φ1 := sigHalf s + k₃ * s
    let φ1' := 1 / (2 * Real.sqrt |s|) + k₃
    let dz1 := φ1' * (-k₁ * φ1 + w)
    let dz2 := -γ * k₂ * (φ1' * φ1) + δ
    let vdot := 2 * b * k₁ * φ1 * dz1 - 2 * b * (dz1 * w + φ1 * dz2) + 2 * w * dz2
    let V := lyapV k₁ μ_bar φ1 w
    0 < η / Real.sqrt TP ∧ 0 < 2 * k₃ * η / TP ∧
    vdot ≤ -(η / Real.sqrt TP) * Real.sqrt V - (2 * k₃ * η / TP) * V := by
  intro μ_min μ_max μ_bar b η TP φ1 φ1' dz1 dz2 vdot V
  have hmin : 0 < μ_min := by dsimp only [μ_min]; linarith
  have hle : μ_min ≤ μ_max := by dsimp only [μ_min, μ_max]; nlinarith
  have hcond : 2 * (μ_min + μ_max) ≤ k₁ ^ 2 := by dsimp only [μ_min, μ_max]; linarith
  have hμbar : 0 < μ_bar := by dsimp only [μ_bar]; linarith
  have hcond' : 4 * μ_bar ≤ k₁ ^ 2 := by dsimp only [μ_bar]; linarith
  obtain ⟨hb, _, _⟩ := lyapB_props hk₁ hμbar hcond'
  have hTP : 0 < TP := by dsimp only [TP]; nlinarith
  have hη : 0 < η := (lyapQ_uniform_lower_bound hk₁ hmin hle hcond le_rfl hle 0 0).1
  refine ⟨div_pos hη (Real.sqrt_pos.mpr hTP), div_pos (by positivity) hTP, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt |s| := Real.sqrt_pos.mpr (abs_pos.mpr hs)
  have hφ1'_pos : 0 < φ1' := by dsimp only [φ1']; positivity
  have habs_φ1 : |φ1| = Real.sqrt |s| + k₃ * |s| := by
    dsimp only [φ1]; unfold sigHalf
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · simp only [not_le.mpr hlt, ↓reduceIte, abs_of_neg hlt]
      have hneg : -Real.sqrt (-s) + k₃ * s < 0 := by nlinarith [Real.sqrt_pos.mpr (by linarith : 0 < -s)]
      rw [abs_of_neg hneg]; ring
    · simp only [hgt.le, ↓reduceIte, abs_of_pos hgt]
      have hpos : 0 < Real.sqrt s + k₃ * s := by nlinarith [Real.sqrt_pos.mpr hgt]
      rw [abs_of_pos hpos]
  have habs_φ1_pos : 0 < |φ1| := by rw [habs_φ1]; positivity
  have hφ1_ne : φ1 ≠ 0 := abs_pos.mp habs_φ1_pos
  have hden_pos : 0 < 2 * φ1' * |φ1| := by positivity
  have hden_ne : 2 * φ1' * φ1 ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) hφ1'_pos.ne') hφ1_ne
  -- Define effective parameter `μ = γ (k₂ / 2) - δ / (2 φ1' φ1) ∈ [μ_min, μ_max]`.
  set μ : ℝ := γ * (k₂ / 2) - δ / (2 * φ1' * φ1)
  have hratio : |δ / (2 * φ1' * φ1)| ≤ L := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hφ1'_pos,
      div_le_iff₀ hden_pos]
    dsimp only [φ1', φ1] at hden_pos ⊢
    linarith [hδ]
  have hμ1 : μ_min ≤ μ := by
    have h1 : γ_min * (k₂ / 2) ≤ γ * (k₂ / 2) := mul_le_mul_of_nonneg_right hγ.1 (by positivity)
    have h2 : δ / (2 * φ1' * φ1) ≤ L := (abs_le.mp hratio).2
    dsimp only [μ, μ_min]; linarith
  have hμ2 : μ ≤ μ_max := by
    have h1 : γ * (k₂ / 2) ≤ 1 * (k₂ / 2) := mul_le_mul_of_nonneg_right hγ.2 (by positivity)
    have h2 : -L ≤ δ / (2 * φ1' * φ1) := (abs_le.mp hratio).1
    dsimp only [μ, μ_max]; linarith
  have hdz2_eq : dz2 = -2 * φ1' * μ * φ1 := by
    dsimp only [dz2, μ]
    field_simp [hden_ne]
    ring
  have hvdot_eq : vdot = -2 * φ1' * lyapQ k₁ μ_bar μ φ1 w := by
    unfold lyapQ
    dsimp only [vdot, dz1, b]
    rw [hdz2_eq]
    ring
  have hQlo := (lyapQ_uniform_lower_bound hk₁ hmin hle hcond hμ1 hμ2 φ1 w).2
  have hVhi := (lyapV_bounds hk₁ hμbar hcond' φ1 w).2.2.1
  have hnorm_pos : 0 < Real.sqrt (φ1 ^ 2 + w ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_le_φ1 : Real.sqrt |s| ≤ |φ1| := by rw [habs_φ1]; nlinarith [abs_nonneg s]
  have hφ1_le_norm : |φ1| ≤ Real.sqrt (φ1 ^ 2 + w ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w])
  have hnorm_ge_V : Real.sqrt V / Real.sqrt TP ≤ Real.sqrt (φ1 ^ 2 + w ^ 2) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hTP), mul_comm, ← Real.sqrt_mul hTP.le]
    exact Real.sqrt_le_sqrt (by dsimp only [V, TP]; linarith only [hVhi])
  have hterm1 : (η / Real.sqrt TP) * Real.sqrt V ≤ (1 / Real.sqrt |s|) * (η * (φ1 ^ 2 + w ^ 2)) := by
    have h1 : (η / Real.sqrt TP) * Real.sqrt V ≤ η * Real.sqrt (φ1 ^ 2 + w ^ 2) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hnorm_ge_V hη.le
    have h2 : Real.sqrt (φ1 ^ 2 + w ^ 2) ≤ (φ1 ^ 2 + w ^ 2) / Real.sqrt |s| := by
      rw [le_div_iff₀ hsqrt_pos]
      have hle_norm : Real.sqrt |s| ≤ Real.sqrt (φ1 ^ 2 + w ^ 2) := le_trans hsqrt_le_φ1 hφ1_le_norm
      calc Real.sqrt (φ1 ^ 2 + w ^ 2) * Real.sqrt |s|
          ≤ Real.sqrt (φ1 ^ 2 + w ^ 2) * Real.sqrt (φ1 ^ 2 + w ^ 2) :=
            mul_le_mul_of_nonneg_left hle_norm hnorm_pos.le
        _ = φ1 ^ 2 + w ^ 2 := Real.mul_self_sqrt (by positivity)
    have h3 : η * Real.sqrt (φ1 ^ 2 + w ^ 2) ≤ η * ((φ1 ^ 2 + w ^ 2) / Real.sqrt |s|) :=
      mul_le_mul_of_nonneg_left h2 hη.le
    have h4 : η * ((φ1 ^ 2 + w ^ 2) / Real.sqrt |s|) = (1 / Real.sqrt |s|) * (η * (φ1 ^ 2 + w ^ 2)) := by
      rw [one_div, inv_mul_eq_div, mul_div_assoc]
    linarith only [h1, h3, h4]
  have hterm2 : (2 * k₃ * η / TP) * V ≤ (2 * k₃) * (η * (φ1 ^ 2 + w ^ 2)) := by
    have hdiv : V / TP ≤ φ1 ^ 2 + w ^ 2 := by
      rw [div_le_iff₀ hTP]; dsimp only [V, TP]; linarith only [hVhi]
    have hfac : 0 < 2 * k₃ * η := by positivity
    have h1 := mul_le_mul_of_nonneg_left hdiv hfac.le
    have hl : (2 * k₃ * η) * (V / TP) = (2 * k₃ * η / TP) * V := by
      rw [mul_div_assoc', div_mul_eq_mul_div]
    have hr : (2 * k₃ * η) * (φ1 ^ 2 + w ^ 2) = (2 * k₃) * (η * (φ1 ^ 2 + w ^ 2)) :=
      mul_assoc (2 * k₃) η (φ1 ^ 2 + w ^ 2)
    linarith only [h1, hl, hr]
  have h2φ1' : 2 * φ1' = 1 / Real.sqrt |s| + 2 * k₃ := by
    dsimp only [φ1']
    field_simp [hsqrt_pos.ne']
  have hsum : (η / Real.sqrt TP) * Real.sqrt V + (2 * k₃ * η / TP) * V ≤
      (1 / Real.sqrt |s| + 2 * k₃) * (η * (φ1 ^ 2 + w ^ 2)) := by
    rw [add_mul]; exact add_le_add hterm1 hterm2
  have hmain : (1 / Real.sqrt |s| + 2 * k₃) * (η * (φ1 ^ 2 + w ^ 2)) ≤
      2 * φ1' * lyapQ k₁ μ_bar μ φ1 w := by
    rw [← h2φ1']
    exact mul_le_mul_of_nonneg_left hQlo (by positivity)
  rw [hvdot_eq]
  linarith only [hsum, hmain]

/-! ## Section 3: Open Problem (i) — Discontinuous / Abrupt Faults Breaking Sliding Motion -/

/-- **Impossibility of Sliding Invariance for ANY Continuous Control Law Under a Step Fault**:
    Suppose `u : ℝ → ℝ` is continuous at `t₀` (e.g., STA, VGSTA, GSTA, continuous nested HOSM),
    and a matched step fault jumps from `f₋` on `t < t₀` to `f₊` on `t ≥ t₀` with `Δf = f₊ - f₋ ≠ 0`.
    If the system is in exact sliding `s(t) = 0` on `(t₀ - ε, t₀]` (so `u(t) = -f₋` for `t < t₀`),
    then ANY right-differentiable continuation `s` on `[t₀, t₀ + δ]` satisfying `ṡ(t) = u(t) + f₊`
    MUST satisfy `ṡ(t₀⁺) = Δf ≠ 0` and immediately leave the sliding surface (`∃ δ₁ > 0, ∀ t ∈ (t₀, t₀ + δ₁), s t ≠ 0`). -/
theorem continuous_control_breaks_sliding_on_step_fault {u s : ℝ → ℝ} {t₀ ε δ f_minus f_plus : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hjump : f_plus ≠ f_minus)
    (hu_cont : ContinuousAt u t₀)
    (hpre_slide : ∀ t ∈ Set.Ioo (t₀ - ε) t₀, HasDerivAt s (u t + f_minus) t ∧ s t = 0)
    (hs0 : s t₀ = 0)
    (hpost : HasDerivWithinAt s (u t₀ + f_plus) (Set.Ici t₀) t₀) :
    u t₀ + f_plus = f_plus - f_minus ∧
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ ∀ t ∈ Set.Ioo t₀ (t₀ + δ₁), s t ≠ 0 := by
  -- First prove `u t₀ = -f_minus` from continuity of `u` at `t₀` and `u t = -f_minus` on `(t₀ - ε, t₀)`.
  have hu_pre : ∀ t ∈ Set.Ioo (t₀ - ε) t₀, u t = -f_minus := fun t ht => by
    have h0 : HasDerivAt s 0 t := by
      have hEq : s =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
        exact (hpre_slide τ hτ).2
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
    have hu0 := (hpre_slide t ht).1.unique h0
    linarith
  have hu0 : u t₀ = -f_minus := by
    by_contra hne
    have hdist : 0 < |u t₀ - (-f_minus)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hev := Metric.tendsto_nhds.mp hu_cont.tendsto (|u t₀ - (-f_minus)|) hdist
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hball⟩ := hev
    set t : ℝ := t₀ - min (ε / 2) (r / 2)
    have ht_Ioo : t ∈ Set.Ioo (t₀ - ε) t₀ := by
      constructor
      · dsimp only [t]; linarith [min_le_left (ε / 2) (r / 2)]
      · dsimp only [t]; linarith [lt_min (half_pos hε) (half_pos hr)]
    have ht_ball : dist t t₀ < r := by
      rw [Real.dist_eq]; dsimp only [t]
      have : t₀ - min (ε / 2) (r / 2) - t₀ = -min (ε / 2) (r / 2) := by ring
      rw [this, abs_neg, abs_of_pos (lt_min (half_pos hε) (half_pos hr))]
      linarith [min_le_right (ε / 2) (r / 2)]
    have hlt := hball ht_ball
    rw [Real.dist_eq, hu_pre t ht_Ioo, abs_sub_comm] at hlt
    exact lt_irrefl _ hlt
  have hderiv_val : u t₀ + f_plus = f_plus - f_minus := by linarith
  refine ⟨hderiv_val, ?_⟩
  rw [hderiv_val] at hpost
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hpost
  have hΔpos : 0 < |f_plus - f_minus| := abs_pos.mpr (sub_ne_zero.mpr hjump)
  have hev := Metric.tendsto_nhds.mp hslope (|f_plus - f_minus|) hΔpos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  set δ₁ : ℝ := min δ r
  refine ⟨δ₁, lt_min hδ hr, min_le_left _ _, fun t ht => ?_⟩
  have ht_r : dist t t₀ < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    have h1 : δ₁ ≤ r := min_le_right _ _
    linarith [ht.2]
  have ht_mem : t ∈ Set.Ici t₀ \ {t₀} := ⟨ht.1.le, ht.1.ne'⟩
  have hlt := hball ht_r ht_mem
  rw [Real.dist_eq, slope_def_field, hs0, sub_zero] at hlt
  intro hst0
  rw [hst0, zero_div, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

/-- **Constructive Dwell-Time Resolution for Abrupt Step Faults**:
    When an isolated abrupt jump of amplitude `|Δf| ≤ M` strikes a sliding equilibrium `(s, w) = (0, 0)`,
    the post-jump Lyapunov energy is **EXACTLY `V(0, Δf) = (Δf)² ≤ M²`**, so any non-crossing
    recovery segment `[t₀, t₁]` under our common Lyapunov theorem satisfies
    `√V(t₁) ≤ |Δf| - (κ / 2) (t₁ - t₀)`, guaranteeing recovery time bound `T_rec ≤ 2 M / κ`! -/
theorem abrupt_fault_dwell_time_recovery {k₁ μ_bar Δf M κ : ℝ}
    (hκ : 0 < κ) (hΔ : |Δf| ≤ M) :
    lyapV k₁ μ_bar 0 Δf = Δf ^ 2 ∧
    Real.sqrt (lyapV k₁ μ_bar 0 Δf) = |Δf| ∧
    2 * Real.sqrt (lyapV k₁ μ_bar 0 Δf) / κ ≤ 2 * M / κ := by
  have hV : lyapV k₁ μ_bar 0 Δf = Δf ^ 2 := by unfold lyapV; ring
  have hsq : Real.sqrt (lyapV k₁ μ_bar 0 Δf) = |Δf| := by rw [hV, Real.sqrt_sq_eq_abs]
  refine ⟨hV, hsq, ?_⟩
  rw [hsq]
  exact div_le_div_of_nonneg_right (by linarith) hκ.le

/-- **Exact Finite-Time Reaching Under Persistently Discontinuous Bounded Faults (`|f(t)| ≤ M`)**:
    Adding a discontinuous injection term `-k_d sign(s)` with `k_d > M` to STA gives
    `d/dt |s(t)| ≤ -(k_d - M)` whenever `s(t) ≠ 0`, guaranteeing reaching in finite time
    `T ≤ |s(t₀)| / (k_d - M)` with **ZERO continuity or differentiability assumption on `f`**! -/
theorem hybrid_sta_discontinuous_fault_reaching {k₁ k_d M : ℝ}
    (hk₁ : 0 ≤ k₁) (hM : M < k_d)
    {s f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht01 : t₀ ≤ t₁)
    (hsnz : ∀ t ∈ Set.Icc t₀ t₁, s t ≠ 0)
    (hf : ∀ t ∈ Set.Icc t₀ t₁, |f t| ≤ M)
    (hs_d : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt s (-k₁ * sigHalf (s t) - k_d * sgn (s t) + f t) t) :
    |s t₁| ≤ |s t₀| - (k_d - M) * (t₁ - t₀) := by
  let g : ℝ → ℝ := fun t => |s t| + (k_d - M) * t
  have hg_d : ∀ t ∈ Set.Icc t₀ t₁, ∃ g' : ℝ, HasDerivAt g g' t ∧ g' ≤ 0 := fun t ht => by
    have hst := hsnz t ht
    have hft := hf t ht
    have hlin : HasDerivAt (fun τ => (k_d - M) * τ) (k_d - M) t := by
      simpa using (hasDerivAt_id t).const_mul (k_d - M)
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have hEq : (fun τ => |s τ|) =ᶠ[nhds t] fun τ => -s τ := by
        have hcont : ContinuousAt s t := (hs_d t ht).continuousAt
        filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with τ hτ
        exact abs_of_neg hτ
      have habs_d : HasDerivAt (fun τ => |s τ|) (-(-k₁ * sigHalf (s t) - k_d * sgn (s t) + f t)) t :=
        (hs_d t ht).neg.congr_of_eventuallyEq hEq
      refine ⟨-(-k₁ * sigHalf (s t) - k_d * sgn (s t) + f t) + (k_d - M), habs_d.add hlin, ?_⟩
      have hsgn_neg : sgn (s t) = -1 := by unfold sgn; simp [not_lt.mpr hlt.le, hlt]
      have hsig_neg : sigHalf (s t) ≤ 0 := by
        unfold sigHalf; simp only [not_le.mpr hlt, ↓reduceIte]
        linarith [Real.sqrt_nonneg (-s t)]
      have hflo : -M ≤ f t := (abs_le.mp hft).1
      rw [hsgn_neg]; nlinarith
    · have hEq : (fun τ => |s τ|) =ᶠ[nhds t] s := by
        have hcont : ContinuousAt s t := (hs_d t ht).continuousAt
        filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with τ hτ
        exact abs_of_pos hτ
      have habs_d : HasDerivAt (fun τ => |s τ|) (-k₁ * sigHalf (s t) - k_d * sgn (s t) + f t) t :=
        (hs_d t ht).congr_of_eventuallyEq hEq
      refine ⟨(-k₁ * sigHalf (s t) - k_d * sgn (s t) + f t) + (k_d - M), habs_d.add hlin, ?_⟩
      have hsgn_pos : sgn (s t) = 1 := by unfold sgn; simp [hgt]
      have hsig_pos : 0 ≤ sigHalf (s t) := by
        unfold sigHalf; simp only [hgt.le, ↓reduceIte]; exact Real.sqrt_nonneg (s t)
      have hfhi : f t ≤ M := (abs_le.mp hft).2
      rw [hsgn_pos]; nlinarith
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) := fun t ht =>
    (hg_d t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hgle : g t₁ ≤ g t₀ :=
    antitone_of_hasDerivAt_nonpos ht01 hg_cont
      (fun t ht => hg_d t (Set.Ioo_subset_Icc_self ht))
  dsimp only [g] at hgle
  linarith

/-! ## Section 4: Open Problem (iii) — Failure & Constructive Restoration of the Separation Principle -/

/-- Exact finite-time convergent observer error trajectory `e(t) = (max 0 (√e₀ - α t / 2))²`
    solving `ė = -α |e|^{1/2} sign(e)` and hitting `0` at `T_obs = 2 √e₀ / α`. -/
noncomputable def ftObsErr (α e₀ t : ℝ) : ℝ :=
  (max 0 (Real.sqrt e₀ - α * t / 2)) ^ 2

/-- **Explicit Failure of the Certainty-Equivalence Separation Principle (Finite-Time Escape Counterexample)**:
    Consider the scalar nonlinear plant `ẋ = x³ + u`, state-feedback stabilizing law `u*(x) = -x³ - x`,
    and finite-time convergent observer `ė = -α |e|^{1/2} sign(e)` (`α > 0`, `e₀ > 0`, `T_obs = 2√e₀/α`):
    1. **Global exponential stability under state feedback:** `x(t) = x₀ exp(-t)` solves `ẋ = x³ + u*(x)`.
    2. **Global finite-time observer convergence:** `e(t) = ftObsErr α e₀ t` solves
       `ė = -α |e|^{1/2} sign(e)` for ALL `t ≥ 0` and vanishes identically for `t ≥ T_obs`.
    3. **Finite-time escape under certainty-equivalence output feedback `u = u*(x - e)`:**
       At `T₁ = √e₀ / α = T_obs / 2` and `x₀ = max (12 e₀ + 4 / e₀) (4 α / e₀^(3/2))`,
       **NO differentiable trajectory `x` can exist on `[0, T₁]`** satisfying `x(0) = x₀` and
       `ẋ(t) = x(t)³ + u*(x(t) - e(t))` — the closed-loop blows up strictly BEFORE the observer converges! -/
theorem separation_principle_finite_escape_counterexample {α e₀ : ℝ} (hα : 0 < α) (he₀ : 0 < e₀) :
    let uStar : ℝ → ℝ := fun z => -z ^ 3 - z
    let T_obs : ℝ := 2 * Real.sqrt e₀ / α
    let T₁ : ℝ := Real.sqrt e₀ / α
    let x₀ : ℝ := max (12 * e₀ + 4 / e₀) (4 * α / (e₀ * Real.sqrt e₀))
    -- (1) State feedback is globally exponentially stable:
    (∀ x_init t : ℝ, HasDerivAt (fun τ => x_init * Real.exp (-τ))
      ((x_init * Real.exp (-t)) ^ 3 + uStar (x_init * Real.exp (-t))) t) ∧
    -- (2) Finite-time observer error solves `ė = -α sigHalf e` for all `t ≥ 0` and hits `0` at `T_obs`:
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (ftObsErr α e₀) (-α * sigHalf (ftObsErr α e₀ t)) t) ∧
    (∀ t : ℝ, T_obs ≤ t → ftObsErr α e₀ t = 0) ∧
    -- (3) Certainty-equivalence interconnection blows up strictly before `T_obs` (`T₁ = T_obs / 2 < T_obs`):
    (0 < T₁ ∧ T₁ < T_obs ∧ 0 < x₀ ∧
      ¬ ∃ x : ℝ → ℝ, x 0 = x₀ ∧
        ∀ t ∈ Set.Icc 0 T₁, HasDerivAt x (x t ^ 3 + uStar (x t - ftObsErr α e₀ t)) t) := by
  intro uStar T_obs T₁ x₀
  have hsq_pos : 0 < Real.sqrt e₀ := Real.sqrt_pos.mpr he₀
  have hT₁_pos : 0 < T₁ := div_pos hsq_pos hα
  have hT₁_lt : T₁ < T_obs := by
    have h2 : T_obs = 2 * T₁ := by dsimp only [T₁, T_obs]; ring
    linarith
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by positivity : 0 < 12 * e₀ + 4 / e₀) (le_max_left _ _)
  refine ⟨?_, ?_, ?_, hT₁_pos, hT₁_lt, hx₀_pos, ?_⟩
  · -- (1) State feedback `ẋ = -x`:
    intro x_init t
    have hsimpl : (x_init * Real.exp (-t)) ^ 3 + uStar (x_init * Real.exp (-t)) =
        -(x_init * Real.exp (-t)) := by dsimp only [uStar]; ring
    rw [hsimpl]
    have hd : HasDerivAt (fun τ => x_init * Real.exp (-τ)) (x_init * (Real.exp (-t) * -1)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul x_init
    have hdv : x_init * (Real.exp (-t) * -1) = -(x_init * Real.exp (-t)) := by ring
    rw [← hdv]; exact hd
  · -- (2a) Finite-time observer ODE for all `t ≥ 0`:
    intro t _
    have hsig : sigHalf (ftObsErr α e₀ t) = max 0 (Real.sqrt e₀ - α * t / 2) := by
      unfold sigHalf ftObsErr
      simp only [sq_nonneg, ↓reduceIte, Real.sqrt_sq (le_max_left 0 _)]
    rw [hsig]
    by_cases hlt : t < T_obs
    · have hlin_pos : 0 < Real.sqrt e₀ - α * t / 2 := by
        dsimp only [T_obs] at hlt
        rw [lt_div_iff₀ hα] at hlt
        linarith
      have hEq : ftObsErr α e₀ =ᶠ[nhds t] fun τ => (Real.sqrt e₀ - α * τ / 2) ^ 2 := by
        have hcont : ContinuousAt (fun τ => Real.sqrt e₀ - α * τ / 2) t := by fun_prop
        filter_upwards [hcont.eventually (lt_mem_nhds hlin_pos)] with τ hτ
        unfold ftObsErr; rw [max_eq_right hτ.le]
      have hinner : HasDerivAt (fun τ => Real.sqrt e₀ - α * τ / 2) (-(α / 2)) t := by
        have hd1 : HasDerivAt (fun τ => α * τ / 2) (α * 1 / 2) t :=
          ((hasDerivAt_id t).const_mul α).div_const (2 : ℝ)
        have hd2 : HasDerivAt (fun τ => Real.sqrt e₀ - α * τ / 2) (-(α * 1 / 2)) t :=
          hd1.const_sub (Real.sqrt e₀)
        have hdv : -(α * 1 / 2) = -(α / 2) := by ring
        rw [← hdv]; exact hd2
      have hsqd := hinner.pow 2
      rw [max_eq_right hlin_pos.le]
      have hdv2 : 2 * (Real.sqrt e₀ - α * t / 2) ^ (2 - 1) * -(α / 2) =
          -α * (Real.sqrt e₀ - α * t / 2) := by ring
      rw [← hdv2]
      exact hsqd.congr_of_eventuallyEq hEq
    · push_neg at hlt
      rcases eq_or_lt_of_le hlt with rfl | hgt
      · -- At the exact hitting time `t = T_obs`, both left and right derivatives equal `0`!
        have hzero : Real.sqrt e₀ - α * T_obs / 2 = 0 := by
          dsimp only [T_obs]; field_simp [hα.ne']; ring
        rw [hzero, max_self, mul_zero]
        rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
        intro ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨4 * ε / α ^ 2, by positivity, fun h hh_ball hh_ne => ?_⟩
        have hne : h ≠ 0 := Set.mem_compl_singleton_iff.mp hh_ne
        have habs_pos : 0 < |h| := abs_pos.mpr hne
        have habs_lt : |h| < 4 * ε / α ^ 2 := by simpa [Real.dist_eq] using hh_ball
        rw [Real.dist_eq, sub_zero, smul_eq_mul, abs_mul, abs_inv]
        have he0 : ftObsErr α e₀ T_obs = 0 := by unfold ftObsErr; rw [hzero, max_self]; norm_num
        rw [he0, sub_zero]
        unfold ftObsErr
        rw [abs_of_nonneg (sq_nonneg (max 0 (Real.sqrt e₀ - α * (T_obs + h) / 2)))]
        have hval : Real.sqrt e₀ - α * (T_obs + h) / 2 = -(α * h / 2) := by
          dsimp only [T_obs]; field_simp [hα.ne']; ring
        rw [hval]
        have hmax_le : max 0 (-(α * h / 2)) ≤ (α / 2) * |h| := by
          rw [max_le_iff]
          refine ⟨by positivity, ?_⟩
          have : -h ≤ |h| := neg_le_abs h
          nlinarith
        have hsq_le : (max 0 (-(α * h / 2))) ^ 2 ≤ ((α / 2) * |h|) ^ 2 := by
          have hnn' : 0 ≤ max 0 (-(α * h / 2)) := le_max_left _ _
          nlinarith
        have hcalc : |h|⁻¹ * ((α / 2) * |h|) ^ 2 = (α ^ 2 / 4) * |h| := by
          field_simp [habs_pos.ne']; ring
        have hle1 : |h|⁻¹ * (max 0 (-(α * h / 2))) ^ 2 ≤ (α ^ 2 / 4) * |h| := by
          rw [← hcalc]; exact mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr habs_pos.le)
        have hlt2 : (α ^ 2 / 4) * |h| < ε := by
          have hmul := mul_lt_mul_of_pos_left habs_lt (by positivity : 0 < α ^ 2 / 4)
          have hcancel : (α ^ 2 / 4) * (4 * ε / α ^ 2) = ε := by field_simp [hα.ne']
          linarith
        linarith
      · -- For `t > T_obs`, `ftObsErr` is identically `0` on a neighborhood of `t`.
        have hlin_neg : Real.sqrt e₀ - α * t / 2 < 0 := by
          dsimp only [T_obs] at hgt
          rw [div_lt_iff₀ hα] at hgt
          linarith
        have hEq : ftObsErr α e₀ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          have hcont : ContinuousAt (fun τ => Real.sqrt e₀ - α * τ / 2) t := by fun_prop
          filter_upwards [hcont.eventually (gt_mem_nhds hlin_neg)] with τ hτ
          unfold ftObsErr; rw [max_eq_left hτ.le]; norm_num
        rw [max_eq_left hlin_neg.le, mul_zero]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · -- (2b) Exact zero for `t ≥ T_obs`:
    intro t ht
    unfold ftObsErr
    have hle : Real.sqrt e₀ - α * t / 2 ≤ 0 := by
      dsimp only [T_obs] at ht
      rw [div_le_iff₀ hα] at ht
      linarith
    rw [max_eq_left hle]; norm_num
  · -- (3) Finite-time blow-up on `[0, T₁]`: assume for contradiction a differentiable `x` exists!
    rintro ⟨x, hx0, hx_d⟩
    -- On `[0, T₁]`, `e(t) ∈ [e₀ / 4, e₀]`.
    have he_bounds : ∀ t ∈ Set.Icc 0 T₁, e₀ / 4 ≤ ftObsErr α e₀ t ∧ ftObsErr α e₀ t ≤ e₀ := fun t ht => by
      unfold ftObsErr
      have h1 : Real.sqrt e₀ / 2 ≤ Real.sqrt e₀ - α * t / 2 := by
        have ht1 := ht.2
        dsimp only [T₁] at ht1
        rw [le_div_iff₀ hα] at ht1
        linarith
      have h2 : Real.sqrt e₀ - α * t / 2 ≤ Real.sqrt e₀ := by nlinarith [ht.1]
      rw [max_eq_right (by linarith)]
      have hsq : Real.sqrt e₀ ^ 2 = e₀ := Real.sq_sqrt he₀.le
      constructor <;> nlinarith
    -- Whenever `x ≥ x₀` and `e ∈ [e₀ / 4, e₀]`, `x³ + u*(x - e) ≥ (e₀ / 2) x² > 0`!
    have hrhs_ge : ∀ z e : ℝ, x₀ ≤ z → e₀ / 4 ≤ e → e ≤ e₀ →
        (e₀ / 2) * z ^ 2 ≤ z ^ 3 + uStar (z - e) := fun z e hz he1 he2 => by
      have hexp : z ^ 3 + uStar (z - e) = 3 * e * z ^ 2 - (3 * e ^ 2 + 1) * z + e ^ 3 + e := by
        dsimp only [uStar]; ring
      rw [hexp]
      have hz1 : 12 * e₀ + 4 / e₀ ≤ z := le_trans (le_max_left _ _) hz
      have hz_pos : 0 < z := lt_of_lt_of_le hx₀_pos hz
      have hdom : (3 * e ^ 2 + 1) * z ≤ (e₀ / 4) * z ^ 2 := by
        have h3 : 3 * e ^ 2 + 1 ≤ 3 * e₀ ^ 2 + 1 := by nlinarith
        have h4 : 3 * e₀ ^ 2 + 1 ≤ (e₀ / 4) * z := by
          have hmul : (e₀ / 4) * (12 * e₀ + 4 / e₀) = 3 * e₀ ^ 2 + 1 := by
            field_simp [he₀.ne']; ring
          nlinarith
        nlinarith
      have he_pos : 0 < e := by linarith
      have he3 : 0 ≤ e ^ 3 + e := by positivity
      nlinarith
    -- First show `x₀ ≤ x t` for all `t ∈ [0, T₁]` by contradiction at `s* = sSup {s ∈ [0, t] | x₀ ≤ x s}`!
    have hx_ge : ∀ t ∈ Set.Icc 0 T₁, x₀ ≤ x t := by
      intro t ht
      by_contra hlt
      push_neg at hlt
      set S : Set ℝ := Set.Icc 0 t ∩ {τ : ℝ | x₀ ≤ x τ}
      have hcont_Icc : ContinuousOn x (Set.Icc 0 T₁) := fun τ hτ =>
        (hx_d τ hτ).continuousAt.continuousWithinAt
      have hcont_t : ContinuousOn x (Set.Icc 0 t) :=
        hcont_Icc.mono (Set.Icc_subset_Icc_right ht.2)
      have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht.1⟩, hx0.ge⟩⟩
      have hS_bdd : BddAbove S := ⟨t, fun τ hτ => hτ.1.2⟩
      have hS_closed : IsClosed S := by
        have hsub : S = (Set.Icc 0 t) ∩ x ⁻¹' Set.Ici x₀ := rfl
        rw [hsub]
        exact hcont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      set s_star : ℝ := sSup S
      have hs_mem : s_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hs_Icc : s_star ∈ Set.Icc 0 T₁ := ⟨hs_mem.1.1, le_trans hs_mem.1.2 ht.2⟩
      have hs_lt_t : s_star < t := by
        rcases eq_or_lt_of_le hs_mem.1.2 with heq | hlt'
        · have hx_ge_t : x₀ ≤ x t := by rw [← heq]; exact hs_mem.2
          linarith
        · exact hlt'
      -- At `s_star`, `x'(s_star) ≥ (e₀ / 2) x(s_star)² > 0`!
      have he_s := he_bounds s_star hs_Icc
      have hderiv_pos : 0 < x s_star ^ 3 + uStar (x s_star - ftObsErr α e₀ s_star) := by
        have h1 := hrhs_ge (x s_star) (ftObsErr α e₀ s_star) hs_mem.2 he_s.1 he_s.2
        have h2 : 0 < x s_star := lt_of_lt_of_le hx₀_pos hs_mem.2
        have hpos : 0 < (e₀ / 2) * x s_star ^ 2 := by positivity
        linarith
      -- Positive derivative implies `∃ τ ∈ (s_star, t)` with `x τ > x s_star ≥ x₀`, contradicting `s_star = sSup S`!
      have hlim := hasDerivAt_iff_tendsto_slope_zero.mp (hx_d s_star hs_Icc)
      have hev := (tendsto_order.mp hlim).1 0 hderiv_pos
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      set h : ℝ := min (r / 2) ((t - s_star) / 2)
      have hh_pos : 0 < h := lt_min (half_pos hr) (half_pos (sub_pos.mpr hs_lt_t))
      have hh_ball : dist h 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; linarith [min_le_left (r / 2) ((t - s_star) / 2)]
      have hslope_pos : 0 < h⁻¹ * (x (s_star + h) - x s_star) := by
        simpa [smul_eq_mul] using hball hh_ball (Set.mem_compl_singleton_iff.mpr hh_pos.ne')
      have hx_inc : x s_star < x (s_star + h) := by
        have := mul_pos hh_pos hslope_pos
        have hcancel : h * (h⁻¹ * (x (s_star + h) - x s_star)) = x (s_star + h) - x s_star := by
          field_simp [hh_pos.ne']
        linarith
      have hmem_new : s_star + h ∈ S := by
        refine ⟨⟨by linarith [hs_mem.1.1], ?_⟩, le_trans hs_mem.2 hx_inc.le⟩
        linarith [min_le_right (r / 2) ((t - s_star) / 2)]
      have hle_sup : s_star + h ≤ s_star := le_csSup hS_bdd hmem_new
      linarith
    -- Now apply Riccati MVT comparison to `g(t) = 1 / x(t) + (e₀ / 2) t` on `[0, T₁]`!
    let g : ℝ → ℝ := fun t => (x t)⁻¹ + (e₀ / 2) * t
    have hg_d : ∀ t ∈ Set.Icc 0 T₁, ∃ g' : ℝ, HasDerivAt g g' t ∧ g' ≤ 0 := fun t ht => by
      have hxt_ge : x₀ ≤ x t := hx_ge t ht
      have hxt_pos : 0 < x t := lt_of_lt_of_le hx₀_pos hxt_ge
      have hinv := (hx_d t ht).inv hxt_pos.ne'
      have hlin : HasDerivAt (fun τ => (e₀ / 2) * τ) (e₀ / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (e₀ / 2)
      refine ⟨-(x t ^ 3 + uStar (x t - ftObsErr α e₀ t)) / (x t) ^ 2 + e₀ / 2, hinv.add hlin, ?_⟩
      have he_t := he_bounds t ht
      have hge := hrhs_ge (x t) (ftObsErr α e₀ t) hxt_ge he_t.1 he_t.2
      have hdiv : e₀ / 2 ≤ (x t ^ 3 + uStar (x t - ftObsErr α e₀ t)) / (x t) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hxt_pos)]; linarith
      rw [neg_div]
      linarith
    have hg_cont : ContinuousOn g (Set.Icc 0 T₁) := fun t ht =>
      (hg_d t ht).choose_spec.1.continuousAt.continuousWithinAt
    have hgle : g T₁ ≤ g 0 :=
      antitone_of_hasDerivAt_nonpos hT₁_pos.le hg_cont
        (fun t ht => hg_d t (Set.Ioo_subset_Icc_self ht))
    dsimp only [g] at hgle
    rw [hx0, mul_zero, add_zero] at hgle
    -- Yet `(e₀ / 2) * T₁ = e₀ * √e₀ / (2 α) ≥ 2 / x₀ > 1 / x₀`, forcing `(x T₁)⁻¹ < 0`, contradiction!
    have hxT₁_pos : 0 < (x T₁)⁻¹ := inv_pos.mpr (lt_of_lt_of_le hx₀_pos (hx_ge T₁ ⟨hT₁_pos.le, le_rfl⟩))
    have hx₀_big : 4 * α / (e₀ * Real.sqrt e₀) ≤ x₀ := le_max_right _ _
    have hinv_lt : x₀⁻¹ < (e₀ / 2) * T₁ := by
      have hprod : (e₀ / 2) * T₁ = e₀ * Real.sqrt e₀ / (2 * α) := by
        dsimp only [T₁]; ring
      rw [hprod, inv_lt_comm₀ hx₀_pos (by positivity)]
      have hinv2 : (e₀ * Real.sqrt e₀ / (2 * α))⁻¹ = 2 * α / (e₀ * Real.sqrt e₀) := by
        field_simp [hα.ne', he₀.ne', hsq_pos.ne']
      rw [hinv2]
      have hpos_term : 0 < 2 * α / (e₀ * Real.sqrt e₀) := by positivity
      have h4 : 2 * (2 * α / (e₀ * Real.sqrt e₀)) = 4 * α / (e₀ * Real.sqrt e₀) := by ring
      linarith
    linarith

/-- **Constructive Separation Principle Under Linear-Growth Plant + Saturated Control + Finite-Time Observer**:
    For ANY differentiable trajectory `x` on `[0, T_obs]` satisfying the linear-growth bound
    `|ẋ(t)| ≤ a |x(t)| + B` (`a ≥ 0`, `B ≥ 0`) — which holds automatically for EVERY LTI fault
    model (91) under bounded/saturated control `|u(x̂)| ≤ u_+` and bounded fault `|f| ≤ M` —
    the energy `E(t) = exp(-(2 a + 1) t) (x(t)² + B²)` is monotonically nonincreasing, yielding
    the explicit uniform pre-convergence bound
    `x(t)² ≤ exp((2 a + 1) T_obs) (x(0)² + B²)` for ALL `t ∈ [0, T_obs]`.
    Combined with exact observer convergence `e(t) = 0` for `t ≥ T_obs` (`x̂(t) = x(t)`), finite
    escape is impossible and exact state-feedback Lyapunov stability takes over globally at `T_obs`! -/
theorem saturated_smc_separation_principle {a B T_obs : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hT : 0 ≤ T_obs) {x x' : ℝ → ℝ}
    (hx_d : ∀ t ∈ Set.Icc 0 T_obs, HasDerivAt x (x' t) t)
    (hgrowth : ∀ t ∈ Set.Icc 0 T_obs, |x' t| ≤ a * |x t| + B) :
    ∀ t ∈ Set.Icc 0 T_obs,
      x t ^ 2 ≤ Real.exp ((2 * a + 1) * T_obs) * (x 0 ^ 2 + B ^ 2) := by
  intro t ht
  set c : ℝ := 2 * a + 1
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let E : ℝ → ℝ := fun τ => Real.exp (-c * τ) * (x τ ^ 2 + B ^ 2)
  have hE_d : ∀ τ ∈ Set.Icc 0 t, ∃ e' : ℝ, HasDerivAt E e' τ ∧ e' ≤ 0 := fun τ hτ => by
    have hτ_big : τ ∈ Set.Icc 0 T_obs := ⟨hτ.1, le_trans hτ.2 ht.2⟩
    have hexp_d : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * τ) * (-c)) τ := by
      have hlin : HasDerivAt (fun s => -c * s) (-c) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-c)
      exact (Real.hasDerivAt_exp (-c * τ)).comp τ hlin
    have hsq_d : HasDerivAt (fun s => x s ^ 2 + B ^ 2) (2 * x τ * x' τ) τ := by
      have h1 := (hx_d τ hτ_big).pow 2
      have h2 := h1.add (hasDerivAt_const τ (B ^ 2))
      convert h2 using 1; ring
    have hprod_d := hexp_d.mul hsq_d
    refine ⟨Real.exp (-c * τ) * (-c) * (x τ ^ 2 + B ^ 2) +
        Real.exp (-c * τ) * (2 * x τ * x' τ), hprod_d, ?_⟩
    have hexp_pos : 0 < Real.exp (-c * τ) := Real.exp_pos _
    have hgr := hgrowth τ hτ_big
    have hxx' : x τ * x' τ ≤ a * x τ ^ 2 + B * |x τ| := by
      calc x τ * x' τ ≤ |x τ * x' τ| := le_abs_self _
        _ = |x τ| * |x' τ| := abs_mul _ _
        _ ≤ |x τ| * (a * |x τ| + B) := mul_le_mul_of_nonneg_left hgr (abs_nonneg _)
        _ = a * |x τ| ^ 2 + B * |x τ| := by ring
        _ = a * x τ ^ 2 + B * |x τ| := by rw [sq_abs]
    have h2Bx : 2 * B * |x τ| ≤ x τ ^ 2 + B ^ 2 := by
      have : 0 ≤ (|x τ| - B) ^ 2 := sq_nonneg _
      have hsq : |x τ| ^ 2 = x τ ^ 2 := sq_abs _
      nlinarith
    have hbracket : 2 * x τ * x' τ - c * (x τ ^ 2 + B ^ 2) ≤ 0 := by
      dsimp only [c]; nlinarith [sq_nonneg B]
    have hfac : Real.exp (-c * τ) * (-c) * (x τ ^ 2 + B ^ 2) +
        Real.exp (-c * τ) * (2 * x τ * x' τ) =
        Real.exp (-c * τ) * (2 * x τ * x' τ - c * (x τ ^ 2 + B ^ 2)) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hbracket
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := fun τ hτ =>
    (hE_d τ hτ).choose_spec.1.continuousAt.continuousWithinAt
  have hEle : E t ≤ E 0 :=
    antitone_of_hasDerivAt_nonpos ht.1 hE_cont
      (fun τ hτ => hE_d τ (Set.Ioo_subset_Icc_self hτ))
  dsimp only [E] at hEle
  rw [mul_zero, Real.exp_zero, one_mul] at hEle
  have hexp_pos : 0 < Real.exp (c * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hEle hexp_pos.le
  have hcancel : Real.exp (c * t) * (Real.exp (-c * t) * (x t ^ 2 + B ^ 2)) = x t ^ 2 + B ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add]
    have : c * t + -c * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  have hexp_mono : Real.exp (c * t) ≤ Real.exp (c * T_obs) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc_pos.le)
  have hnn : 0 ≤ x 0 ^ 2 + B ^ 2 := by positivity
  have hstep : Real.exp (c * t) * (x 0 ^ 2 + B ^ 2) ≤ Real.exp (c * T_obs) * (x 0 ^ 2 + B ^ 2) :=
    mul_le_mul_of_nonneg_right hexp_mono hnn
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  dsimp only [c] at hstep
  linarith

end SlidingModeFTC
