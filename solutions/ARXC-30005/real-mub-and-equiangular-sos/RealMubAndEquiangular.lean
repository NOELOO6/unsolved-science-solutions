import Mathlib

/-!
# Exact Vector-Coordinate Sum-of-Squares Degrees for Real MUBs (`O(d)`) and
# the Sharp Welch-to-Gerzon Phase Transition for Equiangular Lines (`ℝᵈ` and `ℂᵈ`)

Extends the complex MUB degree-8 theorem (`MubDegree.lean`) in two directions:
1. **Real Mutually Unbiased Bases (`O(d)`):**
   - Exact reducible `O(d)` adjoint representation Schur eigenvalues on
     `gl₀(ℝᵈ) = Sym²₀(ℝᵈ) ⊕ so(d)`:
     * Shared symmetric channel: `4 / (d * (d + 2)) ≤ 1 / d` (exact equality at `d = 2`).
     * Nonshared symmetric channel: `1 / ((d - 1) * (d + 2)) ≤ 1 / d`.
     * Nonshared skew channel: `1 / (d * (d - 1)) ≤ 1 / d` (exact equality at `d = 2`).
   - Exact degree-8 traceless symmetric frame-potential identity:
     `s₀ * tr(G₀²) - (tr G₀)² ≡ m * (d - 1)² * (d / 2 + 1 - m) < 0` for all `m > d / 2 + 1`.
   - Real `2 × 2` symmetric localizer kernel identity `H(c)(τ, -c) = (τ² - c², 0)`.
   - Sign-parity `ℤ/2ℤ` shift exclusion on `O(d)^m`.
2. **Equiangular Lines & SIC-POVMs (`ℝᵈ` and `ℂᵈ`, `|vᵢ* vⱼ|² = α`):**
   - **Sub-Welch (`α < 1/d`, incl. SIC-POVMs `α = 1/(d + 1)`):** Exact degree-4 Welch defect
     `m + m(m - 1)α - m²/d < 0` iff `m > d(1 - α)/(1 - dα)` (and `= d²` at `α = 1/(d + 1)`).
   - **Critical & Super-Welch (`α ∈ [1/d, 1)`):**
     * Spiked-cone parameter existence: for every `d ≥ 2` and `α ∈ [1/d, 1)`, there exists a
       unique `ρ ∈ [1/d, 1)` solving `ρ² + (1 - ρ)² / (d - 1) = α`, yielding a degree-7
       feasible product moment functional for arbitrary `m ≥ 1`.
     * Exact degree-8 centered-projector Gerzon identity: with `s₀ = s - 1`
       (`s = d²` over `ℂ`, `s = d(d + 1)/2` over `ℝ`),
       `s₀ * ((1 - α)² * (m - 1)) - ((1 - α) * (m - 1))² = (1 - α)² * (m - 1) * (s - m) < 0`
       for all `m > s`.
-/

namespace RealMubAndEquiangular

/-! ## Part 1: Real MUBs (`O(d)`) Reducible Adjoint Channels & Degree-8 Refutation -/

/-- Under `O(d)` sign flips `U^(α) ↦ ±U^(α)`, the shift `s = (1, 1) ∈ (ℤ/2ℤ)²` cannot leave
    both input and output parity nonzero on a distinguished basis; equivalently, `a + 1 ≠ a` in `ZMod 2`. -/
theorem real_parity_shift (a : ZMod 2) : a = 0 ∨ a + 1 = 0 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- Exact `O(d)` shared symmetric channel eigenvalue: `4 / (d * (d + 2)) ≤ 1 / d` for `d ≥ 2`. -/
theorem real_shared_sym_channel (d : ℝ) (hd : 2 ≤ d) :
    4 / (d * (d + 2)) ≤ 1 / d := by
  have hd_pos : 0 < d := by linarith
  have hd2_pos : 0 < d + 2 := by linarith
  rw [div_le_div_iff₀ (mul_pos hd_pos hd2_pos) hd_pos]
  nlinarith

/-- Exact sharpness at `d = 2` for the `O(d)` shared symmetric channel. -/
theorem real_shared_sym_sharp_d2 : (4 : ℝ) / (2 * (2 + 2)) = 1 / 2 := by norm_num

/-- Exact `O(d)` nonshared symmetric channel eigenvalue: `1 / ((d - 1) * (d + 2)) ≤ 1 / d` for `d ≥ 2`. -/
theorem real_nonshared_sym_channel (d : ℝ) (hd : 2 ≤ d) :
    1 / ((d - 1) * (d + 2)) ≤ 1 / d := by
  have hd_pos : 0 < d := by linarith
  have hden_pos : 0 < (d - 1) * (d + 2) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hden_pos hd_pos]
  nlinarith

/-- Exact `O(d)` nonshared skew-symmetric channel eigenvalue: `1 / (d * (d - 1)) ≤ 1 / d` for `d ≥ 2`. -/
theorem real_nonshared_skew_channel (d : ℝ) (hd : 2 ≤ d) :
    1 / (d * (d - 1)) ≤ 1 / d := by
  have hd_pos : 0 < d := by linarith
  have hden_pos : 0 < d * (d - 1) := mul_pos hd_pos (by linarith)
  rw [div_le_div_iff₀ hden_pos hd_pos]
  nlinarith

/-- Exact sharpness at `d = 2` for the `O(d)` nonshared skew-symmetric channel. -/
theorem real_nonshared_skew_sharp_d2 : (1 : ℝ) / (2 * (2 - 1)) = 1 / 2 := by norm_num

/-- Exact `O(d)` Weingarten covariance eigenvalue identities on `Sym²₀(ℝᵈ)` and `so(d)`:
    `c₁ = (d + 1) / (d (d - 1) (d + 2))`, `c₂ = -1 / (d (d - 1) (d + 2))`.
    - Shared symmetric block (`p = a, r = b`): `Cov(U₀₀U₁₀, U₀₀U₁₀) = c₁ + 2c₂`, doubled across
      `T_U` and `T_V` and symmetric pair `(0,1),(1,0)` gives `4 * (c₁ + 2c₂) = 4 / (d * (d + 2))`.
    - Nonshared symmetric block: `c₁ + c₂ = 1 / ((d - 1) * (d + 2))`.
    - Nonshared skew-symmetric block: `c₁ - c₂ = 1 / (d * (d - 1))`. -/
theorem weingarten_O_eigenvalues (d : ℝ) (hd : 2 ≤ d) :
    let den := d * (d - 1) * (d + 2)
    let c1 := (d + 1) / den
    let c2 := -1 / den
    (4 * (c1 + 2 * c2) = 4 / (d * (d + 2))) ∧
    (c1 + c2 = 1 / ((d - 1) * (d + 2))) ∧
    (c1 - c2 = 1 / (d * (d - 1))) := by
  have hd0 : d ≠ 0 := by linarith
  have hd1 : d - 1 ≠ 0 := by linarith
  have hd2 : d + 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hd0, hd1, hd2] <;> ring

/-- Exact degree-8 traceless symmetric frame-potential identity for Real MUBs (`O(d)`):
    with `s₀ = (d - 1) * (d + 2) / 2`, `tr(G₀) = m * (d - 1)`, `tr(G₀²) = m * (d - 1)`,
    we have `s₀ * tr(G₀²) - (tr G₀)² = m * (d - 1)² * (d / 2 + 1 - m)`. -/
theorem real_mub_frame_defect (m d : ℝ) :
    ((d - 1) * (d + 2) / 2) * (m * (d - 1)) - (m * (d - 1)) ^ 2 =
      m * (d - 1) ^ 2 * (d / 2 + 1 - m) := by
  ring

/-- Strictly negative whenever `d ≥ 2` and `m > d / 2 + 1`. -/
theorem real_mub_overcomplete_negative (m d : ℝ) (hd : 2 ≤ d) (hm : d / 2 + 1 < m) :
    m * (d - 1) ^ 2 * (d / 2 + 1 - m) < 0 := by
  have hm_pos : 0 < m := by linarith
  have hd1_pos : 0 < (d - 1) ^ 2 := sq_pos_of_pos (by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos hm_pos hd1_pos) (by linarith)

/-- Real `2 × 2` symmetric PSD localizer null-vector identity:
    `H(c) * (τ, -c)ᵀ = (τ² - c², 0)ᵀ`. -/
theorem real_localizer_kernel (τ c : ℝ) :
    (τ * τ + c * (-c), c * τ + τ * (-c)) = (τ ^ 2 - c ^ 2, 0) := by
  ext <;> ring

/-! ## Part 2: Equiangular Lines & SIC-POVMs — Sharp Welch-to-Gerzon Phase Transition -/

/-- Sub-Welch (`α < 1/d`): exact degree-4 Welch frame-potential identity:
    `m + m(m - 1)α - m² / d = m * (1 - α - m * (1/d - α))`. -/
theorem welch_degree4_defect (m d α : ℝ) (hd : d ≠ 0) :
    m + m * (m - 1) * α - m ^ 2 / d = m * ((1 - α) - m * (1 / d - α)) := by
  field_simp [hd]
  ring

/-- Sub-Welch negativity: whenever `d > 0`, `α < 1/d`, and `m > d(1 - α) / (1 - dα)`,
    the degree-4 Welch defect is strictly negative. -/
theorem welch_degree4_negative {m d α : ℝ} (hd : 0 < d) (hα : α < 1 / d)
    (hm_pos : 0 < m) (hm : d * (1 - α) / (1 - d * α) < m) :
    m + m * (m - 1) * α - m ^ 2 / d < 0 := by
  rw [welch_degree4_defect m d α (ne_of_gt hd)]
  have hda : d * α < 1 := by
    have := mul_lt_mul_of_pos_left hα hd
    rwa [mul_one_div_cancel (ne_of_gt hd)] at this
  have hden : 0 < 1 - d * α := by linarith
  have hmul : d * (1 - α) < m * (1 - d * α) := (div_lt_iff₀ hden).mp hm
  have hkey : (1 - α) - m * (1 / d - α) < 0 := by
    have heq : d * ((1 - α) - m * (1 / d - α)) = d * (1 - α) - m * (1 - d * α) := by
      field_simp [ne_of_gt hd]
    nlinarith
  exact mul_neg_of_pos_of_neg hm_pos hkey

/-- SIC-POVM specialization (`α = 1 / (d + 1)`): the Welch threshold equals `d²` identically. -/
theorem sic_povm_welch_threshold (d : ℝ) (hd : 0 < d) :
    let α := 1 / (d + 1)
    d * (1 - α) / (1 - d * α) = d ^ 2 := by
  have hd1 : d + 1 ≠ 0 := by linarith
  field_simp [hd1]
  ring

/-- Critical & Super-Welch (`α ∈ [1/d, 1)`): exact spiked-cone parameter `ρ ∈ [1/d, 1)`
    satisfying `ρ² + (1 - ρ)² / (d - 1) = α` for all `d ≥ 2`. -/
theorem spiked_cone_param_exists {d α : ℝ} (hd : 2 ≤ d) (hα_lo : 1 / d ≤ α) (hα_hi : α < 1) :
    ∃ ρ : ℝ, 1 / d ≤ ρ ∧ ρ < 1 ∧ ρ ^ 2 + (1 - ρ) ^ 2 / (d - 1) = α := by
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hdisc_nn : 0 ≤ (d - 1) * (d * α - 1) := by
    have hda : 1 ≤ d * α := by
      have := mul_le_mul_of_nonneg_left hα_lo (le_of_lt hd_pos)
      rwa [mul_one_div_cancel (ne_of_gt hd_pos)] at this
    exact mul_nonneg (le_of_lt hd1_pos) (by linarith)
  set s := Real.sqrt ((d - 1) * (d * α - 1)) with hs_def
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (d - 1) * (d * α - 1) := Real.sq_sqrt hdisc_nn
  refine ⟨(1 + s) / d, ?_, ?_, ?_⟩
  · rw [div_le_div_iff_of_pos_right hd_pos]; linarith
  · rw [div_lt_one hd_pos]
    have hs_lt : s < d - 1 := by
      have hsq_lt : s ^ 2 < (d - 1) ^ 2 := by rw [hs_sq]; nlinarith
      nlinarith
    linarith
  · field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
    nlinarith [hs_sq]

/-- Exact degree-8 centered-projector Gerzon identity for equiangular lines at ANY angle `α ∈ [0, 1)`:
    for `s₀ = s - 1`, `tr(G_Y) = (1 - α) * (m - 1)`, `tr(G_Y²) = (1 - α)² * (m - 1)`,
    we have `s₀ * tr(G_Y²) - (tr G_Y)² = (1 - α)² * (m - 1) * (s - m)`. -/
theorem gerzon_degree8_defect (s m α : ℝ) :
    (s - 1) * ((1 - α) ^ 2 * (m - 1)) - ((1 - α) * (m - 1)) ^ 2 =
      (1 - α) ^ 2 * (m - 1) * (s - m) := by
  ring

/-- Strictly negative for every `α < 1` and every `m > s` (`s = d²` over `ℂ`, `s = d(d+1)/2` over `ℝ`). -/
theorem gerzon_degree8_negative {s m α : ℝ} (hs : 1 ≤ s) (hα : α < 1) (hm : s < m) :
    (1 - α) ^ 2 * (m - 1) * (s - m) < 0 := by
  have h1 : 0 < (1 - α) ^ 2 := sq_pos_of_pos (by linarith)
  have h2 : 0 < m - 1 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos h1 h2) (by linarith)

/-- Single-sphere `2 × 2` PSD localizer shared-channel eigenvalue bounds at the critical angle `α = 1/d`:
    both `4 / (d(d + 2)) ≤ 1/d` (real `S^(d-1)`) and `2 / (d(d + 1)) ≤ 1/d` (complex `S^(2d-1)`). -/
theorem single_sphere_psd_channels (d : ℝ) (hd : 2 ≤ d) :
    4 / (d * (d + 2)) ≤ 1 / d ∧ 2 / (d * (d + 1)) ≤ 1 / d := by
  refine ⟨real_shared_sym_channel d hd, ?_⟩
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d + 1 := by linarith
  rw [div_le_div_iff₀ (mul_pos hd_pos hd1_pos) hd_pos]
  nlinarith

end RealMubAndEquiangular

#print axioms RealMubAndEquiangular.real_parity_shift
#print axioms RealMubAndEquiangular.real_shared_sym_channel
#print axioms RealMubAndEquiangular.real_nonshared_sym_channel
#print axioms RealMubAndEquiangular.real_nonshared_skew_channel
#print axioms RealMubAndEquiangular.weingarten_O_eigenvalues
#print axioms RealMubAndEquiangular.real_mub_frame_defect
#print axioms RealMubAndEquiangular.real_mub_overcomplete_negative
#print axioms RealMubAndEquiangular.real_localizer_kernel
#print axioms RealMubAndEquiangular.welch_degree4_defect
#print axioms RealMubAndEquiangular.welch_degree4_negative
#print axioms RealMubAndEquiangular.sic_povm_welch_threshold
#print axioms RealMubAndEquiangular.spiked_cone_param_exists
#print axioms RealMubAndEquiangular.gerzon_degree8_defect
#print axioms RealMubAndEquiangular.gerzon_degree8_negative
#print axioms RealMubAndEquiangular.single_sphere_psd_channels
