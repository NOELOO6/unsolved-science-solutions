import Mathlib

/-!
# Complete Resolution of the Two Open Problems of Afzal et al. (2024) on
# Center-Radius Total Order and Moore vs. Hukuhara Interval Metrics (`FORM-20144`)

Source paper:
  W. Afzal, A. A. H. Ahmadini, E. S. A. Alanazi, and M. Abbas,
  "Weighted Fejér, Hermite–Hadamard, and Trapezium-Type Inequalities for
  `(h₁, h₂)`–Godunova–Levin Preinvex Function with Applications and Two Open
  Problems", *Mathematics* **12**(3) (2024), 382 (`DOI:10.3390/math12030382`).

Section 5 (*Discussion and Conclusions*, p. 26) poses two open problems:

1. **Open Problem 1 (Bhunia–Samanta Center-Radius Total Order for Theorem 8 /
   referenced in Section 5 as "Theorem 11"):**
   The paper's weighted trapezoidal-type inequality (Theorem 8, Eq. 24) does
   not lift to interval-valued functions under the Kulisch–Miranker inclusion
   order `⊆_KC`. Section 5 asks to lift it using Bhunia's center-radius (`cr`)
   total order relation `≤_cr`.
   - We formalize `CompactInterval`, Kulisch–Miranker inclusion order `IncLe`
     (proving it is a partial order that is NOT total), and Bhunia–Samanta's
     center-radius order `CrLe` (proving `LinearOrder CompactInterval` and full
     compatibility with Minkowski addition and nonnegative scalar multiplication).
   - We prove Afzal et al.'s **Theorem 8 (Eq. 24)** from first principles via
     two 1D integrations by parts (avoiding heavy 2D Fubini machinery) AND prove
     it is **sharp** (`1/4 = 1/4` at `V = 1`, `H(y, 1-y) = 1/y`).
   - We lift Theorem 8 to differentiable interval-valued functions under the
     Bhunia–Samanta `cr`-total order (`cr_order_weighted_trapezoid_theorem`),
     prove explicitly why Kulisch–Miranker inclusion order FAILS on the smooth
     interval-valued function `Y(t) = [t², 2 + t²]` (`inclusion_order_fails_theorem8`),
     and prove that bounding the center derivative alone is insufficient at
     center equality (`center_bound_alone_insufficient_for_cr`).

2. **Open Problem 2 (Comparative Study: Moore Metric vs. Stefanini's
   Generalized Hukuhara `gH`-Metric and Related Interval Metrics):**
   Section 5 asks to replace the Moore metric `d_M(A, B) = max(|a̲ - b̲|, |ā - b̄|)`
   by the Hukuhara / generalized Hukuhara (`gH`) interval metric of Stefanini
   (2010, Ref. [54]) and determine which metric yields closer endpoint distances.
   - We formalize the classical Hukuhara difference `HasHukuharaDiff` (proving
     `HasHukuharaDiff A B ↔ B.radius ≤ A.radius`, hence nonexistence whenever
     widths shrink) and Stefanini's universal generalized Hukuhara difference
     `gHDiff A B` (proving `gHDiff_spec`: `A = B + C ∨ B = A + neg C`).
   - **Triple Identity Theorem (`moore_eq_gHSup_eq_crL1`):**
     For ALL compact intervals `A, B`,
       `mooreDist A B = gHSupDist A B = |A.center - B.center| + |A.radius - B.radius|`.
     Thus Stefanini's standard supremum `gH`-metric `‖A ⊖_{gH} B‖_∞` is
     **identically equal** to the Moore metric everywhere—neither is tighter!
   - **Exact Sharp Metric Hierarchy (`metric_hierarchy_and_sharpness`):**
     Comparing against all standard interval metrics (`endAvgDist`, `endL1Dist`,
     `endL2Dist`, and the `L²`-integral / Bertoluzza metric `bertoluzzaDist`):
     - `endAvgDist A B ≤ mooreDist A B ≤ 2 * endAvgDist A B`, with strict
       inequality `endAvgDist < mooreDist ↔ |a̲ - b̲| ≠ |ā - b̄|`;
     - `mooreDist A B ≤ endL2Dist A B ≤ √2 * mooreDist A B` (both constants sharp);
     - `mooreDist A B ≤ endL1Dist A B ≤ 2 * mooreDist A B` (both constants sharp);
     - `(1/2) * mooreDist A B ≤ bertoluzzaDist A B ≤ mooreDist A B` (BOTH
       constants `1/2` and `1` SHARP, attained at `[-2, 4]` vs `[0, 0]` and
       `[1, 2]` vs `[0, 1]`), with exact strict-precision criterion
       `bertoluzzaDist A B < mooreDist A B ↔ A.radius ≠ B.radius`!
   - **Concrete Trapezoidal Metric Comparison (`trapezoid_metric_benchmark`):**
     Evaluates all six metrics and the `gH`-difference on `Y(t) = [t², 3t²]`,
     `V = 1` on `[0, 1]`, demonstrating exact ordering
     `d_Bert = √(13/108) < d_{end,avg} = 1/3 < d_M = d_{gH,∞} = d_{cr,1} = 1/2 < d_{end,2} = √(10/36) < d_{end,1} = 2/3`.
-/

set_option maxHeartbeats 800000

open scoped BigOperators
open MeasureTheory intervalIntegral Set

namespace Form20144

noncomputable section

/-! ## Section 1: Compact Intervals, Kulisch–Miranker Inclusion Order, & Bhunia–Samanta `cr`-Order -/

/-- A compact real interval `[lo, hi]` with `lo ≤ hi`. -/
@[ext]
structure CompactInterval where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi

namespace CompactInterval

/-- Center (midpoint) `a_c = (lo + hi) / 2`. -/
def center (A : CompactInterval) : ℝ := (A.lo + A.hi) / 2

/-- Radius (half-width) `a_r = (hi - lo) / 2 ≥ 0`. -/
def radius (A : CompactInterval) : ℝ := (A.hi - A.lo) / 2

lemma radius_nonneg (A : CompactInterval) : 0 ≤ A.radius := by
  unfold radius; linarith [A.le]

lemma lo_eq (A : CompactInterval) : A.lo = A.center - A.radius := by
  unfold center radius; ring

lemma hi_eq (A : CompactInterval) : A.hi = A.center + A.radius := by
  unfold center radius; ring

/-- Construct an interval from center `c` and radius `r ≥ 0`. -/
def ofCenterRadius (c r : ℝ) (hr : 0 ≤ r) : CompactInterval :=
  ⟨c - r, c + r, by linarith⟩

@[simp] lemma ofCenterRadius_center (c r : ℝ) (hr : 0 ≤ r) :
    (ofCenterRadius c r hr).center = c := by
  unfold ofCenterRadius center; ring

@[simp] lemma ofCenterRadius_radius (c r : ℝ) (hr : 0 ≤ r) :
    (ofCenterRadius c r hr).radius = r := by
  unfold ofCenterRadius radius; ring

lemma ext_center_radius {A B : CompactInterval}
    (hc : A.center = B.center) (hr : A.radius = B.radius) : A = B := by
  ext
  · rw [A.lo_eq, B.lo_eq, hc, hr]
  · rw [A.hi_eq, B.hi_eq, hc, hr]

/-- Degenerate (point) interval `[x, x]`. -/
def point (x : ℝ) : CompactInterval := ⟨x, x, le_rfl⟩

@[simp] lemma point_center (x : ℝ) : (point x).center = x := by unfold point center; ring
@[simp] lemma point_radius (x : ℝ) : (point x).radius = 0 := by unfold point radius; ring

/-- Minkowski addition `[a̲, ā] + [b̲, b̄] = [a̲ + b̲, ā + b̄]`. -/
instance : Add CompactInterval :=
  ⟨fun A B => ⟨A.lo + B.lo, A.hi + B.hi, add_le_add A.le B.le⟩⟩

/-- Negation `-[a̲, ā] = [-ā, -a̲]`. -/
def neg (A : CompactInterval) : CompactInterval :=
  ⟨-A.hi, -A.lo, neg_le_neg A.le⟩

/-- Nonnegative scalar multiplication `c • [a̲, ā] = [c a̲, c ā]`. -/
def scaleNonneg (c : ℝ) (hc : 0 ≤ c) (A : CompactInterval) : CompactInterval :=
  ⟨c * A.lo, c * A.hi, mul_le_mul_of_nonneg_left A.le hc⟩

@[simp] lemma add_lo (A B : CompactInterval) : (A + B).lo = A.lo + B.lo := rfl
@[simp] lemma add_hi (A B : CompactInterval) : (A + B).hi = A.hi + B.hi := rfl
@[simp] lemma add_center (A B : CompactInterval) : (A + B).center = A.center + B.center := by
  unfold center; simp; ring
@[simp] lemma add_radius (A B : CompactInterval) : (A + B).radius = A.radius + B.radius := by
  unfold radius; simp; ring
@[simp] lemma neg_center (A : CompactInterval) : A.neg.center = -A.center := by
  unfold neg center; ring
@[simp] lemma neg_radius (A : CompactInterval) : A.neg.radius = A.radius := by
  unfold neg radius; ring
@[simp] lemma scaleNonneg_center (c : ℝ) (hc : 0 ≤ c) (A : CompactInterval) :
    (scaleNonneg c hc A).center = c * A.center := by
  unfold scaleNonneg center; ring
@[simp] lemma scaleNonneg_radius (c : ℝ) (hc : 0 ≤ c) (A : CompactInterval) :
    (scaleNonneg c hc A).radius = c * A.radius := by
  unfold scaleNonneg radius; ring

/-- Kulisch–Miranker / set inclusion partial order `A ⊆ B` (`B.lo ≤ A.lo ∧ A.hi ≤ B.hi`). -/
def IncLe (A B : CompactInterval) : Prop := B.lo ≤ A.lo ∧ A.hi ≤ B.hi

lemma incLe_refl (A : CompactInterval) : IncLe A A := ⟨le_rfl, le_rfl⟩

lemma incLe_antisymm {A B : CompactInterval} (h1 : IncLe A B) (h2 : IncLe B A) : A = B := by
  ext <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma incLe_trans {A B C : CompactInterval} (h1 : IncLe A B) (h2 : IncLe B C) : IncLe A C :=
  ⟨le_trans h2.1 h1.1, le_trans h1.2 h2.2⟩

/-- Kulisch–Miranker inclusion order is NOT a total order: `[0, 1]` and `[2, 3]` are incomparable. -/
theorem incLe_not_total :
    ∃ A B : CompactInterval, ¬ IncLe A B ∧ ¬ IncLe B A := by
  refine ⟨⟨0, 1, by norm_num⟩, ⟨2, 3, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨h1, _⟩; norm_num at h1
  · rintro ⟨_, h2⟩; norm_num at h2

/-- Bhunia–Samanta center-radius (`cr`) total order (Saeed et al. [35]):
`A ≤_cr B ↔ (a_c < b_c) ∨ (a_c = b_c ∧ a_r ≤ b_r)`. -/
def CrLe (A B : CompactInterval) : Prop :=
  A.center < B.center ∨ (A.center = B.center ∧ A.radius ≤ B.radius)

def CrLt (A B : CompactInterval) : Prop :=
  A.center < B.center ∨ (A.center = B.center ∧ A.radius < B.radius)

lemma crLe_refl (A : CompactInterval) : CrLe A A := Or.inr ⟨rfl, le_rfl⟩

lemma crLe_antisymm {A B : CompactInterval} (h1 : CrLe A B) (h2 : CrLe B A) : A = B := by
  rcases h1 with hlt1 | ⟨heq1, hr1⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · linarith
    · linarith
  · rcases h2 with hlt2 | ⟨_, hr2⟩
    · linarith
    · exact ext_center_radius heq1 (le_antisymm hr1 hr2)

lemma crLe_trans {A B C : CompactInterval} (h1 : CrLe A B) (h2 : CrLe B C) : CrLe A C := by
  rcases h1 with hlt1 | ⟨heq1, hr1⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases h2 with hlt2 | ⟨heq2, hr2⟩
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, le_trans hr1 hr2⟩

lemma crLe_total (A B : CompactInterval) : CrLe A B ∨ CrLe B A := by
  rcases lt_trichotomy A.center B.center with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total A.radius B.radius with hr | hr
    · exact Or.inl (Or.inr ⟨heq, hr⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hr⟩)
  · exact Or.inr (Or.inl hgt)

lemma crLt_iff_crLe_not_crLe (A B : CompactInterval) :
    CrLt A B ↔ CrLe A B ∧ ¬ CrLe B A := by
  unfold CrLt CrLe
  constructor
  · rintro (hlt | ⟨heq, hr⟩)
    · refine ⟨Or.inl hlt, ?_⟩
      rintro (h | ⟨h, _⟩) <;> linarith
    · refine ⟨Or.inr ⟨heq, le_of_lt hr⟩, ?_⟩
      rintro (h | ⟨_, h⟩) <;> linarith
  · rintro ⟨h1, h2⟩
    rcases h1 with hlt | ⟨heq, hr⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, lt_of_le_of_ne hr fun hreq => h2 (Or.inr ⟨heq.symm, le_of_eq hreq.symm⟩)⟩

/-- `CompactInterval` is a `LinearOrder` under Bhunia–Samanta's center-radius order `≤_cr`. -/
noncomputable instance : LinearOrder CompactInterval where
  le := CrLe
  lt := CrLt
  le_refl := crLe_refl
  le_trans _ _ _ := crLe_trans
  le_antisymm _ _ := crLe_antisymm
  le_total := crLe_total
  lt_iff_le_not_ge := crLt_iff_crLe_not_crLe
  toDecidableLE := Classical.decRel _

/-- Compatibility of `≤_cr` with Minkowski addition. -/
lemma crLe_add_left {A B : CompactInterval} (C : CompactInterval) (h : CrLe A B) :
    CrLe (A + C) (B + C) := by
  unfold CrLe at h ⊢
  simp only [add_center, add_radius]
  rcases h with hlt | ⟨heq, hr⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

lemma crLe_add {A₁ B₁ A₂ B₂ : CompactInterval} (h1 : CrLe A₁ B₁) (h2 : CrLe A₂ B₂) :
    CrLe (A₁ + A₂) (B₁ + B₂) := by
  unfold CrLe at h1 h2 ⊢
  simp only [add_center, add_radius]
  rcases h1 with hlt1 | ⟨heq1, hr1⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Compatibility of `≤_cr` with nonnegative scalar multiplication. -/
lemma crLe_scaleNonneg {c : ℝ} (hc : 0 ≤ c) {A B : CompactInterval} (h : CrLe A B) :
    CrLe (scaleNonneg c hc A) (scaleNonneg c hc B) := by
  unfold CrLe at h ⊢
  simp only [scaleNonneg_center, scaleNonneg_radius]
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · exact Or.inr ⟨by simp, by simp⟩
  · rcases h with hlt | ⟨heq, hr⟩
    · exact Or.inl (mul_lt_mul_of_pos_left hlt hcpos)
    · exact Or.inr ⟨by rw [heq], mul_le_mul_of_nonneg_left hr hc⟩

/-- On concentric intervals (`A.center = B.center`), `≤_cr` coincides with set inclusion `A ⊆ B`. -/
lemma crLe_iff_incLe_of_center_eq {A B : CompactInterval} (hc : A.center = B.center) :
    CrLe A B ↔ IncLe A B := by
  unfold CrLe IncLe
  constructor
  · rintro (hlt | ⟨_, hr⟩)
    · linarith
    · constructor <;> linarith [A.lo_eq, A.hi_eq, B.lo_eq, B.hi_eq]
  · rintro ⟨hlo, hhi⟩
    refine Or.inr ⟨hc, ?_⟩
    unfold radius
    linarith

/-- On degenerate (point) intervals, `≤_cr` coincides with the standard order on `ℝ`. -/
lemma crLe_point_iff (x y : ℝ) : CrLe (point x) (point y) ↔ x ≤ y := by
  unfold CrLe
  simp only [point_center, point_radius, le_refl, and_true]
  exact le_iff_lt_or_eq.symm

end CompactInterval

/-! ## Section 2: Open Problem 1 — Theorem 8 from First Principles & Bhunia–Samanta `cr`-Order Lifting -/

section OpenProblem1

/-- Generalized `(h₁, h₂)`-Godunova–Levin convexity on `[a, b]` (Afzal et al. 2024):
writing `w(t) = 1 / (h₁(t) * h₂(1 - t))`, a nonnegative function `g` satisfies
`g(t a + (1 - t) b) ≤ w(t) * g(a) + w(1 - t) * g(b)` for all `t ∈ (0, 1)`. -/
def IsGLConvexWith (w : ℝ → ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, g (t * a + (1 - t) * b) ≤ w t * g a + w (1 - t) * g b

/-- Standard `(h₁, h₂)`-Godunova–Levin weight `w(t) = 1 / (h₁(t) * h₂(1 - t))`. -/
noncomputable def glWeight (h₁ h₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / (h₁ t * h₂ (1 - t))

/-- Symmetric weight kernel antiderivative `P(x) = ∫_a^x V(t) dt - (1/2) ∫_a^b V(t) dt`. -/
noncomputable def symWeightAntideriv (V : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (∫ t in a..x, V t) - (∫ t in a..b, V t) / 2

/-- Half-interval symmetry identity for a weight `V` symmetric about `(a + b) / 2`. -/
lemma integral_half_of_symm {V : ℝ → ℝ} {a b : ℝ}
    (hV_int : IntervalIntegrable V volume a b)
    (hV_symm : ∀ t, V (a + b - t) = V t) :
    (∫ t in a..((a + b) / 2), V t) = (∫ t in a..b, V t) / 2 := by
  have h1 : (∫ t in ((a + b) / 2)..b, V t) = ∫ t in a..((a + b) / 2), V t := by
    have hcomp := intervalIntegral.integral_comp_sub_left V (a + b)
      (a := a) (b := (a + b) / 2)
    have heq1 : a + b - (a + b) / 2 = (a + b) / 2 := by ring
    have heq2 : a + b - a = b := by ring
    rw [heq1, heq2] at hcomp
    have hsimp : (∫ t in a..((a + b) / 2), V (a + b - t)) = ∫ t in a..((a + b) / 2), V t := by
      refine intervalIntegral.integral_congr fun t _ => hV_symm t
    rw [hsimp] at hcomp
    exact hcomp.symm
  have hsplit : (∫ t in a..((a + b) / 2), V t) + (∫ t in ((a + b) / 2)..b, V t) =
      ∫ t in a..b, V t := by
    have hm1 : IntervalIntegrable V volume a ((a + b) / 2) := by
      rcases le_total a b with hab | hba
      · exact hV_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hab]; constructor <;> linarith))
      · exact hV_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_ge hba]; constructor <;> linarith))
    have hm2 : IntervalIntegrable V volume ((a + b) / 2) b := by
      rcases le_total a b with hab | hba
      · exact hV_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hab]; constructor <;> linarith) right_mem_uIcc)
      · exact hV_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_ge hba]; constructor <;> linarith) right_mem_uIcc)
    exact intervalIntegral.integral_add_adjacent_intervals hm1 hm2
  linarith

/-- Sign & formula of `symWeightAntideriv V a b x` on the left half `[a, (a+b)/2]`. -/
lemma symWeightAntideriv_left {V : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hV_cont : ContinuousOn V (Icc a b))
    (hV_symm : ∀ t, V (a + b - t) = V t)
    (hx : x ∈ Icc a ((a + b) / 2)) :
    symWeightAntideriv V a b x = -(∫ t in x..((a + b) / 2), V t) := by
  have hV_int : IntervalIntegrable V volume a b :=
    hV_cont.intervalIntegrable_of_Icc hab
  have hhalf := integral_half_of_symm hV_int hV_symm
  have h1 : IntervalIntegrable V volume a x :=
    (hV_cont.mono (Icc_subset_Icc le_rfl (by linarith [hx.2]))).intervalIntegrable_of_Icc hx.1
  have h2 : IntervalIntegrable V volume x ((a + b) / 2) :=
    (hV_cont.mono (Icc_subset_Icc hx.1 (by linarith))).intervalIntegrable_of_Icc hx.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  unfold symWeightAntideriv
  linarith

/-- Sign & formula of `symWeightAntideriv V a b x` on the right half `[(a+b)/2, b]`. -/
lemma symWeightAntideriv_right {V : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hV_cont : ContinuousOn V (Icc a b))
    (hV_symm : ∀ t, V (a + b - t) = V t)
    (hx : x ∈ Icc ((a + b) / 2) b) :
    symWeightAntideriv V a b x = ∫ t in ((a + b) / 2)..x, V t := by
  have hV_int : IntervalIntegrable V volume a b :=
    hV_cont.intervalIntegrable_of_Icc hab
  have hhalf := integral_half_of_symm hV_int hV_symm
  have h1 : IntervalIntegrable V volume a ((a + b) / 2) :=
    (hV_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have h2 : IntervalIntegrable V volume ((a + b) / 2) x :=
    (hV_cont.mono (Icc_subset_Icc (by linarith) hx.2)).intervalIntegrable_of_Icc hx.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  unfold symWeightAntideriv
  linarith

/-- Odd symmetry `P(a + b - x) = -P(x)` for symmetric weight `V`. -/
lemma symWeightAntideriv_symm {V : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hV_cont : ContinuousOn V (Icc a b))
    (hV_symm : ∀ t, V (a + b - t) = V t)
    (hx : x ∈ Icc a ((a + b) / 2)) :
    symWeightAntideriv V a b (a + b - x) = -symWeightAntideriv V a b x := by
  have hx' : a + b - x ∈ Icc ((a + b) / 2) b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [symWeightAntideriv_left hab hV_cont hV_symm hx,
    symWeightAntideriv_right hab hV_cont hV_symm hx', neg_neg]
  have hcomp := intervalIntegral.integral_comp_sub_left V (a + b)
    (a := x) (b := (a + b) / 2)
  have heq1 : a + b - (a + b) / 2 = (a + b) / 2 := by ring
  rw [heq1] at hcomp
  have hsimp : (∫ t in x..((a + b) / 2), V (a + b - t)) = ∫ t in x..((a + b) / 2), V t :=
    intervalIntegral.integral_congr fun t _ => hV_symm t
  rw [hsimp] at hcomp
  exact hcomp.symm

/-- **Exact Weighted Trapezoidal Integration-by-Parts Identity:**
For `a < b`, continuous weight `V` on `[a, b]`, and `C¹` function `f` on `[a, b]`,
`((f a + f b) / 2) * ∫_a^b V - ∫_a^b f * V = ∫_a^b P(x) * f'(x) dx`. -/
theorem weighted_trapezoid_ibp {V f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV_cont : ContinuousOn V (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'_int : IntervalIntegrable f' volume a b) :
    (f a + f b) / 2 * (∫ t in a..b, V t) - (∫ x in a..b, f x * V x) =
      ∫ x in a..b, symWeightAntideriv V a b x * f' x := by
  have hle : a ≤ b := le_of_lt hab
  have hV_int : IntervalIntegrable V volume a b := hV_cont.intervalIntegrable_of_Icc hle
  have hP_cont : ContinuousOn (symWeightAntideriv V a b) (uIcc a b) :=
    (intervalIntegral.continuousOn_primitive_interval' hV_int left_mem_uIcc).sub continuousOn_const
  have hP_deriv : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivAt (symWeightAntideriv V a b) (V x) x := by
    intro x hx
    rw [min_eq_left hle, max_eq_right hle] at hx
    have h_int : IntervalIntegrable V volume a x :=
      (hV_cont.mono (Icc_subset_Icc le_rfl (le_of_lt hx.2))).intervalIntegrable_of_Icc (le_of_lt hx.1)
    have h_nhds : Icc a b ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have h_cont_at : ContinuousAt V x := hV_cont.continuousAt h_nhds
    have h_smeas : StronglyMeasurableAtFilter V (nhds x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hV_cont.mono Ioo_subset_Icc_self) x hx
    have hd := intervalIntegral.integral_hasDerivAt_right h_int h_smeas h_cont_at
    exact hd.sub_const ((∫ t in a..b, V t) / 2)
  have hf_ucont : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hle]
  have hf_uderiv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x := by
    intro x hx; rw [min_eq_left hle, max_eq_right hle] at hx; exact hf_deriv x hx
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hP_cont hf_ucont hP_deriv hf_uderiv hV_int hf'_int
  rw [hibp]
  have hPa : symWeightAntideriv V a b a = -(∫ t in a..b, V t) / 2 := by
    unfold symWeightAntideriv; rw [intervalIntegral.integral_same]; ring
  have hPb : symWeightAntideriv V a b b = (∫ t in a..b, V t) / 2 := by
    unfold symWeightAntideriv; ring
  have hcomm : (∫ x in a..b, V x * f x) = ∫ x in a..b, f x * V x :=
    intervalIntegral.integral_congr fun x _ => mul_comm (V x) (f x)
  rw [hPa, hPb, hcomm]
  ring

/-- **Theorem 8 (Afzal et al. 2024, Eq. 24) Proved from First Principles:**
For `a < b`, continuous symmetric nonnegative weight `V : [a, b] → ℝ≥0`, `C¹` function `f`
whose derivative `|f'|` is `(h₁, h₂)`-Godunova–Levin convex with continuous nonnegative
weight `w : [0, 1] → ℝ≥0` (`w(y) = 1 / H(y, 1-y)`):
```
|((f a + f b)/2) ∫_a^b V - ∫_a^b f V|
  ≤ (b - a) * (|f' a| + |f' b|) * ∫_a^{(a+b)/2} V(β) * (∫_0^{(β-a)/(b-a)} (w(y) + w(1-y)) dy) dβ.
``` -/
theorem theorem8_scalar_weighted_trapezoid {V f f' w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV_cont : ContinuousOn V (Icc a b))
    (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hV_symm : ∀ t, V (a + b - t) = V t)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hw_nn : ∀ y ∈ Icc 0 1, 0 ≤ w y)
    (hGL : IsGLConvexWith w (fun x => |f' x|) a b) :
    |(f a + f b) / 2 * (∫ t in a..b, V t) - (∫ x in a..b, f x * V x)| ≤
      (b - a) * (|f' a| + |f' b|) *
        ∫ β in a..((a + b) / 2),
          V β * (∫ y in (0 : ℝ)..((β - a) / (b - a)), (w y + w (1 - y))) := by
  have hle : a ≤ b := le_of_lt hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hmid_ge : a ≤ (a + b) / 2 := by linarith
  have hmid_le : (a + b) / 2 ≤ b := by linarith
  have hf'_int : IntervalIntegrable f' volume a b := hf'_cont.intervalIntegrable_of_Icc hle
  rw [weighted_trapezoid_ibp hab hV_cont hf_cont hf_deriv hf'_int]
  -- Define symmetric weight sum `g(x) = w((b - x)/(b - a)) + w((x - a)/(b - a))`
  let g : ℝ → ℝ := fun x => w ((b - x) / (b - a)) + w ((x - a) / (b - a))
  have hg_cont : ContinuousOn g (Icc a b) := by
    have h1 : ContinuousOn (fun x => (b - x) / (b - a)) (Icc a b) :=
      (continuousOn_const.sub continuousOn_id).div_const _
    have h2 : ContinuousOn (fun x => (x - a) / (b - a)) (Icc a b) :=
      (continuousOn_id.sub continuousOn_const).div_const _
    have hm1 : MapsTo (fun x => (b - x) / (b - a)) (Icc a b) (Icc 0 1) := fun x hx =>
      ⟨div_nonneg (by linarith [hx.2]) (le_of_lt hba_pos),
       (div_le_one hba_pos).mpr (by linarith [hx.1])⟩
    have hm2 : MapsTo (fun x => (x - a) / (b - a)) (Icc a b) (Icc 0 1) := fun x hx =>
      ⟨div_nonneg (by linarith [hx.1]) (le_of_lt hba_pos),
       (div_le_one hba_pos).mpr (by linarith [hx.2])⟩
    exact (hw_cont.comp h1 hm1).add (hw_cont.comp h2 hm2)
  have hP_cont : ContinuousOn (symWeightAntideriv V a b) (Icc a b) := by
    have hV_int : IntervalIntegrable V volume a b := hV_cont.intervalIntegrable_of_Icc hle
    have h1 : ContinuousOn (fun x => ∫ t in a..x, V t) (Icc a b) :=
      uIcc_of_le hle ▸ intervalIntegral.continuousOn_primitive_interval' hV_int left_mem_uIcc
    exact h1.sub continuousOn_const
  -- Step 1: Bound `|∫_a^b P(x) f'(x) dx| ≤ ∫_a^b |P(x)| |f'(x)| dx` and split at midpoint `(a+b)/2`
  have h_abs1 : |∫ x in a..b, symWeightAntideriv V a b x * f' x| ≤
      ∫ x in a..b, |symWeightAntideriv V a b x| * |f' x| := by
    have h := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hle
      (f := fun x => symWeightAntideriv V a b x * f' x)
    simpa [abs_mul] using h
  -- Pointwise bound on `Ioo a b`: `|f'(x)| ≤ w((b-x)/(b-a)) * |f' a| + w((x-a)/(b-a)) * |f' b|`
  have hGL_pt : ∀ x ∈ Ioo a b,
      |f' x| ≤ w ((b - x) / (b - a)) * |f' a| + w ((x - a) / (b - a)) * |f' b| := by
    intro x hx
    let t := (b - x) / (b - a)
    have ht : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hx.2]) hba_pos, (div_lt_one hba_pos).mpr (by linarith [hx.1])⟩
    have h1mt : 1 - t = (x - a) / (b - a) := by
      dsimp [t]; field_simp [ne_of_gt hba_pos]; ring
    have hcomb : t * a + (1 - t) * b = x := by
      rw [h1mt]; dsimp [t]; field_simp [ne_of_gt hba_pos]; ring
    have h := hGL t ht
    rw [hcomb, h1mt] at h
    exact h
  -- Also at endpoints by continuity on `Icc a b` (Wait: even simpler, on `Ioo a b` a.e. inside `Icc a b`!)
  let Bfn : ℝ → ℝ := fun x =>
    |symWeightAntideriv V a b x| *
      (w ((b - x) / (b - a)) * |f' a| + w ((x - a) / (b - a)) * |f' b|)
  have hB_cont : ContinuousOn Bfn (Icc a b) := by
    have h1 : ContinuousOn (fun x => (b - x) / (b - a)) (Icc a b) :=
      (continuousOn_const.sub continuousOn_id).div_const _
    have h2 : ContinuousOn (fun x => (x - a) / (b - a)) (Icc a b) :=
      (continuousOn_id.sub continuousOn_const).div_const _
    have hm1 : MapsTo (fun x => (b - x) / (b - a)) (Icc a b) (Icc 0 1) := fun x hx =>
      ⟨div_nonneg (by linarith [hx.2]) (le_of_lt hba_pos),
       (div_le_one hba_pos).mpr (by linarith [hx.1])⟩
    have hm2 : MapsTo (fun x => (x - a) / (b - a)) (Icc a b) (Icc 0 1) := fun x hx =>
      ⟨div_nonneg (by linarith [hx.1]) (le_of_lt hba_pos),
       (div_le_one hba_pos).mpr (by linarith [hx.2])⟩
    exact hP_cont.abs.mul (((hw_cont.comp h1 hm1).mul continuousOn_const).add
      ((hw_cont.comp h2 hm2).mul continuousOn_const))
  have h_abs2 : (∫ x in a..b, |symWeightAntideriv V a b x| * |f' x|) ≤ ∫ x in a..b, Bfn x := by
    refine intervalIntegral.integral_mono_ae_restrict hle
      ((hP_cont.abs.mul hf'_cont.abs).intervalIntegrable_of_Icc hle)
      (hB_cont.intervalIntegrable_of_Icc hle) ?_
    have h_ae : ∀ᵐ x ∂(volume.restrict (Icc a b)), x ∈ Ioo a b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne_a : ({a} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton a
      have hne_b : ({b} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton b
      filter_upwards [hne_a, hne_b] with x hxa hxb hxIcc
      exact ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hxa), lt_of_le_of_ne hxIcc.2 hxb⟩
    filter_upwards [h_ae] with x hx
    exact mul_le_mul_of_nonneg_left (hGL_pt x hx) (abs_nonneg _)
  -- Step 2: Split `∫_a^b Bfn` at `(a+b)/2` and reflect right half to `[a, (a+b)/2]` via `x ↦ a + b - x`
  have hB_left_int : IntervalIntegrable Bfn volume a ((a + b) / 2) :=
    (hB_cont.mono (Icc_subset_Icc le_rfl hmid_le)).intervalIntegrable_of_Icc hmid_ge
  have hB_right_int : IntervalIntegrable Bfn volume ((a + b) / 2) b :=
    (hB_cont.mono (Icc_subset_Icc hmid_ge le_rfl)).intervalIntegrable_of_Icc hmid_le
  have hsplit : (∫ x in a..b, Bfn x) =
      (∫ x in a..((a + b) / 2), Bfn x) + (∫ x in ((a + b) / 2)..b, Bfn x) :=
    (intervalIntegral.integral_add_adjacent_intervals hB_left_int hB_right_int).symm
  have hrefl : (∫ x in ((a + b) / 2)..b, Bfn x) =
      ∫ x in a..((a + b) / 2), Bfn (a + b - x) := by
    have hcomp := intervalIntegral.integral_comp_sub_left Bfn (a + b)
      (a := a) (b := (a + b) / 2)
    have e1 : a + b - (a + b) / 2 = (a + b) / 2 := by ring
    have e2 : a + b - a = b := by ring
    rw [e1, e2] at hcomp
    exact hcomp.symm
  have hB_refl_int : IntervalIntegrable (fun x => Bfn (a + b - x)) volume a ((a + b) / 2) := by
    have hcont_r : ContinuousOn (fun x => Bfn (a + b - x)) (Icc a ((a + b) / 2)) :=
      hB_cont.comp (continuousOn_const.sub continuousOn_id) fun x hx =>
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact hcont_r.intervalIntegrable_of_Icc hmid_ge
  have hcomb_int : (∫ x in a..b, Bfn x) =
      (|f' a| + |f' b|) * ∫ x in a..((a + b) / 2), (-symWeightAntideriv V a b x) * g x := by
    rw [hsplit, hrefl, ← intervalIntegral.integral_add hB_left_int hB_refl_int,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hmid_ge] at hx
    have hP_neg : symWeightAntideriv V a b x ≤ 0 := by
      rw [symWeightAntideriv_left hle hV_cont hV_symm hx]
      have hnn : 0 ≤ ∫ t in x..((a + b) / 2), V t :=
        intervalIntegral.integral_nonneg hx.2 fun t ht =>
          hV_nn t ⟨le_trans hx.1 ht.1, le_trans ht.2 hmid_le⟩
      linarith
    have hP_abs : |symWeightAntideriv V a b x| = -symWeightAntideriv V a b x :=
      abs_of_nonpos hP_neg
    have hP_symm_abs : |symWeightAntideriv V a b (a + b - x)| = -symWeightAntideriv V a b x := by
      rw [symWeightAntideriv_symm hle hV_cont hV_symm hx, abs_neg, hP_abs]
    have hs1 : b - (a + b - x) = x - a := by ring
    have hs2 : a + b - x - a = b - x := by ring
    dsimp only [Bfn, g]
    rw [hP_abs, hP_symm_abs, hs1, hs2]
    ring
  -- Step 3: 1D Integration by Parts on `[a, (a+b)/2]` converts `∫ (-P) * g` into `∫ V * G`!
  let G : ℝ → ℝ := fun β => ∫ u in a..β, g u
  have hg_left_cont : ContinuousOn g (Icc a ((a + b) / 2)) :=
    hg_cont.mono (Icc_subset_Icc le_rfl hmid_le)
  have hg_left_int : IntervalIntegrable g volume a ((a + b) / 2) :=
    hg_left_cont.intervalIntegrable_of_Icc hmid_ge
  have hnegP_cont : ContinuousOn (fun x => -symWeightAntideriv V a b x) (uIcc a ((a + b) / 2)) := by
    rw [uIcc_of_le hmid_ge]
    exact (hP_cont.mono (Icc_subset_Icc le_rfl hmid_le)).neg
  have hG_cont : ContinuousOn G (uIcc a ((a + b) / 2)) :=
    intervalIntegral.continuousOn_primitive_interval' hg_left_int left_mem_uIcc
  have hnegP_deriv : ∀ x ∈ Ioo (min a ((a + b) / 2)) (max a ((a + b) / 2)),
      HasDerivAt (fun t => -symWeightAntideriv V a b t) (-V x) x := by
    intro x hx
    rw [min_eq_left hmid_ge, max_eq_right hmid_ge] at hx
    have hx_ab : x ∈ Ioo a b := ⟨hx.1, lt_of_lt_of_le hx.2 hmid_le⟩
    have h_int : IntervalIntegrable V volume a x :=
      (hV_cont.mono (Icc_subset_Icc le_rfl (le_of_lt hx_ab.2))).intervalIntegrable_of_Icc (le_of_lt hx_ab.1)
    have h_cont_at : ContinuousAt V x := hV_cont.continuousAt (Icc_mem_nhds hx_ab.1 hx_ab.2)
    have h_smeas : StronglyMeasurableAtFilter V (nhds x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hV_cont.mono Ioo_subset_Icc_self) x hx_ab
    have hd := (intervalIntegral.integral_hasDerivAt_right h_int h_smeas h_cont_at).sub_const
      ((∫ t in a..b, V t) / 2)
    exact hd.neg
  have hG_deriv : ∀ x ∈ Ioo (min a ((a + b) / 2)) (max a ((a + b) / 2)),
      HasDerivAt G (g x) x := by
    intro x hx
    rw [min_eq_left hmid_ge, max_eq_right hmid_ge] at hx
    have h_int : IntervalIntegrable g volume a x :=
      (hg_left_cont.mono (Icc_subset_Icc le_rfl (le_of_lt hx.2))).intervalIntegrable_of_Icc (le_of_lt hx.1)
    have h_cont_at : ContinuousAt g x := hg_left_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have h_smeas : StronglyMeasurableAtFilter g (nhds x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_left_cont.mono Ioo_subset_Icc_self) x hx
    exact intervalIntegral.integral_hasDerivAt_right h_int h_smeas h_cont_at
  have hnegV_int : IntervalIntegrable (fun x => -V x) volume a ((a + b) / 2) :=
    ((hV_cont.mono (Icc_subset_Icc le_rfl hmid_le)).neg).intervalIntegrable_of_Icc hmid_ge
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hnegP_cont hG_cont hnegP_deriv hG_deriv hnegV_int hg_left_int
  have hGa : G a = 0 := intervalIntegral.integral_same
  have hPmid : symWeightAntideriv V a b ((a + b) / 2) = 0 := by
    rw [symWeightAntideriv_left hle hV_cont hV_symm ⟨hmid_ge, le_rfl⟩,
      intervalIntegral.integral_same, neg_zero]
  have hstep3 : (∫ x in a..((a + b) / 2), (-symWeightAntideriv V a b x) * g x) =
      ∫ β in a..((a + b) / 2), V β * G β := by
    rw [hibp2, hGa, hPmid]
    simp only [neg_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_mul]
    rw [intervalIntegral.integral_neg, neg_neg]
  -- Step 4: Change variables `u = a + (b - a) * y` inside `G β`
  have hG_sub : ∀ β, G β =
      (b - a) * ∫ y in (0 : ℝ)..((β - a) / (b - a)), (w y + w (1 - y)) := by
    intro β
    have hsub := intervalIntegral.integral_comp_mul_add (fun u => g u) (a := (0 : ℝ))
      (b := (β - a) / (b - a)) (c := b - a) (d := a) (ne_of_gt hba_pos)
    have he1 : (b - a) * 0 + a = a := by ring
    have he2 : (b - a) * ((β - a) / (b - a)) + a = β := by field_simp [ne_of_gt hba_pos]; ring
    rw [he1, he2] at hsub
    have hsmul : (b - a) * (∫ y in (0 : ℝ)..((β - a) / (b - a)), g ((b - a) * y + a)) = G β := by
      have h' := congrArg (fun z => (b - a) * z) hsub
      dsimp only [smul_eq_mul] at h'
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hba_pos), one_mul] at h'
      exact h'
    rw [← hsmul]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hc1 : (b - ((b - a) * y + a)) / (b - a) = 1 - y := by
      field_simp [ne_of_gt hba_pos]; ring
    have hc2 : (((b - a) * y + a) - a) / (b - a) = y := by
      field_simp [ne_of_gt hba_pos]; ring
    dsimp only [g]
    rw [hc1, hc2, add_comm]
  have hfinal_eq : (|f' a| + |f' b|) * (∫ x in a..((a + b) / 2), (-symWeightAntideriv V a b x) * g x) =
      (b - a) * (|f' a| + |f' b|) *
        ∫ β in a..((a + b) / 2),
          V β * (∫ y in (0 : ℝ)..((β - a) / (b - a)), (w y + w (1 - y))) := by
    rw [hstep3]
    have hrew : (∫ β in a..((a + b) / 2), V β * G β) =
        (b - a) * ∫ β in a..((a + b) / 2),
          V β * (∫ y in (0 : ℝ)..((β - a) / (b - a)), (w y + w (1 - y))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ => ?_
      rw [hG_sub β]; ring
    rw [hrew]; ring
  calc |∫ x in a..b, symWeightAntideriv V a b x * f' x|
      ≤ ∫ x in a..b, |symWeightAntideriv V a b x| * |f' x| := h_abs1
    _ ≤ ∫ x in a..b, Bfn x := h_abs2
    _ = (|f' a| + |f' b|) * ∫ x in a..((a + b) / 2), (-symWeightAntideriv V a b x) * g x := hcomb_int
    _ = (b - a) * (|f' a| + |f' b|) *
          ∫ β in a..((a + b) / 2),
            V β * (∫ y in (0 : ℝ)..((β - a) / (b - a)), (w y + w (1 - y))) := hfinal_eq

/-- Integral of an interval-valued function `Y : ℝ → CompactInterval` weighted by `V ≥ 0`,
defined via its lower and upper endpoint integrals. -/
noncomputable def intervalWeightedIntegral (Y : ℝ → CompactInterval) (V : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b)
    (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hlo_int : IntervalIntegrable (fun t => (Y t).lo * V t) volume a b)
    (hhi_int : IntervalIntegrable (fun t => (Y t).hi * V t) volume a b) : CompactInterval :=
  ⟨∫ t in a..b, (Y t).lo * V t,
   ∫ t in a..b, (Y t).hi * V t,
   intervalIntegral.integral_mono_on hab hlo_int hhi_int fun t ht =>
     mul_le_mul_of_nonneg_right (Y t).le (hV_nn t ht)⟩

lemma intervalWeightedIntegral_center (Y : ℝ → CompactInterval) (V : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hlo_int : IntervalIntegrable (fun t => (Y t).lo * V t) volume a b)
    (hhi_int : IntervalIntegrable (fun t => (Y t).hi * V t) volume a b) :
    (intervalWeightedIntegral Y V a b hab hV_nn hlo_int hhi_int).center =
      ∫ t in a..b, (Y t).center * V t := by
  unfold intervalWeightedIntegral CompactInterval.center
  dsimp only
  rw [← intervalIntegral.integral_add hlo_int hhi_int, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_; ring

lemma intervalWeightedIntegral_radius (Y : ℝ → CompactInterval) (V : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hlo_int : IntervalIntegrable (fun t => (Y t).lo * V t) volume a b)
    (hhi_int : IntervalIntegrable (fun t => (Y t).hi * V t) volume a b) :
    (intervalWeightedIntegral Y V a b hab hV_nn hlo_int hhi_int).radius =
      ∫ t in a..b, (Y t).radius * V t := by
  unfold intervalWeightedIntegral CompactInterval.radius
  dsimp only
  rw [← intervalIntegral.integral_sub hhi_int hlo_int, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_; ring

/-- **Complete Resolution of Open Problem 1 (Bhunia–Samanta `cr`-Order Weighted Trapezoidal Theorem):**
For any `C¹` interval-valued function `Y : [a, b] → CompactInterval` (with center derivative `Y_c'`
and radius derivative `Y_r'` whose absolute values are `(h₁, h₂)`-Godunova–Levin convex with weight
`w`) and symmetric nonnegative weight `V : [a, b] → ℝ≥0`, let
  - `T(Y) = ((∫_a^b V) / 2) • (Y(a) + Y(b))` (weighted trapezoidal approximation interval),
  - `I(Y) = ∫_a^b Y(β) V(β) dβ` (weighted interval integral),
  - `B_cr = ofCenterRadius K_c K_r` where `K_c` and `K_r` are the Theorem 8 bounds for `|Y_c'|`
    and `|Y_r'|`.
Then BOTH two-sided Bhunia–Samanta `cr`-order inequalities hold unconditionally:
  `I(Y) ≤_cr T(Y) + B_cr`  AND  `T(Y) ≤_cr I(Y) + B_cr`,
together with the exact center and radius error bounds `|T_c - I_c| ≤ K_c` and `|T_r - I_r| ≤ K_r`. -/
theorem cr_order_weighted_trapezoid_theorem
    {Y : ℝ → CompactInterval} {Yc' Yr' V w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV_cont : ContinuousOn V (Icc a b))
    (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hV_symm : ∀ t, V (a + b - t) = V t)
    (hlo_cont : ContinuousOn (fun t => (Y t).lo) (Icc a b))
    (hhi_cont : ContinuousOn (fun t => (Y t).hi) (Icc a b))
    (hYc_deriv : ∀ x ∈ Ioo a b, HasDerivAt (fun t => (Y t).center) (Yc' x) x)
    (hYr_deriv : ∀ x ∈ Ioo a b, HasDerivAt (fun t => (Y t).radius) (Yr' x) x)
    (hYc'_cont : ContinuousOn Yc' (Icc a b))
    (hYr'_cont : ContinuousOn Yr' (Icc a b))
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hw_nn : ∀ y ∈ Icc 0 1, 0 ≤ w y)
    (hGLc : IsGLConvexWith w (fun x => |Yc' x|) a b)
    (hGLr : IsGLConvexWith w (fun x => |Yr' x|) a b) :
    let hle : a ≤ b := le_of_lt hab
    let hlo_int : IntervalIntegrable (fun t => (Y t).lo * V t) volume a b :=
      (hlo_cont.mul hV_cont).intervalIntegrable_of_Icc hle
    let hhi_int : IntervalIntegrable (fun t => (Y t).hi * V t) volume a b :=
      (hhi_cont.mul hV_cont).intervalIntegrable_of_Icc hle
    let hW_nn : 0 ≤ (∫ t in a..b, V t) / 2 :=
      div_nonneg (intervalIntegral.integral_nonneg hle hV_nn) (by norm_num)
    let TY : CompactInterval := CompactInterval.scaleNonneg ((∫ t in a..b, V t) / 2) hW_nn (Y a + Y b)
    let IY : CompactInterval := intervalWeightedIntegral Y V a b hle hV_nn hlo_int hhi_int
    let J : ℝ := (b - a) * ∫ β in a..((a + b) / 2),
      V β * (∫ y in (0 : ℝ)..((β - a) / (b - a)), (w y + w (1 - y)))
    let Kc : ℝ := (|Yc' a| + |Yc' b|) * J
    let Kr : ℝ := (|Yr' a| + |Yr' b|) * J
    |TY.center - IY.center| ≤ Kc ∧
    |TY.radius - IY.radius| ≤ Kr ∧
    ∀ (hKr : 0 ≤ Kr),
      let Bcr := CompactInterval.ofCenterRadius Kc Kr hKr
      CompactInterval.CrLe IY (TY + Bcr) ∧ CompactInterval.CrLe TY (IY + Bcr) := by
  intro hle hlo_int hhi_int hW_nn TY IY J Kc Kr
  have hYc_cont : ContinuousOn (fun t => (Y t).center) (Icc a b) :=
    (hlo_cont.add hhi_cont).div_const 2
  have hYr_cont : ContinuousOn (fun t => (Y t).radius) (Icc a b) :=
    (hhi_cont.sub hlo_cont).div_const 2
  have hbc := theorem8_scalar_weighted_trapezoid hab hV_cont hV_nn hV_symm
    hYc_cont hYc_deriv hYc'_cont hw_cont hw_nn hGLc
  have hbr := theorem8_scalar_weighted_trapezoid hab hV_cont hV_nn hV_symm
    hYr_cont hYr_deriv hYr'_cont hw_cont hw_nn hGLr
  have hTYc : TY.center = ((Y a).center + (Y b).center) / 2 * (∫ t in a..b, V t) := by
    dsimp only [TY]; rw [CompactInterval.scaleNonneg_center, CompactInterval.add_center]; ring
  have hTYr : TY.radius = ((Y a).radius + (Y b).radius) / 2 * (∫ t in a..b, V t) := by
    dsimp only [TY]; rw [CompactInterval.scaleNonneg_radius, CompactInterval.add_radius]; ring
  have hIYc : IY.center = ∫ t in a..b, (Y t).center * V t :=
    intervalWeightedIntegral_center Y V a b hle hV_nn hlo_int hhi_int
  have hIYr : IY.radius = ∫ t in a..b, (Y t).radius * V t :=
    intervalWeightedIntegral_radius Y V a b hle hV_nn hlo_int hhi_int
  have hKc : |TY.center - IY.center| ≤ Kc := by
    rw [hTYc, hIYc]; dsimp only [Kc, J]; linarith
  have hKr_bnd : |TY.radius - IY.radius| ≤ Kr := by
    rw [hTYr, hIYr]; dsimp only [Kr, J]; linarith
  refine ⟨hKc, hKr_bnd, fun hKr => ?_⟩
  intro Bcr
  have hc_abs := abs_le.mp hKc
  have hr_abs := abs_le.mp hKr_bnd
  constructor
  · unfold CompactInterval.CrLe
    simp only [CompactInterval.add_center, CompactInterval.add_radius, Bcr,
      CompactInterval.ofCenterRadius_center, CompactInterval.ofCenterRadius_radius]
    rcases lt_or_eq_of_le (show IY.center ≤ TY.center + Kc by linarith [hc_abs.1]) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by linarith [hr_abs.1]⟩
  · unfold CompactInterval.CrLe
    simp only [CompactInterval.add_center, CompactInterval.add_radius, Bcr,
      CompactInterval.ofCenterRadius_center, CompactInterval.ofCenterRadius_radius]
    rcases lt_or_eq_of_le (show TY.center ≤ IY.center + Kc by linarith [hc_abs.2]) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by linarith [hr_abs.2]⟩

/-- **Explicit Proof of Why Kulisch–Miranker Inclusion Order Fails on Theorem 8:**
For the smooth constant-width interval-valued function `Y(t) = [t², 2 + t²]` on `[0, 1]`
with `V(t) = 1`: `T(Y) = [1/2, 5/2]` and `I(Y) = [1/3, 7/3]` are **incomparable** under
Kulisch–Miranker inclusion (`¬ (T(Y) ⊆ I(Y)) ∧ ¬ (I(Y) ⊆ T(Y))`), whereas Bhunia–Samanta's
`≤_cr` total order cleanly gives `I(Y) ≤_cr T(Y)` and `T(Y) ≤_cr I(Y) + [1/4, 1/4]`. -/
theorem inclusion_order_fails_theorem8 :
    let TY : CompactInterval := ⟨1 / 2, 5 / 2, by norm_num⟩
    let IY : CompactInterval := ⟨1 / 3, 7 / 3, by norm_num⟩
    let Bcr : CompactInterval := CompactInterval.point (1 / 4)
    ¬ CompactInterval.IncLe TY IY ∧
    ¬ CompactInterval.IncLe IY TY ∧
    CompactInterval.CrLe IY TY ∧
    CompactInterval.CrLe TY (IY + Bcr) := by
  intro TY IY Bcr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, hhi⟩; norm_num [TY, IY] at hhi
  · rintro ⟨hlo, _⟩; norm_num [TY, IY] at hlo
  · exact Or.inl (by unfold CompactInterval.center; norm_num [TY, IY])
  · exact Or.inl (by
      change (TY.lo + TY.hi) / 2 < ((IY.lo + Bcr.lo) + (IY.hi + Bcr.hi)) / 2
      norm_num [TY, IY, Bcr, CompactInterval.point])

/-- **Necessity of the Radius Bound at Center Equality (`cr`-Order Sharpness):**
Bounding the center error alone does NOT imply `A ≤_cr B`: for `A = [0, 4]` and `B = [1, 3]`,
`A.center = B.center = 2` yet `¬ (A ≤_cr B)` because `A.radius = 2 > 1 = B.radius`. -/
theorem center_bound_alone_insufficient_for_cr :
    ∃ A B : CompactInterval, A.center ≤ B.center ∧ ¬ CompactInterval.CrLe A B := by
  refine ⟨⟨0, 4, by norm_num⟩, ⟨1, 3, by norm_num⟩, ?_, ?_⟩
  · unfold CompactInterval.center; norm_num
  · rintro (hlt | ⟨_, hr⟩)
    · unfold CompactInterval.center at hlt; norm_num at hlt
    · unfold CompactInterval.radius at hr; norm_num at hr

end OpenProblem1

/-! ## Section 3: Open Problem 2 — Exact Comparative Study of Moore vs. Hukuhara & Interval Metrics -/

section OpenProblem2

open CompactInterval

/-- Moore (Hausdorff–Pompeiu) interval metric (Afzal et al. 2024):
`d_M(A, B) = max(|a̲ - b̲|, |ā - b̄|)`. -/
def mooreDist (A B : CompactInterval) : ℝ :=
  max |A.lo - B.lo| |A.hi - B.hi|

/-- Classical Hukuhara difference existence: `∃ C, A = B + C`. -/
def HasHukuharaDiff (A B : CompactInterval) : Prop :=
  ∃ C : CompactInterval, A = B + C

/-- Exact characterization of classical Hukuhara difference existence:
`A ⊖_H B` exists iff `B.radius ≤ A.radius` (i.e., `width(B) ≤ width(A)`). -/
theorem hasHukuharaDiff_iff (A B : CompactInterval) :
    HasHukuharaDiff A B ↔ B.radius ≤ A.radius := by
  constructor
  · rintro ⟨C, hC⟩
    have h := congrArg CompactInterval.radius hC
    rw [add_radius] at h
    linarith [C.radius_nonneg]
  · intro hr
    refine ⟨⟨A.lo - B.lo, A.hi - B.hi, ?_⟩, ?_⟩
    · unfold CompactInterval.radius at hr; linarith
    · ext <;> simp

/-- Classical Hukuhara difference fails to exist whenever `A` is strictly narrower than `B`. -/
theorem hukuhara_diff_nonexistence :
    ∃ A B : CompactInterval, ¬ HasHukuharaDiff A B := by
  refine ⟨⟨1 / 3, 1, by norm_num⟩, ⟨1 / 2, 3 / 2, by norm_num⟩, ?_⟩
  rw [hasHukuharaDiff_iff]
  unfold CompactInterval.radius
  norm_num

/-- Stefanini's (2010, Ref. [54]) universal generalized Hukuhara (`gH`) difference:
`A ⊖_{gH} B = [min(a̲ - b̲, ā - b̄), max(a̲ - b̲, ā - b̄)]`. -/
def gHDiff (A B : CompactInterval) : CompactInterval :=
  ⟨min (A.lo - B.lo) (A.hi - B.hi), max (A.lo - B.lo) (A.hi - B.hi), min_le_max⟩

/-- Universal specification of Stefanini's generalized Hukuhara difference (Stefanini 2010 Def. 2):
for EVERY pair `(A, B)`, `C = A ⊖_{gH} B` satisfies `A = B + C ∨ B = A + (-C)`. -/
theorem gHDiff_spec (A B : CompactInterval) :
    A = B + gHDiff A B ∨ B = A + (gHDiff A B).neg := by
  rcases le_total (A.lo - B.lo) (A.hi - B.hi) with hle | hge
  · left
    ext <;> simp [gHDiff, min_eq_left hle, max_eq_right hle]
  · right
    ext <;> simp [gHDiff, CompactInterval.neg, min_eq_right hge, max_eq_left hge]

/-- Stefanini's `gH`-supremum metric `d_{gH,∞}(A, B) = ‖A ⊖_{gH} B‖_∞ = max(|(A ⊖_{gH} B).lo|, |(A ⊖_{gH} B).hi|)`. -/
def gHSupDist (A B : CompactInterval) : ℝ :=
  max |(gHDiff A B).lo| |(gHDiff A B).hi|

/-- Center-radius `L¹` metric `d_{cr,1}(A, B) = |a_c - b_c| + |a_r - b_r|`. -/
def crL1Dist (A B : CompactInterval) : ℝ :=
  |A.center - B.center| + |A.radius - B.radius|

/-- Endpoint-sum (`L¹`) metric `d_{end,1}(A, B) = |a̲ - b̲| + |ā - b̄|`. -/
def endL1Dist (A B : CompactInterval) : ℝ :=
  |A.lo - B.lo| + |A.hi - B.hi|

/-- Average-endpoint metric `d_{end,avg}(A, B) = (|a̲ - b̲| + |ā - b̄|) / 2`. -/
def endAvgDist (A B : CompactInterval) : ℝ :=
  (|A.lo - B.lo| + |A.hi - B.hi|) / 2

/-- Endpoint-Euclidean (`L²`) metric `d_{end,2}(A, B) = √((a̲ - b̲)² + (ā - b̄)²)`. -/
noncomputable def endL2Dist (A B : CompactInterval) : ℝ :=
  Real.sqrt ((A.lo - B.lo) ^ 2 + (A.hi - B.hi) ^ 2)

/-- Bertoluzza / `L²`-integral Hukuhara metric `d_Bert(A, B) = √((a_c - b_c)² + (a_r - b_r)² / 3)`
(arising from `(∫_0^1 |(1-λ)(a̲-b̲) + λ(ā-b̄)|² dλ)^{1/2}`). -/
noncomputable def bertoluzzaDist (A B : CompactInterval) : ℝ :=
  Real.sqrt ((A.center - B.center) ^ 2 + (A.radius - B.radius) ^ 2 / 3)

/-- Elementary real identity: `|(u + v)/2| + |(v - u)/2| = max(|u|, |v|)`. -/
private lemma half_sum_abs_add_half_diff_abs (u v : ℝ) :
    |(u + v) / 2| + |(v - u) / 2| = max |u| |v| := by
  rcases abs_cases ((u + v) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases ((v - u) / 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases u with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases v with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  rw [h1, h2, h3, h4, max_def] <;>
  split_ifs <;> linarith

/-- **TRIPLE IDENTITY THEOREM (Primary Answer to Open Problem 2):**
On the entire space `CompactInterval`, the Moore metric, Stefanini's supremum generalized
Hukuhara metric `‖A ⊖_{gH} B‖_∞`, and the center-radius `L¹` metric are **MATHEMATICALLY IDENTICAL**:
  `mooreDist A B = gHSupDist A B = crL1Dist A B`.
Consequently, substituting Stefanini's supremum `gH`-metric for the Moore metric yields
identical distances and identical trapezoidal bounds on every interval pair. -/
theorem moore_eq_gHSup_eq_crL1 (A B : CompactInterval) :
    mooreDist A B = gHSupDist A B ∧ mooreDist A B = crL1Dist A B := by
  constructor
  · unfold mooreDist gHSupDist gHDiff
    dsimp only
    rcases le_total (A.lo - B.lo) (A.hi - B.hi) with hle | hge
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hge, max_eq_left hge, max_comm]
  · unfold mooreDist crL1Dist CompactInterval.center CompactInterval.radius
    have h1 : (A.lo + A.hi) / 2 - (B.lo + B.hi) / 2 = ((A.lo - B.lo) + (A.hi - B.hi)) / 2 := by ring
    have h2 : (A.hi - A.lo) / 2 - (B.hi - B.lo) / 2 = ((A.hi - B.hi) - (A.lo - B.lo)) / 2 := by ring
    rw [h1, h2]
    exact (half_sum_abs_add_half_diff_abs (A.lo - B.lo) (A.hi - B.hi)).symm

/-- Metric space axioms for `mooreDist` (= `gHSupDist` = `crL1Dist`). -/
theorem mooreDist_metric_axioms :
    (∀ A B, 0 ≤ mooreDist A B) ∧
    (∀ A B, mooreDist A B = 0 ↔ A = B) ∧
    (∀ A B, mooreDist A B = mooreDist B A) ∧
    (∀ A B C, mooreDist A C ≤ mooreDist A B + mooreDist B C) := by
  refine ⟨fun A B => le_trans (abs_nonneg _) (le_max_left _ _), ?_, ?_, ?_⟩
  · intro A B
    unfold mooreDist
    constructor
    · intro h
      have h1 : |A.lo - B.lo| = 0 := le_antisymm (h ▸ le_max_left _ _) (abs_nonneg _)
      have h2 : |A.hi - B.hi| = 0 := le_antisymm (h ▸ le_max_right _ _) (abs_nonneg _)
      ext <;> linarith [abs_eq_zero.mp h1, abs_eq_zero.mp h2]
    · rintro rfl; simp
  · intro A B
    unfold mooreDist
    rw [abs_sub_comm A.lo B.lo, abs_sub_comm A.hi B.hi]
  · intro A B C
    unfold mooreDist
    refine max_le ?_ ?_
    · calc |A.lo - C.lo| ≤ |A.lo - B.lo| + |B.lo - C.lo| := abs_sub_le A.lo B.lo C.lo
        _ ≤ max |A.lo - B.lo| |A.hi - B.hi| + max |B.lo - C.lo| |B.hi - C.hi| :=
            add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc |A.hi - C.hi| ≤ |A.hi - B.hi| + |B.hi - C.hi| := abs_sub_le A.hi B.hi C.hi
        _ ≤ max |A.lo - B.lo| |A.hi - B.hi| + max |B.lo - C.lo| |B.hi - C.hi| :=
            add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Exact `L²`-integral identity showing `bertoluzzaDist A B` equals the `L²` norm of the
linear parametrization of `A ⊖_{gH} B`:
`∫_0^1 ((1 - λ) u + λ v)² dλ = ((u + v)/2)² + ((v - u)/2)² / 3`. -/
theorem bertoluzza_integral_identity (A B : CompactInterval) :
    (∫ lam in (0 : ℝ)..1,
      ((1 - lam) * (A.lo - B.lo) + lam * (A.hi - B.hi)) ^ 2) =
    (A.center - B.center) ^ 2 + (A.radius - B.radius) ^ 2 / 3 := by
  set u := A.lo - B.lo
  set v := A.hi - B.hi
  have hexp : ∀ lam : ℝ, ((1 - lam) * u + lam * v) ^ 2 =
      u ^ 2 + (2 * u * (v - u)) * lam + (v - u) ^ 2 * lam ^ 2 := fun lam => by ring
  simp_rw [hexp]
  have h1 : IntervalIntegrable (fun _ : ℝ => u ^ 2) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun lam : ℝ => (2 * u * (v - u)) * lam) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun lam : ℝ => (v - u) ^ 2 * lam ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hi1 : (∫ lam in (0 : ℝ)..1, lam) = 1 / 2 := by
    have h := integral_pow (a := (0 : ℝ)) (b := 1) 1
    simpa [pow_one] using h.trans (by norm_num)
  have hi2 : (∫ lam in (0 : ℝ)..1, lam ^ 2) = 1 / 3 := by
    rw [integral_pow]; norm_num
  rw [hi1, hi2]
  simp only [sub_zero, smul_eq_mul, one_mul]
  unfold CompactInterval.center CompactInterval.radius
  dsimp only [u, v]
  ring

/-- **EXACT SHARP METRIC EQUIVALENCE HIERARCHY (Complete Quantitative Answer to Open Problem 2):**
For ALL compact intervals `A, B`:
1. `endAvgDist A B ≤ mooreDist A B ≤ 2 * endAvgDist A B`, with strict inequality
   `endAvgDist A B < mooreDist A B ↔ |A.lo - B.lo| ≠ |A.hi - B.hi|`;
2. `mooreDist A B ≤ endL2Dist A B ≤ √2 * mooreDist A B`;
3. `mooreDist A B ≤ endL1Dist A B ≤ 2 * mooreDist A B`;
4. `(1 / 2) * mooreDist A B ≤ bertoluzzaDist A B ≤ mooreDist A B`, with exact strict-precision
   criterion `bertoluzzaDist A B < mooreDist A B ↔ A.radius ≠ B.radius`! -/
theorem metric_hierarchy (A B : CompactInterval) :
    (endAvgDist A B ≤ mooreDist A B ∧ mooreDist A B ≤ 2 * endAvgDist A B ∧
      (endAvgDist A B < mooreDist A B ↔ |A.lo - B.lo| ≠ |A.hi - B.hi|)) ∧
    (mooreDist A B ≤ endL2Dist A B ∧ endL2Dist A B ≤ Real.sqrt 2 * mooreDist A B) ∧
    (mooreDist A B ≤ endL1Dist A B ∧ endL1Dist A B ≤ 2 * mooreDist A B) ∧
    (mooreDist A B / 2 ≤ bertoluzzaDist A B ∧ bertoluzzaDist A B ≤ mooreDist A B ∧
      (bertoluzzaDist A B < mooreDist A B ↔ A.radius ≠ B.radius)) := by
  have hMnn : 0 ≤ mooreDist A B := mooreDist_metric_axioms.1 A B
  have hlo : |A.lo - B.lo| ≤ mooreDist A B := le_max_left _ _
  have hhi : |A.hi - B.hi| ≤ mooreDist A B := le_max_right _ _
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold endAvgDist; linarith
  · unfold endAvgDist mooreDist
    rcases max_choice |A.lo - B.lo| |A.hi - B.hi| with h | h <;> rw [h] <;> linarith [abs_nonneg (A.lo - B.lo), abs_nonneg (A.hi - B.hi)]
  · unfold endAvgDist mooreDist
    constructor
    · intro hlt heq
      rw [heq, max_self] at hlt; linarith
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [max_eq_right (le_of_lt h)]; linarith
      · rw [max_eq_left (le_of_lt h)]; linarith
  · unfold endL2Dist
    rw [← Real.sqrt_sq hMnn]
    apply Real.sqrt_le_sqrt
    rcases max_choice |A.lo - B.lo| |A.hi - B.hi| with h | h
    · unfold mooreDist; rw [h, sq_abs]; nlinarith [sq_nonneg (A.hi - B.hi)]
    · unfold mooreDist; rw [h, sq_abs]; nlinarith [sq_nonneg (A.lo - B.lo)]
  · unfold endL2Dist
    rw [← Real.sqrt_sq hMnn, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    have h1 : (A.lo - B.lo) ^ 2 ≤ (mooreDist A B) ^ 2 := by
      rw [← sq_abs (A.lo - B.lo)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlo 2
    have h2 : (A.hi - B.hi) ^ 2 ≤ (mooreDist A B) ^ 2 := by
      rw [← sq_abs (A.hi - B.hi)]
      exact pow_le_pow_left₀ (abs_nonneg _) hhi 2
    linarith
  · unfold endL1Dist mooreDist
    rcases max_choice |A.lo - B.lo| |A.hi - B.hi| with h | h <;> rw [h] <;> linarith [abs_nonneg (A.lo - B.lo), abs_nonneg (A.hi - B.hi)]
  · unfold endL1Dist; linarith
  · -- Sharp Cauchy–Schwarz lower bound: `mooreDist / 2 ≤ bertoluzzaDist`
    have hcr := (moore_eq_gHSup_eq_crL1 A B).2
    rw [hcr]
    unfold crL1Dist bertoluzzaDist
    have hnn : 0 ≤ (|A.center - B.center| + |A.radius - B.radius|) / 2 := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hcs : ((|A.center - B.center| + |A.radius - B.radius|) / 2) ^ 2 ≤
        (A.center - B.center) ^ 2 + (A.radius - B.radius) ^ 2 / 3 := by
      have hsq : 0 ≤ (3 * |A.center - B.center| - |A.radius - B.radius|) ^ 2 := sq_nonneg _
      have ha1 : |A.center - B.center| ^ 2 = (A.center - B.center) ^ 2 := sq_abs _
      have ha2 : |A.radius - B.radius| ^ 2 = (A.radius - B.radius) ^ 2 := sq_abs _
      nlinarith
    exact hcs
  · -- Upper bound: `bertoluzzaDist ≤ mooreDist`
    have hcr := (moore_eq_gHSup_eq_crL1 A B).2
    rw [hcr]
    unfold crL1Dist bertoluzzaDist
    have hnn : 0 ≤ |A.center - B.center| + |A.radius - B.radius| := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have ha1 : |A.center - B.center| ^ 2 = (A.center - B.center) ^ 2 := sq_abs _
    have ha2 : |A.radius - B.radius| ^ 2 = (A.radius - B.radius) ^ 2 := sq_abs _
    have hprod : 0 ≤ |A.center - B.center| * |A.radius - B.radius| := by positivity
    nlinarith
  · -- Exact strict-precision criterion: `bertoluzzaDist A B < mooreDist A B ↔ A.radius ≠ B.radius`
    have hcr := (moore_eq_gHSup_eq_crL1 A B).2
    rw [hcr]
    unfold crL1Dist bertoluzzaDist
    have hnn : 0 ≤ |A.center - B.center| + |A.radius - B.radius| := by positivity
    rw [← Real.sqrt_sq hnn, Real.sqrt_lt_sqrt_iff (by positivity)]
    have ha1 : |A.center - B.center| ^ 2 = (A.center - B.center) ^ 2 := sq_abs _
    have ha2 : |A.radius - B.radius| ^ 2 = (A.radius - B.radius) ^ 2 := sq_abs _
    constructor
    · intro hlt heq
      rw [heq, sub_self] at hlt
      simp only [abs_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero,
        sq_abs] at hlt
      exact lt_irrefl _ hlt
    · intro hne
      have hpos : 0 < (A.radius - B.radius) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hprod : 0 ≤ |A.center - B.center| * |A.radius - B.radius| := by positivity
      nlinarith

/-- **Sharpness of ALL Metric Equivalence Constants:**
- `bertoluzzaDist / mooreDist = 1 / 2` attained at `A = [-2, 4]`, `B = [0, 0]`;
- `bertoluzzaDist / mooreDist = 1` attained at `A = [1, 2]`, `B = [0, 1]`;
- `endAvgDist / mooreDist = 1 / 2` and `endL2Dist / mooreDist = 1` attained at `[0, 1]` vs `[0, 0]`;
- `endL1Dist / mooreDist = 2` and `endL2Dist / mooreDist = √2` attained at `[1, 2]` vs `[0, 1]`. -/
theorem metric_constants_sharp :
    let A1 : CompactInterval := ⟨-2, 4, by norm_num⟩
    let B1 : CompactInterval := ⟨0, 0, by norm_num⟩
    let A2 : CompactInterval := ⟨1, 2, by norm_num⟩
    let B2 : CompactInterval := ⟨0, 1, by norm_num⟩
    let A3 : CompactInterval := ⟨0, 1, by norm_num⟩
    mooreDist A1 B1 = 4 ∧ bertoluzzaDist A1 B1 = 2 ∧
    mooreDist A2 B2 = 1 ∧ bertoluzzaDist A2 B2 = 1 ∧
    endL1Dist A2 B2 = 2 ∧ endL2Dist A2 B2 = Real.sqrt 2 ∧
    mooreDist A3 B1 = 1 ∧ endAvgDist A3 B1 = 1 / 2 ∧ endL2Dist A3 B1 = 1 := by
  intro A1 B1 A2 B2 A3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold mooreDist; norm_num [A1, B1]
  · unfold bertoluzzaDist CompactInterval.center CompactInterval.radius
    norm_num [A1, B1]
  · unfold mooreDist; norm_num [A2, B2]
  · unfold bertoluzzaDist CompactInterval.center CompactInterval.radius
    norm_num [A2, B2]
  · unfold endL1Dist; norm_num [A2, B2]
  · unfold endL2Dist; norm_num [A2, B2]
  · unfold mooreDist; norm_num [A3, B1]
  · unfold endAvgDist; norm_num [A3, B1]
  · unfold endL2Dist; norm_num [A3, B1]

/-- **Concrete Trapezoidal Metric Comparison Benchmark:**
For `Y(t) = [t², 3t²]` with `V(t) = 1` on `[0, 1]`:
`T(Y) = [1/2, 3/2]` and `I(Y) = [1/3, 1]`.
Classical Hukuhara difference `I(Y) ⊖_H T(Y)` fails to exist, `T(Y) ⊖_{gH} I(Y) = [1/6, 1/2]`
exists, and the six interval metrics satisfy the strict ordering:
`d_{end,avg} = 1/3 < d_Bert = √(13/108) < d_M = d_{gH,∞} = d_{cr,1} = 1/2 < d_{end,2} = √(10/36) < d_{end,1} = 2/3`. -/
theorem trapezoid_metric_benchmark :
    let TY : CompactInterval := ⟨1 / 2, 3 / 2, by norm_num⟩
    let IY : CompactInterval := ⟨1 / 3, 1, by norm_num⟩
    ¬ HasHukuharaDiff IY TY ∧
    gHDiff TY IY = ⟨1 / 6, 1 / 2, by norm_num⟩ ∧
    mooreDist TY IY = 1 / 2 ∧
    gHSupDist TY IY = 1 / 2 ∧
    crL1Dist TY IY = 1 / 2 ∧
    endAvgDist TY IY = 1 / 3 ∧
    endL1Dist TY IY = 2 / 3 ∧
    bertoluzzaDist TY IY = Real.sqrt (13 / 108) ∧
    endL2Dist TY IY = Real.sqrt (10 / 36) ∧
    endAvgDist TY IY < bertoluzzaDist TY IY ∧
    bertoluzzaDist TY IY < mooreDist TY IY ∧
    mooreDist TY IY < endL2Dist TY IY ∧
    endL2Dist TY IY < endL1Dist TY IY := by
  intro TY IY
  have hB : bertoluzzaDist TY IY = Real.sqrt (13 / 108) := by
    unfold bertoluzzaDist CompactInterval.center CompactInterval.radius
    norm_num [TY, IY]
  have hE2 : endL2Dist TY IY = Real.sqrt (10 / 36) := by
    unfold endL2Dist; norm_num [TY, IY]
  have hM : mooreDist TY IY = 1 / 2 := by unfold mooreDist; norm_num [TY, IY]
  have hA : endAvgDist TY IY = 1 / 3 := by unfold endAvgDist; norm_num [TY, IY]
  have hE1 : endL1Dist TY IY = 2 / 3 := by unfold endL1Dist; norm_num [TY, IY]
  refine ⟨?_, ?_, hM, ?_, ?_, hA, hE1, hB, hE2, ?_, ?_, ?_, ?_⟩
  · rw [hasHukuharaDiff_iff]; unfold CompactInterval.radius; norm_num [TY, IY]
  · ext <;> simp [gHDiff, TY, IY] <;> norm_num
  · rw [← (moore_eq_gHSup_eq_crL1 TY IY).1, hM]
  · rw [← (moore_eq_gHSup_eq_crL1 TY IY).2, hM]
  · rw [hA, hB, show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hB, hM, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hM, hE2, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hE2, hE1, show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end OpenProblem2

end

end Form20144
