import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace NestedSteps

/-- Scalar amplification at a Hessian eigenvalue. -/
def amp (z : ℝ) : List ℝ → ℝ
  | [] => 1
  | h :: hs => |1 - h*z| * amp z hs

theorem amp_nonneg (z : ℝ) (s : List ℝ) : 0 ≤ amp z s := by
  induction s with
  | nil => simp [amp]
  | cons h t ih => exact mul_nonneg (abs_nonneg _) ih

theorem amp_append (z : ℝ) (a b : List ℝ) :
    amp z (a ++ b) = amp z a * amp z b := by
  induction a with
  | nil => simp [amp]
  | cons x t ih => simp [amp, ih, mul_assoc]

theorem small (z : ℝ) (s : List ℝ)
    (h : ∀ a ∈ s, |1-a*z| ≤ 1) : amp z s ≤ 1 := by
  induction s with
  | nil => simp [amp]
  | cons x t ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simpa [amp] using mul_le_mul hx ht (amp_nonneg z t) (by norm_num : (0:ℝ) ≤ 1)

theorem large (z : ℝ) (s : List ℝ)
    (h : ∀ a ∈ s, 1 ≤ |1-a*z|) : 1 ≤ amp z s := by
  induction s with
  | nil => simp [amp]
  | cons x t ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simpa [amp] using mul_le_mul hx ht (by norm_num : (0:ℝ) ≤ 1) (abs_nonneg _)

/-- Increasing positive steps make every prefix of a nonexpansive block
nonexpansive. The ordering assumption only needs to hold across the cut. -/
theorem bounded_prefix (z : ℝ) (hz : 0 ≤ z) (a b : List ℝ)
    (hpos : ∀ x ∈ a, 0 ≤ x)
    (horder : ∀ x ∈ a, ∀ y ∈ b, x ≤ y)
    (hfull : amp z (a ++ b) ≤ 1) : amp z a ≤ 1 := by
  by_cases hs : ∀ x ∈ a, |1-x*z| ≤ 1
  · exact small z a hs
  · push_neg at hs
    obtain ⟨x, hx, hbad⟩ := hs
    have xpos := mul_nonneg (hpos x hx) hz
    have hbig : 2 < x*z := by
      by_contra! h
      exact (not_le_of_gt hbad) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hb : 1 ≤ amp z b := large z b (by
      intro y hy
      have hyz := mul_le_mul_of_nonneg_right (horder x hx y hy) hz
      have hneg : 1-y*z ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      linarith)
    rw [amp_append] at hfull
    calc
      amp z a = amp z a * 1 := (mul_one _).symm
      _ ≤ amp z a * amp z b := mul_le_mul_of_nonneg_left hb (amp_nonneg z a)
      _ ≤ 1 := hfull

/-- The first angle already forces divisibility; divisibility maps every
root index to an integer root index. Bounds for the indices are in the text. -/
theorem indices (d e : Nat) :
    (∀ j : Nat, ∃ k : Nat, j*e = k*d) ↔ d ∣ e := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 1
    exact ⟨k, by simpa [Nat.mul_comm] using hk⟩
  · rintro ⟨q, rfl⟩ j
    exact ⟨j*q, by simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]⟩

end NestedSteps
