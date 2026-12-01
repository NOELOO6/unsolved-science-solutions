import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace DefectivePacking

/-- The extra capacity of a list of color classes bounds its uncovered vertices. -/
theorem capacity (s : ℕ) (classes : List ℕ) :
    classes.sum ≤ s * classes.length + (classes.map (fun v => v - s)).sum := by
  induction classes with
  | nil => simp
  | cons a rest ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.mul_succ]
    omega

/-- Among enough copies of an attachment type one has no boundary conflict. -/
theorem fresh_component (loads : List ℕ) (h : loads.sum < loads.length) :
    0 ∈ loads := by
  induction loads with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.sum_cons, List.length_cons] at h
    by_cases ha : a = 0
    · simp [ha]
    · exact List.mem_cons_of_mem _ (ih (by omega))

/-- The class count of a fixed packing increases by one after padding by s vertices. -/
def fits (n s colors bonus target : ℕ) : Prop := n + s * colors ≤ s * target + bonus

theorem padding_shift (n s colors bonus target : ℕ) :
    fits (n+s) s colors bonus (target+1) ↔ fits n s colors bonus target := by
  unfold fits
  rw [Nat.mul_succ]
  omega

/-- The quadratic minimum-order bound forces enough disjoint star blocks
    whenever the defective chromatic number x+2 is at least 2s+3. -/
theorem many_blocks {s x blocks : ℝ} (hs : 0 ≤ s) (hx : 0 < x)
    (high : 2*s+1 ≤ x) (packing : x * (s*(x+1)+2) ≤ 2*(s+1)*blocks) :
    s*x < blocks := by
  by_contra! small
  have extra := mul_nonneg (mul_nonneg hs (le_of_lt hx)) (sub_nonneg.mpr high)
  have cap := mul_nonneg (show 0 ≤ 2*(s+1) by linarith) (sub_nonneg.mpr small)
  nlinarith

end DefectivePacking
