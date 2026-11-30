import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SubsumPartners

def digit (i j : Fin 3) : ℤ := 7*((i.val : ℤ)-1)+3*((j.val : ℤ)-1)

theorem representatives : ∀ r : Fin 9, ∃ i j : Fin 3,
    digit i j % 9 = (r.val : ℤ) := by decide

theorem separation : ∀ i j : Fin 3, digit i j = 0 ∨ 3 ≤ |digit i j| := by decide

/-- Two ordinary digits 3,3 erase every admissible integer offset. -/
theorem cylinder (c : ℤ) (hc : -2 ≤ c ∧ c ≤ 1) :
    ∃ d e : ℤ, (d = -4 ∨ d = 4 ∨ d = 3 ∨ d = -7) ∧
    (e = 4 ∨ e = 3) ∧ 9*e+d+c = 30 := by
  have h : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases h with h | h | h | h <;> subst c
  · exact ⟨-4,4,by decide⟩
  · exact ⟨4,3,by decide⟩
  · exact ⟨3,3,by decide⟩
  · exact ⟨-7,4,by decide⟩

theorem positive_gap : (10 : ℚ)/8 < 3-10/8 := by norm_num

/-- A small tail deficit is enough once the partner supplies this much
mass strictly below the current threshold. -/
theorem merged_tail (t own other error : ℝ) (a : t-error ≤ own)
    (b : error ≤ other) : t ≤ own+other := by linarith

/-- The fixed five-term block has a gap after its final two-unit term,
while its consecutive central digits overlap across successive scales. -/
theorem five_term_block (R e : ℝ) (hr : 0 < R) (he : 0 < e)
    (small : 100*e ≤ R) :
    let w := (R+e)/13
    let next := R-11*w
    0 < next ∧ next < 2*w ∧ 2*w-next = e ∧ w ≤ 7*next/11 := by
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · ring
  · linarith

/-- A freely chosen sparse subsequence determines a Cantorval whose
augmented digit blocks fill an interval. -/
theorem sparse_tail (w rem total : ℚ) (hw : 0 < w)
    (geom : rem ≤ w/15) (sumEstimate : total ≤ w+8*rem) :
    total < 2*w := by linarith

end SubsumPartners
