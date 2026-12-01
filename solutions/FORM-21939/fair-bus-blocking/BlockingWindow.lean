import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BlockingWindow

/-- Two elapsed waits in a difference-bound trace obey both endpoint matchings. -/
theorem matchUpper (s u t v a b c d : ℝ)
    (h₁ : t-s ≤ a) (h₂ : v-u ≤ d) (h₃ : v-s ≤ b) (h₄ : t-u ≤ c) :
    (t-s)+(v-u) ≤ min (a+d) (b+c) := by
  apply le_min <;> linarith

/-- Setting the second source potential to its first-target breakpoint
achieves the smaller of the two matchings in the closed trace zone. -/
theorem matchValue (a b c d : ℝ) :
    min a ((a-c)+c) + min b ((a-c)+d) - (a-c) = min (a+d) (b+c) := by
  have eq : a-c+c=a := by ring
  rw [eq,min_self]
  by_cases h : b ≤ a-c+d
  · rw [min_eq_left h,min_eq_right (by linarith : b+c ≤ a+d)]
    ring
  · rw [min_eq_right (by linarith : a-c+d≤b),min_eq_left (by linarith : a+d≤b+c)]
    ring

/-- When another grant from the same remote job delays a separated local
request, its residual is paid by the unused execution budget in the gap. -/
theorem separatedWait (used cap first second bound : ℝ)
    (firstBound : first ≤ bound) (gap : used+second ≤ cap) :
    used+first+second ≤ cap+bound := by linarith

theorem fairOnly (k : ℕ) (h : 3≤k) : 3+2*k < 1+3*k := by omega
theorem dedicatedOnly (k : ℕ) (h : 3≤k) : 3*k+13 < 4*k+12 := by omega

end BlockingWindow
