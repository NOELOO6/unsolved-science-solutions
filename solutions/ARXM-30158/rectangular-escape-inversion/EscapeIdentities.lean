import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularEscape

theorem pulse (x d : ℝ) (hd : 0 ≤ d) :
    max (x+d) 0 - 2*max x 0 + max (x-d) 0 = max (d-|x|) 0 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_left (show 0 ≤ x+d by linarith)]
    by_cases h : d ≤ x
    · rw [max_eq_left (show 0 ≤ x-d by linarith), max_eq_right (show d-x ≤ 0 by linarith)]
      ring
    · rw [max_eq_right (show x-d ≤ 0 by linarith), max_eq_left (show 0 ≤ d-x by linarith)]
      ring
  · rw [abs_of_neg (lt_of_not_ge hx), max_eq_right (show x ≤ 0 by linarith),
        max_eq_right (show x-d ≤ 0 by linarith)]
    by_cases h : 0 ≤ x+d
    · rw [max_eq_left h, max_eq_left (show 0 ≤ d- -x by linarith)]
      ring
    · rw [max_eq_right (show x+d ≤ 0 by linarith), max_eq_right (show d- -x ≤ 0 by linarith)]
      ring

theorem phase_mean (r : ℝ) : (1-r)*(1+r)+r*r=1 := by ring

theorem phase_second_moment (r : ℝ) :
    (1-r)*(1+r)^2+r*r^2=1+r*(1-r) := by ring

theorem endpoint_recovers_length_square (n h L a : ℝ)
    (endpoint : a^2 = (n*h)^2+L^2) : a^2-(n*h)^2=L^2 := by linarith

theorem two_gap_cost (a b : ℝ) : 2*(a^2+b^2)-(a+b)^2=(a-b)^2 := by ring

end RectangularEscape
