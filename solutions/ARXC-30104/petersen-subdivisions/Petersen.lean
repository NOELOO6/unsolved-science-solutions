import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

namespace PetersenSubdivisions

/-- Exact farthest contribution from a subdivided segment whose ends
have offset weights a and b to a second segment. -/
def offset (a b i : Nat) : Nat := min (i+a) (1+a+b-i+b)

theorem offset_bound (a b i : Nat) (hi : i ≤ 1+a+b) :
    offset a b i ≤ a+b := by
  unfold offset
  by_cases h : i ≤ b
  · exact le_trans (min_le_left _ _) (by omega)
  · exact le_trans (min_le_right _ _) (by omega)

theorem offset_attained (a b : Nat) : offset a b b = a+b := by
  unfold offset
  omega

/-- Among an odd pentagon's complementary paths, each negative integral
matching parameter violates the two-segment shortest-path condition. -/
theorem pentagon_inequality (x l : Int) : l ≤ l+1+2*x ↔ 0 ≤ x := by omega

/-- The three entries in each row are the core segment indices at a vertex.
Vertices are the two-subsets of five points, in lexicographic order. -/
def stars : List (Nat × Nat × Nat) :=
  [(0,1,2),(3,4,5),(6,7,8),(9,10,11),(6,9,12),
   (3,10,13),(4,7,14),(0,11,14),(1,8,13),(2,5,12)]

def tripleThrees (lengths : List Nat) : Nat :=
  (stars.filter fun s =>
    lengths[s.1]? == some 3 && lengths[s.2.1]? == some 3 && lengths[s.2.2]? == some 3).length

def first : List Nat := [1,3,5,4,3,2,4,2,3,3,2,4,2,3,4]
def second : List Nat := [1,4,4,3,3,3,5,2,2,2,3,4,2,3,4]

theorem different_star_counts :
    tripleThrees first = 1 ∧ tripleThrees second = 2 := by decide

/-- Positive quadratic controlling the six-cycle incidence Gram matrix
of every diameter-two Moore graph of degree at least five. -/
theorem positive_gram_polynomial (h x : ℝ) (hh : 0 ≤ h) :
    0 < ((h+5)-4)*x^2+(3*(h+5)-8)*x+
      ((h+5)^3-6*(h+5)^2+15*(h+5)-12) := by
  have ident : 4*(h+1)*(((h+5)-4)*x^2+(3*(h+5)-8)*x+
      ((h+5)^3-6*(h+5)^2+15*(h+5)-12)) =
      (2*(h+1)*x+3*h+7)^2+(4*h^4+40*h^3+147*h^2+230*h+103) := by ring
  have hp : 0 < 4*(h+1)*(((h+5)-4)*x^2+(3*(h+5)-8)*x+
      ((h+5)^3-6*(h+5)^2+15*(h+5)-12)) := by
    rw [ident]
    positivity
  exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 4*(h+1))).mp hp

theorem odd_length_diameter (t : Nat) : 3*(2*t+1)-1 = 6*t+2 := by omega

end PetersenSubdivisions
