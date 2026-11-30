import Mathlib.Tactic.Linarith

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

end PetersenSubdivisions
