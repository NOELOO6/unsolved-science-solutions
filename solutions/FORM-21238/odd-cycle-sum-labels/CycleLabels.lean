import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CycleLabels

/-- Alternating sum of witness labels, starting with positive sign. -/
def alternating : List ℤ → ℤ
  | [] => 0
  | a :: tail => a - alternating tail

/-- Following an edge with sum s sends an integer vertex x to s-x. -/
def follow (x : ℤ) : List ℤ → ℤ
  | [] => x
  | a :: tail => follow (a-x) tail

theorem recovery (cs : List ℤ) (x : ℤ) :
    alternating cs = if cs.length % 2 = 0 then x - follow x cs else x + follow x cs := by
  induction cs generalizing x with
  | nil => simp [alternating, follow]
  | cons a cs ih =>
    by_cases h : cs.length % 2 = 0
    · have h' : (cs.length + 1) % 2 ≠ 0 := by omega
      simp only [alternating, follow, List.length_cons, if_neg h']
      rw [ih (a-x), if_pos h]
      ring
    · have h' : (cs.length + 1) % 2 = 0 := by omega
      simp only [alternating, follow, List.length_cons, if_pos h']
      rw [ih (a-x), if_neg h]
      ring

theorem oddReturn (cs : List ℤ) (x : ℤ) (h : cs.length % 2 = 1)
    (closed : follow x cs = x) : alternating cs = 2*x := by
  have hn : cs.length % 2 ≠ 0 := by omega
  rw [recovery cs x, if_neg hn, closed]
  ring

/-- The two shared core vertices for a four-color pentagon. Each letter
    is one coordinate of a formal basis vector. -/
theorem fourColor (a b c d : ℤ) :
    let v := alternating [a,b,a,c,d]
    2*a-v = b+c-d ∧ 2*b-(2*a-v) = b-c+d := by
  dsimp [alternating]
  constructor <;> ring

/-- Two steps of a three-color pentagon visit the singleton core. -/
theorem threeColor (a b c : ℤ) :
    2*b-(2*a-alternating [a,b,a,b,c]) = c := by
  simp only [alternating]
  ring

theorem triangleWitness (a b c : ℤ) :
    (a+b-c) + (a-b+c) = 2*a ∧
    (a+b-c) + (-a+b+c) = 2*b ∧
    (a-b+c) + (-a+b+c) = 2*c := by
  constructor
  · ring
  · constructor <;> ring

end CycleLabels
