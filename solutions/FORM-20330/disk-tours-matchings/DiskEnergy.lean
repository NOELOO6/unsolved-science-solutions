import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace DiskEnergy

abbrev Point := ℝ × ℝ
def sq (p : Point) : ℝ := p.1^2+p.2^2
def distSq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def triangle (p q r : Point) : ℝ := distSq p q + distSq q r + distSq r p

/-- A 3-vertex undirected Hamiltonian cycle must use each unordered edge. -/
theorem counterexample : ∃ p q r : Point, sq p ≤ 1 ∧ sq q ≤ 1 ∧ sq r ≤ 1 ∧
    8 < triangle p q r := by
  refine ⟨(1,0),(-3/5,4/5),(-3/5,-4/5),?_⟩
  norm_num [sq, triangle, distSq]

theorem triangleIdentity (p q r : Point) :
    triangle p q r = 3*(sq p+sq q+sq r) -
      ((p.1+q.1+r.1)^2+(p.2+q.2+r.2)^2) := by
  unfold triangle sq distSq
  ring

theorem triangleBound (p q r : Point) (hp : sq p ≤ 1) (hq : sq q ≤ 1)
    (hr : sq r ≤ 1) : triangle p q r ≤ 9 := by
  rw [triangleIdentity]
  nlinarith [sq_nonneg (p.1+q.1+r.1), sq_nonneg (p.2+q.2+r.2)]

theorem matchingTie (x a b c : Point) :
    (distSq x a+distSq b c)-(distSq x b+distSq a c) =
    2*((x.1-c.1)*(b.1-a.1)+(x.2-c.2)*(b.2-a.2)) := by
  unfold distSq
  ring

theorem orthocenterMatching (a b c : Point) :
    distSq (a.1+b.1+c.1,a.2+b.2+c.2) a + distSq b c = 2*(sq b+sq c) := by
  unfold distSq sq
  dsimp
  ring

noncomputable def quad (A B r : ℝ) : ℝ := (A+B)*(9-r^2)/2 + (A-B)*r*(r+3)

/-- Nonnegative square certifying the round-ellipse regime. -/
theorem ellipseSquare (A B r : ℝ) :
    2*(3*B-A)*quad A B r + ((3*B-A)*r-3*(A-B))^2 = 36*B^2 := by
  unfold quad
  ring

/-- For A ≥ 3B/2 the residual factor is affine on [0,1] and both
    endpoint values are nonnegative. -/
theorem ellipseEnd (A B r : ℝ) :
    2*(8*A-quad A B r) =
    (1-r)*((1-r)*(7*A-9*B) + r*(8*A-12*B)) := by
  unfold quad
  ring

end DiskEnergy
