import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ModulusPower

structure Row where
  x : ℤ
  y : ℤ
  z : ℤ

structure Mat where
  a : Row
  b : Row
  c : Row

def rowAdd (v w : Row) : Row := ⟨v.x + w.x, v.y + w.y, v.z + w.z⟩
def plus (m n : Mat) : Mat := ⟨rowAdd m.a n.a, rowAdd m.b n.b, rowAdd m.c n.c⟩
def rowTimes (v : Row) (n : Mat) : Row :=
  ⟨v.x*n.a.x + v.y*n.b.x + v.z*n.c.x,
   v.x*n.a.y + v.y*n.b.y + v.z*n.c.y,
   v.x*n.a.z + v.y*n.b.z + v.z*n.c.z⟩
def times (m n : Mat) : Mat := ⟨rowTimes m.a n, rowTimes m.b n, rowTimes m.c n⟩
def diag (x y z : ℤ) : Mat := ⟨⟨x,0,0⟩,⟨0,y,0⟩,⟨0,0,z⟩⟩
def cube (m : Mat) : Mat := times (times m m) m
def det (m : Mat) : ℤ :=
  m.a.x*(m.b.y*m.c.z-m.b.z*m.c.y) - m.a.y*(m.b.x*m.c.z-m.b.z*m.c.x) +
  m.a.z*(m.b.x*m.c.y-m.b.y*m.c.x)

def a : Mat := diag 1 2 8
def m : Mat := ⟨⟨14,6,-1⟩,⟨6,14,5⟩,⟨-1,5,4⟩⟩
def p : Mat := times (times m (times a a)) m
def q : Mat := times (times a (times m m)) a
def k : Mat := diag (32^6) (32^6*2^7) (32^6*8^7)

set_option maxRecDepth 8192 in
theorem rationalWitness :
    det (plus k (cube p)) = 436967830149803052126429758472847360 ∧
    det (plus k (cube q)) = 445336695317366136430718538628464640 ∧
    det (plus k (cube p)) < det (plus k (cube q)) := by decide

theorem leadingMinors :
    m.a.x = 14 ∧ m.a.x*m.b.y-m.a.y*m.b.x = 160 ∧ det m = 216 := by decide

def quadratic (x y z : ℝ) : ℝ :=
  14*x^2+14*y^2+4*z^2+12*x*y-2*x*z+10*y*z

theorem squares (x y z : ℝ) :
    2240 * quadratic x y z =
      160*(14*x+6*y-z)^2+(160*y+76*z)^2+3024*z^2 := by
  unfold quadratic
  ring

theorem posDef (x y z : ℝ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < quadratic x y z := by
  have h := squares x y z
  by_cases hz : z = 0
  · subst z
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := by simpa using hne
      unfold quadratic
      nlinarith [sq_pos_of_ne_zero hx]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (14*x+6*y)]
  · nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (14*x+6*y-z), sq_nonneg (160*y+76*z)]

theorem phaseBoundary (u v : ℝ) :
    (u-2)*(v-2)>4 ↔ u*v>2*u+2*v := by constructor <;> intro h <;> nlinarith

end ModulusPower
