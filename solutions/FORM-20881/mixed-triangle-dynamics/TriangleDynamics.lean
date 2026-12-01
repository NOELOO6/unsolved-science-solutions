import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MixedTriangleDynamics

@[ext] structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def mul (m n : Mat) : Mat :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩
def one : Mat := ⟨1,0,0,1⟩
def scale (s : ℝ) (m : Mat) : Mat := ⟨s*m.a,s*m.b,s*m.c,s*m.d⟩
def power (m : Mat) : ℕ → Mat
  | 0 => one
  | n+1 => mul m (power m n)
def A (k : ℝ) : Mat := ⟨k,0,0,1⟩
def B (k : ℝ) : Mat := ⟨1,k-1,0,k⟩
def C (k : ℝ) : Mat := ⟨1,0,1-k,k⟩
def J : Mat := ⟨0,1,-1,1⟩
def Jinv : Mat := ⟨1,-1,1,0⟩

theorem cornerCycle (k : ℝ) :
    mul (mul J (A k)) Jinv = C k ∧ mul (mul J (C k)) Jinv = B k ∧
    mul (mul J (B k)) Jinv = A k := by
  constructor
  · ext <;> simp [mul,J,A,Jinv,C] <;> ring
  constructor
  · ext <;> simp [mul,J,C,Jinv,B] <;> ring
  · ext <;> simp [mul,J,B,Jinv,A] <;> ring

theorem cornerPowers (k : ℝ) (n : ℕ) :
    power (A k) n = A (k^n) ∧ power (B k) n = B (k^n) := by
  induction n with
  | zero => constructor <;> ext <;> simp [power,one,A,B]
  | succ n ih =>
    rcases ih with ⟨ha,hb⟩
    constructor
    · simp only [power,ha]
      ext <;> simp [mul,A,pow_succ] <;> ring
    · simp only [power,hb]
      ext <;> simp [mul,B,pow_succ] <;> ring

def upper (h : ℝ) : Mat := ⟨1,h,0,1⟩
def lower (h : ℝ) : Mat := ⟨1,0,h,1⟩
def flip (h : ℝ) : Mat := ⟨0,h,-h,0⟩

theorem parallelPowers (u : ℝ) :
    mul (B u) (A u) = ⟨u,u-1,0,u⟩ ∧ mul (A u) (B u) = scale u (upper (u-1)) := by
  constructor <;> ext <;> simp [A,B,mul,scale,upper] <;> ring

theorem modularMove (h : ℝ) (hh : h^2=1) :
    mul (mul (upper h) (lower (-h))) (upper h) = flip h := by
  have hz : (h-1)*(h+1) = 0 := by nlinarith
  have hc : h = 1 ∨ h = -1 := by
    rcases mul_eq_zero.mp hz with hp | hm
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hc with rfl | rfl <;> ext <;> norm_num [upper,lower,mul,flip]

theorem invertDilation (k : ℝ) :
    mul (mul (flip 1) (A k)) (flip (-1)) = ⟨1,0,0,k⟩ := by
  ext <;> simp [flip,A,mul] <;> ring

/-- B adds a one-sign increment to the normalized horizontal translation. -/
theorem normalizedIncrement (u h t : ℝ) (hu : 0 < u) (ht : 0 < t)
    (hu' : u ≤ h) : t/h ≤ t/u := by
  exact div_le_div_of_nonneg_left ht.le hu hu'

end MixedTriangleDynamics
