import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MixedFaceSubdivision

@[ext] structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def scale (s : ℝ) (v : Vec) : Vec := ⟨s*v.x,s*v.y,s*v.z⟩

/-- Six times the face 010 matrix in Definition 2.6. -/
def faceA (l : ℝ) (v : Vec) : Vec :=
  ⟨(1+l)*v.x+(1-2*l)*v.y+(4*l-2)*v.z,
    -(1+l)*(v.x+v.y+v.z), 3*l*v.y⟩

/-- Six times face 011, changing only the third selected antipodal point. -/
def faceB (l : ℝ) (v : Vec) : Vec :=
  ⟨(1+l)*v.x+(4-5*l)*v.y+(1+l)*v.z,
    -(1+l)*v.x+(2*l-1)*(v.y+v.z), -3*l*v.z⟩

def d (l : ℝ) : ℝ := 9*l*(1-l)*(1+l)
def e (l : ℝ) : ℝ := 9*l*(1-l)*(2-l)

theorem triple (l : ℝ) (v : Vec) :
    faceA l (faceA l (faceA l v)) = scale (d l) v := by
  ext <;> simp [faceA, scale, d] <;> ring

def block (l : ℝ) (v : Vec) : Vec := faceA l (faceA l (faceB l v))

theorem mixedBlock (l : ℝ) (v : Vec) :
    block l v = ⟨d l * v.x + e l * (v.y+v.z), -(d l)*v.z, -(d l)*v.y⟩ := by
  ext <;> simp [block, faceA, faceB, d, e] <;> ring

/-- The projective return is exact, for every initial vector and every ratio. -/
theorem sixStepReturn (l : ℝ) (v : Vec) :
    block l (block l v) = scale ((d l)^2) v := by
  simp only [mixedBlock]
  ext <;> simp [scale] <;> ring

theorem positiveScale (l : ℝ) (h0 : 0 < l) (h1 : l < 1) : 0 < d l :=
  mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 9) h0) (sub_pos.mpr h1))
    (add_pos zero_lt_one h0)

/-- At l = 1/4 these are 24 times the faces 100 and 101. -/
def faceC (v : Vec) : Vec := ⟨-7*v.x-7*v.y-7*v.z,7*v.x-2*v.y+4*v.z,3*v.z⟩
def faceD (v : Vec) : Vec := ⟨-7*v.x+2*v.y+2*v.z,7*v.x+v.y+7*v.z,-3*v.y⟩
def quarterPair (v : Vec) : Vec := faceC (faceD v)

theorem quarterReturn (v : Vec) :
    quarterPair (quarterPair (quarterPair v)) = scale (-35721) v := by
  ext <;> simp [quarterPair, faceC, faceD, scale] <;> ring

end MixedFaceSubdivision
