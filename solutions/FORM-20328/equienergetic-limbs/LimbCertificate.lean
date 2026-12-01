import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace EquienergeticLimbs

/-- Ordered children encode an ordinary unweighted rooted tree. -/
inductive Tree where
  | leaf
  | unary (t : Tree)
  | binary (t u : Tree)

open Tree

/-- The characteristic determinant and its principal root minor at x. -/
def detPair (x : ℤ) : Tree → ℤ × ℤ
  | .leaf => (x, 1)
  | .unary t =>
    let (a,b) := detPair x t
    (x*a-b,a)
  | .binary t u =>
    let (a,b) := detPair x t
    let (c,d) := detPair x u
    (x*a*c-b*c-a*d,a*c)

def leftC : Tree := (binary (unary (binary leaf leaf)) (unary (unary (unary (unary leaf)))))
def rightC : Tree := (binary leaf (binary leaf (unary (unary leaf))))

def leftV : Tree := (binary (unary (binary leaf (binary leaf leaf))) (unary (binary leaf (binary leaf leaf))))
def rightV : Tree := (binary leaf (binary leaf (binary (unary leaf) (unary leaf))))

def leftU : Tree := (binary (binary (unary leaf) (unary leaf)) (unary (unary (unary (unary leaf)))))
def rightU : Tree := (binary (unary (binary leaf leaf)) (binary leaf (unary (unary leaf))))

def leftW : Tree := (binary (unary (binary leaf (binary leaf leaf))) (binary (unary (binary leaf leaf)) (unary (unary (unary (binary leaf leaf))))))
def rightW : Tree := (binary (unary (unary (unary (unary (unary (unary leaf)))))) (binary (binary leaf (unary leaf)) (unary (unary (unary leaf)))))


/-- Cross-products for both the root resolvent and the characteristic ratio. -/
def switchAt (x : ℤ) (t u : Tree) (num den : ℤ) : Bool :=
  let (p,r) := detPair x t
  let (q,s) := detPair x u
  decide (r*q = s*p ∧ p*den = q*num)

def allFour (n : ℕ) : Bool :=
  let x : ℤ := n
  switchAt x leftU rightU (x^2-1) x &&
  switchAt x leftV rightV (x^2*(x^2-4)) 1 &&
  switchAt x leftC rightC (x*(x^2-3)) 1 &&
  switchAt x leftW rightW (x^3*(x^2-4)) (x^4-3*x^2+1)

/-- All cross-products have degree at most 35. Forty integer evaluations
    certify each polynomial identity by interpolation. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem switch_evaluations : (List.range 40).all allFour = true := by decide

theorem quartic_factor (x : ℝ) :
    (x^2-x-1)*(x^2+x-1) = x^4-3*x^2+1 := by ring

/-- Root-deleted and full determinants scale together when gluing an edge. -/
theorem attach_ratio (p q u v h k num den : ℤ)
    (hp : den*p = num*q) (hu : den*u = num*v) :
    den*(h*p-k*u) = num*(h*q-k*v) := by
  calc
    den*(h*p-k*u) = h*(den*p)-k*(den*u) := by ring
    _ = h*(num*q)-k*(num*v) := by rw [hp,hu]
    _ = num*(h*q-k*v) := by ring

end EquienergeticLimbs
