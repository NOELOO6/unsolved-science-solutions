import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace QuotientRecovery

section ExactMaps
variable {G H : Type*} [Group G] [Group H]

theorem normalized_maps (A B D : G → H) (ha : A 1 = 1) (hb : B 1 = 1)
    (product_eq : ∀ x y, A x * B y = D (x*y)) :
    (∀ x, A x = D x) ∧ (∀ y, B y = D y) ∧ (∀ x y, D (x*y) = D x * D y) := by
  have hA : ∀ x, A x = D x := fun x => by simpa [hb] using product_eq x 1
  have hB : ∀ y, B y = D y := fun y => by simpa [ha] using product_eq 1 y
  refine ⟨hA, hB, ?_⟩
  intro x y
  rw [← hA x, ← hB y]
  exact (product_eq x y).symm

theorem single_row_error (a a' b d : H) (h : a*b = d) (ha : a' ≠ a) :
    a'*b ≠ d := by
  intro h'
  exact ha (mul_right_cancel (h'.trans h.symm))

theorem single_column_error (a b b' d : H) (h : a*b = d) (hb : b' ≠ b) :
    a*b' ≠ d := by
  intro h'
  exact hb (mul_left_cancel (h'.trans h.symm))

end ExactMaps

section Extension
variable {Q V : Type*} [Group Q] [AddCommGroup V]

def prodLaw (act : Q → V → V) (c : Q → Q → V) (x y : V × Q) : V × Q :=
  (x.1 + act x.2 y.1 + c x.2 y.2, x.2*y.2)

theorem cocycle_associativity (act : Q → V → V) (c : Q → Q → V)
    (hm : ∀ q r u, act (q*r) u = act q (act r u))
    (ha : ∀ q u v, act q (u+v) = act q u + act q v)
    (hc : ∀ q r s, c q r + c (q*r) s = act q (c r s) + c q (r*s))
    (x y z : V × Q) : prodLaw act c (prodLaw act c x y) z =
      prodLaw act c x (prodLaw act c y z) := by
  obtain ⟨u,q⟩ := x
  obtain ⟨v,r⟩ := y
  obtain ⟨w,s⟩ := z
  apply Prod.ext
  · change (u + act q v + c q r) + act (q*r) w + c (q*r) s =
      u + act q (v + act r w + c r s) + c q (r*s)
    rw [hm, ha, ha]
    calc
      _ = (u + act q v + act q (act r w)) + (c q r + c (q*r) s) := by abel
      _ = _ := by rw [hc]; abel
  · exact mul_assoc q r s

end Extension

theorem one_hit_count (i j k : Bool) :
    let a : ℤ := if i then 1 else 0
    let b : ℤ := if j then 1 else 0
    let c : ℤ := if k then 1 else 0
    a+b+c-2*(a*b+b*c+a*c) ≤ (if a+b+c=1 then 1 else 0) := by
  cases i <;> cases j <;> cases k <;> decide

theorem small_support (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 14/100) :
    86/100*t ≤ t*(1-t) := by
  nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]

end QuotientRecovery
