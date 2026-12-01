import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MiddleForms

def Q (a b c x y : ℤ) := a*x^2+b*x*y+c*y^2

/-- On the line y=r*x modulo p, every value of the restricted form is
    divisible by p exactly when the value on (1,r) is. No oddness needed. -/
theorem affine_line (a b c m p r : ℤ) :
    (∀ x y : ℤ, p ∣ m*Q a b c x (r*x+p*y)) ↔ p ∣ m*(a+b*r+c*r^2) := by
  constructor
  · intro h
    simpa [Q] using h 1 0
  · rintro ⟨k, hk⟩ x y
    use k*x^2 + m*(b*x*y+2*c*r*x*y+c*p*y^2)
    calc
      _ = (m*(a+b*r+c*r^2))*x^2 + p*(m*(b*x*y+2*c*r*x*y+c*p*y^2)) := by
        unfold Q
        ring
      _ = _ := by rw [hk]; ring

theorem infinity_line (a b c m p : ℤ) :
    (∀ x y : ℤ, p ∣ m*Q a b c (p*x) y) ↔ p ∣ m*c := by
  constructor
  · intro h
    simpa [Q] using h 0 1
  · rintro ⟨k,hk⟩ x y
    use m*(a*p*x^2+b*x*y)+k*y^2
    calc
      _ = p*(m*(a*p*x^2+b*x*y))+(m*c)*y^2 := by unfold Q; ring
      _ = _ := by rw [hk]; ring

/-- Changing the lattice by index p multiplies the binary discriminant by p². -/
theorem restricted_discriminant (a b c p r : ℤ) :
    (p*(b+2*c*r))^2 - 4*(a+b*r+c*r^2)*(c*p^2) = p^2*(b^2-4*a*c) := by
  ring

/-- Proper basis changes (swap axes and negate one) give the two distinct
    primitive targets in the dyadic example of discriminant -92. -/
theorem dyadic_conjugates (x y : ℤ) :
    Q 3 2 8 (2*x) y = 4*Q 2 (-1) 3 y (-x) ∧
    Q 3 (-2) 8 (2*x) y = 4*Q 2 1 3 y (-x) := by
  constructor <;> unfold Q <;> ring

end MiddleForms
