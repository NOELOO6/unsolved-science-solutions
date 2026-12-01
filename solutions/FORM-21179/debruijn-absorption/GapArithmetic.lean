import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace DeBruijnAbsorption

/-- A residue of the map from a source slot in occupied block b to its
target block start after the entire choice of blocks is shifted by t. -/
theorem slotTranslation (g D t b a : ℤ) :
    D*(g*(t+b)+a)-t = (g*D-1)*t + g*D*b+D*a := by ring

/-- Elimination of the large modulus in all pair-of-slot tests. -/
theorem eliminate (k u D A B C : ℤ) :
    k^2*(A*D^2+B*D+C) -
      (k*D+u)*(A*k*D+B*k-A*u) = A*u^2-B*k*u+C*k^2 := by ring

theorem remainderDvd (k u D A B C : ℤ)
    (test : (k*D+u) ∣ (A*D^2+B*D+C)) :
    (k*D+u) ∣ (A*u^2-B*k*u+C*k^2) := by
  obtain ⟨z,hz⟩ := test
  refine ⟨k^2*z-(A*k*D+B*k-A*u), ?_⟩
  rw [← eliminate k u D A B C, hz]
  ring

/-- For vanishing remainder, the divisibility decision depends only on D mod k.
The formula also gives the change in the integral quotient. -/
theorem shiftQuotient (k u D A B C z : ℤ) (hk : k≠0) (hn : k*D+u≠0)
    (value : A*D^2+B*D+C=(k*D+u)*z)
    (vanish : A*u^2-B*k*u+C*k^2=0) :
    A*(D+k)^2+B*(D+k)+C=(k*(D+k)+u)*(z+A) := by
  have hp : (k*D+u)*(k^2*z-(A*k*D+B*k-A*u))=0 := by
    calc
      _ = k^2*(A*D^2+B*D+C)-(k*D+u)*(A*k*D+B*k-A*u) := by rw [value]; ring
      _ = 0 := (eliminate ..).trans vanish
  have hq := (mul_eq_zero.mp hp).resolve_left hn
  linear_combination value - hq

/-- A tight strip with one representative per block has at least h forced
slots. If all forced block indices are in one class of size gcd(k,h), the
only possibility is that h divides k. -/
theorem forcedDivisor (k h occupied : ℕ) (need : h ≤ occupied)
    (oneClass : occupied ≤ Nat.gcd k h) (hh : 0 < h) : h ∣ k := by
  have hle : Nat.gcd k h ≤ h := Nat.le_of_dvd hh (Nat.gcd_dvd_right k h)
  have he : Nat.gcd k h = h := by omega
  rw [← he]
  exact Nat.gcd_dvd_left k h

end DeBruijnAbsorption
