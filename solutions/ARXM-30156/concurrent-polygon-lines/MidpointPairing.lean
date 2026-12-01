import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TangentialPolygon

/-- The angular difference between contacts half a reduced cycle apart. -/
def offset (a : ℕ → ℝ) (p : ℝ) (m i : ℕ) : ℝ := a (i+m) - a i - p

/-- Paired tangent vertices impose an alternating error on the contact angles. -/
theorem alternating (a : ℕ → ℝ) (p : ℝ) (m : ℕ)
    (paired : ∀ i < m, a (i+m) + a ((i+1)+m) = a i + a (i+1) + 2*p)
    (i : ℕ) (hi : i ≤ m) : offset a p m i = (-1 : ℝ)^i * offset a p m 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := paired i (by omega)
    calc
      offset a p m (i+1) = -offset a p m i := by unfold offset; linarith
      _ = (-1 : ℝ)^(i+1) * offset a p m 0 := by
        rw [ih (by omega), pow_succ]
        ring

/-- With 4k+3 sides, pairing all but one tangent vertex closes the angular
    cycle early, contradicting the strictly positive final gap. -/
theorem odd_half_impossible (a : ℕ → ℝ) (p : ℝ) (k : ℕ)
    (paired : ∀ i < 2*k+1, a (i+(2*k+1)) + a ((i+1)+(2*k+1)) = a i + a (i+1) + 2*p)
    (gap : a ((2*k+1)+(2*k+1)) < a 0 + 2*p) : False := by
  have h := alternating a p (2*k+1) paired (2*k+1) (by omega)
  have powneg : (-1 : ℝ)^(2*k+1) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [powneg] at h
  simp only [offset, Nat.zero_add] at h
  linarith

/-- For an even half-cycle the exceptional gap determines the alternating offset. -/
theorem even_half_offset (a : ℕ → ℝ) (p : ℝ) (k : ℕ)
    (paired : ∀ i < 2*k, a (i+(2*k)) + a ((i+1)+(2*k)) = a i + a (i+1) + 2*p) :
    2 * offset a p (2*k) 0 = a ((2*k)+(2*k)) - a 0 - 2*p := by
  have h := alternating a p (2*k) paired (2*k) (by omega)
  have powpos : (-1 : ℝ)^(2*k) = 1 := by rw [pow_mul]; simp
  rw [powpos] at h
  simp only [offset, Nat.zero_add] at *
  linarith

/-- If two consecutive offsets are -h,+h, the first antipode lies in
    the open opposite gap, and cannot be a contact. -/
theorem antipode_in_gap {a b c d p h : ℝ} (hab : a < b) (hh : 0 < h)
    (hc : c = a+p-h) (hd : d = b+p+h) : c < a+p ∧ a+p < d := by
  constructor <;> linarith

end TangentialPolygon
