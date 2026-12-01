import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace LayerEnergy

private theorem telescopes (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1)-f i) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- An energy bound controls the voltage drop along every vertical segment. -/
theorem path_drop (f : ℕ → ℝ) (n : ℕ) :
    (f n-f 0)^2 ≤ (n:ℝ) * ∑ i ∈ Finset.range n, (f (i+1)-f i)^2 := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun _ => (1:ℝ)) (fun i => f (i+1)-f i)
  have ones : (∑ _i ∈ Finset.range n, (1:ℝ)^2) = (n:ℝ) := by simp
  simp only [one_mul] at H
  rw [ones, telescopes f n] at H
  exact H

/-- A unit-voltage profile on sites reaching the threshold has energy at
    least 1/(4r). We allow different shunt strengths at every site. -/
theorem threshold_lower {ι : Type*} (s : Finset ι) (q u : ι → ℝ) (r E : ℝ)
    (hr : 0 < r) (hq : ∀ i ∈ s, 0 ≤ q i)
    (drop : ∀ i ∈ s, (u i-1)^2 ≤ r*E)
    (load : ∑ i ∈ s, q i*(u i)^2 ≤ E)
    (crossing : 1 ≤ r*∑ i ∈ s, q i) : 1 ≤ 4*r*E := by
  by_contra! h
  have quarter : ∀ i ∈ s, (1:ℝ)/4 ≤ (u i)^2 := by
    intro i hi
    have H := drop i hi
    have pos : 1/2 < u i := by
      by_contra! hx
      nlinarith [sq_nonneg (u i-1/2)]
    nlinarith [sq_nonneg (u i-1/2)]
  have sum_bound := Finset.sum_le_sum (s := s) fun i hi =>
    mul_le_mul_of_nonneg_left (quarter i hi) (hq i hi)
  rw [← Finset.sum_mul] at sum_bound
  have W := mul_le_mul_of_nonneg_left (sum_bound.trans load) hr.le
  nlinarith

/-- Minimizing over the last voltage on a unit resistor in series with
    a shunt of conductance k gives the recursion k/(1+k). -/
theorem series_square (x y k : ℝ) (hk : 0 ≤ k) :
    (x-y)^2+k*y^2 = (k/(1+k))*x^2 + (1+k)*(y-x/(1+k))^2 := by
  have hn : 1+k ≠ 0 := by linarith
  field_simp
  <;> ring

/-- Variational exclusion of a zero-energy state for the parity operator
    when even one layer has positive horizontal motion. -/
theorem local_shunt (x y A r k E : ℝ) (hr : 0 ≤ r) (hk : 0 < k)
    (hA : A ≤ E) (hd : (x-y)^2 ≤ r*A) (hw : k*y^2 ≤ E) :
    k*x^2 ≤ 2*(1+k*r)*E := by
  have h1 := mul_le_mul_of_nonneg_left hA hr
  have h2 := mul_le_mul_of_nonneg_left (hd.trans h1) hk.le
  have h3 := mul_nonneg hk.le (sq_nonneg (x-2*y))
  nlinarith

end LayerEnergy
