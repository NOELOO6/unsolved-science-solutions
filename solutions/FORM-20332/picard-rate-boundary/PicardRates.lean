import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

namespace PicardRates

variable {X : Type*} [MetricSpace X]

/-- A nonexpansive orbit with a fixed cluster point converges to it.
The fixed point and cluster hypothesis are in the ambient metric. -/
theorem nonexpansiveCluster (f : X → X) (p : X) (u : ℕ → X)
    (step : ∀ n, u (n+1)=f (u n)) (fixed : f p=p)
    (nonexp : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (cluster : ∀ ε : ℝ, 0<ε → ∃ n, dist (u n) p < ε) :
    ∀ ε : ℝ, 0<ε → ∃ n, ∀ m≥n, dist (u m) p < ε := by
  intro ε he
  obtain ⟨n,hn⟩ := cluster ε he
  refine ⟨n,?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hn
  | succ m hm ih =>
    have h := nonexp (u m) p
    rw [fixed,←step m] at h
    exact lt_of_le_of_lt h ih

inductive Chain (r : ℝ) (P : X → Prop) (x : X) : X → Prop where
  | start (h : P x) : Chain r P x x
  | next {y z : X} (before : Chain r P x y) (inside : P z)
      (jump : dist y z ≤ r) : Chain r P x z

/-- The tube argument bounds a whole tail using diameters of chain components
in the fixed set. y n is a chosen nearby fixed point for u n. -/
theorem chainTail (P : X → Prop) (u y : ℕ → X) (δ t D : ℝ)
    (py : ∀ n, P (y n)) (near : ∀ n, dist (u n) (y n) ≤ δ)
    (jump : ∀ n, dist (u n) (u (n+1)) ≤ t)
    (diam : ∀ a b, Chain (2*δ+t) P a b → dist a b ≤ D) (n k : ℕ) :
    dist (u n) (u (n+k)) ≤ 2*δ+D := by
  have hc : Chain (2*δ+t) P (y n) (y (n+k)) := by
    induction k with
    | zero => exact Chain.start (py n)
    | succ k ih =>
      apply Chain.next ih (py _)
      have h₁ := dist_triangle (y (n+k)) (u (n+k)) (y (n+k+1))
      have h₂ := dist_triangle (u (n+k)) (u (n+k+1)) (y (n+k+1))
      rw [dist_comm (y (n+k)) (u (n+k))] at h₁
      change dist (y (n+k)) (y (n+k+1)) ≤ 2*δ+t
      linarith [near (n+k),near (n+k+1),jump (n+k)]
  have h₁ := dist_triangle (u n) (y n) (u (n+k))
  have h₂ := dist_triangle (y n) (y (n+k)) (u (n+k))
  rw [dist_comm (y (n+k)) (u (n+k))] at h₂
  linarith [diam _ _ hc,near n,near (n+k)]

/-- Capping path distance preserves the shift bound for decreasing increments. -/
theorem rayShift (s a : ℕ → ℝ) (rec : ∀ i, s (i+1)=s i+a i)
    (mono : Antitone a) {i j : ℕ} (h : i≤j) :
    min 1 (s (j+1)-s (i+1)) ≤ min 1 (s j-s i) := by
  apply min_le_min_left
  rw [rec j,rec i]
  linarith [mono h]

end PicardRates
