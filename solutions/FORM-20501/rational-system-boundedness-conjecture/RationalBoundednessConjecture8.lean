import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Complete Resolution of Conjecture 8 (and Conjecture 2, $k=1$, & Diagonal Conjecture 3) of Ladas–Lugo–Palladino (2012) (`FORM-20501`)

This file completely formalizes and proves **Conjecture 8** of:

> G. Ladas, G. Lugo, and F. J. Palladino,
> *Open problems and conjectures on rational systems in three dimensions*,
> Sarajevo Journal of Mathematics **8**(21) (2012), No. 2, 311–321. DOI: `10.5644/SJM.08.2.11`.

## Main Results

1. **`conjecture8_iff` (Complete Resolution of Conjecture 8, Eq. (12)):**
   For ALL $\alpha, \beta, \gamma \in [0, \infty)$, every positive solution of
   $$z_{n+3} = \frac{\alpha + \beta z_{n+2} + \gamma z_{n+1}}{z_n} \qquad (n \ge 0)$$
   is bounded **if and only if** $\beta = \gamma$.
   - ($\Leftarrow$, $\beta = \gamma = 0$): For $\alpha > 0$, exact period-6 periodicity $z_{n+6} = z_n$;
     for $\alpha = 0$, no positive solution exists.
   - ($\Leftarrow$, $\beta = \gamma > 0$): Exact third-order Lyness-type invariant
     $$I(u, v, w) = \frac{(\beta + u)(\beta + v)(\beta + w)(\alpha + \beta(u + v + w))}{u v w}$$
     satisfies $I(z_{n+1}, z_{n+2}, z_{n+3}) = I(z_n, z_{n+1}, z_{n+2})$ identically and yields the
     explicit global upper bound $z_n < I(z_0, z_1, z_2) / \beta$ for all $n \ge 0$ (simultaneously
     refuting the erroneous claim of Zeraoulia & Salas 2021/2022 that Conjecture 8 fails at $\beta = \gamma$).
   - ($\Rightarrow$, $\beta = 0 < \gamma$): Explicit open-box trapping region
     $U = (m/2, m) \times (R, 2R) \times (m/2, m)$ in which $z_{2k} \le m$ and $z_{2k+1} > 2^k R \to +\infty$,
     and $F^n(U) \cap U = \emptyset$ for all $n \ge 2$.
   - ($\Rightarrow$, $0 < \beta < \gamma$): Explicit open-box trapping region around $c = \sqrt{\beta\gamma}$
     with monotone envelopes $\lambda_k = \lambda - (\lambda - \lambda_0) q^{-k}$ ($q = \sqrt{\gamma/\beta}/\lambda > 1$)
     in which $c/\lambda_k < z_{2k} < c\lambda_k$ and $z_{2k+1} > R_0 q^k \to +\infty$,
     and $F^n(U) \cap U = \emptyset$ for all $n \ge N_0$.
   - ($\Rightarrow$, $0 \le \gamma < \beta$): Unified proof covering BOTH $\gamma = 0 < \beta$ and
     $0 < \gamma < \beta$ via:
     (a) the 3-line Persistence Lemma $z_k \ge \beta^3 / M^2$ for every positive solution bounded by $M$,
     (b) exact Lebesgue measure preservation of the log-coordinate map $G = S \circ P$ on $\mathbb{R}^3$
         proved directly by Fubini/Tonelli translation and reflection invariance (zero Jacobian theorem needed),
     (c) time-reversal conjugation of $G^{-1}$ to the $(\gamma, \beta)$-map producing a wandering open box
         $V \subset \mathbb{R}^3$ of positive finite volume, yielding a Poincaré-recurrence measure contradiction.

2. **`conjecture2_k1` (Bonus — Resolution of Conjecture 2 at $k = 1$):**
   For every $\alpha > 0$, every positive solution of $z_{n+2} = \frac{\alpha}{1 + z_n}$ converges
   globally at geometric rate $q^{\lfloor n/4 \rfloor}$ to the unique positive equilibrium
   $x_* = \frac{\sqrt{1 + 4\alpha} - 1}{2}$ (a period-4 solution).

3. **`conjecture3_diagonal` (Bonus — Resolution of the Diagonal Family $l = k$ of Conjecture 3):**
   For every $\alpha > 0$ and every $k \in \mathbb{N}$, every positive solution of
   $z_{n+k+1} = \frac{\alpha}{1 + z_n^2}$ converges to a (not necessarily prime) period-$(2k + 2)$
   positive solution.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RationalBoundednessConjecture8

/-! ## Section 1: Positive Solutions of Equation (12) and Forward Orbit Construction -/

/-- A positive solution of Ladas–Lugo–Palladino Eq. (12):
`z (n + 3) = (α + β * z (n + 2) + γ * z (n + 1)) / z n` with `z n > 0` for all `n`. -/
def IsPosSol (α β γ : ℝ) (z : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < z n) ∧ ∀ n : ℕ, z (n + 3) = (α + β * z (n + 2) + γ * z (n + 1)) / z n

/-- Boundedness of a positive sequence (equivalent to `Bornology.IsBounded (Set.range z)`). -/
def IsPosBounded (z : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ n : ℕ, z n ≤ M

/-- 3D forward state map `F(u, v, w) = (v, w, (α + β w + γ v) / u)` for Eq. (12). -/
noncomputable def stepF (α β γ : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun p => (p.2.1, p.2.2, (α + β * p.2.2 + γ * p.2.1) / p.1)

/-- The sequence extracted from iterating `stepF α β γ` from initial triple `(u, v, w)`. -/
noncomputable def orbitSeq (α β γ u v w : ℝ) (n : ℕ) : ℝ :=
  ((stepF α β γ)^[n] (u, v, w)).1

lemma stepF_iter_coords (α β γ u v w : ℝ) (n : ℕ) :
    (stepF α β γ)^[n] (u, v, w) =
      (orbitSeq α β γ u v w n, orbitSeq α β γ u v w (n + 1), orbitSeq α β γ u v w (n + 2)) := by
  have h1 : ∀ m : ℕ, ((stepF α β γ)^[m] (u, v, w)).2.1 = orbitSeq α β γ u v w (m + 1) := by
    intro m
    change ((stepF α β γ)^[m] (u, v, w)).2.1 = ((stepF α β γ)^[m + 1] (u, v, w)).1
    rw [Function.iterate_succ_apply']
    rfl
  have h2 : ∀ m : ℕ, ((stepF α β γ)^[m] (u, v, w)).2.2 = orbitSeq α β γ u v w (m + 2) := by
    intro m
    change ((stepF α β γ)^[m] (u, v, w)).2.2 = ((stepF α β γ)^[(m + 1) + 1] (u, v, w)).1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rfl
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact h1 n
  · exact h2 n

lemma orbitSeq_zero (α β γ u v w : ℝ) : orbitSeq α β γ u v w 0 = u := rfl
lemma orbitSeq_one (α β γ u v w : ℝ) : orbitSeq α β γ u v w 1 = v := rfl
lemma orbitSeq_two (α β γ u v w : ℝ) : orbitSeq α β γ u v w 2 = w := rfl

lemma orbitSeq_recurrence (α β γ u v w : ℝ) (n : ℕ) :
    orbitSeq α β γ u v w (n + 3) =
      (α + β * orbitSeq α β γ u v w (n + 2) + γ * orbitSeq α β γ u v w (n + 1)) /
        orbitSeq α β γ u v w n := by
  have h3 : orbitSeq α β γ u v w (n + 3) = ((stepF α β γ)^[n + 1] (u, v, w)).2.2 := by
    change ((stepF α β γ)^[(n + 2) + 1] (u, v, w)).1 = _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rfl
  rw [h3, Function.iterate_succ_apply', stepF_iter_coords]
  rfl

lemma orbitSeq_isPosSol {α β γ u v w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsum : 0 < α + β + γ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    IsPosSol α β γ (orbitSeq α β γ u v w) := by
  refine ⟨?_, orbitSeq_recurrence α β γ u v w⟩
  have h3pos : ∀ n : ℕ,
      0 < orbitSeq α β γ u v w n ∧
      0 < orbitSeq α β γ u v w (n + 1) ∧
      0 < orbitSeq α β γ u v w (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨hu, hv, hw⟩
    | succ n ih =>
      rcases ih with ⟨h0, h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      rw [orbitSeq_recurrence]
      refine div_pos ?_ h0
      have hmin : 0 < min 1 (min (orbitSeq α β γ u v w (n + 2)) (orbitSeq α β γ u v w (n + 1))) :=
        lt_min zero_lt_one (lt_min h2 h1)
      have hle1 : min 1 (min (orbitSeq α β γ u v w (n + 2)) (orbitSeq α β γ u v w (n + 1))) ≤ 1 :=
        min_le_left _ _
      have hle2 : min 1 (min (orbitSeq α β γ u v w (n + 2)) (orbitSeq α β γ u v w (n + 1))) ≤
          orbitSeq α β γ u v w (n + 2) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hle3 : min 1 (min (orbitSeq α β γ u v w (n + 2)) (orbitSeq α β γ u v w (n + 1))) ≤
          orbitSeq α β γ u v w (n + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
      set m := min 1 (min (orbitSeq α β γ u v w (n + 2)) (orbitSeq α β γ u v w (n + 1)))
      have hprod : 0 < m * (α + β + γ) := mul_pos hmin hsum
      nlinarith
  exact fun n => (h3pos n).1

/-! ## Section 2: Sufficiency (`β = γ`) via Exact Period-6 and Exact Lyness Invariant -/

/-- Exact Lyness-type invariant for `β = γ > 0`:
`I(u, v, w) = (β + u)(β + v)(β + w)(α + β(u + v + w)) / (u v w)`. -/
noncomputable def lynessInv (α β u v w : ℝ) : ℝ :=
  (β + u) * (β + v) * (β + w) * (α + β * (u + v + w)) / (u * v * w)

/-- Exact algebraic invariance of `lynessInv` along one step of Eq. (12) when `β = γ`. -/
lemma lynessInv_step {α β u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : (α + β * w + β * v) / u ≠ 0) :
    lynessInv α β v w ((α + β * w + β * v) / u) = lynessInv α β u v w := by
  set x : ℝ := (α + β * w + β * v) / u
  have hux : u * x = α + β * w + β * v := mul_div_cancel₀ _ hu
  have hbx : β + x = (α + β * (u + v + w)) / u := by
    field_simp [hu]
    linarith
  have hsum : α + β * (v + w + x) = x * (β + u) := by
    calc α + β * (v + w + x) = (α + β * w + β * v) + β * x := by ring
      _ = u * x + β * x := by rw [hux]
      _ = x * (β + u) := by ring
  dsimp [lynessInv]
  rw [hbx, hsum]
  field_simp [hu, hv, hw, hx]

/-- Global upper bound from `lynessInv` when `α ≥ 0, β > 0`: `u < lynessInv α β u v w / β`. -/
lemma fst_lt_lynessInv_div {α β u v w : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    u < lynessInv α β u v w / β := by
  dsimp [lynessInv]
  rw [lt_div_iff₀ hβ, lt_div_iff₀ (mul_pos (mul_pos hu hv) hw)]
  have h1 : u < β + u := by linarith
  have h2 : v < β + v := by linarith
  have h3 : w < β + w := by linarith
  have h4 : β * u < α + β * (u + v + w) := by nlinarith
  have hp1 : u * v < (β + u) * (β + v) := mul_lt_mul'' h1 h2 hu.le hv.le
  have hp2 : u * v * w < (β + u) * (β + v) * (β + w) :=
    mul_lt_mul'' hp1 h3 (mul_pos hu hv).le hw.le
  have hp3 : u * v * w * (β * u) <
      (β + u) * (β + v) * (β + w) * (α + β * (u + v + w)) :=
    mul_lt_mul'' hp2 h4 (mul_pos (mul_pos hu hv) hw).le (mul_pos hβ hu).le
  linarith

/-- **Sufficiency (`β = γ`):** Every positive solution of Eq. (12) is bounded whenever `β = γ ≥ 0`. -/
theorem bounded_of_eq {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {z : ℕ → ℝ}
    (hz : IsPosSol α β β z) : IsPosBounded z := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · -- Case `β = γ = 0`: either `α = 0` (vacuous) or `α > 0` (exact period 6!).
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · exfalso
      have h3 := hz.2 0
      simp only [zero_mul, add_zero, zero_div] at h3
      linarith [hz.1 3]
    · have hper6 : ∀ n : ℕ, z (n + 6) = z n := fun n => by
        have h1 := hz.2 (n + 3)
        have h2 := hz.2 n
        simp only [zero_mul, add_zero] at h1 h2
        rw [h1, h2]
        field_simp [hα_pos.ne', (hz.1 n).ne']
      have hmod : ∀ n : ℕ, z n = z (n % 6) := by
        intro n
        have hdiv : ∀ q r : ℕ, z (6 * q + r) = z r := by
          intro q r
          induction q with
          | zero => simp
          | succ q ih =>
            rw [show 6 * (q + 1) + r = (6 * q + r) + 6 by omega, hper6, ih]
        have heq := hdiv (n / 6) (n % 6)
        rwa [Nat.div_add_mod] at heq
      refine ⟨max (max (z 0) (z 1)) (max (max (z 2) (z 3)) (max (z 4) (z 5))), fun n => ?_⟩
      rw [hmod n]
      have hlt : n % 6 < 6 := Nat.mod_lt n (by norm_num)
      interval_cases (n % 6)
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · -- Case `β = γ > 0`: exact Lyness invariant!
    have hinv : ∀ n : ℕ, lynessInv α β (z n) (z (n + 1)) (z (n + 2)) =
        lynessInv α β (z 0) (z 1) (z 2) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih, hz.2 n]
        exact lynessInv_step (hz.1 n).ne' (hz.1 (n + 1)).ne' (hz.1 (n + 2)).ne'
          (by rw [← hz.2 n]; exact (hz.1 (n + 3)).ne')
    refine ⟨lynessInv α β (z 0) (z 1) (z 2) / β, fun n => ?_⟩
    rw [← hinv n]
    exact (fst_lt_lynessInv_div hα hβ_pos (hz.1 n) (hz.1 (n + 1)) (hz.1 (n + 2))).le

/-! ## Section 3: Open-Box Escaping Trapping Regions for `0 ≤ β < γ` -/

/-- A non-empty open box `Ioo a₁ b₁ ×ˢ (Ioo a₂ b₂ ×ˢ Ioo a₃ b₃)` inside `(0, ∞)^3`
whose every forward orbit under `stepF α β γ` is unbounded AND leaves the box permanently
from step `N₀` onward. -/
structure EscapingBox (α β γ : ℝ) where
  a₁ : ℝ
  b₁ : ℝ
  a₂ : ℝ
  b₂ : ℝ
  a₃ : ℝ
  b₃ : ℝ
  ha₁ : 0 < a₁
  hab₁ : a₁ < b₁
  ha₂ : 0 < a₂
  hab₂ : a₂ < b₂
  ha₃ : 0 < a₃
  hab₃ : a₃ < b₃
  N₀ : ℕ
  hN₀ : 1 ≤ N₀
  unbounded : ∀ u v w, u ∈ Ioo a₁ b₁ → v ∈ Ioo a₂ b₂ → w ∈ Ioo a₃ b₃ →
    ¬ IsPosBounded (orbitSeq α β γ u v w)
  disjoint_iter : ∀ n ≥ N₀, ∀ u v w,
    u ∈ Ioo a₁ b₁ → v ∈ Ioo a₂ b₂ → w ∈ Ioo a₃ b₃ →
    (stepF α β γ)^[n] (u, v, w) ∉ Ioo a₁ b₁ ×ˢ (Ioo a₂ b₂ ×ˢ Ioo a₃ b₃)

/-- **Case `β = 0 < γ`:** 5-line open-box trapping region `U = (m/2, m) × (R, 2R) × (m/2, m)`! -/
noncomputable def escapingBox_beta_zero {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ) :
    EscapingBox α 0 γ := by
  let m : ℝ := min 1 (γ / 2)
  have hm_pos : 0 < m := lt_min zero_lt_one (by linarith)
  have hm_le1 : m ≤ 1 := min_le_left _ _
  have hm_le_halfγ : m ≤ γ / 2 := min_le_right _ _
  let R : ℝ := max (2 * m + 1) (2 * (α + γ) / m)
  have hR_gt_2m : 2 * m < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  have hR_ge : 2 * (α + γ) / m ≤ R := le_max_right _ _
  have hbound : ∀ u v w, u ∈ Ioo (m / 2) m → v ∈ Ioo R (2 * R) → w ∈ Ioo (m / 2) m →
      ∀ k : ℕ,
        orbitSeq α 0 γ u v w (2 * k) < m ∧
        (2 : ℝ) ^ k * R < orbitSeq α 0 γ u v w (2 * k + 1) ∧
        orbitSeq α 0 γ u v w (2 * k + 2) < m := by
    intro u v w ⟨hu1, hu2⟩ ⟨hv1, _⟩ ⟨hw1, hw2⟩ k
    have hpos_sol := orbitSeq_isPosSol (u := u) (v := v) (w := w) hα le_rfl hγ.le (by linarith)
      (by linarith) (by linarith) (by linarith)
    induction k with
    | zero =>
      simpa [orbitSeq_zero, orbitSeq_one, orbitSeq_two] using ⟨hu2, hv1, hw2⟩
    | succ k ih =>
      rcases ih with ⟨h2k, h2k1, h2k2⟩
      have h2k_pos : 0 < orbitSeq α 0 γ u v w (2 * k) := hpos_sol.1 (2 * k)
      have h2k1_pos : 0 < orbitSeq α 0 γ u v w (2 * k + 1) := hpos_sol.1 (2 * k + 1)
      have h2k2_pos : 0 < orbitSeq α 0 γ u v w (2 * k + 2) := hpos_sol.1 (2 * k + 2)
      have h3 : (2 : ℝ) ^ (k + 1) * R < orbitSeq α 0 γ u v w (2 * k + 3) := by
        rw [show 2 * k + 3 = (2 * k) + 3 by omega, orbitSeq_recurrence, zero_mul, add_zero]
        rw [lt_div_iff₀ h2k_pos]
        have hstep : 2 * orbitSeq α 0 γ u v w (2 * k) * orbitSeq α 0 γ u v w (2 * k + 1) <
            γ * orbitSeq α 0 γ u v w (2 * k + 1) := by
          have h2m : 2 * orbitSeq α 0 γ u v w (2 * k) < γ := by linarith
          exact mul_lt_mul_of_pos_right h2m h2k1_pos
        have hpow : (2 : ℝ) ^ (k + 1) * R * orbitSeq α 0 γ u v w (2 * k) <
            2 * orbitSeq α 0 γ u v w (2 * k) * orbitSeq α 0 γ u v w (2 * k + 1) := by
          rw [pow_succ']
          nlinarith
        linarith
      have h4 : orbitSeq α 0 γ u v w (2 * k + 4) < m := by
        rw [show 2 * k + 4 = (2 * k + 1) + 3 by omega, orbitSeq_recurrence, zero_mul, add_zero]
        rw [div_lt_iff₀ h2k1_pos]
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hR_le_z : R < orbitSeq α 0 γ u v w (2 * k + 1) := by nlinarith
        have hnum : α + γ * orbitSeq α 0 γ u v w (2 * k + 2) < α + γ := by nlinarith
        have hRm : 2 * (α + γ) ≤ m * R := by
          have := (div_le_iff₀ hm_pos).1 hR_ge
          linarith
        nlinarith
      exact ⟨h2k2, by simpa [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using h3,
        by simpa [show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using h4⟩
  refine
    { a₁ := m / 2, b₁ := m, a₂ := R, b₂ := 2 * R, a₃ := m / 2, b₃ := m
      ha₁ := by linarith, hab₁ := by linarith
      ha₂ := hR_pos, hab₂ := by linarith
      ha₃ := by linarith, hab₃ := by linarith
      N₀ := 2, hN₀ := by omega
      unbounded := fun u v w hu hv hw ⟨M, hM⟩ => ?_
      disjoint_iter := fun n hn u v w hu hv hw hmem => ?_ }
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < R / (max M 0 + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hgt : M < (2 : ℝ) ^ k * R := by
      have h2k : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      rw [h2k, lt_div_iff₀ (by positivity)] at hk
      have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have h1 : max M 0 + 1 < (2 : ℝ) ^ k * R := by
        have := mul_lt_mul_of_pos_left hk hpos2k
        rw [← mul_assoc, mul_inv_cancel₀ hpos2k.ne', one_mul] at this
        exact this
      linarith [le_max_left M 0]
    linarith [(hbound u v w hu hv hw k).2.1, hM (2 * k + 1)]
  · rw [stepF_iter_coords] at hmem
    rcases hmem with ⟨h1, h2, _⟩
    have hodd : ∀ k ≥ 1, 2 * R < orbitSeq α 0 γ u v w (2 * k + 1) := fun k hk => by
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have := (hbound u v w hu hv hw k).2.1
      nlinarith
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 1 ≤ k := by omega
      have hgt := hodd k hk
      rw [show k + k + 1 = 2 * k + 1 by omega] at h2
      linarith [h2.2]
    · have hk : 1 ≤ k := by omega
      have hgt := hodd k hk
      linarith [h1.2]

/-- Extracted algebraic induction step for `escapingBox_beta_pos` (keeps Lean elaboration fast and clean). -/
private lemma escapingBox_beta_pos_step
    {α β γ c lam lam0 q K R₀ lk lk1 lk2 z0 z1 z2 z3 z4 : ℝ} {k : ℕ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (hc_pos : 0 < c) (hc_sq : c ^ 2 = β * γ)
    (hlam_gt1 : 1 < lam) (hq_pos : 0 < q) (hq_mul : q * (c * lam) = γ)
    (hK_def : K = α + γ * (c * lam) + β * (α + β * (c * lam)) / (c / lam)) (hK_pos : 0 < K)
    (hR₀_pos : 0 < R₀) (hKR : K < R₀ * (c * (lam - lam0) * (1 - q⁻¹ ^ 2)))
    (hlk_pos : 0 < lk) (hlk_lt : lk < lam) (hlk1_lt : lk1 < lam) (hlk_lt2 : lk < lk2)
    (hdiff2 : lk2 - lk = (lam - lam0) * (1 - q⁻¹ ^ 2) * q⁻¹ ^ k)
    (hz0_pos : 0 < z0) (hz1_pos : 0 < z1) (hz2_pos : 0 < z2)
    (hz3_eq : z3 = (α + β * z2 + γ * z1) / z0)
    (hz4_eq : z4 = (α + β * z3 + γ * z2) / z1)
    (h2k_lo : c / lk < z0) (h2k_hi : z0 < c * lk)
    (h2k1_lo : R₀ * q ^ k < z1) (h2k2_hi : z2 < c * lk1) :
    R₀ * q ^ (k + 1) < z3 ∧ c / lk2 < z4 ∧ z4 < c * lk2 := by
  -- Step 1: Lower bound `z3 > R₀ * q ^ (k + 1)`
  have hz3_lo : R₀ * q ^ (k + 1) < z3 := by
    rw [hz3_eq, lt_div_iff₀ hz0_pos]
    have hz0_lt : z0 < c * lam := lt_trans h2k_hi (mul_lt_mul_of_pos_left hlk_lt hc_pos)
    have h1 : q * z0 < γ := by
      have := mul_lt_mul_of_pos_left hz0_lt hq_pos
      linarith
    have h2 : (R₀ * q ^ (k + 1)) * z0 < q * z0 * z1 := by
      have hmul := mul_lt_mul_of_pos_left h2k1_lo (mul_pos hq_pos hz0_pos)
      calc (R₀ * q ^ (k + 1)) * z0 = q * z0 * (R₀ * q ^ k) := by rw [pow_succ]; ring
        _ < q * z0 * z1 := hmul
    have h3 : q * z0 * z1 < γ * z1 := mul_lt_mul_of_pos_right h1 hz1_pos
    have hβz2 : 0 < β * z2 := mul_pos hβ hz2_pos
    linarith
  -- Step 2: Algebraic decomposition `z4 = c^2 / z0 + E / z1` with `0 < E < K`
  let E : ℝ := α + γ * z2 + β * (α + β * z2) / z0
  have hE_pos : 0 < E := by
    have h1 : 0 < γ * z2 := mul_pos hγ hz2_pos
    have h2 : 0 ≤ β * (α + β * z2) / z0 := by positivity
    dsimp [E]; linarith
  have hz4_decomp : z4 = c ^ 2 / z0 + E / z1 := by
    rw [hz4_eq, hz3_eq]
    dsimp [E]
    rw [hc_sq]
    field_simp [hz0_pos.ne', hz1_pos.ne']
    ring
  have hE_lt_K : E < K := by
    have hz2_lt : z2 < c * lam := lt_trans h2k2_hi (mul_lt_mul_of_pos_left hlk1_lt hc_pos)
    have hz0_gt : c / lam < z0 :=
      lt_trans (div_lt_div_of_pos_left hc_pos hlk_pos hlk_lt) h2k_lo
    have hterm1 : γ * z2 < γ * (c * lam) := mul_lt_mul_of_pos_left hz2_lt hγ
    have hterm2 : β * (α + β * z2) / z0 < β * (α + β * (c * lam)) / (c / lam) := by
      have hnum_lt : β * (α + β * z2) < β * (α + β * (c * lam)) := by
        have hβz : β * z2 < β * (c * lam) := mul_lt_mul_of_pos_left hz2_lt hβ
        exact mul_lt_mul_of_pos_left (by linarith) hβ
      have hden_pos : 0 < c / lam := div_pos hc_pos (by linarith)
      have hnum_nn : 0 ≤ β * (α + β * (c * lam)) := by positivity
      exact lt_of_lt_of_le (div_lt_div_of_pos_right hnum_lt hz0_pos)
        (div_le_div_of_nonneg_left hnum_nn hden_pos hz0_gt.le)
    rw [hK_def]; dsimp [E]; linarith
  -- Step 3: Lower and upper bounds on `z4`
  have hz4_lo : c / lk2 < z4 := by
    rw [hz4_decomp]
    have h1 : c / lk < c ^ 2 / z0 := by
      rw [div_lt_div_iff₀ hlk_pos hz0_pos]
      calc c * z0 < c * (c * lk) := mul_lt_mul_of_pos_left h2k_hi hc_pos
        _ = c ^ 2 * lk := by ring
    have h2 : c / lk2 < c / lk := div_lt_div_of_pos_left hc_pos hlk_pos hlk_lt2
    have h3 : 0 < E / z1 := div_pos hE_pos hz1_pos
    linarith
  have hz4_hi : z4 < c * lk2 := by
    rw [hz4_decomp]
    have h1 : c ^ 2 / z0 < c * lk := by
      rw [div_lt_iff₀ hz0_pos]
      have hmul : c < z0 * lk := by
        have := (div_lt_iff₀ hlk_pos).1 h2k_lo
        linarith
      calc c ^ 2 = c * c := sq c
        _ < c * (z0 * lk) := mul_lt_mul_of_pos_left hmul hc_pos
        _ = c * lk * z0 := by ring
    have h2 : E / z1 < K / (R₀ * q ^ k) := by
      calc E / z1 < K / z1 := div_lt_div_of_pos_right hE_lt_K hz1_pos
        _ < K / (R₀ * q ^ k) :=
            div_lt_div_of_pos_left hK_pos (mul_pos hR₀_pos (pow_pos hq_pos k)) h2k1_lo
    have h3 : K / (R₀ * q ^ k) < c * (lk2 - lk) := by
      rw [hdiff2, div_lt_iff₀ (mul_pos hR₀_pos (pow_pos hq_pos k))]
      have hcancel : q⁻¹ ^ k * q ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hq_pos.ne', one_pow]
      calc K < R₀ * (c * (lam - lam0) * (1 - q⁻¹ ^ 2)) := hKR
        _ = R₀ * (c * (lam - lam0) * (1 - q⁻¹ ^ 2)) * (q⁻¹ ^ k * q ^ k) := by rw [hcancel, mul_one]
        _ = c * ((lam - lam0) * (1 - q⁻¹ ^ 2) * q⁻¹ ^ k) * (R₀ * q ^ k) := by ring
    linarith
  exact ⟨hz3_lo, hz4_lo, hz4_hi⟩

/-- **Case `0 < β < γ`:** Open-box trapping region around `c = √(βγ)` with monotone envelopes
`λ_k = λ - (λ - λ₀) q⁻ᵏ` (`q = √(γ/β) / λ > 1`)! -/
noncomputable def escapingBox_beta_pos {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hβγ : β < γ) :
    EscapingBox α β γ := by
  have hγ : 0 < γ := lt_trans hβ hβγ
  let c : ℝ := Real.sqrt (β * γ)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (mul_pos hβ hγ)
  have hc_sq : c ^ 2 = β * γ := Real.sq_sqrt (mul_pos hβ hγ).le
  let ρ : ℝ := γ / c
  have hρ_gt1 : 1 < ρ := by
    dsimp [ρ]
    rw [one_lt_div hc_pos]
    have hsq : c ^ 2 < γ ^ 2 := by rw [hc_sq]; nlinarith
    nlinarith [hc_pos, hγ]
  let lam : ℝ := (1 + ρ) / 2
  have hlam_gt1 : 1 < lam := by dsimp [lam]; linarith
  have hlam_lt_ρ : lam < ρ := by dsimp [lam]; linarith
  let lam0 : ℝ := (1 + lam) / 2
  have hlam0_gt1 : 1 < lam0 := by dsimp [lam0]; linarith
  have hlam0_lt : lam0 < lam := by dsimp [lam0]; linarith
  let q : ℝ := γ / (c * lam)
  have hq_gt1 : 1 < q := by
    dsimp [q]
    rw [one_lt_div (mul_pos hc_pos (by linarith))]
    have h1 : lam * c < ρ * c := mul_lt_mul_of_pos_right hlam_lt_ρ hc_pos
    have hρc : ρ * c = γ := div_mul_cancel₀ γ hc_pos.ne'
    linarith
  have hq_pos : 0 < q := by linarith
  have hq_mul : q * (c * lam) = γ := div_mul_cancel₀ γ (mul_pos hc_pos (by linarith)).ne'
  let lamSeq : ℕ → ℝ := fun k => lam - (lam - lam0) * q⁻¹ ^ k
  have hlamSeq_0 : lamSeq 0 = lam0 := by dsimp [lamSeq]; ring
  have hlamSeq_ge : ∀ k : ℕ, lam0 ≤ lamSeq k := fun k => by
    dsimp [lamSeq]
    have hinv_le1 : q⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.2 hq_pos.le) (inv_le_one_of_one_le₀ hq_gt1.le)
    nlinarith
  have hlamSeq_lt : ∀ k : ℕ, lamSeq k < lam := fun k => by
    dsimp [lamSeq]
    have hpos : 0 < (lam - lam0) * q⁻¹ ^ k := mul_pos (by linarith) (pow_pos (inv_pos.2 hq_pos) k)
    linarith
  have hlamSeq_mono : ∀ k : ℕ, lamSeq k < lamSeq (k + 1) := fun k => by
    dsimp [lamSeq]
    have hlt : q⁻¹ ^ (k + 1) < q⁻¹ ^ k := by
      rw [pow_succ]
      have hinv_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
      nlinarith [pow_pos (inv_pos.2 hq_pos) k]
    nlinarith
  have hlamSeq_diff2 : ∀ k : ℕ,
      lamSeq (k + 2) - lamSeq k = (lam - lam0) * (1 - q⁻¹ ^ 2) * q⁻¹ ^ k := fun k => by
    dsimp [lamSeq]
    rw [pow_add]
    ring
  have hstep_pos : 0 < c * (lam - lam0) * (1 - q⁻¹ ^ 2) := by
    have hinv_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
    have hinv2_lt1 : q⁻¹ ^ 2 < 1 := by nlinarith [inv_pos.2 hq_pos]
    exact mul_pos (mul_pos hc_pos (by linarith)) (by linarith)
  let K : ℝ := α + γ * (c * lam) + β * (α + β * (c * lam)) / (c / lam)
  have hK_pos : 0 < K := by
    have h1 : 0 < γ * (c * lam) := mul_pos hγ (mul_pos hc_pos (by linarith))
    have h2 : 0 ≤ β * (α + β * (c * lam)) / (c / lam) := by positivity
    dsimp [K]; linarith
  let R₀ : ℝ := max (c * lam + 1) (K / (c * (lam - lam0) * (1 - q⁻¹ ^ 2)) + 1)
  have hR₀_gt_clam : c * lam < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR₀_pos : 0 < R₀ := lt_trans (mul_pos hc_pos (by linarith)) hR₀_gt_clam
  have hR₀_gt_K : K / (c * (lam - lam0) * (1 - q⁻¹ ^ 2)) < R₀ :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hKR : K < R₀ * (c * (lam - lam0) * (1 - q⁻¹ ^ 2)) := by
    have := (div_lt_iff₀ hstep_pos).1 hR₀_gt_K
    linarith
  -- Main inductive trapping estimate on the open box `(c/lam0, c*lam0) × (R₀, 2R₀) × (c/lam0, c*lam0)`:
  have hbound : ∀ u v w,
      u ∈ Ioo (c / lam0) (c * lam0) → v ∈ Ioo R₀ (2 * R₀) → w ∈ Ioo (c / lam0) (c * lam0) →
      ∀ k : ℕ,
        (c / lamSeq k < orbitSeq α β γ u v w (2 * k) ∧
         orbitSeq α β γ u v w (2 * k) < c * lamSeq k) ∧
        R₀ * q ^ k < orbitSeq α β γ u v w (2 * k + 1) ∧
        (c / lamSeq (k + 1) < orbitSeq α β γ u v w (2 * k + 2) ∧
         orbitSeq α β γ u v w (2 * k + 2) < c * lamSeq (k + 1)) := by
    intro u v w ⟨hu1, hu2⟩ ⟨hv1, _⟩ ⟨hw1, hw2⟩ k
    have hpos_sol := orbitSeq_isPosSol (u := u) (v := v) (w := w) hα hβ.le hγ.le (by linarith)
      (lt_trans (div_pos hc_pos (by linarith)) hu1) (lt_trans hR₀_pos hv1)
      (lt_trans (div_pos hc_pos (by linarith)) hw1)
    induction k with
    | zero =>
      rw [hlamSeq_0, pow_zero, mul_one]
      have h01 : lam0 < lamSeq 1 := by rw [← hlamSeq_0]; exact hlamSeq_mono 0
      refine ⟨⟨hu1, hu2⟩, hv1, ?_, ?_⟩
      · rw [orbitSeq_two]
        exact lt_trans (div_lt_div_of_pos_left hc_pos (by linarith) h01) hw1
      · rw [orbitSeq_two]
        exact lt_trans hw2 (mul_lt_mul_of_pos_left h01 hc_pos)
    | succ k ih =>
      rcases ih with ⟨⟨h2k_lo, h2k_hi⟩, h2k1_lo, ⟨h2k2_lo, h2k2_hi⟩⟩
      have hstep := escapingBox_beta_pos_step
        (z3 := orbitSeq α β γ u v w (2 * k + 3))
        (z4 := orbitSeq α β γ u v w (2 * k + 4))
        hα hβ hγ hc_pos hc_sq hlam_gt1 hq_pos hq_mul rfl hK_pos hR₀_pos hKR
        (lt_of_lt_of_le (by linarith : 0 < lam0) (hlamSeq_ge k))
        (hlamSeq_lt k) (hlamSeq_lt (k + 1))
        (lt_trans (hlamSeq_mono k) (hlamSeq_mono (k + 1)))
        (hlamSeq_diff2 k)
        (hpos_sol.1 (2 * k)) (hpos_sol.1 (2 * k + 1)) (hpos_sol.1 (2 * k + 2))
        (orbitSeq_recurrence α β γ u v w (2 * k))
        (orbitSeq_recurrence α β γ u v w (2 * k + 1))
        h2k_lo h2k_hi h2k1_lo h2k2_hi
      refine ⟨⟨h2k2_lo, h2k2_hi⟩, ?_, ?_, ?_⟩
      · simpa [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using hstep.1
      · simpa [show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using hstep.2.1
      · simpa [show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using hstep.2.2
  -- Choose `N₁ ≥ 1` with `q ^ N₁ ≥ 2` so `N₀ = 2 * N₁` gives permanent disjointness!
  have hexN₁ : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ (2 : ℝ) ≤ q ^ N₁ := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) (inv_lt_one_of_one_lt₀ hq_gt1)
    refine ⟨max N 1, le_max_right _ _, ?_⟩
    have hqN : (2 : ℝ) < q ^ N := by
      rw [inv_pow, inv_lt_comm₀ (pow_pos hq_pos N) (by norm_num)] at hN
      norm_num at hN; exact hN
    exact le_trans hqN.le (pow_le_pow_right₀ hq_gt1.le (le_max_left N 1))
  let N₁ : ℕ := Classical.choose hexN₁
  have hN₁_spec : 1 ≤ N₁ ∧ (2 : ℝ) ≤ q ^ N₁ := Classical.choose_spec hexN₁
  have hbox_lt : c / lam0 < c * lam0 := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : 1 < lam0 * lam0 := lt_trans hlam0_gt1 (lt_mul_of_one_lt_right (by linarith) hlam0_gt1)
    calc c = c * 1 := (mul_one c).symm
      _ < c * (lam0 * lam0) := mul_lt_mul_of_pos_left h1 hc_pos
      _ = c * lam0 * lam0 := by ring
  refine
    { a₁ := c / lam0, b₁ := c * lam0, a₂ := R₀, b₂ := 2 * R₀, a₃ := c / lam0, b₃ := c * lam0
      ha₁ := div_pos hc_pos (by linarith), hab₁ := hbox_lt
      ha₂ := hR₀_pos, hab₂ := by linarith
      ha₃ := div_pos hc_pos (by linarith), hab₃ := hbox_lt
      N₀ := 2 * N₁, hN₀ := by omega
      unbounded := fun u v w hu hv hw ⟨M, hM⟩ => ?_
      disjoint_iter := fun n hn u v w hu hv hw hmem => ?_ }
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < R₀ / (max M 0 + 1) by positivity)
      (inv_lt_one_of_one_lt₀ hq_gt1)
    have hgt : M < R₀ * q ^ k := by
      rw [inv_pow, lt_div_iff₀ (by positivity)] at hk
      have hposqk : 0 < q ^ k := pow_pos hq_pos k
      have h1 : max M 0 + 1 < R₀ * q ^ k := by
        have := mul_lt_mul_of_pos_left hk hposqk
        rw [← mul_assoc, mul_inv_cancel₀ hposqk.ne', one_mul] at this
        linarith
      linarith [le_max_left M 0]
    linarith [(hbound u v w hu hv hw k).2.1, hM (2 * k + 1)]
  · rw [stepF_iter_coords] at hmem
    rcases hmem with ⟨h1, h2, _⟩
    have hodd : ∀ k ≥ N₁, 2 * R₀ < orbitSeq α β γ u v w (2 * k + 1) := fun k hk => by
      have hqk : (2 : ℝ) ≤ q ^ k := le_trans hN₁_spec.2 (pow_le_pow_right₀ hq_gt1.le hk)
      have hR2 : 2 * R₀ ≤ R₀ * q ^ k := by
        calc 2 * R₀ = R₀ * 2 := mul_comm _ _
          _ ≤ R₀ * q ^ k := mul_le_mul_of_nonneg_left hqk hR₀_pos.le
      exact lt_of_le_of_lt hR2 (hbound u v w hu hv hw k).2.1
    have hclam0_lt : c * lam0 < 2 * R₀ := by
      have : c * lam0 < c * lam := mul_lt_mul_of_pos_left hlam0_lt hc_pos
      linarith
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : N₁ ≤ k := by omega
      have hgt := hodd k hk
      rw [show k + k + 1 = 2 * k + 1 by omega] at h2
      linarith [h2.2]
    · have hk : N₁ ≤ k := by omega
      have hgt := hodd k hk
      linarith [h1.2]

/-- Unified escaping box whenever `0 ≤ β < γ`. -/
noncomputable def escapingBox_of_lt {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβγ : β < γ) :
    EscapingBox α β γ :=
  if h0 : β = 0 then h0 ▸ escapingBox_beta_zero hα (by linarith)
  else escapingBox_beta_pos hα (lt_of_le_of_ne hβ (Ne.symm h0)) hβγ

/-! ## Section 4: Persistence, Log-Coordinate Measure Preservation, and Poincaré Recurrence (`0 ≤ γ < β`) -/

/-- **3-Line Persistence Lemma:** If `β > 0`, `α, γ ≥ 0`, and a positive solution satisfies
`z n ≤ M` for all `n`, then `z k ≥ β ^ 3 / M ^ 2` for ALL `k : ℕ` (even when `α = 0`)! -/
lemma persistence_lower_bound {α β γ M : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    {z : ℕ → ℝ} (hz : IsPosSol α β γ z) (hM : ∀ n : ℕ, z n ≤ M) (k : ℕ) :
    β ^ 3 / M ^ 2 ≤ z k := by
  have hM_pos : 0 < M := lt_of_lt_of_le (hz.1 0) (hM 0)
  have hstep : ∀ n : ℕ, β * z (n + 2) / z n ≤ z (n + 3) := fun n => by
    rw [hz.2 n]
    exact div_le_div_of_nonneg_right (by nlinarith [hz.1 (n + 1)]) (hz.1 n).le
  have h1 := hstep k
  have h2 := hstep (k + 1)
  have h3 := hstep (k + 2)
  have hmul : (β * z (k + 2) / z k) * (β * z (k + 3) / z (k + 1)) * (β * z (k + 4) / z (k + 2)) ≤
      z (k + 3) * z (k + 4) * z (k + 5) := by
    have h12 : (β * z (k + 2) / z k) * (β * z (k + 3) / z (k + 1)) ≤ z (k + 3) * z (k + 4) :=
      mul_le_mul h1 h2 (div_nonneg (mul_nonneg hβ.le (hz.1 (k + 3)).le) (hz.1 (k + 1)).le)
        (hz.1 (k + 3)).le
    exact mul_le_mul h12 h3 (div_nonneg (mul_nonneg hβ.le (hz.1 (k + 4)).le) (hz.1 (k + 2)).le)
      (mul_nonneg (hz.1 (k + 3)).le (hz.1 (k + 4)).le)
  have hcancel : (β * z (k + 2) / z k) * (β * z (k + 3) / z (k + 1)) * (β * z (k + 4) / z (k + 2)) =
      β ^ 3 / (z k * z (k + 1)) * (z (k + 3) * z (k + 4)) := by
    field_simp [(hz.1 k).ne', (hz.1 (k + 1)).ne', (hz.1 (k + 2)).ne']
  rw [hcancel] at hmul
  have hpos34 : 0 < z (k + 3) * z (k + 4) := mul_pos (hz.1 (k + 3)) (hz.1 (k + 4))
  have h5 : β ^ 3 / (z k * z (k + 1)) ≤ z (k + 5) := by
    have : β ^ 3 / (z k * z (k + 1)) * (z (k + 3) * z (k + 4)) ≤
        z (k + 5) * (z (k + 3) * z (k + 4)) := by linarith
    exact le_of_mul_le_mul_right this hpos34
  have hleM : β ^ 3 / (z k * z (k + 1)) ≤ M := le_trans h5 (hM (k + 5))
  have hprod : β ^ 3 ≤ M * (z k * z (k + 1)) := (div_le_iff₀ (mul_pos (hz.1 k) (hz.1 (k + 1)))).1 hleM
  have hprod2 : M * (z k * z (k + 1)) ≤ M ^ 2 * z k := by
    have := mul_le_mul_of_nonneg_left (hM (k + 1)) (mul_pos hM_pos (hz.1 k)).le
    nlinarith
  rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
  linarith

/-- Log-coordinate forward map `G(u, v, w) = (v, w, log(α + β e^w + γ e^v) - u)` on `ℝ^3`. -/
noncomputable def stepG (α β γ : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun p => (p.2.1, p.2.2, Real.log (α + β * Real.exp p.2.2 + γ * Real.exp p.2.1) - p.1)

/-- Exact inverse `G⁻¹(u, v, w) = (log(α + β e^v + γ e^u) - w, u, v)` on `ℝ^3`. -/
noncomputable def stepGInv (α β γ : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun p => (Real.log (α + β * Real.exp p.2.1 + γ * Real.exp p.1) - p.2.2, p.1, p.2.1)

/-- Time-reversal involution `rev(u, v, w) = (w, v, u)` on `ℝ^3`. -/
def rev3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2.2, p.2.1, p.1)

/-- Componentwise exponential `exp3(u, v, w) = (e^u, e^v, e^w)` mapping `ℝ^3 → (0, ∞)^3`. -/
noncomputable def exp3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  fun p => (Real.exp p.1, Real.exp p.2.1, Real.exp p.2.2)

lemma stepGInv_stepG (α β γ : ℝ) (p : ℝ × ℝ × ℝ) : stepGInv α β γ (stepG α β γ p) = p := by
  rcases p with ⟨u, v, w⟩
  simp [stepG, stepGInv]

lemma stepG_stepGInv (α β γ : ℝ) (p : ℝ × ℝ × ℝ) : stepG α β γ (stepGInv α β γ p) = p := by
  rcases p with ⟨u, v, w⟩
  simp [stepG, stepGInv]

lemma rev3_rev3 (p : ℝ × ℝ × ℝ) : rev3 (rev3 p) = p := by
  rcases p with ⟨u, v, w⟩; rfl

lemma rev3_stepGInv_rev3 (α β γ : ℝ) (p : ℝ × ℝ × ℝ) :
    rev3 (stepGInv α β γ (rev3 p)) = stepG α γ β p := by
  rcases p with ⟨u, v, w⟩
  simp [stepG, stepGInv, rev3]
  ring_nf

lemma rev3_stepGInv_iter_rev3 (α β γ : ℝ) (n : ℕ) (p : ℝ × ℝ × ℝ) :
    rev3 ((stepGInv α β γ)^[n] (rev3 p)) = (stepG α γ β)^[n] p := by
  induction n generalizing p with
  | zero => simp [rev3_rev3]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    rw [← rev3_rev3 (stepGInv α β γ (rev3 p)), rev3_stepGInv_rev3]

lemma exp3_stepG {α β γ : ℝ} (hpos : ∀ v w : ℝ, 0 < α + β * Real.exp w + γ * Real.exp v)
    (p : ℝ × ℝ × ℝ) :
    exp3 (stepG α β γ p) = stepF α β γ (exp3 p) := by
  rcases p with ⟨u, v, w⟩
  apply Prod.ext; · rfl
  apply Prod.ext; · rfl
  dsimp [exp3, stepG, stepF]
  rw [Real.exp_sub, Real.exp_log (hpos v w)]

lemma exp3_stepG_iter {α β γ : ℝ} (hpos : ∀ v w : ℝ, 0 < α + β * Real.exp w + γ * Real.exp v)
    (n : ℕ) (p : ℝ × ℝ × ℝ) :
    exp3 ((stepG α β γ)^[n] p) = (stepF α β γ)^[n] (exp3 p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, exp3_stepG hpos]

lemma continuous_stepG {α β γ : ℝ} (hpos : ∀ v w : ℝ, 0 < α + β * Real.exp w + γ * Real.exp v) :
    Continuous (stepG α β γ) := by
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have harg : Continuous (fun p : ℝ × ℝ × ℝ => α + β * Real.exp p.2.2 + γ * Real.exp p.2.1) :=
    (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp h2))).add
      (continuous_const.mul (Real.continuous_exp.comp h1))
  have hlog : Continuous (fun p : ℝ × ℝ × ℝ => Real.log (α + β * Real.exp p.2.2 + γ * Real.exp p.2.1)) :=
    harg.log fun p => (hpos p.2.1 p.2.2).ne'
  exact h1.prodMk (h2.prodMk (hlog.sub continuous_fst))

lemma continuous_stepGInv {α β γ : ℝ} (hpos : ∀ v w : ℝ, 0 < α + β * Real.exp w + γ * Real.exp v) :
    Continuous (stepGInv α β γ) := by
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have harg : Continuous (fun p : ℝ × ℝ × ℝ => α + β * Real.exp p.2.1 + γ * Real.exp p.1) :=
    (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp h1))).add
      (continuous_const.mul (Real.continuous_exp.comp continuous_fst))
  have hlog : Continuous (fun p : ℝ × ℝ × ℝ => Real.log (α + β * Real.exp p.2.1 + γ * Real.exp p.1)) :=
    harg.log fun p => (hpos p.1 p.2.1).ne'
  exact (hlog.sub h2).prodMk (continuous_fst.prodMk h1)

/-- `stepG` packaged as a `MeasurableEquiv` on `ℝ^3`. -/
noncomputable def equivG {α β γ : ℝ} (hpos : ∀ v w : ℝ, 0 < α + β * Real.exp w + γ * Real.exp v) :
    (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) where
  toFun := stepG α β γ
  invFun := stepGInv α β γ
  left_inv := stepGInv_stepG α β γ
  right_inv := stepG_stepGInv α β γ
  measurable_toFun := (continuous_stepG hpos).measurable
  measurable_invFun := (continuous_stepGInv hpos).measurable

/-- **Exact Measure Preservation of `stepG` on `ℝ^3` via Fubini/Tonelli Shear + Reflection (Zero Jacobians!):** -/
theorem measurePreserving_stepG {α β γ : ℝ}
    (_hpos : ∀ v w : ℝ, 0 < α + β * Real.exp w + γ * Real.exp v) :
    MeasurePreserving (stepG α β γ) (volume : Measure (ℝ × ℝ × ℝ)) volume := by
  let P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2.1, p.2.2, -p.1)
  let h : ℝ → ℝ → ℝ := fun x y => Real.log (α + β * Real.exp y + γ * Real.exp x)
  let S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, p.2.2 + h p.1 p.2.1)
  have hP_meas : Measurable P :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst.neg)
  have hS_meas : Measurable S := by
    have h1 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1) := measurable_fst.comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ × ℝ => p.2.2) := measurable_snd.comp measurable_snd
    have hh : Measurable (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1) :=
      Real.measurable_log.comp
        ((measurable_const.add (measurable_const.mul (Real.measurable_exp.comp h1))).add
          (measurable_const.mul (Real.measurable_exp.comp measurable_fst)))
    exact measurable_fst.prodMk (h1.prodMk (h2.add hh))
  have hcomp : stepG α β γ = S ∘ P := by
    funext ⟨u, v, w⟩
    simp [stepG, S, P, h, sub_eq_add_neg, add_comm]
  -- Part 1: `P(u, v, w) = (v, w, -u)` preserves `volume` on `ℝ^3`!
  have hP_mp : MeasurePreserving P (volume : Measure (ℝ × ℝ × ℝ)) volume := by
    refine ⟨hP_meas, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hP_meas hA]
    have hind : ∀ p : ℝ × ℝ × ℝ, (P ⁻¹' A).indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) p =
        A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (P p) := fun p => by
      by_cases hp : P p ∈ A <;> simp [hp]
    have hmeas_ind : Measurable (fun p : ℝ × (ℝ × ℝ) => A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (P p)) :=
      (measurable_const.indicator hA).comp hP_meas
    have hmeas_indA : Measurable (A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞)) :=
      measurable_const.indicator hA
    calc volume (P ⁻¹' A)
        = ∫⁻ p : ℝ × ℝ × ℝ, (P ⁻¹' A).indicator 1 p := (lintegral_indicator_one (hP_meas hA)).symm
      _ = ∫⁻ p : ℝ × ℝ × ℝ, A.indicator 1 (P p) := lintegral_congr hind
      _ = ∫⁻ u : ℝ, ∫⁻ q : ℝ × ℝ, A.indicator 1 (q.1, q.2, -u) :=
          lintegral_prod _ hmeas_ind.aemeasurable
      _ = ∫⁻ q : ℝ × ℝ, ∫⁻ u : ℝ, A.indicator 1 (q.1, q.2, -u) :=
          lintegral_lintegral_swap hmeas_ind.aemeasurable
      _ = ∫⁻ q : ℝ × ℝ, ∫⁻ u : ℝ, A.indicator 1 (q.1, q.2, u) := by
          refine lintegral_congr fun q => ?_
          exact lintegral_neg_eq_self (fun u => A.indicator 1 (q.1, q.2, u))
      _ = ∫⁻ v : ℝ, ∫⁻ w : ℝ, ∫⁻ u : ℝ, A.indicator 1 (v, w, u) := by
          have hm : Measurable (fun q : ℝ × ℝ => ∫⁻ u : ℝ, A.indicator 1 (q.1, q.2, u)) := by
            have hm3 : Measurable (fun r : (ℝ × ℝ) × ℝ => A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (r.1.1, r.1.2, r.2)) :=
              hmeas_indA.comp ((measurable_fst.comp measurable_fst).prodMk
                ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            exact hm3.lintegral_prod_right'
          exact lintegral_prod _ hm.aemeasurable
      _ = ∫⁻ v : ℝ, ∫⁻ r : ℝ × ℝ, A.indicator 1 (v, r.1, r.2) := by
          refine lintegral_congr fun v => ?_
          have hm2 : Measurable (fun r : ℝ × ℝ => A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (v, r.1, r.2)) :=
            hmeas_indA.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
          exact (lintegral_prod _ hm2.aemeasurable).symm
      _ = ∫⁻ p : ℝ × ℝ × ℝ, A.indicator 1 p := (lintegral_prod _ hmeas_indA.aemeasurable).symm
      _ = volume A := lintegral_indicator_one hA
  -- Part 2: `S(x, y, z) = (x, y, z + h x y)` preserves `volume` on `ℝ^3`!
  have hS_mp : MeasurePreserving S (volume : Measure (ℝ × ℝ × ℝ)) volume := by
    refine ⟨hS_meas, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply hS_meas hA]
    have hind : ∀ p : ℝ × ℝ × ℝ, (S ⁻¹' A).indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) p =
        A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (S p) := fun p => by
      by_cases hp : S p ∈ A <;> simp [hp]
    have hmeas_ind : Measurable (fun p : ℝ × (ℝ × ℝ) => A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (S p)) :=
      (measurable_const.indicator hA).comp hS_meas
    have hmeas_indA : Measurable (A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞)) :=
      measurable_const.indicator hA
    calc volume (S ⁻¹' A)
        = ∫⁻ p : ℝ × ℝ × ℝ, (S ⁻¹' A).indicator 1 p := (lintegral_indicator_one (hS_meas hA)).symm
      _ = ∫⁻ p : ℝ × ℝ × ℝ, A.indicator 1 (S p) := lintegral_congr hind
      _ = ∫⁻ x : ℝ, ∫⁻ q : ℝ × ℝ, A.indicator 1 (x, q.1, q.2 + h x q.1) :=
          lintegral_prod _ hmeas_ind.aemeasurable
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, A.indicator 1 (x, y, z + h x y) := by
          refine lintegral_congr fun x => ?_
          have hm2 : Measurable (fun q : ℝ × ℝ => A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (x, q.1, q.2 + h x q.1)) :=
            hmeas_ind.comp (measurable_const.prodMk measurable_id)
          exact lintegral_prod _ hm2.aemeasurable
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, A.indicator 1 (x, y, z) := by
          refine lintegral_congr fun x => lintegral_congr fun y => ?_
          exact lintegral_add_right_eq_self (fun z => A.indicator 1 (x, y, z)) (h x y)
      _ = ∫⁻ x : ℝ, ∫⁻ q : ℝ × ℝ, A.indicator 1 (x, q.1, q.2) := by
          refine lintegral_congr fun x => ?_
          have hm2 : Measurable (fun q : ℝ × ℝ => A.indicator (1 : ℝ × ℝ × ℝ → ℝ≥0∞) (x, q.1, q.2)) :=
            hmeas_indA.comp (measurable_const.prodMk measurable_id)
          exact (lintegral_prod _ hm2.aemeasurable).symm
      _ = ∫⁻ p : ℝ × ℝ × ℝ, A.indicator 1 p := (lintegral_prod _ hmeas_indA.aemeasurable).symm
      _ = volume A := lintegral_indicator_one hA
  rw [hcomp]
  exact hS_mp.comp hP_mp

/-- Constant infinite sum in `ℝ≥0∞` is `⊤` whenever the summand is nonzero. -/
private lemma tsum_const_ennreal_eq_top {c : ℝ≥0∞} (hc : c ≠ 0) :
    (∑' _ : ℕ, c) = ⊤ := by
  by_contra hne
  have hlt : (∑' _ : ℕ, c) < ⊤ := lt_top_iff_ne_top.2 hne
  have hge : ∀ N : ℕ, (N : ℝ≥0∞) * c ≤ ∑' _ : ℕ, c := fun N => by
    calc (N : ℝ≥0∞) * c = ∑ _ ∈ Finset.range N, c := by simp
      _ ≤ ∑' _ : ℕ, c := sum_le_tsum (Finset.range N)
  have hc_lt : c < ⊤ := lt_of_le_of_lt (by simpa using hge 1) hlt
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc hc_lt.ne
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑' _ : ℕ, c).toReal / c.toReal)
  have hN_mul : (∑' _ : ℕ, c).toReal < (N : ℝ) * c.toReal := (div_lt_iff₀ hc_pos).1 hN
  have hle_real : (N : ℝ) * c.toReal ≤ (∑' _ : ℕ, c).toReal := by
    have h1 := ENNReal.toReal_mono hne (hge N)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h1
  linarith

/-- **Necessity for `0 ≤ γ < β` via Persistence + Measure Preservation + Poincaré Recurrence:** -/
theorem exists_unbounded_of_gt {α β γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hγβ : γ < β) :
    ∃ z : ℕ → ℝ, IsPosSol α β γ z ∧ ¬ IsPosBounded z := by
  have hβ : 0 < β := lt_of_le_of_lt hγ hγβ
  have hpos_fwd : ∀ v w : ℝ, 0 < α + β * Real.exp w + γ * Real.exp v := fun v w => by
    have : 0 < β * Real.exp w := mul_pos hβ (Real.exp_pos w)
    have : 0 ≤ γ * Real.exp v := mul_nonneg hγ (Real.exp_pos v).le
    linarith
  have hpos_rev : ∀ v w : ℝ, 0 < α + γ * Real.exp w + β * Real.exp v := fun v w => by
    have : 0 < β * Real.exp v := mul_pos hβ (Real.exp_pos v)
    have : 0 ≤ γ * Real.exp w := mul_nonneg hγ (Real.exp_pos w).le
    linarith
  -- Obtain the open escaping box for the time-reversed parameters `(α, γ, β)` (`γ < β`)!
  let B := escapingBox_of_lt hα hγ hγβ
  -- Log-image of the reversed box: `V = Ioo (log a₃) (log b₃) ×ˢ (Ioo (log a₂) (log b₂) ×ˢ Ioo (log a₁) (log b₁))`!
  let V : Set (ℝ × ℝ × ℝ) :=
    Ioo (Real.log B.a₃) (Real.log B.b₃) ×ˢ
      (Ioo (Real.log B.a₂) (Real.log B.b₂) ×ˢ Ioo (Real.log B.a₁) (Real.log B.b₁))
  have hV_meas : MeasurableSet V :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hV_pos : 0 < (volume : Measure (ℝ × ℝ × ℝ)) V := by
    dsimp [V]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    refine ENNReal.mul_pos ?_ (ENNReal.mul_pos ?_ ?_).ne'
    · exact (ENNReal.ofReal_pos.2 (sub_pos.2 (Real.log_lt_log B.ha₃ B.hab₃))).ne'
    · exact (ENNReal.ofReal_pos.2 (sub_pos.2 (Real.log_lt_log B.ha₂ B.hab₂))).ne'
    · exact (ENNReal.ofReal_pos.2 (sub_pos.2 (Real.log_lt_log B.ha₁ B.hab₁))).ne'
  -- Key wandering property: for all `n ≥ B.N₀`, `stepG^[n] '' V` is disjoint from `V`!
  have hV_wander : ∀ n ≥ B.N₀, Disjoint ((stepG α β γ)^[n] '' V) V := by
    intro n hn
    rw [Set.disjoint_left]
    rintro q ⟨p, hpV, rfl⟩ hqV
    have hinv_eq : (stepGInv α β γ)^[n] ((stepG α β γ)^[n] p) = p := by
      have he := (equivG hpos_fwd).symm_apply_apply
      have : ∀ m : ℕ, ∀ x, (stepGInv α β γ)^[m] ((stepG α β γ)^[m] x) = x := fun m => by
        induction m with
        | zero => intro x; rfl
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply', stepGInv_stepG, ih]
      exact this n p
    have hconj := rev3_stepGInv_iter_rev3 α β γ n (rev3 ((stepG α β γ)^[n] p))
    rw [rev3_rev3, hinv_eq] at hconj
    -- Apply `exp3` to `rev3 p = (stepG α γ β)^[n] (rev3 ((stepG α β γ)^[n] p))`:
    have hexp := congrArg exp3 hconj
    rw [exp3_stepG_iter hpos_rev] at hexp
    -- Both `exp3 (rev3 p)` and `exp3 (rev3 ((stepG α β γ)^[n] p))` lie in the box `B`!
    have hmem_B : ∀ r ∈ V,
        exp3 (rev3 r) ∈ Ioo B.a₁ B.b₁ ×ˢ (Ioo B.a₂ B.b₂ ×ˢ Ioo B.a₃ B.b₃) := by
      rintro ⟨r1, r2, r3⟩ ⟨⟨hr1a, hr1b⟩, ⟨hr2a, hr2b⟩, ⟨hr3a, hr3b⟩⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [exp3, rev3, Real.exp_log B.ha₁] using Real.exp_lt_exp.2 hr3a
      · simpa [exp3, rev3, Real.exp_log (lt_trans B.ha₁ B.hab₁)] using Real.exp_lt_exp.2 hr3b
      · simpa [exp3, rev3, Real.exp_log B.ha₂] using Real.exp_lt_exp.2 hr2a
      · simpa [exp3, rev3, Real.exp_log (lt_trans B.ha₂ B.hab₂)] using Real.exp_lt_exp.2 hr2b
      · simpa [exp3, rev3, Real.exp_log B.ha₃] using Real.exp_lt_exp.2 hr1a
      · simpa [exp3, rev3, Real.exp_log (lt_trans B.ha₃ B.hab₃)] using Real.exp_lt_exp.2 hr1b
    have hqB := hmem_B _ hqV
    have hpB := hmem_B _ hpV
    rw [hexp] at hpB
    rcases hqB with ⟨h1, h2, h3⟩
    exact B.disjoint_iter n hn _ _ _ h1 h2 h3 hpB
  -- Proof by contradiction: suppose every positive solution from `exp3 '' V` is bounded!
  by_contra hall
  push Not at hall
  -- For every `p ∈ V`, `orbitSeq` from `exp3 p` is bounded above by some `M : ℕ`, `M ≥ 1`,
  -- and hence by persistence bounded below by `β ^ 3 / M ^ 2`!
  let Box : ℕ → Set (ℝ × ℝ × ℝ) := fun M =>
    let lo := Real.log (β ^ 3 / ((M + 1 : ℕ) : ℝ) ^ 2)
    let hi := Real.log ((M + 1 : ℕ) : ℝ)
    Icc lo hi ×ˢ (Icc lo hi ×ˢ Icc lo hi)
  let VM : ℕ → Set (ℝ × ℝ × ℝ) := fun M =>
    V ∩ ⋂ n : ℕ, (stepG α β γ)^[n] ⁻¹' Box M
  have hVM_meas : ∀ M : ℕ, MeasurableSet (VM M) := fun M => by
    refine hV_meas.inter (MeasurableSet.iInter fun n => ?_)
    have hBox_meas : MeasurableSet (Box M) :=
      measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
    exact ((continuous_stepG hpos_fwd).iterate n).measurable hBox_meas
  have hV_cover : V ⊆ ⋃ M : ℕ, VM M := by
    intro p hpV
    have hsol : IsPosSol α β γ (orbitSeq α β γ (Real.exp p.1) (Real.exp p.2.1) (Real.exp p.2.2)) :=
      orbitSeq_isPosSol hα hβ.le hγ (by linarith) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    obtain ⟨M₀, hM₀⟩ := hall _ hsol
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (max M₀ 1)
    refine Set.mem_iUnion.2 ⟨M, hpV, Set.mem_iInter.2 fun n => ?_⟩
    have hM_le : ∀ m : ℕ, orbitSeq α β γ (Real.exp p.1) (Real.exp p.2.1) (Real.exp p.2.2) m ≤
        ((M + 1 : ℕ) : ℝ) := fun m => by
      have h1 : M₀ ≤ max M₀ 1 := le_max_left _ _
      have h2 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [hM₀ m]
    have hM_pos : 0 < ((M + 1 : ℕ) : ℝ) := by positivity
    have hlo_pos : 0 < β ^ 3 / ((M + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hcoord := exp3_stepG_iter hpos_fwd n p
    rw [stepF_iter_coords] at hcoord
    have h1 := congrArg Prod.fst hcoord
    have h2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hcoord
    have h3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hcoord
    have hmem_Icc : ∀ x : ℝ, ∀ m : ℕ,
        Real.exp x = orbitSeq α β γ (Real.exp p.1) (Real.exp p.2.1) (Real.exp p.2.2) m →
        x ∈ Icc (Real.log (β ^ 3 / ((M + 1 : ℕ) : ℝ) ^ 2)) (Real.log ((M + 1 : ℕ) : ℝ)) := by
      intro x m hx
      have hpers := persistence_lower_bound hα hβ hγ hsol hM_le m
      have hup := hM_le m
      rw [← hx] at hpers hup
      exact ⟨(Real.log_le_iff_le_exp hlo_pos).2 hpers, (Real.le_log_iff_exp_le hM_pos).2 hup⟩
    exact ⟨hmem_Icc _ n h1, hmem_Icc _ (n + 1) h2, hmem_Icc _ (n + 2) h3⟩
  -- Since `volume V > 0`, some `VM M` has strictly positive measure!
  have hexM : ∃ M : ℕ, (volume : Measure (ℝ × ℝ × ℝ)) (VM M) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h0 : (volume : Measure (ℝ × ℝ × ℝ)) V = 0 :=
      measure_mono_null hV_cover (measure_iUnion_null hall0)
    exact hV_pos.ne' h0
  rcases hexM with ⟨M, hVM_ne0⟩
  -- Define `W k := (stepGInv α β γ)^[k * B.N₀] ⁻¹' (VM M) = (stepG α β γ)^[k * B.N₀] '' (VM M)`!
  let W : ℕ → Set (ℝ × ℝ × ℝ) := fun k => (stepGInv α β γ)^[k * B.N₀] ⁻¹' VM M
  have hinv_iter_fwd : ∀ m : ℕ, ∀ x, (stepGInv α β γ)^[m] ((stepG α β γ)^[m] x) = x := fun m => by
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', stepGInv_stepG, ih]
  have hfwd_iter_inv : ∀ m : ℕ, ∀ x, (stepG α β γ)^[m] ((stepGInv α β γ)^[m] x) = x := fun m => by
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', stepG_stepGInv, ih]
  have hW_eq_img : ∀ k : ℕ, W k = (stepG α β γ)^[k * B.N₀] '' VM M := fun k => by
    ext x
    constructor
    · intro hx; exact ⟨(stepGInv α β γ)^[k * B.N₀] x, hx, hfwd_iter_inv _ x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [W, hinv_iter_fwd] using hy
  have hW_meas : ∀ k : ℕ, MeasurableSet (W k) := fun k =>
    ((continuous_stepGInv hpos_fwd).iterate (k * B.N₀)).measurable (hVM_meas M)
  have hG_mp : MeasurePreserving (equivG hpos_fwd) (volume : Measure (ℝ × ℝ × ℝ)) volume :=
    measurePreserving_stepG hpos_fwd
  have hW_vol : ∀ k : ℕ, (volume : Measure (ℝ × ℝ × ℝ)) (W k) = volume (VM M) := fun k =>
    ((hG_mp.symm).iterate (k * B.N₀)).measure_preimage (hVM_meas M).nullMeasurableSet
  -- Pairwise disjointness of `W k` from `hV_wander`!
  have hW_disj : Pairwise (Function.onFun Disjoint W) := by
    have hlt_disj : ∀ j k : ℕ, j < k → Disjoint (W j) (W k) := by
      intro j k hjk
      rw [hW_eq_img j, hW_eq_img k, Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
      have hsub : k * B.N₀ = j * B.N₀ + (k - j) * B.N₀ := by
        rw [← add_mul, Nat.add_sub_cancel' hjk.le]
      rw [hsub, Function.iterate_add_apply] at heq
      have hinj : (stepG α β γ)^[(k - j) * B.N₀] q = p := by
        have h := congrArg ((stepGInv α β γ)^[j * B.N₀]) heq
        simpa [hinv_iter_fwd] using h
      have hge : B.N₀ ≤ (k - j) * B.N₀ := by
        have : 1 ≤ k - j := by omega
        nlinarith [B.hN₀]
      exact Set.disjoint_left.1 (hV_wander ((k - j) * B.N₀) hge) ⟨q, hq.1, hinj⟩ hp.1
    intro j k hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_disj j k hlt
    · exact (hlt_disj k j hgt).symm
  -- All `W k` lie inside the compact finite-volume box `Box M`!
  have hW_sub : (⋃ k : ℕ, W k) ⊆ Box M := by
    rintro x hx
    rcases Set.mem_iUnion.1 hx with ⟨k, hxk⟩
    rw [hW_eq_img k] at hxk
    rcases hxk with ⟨p, ⟨_, hp_all⟩, rfl⟩
    exact Set.mem_iInter.1 hp_all (k * B.N₀)
  have hBox_lt_top : (volume : Measure (ℝ × ℝ × ℝ)) (Box M) < ⊤ := by
    dsimp [Box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  -- Contradiction: `⊤ = ∑' k, volume (VM M) = volume (⋃ k, W k) ≤ volume (Box M) < ⊤`!
  have htop : (⊤ : ℝ≥0∞) ≤ volume (Box M) := by
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, volume (VM M) := (tsum_const_ennreal_eq_top hVM_ne0).symm
      _ = ∑' k : ℕ, volume (W k) := by simp_rw [hW_vol]
      _ = volume (⋃ k : ℕ, W k) := (measure_iUnion hW_disj hW_meas).symm
      _ ≤ volume (Box M) := measure_mono hW_sub
  exact not_lt_of_ge htop hBox_lt_top

/-! ## Section 5: Complete Resolution of Conjecture 8 -/

/-- **Main Theorem 1 (Complete Resolution of Conjecture 8 of Ladas, Lugo, & Palladino 2012):**
For ALL `α, β, γ ∈ [0, ∞)`, every positive solution of
`z (n + 3) = (α + β * z (n + 2) + γ * z (n + 1)) / z n`
is bounded **if and only if** `β = γ`! -/
theorem conjecture8_iff {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (∀ z : ℕ → ℝ, IsPosSol α β γ z → IsPosBounded z) ↔ β = γ := by
  constructor
  · intro hall
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let B := escapingBox_of_lt hα hβ hlt
      let u := (B.a₁ + B.b₁) / 2
      let v := (B.a₂ + B.b₂) / 2
      let w := (B.a₃ + B.b₃) / 2
      have hu : u ∈ Ioo B.a₁ B.b₁ := ⟨by dsimp [u]; linarith [B.hab₁], by dsimp [u]; linarith [B.hab₁]⟩
      have hv : v ∈ Ioo B.a₂ B.b₂ := ⟨by dsimp [v]; linarith [B.hab₂], by dsimp [v]; linarith [B.hab₂]⟩
      have hw : w ∈ Ioo B.a₃ B.b₃ := ⟨by dsimp [w]; linarith [B.hab₃], by dsimp [w]; linarith [B.hab₃]⟩
      have hsol : IsPosSol α β γ (orbitSeq α β γ u v w) :=
        orbitSeq_isPosSol hα hβ hγ (by linarith)
          (lt_trans B.ha₁ hu.1) (lt_trans B.ha₂ hv.1) (lt_trans B.ha₃ hw.1)
      exact B.unbounded u v w hu hv hw (hall _ hsol)
    · rcases exists_unbounded_of_gt hα hγ hgt with ⟨z, hz, hunb⟩
      exact hunb (hall z hz)
  · rintro rfl z hz
    exact bounded_of_eq hα hβ hz

/-! ## Section 6: Bonus Theorems — Conjecture 2 (`k = 1`) and Diagonal Conjecture 3 (`l = k`) -/

/-- **Bonus Theorem 2 (Resolution of Conjecture 2 at `k = 1` of Ladas–Lugo–Palladino 2012):**
For every `α > 0`, every positive solution of `z (n + 2) = α / (1 + z n)` converges globally
to the unique positive equilibrium `x* = (√(1 + 4α) - 1) / 2` (hence to a period-4 solution). -/
theorem conjecture2_k1 {α : ℝ} (hα : 0 < α) {z : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < z n) (hrec : ∀ n : ℕ, z (n + 2) = α / (1 + z n)) :
    let xStar : ℝ := (Real.sqrt (1 + 4 * α) - 1) / 2
    0 < xStar ∧ xStar = α / (1 + xStar) ∧ Tendsto z atTop (𝓝 xStar) := by
  intro xStar
  have hdisc : 1 < Real.sqrt (1 + 4 * α) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hx_pos : 0 < xStar := by dsimp [xStar]; linarith
  have hx_quad : xStar ^ 2 + xStar = α := by
    have hsq : Real.sqrt (1 + 4 * α) ^ 2 = 1 + 4 * α := Real.sq_sqrt (by linarith)
    dsimp [xStar]; nlinarith
  have hx_eq : xStar = α / (1 + xStar) := by
    rw [eq_div_iff (by linarith : 1 + xStar ≠ 0)]; linarith
  -- Exact two-step contraction: `z (n + 4) - x* = (x*^2 / (1 + α + z n)) * (z n - x*)`!
  let q : ℝ := xStar ^ 2 / (1 + α)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [div_lt_one (by linarith)]; nlinarith
  have hstep4 : ∀ n : ℕ, |z (n + 4) - xStar| ≤ q * |z n - xStar| := by
    intro n
    have hzn : 0 < z n := hpos n
    have h4 : z (n + 4) = α * (1 + z n) / (1 + α + z n) := by
      rw [hrec (n + 2), hrec n]
      field_simp [(by linarith : 1 + z n ≠ 0), (by linarith : 1 + α + z n ≠ 0)]
      ring
    have hdiff : z (n + 4) - xStar = (xStar ^ 2 / (1 + α + z n)) * (z n - xStar) := by
      rw [h4]
      field_simp [(by linarith : 1 + α + z n ≠ 0)]
      nlinarith [hx_quad]
    rw [hdiff, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hx_pos) (by linarith))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact div_le_div_of_nonneg_left (sq_nonneg xStar) (by linarith) (by linarith)
  have hiter4 : ∀ r m : ℕ, |z (4 * m + r) - xStar| ≤ q ^ m * |z r - xStar| := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) + r = (4 * m + r) + 4 by omega, pow_succ', mul_assoc]
      exact le_trans (hstep4 (4 * m + r)) (mul_le_mul_of_nonneg_left ih hq_nn)
  refine ⟨hx_pos, hx_eq, ?_⟩
  let C : ℝ := max (max |z 0 - xStar| |z 1 - xStar|) (max |z 2 - xStar| |z 3 - xStar|)
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hall_le : ∀ n : ℕ, |z n - xStar| ≤ q ^ (n / 4) * C := fun n => by
    have h1 := hiter4 (n % 4) (n / 4)
    rw [Nat.div_add_mod] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq_nn _))
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    interval_cases (n % 4)
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hdiv4_tend : Tendsto (fun n : ℕ => n / 4) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨4 * b, fun n hn => by omega⟩
  have hupper : Tendsto (fun n : ℕ => q ^ (n / 4) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).comp hdiv4_tend).mul_const C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hall_le n) hupper

/-- **Bonus Theorem 3 (Resolution of the Infinite Diagonal Family `l = k` of Conjecture 3 of Ladas–Lugo–Palladino 2012):**
For EVERY `α > 0` and EVERY `k : ℕ`, every positive solution of
`z (n + k + 1) = α / (1 + z n ^ 2)`
converges to a (not necessarily prime) positive period-`(2k + 2)` solution `p` of the same equation
(`∀ n, p (n + (2 * k + 2)) = p n` and `z n - p n → 0`)! -/
theorem conjecture3_diagonal {α : ℝ} (hα : 0 < α) (k : ℕ) {z : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < z n) (hrec : ∀ n : ℕ, z (n + (k + 1)) = α / (1 + z n ^ 2)) :
    ∃ p : ℕ → ℝ,
      (∀ n : ℕ, 0 < p n) ∧
      (∀ n : ℕ, p (n + (k + 1)) = α / (1 + p n ^ 2)) ∧
      (∀ n : ℕ, p (n + (2 * k + 2)) = p n) ∧
      Tendsto (fun n : ℕ => z n - p n) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun x => α / (1 + x ^ 2)
  have hf_cont : Continuous f :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')
  have hf_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → f y ≤ f x := fun hx hxy =>
    div_le_div_of_nonneg_left hα.le (by positivity) (by nlinarith)
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x => div_pos hα (by positivity)
  have hf_le : ∀ x : ℝ, f x ≤ α := fun x => by
    dsimp [f]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg x]
  -- For any starting `x₀ > 0`, the 1D orbit `u m = f^[m] x₀` converges to a 2-cycle `(L₀, f L₀)`!
  have h1D : ∀ x₀ : ℝ, 0 < x₀ →
      ∃ L : ℝ, 0 < L ∧ f (f L) = L ∧
        Tendsto (fun m : ℕ => f^[2 * m] x₀) atTop (𝓝 L) ∧
        Tendsto (fun m : ℕ => f^[2 * m + 1] x₀) atTop (𝓝 (f L)) := by
    intro x₀ hx₀
    have hff_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → f (f x) ≤ f (f y) := fun {x y} hx hxy =>
      hf_anti (hf_pos y).le (hf_anti hx hxy)
    have hf_iter_pos : ∀ m : ℕ, 0 < f^[m] x₀ := fun m => by
      induction m with
      | zero => exact hx₀
      | succ m _ => rw [Function.iterate_succ_apply']; exact hf_pos _
    have hstep2 : ∀ m : ℕ, f^[2 * (m + 1)] x₀ = f (f (f^[2 * m] x₀)) := fun m => by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    have hexL : ∃ L : ℝ, Tendsto (fun m : ℕ => f^[2 * m] x₀) atTop (𝓝 L) := by
      rcases le_total x₀ (f (f x₀)) with hinc | hdec
      · have hmono : Monotone (fun m : ℕ => f^[2 * m] x₀) :=
          monotone_nat_of_le_succ fun m => by
            induction m with
            | zero => simpa using hinc
            | succ m ih =>
              rw [hstep2 (m + 1)]
              conv_lhs => rw [hstep2 m]
              exact hff_mono (hf_iter_pos _).le ih
        have hbdd : BddAbove (Set.range (fun m : ℕ => f^[2 * m] x₀)) :=
          ⟨max x₀ α, by
            rintro _ ⟨m, rfl⟩
            cases m with
            | zero => exact le_max_left _ _
            | succ m =>
              dsimp only
              rw [hstep2 m]
              exact le_trans (hf_le _) (le_max_right _ _)⟩
        exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩
      · have hanti : Antitone (fun m : ℕ => f^[2 * m] x₀) :=
          antitone_nat_of_succ_le fun m => by
            induction m with
            | zero => simpa using hdec
            | succ m ih =>
              rw [hstep2 (m + 1)]
              conv_rhs => rw [hstep2 m]
              exact hff_mono (hf_iter_pos _).le ih
        have hbdd : BddBelow (Set.range (fun m : ℕ => f^[2 * m] x₀)) :=
          ⟨0, by rintro _ ⟨m, rfl⟩; exact (hf_iter_pos _).le⟩
        exact ⟨_, tendsto_atTop_ciInf hanti hbdd⟩
    rcases hexL with ⟨L, hL_tend⟩
    have hL_nn : 0 ≤ L := ge_of_tendsto' hL_tend fun m => (hf_iter_pos _).le
    have hodd_tend : Tendsto (fun m : ℕ => f^[2 * m + 1] x₀) atTop (𝓝 (f L)) := by
      have h := (hf_cont.tendsto L).comp hL_tend
      refine h.congr fun m => ?_
      simp [Function.iterate_succ_apply']
    have hffL : f (f L) = L := by
      have h1 : Tendsto (fun m : ℕ => f^[2 * (m + 1)] x₀) atTop (𝓝 L) :=
        hL_tend.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun m : ℕ => f^[2 * (m + 1)] x₀) atTop (𝓝 (f (f L))) := by
        have h := (hf_cont.tendsto (f L)).comp hodd_tend
        refine h.congr fun m => ?_
        simp [hstep2 m, Function.iterate_succ_apply']
      exact tendsto_nhds_unique h2 h1
    have hL_pos : 0 < L := by rw [← hffL]; exact hf_pos _
    exact ⟨L, hL_pos, hffL, hL_tend, hodd_tend⟩
  -- Apply `h1D` independently to each of the `k + 1` residue classes `r ∈ {0, ..., k}`!
  let L : Fin (k + 1) → ℝ := fun r => Classical.choose (h1D (z r.1) (hpos r.1))
  have hL_spec : ∀ r : Fin (k + 1),
      0 < L r ∧ f (f (L r)) = L r ∧
      Tendsto (fun m : ℕ => f^[2 * m] (z r.1)) atTop (𝓝 (L r)) ∧
      Tendsto (fun m : ℕ => f^[2 * m + 1] (z r.1)) atTop (𝓝 (f (L r))) :=
    fun r => Classical.choose_spec (h1D (z r.1) (hpos r.1))
  -- Exact decoupling identity: `z (m * (k + 1) + r) = f^[m] (z r)`!
  have hdecouple : ∀ (m r : ℕ), z (m * (k + 1) + r) = f^[m] (z r) := by
    intro m r
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m + 1) * (k + 1) + r = (m * (k + 1) + r) + (k + 1) by ring,
        hrec, ih, Function.iterate_succ_apply']
  -- Define the limiting period-`(2k + 2)` sequence `p`!
  let p : ℕ → ℝ := fun n =>
    let q := (n / (k + 1)) % 2
    let r : Fin (k + 1) := ⟨n % (k + 1), Nat.mod_lt n (Nat.succ_pos k)⟩
    if q = 0 then L r else f (L r)
  have hp_pos : ∀ n : ℕ, 0 < p n := fun n => by
    dsimp [p]; split_ifs
    · exact (hL_spec _).1
    · exact hf_pos _
  have hp_rec : ∀ n : ℕ, p (n + (k + 1)) = f (p n) := fun n => by
    dsimp [p]
    have hdiv : (n + (k + 1)) / (k + 1) = n / (k + 1) + 1 := Nat.add_div_right n (Nat.succ_pos k)
    have hmod : (n + (k + 1)) % (k + 1) = n % (k + 1) := Nat.add_mod_right n (k + 1)
    have hfin : (⟨(n + (k + 1)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
        ⟨n % (k + 1), Nat.mod_lt n (Nat.succ_pos k)⟩ := Fin.ext hmod
    rw [hdiv, hfin]
    rcases Nat.mod_two_eq_zero_or_one (n / (k + 1)) with h0 | h1
    · have h1' : (n / (k + 1) + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have h0' : (n / (k + 1) + 1) % 2 = 0 := by omega
      simp [h0', h1, (hL_spec _).2.1]
  have hp_per : ∀ n : ℕ, p (n + (2 * k + 2)) = p n := fun n => by
    dsimp [p]
    have hdiv : (n + (2 * k + 2)) / (k + 1) = n / (k + 1) + 2 := by
      rw [show n + (2 * k + 2) = n + 2 * (k + 1) by omega, Nat.add_mul_div_right _ _ (Nat.succ_pos k)]
    have hmod : (n + (2 * k + 2)) % (k + 1) = n % (k + 1) := by
      rw [show n + (2 * k + 2) = n + 2 * (k + 1) by omega, Nat.add_mul_mod_self_right]
    have hfin : (⟨(n + (2 * k + 2)) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
        ⟨n % (k + 1), Nat.mod_lt n (Nat.succ_pos k)⟩ := Fin.ext hmod
    rw [hdiv, hfin]
    have h2 : (n / (k + 1) + 2) % 2 = (n / (k + 1)) % 2 := by omega
    rw [h2]
  -- Prove `z n - p n → 0` by taking max cutoff over all `2 * (k + 1)` residue classes!
  have htend : Tendsto (fun n : ℕ => z n - p n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex_r : ∀ r : Fin (k + 1), ∃ N : ℕ, ∀ m ≥ N,
        |f^[2 * m] (z r.1) - L r| < ε ∧ |f^[2 * m + 1] (z r.1) - f (L r)| < ε := fun r => by
      rcases Metric.tendsto_atTop.1 (hL_spec r).2.2.1 ε hε with ⟨N1, hN1⟩
      rcases Metric.tendsto_atTop.1 (hL_spec r).2.2.2 ε hε with ⟨N2, hN2⟩
      refine ⟨max N1 N2, fun m hm => ⟨?_, ?_⟩⟩
      · simpa [Real.dist_eq] using hN1 m (le_trans (le_max_left _ _) hm)
      · simpa [Real.dist_eq] using hN2 m (le_trans (le_max_right _ _) hm)
    let Nfin : Fin (k + 1) → ℕ := fun r => Classical.choose (hex_r r)
    have hNfin : ∀ r : Fin (k + 1), ∀ m ≥ Nfin r,
        |f^[2 * m] (z r.1) - L r| < ε ∧ |f^[2 * m + 1] (z r.1) - f (L r)| < ε :=
      fun r => Classical.choose_spec (hex_r r)
    let Nmax : ℕ := Finset.univ.sup Nfin
    refine ⟨(2 * Nmax) * (k + 1), fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    let r : Fin (k + 1) := ⟨n % (k + 1), Nat.mod_lt n (Nat.succ_pos k)⟩
    have hn_eq : (n / (k + 1)) * (k + 1) + r.1 = n := by
      dsimp [r]; linarith [Nat.div_add_mod n (k + 1)]
    have hz_eq : z n = f^[n / (k + 1)] (z r.1) := by
      conv_lhs => rw [← hn_eq]
      exact hdecouple (n / (k + 1)) r.1
    have hq_ge : 2 * Nmax ≤ n / (k + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]; exact hn
    have hN_le : Nfin r ≤ Nmax := Finset.le_sup (f := Nfin) (Finset.mem_univ r)
    set m := (n / (k + 1)) / 2
    have hm_ge : Nfin r ≤ m := by omega
    rw [hz_eq]
    dsimp [p]
    rcases Nat.mod_two_eq_zero_or_one (n / (k + 1)) with h0 | h1
    · have h2m : n / (k + 1) = 2 * m := by omega
      rw [h0]
      simp only [↓reduceIte]
      rw [h2m]
      exact (hNfin r m hm_ge).1
    · have h2m : n / (k + 1) = 2 * m + 1 := by omega
      rw [h1]
      simp only [one_ne_zero, ↓reduceIte]
      rw [h2m]
      exact (hNfin r m hm_ge).2
  exact ⟨p, hp_pos, hp_rec, hp_per, htend⟩

end RationalBoundednessConjecture8
