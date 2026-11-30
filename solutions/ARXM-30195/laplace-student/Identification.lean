import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace LaplaceStudent

noncomputable def student (q x : ℝ) : ℝ := 1 + q*x + (q*x)^2/3
def quad (u x : ℝ) : ℝ := 1+u*x^2

/-- Characteristic function sampled on a frequency grid. The frequency step
is absorbed into the nonnegative Student and Laplace scale parameters. -/
noncomputable def response (q u : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-q)^n * student q n / quad u n

private def poly (a b c d x : ℝ) : ℝ := 1+a*x+b*x^2+c*x^3+d*x^4
private def diff (g : ℕ → ℝ) : ℝ := g 5-5*g 4+10*g 3-10*g 2+5*g 1-g 0

private theorem diff_congr {f g : ℕ → ℝ} (h : ∀ n : ℕ, n ≤ 5 → f n = g n) :
    diff f = diff g := by
  unfold diff
  rw [h 5 (by decide), h 4 (by decide), h 3 (by decide),
      h 2 (by decide), h 1 (by decide), h 0 (by decide)]

private theorem expand (q u x : ℝ) :
    student q x * quad u x = poly q (q^2/3+u) (q*u) (q^2*u/3) x := by
  unfold student quad poly
  ring

private theorem quartic_zero (a b c d : ℝ) :
    diff (fun n => poly a b c d n) = 0 := by
  norm_num [diff, poly] <;> ring

private theorem geometric_positive (a b c d k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hk : 1 < k) :
    0 < diff (fun n => k^n * poly a b c d n) := by
  have identity : diff (fun n => k^n * poly a b c d n) =
      (k-1)^5 + 5*(k-1)^4*k*(a+b+c+d)
      + 10*(k-1)^3*k^2*(2*b+6*c+14*d)
      + 10*(k-1)^2*k^3*(6*c+36*d)
      + 5*(k-1)*k^4*(24*d) := by
    norm_num [diff, poly] <;> ring
  rw [identity]
  have hpos : 0 < k-1 := by linarith
  have hkpos : 0 < k := by linarith
  positivity

private theorem quad_pos (u x : ℝ) (hu : 0 ≤ u) : 0 < quad u x := by
  unfold quad
  positivity

private theorem exclude (q u r v : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hqr : q < r)
    (h : ∀ n : ℕ, n ≤ 5 → response q u n = response r v n) : False := by
  let k := Real.exp (r-q)
  have hk : 1 < k := Real.one_lt_exp_iff.mpr (by linarith)
  have factor : k * Real.exp (-r) = Real.exp (-q) := by
    dsimp [k]
    rw [← Real.exp_add]
    congr 1
    ring
  have localEq (n : ℕ) (hn : n ≤ 5) :
      k^n * poly q (q^2/3+v) (q*v) (q^2*v/3) n =
      poly r (r^2/3+u) (r*u) (r^2*u/3) n := by
    have eq := (div_eq_div_iff (quad_pos u n hu).ne' (quad_pos v n hv).ne').mp (h n hn)
    rw [← factor, mul_pow] at eq
    rw [← expand, ← expand]
    apply mul_left_cancel₀ (pow_ne_zero n (Real.exp_ne_zero (-r)))
    calc
      Real.exp (-r)^n * (k^n * (student q n * quad v n)) =
          (k^n * Real.exp (-r)^n * student q n) * quad v n := by ring
      _ = (Real.exp (-r)^n * student r n) * quad u n := eq
      _ = _ := by ring
  have dEq : diff (fun n => k^n * poly q (q^2/3+v) (q*v) (q^2*v/3) n) =
      diff (fun n => poly r (r^2/3+u) (r*u) (r^2*u/3) n) := diff_congr localEq
  rw [quartic_zero] at dEq
  have positive := geometric_positive q (q^2/3+v) (q*v) (q^2*v/3) k hq
      (by positivity) (by positivity) (by positivity) hk
  linarith

/-- The five positive equally spaced characteristic function values identify
both nonnegative parameters, including at either coordinate boundary. -/
theorem five_frequencies (q u r v : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hr : 0 ≤ r) (hv : 0 ≤ v) :
    (∀ n : ℕ, n ≤ 5 → response q u n = response r v n) ↔ q=r ∧ u=v := by
  constructor
  · intro h
    have same : q = r := le_antisymm
      (le_of_not_gt (fun hlt => exclude r v q u hr hv hu hlt (fun n hn => (h n hn).symm)))
      (le_of_not_gt (fun hlt => exclude q u r v hq hu hv hlt h))
    subst r
    have eq := (div_eq_div_iff (quad_pos u (1:ℕ) hu).ne' (quad_pos v (1:ℕ) hv).ne').mp
      (h 1 (by decide))
    have hs : 0 < student q 1 := by unfold student; positivity
    have hn : Real.exp (-q)*student q 1 ≠ 0 := (mul_pos (Real.exp_pos _) hs).ne'
    have eq' : (Real.exp (-q)*student q 1) * (1+v) =
        (Real.exp (-q)*student q 1) * (1+u) := by simpa [quad] using eq
    have hvu := mul_left_cancel₀ hn eq'
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl,rfl⟩ n hn
    rfl

/-- Exact signed fiber in the original regression coordinates, with any
positive choice of scale units (and consequently any positive grid spacing). -/
theorem signed_fiber (a b a' b' k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    (∀ n : ℕ, n ≤ 5 →
      response (k*|b|) (l*a^2) n = response (k*|b'|) (l*a'^2) n) ↔
        |a|=|a'| ∧ |b|=|b'| := by
  rw [five_frequencies _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)]
  constructor
  · rintro ⟨hb,ha⟩
    have ha' : a^2 = a'^2 := mul_left_cancel₀ hl.ne' ha
    have squares : (a-a')*(a+a')=0 := by nlinarith
    rcases mul_eq_zero.mp squares with he | he
    · have e : a=a' := by linarith
      exact ⟨congrArg abs e, mul_left_cancel₀ hk.ne' hb⟩
    · have e : a= -a' := by linarith
      exact ⟨by rw [e, abs_neg], mul_left_cancel₀ hk.ne' hb⟩
  · rintro ⟨ha,hb⟩
    have sameSq : a^2 = a'^2 := by
      calc
        a^2 = |a|^2 := (sq_abs a).symm
        _ = |a'|^2 := by rw [ha]
        _ = a'^2 := sq_abs a'
    exact ⟨by rw [hb], by rw [sameSq]⟩

end LaplaceStudent
