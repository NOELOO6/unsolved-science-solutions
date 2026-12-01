import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace QueueMemory

/-- Sorted Kiefer–Wolfowitz update at a single arrival. -/
def update (w : ℝ × ℝ) (service gap : ℝ) : ℝ × ℝ :=
  let u := max 0 (w.1 + service - gap)
  let v := max 0 (w.2 - gap)
  (min u v, max u v)

theorem first (b d : ℝ) (hb : b ≤ 3) (hd : 1 ≤ d) :
    update (0,b) (d+4) d = (max 0 (b-d),4) := by
  have h : max 0 (b-d) ≤ 4 := max_le (by norm_num) (by linarith)
  simp only [update, zero_add, show d+4-d=4 by ring,
    max_eq_right (by norm_num : (0:ℝ) ≤ 4), min_eq_right h, max_eq_left h]

theorem middle (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 3) :
    update (x,4) 1 1 = (x,3) := by
  norm_num [update, max_eq_right hx, min_eq_left h, max_eq_right h]

theorem last (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 5) :
    update (x,y) 7 5 = (0,2+x) := by
  have h : 0 ≤ x+7-5 := by linarith
  simp only [update, max_eq_right h, max_eq_left (sub_nonpos.mpr hy),
    min_eq_right h, max_eq_left h]
  congr 1 <;> ring

def step (e s b : ℝ) := max e (b+s)

theorem transfer (b s : ℝ) : 2+max 0 (b-(2-s)) = step 2 s b := by
  by_cases h : 0 ≤ b-(2-s)
  · rw [max_eq_right h, step, max_eq_right (by linarith : 2 ≤ b+s)]
    ring
  · rw [max_eq_left (le_of_not_ge h), step, max_eq_left (by linarith : b+s ≤ 2)]
    ring

/-- Affine running-maximum representation, including arbitrary initial memory. -/
theorem append_step (e b total floorBound s : ℝ) :
    step e s (max (b+total) floorBound) =
      max (b+(total+s)) (max e (floorBound+s)) := by
  unfold step
  have shift : max (b+total) floorBound + s =
      max (b+(total+s)) (floorBound+s) := by
    by_cases h : b+total ≤ floorBound
    · rw [max_eq_right h, max_eq_right (by linarith : b+(total+s) ≤ floorBound+s)]
    · rw [max_eq_left (le_of_not_ge h), max_eq_left (by linarith : floorBound+s ≤ b+(total+s))]
      ring
  rw [shift]
  ac_rfl

theorem stationary_step (e x s : ℝ) (h : 0 ≤ x+s) :
    step e s (e+x) = e+(x+s) := by
  unfold step
  rw [max_eq_right (by linarith : e ≤ e+x+s)]
  ring

theorem block_slack (m odd : ℝ) (h : 0 ≤ odd) :
    -m-odd ≤ -(2*m+odd)/2 := by linarith

end QueueMemory
