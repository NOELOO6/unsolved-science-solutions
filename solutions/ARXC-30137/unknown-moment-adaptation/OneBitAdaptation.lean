import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OneBitAdaptation

/-- After conditioning on all randomness and the rare-event mask, common
positions have one possible reply and rare positions have at most two. -/
inductive Tree : List Bool → Type
  | leaf : Tree []
  | common {mask : List Bool} (next : Tree mask) : Tree (false :: mask)
  | rare {mask : List Bool} (left right : Tree mask) : Tree (true :: mask)
  | same {mask : List Bool} (next : Tree mask) : Tree (true :: mask)

def leaves {mask : List Bool} : Tree mask → ℕ
  | .leaf => 1
  | .common next => leaves next
  | .rare a b => leaves a + leaves b
  | .same next => leaves next

def ones : List Bool → ℕ
  | [] => 0
  | false :: tail => ones tail
  | true :: tail => ones tail + 1

theorem transcript_capacity {mask : List Bool} (tree : Tree mask) :
    leaves tree ≤ 2 ^ ones mask := by
  induction tree with
  | leaf => exact le_rfl
  | common _ ih => exact ih
  | rare _ _ ha hb =>
    simp only [leaves, ones, pow_succ, Nat.mul_two]
    exact Nat.add_le_add ha hb
  | same _ ih =>
    simp only [leaves, ones, pow_succ, Nat.mul_two]
    exact le_trans ih (Nat.le_add_right _ _)

/-- Expected capacity after marginalizing independent Bernoulli mask bits. -/
def expected (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (1-p)*expected p n + p*(2*expected p n)

theorem expected_capacity (p : ℝ) (n : ℕ) : expected p n = (1+p)^n := by
  induction n with
  | zero => simp [expected]
  | succ n ih =>
    rw [expected, ih, pow_succ]
    ring

theorem separated_intervals (a b x : ℝ) (ha : 0 < a) (spacing : 4*a ≤ b)
    (left : x ≤ a+a/4) (right : b-b/4 ≤ x) : False := by
  linarith

theorem intersection_accuracy (l u point truth radius : ℝ)
    (hp : l ≤ point ∧ point ≤ u) (ht : l ≤ truth ∧ truth ≤ u)
    (hd : u-l ≤ radius) : |point-truth| ≤ radius := by
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2, ht.1, ht.2]

end OneBitAdaptation
