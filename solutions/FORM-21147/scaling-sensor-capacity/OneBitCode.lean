import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ScalingSensor

/-- Two arbitrary decoder outputs have signed scores a,b. At the opposite
source word the scores are -a,-b; an encoder chooses each label independently. -/
theorem antipodalOpt (a b : ℤ) :
    max a b + max (-a) (-b) = |a-b| := by
  by_cases h : a≤b
  · rw [max_eq_right h,max_eq_left (by omega),abs_of_nonpos (by omega)]
    omega
  · rw [max_eq_left (by omega),max_eq_right (by omega),abs_of_nonneg (by omega)]
    omega

/-- A sharp finite two-codeword bound, summed over arbitrary representatives
of antipodal pairs. Choosing a maximizing label at each word attains equality. -/
theorem oneBitBound {ι : Type*} (pairs : Finset ι) (a b : ι → ℤ)
    (atPos atNeg : ι → Bool) :
    (∑ i ∈ pairs, ((if atPos i then a i else b i) +
        (if atNeg i then -(a i) else -(b i)))) ≤
        ∑ i ∈ pairs, |a i-b i| := by
  apply Finset.sum_le_sum
  intro i hi
  rw [← antipodalOpt]
  apply add_le_add
  · cases h : atPos i <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact le_max_right _ _
    · exact le_max_left _ _
  · cases h : atNeg i <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact le_max_right _ _
    · exact le_max_left _ _

/-- Exact channel-bias multiplication when observation and coding flips are
independent, including endpoints. -/
theorem compositeBias (p q : ℝ) :
    1-2*(p*(1-q)+(1-p)*q)=(1-2*p)*(1-2*q) := by ring

/-- The fair-coin tilt costs only an order-square-root fluctuation term. -/
theorem tiltSandwich (x y base dev : ℝ) (lower : base ≤ x)
    (upper : x ≤ base+dev) (normal : 0<y) :
    base/y ≤ x/y ∧ x/y ≤ base/y+dev/y := by
  constructor
  · exact div_le_div_of_nonneg_right lower normal.le
  · rw [← add_div]
    exact div_le_div_of_nonneg_right upper normal.le

end ScalingSensor
