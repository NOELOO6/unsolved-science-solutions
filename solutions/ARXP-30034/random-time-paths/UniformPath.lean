import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RandomTimePath

/-- The parity-correlation correction to Godsil's path mixing matrix
cancels both the identity and reflection contributions in every entry. -/
theorem uniform_entry (n j i f : ℝ) (hn : 0<n) :
    (1+1/n)*((2*j+i+f)/(2*(n+1)))-(i+f)/(2*n)=j/n := by
  have h₁ : n ≠ 0 := ne_of_gt hn
  have h₂ : n+1 ≠ 0 := by linarith
  field_simp [h₁,h₂]
  <;> ring

/-- Each endpoint state on the path of order five has two same-parity
amplitudes with opposite Y signs. Both square averages are uniform. -/
theorem five_endpoints (ex ex2 ey ey2 exy : ℝ) (hx : ex= -1/5)
    (hx2 : ex2=2/5) (hy : ey=0) (hy2 : ey2=2/5) (hxy : exy=0) :
    ex2/36+ex/9+1/9+ey2/4+(exy/6+ey/3)=1/5 ∧
    ex2/36+ex/9+1/9+ey2/4-(exy/6+ey/3)=1/5 := by
  subst_vars
  norm_num

/-- Off-diagonal phase correlation after mixing a zero-sum block
with independent uniform phases. -/
theorem block_correlation (s n : ℝ) (hs : s≠1) (hn : n≠0) :
    ((s-1)/n)*(-1/(s-1))= -1/n := by
  have h : s-1≠0 := sub_ne_zero.mpr hs
  field_simp [h,hn]
  <;> ring

/-- Row balance determines the last, exchangeable off-diagonal moment. -/
theorem complete_row (s k a c : ℝ) (hc : (s-1)*c = -1)
    (hk : k≠0) (hz : 1+(s-1-k)*c+k*a=0) : a=c := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show k*(a-c)=0 by nlinarith)).resolve_left hk

end RandomTimePath
