import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace IntegerGraphProjection

variable {G : Type*} [AddMonoid G]

abbrev Atoms (G : Type*) := List (ℤ × G)

def transform (χ : G → ℂ) : Atoms G → ℂ
  | [] => 0
  | (c,g) :: rest => (c:ℂ)*χ g + transform χ rest

def shift (c : ℤ) (g : G) : Atoms G → Atoms G
  | [] => []
  | (d,h) :: rest => (c*d,g+h) :: shift c g rest

def multiply : Atoms G → Atoms G → Atoms G
  | [], _ => []
  | (c,g) :: rest, b => shift c g b ++ multiply rest b

def kernel (a : Atoms G) : List ℤ → Atoms G
  | [] => []
  | c :: tail => (c,0) :: multiply a (kernel a tail)

def evalInt (coef : List ℤ) (x : ℤ) : ℤ :=
  match coef with
  | [] => 0
  | c :: rest => c + x*evalInt rest x

def evalComplex (coef : List ℤ) (x : ℂ) : ℂ :=
  match coef with
  | [] => 0
  | c :: rest => (c:ℂ) + x*evalComplex rest x

theorem cast_eval (coef : List ℤ) (x : ℤ) :
    (evalInt coef x : ℂ) = evalComplex coef (x:ℂ) := by
  induction coef with
  | nil => simp [evalInt,evalComplex]
  | cons c rest ih => simp [evalInt,evalComplex,ih]

theorem append_transform (χ : G → ℂ) (a b : Atoms G) :
    transform χ (a++b) = transform χ a + transform χ b := by
  induction a with
  | nil => simp [transform]
  | cons t rest ih =>
    obtain ⟨c,g⟩ := t
    simp [transform, ih, add_assoc]

theorem shift_transform (χ : G → ℂ) (hχ : ∀ g h, χ (g+h)=χ g*χ h)
    (c : ℤ) (g : G) (a : Atoms G) :
    transform χ (shift c g a) = (c:ℂ)*χ g*transform χ a := by
  induction a with
  | nil => simp [shift,transform]
  | cons t rest ih =>
    obtain ⟨d,h⟩ := t
    simp only [shift,transform,Int.cast_mul,hχ,ih]
    ring

theorem multiply_transform (χ : G → ℂ) (hχ : ∀ g h, χ (g+h)=χ g*χ h)
    (a b : Atoms G) : transform χ (multiply a b)=transform χ a*transform χ b := by
  induction a with
  | nil => simp [multiply,transform]
  | cons t rest ih =>
    obtain ⟨c,g⟩ := t
    simp only [multiply,append_transform,shift_transform χ hχ,transform,ih]
    ring

theorem kernel_transform (χ : G → ℂ) (h0 : χ 0=1)
    (hχ : ∀ g h, χ (g+h)=χ g*χ h) (a : Atoms G) (coef : List ℤ) :
    transform χ (kernel a coef) = evalComplex coef (transform χ a) := by
  induction coef with
  | nil => simp [kernel,transform,evalComplex]
  | cons c rest ih =>
    simp [kernel,transform,h0,multiply_transform χ hχ,ih,evalComplex]

def atOrigin [DecidableEq G] : Atoms G → ℤ
  | [] => 0
  | (c,g) :: rest => (if g=0 then c else 0) + atOrigin rest

theorem sum_transforms [DecidableEq G] {ι : Type*} [Fintype ι] (χ : ι → G → ℂ)
    (q : ℤ) (orth : ∀ g, ∑ i, χ i g = if g=0 then (q:ℂ)^2 else 0)
    (a : Atoms G) : ∑ i, transform (χ i) a = (q:ℂ)^2*(atOrigin a:ℂ) := by
  induction a with
  | nil => simp [transform,atOrigin]
  | cons t rest ih =>
    obtain ⟨c,g⟩ := t
    simp only [transform,Finset.sum_add_distrib,← Finset.mul_sum,orth,ih,atOrigin]
    by_cases h : g=0 <;> simp [h] <;> ring

/-- Apply any integer polynomial vanishing at all nonzero nonprincipal
character values to the graph kernel. Orthogonality on the square group
then proves divisibility of its constant coefficient by q. -/
theorem graph_product {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq G]
    (χ : ι → G → ℂ) (triv : ι) (D : Atoms G) (coef : List ℤ) (q : ℤ) (hq : q≠0)
    (charZero : ∀ i, χ i 0=1) (charAdd : ∀ i g h, χ i (g+h)=χ i g*χ i h)
    (orth : ∀ g, ∑ i, χ i g = if g=0 then (q:ℂ)^2 else 0)
    (rowSum : transform (χ triv) D=(q:ℂ))
    (roots : ∀ i, i≠triv → transform (χ i) D≠0 →
       evalComplex coef (transform (χ i) D)=0) :
    q ∣ evalInt coef 0 := by
  classical
  let K := multiply D (kernel D coef)
  have he (i : ι) : transform (χ i) K =
      transform (χ i) D * evalComplex coef (transform (χ i) D) := by
    exact (multiply_transform (χ i) (charAdd i) D (kernel D coef)).trans
      (congrArg (fun z => transform (χ i) D*z)
        (kernel_transform (χ i) (charZero i) (charAdd i) D coef))
  have hs : ∑ i, transform (χ i) K = transform (χ triv) K := by
    apply Finset.sum_eq_single triv
    · intro i _ hi
      rw [he]
      by_cases hz : transform (χ i) D=0
      · simp [hz]
      · simp [roots i hi hz]
    · simp
  have hh := sum_transforms χ q orth K
  rw [hs,he,rowSum,← cast_eval] at hh
  have hint : q*evalInt coef q=q^2*atOrigin K := by exact_mod_cast hh
  have hz : q*(evalInt coef q-q*atOrigin K)=0 := by linear_combination hint
  have key := (mul_eq_zero.mp hz).resolve_left hq
  cases coef with
  | nil => simp [evalInt]
  | cons c rest =>
    refine ⟨atOrigin K - evalInt rest q, ?_⟩
    simp only [evalInt,zero_mul,add_zero] at key ⊢
    linear_combination key

end IntegerGraphProjection
