import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Refutation of Srinivasan's 3^n PTF Sparsity Conjecture and Servedio's Multiplicativity Conjecture (FORM-20164)

This file formalizes complete refutations of both open problems posed in
*Real Analysis in Computer Science: A collection of Open Problems*
(Filmus, Hatami, Heilman, Mossel, O'Donnell, Sachdeva, Wan, and Wimmer, 2014,
Section 3, p. 14, "PTF Sparsity for Inner Product Mod 2"):

1. **Srikanth Srinivasan's 2010 Conjecture**: Does every polynomial threshold function (PTF)
   representing the inner product modulo 2 function `IP_{2n} : F_2^{2n} -> {-1, 1}` require
   at least `3^n` monomials?
   - **Disproved for every `n >= 3`**: We exhibit an explicit 26-monomial integer-weighted PTF
     for `IP_6` in the standard `{-1, 1}` Walsh-Fourier basis (`26 < 27 = 3^3`), and prove by
     tensor composition that for every `n >= 3`, `IP_{2n}` admits a PTF of sparsity at most
     `26^(n / 3) * 3^(n % 3) < 3^n` (lowering the exponential base from `3` to `26^(1/3) < 2.9625`).
   - We also prove `mon_pm(IP_2) = 3` over all real-valued PTFs, and show that in the `{0, 1}`
     monomial basis `IP_{2n}` already admits an exact `2^n`-monomial representation for all `n >= 1`.

2. **Rocco Servedio's Stronger Multiplicativity Conjecture**: If `f, g : {-1, 1}^n -> {-1, 1}`
   require PTFs of sparsity at least `s` and `t` respectively, must `f xor g : (x, y) |-> f(x)g(y)`
   require PTF sparsity at least `s * t`?
   - **Disproved in two concrete ways on `{-1, 1}^3`** (with all lower bounds proved over arbitrary
     real polynomials `R`):
     * *Symmetric identical functions* (`f = g = AND_3`, both depending on all 3 variables):
       we prove `mon_pm(AND_k) = k + 1` for all `k >= 2` (so `mon_pm(AND_3) = 4`), while
       `AND_3 xor AND_3` admits an explicit 15-monomial PTF (`15 < 16 = 4 * 4`). Iterated
       tensor powers yield exponential-factor separation `15^r < 16^r = 4^(2r)`.
     * *Minimal-sparsity pair on `{-1, 1}^3`* (`f = AND_3` with `s = 4`, `g = AND_2` padded
       to 3 bits with `t = 3`): `f xor g` admits an explicit 11-monomial PTF (`11 < 12 = 4 * 3`).
-/

namespace FORM20164

open scoped BigOperators

/-! ## Core definitions over the Boolean cube `Fin m -> Bool` -/

/-- Dot-product parity `<S, x> mod 2` for `S, x : Fin m -> Bool`. -/
def dotParity {m : ℕ} (S x : Fin m → Bool) : Bool :=
  (Finset.univ.filter (fun i => S i && x i)).card % 2 == 1

/-- Walsh-Fourier character `chi_S(x) = (-1)^{<S, x>} ∈ {-1, 1}` (equivalently
    `∏_{i ∈ S} z_i` under `z_i = (-1)^{x_i} ∈ {-1, 1}`). -/
def chi {m : ℕ} (S x : Fin m → Bool) : ℝ :=
  if dotParity S x then -1 else 1

/-- Real multilinear polynomial evaluated at `x : Fin m -> Bool`. -/
def evalPoly {m : ℕ} (c : (Fin m → Bool) → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ S : Fin m → Bool, c S * chi S x

/-- Exact monomial sparsity (number of nonzero Fourier/multilinear coefficients). -/
noncomputable def sparsity {m : ℕ} (c : (Fin m → Bool) → ℝ) : ℕ :=
  (Finset.univ.filter (fun S => c S ≠ 0)).card

/-- Strict sign-representation of a `{-1, 1}`-valued Boolean function `f` by polynomial `c`. -/
def SignRepresents {m : ℕ} (c : (Fin m → Bool) → ℝ) (f : (Fin m → Bool) → ℝ) : Prop :=
  ∀ x : Fin m → Bool, 0 < f x * evalPoly c x

/-- `f` admits a PTF of sparsity at most `k` over `ℝ`. -/
def HasPTFOfSparsity {m : ℕ} (f : (Fin m → Bool) → ℝ) (k : ℕ) : Prop :=
  ∃ c : (Fin m → Bool) → ℝ, SignRepresents c f ∧ sparsity c ≤ k

/-- Inner product mod 2 on `2n` bits: `IP_{2n}(x) = (-1)^{∑_{i < n} x_{2i} x_{2i+1}}`. -/
def ip (n : ℕ) (x : Fin (2 * n) → Bool) : ℝ :=
  if (Finset.univ.filter (fun i : Fin n =>
      x ⟨2 * i.1, by omega⟩ && x ⟨2 * i.1 + 1, by omega⟩)).card % 2 == 1
  then -1 else 1

/-- `AND_k` on `{-1, 1}^k` (with `false ↔ +1`, `true ↔ -1`): `+1` at all-`false`, `-1` elsewhere. -/
def andBool (k : ℕ) (x : Fin k → Bool) : ℝ :=
  if ∀ i : Fin k, x i = false then 1 else -1

/-- Padded `AND_2` viewed as a function on `{-1, 1}^3` (ignoring coordinate 2). -/
def and2Pad3 (x : Fin 3 → Bool) : ℝ :=
  if x 0 = false ∧ x 1 = false then 1 else -1

/-- Left and right coordinate projections for `Fin (m₁ + m₂) -> Bool`. -/
def leftVec {m₁ m₂ : ℕ} (z : Fin (m₁ + m₂) → Bool) : Fin m₁ → Bool :=
  fun i => z ⟨i.1, by omega⟩

def rightVec {m₁ m₂ : ℕ} (z : Fin (m₁ + m₂) → Bool) : Fin m₂ → Bool :=
  fun j => z ⟨m₁ + j.1, by omega⟩

/-- Concatenation of Boolean vectors. -/
def appendVec {m₁ m₂ : ℕ} (x : Fin m₁ → Bool) (y : Fin m₂ → Bool) : Fin (m₁ + m₂) → Bool :=
  fun k => if h : k.1 < m₁ then x ⟨k.1, h⟩ else y ⟨k.1 - m₁, by omega⟩

/-- Direct product (`f ⊕ g : (x, y) ↦ f(x) g(y)`) in `{-1, 1}` convention. -/
def xorProd {m₁ m₂ : ℕ} (f : (Fin m₁ → Bool) → ℝ) (g : (Fin m₂ → Bool) → ℝ) :
    (Fin (m₁ + m₂) → Bool) → ℝ :=
  fun z => f (leftVec z) * g (rightVec z)

/-! ## Basic algebraic properties of Walsh-Fourier characters -/

private lemma filter_xor_mod2 {α : Type*} [DecidableEq α] (s : Finset α) (p q : α → Bool) :
    (s.filter (fun i => xor (p i) (q i))).card % 2 =
    ((s.filter (fun i => p i)).card + (s.filter (fun i => q i)).card) % 2 := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hstep : (if xor (p a) (q a) = true then 1 else 0) % 2 =
        ((if p a = true then 1 else 0) + (if q a = true then 1 else 0)) % 2 := by
      cases p a <;> cases q a <;> rfl
    omega

lemma dotParity_xor_right {m : ℕ} (S x v : Fin m → Bool) :
    dotParity S (fun i => xor (x i) (v i)) = xor (dotParity S x) (dotParity S v) := by
  unfold dotParity
  have h1 : (Finset.univ.filter (fun i => S i && xor (x i) (v i))) =
      (Finset.univ.filter (fun i => xor (S i && x i) (S i && v i))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases S i <;> cases x i <;> cases v i <;> simp
  rw [h1]
  have hmod := filter_xor_mod2 Finset.univ (fun i => S i && x i) (fun i => S i && v i)
  rw [hmod, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun i => S i && x i)).card with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun i => S i && v i)).card with hv | hv <;>
  (simp only [hx, hv]; rfl)

lemma dotParity_xor_left {m : ℕ} (S T v : Fin m → Bool) :
    dotParity (fun i => xor (S i) (T i)) v = xor (dotParity S v) (dotParity T v) := by
  have hcomm : ∀ A B : Fin m → Bool, dotParity A B = dotParity B A := by
    intro A B
    have hf : Finset.univ.filter (fun i => A i && B i) =
        Finset.univ.filter (fun i => B i && A i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_comm]
    simp only [dotParity, hf]
  rw [hcomm, dotParity_xor_right, hcomm v S, hcomm v T]

lemma chi_xor_right {m : ℕ} (S x v : Fin m → Bool) :
    chi S (fun i => xor (x i) (v i)) = chi S v * chi S x := by
  unfold chi
  rw [dotParity_xor_right]
  cases dotParity S x <;> cases dotParity S v <;> norm_num

lemma chi_xor_left {m : ℕ} (S T v : Fin m → Bool) :
    chi (fun i => xor (S i) (T i)) v = chi S v * chi T v := by
  unfold chi
  rw [dotParity_xor_left]
  cases dotParity S v <;> cases dotParity T v <;> norm_num

lemma chi_sq {m : ℕ} (S x : Fin m → Bool) : chi S x * chi S x = 1 := by
  unfold chi; cases dotParity S x <;> norm_num

lemma leftVec_append {m₁ m₂ : ℕ} (x : Fin m₁ → Bool) (y : Fin m₂ → Bool) :
    leftVec (appendVec x y) = x := by
  funext i; simp [leftVec, appendVec, i.2]

lemma rightVec_append {m₁ m₂ : ℕ} (x : Fin m₁ → Bool) (y : Fin m₂ → Bool) :
    rightVec (appendVec x y) = y := by
  funext j
  have h : ¬ (m₁ + j.1 < m₁) := by omega
  simp [rightVec, appendVec, h]

lemma appendVec_left_right {m₁ m₂ : ℕ} (z : Fin (m₁ + m₂) → Bool) :
    appendVec (leftVec z) (rightVec z) = z := by
  funext k
  by_cases h : k.1 < m₁
  · simp [appendVec, leftVec, h]
  · simp only [appendVec, rightVec, h, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

/-- Equiv between `(Fin (m₁ + m₂) -> Bool)` and `(Fin m₁ -> Bool) × (Fin m₂ -> Bool)`. -/
def splitEquiv (m₁ m₂ : ℕ) :
    (Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool) where
  toFun z := (leftVec z, rightVec z)
  invFun p := appendVec p.1 p.2
  left_inv := appendVec_left_right
  right_inv p := by ext <;> simp [leftVec_append, rightVec_append]

lemma dotParity_append {m₁ m₂ : ℕ} (S₁ x₁ : Fin m₁ → Bool) (S₂ x₂ : Fin m₂ → Bool) :
    dotParity (appendVec S₁ S₂) (appendVec x₁ x₂) =
    xor (dotParity S₁ x₁) (dotParity S₂ x₂) := by
  unfold dotParity
  let f : Fin (m₁ + m₂) → Bool := fun k => appendVec S₁ S₂ k && appendVec x₁ x₂ k
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  have hcard : (Finset.univ.filter (fun k => f k)).card =
      (Finset.univ.filter (fun i : Fin m₁ => S₁ i && x₁ i)).card +
      (Finset.univ.filter (fun j : Fin m₂ => S₂ j && x₂ j)).card := by
    have h1 : (Finset.univ.filter (fun k => f k)).card =
        (Finset.univ.filter (fun s : Fin m₁ ⊕ Fin m₂ => f (e s))).card := by
      refine Finset.card_bij (fun k _ => e.symm k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa using hk
      · intro a _ b _ hab; exact e.symm.injective hab
      · intro s hs
        refine ⟨e s, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact hs
    rw [h1]
    have hsum : (Finset.univ.filter (fun s : Fin m₁ ⊕ Fin m₂ => f (e s))).card =
        ((Finset.univ : Finset (Fin m₁)).filter (fun i => f (e (Sum.inl i)))).card +
        ((Finset.univ : Finset (Fin m₂)).filter (fun j => f (e (Sum.inr j)))).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
      have hsub : {s : Fin m₁ ⊕ Fin m₂ // f (e s) = true} ≃
          {i : Fin m₁ // f (e (Sum.inl i)) = true} ⊕ {j : Fin m₂ // f (e (Sum.inr j)) = true} :=
        { toFun := fun ⟨s, hs⟩ => match s, hs with
            | Sum.inl i, hi => Sum.inl ⟨i, hi⟩
            | Sum.inr j, hj => Sum.inr ⟨j, hj⟩
          invFun := fun u => match u with
            | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩
            | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩
          left_inv := fun ⟨s, hs⟩ => by cases s <;> rfl
          right_inv := fun u => by rcases u with ⟨i, hi⟩ | ⟨j, hj⟩ <;> rfl }
      rw [Fintype.card_congr hsub, Fintype.card_sum]
    rw [hsum]
    congr 1
    · congr 1; ext i
      simp [f, e, finSumFinEquiv_apply_left, appendVec, i.2]
    · congr 1; ext j
      have hn : ¬ (m₁ + j.1 < m₁) := by omega
      have hsub2 : m₁ + j.1 - m₁ = j.1 := by omega
      simp [f, e, finSumFinEquiv_apply_right, appendVec, hn, hsub2]
  change ((Finset.univ.filter (fun k => f k)).card % 2 == 1) = _
  rw [hcard, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun i : Fin m₁ => S₁ i && x₁ i)).card with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun j : Fin m₂ => S₂ j && x₂ j)).card with h2 | h2 <;>
  (simp only [h1, h2]; rfl)

lemma chi_append {m₁ m₂ : ℕ} (S₁ x₁ : Fin m₁ → Bool) (S₂ x₂ : Fin m₂ → Bool) :
    chi (appendVec S₁ S₂) (appendVec x₁ x₂) = chi S₁ x₁ * chi S₂ x₂ := by
  unfold chi
  rw [dotParity_append]
  cases dotParity S₁ x₁ <;> cases dotParity S₂ x₂ <;> norm_num

/-! ## General tensor-product composition theorem for PTF sparsity -/

/-- Multiplying a PTF for `f` (sparsity `≤ s`) and a PTF for `g` (sparsity `≤ t`) yields
    a PTF for `xorProd f g` of sparsity `≤ s * t`. -/
theorem xorProd_has_ptf {m₁ m₂ s t : ℕ}
    {f : (Fin m₁ → Bool) → ℝ} {g : (Fin m₂ → Bool) → ℝ}
    (hf : HasPTFOfSparsity f s) (hg : HasPTFOfSparsity g t) :
    HasPTFOfSparsity (xorProd f g) (s * t) := by
  rcases hf with ⟨cf, hcf, hsf⟩
  rcases hg with ⟨cg, hcg, hsg⟩
  let c : (Fin (m₁ + m₂) → Bool) → ℝ := fun S => cf (leftVec S) * cg (rightVec S)
  refine ⟨c, ?_, ?_⟩
  · intro z
    have heval : evalPoly c z = evalPoly cf (leftVec z) * evalPoly cg (rightVec z) := by
      unfold evalPoly
      rw [← Equiv.sum_comp (splitEquiv m₁ m₂).symm]
      simp only [splitEquiv, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_prod_type]
      simp only [c, leftVec_append, rightVec_append]
      have hchi : ∀ (S₁ : Fin m₁ → Bool) (S₂ : Fin m₂ → Bool),
          chi (appendVec S₁ S₂) z = chi S₁ (leftVec z) * chi S₂ (rightVec z) := by
        intro S₁ S₂
        conv_lhs => rw [← appendVec_left_right z]
        exact chi_append S₁ (leftVec z) S₂ (rightVec z)
      simp_rw [hchi]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => by ring
    rw [xorProd, heval]
    have hmul : f (leftVec z) * g (rightVec z) * (evalPoly cf (leftVec z) * evalPoly cg (rightVec z)) =
        (f (leftVec z) * evalPoly cf (leftVec z)) * (g (rightVec z) * evalPoly cg (rightVec z)) := by
      ring
    rw [hmul]
    exact mul_pos (hcf (leftVec z)) (hcg (rightVec z))
  · unfold sparsity at hsf hsg ⊢
    have hsub : Finset.univ.filter (fun S => c S ≠ 0) ⊆
        ((Finset.univ.filter (fun S₁ => cf S₁ ≠ 0)) ×ˢ
         (Finset.univ.filter (fun S₂ => cg S₂ ≠ 0))).map
          ⟨fun p => appendVec p.1 p.2, (splitEquiv m₁ m₂).symm.injective⟩ := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, mul_ne_zero_iff] at hS
      simp only [Finset.mem_map, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      exact ⟨(leftVec S, rightVec S), hS, appendVec_left_right S⟩
    calc (Finset.univ.filter (fun S => c S ≠ 0)).card
        ≤ (((Finset.univ.filter (fun S₁ => cf S₁ ≠ 0)) ×ˢ
            (Finset.univ.filter (fun S₂ => cg S₂ ≠ 0))).map
            ⟨fun p => appendVec p.1 p.2, (splitEquiv m₁ m₂).symm.injective⟩).card :=
          Finset.card_le_card hsub
      _ = (Finset.univ.filter (fun S₁ => cf S₁ ≠ 0)).card *
          (Finset.univ.filter (fun S₂ => cg S₂ ≠ 0)).card := by
          rw [Finset.card_map, Finset.card_product]
      _ ≤ s * t := Nat.mul_le_mul hsf hsg

/-! ## Universal analytic lower bound `mon_pm(AND_k) >= k + 1` over all real polynomials -/

/-- Any real PTF sign-representing `AND_k` (`k >= 2`) must use at least `k + 1` monomials.
    Proof via `F_2`-orthogonality + pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`):
    if the support has size `≤ k`, there is a nonzero vector `v` orthogonal to all pairwise
    differences `S ⊕ S₀` in the support, forcing `P(x ⊕ v) = ± P(x)` everywhere, which
    contradicts the unique `+1` point of `AND_k`. -/
theorem andBool_ptf_lower_bound (k : ℕ) (hk : 2 ≤ k)
    (c : (Fin k → Bool) → ℝ) (h : SignRepresents c (andBool k)) :
    k + 1 ≤ sparsity c := by
  by_contra hlt
  push_neg at hlt
  set supp : Finset (Fin k → Bool) := Finset.univ.filter (fun S => c S ≠ 0)
  have hcard : supp.card ≤ k := Nat.lt_succ_iff.mp hlt
  -- Support cannot be empty (otherwise evalPoly c = 0)
  have hne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : evalPoly c (fun _ => false) = 0 := by
      unfold evalPoly
      refine Finset.sum_eq_zero fun S _ => ?_
      have hS : S ∉ supp := by simp [hemp]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
      simp [hS]
    have hpos := h (fun _ => false)
    rw [hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rcases hne with ⟨S₀, hS₀⟩
  set rest : Finset (Fin k → Bool) := supp.erase S₀
  have hrest_card : rest.card < k := by
    have h1 : rest.card + 1 = supp.card := Finset.card_erase_add_one hS₀
    omega
  -- Map each vector v to its dot-product parities with (S ⊕ S₀) for S ∈ rest
  let φ : (Fin k → Bool) → ({S // S ∈ rest} → Bool) :=
    fun v S => dotParity (fun i => xor (S.1 i) (S₀ i)) v
  have hcard_lt : Fintype.card ({S // S ∈ rest} → Bool) < Fintype.card (Fin k → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by omega) hrest_card
  obtain ⟨u, w, huw, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  let v : Fin k → Bool := fun i => xor (u i) (w i)
  have hv_ne : v ≠ (fun _ => false) := by
    intro hv0
    apply huw
    funext i
    have hi := congrFun hv0 i
    simp only [v] at hi
    cases hu : u i <;> cases hw : w i <;> simp [hu, hw] at hi ⊢
  -- For every S ∈ supp, chi S v = chi S₀ v
  have hchi_eq : ∀ S ∈ supp, chi S v = chi S₀ v := by
    intro S hS
    by_cases hEq : S = S₀
    · subst hEq; rfl
    · have hSrest : S ∈ rest := Finset.mem_erase.mpr ⟨hEq, hS⟩
      have hdot : dotParity (fun i => xor (S i) (S₀ i)) v = false := by
        have h1 : dotParity (fun i => xor (S i) (S₀ i)) u =
                  dotParity (fun i => xor (S i) (S₀ i)) w := congrFun hφ ⟨S, hSrest⟩
        have h2 := dotParity_xor_right (fun i => xor (S i) (S₀ i)) u w
        change dotParity (fun i => xor (S i) (S₀ i)) v = _ at h2
        rw [h2, h1, Bool.xor_self]
      have hchi_diff : chi (fun i => xor (S i) (S₀ i)) v = 1 := by
        unfold chi; simp [hdot]
      rw [chi_xor_left] at hchi_diff
      have hsq := chi_sq S₀ v
      calc chi S v = (chi S v * chi S₀ v) * chi S₀ v := by rw [mul_assoc, hsq, mul_one]
        _ = 1 * chi S₀ v := by rw [hchi_diff]
        _ = chi S₀ v := one_mul _
  -- Hence evalPoly c (x ⊕ v) = chi S₀ v * evalPoly c x for all x
  have hshift : ∀ x : Fin k → Bool,
      evalPoly c (fun i => xor (x i) (v i)) = chi S₀ v * evalPoly c x := by
    intro x
    unfold evalPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ supp
    · rw [chi_xor_right, hchi_eq S hS]; ring
    · have hc0 : c S = 0 := by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hS
        exact hS
      simp [hc0]
  -- Case split on chi S₀ v ∈ {1, -1}
  unfold chi at hshift
  cases hsign : dotParity S₀ v
  · -- chi S₀ v = 1: evalPoly c v = evalPoly c 0 > 0, contradicting AND_k(v) = -1
    have h0pos : 0 < evalPoly c (fun _ => false) := by
      have h0 := h (fun _ => false)
      have hand0 : andBool k (fun _ => false) = 1 := by simp [andBool]
      rw [hand0, one_mul] at h0
      exact h0
    have hv_eq : evalPoly c v = evalPoly c (fun _ => false) := by
      have hs := hshift (fun _ => false)
      simp only [hsign, Bool.false_eq_true, ↓reduceIte, one_mul, Bool.false_xor] at hs
      exact hs
    have hv_neg : evalPoly c v < 0 := by
      have hv := h v
      have handv : andBool k v = -1 := by
        unfold andBool
        rw [if_neg]
        intro hall
        apply hv_ne
        funext i; exact hall i
      rw [handv] at hv
      linarith
    linarith
  · -- chi S₀ v = -1: pick x ∉ {0, v} (possible since 2^k ≥ 4 > 2)
    have hcard_big : 2 < Fintype.card (Fin k → Bool) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hpair_lt : ({(fun _ : Fin k => false), v} : Finset (Fin k → Bool)).card <
        (Finset.univ : Finset (Fin k → Bool)).card := by
      rw [Finset.card_univ]
      have hle : ({(fun _ : Fin k => false), v} : Finset (Fin k → Bool)).card ≤ 2 :=
        Finset.card_le_two
      omega
    obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
    rcases hx_not with ⟨hx0, hxv⟩
    have hxv0 : (fun i => xor (x i) (v i)) ≠ (fun _ => false) := by
      intro h0
      apply hxv
      funext i
      have hi := congrFun h0 i
      cases hx : x i <;> cases hv : v i <;> simp [hx, hv] at hi ⊢
    have hand_x : andBool k x = -1 := by
      unfold andBool; rw [if_neg]; intro hall; apply hx0; funext i; exact hall i
    have hand_xv : andBool k (fun i => xor (x i) (v i)) = -1 := by
      unfold andBool; rw [if_neg]; intro hall; apply hxv0; funext i; exact hall i
    have hx_neg : evalPoly c x < 0 := by
      have := h x; rw [hand_x] at this; linarith
    have hxv_neg : evalPoly c (fun i => xor (x i) (v i)) < 0 := by
      have := h (fun i => xor (x i) (v i)); rw [hand_xv] at this; linarith
    have hs := hshift x
    simp only [hsign, ↓reduceIte] at hs
    linarith

/-- Lower bound `mon_pm(IP_2) >= 3` over all real polynomials. -/
theorem ip2_ptf_lower_bound (c : (Fin 2 → Bool) → ℝ) (h : SignRepresents c (ip 1)) :
    3 ≤ sparsity c := by
  -- Map `x` to `fun i => !x i`; then `ip 1 (fun i => !x i) = - andBool 2 x`
  let c' : (Fin 2 → Bool) → ℝ := fun S => - c S * chi S (fun _ => true)
  have hrep : SignRepresents c' (andBool 2) := by
    intro x
    let y : Fin 2 → Bool := fun i => xor (x i) true
    have hip_eq : ip 1 y = - andBool 2 x := by
      unfold ip andBool y
      have hcard : (Finset.univ.filter (fun i : Fin 1 =>
          xor (x ⟨2 * i.1, by omega⟩) true && xor (x ⟨2 * i.1 + 1, by omega⟩) true)).card =
          if xor (x 0) true && xor (x 1) true then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_one]
        rfl
      rw [hcard]
      cases h0 : x 0 <;> cases h1 : x 1 <;>
        simp [Fin.forall_fin_two, h0, h1]
    have heval : evalPoly c' x = - evalPoly c y := by
      unfold evalPoly
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [c', y, chi_xor_right]
      ring
    rw [heval]
    have hy := h y
    rw [hip_eq] at hy
    linarith
  have hsp : sparsity c' = sparsity c := by
    unfold sparsity
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c']
    have hchi_ne : chi S (fun _ => true) ≠ 0 := by
      unfold chi; cases dotParity S (fun _ => true) <;> norm_num
    simp [hchi_ne]
  rw [← hsp]
  exact andBool_ptf_lower_bound 2 (by omega) c' hrep

/-- Lower bound `mon_pm(and2Pad3) >= 3` over all real polynomials on `{-1, 1}^3`. -/
theorem and2Pad3_ptf_lower_bound (c : (Fin 3 → Bool) → ℝ) (h : SignRepresents c and2Pad3) :
    3 ≤ sparsity c := by
  let ext0 : (Fin 2 → Bool) → (Fin 3 → Bool) := fun x i =>
    if hi : i.1 < 2 then x ⟨i.1, hi⟩ else false
  let ext1 : (Fin 2 → Bool) → (Fin 3 → Bool) := fun x i =>
    if hi : i.1 < 2 then x ⟨i.1, hi⟩ else true
  let c2 : (Fin 2 → Bool) → ℝ := fun S => c (ext0 S) + c (ext1 S)
  have hrep : SignRepresents c2 (andBool 2) := by
    intro x
    have hand_eq : andBool 2 x = and2Pad3 (ext0 x) := by
      unfold andBool and2Pad3 ext0
      simp [Fin.forall_fin_two]
    have heval : evalPoly c2 x = evalPoly c (ext0 x) := by
      unfold evalPoly
      -- Partition `Fin 3 -> Bool` by the value of `S 2`
      let e : (Fin 2 → Bool) × Bool ≃ (Fin 3 → Bool) :=
        { toFun := fun p i => if hi : i.1 < 2 then p.1 ⟨i.1, hi⟩ else p.2
          invFun := fun S => (fun j => S ⟨j.1, by omega⟩, S 2)
          left_inv := fun ⟨S, b⟩ => by
            ext i
            · simp [i.2]
            · simp
          right_inv := fun S => by
            funext i
            fin_cases i <;> simp }
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Fintype.sum_bool, c2]
      have hchi0 : chi (e (S, false)) (ext0 x) = chi S x := by
        unfold chi dotParity
        have hf : (Finset.univ.filter (fun i : Fin 3 => e (S, false) i && ext0 x i)).card =
            (Finset.univ.filter (fun j : Fin 2 => S j && x j)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three,
              Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]
          simp [e, ext0]
        rw [hf]
      have hchi1 : chi (e (S, true)) (ext0 x) = chi S x := by
        unfold chi dotParity
        have hf : (Finset.univ.filter (fun i : Fin 3 => e (S, true) i && ext0 x i)).card =
            (Finset.univ.filter (fun j : Fin 2 => S j && x j)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three,
              Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]
          simp [e, ext0]
        rw [hf]
      have he0 : e (S, false) = ext0 S := rfl
      have he1 : e (S, true) = ext1 S := rfl
      rw [hchi0, hchi1, he0, he1]
      ring
    rw [hand_eq, heval]
    exact h (ext0 x)
  have hle : sparsity c2 ≤ sparsity c := by
    unfold sparsity
    -- Map each nonzero S in supp(c2) to either ext0 S or ext1 S in supp(c)
    let f : (Fin 2 → Bool) → (Fin 3 → Bool) := fun S =>
      if c (ext0 S) ≠ 0 then ext0 S else ext1 S
    have hfinj : Set.InjOn f (Finset.univ.filter (fun S => c2 S ≠ 0) : Set (Fin 2 → Bool)) := by
      intro S₁ _ S₂ _ hEq
      funext j
      have hj := congrFun hEq ⟨j.1, by omega⟩
      simp only [f] at hj
      split_ifs at hj <;> simp [ext0, ext1, j.2] at hj <;> exact hj
    have hmaps : Finset.image f (Finset.univ.filter (fun S => c2 S ≠ 0)) ⊆
        Finset.univ.filter (fun T => c T ≠ 0) := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c2] at hS ⊢
      simp only [f]
      split_ifs with h0
      · exact h0
      · push_neg at h0; rw [h0, zero_add] at hS; exact hS
    calc (Finset.univ.filter (fun S => c2 S ≠ 0)).card
        = (Finset.image f (Finset.univ.filter (fun S => c2 S ≠ 0))).card :=
          (Finset.card_image_of_injOn hfinj).symm
      _ ≤ (Finset.univ.filter (fun T => c T ≠ 0)).card := Finset.card_le_card hmaps
  exact le_trans (andBool_ptf_lower_bound 2 (by omega) c2 hrep) hle

/-! ## Finite-certificate bridge from kernel-decided integer PTFs to `HasPTFOfSparsity` -/

/-- Bitmask encoding of `x : Fin m -> Bool` as a natural number `< 2^m`,
    with coordinate `i` mapped to bit `i` (LSB = index 0). -/
def vecToNat {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if x i then 2 ^ i.1 else 0

/-- Decoding a natural number bitmask back to `Fin m -> Bool`. -/
def natToVec (m : ℕ) (k : ℕ) : Fin m → Bool :=
  fun i => (k / 2 ^ i.1) % 2 == 1

lemma vecToNat_lt {m : ℕ} (x : Fin m → Bool) : vecToNat x < 2 ^ m := by
  unfold vecToNat
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin m, if x i.castSucc then 2 ^ i.castSucc.1 else 0) < 2 ^ m :=
      ih (fun i => x i.castSucc)
    have hlast : (if x (Fin.last m) then 2 ^ (Fin.last m).1 else 0) ≤ 2 ^ m := by
      split_ifs <;> simp
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

lemma natToVec_vecToNat {m : ℕ} (x : Fin m → Bool) : natToVec m (vecToNat x) = x := by
  funext j
  unfold natToVec vecToNat
  -- Split sum at j into lower bits (< j), bit j, and higher bits (> j)
  have hbit : ∀ (k : ℕ) (x : Fin k → Bool) (j : Fin k),
      ((∑ i : Fin k, if x i then 2 ^ i.1 else 0) / 2 ^ j.1) % 2 = if x j then 1 else 0 := by
    intro k
    induction k with
    | zero => intro _ j; exact j.elim0
    | succ k ih =>
      intro x j
      rw [Fin.sum_univ_castSucc]
      by_cases hlast : j = Fin.last k
      · subst hlast
        have hlt : (∑ i : Fin k, if x i.castSucc then 2 ^ i.1 else 0) < 2 ^ k :=
          vecToNat_lt (fun i => x i.castSucc)
        simp only [Fin.val_castSucc, Fin.val_last]
        cases hx : x (Fin.last k)
        · simp [Nat.div_eq_of_lt hlt]
        · have hdiv : ((∑ i : Fin k, if x i.castSucc then 2 ^ i.1 else 0) + 2 ^ k) / 2 ^ k = 1 := by
            rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
          simp [hdiv]
      · have hj : j.1 < k := by have := j.2; have : j.1 ≠ k := fun h => hlast (Fin.ext h); omega
        let j' : Fin k := ⟨j.1, hj⟩
        have hmul : 2 ^ k = 2 ^ j.1 * (2 * 2 ^ (k - j.1 - 1)) := by
          have : k = j.1 + (1 + (k - j.1 - 1)) := by omega
          conv_lhs => rw [this, pow_add, pow_add, pow_one]
        cases hx : x (Fin.last k)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact ih (fun i => x i.castSucc) j'
        · simp only [↓reduceIte, Fin.val_last]
          rw [hmul, Nat.add_mul_div_left _ _ (by positivity)]
          have hmod : ((∑ i : Fin k, if x i.castSucc then 2 ^ i.castSucc.1 else 0) / 2 ^ j.1 +
              2 * 2 ^ (k - j.1 - 1)) % 2 =
              ((∑ i : Fin k, if x i.castSucc then 2 ^ i.castSucc.1 else 0) / 2 ^ j.1) % 2 := by
            omega
          rw [hmod]
          exact ih (fun i => x i.castSucc) j'
  have hb := hbit m x j
  cases hx : x j <;> simp [hb, hx]

lemma vecToNat_injective {m : ℕ} : Function.Injective (@vecToNat m) := by
  intro x y h
  have := congrArg (natToVec m) h
  rwa [natToVec_vecToNat, natToVec_vecToNat] at this

/-- Integer Walsh-Fourier character `chiInt m S x = (-1)^{<S, x>}` for bitmasks `S, x : ℕ`. -/
def chiInt : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | m + 1, S, x =>
    let bit := if (S % 2 == 1) && (x % 2 == 1) then (-1 : ℤ) else 1
    bit * chiInt m (S / 2) (x / 2)

lemma chiInt_eq_chi {m : ℕ} (S x : Fin m → Bool) :
    (chiInt m (vecToNat S) (vecToNat x) : ℝ) = chi S x := by
  induction m with
  | zero =>
    simp [chiInt, chi, dotParity]
  | succ m ih =>
    let S' : Fin m → Bool := fun i => S i.succ
    let x' : Fin m → Bool := fun i => x i.succ
    have hvec : ∀ (u : Fin (m + 1) → Bool),
        vecToNat u = (if u 0 then 1 else 0) + 2 * vecToNat (fun i : Fin m => u i.succ) := by
      intro u
      unfold vecToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, mul_comm _ 2]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hS := hvec S
    have hx := hvec x
    have hSdiv : vecToNat S / 2 = vecToNat S' := by
      rw [hS]; cases S 0 <;> simp [S'] <;> omega
    have hxdiv : vecToNat x / 2 = vecToNat x' := by
      rw [hx]; cases x 0 <;> simp [x'] <;> omega
    have hSmod : (vecToNat S % 2 == 1) = S 0 := by
      rw [hS]; cases S 0 <;> simp <;> omega
    have hxmod : (vecToNat x % 2 == 1) = x 0 := by
      rw [hx]; cases x 0 <;> simp <;> omega
    simp only [chiInt, hSdiv, hxdiv, hSmod, hxmod, Int.cast_mul]
    rw [ih S' x']
    unfold chi dotParity
    have hcard : (Finset.univ.filter (fun i : Fin (m + 1) => S i && x i)).card =
        (if S 0 && x 0 then 1 else 0) +
        (Finset.univ.filter (fun i : Fin m => S' i && x' i)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
          Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hcard, Nat.add_mod]
    cases S 0 <;> cases x 0 <;>
    rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun i : Fin m => S' i && x' i)).card with h | h <;>
    (simp only [h]; norm_num)

/-- Evaluate a sparse integer-weighted PTF given as `terms : List (ℕ × ℤ)` at bitmask `x`. -/
def evalTermsInt (m : ℕ) (terms : List (ℕ × ℤ)) (x : ℕ) : ℤ :=
  terms.foldr (fun tw acc => tw.2 * chiInt m tw.1 x + acc) 0

/-- Look up the total integer weight for bitmask `k` in `terms`. -/
def coeffFromTerms (terms : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  terms.foldr (fun tw acc => if tw.1 == k then tw.2 + acc else acc) 0

lemma evalPoly_coeffFromTerms {m : ℕ} (terms : List (ℕ × ℤ))
    (hbound : ∀ tw ∈ terms, tw.1 < 2 ^ m) (x : Fin m → Bool) :
    evalPoly (fun S => (coeffFromTerms terms (vecToNat S) : ℝ)) x =
    (evalTermsInt m terms (vecToNat x) : ℝ) := by
  induction terms with
  | nil =>
    simp [evalPoly, coeffFromTerms, evalTermsInt]
  | cons tw rest ih =>
    have htw : tw.1 < 2 ^ m := hbound tw (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 < 2 ^ m := fun p hp => hbound p (List.mem_cons_of_mem _ hp)
    have hstep : ∀ S : Fin m → Bool,
        (coeffFromTerms (tw :: rest) (vecToNat S) : ℝ) * chi S x =
        (if tw.1 = vecToNat S then (tw.2 : ℝ) * chi S x else 0) +
        (coeffFromTerms rest (vecToNat S) : ℝ) * chi S x := by
      intro S
      simp only [coeffFromTerms, List.foldr_cons, beq_iff_eq]
      split_ifs <;> push_cast <;> ring
    unfold evalPoly
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    change _ + evalPoly (fun S => (coeffFromTerms rest (vecToNat S) : ℝ)) x = _
    rw [ih hrest]
    simp only [evalTermsInt, List.foldr_cons, Int.cast_add, Int.cast_mul]
    congr 1
    -- The unique S with vecToNat S = tw.1 is natToVec m tw.1
    let S₀ : Fin m → Bool := natToVec m tw.1
    have hS₀ : vecToNat S₀ = tw.1 := by
      -- Prove vecToNat (natToVec m k) = k for k < 2^m
      have hround : ∀ (n k : ℕ), k < 2 ^ n → vecToNat (natToVec n k) = k := by
        intro n
        induction n with
        | zero => intro k hk; simp [vecToNat]; omega
        | succ n ihn =>
          intro k hk
          unfold vecToNat
          rw [Fin.sum_univ_succ]
          simp only [natToVec, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ,
            mul_comm _ 2]
          have hdiv : k / 2 < 2 ^ n := by
            have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
            omega
          have hsub : (∑ i : Fin n, if (k / (2 * 2 ^ i.1)) % 2 == 1 then 2 * 2 ^ i.1 else 0) =
              2 * vecToNat (natToVec n (k / 2)) := by
            unfold vecToNat natToVec
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Nat.div_div_eq_div_mul]
            split_ifs <;> ring
          rw [hsub, ihn (k / 2) hdiv]
          rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod <;> simp [hmod] <;> omega
      exact hround m tw.1 htw
    rw [Finset.sum_eq_single S₀]
    · simp only [hS₀, ↓reduceIte]
      rw [← chiInt_eq_chi S₀ x, hS₀]
    · intro S _ hne
      rw [if_neg]
      intro heq
      apply hne
      exact vecToNat_injective (heq.symm.trans hS₀.symm)
    · intro hmem; exact absurd (Finset.mem_univ S₀) hmem

lemma sparsity_coeffFromTerms_le {m : ℕ} (terms : List (ℕ × ℤ)) :
    sparsity (fun S : Fin m → Bool => (coeffFromTerms terms (vecToNat S) : ℝ)) ≤ terms.length := by
  unfold sparsity
  have hmem : ∀ (L : List (ℕ × ℤ)) (k : ℕ), coeffFromTerms L k ≠ 0 → ∃ p ∈ L, p.1 = k := by
    intro L k
    induction L with
    | nil => simp [coeffFromTerms]
    | cons a rest ih =>
      intro hne
      unfold coeffFromTerms at hne
      rw [List.foldr_cons] at hne
      by_cases ha : (a.1 == k) = true
      · exact ⟨a, List.mem_cons_self .., beq_iff_eq.mp ha⟩
      · rw [if_neg ha] at hne
        rcases ih hne with ⟨p, hp, hpk⟩
        exact ⟨p, List.mem_cons_of_mem _ hp, hpk⟩
  calc (Finset.univ.filter (fun S : Fin m → Bool =>
          (coeffFromTerms terms (vecToNat S) : ℝ) ≠ 0)).card
      ≤ (terms.map Prod.fst).toFinset.card :=
        Finset.card_le_card_of_injOn vecToNat
          (fun S hS => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Int.cast_ne_zero] at hS
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
            exact hmem terms (vecToNat S) hS)
          (fun _ _ _ _ h => vecToNat_injective h)
    _ ≤ (terms.map Prod.fst).length := List.toFinset_card_le _
    _ = terms.length := List.length_map ..

/-- Master bridge: if an integer target `fInt : ℕ -> ℤ` matches `f : (Fin m -> Bool) -> ℝ`
    and `terms` has strictly positive integer margin on every `x < 2^m`, then
    `HasPTFOfSparsity f terms.length`. -/
lemma hasPTF_of_int_cert {m : ℕ} (f : (Fin m → Bool) → ℝ) (fInt : ℕ → ℤ)
    (terms : List (ℕ × ℤ))
    (hf : ∀ x : Fin m → Bool, f x = (fInt (vecToNat x) : ℝ))
    (hbound : ∀ tw ∈ terms, tw.1 < 2 ^ m)
    (hmargin : ∀ x : Fin (2 ^ m), 0 < fInt x.1 * evalTermsInt m terms x.1) :
    HasPTFOfSparsity f terms.length := by
  refine ⟨fun S => (coeffFromTerms terms (vecToNat S) : ℝ), ?_, sparsity_coeffFromTerms_le terms⟩
  intro x
  rw [hf x, evalPoly_coeffFromTerms terms hbound x]
  rw [← Int.cast_mul]
  exact Int.cast_pos.mpr (hmargin ⟨vecToNat x, vecToNat_lt x⟩)

/-! ## Integer target definitions and exact matches -/

/-- Integer version of `IP_2` on bitmasks `0..3`. -/
def ip2Int (x : ℕ) : ℤ :=
  if (x % 2 == 1) && ((x / 2) % 2 == 1) then -1 else 1

/-- Integer version of `IP_6` on bitmasks `0..63`. -/
def ip6Int (x : ℕ) : ℤ :=
  let p0 := (x % 2 == 1) && ((x / 2) % 2 == 1)
  let p1 := ((x / 4) % 2 == 1) && ((x / 8) % 2 == 1)
  let p2 := ((x / 16) % 2 == 1) && ((x / 32) % 2 == 1)
  if xor (xor p0 p1) p2 then -1 else 1

/-- Integer version of `AND_3` on bitmasks `0..7`. -/
def and3Int (x : ℕ) : ℤ :=
  if x == 0 then 1 else -1

/-- Integer version of `AND_3 ⊕ AND_3` on bitmasks `0..63`
    (low 3 bits = first argument, high 3 bits = second argument). -/
def and3XorAnd3Int (x : ℕ) : ℤ :=
  and3Int (x % 8) * and3Int (x / 8)

/-- Integer version of `AND_3 ⊕ AND_2_pad3` on bitmasks `0..63`
    (bits 0..2 = `AND_3`, bits 3..4 = `AND_2`, bit 5 ignored). -/
def and3XorAnd2Pad3Int (x : ℕ) : ℤ :=
  and3Int (x % 8) * (if (x / 8) % 4 == 0 then 1 else -1)

private lemma vecToNat_bit {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    ((vecToNat x / 2 ^ i.1) % 2 == 1) = x i := by
  have h := congrFun (natToVec_vecToNat x) i
  exact h

lemma ip2_eq_int (x : Fin 2 → Bool) : ip 1 x = (ip2Int (vecToNat x) : ℝ) := by
  unfold ip ip2Int
  have h0 : (vecToNat x % 2 == 1) = x 0 := by simpa using vecToNat_bit x 0
  have h1 : ((vecToNat x / 2) % 2 == 1) = x 1 := by simpa using vecToNat_bit x 1
  rw [h0, h1]
  have hcard : (Finset.univ.filter (fun i : Fin 1 =>
      x ⟨2 * i.1, by omega⟩ && x ⟨2 * i.1 + 1, by omega⟩)).card =
      if x 0 && x 1 then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_one]
    rfl
  rw [hcard]
  cases x 0 <;> cases x 1 <;> simp

lemma ip6_eq_int (x : Fin 6 → Bool) : ip 3 x = (ip6Int (vecToNat x) : ℝ) := by
  unfold ip ip6Int
  have h0 : (vecToNat x % 2 == 1) = x 0 := by simpa using vecToNat_bit x 0
  have h1 : ((vecToNat x / 2) % 2 == 1) = x 1 := by simpa using vecToNat_bit x 1
  have h2 : ((vecToNat x / 4) % 2 == 1) = x 2 := by simpa using vecToNat_bit x 2
  have h3 : ((vecToNat x / 8) % 2 == 1) = x 3 := by simpa using vecToNat_bit x 3
  have h4 : ((vecToNat x / 16) % 2 == 1) = x 4 := by simpa using vecToNat_bit x 4
  have h5 : ((vecToNat x / 32) % 2 == 1) = x 5 := by simpa using vecToNat_bit x 5
  rw [h0, h1, h2, h3, h4, h5]
  have hcard : (Finset.univ.filter (fun i : Fin 3 =>
      x ⟨2 * i.1, by omega⟩ && x ⟨2 * i.1 + 1, by omega⟩)).card =
      (if x 0 && x 1 then 1 else 0) + (if x 2 && x 3 then 1 else 0) +
      (if x 4 && x 5 then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three]
    rfl
  rw [hcard]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> simp

lemma and3_eq_int (x : Fin 3 → Bool) : andBool 3 x = (and3Int (vecToNat x) : ℝ) := by
  unfold andBool and3Int
  have hzero : vecToNat x = 0 ↔ ∀ i : Fin 3, x i = false := by
    constructor
    · intro h i
      have hb := vecToNat_bit x i
      rw [h] at hb
      simpa using hb.symm
    · intro hall
      unfold vecToNat
      exact Finset.sum_eq_zero fun i _ => by simp [hall i]
  by_cases hall : ∀ i : Fin 3, x i = false
  · have hz : vecToNat x = 0 := hzero.mpr hall
    simp [hall, hz]
  · have hnz : vecToNat x ≠ 0 := fun h => hall (hzero.mp h)
    simp [hall, hnz]

lemma vecToNat_split_3_3 (z : Fin 6 → Bool) :
    vecToNat z = vecToNat (leftVec (m₁ := 3) (m₂ := 3) z) +
      8 * vecToNat (rightVec (m₁ := 3) (m₂ := 3) z) := by
  unfold vecToNat leftVec rightVec
  rw [Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_three]
  change (if z 0 then 2 ^ 0 else 0) + (if z 1 then 2 ^ 1 else 0) + (if z 2 then 2 ^ 2 else 0) +
      (if z 3 then 2 ^ 3 else 0) + (if z 4 then 2 ^ 4 else 0) + (if z 5 then 2 ^ 5 else 0) =
    ((if z 0 then 2 ^ 0 else 0) + (if z 1 then 2 ^ 1 else 0) + (if z 2 then 2 ^ 2 else 0)) +
      8 * ((if z 3 then 2 ^ 0 else 0) + (if z 4 then 2 ^ 1 else 0) + (if z 5 then 2 ^ 2 else 0))
  have h3 : (if z 3 then (2 ^ 3 : ℕ) else 0) = 8 * (if z 3 then 2 ^ 0 else 0) := by cases z 3 <;> rfl
  have h4 : (if z 4 then (2 ^ 4 : ℕ) else 0) = 8 * (if z 4 then 2 ^ 1 else 0) := by cases z 4 <;> rfl
  have h5 : (if z 5 then (2 ^ 5 : ℕ) else 0) = 8 * (if z 5 then 2 ^ 2 else 0) := by cases z 5 <;> rfl
  rw [h3, h4, h5]
  ring

lemma and3XorAnd3_eq_int (z : Fin 6 → Bool) :
    xorProd (andBool 3) (andBool 3) z = (and3XorAnd3Int (vecToNat z) : ℝ) := by
  unfold xorProd and3XorAnd3Int
  rw [and3_eq_int, and3_eq_int, Int.cast_mul]
  have hsplit := vecToNat_split_3_3 z
  have hlt : vecToNat (leftVec (m₁ := 3) (m₂ := 3) z) < 8 := vecToNat_lt _
  have hmod : vecToNat z % 8 = vecToNat (leftVec (m₁ := 3) (m₂ := 3) z) := by omega
  have hdiv : vecToNat z / 8 = vecToNat (rightVec (m₁ := 3) (m₂ := 3) z) := by omega
  rw [hmod, hdiv]

lemma and3XorAnd2Pad3_eq_int (z : Fin 6 → Bool) :
    xorProd (andBool 3) and2Pad3 z = (and3XorAnd2Pad3Int (vecToNat z) : ℝ) := by
  unfold xorProd and3XorAnd2Pad3Int
  rw [and3_eq_int, Int.cast_mul]
  have hsplit := vecToNat_split_3_3 z
  have hlt : vecToNat (leftVec (m₁ := 3) (m₂ := 3) z) < 8 := vecToNat_lt _
  have hmod : vecToNat z % 8 = vecToNat (leftVec (m₁ := 3) (m₂ := 3) z) := by omega
  have hdiv : vecToNat z / 8 = vecToNat (rightVec (m₁ := 3) (m₂ := 3) z) := by omega
  rw [hmod, hdiv]
  congr 1
  have hrv : vecToNat (rightVec (m₁ := 3) (m₂ := 3) z) =
      (if z 3 then 1 else 0) + (if z 4 then 2 else 0) + (if z 5 then 4 else 0) := by
    unfold vecToNat rightVec
    rw [Fin.sum_univ_three]
    rfl
  rw [hrv]
  unfold and2Pad3
  have hr0 : rightVec (m₁ := 3) (m₂ := 3) z 0 = z 3 := rfl
  have hr1 : rightVec (m₁ := 3) (m₂ := 3) z 1 = z 4 := rfl
  rw [hr0, hr1]
  cases z 3 <;> cases z 4 <;> cases z 5 <;> norm_num

/-! ## Explicit verified PTF certificates -/

/-- Exact 3-monomial PTF for `IP_2`: `1 + x_0 + x_1`. -/
def ip2Terms : List (ℕ × ℤ) := [(0, 1), (1, 1), (2, 1)]

/-- Exact 4-monomial PTF for `AND_3`: `-2 + x_0 + x_1 + x_2`. -/
def and3Terms : List (ℕ × ℤ) := [(0, -2), (1, 1), (2, 1), (4, 1)]

/-- Exact 3-monomial PTF for padded `AND_2` on 3 bits: `-1 + x_0 + x_1`. -/
def and2Pad3Terms : List (ℕ × ℤ) := [(0, -1), (1, 1), (2, 1)]

/-- Explicit 26-monomial integer PTF for `IP_6` (strictly fewer than `3^3 = 27` monomials). -/
def ip6Terms : List (ℕ × ℤ) :=
  [(0, 5), (4, 8), (5, 8), (6, 10), (9, 6),
   (12, -7), (13, -11), (14, -11), (26, 7), (32, 13),
   (34, 7), (37, 16), (38, 10), (42, 4), (43, -12),
   (44, -11), (45, -13), (46, -17), (48, -14), (50, -12),
   (53, -13), (54, -11), (59, 11), (60, 10), (61, 8),
   (62, 16)]

/-- Explicit 15-monomial integer PTF for `AND_3 ⊕ AND_3` (strictly fewer than `4 * 4 = 16`).
    Masks are swapped `(low 3 bits <-> high 3 bits)` to match `leftVec` = low 3 bits,
    `rightVec` = high 3 bits. -/
def and3XorAnd3Terms : List (ℕ × ℤ) :=
  [(0, 39), (24, -15), (48, -13), (56, -15), (4, -17),
   (52, 11), (60, 9), (5, -19), (29, 11), (53, 9),
   (6, -17), (46, 9), (62, 9), (7, -7), (39, 9)]

/-- Explicit 11-monomial integer PTF for `AND_3 ⊕ AND_2_pad3` (strictly fewer than `4 * 3 = 12`).
    Bits 0..2 are `AND_3`, bits 3..4 are `AND_2`, bit 5 is unused (`< 32`). -/
def and3XorAnd2Pad3Terms : List (ℕ × ℤ) :=
  [(0, 7), (8, -7), (16, -7), (24, -9), (25, 5),
   (18, 5), (3, -7), (12, 9), (5, -3), (23, 3), (31, 5)]

private lemma ip2Terms_margin : ∀ x : Fin 4, 0 < ip2Int x.1 * evalTermsInt 2 ip2Terms x.1 := by
  decide

private lemma and3Terms_margin : ∀ x : Fin 8, 0 < and3Int x.1 * evalTermsInt 3 and3Terms x.1 := by
  decide

private lemma and2Pad3Terms_margin :
    ∀ x : Fin 8, 0 < (if x.1 % 4 == 0 then (1 : ℤ) else -1) * evalTermsInt 3 and2Pad3Terms x.1 := by
  decide

private lemma ip6Terms_margin : ∀ x : Fin 64, 0 < ip6Int x.1 * evalTermsInt 6 ip6Terms x.1 := by
  decide

private lemma and3XorAnd3Terms_margin :
    ∀ x : Fin 64, 0 < and3XorAnd3Int x.1 * evalTermsInt 6 and3XorAnd3Terms x.1 := by
  decide

private lemma and3XorAnd2Pad3Terms_margin :
    ∀ x : Fin 64, 0 < and3XorAnd2Pad3Int x.1 * evalTermsInt 6 and3XorAnd2Pad3Terms x.1 := by
  decide

/-! ## Main Theorem 1: Exact PTF sparsity of `IP_2`, `AND_3`, and `and2Pad3` -/

theorem ip2_has_ptf_3 : HasPTFOfSparsity (ip 1) 3 :=
  hasPTF_of_int_cert (ip 1) ip2Int ip2Terms ip2_eq_int (by decide) ip2Terms_margin

theorem ip2_exact_ptf_sparsity :
    HasPTFOfSparsity (ip 1) 3 ∧ ∀ c, SignRepresents c (ip 1) → 3 ≤ sparsity c :=
  ⟨ip2_has_ptf_3, ip2_ptf_lower_bound⟩

theorem and3_exact_ptf_sparsity :
    HasPTFOfSparsity (andBool 3) 4 ∧ ∀ c, SignRepresents c (andBool 3) → 4 ≤ sparsity c :=
  ⟨hasPTF_of_int_cert (andBool 3) and3Int and3Terms and3_eq_int (by decide) and3Terms_margin,
   andBool_ptf_lower_bound 3 (by omega)⟩

theorem and2Pad3_exact_ptf_sparsity :
    HasPTFOfSparsity and2Pad3 3 ∧ ∀ c, SignRepresents c and2Pad3 → 3 ≤ sparsity c := by
  refine ⟨?_, and2Pad3_ptf_lower_bound⟩
  refine hasPTF_of_int_cert and2Pad3 (fun x => if x % 4 == 0 then 1 else -1) and2Pad3Terms
    ?_ (by decide) and2Pad3Terms_margin
  intro x
  unfold and2Pad3 vecToNat
  rw [Fin.sum_univ_three]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-! ## Main Theorem 2: Refutation of Srikanth Srinivasan's `3^n` Conjecture for `IP_6` and all `n >= 3` -/

/-- `IP_6` admits a 26-monomial PTF (`26 < 27 = 3^3`), refuting Srinivasan's conjecture at `n = 3`. -/
theorem ip6_has_ptf_26 : HasPTFOfSparsity (ip 3) 26 :=
  hasPTF_of_int_cert (ip 3) ip6Int ip6Terms ip6_eq_int (by decide) ip6Terms_margin

/-- Helper: `ip (a + b)` equals `xorProd (ip a) (ip b)` up to the definitional cast `2*(a+b) = 2*a + 2*b`. -/
lemma ip_add_has_ptf {a b s t : ℕ}
    (ha : HasPTFOfSparsity (ip a) s) (hb : HasPTFOfSparsity (ip b) t) :
    HasPTFOfSparsity (ip (a + b)) (s * t) := by
  have hprod := xorProd_has_ptf ha hb
  -- Cast between `Fin (2 * a + 2 * b)` and `Fin (2 * (a + b))`
  have heq : 2 * a + 2 * b = 2 * (a + b) := by omega
  rcases hprod with ⟨c, hc, hsp⟩
  let castVec : (Fin (2 * (a + b)) → Bool) ≃ (Fin (2 * a + 2 * b) → Bool) :=
    Equiv.arrowCongr (finCongr heq.symm) (Equiv.refl Bool)
  refine ⟨fun S => c (castVec S), ?_, ?_⟩
  · intro x
    have hchi : ∀ S : Fin (2 * (a + b)) → Bool, chi S x = chi (castVec S) (castVec x) := by
      intro S
      unfold chi dotParity
      have hcard : (Finset.univ.filter (fun i : Fin (2 * (a + b)) => S i && x i)).card =
          (Finset.univ.filter (fun j : Fin (2 * a + 2 * b) => castVec S j && castVec x j)).card := by
        refine Finset.card_bij (fun i _ => finCongr heq.symm i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simpa [castVec] using hi
        · intro i₁ _ i₂ _ h12; exact (finCongr heq.symm).injective h12
        · intro j hj
          refine ⟨finCongr heq j, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [castVec] using hj
      rw [hcard]
    have heval : evalPoly (fun S => c (castVec S)) x = evalPoly c (castVec x) := by
      unfold evalPoly
      simp_rw [hchi]
      exact Equiv.sum_comp castVec (fun S => c S * chi S (castVec x))
    have hip : ip (a + b) x = xorProd (ip a) (ip b) (castVec x) := by
      unfold ip xorProd leftVec rightVec
      have hcard : (Finset.univ.filter (fun i : Fin (a + b) =>
          x ⟨2 * i.1, by omega⟩ && x ⟨2 * i.1 + 1, by omega⟩)).card =
          (Finset.univ.filter (fun i : Fin a =>
            castVec x ⟨2 * i.1, by omega⟩ && castVec x ⟨2 * i.1 + 1, by omega⟩)).card +
          (Finset.univ.filter (fun j : Fin b =>
            castVec x ⟨2 * a + 2 * j.1, by omega⟩ && castVec x ⟨2 * a + (2 * j.1 + 1), by omega⟩)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_add,
            Finset.card_eq_sum_ones, Finset.sum_filter,
            Finset.card_eq_sum_ones, Finset.sum_filter]
        have hadd : ∀ {p q r s : ℕ}, p = r → q = s → p + q = r + s := by
          intro p q r s hp hq; rw [hp, hq]
        refine hadd ?_ ?_
        · refine Finset.sum_congr rfl fun i _ => ?_
          refine if_congr ?_ rfl rfl
          simp only [Fin.val_castAdd, castVec, Equiv.arrowCongr_apply, Equiv.refl_apply,
            finCongr_symm, finCongr_apply, Fin.cast_mk] <;> rfl
        · refine Finset.sum_congr rfl fun j _ => ?_
          refine if_congr ?_ rfl rfl
          simp only [Fin.val_natAdd, castVec, Equiv.arrowCongr_apply, Equiv.refl_apply,
            finCongr_symm, finCongr_apply, Fin.cast_mk]
          have hA : (⟨2 * (a + j.1), by omega⟩ : Fin (2 * (a + b))) =
              ⟨2 * a + 2 * j.1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hB : (⟨2 * (a + j.1) + 1, by omega⟩ : Fin (2 * (a + b))) =
              ⟨2 * a + (2 * j.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hA, hB] <;> rfl
      rw [hcard, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one
        (Finset.univ.filter (fun i : Fin a =>
          castVec x ⟨2 * i.1, by omega⟩ && castVec x ⟨2 * i.1 + 1, by omega⟩)).card with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one
        (Finset.univ.filter (fun j : Fin b =>
          castVec x ⟨2 * a + 2 * j.1, by omega⟩ && castVec x ⟨2 * a + (2 * j.1 + 1), by omega⟩)).card with h2 | h2 <;>
      (simp only [h1, h2]; norm_num)
    rw [hip, heval]
    exact hc (castVec x)
  · unfold sparsity at hsp ⊢
    have hcard_eq : (Finset.univ.filter (fun S => c (castVec S) ≠ 0)).card =
        (Finset.univ.filter (fun S => c S ≠ 0)).card := by
      refine Finset.card_bij (fun S _ => castVec S) ?_ ?_ ?_
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS
      · intro a _ b _ h; exact castVec.injective h
      · intro T hT
        refine ⟨castVec.symm T, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        simpa using hT
    rw [hcard_eq]
    exact hsp

lemma ip0_has_ptf_1 : HasPTFOfSparsity (ip 0) 1 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro x
    have hip0 : ip 0 x = 1 := by simp [ip]
    have heval : evalPoly (fun _ : Fin 0 → Bool => (1 : ℝ)) x = 1 := by
      simp [evalPoly, chi, dotParity]
    rw [hip0, heval]; norm_num
  · unfold sparsity
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)).card = 1 := by simp
    exact le_trans (Finset.card_filter_le _ _) (le_of_eq hcard)

lemma ip_mul3_has_ptf (q : ℕ) : HasPTFOfSparsity (ip (3 * q)) (26 ^ q) := by
  induction q with
  | zero => simpa using ip0_has_ptf_1
  | succ q ih =>
    have h := ip_add_has_ptf ih ip6_has_ptf_26
    have heq : 3 * q + 3 = 3 * (q + 1) := by omega
    rw [heq, ← pow_succ] at h
    exact h

/-- **Universal refutation of Srikanth Srinivasan's 2010 conjecture**:
    For every integer `n >= 3`, `IP_{2n}` admits a PTF of sparsity at most
    `26^(n / 3) * 3^(n % 3) < 3^n`. -/
theorem srinivasan_refuted_all_n (n : ℕ) (hn : 3 ≤ n) :
    HasPTFOfSparsity (ip n) (26 ^ (n / 3) * 3 ^ (n % 3)) ∧
    26 ^ (n / 3) * 3 ^ (n % 3) < 3 ^ n := by
  have hrem : HasPTFOfSparsity (ip (n % 3)) (3 ^ (n % 3)) := by
    have hlt : n % 3 < 3 := Nat.mod_lt n (by omega)
    interval_cases (n % 3)
    · simpa using ip0_has_ptf_1
    · simpa using ip2_has_ptf_3
    · simpa using ip_add_has_ptf ip2_has_ptf_3 ip2_has_ptf_3
  have hptf : HasPTFOfSparsity (ip n) (26 ^ (n / 3) * 3 ^ (n % 3)) := by
    have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    have h := ip_add_has_ptf (ip_mul3_has_ptf (n / 3)) hrem
    rwa [hdiv] at h
  refine ⟨hptf, ?_⟩
  have hq : 1 ≤ n / 3 := by omega
  have hpow : 26 ^ (n / 3) < 27 ^ (n / 3) :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h27 : 27 ^ (n / 3) * 3 ^ (n % 3) = 3 ^ n := by
    calc 27 ^ (n / 3) * 3 ^ (n % 3)
        = (3 ^ 3) ^ (n / 3) * 3 ^ (n % 3) := by norm_num
      _ = 3 ^ (3 * (n / 3)) * 3 ^ (n % 3) := by rw [← pow_mul]
      _ = 3 ^ (3 * (n / 3) + n % 3) := by rw [← pow_add]
      _ = 3 ^ n := by rw [Nat.div_add_mod]
  rw [← h27]
  exact Nat.mul_lt_mul_of_pos_right hpow (by positivity)

/-! ## Main Theorem 3: Refutation of Rocco Servedio's PTF Sparsity Multiplicativity Conjecture -/

/-- **Symmetric refutation of Rocco Servedio's conjecture**:
    `f = g = AND_3 : {-1, 1}^3 -> {-1, 1}` both require exact PTF sparsity `4` over all `ℝ`,
    yet `f ⊕ g : {-1, 1}^6 -> {-1, 1}` admits an explicit 15-monomial PTF (`15 < 16 = 4 * 4`). -/
theorem servedio_refuted_symmetric :
    (∀ c, SignRepresents c (andBool 3) → 4 ≤ sparsity c) ∧
    HasPTFOfSparsity (xorProd (andBool 3) (andBool 3)) 15 ∧
    15 < 4 * 4 := by
  refine ⟨andBool_ptf_lower_bound 3 (by omega), ?_, by norm_num⟩
  exact hasPTF_of_int_cert (xorProd (andBool 3) (andBool 3)) and3XorAnd3Int and3XorAnd3Terms
    and3XorAnd3_eq_int (by decide) and3XorAnd3Terms_margin

/-- **Minimal-sparsity refutation of Rocco Servedio's conjecture on `{-1, 1}^3`**:
    `f = AND_3` requires sparsity `4`, `g = and2Pad3` requires sparsity `3`,
    yet `f ⊕ g` admits an explicit 11-monomial PTF (`11 < 12 = 4 * 3`). -/
theorem servedio_refuted_minimal :
    (∀ c, SignRepresents c (andBool 3) → 4 ≤ sparsity c) ∧
    (∀ c, SignRepresents c and2Pad3 → 3 ≤ sparsity c) ∧
    HasPTFOfSparsity (xorProd (andBool 3) and2Pad3) 11 ∧
    11 < 4 * 3 := by
  refine ⟨andBool_ptf_lower_bound 3 (by omega), and2Pad3_ptf_lower_bound, ?_, by norm_num⟩
  exact hasPTF_of_int_cert (xorProd (andBool 3) and2Pad3) and3XorAnd2Pad3Int and3XorAnd2Pad3Terms
    and3XorAnd2Pad3_eq_int (by decide) and3XorAnd2Pad3Terms_margin

/-- Iterated direct product of `r` copies of a function `h` on `m` bits. -/
def iterProd {m : ℕ} (h : (Fin m → Bool) → ℝ) : (r : ℕ) → (Fin (r * m) → Bool) → ℝ
  | 0, _ => 1
  | r + 1, z =>
    have heq : r * m + m = (r + 1) * m := by ring
    let z' : Fin (r * m + m) → Bool := fun i => z (finCongr heq i)
    xorProd (iterProd h r) h z'

/-- **Exponential-factor separation against Servedio's multiplicativity**:
    For every `r >= 1`, the `r`-fold product of `AND_3 ⊕ AND_3` (representing `2r` copies
    of `AND_3`, each requiring sparsity `4`) admits a PTF of sparsity at most `15^r < 16^r = 4^(2r)`. -/
theorem servedio_exponential_separation (r : ℕ) (hr : 1 ≤ r) :
    HasPTFOfSparsity (iterProd (xorProd (andBool 3) (andBool 3)) r) (15 ^ r) ∧
    15 ^ r < 4 ^ (2 * r) := by
  have hptf : ∀ t : ℕ, HasPTFOfSparsity (iterProd (xorProd (andBool 3) (andBool 3)) t) (15 ^ t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro x
        simp [iterProd, evalPoly, chi, dotParity]
      · unfold sparsity
        have hcard : (Finset.univ : Finset (Fin (0 * 6) → Bool)).card = 1 := by simp
        exact le_trans (Finset.card_filter_le _ _) (le_of_eq hcard)
    | succ t ih =>
      have h15 := servedio_refuted_symmetric.2.1
      have hprod := xorProd_has_ptf ih h15
      have heq : t * 6 + 6 = (t + 1) * 6 := by ring
      rcases hprod with ⟨c, hc, hsp⟩
      let castVec : (Fin ((t + 1) * 6) → Bool) ≃ (Fin (t * 6 + 6) → Bool) :=
        Equiv.arrowCongr (finCongr heq.symm) (Equiv.refl Bool)
      refine ⟨fun S => c (castVec S), ?_, ?_⟩
      · intro x
        have hchi : ∀ S : Fin ((t + 1) * 6) → Bool, chi S x = chi (castVec S) (castVec x) := by
          intro S; unfold chi dotParity
          have hcard : (Finset.univ.filter (fun i : Fin ((t + 1) * 6) => S i && x i)).card =
              (Finset.univ.filter (fun j : Fin (t * 6 + 6) => castVec S j && castVec x j)).card := by
            refine Finset.card_bij (fun i _ => finCongr heq.symm i) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              simpa [castVec] using hi
            · intro i₁ _ i₂ _ h12; exact (finCongr heq.symm).injective h12
            · intro j hj
              refine ⟨finCongr heq j, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              simpa [castVec] using hj
          rw [hcard]
        have heval : evalPoly (fun S => c (castVec S)) x = evalPoly c (castVec x) := by
          unfold evalPoly; simp_rw [hchi]
          exact Equiv.sum_comp castVec (fun S => c S * chi S (castVec x))
        have hf : iterProd (xorProd (andBool 3) (andBool 3)) (t + 1) x =
            xorProd (iterProd (xorProd (andBool 3) (andBool 3)) t)
              (xorProd (andBool 3) (andBool 3)) (castVec x) := by
          rfl
        rw [hf, heval]
        exact hc (castVec x)
      · unfold sparsity at hsp ⊢
        have hcard_eq : (Finset.univ.filter (fun S => c (castVec S) ≠ 0)).card =
            (Finset.univ.filter (fun S => c S ≠ 0)).card := by
          refine Finset.card_bij (fun S _ => castVec S) ?_ ?_ ?_
          · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS
          · intro a _ b _ h; exact castVec.injective h
          · intro T hT
            refine ⟨castVec.symm T, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
            simpa using hT
        rw [hcard_eq, pow_succ]
        exact hsp
  refine ⟨hptf r, ?_⟩
  rw [pow_mul]
  exact Nat.pow_lt_pow_left (by norm_num) (by omega)

/-! ## Anti-loophole completeness: `{0, 1}` monomial basis representation of `IP_{2n}` -/

/-- Exact `{0, 1}`-monomial expansion of `IP_{2n}(x) = ∏_{i < n} (1 - 2 x_{2i} x_{2i+1})`:
    sums over the `2^n` subsets `A ⊆ Fin n`, each contributing `(-2)^|A| ∏_{i ∈ A} x_{2i} x_{2i+1}`. -/
def ipZeroOneExpansion (n : ℕ) (x : Fin (2 * n) → Bool) : ℝ :=
  ∑ A : Finset (Fin n),
    ((-2 : ℝ) ^ A.card) * ∏ i ∈ A, ((if x ⟨2 * i.1, by omega⟩ then (1 : ℝ) else 0) *
      (if x ⟨2 * i.1 + 1, by omega⟩ then (1 : ℝ) else 0))

/-- In the `{0, 1}` monomial basis, `IP_{2n}` is *identically equal* to a `2^n`-monomial polynomial
    (`2^n < 3^n` for every `n >= 1`), confirming that Srinivasan's `3^n` conjecture fails under
    both the standard `{-1, 1}` Walsh-Fourier basis and the `{0, 1}` basis. -/
theorem ip_zero_one_exact_2_pow_n (n : ℕ) (hn : 1 ≤ n) :
    (∀ x : Fin (2 * n) → Bool, ipZeroOneExpansion n x = ip n x) ∧
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
    2 ^ n < 3 ^ n := by
  refine ⟨?_, by simp, Nat.pow_lt_pow_left (by norm_num) (by omega)⟩
  intro x
  -- Expand ∏_{i : Fin n} (1 + (-2) * a_i * b_i) via Finset.prod_add
  let g : Fin n → ℝ := fun i =>
    (-2 : ℝ) * ((if x ⟨2 * i.1, by omega⟩ then (1 : ℝ) else 0) *
      (if x ⟨2 * i.1 + 1, by omega⟩ then (1 : ℝ) else 0))
  have hexp : ∏ i : Fin n, (g i + 1) = ipZeroOneExpansion n x := by
    rw [Finset.prod_add, Finset.powerset_univ]
    unfold ipZeroOneExpansion
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Finset.prod_const_one, mul_one, g, Finset.prod_mul_distrib, Finset.prod_const]
  rw [← hexp]
  -- Evaluate each factor: g i + 1 = if (x_{2i} && x_{2i+1}) then -1 else 1
  have hfac : ∀ i : Fin n,
      g i + 1 = if x ⟨2 * i.1, by omega⟩ && x ⟨2 * i.1 + 1, by omega⟩ then (-1 : ℝ) else 1 := by
    intro i
    simp only [g]
    cases x ⟨2 * i.1, by omega⟩ <;> cases x ⟨2 * i.1 + 1, by omega⟩ <;> norm_num
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  unfold ip
  rcases Nat.mod_two_eq_zero_or_one
    (Finset.univ.filter (fun i : Fin n =>
      x ⟨2 * i.1, by omega⟩ && x ⟨2 * i.1 + 1, by omega⟩)).card with h0 | h1
  · simp only [h0, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte]
    exact Even.neg_one_pow (Nat.even_iff.mpr h0)
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr h1)

end FORM20164
