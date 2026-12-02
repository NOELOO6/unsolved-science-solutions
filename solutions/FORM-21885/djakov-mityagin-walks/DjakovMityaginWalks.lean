import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Exact Closed Form and Asymptotics for Djakov–Mityagin Question 6 (`FORM-21885`)

Formal verification of results completely resolving Question 6 (and Eq. (26)) of:
  Plamen Djakov and Boris Mityagin,
  *Combinatorial Identities Related to Eigenfunction Decompositions of Hill Operators:
  Open Questions*,
  *Integral Equations and Operator Theory* **73** (2012), 149–155 (`arXiv:1210.0835`),
  DOI `10.1007/s00020-012-2016-2` (Unsolved Science ID `FORM-21885`).

## Main Results Formalized (Zero `sorry`, Standard Axioms Only)

1. **Exact Literal Walk Formalization (Section 1):**
   - Directly formalizes admissible walks `X_n(κ)` from `-n` to `+n` with step set
     `F = {-2, +4}` (`R = 1, S = 2`), vertex sequence `j(t) = -n + ∑_{i < t} x(i)` avoiding `±n`,
     weight `h₁(x) = ∏_{t=1}^{ν} (n² - j(t)²)⁻¹`, and walk sums `B_κ(n) = ∑_{x ∈ X_n(κ)} h₁(x)`
     (Eqs. (4)–(9), (21)–(26)).
   - Proves the exact step-count constraint `2(L - κ) = n + κ` (`admissible_length_eq`),
     establishing `X_{2m+1}(κ) = ∅` for even `κ`, `L = m + 2` for `κ = 1`, and `L = m + 5` for `κ = 3`.

2. **Stage-1 Telescoping & Djakov–Mityagin Eq. (26) (Section 2–3):**
   - Proves the exact closed form for the inner walk sum (`leftSum'_closed`):
     `∑_{a=0}^{b} (∏_{i=1}^{a} w(2i)) (∏_{i=a}^{b-1} w(2i - 1)) = ((m+1-b)(2b-1)(2b-m) / (m(m+1))) ∏_{i=1}^{b} w(2i)`
     where `w(k) = (k(2m + 1 - k))⁻¹`.
   - Deduces `B_1(2m + 1) = 0` for all `m ≥ 1` (`B1_eq_zero`, Eq. (26)) and `B_1(1) = -1/4` (`B1_zero_val`).

3. **Exact Closed-Form Resolution of Question 6 via Stage-2 Gosper Telescoping (Section 4):**
   - Establishes the exact bijection between `X_{2m+1}(3)` and
     `{(0,0,0), (m+2,m+2,m+2)} ⊔ {(a,b,c) : 2 ≤ b ≤ m, 0 ≤ a ≤ b, b ≤ c ≤ m+2}` (`walk3_admissible_iff`),
     factoring the middle sum into `∑_{b=2}^{m} LeftSum(b) · LeftSum(m + 2 - b)`.
   - Constructs an explicit degree-5 polynomial Gosper antidifference `Q(m, b) · T(m, b)`
     (`stage2_telescope_step`) and proves the **exact closed-form formula for ALL `m ≥ 2`** (`B3_closed_form`):
       `B_3(2m + 1) = 3(m + 2) / (2^(2m + 11) * m^3 * (m + 1)^3 * (2m - 1) * (2m + 3) * (2m - 1)!)`
     together with the exact boundary values `B_3(1) = 1 / 36864` (`B3_m0`) and
     `B_3(3) = 1 / 2949120` (`B3_m1`).

4. **Asymptotics, Refutation of Literal Eq. (27), and Spectral-Ratio Decay (Section 5):**
   - Proves strict positivity `0 < B_3(2m + 1)` for all `m : ℕ` (`B3_pos`).
   - Proves the exact asymptotic formula (`B3_asymptotic_tendsto`):
       `B_3(2m + 1) / (3 / (2^13 * m^7 * 4^m * (2m - 1)!)) → 1` as `m → ∞`.
   - **Disproves the literal inequality Eq. (27)** (`B3_refutes_literal_eq27`): for EVERY `C > 0`,
     `|B_3(2m + 1)| < C^m / m!` for all sufficiently large `m` (because `(2m - 1)!` grows like
     `4^m (m!)²`, not `m!`).
   - Proves the **sharp `(2m)!`-scale lower bound** (`B3_sharp_two_m_factorial_lower_bound`) and
     the super-exponential decay of the spectral ratio
     `(|a|^(2m+1) / (4^(2m) * ((2m)!)^2)) / (|a|^3 * |b|^(m+2) * B_3(2m+1)) → 0`
     (`spectral_ratio_tendsto_zero`) connecting directly to Djakov–Mityagin Criterion 3 for
     antiperiodic Hill operators with `v(x) = a e^{-2ix} + b e^{4ix}`.
-/

open scoped BigOperators
open Finset Filter

namespace DjakovMityaginWalks

/-!
## Section 1: Exact Literal Definitions of Admissible Walks `X_n(κ)` and `B_κ(n)`
-/

/-- Permitted steps in `F = {-2, +4}` (`R = 1, S = 2`). -/
def stepOfBool (b : Bool) : ℤ := if b then -2 else 4

/-- Vertex `j(t) = -n + ∑_{i < t} x(i)` of a walk `x : Fin L → ℤ` starting at `-n`
(Djakov–Mityagin Eqs. (6)–(7)). -/
def vertex (n : ℕ) {L : ℕ} (x : Fin L → ℤ) (t : ℕ) : ℤ :=
  -(n : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < t), x i

/-- Admissibility of a walk `x : Fin L → ℤ` in `X_n(κ)` for `F = {-2, +4}`:
1. every step lies in `{-2, +4}`,
2. exactly `κ` steps equal `-2` (Eq. (22)),
3. the walk terminates at `+n` (Eq. (5)),
4. every intermediate vertex `j(t)` (`1 ≤ t ≤ L - 1`) satisfies `j(t) ≠ ±n` (Eq. (8)). -/
def IsAdmissible (n κ : ℕ) {L : ℕ} (x : Fin L → ℤ) : Prop :=
  (∀ i : Fin L, x i = -2 ∨ x i = 4) ∧
  (Finset.univ.filter (fun i : Fin L => x i = -2)).card = κ ∧
  vertex n x L = (n : ℤ) ∧
  ∀ t : Fin (L - 1), vertex n x (t.val + 1) ≠ -(n : ℤ) ∧ vertex n x (t.val + 1) ≠ (n : ℤ)

instance (n κ L : ℕ) (x : Fin L → ℤ) : Decidable (IsAdmissible n κ x) := by
  unfold IsAdmissible
  infer_instance

/-- The exact finite set `X_n(κ)` of all admissible length-`L` walks from `-n` to `+n`
with step set `F = {-2, +4}` and `κ` negative steps. -/
def XWalkFinset (n κ L : ℕ) : Finset (Fin L → ℤ) :=
  ((Finset.univ : Finset (Fin L → Bool)).image (fun b i => stepOfBool (b i))).filter
    (fun x => IsAdmissible n κ x)

lemma mem_XWalkFinset_iff (n κ L : ℕ) (x : Fin L → ℤ) :
    x ∈ XWalkFinset n κ L ↔ IsAdmissible n κ x := by
  unfold XWalkFinset
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact And.right
  · intro hx
    refine ⟨⟨fun i => decide (x i = -2), funext fun i => ?_⟩, hx⟩
    rcases hx.1 i with h | h <;> simp [stepOfBool, h]

/-- Walk weight `h₁(x) = ∏_{t=1}^{ν} (n² - j(t)²)⁻¹` (Djakov–Mityagin Eq. (9)). -/
def h1Weight (n : ℕ) {L : ℕ} (x : Fin L → ℤ) : ℚ :=
  ∏ t : Fin (L - 1), (((n : ℚ) ^ 2 - (vertex n x (t.val + 1) : ℚ) ^ 2)⁻¹)

/-- Combinatorial walk sum `B_κ(n) = ∑_{x ∈ X_n(κ)} h₁(x)` (Djakov–Mityagin Section 6). -/
def BSeq (n κ L : ℕ) : ℚ :=
  ∑ x ∈ XWalkFinset n κ L, h1Weight n x

/-- Exact formula for `vertex n x t` in terms of the number of `-2` steps strictly before time `t`. -/
lemma vertex_eq_of_neg_count (n : ℕ) {L : ℕ} (x : Fin L → ℤ)
    (hsteps : ∀ i : Fin L, x i = -2 ∨ x i = 4) {t : ℕ} (ht : t ≤ L) :
    vertex n x t =
      2 * (2 * (t : ℤ) -
        3 * ((Finset.univ.filter (fun i : Fin L => i.val < t ∧ x i = -2)).card : ℤ)) -
      (n : ℤ) := by
  unfold vertex
  set S : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val < t)
  have hS_card : S.card = t := by
    have hbij : S = (Finset.range t).attach.image
        (fun k => (⟨k.1, by have := Finset.mem_range.1 k.2; omega⟩ : Fin L)) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i.val, hi, Fin.ext rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact hk
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun i => x i = -2) x).symm
  have hSneg : S.filter (fun i => x i = -2) =
      Finset.univ.filter (fun i : Fin L => i.val < t ∧ x i = -2) := by
    ext i; simp [S]
  have hsum_neg : ∑ i ∈ S.filter (fun i => x i = -2), x i =
      (-2 : ℤ) * ((S.filter (fun i => x i = -2)).card : ℤ) := by
    calc ∑ i ∈ S.filter (fun i => x i = -2), x i
        = ∑ _i ∈ S.filter (fun i => x i = -2), (-2 : ℤ) :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.1 hi).2
      _ = ((S.filter (fun i => x i = -2)).card : ℤ) * (-2 : ℤ) := by simp
      _ = (-2 : ℤ) * ((S.filter (fun i => x i = -2)).card : ℤ) := by ring
  have hsum_pos : ∑ i ∈ S.filter (fun i => ¬ x i = -2), x i =
      (4 : ℤ) * ((S.filter (fun i => ¬ x i = -2)).card : ℤ) := by
    calc ∑ i ∈ S.filter (fun i => ¬ x i = -2), x i
        = ∑ _i ∈ S.filter (fun i => ¬ x i = -2), (4 : ℤ) :=
          Finset.sum_congr rfl fun i hi => by
            have hne := (Finset.mem_filter.1 hi).2
            rcases hsteps i with h | h
            · exact (hne h).elim
            · exact h
      _ = ((S.filter (fun i => ¬ x i = -2)).card : ℤ) * (4 : ℤ) := by simp
      _ = (4 : ℤ) * ((S.filter (fun i => ¬ x i = -2)).card : ℤ) := by ring
  have hcard_split : (S.filter (fun i => x i = -2)).card +
      (S.filter (fun i => ¬ x i = -2)).card = t := by
    have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => x i = -2) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hS_card] at h1
    exact h1
  have hcard_z : ((S.filter (fun i => ¬ x i = -2)).card : ℤ) =
      (t : ℤ) - ((S.filter (fun i => x i = -2)).card : ℤ) := by omega
  rw [hsplit, hsum_neg, hsum_pos, hcard_z, hSneg]
  ring

/-- **Exact Step-Count Constraint (Djakov–Mityagin Eq. (24)–(25)):**
Every admissible walk in `X_n(κ)` of length `L` satisfies `κ ≤ L` and `2(L - κ) = n + κ`.
In particular, for `n = 2m + 1`, `X_{2m+1}(κ) = ∅` whenever `κ` is even, `L = m + 2` for `κ = 1`,
and `L = m + 5` for `κ = 3`. -/
theorem admissible_length_eq (n κ L : ℕ) (x : Fin L → ℤ) (hx : IsAdmissible n κ x) :
    κ ≤ L ∧ 2 * (L - κ) = n + κ := by
  have hv := vertex_eq_of_neg_count n x hx.1 le_rfl
  have hfilt : Finset.univ.filter (fun i : Fin L => i.val < L ∧ x i = -2) =
      Finset.univ.filter (fun i : Fin L => x i = -2) := by
    ext i; simp [i.isLt]
  rw [hfilt, hx.2.1, hx.2.2.1] at hv
  have hle : κ ≤ L := by
    calc κ = (Finset.univ.filter (fun i : Fin L => x i = -2)).card := hx.2.1.symm
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
      _ = L := Fintype.card_fin L
  refine ⟨hle, ?_⟩
  omega

theorem XWalkFinset_even_kappa_empty (m k L : ℕ) :
    XWalkFinset (2 * m + 1) (2 * k) L = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h := (admissible_length_eq (2 * m + 1) (2 * k) L x ((mem_XWalkFinset_iff _ _ _ _).1 hx)).2
  omega

/-!
## Section 2: Shifted Weights `w`, Even Product `prodWEven`, and Stage-1 Closed Form
-/

/-- Shifted weight `w_m(k) = 1 / (k * (2m + 1 - k))` for `n = 2m + 1`. -/
def w (m : ℕ) (k : ℤ) : ℚ := ((k : ℚ) * (2 * (m : ℚ) + 1 - (k : ℚ)))⁻¹

lemma odd_rat_ne_zero (z : ℤ) : (2 * (z : ℚ) + 1) ≠ 0 := by
  intro h
  have hz : ((2 * z + 1 : ℤ) : ℚ) = 0 := by push_cast; exact h
  have hz' : 2 * z + 1 = 0 := Int.cast_eq_zero.1 hz
  omega

lemma w_symm (m : ℕ) (k : ℤ) : w m (2 * (m : ℤ) + 1 - k) = w m k := by
  unfold w; push_cast; congr 1; ring

lemma inv_sq_sub_eq_w (m : ℕ) (k : ℤ) :
    (((2 * m + 1 : ℕ) : ℚ) ^ 2 - ((2 * k - (2 * m + 1 : ℤ) : ℤ) : ℚ) ^ 2)⁻¹ =
      (4 : ℚ)⁻¹ * w m k := by
  unfold w; push_cast
  rw [← mul_inv]
  congr 1; ring

/-- Even-vertex product `prodWEven m r = ∏_{i=1}^{r} w_m(2i)`. -/
def prodWEven (m r : ℕ) : ℚ := ∏ i ∈ Finset.Icc 1 r, w m (2 * (i : ℤ))

lemma prodWEven_zero (m : ℕ) : prodWEven m 0 = 1 := by simp [prodWEven]

lemma prodWEven_succ (m r : ℕ) :
    prodWEven m (r + 1) = prodWEven m r * w m (2 * ((r + 1 : ℕ) : ℤ)) := by
  unfold prodWEven
  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

lemma w_even_ne_zero (m i : ℕ) (hi : 1 ≤ i) : w m (2 * (i : ℤ)) ≠ 0 := by
  unfold w
  apply inv_ne_zero
  apply mul_ne_zero
  · push_cast; positivity
  · have hodd := odd_rat_ne_zero ((m : ℤ) - (i : ℤ))
    convert hodd using 1
    push_cast; ring

lemma prodWEven_ne_zero (m r : ℕ) : prodWEven m r ≠ 0 := by
  unfold prodWEven
  exact Finset.prod_ne_zero_iff.2 fun i hi => w_even_ne_zero m i (Finset.mem_Icc.1 hi).1

/-- Pairing even and odd integers in `{1, ..., 2m}` gives
`∏_{i=1}^{m} (2i)(2m + 1 - 2i) = (2m)!`. -/
lemma prod_even_mul_odd_eq_factorial (m : ℕ) :
    ∏ i ∈ Finset.Icc 1 m, (2 * i) * (2 * m + 1 - 2 * i) = Nat.factorial (2 * m) := by
  rw [Finset.prod_mul_distrib]
  have hEven : ∏ i ∈ Finset.Icc 1 m, 2 * i =
      ∏ k ∈ (Finset.Icc 1 (2 * m)).filter Even, k := by
    refine Finset.prod_bij (fun i _ => 2 * i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨i, by omega⟩⟩
    · intro i₁ _ i₂ _ h; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨i, hi⟩
      exact ⟨i, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hOdd : ∏ i ∈ Finset.Icc 1 m, (2 * m + 1 - 2 * i) =
      ∏ k ∈ (Finset.Icc 1 (2 * m)).filter (fun k => ¬ Even k), k := by
    refine Finset.prod_bij (fun i _ => 2 * m + 1 - 2 * i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rintro ⟨j, hj⟩; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hk_odd : k % 2 = 1 := by
        by_contra hne; apply hk.2; exact ⟨k / 2, by omega⟩
      exact ⟨(2 * m + 1 - k) / 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hEven, hOdd, Finset.prod_filter_mul_prod_filter_not]
  have hIcc : Finset.Icc 1 (2 * m) = Finset.Ico 1 (2 * m + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  exact Finset.prod_Ico_id_eq_factorial (2 * m)

/-- Exact identity `prodWEven m m = 1 / (2m)!`. -/
lemma prodWEven_m_eq_inv_factorial (m : ℕ) :
    prodWEven m m = ((Nat.factorial (2 * m) : ℚ))⁻¹ := by
  unfold prodWEven w
  rw [Finset.prod_inv_distrib]
  congr 1
  rw [← prod_even_mul_odd_eq_factorial m, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have hle : 2 * i ≤ 2 * m + 1 := by omega
  push_cast [Nat.cast_sub hle]
  ring

/-- Inner term `leftTerm' m a b = (∏_{i=1}^{a} w(2i)) * (∏_{i=a}^{b-1} w(2i - 1))`. -/
def leftTerm' (m a b : ℕ) : ℚ :=
  prodWEven m a * ∏ i ∈ Finset.Ico a b, w m (2 * (i : ℤ) - 1)

/-- Inner sum `leftSum' m b = ∑_{a=0}^{b} leftTerm' m a b`. -/
def leftSum' (m b : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (b + 1), leftTerm' m a b

lemma leftSum'_zero (m : ℕ) : leftSum' m 0 = 1 := by
  simp [leftSum', leftTerm', prodWEven_zero]

lemma leftSum'_succ (m b : ℕ) :
    leftSum' m (b + 1) = w m (2 * (b : ℤ) - 1) * leftSum' m b + prodWEven m (b + 1) := by
  unfold leftSum'
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hlast : leftTerm' m (b + 1) (b + 1) = prodWEven m (b + 1) := by
    simp [leftTerm']
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  unfold leftTerm'
  have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.prod_insert (by simp)]
  ring

/-- **Stage-1 Exact Closed Form (for ALL `m ≥ 1` and `0 ≤ b ≤ m + 1`):**
`leftSum' m b = ((m + 1 - b) * (2b - 1) * (2b - m)) / (m * (m + 1)) * prodWEven m b`. -/
theorem leftSum'_closed (m : ℕ) (hm : 1 ≤ m) :
    ∀ b : ℕ, b ≤ m + 1 →
      leftSum' m b =
        (((m : ℚ) + 1 - b) * (2 * (b : ℚ) - 1) * (2 * (b : ℚ) - m)) /
          ((m : ℚ) * ((m : ℚ) + 1)) * prodWEven m b := by
  intro b
  induction b with
  | zero =>
    intro _
    rw [leftSum'_zero, prodWEven_zero]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_zero]
    field_simp [hm0, hm1]
    ring
  | succ b ih =>
    intro hb
    rw [leftSum'_succ, ih (by omega), prodWEven_succ]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2b1 : (2 * (b : ℚ) - 1) ≠ 0 := by
      have h := odd_rat_ne_zero ((b : ℤ) - 1)
      convert h using 1; push_cast; ring
    have hmb : (m : ℚ) + 1 - b ≠ 0 := by
      have : (b : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : b ≤ m)
      linarith
    have h2bp2 : (2 * ((b + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have h2m_sub : (2 * (m : ℚ) + 1 - 2 * ((b + 1 : ℕ) : ℚ)) ≠ 0 := by
      have h := odd_rat_ne_zero ((m : ℤ) - ((b + 1 : ℕ) : ℤ))
      convert h using 1; push_cast; ring
    -- Simplify `w m (2b - 1)` and `w m (2(b+1))`
    have hw_odd : w m (2 * (b : ℤ) - 1) =
        ((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b)))⁻¹ := by
      unfold w; push_cast; congr 1; ring
    have hw_even : w m (2 * ((b + 1 : ℕ) : ℤ)) =
        (2 * ((b + 1 : ℕ) : ℚ) * (2 * (m : ℚ) + 1 - 2 * ((b + 1 : ℕ) : ℚ)))⁻¹ := by
      unfold w; push_cast; rfl
    -- Factor out `prodWEven m b`
    rw [hw_odd, hw_even]
    have hgoal :
        ((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b)))⁻¹ *
            ((((m : ℚ) + 1 - b) * (2 * (b : ℚ) - 1) * (2 * (b : ℚ) - m)) /
              ((m : ℚ) * ((m : ℚ) + 1))) +
          (2 * ((b + 1 : ℕ) : ℚ) * (2 * (m : ℚ) + 1 - 2 * ((b + 1 : ℕ) : ℚ)))⁻¹ =
        (((m : ℚ) + 1 - ((b + 1 : ℕ) : ℚ)) * (2 * ((b + 1 : ℕ) : ℚ) - 1) *
            (2 * ((b + 1 : ℕ) : ℚ) - m)) /
          ((m : ℚ) * ((m : ℚ) + 1)) *
          (2 * ((b + 1 : ℕ) : ℚ) * (2 * (m : ℚ) + 1 - 2 * ((b + 1 : ℕ) : ℚ)))⁻¹ := by
      push_cast at h2bp2 h2m_sub ⊢
      field_simp [hm0, hm1, h2b1, hmb, h2bp2, h2m_sub]
      ring
    calc ((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b)))⁻¹ *
            ((((m : ℚ) + 1 - b) * (2 * (b : ℚ) - 1) * (2 * (b : ℚ) - m)) /
              ((m : ℚ) * ((m : ℚ) + 1)) * prodWEven m b) +
          prodWEven m b *
            (2 * ((b + 1 : ℕ) : ℚ) * (2 * (m : ℚ) + 1 - 2 * ((b + 1 : ℕ) : ℚ)))⁻¹
        = (((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b)))⁻¹ *
            ((((m : ℚ) + 1 - b) * (2 * (b : ℚ) - 1) * (2 * (b : ℚ) - m)) /
              ((m : ℚ) * ((m : ℚ) + 1))) +
          (2 * ((b + 1 : ℕ) : ℚ) * (2 * (m : ℚ) + 1 - 2 * ((b + 1 : ℕ) : ℚ)))⁻¹) *
            prodWEven m b := by ring
      _ = _ := by rw [hgoal]; ring

/-- Simplified `LeftSum` for `1 ≤ b ≤ m`: the factors `(2b - 1)` and `(m + 1 - b)` cancel cleanly! -/
lemma leftSum_closed (m : ℕ) (hm : 1 ≤ m) {b : ℕ} (hbm : b ≤ m) :
    leftSum' m b * w m (2 * (b : ℤ) - 1) =
      (2 * (b : ℚ) - m) / (2 * (m : ℚ) * ((m : ℚ) + 1)) * prodWEven m b := by
  rw [leftSum'_closed m hm b (by omega)]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have h2b1 : (2 * (b : ℚ) - 1) ≠ 0 := by
    have h := odd_rat_ne_zero ((b : ℤ) - 1)
    convert h using 1; push_cast; ring
  have hmb : (m : ℚ) + 1 - b ≠ 0 := by
    have : (b : ℚ) ≤ (m : ℚ) := by exact_mod_cast hbm
    linarith
  have hw_odd : w m (2 * (b : ℤ) - 1) =
      ((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b)))⁻¹ := by
    unfold w; push_cast; congr 1; ring
  rw [hw_odd]
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hcoef :
      (((m : ℚ) + 1 - b) * (2 * (b : ℚ) - 1) * (2 * (b : ℚ) - m)) /
          ((m : ℚ) * ((m : ℚ) + 1)) *
        ((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b)))⁻¹ =
      (2 * (b : ℚ) - m) / (2 * (m : ℚ) * ((m : ℚ) + 1)) := by
    have hden1 : ((m : ℚ) * ((m : ℚ) + 1)) * ((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hm0 hm1) (mul_ne_zero h2b1 (mul_ne_zero h2 hmb))
    have hden2 : 2 * (m : ℚ) * ((m : ℚ) + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hm0) hm1
    rw [← div_eq_mul_inv, div_div, div_eq_div_iff hden1 hden2]
    ring
  calc (((m : ℚ) + 1 - b) * (2 * (b : ℚ) - 1) * (2 * (b : ℚ) - m)) /
          ((m : ℚ) * ((m : ℚ) + 1)) * prodWEven m b *
          ((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b)))⁻¹
      = (((m : ℚ) + 1 - b) * (2 * (b : ℚ) - 1) * (2 * (b : ℚ) - m)) /
          ((m : ℚ) * ((m : ℚ) + 1)) *
          ((2 * (b : ℚ) - 1) * (2 * ((m : ℚ) + 1 - b)))⁻¹ * prodWEven m b := by ring
    _ = (2 * (b : ℚ) - m) / (2 * (m : ℚ) * ((m : ℚ) + 1)) * prodWEven m b := by rw [hcoef]

/-!
## Section 3: Exact Walk Bijection for `κ = 1` and Proof of Eq. (26) (`B_1(2m + 1) = 0`)
-/

/-- The unique walk of length `m + 2` with single `-2` step at position `a`. -/
def walk1 (m a : ℕ) : Fin (m + 2) → ℤ :=
  fun i => if i.val = a then -2 else 4

lemma walk1_neg_filter (m : ℕ) {a : ℕ} (ha : a < m + 2) (t : ℕ) :
    (Finset.univ.filter (fun i : Fin (m + 2) => i.val < t ∧ walk1 m a i = -2)).card =
      if a < t then 1 else 0 := by
  by_cases hat : a < t
  · simp only [hat, ↓reduceIte]
    have hsing : Finset.univ.filter (fun i : Fin (m + 2) => i.val < t ∧ walk1 m a i = -2) =
        {(⟨a, ha⟩ : Fin (m + 2))} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      unfold walk1
      constructor
      · rintro ⟨_, h⟩
        by_cases hia : i.val = a
        · exact Fin.ext hia
        · simp [hia] at h
      · rintro rfl; simp [hat]
    rw [hsing, Finset.card_singleton]
  · simp only [hat, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rcases h with ⟨hlt, hwalk⟩
    by_cases hia : i.val = a
    · omega
    · simp [walk1, hia] at hwalk

lemma walk1_admissible (m : ℕ) {a : ℕ} (ha : a < m + 2) :
    IsAdmissible (2 * m + 1) 1 (walk1 m a) := by
  have hsteps : ∀ i : Fin (m + 2), walk1 m a i = -2 ∨ walk1 m a i = 4 := by
    intro i; unfold walk1; split_ifs <;> simp
  refine ⟨hsteps, ?_, ?_, ?_⟩
  · have h := walk1_neg_filter m ha (m + 2)
    have hfilt : Finset.univ.filter (fun i : Fin (m + 2) => walk1 m a i = -2) =
        Finset.univ.filter (fun i : Fin (m + 2) => i.val < m + 2 ∧ walk1 m a i = -2) := by
      ext i; simp [i.isLt]
    rw [hfilt, h, if_pos ha]
  · rw [vertex_eq_of_neg_count (2 * m + 1) (walk1 m a) hsteps le_rfl,
        walk1_neg_filter m ha (m + 2), if_pos ha]
    push_cast; ring
  · intro t
    have ht : t.val + 1 ≤ m + 2 := by omega
    rw [vertex_eq_of_neg_count (2 * m + 1) (walk1 m a) hsteps ht,
        walk1_neg_filter m ha (t.val + 1)]
    split_ifs <;> omega

lemma walk1_h1Weight (m : ℕ) {a : ℕ} (ha : a < m + 2) :
    h1Weight (2 * m + 1) (walk1 m a) = (4 : ℚ)⁻¹ ^ (m + 1) * leftTerm' m a (m + 1) := by
  have hsteps : ∀ i : Fin (m + 2), walk1 m a i = -2 ∨ walk1 m a i = 4 := by
    intro i; unfold walk1; split_ifs <;> simp
  unfold h1Weight
  have hfin : ∏ t : Fin (m + 2 - 1),
        (((2 * m + 1 : ℕ) : ℚ) ^ 2 - (vertex (2 * m + 1) (walk1 m a) (t.val + 1) : ℚ) ^ 2)⁻¹ =
      ∏ t ∈ Finset.Icc 1 (m + 1),
        (((2 * m + 1 : ℕ) : ℚ) ^ 2 - (vertex (2 * m + 1) (walk1 m a) t : ℚ) ^ 2)⁻¹ := by
    refine Finset.prod_bij (fun t _ => t.val + 1) ?_ ?_ ?_ ?_
    · intro t _; rw [Finset.mem_Icc]; omega
    · intro t₁ _ t₂ _ h; exact Fin.ext (by omega)
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [hfin]
  have hterm : ∀ t ∈ Finset.Icc 1 (m + 1),
      (((2 * m + 1 : ℕ) : ℚ) ^ 2 - (vertex (2 * m + 1) (walk1 m a) t : ℚ) ^ 2)⁻¹ =
        (4 : ℚ)⁻¹ * w m (if a < t then 2 * (t : ℤ) - 3 else 2 * (t : ℤ)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [vertex_eq_of_neg_count (2 * m + 1) (walk1 m a) hsteps (by omega),
        walk1_neg_filter m ha t]
    split_ifs
    · convert inv_sq_sub_eq_w m (2 * (t : ℤ) - 3) using 3
      push_cast; ring
    · convert inv_sq_sub_eq_w m (2 * (t : ℤ)) using 3
      push_cast; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : (Finset.Icc 1 (m + 1)).card = m + 1 := by simp
  rw [hcard]
  congr 1
  -- Split `Icc 1 (m + 1)` into `Icc 1 a` and `Icc (a + 1) (m + 1)`
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (m + 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2; omega
  have hunion : Finset.Icc 1 (m + 1) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (m + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.prod_union hdisj]
  unfold leftTerm' prodWEven
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    rw [if_neg (by omega)]
  · refine Finset.prod_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ico]; omega
    · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht
      rw [if_pos (by omega)]
      congr 1; omega

/-- Exact walk-sum reduction for `κ = 1`: `B_1(2m + 1) = 4^{-(m+1)} * leftSum' m (m + 1)`. -/
lemma B1_eq_leftSum' (m : ℕ) :
    BSeq (2 * m + 1) 1 (m + 2) = (4 : ℚ)⁻¹ ^ (m + 1) * leftSum' m (m + 1) := by
  unfold BSeq leftSum'
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun a _ => walk1 m a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    exact (mem_XWalkFinset_iff _ _ _ _).2 (walk1_admissible m (by omega))
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_range] at ha₁ ha₂
    have h := congrFun heq ⟨a₁, by omega⟩
    unfold walk1 at h
    simp only [↓reduceIte] at h
    by_contra hne
    rw [if_neg hne] at h
    omega
  · intro x hx
    have hadm := (mem_XWalkFinset_iff _ _ _ _).1 hx
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.1 hadm.2.1
    refine ⟨p.val, Finset.mem_range.2 p.isLt, funext fun i => ?_⟩
    unfold walk1
    by_cases hia : i.val = p.val
    · have hip : i = p := Fin.ext hia
      rw [if_pos hia, hip]
      have hmem : p ∈ Finset.univ.filter (fun j : Fin (m + 2) => x j = -2) := by
        rw [hp_eq]; exact Finset.mem_singleton_self p
      exact (Finset.mem_filter.1 hmem).2.symm
    · rw [if_neg hia]
      have hne : i ≠ p := fun h => hia (congrArg Fin.val h)
      have hnot : i ∉ Finset.univ.filter (fun j : Fin (m + 2) => x j = -2) := by
        rw [hp_eq, Finset.mem_singleton]; exact hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rcases hadm.1 i with h | h
      · exact (hnot h).elim
      · exact h.symm
  · intro a ha
    rw [Finset.mem_range] at ha
    exact (walk1_h1Weight m (by omega)).symm

/-- **Djakov–Mityagin Eq. (26):** `B_1(2m + 1) = 0` for ALL `m ≥ 1`. -/
theorem B1_eq_zero (m : ℕ) (hm : 1 ≤ m) : BSeq (2 * m + 1) 1 (m + 2) = 0 := by
  rw [B1_eq_leftSum', leftSum'_closed m hm (m + 1) le_rfl]
  push_cast
  ring

/-- Boundary value at `m = 0` (`n = 1`): `B_1(1) = -1/4`. -/
theorem B1_zero_val : BSeq 1 1 2 = -1 / 4 := by
  have h := B1_eq_leftSum' 0
  simp only [Nat.mul_zero, zero_add] at h
  rw [h, leftSum'_succ, leftSum'_zero, prodWEven_succ, prodWEven_zero]
  unfold w
  norm_num

/-!
## Section 4: Exact Walk Bijection for `κ = 3`, Stage-2 Gosper Telescoping, and Closed Form of `B_3(2m + 1)`
-/

/-- The walk of length `m + 5` with three `-2` steps at positions `a < b + 1 < c + 2`. -/
def walk3 (m a b c : ℕ) : Fin (m + 5) → ℤ :=
  fun i => if i.val = a ∨ i.val = b + 1 ∨ i.val = c + 2 then -2 else 4

lemma walk3_neg_filter (m : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcm : c ≤ m + 2) (t : ℕ) :
    (Finset.univ.filter (fun i : Fin (m + 5) => i.val < t ∧ walk3 m a b c i = -2)).card =
      (if a < t then 1 else 0) + (if b + 1 < t then 1 else 0) + (if c + 2 < t then 1 else 0) := by
  have hS : Finset.univ.filter (fun i : Fin (m + 5) => i.val < t ∧ walk3 m a b c i = -2) =
      ({(⟨a, by omega⟩ : Fin (m + 5)), ⟨b + 1, by omega⟩, ⟨c + 2, by omega⟩} : Finset (Fin (m + 5))).filter
        (fun i => i.val < t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    unfold walk3
    constructor
    · rintro ⟨hlt, h⟩
      by_cases hor : i.val = a ∨ i.val = b + 1 ∨ i.val = c + 2
      · exact ⟨hor, hlt⟩
      · simp [hor] at h
    · rintro ⟨hor, hlt⟩
      exact ⟨hlt, by simp [hor]⟩
  rw [hS]
  have h12 : (⟨a, by omega⟩ : Fin (m + 5)) ≠ ⟨b + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h13 : (⟨a, by omega⟩ : Fin (m + 5)) ≠ ⟨c + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h23 : (⟨b + 1, by omega⟩ : Fin (m + 5)) ≠ ⟨c + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs with h1 h2 h3 <;> simp [h12, h13, h23]

/-- **Exact Admissibility Characterization for `X_{2m+1}(3)`:**
A triple `0 ≤ a ≤ b ≤ c ≤ m + 2` yields an admissible walk in `X_{2m+1}(3)` if and only if
`(a, b, c) = (0, 0, 0)`, `(a, b, c) = (m + 2, m + 2, m + 2)`, or `2 ≤ b ≤ m`. -/
lemma walk3_admissible_iff (m a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcm : c ≤ m + 2) :
    IsAdmissible (2 * m + 1) 3 (walk3 m a b c) ↔
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = m + 2 ∧ b = m + 2 ∧ c = m + 2) ∨ (2 ≤ b ∧ b ≤ m) := by
  have hsteps : ∀ i : Fin (m + 5), walk3 m a b c i = -2 ∨ walk3 m a b c i = 4 := by
    intro i; unfold walk3; split_ifs <;> simp
  have hcard3 : (Finset.univ.filter (fun i : Fin (m + 5) => walk3 m a b c i = -2)).card = 3 := by
    have hfilt : Finset.univ.filter (fun i : Fin (m + 5) => walk3 m a b c i = -2) =
        Finset.univ.filter (fun i : Fin (m + 5) => i.val < m + 5 ∧ walk3 m a b c i = -2) := by
      ext i; simp [i.isLt]
    rw [hfilt, walk3_neg_filter m hab hbc hcm (m + 5)]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  have hend : vertex (2 * m + 1) (walk3 m a b c) (m + 5) = ((2 * m + 1 : ℕ) : ℤ) := by
    rw [vertex_eq_of_neg_count (2 * m + 1) (walk3 m a b c) hsteps le_rfl,
        walk3_neg_filter m hab hbc hcm (m + 5),
        if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    push_cast; ring
  constructor
  · intro hadm
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨hnot0, hnotM, hnotMid⟩
    -- Either `b ≤ 1` with `c ≥ 1` (hits `-n` at `t = 3`), or `b ≥ m + 1` with `a ≤ m + 1` (hits `+n` at `t = m + 2`)!
    by_cases hb1 : b ≤ 1
    · have hc1 : 1 ≤ c := by omega
      have hbad := (hadm.2.2.2 ⟨2, by omega⟩).1
      dsimp only at hbad
      rw [vertex_eq_of_neg_count (2 * m + 1) (walk3 m a b c) hsteps (by omega),
          walk3_neg_filter m hab hbc hcm 3] at hbad
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at hbad
      push_cast at hbad
      omega
    · have hbm : m + 1 ≤ b := by omega
      have ham : a ≤ m + 1 := by omega
      have hbad := (hadm.2.2.2 ⟨m + 1, by omega⟩).2
      dsimp only at hbad
      rw [vertex_eq_of_neg_count (2 * m + 1) (walk3 m a b c) hsteps (by omega),
          walk3_neg_filter m hab hbc hcm (m + 2)] at hbad
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)] at hbad
      push_cast at hbad
      omega
  · intro hcases
    refine ⟨hsteps, hcard3, hend, fun t => ?_⟩
    rw [vertex_eq_of_neg_count (2 * m + 1) (walk3 m a b c) hsteps (by omega),
        walk3_neg_filter m hab hbc hcm (t.val + 1)]
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hb2, hbm⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

/-- Exact 4-segment product formula for `h1Weight (2m + 1) (walk3 m a b c)`. -/
lemma walk3_h1Weight (m : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcm : c ≤ m + 2) :
    h1Weight (2 * m + 1) (walk3 m a b c) =
      (4 : ℚ)⁻¹ ^ (m + 4) *
        (prodWEven m a *
         (∏ i ∈ Finset.Icc a b, w m (2 * (i : ℤ) - 1)) *
         (∏ i ∈ Finset.Icc b c, w m (2 * (i : ℤ) - 2)) *
         (∏ i ∈ Finset.Icc c (m + 1), w m (2 * (i : ℤ) - 3))) := by
  have hsteps : ∀ i : Fin (m + 5), walk3 m a b c i = -2 ∨ walk3 m a b c i = 4 := by
    intro i; unfold walk3; split_ifs <;> simp
  unfold h1Weight
  have hfin : ∏ t : Fin (m + 5 - 1),
        (((2 * m + 1 : ℕ) : ℚ) ^ 2 - (vertex (2 * m + 1) (walk3 m a b c) (t.val + 1) : ℚ) ^ 2)⁻¹ =
      ∏ t ∈ Finset.Icc 1 (m + 4),
        (((2 * m + 1 : ℕ) : ℚ) ^ 2 - (vertex (2 * m + 1) (walk3 m a b c) t : ℚ) ^ 2)⁻¹ := by
    refine Finset.prod_bij (fun t _ => t.val + 1) ?_ ?_ ?_ ?_
    · intro t _; rw [Finset.mem_Icc]; omega
    · intro t₁ _ t₂ _ h; exact Fin.ext (by omega)
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro _ _; rfl
  rw [hfin]
  let kShift : ℕ → ℤ := fun t =>
    2 * (t : ℤ) -
      3 * ((if a < t then (1 : ℤ) else 0) + (if b + 1 < t then 1 else 0) +
           (if c + 2 < t then 1 else 0))
  have hterm : ∀ t ∈ Finset.Icc 1 (m + 4),
      (((2 * m + 1 : ℕ) : ℚ) ^ 2 - (vertex (2 * m + 1) (walk3 m a b c) t : ℚ) ^ 2)⁻¹ =
        (4 : ℚ)⁻¹ * w m (kShift t) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [vertex_eq_of_neg_count (2 * m + 1) (walk3 m a b c) hsteps (by omega),
        walk3_neg_filter m hab hbc hcm t]
    convert inv_sq_sub_eq_w m (kShift t) using 3
    dsimp [kShift]
    split_ifs <;> push_cast <;> ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : (Finset.Icc 1 (m + 4)).card = m + 4 := by simp
  rw [hcard]
  congr 1
  -- Split `Icc 1 (m + 4)` into the 4 disjoint segments
  set I0 := Finset.Icc 1 a
  set I1 := Finset.Icc (a + 1) (b + 1)
  set I2 := Finset.Icc (b + 2) (c + 2)
  set I3 := Finset.Icc (c + 3) (m + 4)
  have hU : Finset.Icc 1 (m + 4) = ((I0 ∪ I1) ∪ I2) ∪ I3 := by
    ext t; simp only [I0, I1, I2, I3, Finset.mem_Icc, Finset.mem_union]; omega
  have hd01 : Disjoint I0 I1 := by
    rw [Finset.disjoint_left]; intro t h0 h1; simp only [I0, I1, Finset.mem_Icc] at h0 h1; omega
  have hd012 : Disjoint (I0 ∪ I1) I2 := by
    rw [Finset.disjoint_left]; intro t h01 h2
    simp only [I0, I1, I2, Finset.mem_union, Finset.mem_Icc] at h01 h2; omega
  have hd0123 : Disjoint ((I0 ∪ I1) ∪ I2) I3 := by
    rw [Finset.disjoint_left]; intro t h012 h3
    simp only [I0, I1, I2, I3, Finset.mem_union, Finset.mem_Icc] at h012 h3; omega
  rw [hU, Finset.prod_union hd0123, Finset.prod_union hd012, Finset.prod_union hd01]
  have hP0 : ∏ t ∈ I0, w m (kShift t) = prodWEven m a := by
    unfold prodWEven
    refine Finset.prod_congr rfl fun t ht => ?_
    simp only [I0, Finset.mem_Icc] at ht
    dsimp [kShift]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  have hP1 : ∏ t ∈ I1, w m (kShift t) = ∏ i ∈ Finset.Icc a b, w m (2 * (i : ℤ) - 1) := by
    refine Finset.prod_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [I1, Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ h; simp only [I1, Finset.mem_Icc] at ht₁ ht₂; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨i + 1, by simp only [I1, Finset.mem_Icc]; omega, by omega⟩
    · intro t ht; simp only [I1, Finset.mem_Icc] at ht
      dsimp [kShift]
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1; omega
  have hP2 : ∏ t ∈ I2, w m (kShift t) = ∏ i ∈ Finset.Icc b c, w m (2 * (i : ℤ) - 2) := by
    refine Finset.prod_bij (fun t _ => t - 2) ?_ ?_ ?_ ?_
    · intro t ht; simp only [I2, Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ h; simp only [I2, Finset.mem_Icc] at ht₁ ht₂; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨i + 2, by simp only [I2, Finset.mem_Icc]; omega, by omega⟩
    · intro t ht; simp only [I2, Finset.mem_Icc] at ht
      dsimp [kShift]
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
      congr 1; omega
  have hP3 : ∏ t ∈ I3, w m (kShift t) = ∏ i ∈ Finset.Icc c (m + 1), w m (2 * (i : ℤ) - 3) := by
    refine Finset.prod_bij (fun t _ => t - 3) ?_ ?_ ?_ ?_
    · intro t ht; simp only [I3, Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ h; simp only [I3, Finset.mem_Icc] at ht₁ ht₂; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨i + 3, by simp only [I3, Finset.mem_Icc]; omega, by omega⟩
    · intro t ht; simp only [I3, Finset.mem_Icc] at ht
      dsimp [kShift]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      congr 1; omega
  rw [hP0, hP1, hP2, hP3]

/-- Exact value of the two boundary walks `(0, 0, 0)` and `(m + 2, m + 2, m + 2)` (valid for ALL `m : ℕ`!). -/
def boundaryWeight (m : ℕ) : ℚ :=
  (48 * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2) * (Nat.factorial (2 * m) : ℚ))⁻¹

lemma walk3_000_weight (m : ℕ) :
    h1Weight (2 * m + 1) (walk3 m 0 0 0) = (4 : ℚ)⁻¹ ^ (m + 4) * boundaryWeight m := by
  rw [walk3_h1Weight m le_rfl le_rfl (by omega), prodWEven_zero, one_mul]
  have hIcc0 : Finset.Icc 0 0 = {0} := by ext x; simp
  rw [hIcc0, Finset.prod_singleton, Finset.prod_singleton]
  have hIcc3 : Finset.Icc 0 (m + 1) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc3, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
  have htail : ∏ i ∈ Finset.Icc 2 (m + 1), w m (2 * (i : ℤ) - 3) = prodWEven m m := by
    unfold prodWEven
    refine Finset.prod_bij (fun i _ => m + 2 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨m + 2 - j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      rw [← w_symm m (2 * (i : ℤ) - 3)]
      congr 1; omega
  rw [htail, prodWEven_m_eq_inv_factorial]
  congr 1
  unfold boundaryWeight w
  push_cast
  simp only [← mul_inv]
  congr 1
  ring

lemma walk3_MMM_weight (m : ℕ) :
    h1Weight (2 * m + 1) (walk3 m (m + 2) (m + 2) (m + 2)) =
      (4 : ℚ)⁻¹ ^ (m + 4) * boundaryWeight m := by
  rw [walk3_h1Weight m le_rfl le_rfl le_rfl]
  have hIccM : Finset.Icc (m + 2) (m + 2) = {m + 2} := by ext x; simp
  have hIccEmpty : Finset.Icc (m + 2) (m + 1) = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hIccM, hIccEmpty, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_empty, mul_one]
  rw [prodWEven_succ, prodWEven_succ, prodWEven_m_eq_inv_factorial]
  congr 1
  unfold boundaryWeight w
  push_cast
  simp only [← mul_inv]
  congr 1
  ring

/-- Factorization of middle walks (`2 ≤ b ≤ m`, `0 ≤ a ≤ b`, `b ≤ c ≤ m + 2`):
`h1Weight (2m+1) (walk3 m a b c) = 4^{-(m+4)} * (leftTerm' m a b * w(2b-1)) * (leftTerm' m (m+2-c) (m+2-b) * w(2(m+2-b)-1))`. -/
lemma walk3_mid_weight (m : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcm : c ≤ m + 2) :
    h1Weight (2 * m + 1) (walk3 m a b c) =
      (4 : ℚ)⁻¹ ^ (m + 4) *
        ((leftTerm' m a b * w m (2 * (b : ℤ) - 1)) *
         (leftTerm' m (m + 2 - c) (m + 2 - b) * w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1))) := by
  rw [walk3_h1Weight m hab hbc hcm]
  congr 1
  have hLeft : prodWEven m a * ∏ i ∈ Finset.Icc a b, w m (2 * (i : ℤ) - 1) =
      leftTerm' m a b * w m (2 * (b : ℤ) - 1) := by
    unfold leftTerm'
    have hIcc : Finset.Icc a b = insert b (Finset.Ico a b) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    ring
  have hR1 : ∏ i ∈ Finset.Icc c (m + 1), w m (2 * (i : ℤ) - 3) = prodWEven m (m + 2 - c) := by
    unfold prodWEven
    refine Finset.prod_bij (fun i _ => m + 2 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨m + 2 - j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      rw [← w_symm m (2 * (i : ℤ) - 3)]
      congr 1; omega
  have hR2 : ∏ i ∈ Finset.Icc b c, w m (2 * (i : ℤ) - 2) =
      (∏ j ∈ Finset.Ico (m + 2 - c) (m + 2 - b), w m (2 * (j : ℤ) - 1)) *
        w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1) := by
    have hIcc : Finset.Icc (m + 2 - c) (m + 2 - b) =
        insert (m + 2 - b) (Finset.Ico (m + 2 - c) (m + 2 - b)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hprod_eq :
        (∏ j ∈ Finset.Ico (m + 2 - c) (m + 2 - b), w m (2 * (j : ℤ) - 1)) *
          w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1) =
        ∏ j ∈ Finset.Icc (m + 2 - c) (m + 2 - b), w m (2 * (j : ℤ) - 1) := by
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]
    rw [hprod_eq]
    refine Finset.prod_bij (fun i _ => m + 2 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨m + 2 - j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      rw [← w_symm m (2 * (i : ℤ) - 2)]
      congr 1; omega
  rw [mul_assoc, hLeft, hR1, hR2]
  unfold leftTerm'
  ring

/-- Every admissible walk `x ∈ X_{2m+1}(3)` is uniquely encoded by a weakly increasing triple
`0 ≤ a ≤ b ≤ c ≤ m + 2`. -/
lemma exists_unique_walk3_of_mem (m : ℕ) {x : Fin (m + 5) → ℤ}
    (hx : x ∈ XWalkFinset (2 * m + 1) 3 (m + 5)) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ c ≤ m + 2 ∧ x = walk3 m a b c := by
  have hadm := (mem_XWalkFinset_iff _ _ _ _).1 hx
  set S := Finset.univ.filter (fun i : Fin (m + 5) => x i = -2)
  have hS3 : S.card = 3 := hadm.2.1
  -- Extract the 3 distinct elements of `S` and sort them
  obtain ⟨u, v, w0, huv, huw, hvw, hSeq⟩ := Finset.card_eq_three.1 hS3
  -- Sort `u.val, v.val, w0.val` into `p0 < p1 < p2`
  have hsort : ∃ p0 p1 p2 : Fin (m + 5), p0.val < p1.val ∧ p1.val < p2.val ∧ S = {p0, p1, p2} := by
    have h12 : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have h13 : u.val ≠ w0.val := fun h => huw (Fin.ext h)
    have h23 : v.val ≠ w0.val := fun h => hvw (Fin.ext h)
    rcases lt_or_gt_of_ne h12 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h13 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h23 with h3 | h3
    · exact ⟨u, v, w0, h1, h3, hSeq⟩
    · exact ⟨u, w0, v, h2, h3, by rw [hSeq]; ext z; simp; tauto⟩
    · omega
    · exact ⟨w0, u, v, h2, h1, by rw [hSeq]; ext z; simp; tauto⟩
    · exact ⟨v, u, w0, h1, h2, by rw [hSeq]; ext z; simp; tauto⟩
    · omega
    · exact ⟨v, w0, u, h3, h2, by rw [hSeq]; ext z; simp; tauto⟩
    · exact ⟨w0, v, u, h3, h1, by rw [hSeq]; ext z; simp; tauto⟩
  rcases hsort with ⟨p0, p1, p2, hp01, hp12, hSp⟩
  refine ⟨p0.val, p1.val - 1, p2.val - 2, by omega, by omega, by omega, funext fun i => ?_⟩
  unfold walk3
  have hp1_eq : p1.val - 1 + 1 = p1.val := by omega
  have hp2_eq : p2.val - 2 + 2 = p2.val := by omega
  rw [hp1_eq, hp2_eq]
  by_cases hor : i.val = p0.val ∨ i.val = p1.val ∨ i.val = p2.val
  · rw [if_pos hor]
    have hiS : i ∈ S := by
      rw [hSp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      rcases hor with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    exact (Finset.mem_filter.1 hiS).2
  · rw [if_neg hor]
    have hnot : i ∉ S := by
      rw [hSp, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> exact hor (by omega)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rcases hadm.1 i with h | h
    · exact (hnot h).elim
    · exact h

lemma walk3_injective (m : ℕ) {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (hab₁ : a₁ ≤ b₁) (hbc₁ : b₁ ≤ c₁) (hcm₁ : c₁ ≤ m + 2)
    (hab₂ : a₂ ≤ b₂) (hbc₂ : b₂ ≤ c₂) (hcm₂ : c₂ ≤ m + 2)
    (heq : walk3 m a₁ b₁ c₁ = walk3 m a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hmem : ∀ a b c : ℕ, a ≤ b → b ≤ c → c ≤ m + 2 → ∀ (k : ℕ) (hk : k < m + 5),
      (walk3 m a b c ⟨k, hk⟩ = -2 ↔ k = a ∨ k = b + 1 ∨ k = c + 2) := by
    intro a b c _ _ _ k hk
    unfold walk3
    split_ifs with h <;> simp [h]
  have hiff : ∀ k : ℕ, k < m + 5 →
      ((k = a₁ ∨ k = b₁ + 1 ∨ k = c₁ + 2) ↔ (k = a₂ ∨ k = b₂ + 1 ∨ k = c₂ + 2)) := by
    intro k hk
    rw [← hmem a₁ b₁ c₁ hab₁ hbc₁ hcm₁ k hk, ← hmem a₂ b₂ c₂ hab₂ hbc₂ hcm₂ k hk, heq]
  have ha₁ := (hiff a₁ (by omega)).1 (Or.inl rfl)
  have hb₁ := (hiff (b₁ + 1) (by omega)).1 (Or.inr (Or.inl rfl))
  have hc₁ := (hiff (c₁ + 2) (by omega)).1 (Or.inr (Or.inr rfl))
  have ha₂ := (hiff a₂ (by omega)).2 (Or.inl rfl)
  have hb₂ := (hiff (b₂ + 1) (by omega)).2 (Or.inr (Or.inl rfl))
  have hc₂ := (hiff (c₂ + 2) (by omega)).2 (Or.inr (Or.inr rfl))
  omega

/-- Exact decomposition of `B_3(2m + 1)` into the two boundary walks plus the factored middle sum
(valid for ALL `m : ℕ`!). -/
theorem B3_decomp (m : ℕ) :
    BSeq (2 * m + 1) 3 (m + 5) =
      (4 : ℚ)⁻¹ ^ (m + 4) *
        (2 * boundaryWeight m +
          ∑ b ∈ Finset.Icc 2 m,
            (leftSum' m b * w m (2 * (b : ℤ) - 1)) *
            (leftSum' m (m + 2 - b) * w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1))) := by
  -- Partition `XWalkFinset (2m + 1) 3 (m + 5)` into `{walk3 0 0 0, walk3 (m+2) (m+2) (m+2)}` and middle walks
  let w0 := walk3 m 0 0 0
  let wM := walk3 m (m + 2) (m + 2) (m + 2)
  have hw0_mem : w0 ∈ XWalkFinset (2 * m + 1) 3 (m + 5) :=
    (mem_XWalkFinset_iff _ _ _ _).2 ((walk3_admissible_iff m 0 0 0 le_rfl le_rfl (by omega)).2 (Or.inl ⟨rfl, rfl, rfl⟩))
  have hwM_mem : wM ∈ XWalkFinset (2 * m + 1) 3 (m + 5) :=
    (mem_XWalkFinset_iff _ _ _ _).2 ((walk3_admissible_iff m (m + 2) (m + 2) (m + 2) le_rfl le_rfl le_rfl).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  have hw0_ne_wM : w0 ≠ wM := by
    intro h
    have := (walk3_injective m le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl h).1
    omega
  -- Middle index set `MidIdx`
  let MidIdx : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 2 m).biUnion fun b =>
      (Finset.range (b + 1)).biUnion fun a =>
        (Finset.Icc b (m + 2)).image fun c => (a, b, c)
  have hmem_Mid : ∀ t : ℕ × ℕ × ℕ, t ∈ MidIdx ↔
      2 ≤ t.2.1 ∧ t.2.1 ≤ m ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 ≤ m + 2 := by
    rintro ⟨a, b, c⟩
    simp only [MidIdx, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨b', ⟨hb1, hb2⟩, a', ha', c', ⟨hc1, hc2⟩, rfl, rfl, rfl⟩
      omega
    · rintro ⟨hb1, hb2, hab, hbc, hcm⟩
      exact ⟨b, ⟨hb1, hb2⟩, a, by omega, c, ⟨hbc, hcm⟩, rfl, rfl, rfl⟩
  let MidSet : Finset (Fin (m + 5) → ℤ) := MidIdx.image fun t => walk3 m t.1 t.2.1 t.2.2
  have hXeq : XWalkFinset (2 * m + 1) 3 (m + 5) = insert w0 (insert wM MidSet) := by
    ext x
    simp only [Finset.mem_insert, MidSet, Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨a, b, c, hab, hbc, hcm, rfl⟩ := exists_unique_walk3_of_mem m hx
      have hadm := (walk3_admissible_iff m a b c hab hbc hcm).1 ((mem_XWalkFinset_iff _ _ _ _).1 hx)
      rcases hadm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hb2, hbm⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨(a, b, c), (hmem_Mid (a, b, c)).2 ⟨hb2, hbm, hab, hbc, hcm⟩, rfl⟩)
    · rintro (rfl | rfl | ⟨⟨a, b, c⟩, ht, rfl⟩)
      · exact hw0_mem
      · exact hwM_mem
      · obtain ⟨hb2, hbm, hab, hbc, hcm⟩ := (hmem_Mid (a, b, c)).1 ht
        exact (mem_XWalkFinset_iff _ _ _ _).2
          ((walk3_admissible_iff m a b c hab hbc hcm).2 (Or.inr (Or.inr ⟨hb2, hbm⟩)))
  have hw0_not_Mid : w0 ∉ MidSet := by
    simp only [MidSet, Finset.mem_image, not_exists, not_and]
    rintro ⟨a, b, c⟩ ht heq
    obtain ⟨hb2, hbm, hab, hbc, hcm⟩ := (hmem_Mid (a, b, c)).1 ht
    have := (walk3_injective m hab hbc hcm le_rfl le_rfl (by omega) heq).2.1
    omega
  have hwM_not_Mid : wM ∉ MidSet := by
    simp only [MidSet, Finset.mem_image, not_exists, not_and]
    rintro ⟨a, b, c⟩ ht heq
    obtain ⟨hb2, hbm, hab, hbc, hcm⟩ := (hmem_Mid (a, b, c)).1 ht
    have := (walk3_injective m hab hbc hcm le_rfl le_rfl le_rfl heq).2.1
    omega
  unfold BSeq
  rw [hXeq, Finset.sum_insert (by simp [hw0_ne_wM, hw0_not_Mid]), Finset.sum_insert hwM_not_Mid]
  rw [walk3_000_weight m, walk3_MMM_weight m]
  -- Evaluate `∑ x ∈ MidSet, h1Weight (2m + 1) x`
  have hMidSum : ∑ x ∈ MidSet, h1Weight (2 * m + 1) x =
      (4 : ℚ)⁻¹ ^ (m + 4) *
        ∑ b ∈ Finset.Icc 2 m,
          (leftSum' m b * w m (2 * (b : ℤ) - 1)) *
          (leftSum' m (m + 2 - b) * w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1)) := by
    rw [Finset.sum_image]
    · -- Rewrite nested `biUnion` sum as triple sum over `b`, `a`, `c`
      have hbi : ∑ t ∈ MidIdx, h1Weight (2 * m + 1) (walk3 m t.1 t.2.1 t.2.2) =
          ∑ b ∈ Finset.Icc 2 m, ∑ a ∈ Finset.range (b + 1), ∑ c ∈ Finset.Icc b (m + 2),
            h1Weight (2 * m + 1) (walk3 m a b c) := by
        dsimp only [MidIdx]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_image]
            intro c₁ _ c₂ _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
          · intro a₁ _ a₂ _ hne
            exact Finset.disjoint_left.2 fun t ht1 ht2 => by
              simp only [Finset.mem_image] at ht1 ht2
              rcases ht1 with ⟨c₁, _, rfl⟩
              rcases ht2 with ⟨c₂, _, h⟩
              exact hne (Prod.mk.inj h).1.symm
        · intro b₁ _ b₂ _ hne
          exact Finset.disjoint_left.2 fun t ht1 ht2 => by
            simp only [Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
            rcases ht1 with ⟨a₁, _, c₁, _, rfl⟩
            rcases ht2 with ⟨a₂, _, c₂, _, h⟩
            exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      rw [hbi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_Icc] at hb
      have hinner : ∑ a ∈ Finset.range (b + 1), ∑ c ∈ Finset.Icc b (m + 2),
            h1Weight (2 * m + 1) (walk3 m a b c) =
          (4 : ℚ)⁻¹ ^ (m + 4) *
            ((∑ a ∈ Finset.range (b + 1), leftTerm' m a b * w m (2 * (b : ℤ) - 1)) *
             (∑ c ∈ Finset.Icc b (m + 2),
               leftTerm' m (m + 2 - c) (m + 2 - b) * w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1))) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_range] at ha
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_Icc] at hc
        rw [walk3_mid_weight m (by omega) hc.1 hc.2]
      rw [hinner]
      congr 1
      have hL : ∑ a ∈ Finset.range (b + 1), leftTerm' m a b * w m (2 * (b : ℤ) - 1) =
          leftSum' m b * w m (2 * (b : ℤ) - 1) := by
        rw [← Finset.sum_mul]; rfl
      have hR : ∑ c ∈ Finset.Icc b (m + 2),
            leftTerm' m (m + 2 - c) (m + 2 - b) * w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1) =
          leftSum' m (m + 2 - b) * w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1) := by
        rw [← Finset.sum_mul]
        congr 1
        unfold leftSum'
        refine Finset.sum_bij (fun c _ => m + 2 - c) ?_ ?_ ?_ ?_
        · intro c hc; rw [Finset.mem_Icc] at hc; rw [Finset.mem_range]; omega
        · intro c₁ hc₁ c₂ hc₂ h; rw [Finset.mem_Icc] at hc₁ hc₂; omega
        · intro c' hc'; rw [Finset.mem_range] at hc'
          exact ⟨m + 2 - c', Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hL, hR]
    · rintro ⟨a₁, b₁, c₁⟩ ht₁ ⟨a₂, b₂, c₂⟩ ht₂ heq
      obtain ⟨_, _, hab₁, hbc₁, hcm₁⟩ := (hmem_Mid _).1 ht₁
      obtain ⟨_, _, hab₂, hbc₂, hcm₂⟩ := (hmem_Mid _).1 ht₂
      obtain ⟨rfl, rfl, rfl⟩ := walk3_injective m hab₁ hbc₁ hcm₁ hab₂ hbc₂ hcm₂ heq
      rfl
  rw [hMidSum]
  ring

/-- Boundary value `B_3(1) = 1 / 36864` (`m = 0`). -/
theorem B3_m0 : BSeq 1 3 5 = 1 / 36864 := by
  have h := B3_decomp 0
  simp only [Nat.mul_zero, zero_add] at h
  have hEmpty : Finset.Icc 2 0 = ∅ := by ext x; simp
  rw [h, hEmpty, Finset.sum_empty, add_zero]
  unfold boundaryWeight
  norm_num [Nat.factorial]

/-- Boundary value `B_3(3) = 1 / 2949120` (`m = 1`). -/
theorem B3_m1 : BSeq 3 3 6 = 1 / 2949120 := by
  have h := B3_decomp 1
  have hEmpty : Finset.Icc 2 1 = ∅ := by ext x; simp
  rw [h, hEmpty, Finset.sum_empty, add_zero]
  unfold boundaryWeight
  norm_num [Nat.factorial]

/-!
### Stage-2 Explicit Polynomial Gosper Antidifference & Exact Closed Form for ALL `m ≥ 2`
-/

/-- Paired even-product `T m b = prodWEven m b * prodWEven m (m + 2 - b)`. -/
def T (m b : ℕ) : ℚ := prodWEven m b * prodWEven m (m + 2 - b)

/-- Simplified middle summand `U m b = ((2b - m)(m + 4 - 2b) / (4 m^2 (m + 1)^2)) * T m b`. -/
def U (m b : ℕ) : ℚ :=
  ((2 * (b : ℚ) - m) * ((m : ℚ) + 4 - 2 * b)) / (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2) * T m b

lemma mid_summand_eq_U (m : ℕ) (hm : 2 ≤ m) {b : ℕ} (hb2 : 2 ≤ b) (hbm : b ≤ m) :
    (leftSum' m b * w m (2 * (b : ℤ) - 1)) *
      (leftSum' m (m + 2 - b) * w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1)) = U m b := by
  rw [leftSum_closed m (by omega) hbm, leftSum_closed m (by omega) (by omega : m + 2 - b ≤ m)]
  unfold U T
  have hbm_cast : ((m + 2 - b : ℕ) : ℚ) = (m : ℚ) + 2 - b := by
    have hle : b ≤ m + 2 := by omega
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hbm_cast]
  calc ((2 * (b : ℚ) - m) / (2 * (m : ℚ) * ((m : ℚ) + 1)) * prodWEven m b) *
        ((2 * ((m : ℚ) + 2 - b) - m) / (2 * (m : ℚ) * ((m : ℚ) + 1)) * prodWEven m (m + 2 - b))
      = (((2 * (b : ℚ) - m) / (2 * (m : ℚ) * ((m : ℚ) + 1))) *
         ((2 * ((m : ℚ) + 2 - b) - m) / (2 * (m : ℚ) * ((m : ℚ) + 1)))) *
         (prodWEven m b * prodWEven m (m + 2 - b)) := by ring
    _ = (((2 * (b : ℚ) - m) * ((m : ℚ) + 4 - 2 * b)) /
         (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2)) *
         (prodWEven m b * prodWEven m (m + 2 - b)) := by
        rw [div_mul_div_comm]
        congr 1; congr 1 <;> ring

/-- Exact ratio `T m (b - 1) / T m b` for `2 ≤ b ≤ m`. -/
lemma T_pred_eq (m : ℕ) {b : ℕ} (hb2 : 2 ≤ b) (hbm : b ≤ m) :
    T m (b - 1) =
      T m b * ((2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b)) /
        ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5))) := by
  unfold T
  have hpb : prodWEven m b = prodWEven m (b - 1) * w m (2 * (b : ℤ)) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb_eq, prodWEven_succ]
    congr 1; congr 1; omega
  have hpmb : prodWEven m (m + 2 - (b - 1)) =
      prodWEven m (m + 2 - b) * w m (2 * ((m : ℤ) + 3 - b)) := by
    have hmb_eq : m + 2 - (b - 1) = (m + 2 - b) + 1 := by omega
    rw [hmb_eq, prodWEven_succ]
    congr 1; congr 1; omega
  have hw1 : w m (2 * (b : ℤ)) = (2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b))⁻¹ := by
    unfold w; push_cast; rfl
  have hw2 : w m (2 * ((m : ℤ) + 3 - b)) =
      (2 * ((m : ℚ) + 3 - b) * (2 * (b : ℚ) - 5))⁻¹ := by
    unfold w; push_cast; congr 1; ring
  have hd1 : 2 * (b : ℚ) ≠ 0 := by positivity
  have hd2 : (2 * (m : ℚ) + 1 - 2 * b) ≠ 0 := by
    have h := odd_rat_ne_zero ((m : ℤ) - (b : ℤ))
    convert h using 1; push_cast; ring
  have hnum : 2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b) ≠ 0 := mul_ne_zero hd1 hd2
  rw [hpb, hpmb, hw1, hw2]
  have hcancel :
      (2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b))⁻¹ *
        ((2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b)) /
          ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5))) =
      (2 * ((m : ℚ) + 3 - b) * (2 * (b : ℚ) - 5))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hnum, one_mul]
  calc prodWEven m (b - 1) * (prodWEven m (m + 2 - b) * (2 * ((m : ℚ) + 3 - b) * (2 * (b : ℚ) - 5))⁻¹)
      = prodWEven m (b - 1) * prodWEven m (m + 2 - b) *
          (2 * ((m : ℚ) + 3 - b) * (2 * (b : ℚ) - 5))⁻¹ := by ring
    _ = prodWEven m (b - 1) * prodWEven m (m + 2 - b) *
          ((2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b))⁻¹ *
            ((2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b)) /
              ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)))) := by rw [← hcancel]
    _ = _ := by ring

/-- Exact degree-5 integer numerator polynomial `P(m, b)` of the Stage-2 Gosper antidifference. -/
def PNum (m b : ℚ) : ℚ :=
  (-3 * m ^ 2 * (m + 1) * (m - 1) * (m + 2) * (2 * m - 1) * (2 * m + 3) * (m + 4)) +
  (-432 - 576 * m + 1224 * m ^ 2 + 2189 * m ^ 3 + 1544 * m ^ 4 + 1073 * m ^ 5 +
    590 * m ^ 6 + 140 * m ^ 7 + 8 * m ^ 8) * b +
  (1800 + 996 * m - 4864 * m ^ 2 - 6308 * m ^ 3 - 3682 * m ^ 4 - 1742 * m ^ 5 -
    544 * m ^ 6 - 56 * m ^ 7) * b ^ 2 +
  (-2520 + 276 * m + 6080 * m ^ 2 + 5392 * m ^ 3 + 2516 * m ^ 4 + 912 * m ^ 5 +
    144 * m ^ 6) * b ^ 3 +
  (1440 - 960 * m - 2840 * m ^ 2 - 1640 * m ^ 3 - 640 * m ^ 4 - 160 * m ^ 5) * b ^ 4 +
  (-288 + 336 * m + 400 * m ^ 2 + 128 * m ^ 3 + 64 * m ^ 4) * b ^ 5

/-- Common denominator `D(m)` of the Stage-2 Gosper antidifference (strictly positive for `m ≥ 2`). -/
def DDen (m : ℚ) : ℚ :=
  12 * m ^ 3 * (m + 1) ^ 3 * (m - 1) * (m + 2) * (2 * m - 1) * (2 * m + 3)

/-- Gosper rational antidifference factor `Q(m, b) = PNum(m, b) / DDen(m)`. -/
def QRat (m b : ℚ) : ℚ := PNum m b / DDen m

/-- **Stage-2 Exact Telescoping Step:**
`U m b = QRat m b * T m b - QRat m (b - 1) * T m (b - 1)` for all `2 ≤ b ≤ m`. -/
lemma stage2_telescope_step (m : ℕ) (hm : 2 ≤ m) {b : ℕ} (hb2 : 2 ≤ b) (hbm : b ≤ m) :
    U m b = QRat m b * T m b - QRat m ((b - 1 : ℕ) : ℚ) * T m (b - 1) := by
  have hb1 : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; rfl
  rw [hb1, T_pred_eq m hb2 hbm]
  unfold U QRat
  have hm_ge2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hbm_r : (b : ℚ) ≤ (m : ℚ) := by exact_mod_cast hbm
  have hm0 : (m : ℚ) ≠ 0 := by linarith
  have hm1 : (m : ℚ) + 1 ≠ 0 := by linarith
  have hmm1 : (m : ℚ) - 1 ≠ 0 := by linarith
  have hm2 : (m : ℚ) + 2 ≠ 0 := by linarith
  have h2m1 : 2 * (m : ℚ) - 1 ≠ 0 := by linarith
  have h2m3 : 2 * (m : ℚ) + 3 ≠ 0 := by linarith
  have hd3 : 2 * ((m : ℚ) + 3 - b) ≠ 0 := by linarith
  have hd4 : (2 * (b : ℚ) - 5) ≠ 0 := by
    have h := odd_rat_ne_zero ((b : ℤ) - 3)
    convert h using 1; push_cast; ring
  have hDne : DDen m ≠ 0 := by
    unfold DDen
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hm0)) (pow_ne_zero 3 hm1)) hmm1) hm2) h2m1) h2m3
  have hUden : 4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0)) (pow_ne_zero 2 hm1)
  have hRden : (2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5) ≠ 0 := mul_ne_zero hd3 hd4
  have hDR : DDen m * ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)) ≠ 0 := mul_ne_zero hDne hRden
  have hcoeff :
      ((2 * (b : ℚ) - m) * ((m : ℚ) + 4 - 2 * b)) / (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2) =
        PNum m b / DDen m -
          PNum m ((b : ℚ) - 1) / DDen m *
            ((2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b)) /
              ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5))) := by
    apply mul_right_cancel₀ hDR
    have hD_fact : DDen m = (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2) *
        (3 * (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) - 1) * ((m : ℚ) + 2) *
          (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) := by unfold DDen; ring
    have hL : ((2 * (b : ℚ) - m) * ((m : ℚ) + 4 - 2 * b)) / (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2) *
          (DDen m * ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5))) =
        ((2 * (b : ℚ) - m) * ((m : ℚ) + 4 - 2 * b)) *
          (3 * (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) - 1) * ((m : ℚ) + 2) *
            (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) *
          ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)) := by
      rw [hD_fact]
      calc ((2 * (b : ℚ) - m) * ((m : ℚ) + 4 - 2 * b)) / (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2) *
            ((4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2) *
              (3 * (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) - 1) * ((m : ℚ) + 2) *
                (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) *
              ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)))
          = (((2 * (b : ℚ) - m) * ((m : ℚ) + 4 - 2 * b)) / (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2) *
              (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2)) *
              (3 * (m : ℚ) * ((m : ℚ) + 1) * ((m : ℚ) - 1) * ((m : ℚ) + 2) *
                (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) *
              ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hUden]
    have hR1 : PNum m b / DDen m * (DDen m * ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5))) =
        PNum m b * ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)) := by
      calc PNum m b / DDen m * (DDen m * ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)))
          = (PNum m b / DDen m * DDen m) * ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hDne]
    have hR2 : PNum m ((b : ℚ) - 1) / DDen m *
          ((2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b)) /
            ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5))) *
          (DDen m * ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5))) =
        PNum m ((b : ℚ) - 1) * (2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b)) := by
      rw [div_mul_div_comm, div_mul_cancel₀ _ hDR]
    rw [sub_mul (PNum m b / DDen m), hL, hR1, hR2]
    unfold PNum
    ring
  calc ((2 * (b : ℚ) - m) * ((m : ℚ) + 4 - 2 * b)) / (4 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) ^ 2) * T m b
      = (PNum m b / DDen m -
          PNum m ((b : ℚ) - 1) / DDen m *
            ((2 * (b : ℚ) * (2 * (m : ℚ) + 1 - 2 * b)) /
              ((2 * ((m : ℚ) + 3 - b)) * (2 * (b : ℚ) - 5)))) * T m b := by rw [hcoeff]
    _ = _ := by ring

/-- Elementary telescoping sum over `Finset.Icc 2 k`. -/
lemma sum_Icc_sub (f : ℕ → ℚ) :
    ∀ k : ℕ, 1 ≤ k → ∑ b ∈ Finset.Icc 2 k, (f b - f (b - 1)) = f k - f 1 := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    by_cases hk1 : k = 0
    · subst hk1
      have hE : Finset.Icc 2 1 = ∅ := by ext x; simp
      rw [hE, Finset.sum_empty, sub_self]
    · have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
      simp only [Nat.add_sub_cancel]
      ring

/-- Exact closed-form evaluation of `∑_{b=2}^{m} U m b = QRat m m * T m m - QRat m 1 * T m 1`. -/
lemma sum_U_eq_endpoints (m : ℕ) (hm : 2 ≤ m) :
    ∑ b ∈ Finset.Icc 2 m, U m b = QRat m m * T m m - QRat m 1 * T m 1 := by
  have hcongr : ∑ b ∈ Finset.Icc 2 m, U m b =
      ∑ b ∈ Finset.Icc 2 m, (QRat m b * T m b - QRat m ((b - 1 : ℕ) : ℚ) * T m (b - 1)) :=
    Finset.sum_congr rfl fun b hb =>
      stage2_telescope_step m hm (Finset.mem_Icc.1 hb).1 (Finset.mem_Icc.1 hb).2
  rw [hcongr]
  simpa using sum_Icc_sub (fun b => QRat m b * T m b) m (by omega)

/-- **MAIN THEOREM (Exact Closed-Form Formula for Djakov–Mityagin Question 6):**
For EVERY integer `m ≥ 2`,
`B_3(2m + 1) = 3(m + 2) / (2^(2m + 11) * m^3 * (m + 1)^3 * (2m - 1) * (2m + 3) * (2m - 1)!)`. -/
theorem B3_closed_form (m : ℕ) (hm : 2 ≤ m) :
    BSeq (2 * m + 1) 3 (m + 5) =
      (3 * ((m : ℚ) + 2)) /
        ((2 : ℚ) ^ (2 * m + 11) * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 *
          (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3) * (Nat.factorial (2 * m - 1) : ℚ)) := by
  rw [B3_decomp m]
  have hmid : ∑ b ∈ Finset.Icc 2 m,
        (leftSum' m b * w m (2 * (b : ℤ) - 1)) *
        (leftSum' m (m + 2 - b) * w m (2 * ((m + 2 - b : ℕ) : ℤ) - 1)) =
      ∑ b ∈ Finset.Icc 2 m, U m b :=
    Finset.sum_congr rfl fun b hb =>
      mid_summand_eq_U m hm (Finset.mem_Icc.1 hb).1 (Finset.mem_Icc.1 hb).2
  rw [hmid, sum_U_eq_endpoints m hm]
  -- Express `T m m`, `T m 1`, and `boundaryWeight m` in terms of `((2m)! : ℚ)⁻¹`
  have hTmm : T m m =
      ((Nat.factorial (2 * m) : ℚ))⁻¹ *
        ((2 * (2 * (m : ℚ) - 1))⁻¹ * (4 * (2 * (m : ℚ) - 3))⁻¹) := by
    unfold T
    rw [show m + 2 - m = 2 by omega, prodWEven_m_eq_inv_factorial,
        prodWEven_succ, prodWEven_succ, prodWEven_zero, one_mul]
    unfold w; push_cast
    congr 1; congr 1 <;> (congr 1; ring)
  have hTm1 : T m 1 =
      ((Nat.factorial (2 * m) : ℚ))⁻¹ *
        ((2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹) := by
    unfold T
    rw [show m + 2 - 1 = m + 1 by omega,
        prodWEven_succ m 0, prodWEven_zero, one_mul,
        prodWEven_succ m m, prodWEven_m_eq_inv_factorial]
    have h1 : w m (2 * ((0 + 1 : ℕ) : ℤ)) = (2 * (2 * (m : ℚ) - 1))⁻¹ := by
      unfold w; push_cast; congr 1; ring
    have h2 : w m (2 * ((m + 1 : ℕ) : ℤ)) = ((2 * (m : ℚ) + 2) * (-1))⁻¹ := by
      unfold w; push_cast; congr 1; ring
    rw [h1, h2]
    ring
  have hfac : (Nat.factorial (2 * m) : ℚ) = (2 * (m : ℚ)) * (Nat.factorial (2 * m - 1) : ℚ) := by
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [h2m, Nat.factorial_succ]
    rw [← h2m]
    push_cast; ring
  have hpow4 : (4 : ℚ)⁻¹ ^ (m + 4) = ((2 : ℚ) ^ (2 * m + 8))⁻¹ := by
    rw [inv_pow]
    congr 1
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, show 2 * (m + 4) = 2 * m + 8 by omega]
  have hpow2 : (2 : ℚ) ^ (2 * m + 11) = (2 : ℚ) ^ (2 * m + 8) * 8 := by
    rw [show 2 * m + 11 = (2 * m + 8) + 3 by omega, pow_add]; norm_num
  rw [hTmm, hTm1, hpow4, hpow2]
  unfold boundaryWeight QRat
  rw [hfac]
  have hm_ge2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hm0 : (m : ℚ) ≠ 0 := by linarith
  have hm1 : (m : ℚ) + 1 ≠ 0 := by linarith
  have hmm1 : (m : ℚ) - 1 ≠ 0 := by linarith
  have hm2 : (m : ℚ) + 2 ≠ 0 := by linarith
  have h2m1 : 2 * (m : ℚ) - 1 ≠ 0 := by linarith
  have h2m3 : 2 * (m : ℚ) + 3 ≠ 0 := by linarith
  have h2m_sub3 : 2 * (m : ℚ) - 3 ≠ 0 := by linarith
  have h2m2 : 2 * (m : ℚ) + 2 ≠ 0 := by linarith
  have hpow_ne : (2 : ℚ) ^ (2 * m + 8) ≠ 0 := by positivity
  have hfac_ne : (Nat.factorial (2 * m - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hDne : DDen m ≠ 0 := by
    unfold DDen
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hm0)) (pow_ne_zero 3 hm1)) hmm1) hm2) h2m1) h2m3
  -- Factor out `((2^(2m+8))⁻¹ * ((2m-1)!)⁻¹)` from both sides
  have hbw_fac :
      (48 * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2) *
          (2 * (m : ℚ) * (Nat.factorial (2 * m - 1) : ℚ)))⁻¹ =
      (Nat.factorial (2 * m - 1) : ℚ)⁻¹ *
        (96 * (m : ℚ) * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2))⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  have hL_fac :
      ((2 : ℚ) ^ (2 * m + 8))⁻¹ *
        (2 * (48 * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2) *
              (2 * (m : ℚ) * (Nat.factorial (2 * m - 1) : ℚ)))⁻¹ +
          (PNum m m / DDen m *
            ((2 * (m : ℚ) * (Nat.factorial (2 * m - 1) : ℚ))⁻¹ *
              ((2 * (2 * (m : ℚ) - 1))⁻¹ * (4 * (2 * (m : ℚ) - 3))⁻¹)) -
           PNum m 1 / DDen m *
            ((2 * (m : ℚ) * (Nat.factorial (2 * m - 1) : ℚ))⁻¹ *
              ((2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹)))) =
      (((2 : ℚ) ^ (2 * m + 8))⁻¹ * (Nat.factorial (2 * m - 1) : ℚ)⁻¹) *
        (2 * (96 * (m : ℚ) * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2))⁻¹ +
          PNum m m / DDen m * ((2 * (m : ℚ))⁻¹ * ((2 * (2 * (m : ℚ) - 1))⁻¹ * (4 * (2 * (m : ℚ) - 3))⁻¹)) -
          PNum m 1 / DDen m * ((2 * (m : ℚ))⁻¹ * ((2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹))) := by
    rw [hbw_fac, mul_inv (2 * (m : ℚ))]; ring
  have hR_fac :
      (3 * ((m : ℚ) + 2)) /
        ((2 : ℚ) ^ (2 * m + 8) * 8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 *
          (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3) * (Nat.factorial (2 * m - 1) : ℚ)) =
      (((2 : ℚ) ^ (2 * m + 8))⁻¹ * (Nat.factorial (2 * m - 1) : ℚ)⁻¹) *
        ((3 * ((m : ℚ) + 2)) /
          (8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3))) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hinv : ((2 : ℚ) ^ (2 * m + 8) * 8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 *
          (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3) * (Nat.factorial (2 * m - 1) : ℚ))⁻¹ =
        ((2 : ℚ) ^ (2 * m + 8))⁻¹ * (Nat.factorial (2 * m - 1) : ℚ)⁻¹ *
          (8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3))⁻¹ := by
      rw [← mul_inv, ← mul_inv]; congr 1; ring
    rw [hinv]; ring
  rw [hL_fac, hR_fac]
  congr 1
  -- Clear all purely polynomial denominators in `m`!
  have hBig : DDen m * (8 * (2 * (m : ℚ) - 3)) ≠ 0 :=
    mul_ne_zero hDne (mul_ne_zero (by norm_num) h2m_sub3)
  apply mul_right_cancel₀ hBig
  have hD_rhs : DDen m * (8 * (2 * (m : ℚ) - 3)) =
      (8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) *
        (12 * ((m : ℚ) - 1) * ((m : ℚ) + 2) * (2 * (m : ℚ) - 3)) := by
    unfold DDen; ring
  have hdenR : 8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hm0)) (pow_ne_zero 3 hm1)) h2m1) h2m3
  have hRHS_clear :
      (3 * ((m : ℚ) + 2)) /
          (8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) *
        (DDen m * (8 * (2 * (m : ℚ) - 3))) =
      (3 * ((m : ℚ) + 2)) *
        (12 * ((m : ℚ) - 1) * ((m : ℚ) + 2) * (2 * (m : ℚ) - 3)) := by
    rw [hD_rhs]
    calc (3 * ((m : ℚ) + 2)) /
            (8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) *
          ((8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) *
            (12 * ((m : ℚ) - 1) * ((m : ℚ) + 2) * (2 * (m : ℚ) - 3)))
        = ((3 * ((m : ℚ) + 2)) /
            (8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3)) *
            (8 * (m : ℚ) ^ 3 * ((m : ℚ) + 1) ^ 3 * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) + 3))) *
            (12 * ((m : ℚ) - 1) * ((m : ℚ) + 2) * (2 * (m : ℚ) - 3)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hdenR]
  have hB1 :
      2 * (96 * (m : ℚ) * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2))⁻¹ *
        (DDen m * (8 * (2 * (m : ℚ) - 3))) =
      2 * (m : ℚ) ^ 2 * ((m : ℚ) + 1) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) * (2 * (m : ℚ) - 3) := by
    have hden : 96 * (m : ℚ) * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm0) (pow_ne_zero 2 hm1)) h2m3) hm2
    apply mul_right_cancel₀ hden
    calc 2 * (96 * (m : ℚ) * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2))⁻¹ *
          (DDen m * (8 * (2 * (m : ℚ) - 3))) *
          (96 * (m : ℚ) * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2))
        = 2 * (DDen m * (8 * (2 * (m : ℚ) - 3))) *
            ((96 * (m : ℚ) * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2))⁻¹ *
             (96 * (m : ℚ) * ((m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 3) * ((m : ℚ) + 2))) := by ring
      _ = 2 * (DDen m * (8 * (2 * (m : ℚ) - 3))) * 1 := by rw [inv_mul_cancel₀ hden]
      _ = _ := by unfold DDen; ring
  have hB2 :
      PNum m m / DDen m *
          ((2 * (m : ℚ))⁻¹ * ((2 * (2 * (m : ℚ) - 1))⁻¹ * (4 * (2 * (m : ℚ) - 3))⁻¹)) *
        (DDen m * (8 * (2 * (m : ℚ) - 3))) =
      PNum m m * 2 * ((2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹) := by
    have h4 : (4 * (2 * (m : ℚ) - 3))⁻¹ * (8 * (2 * (m : ℚ) - 3)) = 2 := by
      have hne4 : 4 * (2 * (m : ℚ) - 3) ≠ 0 := mul_ne_zero (by norm_num) h2m_sub3
      apply mul_right_cancel₀ hne4
      calc (4 * (2 * (m : ℚ) - 3))⁻¹ * (8 * (2 * (m : ℚ) - 3)) * (4 * (2 * (m : ℚ) - 3))
          = ((4 * (2 * (m : ℚ) - 3))⁻¹ * (4 * (2 * (m : ℚ) - 3))) * (8 * (2 * (m : ℚ) - 3)) := by ring
        _ = 1 * (8 * (2 * (m : ℚ) - 3)) := by rw [inv_mul_cancel₀ hne4]
        _ = _ := by ring
    calc PNum m m / DDen m *
            ((2 * (m : ℚ))⁻¹ * ((2 * (2 * (m : ℚ) - 1))⁻¹ * (4 * (2 * (m : ℚ) - 3))⁻¹)) *
          (DDen m * (8 * (2 * (m : ℚ) - 3)))
        = (PNum m m / DDen m * DDen m) *
            ((2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹) *
            ((4 * (2 * (m : ℚ) - 3))⁻¹ * (8 * (2 * (m : ℚ) - 3))) := by ring
      _ = PNum m m * ((2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹) * 2 := by
            rw [div_mul_cancel₀ _ hDne, h4]
      _ = _ := by ring
  have hB3 :
      PNum m 1 / DDen m *
          ((2 * (m : ℚ))⁻¹ * ((2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹)) *
        (DDen m * (8 * (2 * (m : ℚ) - 3))) =
      PNum m 1 * (8 * (2 * (m : ℚ) - 3)) *
        ((2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹) := by
    calc PNum m 1 / DDen m *
            ((2 * (m : ℚ))⁻¹ * ((2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹)) *
          (DDen m * (8 * (2 * (m : ℚ) - 3)))
        = (PNum m 1 / DDen m * DDen m) * (8 * (2 * (m : ℚ) - 3)) *
            ((2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hDne]
  rw [sub_mul, add_mul, hB1, hB2, hB3, hRHS_clear]
  -- Finally cancel `(2*m) * (2*(2*m-1)) * ((2*m+2)*(-1))`!
  have hTail : (2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)) * ((2 * (m : ℚ) + 2) * (-1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm0) (mul_ne_zero (by norm_num) h2m1))
      (mul_ne_zero h2m2 (by norm_num))
  apply mul_right_cancel₀ hTail
  have hc1 : (2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹ *
      ((2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)) * ((2 * (m : ℚ) + 2) * (-1))) =
      (2 * (m : ℚ) + 2) * (-1) := by
    have h12 : (2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hm0) (mul_ne_zero (by norm_num) h2m1)
    calc (2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹ *
          ((2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)) * ((2 * (m : ℚ) + 2) * (-1)))
        = (((2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)))⁻¹ *
            ((2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)))) * ((2 * (m : ℚ) + 2) * (-1)) := by
              rw [mul_inv (2 * (m : ℚ)) (2 * (2 * (m : ℚ) - 1))]; ring
      _ = 1 * ((2 * (m : ℚ) + 2) * (-1)) := by rw [inv_mul_cancel₀ h12]
      _ = _ := one_mul _
  have hc2 : (2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹ *
      ((2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)) * ((2 * (m : ℚ) + 2) * (-1))) = 1 := by
    rw [← mul_inv, ← mul_inv, inv_mul_cancel₀ hTail]
  rw [sub_mul, add_mul]
  have ht2 : PNum m m * 2 * ((2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹) *
        ((2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)) * ((2 * (m : ℚ) + 2) * (-1))) =
      PNum m m * 2 * ((2 * (m : ℚ) + 2) * (-1)) := by
    rw [mul_assoc (PNum m m * 2), hc1]
  have ht3 : PNum m 1 * (8 * (2 * (m : ℚ) - 3)) *
        ((2 * (m : ℚ))⁻¹ * (2 * (2 * (m : ℚ) - 1))⁻¹ * ((2 * (m : ℚ) + 2) * (-1))⁻¹) *
        ((2 * (m : ℚ)) * (2 * (2 * (m : ℚ) - 1)) * ((2 * (m : ℚ) + 2) * (-1))) =
      PNum m 1 * (8 * (2 * (m : ℚ) - 3)) := by
    rw [mul_assoc, hc2, mul_one]
  rw [ht2, ht3]
  unfold PNum
  ring

/-!
## Section 5: Positivity, Exact Asymptotics, Disproof of Literal Eq. (27), and Spectral Ratio Decay
-/

/-- Strict positivity `0 < B_3(2m + 1)` for ALL `m : ℕ`. -/
theorem B3_pos (m : ℕ) : 0 < BSeq (2 * m + 1) 3 (m + 5) := by
  rcases m with _ | _ | m'
  · rw [B3_m0]; norm_num
  · rw [B3_m1]; norm_num
  · have hm : 2 ≤ m' + 2 := by omega
    rw [B3_closed_form (m' + 2) hm]
    have h2m1 : (0 : ℚ) < 2 * ((m' + 2 : ℕ) : ℚ) - 1 := by push_cast; linarith
    have hfac : (0 : ℚ) < (Nat.factorial (2 * (m' + 2) - 1) : ℚ) :=
      Nat.cast_pos.2 (Nat.factorial_pos _)
    positivity

/-- Real-valued closed form for `B_3(2m + 1)` (`m ≥ 2`). -/
lemma B3_closed_form_real (m : ℕ) (hm : 2 ≤ m) :
    (BSeq (2 * m + 1) 3 (m + 5) : ℝ) =
      (3 * ((m : ℝ) + 2)) /
        ((2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3 *
          (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial (2 * m - 1) : ℝ)) := by
  rw [B3_closed_form m hm]
  push_cast
  rfl

/-- Leading asymptotic model `A(m) = 3 / (2^13 * m^7 * 4^m * (2m - 1)!)`. -/
noncomputable def B3Asymp (m : ℕ) : ℝ :=
  (3 : ℝ) / ((2 : ℝ) ^ 13 * (m : ℝ) ^ 7 * (4 : ℝ) ^ m * (Nat.factorial (2 * m - 1) : ℝ))

/-- **Exact Asymptotic Formula (Complete Answer to Question 6):**
`B_3(2m + 1) / (3 / (2^13 * m^7 * 4^m * (2m - 1)!)) → 1` as `m → ∞`. -/
theorem B3_asymptotic_tendsto :
    Tendsto (fun m : ℕ => (BSeq (2 * m + 1) 3 (m + 5) : ℝ) / B3Asymp m) atTop (nhds 1) := by
  have hrat : ∀ᶠ m : ℕ in atTop,
      (BSeq (2 * m + 1) 3 (m + 5) : ℝ) / B3Asymp m =
        (1 + 2 / (m : ℝ)) /
          ((1 + 1 / (m : ℝ)) ^ 3 * (1 - 1 / (2 * (m : ℝ))) * (1 + 3 / (2 * (m : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    rw [B3_closed_form_real m hm]
    unfold B3Asymp
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
    have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by linarith
    have hfac_ne : (Nat.factorial (2 * m - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hpow : (2 : ℝ) ^ (2 * m + 11) = (2 : ℝ) ^ 11 * (2 : ℝ) ^ (2 * m) := by
      rw [pow_add, mul_comm]
    rw [h4m, hpow]
    have h2m_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    field_simp [hm0, hm1, h2m1, h2m3, hfac_ne, h2m_ne]
  rw [Filter.tendsto_congr' hrat]
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have heq : (fun m : ℕ => ((m : ℝ))⁻¹) = (fun m : ℕ => (1 : ℝ) / (m : ℝ)) := by
      funext m; rw [one_div]
    rwa [← heq]
  have hnum : Tendsto (fun m : ℕ => 1 + 2 / (m : ℝ)) atTop (nhds (1 + 2 * 0)) := by
    have h2 : Tendsto (fun m : ℕ => 2 * ((1 : ℝ) / (m : ℝ))) atTop (nhds (2 * 0)) :=
      hinv.const_mul 2
    have heq : (fun m : ℕ => 1 + 2 * ((1 : ℝ) / (m : ℝ))) = (fun m : ℕ => 1 + 2 / (m : ℝ)) := by
      funext m; ring
    rw [← heq]
    exact tendsto_const_nhds.add h2
  have hd1 : Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ 3) atTop (nhds ((1 + 0) ^ 3)) :=
    (tendsto_const_nhds.add hinv).pow 3
  have hd2 : Tendsto (fun m : ℕ => 1 - 1 / (2 * (m : ℝ))) atTop (nhds (1 - (1 / 2) * 0)) := by
    have h2 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) atTop (nhds ((1 / 2) * 0)) :=
      hinv.const_mul (1 / 2)
    have heq : (fun m : ℕ => 1 - (1 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) =
        (fun m : ℕ => 1 - 1 / (2 * (m : ℝ))) := by
      funext m; ring
    rw [← heq]
    exact tendsto_const_nhds.sub h2
  have hd3 : Tendsto (fun m : ℕ => 1 + 3 / (2 * (m : ℝ))) atTop (nhds (1 + (3 / 2) * 0)) := by
    have h2 : Tendsto (fun m : ℕ => (3 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) atTop (nhds ((3 / 2) * 0)) :=
      hinv.const_mul (3 / 2)
    have heq : (fun m : ℕ => (3 / 2 : ℝ) * ((1 : ℝ) / (m : ℝ))) =
        (fun m : ℕ => 3 / (2 * (m : ℝ))) := by
      funext m; ring
    rw [heq] at h2
    exact tendsto_const_nhds.add h2
  have hden := (hd1.mul hd2).mul hd3
  have hlim := hnum.div hden (by norm_num)
  have hval : (1 + 2 * (0 : ℝ)) / (((1 + 0) ^ 3 * (1 - 1 / 2 * 0)) * (1 + 3 / 2 * 0)) = 1 := by
    norm_num
  rwa [hval] at hlim

/-- Helper: `(2m - 1)! ≥ m! * m^(m - 1)` for all `m ≥ 1`. -/
lemma factorial_two_mul_sub_one_ge (m : ℕ) (hm : 1 ≤ m) :
    Nat.factorial m * m ^ (m - 1) ≤ Nat.factorial (2 * m - 1) := by
  have hgen : ∀ k : ℕ, Nat.factorial m * m ^ k ≤ Nat.factorial (m + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
      calc Nat.factorial m * m ^ k * m
          ≤ Nat.factorial (m + k) * m := Nat.mul_le_mul_right m ih
        _ ≤ (m + k + 1) * Nat.factorial (m + k) := by
            rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have heq : m + (m - 1) = 2 * m - 1 := by omega
  simpa [heq] using hgen (m - 1)

/-- **Disproof of Literal Eq. (27) of Djakov–Mityagin:**
For EVERY `C > 0`, the literal bound `|B_3(2m + 1)| ≥ C^m / m!` FAILS for all sufficiently large `m`
(because `B_3(2m + 1)` decays at the `1 / (4^m (2m - 1)!)` scale, super-exponentially faster than
`C^m / m!`). -/
theorem B3_refutes_literal_eq27 (C : ℝ) (hC : 0 < C) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      |(BSeq (2 * m + 1) 3 (m + 5) : ℝ)| < C ^ m / (Nat.factorial m : ℝ) := by
  -- Choose `M ≥ 2` such that `M * C ≥ 1`, i.e., `1 / C ≤ M`
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / C)
  refine ⟨max 2 (K + 1), fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hmK : K + 1 ≤ m := le_trans (le_max_right _ _) hm
  have hpos : (0 : ℝ) < (BSeq (2 * m + 1) 3 (m + 5) : ℝ) := by
    exact_mod_cast B3_pos m
  rw [abs_of_pos hpos, B3_closed_form_real m hm2]
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_gt : 1 / C < (m : ℝ) := by
    have : (K : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : K < m)
    linarith
  have hmC : 1 < C * (m : ℝ) := by
    have := (div_lt_iff₀ hC).1 hm_gt
    linarith
  have hfac_ge : (Nat.factorial m : ℝ) * (m : ℝ) ^ (m - 1) ≤ (Nat.factorial (2 * m - 1) : ℝ) := by
    exact_mod_cast factorial_two_mul_sub_one_ge m (by omega)
  have hfac_m_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfac_2m_pos : (0 : ℝ) < (Nat.factorial (2 * m - 1) : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hden_pos : (0 : ℝ) <
      (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial (2 * m - 1) : ℝ) := by
    have : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    positivity
  rw [div_lt_div_iff₀ hden_pos hfac_m_pos]
  -- Show `3 * (m + 2) * m! < C^m * (2^(2m+11) * m^3 * (m+1)^3 * (2m-1) * (2m+3) * (2m-1)!)`
  -- Since `C * m > 1`, `C^m * m^m = (C * m)^m > 1`, so `C^m * m^(m-1) > 1 / m`,
  -- while `2^(2m+11) * m^3 * (m+1)^3 * (2m-1) * (2m+3) > 3 * m * (m + 2)`!
  have hCm_gt1 : (1 : ℝ) < (C * (m : ℝ)) ^ m := one_lt_pow₀ hmC (by omega)
  have hCm_split : C ^ m * (m : ℝ) ^ (m - 1) * (m : ℝ) = (C * (m : ℝ)) ^ m := by
    rw [mul_pow, mul_assoc, ← pow_succ, show m - 1 + 1 = m by omega]
  have hpoly_gt : 3 * ((m : ℝ) + 2) <
      (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) := by
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 11) := one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ (2 * (m : ℝ) - 1) := by linarith
    have h2 : (1 : ℝ) ≤ (2 * (m : ℝ) + 3) := by linarith
    have h3 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h4 : 3 * ((m : ℝ) + 2) < ((m : ℝ) + 1) ^ 3 := by nlinarith
    have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 := by nlinarith
    have hprod2 : (1 : ℝ) ≤ (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) := by nlinarith
    have hprod : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 *
        ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) := by nlinarith
    have hpos4 : (0 : ℝ) < ((m : ℝ) + 1) ^ 3 := by positivity
    calc 3 * ((m : ℝ) + 2) < ((m : ℝ) + 1) ^ 3 := h4
      _ = 1 * ((m : ℝ) + 1) ^ 3 := (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3))) *
            ((m : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_right hprod (le_of_lt hpos4)
      _ = _ := by ring
  have hstep1 : 3 * ((m : ℝ) + 2) * (Nat.factorial m : ℝ) <
      (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial m : ℝ) :=
    mul_lt_mul_of_pos_right hpoly_gt hfac_m_pos
  have hstep2 :
      (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial m : ℝ) <
      (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial m : ℝ) *
        (C * (m : ℝ)) ^ m := by
    have hpos_lhs : (0 : ℝ) <
        (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
          (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial m : ℝ) := by
      have : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
      positivity
    exact lt_mul_of_one_lt_right hpos_lhs hCm_gt1
  have hstep3 :
      (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial m : ℝ) *
        (C * (m : ℝ)) ^ m ≤
      C ^ m * ((2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial (2 * m - 1) : ℝ)) := by
    rw [← hCm_split]
    have hrew :
        (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
          (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial m : ℝ) *
          (C ^ m * (m : ℝ) ^ (m - 1) * (m : ℝ)) =
        C ^ m * ((2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3 *
          (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) *
          ((Nat.factorial m : ℝ) * (m : ℝ) ^ (m - 1))) := by ring
    rw [hrew]
    have hcoef : (0 : ℝ) ≤
        C ^ m * ((2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3 *
          (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) := by
      have : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
      positivity
    nlinarith
  linarith

/-- **Sharp `(2m)!`-Scale Lower Bound (Replacement for Eq. (27)):**
For EVERY `m ≥ 2`, `B_3(2m + 1) ≥ (1 / 2000)^m / (2m)!`. -/
theorem B3_sharp_two_m_factorial_lower_bound (m : ℕ) (hm : 2 ≤ m) :
    (1 / 2000 : ℝ) ^ m / (Nat.factorial (2 * m) : ℝ) ≤
      (BSeq (2 * m + 1) 3 (m + 5) : ℝ) := by
  rw [B3_closed_form_real m hm]
  have hfac : (Nat.factorial (2 * m) : ℝ) = (2 * (m : ℝ)) * (Nat.factorial (2 * m - 1) : ℝ) := by
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [h2m, Nat.factorial_succ]
    rw [← h2m]; push_cast; ring
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfac_2m_pos : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfac_2m1_pos : (0 : ℝ) < (Nat.factorial (2 * m - 1) : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hden_pos : (0 : ℝ) <
      (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial (2 * m - 1) : ℝ) := by
    have : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    positivity
  rw [div_le_div_iff₀ hfac_2m_pos hden_pos, hfac]
  -- Suffices to show: `2^(2m+11) * m^3 * (m+1)^3 * (2m-1) * (2m+3) ≤ 2000^m * 6 * m * (m + 2)`
  have hcore :
      (2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) ≤
      (2000 : ℝ) ^ m * (6 * ((m : ℝ) + 2)) := by
    -- Induction on `m ≥ 2`!
    clear hfac hfac_2m_pos hfac_2m1_pos hden_pos hm_ge2
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2pow : (2 : ℝ) ^ (2 * (k + 1) + 11) = 4 * (2 : ℝ) ^ (2 * k + 11) := by
        rw [show 2 * (k + 1) + 11 = (2 * k + 11) + 2 by omega, pow_add]; ring
      have h2000 : (2000 : ℝ) ^ (k + 1) = 2000 * (2000 : ℝ) ^ k := by rw [pow_succ, mul_comm]
      push_cast
      rw [h2pow, h2000]
      -- Each polynomial factor grows by at most `3/2`, and `(3/2)^7 < 20`, so `4 * 20 = 80 ≤ 2000`!
      have hg1 : ((k : ℝ) + 1) ^ 2 ≤ (9 / 4 : ℝ) * (k : ℝ) ^ 2 := by nlinarith
      have hg2 : ((k : ℝ) + 1 + 1) ^ 3 ≤ (27 / 8 : ℝ) * ((k : ℝ) + 1) ^ 3 := by nlinarith
      have hg3 : (2 * ((k : ℝ) + 1) - 1) ≤ (5 / 3 : ℝ) * (2 * (k : ℝ) - 1) := by linarith
      have hg4 : (2 * ((k : ℝ) + 1) + 3) ≤ (9 / 7 : ℝ) * (2 * (k : ℝ) + 3) := by linarith
      have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 11) := by positivity
      have hpos_a : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
      have hpos_b : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by positivity
      have hpos_c : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
      have hpos_d : (0 : ℝ) ≤ 2 * (k : ℝ) + 3 := by linarith
      have hstep :
          4 * (2 : ℝ) ^ (2 * k + 11) * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1 + 1) ^ 3 *
            (2 * ((k : ℝ) + 1) - 1) * (2 * ((k : ℝ) + 1) + 3) ≤
          (4 * (9 / 4) * (27 / 8) * (5 / 3) * (9 / 7)) *
            ((2 : ℝ) ^ (2 * k + 11) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 3 *
              (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 3)) := by
        have h12 : ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1 + 1) ^ 3 ≤
            ((9 / 4 : ℝ) * (k : ℝ) ^ 2) * ((27 / 8 : ℝ) * ((k : ℝ) + 1) ^ 3) :=
          mul_le_mul hg1 hg2 (by positivity) (by positivity)
        have h34 : (2 * ((k : ℝ) + 1) - 1) * (2 * ((k : ℝ) + 1) + 3) ≤
            ((5 / 3 : ℝ) * (2 * (k : ℝ) - 1)) * ((9 / 7 : ℝ) * (2 * (k : ℝ) + 3)) :=
          mul_le_mul hg3 hg4 (by linarith) (by linarith)
        have h1234 := mul_le_mul h12 h34 (by nlinarith) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left h1234 (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * k + 11))
        linarith
      have hconst : (4 * (9 / 4 : ℝ) * (27 / 8) * (5 / 3) * (9 / 7)) ≤ 2000 := by norm_num
      have hrhs_pos : (0 : ℝ) ≤ (2000 : ℝ) ^ k * (6 * ((k : ℝ) + 2)) := by positivity
      calc 4 * (2 : ℝ) ^ (2 * k + 11) * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1 + 1) ^ 3 *
            (2 * ((k : ℝ) + 1) - 1) * (2 * ((k : ℝ) + 1) + 3)
          ≤ (4 * (9 / 4 : ℝ) * (27 / 8) * (5 / 3) * (9 / 7)) *
              ((2 : ℝ) ^ (2 * k + 11) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 3 *
                (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 3)) := hstep
        _ ≤ 2000 * ((2000 : ℝ) ^ k * (6 * ((k : ℝ) + 2))) := by
              exact mul_le_mul hconst ih (by positivity) (by norm_num)
        _ ≤ 2000 * (2000 : ℝ) ^ k * (6 * ((k : ℝ) + 1 + 2)) := by nlinarith
  have h1 : (1 / 2000 : ℝ) ^ m *
        ((2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3 *
          (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) * (Nat.factorial (2 * m - 1) : ℝ)) =
      ((1 / 2000 : ℝ) ^ m * ((2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
          (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3))) *
        ((m : ℝ) * (Nat.factorial (2 * m - 1) : ℝ)) := by ring
  have h2 : 3 * ((m : ℝ) + 2) * (2 * (m : ℝ) * (Nat.factorial (2 * m - 1) : ℝ)) =
      (6 * ((m : ℝ) + 2)) * ((m : ℝ) * (Nat.factorial (2 * m - 1) : ℝ)) := by ring
  rw [h1, h2]
  have hmul_core : (1 / 2000 : ℝ) ^ m *
        ((2 : ℝ) ^ (2 * m + 11) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3 *
          (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) ≤
      6 * ((m : ℝ) + 2) := by
    have h2000_pos : (0 : ℝ) < (2000 : ℝ) ^ m := by positivity
    rw [one_div, inv_pow, inv_mul_le_iff₀ h2000_pos]
    exact hcore
  exact mul_le_mul_of_nonneg_right hmul_core (by positivity)

/-- **Spectral-Ratio Decay for Antiperiodic Hill Operators (`v(x) = a e^{-2ix} + b e^{4ix}`):**
Even though literal Eq. (27) (`C^m / m!`) fails, our exact `(2m)!`-scale lower bound still forces
the leading spectral ratio
`(|a|^(2m+1) / (4^(2m) * ((2m)!)^2)) / (|a|^3 * |b|^(m+2) * B_3(2m + 1))`
to decay to `0` super-exponentially as `m → ∞` for EVERY `a ≠ 0, b ≠ 0`! -/
theorem spectral_ratio_tendsto_zero (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto
      (fun m : ℕ =>
        (|a| ^ (2 * m + 1) / ((4 : ℝ) ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ)) ^ 2)) /
        (|a| ^ 3 * |b| ^ (m + 2) * (BSeq (2 * m + 1) 3 (m + 5) : ℝ)))
      atTop (nhds 0) := by
  have ha_pos : 0 < |a| := abs_pos.2 ha
  have hb_pos : 0 < |b| := abs_pos.2 hb
  set R : ℝ := 2000 * |a| ^ 2 / (16 * |b|)
  have hR_pos : 0 < R := by positivity
  -- Show eventually `0 ≤ ratio m ≤ (|a| / (|a|^3 * |b|^2)) * R^m / (2m)!`, which tends to `0`!
  have hnonneg : ∀ᶠ m : ℕ in atTop,
      0 ≤ (|a| ^ (2 * m + 1) / ((4 : ℝ) ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ)) ^ 2)) /
          (|a| ^ 3 * |b| ^ (m + 2) * (BSeq (2 * m + 1) 3 (m + 5) : ℝ)) := by
    filter_upwards with m
    have hB : (0 : ℝ) < (BSeq (2 * m + 1) 3 (m + 5) : ℝ) := by exact_mod_cast B3_pos m
    positivity
  have hle : ∀ᶠ m : ℕ in atTop,
      (|a| ^ (2 * m + 1) / ((4 : ℝ) ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ)) ^ 2)) /
          (|a| ^ 3 * |b| ^ (m + 2) * (BSeq (2 * m + 1) 3 (m + 5) : ℝ)) ≤
        (|a| / (|a| ^ 3 * |b| ^ 2)) * (R ^ m / (Nat.factorial m : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hB_lb := B3_sharp_two_m_factorial_lower_bound m hm
    have hB_pos : (0 : ℝ) < (BSeq (2 * m + 1) 3 (m + 5) : ℝ) := by exact_mod_cast B3_pos m
    have hfac_m_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hfac_2m_pos : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hfac_le : (Nat.factorial m : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hlb_pos : (0 : ℝ) < (1 / 2000 : ℝ) ^ m / (Nat.factorial (2 * m) : ℝ) := by positivity
    have hstep1 :
        (|a| ^ (2 * m + 1) / ((4 : ℝ) ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ)) ^ 2)) /
            (|a| ^ 3 * |b| ^ (m + 2) * (BSeq (2 * m + 1) 3 (m + 5) : ℝ)) ≤
        (|a| ^ (2 * m + 1) / ((4 : ℝ) ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ)) ^ 2)) /
            (|a| ^ 3 * |b| ^ (m + 2) * ((1 / 2000 : ℝ) ^ m / (Nat.factorial (2 * m) : ℝ))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hB_lb (by positivity)
    have hsimp :
        (|a| ^ (2 * m + 1) / ((4 : ℝ) ^ (2 * m) * ((Nat.factorial (2 * m) : ℝ)) ^ 2)) /
            (|a| ^ 3 * |b| ^ (m + 2) * ((1 / 2000 : ℝ) ^ m / (Nat.factorial (2 * m) : ℝ))) =
        (|a| / (|a| ^ 3 * |b| ^ 2)) * (R ^ m / (Nat.factorial (2 * m) : ℝ)) := by
      dsimp only [R]
      rw [pow_add |a| (2 * m) 1, pow_one, pow_mul |a| 2 m,
          pow_mul (4 : ℝ) 2 m, show (4 : ℝ) ^ 2 = 16 by norm_num,
          pow_add |b| m 2, div_pow, div_pow, mul_pow, mul_pow, one_pow]
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hfac_2m_pos]
      all_goals ring
    rw [hsimp] at hstep1
    refine le_trans hstep1 ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hfac_m_pos hfac_le
  -- `R^m / m! → 0` as `m → ∞`!
  have hR_tendsto : Tendsto (fun m : ℕ => R ^ m / (Nat.factorial m : ℝ)) atTop (nhds 0) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hratio : ∀ k : ℕ, R ^ (N + k) / (Nat.factorial (N + k) : ℝ) ≤
        (R ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul,
            pow_succ, ← mul_assoc]
        have hstep : R / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          push_cast; linarith
        have hrew : R ^ (N + k) * R / (((N + k + 1 : ℕ) : ℝ) * (Nat.factorial (N + k) : ℝ)) =
            (R ^ (N + k) / (Nat.factorial (N + k) : ℝ)) * (R / ((N + k + 1 : ℕ) : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul ih hstep (by positivity) (by positivity)
    have hgeom : Tendsto (fun m : ℕ => (R ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ (m - N))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m - N)) atTop (nhds 0) :=
        h1.comp (tendsto_sub_atTop_nat N)
      simpa using h2.const_mul (R ^ N / (Nat.factorial N : ℝ))
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hgeom
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have heq : N + (m - N) = m := by omega
    simpa [heq] using hratio (m - N)
  have hupper : Tendsto (fun m : ℕ => (|a| / (|a| ^ 3 * |b| ^ 2)) * (R ^ m / (Nat.factorial m : ℝ)))
      atTop (nhds 0) := by
    have h := hR_tendsto.const_mul (|a| / (|a| ^ 3 * |b| ^ 2))
    rwa [mul_zero] at h
  exact squeeze_zero' hnonneg hle hupper

end DjakovMityaginWalks
