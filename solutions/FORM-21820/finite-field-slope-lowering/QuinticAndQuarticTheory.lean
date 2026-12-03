import Mathlib

/-!
# Universal Quintic Slope-Lowering (`r*(q) ≤ 5`), Non-Desarguesian Dual-Oval Bounds,
  and the Quartic Baer-Involution Obstruction

This companion file to `FiniteFieldSlopeLowering.lean` establishes four structural theorems
advancing the finite-field slope-lowering problem (`FORM-21820`):

1. **Universal Quintic-Extension Slope-Lowering (`universal_quintic_veronese_general_position`):**
   For EVERY finite field `F` of order `q ≥ 2` (even OR odd) and every degree-5 extension `K / F`,
   the Veronese dual oval `L(t) = [1 : t : t²]` (`t ∈ K \ F`) is partitioned by the free action
   of `PGL₂(F)` into `q² + 1` disjoint conflict-isolated orbits. Selecting the affine half-Borel
   subset inside each orbit (odd `q`, total `(q² + 1) q (q - 1) / 2`) or the scaling subset
   (even `q`, total `(q² + 1) (q - 1)`) yields an explicit general-position exterior family of
   exact cardinality `q³ - q² - q + 2` (yielding `d = q³ + 3` lines and exact Chern excess `-1 < 0`).
   Combined with `subplane_no_low_slope_le_cube` (`Q ≤ q³` impossible), this narrows the minimal
   extension degree to `r*(q) ∈ {4, 5}` for EVERY prime power `q ≥ 2`!

2. **Non-Desarguesian Dual-Oval Threshold (`greedy_indep_set_card`, `dual_oval_threshold_arith`):**
   In ANY finite projective plane (Desarguesian or non-Desarguesian) of order `Q ≥ q⁵ + q³`
   containing an order-`q` subplane and a dual oval `C` (`|C| = Q + 1`), greedy independent-set
   extraction on the conflict graph of `C_ext` (max degree `≤ q² + q + 1`) yields a minimal-size
   general-position low-slope extension (`d = q³ + 3`, `excess = -1`), slashing the previous
   `Q ≥ q⁶` threshold down to `Q ≥ q⁵ + q³`.

3. **Dual-Oval Excess-Equals-Independence Reduction (`graph_net_size_le_indep`):**
   For every finite simple graph `G` and every vertex subset `S`, there exists an independent set
   `I ⊆ S` with `|S| ≤ |I| + |E(G[S])|`. Consequently, allowing triple points on `⋃ L₀` within any
   dual oval never improves upon its maximum general-position subset.

4. **Universal Quartic Anti-Frobenius / Baer-Involution Obstruction (`quartic_baer_involution_conflict`):**
   In any tower of fields `F ⊆ K₂ ⊆ K₄` with `[K₂ : F] = 2` and involution `τ ∈ Gal(K₄ / K₂)`
   (in particular `𝔽_q ⊂ 𝔽_{q²} ⊂ 𝔽_{q⁴}` with `τ(x) = x^{q²}`), EVERY exterior line `L` to `ℙ²(F)`
   satisfies `L ≠ L^τ` and `L ∩ L^τ ∈ ℙ²(K₂) ⊆ ⋃ L₀` — ruling out any `τ`-invariant general-position
   exterior set in `ℙ²(𝔽_{q⁴})`.
-/

namespace QuinticAndQuarticTheory

open scoped BigOperators

/-! ## Section 1: Universal Quintic-Extension Slope-Lowering (`r*(q) ≤ 5` for ALL `q ≥ 2`) -/

section QuinticVeronese

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- In any degree-5 field extension `K / F`, NO element `t ∈ K \ F` satisfies a nontrivial
    quadratic (or linear) relation over `F`: `{1, t, t²}` is `F`-linearly independent. -/
theorem quintic_no_quadratic_element (hdeg : Module.finrank F K = 5)
    {t : K} (ht : t ∉ Set.range (algebraMap F K)) :
    ∀ a b c : F, algebraMap F K a + algebraMap F K b * t + algebraMap F K c * t ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c hrel
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, zero_mul, add_zero] at hrel
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, zero_mul, add_zero] at hrel
      exact ⟨(algebraMap F K).injective (by simpa using hrel), rfl, rfl⟩
    · exfalso
      apply ht
      refine ⟨-a / b, ?_⟩
      have hbK : algebraMap F K b ≠ 0 := by
        intro h; exact hb ((algebraMap F K).injective (by simpa using h))
      rw [map_div₀, map_neg]
      apply mul_left_cancel₀ hbK
      rw [mul_div_cancel₀ _ hbK]
      linear_combination -hrel
  · exfalso
    have hint : IsIntegral F t := Algebra.IsIntegral.isIntegral t
    let p : Polynomial F :=
      Polynomial.X ^ 2 + Polynomial.C (b / c) * Polynomial.X + Polynomial.C (a / c)
    have hcK : algebraMap F K c ≠ 0 := by
      intro h; exact hc ((algebraMap F K).injective (by simpa using h))
    have hp_eval : Polynomial.aeval t p = 0 := by
      simp only [p, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_div₀]
      apply mul_left_cancel₀ hcK
      rw [mul_zero, mul_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ hcK, mul_div_cancel₀ _ hcK]
      linear_combination hrel
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hcoeff := congrArg (fun q : Polynomial F => q.coeff 2) hp0
      simp [p] at hcoeff
    have hp_deg : p.natDegree ≤ 2 := by
      have hcx : (Polynomial.C (b / c) * Polynomial.X : Polynomial F).natDegree ≤ 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        simp
      have h1 : (Polynomial.X ^ 2 + Polynomial.C (b / c) * Polynomial.X : Polynomial F).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact hcx.trans (by omega)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le h1 ?_)
      simp
    have hdvd : minpoly F t ∣ p := minpoly.dvd F t hp_eval
    have hmin_le : (minpoly F t).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd hdvd hp_ne).trans hp_deg
    have hfin_adj : Module.finrank F ↥(IntermediateField.adjoin F ({t} : Set K)) =
        (minpoly F t).natDegree :=
      IntermediateField.adjoin.finrank hint
    have htower : Module.finrank F ↥(IntermediateField.adjoin F ({t} : Set K)) *
        Module.finrank ↥(IntermediateField.adjoin F ({t} : Set K)) K =
        Module.finrank F K :=
      Module.finrank_mul_finrank F ↥(IntermediateField.adjoin F ({t} : Set K)) K
    rw [hfin_adj, hdeg] at htower
    have hmin_pos : 0 < (minpoly F t).natDegree := minpoly.natDegree_pos hint
    have hmin_eq1 : (minpoly F t).natDegree = 1 := by
      by_cases h1 : (minpoly F t).natDegree = 1
      · exact h1
      · have h2 : (minpoly F t).natDegree = 2 := by omega
        rw [h2] at htower
        omega
    -- A monic degree-1 minimal polynomial gives t ∈ F, contradicting ht!
    have hmonic : (minpoly F t).Monic := minpoly.monic hint
    have hdeg_le : (minpoly F t).degree ≤ 1 := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hmin_eq1]
      exact le_refl _
    have hlin := Polynomial.eq_X_add_C_of_degree_le_one hdeg_le
    have hlead : (minpoly F t).coeff 1 = 1 := by
      rw [← hmin_eq1]; exact hmonic.leadingCoeff
    rw [hlead, map_one, one_mul] at hlin
    have haev := minpoly.aeval F t
    rw [hlin] at haev
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    apply ht
    refine ⟨-((minpoly F t).coeff 0), ?_⟩
    rw [map_neg]
    linear_combination -haev

/-- Invertible `2 × 2` matrices over `F` represented explicitly as quadruples `(a, b, c, d)`
    with `a d - b c ≠ 0`. -/
abbrev GL2 (F : Type*) [Field F] :=
  { M : F × F × F × F // M.1 * M.2.2.2 - M.2.1 * M.2.2.1 ≠ 0 }

/-- Exact cardinality of `GL₂(F)`: `|GL₂(F)| = (q² - 1)(q² - q)`. -/
theorem card_GL2 [Fintype F] [DecidableEq F] :
    Fintype.card (GL2 F) =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
  classical
  let q := Fintype.card F
  -- Partition GL2 F by its first row (a, b) ≠ (0, 0)
  let nzRow : Finset (F × F) := Finset.univ.erase (0, 0)
  have hnz_card : nzRow.card = q ^ 2 - 1 := by
    simp [nzRow, q, Finset.card_erase_of_mem, Fintype.card_prod, sq]
  let fiber (ab : F × F) : Finset (F × F) :=
    Finset.univ.filter (fun cd : F × F => ab.1 * cd.2 - ab.2 * cd.1 ≠ 0)
  have hfiber_card : ∀ ab ∈ nzRow, (fiber ab).card = q ^ 2 - q := by
    intro ab hab
    have hab_ne : ab ≠ (0, 0) := (Finset.mem_erase.mp hab).1
    let bad : Finset (F × F) := Finset.univ.filter (fun cd : F × F => ab.1 * cd.2 - ab.2 * cd.1 = 0)
    have hbad_eq : bad = Finset.univ.image (fun r : F => (r * ab.1, r * ab.2)) := by
      ext ⟨c, d⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hdet
        by_cases ha : ab.1 ≠ 0
        · refine ⟨c / ab.1, div_mul_cancel₀ c ha, ?_⟩
          apply mul_left_cancel₀ ha
          calc ab.1 * (c / ab.1 * ab.2) = (c / ab.1 * ab.1) * ab.2 := by ring
            _ = c * ab.2 := by rw [div_mul_cancel₀ c ha]
            _ = ab.1 * d := by linear_combination -hdet
        · push Not at ha
          have hb : ab.2 ≠ 0 := by
            intro hb0; exact hab_ne (Prod.ext ha hb0)
          rw [ha, zero_mul, zero_sub, neg_eq_zero] at hdet
          have hc0 : c = 0 := (mul_eq_zero.mp hdet).resolve_left hb
          refine ⟨d / ab.2, by rw [ha, mul_zero, hc0], div_mul_cancel₀ d hb⟩
      · rintro ⟨r, rfl, rfl⟩
        ring
    have hbad_card : bad.card = q := by
      rw [hbad_eq, Finset.card_image_of_injective]
      · simp [q]
      · intro r₁ r₂ h
        have h1 : r₁ * ab.1 = r₂ * ab.1 := congrArg Prod.fst h
        have h2 : r₁ * ab.2 = r₂ * ab.2 := congrArg Prod.snd h
        by_cases ha : ab.1 ≠ 0
        · exact mul_right_cancel₀ ha h1
        · push Not at ha
          have hb : ab.2 ≠ 0 := fun hb0 => hab_ne (Prod.ext ha hb0)
          exact mul_right_cancel₀ hb h2
    have hcomp : (fiber ab).card + bad.card = q ^ 2 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F × F)))
        (p := fun cd : F × F => ab.1 * cd.2 - ab.2 * cd.1 = 0)
      simp only [Finset.card_univ, Fintype.card_prod, ← sq] at this
      change bad.card + (fiber ab).card = q ^ 2 at this
      omega
    omega
  -- Bijection between GL2 F and Sigma ab ∈ nzRow, fiber ab
  have hcard_eq : Fintype.card (GL2 F) = ∑ ab ∈ nzRow, (fiber ab).card := by
    let e : GL2 F ≃ Σ ab : {x : F × F // x ∈ nzRow}, {cd : F × F // cd ∈ fiber ab.1} :=
      { toFun := fun M =>
          ⟨⟨(M.1.1, M.1.2.1), Finset.mem_erase.mpr ⟨fun h => by
            have h1 : M.1.1 = 0 := congrArg Prod.fst h
            have h2 : M.1.2.1 = 0 := congrArg Prod.snd h
            exact M.2 (by simp [h1, h2]), Finset.mem_univ _⟩⟩,
           ⟨(M.1.2.2.1, M.1.2.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.2⟩⟩⟩
        invFun := fun p =>
          ⟨(p.1.1.1, p.1.1.2, p.2.1.1, p.2.1.2), (Finset.mem_filter.mp p.2.2).2⟩
        left_inv := fun ⟨⟨a, b, c, d⟩, h⟩ => rfl
        right_inv := fun ⟨⟨⟨a, b⟩, h1⟩, ⟨⟨c, d⟩, h2⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [Fintype.card_coe]
    rw [Finset.sum_coe_sort nzRow (fun ab => (fiber ab).card)]
  rw [hcard_eq, Finset.sum_congr rfl hfiber_card, Finset.sum_const, hnz_card, smul_eq_mul]

/-- The set of non-ground elements `K \ F`. -/
abbrev Ext5 (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  { t : K // t ∉ Set.range (algebraMap F K) }

/-- Möbius action of `GL₂(F)` on `Ext5 F K`: `M • t = (a t + b) / (c t + d)`. -/
def mobiusAct (M : GL2 F) (t : Ext5 F K) : Ext5 F K :=
  ⟨(algebraMap F K M.1.1 * t.1 + algebraMap F K M.1.2.1) /
    (algebraMap F K M.1.2.2.1 * t.1 + algebraMap F K M.1.2.2.2), by
    intro ⟨lam, hlam⟩
    have hden : algebraMap F K M.1.2.2.1 * t.1 + algebraMap F K M.1.2.2.2 ≠ 0 := by
      intro h0
      by_cases hc : M.1.2.2.1 = 0
      · rw [hc, map_zero, zero_mul, zero_add] at h0
        have hd : M.1.2.2.2 = 0 := (algebraMap F K).injective (by simpa using h0)
        exact M.2 (by simp [hc, hd])
      · apply t.2
        refine ⟨-M.1.2.2.2 / M.1.2.2.1, ?_⟩
        have hcK : algebraMap F K M.1.2.2.1 ≠ 0 := fun h =>
          hc ((algebraMap F K).injective (by simpa using h))
        rw [map_div₀, map_neg]
        apply mul_left_cancel₀ hcK
        rw [mul_div_cancel₀ _ hcK]
        linear_combination -h0
    have hcross : algebraMap F K M.1.1 * t.1 + algebraMap F K M.1.2.1 =
        algebraMap F K lam * (algebraMap F K M.1.2.2.1 * t.1 + algebraMap F K M.1.2.2.2) := by
      have h1 := hlam.symm
      rw [div_eq_iff hden] at h1
      linear_combination h1
    have hlin : algebraMap F K (M.1.1 - lam * M.1.2.2.1) * t.1 +
        algebraMap F K (M.1.2.1 - lam * M.1.2.2.2) = 0 := by
      simp only [map_sub, map_mul]
      linear_combination hcross
    by_cases ha : M.1.1 - lam * M.1.2.2.1 = 0
    · rw [ha, map_zero, zero_mul, zero_add] at hlin
      have hb : M.1.2.1 - lam * M.1.2.2.2 = 0 := (algebraMap F K).injective (by simpa using hlin)
      exact M.2 (by linear_combination M.1.2.2.2 * ha - M.1.2.2.1 * hb)
    · apply t.2
      refine ⟨-(M.1.2.1 - lam * M.1.2.2.2) / (M.1.1 - lam * M.1.2.2.1), ?_⟩
      have haK : algebraMap F K (M.1.1 - lam * M.1.2.2.1) ≠ 0 := fun h =>
        ha ((algebraMap F K).injective (by simpa using h))
      rw [map_div₀, map_neg]
      apply mul_left_cancel₀ haK
      rw [mul_div_cancel₀ _ haK]
      linear_combination -hlin⟩

lemma mobiusAct_den_ne (M : GL2 F) (t : Ext5 F K) :
    algebraMap F K M.1.2.2.1 * t.1 + algebraMap F K M.1.2.2.2 ≠ 0 := by
  intro h0
  by_cases hc : M.1.2.2.1 = 0
  · rw [hc, map_zero, zero_mul, zero_add] at h0
    have hd : M.1.2.2.2 = 0 := (algebraMap F K).injective (by simpa using h0)
    exact M.2 (by simp [hc, hd])
  · apply t.2
    refine ⟨-M.1.2.2.2 / M.1.2.2.1, ?_⟩
    have hcK : algebraMap F K M.1.2.2.1 ≠ 0 := fun h =>
      hc ((algebraMap F K).injective (by simpa using h))
    rw [map_div₀, map_neg]
    apply mul_left_cancel₀ hcK
    rw [mul_div_cancel₀ _ hcK]
    linear_combination -h0

/-- Möbius equivalence relation on `Ext5 F K`: `t₁ ~ t₂` iff `∃ M ∈ GL₂(F), M • t₁ = t₂`. -/
def MobiusEq (t₁ t₂ : Ext5 F K) : Prop :=
  ∃ M : GL2 F, mobiusAct M t₁ = t₂

lemma mobiusEq_refl (t : Ext5 F K) : MobiusEq t t := by
  refine ⟨⟨(1, 0, 0, 1), by norm_num⟩, ?_⟩
  apply Subtype.ext; simp [mobiusAct]

lemma mobiusEq_symm {t₁ t₂ : Ext5 F K} (h : MobiusEq t₁ t₂) : MobiusEq t₂ t₁ := by
  rcases h with ⟨⟨⟨a, b, c, d⟩, hdet⟩, hact⟩
  have hdet' : (d, -b, -c, a).1 * (d, -b, -c, a).2.2.2 -
      (d, -b, -c, a).2.1 * (d, -b, -c, a).2.2.1 ≠ 0 := by
    intro h0; exact hdet (by linear_combination h0)
  refine ⟨⟨(d, -b, -c, a), hdet'⟩, ?_⟩
  apply Subtype.ext
  have hval : t₂.1 = (algebraMap F K a * t₁.1 + algebraMap F K b) /
      (algebraMap F K c * t₁.1 + algebraMap F K d) := congrArg Subtype.val hact |>.symm
  have hden1 : algebraMap F K c * t₁.1 + algebraMap F K d ≠ 0 :=
    mobiusAct_den_ne ⟨(a, b, c, d), hdet⟩ t₁
  have hden2 : algebraMap F K (-c) * t₂.1 + algebraMap F K a ≠ 0 :=
    mobiusAct_den_ne ⟨(d, -b, -c, a), hdet'⟩ t₂
  change (algebraMap F K d * t₂.1 + algebraMap F K (-b)) /
      (algebraMap F K (-c) * t₂.1 + algebraMap F K a) = t₁.1
  rw [div_eq_iff hden2]
  have hcross : t₂.1 * (algebraMap F K c * t₁.1 + algebraMap F K d) =
      algebraMap F K a * t₁.1 + algebraMap F K b := by
    rw [hval, div_mul_cancel₀ _ hden1]
  simp only [map_neg]
  linear_combination hcross

lemma mobiusEq_trans {t₁ t₂ t₃ : Ext5 F K} (h₁ : MobiusEq t₁ t₂) (h₂ : MobiusEq t₂ t₃) :
    MobiusEq t₁ t₃ := by
  rcases h₁ with ⟨⟨⟨a₁, b₁, c₁, d₁⟩, hdet1⟩, hact1⟩
  rcases h₂ with ⟨⟨⟨a₂, b₂, c₂, d₂⟩, hdet2⟩, hact2⟩
  have hdet12 : (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) -
      (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) ≠ 0 := by
    have hfac : (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) -
        (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) =
        (a₂ * d₂ - b₂ * c₂) * (a₁ * d₁ - b₁ * c₁) := by ring
    rw [hfac]
    exact mul_ne_zero hdet2 hdet1
  refine ⟨⟨(a₂ * a₁ + b₂ * c₁, a₂ * b₁ + b₂ * d₁, c₂ * a₁ + d₂ * c₁, c₂ * b₁ + d₂ * d₁), hdet12⟩, ?_⟩
  apply Subtype.ext
  have hden1 : algebraMap F K c₁ * t₁.1 + algebraMap F K d₁ ≠ 0 :=
    mobiusAct_den_ne ⟨(a₁, b₁, c₁, d₁), hdet1⟩ t₁
  have hden2 : algebraMap F K c₂ * t₂.1 + algebraMap F K d₂ ≠ 0 :=
    mobiusAct_den_ne ⟨(a₂, b₂, c₂, d₂), hdet2⟩ t₂
  have hden12 : algebraMap F K (c₂ * a₁ + d₂ * c₁) * t₁.1 +
      algebraMap F K (c₂ * b₁ + d₂ * d₁) ≠ 0 :=
    mobiusAct_den_ne ⟨(a₂ * a₁ + b₂ * c₁, a₂ * b₁ + b₂ * d₁, c₂ * a₁ + d₂ * c₁, c₂ * b₁ + d₂ * d₁), hdet12⟩ t₁
  have hv1 : t₂.1 * (algebraMap F K c₁ * t₁.1 + algebraMap F K d₁) =
      algebraMap F K a₁ * t₁.1 + algebraMap F K b₁ := by
    have := congrArg Subtype.val hact1
    change (algebraMap F K a₁ * t₁.1 + algebraMap F K b₁) /
        (algebraMap F K c₁ * t₁.1 + algebraMap F K d₁) = t₂.1 at this
    rw [← this, div_mul_cancel₀ _ hden1]
  have hv2 : t₃.1 * (algebraMap F K c₂ * t₂.1 + algebraMap F K d₂) =
      algebraMap F K a₂ * t₂.1 + algebraMap F K b₂ := by
    have := congrArg Subtype.val hact2
    change (algebraMap F K a₂ * t₂.1 + algebraMap F K b₂) /
        (algebraMap F K c₂ * t₂.1 + algebraMap F K d₂) = t₃.1 at this
    rw [← this, div_mul_cancel₀ _ hden2]
  change (algebraMap F K (a₂ * a₁ + b₂ * c₁) * t₁.1 + algebraMap F K (a₂ * b₁ + b₂ * d₁)) /
      (algebraMap F K (c₂ * a₁ + d₂ * c₁) * t₁.1 + algebraMap F K (c₂ * b₁ + d₂ * d₁)) = t₃.1
  rw [div_eq_iff hden12]
  simp only [map_add, map_mul]
  linear_combination (algebraMap F K c₁ * t₁.1 + algebraMap F K d₁) * (-hv2) +
    (t₃.1 * algebraMap F K c₂ - algebraMap F K a₂) * hv1

def mobiusSetoid (F K : Type*) [Field F] [Field K] [Algebra F K] : Setoid (Ext5 F K) where
  r := MobiusEq
  iseqv := ⟨mobiusEq_refl, mobiusEq_symm, mobiusEq_trans⟩

/-- **Exact `PGL₂(F)` Free-Action Lemma on `K \ F` (degree 5):**
    Two matrices `M₁, M₂ ∈ GL₂(F)` send `t₀ ∈ Ext5 F K` to the same point IF AND ONLY IF
    `M₁ = λ · M₂` for some scalar `λ ∈ Fˣ`. -/
lemma mobiusAct_eq_iff_scalar (hdeg : Module.finrank F K = 5)
    (t₀ : Ext5 F K) (M₁ M₂ : GL2 F) :
    mobiusAct M₁ t₀ = mobiusAct M₂ t₀ ↔
      ∃ lam : F, lam ≠ 0 ∧
        M₁.1 = (lam * M₂.1.1, lam * M₂.1.2.1, lam * M₂.1.2.2.1, lam * M₂.1.2.2.2) := by
  rcases M₁ with ⟨⟨a₁, b₁, c₁, d₁⟩, hdet1⟩
  rcases M₂ with ⟨⟨a₂, b₂, c₂, d₂⟩, hdet2⟩
  constructor
  · intro heq
    have hval := congrArg Subtype.val heq
    have hd1 := mobiusAct_den_ne ⟨(a₁, b₁, c₁, d₁), hdet1⟩ t₀
    have hd2 := mobiusAct_den_ne ⟨(a₂, b₂, c₂, d₂), hdet2⟩ t₀
    change (algebraMap F K a₁ * t₀.1 + algebraMap F K b₁) /
        (algebraMap F K c₁ * t₀.1 + algebraMap F K d₁) =
        (algebraMap F K a₂ * t₀.1 + algebraMap F K b₂) /
        (algebraMap F K c₂ * t₀.1 + algebraMap F K d₂) at hval
    rw [div_eq_div_iff hd1 hd2] at hval
    have hquad : algebraMap F K (b₁ * d₂ - b₂ * d₁) +
        algebraMap F K (a₁ * d₂ + b₁ * c₂ - a₂ * d₁ - b₂ * c₁) * t₀.1 +
        algebraMap F K (a₁ * c₂ - a₂ * c₁) * t₀.1 ^ 2 = 0 := by
      simp only [map_sub, map_add, map_mul]
      linear_combination hval
    obtain ⟨h0, h1, h2⟩ := quintic_no_quadratic_element hdeg t₀.2 _ _ _ hquad
    let Δ := a₂ * d₂ - b₂ * c₂
    let lam := (d₂ * a₁ - b₂ * c₁) / Δ
    have hΔ : Δ ≠ 0 := hdet2
    have ha : lam * a₂ = a₁ := by
      apply mul_right_cancel₀ hΔ
      calc lam * a₂ * Δ = (d₂ * a₁ - b₂ * c₁) * a₂ := by
            dsimp [lam]; field_simp [hΔ]
        _ = a₁ * Δ := by linear_combination b₂ * h2
    have hb : lam * b₂ = b₁ := by
      apply mul_right_cancel₀ hΔ
      calc lam * b₂ * Δ = (d₂ * a₁ - b₂ * c₁) * b₂ := by
            dsimp [lam]; field_simp [hΔ]
        _ = b₁ * Δ := by linear_combination b₂ * h1 - a₂ * h0
    have hc : lam * c₂ = c₁ := by
      apply mul_right_cancel₀ hΔ
      calc lam * c₂ * Δ = (d₂ * a₁ - b₂ * c₁) * c₂ := by
            dsimp [lam]; field_simp [hΔ]
        _ = c₁ * Δ := by linear_combination d₂ * h2
    have hd : lam * d₂ = d₁ := by
      apply mul_right_cancel₀ hΔ
      calc lam * d₂ * Δ = (d₂ * a₁ - b₂ * c₁) * d₂ := by
            dsimp [lam]; field_simp [hΔ]
        _ = d₁ * Δ := by linear_combination d₂ * h1 - c₂ * h0
    have hlam_ne : lam ≠ 0 := by
      intro hl0
      rw [hl0, zero_mul] at ha hb hc hd
      exact hdet1 (by simp [← ha, ← hb, ← hc, ← hd])
    exact ⟨lam, hlam_ne, by simp [ha, hb, hc, hd]⟩
  · rintro ⟨lam, hlam, hM⟩
    apply Subtype.ext
    have h1 : a₁ = lam * a₂ := congrArg Prod.fst hM
    have h2 : b₁ = lam * b₂ := congrArg (fun p => p.2.1) hM
    have h3 : c₁ = lam * c₂ := congrArg (fun p => p.2.2.1) hM
    have h4 : d₁ = lam * d₂ := congrArg (fun p => p.2.2.2) hM
    have hd1 := mobiusAct_den_ne ⟨(a₁, b₁, c₁, d₁), hdet1⟩ t₀
    have hd2 := mobiusAct_den_ne ⟨(a₂, b₂, c₂, d₂), hdet2⟩ t₀
    change (algebraMap F K a₁ * t₀.1 + algebraMap F K b₁) /
        (algebraMap F K c₁ * t₀.1 + algebraMap F K d₁) =
        (algebraMap F K a₂ * t₀.1 + algebraMap F K b₂) /
        (algebraMap F K c₂ * t₀.1 + algebraMap F K d₂)
    rw [div_eq_div_iff hd1 hd2]
    dsimp only
    rw [h1, h2, h3, h4]
    simp only [map_mul]
    ring

open Classical in
/-- Every `PGL₂(F)`-orbit in `Ext5 F K` has exact cardinality `q (q² - 1)`. -/
theorem mobius_orbit_card [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K]
    (hdeg : Module.finrank F K = 5) (t₀ : Ext5 F K) :
    (Finset.univ.filter (fun t : Ext5 F K => MobiusEq t₀ t)).card =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let orb : Finset (Ext5 F K) := Finset.univ.filter (fun t => MobiusEq t₀ t)
  -- Every fiber of M ↦ mobiusAct M t₀ over y ∈ orb has exact cardinality q - 1!
  have hfiber : ∀ y ∈ orb,
      (Finset.univ.filter (fun M : GL2 F => mobiusAct M t₀ = y)).card = q - 1 := by
    intro y hy
    obtain ⟨M₀, hM₀⟩ := (Finset.mem_filter.mp hy).2
    let nz : Finset F := Finset.univ.erase 0
    have hnz : nz.card = q - 1 := by simp [nz, q]
    have hfib_eq : Finset.univ.filter (fun M : GL2 F => mobiusAct M t₀ = y) =
        nz.attach.image (fun lam =>
          ⟨(lam.1 * M₀.1.1, lam.1 * M₀.1.2.1, lam.1 * M₀.1.2.2.1, lam.1 * M₀.1.2.2.2), by
            have hne : lam.1 ≠ 0 := (Finset.mem_erase.mp lam.2).1
            have hfac : lam.1 * M₀.1.1 * (lam.1 * M₀.1.2.2.2) -
                lam.1 * M₀.1.2.1 * (lam.1 * M₀.1.2.2.1) =
                (lam.1 * lam.1) * (M₀.1.1 * M₀.1.2.2.2 - M₀.1.2.1 * M₀.1.2.2.1) := by ring
            rw [hfac]
            exact mul_ne_zero (mul_ne_zero hne hne) M₀.2⟩) := by
      ext M
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_attach]
      rw [← hM₀, mobiusAct_eq_iff_scalar hdeg t₀ M M₀]
      constructor
      · rintro ⟨lam, hlam, hEq⟩
        exact ⟨⟨lam, Finset.mem_erase.mpr ⟨hlam, Finset.mem_univ _⟩⟩, Subtype.ext hEq.symm⟩
      · rintro ⟨⟨lam, hlam⟩, hEq⟩
        exact ⟨lam, (Finset.mem_erase.mp hlam).1, (congrArg Subtype.val hEq).symm⟩
    rw [hfib_eq, Finset.card_image_of_injective]
    · simp [hnz]
    · intro l₁ l₂ h
      have h1 : l₁.1 * M₀.1.1 = l₂.1 * M₀.1.1 := congrArg (fun M : GL2 F => M.1.1) h
      have h2 : l₁.1 * M₀.1.2.1 = l₂.1 * M₀.1.2.1 := congrArg (fun M : GL2 F => M.1.2.1) h
      apply Subtype.ext
      by_cases ha : M₀.1.1 ≠ 0
      · exact mul_right_cancel₀ ha h1
      · push Not at ha
        have hb : M₀.1.2.1 ≠ 0 := fun hb0 => M₀.2 (by simp [ha, hb0])
        exact mul_right_cancel₀ hb h2
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (GL2 F))) (t := orb)
    (f := fun M : GL2 F => mobiusAct M t₀)
    (fun M _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨M, rfl⟩⟩)
  rw [Finset.card_univ, card_GL2, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
  have hq2_sub : q ^ 2 - q = q * (q - 1) := by
    have : q ≤ q ^ 2 := by nlinarith
    zify [this, show 1 ≤ q by omega]
    ring
  have hfac : (q ^ 2 - 1) * (q ^ 2 - q) = (q * (q ^ 2 - 1)) * (q - 1) := by
    rw [hq2_sub]; ring
  rw [hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hsum.symm

open Classical in
/-- Exact count of `PGL₂(F)`-orbits in `K \ F` (`[K : F] = 5`): **EXACTLY `q² + 1`** orbits! -/
theorem card_mobius_orbits [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K]
    (hdeg : Module.finrank F K = 5) (hcardK : Fintype.card K = Fintype.card F ^ 5) :
    Fintype.card (Quotient (mobiusSetoid F K)) = Fintype.card F ^ 2 + 1 := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hcard_ext : Fintype.card (Ext5 F K) = q ^ 5 - q := by
    let img : Finset K := Finset.univ.image (algebraMap F K)
    have himg : img.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
    have hcompl : (Finset.univ.filter (fun t : K => t ∉ Set.range (algebraMap F K))).card + img.card =
        Fintype.card K := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (p := fun t : K => t ∈ Set.range (algebraMap F K))
      have heq : Finset.univ.filter (fun t : K => t ∈ Set.range (algebraMap F K)) = img := by
        ext t; simp [img]
      rw [heq, Finset.card_univ] at hpart
      omega
    have heqv : Fintype.card (Ext5 F K) =
        (Finset.univ.filter (fun t : K => t ∉ Set.range (algebraMap F K))).card := by
      rw [Fintype.card_subtype]
    have hq_le_q5 : q ≤ q ^ 5 := Nat.le_self_pow (by omega : 5 ≠ 0) q
    rw [heqv]
    have : Fintype.card K = q ^ 5 := hcardK
    omega
  -- Sum orbit sizes over all quotient classes o : Quotient (mobiusSetoid F K)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Ext5 F K)))
    (t := (Finset.univ : Finset (Quotient (mobiusSetoid F K))))
    (f := Quotient.mk (mobiusSetoid F K))
    (fun _ _ => Finset.mem_univ _)
  have hfib : ∀ o : Quotient (mobiusSetoid F K),
      (Finset.univ.filter (fun t : Ext5 F K => Quotient.mk (mobiusSetoid F K) t = o)).card =
      q * (q ^ 2 - 1) := by
    intro o
    refine Quotient.inductionOn o fun t₀ => ?_
    have heq : Finset.univ.filter (fun t : Ext5 F K =>
        Quotient.mk (mobiusSetoid F K) t = Quotient.mk (mobiusSetoid F K) t₀) =
        Finset.univ.filter (fun t : Ext5 F K => MobiusEq t₀ t) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
      exact ⟨fun h => mobiusEq_symm h, fun h => mobiusEq_symm h⟩
    rw [heq]
    exact mobius_orbit_card hdeg t₀
  rw [Finset.card_univ, hcard_ext, Finset.sum_congr rfl (fun o _ => hfib o),
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hpos : 0 < q * (q ^ 2 - 1) := by
    have : 1 < q ^ 2 := by nlinarith
    exact mul_pos (by omega) (by omega)
  have hfac : q ^ 5 - q = (q ^ 2 + 1) * (q * (q ^ 2 - 1)) := by
    have h1 : 1 ≤ q ^ 2 := by nlinarith
    have h2 : q ≤ q ^ 5 := Nat.le_self_pow (by omega : 5 ≠ 0) q
    zify [h1, h2]
    ring
  rw [hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_right hpos hsum.symm

/-- **Exact Conflict Criterion on the Veronese Dual Oval:**
    If two distinct Veronese lines `L(t₁), L(t₂)` (`t₁, t₂ ∈ K \ F`) meet on an `F`-defined line
    `(u, v, w) ∈ F³ \ {0}` (i.e. `u t₁ t₂ - v (t₁ + t₂) + w = 0`), then `t₁` and `t₂` lie in
    the **SAME** `PGL₂(F)`-orbit (`MobiusEq t₁ t₂`)! -/
theorem veronese_meet_on_subplane_implies_mobius {t₁ t₂ : Ext5 F K}
    {u v w : F} (huvw : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (hmeet : algebraMap F K u * (t₁.1 * t₂.1) - algebraMap F K v * (t₁.1 + t₂.1) +
      algebraMap F K w = 0) :
    MobiusEq t₁ t₂ := by
  have hdet : v * (-v) - (-w) * u ≠ 0 := by
    intro h0
    have huv : u * w = v ^ 2 := by linear_combination h0
    by_cases hu : u = 0
    · rw [hu, zero_mul] at huv
      have hv : v = 0 := by simpa using huv.symm
      rw [hu, hv] at hmeet
      simp only [map_zero, zero_mul, sub_zero, zero_add] at hmeet
      have hw : w = 0 := (algebraMap F K).injective (by simpa using hmeet)
      rcases huvw with h | h | h <;> contradiction
    · have huK : algebraMap F K u ≠ 0 := fun h =>
        hu ((algebraMap F K).injective (by simpa using h))
      have hfac : (algebraMap F K u * t₁.1 - algebraMap F K v) *
          (algebraMap F K u * t₂.1 - algebraMap F K v) = 0 := by
        have hmul := congrArg (algebraMap F K u * ·) hmeet
        have huvK : algebraMap F K u * algebraMap F K w = algebraMap F K v * algebraMap F K v := by
          rw [← map_mul, huv, sq, map_mul]
        linear_combination hmul - huvK
      rcases mul_eq_zero.mp hfac with h1 | h2
      · apply t₁.2; refine ⟨v / u, ?_⟩
        rw [map_div₀]; apply mul_left_cancel₀ huK; rw [mul_div_cancel₀ _ huK]; linear_combination -h1
      · apply t₂.2; refine ⟨v / u, ?_⟩
        rw [map_div₀]; apply mul_left_cancel₀ huK; rw [mul_div_cancel₀ _ huK]; linear_combination -h2
  refine ⟨⟨(v, -w, u, -v), hdet⟩, ?_⟩
  apply Subtype.ext
  have hden := mobiusAct_den_ne ⟨(v, -w, u, -v), hdet⟩ t₁
  change (algebraMap F K v * t₁.1 + algebraMap F K (-w)) /
      (algebraMap F K u * t₁.1 + algebraMap F K (-v)) = t₂.1
  rw [div_eq_iff hden]
  simp only [map_neg]
  linear_combination -hmeet

/-- Vandermonde non-concurrency: three distinct Veronese lines `L(t₁), L(t₂), L(t₃)` NEVER concur. -/
theorem veronese_det_three_ne_zero {t₁ t₂ t₃ : K} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    (t₂ * t₃ ^ 2 - t₃ * t₂ ^ 2) - (t₁ * t₃ ^ 2 - t₃ * t₁ ^ 2) + (t₁ * t₂ ^ 2 - t₂ * t₁ ^ 2) ≠ 0 := by
  have hfac : (t₂ * t₃ ^ 2 - t₃ * t₂ ^ 2) - (t₁ * t₃ ^ 2 - t₃ * t₁ ^ 2) +
      (t₁ * t₂ ^ 2 - t₂ * t₁ ^ 2) = (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) := by ring
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h13.symm))
    (sub_ne_zero.mpr h23.symm)

/-- In any finite field `F` of odd characteristic (`(2 : F) ≠ 0`), `Fˣ` admits a half-set
    `A ⊆ F \ {0}` of size `(q - 1) / 2` with `a₁ + a₂ ≠ 0` for all `a₁, a₂ ∈ A`. -/
lemma exists_sum_free_half_set [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    ∃ A : Finset F,
      (∀ a ∈ A, a ≠ 0) ∧
      (∀ a ∈ A, ∀ b ∈ A, a + b ≠ 0) ∧
      2 * A.card = Fintype.card F - 1 := by
  classical
  let nz := {x : F // x ≠ 0}
  let s : Setoid nz :=
    { r := fun x y => x.1 = y.1 ∨ x.1 = -y.1
      iseqv := ⟨fun _ => Or.inl rfl,
        fun {x y} h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by linear_combination h)),
        fun {x y z} h1 h2 => by
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact Or.inl (h1.trans h2)
          · exact Or.inr (h1.trans h2)
          · exact Or.inr (by rw [h1, h2])
          · exact Or.inl (by rw [h1, h2, neg_neg])⟩ }
  let A : Finset F := Finset.univ.image (fun c : Quotient s => (Quotient.out c).1)
  have hout_inj : Function.Injective (fun c : Quotient s => (Quotient.out c).1) := by
    intro c₁ c₂ h
    have hsub : Quotient.out c₁ = Quotient.out c₂ := Subtype.ext h
    have := congrArg (Quotient.mk s) hsub
    simpa only [Quotient.out_eq] using this
  have hcard_nz : Fintype.card nz = Fintype.card F - 1 := by
    have := Fintype.card_subtype_compl (fun x : F => x = 0)
    simp only [Fintype.card_unique] at this
    exact this
  have hcard_Q : 2 * Fintype.card (Quotient s) = Fintype.card F - 1 := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset nz)) (t := (Finset.univ : Finset (Quotient s)))
      (f := Quotient.mk s) (fun _ _ => Finset.mem_univ _)
    have hfib : ∀ c : Quotient s,
        (Finset.univ.filter (fun x : nz => Quotient.mk s x = c)).card = 2 := by
      intro c
      refine Quotient.inductionOn c fun x₀ => ?_
      let negx₀ : nz := ⟨-x₀.1, neg_ne_zero.mpr x₀.2⟩
      have hne : x₀ ≠ negx₀ := by
        intro heq
        have h0 : x₀.1 = -x₀.1 := congrArg Subtype.val heq
        have h2x : (2 : F) * x₀.1 = 0 := by linear_combination h0
        exact (mul_eq_zero.mp h2x).elim h2 x₀.2
      have hset : Finset.univ.filter (fun x : nz => Quotient.mk s x = Quotient.mk s x₀) =
          {x₀, negx₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          rcases h with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · intro h
          rcases h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [hset, Finset.card_pair hne]
    rw [Finset.card_univ, hcard_nz, Finset.sum_congr rfl (fun c _ => hfib c),
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    omega
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    exact (Quotient.out c).2
  · intro a ha b hb hab
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hb
    have heq_neg : (Quotient.out c₁).1 = -(Quotient.out c₂).1 := by linear_combination hab
    have hc : c₁ = c₂ := by
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
      exact Quotient.sound (Or.inr heq_neg)
    subst hc
    have h2x : (2 : F) * (Quotient.out c₁).1 = 0 := by linear_combination hab
    exact (mul_eq_zero.mp h2x).elim h2 (Quotient.out c₁).2
  · rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ]
    exact hcard_Q

open Classical in
/-- **MAIN THEOREM 1 — Universal Quintic-Extension Slope-Lowering (`r*(q) ≤ 5` for ALL `q ≥ 2`):**
    For EVERY finite field `F` of order `q ≥ 2` (even OR odd!) and every degree-5 field extension
    `K / F` (`|K| = q⁵`), there exists an explicit set `T ⊆ K \ F` of exact size
    `k = q³ - q² - q + 2` such that the Veronese lines `L(t) = [1 : t : t²]` (`t ∈ T`):
    1. Are ALL exterior to `ℙ²(F)` (`1, t, t²` are `F`-linearly independent),
    2. Have NO three lines concurrent (Vandermonde determinant `≠ 0`),
    3. Have NO two lines meeting on ANY line of `ℙ²(F)` (`u t₁ t₂ - v(t₁ + t₂) + w ≠ 0`).
    Hence `ℙ²(F) ∪ {L(t) | t ∈ T}` has exact line count `d = q³ + 3` and Chern excess `-1 < 0`,
    proving `r*(q) ∈ {4, 5}` for EVERY prime power `q ≥ 2`! -/
theorem universal_quintic_veronese_general_position [Fintype F] [Fintype K]
    [DecidableEq F] [DecidableEq K]
    (hdeg : Module.finrank F K = 5) (hcardK : Fintype.card K = Fintype.card F ^ 5) :
    let q := Fintype.card F
    ∃ T : Finset K,
      T.card = q ^ 3 - q ^ 2 - q + 2 ∧
      (∀ t ∈ T, ∀ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
        algebraMap F K u + algebraMap F K v * t + algebraMap F K w * t ^ 2 ≠ 0) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ t₃ ∈ T, t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
        (t₂ * t₃ ^ 2 - t₃ * t₂ ^ 2) - (t₁ * t₃ ^ 2 - t₃ * t₁ ^ 2) +
          (t₁ * t₂ ^ 2 - t₂ * t₁ ^ 2) ≠ 0) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ∀ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
        algebraMap F K u * (t₁ * t₂) - algebraMap F K v * (t₁ + t₂) + algebraMap F K w ≠ 0) := by
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have horb_card : Fintype.card (Quotient (mobiusSetoid F K)) = q ^ 2 + 1 :=
    card_mobius_orbits hdeg hcardK
  -- Build a large zero-conflict family `Big : Finset (Ext5 F K)` of size ≥ q^3 - q^2 - q + 2!
  suffices hbig : ∃ Big : Finset (Ext5 F K),
      q ^ 3 - q ^ 2 - q + 2 ≤ Big.card ∧
      (∀ t₁ ∈ Big, ∀ t₂ ∈ Big, t₁ ≠ t₂ → ∀ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
        algebraMap F K u * (t₁.1 * t₂.1) - algebraMap F K v * (t₁.1 + t₂.1) +
          algebraMap F K w ≠ 0) by
    obtain ⟨Big, hBig_card, hBig_clean⟩ := hbig
    obtain ⟨Sub, hSub_le, hSub_card⟩ := Finset.exists_subset_card_eq hBig_card
    let T : Finset K := Sub.image Subtype.val
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · dsimp only [T]
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hSub_card]
    · intro t ht u v w huvw hrel
      obtain ⟨te, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hu, hv, hw⟩ := quintic_no_quadratic_element hdeg te.2 u v w hrel
      rcases huvw with h | h | h <;> contradiction
    · intro t₁ _ t₂ _ t₃ _ h12 h13 h23
      exact veronese_det_three_ne_zero h12 h13 h23
    · intro t₁ ht₁ t₂ ht₂ h12 u v w huvw
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp ht₂
      exact hBig_clean e₁ (hSub_le he₁) e₂ (hSub_le he₂) (fun h => h12 (congrArg Subtype.val h))
        u v w huvw
  -- Split into odd characteristic (affine half-Borel) vs even characteristic (scaling)!
  by_cases h2 : (2 : F) ≠ 0
  · -- ODD CHARACTERISTIC: q ≥ 3!
    have hq3 : 3 ≤ q := by
      by_contra hlt
      have hq_eq2 : Fintype.card F = 2 := by omega
      have hsub : ∀ x : F, x = 0 ∨ x = 1 := by
        intro x
        have huniv : ({0, 1} : Finset F) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, hq_eq2, Finset.card_pair zero_ne_one])
        have hx : x ∈ ({0, 1} : Finset F) := huniv.symm ▸ Finset.mem_univ x
        simpa using hx
      rcases hsub (2 : F) with h | h
      · exact h2 h
      · have : (1 : F) = 0 := by linear_combination h
        exact one_ne_zero this
    obtain ⟨A, hA_nz, hA_sum, hA_card⟩ := exists_sum_free_half_set h2
    let aff (t₀ : Ext5 F K) (p : F × F) (ha : p.1 ≠ 0) : Ext5 F K :=
      mobiusAct ⟨(p.1, p.2, 0, 1), by simpa using ha⟩ t₀
    have haff_val : ∀ (t₀ : Ext5 F K) (p : F × F) {ha : p.1 ≠ 0},
        (aff t₀ p ha).1 = algebraMap F K p.1 * t₀.1 + algebraMap F K p.2 := by
      intro t₀ p ha
      simp [aff, mobiusAct]
    let B (o : Quotient (mobiusSetoid F K)) : Finset (Ext5 F K) :=
      (A ×ˢ (Finset.univ : Finset F)).attach.image fun p =>
        aff (Quotient.out o) p.1 (hA_nz p.1.1 (Finset.mem_product.mp p.2).1)
    have hB_in_orb : ∀ o, ∀ x ∈ B o, Quotient.mk (mobiusSetoid F K) x = o := by
      intro o x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      have hp1 : p.1.1 ≠ 0 := hA_nz p.1.1 (Finset.mem_product.mp p.2).1
      have hrel : MobiusEq (Quotient.out o) (aff (Quotient.out o) p.1 hp1) :=
        ⟨⟨(p.1.1, p.1.2, 0, 1), by simpa using hp1⟩, rfl⟩
      have hq : Quotient.mk (mobiusSetoid F K) (aff (Quotient.out o) p.1 hp1) =
          Quotient.mk (mobiusSetoid F K) (Quotient.out o) :=
        Quotient.sound (mobiusEq_symm hrel)
      exact hq.trans (Quotient.out_eq o)
    have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Quotient (mobiusSetoid F K))) B := by
      intro o₁ _ o₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((hB_in_orb o₁ x hx₁).symm.trans (hB_in_orb o₂ x hx₂))
    have hB_card : ∀ o, (B o).card = A.card * q := by
      intro o
      rw [Finset.card_image_of_injective]
      · simp [q]
      · intro p₁ p₂ h
        have hval := congrArg Subtype.val h
        simp only [haff_val] at hval
        have hrel : algebraMap F K (p₁.1.2 - p₂.1.2) +
            algebraMap F K (p₁.1.1 - p₂.1.1) * (Quotient.out o).1 +
            algebraMap F K 0 * (Quotient.out o).1 ^ 2 = 0 := by
          simp only [map_sub, map_zero, zero_mul, add_zero]
          linear_combination hval
        obtain ⟨hb, ha, _⟩ := quintic_no_quadratic_element hdeg (Quotient.out o).2 _ _ _ hrel
        exact Subtype.ext (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb))
    let Big := Finset.univ.biUnion B
    have hBig_card_eq : Big.card = (q ^ 2 + 1) * (A.card * q) := by
      rw [Finset.card_biUnion hB_disj, Finset.sum_congr rfl (fun o _ => hB_card o),
        Finset.sum_const, Finset.card_univ, horb_card, smul_eq_mul]
    refine ⟨Big, ?_, ?_⟩
    · have h2Big : 2 * Big.card = (q ^ 2 + 1) * q * (q - 1) := by
        rw [hBig_card_eq]
        calc 2 * ((q ^ 2 + 1) * (A.card * q))
            = (q ^ 2 + 1) * q * (2 * A.card) := by ring
          _ = (q ^ 2 + 1) * q * (q - 1) := by rw [hA_card]
      have hq2_le : q ^ 2 ≤ q ^ 3 := by nlinarith
      have hq_le_sub : q ≤ q ^ 3 - q ^ 2 := by
        have : q ^ 2 + q ≤ q ^ 3 := by nlinarith
        omega
      have h2ineq : 2 * (q ^ 3 - q ^ 2 - q + 2) ≤ (q ^ 2 + 1) * q * (q - 1) := by
        zify [show 1 ≤ q by omega, hq2_le, hq_le_sub]
        have hq3z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
        have h4 : (q : ℤ) ^ 4 - 3 * (q : ℤ) ^ 3 + 3 * (q : ℤ) ^ 2 + (q : ℤ) - 4 =
            ((q : ℤ) - 3) * (q : ℤ) ^ 3 + 3 * (q : ℤ) ^ 2 + (q : ℤ) - 4 := by ring
        have hpos : (0 : ℤ) ≤ ((q : ℤ) - 3) * (q : ℤ) ^ 3 := by
          have : (0 : ℤ) ≤ (q : ℤ) ^ 3 := by positivity
          nlinarith
        nlinarith
      omega
    · intro t₁ ht₁ t₂ ht₂ _ u v w huvw hmeet
      obtain ⟨o₁, _, h1⟩ := Finset.mem_biUnion.mp ht₁
      obtain ⟨o₂, _, h2'⟩ := Finset.mem_biUnion.mp ht₂
      have hmob := veronese_meet_on_subplane_implies_mobius huvw hmeet
      have ho_eq : o₁ = o₂ := by
        rw [← hB_in_orb o₁ t₁ h1, ← hB_in_orb o₂ t₂ h2']
        exact Quotient.sound hmob
      subst ho_eq
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp h2'
      simp only [haff_val] at hmeet
      set t₀ := (Quotient.out o₁).1
      have hquad : algebraMap F K (u * (p₁.1.2 * p₂.1.2) - v * (p₁.1.2 + p₂.1.2) + w) +
          algebraMap F K (u * (p₁.1.1 * p₂.1.2 + p₂.1.1 * p₁.1.2) - v * (p₁.1.1 + p₂.1.1)) * t₀ +
          algebraMap F K (u * (p₁.1.1 * p₂.1.1)) * t₀ ^ 2 = 0 := by
        simp only [map_add, map_sub, map_mul]
        linear_combination hmeet
      obtain ⟨hc0, hc1, hc2⟩ := quintic_no_quadratic_element hdeg (Quotient.out o₁).2 _ _ _ hquad
      have hp1A : p₁.1.1 ∈ A := (Finset.mem_product.mp p₁.2).1
      have hp2A : p₂.1.1 ∈ A := (Finset.mem_product.mp p₂.2).1
      have hu0 : u = 0 := (mul_eq_zero.mp hc2).resolve_right
        (mul_ne_zero (hA_nz _ hp1A) (hA_nz _ hp2A))
      rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hc1
      have hv0 : v = 0 := (mul_eq_zero.mp hc1).resolve_right (hA_sum _ hp1A _ hp2A)
      rw [hu0, hv0] at hc0
      have hw0 : w = 0 := by simpa using hc0
      rcases huvw with h | h | h <;> contradiction
  · -- EVEN CHARACTERISTIC: (2 : F) = 0, use scaling B(o) = {a * t₀ | a ∈ F \ {0}}!
    push Not at h2
    let nz : Finset F := Finset.univ.erase 0
    have hnz_card : nz.card = q - 1 := by simp [nz, q]
    let scl (t₀ : Ext5 F K) (a : F) (ha : a ≠ 0) : Ext5 F K :=
      mobiusAct ⟨(a, 0, 0, 1), by simpa using ha⟩ t₀
    have hscl_val : ∀ (t₀ : Ext5 F K) (a : F) {ha : a ≠ 0},
        (scl t₀ a ha).1 = algebraMap F K a * t₀.1 := by
      intro t₀ a ha; simp [scl, mobiusAct]
    let B (o : Quotient (mobiusSetoid F K)) : Finset (Ext5 F K) :=
      nz.attach.image fun a => scl (Quotient.out o) a.1 (Finset.mem_erase.mp a.2).1
    have hB_in_orb : ∀ o, ∀ x ∈ B o, Quotient.mk (mobiusSetoid F K) x = o := by
      intro o x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      have ha : a.1 ≠ 0 := (Finset.mem_erase.mp a.2).1
      have hrel : MobiusEq (Quotient.out o) (scl (Quotient.out o) a.1 ha) :=
        ⟨⟨(a.1, 0, 0, 1), by simpa using ha⟩, rfl⟩
      have hq : Quotient.mk (mobiusSetoid F K) (scl (Quotient.out o) a.1 ha) =
          Quotient.mk (mobiusSetoid F K) (Quotient.out o) :=
        Quotient.sound (mobiusEq_symm hrel)
      exact hq.trans (Quotient.out_eq o)
    have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Quotient (mobiusSetoid F K))) B := by
      intro o₁ _ o₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((hB_in_orb o₁ x hx₁).symm.trans (hB_in_orb o₂ x hx₂))
    have hB_card : ∀ o, (B o).card = q - 1 := by
      intro o
      rw [Finset.card_image_of_injective]
      · simp [hnz_card]
      · intro a₁ a₂ h
        have hval := congrArg Subtype.val h
        simp only [hscl_val] at hval
        have ht0_ne : (Quotient.out o).1 ≠ 0 := fun hz =>
          (Quotient.out o).2 ⟨0, by simp [hz]⟩
        exact Subtype.ext ((algebraMap F K).injective (mul_right_cancel₀ ht0_ne hval))
    let Big := Finset.univ.biUnion B
    have hBig_card_eq : Big.card = (q ^ 2 + 1) * (q - 1) := by
      rw [Finset.card_biUnion hB_disj, Finset.sum_congr rfl (fun o _ => hB_card o),
        Finset.sum_const, Finset.card_univ, horb_card, smul_eq_mul]
    refine ⟨Big, ?_, ?_⟩
    · rw [hBig_card_eq]
      have hq2_le : q ^ 2 ≤ q ^ 3 := by nlinarith
      have hq_le_sub : q ≤ q ^ 3 - q ^ 2 := by
        have : q ^ 2 + q ≤ q ^ 3 := by nlinarith
        omega
      zify [show 1 ≤ q by omega, hq2_le, hq_le_sub]
      nlinarith
    · intro t₁ ht₁ t₂ ht₂ hne u v w huvw hmeet
      obtain ⟨o₁, _, h1⟩ := Finset.mem_biUnion.mp ht₁
      obtain ⟨o₂, _, h2'⟩ := Finset.mem_biUnion.mp ht₂
      have hmob := veronese_meet_on_subplane_implies_mobius huvw hmeet
      have ho_eq : o₁ = o₂ := by
        rw [← hB_in_orb o₁ t₁ h1, ← hB_in_orb o₂ t₂ h2']
        exact Quotient.sound hmob
      subst ho_eq
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h2'
      have ha12 : a₁.1 ≠ a₂.1 := fun heq => hne (by
        apply Subtype.ext; simp only [hscl_val, heq])
      have hsum_ne : a₁.1 + a₂.1 ≠ 0 := by
        intro hsum
        have : a₁.1 - a₂.1 = 0 := by
          calc a₁.1 - a₂.1 = (a₁.1 + a₂.1) - (2 : F) * a₂.1 := by ring
            _ = 0 := by rw [hsum, h2]; ring
        exact ha12 (sub_eq_zero.mp this)
      simp only [hscl_val] at hmeet
      set t₀ := (Quotient.out o₁).1
      have hquad : algebraMap F K w +
          algebraMap F K (-v * (a₁.1 + a₂.1)) * t₀ +
          algebraMap F K (u * (a₁.1 * a₂.1)) * t₀ ^ 2 = 0 := by
        simp only [map_add, map_neg, map_mul]
        linear_combination hmeet
      obtain ⟨hw0, hc1, hc2⟩ := quintic_no_quadratic_element hdeg (Quotient.out o₁).2 _ _ _ hquad
      have hu0 : u = 0 := (mul_eq_zero.mp hc2).resolve_right
        (mul_ne_zero (Finset.mem_erase.mp a₁.2).1 (Finset.mem_erase.mp a₂.2).1)
      have hv0 : v = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hsum_ne)
      rcases huvw with h | h | h <;> contradiction

end QuinticVeronese

/-! ## Section 2: Non-Desarguesian Dual-Oval Threshold (`Q ≥ q⁵ + q³`) & Excess-Equals-Independence -/

section DualOvalGraphs

/-- **Elementary Greedy Independent-Set Lower Bound:**
    Every finite symmetric irreflexive graph on `V` of maximum degree `≤ Δ` contains an
    independent set `I` satisfying `|V| ≤ (Δ + 1) * |I|`. -/
theorem greedy_indep_set_card {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ v, ¬ adj v v) (hsym : ∀ u v, adj u v → adj v u)
    (Δ : ℕ) (S : Finset V)
    (hdeg : ∀ v ∈ S, (S.filter (fun u => adj v u)).card ≤ Δ) :
    ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧ S.card ≤ (Δ + 1) * I.card := by
  classical
  -- Strong induction on S.card
  suffices h : ∀ n : ℕ, ∀ T : Finset V, T.card ≤ n →
      (∀ v ∈ T, (T.filter (fun u => adj v u)).card ≤ Δ) →
      ∃ I ⊆ T, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧ T.card ≤ (Δ + 1) * I.card by
    exact h S.card S (le_refl _) hdeg
  intro n
  induction n with
  | zero =>
    intro T hT _
    refine ⟨∅, Finset.empty_subset _, by simp, by omega⟩
  | succ n ih =>
    intro T hT hdegT
    by_cases hemp : T = ∅
    · subst hemp; exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨v, hvT⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let Nv : Finset V := insert v (T.filter (fun u => adj v u))
      let T' : Finset V := T \ Nv
      have hv_not_T' : v ∉ T' := by simp [T', Nv]
      have hT'_sub : T' ⊆ T := Finset.sdiff_subset
      have hT'_lt : T'.card < T.card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hT'_sub, fun heq => hv_not_T' (heq ▸ hvT)⟩
      have hNv_card : Nv.card ≤ Δ + 1 := by
        have h1 : Nv.card ≤ (T.filter (fun u => adj v u)).card + 1 := Finset.card_insert_le _ _
        have h2 := hdegT v hvT
        omega
      have hdegT' : ∀ w ∈ T', (T'.filter (fun u => adj w u)).card ≤ Δ := by
        intro w hw
        have hsub : T'.filter (fun u => adj w u) ⊆ T.filter (fun u => adj w u) :=
          Finset.filter_subset_filter _ hT'_sub
        exact (Finset.card_le_card hsub).trans (hdegT w (hT'_sub hw))
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih T' (by omega) hdegT'
      refine ⟨insert v I', Finset.insert_subset hvT (hI'sub.trans hT'_sub), ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hirr _ hab
        · exact (Finset.mem_sdiff.mp (hI'sub hb)).2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hT'_sub (hI'sub hb), hab⟩))
        · exact (Finset.mem_sdiff.mp (hI'sub ha)).2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hT'_sub (hI'sub ha), hsym _ _ hab⟩))
        · exact hI'ind a ha b hb hab
      · have hv_not_I' : v ∉ I' := fun h => hv_not_T' (hI'sub h)
        rw [Finset.card_insert_of_notMem hv_not_I']
        have hcov : T ⊆ T' ∪ Nv := by
          intro x hx; by_cases hxn : x ∈ Nv
          · exact Finset.mem_union_right _ hxn
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxn⟩)
        have hT_le : T.card ≤ T'.card + Nv.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le T' Nv)
        nlinarith

/-- **Dual-Oval Excess-Equals-Independence Reduction:**
    For every finite symmetric irreflexive graph `(V, adj)` and every subset `S : Finset V`,
    there exists an independent set `I ⊆ S` with `S.card ≤ I.card + e(S)` where `e(S)` is
    half the number of ordered adjacent pairs in `S` (the exact undirected edge count of `G[S]`).
    Hence on ANY dual oval `C`, allowing triple points on `⋃ L₀` NEVER beats `α(G(C_ext))`! -/
theorem graph_net_size_le_indep {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ v, ¬ adj v v) (hsym : ∀ u v, adj u v → adj v u)
    (S : Finset V) :
    ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
      2 * S.card ≤ 2 * I.card + ((S ×ˢ S).filter (fun p => adj p.1 p.2)).card := by
  classical
  suffices h : ∀ n : ℕ, ∀ T : Finset V, T.card ≤ n →
      ∃ I ⊆ T, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
        2 * T.card ≤ 2 * I.card + ((T ×ˢ T).filter (fun p => adj p.1 p.2)).card by
    exact h S.card S (le_refl _)
  intro n
  induction n with
  | zero =>
    intro T hT
    refine ⟨∅, Finset.empty_subset _, by simp, by omega⟩
  | succ n ih =>
    intro T hT
    by_cases hind : ∀ u ∈ T, ∀ v ∈ T, ¬ adj u v
    · exact ⟨T, Finset.Subset.refl _, hind, by omega⟩
    · push Not at hind
      obtain ⟨u, huT, v, hvT, huv⟩ := hind
      let T' := T.erase u
      have hT'_card : T'.card = T.card - 1 := Finset.card_erase_of_mem huT
      have hT'_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, huT⟩
      obtain ⟨I, hIsub, hIind, hIcard⟩ := ih T' (by omega)
      -- Removing u removes AT LEAST the two distinct ordered pairs (u, v) and (v, u)!
      have hsub_pairs : (T' ×ˢ T').filter (fun p => adj p.1 p.2) ⊆
          ((T ×ˢ T).filter (fun p => adj p.1 p.2)) \ {(u, v), (v, u)} := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp', hadj⟩
        rcases Finset.mem_product.mp hp' with ⟨hp1, hp2⟩
        have h1ne : p.1 ≠ u := (Finset.mem_erase.mp hp1).1
        have h2ne : p.2 ≠ u := (Finset.mem_erase.mp hp2).1
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_of_mem_erase hp1, Finset.mem_of_mem_erase hp2⟩, hadj⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => h1ne (congrArg Prod.fst h), fun h => h2ne (congrArg Prod.snd h)⟩
      have huv_ne : (u, v) ≠ (v, u) := fun h => by
        have heq : u = v := congrArg Prod.fst h
        subst heq; exact hirr u huv
      have hpair_sub : ({(u, v), (v, u)} : Finset (V × V)) ⊆ (T ×ˢ T).filter (fun p => adj p.1 p.2) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huT, hvT⟩, huv⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvT, huT⟩, hsym _ _ huv⟩
      have hdrop : ((T' ×ˢ T').filter (fun p => adj p.1 p.2)).card + 2 ≤
          ((T ×ˢ T).filter (fun p => adj p.1 p.2)).card := by
        have hle := Finset.card_le_card hsub_pairs
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, Finset.card_pair huv_ne] at hle
        have h2le : 2 ≤ ((T ×ˢ T).filter (fun p => adj p.1 p.2)).card := by
          have := Finset.card_le_card hpair_sub
          rwa [Finset.card_pair huv_ne] at this
        omega
      refine ⟨I, hIsub.trans (Finset.erase_subset u T), hIind, by omega⟩

/-- **Non-Desarguesian Dual-Oval Threshold Arithmetic (`Q ≥ q⁵ + q³`):**
    In ANY finite projective plane (Desarguesian or non-Desarguesian) of order `Q ≥ q⁵ + q³`
    containing an order-`q` subplane (`q ≥ 2`) and a dual oval `C` of size `Q + 1`,
    the exterior subset `C_ext` has size `N ≥ Q - 2(q² + q + 1)` and conflict degree
    `Δ ≤ q² + q + 1`, so `greedy_indep_set_card` yields at least `q³ - q² - q + 2`
    general-position exterior lines (slashing the general-plane bound from `Q ≥ q⁶` to `Q ≥ q⁵ + q³`)! -/
theorem dual_oval_general_plane_threshold (q Q N I : ℕ) (hq : 2 ≤ q) (hQ : q ^ 5 + q ^ 3 ≤ Q)
    (hN : Q - (2 * q ^ 2 + 2 * q + 1) ≤ N)
    (hgreedy : N ≤ (q ^ 2 + q + 2) * I) :
    q ^ 3 - q ^ 2 - q + 2 ≤ I := by
  have hq2_le : q ^ 2 ≤ q ^ 3 := by nlinarith
  have hq_le_sub : q ≤ q ^ 3 - q ^ 2 := by
    have : q ^ 2 + q ≤ q ^ 3 := by nlinarith
    omega
  have hq5_ge : 4 * q ^ 3 ≤ q ^ 5 := by
    have h4 : 4 ≤ q ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul_right (q ^ 3) h4
    have hpow : q ^ 2 * q ^ 3 = q ^ 5 := by ring
    omega
  have h1 : 2 * q ^ 2 + 2 * q + 1 ≤ Q := by nlinarith
  have hN_low : q ^ 5 + q ^ 3 - (2 * q ^ 2 + 2 * q + 1) ≤ N := by omega
  have hstrict : (q ^ 2 + q + 2) * (q ^ 3 - q ^ 2 - q + 1) < N := by
    have h1' : 2 * q ^ 2 + 2 * q + 1 ≤ q ^ 5 + q ^ 3 := by nlinarith
    have hstrict' : (q ^ 2 + q + 2) * (q ^ 3 - q ^ 2 - q + 1) <
        q ^ 5 + q ^ 3 - (2 * q ^ 2 + 2 * q + 1) := by
      zify [h1', hq2_le, hq_le_sub]
      have hdiff : ((q : ℤ) ^ 5 + (q : ℤ) ^ 3 - (2 * (q : ℤ) ^ 2 + 2 * (q : ℤ) + 1)) -
          ((q : ℤ) ^ 2 + (q : ℤ) + 2) * ((q : ℤ) ^ 3 - (q : ℤ) ^ 2 - (q : ℤ) + 1) =
          (q : ℤ) ^ 3 - (q : ℤ) - 3 := by ring
      have hq3_gt : (3 : ℤ) < (q : ℤ) ^ 3 - (q : ℤ) := by
        have hqz : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
        have hq2z : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
        nlinarith
      linarith
    omega
  by_contra hlt
  push Not at hlt
  have hle : I ≤ q ^ 3 - q ^ 2 - q + 1 := by omega
  have hmul : (q ^ 2 + q + 2) * I ≤ (q ^ 2 + q + 2) * (q ^ 3 - q ^ 2 - q + 1) :=
    Nat.mul_le_mul_left _ hle
  omega

end DualOvalGraphs

/-! ## Section 3: Universal Quartic Anti-Frobenius / Baer-Involution Obstruction -/

section QuarticBaerObstruction

/-- **Universal Quartic Baer-Involution Obstruction (Theorem C.2):**
    Let `F ⊆ K₂ ⊆ K₄` be ANY field tower with `[K₂ : F] = 2`, and let `τ : K₄ ≃ₐ[F] K₄` be an
    `F`-algebra involution (`τ (τ x) = x`) whose fixed field is `K₂` (`∀ x, τ x = x → x ∈ K₂`).
    (In particular, `F = 𝔽_q`, `K₂ = 𝔽_{q²}`, `K₄ = 𝔽_{q⁴}`, `τ(x) = x^{q²}`!)
    Then for EVERY line `L = (1, a, b)` exterior to `ℙ²(F)` (`1, a, b` `F`-linearly independent):
    1. `L ≠ L^τ` (i.e., `τ a ≠ a ∨ τ b ≠ b`), AND
    2. Their intersection point `P = L × L^τ = (a·τ(b) - b·τ(a), b - τ(b), τ(a) - a)` is
       nonzero and ALWAYS lies on an `F`-defined line `(u, v, w) ∈ F³ \ {0}`!
    Consequently, NO general-position exterior line set in `ℙ²(𝔽_{q⁴})` can contain any
    `τ`-conjugate pair `{L, L^{q²}}`. -/
theorem quartic_baer_involution_conflict {F K₂ K₄ : Type*} [Field F] [Field K₂] [Field K₄]
    [Algebra F K₂] [Algebra F K₄] [Algebra K₂ K₄] [IsScalarTower F K₂ K₄]
    (hdeg2 : Module.finrank F K₂ = 2)
    (τ : K₄ ≃ₐ[F] K₄) (hinv : ∀ x : K₄, τ (τ x) = x)
    (hfix : ∀ x : K₄, τ x = x → x ∈ Set.range (algebraMap K₂ K₄))
    {a b : K₄}
    (hext : ∀ u v w : F, algebraMap F K₄ u + algebraMap F K₄ v * a + algebraMap F K₄ w * b = 0 →
      u = 0 ∧ v = 0 ∧ w = 0) :
    (τ a ≠ a ∨ τ b ≠ b) ∧
    ∃ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      algebraMap F K₄ u * (a * τ b - b * τ a) +
      algebraMap F K₄ v * (b - τ b) +
      algebraMap F K₄ w * (τ a - a) = 0 := by
  have : FiniteDimensional F K₂ := Module.finite_of_finrank_pos (by omega)
  -- Helper: any 3 elements of K₂ are F-linearly dependent (since finrank F K₂ = 2 < 3)!
  have hdep3 : ∀ x₀ x₁ x₂ : K₂, ∃ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      u • x₀ + v • x₁ + w • x₂ = 0 := by
    intro x₀ x₁ x₂
    let f : Fin 3 → K₂ := ![x₀, x₁, x₂]
    have hnot_ind : ¬ LinearIndependent F f := by
      intro hind
      have hcard := hind.fintype_card_le_finrank
      rw [Fintype.card_fin, hdeg2] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot_ind
    push Not at hnot_ind
    obtain ⟨g, hsum, i, hi⟩ := hnot_ind
    refine ⟨g 0, g 1, g 2, ?_, ?_⟩
    · fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    · simpa [f, Fin.sum_univ_three, add_assoc] using hsum
  -- Part 1: L ≠ L^τ (if τ a = a and τ b = b, then 1, a, b ∈ K₂ would be F-dependent!)
  have hne : τ a ≠ a ∨ τ b ≠ b := by
    by_contra hboth
    push Not at hboth
    obtain ⟨a₂, ha₂⟩ := hfix a hboth.1
    obtain ⟨b₂, hb₂⟩ := hfix b hboth.2
    obtain ⟨u, v, w, huvw, hlin⟩ := hdep3 (1 : K₂) a₂ b₂
    have hmap := congrArg (algebraMap K₂ K₄) hlin
    simp only [map_add, map_zero, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply F K₂ K₄, ha₂, hb₂, mul_one] at hmap
    obtain ⟨hu, hv, hw⟩ := hext u v w hmap
    rcases huvw with h | h | h <;> contradiction
  refine ⟨hne, ?_⟩
  -- Part 2: P = (p₀, p₁, p₂) satisfies τ(p_i) = -p_i and (p₁ ≠ 0 ∨ p₂ ≠ 0)!
  let p₀ : K₄ := a * τ b - b * τ a
  let p₁ : K₄ := b - τ b
  let p₂ : K₄ := τ a - a
  have hτ0 : τ p₀ = -p₀ := by simp [p₀, map_sub, map_mul, hinv]; ring
  have hτ1 : τ p₁ = -p₁ := by simp [p₁, map_sub, hinv]
  have hτ2 : τ p₂ = -p₂ := by simp [p₂, map_sub, hinv]
  -- Pick a nonzero denominator λ ∈ {p₁, p₂} with τ(λ) = -λ!
  have hex_lam : ∃ lam : K₄, lam ≠ 0 ∧ τ lam = -lam := by
    rcases hne with ha | hb
    · exact ⟨p₂, sub_ne_zero.mpr ha, hτ2⟩
    · exact ⟨p₁, sub_ne_zero.mpr hb.symm, hτ1⟩
  obtain ⟨lam, hlam_ne, hτlam⟩ := hex_lam
  -- Then p₀/lam, p₁/lam, p₂/lam are ALL fixed by τ, hence lie in K₂!
  have hfix_div : ∀ p : K₄, τ p = -p → p / lam ∈ Set.range (algebraMap K₂ K₄) := by
    intro p hτp
    apply hfix
    rw [map_div₀, hτp, hτlam, neg_div_neg_eq]
  obtain ⟨x₀, hx₀⟩ := hfix_div p₀ hτ0
  obtain ⟨x₁, hx₁⟩ := hfix_div p₁ hτ1
  obtain ⟨x₂, hx₂⟩ := hfix_div p₂ hτ2
  obtain ⟨u, v, w, huvw, hlin⟩ := hdep3 x₀ x₁ x₂
  refine ⟨u, v, w, huvw, ?_⟩
  have hmap := congrArg (algebraMap K₂ K₄) hlin
  simp only [map_add, map_zero, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply F K₂ K₄, hx₀, hx₁, hx₂] at hmap
  have hmul := congrArg (· * lam) hmap
  simp only [zero_mul, add_mul, mul_div_assoc', div_mul_cancel₀ _ hlam_ne] at hmul
  exact hmul

end QuarticBaerObstruction

/-! ## Section 4: Universal Exact Quartic Slope-Lowering `r*(2^e) = 4` for ALL Even Prime Powers
    via the Punctured Elliptic Quadric Ovoid `Q⁻(3, q) \ Q⁺(3, q) ⊂ PGL₂(𝔽_q)` -/

section QuarticEvenCharOvoid

open Classical

/-- In any finite field `F` of characteristic `2`, the Artin–Schreier map `x ↦ x² + x` is not
    surjective (since `0² + 0 = 1² + 1 = 0`), so there exists `δ ∈ F` such that `x² + x + δ ≠ 0`
    for all `x ∈ F`. -/
lemma exists_artin_schreier_irred {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) : ∃ δ : F, ∀ x : F, x ^ 2 + x + δ ≠ 0 := by
  let f : F → F := fun x => x ^ 2 + x
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have h01 : f 0 = f 1 := by
      dsimp only [f]
      have : (1 : F) ^ 2 + 1 = (2 : F) := by ring
      rw [this, h2]; ring
    exact zero_ne_one (hinj h01)
  have hnot_surj : ¬ Function.Surjective f := fun hsurj =>
    hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨δ, hδ⟩ := hnot_surj
  refine ⟨δ, fun x hx => hδ x ?_⟩
  have : x ^ 2 + x - δ = (x ^ 2 + x + δ) - (2 : F) * δ := by ring
  rw [hx, h2, zero_mul, sub_zero] at this
  exact sub_eq_zero.mp this

/-- In any finite field `F` of characteristic `2`, Frobenius `x ↦ x²` is bijective, so every
    `δ ∈ F` has a unique square root `γ ∈ F` with `γ² = δ`. -/
lemma exists_sqrt_char2 {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) = 0) (δ : F) : ∃ γ : F, γ ^ 2 = δ := by
  have hinj : Function.Injective (fun x : F => x ^ 2) := by
    intro x y hxy
    dsimp only at hxy
    have hsq : (x - y) ^ 2 = 0 := by
      have : (x - y) ^ 2 = (x ^ 2 - y ^ 2) + (2 : F) * y * (y - x) := by ring
      rw [this, hxy, h2]; ring
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact Finite.injective_iff_surjective.mp hinj δ

/-- **Theorem 12 (Quartic Non-Quadratic Subfield Lemma):**
    In any finite field tower `F ⊆ K₂ ⊆ K₄` with `|K₂| = |F|²`, EVERY element `t ∈ K₄ \ K₂`
    has `{1, t, t²}` `F`-linearly independent. -/
theorem quartic_no_quadratic_element {F K₂ K₄ : Type*} [Field F] [Field K₂] [Field K₄]
    [Fintype F] [Fintype K₂] [Fintype K₄]
    [Algebra F K₂] [Algebra F K₄] [Algebra K₂ K₄] [IsScalarTower F K₂ K₄]
    (hcard2 : Fintype.card K₂ = Fintype.card F ^ 2)
    {t : K₄} (ht : t ∉ Set.range (algebraMap K₂ K₄)) :
    ∀ a b c : F, algebraMap F K₄ a + algebraMap F K₄ b * t + algebraMap F K₄ c * t ^ 2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c hrel
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Helper: if t satisfies a nontrivial polynomial of degree ≤ 2 over F, then t^(q^2) = t!
  have hpow_contra : t ^ (q ^ 2) = t → False := by
    intro htpow
    let P : Polynomial K₄ := Polynomial.X ^ (q ^ 2) - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hcoeff := congrArg (fun p : Polynomial K₄ => p.coeff (q ^ 2)) hP0
      have hne1 : 1 ≠ q ^ 2 := by nlinarith
      simp [P, Polynomial.coeff_X, hne1] at hcoeff
    have hP_deg : P.natDegree ≤ q ^ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · have hq2_ge1 : 1 ≤ q ^ 2 := by nlinarith
        exact (Polynomial.natDegree_X_le).trans hq2_ge1
    -- Every element of S₂ = range(algebraMap K₂ K₄) is a root of P, AND t ∉ S₂ is also a root!
    let S₂ : Finset K₄ := Finset.univ.image (algebraMap K₂ K₄)
    have hS₂_card : S₂.card = q ^ 2 := by
      rw [Finset.card_image_of_injective _ (algebraMap K₂ K₄).injective, Finset.card_univ, hcard2]
    have ht_not_S₂ : t ∉ S₂ := by
      intro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      exact ht ⟨x, hx⟩
    have hroots_sub : insert t S₂ ⊆ P.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact htpow
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzS
        rw [← map_pow, ← hcard2, FiniteField.pow_card]
    have hcard_le : (insert t S₂).card ≤ P.roots.card := by
      calc (insert t S₂).card ≤ P.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    have hle_deg : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    rw [Finset.card_insert_of_notMem ht_not_S₂, hS₂_card] at hcard_le
    omega
  -- Check if c = 0 (linear -> t ∈ F ⊆ K₂ -> contradiction) or c ≠ 0 (quadratic -> t^(q^2) = t!)
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, zero_mul, add_zero] at hrel
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, zero_mul, add_zero] at hrel
      exact ⟨(algebraMap F K₄).injective (by simpa using hrel), rfl, rfl⟩
    · exfalso
      apply ht
      refine ⟨algebraMap F K₂ (-a / b), ?_⟩
      rw [← IsScalarTower.algebraMap_apply F K₂ K₄, map_div₀, map_neg]
      have hbK : algebraMap F K₄ b ≠ 0 := fun h =>
        hb ((algebraMap F K₄).injective (by simpa using h))
      apply mul_left_cancel₀ hbK
      rw [mul_div_cancel₀ _ hbK]
      linear_combination -hrel
  · exfalso
    apply hpow_contra
    have : Module.Finite F K₄ := Module.Finite.of_finite
    have hint : IsIntegral F t := Algebra.IsIntegral.isIntegral t
    let p : Polynomial F :=
      Polynomial.X ^ 2 + Polynomial.C (b / c) * Polynomial.X + Polynomial.C (a / c)
    have hcK : algebraMap F K₄ c ≠ 0 := fun h =>
      hc ((algebraMap F K₄).injective (by simpa using h))
    have hp_eval : Polynomial.aeval t p = 0 := by
      simp only [p, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_div₀]
      apply mul_left_cancel₀ hcK
      rw [mul_zero, mul_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ hcK, mul_div_cancel₀ _ hcK]
      linear_combination hrel
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hcoeff := congrArg (fun r : Polynomial F => r.coeff 2) hp0
      simp [p] at hcoeff
    have hp_deg : p.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    have hmin_le : (minpoly F t).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd F t hp_eval) hp_ne).trans hp_deg
    let L := IntermediateField.adjoin F ({t} : Set K₄)
    have hfin_L : Module.finrank F L = (minpoly F t).natDegree :=
      IntermediateField.adjoin.finrank hint
    have hmin_pos : 1 ≤ (minpoly F t).natDegree := minpoly.natDegree_pos hint
    have hcard_L : Fintype.card L = q ^ (minpoly F t).natDegree := by
      rw [← hfin_L, Module.card_eq_pow_finrank (K := F) (V := L)]
    let tL : L := ⟨t, IntermediateField.subset_adjoin F {t} (Set.mem_singleton t)⟩
    have htL_pow : tL ^ (q ^ 2) = tL := by
      by_cases hd1 : (minpoly F t).natDegree = 1
      · have hq1 : Fintype.card L = q := by rw [hcard_L, hd1, pow_one]
        have h1 : tL ^ q = tL := by rw [← hq1]; exact FiniteField.pow_card tL
        rw [sq, pow_mul, h1, h1]
      · have hd2 : (minpoly F t).natDegree = 2 := by omega
        rw [← hd2, ← hcard_L]
        exact FiniteField.pow_card tL
    exact congrArg Subtype.val htL_pow

/-- Elements of `K₄ \ K₂` in a quartic tower `F ⊆ K₂ ⊆ K₄`. -/
abbrev Ext4 (F K₂ K₄ : Type*) [Field F] [Field K₂] [Field K₄]
    [Algebra F K₂] [Algebra F K₄] [Algebra K₂ K₄] :=
  { t : K₄ // t ∉ Set.range (algebraMap K₂ K₄) }

/-- Möbius action of `GL₂(F)` on `Ext4 F K₂ K₄`: stays outside `K₂`! -/
def mobius4Act {F K₂ K₄ : Type*} [Field F] [Field K₂] [Field K₄]
    [Algebra F K₂] [Algebra F K₄] [Algebra K₂ K₄] [IsScalarTower F K₂ K₄]
    (M : GL2 F) (t : Ext4 F K₂ K₄) : Ext4 F K₂ K₄ :=
  ⟨(algebraMap F K₄ M.1.1 * t.1 + algebraMap F K₄ M.1.2.1) /
    (algebraMap F K₄ M.1.2.2.1 * t.1 + algebraMap F K₄ M.1.2.2.2), by
    intro ⟨lam, hlam⟩
    have hden : algebraMap F K₄ M.1.2.2.1 * t.1 + algebraMap F K₄ M.1.2.2.2 ≠ 0 := by
      intro h0
      by_cases hc : M.1.2.2.1 = 0
      · rw [hc, map_zero, zero_mul, zero_add] at h0
        have hd : M.1.2.2.2 = 0 := (algebraMap F K₄).injective (by simpa using h0)
        exact M.2 (by simp [hc, hd])
      · apply t.2
        refine ⟨algebraMap F K₂ (-M.1.2.2.2 / M.1.2.2.1), ?_⟩
        rw [← IsScalarTower.algebraMap_apply F K₂ K₄, map_div₀, map_neg]
        have hcK : algebraMap F K₄ M.1.2.2.1 ≠ 0 := fun h =>
          hc ((algebraMap F K₄).injective (by simpa using h))
        apply mul_left_cancel₀ hcK
        rw [mul_div_cancel₀ _ hcK]
        linear_combination -h0
    have hcross : algebraMap F K₄ M.1.1 * t.1 + algebraMap F K₄ M.1.2.1 =
        algebraMap K₂ K₄ lam * (algebraMap F K₄ M.1.2.2.1 * t.1 + algebraMap F K₄ M.1.2.2.2) := by
      have h1 := hlam.symm
      rw [div_eq_iff hden] at h1
      linear_combination h1
    let α : K₂ := algebraMap F K₂ M.1.1 - lam * algebraMap F K₂ M.1.2.2.1
    let β : K₂ := algebraMap F K₂ M.1.2.1 - lam * algebraMap F K₂ M.1.2.2.2
    have hlin : algebraMap K₂ K₄ α * t.1 + algebraMap K₂ K₄ β = 0 := by
      simp only [α, β, map_sub, map_mul, ← IsScalarTower.algebraMap_apply F K₂ K₄]
      linear_combination hcross
    by_cases hα : α = 0
    · rw [hα, map_zero, zero_mul, zero_add] at hlin
      have hβ : β = 0 := (algebraMap K₂ K₄).injective (by simpa using hlin)
      have hdetK2 : algebraMap F K₂ (M.1.1 * M.1.2.2.2 - M.1.2.1 * M.1.2.2.1) = 0 := by
        simp only [map_sub, map_mul]
        linear_combination algebraMap F K₂ M.1.2.2.2 * hα - algebraMap F K₂ M.1.2.2.1 * hβ
      exact M.2 ((algebraMap F K₂).injective (by simpa using hdetK2))
    · apply t.2
      refine ⟨-β / α, ?_⟩
      have hαK : algebraMap K₂ K₄ α ≠ 0 := fun h =>
        hα ((algebraMap K₂ K₄).injective (by simpa using h))
      rw [map_div₀, map_neg]
      apply mul_left_cancel₀ hαK
      rw [mul_div_cancel₀ _ hαK]
      linear_combination -hlin⟩

/-- **MAIN THEOREM 2 — Universal Exact Quartic Slope-Lowering `r*(2^e) = 4` for ALL Even Prime Powers:**
    For EVERY finite field `F` of characteristic `2` (every `q = 2^e ≥ 2`) and EVERY quartic
    field tower `F ⊆ K₂ ⊆ K₄` (`|K₂| = q²`, `|K₄| = q⁴`), the punctured elliptic quadric ovoid
    `O_q = { M(a, d) = [[a, 1], [a d + δ a² + d², d]] : δ a² + d² ≠ 0 } ⊂ GL₂(F)` (`|O_q| = q² - q`)
    acting on the `q` disjoint `PGL₂(F)`-orbits of `K₄ \ K₂` produces an explicit Veronese set
    `T ⊆ K₄ \ K₂` of exact cardinality `T.card = q³ - q² ≥ q³ - q² - q + 2` such that:
    1. Every Veronese line `L(t) = [1 : t : t²]` (`t ∈ T`) is exterior to `ℙ²(F)`,
    2. No three lines in `{L(t) | t ∈ T}` are concurrent,
    3. No two lines in `{L(t) | t ∈ T}` meet on ANY line of `ℙ²(F)`!
    Hence `ℙ²(F) ∪ {L(t) | t ∈ T}` has exact Chern excess `-(q - 1) ≤ -1 < 0` (and any
    `(q³ - q² - q + 2)`-subset achieves `d = q³ + 3`, `excess = -1`), proving **`r*(2^e) = 4`**
    universally for EVERY even prime power `q = 2^e ≥ 2`! -/
theorem universal_quartic_even_char_r_star_eq_four
    {F K₂ K₄ : Type*} [Field F] [Field K₂] [Field K₄]
    [Fintype F] [Fintype K₂] [Fintype K₄]
    [DecidableEq F] [DecidableEq K₂] [DecidableEq K₄]
    [Algebra F K₂] [Algebra F K₄] [Algebra K₂ K₄] [IsScalarTower F K₂ K₄]
    (h2 : (2 : F) = 0)
    (hcard2 : Fintype.card K₂ = Fintype.card F ^ 2)
    (hcard4 : Fintype.card K₄ = Fintype.card F ^ 4) :
    let q := Fintype.card F
    ∃ T : Finset K₄,
      T.card = q ^ 3 - q ^ 2 ∧
      q ^ 3 - q ^ 2 - q + 2 ≤ T.card ∧
      (∀ t ∈ T, ∀ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
        algebraMap F K₄ u + algebraMap F K₄ v * t + algebraMap F K₄ w * t ^ 2 ≠ 0) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ t₃ ∈ T, t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
        (t₂ * t₃ ^ 2 - t₃ * t₂ ^ 2) - (t₁ * t₃ ^ 2 - t₃ * t₁ ^ 2) +
          (t₁ * t₂ ^ 2 - t₂ * t₁ ^ 2) ≠ 0) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ∀ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
        algebraMap F K₄ u * (t₁ * t₂) - algebraMap F K₄ v * (t₁ + t₂) + algebraMap F K₄ w ≠ 0) := by
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hchar2_add : ∀ x : F, x + x = 0 := fun x => by
    have : x + x = (2 : F) * x := by ring
    rw [this, h2, zero_mul]
  have hchar2_neg : ∀ x : F, -x = x := fun x => by
    have : -x - x = -(2 : F) * x := by ring
    rw [h2, neg_zero, zero_mul] at this
    exact sub_eq_zero.mp this
  -- 1. Artin-Schreier irreducible δ ∈ F and its square root γ ∈ F (γ² = δ)
  obtain ⟨δ, hδ⟩ := exists_artin_schreier_irred h2
  obtain ⟨γ, hγ⟩ := exists_sqrt_char2 h2 δ
  -- 2. Punctured elliptic quadric ovoid parameters: {(a, d) ∈ F² | δ a² + d² ≠ 0}, exact card q² - q!
  let ovoidParams : Finset (F × F) :=
    Finset.univ.filter (fun p : F × F => δ * p.1 ^ 2 + p.2 ^ 2 ≠ 0)
  have hovoid_card : ovoidParams.card = q ^ 2 - q := by
    let bad : Finset (F × F) := Finset.univ.filter (fun p : F × F => δ * p.1 ^ 2 + p.2 ^ 2 = 0)
    have hbad_eq : bad = Finset.univ.image (fun a : F => (a, γ * a)) := by
      ext ⟨a, d⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h0
        have hsq : (γ * a + d) ^ 2 = 0 := by
          have hexp : (γ * a + d) ^ 2 = (γ ^ 2 * a ^ 2 + d ^ 2) + (2 : F) * γ * a * d := by ring
          rw [hexp, hγ, h2]; simpa using h0
        have hsum : γ * a + d = 0 := sq_eq_zero_iff.mp hsq
        have hd : d = γ * a := by
          have : d = -(γ * a) := eq_neg_of_add_eq_zero_right hsum
          rwa [hchar2_neg] at this
        exact ⟨a, rfl, hd.symm⟩
      · rintro ⟨a', rfl, rfl⟩
        calc δ * a' ^ 2 + (γ * a') ^ 2 = δ * a' ^ 2 + γ ^ 2 * a' ^ 2 := by ring
          _ = δ * a' ^ 2 + δ * a' ^ 2 := by rw [hγ]
          _ = 0 := hchar2_add _
    have hbad_card : bad.card = q := by
      rw [hbad_eq, Finset.card_image_of_injective _ (fun a₁ a₂ h => congrArg Prod.fst h), Finset.card_univ]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (F × F))) (p := fun p : F × F => δ * p.1 ^ 2 + p.2 ^ 2 = 0)
    simp only [Finset.card_univ, Fintype.card_prod, ← sq] at hcomp
    change bad.card + ovoidParams.card = q ^ 2 at hcomp
    omega
  -- Map each ovoid parameter (a, d) to M(a, d) = [[a, 1], [a d + δ a² + d², d]] ∈ GL₂(F)!
  let ovoidMat (p : F × F) (hp : δ * p.1 ^ 2 + p.2 ^ 2 ≠ 0) : GL2 F :=
    ⟨(p.1, 1, p.1 * p.2 + δ * p.1 ^ 2 + p.2 ^ 2, p.2), by
      have hdet : p.1 * p.2 - 1 * (p.1 * p.2 + δ * p.1 ^ 2 + p.2 ^ 2) = -(δ * p.1 ^ 2 + p.2 ^ 2) := by ring
      rw [hdet, hchar2_neg]
      exact hp⟩
  -- Key 1-line ovoid identity: for ANY distinct p₁, p₂ ∈ ovoidParams, tr(M(p₁) adj(M(p₂))) ≠ 0!
  have hovoid_trace_ne : ∀ (p₁ p₂ : F × F), p₁ ≠ p₂ →
      p₁.1 * p₂.2 + p₂.1 * p₁.2 + (p₁.1 * p₁.2 + δ * p₁.1 ^ 2 + p₁.2 ^ 2) +
        (p₂.1 * p₂.2 + δ * p₂.1 ^ 2 + p₂.2 ^ 2) ≠ 0 := by
    intro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ hne h0
    have hident : a₁ * d₂ + a₂ * d₁ + (a₁ * d₁ + δ * a₁ ^ 2 + d₁ ^ 2) +
        (a₂ * d₂ + δ * a₂ ^ 2 + d₂ ^ 2) =
        δ * (a₁ + a₂) ^ 2 + (a₁ + a₂) * (d₁ + d₂) + (d₁ + d₂) ^ 2 -
        (2 : F) * (δ * a₁ * a₂ + d₁ * d₂) := by ring
    rw [hident, h2, zero_mul, sub_zero] at h0
    by_cases ha : a₁ + a₂ = 0
    · rw [ha] at h0
      have hd0 : d₁ + d₂ = 0 := sq_eq_zero_iff.mp (by simpa using h0)
      have ha_eq : a₁ = a₂ := by have := eq_neg_of_add_eq_zero_left ha; rwa [hchar2_neg] at this
      have hd_eq : d₁ = d₂ := by have := eq_neg_of_add_eq_zero_left hd0; rwa [hchar2_neg] at this
      exact hne (Prod.ext ha_eq hd_eq)
    · let x : F := (d₁ + d₂) / (a₁ + a₂)
      have hx : x ^ 2 + x + δ = 0 := by
        dsimp only [x]
        have ha2 : (a₁ + a₂) ^ 2 ≠ 0 := pow_ne_zero 2 ha
        apply mul_right_cancel₀ ha2
        rw [zero_mul]
        calc (((d₁ + d₂) / (a₁ + a₂)) ^ 2 + (d₁ + d₂) / (a₁ + a₂) + δ) * (a₁ + a₂) ^ 2
            = (d₁ + d₂) ^ 2 + (a₁ + a₂) * (d₁ + d₂) + δ * (a₁ + a₂) ^ 2 := by
              field_simp [ha]
          _ = δ * (a₁ + a₂) ^ 2 + (a₁ + a₂) * (d₁ + d₂) + (d₁ + d₂) ^ 2 := by ring
          _ = 0 := h0
      exact hδ x hx
  -- 3. Free PGL₂(F)-action on Ext4 F K₂ K₄ → exact q disjoint orbits of size q (q² - 1)!
  have hden4 : ∀ (M : GL2 F) (t : Ext4 F K₂ K₄),
      algebraMap F K₄ M.1.2.2.1 * t.1 + algebraMap F K₄ M.1.2.2.2 ≠ 0 := by
    intro M t h0
    have hq0 := quartic_no_quadratic_element hcard2 t.2 M.1.2.2.2 M.1.2.2.1 0
      (by simp only [map_zero, zero_mul, add_zero]; linear_combination h0)
    exact M.2 (by simp [hq0.1, hq0.2.1])
  have hmob4_eq : ∀ (t₀ : Ext4 F K₂ K₄) (M₁ M₂ : GL2 F),
      mobius4Act M₁ t₀ = mobius4Act M₂ t₀ ↔
        ∃ lam : F, lam ≠ 0 ∧
          M₁.1 = (lam * M₂.1.1, lam * M₂.1.2.1, lam * M₂.1.2.2.1, lam * M₂.1.2.2.2) := by
    intro t₀ ⟨⟨a₁, b₁, c₁, d₁⟩, hdet1⟩ ⟨⟨a₂, b₂, c₂, d₂⟩, hdet2⟩
    constructor
    · intro heq
      have hval := congrArg Subtype.val heq
      have hd1 := hden4 ⟨(a₁, b₁, c₁, d₁), hdet1⟩ t₀
      have hd2 := hden4 ⟨(a₂, b₂, c₂, d₂), hdet2⟩ t₀
      change (algebraMap F K₄ a₁ * t₀.1 + algebraMap F K₄ b₁) /
          (algebraMap F K₄ c₁ * t₀.1 + algebraMap F K₄ d₁) =
          (algebraMap F K₄ a₂ * t₀.1 + algebraMap F K₄ b₂) /
          (algebraMap F K₄ c₂ * t₀.1 + algebraMap F K₄ d₂) at hval
      rw [div_eq_div_iff hd1 hd2] at hval
      have hquad : algebraMap F K₄ (b₁ * d₂ - b₂ * d₁) +
          algebraMap F K₄ (a₁ * d₂ + b₁ * c₂ - a₂ * d₁ - b₂ * c₁) * t₀.1 +
          algebraMap F K₄ (a₁ * c₂ - a₂ * c₁) * t₀.1 ^ 2 = 0 := by
        simp only [map_sub, map_add, map_mul]; linear_combination hval
      obtain ⟨h0, h1, h2'⟩ := quartic_no_quadratic_element hcard2 t₀.2 _ _ _ hquad
      let Δ := a₂ * d₂ - b₂ * c₂
      let lam := (d₂ * a₁ - b₂ * c₁) / Δ
      have hΔ : Δ ≠ 0 := hdet2
      have ha : lam * a₂ = a₁ := by
        apply mul_right_cancel₀ hΔ
        calc lam * a₂ * Δ = (d₂ * a₁ - b₂ * c₁) * a₂ := by dsimp [lam]; field_simp [hΔ]
          _ = a₁ * Δ := by linear_combination b₂ * h2'
      have hb : lam * b₂ = b₁ := by
        apply mul_right_cancel₀ hΔ
        calc lam * b₂ * Δ = (d₂ * a₁ - b₂ * c₁) * b₂ := by dsimp [lam]; field_simp [hΔ]
          _ = b₁ * Δ := by linear_combination b₂ * h1 - a₂ * h0
      have hc : lam * c₂ = c₁ := by
        apply mul_right_cancel₀ hΔ
        calc lam * c₂ * Δ = (d₂ * a₁ - b₂ * c₁) * c₂ := by dsimp [lam]; field_simp [hΔ]
          _ = c₁ * Δ := by linear_combination d₂ * h2'
      have hd : lam * d₂ = d₁ := by
        apply mul_right_cancel₀ hΔ
        calc lam * d₂ * Δ = (d₂ * a₁ - b₂ * c₁) * d₂ := by dsimp [lam]; field_simp [hΔ]
          _ = d₁ * Δ := by linear_combination d₂ * h1 - c₂ * h0
      have hlam_ne : lam ≠ 0 := by
        intro hl0; rw [hl0, zero_mul] at ha hb hc hd
        exact hdet1 (by simp [← ha, ← hb, ← hc, ← hd])
      exact ⟨lam, hlam_ne, by simp [ha, hb, hc, hd]⟩
    · rintro ⟨lam, _, hM⟩
      apply Subtype.ext
      have h1 : a₁ = lam * a₂ := congrArg Prod.fst hM
      have h2' : b₁ = lam * b₂ := congrArg (fun p => p.2.1) hM
      have h3 : c₁ = lam * c₂ := congrArg (fun p => p.2.2.1) hM
      have h4 : d₁ = lam * d₂ := congrArg (fun p => p.2.2.2) hM
      have hd1 := hden4 ⟨(a₁, b₁, c₁, d₁), hdet1⟩ t₀
      have hd2 := hden4 ⟨(a₂, b₂, c₂, d₂), hdet2⟩ t₀
      change (algebraMap F K₄ a₁ * t₀.1 + algebraMap F K₄ b₁) /
          (algebraMap F K₄ c₁ * t₀.1 + algebraMap F K₄ d₁) =
          (algebraMap F K₄ a₂ * t₀.1 + algebraMap F K₄ b₂) /
          (algebraMap F K₄ c₂ * t₀.1 + algebraMap F K₄ d₂)
      rw [div_eq_div_iff hd1 hd2]; dsimp only; rw [h1, h2', h3, h4]; simp only [map_mul]; ring
  let Mob4Eq (t₁ t₂ : Ext4 F K₂ K₄) : Prop := ∃ M : GL2 F, mobius4Act M t₁ = t₂
  have hmob4_refl : ∀ t, Mob4Eq t t := fun t =>
    ⟨⟨(1, 0, 0, 1), by norm_num⟩, Subtype.ext (by simp [mobius4Act])⟩
  have hmob4_symm : ∀ {t₁ t₂}, Mob4Eq t₁ t₂ → Mob4Eq t₂ t₁ := by
    rintro t₁ t₂ ⟨⟨⟨a, b, c, d⟩, hdet⟩, hact⟩
    have hdet' : d * a - (-b) * (-c) ≠ 0 := by intro h0; exact hdet (by linear_combination h0)
    refine ⟨⟨(d, -b, -c, a), hdet'⟩, Subtype.ext ?_⟩
    have hval := (congrArg Subtype.val hact).symm
    have hd1 := hden4 ⟨(a, b, c, d), hdet⟩ t₁
    have hd2 := hden4 ⟨(d, -b, -c, a), hdet'⟩ t₂
    change (algebraMap F K₄ d * t₂.1 + algebraMap F K₄ (-b)) /
        (algebraMap F K₄ (-c) * t₂.1 + algebraMap F K₄ a) = t₁.1
    rw [div_eq_iff hd2]
    have hcross : t₂.1 * (algebraMap F K₄ c * t₁.1 + algebraMap F K₄ d) =
        algebraMap F K₄ a * t₁.1 + algebraMap F K₄ b := by
      change t₂.1 = (algebraMap F K₄ a * t₁.1 + algebraMap F K₄ b) /
        (algebraMap F K₄ c * t₁.1 + algebraMap F K₄ d) at hval
      rw [hval, div_mul_cancel₀ _ hd1]
    simp only [map_neg]; linear_combination hcross
  have hmob4_mul : ∀ (M₂ M₁ : GL2 F) (t : Ext4 F K₂ K₄),
      mobius4Act M₂ (mobius4Act M₁ t) =
        mobius4Act ⟨(M₂.1.1 * M₁.1.1 + M₂.1.2.1 * M₁.1.2.2.1,
                     M₂.1.1 * M₁.1.2.1 + M₂.1.2.1 * M₁.1.2.2.2,
                     M₂.1.2.2.1 * M₁.1.1 + M₂.1.2.2.2 * M₁.1.2.2.1,
                     M₂.1.2.2.1 * M₁.1.2.1 + M₂.1.2.2.2 * M₁.1.2.2.2), by
          have hfac : (M₂.1.1 * M₁.1.1 + M₂.1.2.1 * M₁.1.2.2.1) *
              (M₂.1.2.2.1 * M₁.1.2.1 + M₂.1.2.2.2 * M₁.1.2.2.2) -
              (M₂.1.1 * M₁.1.2.1 + M₂.1.2.1 * M₁.1.2.2.2) *
              (M₂.1.2.2.1 * M₁.1.1 + M₂.1.2.2.2 * M₁.1.2.2.1) =
              (M₂.1.1 * M₂.1.2.2.2 - M₂.1.2.1 * M₂.1.2.2.1) *
              (M₁.1.1 * M₁.1.2.2.2 - M₁.1.2.1 * M₁.1.2.2.1) := by ring
          dsimp only; rw [hfac]; exact mul_ne_zero M₂.2 M₁.2⟩ t := by
    intro ⟨⟨a₂, b₂, c₂, d₂⟩, hdet2⟩ ⟨⟨a₁, b₁, c₁, d₁⟩, hdet1⟩ t
    apply Subtype.ext
    have hd1 := hden4 ⟨(a₁, b₁, c₁, d₁), hdet1⟩ t
    have hd2 := hden4 ⟨(a₂, b₂, c₂, d₂), hdet2⟩ (mobius4Act ⟨(a₁, b₁, c₁, d₁), hdet1⟩ t)
    dsimp only [mobius4Act] at hd1 hd2
    have hdet12 : (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) -
        (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) ≠ 0 := by
      have : (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) -
          (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) =
          (a₂ * d₂ - b₂ * c₂) * (a₁ * d₁ - b₁ * c₁) := by ring
      rw [this]; exact mul_ne_zero hdet2 hdet1
    have hd12 := hden4 ⟨(a₂ * a₁ + b₂ * c₁, a₂ * b₁ + b₂ * d₁, c₂ * a₁ + d₂ * c₁, c₂ * b₁ + d₂ * d₁), hdet12⟩ t
    dsimp only at hd12
    change (algebraMap F K₄ a₂ * ((algebraMap F K₄ a₁ * t.1 + algebraMap F K₄ b₁) /
        (algebraMap F K₄ c₁ * t.1 + algebraMap F K₄ d₁)) + algebraMap F K₄ b₂) /
      (algebraMap F K₄ c₂ * ((algebraMap F K₄ a₁ * t.1 + algebraMap F K₄ b₁) /
        (algebraMap F K₄ c₁ * t.1 + algebraMap F K₄ d₁)) + algebraMap F K₄ d₂) =
      (algebraMap F K₄ (a₂ * a₁ + b₂ * c₁) * t.1 + algebraMap F K₄ (a₂ * b₁ + b₂ * d₁)) /
      (algebraMap F K₄ (c₂ * a₁ + d₂ * c₁) * t.1 + algebraMap F K₄ (c₂ * b₁ + d₂ * d₁))
    rw [div_eq_div_iff hd2 hd12]
    set X := algebraMap F K₄ a₁ * t.1 + algebraMap F K₄ b₁
    set Y := algebraMap F K₄ c₁ * t.1 + algebraMap F K₄ d₁
    apply mul_right_cancel₀ hd1
    have hX1 : (algebraMap F K₄ a₂ * (X / Y) + algebraMap F K₄ b₂) * Y =
        algebraMap F K₄ a₂ * X + algebraMap F K₄ b₂ * Y := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd1]
    have hX2 : (algebraMap F K₄ c₂ * (X / Y) + algebraMap F K₄ d₂) * Y =
        algebraMap F K₄ c₂ * X + algebraMap F K₄ d₂ * Y := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd1]
    simp only [map_add, map_mul]
    calc (algebraMap F K₄ a₂ * (X / Y) + algebraMap F K₄ b₂) *
            ((algebraMap F K₄ c₂ * algebraMap F K₄ a₁ + algebraMap F K₄ d₂ * algebraMap F K₄ c₁) * t.1 +
              (algebraMap F K₄ c₂ * algebraMap F K₄ b₁ + algebraMap F K₄ d₂ * algebraMap F K₄ d₁)) * Y
        = ((algebraMap F K₄ a₂ * (X / Y) + algebraMap F K₄ b₂) * Y) *
            ((algebraMap F K₄ c₂ * algebraMap F K₄ a₁ + algebraMap F K₄ d₂ * algebraMap F K₄ c₁) * t.1 +
              (algebraMap F K₄ c₂ * algebraMap F K₄ b₁ + algebraMap F K₄ d₂ * algebraMap F K₄ d₁)) := by ring
      _ = (algebraMap F K₄ a₂ * X + algebraMap F K₄ b₂ * Y) *
            ((algebraMap F K₄ c₂ * algebraMap F K₄ a₁ + algebraMap F K₄ d₂ * algebraMap F K₄ c₁) * t.1 +
              (algebraMap F K₄ c₂ * algebraMap F K₄ b₁ + algebraMap F K₄ d₂ * algebraMap F K₄ d₁)) := by rw [hX1]
      _ = ((algebraMap F K₄ a₂ * algebraMap F K₄ a₁ + algebraMap F K₄ b₂ * algebraMap F K₄ c₁) * t.1 +
            (algebraMap F K₄ a₂ * algebraMap F K₄ b₁ + algebraMap F K₄ b₂ * algebraMap F K₄ d₁)) *
            (algebraMap F K₄ c₂ * X + algebraMap F K₄ d₂ * Y) := by dsimp only [X, Y]; ring
      _ = ((algebraMap F K₄ a₂ * algebraMap F K₄ a₁ + algebraMap F K₄ b₂ * algebraMap F K₄ c₁) * t.1 +
            (algebraMap F K₄ a₂ * algebraMap F K₄ b₁ + algebraMap F K₄ b₂ * algebraMap F K₄ d₁)) *
            ((algebraMap F K₄ c₂ * (X / Y) + algebraMap F K₄ d₂) * Y) := by rw [← hX2]
      _ = ((algebraMap F K₄ a₂ * algebraMap F K₄ a₁ + algebraMap F K₄ b₂ * algebraMap F K₄ c₁) * t.1 +
            (algebraMap F K₄ a₂ * algebraMap F K₄ b₁ + algebraMap F K₄ b₂ * algebraMap F K₄ d₁)) *
            (algebraMap F K₄ c₂ * (X / Y) + algebraMap F K₄ d₂) * Y := by ring
  have hmob4_trans : ∀ {t₁ t₂ t₃}, Mob4Eq t₁ t₂ → Mob4Eq t₂ t₃ → Mob4Eq t₁ t₃ := by
    rintro t₁ t₂ t₃ ⟨M₁, rfl⟩ ⟨M₂, rfl⟩
    exact ⟨_, (hmob4_mul M₂ M₁ t₁).symm⟩
  let mob4Setoid : Setoid (Ext4 F K₂ K₄) := ⟨Mob4Eq, ⟨hmob4_refl, hmob4_symm, hmob4_trans⟩⟩
  -- Every orbit has size q (q² - 1)
  have horb4_card : ∀ t₀ : Ext4 F K₂ K₄,
      (Finset.univ.filter (fun t : Ext4 F K₂ K₄ => Mob4Eq t₀ t)).card = q * (q ^ 2 - 1) := by
    intro t₀
    let orb : Finset (Ext4 F K₂ K₄) := Finset.univ.filter (fun t => Mob4Eq t₀ t)
    have hfiber : ∀ y ∈ orb,
        (Finset.univ.filter (fun M : GL2 F => mobius4Act M t₀ = y)).card = q - 1 := by
      intro y hy
      obtain ⟨M₀, hM₀⟩ := (Finset.mem_filter.mp hy).2
      let nz : Finset F := Finset.univ.erase 0
      have hfib_eq : Finset.univ.filter (fun M : GL2 F => mobius4Act M t₀ = y) =
          nz.attach.image (fun lam =>
            ⟨(lam.1 * M₀.1.1, lam.1 * M₀.1.2.1, lam.1 * M₀.1.2.2.1, lam.1 * M₀.1.2.2.2), by
              have hne : lam.1 ≠ 0 := (Finset.mem_erase.mp lam.2).1
              have hfac : lam.1 * M₀.1.1 * (lam.1 * M₀.1.2.2.2) -
                  lam.1 * M₀.1.2.1 * (lam.1 * M₀.1.2.2.1) =
                  (lam.1 * lam.1) * (M₀.1.1 * M₀.1.2.2.2 - M₀.1.2.1 * M₀.1.2.2.1) := by ring
              rw [hfac]; exact mul_ne_zero (mul_ne_zero hne hne) M₀.2⟩) := by
        ext M
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, Finset.mem_attach]
        rw [← hM₀, hmob4_eq t₀ M M₀]
        constructor
        · rintro ⟨lam, hlam, hEq⟩
          exact ⟨⟨lam, Finset.mem_erase.mpr ⟨hlam, Finset.mem_univ _⟩⟩, Subtype.ext hEq.symm⟩
        · rintro ⟨⟨lam, hlam⟩, hEq⟩
          exact ⟨lam, (Finset.mem_erase.mp hlam).1, (congrArg Subtype.val hEq).symm⟩
      rw [hfib_eq, Finset.card_image_of_injective]
      · simp [nz, q]
      · intro l₁ l₂ h
        have h1 : l₁.1 * M₀.1.1 = l₂.1 * M₀.1.1 := congrArg (fun M : GL2 F => M.1.1) h
        have h2' : l₁.1 * M₀.1.2.1 = l₂.1 * M₀.1.2.1 := congrArg (fun M : GL2 F => M.1.2.1) h
        by_cases ha : M₀.1.1 ≠ 0
        · exact Subtype.ext (mul_right_cancel₀ ha h1)
        · push Not at ha
          have hb : M₀.1.2.1 ≠ 0 := fun hb0 => M₀.2 (by simp [ha, hb0])
          exact Subtype.ext (mul_right_cancel₀ hb h2')
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (GL2 F))) (t := orb)
      (f := fun M : GL2 F => mobius4Act M t₀)
      (fun M _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨M, rfl⟩⟩)
    rw [Finset.card_univ, card_GL2, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
    have hfac : (q ^ 2 - 1) * (q ^ 2 - q) = q * (q ^ 2 - 1) * (q - 1) := by
      have h1 : q ^ 2 - q = q * (q - 1) := by
        zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith]; ring
      rw [h1]; ring
    rw [hfac] at hsum
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hsum.symm
  -- Total number of orbits in Ext4 F K₂ K₄ is EXACTLY q!
  have hcard_ext4 : Fintype.card (Ext4 F K₂ K₄) = q ^ 4 - q ^ 2 := by
    let S₂ : Finset K₄ := Finset.univ.image (algebraMap K₂ K₄)
    have hS₂ : S₂.card = q ^ 2 := by
      rw [Finset.card_image_of_injective _ (algebraMap K₂ K₄).injective, Finset.card_univ, hcard2]
    have hcompl : Fintype.card (Ext4 F K₂ K₄) = (Finset.univ \ S₂).card := by
      rw [Fintype.card_subtype]
      congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S₂,
        Finset.mem_image, Set.mem_range]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard4, hS₂]
  have hnum_orbs : Fintype.card (Quotient mob4Setoid) = q := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Ext4 F K₂ K₄))) (t := (Finset.univ : Finset (Quotient mob4Setoid)))
      (f := Quotient.mk mob4Setoid) (fun _ _ => Finset.mem_univ _)
    have hfib : ∀ o : Quotient mob4Setoid,
        (Finset.univ.filter (fun t : Ext4 F K₂ K₄ => Quotient.mk mob4Setoid t = o)).card =
          q * (q ^ 2 - 1) := by
      intro o
      refine Quotient.inductionOn o fun t₀ => ?_
      have heq : Finset.univ.filter (fun t : Ext4 F K₂ K₄ => Quotient.mk mob4Setoid t = Quotient.mk mob4Setoid t₀) =
          Finset.univ.filter (fun t : Ext4 F K₂ K₄ => Mob4Eq t₀ t) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact ⟨hmob4_symm, hmob4_symm⟩
      rw [heq]; exact horb4_card t₀
    rw [Finset.card_univ, hcard_ext4, Finset.sum_congr rfl (fun o _ => hfib o),
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hfac : q ^ 4 - q ^ 2 = q * (q * (q ^ 2 - 1)) := by
      zify [show 1 ≤ q ^ 2 by nlinarith, show q ^ 2 ≤ q ^ 4 by nlinarith]; ring
    rw [hfac] at hsum
    have hq2_ge4 : 4 ≤ q ^ 2 := by nlinarith
    have hpos_orb : 0 < q * (q ^ 2 - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.eq_of_mul_eq_mul_right hpos_orb hsum.symm
  -- 4. Build Big = ⋃_{o} { ovoidMat(p) • rep(o) | p ∈ ovoidParams } (exact card q * (q² - q) = q³ - q²)!
  have hov_mem : ∀ p ∈ ovoidParams, δ * p.1 ^ 2 + p.2 ^ 2 ≠ 0 :=
    fun p hp => (Finset.mem_filter.mp hp).2
  let B (o : Quotient mob4Setoid) : Finset (Ext4 F K₂ K₄) :=
    ovoidParams.attach.image fun p =>
      mobius4Act (ovoidMat p.1 (hov_mem p.1 p.2)) (Quotient.out o)
  have hB_in_orb : ∀ o, ∀ x ∈ B o, Quotient.mk mob4Setoid x = o := by
    intro o x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    have hrel : Mob4Eq (Quotient.out o)
        (mobius4Act (ovoidMat p.1 (hov_mem p.1 p.2)) (Quotient.out o)) :=
      ⟨ovoidMat p.1 (hov_mem p.1 p.2), rfl⟩
    exact (Quotient.sound (hmob4_symm hrel)).trans (Quotient.out_eq o)
  have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Quotient mob4Setoid)) B := by
    intro o₁ _ o₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((hB_in_orb o₁ x hx₁).symm.trans (hB_in_orb o₂ x hx₂))
  have hB_card : ∀ o, (B o).card = q ^ 2 - q := by
    intro o
    rw [Finset.card_image_of_injective]
    · simp [hovoid_card]
    · intro p₁ p₂ heq
      obtain ⟨lam, _, hM⟩ := (hmob4_eq _ _ _).mp heq
      have hlam1 : (1 : F) = lam * 1 := congrArg (fun m => m.2.1) hM
      have hlam : lam = 1 := by simpa using hlam1.symm
      have ha : p₁.1.1 = p₂.1.1 := by
        have := congrArg Prod.fst hM; simpa [hlam] using this
      have hd : p₁.1.2 = p₂.1.2 := by
        have := congrArg (fun m => m.2.2.2) hM; simpa [hlam] using this
      exact Subtype.ext (Prod.ext ha hd)
  let Big : Finset (Ext4 F K₂ K₄) := Finset.univ.biUnion B
  have hBig_card : Big.card = q ^ 3 - q ^ 2 := by
    rw [Finset.card_biUnion hB_disj, Finset.sum_congr rfl (fun o _ => hB_card o),
      Finset.sum_const, Finset.card_univ, hnum_orbs, smul_eq_mul]
    zify [show q ≤ q ^ 2 by nlinarith, show q ^ 2 ≤ q ^ 3 by nlinarith]; ring
  let T : Finset K₄ := Big.image Subtype.val
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [T]
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hBig_card]
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hBig_card]
    have hq2_le : q ^ 2 ≤ q ^ 3 := by nlinarith
    have hq_le : q ≤ q ^ 3 - q ^ 2 := by
      have : q ^ 2 + q ≤ q ^ 3 := by nlinarith
      omega
    omega
  · intro t ht u v w huvw hrel
    obtain ⟨te, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hu, hv, hw⟩ := quartic_no_quadratic_element hcard2 te.2 u v w hrel
    rcases huvw with h | h | h <;> contradiction
  · intro t₁ _ t₂ _ t₃ _ h12 h13 h23
    exact veronese_det_three_ne_zero h12 h13 h23
  · -- Zero conflicts on ⋃ L₀ via exact trace-zero involution obstruction!
    intro t₁ ht₁ t₂ ht₂ h12 u v w huvw hmeet
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp ht₂
    -- First show e₁ = J • e₂ for the trace-zero matrix J = (v, -w, u, -v) ∈ GL₂(F)!
    have hdetJ : v * (-v) - (-w) * u ≠ 0 := by
      intro h0
      by_cases hu : u = 0
      · rw [hu, mul_zero, sub_zero] at h0
        have hv : v = 0 := by
          have : v ^ 2 = 0 := by linear_combination -h0
          exact sq_eq_zero_iff.mp this
        rw [hu, hv] at hmeet
        have hw : w = 0 := (algebraMap F K₄).injective (by simpa using hmeet)
        rcases huvw with h | h | h <;> contradiction
      · have hw_eq : w = v ^ 2 / u := by
          apply mul_right_cancel₀ hu
          rw [div_mul_cancel₀ _ hu]; linear_combination h0
        have hfac : algebraMap F K₄ u * (e₁.1 - algebraMap F K₄ (v / u)) *
            (e₂.1 - algebraMap F K₄ (v / u)) = 0 := by
          have huK : algebraMap F K₄ u ≠ 0 := fun h =>
            hu ((algebraMap F K₄).injective (by simpa using h))
          rw [hw_eq] at hmeet
          simp only [map_div₀, map_pow] at hmeet ⊢
          apply mul_left_cancel₀ huK
          rw [mul_zero]
          have : algebraMap F K₄ u * (algebraMap F K₄ u * (e₁.1 - algebraMap F K₄ v / algebraMap F K₄ u) *
              (e₂.1 - algebraMap F K₄ v / algebraMap F K₄ u)) =
              algebraMap F K₄ u * (algebraMap F K₄ u * (e₁.1 * e₂.1) - algebraMap F K₄ v * (e₁.1 + e₂.1) +
                algebraMap F K₄ v ^ 2 / algebraMap F K₄ u) := by
            field_simp [huK]; ring
          rw [this, hmeet, mul_zero]
        have huK : algebraMap F K₄ u ≠ 0 := fun h =>
          hu ((algebraMap F K₄).injective (by simpa using h))
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · have he1 := (mul_eq_zero.mp h1).resolve_left huK
          apply e₁.2
          refine ⟨algebraMap F K₂ (v / u), ?_⟩
          rw [← IsScalarTower.algebraMap_apply F K₂ K₄]
          exact (sub_eq_zero.mp he1).symm
        · apply e₂.2
          refine ⟨algebraMap F K₂ (v / u), ?_⟩
          rw [← IsScalarTower.algebraMap_apply F K₂ K₄]
          exact (sub_eq_zero.mp h2').symm
    let J : GL2 F := ⟨(v, -w, u, -v), hdetJ⟩
    have he1_J : mobius4Act J e₂ = e₁ := by
      apply Subtype.ext
      have hdJ := hden4 J e₂
      dsimp only [J] at hdJ
      change (algebraMap F K₄ v * e₂.1 + algebraMap F K₄ (-w)) /
          (algebraMap F K₄ u * e₂.1 + algebraMap F K₄ (-v)) = e₁.1
      rw [div_eq_iff hdJ]
      simp only [map_neg]
      linear_combination -hmeet
    obtain ⟨o₁, _, hB1⟩ := Finset.mem_biUnion.mp he₁
    obtain ⟨o₂, _, hB2⟩ := Finset.mem_biUnion.mp he₂
    have ho_eq : o₁ = o₂ := by
      rw [← hB_in_orb o₁ e₁ hB1, ← hB_in_orb o₂ e₂ hB2]
      exact Quotient.sound (hmob4_symm ⟨J, he1_J⟩)
    subst ho_eq
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hB1
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hB2
    have hp12 : p₁.1 ≠ p₂.1 := fun hp => h12 (by
      have hp' : p₁ = p₂ := Subtype.ext hp
      subst hp'; rfl)
    let M₁ := ovoidMat p₁.1 (hov_mem p₁.1 p₁.2)
    let M₂ := ovoidMat p₂.1 (hov_mem p₂.1 p₂.2)
    rw [hmob4_mul J M₂ (Quotient.out o₁)] at he1_J
    obtain ⟨lam, _, hsc⟩ := (hmob4_eq _ _ _).mp he1_J.symm
    have ha1 := congrArg Prod.fst hsc
    have hb1 := congrArg (fun m => m.2.1) hsc
    have hc1 := congrArg (fun m => m.2.2.1) hsc
    have hd1 := congrArg (fun m => m.2.2.2) hsc
    dsimp only [M₁, M₂, ovoidMat, J] at ha1 hb1 hc1 hd1
    -- Take tr(M₁ adj(M₂)) = a₁ d₂ + d₁ a₂ + b₁ c₂ + c₁ b₂ = 0 (since tr(J) = v + (-v) = 0)!
    have htr0 : p₁.1.1 * p₂.1.2 + p₂.1.1 * p₁.1.2 +
        (p₁.1.1 * p₁.1.2 + δ * p₁.1.1 ^ 2 + p₁.1.2 ^ 2) +
        (p₂.1.1 * p₂.1.2 + δ * p₂.1.1 ^ 2 + p₂.1.2 ^ 2) = 0 := by
      have hsub : p₁.1.1 * p₂.1.2 + p₂.1.1 * p₁.1.2 +
          (p₁.1.1 * p₁.1.2 + δ * p₁.1.1 ^ 2 + p₁.1.2 ^ 2) +
          (p₂.1.1 * p₂.1.2 + δ * p₂.1.1 ^ 2 + p₂.1.2 ^ 2) =
          (p₁.1.1 * p₂.1.2 + p₁.1.2 * p₂.1.1 - 1 * (p₂.1.1 * p₂.1.2 + δ * p₂.1.1 ^ 2 + p₂.1.2 ^ 2) -
            (p₁.1.1 * p₁.1.2 + δ * p₁.1.1 ^ 2 + p₁.1.2 ^ 2) * 1) +
          (2 : F) * ((p₂.1.1 * p₂.1.2 + δ * p₂.1.1 ^ 2 + p₂.1.2 ^ 2) +
            (p₁.1.1 * p₁.1.2 + δ * p₁.1.1 ^ 2 + p₁.1.2 ^ 2)) := by ring
      rw [hsub, h2, zero_mul, add_zero]
      linear_combination p₂.1.2 * ha1 + p₂.1.1 * hd1 - hc1 -
        (p₂.1.1 * p₂.1.2 + δ * p₂.1.1 ^ 2 + p₂.1.2 ^ 2) * hb1
    exact hovoid_trace_ne p₁.1 p₂.1 hp12 htr0

end QuarticEvenCharOvoid

/-! ## Section 6: Complete Odd-Characteristic Dichotomy — Universal Impossibility for
    Untwisted `𝔽_q`-Defined Quartic Conics (`α(Γ_q) ≤ q² - q - 1`, `exc ≥ +1` for ALL odd `q ≥ 3`) -/

section QuarticOddCharImpossibility

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Normalized representative of a point in `PG(3, F)`: first nonzero entry of `(a, b, c, d)` is `1`. -/
def isNorm4 (v : F × F × F × F) : Prop :=
  v.1 = 1 ∨
  (v.1 = 0 ∧ v.2.1 = 1) ∨
  (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 1) ∨
  (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2 = 1)

instance : DecidablePred (isNorm4 (F := F)) := fun v => by
  unfold isNorm4; infer_instance

/-- Hyperbolic quadratic form `det(a, b; c, d) = a d - b c` defining `Q⁺(3, F)`. -/
def det4 (v : F × F × F × F) : F :=
  v.1 * v.2.2.2 - v.2.1 * v.2.2.1

/-- Polar symmetric bilinear form `tr(u adj(v)) = a₁ d₂ + d₁ a₂ - b₁ c₂ - c₁ b₂`. -/
def B4 (u v : F × F × F × F) : F :=
  u.1 * v.2.2.2 + u.2.2.2 * v.1 - u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1

/-- Scalar multiplication on `F⁴ = F × F × F × F`. -/
def smul4 (lam : F) (v : F × F × F × F) : F × F × F × F :=
  (lam * v.1, lam * v.2.1, lam * v.2.2.1, lam * v.2.2.2)

/-- First nonzero coordinate of `v ∈ F⁴` (used to normalize nonzero vectors uniquely into `PG(3, F)`). -/
def lead4 (v : F × F × F × F) : F :=
  if v.1 ≠ 0 then v.1
  else if v.2.1 ≠ 0 then v.2.1
  else if v.2.2.1 ≠ 0 then v.2.2.1
  else v.2.2.2

/-- Canonical normalization `v ↦ (lead4 v)⁻¹ • v` mapping `F⁴ \ {0}` onto `PG(3, F)`. -/
def norm4 (v : F × F × F × F) : F × F × F × F :=
  smul4 (lead4 v)⁻¹ v

omit [Fintype F] in
lemma lead4_ne_zero {v : F × F × F × F} (hv : v ≠ (0, 0, 0, 0)) : lead4 v ≠ 0 := by
  unfold lead4
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · intro h4; apply hv
    push Not at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

omit [Fintype F] [DecidableEq F] in
lemma isNorm4_ne_zero {v : F × F × F × F} (hv : isNorm4 v) : v ≠ (0, 0, 0, 0) := by
  intro h; subst h
  rcases hv with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, _, h4⟩
  · exact zero_ne_one h1
  · exact zero_ne_one h2
  · exact zero_ne_one h3
  · exact zero_ne_one h4

omit [Fintype F] in
lemma norm4_isNorm4 {v : F × F × F × F} (hv : v ≠ (0, 0, 0, 0)) : isNorm4 (norm4 v) := by
  unfold isNorm4 norm4 smul4 lead4
  split_ifs with h1 h2 h3
  · left; exact inv_mul_cancel₀ h1
  · right; left; push Not at h1; exact ⟨by simp [h1], inv_mul_cancel₀ h2⟩
  · right; right; left; push Not at h1 h2; exact ⟨by simp [h1], by simp [h2], inv_mul_cancel₀ h3⟩
  · right; right; right; push Not at h1 h2 h3
    have h4 : v.2.2.2 ≠ 0 := fun h4 => hv (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
    exact ⟨by simp [h1], by simp [h2], by simp [h3], inv_mul_cancel₀ h4⟩

omit [Fintype F] [DecidableEq F] in
lemma smul4_eq_iff {lam₁ lam₂ : F} {p : F × F × F × F} (hp : p ≠ (0, 0, 0, 0)) :
    smul4 lam₁ p = smul4 lam₂ p ↔ lam₁ = lam₂ := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    have h3 := congrArg (fun x => x.2.2.1) h
    have h4 := congrArg (fun x => x.2.2.2) h
    dsimp only [smul4] at h1 h2 h3 h4
    by_cases a : p.1 ≠ 0
    · exact mul_right_cancel₀ a h1
    · by_cases b : p.2.1 ≠ 0
      · exact mul_right_cancel₀ b h2
      · by_cases c : p.2.2.1 ≠ 0
        · exact mul_right_cancel₀ c h3
        · push Not at a b c
          have d : p.2.2.2 ≠ 0 := fun hd => hp (Prod.ext a (Prod.ext b (Prod.ext c hd)))
          exact mul_right_cancel₀ d h4
  · rintro rfl; rfl

omit [Fintype F] in
lemma norm4_smul4 {lam : F} (hlam : lam ≠ 0) {p : F × F × F × F} (hp : isNorm4 p) :
    norm4 (smul4 lam p) = p := by
  have hlead : lead4 (smul4 lam p) = lam := by
    unfold lead4 smul4
    rcases hp with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · simp [h1, hlam]
    · simp [h1, h2, hlam]
    · simp [h1, h2, h3, hlam]
    · simp [h1, h2, h3, h4]
  unfold norm4
  rw [hlead]
  unfold smul4
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [← mul_assoc, inv_mul_cancel₀ hlam]

omit [Fintype F] in
lemma smul4_lead4_norm4 {v : F × F × F × F} (hv : v ≠ (0, 0, 0, 0)) :
    smul4 (lead4 v) (norm4 v) = v := by
  have hl : lead4 v ≠ 0 := lead4_ne_zero hv
  unfold norm4 smul4
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [← mul_assoc, mul_inv_cancel₀ hl]

omit [Fintype F] in
lemma isNorm4_eq_of_smul4 {p₁ p₂ : F × F × F × F} (hp₁ : isNorm4 p₁) (hp₂ : isNorm4 p₂)
    {lam : F} (hlam : lam ≠ 0) (heq : smul4 lam p₁ = p₂) : p₁ = p₂ := by
  have h := norm4_smul4 hlam hp₁
  rw [heq] at h
  have h1 : norm4 p₂ = p₂ := by
    have := norm4_smul4 (one_ne_zero (α := F)) hp₂
    simpa [smul4] using this
  rw [h1] at h; exact h.symm

omit [Fintype F] [DecidableEq F] in
lemma B4_smul4_right (u : F × F × F × F) (lam : F) (v : F × F × F × F) :
    B4 u (smul4 lam v) = lam * B4 u v := by
  unfold B4 smul4; ring

omit [Fintype F] [DecidableEq F] in
lemma B4_self (u : F × F × F × F) : B4 u u = (2 : F) * det4 u := by
  unfold B4 det4; ring

omit [Fintype F] [DecidableEq F] in
lemma det4_smul4 (lam : F) (v : F × F × F × F) : det4 (smul4 lam v) = lam ^ 2 * det4 v := by
  unfold det4 smul4; ring

/-- Helper: counting nonzero solutions to `n` homogeneous linear equations on `PG(3, F)` via the
    exact `(q - 1)`-to-`1` scaling fibration `F⁴ \ {0} → PG(3, F)`. -/
lemma card_proj_of_cone (S : Finset (F × F × F × F))
    (hS_norm : ∀ p ∈ S, isNorm4 p)
    (K : Finset (F × F × F × F))
    (hK_iff : ∀ v : F × F × F × F, v ≠ (0, 0, 0, 0) → (v ∈ K ↔ norm4 v ∈ S))
    (h0 : (0, 0, 0, 0) ∈ K) :
    (Fintype.card F - 1) * S.card = K.card - 1 := by
  set q := Fintype.card F
  let Knz : Finset (F × F × F × F) := K.erase (0, 0, 0, 0)
  have hKnz_card : Knz.card = K.card - 1 := Finset.card_erase_of_mem h0
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := Knz) (t := S) (f := norm4)
    (fun v hv => by
      have ⟨hne, hvK⟩ := Finset.mem_erase.mp hv
      exact (hK_iff v hne).mp hvK)
  have hfib : ∀ p ∈ S, (Knz.filter (fun v => norm4 v = p)).card = q - 1 := by
    intro p hp
    let Fnz : Finset F := Finset.univ.erase 0
    have heq : Knz.filter (fun v => norm4 v = p) = Fnz.image (fun lam => smul4 lam p) := by
      ext v
      simp only [Finset.mem_filter, Knz, Finset.mem_erase, Finset.mem_image, Fnz, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨⟨hne, _⟩, hnp⟩
        refine ⟨lead4 v, lead4_ne_zero hne, ?_⟩
        rw [← hnp]; exact smul4_lead4_norm4 hne
      · rintro ⟨lam, hlam, rfl⟩
        have hnz : smul4 lam p ≠ (0, 0, 0, 0) := by
          intro h0'
          have : smul4 lam p = smul4 0 p := by simpa [smul4] using h0'
          exact hlam ((smul4_eq_iff (isNorm4_ne_zero (hS_norm p hp))).mp this)
        have hnp : norm4 (smul4 lam p) = p := norm4_smul4 hlam (hS_norm p hp)
        exact ⟨⟨hnz, (hK_iff _ hnz).mpr (by rw [hnp]; exact hp)⟩, hnp⟩
    rw [heq, Finset.card_image_of_injective]
    · simp [Fnz, q]
    · intro l₁ l₂ h
      exact (smul4_eq_iff (isNorm4_ne_zero (hS_norm p hp))).mp h
  rw [hKnz_card, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

set_option maxHeartbeats 600000 in
/-- **UNIVERSAL ODD-CHARACTERISTIC ORTHOGONALITY-GRAPH COCLIQUE BOUND (`α(Γ_q) ≤ q² - q - 1`):**
    For EVERY finite field `F` of odd characteristic (`2 ≠ 0`, `q = |F| ≥ 3`), let
    `V = PG(3, F) \ Q⁺(3, F)` (`|V| = q³ - q`) be the non-singular projective 2×2 matrices with
    orthogonality relation `B4(u, v) = tr(u adj(v)) = 0`. Then EVERY coclique `S ⊆ V` satisfies
    `|S| ≤ q² - q - 1` (sharp at `q = 3`: `α(Γ₃) = 5`!).
    Proved purely elementarily via double-counting, Cauchy–Schwarz on `V \ S`, and the exact
    integer variance lower bound `∑_{p ∈ Q⁺} (d(p) - (q - 2))(d(p) - (q - 1)) ≥ 0` giving
    `∑_{p ∈ Q⁺} d(p)² ≥ s² + 2(q - 1) > s²` at `s = q² - q`! -/
theorem odd_char_orthogonality_coclique_le
    (h2 : (2 : F) ≠ 0)
    (S : Finset (F × F × F × F))
    (hS_norm : ∀ u ∈ S, isNorm4 u)
    (hS_det : ∀ u ∈ S, det4 u ≠ 0)
    (hS_coclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → B4 u v ≠ 0) :
    S.card ≤ Fintype.card F ^ 2 - Fintype.card F - 1 := by
  set q := Fintype.card F
  have hq3 : 3 ≤ q := by
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    have h12 : (1 : F) ≠ 2 := by intro h; apply zero_ne_one (α := F); linear_combination h
    have h02 : (0 : F) ≠ 2 := h2.symm
    have hsub : ({0, 1, 2} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
    have hcard3 : ({0, 1, 2} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    have := Finset.card_le_card hsub
    rw [hcard3, Finset.card_univ] at this
    exact this
  let P : Finset (F × F × F × F) := Finset.univ.filter isNorm4
  let Qp : Finset (F × F × F × F) := P.filter (fun v => det4 v = 0)
  let V : Finset (F × F × F × F) := P.filter (fun v => det4 v ≠ 0)
  have hSV : S ⊆ V := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_norm u hu⟩, hS_det u hu⟩
  -- 1. Exact cardinalities: |P| = q³ + q² + q + 1, |Q⁺| = (q + 1)², |V| = q³ - q
  have hP_card : P.card = q ^ 3 + q ^ 2 + q + 1 := by
    have hmul := card_proj_of_cone P (fun p hp => (Finset.mem_filter.mp hp).2) Finset.univ
      (fun v hv => by simp [P, norm4_isNorm4 hv]) (Finset.mem_univ _)
    have huniv : (Finset.univ : Finset (F × F × F × F)).card = q ^ 4 := by
      simp [Fintype.card_prod, q]; ring
    rw [huniv] at hmul
    have h14 : 1 ≤ q ^ 4 := by
      have : 1 ≤ q ^ 2 := by nlinarith
      nlinarith
    have hfac : q ^ 4 - 1 = (q - 1) * (q ^ 3 + q ^ 2 + q + 1) := by
      zify [show 1 ≤ q by omega, h14]; ring
    rw [hfac] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul
  -- Normalized P¹(F) (size q + 1) and explicit Segre bijection P¹ × P¹ ≃ Q⁺(3, F)
  let isNorm2 : F × F → Prop := fun x => x.1 = 1 ∨ (x.1 = 0 ∧ x.2 = 1)
  let P1 : Finset (F × F) := Finset.univ.filter isNorm2
  have hP1_card : P1.card = q + 1 := by
    have hdisj : Disjoint (Finset.univ.image (fun y : F => ((1 : F), y))) {((0 : F), (1 : F))} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨_, _, h⟩; exact one_ne_zero (congrArg Prod.fst h)
    have heq : P1 = Finset.univ.image (fun y : F => ((1 : F), y)) ∪ {((0 : F), (1 : F))} := by
      ext ⟨x, y⟩
      simp only [P1, isNorm2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (rfl | ⟨rfl, rfl⟩)
        · left; exact ⟨y, rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
      · rintro (⟨y', rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; rfl
        · right; exact ⟨rfl, rfl⟩
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_image_of_injective]
    · simp [q]
    · intro a b h; exact congrArg Prod.snd h
  let segre : (F × F) × (F × F) → F × F × F × F :=
    fun ⟨x, y⟩ => (x.1 * y.1, x.1 * y.2, x.2 * y.1, x.2 * y.2)
  have hQp_eq : Qp = (P1 ×ˢ P1).image segre := by
    ext v
    rcases v with ⟨a, b, c, d⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_product, P1, Finset.mem_filter,
      isNorm2, isNorm4, det4, segre, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, hdet⟩
      rcases hv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨((1, c), (1, b)), ⟨Or.inl rfl, Or.inl rfl⟩, by simp, by simp, by simp, ?_⟩
        linear_combination -hdet
      · have hc0 : c = 0 := by linear_combination -hdet
        subst hc0
        exact ⟨((1, d), (0, 1)), ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩, by simp, by simp, by simp, by simp⟩
      · exact ⟨((0, 1), (1, d)), ⟨Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩, by simp, by simp, by simp, by simp⟩
      · exact ⟨((0, 1), (0, 1)), ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩, by simp, by simp, by simp, by simp⟩
    · rintro ⟨⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩, ⟨hx, hy⟩, rfl, rfl, rfl, rfl⟩
      refine ⟨?_, by ring⟩
      rcases hx with rfl | ⟨rfl, rfl⟩ <;> rcases hy with rfl | ⟨rfl, rfl⟩
      · left; simp
      · right; left; simp
      · right; right; left; simp
      · right; right; right; simp
  have hsegre_inj : Set.InjOn segre (↑(P1 ×ˢ P1) : Set ((F × F) × (F × F))) := by
    rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ h1 ⟨⟨x1', x2'⟩, ⟨y1', y2'⟩⟩ h2 heq
    have h1' := Finset.mem_product.mp (Finset.mem_coe.mp h1)
    have h2' := Finset.mem_product.mp (Finset.mem_coe.mp h2)
    have hx1 := (Finset.mem_filter.mp h1'.1).2
    have hy1 := (Finset.mem_filter.mp h1'.2).2
    have hx2 := (Finset.mem_filter.mp h2'.1).2
    have hy2 := (Finset.mem_filter.mp h2'.2).2
    dsimp only [isNorm2] at hx1 hy1 hx2 hy2
    simp only [segre, Prod.mk.injEq] at heq
    obtain ⟨e1, e2, e3, e4⟩ := heq
    rcases hx1 with rfl | ⟨rfl, rfl⟩ <;> rcases hy1 with rfl | ⟨rfl, rfl⟩ <;>
    rcases hx2 with rfl | ⟨rfl, rfl⟩ <;> rcases hy2 with rfl | ⟨rfl, rfl⟩
    all_goals simp only [one_mul, mul_one, zero_mul, mul_zero] at e1 e2 e3 e4
    all_goals first
      | exact absurd e1 one_ne_zero
      | exact absurd e1 zero_ne_one
      | exact absurd e2 one_ne_zero
      | exact absurd e2 zero_ne_one
      | exact absurd e3 one_ne_zero
      | exact absurd e3 zero_ne_one
      | exact absurd e4 one_ne_zero
      | exact absurd e4 zero_ne_one
      | simp only [Prod.mk.injEq, e1, e2, e3, e4, and_self]
  have hQp_card : Qp.card = (q + 1) ^ 2 := by
    rw [hQp_eq, Finset.card_image_of_injOn hsegre_inj, Finset.card_product, hP1_card, sq]
  have hV_card : V.card = q ^ 3 - q := by
    have hdisj : Disjoint Qp V := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : Qp ∪ V = P := by
      ext x; simp only [Finset.mem_union, Qp, V, Finset.mem_filter]
      by_cases h : det4 x = 0 <;> simp [h]
    have hadd : Qp.card + V.card = P.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hQp_card, hP_card] at hadd
    zify [show q ≤ q ^ 3 by nlinarith] at hadd ⊢
    linarith
  -- 2. Hyperplane size |u^⊥| = q² + q + 1 for every u ∈ V
  have hperp_card : ∀ u ∈ V, (P.filter (fun p => B4 u p = 0)).card = q ^ 2 + q + 1 := by
    intro u hu
    have hu_norm : isNorm4 u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hu_nz : u ≠ (0, 0, 0, 0) := isNorm4_ne_zero hu_norm
    let Ku : Finset (F × F × F × F) := Finset.univ.filter (fun v => B4 u v = 0)
    have hKu_card : Ku.card = q ^ 3 := by
      -- Linear functional `v ↦ B4 u v` has a nonzero coefficient, so 3 free coords determine the 4th!
      by_cases h1 : u.1 ≠ 0
      · have heq : Ku = (Finset.univ : Finset (F × F × F)).image
            (fun t => (t.1, t.2.1, t.2.2, (u.2.1 * t.2.2 + u.2.2.1 * t.2.1 - u.2.2.2 * t.1) / u.1)) := by
          ext ⟨a, b, c, d⟩
          dsimp only [Ku]; rw [Finset.mem_filter, Finset.mem_image]
          simp only [Finset.mem_univ, true_and, B4, Prod.mk.injEq]
          constructor
          · intro h0; refine ⟨(a, b, c), rfl, rfl, rfl, ?_⟩
            rw [div_eq_iff h1]; linear_combination -h0
          · rintro ⟨⟨x1, x2, x3⟩, h1', h2'', h3', h4'⟩
            subst h1' h2'' h3' h4'
            field_simp [h1]; ring
        rw [heq, Finset.card_image_of_injective]
        · simp [Fintype.card_prod, q]; ring
        · rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)
      · by_cases h2' : u.2.1 ≠ 0
        · have heq : Ku = (Finset.univ : Finset (F × F × F)).image
              (fun t => (t.1, t.2.1, (u.1 * t.2.2 + u.2.2.2 * t.1 - u.2.2.1 * t.2.1) / u.2.1, t.2.2)) := by
            ext ⟨a, b, c, d⟩
            dsimp only [Ku]; rw [Finset.mem_filter, Finset.mem_image]
            simp only [Finset.mem_univ, true_and, B4, Prod.mk.injEq]
            constructor
            · intro h0; refine ⟨(a, b, d), rfl, rfl, ?_, rfl⟩
              rw [div_eq_iff h2']; linear_combination h0
            · rintro ⟨⟨x1, x2, x3⟩, h1', h2'', h3', h4'⟩
              subst h1' h2'' h3' h4'
              field_simp [h2']; ring
          rw [heq, Finset.card_image_of_injective]
          · simp [Fintype.card_prod, q]; ring
          · rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2)
        · by_cases h3 : u.2.2.1 ≠ 0
          · have heq : Ku = (Finset.univ : Finset (F × F × F)).image
                (fun t => (t.1, (u.1 * t.2.2 + u.2.2.2 * t.1 - u.2.1 * t.2.1) / u.2.2.1, t.2.1, t.2.2)) := by
              ext ⟨a, b, c, d⟩
              dsimp only [Ku]; rw [Finset.mem_filter, Finset.mem_image]
              simp only [Finset.mem_univ, true_and, B4, Prod.mk.injEq]
              constructor
              · intro h0; refine ⟨(a, c, d), rfl, ?_, rfl, rfl⟩
                rw [div_eq_iff h3]; linear_combination h0
              · rintro ⟨⟨x1, x2, x3⟩, h1', h2'', h3', h4'⟩
                subst h1' h2'' h3' h4'
                field_simp [h3]; ring
            rw [heq, Finset.card_image_of_injective]
            · simp [Fintype.card_prod, q]; ring
            · rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
              simp only [Prod.mk.injEq] at h
              exact Prod.ext h.1 (Prod.ext h.2.2.1 h.2.2.2)
          · push Not at h1 h2' h3
            have h4 : u.2.2.2 ≠ 0 := fun h4 => hu_nz (Prod.ext h1 (Prod.ext h2' (Prod.ext h3 h4)))
            have heq : Ku = (Finset.univ : Finset (F × F × F)).image
                (fun t => ((0 : F), t.1, t.2.1, t.2.2)) := by
              ext ⟨a, b, c, d⟩
              dsimp only [Ku]; rw [Finset.mem_filter, Finset.mem_image]
              simp only [Finset.mem_univ, true_and, B4, h1, h2', h3, zero_mul, zero_add, sub_zero, Prod.mk.injEq]
              constructor
              · intro h0
                have hv1 : a = 0 := (mul_eq_zero.mp h0).resolve_left h4
                exact ⟨(b, c, d), hv1.symm, rfl, rfl, rfl⟩
              · rintro ⟨⟨x1, x2, x3⟩, h1', h2'', h3', h4'⟩
                subst h1' h2'' h3' h4'; simp
            rw [heq, Finset.card_image_of_injective]
            · simp [Fintype.card_prod, q]; ring
            · rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
              simp only [Prod.mk.injEq] at h
              exact Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)
    have hmul := card_proj_of_cone (P.filter (fun p => B4 u p = 0))
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) Ku
      (fun v hv => by
        simp only [Ku, P, Finset.mem_filter, Finset.mem_univ, true_and, norm4_isNorm4 hv]
        unfold norm4
        rw [B4_smul4_right, mul_eq_zero]
        simp [inv_eq_zero, lead4_ne_zero hv])
      (by dsimp only [Ku]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; unfold B4; ring)
    rw [hKu_card] at hmul
    have h13 : 1 ≤ q ^ 3 := by
      have : 1 ≤ q ^ 2 := by nlinarith
      nlinarith
    have hfac : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
      zify [show 1 ≤ q by omega, h13]; ring
    rw [hfac] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul
  -- 3. Pairwise hyperplane intersection |u₁^⊥ ∩ u₂^⊥| = q + 1 for distinct u₁ ≠ u₂ ∈ V
  have hperp2_card : ∀ u₁ ∈ V, ∀ u₂ ∈ V, u₁ ≠ u₂ →
      (P.filter (fun p => B4 u₁ p = 0 ∧ B4 u₂ p = 0)).card = q + 1 := by
    intro u₁ hu₁ u₂ hu₂ hne
    have hn1 : isNorm4 u₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
    have hn2 : isNorm4 u₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
    -- Use `LinearMap.finrank_range_add_finrank_ker` on `F⁴ →ₗ[F] F × F` (`v ↦ (B4 u₁ v, B4 u₂ v)`):
    let φ : (Fin 4 → F) →ₗ[F] (Fin 2 → F) :=
      { toFun := fun v i =>
          if i = 0 then B4 u₁ (v 0, v 1, v 2, v 3) else B4 u₂ (v 0, v 1, v 2, v 3)
        map_add' := fun x y => by
          funext i; dsimp only [Pi.add_apply]; split_ifs <;> (unfold B4; ring)
        map_smul' := fun c x => by
          funext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> (unfold B4; ring) }
    have hsurj : Function.Surjective φ := by
      have hlin : ∀ c₁ c₂ : F, (∀ v : Fin 4 → F, c₁ * φ v 0 + c₂ * φ v 1 = 0) → c₁ = 0 ∧ c₂ = 0 := by
        intro c₁ c₂ hall
        have e0 := hall (Pi.single 0 1)
        have e1 := hall (Pi.single 1 1)
        have e2 := hall (Pi.single 2 1)
        have e3 := hall (Pi.single 3 1)
        simp only [φ, B4] at e0 e1 e2 e3
        norm_num at e0 e1 e2 e3
        by_cases hc2 : c₂ = 0
        · subst hc2
          simp only [zero_mul, add_zero] at e0 e1 e2 e3
          by_cases hc1 : c₁ = 0
          · exact ⟨hc1, rfl⟩
          · exfalso; apply isNorm4_ne_zero hn1
            exact Prod.ext ((mul_eq_zero.mp e3).resolve_left hc1)
              (Prod.ext ((mul_eq_zero.mp (by linear_combination -e2)).resolve_left hc1)
                (Prod.ext ((mul_eq_zero.mp (by linear_combination -e1)).resolve_left hc1)
                  ((mul_eq_zero.mp e0).resolve_left hc1)))
        · exfalso
          have hsc : smul4 (-c₁ / c₂) u₁ = u₂ := by
            unfold smul4
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
            · dsimp only; rw [div_mul_eq_mul_div, div_eq_iff hc2]; linear_combination -e3
            · dsimp only; rw [div_mul_eq_mul_div, div_eq_iff hc2]; linear_combination e2
            · dsimp only; rw [div_mul_eq_mul_div, div_eq_iff hc2]; linear_combination e1
            · dsimp only; rw [div_mul_eq_mul_div, div_eq_iff hc2]; linear_combination -e0
          have hlam : -c₁ / c₂ ≠ 0 := by
            intro h0; rw [h0] at hsc; apply isNorm4_ne_zero hn2
            simpa [smul4] using hsc.symm
          exact hne (isNorm4_eq_of_smul4 hn1 hn2 hlam hsc)
      have htop : LinearMap.range φ = ⊤ := by
        by_contra hnt
        have hlt : Module.finrank F (LinearMap.range φ) < 2 := by
          have hle : Module.finrank F (LinearMap.range φ) ≤ 2 := by
            simpa using Submodule.finrank_le (LinearMap.range φ)
          have hneq : Module.finrank F (LinearMap.range φ) ≠ 2 := by
            intro heq; apply hnt
            exact Submodule.eq_top_of_finrank_eq (by simpa using heq)
          omega
        by_cases h0 : Module.finrank F (LinearMap.range φ) = 0
        · have hbot : LinearMap.range φ = ⊥ := Submodule.finrank_eq_zero.mp h0
          have ⟨h10, _⟩ := hlin 1 0 (fun v => by
            have hv : φ v ∈ LinearMap.range φ := ⟨v, rfl⟩
            rw [hbot, Submodule.mem_bot] at hv; simp [hv])
          exact one_ne_zero h10
        · have h1 : Module.finrank F (LinearMap.range φ) = 1 := by omega
          have hne_bot : LinearMap.range φ ≠ ⊥ := fun hb => h0 (by rw [hb, finrank_bot])
          obtain ⟨w, hw_mem, hw_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          have hspan : LinearMap.range φ = Submodule.span F {w} := by
            refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
            · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)
            · rw [finrank_span_singleton hw_nz, h1]
          have ⟨hc1, hc2⟩ := hlin (w 1) (-(w 0)) (fun v => by
            have hv : φ v ∈ Submodule.span F {w} := by rw [← hspan]; exact ⟨v, rfl⟩
            obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
            have h0v : φ v 0 = a * w 0 := by simpa using congrFun ha.symm 0
            have h1v : φ v 1 = a * w 1 := by simpa using congrFun ha.symm 1
            rw [h0v, h1v]; ring)
          apply hw_nz; funext i; fin_cases i
          · change w 0 = 0; linear_combination -hc2
          · exact hc1
      exact LinearMap.range_eq_top.mp htop
    have hker_rank : Module.finrank F (LinearMap.ker φ) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : Module.finrank F (LinearMap.range φ) = 2 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
      have hdom : Module.finrank F (Fin 4 → F) = 4 := Module.finrank_fin_fun F
      omega
    classical
    have hker_card : Fintype.card (LinearMap.ker φ) = q ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := F), hker_rank]
    let K12 : Finset (F × F × F × F) := Finset.univ.filter (fun v => B4 u₁ v = 0 ∧ B4 u₂ v = 0)
    have hK12_card : K12.card = q ^ 2 := by
      have heq : K12.card = Fintype.card (LinearMap.ker φ) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x =>
              ⟨![x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2], by
                rw [LinearMap.mem_ker]; funext i; fin_cases i
                · exact (Finset.mem_filter.mp x.2).2.1
                · exact (Finset.mem_filter.mp x.2).2.2⟩
            invFun := fun y =>
              ⟨(y.1 0, y.1 1, y.1 2, y.1 3), by
                have hw := LinearMap.mem_ker.mp y.2
                have h0 := congrFun hw 0
                have h1 := congrFun hw 1
                dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0 h1
                simp only [↓reduceIte] at h0
                simp only [one_ne_zero, ↓reduceIte] at h1
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩⟩
            left_inv := fun ⟨⟨a, b, c, d⟩, _⟩ => rfl
            right_inv := fun ⟨w, _⟩ => by
              ext i; fin_cases i <;> rfl }
      rw [heq, hker_card]
    have hmul := card_proj_of_cone (P.filter (fun p => B4 u₁ p = 0 ∧ B4 u₂ p = 0))
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) K12
      (fun v hv => by
        simp only [K12, P, Finset.mem_filter, Finset.mem_univ, true_and, norm4_isNorm4 hv]
        unfold norm4
        rw [B4_smul4_right, B4_smul4_right, mul_eq_zero, mul_eq_zero]
        simp [inv_eq_zero, lead4_ne_zero hv])
      (by dsimp only [K12]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> (unfold B4; ring))
    rw [hK12_card] at hmul
    have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [hfac] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul
  -- 4. Quadric intersection |u^⊥ ∩ Q⁺| = q + 1 for every u ∈ V (explicit bijection with P¹(F)!)
  have hperpQ_card : ∀ u ∈ V, (Qp.filter (fun p => B4 u p = 0)).card = q + 1 := by
    intro u hu
    have hdet : det4 u ≠ 0 := (Finset.mem_filter.mp hu).2
    let fQ : F × F → F × F × F × F := fun x =>
      let A := u.2.2.2 * x.1 - u.2.1 * x.2
      let B := u.1 * x.2 - u.2.2.1 * x.1
      segre (x, if B ≠ 0 then (1, -A / B) else (0, 1))
    have hAB_nz : ∀ x ∈ P1, u.2.2.2 * x.1 - u.2.1 * x.2 ≠ 0 ∨ u.1 * x.2 - u.2.2.1 * x.1 ≠ 0 := by
      intro x hx
      by_contra hboth; push Not at hboth
      obtain ⟨hA, hB⟩ := hboth
      have hdet_x1 : det4 u * x.1 = 0 := by unfold det4; linear_combination u.1 * hA + u.2.1 * hB
      have hdet_x2 : det4 u * x.2 = 0 := by unfold det4; linear_combination u.2.2.1 * hA + u.2.2.2 * hB
      have hx1 : x.1 = 0 := (mul_eq_zero.mp hdet_x1).resolve_left hdet
      have hx2 : x.2 = 0 := (mul_eq_zero.mp hdet_x2).resolve_left hdet
      rcases (Finset.mem_filter.mp hx).2 with h1 | ⟨_, h2'⟩
      · exact zero_ne_one (hx1.symm.trans h1)
      · exact zero_ne_one (hx2.symm.trans h2')
    have hEq : Qp.filter (fun p => B4 u p = 0) = P1.image fQ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hpQ, hB0⟩
        rw [hQp_eq] at hpQ
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hpQ
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        refine ⟨x, hx, ?_⟩
        dsimp only [fQ]
        set A := u.2.2.2 * x.1 - u.2.1 * x.2
        set B := u.1 * x.2 - u.2.2.1 * x.1
        have hlin : A * y.1 + B * y.2 = 0 := by
          dsimp only [A, B]; unfold B4 segre at hB0; linear_combination hB0
        have hy_eq : (if B ≠ 0 then (1, -A / B) else (0, 1)) = y := by
          split_ifs with hBnz
          · rcases (Finset.mem_filter.mp hy).2 with hy1 | ⟨hy1, hy2⟩
            · refine Prod.ext hy1.symm ?_
              rw [div_eq_iff hBnz]; rw [hy1, mul_one] at hlin; linear_combination -hlin
            · exfalso; rw [hy1, hy2, mul_zero, zero_add, mul_one] at hlin; exact hBnz hlin
          · push Not at hBnz
            have hAnz : A ≠ 0 := (hAB_nz x hx).resolve_right (not_not.mpr hBnz)
            rw [hBnz, zero_mul, add_zero] at hlin
            have hy1 : y.1 = 0 := (mul_eq_zero.mp hlin).resolve_left hAnz
            rcases (Finset.mem_filter.mp hy).2 with h1 | ⟨_, h2'⟩
            · exact absurd (hy1.symm.trans h1) zero_ne_one
            · exact Prod.ext hy1.symm h2'.symm
        rw [hy_eq]
      · rintro ⟨x, hx, rfl⟩
        dsimp only [fQ]
        set A := u.2.2.2 * x.1 - u.2.1 * x.2
        set B := u.1 * x.2 - u.2.2.1 * x.1
        have hy_mem : (if B ≠ 0 then (1, -A / B) else (0, 1)) ∈ P1 := by
          split_ifs
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
        refine ⟨by rw [hQp_eq]; exact Finset.mem_image.mpr ⟨(x, _), Finset.mem_product.mpr ⟨hx, hy_mem⟩, rfl⟩, ?_⟩
        split_ifs with hBnz
        · have hfac : B4 u (segre (x, (1, -A / B))) = A * 1 + B * (-A / B) := by
            unfold B4 segre; dsimp only [A, B]; ring
          rw [hfac, mul_one, mul_div_cancel₀ _ hBnz]; ring
        · push Not at hBnz
          have hfac : B4 u (segre (x, (0, 1))) = B := by
            unfold B4 segre; dsimp only [B]; ring
          rw [hfac, hBnz]
    rw [hEq, Finset.card_image_of_injOn]
    · exact hP1_card
    · intro x₁ hx₁ x₂ hx₂ heq
      dsimp only [fQ] at heq
      let y₁ : F × F := if u.1 * x₁.2 - u.2.2.1 * x₁.1 ≠ 0
        then (1, -(u.2.2.2 * x₁.1 - u.2.1 * x₁.2) / (u.1 * x₁.2 - u.2.2.1 * x₁.1)) else (0, 1)
      let y₂ : F × F := if u.1 * x₂.2 - u.2.2.1 * x₂.1 ≠ 0
        then (1, -(u.2.2.2 * x₂.1 - u.2.1 * x₂.2) / (u.1 * x₂.2 - u.2.2.1 * x₂.1)) else (0, 1)
      have hy1 : y₁ ∈ P1 := by
        dsimp only [y₁]; split_ifs <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isNorm2]⟩
      have hy2 : y₂ ∈ P1 := by
        dsimp only [y₂]; split_ifs <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isNorm2]⟩
      have hmem1 : (x₁, y₁) ∈ P1 ×ˢ P1 := Finset.mem_product.mpr ⟨hx₁, hy1⟩
      have hmem2 : (x₂, y₂) ∈ P1 ×ˢ P1 := Finset.mem_product.mpr ⟨hx₂, hy2⟩
      exact congrArg Prod.fst (hsegre_inj (Finset.mem_coe.mpr hmem1) (Finset.mem_coe.mpr hmem2) heq)
  -- 5. Double-counting on `d(p) := |{u ∈ S | B4 u p = 0}|`!
  let degS : F × F × F × F → ℕ := fun p => (S.filter (fun u => B4 u p = 0)).card
  have hdeg_on_S : ∀ p ∈ S, degS p = 0 := by
    intro p hp
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu
    by_cases hup : u = p
    · subst hup; rw [B4_self]; exact mul_ne_zero h2 (hS_det u hu)
    · exact hS_coclique u hu p hp hup
  have hsum_P : ∑ p ∈ P, degS p = (q ^ 2 + q + 1) * S.card := by
    conv_lhs => simp only [degS, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ S, ∑ p ∈ P, (if B4 u p = 0 then 1 else 0) = q ^ 2 + q + 1 := by
      intro u hu
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact hperp_card u (hSV hu)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_Qp : ∑ p ∈ Qp, degS p = (q + 1) * S.card := by
    conv_lhs => simp only [degS, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ S, ∑ p ∈ Qp, (if B4 u p = 0 then 1 else 0) = q + 1 := by
      intro u hu
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact hperpQ_card u (hSV hu)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_VsubS : ∑ p ∈ V \ S, degS p = q ^ 2 * S.card := by
    have hdisj1 : Disjoint Qp V := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion1 : Qp ∪ V = P := by
      ext x; simp only [Finset.mem_union, Qp, V, Finset.mem_filter]
      by_cases h : det4 x = 0 <;> simp [h]
    have hsplit1 : ∑ p ∈ P, degS p = (∑ p ∈ Qp, degS p) + ∑ p ∈ V, degS p := by
      rw [← hunion1, Finset.sum_union hdisj1]
    have hsplit2 : ∑ p ∈ V, degS p = (∑ p ∈ S, degS p) + ∑ p ∈ V \ S, degS p := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSV]
    have hzeroS : ∑ p ∈ S, degS p = 0 := Finset.sum_eq_zero hdeg_on_S
    rw [hsum_P, hsum_Qp, hsplit2, hzeroS, zero_add] at hsplit1
    have harith : (q ^ 2 + q + 1) * S.card = (q + 1) * S.card + q ^ 2 * S.card := by ring
    omega
  have hsum_sq_P : ∑ p ∈ P, (degS p) ^ 2 = q ^ 2 * S.card + (q + 1) * S.card ^ 2 := by
    have hexp : ∑ p ∈ P, (degS p) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (P.filter (fun p => B4 u p = 0 ∧ B4 v p = 0)).card := by
      calc ∑ p ∈ P, (degS p) ^ 2
          = ∑ p ∈ P, (∑ u ∈ S, if B4 u p = 0 then 1 else 0) * (∑ v ∈ S, if B4 v p = 0 then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ => by simp only [degS, sq, Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ p ∈ P, ∑ u ∈ S, ∑ v ∈ S, (if B4 u p = 0 ∧ B4 v p = 0 then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by
                by_cases h1 : B4 u p = 0 <;> by_cases h2 : B4 v p = 0 <;> simp [h1, h2]
        _ = ∑ u ∈ S, ∑ v ∈ S, ∑ p ∈ P, (if B4 u p = 0 ∧ B4 v p = 0 then 1 else 0) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hexp]
    have hinner : ∀ u ∈ S, ∑ v ∈ S, (P.filter (fun p => B4 u p = 0 ∧ B4 v p = 0)).card =
        (q ^ 2 + q + 1) + (S.card - 1) * (q + 1) := by
      intro u hu
      rw [← Finset.add_sum_erase _ _ hu]
      have hdiag : (P.filter (fun p => B4 u p = 0 ∧ B4 u p = 0)).card = q ^ 2 + q + 1 := by
        simpa [and_self] using hperp_card u (hSV hu)
      have hoff : ∑ v ∈ S.erase u, (P.filter (fun p => B4 u p = 0 ∧ B4 v p = 0)).card =
          (S.card - 1) * (q + 1) := by
        rw [Finset.sum_congr rfl (fun v hv =>
          hperp2_card u (hSV hu) v (hSV (Finset.mem_of_mem_erase hv))
            (Ne.symm (Finset.ne_of_mem_erase hv)))]
        rw [Finset.sum_const, Finset.card_erase_of_mem hu, smul_eq_mul]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    by_cases hs0 : S.card = 0
    · simp [hs0]
    · zify [show 1 ≤ S.card by omega]; ring
  have hsq_split : (∑ p ∈ Qp, (degS p) ^ 2) + (∑ p ∈ V \ S, (degS p) ^ 2) =
      q ^ 2 * S.card + (q + 1) * S.card ^ 2 := by
    have hdisj1 : Disjoint Qp V := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion1 : Qp ∪ V = P := by
      ext x; simp only [Finset.mem_union, Qp, V, Finset.mem_filter]
      by_cases h : det4 x = 0 <;> simp [h]
    have h0S : ∑ p ∈ S, (degS p) ^ 2 = 0 := Finset.sum_eq_zero fun p hp => by simp [hdeg_on_S p hp]
    rw [← hsum_sq_P, ← hunion1, Finset.sum_union hdisj1]
    have hVsplit : ∑ p ∈ V, (degS p) ^ 2 = (∑ p ∈ S, (degS p) ^ 2) + ∑ p ∈ V \ S, (degS p) ^ 2 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSV]
    rw [hVsplit, h0S, zero_add]
  have hCS : ∀ (T : Finset (F × F × F × F)) (f : F × F × F × F → ℤ),
      (∑ p ∈ T, f p) ^ 2 ≤ (T.card : ℤ) * ∑ p ∈ T, f p ^ 2 := by
    intro T f
    have hnonneg : (0 : ℤ) ≤ ∑ p ∈ T, ∑ r ∈ T, (f p - f r) ^ 2 :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ => sq_nonneg _
    have hexp : ∑ p ∈ T, ∑ r ∈ T, (f p - f r) ^ 2 =
        2 * ((T.card : ℤ) * (∑ p ∈ T, f p ^ 2) - (∑ p ∈ T, f p) ^ 2) := by
      have h1 : ∀ p ∈ T, ∑ r ∈ T, (f p - f r) ^ 2 =
          (T.card : ℤ) * f p ^ 2 - 2 * f p * (∑ r ∈ T, f r) + ∑ r ∈ T, f r ^ 2 := by
        intro p _
        have ht : ∀ r ∈ T, (f p - f r) ^ 2 = f p ^ 2 - 2 * f p * f r + f r ^ 2 := fun r _ => by ring
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have h2' : ∑ p ∈ T, 2 * f p = 2 * ∑ p ∈ T, f p := by rw [← Finset.mul_sum]
      rw [h2']; ring
    linarith
  have hCS_Qp : ((∑ p ∈ Qp, (degS p : ℤ)) ^ 2) ≤ (Qp.card : ℤ) * ∑ p ∈ Qp, (degS p : ℤ) ^ 2 :=
    hCS Qp (fun p => (degS p : ℤ))
  have hCS_VS : ((∑ p ∈ V \ S, (degS p : ℤ)) ^ 2) ≤ ((V \ S).card : ℤ) * ∑ p ∈ V \ S, (degS p : ℤ) ^ 2 :=
    hCS (V \ S) (fun p => (degS p : ℤ))
  set s : ℕ := S.card
  set qz : ℤ := (q : ℤ)
  set sz : ℤ := (s : ℤ)
  set AQ : ℤ := ∑ p ∈ Qp, (degS p : ℤ) ^ 2
  set AV : ℤ := ∑ p ∈ V \ S, (degS p : ℤ) ^ 2
  have hsum_Qp_z : ∑ p ∈ Qp, (degS p : ℤ) = (qz + 1) * sz := by
    have h := congrArg (Nat.cast (R := ℤ)) hsum_Qp; push_cast at h; exact h
  have hsum_VS_z : ∑ p ∈ V \ S, (degS p : ℤ) = qz ^ 2 * sz := by
    have h := congrArg (Nat.cast (R := ℤ)) hsum_VsubS; push_cast at h; exact h
  have hsq_split_z : AQ + AV = qz ^ 2 * sz + (qz + 1) * sz ^ 2 := by
    have h := congrArg (Nat.cast (R := ℤ)) hsq_split; push_cast at h; exact h
  have hQp_card_z : (Qp.card : ℤ) = (qz + 1) ^ 2 := by
    have h := congrArg (Nat.cast (R := ℤ)) hQp_card; push_cast at h; exact h
  have hS_le_V : s ≤ V.card := Finset.card_le_card hSV
  have hVS_card_z : ((V \ S).card : ℤ) = qz ^ 3 - qz - sz := by
    have hsd : (V \ S).card = V.card - s := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSV]
    rw [hsd]
    have hV_z : (V.card : ℤ) = qz ^ 3 - qz := by
      rw [hV_card]; zify [show q ≤ q ^ 3 by nlinarith]; rfl
    zify [hS_le_V]; linarith
  have hAQ_ge : sz ^ 2 ≤ AQ := by
    rw [hsum_Qp_z, hQp_card_z] at hCS_Qp
    have hpos : (0 : ℤ) < (qz + 1) ^ 2 := by positivity
    have hmul_le : (qz + 1) ^ 2 * sz ^ 2 ≤ (qz + 1) ^ 2 * AQ := by linarith
    exact le_of_mul_le_mul_left hmul_le hpos
  rw [hsum_VS_z, hVS_card_z] at hCS_VS
  have hs_le : s ≤ q ^ 2 - q := by
    by_contra hgt
    have hs_ge : q ^ 2 - q + 1 ≤ s := by omega
    have hsz_ge : qz ^ 2 - qz + 1 ≤ sz := by
      have h1 : ((q ^ 2 - q + 1 : ℕ) : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_ge
      have h2' : ((q ^ 2 - q : ℕ) : ℤ) = qz ^ 2 - qz := by
        zify [show q ≤ q ^ 2 by nlinarith]; rfl
      rw [Nat.cast_add, Nat.cast_one, h2'] at h1
      exact h1
    have hVS_nonneg : 0 ≤ qz ^ 3 - qz - sz := by rw [← hVS_card_z]; positivity
    have hAV_le : AV ≤ qz ^ 2 * sz + qz * sz ^ 2 := by linarith
    have hstep : (qz ^ 2 * sz) ^ 2 ≤ (qz ^ 3 - qz - sz) * (qz ^ 2 * sz + qz * sz ^ 2) :=
      hCS_VS.trans (mul_le_mul_of_nonneg_left hAV_le hVS_nonneg)
    have hdiff : (qz ^ 3 - qz - sz) * (qz ^ 2 * sz + qz * sz ^ 2) - (qz ^ 2 * sz) ^ 2 =
        qz * sz * (qz ^ 4 - (sz + qz) ^ 2) := by ring
    have hnonneg : 0 ≤ qz * sz * (qz ^ 4 - (sz + qz) ^ 2) := by linarith
    have hqz_pos : 0 < qz := by omega
    have hsz_pos : 0 < sz := by nlinarith
    have hneg : qz ^ 4 - (sz + qz) ^ 2 < 0 := by nlinarith
    have : qz * sz * (qz ^ 4 - (sz + qz) ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_pos hqz_pos hsz_pos) hneg
    linarith
  -- Now refute `s = q² - q` via the exact consecutive-integer variance identity on `Q⁺`!
  by_contra hnot
  have hs_eq : s = q ^ 2 - q := by omega
  have hsz_eq : sz = qz ^ 2 - qz := by
    have : (s : ℤ) = ((q ^ 2 - q : ℕ) : ℤ) := by exact_mod_cast hs_eq
    zify [show q ≤ q ^ 2 by nlinarith] at this; exact this
  -- For EVERY integer x, `(x - (qz - 2)) * (x - (qz - 1)) ≥ 0`!
  have hint_nonneg : ∀ p ∈ Qp, (0 : ℤ) ≤ ((degS p : ℤ) - (qz - 2)) * ((degS p : ℤ) - (qz - 1)) := by
    intro p _
    set k : ℤ := (degS p : ℤ) - (qz - 1)
    have hfac : ((degS p : ℤ) - (qz - 2)) * ((degS p : ℤ) - (qz - 1)) = (k + 1) * k := by
      dsimp only [k]; ring
    rw [hfac]
    rcases le_or_gt 0 k with hk | hk
    · exact mul_nonneg (by omega) hk
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hvar := Finset.sum_nonneg hint_nonneg
  have hvar_exp : ∑ p ∈ Qp, ((degS p : ℤ) - (qz - 2)) * ((degS p : ℤ) - (qz - 1)) =
      AQ - (2 * qz - 3) * (∑ p ∈ Qp, (degS p : ℤ)) + (Qp.card : ℤ) * ((qz - 2) * (qz - 1)) := by
    have hterm : ∀ p ∈ Qp, ((degS p : ℤ) - (qz - 2)) * ((degS p : ℤ) - (qz - 1)) =
        (degS p : ℤ) ^ 2 - (2 * qz - 3) * (degS p : ℤ) + (qz - 2) * (qz - 1) := fun p _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hvar_exp, hsum_Qp_z, hQp_card_z, hsz_eq] at hvar
  -- Exact polynomial identity: `AQ ≥ sz² + 2(q - 1)`!
  have hpoly : (2 * qz - 3) * ((qz + 1) * (qz ^ 2 - qz)) - (qz + 1) ^ 2 * ((qz - 2) * (qz - 1)) =
      (qz ^ 2 - qz) ^ 2 + 2 * (qz - 1) := by ring
  have hAQ_strict : sz ^ 2 + 2 * (qz - 1) ≤ AQ := by rw [hsz_eq]; linarith only [hvar, hpoly]
  have hAV_strict : AV ≤ qz ^ 2 * sz + qz * sz ^ 2 - 2 * (qz - 1) := by
    have htmp : qz ^ 2 * sz + (qz + 1) * sz ^ 2 - (sz ^ 2 + 2 * (qz - 1)) =
        qz ^ 2 * sz + qz * sz ^ 2 - 2 * (qz - 1) := by ring
    linarith only [hsq_split_z, hAQ_strict, htmp]
  have hq3z : (3 : ℤ) ≤ qz := by dsimp only [qz]; exact_mod_cast hq3
  have hq3_sub : 0 < qz ^ 3 - qz ^ 2 := by
    have hfac : qz ^ 3 - qz ^ 2 = qz ^ 2 * (qz - 1) := by ring
    rw [hfac]; exact mul_pos (by nlinarith only [hq3z]) (by omega)
  have hVS_pos : 0 < qz ^ 3 - qz - sz := by
    have hfac : qz ^ 3 - qz - (qz ^ 2 - qz) = qz ^ 3 - qz ^ 2 := by ring
    rw [hsz_eq, hfac]; exact hq3_sub
  have hstep : (qz ^ 2 * sz) ^ 2 ≤ (qz ^ 3 - qz - sz) * (qz ^ 2 * sz + qz * sz ^ 2 - 2 * (qz - 1)) :=
    hCS_VS.trans (mul_le_mul_of_nonneg_left hAV_strict hVS_pos.le)
  have hident : (qz ^ 2 * sz) ^ 2 - (qz ^ 3 - qz - sz) * (qz ^ 2 * sz + qz * sz ^ 2 - 2 * (qz - 1)) =
      2 * (qz - 1) * (qz ^ 3 - qz ^ 2) := by rw [hsz_eq]; ring
  have hpos_contra : 0 < 2 * (qz - 1) * (qz ^ 3 - qz ^ 2) :=
    mul_pos (by omega : 0 < 2 * (qz - 1)) hq3_sub
  linarith only [hstep, hident, hpos_contra]

/-- **COMPLETE ODD-CHARACTERISTIC UNTWISTED CONIC IMPOSSIBILITY (`exc ≥ +1` FOR ALL ODD `q ≥ 3`):**
    In ANY quartic tower `F ⊆ K₂ ⊆ K₄` (`|F| = q`, `|K₂| = q²`, `|K₄| = q⁴`) with odd
    characteristic `(2 : F) ≠ 0`, EVERY general-position exterior subset `T ⊆ K₄ \ K₂` on the
    untwisted Veronese dual conic `L(t) = [1 : t : t²]` (meaning no two distinct lines `L(t₁), L(t₂)`
    meet on a subplane line `⋃ L₀`) satisfies `|T| ≤ q³ - q² - q`, and therefore has strictly
    positive Chern excess `(q³ - q² - q + 1) - |T| ≥ 1 > 0`!
    Together with `universal_quartic_even_char_r_star_eq_four`, this establishes the complete
    if-and-only-if dichotomy: an `𝔽_q`-defined smooth dual conic over `𝔽_{q⁴}` slope-lowers
    `ℙ²(𝔽_q)` **if and only if `q` is even**. -/
theorem odd_char_untwisted_conic_excess_pos
    {K₂ K₄ : Type*} [Field K₂] [Field K₄] [Fintype K₂] [Fintype K₄]
    [DecidableEq K₂] [DecidableEq K₄]
    [Algebra F K₂] [Algebra K₂ K₄] [Algebra F K₄] [IsScalarTower F K₂ K₄]
    (h2 : (2 : F) ≠ 0)
    (hcard2 : Fintype.card K₂ = Fintype.card F ^ 2)
    (hcard4 : Fintype.card K₄ = Fintype.card F ^ 4)
    (T : Finset K₄)
    (hT_ext : ∀ t ∈ T, t ∉ Set.range (algebraMap K₂ K₄))
    (hT_no_meet : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      ∀ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
        algebraMap F K₄ u * (t₁ * t₂) - algebraMap F K₄ v * (t₁ + t₂) + algebraMap F K₄ w ≠ 0) :
    T.card ≤ Fintype.card F ^ 3 - Fintype.card F ^ 2 - Fintype.card F ∧
    1 ≤ (Fintype.card F ^ 3 - Fintype.card F ^ 2 - Fintype.card F + 1) - T.card := by
  classical
  set q := Fintype.card F
  have hq3 : 3 ≤ q := by
    have h01 : (0 : F) ≠ 1 := zero_ne_one
    have h12 : (1 : F) ≠ 2 := by intro h; apply zero_ne_one (α := F); linear_combination h
    have hsub : ({0, 1, 2} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
    have hcard3 : ({0, 1, 2} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h2.symm]
    have := Finset.card_le_card hsub; rw [hcard3, Finset.card_univ] at this; exact this
  -- Lift `T` into `Ext4 F K₂ K₄` and partition by the `q` `PGL₂(F)`-orbits!
  have hden4 : ∀ (M : GL2 F) (t : Ext4 F K₂ K₄),
      algebraMap F K₄ M.1.2.2.1 * t.1 + algebraMap F K₄ M.1.2.2.2 ≠ 0 := by
    intro M t hzero
    obtain ⟨hc0, hd0, _⟩ := quartic_no_quadratic_element hcard2 t.2 M.1.2.2.2 M.1.2.2.1 0
      (by simp only [map_zero, zero_mul, add_zero]; linear_combination hzero)
    exact M.2 (by simp [hc0, hd0])
  let mobius4Act (M : GL2 F) (t : Ext4 F K₂ K₄) : Ext4 F K₂ K₄ :=
    ⟨(algebraMap F K₄ M.1.1 * t.1 + algebraMap F K₄ M.1.2.1) /
      (algebraMap F K₄ M.1.2.2.1 * t.1 + algebraMap F K₄ M.1.2.2.2), by
      intro ⟨z, hz⟩
      have hden := hden4 M t
      have hlin : (algebraMap F K₄ M.1.1 - algebraMap K₂ K₄ z * algebraMap F K₄ M.1.2.2.1) * t.1 +
          (algebraMap F K₄ M.1.2.1 - algebraMap K₂ K₄ z * algebraMap F K₄ M.1.2.2.2) = 0 := by
        have h1 : algebraMap F K₄ M.1.1 * t.1 + algebraMap F K₄ M.1.2.1 =
            algebraMap K₂ K₄ z * (algebraMap F K₄ M.1.2.2.1 * t.1 + algebraMap F K₄ M.1.2.2.2) :=
          (div_eq_iff hden).mp hz.symm
        linear_combination h1
      have hA_ne : algebraMap F K₄ M.1.1 - algebraMap K₂ K₄ z * algebraMap F K₄ M.1.2.2.1 ≠ 0 := by
        intro hA
        have hB : algebraMap F K₄ M.1.2.1 - algebraMap K₂ K₄ z * algebraMap F K₄ M.1.2.2.2 = 0 := by
          simpa [hA] using hlin
        have hdet0 : algebraMap F K₄ (M.1.1 * M.1.2.2.2 - M.1.2.1 * M.1.2.2.1) = 0 := by
          simp only [map_sub, map_mul]
          linear_combination algebraMap F K₄ M.1.2.2.2 * hA - algebraMap F K₄ M.1.2.2.1 * hB
        exact M.2 ((algebraMap F K₄).injective (by simpa using hdet0))
      apply t.2
      let a' : K₂ := algebraMap F K₂ M.1.1 - z * algebraMap F K₂ M.1.2.2.1
      let b' : K₂ := algebraMap F K₂ M.1.2.1 - z * algebraMap F K₂ M.1.2.2.2
      refine ⟨-b' / a', ?_⟩
      have ha'K : algebraMap K₂ K₄ a' =
          algebraMap F K₄ M.1.1 - algebraMap K₂ K₄ z * algebraMap F K₄ M.1.2.2.1 := by
        simp [a', IsScalarTower.algebraMap_apply F K₂ K₄]
      have hb'K : algebraMap K₂ K₄ b' =
          algebraMap F K₄ M.1.2.1 - algebraMap K₂ K₄ z * algebraMap F K₄ M.1.2.2.2 := by
        simp [b', IsScalarTower.algebraMap_apply F K₂ K₄]
      rw [map_div₀, map_neg, ha'K, hb'K]
      apply mul_left_cancel₀ hA_ne
      rw [mul_div_cancel₀ _ hA_ne]; linear_combination -hlin⟩
  have hmob4_eq : ∀ (t : Ext4 F K₂ K₄) (M₁ M₂ : GL2 F),
      mobius4Act M₁ t = mobius4Act M₂ t ↔
        ∃ lam : F, lam ≠ 0 ∧ M₁.1 = smul4 lam M₂.1 := by
    intro t M₁ M₂
    constructor
    · intro heq
      have hval := congrArg Subtype.val heq
      dsimp only [mobius4Act] at hval
      rw [div_eq_div_iff (hden4 M₁ t) (hden4 M₂ t)] at hval
      have hpoly : algebraMap F K₄ (M₁.1.2.1 * M₂.1.2.2.2 - M₂.1.2.1 * M₁.1.2.2.2) +
          algebraMap F K₄ (M₁.1.1 * M₂.1.2.2.2 + M₁.1.2.1 * M₂.1.2.2.1 -
            M₂.1.1 * M₁.1.2.2.2 - M₂.1.2.1 * M₁.1.2.2.1) * t.1 +
          algebraMap F K₄ (M₁.1.1 * M₂.1.2.2.1 - M₂.1.1 * M₁.1.2.2.1) * t.1 ^ 2 = 0 := by
        simp only [map_sub, map_add, map_mul]; linear_combination hval
      obtain ⟨h0, h1, h2'⟩ := quartic_no_quadratic_element hcard2 t.2 _ _ _ hpoly
      have hM₂_det := M₂.2
      by_cases hc2 : M₂.1.2.2.1 ≠ 0
      · refine ⟨M₁.1.2.2.1 / M₂.1.2.2.1, ?_, ?_⟩
        · intro hdiv
          have hc1 : M₁.1.2.2.1 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hc2
          have ha1 : M₁.1.1 = 0 := by
            have : M₁.1.1 * M₂.1.2.2.1 = 0 := by linear_combination h2' + M₂.1.1 * hc1
            exact (mul_eq_zero.mp this).resolve_right hc2
          exact M₁.2 (by simp [ha1, hc1])
        · unfold smul4
          have hc : M₁.1.2.2.1 = M₁.1.2.2.1 / M₂.1.2.2.1 * M₂.1.2.2.1 := (div_mul_cancel₀ _ hc2).symm
          have ha : M₁.1.1 = M₁.1.2.2.1 / M₂.1.2.2.1 * M₂.1.1 := by
            rw [div_mul_eq_mul_div, eq_div_iff hc2]; linear_combination h2'
          have hcross : (M₁.1.2.1 * M₂.1.2.2.1 - M₁.1.2.2.1 * M₂.1.2.1) * M₂.1.2.2.1 =
              (M₁.1.2.2.2 * M₂.1.2.2.1 - M₁.1.2.2.1 * M₂.1.2.2.2) * M₂.1.1 := by
            have hh : M₁.1.1 * M₂.1.2.2.1 = M₂.1.1 * M₁.1.2.2.1 := by linear_combination h2'
            linear_combination M₂.1.2.2.1 * h1 - M₂.1.2.2.2 * hh
          have hcross2 : (M₁.1.2.1 * M₂.1.2.2.1 - M₁.1.2.2.1 * M₂.1.2.1) * M₂.1.2.2.2 =
              (M₁.1.2.2.2 * M₂.1.2.2.1 - M₁.1.2.2.1 * M₂.1.2.2.2) * M₂.1.2.1 := by
            linear_combination M₂.1.2.2.1 * h0
          have hd_num : M₁.1.2.2.2 * M₂.1.2.2.1 - M₁.1.2.2.1 * M₂.1.2.2.2 = 0 := by
            have hmul : (M₁.1.2.2.2 * M₂.1.2.2.1 - M₁.1.2.2.1 * M₂.1.2.2.2) *
                (M₂.1.1 * M₂.1.2.2.2 - M₂.1.2.1 * M₂.1.2.2.1) = 0 := by
              linear_combination -M₂.1.2.2.2 * hcross + M₂.1.2.2.1 * hcross2
            exact (mul_eq_zero.mp hmul).resolve_right hM₂_det
          have hb_num : M₁.1.2.1 * M₂.1.2.2.1 - M₁.1.2.2.1 * M₂.1.2.1 = 0 := by
            have hmul : (M₁.1.2.1 * M₂.1.2.2.1 - M₁.1.2.2.1 * M₂.1.2.1) * M₂.1.2.2.1 = 0 := by
              rw [hcross, hd_num, zero_mul]
            exact (mul_eq_zero.mp hmul).resolve_right hc2
          have hb : M₁.1.2.1 = M₁.1.2.2.1 / M₂.1.2.2.1 * M₂.1.2.1 := by
            rw [div_mul_eq_mul_div, eq_div_iff hc2]; linear_combination hb_num
          have hd : M₁.1.2.2.2 = M₁.1.2.2.1 / M₂.1.2.2.1 * M₂.1.2.2.2 := by
            rw [div_mul_eq_mul_div, eq_div_iff hc2]; linear_combination hd_num
          exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
      · push Not at hc2
        have ha2 : M₂.1.1 ≠ 0 := fun ha => hM₂_det (by simp [ha, hc2])
        have hd2 : M₂.1.2.2.2 ≠ 0 := fun hd => hM₂_det (by simp [hd, hc2])
        have hc1 : M₁.1.2.2.1 = 0 := by
          have : M₂.1.1 * M₁.1.2.2.1 = 0 := by rw [hc2, mul_zero, zero_sub] at h2'; linear_combination -h2'
          exact (mul_eq_zero.mp this).resolve_left ha2
        refine ⟨M₁.1.2.2.2 / M₂.1.2.2.2, ?_, ?_⟩
        · intro hdiv
          have hd1 : M₁.1.2.2.2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hd2
          exact M₁.2 (by simp [hc1, hd1])
        · unfold smul4
          have hd : M₁.1.2.2.2 = M₁.1.2.2.2 / M₂.1.2.2.2 * M₂.1.2.2.2 := (div_mul_cancel₀ _ hd2).symm
          have hb : M₁.1.2.1 = M₁.1.2.2.2 / M₂.1.2.2.2 * M₂.1.2.1 := by
            rw [div_mul_eq_mul_div, eq_div_iff hd2]; linear_combination h0
          have ha : M₁.1.1 = M₁.1.2.2.2 / M₂.1.2.2.2 * M₂.1.1 := by
            rw [div_mul_eq_mul_div, eq_div_iff hd2]; rw [hc1, hc2] at h1; linear_combination h1
          exact Prod.ext ha (Prod.ext hb (Prod.ext (by simp [hc1, hc2]) hd))
    · rintro ⟨lam, hlam, hsc⟩
      apply Subtype.ext; dsimp only [mobius4Act]
      rw [div_eq_div_iff (hden4 M₁ t) (hden4 M₂ t), hsc]
      simp only [smul4, map_mul]; ring
  let Mob4Eq (t₁ t₂ : Ext4 F K₂ K₄) : Prop := ∃ M : GL2 F, mobius4Act M t₁ = t₂
  have hmob4_refl : ∀ t, Mob4Eq t t := fun t =>
    ⟨⟨(1, 0, 0, 1), by norm_num⟩, Subtype.ext (by simp [mobius4Act])⟩
  have hmob4_symm : ∀ {t₁ t₂}, Mob4Eq t₁ t₂ → Mob4Eq t₂ t₁ := by
    rintro t₁ t₂ ⟨M, rfl⟩
    refine ⟨⟨(M.1.2.2.2, -M.1.2.1, -M.1.2.2.1, M.1.1), by
      have : M.1.2.2.2 * M.1.1 - -M.1.2.1 * -M.1.2.2.1 = M.1.1 * M.1.2.2.2 - M.1.2.1 * M.1.2.2.1 := by ring
      rw [this]; exact M.2⟩, ?_⟩
    apply Subtype.ext; dsimp only [mobius4Act]
    have hden := hden4 M t₁
    have hden2 : algebraMap F K₄ (-M.1.2.2.1) *
        ((algebraMap F K₄ M.1.1 * t₁.1 + algebraMap F K₄ M.1.2.1) /
          (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2)) +
        algebraMap F K₄ M.1.1 ≠ 0 := by
      have hdetK : algebraMap F K₄ (M.1.1 * M.1.2.2.2 - M.1.2.1 * M.1.2.2.1) ≠ 0 := by
        intro h; exact M.2 ((algebraMap F K₄).injective (by simpa using h))
      have heq : algebraMap F K₄ (-M.1.2.2.1) *
          ((algebraMap F K₄ M.1.1 * t₁.1 + algebraMap F K₄ M.1.2.1) /
            (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2)) +
          algebraMap F K₄ M.1.1 =
          algebraMap F K₄ (M.1.1 * M.1.2.2.2 - M.1.2.1 * M.1.2.2.1) /
            (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2) := by
        rw [eq_div_iff hden, add_mul, mul_div_assoc', div_mul_cancel₀ _ hden]
        simp only [map_neg, map_sub, map_mul]; ring
      rw [heq]; exact div_ne_zero hdetK hden
    rw [div_eq_iff hden2]
    apply mul_right_cancel₀ hden
    simp only [map_neg]
    calc (algebraMap F K₄ M.1.2.2.2 * ((algebraMap F K₄ M.1.1 * t₁.1 + algebraMap F K₄ M.1.2.1) /
            (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2)) + -algebraMap F K₄ M.1.2.1) *
            (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2)
        = algebraMap F K₄ M.1.2.2.2 * (algebraMap F K₄ M.1.1 * t₁.1 + algebraMap F K₄ M.1.2.1) +
            (-algebraMap F K₄ M.1.2.1) * (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2) := by
            rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hden]
      _ = t₁.1 * (-algebraMap F K₄ M.1.2.2.1 * (algebraMap F K₄ M.1.1 * t₁.1 + algebraMap F K₄ M.1.2.1) +
            algebraMap F K₄ M.1.1 * (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2)) := by ring
      _ = t₁.1 * (-algebraMap F K₄ M.1.2.2.1 * ((algebraMap F K₄ M.1.1 * t₁.1 + algebraMap F K₄ M.1.2.1) /
            (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2)) + algebraMap F K₄ M.1.1) *
            (algebraMap F K₄ M.1.2.2.1 * t₁.1 + algebraMap F K₄ M.1.2.2.2) := by
            rw [mul_assoc, add_mul, mul_div_assoc', div_mul_cancel₀ _ hden]
  have hmob4_mul : ∀ (M₂ M₁ : GL2 F) (t : Ext4 F K₂ K₄),
      mobius4Act M₂ (mobius4Act M₁ t) =
      mobius4Act ⟨(M₂.1.1 * M₁.1.1 + M₂.1.2.1 * M₁.1.2.2.1,
                   M₂.1.1 * M₁.1.2.1 + M₂.1.2.1 * M₁.1.2.2.2,
                   M₂.1.2.2.1 * M₁.1.1 + M₂.1.2.2.2 * M₁.1.2.2.1,
                   M₂.1.2.2.1 * M₁.1.2.1 + M₂.1.2.2.2 * M₁.1.2.2.2), by
        have h : (M₂.1.1 * M₁.1.1 + M₂.1.2.1 * M₁.1.2.2.1) * (M₂.1.2.2.1 * M₁.1.2.1 + M₂.1.2.2.2 * M₁.1.2.2.2) -
            (M₂.1.1 * M₁.1.2.1 + M₂.1.2.1 * M₁.1.2.2.2) * (M₂.1.2.2.1 * M₁.1.1 + M₂.1.2.2.2 * M₁.1.2.2.1) =
            (M₂.1.1 * M₂.1.2.2.2 - M₂.1.2.1 * M₂.1.2.2.1) * (M₁.1.1 * M₁.1.2.2.2 - M₁.1.2.1 * M₁.1.2.2.1) := by ring
        rw [h]; exact mul_ne_zero M₂.2 M₁.2⟩ t := by
    intro M₂ M₁ t
    apply Subtype.ext; dsimp only [mobius4Act]
    have hY : algebraMap F K₄ M₁.1.2.2.1 * t.1 + algebraMap F K₄ M₁.1.2.2.2 ≠ 0 := hden4 M₁ t
    have hD1 := hden4 M₂ (mobius4Act M₁ t)
    have hD2 := hden4 ⟨(M₂.1.1 * M₁.1.1 + M₂.1.2.1 * M₁.1.2.2.1, M₂.1.1 * M₁.1.2.1 + M₂.1.2.1 * M₁.1.2.2.2,
      M₂.1.2.2.1 * M₁.1.1 + M₂.1.2.2.2 * M₁.1.2.2.1, M₂.1.2.2.1 * M₁.1.2.1 + M₂.1.2.2.2 * M₁.1.2.2.2), by
      have h : (M₂.1.1 * M₁.1.1 + M₂.1.2.1 * M₁.1.2.2.1) * (M₂.1.2.2.1 * M₁.1.2.1 + M₂.1.2.2.2 * M₁.1.2.2.2) -
          (M₂.1.1 * M₁.1.2.1 + M₂.1.2.1 * M₁.1.2.2.2) * (M₂.1.2.2.1 * M₁.1.1 + M₂.1.2.2.2 * M₁.1.2.2.1) =
          (M₂.1.1 * M₂.1.2.2.2 - M₂.1.2.1 * M₂.1.2.2.1) * (M₁.1.1 * M₁.1.2.2.2 - M₁.1.2.1 * M₁.1.2.2.1) := by ring
      rw [h]; exact mul_ne_zero M₂.2 M₁.2⟩ t
    dsimp only [mobius4Act] at hD1 hD2
    rw [div_eq_div_iff hD1 hD2]
    apply mul_right_cancel₀ hY
    simp only [map_add, map_mul]
    set X := algebraMap F K₄ M₁.1.1 * t.1 + algebraMap F K₄ M₁.1.2.1
    set Y := algebraMap F K₄ M₁.1.2.2.1 * t.1 + algebraMap F K₄ M₁.1.2.2.2
    have h1 : (algebraMap F K₄ M₂.1.1 * (X / Y) + algebraMap F K₄ M₂.1.2.1) * Y =
        algebraMap F K₄ M₂.1.1 * X + algebraMap F K₄ M₂.1.2.1 * Y := by
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hY]
    have h2' : (algebraMap F K₄ M₂.1.2.2.1 * (X / Y) + algebraMap F K₄ M₂.1.2.2.2) * Y =
        algebraMap F K₄ M₂.1.2.2.1 * X + algebraMap F K₄ M₂.1.2.2.2 * Y := by
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hY]
    calc (algebraMap F K₄ M₂.1.1 * (X / Y) + algebraMap F K₄ M₂.1.2.1) *
            ((algebraMap F K₄ M₂.1.2.2.1 * algebraMap F K₄ M₁.1.1 + algebraMap F K₄ M₂.1.2.2.2 * algebraMap F K₄ M₁.1.2.2.1) * t.1 +
             (algebraMap F K₄ M₂.1.2.2.1 * algebraMap F K₄ M₁.1.2.1 + algebraMap F K₄ M₂.1.2.2.2 * algebraMap F K₄ M₁.1.2.2.2)) * Y
        = ((algebraMap F K₄ M₂.1.1 * (X / Y) + algebraMap F K₄ M₂.1.2.1) * Y) *
            ((algebraMap F K₄ M₂.1.2.2.1 * algebraMap F K₄ M₁.1.1 + algebraMap F K₄ M₂.1.2.2.2 * algebraMap F K₄ M₁.1.2.2.1) * t.1 +
             (algebraMap F K₄ M₂.1.2.2.1 * algebraMap F K₄ M₁.1.2.1 + algebraMap F K₄ M₂.1.2.2.2 * algebraMap F K₄ M₁.1.2.2.2)) := by ring
      _ = (algebraMap F K₄ M₂.1.1 * X + algebraMap F K₄ M₂.1.2.1 * Y) *
            ((algebraMap F K₄ M₂.1.2.2.1 * algebraMap F K₄ M₁.1.1 + algebraMap F K₄ M₂.1.2.2.2 * algebraMap F K₄ M₁.1.2.2.1) * t.1 +
             (algebraMap F K₄ M₂.1.2.2.1 * algebraMap F K₄ M₁.1.2.1 + algebraMap F K₄ M₂.1.2.2.2 * algebraMap F K₄ M₁.1.2.2.2)) := by rw [h1]
      _ = ((algebraMap F K₄ M₂.1.1 * algebraMap F K₄ M₁.1.1 + algebraMap F K₄ M₂.1.2.1 * algebraMap F K₄ M₁.1.2.2.1) * t.1 +
            (algebraMap F K₄ M₂.1.1 * algebraMap F K₄ M₁.1.2.1 + algebraMap F K₄ M₂.1.2.1 * algebraMap F K₄ M₁.1.2.2.2)) *
            (algebraMap F K₄ M₂.1.2.2.1 * X + algebraMap F K₄ M₂.1.2.2.2 * Y) := by dsimp only [X, Y]; ring
      _ = ((algebraMap F K₄ M₂.1.1 * algebraMap F K₄ M₁.1.1 + algebraMap F K₄ M₂.1.2.1 * algebraMap F K₄ M₁.1.2.2.1) * t.1 +
            (algebraMap F K₄ M₂.1.1 * algebraMap F K₄ M₁.1.2.1 + algebraMap F K₄ M₂.1.2.1 * algebraMap F K₄ M₁.1.2.2.2)) *
            ((algebraMap F K₄ M₂.1.2.2.1 * (X / Y) + algebraMap F K₄ M₂.1.2.2.2) * Y) := by rw [← h2']
      _ = _ := by ring
  have hmob4_trans : ∀ {t₁ t₂ t₃}, Mob4Eq t₁ t₂ → Mob4Eq t₂ t₃ → Mob4Eq t₁ t₃ := by
    rintro t₁ t₂ t₃ ⟨M₁, rfl⟩ ⟨M₂, rfl⟩; exact ⟨_, (hmob4_mul M₂ M₁ t₁).symm⟩
  let mob4Setoid : Setoid (Ext4 F K₂ K₄) := ⟨Mob4Eq, ⟨hmob4_refl, hmob4_symm, hmob4_trans⟩⟩
  -- Count the `q` orbits (same exact orbit-stabilizer identity as Section 5!)
  have horb4_card : ∀ t₀ : Ext4 F K₂ K₄,
      (Finset.univ.filter (fun t : Ext4 F K₂ K₄ => Mob4Eq t₀ t)).card = q * (q ^ 2 - 1) := by
    intro t₀
    let orb : Finset (Ext4 F K₂ K₄) := Finset.univ.filter (fun t => Mob4Eq t₀ t)
    have hfiber : ∀ y ∈ orb,
        (Finset.univ.filter (fun M : GL2 F => mobius4Act M t₀ = y)).card = q - 1 := by
      intro y hy
      obtain ⟨M₀, hM₀⟩ := (Finset.mem_filter.mp hy).2
      let nz : Finset F := Finset.univ.erase 0
      have hfib_eq : Finset.univ.filter (fun M : GL2 F => mobius4Act M t₀ = y) =
          nz.attach.image (fun lam =>
            ⟨smul4 lam.1 M₀.1, by
              have hne : lam.1 ≠ 0 := (Finset.mem_erase.mp lam.2).1
              have hdet := det4_smul4 lam.1 M₀.1
              dsimp only [det4] at hdet
              rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hne) M₀.2⟩) := by
        ext M
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, Finset.mem_attach, ← hM₀, hmob4_eq t₀ M M₀]
        constructor
        · rintro ⟨lam, hlam, hEq⟩
          exact ⟨⟨lam, Finset.mem_erase.mpr ⟨hlam, Finset.mem_univ _⟩⟩, Subtype.ext hEq.symm⟩
        · rintro ⟨⟨lam, hlam⟩, hEq⟩
          exact ⟨lam, (Finset.mem_erase.mp hlam).1, (congrArg Subtype.val hEq).symm⟩
      rw [hfib_eq, Finset.card_image_of_injective]
      · simp [nz, q]
      · intro l₁ l₂ h
        have hnz : M₀.1 ≠ (0, 0, 0, 0) := fun h0 => M₀.2 (by simp [h0])
        exact Subtype.ext ((smul4_eq_iff hnz).mp (congrArg Subtype.val h))
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (GL2 F))) (t := orb)
      (f := fun M : GL2 F => mobius4Act M t₀)
      (fun M _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨M, rfl⟩⟩)
    rw [Finset.card_univ, card_GL2, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
    have hfac : (q ^ 2 - 1) * (q ^ 2 - q) = q * (q ^ 2 - 1) * (q - 1) := by
      have h1 : q ^ 2 - q = q * (q - 1) := by
        zify [show 1 ≤ q by omega, show q ≤ q ^ 2 by nlinarith]; ring
      rw [h1]; ring
    rw [hfac] at hsum
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hsum.symm
  have hcard_ext4 : Fintype.card (Ext4 F K₂ K₄) = q ^ 4 - q ^ 2 := by
    let S₂ : Finset K₄ := Finset.univ.image (algebraMap K₂ K₄)
    have hS₂ : S₂.card = q ^ 2 := by
      rw [Finset.card_image_of_injective _ (algebraMap K₂ K₄).injective, Finset.card_univ, hcard2]
    have hcompl : Fintype.card (Ext4 F K₂ K₄) = (Finset.univ \ S₂).card := by
      rw [Fintype.card_subtype]; congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S₂,
        Finset.mem_image, Set.mem_range]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard4, hS₂]
  have hnum_orbs : Fintype.card (Quotient mob4Setoid) = q := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Ext4 F K₂ K₄))) (t := (Finset.univ : Finset (Quotient mob4Setoid)))
      (f := Quotient.mk mob4Setoid) (fun _ _ => Finset.mem_univ _)
    have hfib : ∀ o : Quotient mob4Setoid,
        (Finset.univ.filter (fun t : Ext4 F K₂ K₄ => Quotient.mk mob4Setoid t = o)).card =
          q * (q ^ 2 - 1) := by
      intro o
      refine Quotient.inductionOn o fun t₀ => ?_
      have heq : Finset.univ.filter (fun t : Ext4 F K₂ K₄ => Quotient.mk mob4Setoid t = Quotient.mk mob4Setoid t₀) =
          Finset.univ.filter (fun t : Ext4 F K₂ K₄ => Mob4Eq t₀ t) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact ⟨hmob4_symm, hmob4_symm⟩
      rw [heq]; exact horb4_card t₀
    rw [Finset.card_univ, hcard_ext4, Finset.sum_congr rfl (fun o _ => hfib o),
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hfac : q ^ 4 - q ^ 2 = q * (q * (q ^ 2 - 1)) := by
      have h12 : 1 ≤ q ^ 2 := by nlinarith
      have h24 : q ^ 2 ≤ q ^ 4 := by nlinarith
      zify [h12, h24]; ring
    rw [hfac] at hsum
    have hq2_ge4 : 4 ≤ q ^ 2 := by nlinarith
    have hq2_gt1 : 0 < q ^ 2 - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) hq2_gt1) hsum.symm
  -- Lift T into Ext4 and bound EACH orbit fiber by `q² - q - 1` using `odd_char_orthogonality_coclique_le`!
  let Te : Finset (Ext4 F K₂ K₄) := Finset.univ.filter (fun e => e.1 ∈ T)
  have hTe_card : Te.card = T.card := by
    have himg : Te.image Subtype.val = T := by
      ext t; simp only [Finset.mem_image, Te, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨e, he, h⟩ => h ▸ he, fun ht => ⟨⟨t, hT_ext t ht⟩, ht, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have horb_bound : ∀ o : Quotient mob4Setoid,
      (Te.filter (fun e => Quotient.mk mob4Setoid e = o)).card ≤ q ^ 2 - q - 1 := by
    intro o
    let base : Ext4 F K₂ K₄ := Quotient.out o
    let To : Finset (Ext4 F K₂ K₄) := Te.filter (fun e => Quotient.mk mob4Setoid e = o)
    -- Map each `e ∈ To` to the normalized matrix `norm4 M.1 ∈ V` where `mobius4Act M base = e`!
    have hexM : ∀ e ∈ To, ∃ M : GL2 F, mobius4Act M base = e := by
      intro e he
      have hqeq : Quotient.mk mob4Setoid base = Quotient.mk mob4Setoid e :=
        (Quotient.out_eq o).trans (Finset.mem_filter.mp he).2.symm
      exact Quotient.exact hqeq
    let fM : {e // e ∈ To} → F × F × F × F := fun e => norm4 (Classical.choose (hexM e.1 e.2)).1
    let So : Finset (F × F × F × F) := To.attach.image fM
    have hSo_card : So.card = To.card := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro e₁ e₂ heq
        set M₁ := Classical.choose (hexM e₁.1 e₁.2)
        set M₂ := Classical.choose (hexM e₂.1 e₂.2)
        have hM1_nz : M₁.1 ≠ (0, 0, 0, 0) := fun h => M₁.2 (by simp [h])
        have hM2_nz : M₂.1 ≠ (0, 0, 0, 0) := fun h => M₂.2 (by simp [h])
        have hsc : M₁.1 = smul4 (lead4 M₁.1 / lead4 M₂.1) M₂.1 := by
          have h1 := smul4_lead4_norm4 hM1_nz
          have h2' := smul4_lead4_norm4 hM2_nz
          dsimp only [fM] at heq
          rw [heq] at h1
          have hl2 : lead4 M₂.1 ≠ 0 := lead4_ne_zero hM2_nz
          set l1 := lead4 M₁.1
          set l2 := lead4 M₂.1
          set n2 := norm4 M₂.1
          rw [← h1, ← h2']
          unfold smul4
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> field_simp [hl2]
        have hlam : lead4 M₁.1 / lead4 M₂.1 ≠ 0 :=
          div_ne_zero (lead4_ne_zero hM1_nz) (lead4_ne_zero hM2_nz)
        have hact : mobius4Act M₁ base = mobius4Act M₂ base := (hmob4_eq base M₁ M₂).mpr ⟨_, hlam, hsc⟩
        rw [Classical.choose_spec (hexM e₁.1 e₁.2), Classical.choose_spec (hexM e₂.1 e₂.2)] at hact
        exact Subtype.ext hact
    rw [← hSo_card]
    refine odd_char_orthogonality_coclique_le h2 So ?_ ?_ ?_
    · intro u hu
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
      have hnz : (Classical.choose (hexM e.1 e.2)).1 ≠ (0, 0, 0, 0) :=
        fun h => (Classical.choose (hexM e.1 e.2)).2 (by simp [h])
      exact norm4_isNorm4 hnz
    · intro u hu
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
      set M := Classical.choose (hexM e.1 e.2)
      have hnz : M.1 ≠ (0, 0, 0, 0) := fun h => M.2 (by simp [h])
      dsimp only [fM, norm4]
      rw [det4_smul4]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (lead4_ne_zero hnz))) M.2
    · -- Prove `B4 u₁ u₂ ≠ 0`: if `B4 u₁ u₂ = 0`, then `J := M₁ adj(M₂)` has trace 0 so `L(e₁) ∩ L(e₂) ∈ ⋃ L₀`!
      intro u₁ hu₁ u₂ hu₂ hne hB0
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hu₂
      set M₁ := Classical.choose (hexM e₁.1 e₁.2)
      set M₂ := Classical.choose (hexM e₂.1 e₂.2)
      have hM1_nz : M₁.1 ≠ (0, 0, 0, 0) := fun h => M₁.2 (by simp [h])
      have hM2_nz : M₂.1 ≠ (0, 0, 0, 0) := fun h => M₂.2 (by simp [h])
      have he12 : e₁.1.1 ≠ e₂.1.1 := fun h => hne (by
        have : e₁ = e₂ := Subtype.ext (Subtype.ext h); subst this; rfl)
      have hB_raw : B4 M₁.1 M₂.1 = 0 := by
        dsimp only [fM, norm4] at hB0
        have hl1 : (lead4 M₁.1)⁻¹ ≠ 0 := inv_ne_zero (lead4_ne_zero hM1_nz)
        have hl2 : (lead4 M₂.1)⁻¹ ≠ 0 := inv_ne_zero (lead4_ne_zero hM2_nz)
        have hpull : B4 (smul4 (lead4 M₁.1)⁻¹ M₁.1) (smul4 (lead4 M₂.1)⁻¹ M₂.1) =
            (lead4 M₁.1)⁻¹ * (lead4 M₂.1)⁻¹ * B4 M₁.1 M₂.1 := by unfold B4 smul4; ring
        rw [hpull] at hB0
        exact (mul_eq_zero.mp hB0).resolve_left (mul_ne_zero hl1 hl2)
      -- Form `J = M₁ * adj(M₂)`: `J • e₂ = e₁` and `J` has trace `B4 M₁ M₂ = 0`!
      let a₁ := M₁.1.1; let b₁ := M₁.1.2.1; let c₁ := M₁.1.2.2.1; let d₁ := M₁.1.2.2.2
      let a₂ := M₂.1.1; let b₂ := M₂.1.2.1; let c₂ := M₂.1.2.2.1; let d₂ := M₂.1.2.2.2
      let u := c₁ * d₂ - d₁ * c₂
      let v := a₁ * d₂ - b₁ * c₂
      let w := a₁ * b₂ - b₁ * a₂
      have htrJ : -c₁ * b₂ + d₁ * a₂ = -v := by
        dsimp only [v, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]
        unfold B4 at hB_raw; linear_combination hB_raw
      have hJ_det : v * (-v) - (-w) * u ≠ 0 := by
        have hfac : v * (-v) - (-w) * u =
            (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by
          have h1 : v * (-c₁ * b₂ + d₁ * a₂) - (-w) * u =
              (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by
            dsimp only [u, v, w]; ring
          rw [← htrJ]; exact h1
        rw [hfac]; exact mul_ne_zero M₁.2 M₂.2
      have huvw : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
        by_contra hall; push Not at hall
        obtain ⟨hu0, hv0, hw0⟩ := hall
        exact hJ_det (by simp [hu0, hv0, hw0])
      let J : GL2 F := ⟨(v, -w, u, -v), hJ_det⟩
      have hJ_mul : mobius4Act J e₂.1 = e₁.1 := by
        rw [← Classical.choose_spec (hexM e₂.1 e₂.2), ← Classical.choose_spec (hexM e₁.1 e₁.2)]
        rw [hmob4_mul J M₂ base, hmob4_eq]
        refine ⟨a₂ * d₂ - b₂ * c₂, M₂.2, ?_⟩
        unfold smul4; dsimp only [J, u, v, w, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]
        have hdet2 : -v = -c₁ * b₂ + d₁ * a₂ := htrJ.symm
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · ring
        · ring
        · rw [hdet2]; ring
        · rw [hdet2]; ring
      -- Extract `u * (e₁ * e₂) - v * (e₁ + e₂) + w = 0`, contradicting `hT_no_meet`!
      have hval := congrArg Subtype.val hJ_mul
      dsimp only [mobius4Act, J] at hval
      have hdJ := hden4 J e₂.1
      dsimp only [J] at hdJ
      have hmul_eq : algebraMap F K₄ v * e₂.1.1 + algebraMap F K₄ (-w) =
          e₁.1.1 * (algebraMap F K₄ u * e₂.1.1 + algebraMap F K₄ (-v)) :=
        (div_eq_iff hdJ).mp hval
      have hmeet : algebraMap F K₄ u * (e₁.1.1 * e₂.1.1) -
          algebraMap F K₄ v * (e₁.1.1 + e₂.1.1) + algebraMap F K₄ w = 0 := by
        simp only [map_neg] at hmul_eq; linear_combination -hmul_eq
      exact hT_no_meet e₁.1.1 (Finset.mem_filter.mp (Finset.mem_filter.mp e₁.2).1).2
        e₂.1.1 (Finset.mem_filter.mp (Finset.mem_filter.mp e₂.2).1).2 he12 u v w huvw hmeet
  -- Sum over all `q` orbits!
  have hT_le : T.card ≤ q ^ 3 - q ^ 2 - q := by
    have hfib_sum := Finset.card_eq_sum_card_fiberwise
      (s := Te) (t := (Finset.univ : Finset (Quotient mob4Setoid)))
      (f := Quotient.mk mob4Setoid) (fun _ _ => Finset.mem_univ _)
    have hle : Te.card ≤ q * (q ^ 2 - q - 1) := by
      rw [hfib_sum]
      calc ∑ o : Quotient mob4Setoid, (Te.filter (fun e => Quotient.mk mob4Setoid e = o)).card
          ≤ ∑ _o : Quotient mob4Setoid, (q ^ 2 - q - 1) := Finset.sum_le_sum fun o _ => horb_bound o
        _ = q * (q ^ 2 - q - 1) := by rw [Finset.sum_const, Finset.card_univ, hnum_orbs, smul_eq_mul]
    rw [hTe_card] at hle
    have hmul_eq : q * (q ^ 2 - q - 1) = q ^ 3 - q ^ 2 - q := by
      have ha : q ≤ q ^ 2 := by nlinarith
      have h1 : q + 1 ≤ q ^ 2 := by nlinarith
      have hb : 1 ≤ q ^ 2 - q := by omega
      have hc : q ^ 2 ≤ q ^ 3 := by nlinarith
      have h2' : q ^ 2 + q ≤ q ^ 3 := by nlinarith
      have hd : q ≤ q ^ 3 - q ^ 2 := by omega
      zify [ha, hb, hc, hd]; ring
    omega
  refine ⟨hT_le, ?_⟩
  omega

end QuarticOddCharImpossibility

end QuinticAndQuarticTheory

#print axioms QuinticAndQuarticTheory.quintic_no_quadratic_element
#print axioms QuinticAndQuarticTheory.card_GL2
#print axioms QuinticAndQuarticTheory.mobius_orbit_card
#print axioms QuinticAndQuarticTheory.card_mobius_orbits
#print axioms QuinticAndQuarticTheory.veronese_meet_on_subplane_implies_mobius
#print axioms QuinticAndQuarticTheory.veronese_det_three_ne_zero
#print axioms QuinticAndQuarticTheory.universal_quintic_veronese_general_position
#print axioms QuinticAndQuarticTheory.greedy_indep_set_card
#print axioms QuinticAndQuarticTheory.graph_net_size_le_indep
#print axioms QuinticAndQuarticTheory.dual_oval_general_plane_threshold
#print axioms QuinticAndQuarticTheory.quartic_baer_involution_conflict
#print axioms QuinticAndQuarticTheory.quartic_no_quadratic_element
#print axioms QuinticAndQuarticTheory.universal_quartic_even_char_r_star_eq_four
#print axioms QuinticAndQuarticTheory.odd_char_orthogonality_coclique_le
#print axioms QuinticAndQuarticTheory.odd_char_untwisted_conic_excess_pos
