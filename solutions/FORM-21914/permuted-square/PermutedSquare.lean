import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PermutedSquare

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private def insertDigit (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | x::xs => if v≤x then v::x::xs else x::insertDigit v xs

private def sortDigits : List ℕ → List ℕ
  | [] => []
  | x::xs => insertDigit x (sortDigits xs)

/-- Count unequal outer pairs in the sorted digits. The borrow proof in the
manuscript identifies length minus this count with the digit sum divided by 9. -/
def unequalPairs (digits : List ℕ) : ℕ :=
  let sorted := sortDigits digits
  ((List.range (digits.length / 2)).filter (fun i =>
    sorted[i]?.getD 0 != sorted[digits.length-1-i]?.getD 0)).length

def stepDigits (digits : List ℕ) : ℕ :=
  match digits with
  | [] => 0
  | d :: tail =>
    if tail.all (· == d) then 0
    else 9 * ((d :: tail).length - unequalPairs (d :: tail))

def step (n : ℕ) : ℕ := stepDigits (Nat.digits 10 (n*n))

private theorem fewPairs (ds : List ℕ) : unequalPairs ds ≤ ds.length / 2 := by
  unfold unequalPairs
  exact (List.length_filter_le ..).trans_eq (List.length_range)

private theorem flatValue (d : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, a=d) :
    ∃ k : ℕ, Nat.ofDigits 10 xs = d*k := by
  induction xs with
  | nil => exact ⟨0, by simp [Nat.ofDigits]⟩
  | cons a xs ih =>
    obtain ⟨k,hk⟩ := ih (fun v hv => h v (by simp [hv]))
    have ha := h a (by simp)
    exact ⟨1+10*k, by simp [Nat.ofDigits, ha, hk]; ring⟩

private theorem squareNotFlat (n d k : ℕ) (hn : 0<n) (hd : d<10) :
    n*n ≠ d*(11+100*k) := by
  intro he
  have he100 : (n%100 * (n%100))%100 = 11*d := by
    rw [← Nat.mul_mod, he]
    have he' : d*(11+100*k) = 11*d + (d*k)*100 := by ring
    rw [he']
    simp [Nat.mod_eq_of_lt (by omega : 11*d<100)]
  have residues : ∀ i : Fin 100, ∀ j : Fin 10,
      (i.val*i.val)%100=11*j.val → j.val=0 ∨ j.val=4 := by decide
  have hdigit : d=0 ∨ d=4 := residues ⟨n%100,Nat.mod_lt _ (by decide)⟩ ⟨d,hd⟩ he100
  rcases hdigit with hz|hf
  · subst d; simp_all
  · subst d
    have hex : 4*(11+100*k) = 44+(25*k)*16 := by ring
    have h16 : (n%16 * (n%16))%16 = 12 := by
      rw [← Nat.mul_mod, he, hex]
      simp
    have sq16 : ∀ i : Fin 16, (i.val*i.val)%16 ≠ 12 := by decide
    exact sq16 ⟨n%16,Nat.mod_lt _ (by decide)⟩ h16

theorem lower (n : ℕ) (hn : 10≤n) : 18≤step n := by
  have hl : 2 < (Nat.digits 10 (n*n)).length :=
    (Nat.lt_digits_length_iff (by decide : 1<10) _).2 (by norm_num; nlinarith)
  have hv := Nat.ofDigits_digits 10 (n*n)
  unfold step
  cases hs : Nat.digits 10 (n*n) with
  | nil => simp [hs] at hl
  | cons a xs =>
    cases xs with
    | nil => simp [hs] at hl
    | cons b ys =>
      have ha : a<10 := Nat.digits_lt_base (by decide : 1<10)
        (by rw [hs]; simp)
      have hnflat : ((b::ys).all (· == a)) = false := by
        cases h : ((b::ys).all (· == a)) with
        | false => rfl
        | true =>
          exfalso
          have hall : ∀ v ∈ b::ys, v=a := by
            intro v hv
            exact beq_iff_eq.mp (List.all_eq_true.mp h v hv)
          have hb := hall b (by simp)
          obtain ⟨k,hk⟩ := flatValue a ys (fun v h => hall v (by simp [h]))
          have hval : n*n = a*(11+100*k) := by
            rw [← hv, hs]
            simp [Nat.ofDigits, hb, hk]
            <;> ring
          exact squareNotFlat n a k (by omega) ha hval
      have hh := fewPairs (a::b::ys)
      rw [hs] at hl
      simp only [stepDigits, hnflat, Bool.false_eq_true, if_false]
      omega

private theorem upperDigits (ds : List ℕ) : stepDigits ds ≤ 9 * ds.length := by
  cases ds with
  | nil => decide
  | cons d tail => simp only [stepDigits]; split <;> omega

private theorem expBound (d : ℕ) (hd : 3≤d) : 180*d<10^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem descent (n : ℕ) (hn : 100≤n) : step n < n := by
  let d := (Nat.digits 10 n).length
  have hd : 2<d := (Nat.lt_digits_length_iff (by decide : 1<10) n).2 (by simpa)
  have hbase := Nat.base_pow_length_digits_le 10 n (by decide) (by omega)
  change 10^d ≤ 10*n at hbase
  have hpow : n<10^d := (Nat.digits_length_le_iff (by decide : 1<10) n).1 le_rfl
  have hsq : n*n < 10^(d+d) := by
    rw [pow_add]
    nlinarith
  have hlen := (Nat.digits_length_le_iff (by decide : 1<10) (n*n)).2 hsq
  have hub := upperDigits (Nat.digits 10 (n*n))
  have hex := expBound d hd
  unfold step
  omega

/-- A structurally recursive evaluator for bounded numeral certificates. -/
private def decimalDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | j+1,n => if n=0 then [] else n%10 :: decimalDigits j (n/10)

private theorem decimalDigits_correct (j n : ℕ) (h : n<10^j) :
    decimalDigits j n=Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    have : n=0 := by simpa using h
    simp [this,decimalDigits]
  | succ j ih =>
    by_cases hz : n=0
    · simp [hz,decimalDigits]
    · have hq : n/10<10^j := by rw [pow_succ] at h; omega
      rw [Nat.digits_eq_cons_digits_div (by decide) hz]
      simp [decimalDigits,hz,ih _ hq]

private theorem boundedStep (n : ℕ) (hn : n<100) :
    step n=stepDigits (decimalDigits 4 (n*n)) := by
  unfold step
  rw [decimalDigits_correct]
  norm_num
  nlinarith [show n≤99 by omega, Nat.mul_self_le_mul_self (show n≤99 by omega)]

/-- Reachability by the actual decimal borrow-count digit operation. -/
inductive Reaches : ℕ → Prop where
  | fixed : Reaches 18
  | prev {n} : Reaches (step n) → Reaches n

theorem allReach (n : ℕ) (hn : 10≤n) : Reaches n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlarge : 100≤n
    · exact .prev (ih _ (descent n hlarge) (by have := lower n hn; omega))
    · have small : ∀ i : Fin 100, 10≤i.val →
          stepDigits (decimalDigits 4 (i.val*i.val))=18 ∨
          stepDigits (decimalDigits 4 (i.val*i.val))=27 := by decide
      have e : step n=18 ∨ step n=27 := by
        rw [boundedStep n (by omega)]
        exact small ⟨n,by omega⟩ hn
      rcases e with e|e
      · apply Reaches.prev; rw [e]; exact .fixed
      · apply Reaches.prev; rw [e]; apply Reaches.prev
        have e27 : step 27=18 := by rw [boundedStep _ (by decide)]; decide
        rw [e27]; exact .fixed

theorem fixedPoint : step 18=18 := by rw [boundedStep _ (by decide)]; decide

end PermutedSquare
