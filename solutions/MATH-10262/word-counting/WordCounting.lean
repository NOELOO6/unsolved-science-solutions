import Mathlib.Tactic.Ring

namespace WordCounting

/-- Each gap of the pivot contains a letter pair in one of two orders. -/
def blocks : List Bool → List Bool
  | [] => []
  | b :: bs => b :: (!b) :: blocks bs

/-- Scan adjacent symbols, starting just after the supplied previous symbol. -/
def alternatingFrom (previous : Bool) : List Bool → Bool
  | [] => true
  | b :: bs => (b != previous) && alternatingFrom b bs

/-- Alternation through complete two-letter blocks forces the same
    relative order in every gap. This is the local poset criterion. -/
theorem scan_blocks (previous : Bool) (orders : List Bool) :
    alternatingFrom previous (blocks orders) = orders.all (fun b => b == !previous) := by
  induction orders generalizing previous with
  | nil => simp [alternatingFrom, blocks]
  | cons b bs ih =>
    cases previous <;> cases b <;> simp [alternatingFrom, blocks, ih]

def evaluations (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: es => base^e + evaluations base es

def zeroCount : List ℕ → ℕ
  | [] => 0
  | 0 :: es => 1 + zeroCount es
  | (_+1) :: es => zeroCount es

def higher (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | 0 :: es => higher base es
  | (e+1) :: es => base^e + higher base es

/-- The constant coefficient counts subsets inducing zero edges, while
    every other contribution is divisible by the oracle encoding base. -/
theorem split_evaluations (base : ℕ) (exponents : List ℕ) :
    evaluations base exponents = zeroCount exponents + base * higher base exponents := by
  induction exponents with
  | nil => simp [evaluations, zeroCount, higher]
  | cons e es ih =>
    cases e <;> simp [evaluations, zeroCount, higher, ih, pow_succ] <;> ring

theorem one_query_decode (base : ℕ) (exponents : List ℕ)
    (room : zeroCount exponents < base) :
    evaluations base exponents % base = zeroCount exponents := by
  rw [split_evaluations, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt room]

end WordCounting
