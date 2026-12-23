/-
  Challenge.lean: statement of the finite witness claims for Erdős Problem #32.
  Standalone Lean 4 (no Mathlib). Contains definitions and the claims only, no proofs.

  Problem: f(N) is the least |A| over A ⊆ ℕ (including 0) such that every n ∈ [2, N]
  has the form n = p + a with p prime and a ∈ A.

  The claims below are the UPPER side only: each listed witness A covers [2, M].
  They do NOT formalize the lower bounds (that no smaller set covers further),
  which are certified by the exhaustive search programs in this repository.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `isPrime n` is true iff `n ≥ 2` and no `d` with `2 ≤ d < n` divides `n`. -/
def isPrime (n : Nat) : Bool :=
  n ≥ 2 && (List.range n).all (fun d => d < 2 || n % d != 0)

/-- `covered A n` is true iff some shift `a ∈ A` has `n - a` prime (and `a ≤ n`). -/
def covered (A : List Nat) (n : Nat) : Bool :=
  A.any (fun a => a ≤ n && isPrime (n - a))

/-- `covers A M` is true iff every `n` with `2 ≤ n ≤ M` equals `p + a` for a prime `p` and `a ∈ A`. -/
def covers (A : List Nat) (M : Nat) : Bool :=
  (List.range (M + 1)).all (fun n => n < 2 || covered A n)

namespace Erdos32Challenge

/-- Witness with 1 shifts covering [2, 3]. -/
def witness1 : List Nat := [0]

/-- Witness with 2 shifts covering [2, 8]. -/
def witness2 : List Nat := [0, 1]

/-- Witness with 3 shifts covering [2, 14]. -/
def witness3 : List Nat := [0, 1, 7]

/-- Witness with 4 shifts covering [2, 26]. -/
def witness4 : List Nat := [0, 2, 3, 5]

/-- Witness with 5 shifts covering [2, 39]. -/
def witness5 : List Nat := [0, 1, 2, 5, 24]

/-- Witness with 6 shifts covering [2, 94]. -/
def witness6 : List Nat := [0, 2, 3, 4, 5, 7]

/-- Witness with 7 shifts covering [2, 118]. -/
def witness7 : List Nat := [0, 2, 3, 4, 5, 7, 93]

/-- Witness with 8 shifts covering [2, 149]. -/
def witness8 : List Nat := [0, 2, 3, 7, 18, 25, 34, 35]

/-- Witness with 9 shifts covering [2, 179]. -/
def witness9 : List Nat := [0, 2, 3, 10, 15, 18, 19, 35, 82]

/-- Witness with 10 shifts covering [2, 302]. -/
def witness10 : List Nat := [0, 1, 4, 5, 8, 9, 72, 73, 86, 87]

/-- Witness with 11 shifts covering [2, 395]. -/
def witness11 : List Nat := [0, 1, 2, 4, 5, 9, 58, 73, 77, 104, 216]

/-- Witness with 12 shifts covering [2, 534]. -/
def witness12 : List Nat := [0, 1, 2, 5, 6, 8, 9, 55, 59, 63, 64, 166]

/-- Witness with 13 shifts covering [2, 591]. -/
def witness13 : List Nat := [0, 1, 3, 4, 7, 11, 22, 32, 75, 96, 104, 107, 370]

/-- Witness with 14 shifts covering [2, 802]. -/
def witness14 : List Nat := [0, 1, 7, 8, 9, 26, 32, 36, 41, 59, 95, 108, 243, 310]

/-- Witness with 15 shifts covering [2, 958]. -/
def witness15 : List Nat := [0, 1, 2, 8, 9, 10, 16, 17, 63, 79, 174, 175, 333, 341, 532]

/-- Witness with 16 shifts covering [2, 1210]. -/
def witness16 : List Nat := [0, 2, 3, 4, 5, 6, 7, 76, 78, 79, 111, 133, 194, 196, 219, 221]

/-- Each listed witness covers its claimed range. -/
def witnessesCover : Prop :=
  covers witness1 3 = true ∧
  covers witness2 8 = true ∧
  covers witness3 14 = true ∧
  covers witness4 26 = true ∧
  covers witness5 39 = true ∧
  covers witness6 94 = true ∧
  covers witness7 118 = true ∧
  covers witness8 149 = true ∧
  covers witness9 179 = true ∧
  covers witness10 302 = true ∧
  covers witness11 395 = true ∧
  covers witness12 534 = true ∧
  covers witness13 591 = true ∧
  covers witness14 802 = true ∧
  covers witness15 958 = true ∧
  covers witness16 1210 = true

end Erdos32Challenge
