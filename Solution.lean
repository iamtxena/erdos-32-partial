/-
  Solution.lean: kernel-checked proofs of the finite witness claims in Challenge.lean.
  Standalone Lean 4 (no Mathlib). Proofs by `decide`. No `sorry`, no `native_decide`.

  Scope: upper side only (the witnesses cover their ranges). The lower bounds are not
  formalized here.
-/
import Challenge

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Erdos32Solution

open Erdos32Challenge

theorem cover_1 : covers witness1 3 = true := by decide
theorem cover_2 : covers witness2 8 = true := by decide
theorem cover_3 : covers witness3 14 = true := by decide
theorem cover_4 : covers witness4 26 = true := by decide
theorem cover_5 : covers witness5 39 = true := by decide
theorem cover_6 : covers witness6 94 = true := by decide
theorem cover_7 : covers witness7 118 = true := by decide
theorem cover_8 : covers witness8 149 = true := by decide
theorem cover_9 : covers witness9 179 = true := by decide
theorem cover_10 : covers witness10 302 = true := by decide
theorem cover_11 : covers witness11 395 = true := by decide
theorem cover_12 : covers witness12 534 = true := by decide
theorem cover_13 : covers witness13 591 = true := by decide
theorem cover_14 : covers witness14 802 = true := by decide
theorem cover_15 : covers witness15 958 = true := by decide
theorem cover_16 : covers witness16 1210 = true := by decide

theorem witnesses_cover : witnessesCover :=
  ⟨cover_1, cover_2, cover_3, cover_4, cover_5, cover_6, cover_7, cover_8, cover_9, cover_10, cover_11, cover_12, cover_13, cover_14, cover_15, cover_16⟩

/-- Negative control: dropping a shift from the k = 2 witness breaks coverage of [2, 8]. -/
theorem control_k2 : covers [0] 8 = false := by decide

#print axioms cover_1
#print axioms cover_2
#print axioms cover_3
#print axioms cover_4
#print axioms cover_5
#print axioms cover_6
#print axioms cover_7
#print axioms cover_8
#print axioms cover_9
#print axioms cover_10
#print axioms cover_11
#print axioms cover_12
#print axioms cover_13
#print axioms cover_14
#print axioms cover_15
#print axioms cover_16
#print axioms witnesses_cover
#print axioms control_k2

end Erdos32Solution
