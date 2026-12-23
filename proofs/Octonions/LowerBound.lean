module

public import proofs.Octonions.RankBridge
import OctonionRank.RankTwenty.LowerBound

/-! The split octonion multiplication tensor has rank at least twenty away from characteristic two. -/

set_option autoImplicit false

public section

namespace MachineProofs.Octonions.Proofs

open Arithmetic

universe u
variable {F : Type u} [Field F]

/-- Split octonion multiplication has ordinary tensor rank at least twenty. -/
theorem split_rank_ge_twenty (h : ringChar F ≠ 2) :
    20 ≤ bilinearTensorRank (splitMultiplicationTensor F) := by
  rw [split_tensor_rank_eq_zorn]
  exact OctonionRank.zorn_rank_ge_twenty_of_char_ne_two h

/-- Every bilinear formula computing the split product has at least twenty terms. -/
theorem split_multiplication_length (h : ringChar F ≠ 2) {r : ℕ}
    (d : HasBilinearRankAtMost (R := F) (splitMultiply (R := F)) r) : 20 ≤ r :=
  (split_rank_ge_twenty h).trans ((split_multiplication_tensor_rank_iff r).mpr d)

end MachineProofs.Octonions.Proofs
