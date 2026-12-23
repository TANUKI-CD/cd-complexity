module

public import OctonionRank.Sharpness.Scaled
public import OctonionRank.Sharpness.DyadicTable
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The integral form of the 21-term certificate from octonion-rank-certificates.
The factors were multiplied by 4, 1 and 2 respectively. -/
namespace OctonionRank
namespace Sharpness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem dyadic_integer_identity : ∀ i j k : Fin 8,
    ∑ t : Fin 21, dyadicA t i * dyadicB t j * dyadicC t k =
      8 * (zornTensor : Tensor 8 8 8 ℤ) i j k := by decide

end Sharpness

open Sharpness

theorem zorn_rank_le_twenty_one {F : Type*} [Field F] (h₂ : (2 : F) ≠ 0) :
    tensorRank (zornTensor : Tensor 8 8 8 F) ≤ 21 := by
  have he : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num]
    exact pow_ne_zero 3 h₂
  refine of_scaled (Fintype.card_fin 21)
    (fun t i => Int.castRingHom F (dyadicA t i))
    (fun t j => Int.castRingHom F (dyadicB t j))
    (fun t k => Int.castRingHom F (dyadicC t k)) he ?_
  intro i j k
  have h := congrArg (Int.castRingHom F) (dyadic_integer_identity i j k)
  simpa only [map_sum, map_mul, map_ofNat, map_zornTensor (Int.castRingHom F)] using h

end OctonionRank
