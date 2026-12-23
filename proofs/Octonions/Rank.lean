module

public import proofs.Octonions.LowerBound
public import proofs.Octonions.UpperBound
public import proofs.Octonions.RealDivision
public import proofs.Octonions.DivisionUpperBound
public import Mathlib.SetTheory.Cardinal.Finite

/-! Ordinary tensor-rank bounds for split octonion multiplication and the real division form. -/

set_option autoImplicit false

public section

namespace MachineProofs.Octonions.Proofs

open Arithmetic

universe u
variable {F : Type u} [Field F]

/-- The dyadic formula bounds the split octonion rank by twenty-one. -/
theorem split_rank_le_twenty_one (h : ringChar F ≠ 2) :
    bilinearTensorRank (splitMultiplicationTensor F) ≤ 21 :=
  (split_multiplication_tensor_rank_iff 21).mpr
    (split_has_bilinear_rank_at_most_twenty_one (Ring.two_ne_zero h))

/-- In characteristic different from two the split octonion rank lies between twenty and twenty-one. -/
theorem split_rank_bounds (h : ringChar F ≠ 2) :
    20 ≤ bilinearTensorRank (splitMultiplicationTensor F) ∧
      bilinearTensorRank (splitMultiplicationTensor F) ≤ 21 :=
  ⟨split_rank_ge_twenty h, split_rank_le_twenty_one h⟩

theorem split_rank_twenty_or_twenty_one (h : ringChar F ≠ 2) :
    bilinearTensorRank (splitMultiplicationTensor F) = 20 ∨
      bilinearTensorRank (splitMultiplicationTensor F) = 21 := by
  obtain ⟨hl, hu⟩ := split_rank_bounds h
  omega

/-- A square root of negative one and an admissible parameter give split tensor rank twenty. -/
theorem split_rank_eq_twenty_of_parameter (h : ringChar F ≠ 2) (ι a : F)
    (hι : ι ^ 2 = -1) (ha : a ≠ 0) (hm : a ^ 2 - 1 ≠ 0) (hp : a ^ 2 + 1 ≠ 0) :
    bilinearTensorRank (splitMultiplicationTensor F) = 20 :=
  le_antisymm ((split_multiplication_tensor_rank_iff 20).mpr
    (split_has_bilinear_rank_at_most_twenty_of_parameter ι a (Ring.two_ne_zero h) hι ha hm hp))
    (split_rank_ge_twenty h)

/-- Over an infinite field containing a square root of negative one the split rank is twenty. -/
theorem split_rank_eq_twenty_of_infinite [Infinite F] (h : ringChar F ≠ 2) (ι : F)
    (hι : ι ^ 2 = -1) : bilinearTensorRank (splitMultiplicationTensor F) = 20 :=
  le_antisymm ((split_multiplication_tensor_rank_iff 20).mpr
    (split_has_bilinear_rank_at_most_twenty_of_infinite ι (Ring.two_ne_zero h) hι))
    (split_rank_ge_twenty h)

/-- A finite field with more than five elements and a square root of negative one has split rank twenty. -/
theorem split_rank_eq_twenty_of_finite [Finite F] (h : ringChar F ≠ 2) (ι : F)
    (hι : ι ^ 2 = -1) (hcard : 5 < Nat.card F) :
    bilinearTensorRank (splitMultiplicationTensor F) = 20 :=
  le_antisymm ((split_multiplication_tensor_rank_iff 20).mpr
    (split_has_bilinear_rank_at_most_twenty_of_finite ι (Ring.two_ne_zero h) hι hcard))
    (split_rank_ge_twenty h)

/-- The split rank is twenty over a field with more than five elements and a square root of negative one. -/
theorem split_rank_eq_twenty (h : ringChar F ≠ 2) (hcard : 5 < ENat.card F)
    (hsquare : IsSquare (-1 : F)) : bilinearTensorRank (splitMultiplicationTensor F) = 20 := by
  obtain ⟨ι, hι⟩ := hsquare
  have hi : ι ^ 2 = -1 := by simpa only [pow_two] using hι.symm
  rcases finite_or_infinite F with hF | hF
  · let _ := hF
    let _ := Fintype.ofFinite F
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_eq_nat_card] at hcard
    exact split_rank_eq_twenty_of_finite h ι hi (by exact_mod_cast hcard)
  · let _ := hF
    exact split_rank_eq_twenty_of_infinite h ι hi

/-- The real division octonion multiplication tensor has rank at least twenty. -/
theorem real_division_octonion_rank_ge_twenty :
    20 ≤ bilinearTensorRank (CayleyDickson.multiplicationTensor (fun _ => (-1 : ℝ)) 3) :=
  (split_rank_ge_twenty (F := ℂ) (by rw [ringChar.eq_zero]; decide)).trans
    split_complex_rank_le_real_division_rank

/-- The real division octonion multiplication tensor has rank between twenty and twenty-four. -/
theorem real_division_octonion_rank_bounds :
    20 ≤ bilinearTensorRank (CayleyDickson.multiplicationTensor (fun _ => (-1 : ℝ)) 3) ∧
      bilinearTensorRank (CayleyDickson.multiplicationTensor (fun _ => (-1 : ℝ)) 3) ≤ 24 :=
  ⟨real_division_octonion_rank_ge_twenty, real_division_octonion_rank_le_twenty_four⟩

end MachineProofs.Octonions.Proofs
