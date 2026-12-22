module

public import specs.«2609.11588».PackedRecombination
public import proofs.«2609.11588».SharpRecombination
public import proofs.«2609.11588».PackedCoordinates
public import proofs.«2609.11588».PackedFusion

/-! Proofs of the recursive full-coordinate bridges specified in
`specs/2609.11588/PackedRecombination.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem packed_recombination_bridge : Statements.PackedRecombinationBridge (R := R) := by
  intro n half c b z
  apply halves_ext n
  · funext i
    change unpackSharp n (sharpRecombinationValue half c (Sum.elim b z)) (Fin.cons false i) = _
    rw [(unpack_sharp_coordinates n _).1 i]
    by_cases hi : i = (fun _ => false)
    · simp [hi, Pi.add_apply, left, pair, unpack_sharp_coordinates, insertNonunit]
    · simp [hi, sharpRecombinationValue, Pi.add_apply, left, pair,
        (unpack_sharp_coordinates n b).1 i, insertNonunit]
      ring
  · funext i
    change unpackSharp n (sharpRecombinationValue half c (Sum.elim b z)) (Fin.cons true i) = _
    rw [(unpack_sharp_coordinates n _).2 i]
    by_cases hi : i = (fun _ => false)
    · simp [hi, Pi.add_apply, right, pair, unpack_sharp_coordinates, insertNonunit, sharpRecombinationValue]
    · simp [hi, sharpRecombinationValue, Pi.add_apply, right, pair,
        (unpack_sharp_coordinates n b).2 i, insertNonunit]
      ring

theorem packed_operand_preparation_bridge : Statements.PackedOperandPreparationBridge (R := R) (S := S) := by
  intro model ρ n input sign side
  let x := decodeArray model (fun j => input (side, j))
  funext i
  change insertNonunit n _ i = left (unpackSharp n x) i +
    (if sign then -ρ else ρ) * imaginaryPart (right (unpackSharp n x)) i
  by_cases hi : i = (fun _ => false)
  · subst i
    simp only [insertNonunit, LinearMap.pi_apply, dite_true, LinearMap.zero_apply,
      imaginary_coordinate_formula, ite_true, mul_zero, add_zero]
    change 0 = unpackSharp n x (Fin.cons false (fun _ => false))
    simpa using ((unpack_sharp_coordinates n x).1 (fun _ => false)).symm
  · simp only [insertNonunit, LinearMap.pi_apply, hi, dite_false]
    change decodeArray model ((sharpOperandProgram model ρ).run input) (sign, (side, ⟨i, hi⟩)) = _
    rw [sharp_operand_program_decode]
    change (if sign then x (.inl ⟨i, hi⟩) - ρ * x (.inr (.inr ⟨i, hi⟩))
      else x (.inl ⟨i, hi⟩) + ρ * x (.inr (.inr ⟨i, hi⟩))) = _
    simp only [imaginary_coordinate_formula, hi, ite_false]
    change _ = unpackSharp n x (Fin.cons false i) + (if sign then -ρ else ρ) * unpackSharp n x (Fin.cons true i)
    rw [(unpack_sharp_coordinates n x).1 i, (unpack_sharp_coordinates n x).2 i]
    simp only [hi, dite_false]
    cases sign <;> simp [sub_eq_add_neg, neg_mul]

theorem packed_recombination_program_bridge : Statements.PackedRecombinationProgramBridge (R := R) (S := S) := by
  intro model half c n input
  rw [sharp_recombination_program_decode]
  exact packed_recombination_bridge n (algebraMap R S half) c
    (decodeArray model (fun j => input (.inl j.1, j.2)))
    (fun j => decodeArray model (fun i => input (.inr (j.1, i.1), i.2)) j.2)

end MachineProofs.CayleyDickson.Proofs
