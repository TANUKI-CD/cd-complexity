module

public import specs.«2609.11588».SharpOneOperands
public import proofs.«2609.11588».UnitCoordinates
public import proofs.«2609.11588».SharpOperands

/-! Proofs of the one-call root's plus-only preparation specified
in `specs/2609.11588/SharpOneOperands.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

theorem sharp_one_operand_vector_coordinates : Statements.SharpOneOperandVectorCoordinates (R := R) (S := S) (κ := κ) := by
  intro model unit ρ x i
  funext h
  by_cases hh : h = unit.index
  · simp [sharpOneOperandVectorMap, unitCoordinates, hh, mul_comm]
  · simp [sharpOneOperandVectorMap, unitCoordinates, hh, mul_comm]

theorem sharp_one_operand_vector_decode : Statements.SharpOneOperandVectorDecode (R := R) (S := S) (κ := κ) := by
  intro model unit ρ x i
  rw [sharp_one_operand_vector_coordinates, decode_add, unit_coordinates_decode, decode_smul, decode_representation]
  simp [Algebra.smul_def, mul_comm]

theorem sharp_one_operand_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneOperandProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model unit ρ input
  rw [sharpOneOperandProgram, (efficient_matrix_program_correct false (sharpOneOperandRead model) (sharpOneOperandMatrix model unit ρ)).1 input]
  funext o
  rcases o with ⟨side, i, h⟩
  by_cases hh : h = unit.index <;> cases side <;>
    simp [sharpOneOperandMatrix, sharpOneOperandRead, sharpOneOperandVectorMap,
      pairedInput, hh, add_comm]

theorem sharp_one_operand_program_decode [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneOperandProgramDecode (R := R) (S := S) (κ := κ) := by
  intro model unit ρ input side i
  rw [sharp_one_operand_program_correct]
  cases side <;> exact sharp_one_operand_vector_decode model unit ρ _ i

theorem sharp_one_operand_program_resources [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneOperandProgramResources (R := R) (S := S) (κ := κ) := by
  intro model unit ρ
  have h := efficient_matrix_program_correct false (sharpOneOperandRead (κ := κ) model) (sharpOneOperandMatrix model unit ρ)
  refine ⟨h.2.2.1, ?_, ?_, ?_⟩
  · simpa only [sharpOneOperandProgram, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.reduceSub, Nat.mul_one, Nat.mul_assoc] using h.2.2.2.1
  · simpa only [sharpOneOperandProgram, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      ← Nat.mul_assoc, Nat.mul_right_comm _ _ 2, Nat.reduceMul] using h.2.2.2.2.1
  · have hs : (sharpOneOperandProgram (κ := κ) model unit ρ).auxiliaryStorage =
        (2 * Fintype.card κ * model.dimension) * 2 + 2 * Fintype.card κ * model.dimension + 2 + 1 := by
      simpa only [sharpOneOperandProgram, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ← Nat.mul_assoc] using h.2.2.2.2.2
    rw [hs]
    ring

theorem sharp_one_operand_source_bounds [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneOperandSourceBounds (R := R) (S := S) (κ := κ) := by
  intro model unit ρ
  have h := sharp_one_operand_program_resources (κ := κ) model unit ρ
  rw [h.2.1, h.2.2.1]
  constructor
  · omega
  · have hd : model.dimension ≤ model.dimension ^ 2 := by nlinarith [model.dimension_pos]
    have hd' : model.dimension ≤ model.dimension ^ 3 := by
      calc
        _ ≤ model.dimension ^ 2 := hd
        _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (model.dimension ^ 2) model.dimension_pos]
    have h₂ := Nat.mul_le_mul_left (2 * Fintype.card κ) hd
    have h₃ := Nat.mul_le_mul_left (2 * Fintype.card κ) hd'
    nlinarith only [h₂, h₃]

end MachineProofs.CayleyDickson.Proofs
