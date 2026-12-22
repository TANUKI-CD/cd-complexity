module

public import specs.«2609.11588».CoordinatePrograms
public import specs.Arithmetic.Calls

/-!
# A concrete bilinear base-ring program for coefficient multiplication

Source: `sources/2609.11588/main.tex`, equation
`eq:coefficient-decomposition` and "Arithmetic in S" in Theorem
`thm:arithmetic`.

The program computes the `d²` products `aᵢbⱼ` once, then calls the
counted fixed matrix program to reconstruct all `d` output coordinates.
The full matrix program, its initialization, frame, and constant pool
are included. The representation section is only used on fixed
generator products. Counts below concern this uniform implementation;
they do not assert optimality of its additions or fixed multiplications.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The fixed multiplication-table reconstruction from the `d²`
previously computed variable products to the `d` coefficient coordinates. -/
noncomputable def coefficientReconstructionProgram (model : CoefficientModel R S) :
    Program R (Fin model.dimension × Fin model.dimension) (Fin model.dimension) :=
  matrixProgram (fun h ij => coefficientTable model ij.1 ij.2 h)

/-- One product array and the reconstruction subroutine's whole
writable frame, including that subroutine's designated output cells. -/
abbrev CoefficientProductRegisters (model : CoefficientModel R S) :=
  (Fin model.dimension × Fin model.dimension) ⊕
    (Fin model.dimension ⊕ Fin (coefficientReconstructionProgram model).workspace)

/-- Each indexed term selects `aᵢ` and `bⱼ` from separate original
input arrays, even when many terms use the same input coordinate. -/
def coefficientTermInputs (model : CoefficientModel R S)
    (j : Bool × (Fin model.dimension × Fin model.dimension)) :
    (Bool × Fin model.dimension) ⊕ CoefficientProductRegisters model :=
  .inl (if j.1 then (true, j.2.2) else (false, j.2.1))

/-- Compute every `aᵢbⱼ` once into the product array. -/
noncomputable def coefficientTerms (model : CoefficientModel R S) :
    Schedule (Bool × Fin model.dimension) (CoefficientProductRegisters model)
      (Option (Fin (coefficientReconstructionProgram model).constantCount)) :=
  placedArray (coefficientTermInputs model) Sum.inl id Finset.univ.toList
    (fun ij => (InputOperation.multiply (false, ij) (true, ij) :
      InputOperation (Bool × (Fin model.dimension × Fin model.dimension))
        (Option (Fin (coefficientReconstructionProgram model).constantCount))))

/-- Initialize and execute the concrete reconstruction program on
the product array, sharing its fixed data without duplicating the pool. -/
noncomputable def coefficientReconstructionCall (model : CoefficientModel R S) :
    Schedule (Bool × Fin model.dimension) (CoefficientProductRegisters model)
      (Option (Fin (coefficientReconstructionProgram model).constantCount)) :=
  (coefficientReconstructionProgram model).callSchedule.map
    (Instruction.place (fun ij => .inr (.inl ij)) Sum.inr id)

/-- The complete two-stage coefficient multiplication schedule. -/
noncomputable def coefficientProductSchedule (model : CoefficientModel R S) :
    Schedule (Bool × Fin model.dimension) (CoefficientProductRegisters model)
      (Option (Fin (coefficientReconstructionProgram model).constantCount)) :=
  coefficientTerms model ++ coefficientReconstructionCall model

/-- The final base-ring arithmetic program for one multiplication
in the represented coefficient algebra. Its fixed pool contains the
entire multiplication table and the shared initialization zeros. -/
noncomputable def coefficientProductProgram (model : CoefficientModel R S) :
    Program R (Bool × Fin model.dimension) (Fin model.dimension) :=
  assembleProgram (Fintype.equivFin (CoefficientProductRegisters model))
    (Fintype.equivFin (Option (Fin (coefficientReconstructionProgram model).constantCount)))
    (coefficientReconstructionProgram model).callConstants (coefficientProductSchedule model)
    (fun h => .inr (.inr (.inl h)))

namespace Statements

/-- The product phase pairs exactly the chosen original coordinates. -/
abbrev CoefficientTermsCorrect : Prop := ∀ (model : CoefficientModel R S)
  (state : ((Bool × Fin model.dimension) ⊕ CoefficientProductRegisters model) → R)
  (i j : Fin model.dimension),
  Schedule.execute (coefficientReconstructionProgram model).callConstants (coefficientTerms model) state
    (.inr (.inl (i, j))) = state (.inl (false, i)) * state (.inl (true, j))

/-- The first stage uses exactly `d²` variable products and no other arithmetic. -/
abbrev CoefficientTermsCounts : Prop := ∀ model : CoefficientModel R S,
  Schedule.cost (coefficientTerms model) = model.dimension ^ 2 ∧
  Schedule.variableProducts (coefficientTerms model) = model.dimension ^ 2

/-- The initialized subroutine applies the fixed multiplication table
to the preceding product array, independently of old child-frame contents. -/
abbrev CoefficientReconstructionCallCorrect : Prop := ∀ (model : CoefficientModel R S)
  (state : ((Bool × Fin model.dimension) ⊕ CoefficientProductRegisters model) → R) (h : Fin model.dimension),
  Schedule.execute (coefficientReconstructionProgram model).callConstants (coefficientReconstructionCall model)
      state (.inr (.inr (.inl h))) =
    ∑ ij : Fin model.dimension × Fin model.dimension,
      coefficientTable model ij.1 ij.2 h * state (.inr (.inl ij))

/-- The matrix call has `2d³` fixed linear operations and no variable products. -/
abbrev CoefficientReconstructionCallCounts : Prop := ∀ model : CoefficientModel R S,
  Schedule.cost (coefficientReconstructionCall model) = 2 * model.dimension ^ 3 ∧
  Schedule.variableProducts (coefficientReconstructionCall model) = 0

/-- The full schedule computes the explicit coordinate multiplication
formula from every old state, with the original two operands read-only. -/
abbrev CoefficientProductScheduleCorrect : Prop := ∀ (model : CoefficientModel R S)
  (state : ((Bool × Fin model.dimension) ⊕ CoefficientProductRegisters model) → R) (h : Fin model.dimension),
  Schedule.execute (coefficientReconstructionProgram model).callConstants (coefficientProductSchedule model)
      state (.inr (.inr (.inl h))) =
    coefficientProduct model (fun i => state (.inl (false, i))) (fun i => state (.inl (true, i))) h

/-- Exact counts for the complete coefficient multiplication schedule. -/
abbrev CoefficientProductScheduleCounts : Prop := ∀ model : CoefficientModel R S,
  Schedule.cost (coefficientProductSchedule model) = model.dimension ^ 2 + 2 * model.dimension ^ 3 ∧
  Schedule.variableProducts (coefficientProductSchedule model) = model.dimension ^ 2

/-- The actual variable products are fixed linear coordinate forms
in the two original operands, as required by `thm:intro-main`. -/
abbrev CoefficientProductScheduleSeparated : Prop := ∀ model : CoefficientModel R S,
  Schedule.SeparatedProducts (coefficientReconstructionProgram model).callConstants
    (coefficientProductSchedule model)

/-- A concrete separated bilinear multiplication formula of size `d²`
in the base ring, with exact arithmetic and fixed-data/workspace counts. -/
abbrev CoefficientProductProgramCorrect : Prop := ∀ model : CoefficientModel R S,
  (coefficientProductProgram model).Computes (fun input => coefficientProduct model
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (∀ input : (Bool × Fin model.dimension) → R,
    coefficientDecode model ((coefficientProductProgram model).run input) =
      coefficientDecode model (fun i => input (false, i)) * coefficientDecode model (fun i => input (true, i))) ∧
  (coefficientProductProgram model).SeparatedProducts ∧
  (coefficientProductProgram model).cost = model.dimension ^ 2 + 2 * model.dimension ^ 3 ∧
  (coefficientProductProgram model).variableProducts = model.dimension ^ 2 ∧
  (coefficientProductProgram model).auxiliaryStorage =
    model.dimension ^ 3 + 2 * model.dimension ^ 2 + 2 * model.dimension + 2

end Statements
end MachineProofs.CayleyDickson
