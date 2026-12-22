module

public import specs.«2609.11588».ProductProgram
public import proofs.«2609.11588».CoordinatePrograms
public import proofs.Arithmetic.Calls

/-! Proofs of concrete bilinear coefficient multiplication and its
counts specified in `specs/2609.11588/ProductProgram.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem coefficient_terms_correct : Statements.CoefficientTermsCorrect (R := R) (S := S) := by
  intro model state i j
  have hs : SafePlacement (coefficientTermInputs model)
      (Sum.inl : (Fin model.dimension × Fin model.dimension) → CoefficientProductRegisters model) := by
    refine ⟨Sum.inl_injective, ?_⟩
    intro a b
    simp [coefficientTermInputs]
  have h := placed_array_execution _ _ id hs (coefficientReconstructionProgram model).callConstants
    Finset.univ.toList
    (fun ij => (InputOperation.multiply (false, ij) (true, ij) :
      InputOperation (Bool × (Fin model.dimension × Fin model.dimension))
        (Option (Fin (coefficientReconstructionProgram model).constantCount)))) state (i, j)
  simpa [coefficientTerms, InputOperation.eval, coefficientTermInputs] using h

theorem coefficient_terms_counts : Statements.CoefficientTermsCounts (R := R) (S := S) := by
  intro model
  have h := placed_array_counts (coefficientTermInputs model)
    (Sum.inl : (Fin model.dimension × Fin model.dimension) → CoefficientProductRegisters model)
    (id : Option (Fin (coefficientReconstructionProgram model).constantCount) → _)
    Finset.univ.toList
    (fun ij => (InputOperation.multiply (false, ij) (true, ij) :
      InputOperation (Bool × (Fin model.dimension × Fin model.dimension))
        (Option (Fin (coefficientReconstructionProgram model).constantCount))))
  constructor
  · simpa [coefficientTerms, InputOperation.cost, Fintype.card_prod, pow_two] using h.1
  · simpa [coefficientTerms, InputOperation.variableProducts, Fintype.card_prod, pow_two] using h.2

theorem coefficient_reconstruction_call_correct :
    Statements.CoefficientReconstructionCallCorrect (R := R) (S := S) := by
  intro model state h
  let p := coefficientReconstructionProgram model
  have hs : SafePlacement
      (fun ij : Fin model.dimension × Fin model.dimension =>
        (Sum.inr (Sum.inl ij) : (Bool × Fin model.dimension) ⊕ CoefficientProductRegisters model))
      (Sum.inr : (Fin model.dimension ⊕ Fin p.workspace) → CoefficientProductRegisters model) := by
    refine ⟨Sum.inr_injective, ?_⟩
    intro a b he
    cases Sum.inr_injective he
  have he := congrFun (placed_execution _ _ id hs p.callConstants p.callSchedule state) (.inr (.inl h))
  rw [Function.comp_id] at he
  have hc := program_call_correct p
    (state ∘ placeAddresses (fun ij => .inr (.inl ij)) Sum.inr) h
  have hm := congrFun ((matrix_program_correct
    (fun h ij => coefficientTable model ij.1 ij.2 h)).1
      (fun ij => state (.inr (.inl ij)))) h
  exact he.trans (hc.trans hm)

theorem coefficient_reconstruction_call_counts :
    Statements.CoefficientReconstructionCallCounts (R := R) (S := S) := by
  intro model
  let p := coefficientReconstructionProgram model
  have hc := placed_schedule_counts
    (fun ij : Fin model.dimension × Fin model.dimension =>
      (Sum.inr (Sum.inl ij) : (Bool × Fin model.dimension) ⊕ CoefficientProductRegisters model))
    (Sum.inr : (Fin model.dimension ⊕ Fin p.workspace) → CoefficientProductRegisters model)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) p.callSchedule
  have hp := program_call_counts p
  have hm := matrix_program_correct (fun (h : Fin model.dimension)
    (ij : Fin model.dimension × Fin model.dimension) => coefficientTable model ij.1 ij.2 h)
  have hd : 2 * Fintype.card (Fin model.dimension) *
      Fintype.card (Fin model.dimension × Fin model.dimension) = 2 * model.dimension ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  exact ⟨hc.1.trans (hp.1.trans (hm.2.1.trans hd)), hc.2.trans (hp.2.trans hm.2.2.1)⟩

theorem coefficient_product_schedule_correct :
    Statements.CoefficientProductScheduleCorrect (R := R) (S := S) := by
  intro model state h
  dsimp only [coefficientProductSchedule]
  rw [execute_append, coefficient_reconstruction_call_correct]
  have ht (ij : Fin model.dimension × Fin model.dimension) :
      Schedule.execute (coefficientReconstructionProgram model).callConstants (coefficientTerms model) state
          (.inr (.inl ij)) = state (.inl (false, ij.1)) * state (.inl (true, ij.2)) :=
    coefficient_terms_correct model state ij.1 ij.2
  simp_rw [ht]
  simp only [coefficientProduct, coefficientLinearCombination, coefficientProducts,
    coefficientTable, mul_comm]

theorem coefficient_product_schedule_counts :
    Statements.CoefficientProductScheduleCounts (R := R) (S := S) := by
  intro model
  constructor
  · simp only [coefficientProductSchedule, (schedule_append_counts _ _).1,
      (coefficient_terms_counts model).1, (coefficient_reconstruction_call_counts model).1]
  · simp only [coefficientProductSchedule, (schedule_append_counts _ _).2,
      (coefficient_terms_counts model).2, (coefficient_reconstruction_call_counts model).2, Nat.add_zero]

theorem coefficient_product_schedule_separated :
    Statements.CoefficientProductScheduleSeparated (R := R) (S := S) := by
  intro model k d a b hk
  have hm := List.mem_of_getElem? hk
  change Instruction.multiply d a b ∈ coefficientTerms model ++ coefficientReconstructionCall model at hm
  rcases List.mem_append.mp hm with ht | hc
  · dsimp only [coefficientTerms, placedArray, tabulateSchedule] at ht
    rcases List.mem_map.mp ht with ⟨op, hop, he⟩
    rcases List.mem_map.mp hop with ⟨ij, _, hi⟩
    subst op
    simp only [InputOperation.emit, Instruction.place, placeAddresses, Sum.elim_inl,
      coefficientTermInputs, Bool.false_eq_true, ite_false, ite_true, id_eq,
      Instruction.multiply.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    refine ⟨LinearMap.proj ij.1, LinearMap.proj ij.2, ?_⟩
    intro x y
    dsimp only
    constructor <;> rw [execute_input] <;> rfl
  · exact (schedule_zero_products_no_multiply _ (coefficient_reconstruction_call_counts model).2
      d a b hc).elim

theorem coefficient_product_program_correct : Statements.CoefficientProductProgramCorrect (R := R) (S := S) := by
  intro model
  have h := assemble_program_correct (Fintype.equivFin (CoefficientProductRegisters model))
    (Fintype.equivFin (Option (Fin (coefficientReconstructionProgram model).constantCount)))
    (coefficientReconstructionProgram model).callConstants (coefficientProductSchedule model)
    (fun h => .inr (.inr (.inl h)))
  have hc := assemble_program_counts (Fintype.equivFin (CoefficientProductRegisters model))
    (Fintype.equivFin (Option (Fin (coefficientReconstructionProgram model).constantCount)))
    (coefficientReconstructionProgram model).callConstants (coefficientProductSchedule model)
    (fun h => .inr (.inr (.inl h)))
  have hs := assemble_program_separated (Fintype.equivFin (CoefficientProductRegisters model))
    (Fintype.equivFin (Option (Fin (coefficientReconstructionProgram model).constantCount)))
    (coefficientReconstructionProgram model).callConstants (coefficientProductSchedule model)
    (fun h => .inr (.inr (.inl h))) (coefficient_product_schedule_separated model)
  have hv : (coefficientProductProgram model).Computes (fun input => coefficientProduct model
      (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    funext h'
    exact (congrFun (h input) h').trans (coefficient_product_schedule_correct model _ h')
  refine ⟨hv, ?_, hs, hc.1.trans (coefficient_product_schedule_counts model).1,
    hc.2.1.trans (coefficient_product_schedule_counts model).2, ?_⟩
  · intro input
    rw [hv input]
    exact decode_product model _ _
  · apply hc.2.2.trans
    simp only [CoefficientProductRegisters, coefficientReconstructionProgram, matrixProgram,
      assembleProgram, MatrixRegisters, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_prod]
    ring

end MachineProofs.CayleyDickson.Proofs
