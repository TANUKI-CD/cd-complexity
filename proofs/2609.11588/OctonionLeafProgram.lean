module

public import specs.«2609.11588».OctonionLeafProgram
public import proofs.«2609.11588».OctonionReconstruction
public import proofs.Arithmetic.Composition
public import proofs.Arithmetic.FineFrames

/-! Proofs of the complete actual octonion leaf specified in
`specs/2609.11588/OctonionLeafProgram.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem octonion_prepared_cross_program_correct : Statements.OctonionPreparedCrossProgramCorrect := by
  intro input
  have h := compose_program_correct octonionInputProgram octonionCrossProgram input
  change octonionPreparedCrossProgram.run input = octonionCrossProgram.run (octonionInputProgram.run input) at h
  rw [octonion_input_program_correct, octonion_cross_program_correct] at h
  exact h

theorem octonion_prepared_cross_program_counts : Statements.OctonionPreparedCrossProgramCounts := by
  have hi := octonion_input_program_counts
  have hc := octonion_cross_program_counts
  have h := compose_program_counts octonionInputProgram octonionCrossProgram
  have hf := fine_compose_program_counts octonionInputProgram octonionCrossProgram
  have hprep : Fintype.card OctonionPrepared = 70 := by
    simp only [OctonionPrepared, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hcross : Fintype.card OctonionCrossOutput = 26 := by
    simp only [OctonionCrossOutput, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      octonionPreparedCrossProgram.variableProducts = octonionInputProgram.variableProducts + octonionCrossProgram.variableProducts := h.2.1
      _ = 72 := by rw [hi.1, hc.1]
  · calc
      octonionPreparedCrossProgram.additions = octonionInputProgram.additions + octonionCrossProgram.additions := h.2.2.1
      _ = 124 := by rw [hi.2.1, hc.2.1]
  · calc
      octonionPreparedCrossProgram.fineFixedScalarProducts = octonionInputProgram.fineFixedScalarProducts + octonionCrossProgram.fineFixedScalarProducts := hf.2
      _ = 0 := by rw [hi.2.2.1, hc.2.2.1]
  · calc
      octonionPreparedCrossProgram.fineCost = octonionInputProgram.fineCost + octonionCrossProgram.fineCost := hf.1
      _ = 196 := by rw [hi.2.2.2.1, hc.2.2.2.1]
  · calc
      octonionPreparedCrossProgram.auxiliaryStorage = octonionInputProgram.auxiliaryStorage +
          octonionCrossProgram.auxiliaryStorage + Fintype.card OctonionPrepared + Fintype.card OctonionCrossOutput + 2 := h.2.2.2.2
      _ = 299 := by rw [hi.2.2.2.2, hc.2.2.2.2, hprep, hcross]

theorem octonion_leaf_program_correct : Statements.OctonionLeafProgramCorrect := by
  intro input
  have h := compose_program_correct octonionPreparedCrossProgram octonionReconstructionProgram input
  change octonionLeafProgram.run input = octonionReconstructionProgram.run (octonionPreparedCrossProgram.run input) at h
  rw [octonion_prepared_cross_program_correct, octonion_reconstruction_program_correct] at h
  funext o
  calc
    octonionLeafProgram.run input o = octonionReconstructionValue
        (octonionCrossValue (octonionPreparedValue input)) o := congrFun h o
    _ = octonionComponent o.2 (octonionLeaf Complex.I (1 / 2)
        (octonionOperand input false) (octonionOperand input true) o.1) :=
      octonion_reconstruction_leaf_correct input o
    _ = octonionLeafValue input o := by
      rw [← octonion_leaf_formula Complex.I (1 / 2) Complex.I_mul_I (by norm_num)]
      rfl

theorem octonion_leaf_program_alternating : Statements.OctonionLeafProgramAlternating := by
  intro input
  have h := octonion_leaf_program_correct input
  have he : octonionLeafDecoded input = octonionCross (octonionOperand input false) (octonionOperand input true) := by
    funext k
    apply Complex.ext
    · simpa [octonionLeafDecoded, octonionLeafValue, octonionComponent] using congrFun h (k, false)
    · simpa [octonionLeafDecoded, octonionLeafValue, octonionComponent] using congrFun h (k, true)
  rw [he]
  exact (octonion_alternating_formula (1 / 2) (by norm_num) _ _).symm

theorem octonion_leaf_program_counts : Statements.OctonionLeafProgramCounts := by
  have hp := octonion_prepared_cross_program_counts
  have hr := octonion_reconstruction_program_counts
  have h := compose_program_counts octonionPreparedCrossProgram octonionReconstructionProgram
  have hf := fine_compose_program_counts octonionPreparedCrossProgram octonionReconstructionProgram
  have hcross : Fintype.card OctonionCrossOutput = 26 := by
    simp only [OctonionCrossOutput, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hout : Fintype.card OctonionRealOutput = 14 := by
    simp only [OctonionRealOutput, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      octonionLeafProgram.variableProducts = octonionPreparedCrossProgram.variableProducts + octonionReconstructionProgram.variableProducts := h.2.1
      _ = 72 := by rw [hp.1, hr.1]
  · calc
      octonionLeafProgram.additions = octonionPreparedCrossProgram.additions + octonionReconstructionProgram.additions := h.2.2.1
      _ = 156 := by rw [hp.2.1, hr.2.1]
  · calc
      octonionLeafProgram.fineFixedScalarProducts = octonionPreparedCrossProgram.fineFixedScalarProducts + octonionReconstructionProgram.fineFixedScalarProducts := hf.2
      _ = 15 := by rw [hp.2.2.1, hr.2.2.1]
  · calc
      octonionLeafProgram.fineCost = octonionPreparedCrossProgram.fineCost + octonionReconstructionProgram.fineCost := hf.1
      _ = 243 := by rw [hp.2.2.2.1, hr.2.2.2.1]
  · calc
      octonionLeafProgram.auxiliaryStorage = octonionPreparedCrossProgram.auxiliaryStorage +
          octonionReconstructionProgram.auxiliaryStorage + Fintype.card OctonionCrossOutput + Fintype.card OctonionRealOutput + 2 := h.2.2.2.2
      _ = 389 := by rw [hp.2.2.2.2, hr.2.2.2.2, hcross, hout]

theorem octonion_243_evaluation : Statements.Octonion243Evaluation := by
  have h := octonion_leaf_program_counts
  exact ⟨octonionLeafProgram, octonion_leaf_program_correct, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end MachineProofs.CayleyDickson.Proofs
