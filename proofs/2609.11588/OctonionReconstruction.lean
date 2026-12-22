module

public import specs.«2609.11588».OctonionReconstruction
public import proofs.«2609.11588».OctonionCross
public import proofs.Arithmetic.StagedArrays

/-! Proofs of the actual optimized reconstruction specified in
`specs/2609.11588/OctonionReconstruction.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem octonion_reconstruction_levels : Statements.OctonionReconstructionLevels := by
  intro r
  rcases r with k | (k | (k | (j | (b | (k | k)))))
  all_goals
    simp only [octonionReconstructionLevel]
    first | (split_ifs <;> norm_num) | norm_num

theorem octonion_reconstruction_earlier_reads : Statements.OctonionReconstructionEarlierReads := by
  intro r s hs
  rcases r with ⟨j, part⟩ | (⟨j, part⟩ | (⟨j, part⟩ | (j | (part | (⟨part, step⟩ | ⟨j, part⟩)))))
  · fin_cases j <;> simp [octonionReconstructionRows, octonionMidRows, InputOperation.reads,
      octonionRetainedRead] at hs
  · simp [octonionReconstructionRows, InputOperation.reads] at hs
    subst s
    simp [octonionReconstructionLevel, octonionMidRegister]
  · cases part <;> fin_cases j <;>
      simp [octonionReconstructionRows, octonionPrescaleRows, InputOperation.reads] at hs <;>
      aesop (add simp [octonionReconstructionLevel, octonionMidRegister])
  · simp [octonionReconstructionRows, InputOperation.reads, octonionGammaRead] at hs
  · cases part <;>
      simp [octonionReconstructionRows, InputOperation.reads, octonionGammaRead] at hs <;>
      subst s <;> simp [octonionReconstructionLevel, octonionGammaHalfRegister]
  · cases part <;> fin_cases step <;>
      simp [octonionReconstructionRows, InputOperation.reads, octonionGammaRead] at hs <;>
      aesop (add simp [octonionReconstructionLevel, octonionEFRegister,
        octonionHTemporaryRegister, octonionGammaHalfRegister])
  · cases part <;> fin_cases j <;>
      simp [octonionReconstructionRows, octonionOutputRows, InputOperation.reads,
        octonionRetainedRead] at hs <;>
      aesop (add simp [octonionReconstructionLevel, octonionHalfRegister,
        octonionPrescaleRegister, octonionHTemporaryRegister])

theorem octonion_reconstruction_row_models : Statements.OctonionReconstructionRowModels := by
  intro input r
  rcases r with ⟨j, part⟩ | (⟨j, part⟩ | (⟨j, part⟩ | (j | (part | (⟨part, step⟩ | ⟨j, part⟩)))))
  · fin_cases j <;> rfl
  · rfl
  · cases part <;> fin_cases j <;> rfl
  · rfl
  · cases part <;> rfl
  · cases part <;> fin_cases step <;> rfl
  · cases part <;> fin_cases j <;> rfl

theorem octonion_reconstruction_schedule_correct : Statements.OctonionReconstructionScheduleCorrect := by
  intro input state hin r
  exact staged_array_correct octonionReconstructionConstants octonionReconstructionLevel
    octonionReconstructionRows octonion_reconstruction_earlier_reads input (octonionReconstructionModel input)
    (octonion_reconstruction_row_models input) 9 octonion_reconstruction_levels state hin r

theorem octonion_reconstruction_schedule_counts : Statements.OctonionReconstructionScheduleCounts := by
  let A : OctonionReconstructionRegisters → ℕ
    | .inl _ => 1
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 1
    | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr (.inl _)))) => 1
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 1
    | .inr (.inr (.inr (.inr (.inr (.inr (j, _)))))) => if j = 0 ∨ j = 3 ∨ j = 4 then 1 else 0
  have hrow (r : OctonionReconstructionRegisters) :
      ((octonionReconstructionRows r).emitAt r).variableProducts = 0 ∧
      ((octonionReconstructionRows r).emitAt r).additions = A r ∧
      ((octonionReconstructionRows r).emitAt r).fineCost octonionReconstructionConstants = 1 := by
    rcases r with ⟨j, part⟩ | (⟨j, part⟩ | (⟨j, part⟩ | (j | (part | (⟨part, step⟩ | ⟨j, part⟩)))))
    · fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
    · norm_num [octonionReconstructionRows, InputOperation.emitAt, Instruction.variableProducts,
        Instruction.additions, Instruction.fineCost, Instruction.fineFixedScalarProducts,
        octonionReconstructionConstants, fineScalarCost, A]
    · cases part <;> fin_cases j <;> exact ⟨rfl, rfl, rfl⟩
    · norm_num [octonionReconstructionRows, InputOperation.emitAt, Instruction.variableProducts,
        Instruction.additions, Instruction.fineCost, Instruction.fineFixedScalarProducts,
        octonionReconstructionConstants, fineScalarCost, A]
    · cases part <;> exact ⟨rfl, rfl, rfl⟩
    · cases part <;> fin_cases step <;> exact ⟨rfl, rfl, rfl⟩
    · cases part <;> fin_cases j <;>
        norm_num [octonionReconstructionRows, octonionOutputRows, InputOperation.emitAt,
          Instruction.variableProducts, Instruction.additions, Instruction.fineCost,
          Instruction.fineFixedScalarProducts, octonionReconstructionConstants, fineScalarCost, A]
  have hm : octonionReconstructionCode.variableProducts = 0 := by
    change ((stagedArray octonionReconstructionLevel octonionReconstructionRows 9).map Instruction.variableProducts).sum = 0
    rw [staged_array_counter]
    simp only [octonion_reconstruction_levels, ite_true, fun r => (hrow r).1, Finset.sum_const_zero]
  have ha : octonionReconstructionCode.additions = 32 := by
    change ((stagedArray octonionReconstructionLevel octonionReconstructionRows 9).map Instruction.additions).sum = 32
    rw [staged_array_counter]
    simp only [octonion_reconstruction_levels, ite_true, fun r => (hrow r).2.1]
    norm_num [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, A]
    decide
  have ht : octonionReconstructionCode.fineCost octonionReconstructionConstants = 47 := by
    change ((stagedArray octonionReconstructionLevel octonionReconstructionRows 9).map
      (Instruction.fineCost octonionReconstructionConstants)).sum = 47
    rw [staged_array_counter]
    simp only [octonion_reconstruction_levels, ite_true, fun r => (hrow r).2.2,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    simp only [OctonionReconstructionRegisters, OctonionRealOutput, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have he : octonionReconstructionCode.fineFixedScalarProducts octonionReconstructionConstants = 15 := by
    have hp := fine_schedule_cost_parts octonionReconstructionConstants octonionReconstructionCode
    omega
  exact ⟨hm, ha, he, ht⟩

theorem octonion_reconstruction_program_correct : Statements.OctonionReconstructionProgramCorrect := by
  intro input
  funext o
  have h := assemble_program_correct (Fintype.equivFin OctonionReconstructionRegisters) (Equiv.refl (Fin 1))
    octonionReconstructionConstants octonionReconstructionCode octonionReconstructionOutputs input
  rw [show octonionReconstructionProgram.run input = _ from h]
  exact octonion_reconstruction_schedule_correct input _ (fun _ => rfl) _

theorem octonion_reconstruction_program_counts : Statements.OctonionReconstructionProgramCounts := by
  have hs := octonion_reconstruction_schedule_counts
  have hc := assemble_program_counts (Fintype.equivFin OctonionReconstructionRegisters) (Equiv.refl (Fin 1))
    octonionReconstructionConstants octonionReconstructionCode octonionReconstructionOutputs
  have hl := assemble_program_linear_counts (Fintype.equivFin OctonionReconstructionRegisters) (Equiv.refl (Fin 1))
    octonionReconstructionConstants octonionReconstructionCode octonionReconstructionOutputs
  have hf := fine_assemble_program_counts (Fintype.equivFin OctonionReconstructionRegisters) (Equiv.refl (Fin 1))
    octonionReconstructionConstants octonionReconstructionCode octonionReconstructionOutputs
  refine ⟨hc.2.1.trans hs.1, hl.1.trans hs.2.1, hf.2.trans hs.2.2.1, hf.1.trans hs.2.2.2, ?_⟩
  calc
    octonionReconstructionProgram.auxiliaryStorage = 1 + Fintype.card OctonionReconstructionRegisters := hc.2.2
    _ = 48 := by simp only [OctonionReconstructionRegisters, OctonionRealOutput, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

theorem octonion_reconstruction_source_formula : Statements.OctonionReconstructionSourceFormula := by
  intro input ⟨j, part⟩
  cases part <;> fin_cases j <;>
    norm_num [octonionReconstructionValue, octonionMidValue, octonionHalfValue,
      octonionPrescaleValue, octonionGammaHalfValue, octonionEFValue, octonionHTemporaryValue,
      octonionReconstructionFormula, octonionDecodedCross, octonionRetainedComplex,
      octonionGammaComplex, octonionComponent, octonionLeafTranspose, Complex.mul_re, Complex.mul_im] <;> ring

theorem octonion_decoded_cross_correct : Statements.OctonionDecodedCrossCorrect := by
  intro input j
  let data := octonionCrossValue (octonionPreparedValue input)
  have hr := octonion_cross_program_correct (octonionPreparedValue input)
  have hk (i : Fin 10) : octonionRetainedComplex data i = cross3
      (octonionLeafMap Complex.I (octonionKeptKey i).1 (octonionOperand input false))
      (octonionLeafMap Complex.I (octonionKeptKey i).1 (octonionOperand input true)) (octonionKeptKey i).2 := by
    apply Complex.ext
    · have h := octonion_cross_source_correct input i false
      rw [hr] at h
      simpa [octonionRetainedComplex, octonionComponent, data] using h
    · have h := octonion_cross_source_correct input i true
      rw [hr] at h
      simpa [octonionRetainedComplex, octonionComponent, data] using h
  have hg (i : Fin 2) : octonionGammaComplex data i = cross3
      (octonionLeafMap Complex.I (![0, 1] i) (octonionOperand input false))
      (octonionLeafMap Complex.I (![0, 1] i) (octonionOperand input true)) 2 := by
    let q : Fin 4 := ![0, 1] i
    have h0 (side : Bool) : octonionCrossVector (octonionPreparedValue input) side q 0 =
        fun k => (octonionLeafMap Complex.I q (octonionOperand input side) k).re := by
      funext k
      exact octonion_cross_prepared_reads input side q 0 k
    have h1 (side : Bool) : octonionCrossVector (octonionPreparedValue input) side q 1 =
        fun k => (octonionLeafMap Complex.I q (octonionOperand input side) k).im := by
      funext k
      exact octonion_cross_prepared_reads input side q 1 k
    have h2 (side : Bool) : octonionCrossVector (octonionPreparedValue input) side q 2 =
        fun k => (octonionLeafMap Complex.I q (octonionOperand input side) k).re +
          (octonionLeafMap Complex.I q (octonionOperand input side) k).im := by
      funext k
      exact octonion_cross_prepared_reads input side q 2 k
    have hf := octonion_cross_fusion (octonionLeafMap Complex.I q (octonionOperand input false))
      (octonionLeafMap Complex.I q (octonionOperand input true)) 2
    apply Complex.ext
    · change octonionRealCrossValue (octonionPreparedValue input) q 0 2 -
        octonionRealCrossValue (octonionPreparedValue input) q 1 2 = _
      simpa only [octonionRealCrossValue, h0, h1] using hf.1.symm
    · change octonionRealCrossValue (octonionPreparedValue input) q 2 2 -
        octonionRealCrossValue (octonionPreparedValue input) q 0 2 -
        octonionRealCrossValue (octonionPreparedValue input) q 1 2 = _
      simpa only [octonionRealCrossValue, h0, h1, h2] using hf.2.symm
  funext k
  fin_cases j <;> fin_cases k
  · exact hk 0
  · exact hk 1
  · exact hg 0
  · exact hk 2
  · exact hk 3
  · exact hg 1
  · exact hk 4
  · exact hk 5
  · exact hk 6
  · exact hk 7
  · exact hk 8
  · exact hk 9

theorem octonion_reconstruction_leaf_correct : Statements.OctonionReconstructionLeafCorrect := by
  intro input o
  rw [octonion_reconstruction_source_formula]
  simp only [octonionReconstructionFormula, octonionLeaf, octonion_decoded_cross_correct]

end MachineProofs.CayleyDickson.Proofs
