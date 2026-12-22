module

public import specs.«2609.11588».StandardComplexLinear
public import proofs.«2609.11588».StandardBFusion
public import proofs.Arithmetic.StagedArrays

/-! Proofs of the actual complex-node linear stages specified in
`specs/2609.11588/StandardComplexLinear.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe v
variable {κ : Type v}

theorem standard_complex_operand_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexOperandCorrect (κ := κ) := by
  intro input
  have h := tabulate_program_correct 0 (Fin.elim0 : Fin 0 → ℝ) standardComplexOperandRows input
  rw [show standardComplexOperandProgram.run input = _ from h]
  funext ⟨side, sign, i, part⟩
  cases side <;> fin_cases sign <;> cases part <;> rfl

theorem standard_complex_operand_decode [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexOperandDecode (κ := κ) := by
  intro input side sign i
  rw [standard_complex_operand_correct]
  cases side <;> fin_cases sign <;> apply Complex.ext <;>
    simp [pairedInput, standardComplexOperandMap, standardBComplexOperand,
      finTwoEquiv, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

theorem standard_complex_operand_counts [Fintype κ] :
    Statements.StandardComplexOperandCounts (κ := κ) := by
  classical
  have hc := tabulate_program_counts 0 (Fin.elim0 : Fin 0 → ℝ) (standardComplexOperandRows (κ := κ))
  have hl := tabulate_program_linear_counts 0 (Fin.elim0 : Fin 0 → ℝ) (standardComplexOperandRows (κ := κ))
  have hrow (o : StandardComplexOperandOutput κ) : (standardComplexOperandRows o).variableProducts = 0 ∧
      (standardComplexOperandRows o).additions = 1 := by
    simp only [standardComplexOperandRows]
    split_ifs <;> exact ⟨rfl, rfl⟩
  have hm : (standardComplexOperandProgram (κ := κ)).variableProducts = 0 := by
    change (tabulateProgram _ _ _).variableProducts = _
    rw [hc.2.1]
    simp only [fun o => (hrow o).1, Finset.sum_const_zero]
  have ha : (standardComplexOperandProgram (κ := κ)).additions = 8 * Fintype.card κ := by
    change (tabulateProgram _ _ _).additions = _
    rw [hl.1]
    simp only [fun o => (hrow o).2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      StandardComplexOperandOutput, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  have he : (standardComplexOperandProgram (κ := κ)).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun c => Fin.elim0 c)
  have ht := fine_program_counts (standardComplexOperandProgram (κ := κ))
  exact ⟨hm, ha, he, by omega, hc.2.2⟩

theorem standard_complex_recombination_levels :
    Statements.StandardComplexRecombinationLevels (κ := κ) := by
  intro r
  rcases r with r | (r | r) <;> norm_num [standardComplexRecombinationLevel]

theorem standard_complex_recombination_earlier_reads :
    Statements.StandardComplexRecombinationEarlierReads (κ := κ) := by
  intro r s hs
  rcases r with ⟨difference, i⟩ | (o | ⟨o, part⟩)
  · cases difference <;> simp [standardComplexRecombinationRows, InputOperation.reads] at hs
  · simp [standardComplexRecombinationRows, InputOperation.reads] at hs
    subst s
    norm_num [standardComplexRecombinationLevel]
  · rcases o with i | (u | i)
    · simp [standardComplexRecombinationRows, InputOperation.reads] at hs
      subst s
      norm_num [standardComplexRecombinationLevel]
    · simp [standardComplexRecombinationRows, InputOperation.reads] at hs
    · cases part <;> simp [standardComplexRecombinationRows, InputOperation.reads] at hs <;>
        subst s <;> norm_num [standardComplexRecombinationLevel]

theorem standard_complex_recombination_row_models :
    Statements.StandardComplexRecombinationRowModels (κ := κ) := by
  intro input r
  rcases r with ⟨difference, i⟩ | (o | ⟨o, part⟩)
  · cases difference <;> rfl
  · rfl
  · rcases o with i | (u | i)
    · rfl
    · rfl
    · cases part <;> rfl

theorem standard_complex_recombination_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexRecombinationScheduleCorrect (κ := κ) := by
  intro input state hin r
  exact staged_array_correct standardComplexRecombinationConstants standardComplexRecombinationLevel
    standardComplexRecombinationRows standard_complex_recombination_earlier_reads input
    (standardComplexRecombinationModel input) (standard_complex_recombination_row_models input)
    3 standard_complex_recombination_levels state hin r

theorem standard_complex_recombination_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexRecombinationCorrect (κ := κ) := by
  intro input
  funext o
  have h := assemble_program_correct (Fintype.equivFin (StandardComplexRecombinationRegisters κ))
    (Equiv.refl (Fin 1)) standardComplexRecombinationConstants standardComplexRecombinationCode
    (fun o : SharpBIndex κ × Bool => .inr (.inr (.inr o))) input
  rw [show standardComplexRecombinationProgram.run input = _ from h]
  exact standard_complex_recombination_schedule_correct input _ (fun _ => rfl) _

theorem standard_complex_recombination_decode :
    Statements.StandardComplexRecombinationDecode (κ := κ) := by
  intro input o
  rcases o with i | (u | i)
  all_goals
    apply Complex.ext <;>
      norm_num [standardComplexRecombinationValue, standardComplexPairValue, sharpRecombinationValue,
        standardComplexRecombinationDecoded, finTwoEquiv, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

theorem standard_complex_inverse_two_root : Statements.StandardComplexInverseTwoRoot := by
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

theorem standard_complex_recombination_counts [Fintype κ] :
    Statements.StandardComplexRecombinationCounts (κ := κ) := by
  classical
  let A : StandardComplexRecombinationRegisters κ → ℕ
    | .inl _ => 1
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _, _)) => 1
    | .inr (.inr (.inr (.inl _), _)) => 0
    | .inr (.inr (.inr (.inr _), _)) => 1
  let E : StandardComplexRecombinationRegisters κ → ℕ
    | .inr (.inl _) => 1
    | _ => 0
  have hhalf : fineScalarCost (1 / 2 : ℝ) = 1 := by norm_num [fineScalarCost]
  have hrow (r : StandardComplexRecombinationRegisters κ) :
      ((standardComplexRecombinationRows r).emitAt r).variableProducts = 0 ∧
      ((standardComplexRecombinationRows r).emitAt r).additions = A r ∧
      ((standardComplexRecombinationRows r).emitAt r).fineFixedScalarProducts
        standardComplexRecombinationConstants = E r := by
    rcases r with ⟨difference, i⟩ | (o | ⟨o, part⟩)
    · cases difference <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, hhalf⟩
    · rcases o with i | (u | i)
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
      · cases part <;> exact ⟨rfl, rfl, rfl⟩
  have hm : (standardComplexRecombinationCode (κ := κ)).variableProducts = 0 := by
    change ((stagedArray standardComplexRecombinationLevel standardComplexRecombinationRows 3).map
      Instruction.variableProducts).sum = _
    rw [staged_array_counter]
    simp only [standard_complex_recombination_levels, ite_true, fun r => (hrow r).1, Finset.sum_const_zero]
  have ha : (standardComplexRecombinationCode (κ := κ)).additions = 8 * Fintype.card κ := by
    change ((stagedArray standardComplexRecombinationLevel standardComplexRecombinationRows 3).map
      Instruction.additions).sum = _
    rw [staged_array_counter]
    simp only [standard_complex_recombination_levels, ite_true, fun r => (hrow r).2.1]
    simp [StandardComplexRecombinationRegisters, SharpBIndex, Fintype.sum_sum_type,
      Fintype.sum_prod_type, A]
    omega
  have he : (standardComplexRecombinationCode (κ := κ)).fineFixedScalarProducts
      standardComplexRecombinationConstants = 4 * Fintype.card κ := by
    change ((stagedArray standardComplexRecombinationLevel standardComplexRecombinationRows 3).map
      (Instruction.fineFixedScalarProducts standardComplexRecombinationConstants)).sum = _
    rw [staged_array_counter]
    simp only [standard_complex_recombination_levels, ite_true, fun r => (hrow r).2.2]
    simp [StandardComplexRecombinationRegisters, Fintype.sum_sum_type, E]
    omega
  have hc := assemble_program_counts (Fintype.equivFin (StandardComplexRecombinationRegisters κ))
    (Equiv.refl (Fin 1)) standardComplexRecombinationConstants standardComplexRecombinationCode
    (fun o : SharpBIndex κ × Bool => .inr (.inr (.inr o)))
  have hl := assemble_program_linear_counts (Fintype.equivFin (StandardComplexRecombinationRegisters κ))
    (Equiv.refl (Fin 1)) standardComplexRecombinationConstants standardComplexRecombinationCode
    (fun o : SharpBIndex κ × Bool => .inr (.inr (.inr o)))
  have hf := fine_assemble_program_counts (Fintype.equivFin (StandardComplexRecombinationRegisters κ))
    (Equiv.refl (Fin 1)) standardComplexRecombinationConstants standardComplexRecombinationCode
    (fun o : SharpBIndex κ × Bool => .inr (.inr (.inr o)))
  have hpm : (standardComplexRecombinationProgram (κ := κ)).variableProducts = 0 := hc.2.1.trans hm
  have hpa : (standardComplexRecombinationProgram (κ := κ)).additions = 8 * Fintype.card κ := hl.1.trans ha
  have hpe : (standardComplexRecombinationProgram (κ := κ)).fineFixedScalarProducts = 4 * Fintype.card κ := hf.2.trans he
  have ht := fine_program_counts (standardComplexRecombinationProgram (κ := κ))
  refine ⟨hpm, hpa, hpe, by omega, ?_⟩
  calc
    (standardComplexRecombinationProgram (κ := κ)).auxiliaryStorage =
        1 + Fintype.card (StandardComplexRecombinationRegisters κ) := hc.2.2
    _ = 12 * Fintype.card κ + 3 := by
      simp only [StandardComplexRecombinationRegisters, SharpBIndex, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_unit]
      omega

end MachineProofs.CayleyDickson.Proofs
