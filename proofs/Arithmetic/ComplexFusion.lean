module

public import specs.Arithmetic.ComplexFusion
public import proofs.Arithmetic.FinePools
public import proofs.Arithmetic.StagedArrays
public import proofs.Arithmetic.LinearCounts

/-! Proofs of the actual three-call linear stages specified in
`specs/Arithmetic/ComplexFusion.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {R : Type u} [CommRing R] {ι : Type v}

theorem complex_fusion_preparation_correct [Fintype ι] [DecidableEq ι] :
    Statements.ComplexFusionPreparationCorrect (R := R) (ι := ι) := by
  intro input
  have h := tabulate_program_correct 0 (Fin.elim0 : Fin 0 → R) complexFusionPreparationRows input
  rw [show (complexFusionPreparationProgram R ι).run input = _ from h]
  funext ⟨side, mode, i⟩
  fin_cases mode <;> rfl

theorem complex_fusion_preparation_linear [Fintype ι] [DecidableEq ι] :
    Statements.ComplexFusionPreparationLinear (R := R) (ι := ι) := by
  intro input
  rw [complex_fusion_preparation_correct input]
  funext ⟨side, mode, i⟩
  cases side <;> fin_cases mode <;> rfl

theorem complex_fusion_preparation_counts [Fintype ι] :
    Statements.ComplexFusionPreparationCounts (R := R) (ι := ι) := by
  classical
  have hc := tabulate_program_counts 0 (Fin.elim0 : Fin 0 → R) (complexFusionPreparationRows (ι := ι))
  have hl := tabulate_program_linear_counts 0 (Fin.elim0 : Fin 0 → R) (complexFusionPreparationRows (ι := ι))
  have hm : (complexFusionPreparationProgram R ι).variableProducts = 0 := by
    rw [show (complexFusionPreparationProgram R ι).variableProducts = _ from hc.2.1]
    have hrow (o : Bool × (Fin 3 × ι)) : (complexFusionPreparationRows o).variableProducts = 0 := by
      rcases o with ⟨side, mode, i⟩
      fin_cases mode <;> rfl
    simp only [hrow, Finset.sum_const_zero]
  have ha : (complexFusionPreparationProgram R ι).additions = 2 * Fintype.card ι := by
    rw [show (complexFusionPreparationProgram R ι).additions = _ from hl.1]
    simp [Fintype.sum_prod_type, Fin.sum_univ_succ, complexFusionPreparationRows,
      InputOperation.additions, two_mul]
  have he : (complexFusionPreparationProgram R ι).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun c => Fin.elim0 c)
  have hp := fine_program_counts (complexFusionPreparationProgram R ι)
  exact ⟨hm, ha, he, by omega, hc.2.2⟩

theorem complex_fusion_reconstruction_levels :
    Statements.ComplexFusionReconstructionLevels (ι := ι) := by
  intro r
  rcases r with ⟨i, part⟩ | i
  · cases part <;> simp [complexFusionReconstructionLevel]
  · simp [complexFusionReconstructionLevel]

theorem complex_fusion_reconstruction_earlier_reads :
    Statements.ComplexFusionReconstructionEarlierReads (ι := ι) := by
  intro r s hs
  rcases r with ⟨i, part⟩ | i
  · cases part
    · simp [complexFusionReconstructionRows, InputOperation.reads] at hs
    · simp [complexFusionReconstructionRows, InputOperation.reads] at hs
      subst s
      simp [complexFusionReconstructionLevel]
  · simp [complexFusionReconstructionRows, InputOperation.reads] at hs

theorem complex_fusion_reconstruction_row_models :
    Statements.ComplexFusionReconstructionRowModels (R := R) (ι := ι) := by
  intro input r
  rcases r with ⟨i, part⟩ | i
  · cases part <;> rfl
  · rfl

theorem complex_fusion_reconstruction_schedule_correct [Fintype ι] [DecidableEq ι] :
    Statements.ComplexFusionReconstructionScheduleCorrect (R := R) (ι := ι) := by
  intro input state hin r
  exact staged_array_correct (Fin.elim0 : Fin 0 → R) complexFusionReconstructionLevel
    complexFusionReconstructionRows complex_fusion_reconstruction_earlier_reads input
    (complexFusionReconstructionModel input) (complex_fusion_reconstruction_row_models input)
    2 complex_fusion_reconstruction_levels state hin r

theorem complex_fusion_reconstruction_correct [Fintype ι] [DecidableEq ι] :
    Statements.ComplexFusionReconstructionCorrect (R := R) (ι := ι) := by
  intro input
  funext o
  have h := assemble_program_correct (Fintype.equivFin (ComplexFusionReconstructionRegisters ι))
    (Equiv.refl (Fin 0)) (Fin.elim0 : Fin 0 → R) complexFusionReconstructionCode
    (fun o : ι × Bool => .inr (.inl o)) input
  rw [show (complexFusionReconstructionProgram R ι).run input = _ from h]
  exact complex_fusion_reconstruction_schedule_correct input _ (fun _ => rfl) _

theorem complex_fusion_reconstruction_counts [Fintype ι] :
    Statements.ComplexFusionReconstructionCounts (R := R) (ι := ι) := by
  classical
  have hrow (r : ComplexFusionReconstructionRegisters ι) :
      ((complexFusionReconstructionRows r).emitAt r).variableProducts = 0 ∧
      ((complexFusionReconstructionRows r).emitAt r).additions = 1 := by
    rcases r with ⟨i, part⟩ | i
    · cases part <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hm : (complexFusionReconstructionCode (ι := ι)).variableProducts = 0 := by
    change ((stagedArray complexFusionReconstructionLevel complexFusionReconstructionRows 2).map
      Instruction.variableProducts).sum = 0
    rw [staged_array_counter]
    simp only [complex_fusion_reconstruction_levels, ite_true, fun r => (hrow r).1, Finset.sum_const_zero]
  have ha : (complexFusionReconstructionCode (ι := ι)).additions = 3 * Fintype.card ι := by
    change ((stagedArray complexFusionReconstructionLevel complexFusionReconstructionRows 2).map
      Instruction.additions).sum = _
    rw [staged_array_counter]
    simp only [complex_fusion_reconstruction_levels, ite_true, fun r => (hrow r).2,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ComplexFusionReconstructionRegisters,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    omega
  have hc := assemble_program_counts (Fintype.equivFin (ComplexFusionReconstructionRegisters ι))
    (Equiv.refl (Fin 0)) (Fin.elim0 : Fin 0 → R) complexFusionReconstructionCode
    (fun o : ι × Bool => .inr (.inl o))
  have hl := assemble_program_linear_counts (Fintype.equivFin (ComplexFusionReconstructionRegisters ι))
    (Equiv.refl (Fin 0)) (Fin.elim0 : Fin 0 → R) complexFusionReconstructionCode
    (fun o : ι × Bool => .inr (.inl o))
  have hpm : (complexFusionReconstructionProgram R ι).variableProducts = 0 := hc.2.1.trans hm
  have hpa : (complexFusionReconstructionProgram R ι).additions = 3 * Fintype.card ι := hl.1.trans ha
  have he : (complexFusionReconstructionProgram R ι).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun c => Fin.elim0 c)
  have hp := fine_program_counts (complexFusionReconstructionProgram R ι)
  refine ⟨hpm, hpa, he, by omega, ?_⟩
  calc
    (complexFusionReconstructionProgram R ι).auxiliaryStorage =
        0 + Fintype.card (ComplexFusionReconstructionRegisters ι) := hc.2.2
    _ = 3 * Fintype.card ι := by
      simp only [ComplexFusionReconstructionRegisters, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_bool, Nat.zero_add]
      omega

end MachineProofs.Arithmetic.Proofs
