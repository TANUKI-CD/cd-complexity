module

public import specs.Arithmetic.Counts
public import proofs.Arithmetic.Separation

/-! Proofs of the actual instruction counters specified in
`specs/Arithmetic/Counts.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z v' w' z'

theorem instruction_cost_parts {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.InstructionCostParts (ι := ι) (σ := σ) (χ := χ) := by
  intro op
  cases op <;> rfl

theorem instruction_placed_linear_counts {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} :
    Statements.InstructionPlacedLinearCounts (ι := ι) (σ := σ) (χ := χ) (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients op
  cases op <;> exact ⟨rfl, rfl⟩

theorem schedule_cost_parts {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.ScheduleCostParts (ι := ι) (σ := σ) (χ := χ) := by
  intro code
  unfold Schedule.cost Schedule.variableProducts Schedule.additions Schedule.fixedScalarProducts
  induction code with
  | nil => rfl
  | cons op code ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [instruction_cost_parts op, ih]
    omega

theorem schedule_linear_counts_append {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.ScheduleLinearCountsAppend (ι := ι) (σ := σ) (χ := χ) := by
  intro first second
  constructor <;> simp only [Schedule.additions, Schedule.fixedScalarProducts, List.map_append, List.sum_append]

theorem schedule_placed_linear_counts {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} :
    Statements.SchedulePlacedLinearCounts (ι := ι) (σ := σ) (χ := χ) (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients code
  have hA (op : Instruction ι σ χ) := (instruction_placed_linear_counts inputs work coefficients op).1
  have hE (op : Instruction ι σ χ) := (instruction_placed_linear_counts inputs work coefficients op).2
  constructor <;> simp only [Schedule.additions, Schedule.fixedScalarProducts, List.map_map, Function.comp_def, hA, hE]

theorem program_cost_parts {R : Type u} {ι : Type v} {ο : Type w} :
    Statements.ProgramCostParts (R := R) (ι := ι) (ο := ο) := by
  intro p
  exact schedule_cost_parts p.code

theorem initialization_linear_counts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.InitializationLinearCounts (R := R) (ι := ι) (ο := ο) := by
  intro p
  constructor <;> simp only [Program.initialize, tabulateSchedule, InputOperation.emit, Schedule.additions,
    Schedule.fixedScalarProducts, List.map_map, Function.comp_def, Instruction.additions,
    Instruction.fixedScalarProducts, List.map_const', List.sum_replicate, smul_zero]

theorem program_call_linear_counts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.ProgramCallLinearCounts (R := R) (ι := ι) (ο := ο) := by
  intro p
  have hinit := initialization_linear_counts p
  have hbody := schedule_placed_linear_counts (Sum.inl : ι → ι ⊕ (ο ⊕ Fin p.workspace)) id some p.code
  have hadd := schedule_linear_counts_append p.initialize p.callBody
  refine ⟨?_, ?_⟩
  · change (p.initialize ++ p.callBody).additions = p.additions
    rw [hadd.1, hinit.1, zero_add]
    exact hbody.1
  · change (p.initialize ++ p.callBody).fixedScalarProducts = p.fixedScalarProducts
    rw [hadd.2, hinit.2, zero_add]
    exact hbody.2

theorem placed_program_call_linear_counts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο]
    {ι' : Type v'} {σ' : Type w'} {χ : Type z} :
    Statements.PlacedProgramCallLinearCounts (R := R) (ι := ι) (ο := ο) (ι' := ι') (σ' := σ') (χ := χ) := by
  intro p inputs work coefficients
  have hp := schedule_placed_linear_counts inputs work coefficients p.callSchedule
  have hc := program_call_linear_counts p
  exact ⟨hp.1.trans hc.1, hp.2.trans hc.2⟩

end MachineProofs.Arithmetic.Proofs
