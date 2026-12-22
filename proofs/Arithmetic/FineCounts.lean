module

public import specs.Arithmetic.FineCounts
public import proofs.Arithmetic.Counts

/-! Proofs of the fine arithmetic convention in
`specs/Arithmetic/FineCounts.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z v' w' z'
variable {R : Type u} [CommRing R]

theorem fine_scalar_values : Statements.FineScalarValues (R := R) := by
  classical
  refine ⟨by simp [fineScalarCost], by simp [fineScalarCost], by simp [fineScalarCost], ?_⟩
  intro r h0 h1 hn
  simp [fineScalarCost, h0, h1, hn]

theorem fine_scalar_cost_bound : Statements.FineScalarCostBound (R := R) := by
  intro r
  unfold fineScalarCost
  split_ifs <;> omega

theorem fine_instruction_bounds {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.FineInstructionBounds (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants op
  cases op <;> simp only [Instruction.fineFixedScalarProducts, Instruction.fineCost,
    Instruction.fixedScalarProducts, Instruction.variableProducts, Instruction.additions, Instruction.cost,
    Nat.zero_add, le_refl, and_self]
  exact fine_scalar_cost_bound _

theorem fine_schedule_cost_parts {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.FineScheduleCostParts (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants code
  unfold Schedule.fineCost Schedule.fineFixedScalarProducts Schedule.variableProducts Schedule.additions
  induction code with
  | nil => rfl
  | cons op code ih =>
    simp only [List.map_cons, List.sum_cons, Instruction.fineCost]
    rw [ih]
    omega

theorem fine_schedule_append {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.FineScheduleAppend (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants a b
  constructor <;> simp only [Schedule.fineCost, Schedule.fineFixedScalarProducts, List.map_append, List.sum_append]

theorem fine_instruction_placement {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} :
    Statements.FineInstructionPlacement (R := R) (ι := ι) (σ := σ) (χ := χ)
      (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients constants parent h op
  cases op <;> simp only [Instruction.place, Instruction.fineCost, Instruction.fineFixedScalarProducts,
    Instruction.variableProducts, Instruction.additions, h, and_self]

theorem fine_schedule_placement {ι : Type v} {σ : Type w} {χ : Type z}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} :
    Statements.FineSchedulePlacement (R := R) (ι := ι) (σ := σ) (χ := χ)
      (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients constants parent h code
  have ht (op : Instruction ι σ χ) := (fine_instruction_placement inputs work coefficients constants parent h op).1
  have he (op : Instruction ι σ χ) := (fine_instruction_placement inputs work coefficients constants parent h op).2
  constructor <;> simp only [Schedule.fineCost, Schedule.fineFixedScalarProducts,
    List.map_map, Function.comp_def, ht, he]

theorem fine_schedule_bounds {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.FineScheduleBounds (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants code
  induction code with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons op code ih =>
    have h := fine_instruction_bounds constants op
    constructor
    · exact Nat.add_le_add h.1 ih.1
    · exact Nat.add_le_add h.2 ih.2

theorem fine_program_counts {ι : Type v} {ο : Type w} :
    Statements.FineProgramCounts (R := R) (ι := ι) (ο := ο) := by
  intro p
  exact ⟨fine_schedule_cost_parts p.constants p.code, fine_schedule_bounds p.constants p.code⟩

theorem fine_initialization_counts {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.FineInitializationCounts (R := R) (ι := ι) (ο := ο) := by
  intro p
  constructor <;> simp only [Program.initialize, tabulateSchedule, InputOperation.emit,
    Schedule.fineCost, Schedule.fineFixedScalarProducts, List.map_map, Function.comp_def,
    Instruction.fineCost, Instruction.fineFixedScalarProducts, Instruction.variableProducts,
    Instruction.additions, Nat.zero_add, List.map_const', List.sum_replicate, smul_zero]

theorem fine_call_counts {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.FineCallCounts (R := R) (ι := ι) (ο := ο) := by
  intro p
  have hb := fine_schedule_placement (Sum.inl : ι → ι ⊕ (ο ⊕ Fin p.workspace)) id some
    p.constants p.callConstants (fun _ => rfl) p.code
  have hi := fine_initialization_counts p
  have ha := fine_schedule_append p.callConstants p.initialize p.callBody
  exact ⟨by change (p.initialize ++ p.callBody).fineCost p.callConstants = p.fineCost; rw [ha.1, hi.1, Nat.zero_add]; exact hb.1,
    by change (p.initialize ++ p.callBody).fineFixedScalarProducts p.callConstants = p.fineFixedScalarProducts; rw [ha.2, hi.2, Nat.zero_add]; exact hb.2⟩

theorem fine_sign_change {ι : Type v} {σ : Type w} {χ : Type z}
    [DecidableEq ι] [DecidableEq σ] :
    Statements.FineSignChange (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants state d c a h
  constructor
  · simp only [Instruction.fineCost, Instruction.variableProducts, Instruction.additions,
      Instruction.fineFixedScalarProducts, h, Nat.zero_add, fine_scalar_values.2.2.1]
  · simp only [Instruction.step, h, neg_one_mul]

omit [CommRing R] in
theorem fine_real_halving : Statements.FineRealHalving := by
  change fineScalarCost (1 / 2 : ℝ) = 1
  norm_num [fineScalarCost]

end MachineProofs.Arithmetic.Proofs
