module

public import specs.Arithmetic.LinearCounts
public import proofs.Arithmetic.Counts
public import proofs.Arithmetic.Reduction

/-! Proofs of exact array-compiler linear counts specified in
`specs/Arithmetic/LinearCounts.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t v' w' z'

theorem input_operation_linear_counts {ι : Type v} {χ : Type z} {σ : Type w} :
    Statements.InputOperationLinearCounts (ι := ι) (χ := χ) (σ := σ) := by
  intro row d
  cases row <;> exact ⟨rfl, rfl⟩

theorem tabulated_linear_counts {ι : Type v} {χ : Type z} {κ : Type t} {σ : Type w} :
    Statements.TabulatedLinearCounts (ι := ι) (χ := χ) (κ := κ) (σ := σ) := by
  intro keys destination rows
  have hA (k : κ) := (input_operation_linear_counts (rows k) (destination k)).1
  have hE (k : κ) := (input_operation_linear_counts (rows k) (destination k)).2
  constructor <;> simp only [Schedule.additions, Schedule.fixedScalarProducts, tabulateSchedule,
    List.map_map, Function.comp_def, hA, hE]

theorem placed_array_linear_counts {ι : Type v} {χ : Type z} {κ : Type t}
    {ι' : Type v'} {σ' : Type w'} {χ' : Type z'} :
    Statements.PlacedArrayLinearCounts (ι := ι) (χ := χ) (κ := κ) (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients keys rows
  have hp := schedule_placed_linear_counts inputs work coefficients (tabulateSchedule keys id rows)
  have ht := tabulated_linear_counts keys (id : κ → κ) rows
  exact ⟨hp.1.trans ht.1, hp.2.trans ht.2⟩

theorem tabulate_program_linear_counts {R : Type u} {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.TabulateProgramLinearCounts (R := R) (ι := ι) (ο := ο) := by
  intro count constants rows
  have ht := tabulated_linear_counts Finset.univ.toList (Sum.inl : ο → ο ⊕ Fin 0) rows
  constructor
  · simpa only [Program.additions, tabulateProgram, Finset.sum_map_toList] using ht.1
  · simpa only [Program.fixedScalarProducts, tabulateProgram, Finset.sum_map_toList] using ht.2

theorem assemble_program_linear_counts {R : Type u} {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [Fintype ο] {registerCount constantCount : ℕ} :
    Statements.AssembleProgramLinearCounts (R := R) (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients constants code outputs
  have hraw := schedule_placed_linear_counts (Sum.inl : ι → ι ⊕ (ο ⊕ Fin registerCount))
    (fun s : σ => (Sum.inr (registers s) : ο ⊕ Fin registerCount)) coefficients code
  have hcost := (frame_counts registers coefficients code outputs).2.2.1
  have hparts := schedule_cost_parts (copyFrameOutputs registers coefficients outputs)
  have hA : (copyFrameOutputs registers coefficients outputs).additions = 0 := by omega
  have hE : (copyFrameOutputs registers coefficients outputs).fixedScalarProducts = 0 := by omega
  have hadd := schedule_linear_counts_append (placeFrameCode (ο := ο) registers coefficients code)
    (copyFrameOutputs registers coefficients outputs)
  constructor
  · simpa only [Program.additions, assembleProgram, Nat.add_zero] using
      hadd.1.trans (congrArg₂ (fun a b : ℕ => a + b) hraw.1 hA)
  · simpa only [Program.fixedScalarProducts, assembleProgram, Nat.add_zero] using
      hadd.2.trans (congrArg₂ (fun a b : ℕ => a + b) hraw.2 hE)

theorem accumulate_linear_counts {ι : Type v} {σ : Type w} {χ : Type z} {κ : Type t} :
    Statements.AccumulateLinearCounts (ι := ι) (σ := σ) (χ := χ) (κ := κ) := by
  intro keys accumulator terms
  constructor <;> simp only [accumulate, Schedule.additions, Schedule.fixedScalarProducts,
    List.map_map, Function.comp_def, Instruction.additions, Instruction.fixedScalarProducts,
    List.map_const', List.sum_replicate, smul_eq_mul, mul_one, mul_zero]

end MachineProofs.Arithmetic.Proofs
