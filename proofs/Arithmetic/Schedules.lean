module

public import specs.Arithmetic.Schedules
public import Mathlib.Tactic

/-! Proofs for the execution, placement, and resource-counting statements
in `specs/Arithmetic/Schedules.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z v' w' z'

variable {R : Type u}
variable {ι : Type v} {σ : Type w} {χ : Type z}
variable {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}

theorem placed_update [DecidableEq ι] [DecidableEq σ] [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') : Statements.PlacedUpdate (R := R) inputs work := by
  intro hsafe state d value
  funext r
  cases r with
  | inl i => simp [Function.comp_apply, placeAddresses, hsafe.2 i d]
  | inr s =>
    by_cases h : s = d
    · subst s; simp [Function.comp_apply, placeAddresses]
    · have hw : work s ≠ work d := fun he => h (hsafe.1 he)
      simp [Function.comp_apply, placeAddresses, h, hw]

theorem placed_step [CommRing R]
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') :
    Statements.PlacedStep (R := R) inputs work coefficients := by
  intro hsafe constants state op
  cases op <;>
    simpa only [Instruction.step, Instruction.place, Function.comp_apply] using
      placed_update inputs work hsafe state _ _

theorem placed_execution [CommRing R]
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') :
    Statements.PlacedExecution (R := R) inputs work coefficients := by
  intro hsafe constants code
  induction code with
  | nil => intro state; rfl
  | cons op code ih =>
    intro state
    change Schedule.execute constants (code.map (Instruction.place inputs work coefficients))
        (Instruction.step constants state (op.place inputs work coefficients)) ∘
          placeAddresses inputs work =
      Schedule.execute (constants ∘ coefficients) code
        (Instruction.step (constants ∘ coefficients) (state ∘ placeAddresses inputs work) op)
    rw [ih, placed_step inputs work coefficients hsafe]

theorem placed_step_outside [CommRing R] [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') :
    Statements.PlacedStepOutside (R := R) inputs work coefficients := by
  intro constants state op r hr
  cases op <;> simp [Instruction.place, Instruction.step, Function.update_of_ne, hr]

theorem placed_execution_outside [CommRing R] [DecidableEq ι'] [DecidableEq σ']
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') :
    Statements.PlacedExecutionOutside (R := R) inputs work coefficients := by
  intro constants code
  induction code with
  | nil => intros; rfl
  | cons op code ih =>
    intro state r hr
    change Schedule.execute constants (code.map (Instruction.place inputs work coefficients))
      (Instruction.step constants state (op.place inputs work coefficients)) r = state r
    rw [ih _ _ hr, placed_step_outside inputs work coefficients constants state op r hr]

theorem execute_append [CommRing R] [DecidableEq ι] [DecidableEq σ] :
    Statements.ExecuteAppend (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants first second state
  exact List.foldl_append

theorem execute_input [CommRing R] [DecidableEq ι] [DecidableEq σ] :
    Statements.ExecuteInput (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants code
  induction code with
  | nil => intros; rfl
  | cons op code ih =>
    intro state i
    change Schedule.execute constants code (Instruction.step constants state op) (.inl i) = _
    rw [ih]
    cases op <;> simp [Instruction.step]

theorem program_prefix_input [CommRing R] [DecidableEq ι] [DecidableEq σ] :
    Statements.ProgramPrefixInput (R := R) (ι := ι) (ο := σ) := by
  intro p input k i
  change Schedule.execute p.constants (p.code.take k) (Sum.elim input (fun _ => 0)) (.inl i) = _
  rw [execute_input]
  rfl

theorem placed_instruction_counts
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') :
    Statements.PlacedInstructionCounts inputs work coefficients := by
  intro op
  cases op <;> exact ⟨rfl, rfl⟩

theorem placed_schedule_counts
    (inputs : ι → ι' ⊕ σ') (work : σ → σ') (coefficients : χ → χ') :
    Statements.PlacedScheduleCounts inputs work coefficients := by
  intro code
  constructor
  · simp only [Schedule.cost, List.map_map, Function.comp_def,
      (fun op => (placed_instruction_counts inputs work coefficients op).1)]
  · simp only [Schedule.variableProducts, List.map_map, Function.comp_def,
      (fun op => (placed_instruction_counts inputs work coefficients op).2)]

theorem schedule_append_counts : Statements.ScheduleAppendCounts (ι := ι) (σ := σ) (χ := χ) := by
  intro first second
  constructor <;> simp [Schedule.cost, Schedule.variableProducts, List.map_append, List.sum_append]

theorem schedule_zero_products_no_multiply :
    Statements.ScheduleZeroProductsNoMultiply (ι := ι) (σ := σ) (χ := χ) := by
  intro code hz d a b hm
  have h := List.sum_eq_zero_iff_forall_eq_nat.mp hz 1
    (List.mem_map.mpr ⟨Instruction.multiply d a b, hm, rfl⟩)
  exact Nat.one_ne_zero h

theorem schedule_zero_products_separated [CommRing R] [DecidableEq ι] [DecidableEq σ] :
    Statements.ScheduleZeroProductsSeparated (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants code hz k d a b hk
  exact (schedule_zero_products_no_multiply code hz d a b (List.mem_of_getElem? hk)).elim

theorem program_zero_products_separated [CommRing R] [DecidableEq ι] [DecidableEq σ] :
    Statements.ProgramZeroProductsSeparated (R := R) (ι := ι) (ο := σ) := by
  intro p hz k d a b hk
  exact (schedule_zero_products_no_multiply p.code hz d a b (List.mem_of_getElem? hk)).elim

end MachineProofs.Arithmetic.Proofs
