module

public import specs.Arithmetic.Tabulation
public import proofs.Arithmetic.Schedules

/-! Proofs of the array schedule statements in
`specs/Arithmetic/Tabulation.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t v' w' z'
variable {R : Type u} {ι : Type v} {ο : Type w} {χ : Type z} {β : Type t}
variable {ι' : Type v'} {σ' : Type w'} {χ' : Type z'}

theorem input_operation_step [CommRing R] [DecidableEq ι] [DecidableEq ο] :
    Statements.InputOperationStep (R := R) (ι := ι) (χ := χ) (σ := ο) := by
  intro constants state row d
  cases row <;> rfl

theorem input_operation_counts : Statements.InputOperationCounts (ι := ι) (χ := χ) (σ := ο) := by
  intro row d
  cases row <;> exact ⟨rfl, rfl⟩

theorem input_operation_cost_bound : Statements.InputOperationCostBound (ι := ι) (χ := χ) := by
  intro row
  cases row <;> simp [InputOperation.cost]

theorem tabulated_execution [CommRing R] [DecidableEq ι] [DecidableEq β] [DecidableEq ο] :
    Statements.TabulatedExecution (R := R) (ι := ι) (χ := χ) (β := β) (σ := ο) := by
  intro constants keys destination rows hd
  induction keys with
  | nil => intros; rfl
  | cons key keys ih =>
    intro state i
    change Schedule.execute constants (tabulateSchedule keys destination rows)
        (Instruction.step constants state ((rows key).emit (destination key))) (.inr (destination i)) = _
    rw [ih]
    have hinput : (fun j => Instruction.step constants state
        ((rows key).emit (destination key)) (.inl j)) = fun j => state (.inl j) := by
      funext j
      rw [input_operation_step]
      simp
    rw [hinput]
    by_cases hi : i = key
    · subst i
      by_cases hm : key ∈ keys <;> simp [List.mem_cons, input_operation_step, hm]
    · have hdest : destination i ≠ destination key := fun he => hi (hd he)
      by_cases hm : i ∈ keys <;>
        simp [List.mem_cons, input_operation_step, hm, hi, hdest]

theorem tabulated_counts : Statements.TabulatedCounts (ι := ι) (χ := χ) (β := β) (σ := ο) := by
  intro keys destination rows
  constructor
  · simp only [Schedule.cost, tabulateSchedule, List.map_map, Function.comp_def,
      (fun i => (input_operation_counts (rows i) (destination i)).1)]
  · simp only [Schedule.variableProducts, tabulateSchedule, List.map_map, Function.comp_def,
      (fun i => (input_operation_counts (rows i) (destination i)).2)]

theorem placed_array_execution [CommRing R]
    [DecidableEq ι] [DecidableEq β] [DecidableEq ι'] [DecidableEq σ'] :
    Statements.PlacedArrayExecution (R := R) (ι := ι) (χ := χ) (β := β)
      (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients hs constants keys rows state i
  have h := congrFun (placed_execution inputs work coefficients hs constants
    (tabulateSchedule keys id rows) state) (.inr i)
  have ht := tabulated_execution (constants ∘ coefficients) keys (id : β → β) rows
    Function.injective_id (state ∘ placeAddresses inputs work) i
  exact h.trans ht

theorem placed_array_outside [CommRing R] [DecidableEq ι'] [DecidableEq σ'] :
    Statements.PlacedArrayOutside (R := R) (ι := ι) (χ := χ) (β := β)
      (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients constants keys rows state r hr
  exact placed_execution_outside inputs work coefficients constants
    (tabulateSchedule keys id rows) state r hr

theorem placed_array_counts : Statements.PlacedArrayCounts (ι := ι) (χ := χ) (β := β)
    (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients keys rows
  have hp := placed_schedule_counts inputs work coefficients (tabulateSchedule keys id rows)
  have ht := tabulated_counts keys (id : β → β) rows
  exact ⟨hp.1.trans ht.1, hp.2.trans ht.2⟩

theorem tabulate_program_correct [CommRing R] [DecidableEq ι] [DecidableEq ο] [Fintype ο] :
    Statements.TabulateProgramCorrect (R := R) (ι := ι) (ο := ο) := by
  intro count constants rows input
  funext o
  simp only [Program.run, Program.prefixState, List.take_length]
  change Schedule.execute constants
    (tabulateSchedule Finset.univ.toList (Sum.inl : ο → ο ⊕ Fin 0) rows)
    (Sum.elim input (fun _ => 0)) (.inr (.inl o)) = _
  rw [tabulated_execution constants _ (Sum.inl : ο → ο ⊕ Fin 0) rows Sum.inl_injective]
  simp

theorem tabulate_program_counts [Fintype ο] :
    Statements.TabulateProgramCounts (R := R) (ι := ι) (ο := ο) := by
  intro count constants rows
  have h := tabulated_counts Finset.univ.toList (Sum.inl : ο → ο ⊕ Fin 0) rows
  refine ⟨?_, ?_, rfl⟩
  · simpa only [Program.cost, tabulateProgram, Schedule.cost, Finset.sum_map_toList] using h.1
  · simpa only [Program.variableProducts, tabulateProgram, Schedule.variableProducts,
      Finset.sum_map_toList] using h.2

theorem tabulate_program_separated [CommRing R] [DecidableEq ι] [DecidableEq ο] [Fintype ο] :
    Statements.TabulateProgramSeparated (R := R) (ι := ι) (ο := ο) := by
  intro count constants rows hrows k d a b hop
  have hm := List.mem_of_getElem? hop
  change Instruction.multiply d a b ∈ tabulateSchedule Finset.univ.toList Sum.inl rows at hm
  rcases List.mem_map.mp hm with ⟨o, _, he⟩
  cases hr : rows o with
  | constant c => simp [hr, InputOperation.emit] at he
  | copy i => simp [hr, InputOperation.emit] at he
  | add i j => simp [hr, InputOperation.emit] at he
  | subtract i j => simp [hr, InputOperation.emit] at he
  | scale c i => simp [hr, InputOperation.emit] at he
  | multiply i j =>
    simp only [hr, InputOperation.emit, Instruction.multiply.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    rcases hrows o i j hr with ⟨hi, hj⟩
    refine ⟨LinearMap.proj i.2, LinearMap.proj j.2, ?_⟩
    intro x y
    dsimp only
    rw [program_prefix_input, program_prefix_input]
    simp [hi, hj]

theorem pointwise_programs [CommRing R] [DecidableEq ι] [Fintype ι] :
    Statements.PointwisePrograms (R := R) (ι := ι) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tabulate_program_correct 0 Fin.elim0 (fun i => .add (false, i) (true, i))
  · exact tabulate_program_correct 0 Fin.elim0 (fun i => .subtract (false, i) (true, i))
  · exact tabulate_program_correct 0 Fin.elim0 (fun i => .multiply (false, i) (true, i))
  · apply tabulate_program_separated
    intros; contradiction
  · apply tabulate_program_separated
    intros; contradiction
  · apply tabulate_program_separated
    intro o a b h
    cases h
    exact ⟨rfl, rfl⟩
  · simpa [pointwiseAddProgram, InputOperation.cost] using
      (tabulate_program_counts (R := R) 0 Fin.elim0 (fun i : ι => .add (false, i) (true, i))).1
  · simpa [pointwiseSubtractProgram, InputOperation.cost] using
      (tabulate_program_counts (R := R) 0 Fin.elim0 (fun i : ι => .subtract (false, i) (true, i))).1
  · simpa [pointwiseMultiplyProgram, InputOperation.cost] using
      (tabulate_program_counts (R := R) 0 Fin.elim0 (fun i : ι => .multiply (false, i) (true, i))).1
  · rfl
  · rfl
  · rfl

end MachineProofs.Arithmetic.Proofs
