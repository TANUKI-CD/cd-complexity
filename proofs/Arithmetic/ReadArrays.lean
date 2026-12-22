module

public import specs.Arithmetic.ReadArrays
public import proofs.Arithmetic.FineCounts
public import proofs.Arithmetic.LinearCounts

/-! Proofs of the actual prior-register array stages specified in
`specs/Arithmetic/ReadArrays.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t

theorem input_operation_read_congruence {R : Type u} [CommRing R] {α : Type v} {χ : Type z} :
    Statements.InputOperationReadCongruence (R := R) (α := α) (χ := χ) := by
  intro constants row a b h
  cases row <;> simp only [InputOperation.eval]
  all_goals
    simp only [InputOperation.reads, List.mem_cons, List.not_mem_nil, or_false] at h
    first
    | exact h _ rfl
    | exact congrArg₂ (· + ·) (h _ (Or.inl rfl)) (h _ (Or.inr rfl))
    | exact congrArg₂ (· - ·) (h _ (Or.inl rfl)) (h _ (Or.inr rfl))
    | exact congrArg₂ (· * ·) (h _ (Or.inl rfl)) (h _ (Or.inr rfl))
    | exact congrArg (constants _ * ·) (h _ rfl)

theorem input_operation_step_at {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ] :
    Statements.InputOperationStepAt (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants state row d
  cases row <;> rfl

theorem input_operation_emit_at_counts {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.InputOperationEmitAtCounts (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants row d
  cases row <;> exact ⟨rfl, rfl, rfl⟩

theorem read_array_execution {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq β] :
    Statements.ReadArrayExecution (R := R) (ι := ι) (σ := σ) (χ := χ) (β := β) := by
  intro constants keys destination rows hd hf
  induction keys with
  | nil => intros; rfl
  | cons key keys ih =>
    intro state i
    have htail : ArrayReadsFrozen keys destination rows :=
      fun i r hr j hj => hf i r hr j (List.mem_cons_of_mem _ hj)
    change Schedule.execute constants (readArray keys destination rows)
      (Instruction.step constants state ((rows key).emitAt (destination key))) (.inr (destination i)) = _
    rw [ih htail]
    have heval : (rows i).eval constants
        (Instruction.step constants state ((rows key).emitAt (destination key))) = (rows i).eval constants state := by
      apply input_operation_read_congruence
      intro r hr
      rw [input_operation_step_at]
      exact Function.update_of_ne (hf i r hr key List.mem_cons_self) _ _
    rw [heval]
    by_cases hi : i = key
    · subst i
      by_cases hm : key ∈ keys <;> simp [List.mem_cons, input_operation_step_at, hm]
    · have hdest : destination i ≠ destination key := fun h => hi (hd h)
      by_cases hm : i ∈ keys <;> simp [List.mem_cons, input_operation_step_at, hm, hi, hdest]

theorem read_array_outside {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t} [DecidableEq ι] [DecidableEq σ] :
    Statements.ReadArrayOutside (R := R) (ι := ι) (σ := σ) (χ := χ) (β := β) := by
  intro constants keys destination rows state r hr
  induction keys generalizing state with
  | nil => rfl
  | cons key keys ih =>
    change Schedule.execute constants (readArray keys destination rows)
      (Instruction.step constants state ((rows key).emitAt (destination key))) r = _
    rw [ih _ (fun i hi => hr i (List.mem_cons_of_mem _ hi)), input_operation_step_at]
    exact Function.update_of_ne (hr key List.mem_cons_self) _ _

theorem read_array_counts {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t} :
    Statements.ReadArrayCounts (R := R) (ι := ι) (σ := σ) (χ := χ) (β := β) := by
  intro constants keys destination rows
  have hm (i : β) := (input_operation_emit_at_counts constants (rows i) (destination i)).1
  have ha (i : β) := (input_operation_emit_at_counts constants (rows i) (destination i)).2.1
  have he (i : β) := (input_operation_emit_at_counts constants (rows i) (destination i)).2.2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [readArray, Schedule.variableProducts, Schedule.additions,
    Schedule.fineFixedScalarProducts, List.map_map, Function.comp_def, hm, ha, he]

theorem read_array_model_execution {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} {β : Type t}
    [DecidableEq ι] [DecidableEq σ] [DecidableEq β] :
    Statements.ReadArrayModelExecution (R := R) (ι := ι) (σ := σ) (χ := χ) (β := β) := by
  intro constants keys destination rows hd hf model state hmodel hreads i hi
  rw [read_array_execution constants keys destination rows hd hf, ite_eq_left hi]
  exact (input_operation_read_congruence constants (rows i) state model (hreads i)).trans (hmodel i)

end MachineProofs.Arithmetic.Proofs
