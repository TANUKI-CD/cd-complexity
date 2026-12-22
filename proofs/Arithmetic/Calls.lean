module

public import specs.Arithmetic.Calls
public import proofs.Arithmetic.Frames

/-! Proofs of reusable program-call semantics and costs specified in
`specs/Arithmetic/Calls.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w
variable {R : Type u} {ι : Type v} {ο : Type w}

theorem program_initialization [CommRing R] [DecidableEq ι] [DecidableEq ο] [Fintype ο] :
    Statements.ProgramInitialization (R := R) (ι := ι) (ο := ο) := by
  intro p state
  funext r
  cases r with
  | inl i => exact execute_input p.callConstants p.initialize state i
  | inr s =>
    have h := tabulated_execution p.callConstants Finset.univ.toList
      (id : (ο ⊕ Fin p.workspace) → (ο ⊕ Fin p.workspace))
      (fun _ => (InputOperation.constant none : InputOperation ι (Option (Fin p.constantCount))))
      Function.injective_id state s
    simpa only [Program.initialize, Finset.mem_toList, Finset.mem_univ, ite_true,
      InputOperation.eval, Program.callConstants, Option.elim_none, id_eq, Sum.elim_inr] using h

theorem program_call_body_execution [CommRing R] [DecidableEq ι] [DecidableEq ο] :
    Statements.ProgramCallBodyExecution (R := R) (ι := ι) (ο := ο) := by
  intro p state
  have hs : SafePlacement (Sum.inl : ι → ι ⊕ (ο ⊕ Fin p.workspace)) id := by
    exact ⟨Function.injective_id, by intros; simp⟩
  have h := placed_execution Sum.inl id some hs p.callConstants p.code state
  have hi : placeAddresses (Sum.inl : ι → ι ⊕ (ο ⊕ Fin p.workspace)) id = id := by
    funext i
    cases i <;> rfl
  simpa only [Program.callBody, hi, Function.comp_id, Program.callConstants, Function.comp_def,
    Option.elim_some, id_eq] using h

theorem program_call_correct [CommRing R] [DecidableEq ι] [DecidableEq ο] [Fintype ο] :
    Statements.ProgramCallCorrect (R := R) (ι := ι) (ο := ο) := by
  intro p state o
  dsimp only [Program.callSchedule]
  rw [execute_append, program_initialization, program_call_body_execution]
  simp only [Program.run, Program.prefixState, List.take_length]
  rfl

theorem program_initialization_counts [Fintype ο] :
    Statements.ProgramInitializationCounts (R := R) (ι := ι) (ο := ο) := by
  intro p
  have h := tabulated_counts Finset.univ.toList
    (id : (ο ⊕ Fin p.workspace) → (ο ⊕ Fin p.workspace))
    (fun _ => (InputOperation.constant none : InputOperation ι (Option (Fin p.constantCount))))
  constructor
  · simpa [Program.initialize, InputOperation.cost] using h.1
  · simpa [Program.initialize, InputOperation.variableProducts] using h.2

theorem program_call_counts [Fintype ο] :
    Statements.ProgramCallCounts (R := R) (ι := ι) (ο := ο) := by
  intro p
  have hi := program_initialization_counts p
  have hb := placed_schedule_counts (Sum.inl : ι → ι ⊕ (ο ⊕ Fin p.workspace)) id some p.code
  constructor
  · change Schedule.cost (p.initialize ++ p.callBody) = p.cost
    rw [(schedule_append_counts _ _).1, hi.1, Nat.zero_add]
    exact hb.1
  · change Schedule.variableProducts (p.initialize ++ p.callBody) = p.variableProducts
    rw [(schedule_append_counts _ _).2, hi.2, Nat.zero_add]
    exact hb.2

theorem program_call_body_prefix [CommRing R] [DecidableEq ι] [DecidableEq ο] :
    Statements.ProgramCallBodyPrefix (R := R) (ι := ι) (ο := ο) := by
  intro p state k
  have hs : SafePlacement (Sum.inl : ι → ι ⊕ (ο ⊕ Fin p.workspace)) id :=
    ⟨Function.injective_id, by intros; simp⟩
  have h := placed_execution Sum.inl id some hs p.callConstants (p.code.take k) state
  have hi : placeAddresses (Sum.inl : ι → ι ⊕ (ο ⊕ Fin p.workspace)) id = id := by
    funext i
    cases i <;> rfl
  simpa only [Program.callBody, List.map_take, hi, Function.comp_id, Function.comp_def,
    Program.callConstants, Option.elim_some, id_eq] using h

theorem program_call_prefix [CommRing R] [DecidableEq ι] [DecidableEq ο] [Fintype ο] :
    Statements.ProgramCallPrefix (R := R) (ι := ι) (ο := ο) := by
  intro p state k
  change Schedule.execute p.callConstants ((p.initialize ++ p.callBody).take (p.initialize.length + k)) state = _
  rw [List.take_length_add_append, execute_append, program_initialization, program_call_body_prefix]
  rfl

theorem program_initialization_no_multiply [Fintype ο] :
    Statements.ProgramInitializationNoMultiply (R := R) (ι := ι) (ο := ο) := by
  intro p d a b
  exact schedule_zero_products_no_multiply p.initialize (program_initialization_counts p).2 d a b

end MachineProofs.Arithmetic.Proofs
