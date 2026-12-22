module

public import specs.Arithmetic.BatchedCalls
public import proofs.Arithmetic.LinearCounts

/-! Proofs of shared-frame batch calls specified in
`specs/Arithmetic/BatchedCalls.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}

omit [CommRing R] in
theorem batch_placements : Statements.BatchPlacements (R := R) (ι := ι) (ο := ο) := by
  intro p β ell
  simp [SafePlacement, Function.Injective, batchCallInputs, batchSaveInputs]

theorem batch_step_correct [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.BatchStepCorrect (R := R) (ι := ι) (ο := ο) := by
  intro p β ell state o
  rw [batchStep, execute_append]
  have hs := placed_array_execution (batchSaveInputs p β) (fun o : ο => (Sum.inl (ell, o) : BatchRegisters p β))
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) (batch_placements p β ell).2
    p.callConstants Finset.univ.toList
    (fun o => (InputOperation.copy o : InputOperation ο (Option (Fin p.constantCount))))
    (Schedule.execute p.callConstants (batchCall p β ell) state) o
  have hc := placed_program_call_correct p (batchCallInputs p β ell)
    (Sum.inr : (ο ⊕ Fin p.workspace) → BatchRegisters p β) id (batch_placements p β ell).1 p.callConstants rfl state o
  have hsave : Schedule.execute p.callConstants (batchSave p β ell)
      (Schedule.execute p.callConstants (batchCall p β ell) state) (.inr (.inl (ell, o))) =
      Schedule.execute p.callConstants (batchCall p β ell) state (.inr (.inr (.inl o))) := by
    simpa [batchSave, batchSaveInputs, InputOperation.eval] using hs
  exact hsave.trans hc

theorem batch_step_other_saved [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.BatchStepOtherSaved (R := R) (ι := ι) (ο := ο) := by
  intro p β ell ell' hne state o
  rw [batchStep, execute_append]
  have hs := placed_array_outside (batchSaveInputs p β) (fun o : ο => (Sum.inl (ell, o) : BatchRegisters p β))
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) p.callConstants Finset.univ.toList
    (fun o => (InputOperation.copy o : InputOperation ο (Option (Fin p.constantCount))))
    (Schedule.execute p.callConstants (batchCall p β ell) state) (.inr (.inl (ell', o)))
    (by intro o' he; exact hne (congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective he))))
  refine hs.trans ?_
  exact placed_program_call_outside p (batchCallInputs p β ell)
    (Sum.inr : (ο ⊕ Fin p.workspace) → BatchRegisters p β) id p.callConstants state (.inr (.inl (ell', o)))
    (by intro r he; cases Sum.inr_injective he)

theorem batch_schedule_correct [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.BatchScheduleCorrect (R := R) (ι := ι) (ο := ο) := by
  intro p β keys
  induction keys with
  | nil => intros; simp [batchSchedule, Schedule.execute]
  | cons key keys ih =>
    intro state ell o
    change Schedule.execute p.callConstants (batchStep p β key ++ batchSchedule p β keys) state _ = _
    rw [execute_append, ih]
    simp only [execute_input]
    by_cases he : ell = key
    · subst ell
      rw [batch_step_correct]
      simp
    · rw [batch_step_other_saved p β key ell he]
      simp [List.mem_cons, he]

omit [CommRing R] in
theorem batch_step_counts [Fintype ο] : Statements.BatchStepCounts (R := R) (ι := ι) (ο := ο) := by
  intro p β ell
  have hc := placed_program_call_counts p (batchCallInputs p β ell)
    (Sum.inr : (ο ⊕ Fin p.workspace) → BatchRegisters p β) id
  have hcl := placed_program_call_linear_counts p (batchCallInputs p β ell)
    (Sum.inr : (ο ⊕ Fin p.workspace) → BatchRegisters p β) id
  have hs := placed_array_counts (batchSaveInputs p β) (fun o : ο => (Sum.inl (ell, o) : BatchRegisters p β))
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList
    (fun o => (InputOperation.copy o : InputOperation ο (Option (Fin p.constantCount))))
  have hsl := placed_array_linear_counts (batchSaveInputs p β) (fun o : ο => (Sum.inl (ell, o) : BatchRegisters p β))
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList
    (fun o => (InputOperation.copy o : InputOperation ο (Option (Fin p.constantCount))))
  have hsC : (batchSave p β ell).cost = 0 := by simpa [batchSave, InputOperation.cost] using hs.1
  have hsM : (batchSave p β ell).variableProducts = 0 := by simpa [batchSave, InputOperation.variableProducts] using hs.2
  have hsA : (batchSave p β ell).additions = 0 := by simpa [batchSave, InputOperation.additions] using hsl.1
  have hsE : (batchSave p β ell).fixedScalarProducts = 0 := by simpa [batchSave, InputOperation.fixedScalarProducts] using hsl.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [batchStep, (schedule_append_counts _ _).1, hsC, Nat.add_zero, batchCall] using hc.1
  · simpa only [batchStep, (schedule_append_counts _ _).2, hsM, Nat.add_zero, batchCall] using hc.2
  · simpa only [batchStep, (schedule_linear_counts_append _ _).1, hsA, Nat.add_zero, batchCall] using hcl.1
  · simpa only [batchStep, (schedule_linear_counts_append _ _).2, hsE, Nat.add_zero, batchCall] using hcl.2

omit [CommRing R] in
theorem batch_schedule_counts [Fintype ο] : Statements.BatchScheduleCounts (R := R) (ι := ι) (ο := ο) := by
  intro p β keys
  induction keys with
  | nil => simp [batchSchedule, Schedule.cost, Schedule.variableProducts, Schedule.additions, Schedule.fixedScalarProducts]
  | cons key keys ih =>
    change Schedule.cost (batchStep p β key ++ batchSchedule p β keys) = _ ∧
      Schedule.variableProducts (batchStep p β key ++ batchSchedule p β keys) = _ ∧
      Schedule.additions (batchStep p β key ++ batchSchedule p β keys) = _ ∧
      Schedule.fixedScalarProducts (batchStep p β key ++ batchSchedule p β keys) = _
    have h := batch_step_counts p β key
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(schedule_append_counts _ _).1, h.1, ih.1]; simp [Nat.succ_mul, Nat.add_comm]
    · rw [(schedule_append_counts _ _).2, h.2.1, ih.2.1]; simp [Nat.succ_mul, Nat.add_comm]
    · rw [(schedule_linear_counts_append _ _).1, h.2.2.1, ih.2.2.1]; simp [Nat.succ_mul, Nat.add_comm]
    · rw [(schedule_linear_counts_append _ _).2, h.2.2.2, ih.2.2.2]; simp [Nat.succ_mul, Nat.add_comm]

theorem batch_program_correct [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.BatchProgramCorrect (R := R) (ι := ι) (ο := ο) := by
  intro p β input
  have h := assemble_program_correct (Fintype.equivFin (BatchRegisters p β)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (batchSchedule p β Finset.univ.toList) (fun j => .inr (.inl j))
  ext j
  refine (congrFun (h input) j).trans ?_
  have hs := batch_schedule_correct p β Finset.univ.toList (Sum.elim input (fun _ => 0)) j.1 j.2
  simpa using hs

theorem batch_program_counts [Fintype ο] : Statements.BatchProgramCounts (R := R) (ι := ι) (ο := ο) := by
  intro p β
  have hc := assemble_program_counts (Fintype.equivFin (BatchRegisters p β)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (batchSchedule p β Finset.univ.toList) (fun j => .inr (.inl j))
  have hl := assemble_program_linear_counts (Fintype.equivFin (BatchRegisters p β)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (batchSchedule p β Finset.univ.toList) (fun j => .inr (.inl j))
  have hs := batch_schedule_counts p β (Finset.univ.toList : List (Fin β))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [batchProgram, Finset.length_toList, Finset.card_univ, Fintype.card_fin] using hc.1.trans hs.1
  · simpa only [batchProgram, Finset.length_toList, Finset.card_univ, Fintype.card_fin] using hc.2.1.trans hs.2.1
  · simpa only [batchProgram, Finset.length_toList, Finset.card_univ, Fintype.card_fin] using hl.1.trans hs.2.2.1
  · simpa only [batchProgram, Finset.length_toList, Finset.card_univ, Fintype.card_fin] using hl.2.trans hs.2.2.2
  · refine hc.2.2.trans ?_
    simp only [BatchRegisters, Fintype.card_option, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod,
      Program.auxiliaryStorage]
    ring

theorem batch_schedule_separated_from [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.BatchScheduleSeparatedFrom (R := R) (ι := ι) (ο := ο) := by
  intro p hp β keys
  induction keys with
  | nil => intro states _ k d a b hk; simp [batchSchedule] at hk
  | cons ell keys ih =>
    intro states hin
    let A : (Fin β × ι → R) →ₗ[R] (ι → R) := LinearMap.pi (fun i => LinearMap.proj (ell, i))
    have hcall := placed_program_call_separated_from p (batchCallInputs p β ell)
      (Sum.inr : (ο ⊕ Fin p.workspace) → BatchRegisters p β) id hp (batch_placements p β ell).1
      p.callConstants rfl A A states (by
        intro x y i
        constructor
        · exact hin x y false (ell, i)
        · exact hin x y true (ell, i))
    have hsm : (batchSave p β ell).variableProducts = 0 := by
      have h := placed_array_counts (batchSaveInputs p β) (fun o : ο => (Sum.inl (ell, o) : BatchRegisters p β))
        (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList
        (fun o => (InputOperation.copy o : InputOperation ο (Option (Fin p.constantCount))))
      simpa [batchSave, InputOperation.variableProducts] using h.2
    have hstep := separated_from_append p.callConstants (batchCall p β ell) (batchSave p β ell) states hcall
      (separated_from_no_products p.callConstants (batchSave p β ell)
        (fun x y => Schedule.execute p.callConstants (batchCall p β ell) (states x y)) hsm)
    change Schedule.SeparatedFrom p.callConstants (batchStep p β ell ++ batchSchedule p β keys) states
    apply separated_from_append _ _ _ states hstep
    apply ih
    intro x y side j
    rw [execute_input]
    exact hin x y side j

theorem batch_program_separated [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.BatchProgramSeparated (R := R) (ι := ι) (ο := ο) := by
  intro p hp β
  have hs := batch_schedule_separated_from p hp β Finset.univ.toList
    (fun x y => Sum.elim (fun j => if j.1 then y j.2 else x j.2) (fun _ => 0)) (by intros; rfl)
  have hzero := (separated_from_zero p.callConstants (batchSchedule p β Finset.univ.toList)).mpr hs
  exact assemble_program_separated (Fintype.equivFin (BatchRegisters p β)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (batchSchedule p β Finset.univ.toList) (fun j => .inr (.inl j)) hzero

end MachineProofs.Arithmetic.Proofs
