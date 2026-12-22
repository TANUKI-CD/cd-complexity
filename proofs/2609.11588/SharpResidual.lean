module

public import specs.«2609.11588».SharpResidual
public import proofs.Arithmetic.EfficientMatrices
public import proofs.Arithmetic.LinearCounts

/-! Proofs of the sharp scalar and mixed program specified in
`specs/2609.11588/SharpResidual.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

theorem sharp_residual_dot_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualDotCorrect (R := R) (κ := κ) := by
  intro pivot weights
  have h := efficient_matrix_program_correct pivot
    (fun _ : Unit => fun i => (Sum.inr (0, i) : SharpResidualTerm κ)) (fun _ : Unit => weights)
  refine ⟨h.1, h.2.2.1, ?_, ?_, ?_, ?_⟩
  · simpa only [sharpResidualDot, Fintype.card_unit, one_mul] using h.2.2.2.1
  · simpa only [sharpResidualDot, Fintype.card_unit, one_mul] using h.2.2.2.2.1
  · simp only [sharpResidualDot, efficientMatrixProgram, assembleProgram, Fintype.card_option,
      Fintype.card_prod, Fintype.card_unit, one_mul]
  · simp only [sharpResidualDot, efficientMatrixProgram, assembleProgram, MatrixRegisters,
      Fintype.card_sum, Fintype.card_unit]
    omega

omit [CommRing R] in
theorem sharp_residual_placements : Statements.SharpResidualPlacements (R := R) (κ := κ) := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · simp [SafePlacement, Function.Injective, sharpResidualProductInputs, sharpResidualProductFrame]
  · simp [SafePlacement, Function.Injective, sharpResidualDotInputs, sharpResidualProductFrame, sharpResidualDotFrame]
  · constructor
    · intro a b h
      exact Sum.inr_injective (Sum.inr_injective h)
    · intro j o he
      rcases j with ⟨side, _ | i⟩ <;> cases side <;>
        simp [sharpResidualFinalInputs, sharpResidualFinalFrame, sharpResidualProductFrame, sharpResidualDotFrame] at he

theorem sharp_residual_products_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualProductsCorrect (R := R) (κ := κ) := by
  intro p constants state t
  have h := placed_array_execution (sharpResidualProductInputs p) (sharpResidualProductFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) (sharp_residual_placements p).1
    constants Finset.univ.toList
    (fun t => (InputOperation.multiply (false, t) (true, t) :
      InputOperation (Bool × SharpResidualTerm κ) (Option (Fin p.constantCount)))) state t
  simpa [sharpResidualProducts, InputOperation.eval, sharpResidualProductInputs] using h

theorem sharp_residual_final_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualFinalCorrect (R := R) (κ := κ) := by
  intro p constants state o
  have h := placed_array_execution (sharpResidualFinalInputs p) (sharpResidualFinalFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) (sharp_residual_placements p).2.2
    constants Finset.univ.toList (sharpResidualFinalRow p) state o
  simpa [sharpResidualFinal] using h

omit [CommRing R] in
theorem sharp_residual_array_counts [Fintype κ] : Statements.SharpResidualArrayCounts (R := R) (κ := κ) := by
  intro p
  have hp := placed_array_counts (sharpResidualProductInputs p) (sharpResidualProductFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList
    (fun t => (InputOperation.multiply (false, t) (true, t) :
      InputOperation (Bool × SharpResidualTerm κ) (Option (Fin p.constantCount))))
  have hpl := placed_array_linear_counts (sharpResidualProductInputs p) (sharpResidualProductFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList
    (fun t => (InputOperation.multiply (false, t) (true, t) :
      InputOperation (Bool × SharpResidualTerm κ) (Option (Fin p.constantCount))))
  have hf := placed_array_counts (sharpResidualFinalInputs p) (sharpResidualFinalFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList (sharpResidualFinalRow p)
  have hfl := placed_array_linear_counts (sharpResidualFinalInputs p) (sharpResidualFinalFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList (sharpResidualFinalRow p)
  have hm (o : SharpResidualIndex κ) : (sharpResidualFinalRow p o).variableProducts = 0 := by cases o <;> rfl
  have ha (o : SharpResidualIndex κ) : (sharpResidualFinalRow p o).additions = 1 := by cases o <;> rfl
  have he (o : SharpResidualIndex κ) : (sharpResidualFinalRow p o).fixedScalarProducts = 0 := by cases o <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sharpResidualProducts, InputOperation.variableProducts, SharpResidualTerm, Nat.add_comm] using hp.2
  · simpa [sharpResidualProducts, InputOperation.additions] using hpl.1
  · simpa [sharpResidualProducts, InputOperation.fixedScalarProducts] using hpl.2
  · simpa [sharpResidualFinal, hm] using hf.2
  · simpa [sharpResidualFinal, ha, SharpResidualIndex, Nat.add_comm] using hfl.1
  · simpa [sharpResidualFinal, he] using hfl.2

theorem sharp_residual_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualScheduleCorrect (R := R) (κ := κ) := by
  intro pivot weights state o
  let p := sharpResidualDot pivot weights
  let s₁ := Schedule.execute p.callConstants (sharpResidualProducts p) state
  let s₂ := Schedule.execute p.callConstants (sharpResidualDotCall p) s₁
  have hp (t : SharpResidualTerm κ) : s₂ (.inr (sharpResidualProductFrame p t)) =
      state (.inl (false, sharpResidualLeft t)) * state (.inl (true, sharpResidualRight t)) := by
    have ho := placed_program_call_outside p (sharpResidualDotInputs p) (sharpResidualDotFrame p) id p.callConstants s₁
      (.inr (sharpResidualProductFrame p t)) (by intro r; simp [sharpResidualProductFrame, sharpResidualDotFrame])
    exact ho.trans (sharp_residual_products_correct p p.callConstants state t)
  have hd : s₂ (.inr (sharpResidualDotFrame p (.inl ()))) =
      ∑ i, weights i * (state (.inl (false, .inr i)) * state (.inl (true, .inr i))) := by
    have hc := placed_program_call_correct p (sharpResidualDotInputs p) (sharpResidualDotFrame p) id
      (sharp_residual_placements p).2.1 p.callConstants rfl s₁ ()
    have hv := congrFun ((sharp_residual_dot_correct pivot weights).1 (fun t => s₁ (sharpResidualDotInputs p t))) ()
    refine (hc.trans hv).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    change weights i * Schedule.execute p.callConstants (sharpResidualProducts p) state
      (.inr (sharpResidualProductFrame p (.inr (0, i)))) = _
    rw [sharp_residual_products_correct]
    simp [sharpResidualLeft, sharpResidualRight]
  rw [sharpResidualSchedule, execute_append, execute_append, sharp_residual_final_correct]
  change (sharpResidualFinalRow p o).eval p.callConstants (fun j => s₂ (sharpResidualFinalInputs p j)) = _
  cases o with
  | inl o =>
    cases o
    simp only [sharpResidualFinalRow, InputOperation.eval, sharpResidualFinalInputs, Bool.false_eq_true, ite_false, ite_true]
    rw [hp, hd]
    rfl
  | inr i =>
    simp only [sharpResidualFinalRow, InputOperation.eval, sharpResidualFinalInputs, Bool.false_eq_true, ite_false, ite_true]
    rw [hp, hp]
    simp [sharpResidualValue, sharpResidualLeft, sharpResidualRight]

theorem sharp_residual_schedule_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualScheduleCounts (R := R) (κ := κ) := by
  intro pivot weights
  let p := sharpResidualDot pivot weights
  have hd := sharp_residual_dot_correct pivot weights
  have ha := sharp_residual_array_counts p
  have hm : (sharpResidualDotCall p).variableProducts = 0 :=
    (placed_program_call_counts p (sharpResidualDotInputs p) (sharpResidualDotFrame p) id).2.trans hd.2.1
  have hl := placed_program_call_linear_counts p (sharpResidualDotInputs p) (sharpResidualDotFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount))
  have hA : (sharpResidualDotCall p).additions = Fintype.card κ - 1 := hl.1.trans hd.2.2.1
  have hE : (sharpResidualDotCall p).fixedScalarProducts = Fintype.card κ := hl.2.trans hd.2.2.2.1
  have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨pivot⟩
  change (sharpResidualSchedule p).variableProducts = _ ∧ (sharpResidualSchedule p).additions = _ ∧
    (sharpResidualSchedule p).fixedScalarProducts = _
  refine ⟨?_, ?_, ?_⟩
  · simp only [sharpResidualSchedule, (schedule_append_counts _ _).2, ha.1, hm, ha.2.2.2.1, Nat.add_zero]
  · simp only [sharpResidualSchedule, (schedule_linear_counts_append _ _).1, ha.2.1, hA, ha.2.2.2.2.1, zero_add]
    omega
  · simp only [sharpResidualSchedule, (schedule_linear_counts_append _ _).2, ha.2.2.1, hE, ha.2.2.2.2.2,
      zero_add, Nat.add_zero]

theorem sharp_residual_schedule_separated [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualScheduleSeparated (R := R) (κ := κ) := by
  intro p hp k d a b hk
  let tail := sharpResidualDotCall p ++ sharpResidualFinal p
  have hm : (sharpResidualDotCall p).variableProducts = 0 :=
    (placed_program_call_counts p (sharpResidualDotInputs p) (sharpResidualDotFrame p) id).2.trans hp
  have htail : tail.variableProducts = 0 := by
    simp only [tail, (schedule_append_counts _ _).2, hm, (sharp_residual_array_counts p).2.2.2.1, zero_add]
  simp only [sharpResidualSchedule, List.append_assoc] at hk
  change (sharpResidualProducts p ++ tail)[k]? = some (.multiply d a b) at hk
  have hlt : k < (sharpResidualProducts p).length := by
    by_contra hn
    rw [List.getElem?_append_right (by omega)] at hk
    exact (schedule_zero_products_no_multiply tail htail d a b (List.mem_of_getElem? hk)).elim
  rw [List.getElem?_append_left hlt] at hk
  have hmem := List.mem_of_getElem? hk
  simp only [sharpResidualProducts, placedArray, tabulateSchedule] at hmem
  obtain ⟨op, hop, he⟩ := List.mem_map.mp hmem
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hop
  subst op
  simp [InputOperation.emit, Instruction.place, placeAddresses, sharpResidualProductInputs] at he
  rcases he with ⟨rfl, rfl, rfl⟩
  refine ⟨LinearMap.proj (sharpResidualLeft t), LinearMap.proj (sharpResidualRight t), ?_⟩
  intro x y
  dsimp only
  rw [execute_input, execute_input]
  exact ⟨rfl, rfl⟩

theorem sharp_residual_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualProgramCorrect (R := R) (κ := κ) := by
  intro pivot weights input
  let p := sharpResidualDot pivot weights
  have h := assemble_program_correct (Fintype.equivFin (SharpResidualRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpResidualSchedule p)
    (fun o => .inr (sharpResidualFinalFrame p o))
  ext o
  exact (congrFun (h input) o).trans (sharp_residual_schedule_correct pivot weights (Sum.elim input (fun _ => 0)) o)

theorem sharp_residual_program_resources [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualProgramResources (R := R) (κ := κ) := by
  intro pivot weights
  let p := sharpResidualDot pivot weights
  have hd := sharp_residual_dot_correct pivot weights
  have hs := sharp_residual_schedule_counts pivot weights
  have hc := assemble_program_counts (Fintype.equivFin (SharpResidualRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpResidualSchedule p)
    (fun o => .inr (sharpResidualFinalFrame p o))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpResidualRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpResidualSchedule p)
    (fun o => .inr (sharpResidualFinalFrame p o))
  have hM : (sharpResidualProgram pivot weights).variableProducts = 3 * Fintype.card κ + 1 := hc.2.1.trans hs.1
  have hA : (sharpResidualProgram pivot weights).additions = 2 * Fintype.card κ := hl.1.trans hs.2.1
  have hE : (sharpResidualProgram pivot weights).fixedScalarProducts = Fintype.card κ := hl.2.trans hs.2.2
  refine ⟨assemble_program_separated (Fintype.equivFin (SharpResidualRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpResidualSchedule p)
    (fun o => .inr (sharpResidualFinalFrame p o)) (sharp_residual_schedule_separated p hd.2.1), hM, hA, hE, ?_, ?_⟩
  · rw [program_cost_parts, hM, hA, hE]
    omega
  · refine hc.2.2.trans ?_
    have hregs : Fintype.card (SharpResidualRegisters p) = 4 * Fintype.card κ + p.workspace + 3 := by
      simp [SharpResidualRegisters, SharpResidualTerm, SharpResidualIndex]
      omega
    have hconstant : p.constantCount = Fintype.card κ + 1 := hd.2.2.2.2.1
    have hwork : p.workspace = Fintype.card κ + 1 := hd.2.2.2.2.2
    rw [Fintype.card_option, Fintype.card_fin, hregs, hconstant, hwork]
    omega

end MachineProofs.CayleyDickson.Proofs
