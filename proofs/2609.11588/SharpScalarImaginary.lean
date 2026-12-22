module

public import specs.«2609.11588».SharpScalarImaginary
public import proofs.«2609.11588».SharpResidual

/-! Proofs of the complete sharp reconstruction specified in
`specs/2609.11588/SharpScalarImaginary.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

omit [CommRing R] in
theorem sharp_scalar_imaginary_placements : Statements.SharpScalarImaginaryPlacements (R := R) (κ := κ) := by
  intro p
  simp [SafePlacement, Function.Injective, sharpScalarImaginaryChildInputs, sharpScalarImaginaryChildFrame,
    sharpScalarImaginaryFinalInputs, sharpScalarImaginaryFinalFrame]

omit [CommRing R] in
theorem sharp_scalar_imaginary_final_counts [Fintype κ] :
    Statements.SharpScalarImaginaryFinalCounts (R := R) (κ := κ) := by
  intro p
  have hm := placed_array_counts (sharpScalarImaginaryFinalInputs p) (sharpScalarImaginaryFinalFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList (sharpScalarImaginaryRow p)
  have hl := placed_array_linear_counts (sharpScalarImaginaryFinalInputs p) (sharpScalarImaginaryFinalFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList (sharpScalarImaginaryRow p)
  have hz (o : SharpResidualIndex κ) : (sharpScalarImaginaryRow p o).variableProducts = 0 := by cases o <;> rfl
  have he (o : SharpResidualIndex κ) : (sharpScalarImaginaryRow p o).fixedScalarProducts = 0 := by cases o <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [sharpScalarImaginaryFinal, hz] using hm.2
  · simpa [sharpScalarImaginaryFinal, SharpResidualIndex, Fintype.sum_sum_type,
      sharpScalarImaginaryRow, InputOperation.additions] using hl.1
  · simpa [sharpScalarImaginaryFinal, he] using hl.2

theorem sharp_scalar_imaginary_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpScalarImaginaryScheduleCorrect (R := R) (κ := κ) := by
  intro pivot weights state o
  let p := sharpResidualProgram pivot weights
  let s := Schedule.execute p.callConstants (sharpScalarImaginaryCall p) state
  have hc (j : SharpResidualIndex κ) : s (.inr (sharpScalarImaginaryChildFrame p (.inl j))) =
      sharpResidualValue weights (fun i => state (.inl (.inl (false, i))))
        (fun i => state (.inl (.inl (true, i)))) j := by
    have h := placed_program_call_correct p (sharpScalarImaginaryChildInputs p) (sharpScalarImaginaryChildFrame p) id
      (sharp_scalar_imaginary_placements p).1 p.callConstants rfl state j
    exact h.trans (congrFun (sharp_residual_program_correct pivot weights
      (fun i => state (sharpScalarImaginaryChildInputs p i))) j)
  have hf := placed_array_execution (sharpScalarImaginaryFinalInputs p) (sharpScalarImaginaryFinalFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) (sharp_scalar_imaginary_placements p).2
    p.callConstants Finset.univ.toList (sharpScalarImaginaryRow p) s o
  have hfin : Schedule.execute p.callConstants (sharpScalarImaginaryFinal p) s (.inr (sharpScalarImaginaryFinalFrame p o)) =
      (sharpScalarImaginaryRow p o).eval p.callConstants (fun j => s (sharpScalarImaginaryFinalInputs p j)) := by
    simpa [sharpScalarImaginaryFinal] using hf
  rw [sharpScalarImaginarySchedule, execute_append]
  refine hfin.trans ?_
  cases o with
  | inl o =>
    simp only [sharpScalarImaginaryRow, InputOperation.eval, sharpScalarImaginaryFinalInputs, Sum.elim_inl]
    rw [hc]
    rfl
  | inr i =>
    simp only [sharpScalarImaginaryRow, InputOperation.eval, sharpScalarImaginaryFinalInputs, Sum.elim_inl, Sum.elim_inr]
    rw [hc]
    change _ + Schedule.execute p.callConstants (sharpScalarImaginaryCall p) state (.inl (.inr i)) = _
    rw [execute_input]
    rfl

theorem sharp_scalar_imaginary_separated_from [Fintype κ] [DecidableEq κ] :
    Statements.SharpScalarImaginarySeparatedFrom (R := R) (κ := κ) := by
  intro p hp states hin
  have hc : Schedule.SeparatedFrom p.callConstants (sharpScalarImaginaryCall p) states := by
    apply placed_program_call_separated_from p (sharpScalarImaginaryChildInputs p) (sharpScalarImaginaryChildFrame p) id
      hp (sharp_scalar_imaginary_placements p).1 p.callConstants rfl LinearMap.id LinearMap.id states
    intro x y i
    exact ⟨hin x y false i, hin x y true i⟩
  exact separated_from_append p.callConstants (sharpScalarImaginaryCall p) (sharpScalarImaginaryFinal p) states hc
    (separated_from_no_products p.callConstants (sharpScalarImaginaryFinal p) _ (sharp_scalar_imaginary_final_counts p).1)

theorem sharp_scalar_imaginary_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpScalarImaginaryProgramCorrect (R := R) (κ := κ) := by
  intro pivot weights input
  let p := sharpResidualProgram pivot weights
  have h := assemble_program_correct (Fintype.equivFin (SharpScalarImaginaryRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpScalarImaginarySchedule p)
    (fun o => .inr (sharpScalarImaginaryFinalFrame p o))
  ext o
  exact (congrFun (h input) o).trans (sharp_scalar_imaginary_schedule_correct pivot weights (Sum.elim input (fun _ => 0)) o)

theorem sharp_scalar_imaginary_program_resources [Fintype κ] [DecidableEq κ] :
    Statements.SharpScalarImaginaryProgramResources (R := R) (κ := κ) := by
  intro pivot weights
  let p := sharpResidualProgram pivot weights
  have hp := sharp_residual_program_resources pivot weights
  have hf := sharp_scalar_imaginary_final_counts p
  have hcall := placed_program_call_counts p (sharpScalarImaginaryChildInputs p) (sharpScalarImaginaryChildFrame p) id
  have hlin := placed_program_call_linear_counts p (sharpScalarImaginaryChildInputs p) (sharpScalarImaginaryChildFrame p)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount))
  have hc := assemble_program_counts (Fintype.equivFin (SharpScalarImaginaryRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpScalarImaginarySchedule p)
    (fun o => .inr (sharpScalarImaginaryFinalFrame p o))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpScalarImaginaryRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpScalarImaginarySchedule p)
    (fun o => .inr (sharpScalarImaginaryFinalFrame p o))
  have hM : (sharpScalarImaginaryProgram pivot weights).variableProducts = 3 * Fintype.card κ + 1 := by
    refine hc.2.1.trans ?_
    rw [sharpScalarImaginarySchedule, (schedule_append_counts _ _).2, hf.1]
    exact (Nat.add_zero _).trans (hcall.2.trans hp.2.1)
  have hA : (sharpScalarImaginaryProgram pivot weights).additions = 3 * Fintype.card κ := by
    refine hl.1.trans ?_
    rw [sharpScalarImaginarySchedule, (schedule_linear_counts_append _ _).1, hf.2.1]
    have ha : (sharpScalarImaginaryCall p).additions = 2 * Fintype.card κ := hlin.1.trans hp.2.2.1
    rw [ha]
    omega
  have hE : (sharpScalarImaginaryProgram pivot weights).fixedScalarProducts = Fintype.card κ := by
    refine hl.2.trans ?_
    rw [sharpScalarImaginarySchedule, (schedule_linear_counts_append _ _).2, hf.2.2]
    exact (Nat.add_zero _).trans (hlin.2.trans hp.2.2.2.1)
  refine ⟨hM, hA, hE, ?_, ?_⟩
  · rw [program_cost_parts, hM, hA, hE]
    omega
  · have hs : (sharpScalarImaginaryProgram pivot weights).auxiliaryStorage =
        p.auxiliaryStorage + 2 * Fintype.card κ + 3 := by
      refine hc.2.2.trans ?_
      simp only [SharpScalarImaginaryRegisters, SharpResidualIndex, Fintype.card_sum,
        Fintype.card_option, Fintype.card_fin, Fintype.card_unit, Program.auxiliaryStorage]
      omega
    rw [hs, hp.2.2.2.2.2]
    omega

end MachineProofs.CayleyDickson.Proofs
