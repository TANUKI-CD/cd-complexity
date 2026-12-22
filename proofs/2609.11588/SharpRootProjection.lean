module

public import specs.«2609.11588».SharpRootProjection
public import proofs.«2609.11588».UnitCoordinates

/-! Proofs of the precise root projection specified in
`specs/2609.11588/SharpRootProjection.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

theorem sharp_root_vector_projection_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootVectorProjectionCorrect (R := R) (S := S) (κ := κ) := by
  intro model π
  have h := efficient_matrix_program_correct (coefficientPivot model)
    (fun o : Bool × κ => fun h => (sharpRootVectorIndex o, h)) (fun _ h => π (model.generator h))
  refine ⟨?_, h.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro input
    ext o
    refine (congrFun (h.1 input) o).trans ?_
    change (∑ h, π (model.generator h) * input (sharpRootVectorIndex o, h)) = _
    exact (Finset.sum_congr rfl (fun i _ => mul_comm _ _)).trans
      (projection_decode model π (fun h => input (sharpRootVectorIndex o, h)))
  · simpa only [sharpRootVectorProjection, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using h.2.2.2.1
  · simpa only [sharpRootVectorProjection, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using h.2.2.2.2.1
  · simp only [sharpRootVectorProjection, efficientMatrixProgram, assembleProgram, Fintype.card_option,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  · simp only [sharpRootVectorProjection, efficientMatrixProgram, assembleProgram, MatrixRegisters,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

theorem sharp_root_projection_placements [Fintype κ] :
    Statements.SharpRootProjectionPlacements (R := R) (S := S) (κ := κ) := by
  intro model π
  simp [SafePlacement, Function.Injective, sharpRootProjectionFinalInputs]

theorem sharp_root_projection_final_counts [Fintype κ] :
    Statements.SharpRootProjectionFinalCounts (R := R) (S := S) (κ := κ) := by
  intro model unit π
  have h := placed_array_counts (sharpRootProjectionFinalInputs (κ := κ) model π)
    (Sum.inr : SharpBIndex κ → SharpRootProjectionRegisters (κ := κ) model π)
    (id : Option (Fin (sharpRootVectorProjection (κ := κ) model π).constantCount) → _)
    Finset.univ.toList (sharpRootProjectionFinalRow model unit π)
  have hc (o : SharpBIndex κ) : (sharpRootProjectionFinalRow model unit π o).cost = 0 := by
    rcases o with i | (_ | i) <;> rfl
  have hzero : (sharpRootProjectionFinal (κ := κ) model unit π).cost = 0 := by
    simpa [sharpRootProjectionFinal, hc] using h.1
  have hparts := schedule_cost_parts (sharpRootProjectionFinal (κ := κ) model unit π)
  exact ⟨hzero, by omega, by omega, by omega⟩

theorem sharp_root_projection_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootProjectionScheduleCorrect (R := R) (S := S) (κ := κ) := by
  intro model unit π state o
  let p := sharpRootVectorProjection (κ := κ) model π
  let s := Schedule.execute p.callConstants (sharpRootProjectionCall model π) state
  have hp (j : Bool × κ) : s (.inr (.inl (.inl j))) =
      π (coefficientDecode model (fun h => state (.inl (sharpRootVectorIndex j, h)))) := by
    have h := placed_program_call_correct p Sum.inl
      (Sum.inl : ((Bool × κ) ⊕ Fin p.workspace) → SharpRootProjectionRegisters (κ := κ) model π) id
      (sharp_root_projection_placements model π).1 p.callConstants rfl state j
    exact h.trans (congrFun ((sharp_root_vector_projection_correct model π).1 (fun i => state (.inl i))) j)
  have hf := placed_array_execution (sharpRootProjectionFinalInputs (κ := κ) model π)
    (Sum.inr : SharpBIndex κ → SharpRootProjectionRegisters (κ := κ) model π)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) (sharp_root_projection_placements model π).2
    p.callConstants Finset.univ.toList (sharpRootProjectionFinalRow model unit π) s o
  have hfin : Schedule.execute p.callConstants (sharpRootProjectionFinal model unit π) s (.inr (.inr o)) =
      (sharpRootProjectionFinalRow model unit π o).eval p.callConstants (fun j => s (sharpRootProjectionFinalInputs model π j)) := by
    simpa [sharpRootProjectionFinal] using hf
  rw [sharpRootProjectionSchedule, execute_append]
  refine hfin.trans ?_
  rcases o with i | (_ | i)
  · simp only [sharpRootProjectionFinalRow, InputOperation.eval, sharpRootProjectionFinalInputs, Sum.elim_inr]
    rw [hp]
    rfl
  · simp only [sharpRootProjectionFinalRow, InputOperation.eval, sharpRootProjectionFinalInputs, Sum.elim_inl]
    change Schedule.execute p.callConstants (sharpRootProjectionCall model π) state (.inl (.inr (.inl ()), unit.index)) = _
    rw [execute_input]
    rfl
  · simp only [sharpRootProjectionFinalRow, InputOperation.eval, sharpRootProjectionFinalInputs, Sum.elim_inr]
    rw [hp]
    rfl

theorem sharp_root_projection_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootProjectionProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model unit π input
  have h := assemble_program_correct (Fintype.equivFin (SharpRootProjectionRegisters (κ := κ) model π))
    (Fintype.equivFin (Option (Fin (sharpRootVectorProjection (κ := κ) model π).constantCount)))
    (sharpRootVectorProjection (κ := κ) model π).callConstants (sharpRootProjectionSchedule model unit π) (fun o => .inr (.inr o))
  ext o
  exact (congrFun (h input) o).trans (sharp_root_projection_schedule_correct model unit π (Sum.elim input (fun _ => 0)) o)

theorem sharp_root_projection_program_resources [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootProjectionProgramResources (R := R) (S := S) (κ := κ) := by
  intro model unit π
  let p := sharpRootVectorProjection (κ := κ) model π
  have hp := sharp_root_vector_projection_correct (κ := κ) model π
  have hf := sharp_root_projection_final_counts (κ := κ) model unit π
  have hcall := placed_program_call_counts (χ := Option (Fin p.constantCount)) p
    (Sum.inl : (SharpBIndex κ × Fin model.dimension) → (SharpBIndex κ × Fin model.dimension) ⊕ SharpRootProjectionRegisters (κ := κ) model π) Sum.inl id
  have hlin := placed_program_call_linear_counts (χ := Option (Fin p.constantCount)) p
    (Sum.inl : (SharpBIndex κ × Fin model.dimension) → (SharpBIndex κ × Fin model.dimension) ⊕ SharpRootProjectionRegisters (κ := κ) model π) Sum.inl id
  have hc := assemble_program_counts (Fintype.equivFin (SharpRootProjectionRegisters (κ := κ) model π))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpRootProjectionSchedule model unit π) (fun o => .inr (.inr o))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpRootProjectionRegisters (κ := κ) model π))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpRootProjectionSchedule model unit π) (fun o => .inr (.inr o))
  have hM : (sharpRootProjectionCall (κ := κ) model π).variableProducts = 0 := hcall.2.trans hp.2.1
  have hA : (sharpRootProjectionCall (κ := κ) model π).additions = 2 * Fintype.card κ * (model.dimension - 1) := hlin.1.trans hp.2.2.1
  have hE : (sharpRootProjectionCall (κ := κ) model π).fixedScalarProducts = 2 * Fintype.card κ * model.dimension := hlin.2.trans hp.2.2.2.1
  refine ⟨hc.2.1.trans ?_, hl.1.trans ?_, hl.2.trans ?_, hc.2.2.trans ?_⟩
  · rw [sharpRootProjectionSchedule, (schedule_append_counts _ _).2, hM, hf.2.1, zero_add]
  · rw [sharpRootProjectionSchedule, (schedule_linear_counts_append _ _).1, hA, hf.2.2.1, Nat.add_zero]
  · rw [sharpRootProjectionSchedule, (schedule_linear_counts_append _ _).2, hE, hf.2.2.2, Nat.add_zero]
  · have hconstant : p.constantCount = 2 * Fintype.card κ * model.dimension + 1 := hp.2.2.2.2.1
    have hwork : p.workspace = 2 * Fintype.card κ + model.dimension := hp.2.2.2.2.2
    have hregs : Fintype.card (SharpRootProjectionRegisters (κ := κ) model π) = 4 * Fintype.card κ + p.workspace + 1 := by
      simp only [SharpRootProjectionRegisters, SharpBIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit, Fintype.card_fin]
      omega
    rw [Fintype.card_option, Fintype.card_fin, hregs, hconstant, hwork]
    omega

theorem sharp_root_projection_unit_scalar [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootProjectionUnitScalar (R := R) (S := S) (κ := κ) := by
  intro model unit π hπ input r hunit
  rw [sharp_root_projection_program_correct]
  funext o
  rcases o with i | (_ | i)
  · rfl
  · change (fun h => input (.inr (.inl ()), h)) unit.index = π (coefficientDecode model (fun h => input (.inr (.inl ()), h)))
    rw [hunit, unit_coordinates_read, unit_coordinates_decode]
    rw [Algebra.algebraMap_eq_smul_one, π.map_smul, hπ, smul_eq_mul, mul_one]
  · rfl

end MachineProofs.CayleyDickson.Proofs
