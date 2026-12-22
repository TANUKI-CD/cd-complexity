module

public import specs.Arithmetic.FinePools
public import proofs.Arithmetic.FineFrames
public import proofs.Arithmetic.BatchedCalls

/-! Proofs of actual free-pool and batch accounting in
`specs/Arithmetic/FinePools.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t
variable {R : Type u} [CommRing R]

theorem fine_free_pool_schedule {ι : Type v} {σ : Type w} {χ : Type z} :
    Statements.FineFreePoolSchedule (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants h code
  have he (op : Instruction ι σ χ) : op.fineFixedScalarProducts constants = 0 := by
    cases op <;> simp only [Instruction.fineFixedScalarProducts, h]
  have hfun : Instruction.fineFixedScalarProducts (ι := ι) (σ := σ) constants = fun _ => 0 := funext he
  simp only [Schedule.fineFixedScalarProducts, hfun, List.map_const', List.sum_replicate, smul_zero]

theorem fine_free_pool_program {ι : Type v} {ο : Type w} :
    Statements.FineFreePoolProgram (R := R) (ι := ι) (ο := ο) := by
  intro p h
  exact fine_free_pool_schedule p.constants h p.code

theorem fine_call_pool_free {ι : Type v} {ο : Type w} :
    Statements.FineCallPoolFree (R := R) (ι := ι) (ο := ο) := by
  intro p h c
  cases c with
  | none => exact fine_scalar_values.1
  | some c => exact h c

theorem fine_matrix_pool_free {α : Type v} {κ : Type z} {ο : Type w}
    [Fintype κ] [DecidableEq κ] [Fintype ο] :
    Statements.FineMatrixPoolFree (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro pivot read matrix h c
  change fineScalarCost (matrixConstants matrix ((Fintype.equivFin (Option (ο × κ))).symm c)) = 0
  cases he : (Fintype.equivFin (Option (ο × κ))).symm c with
  | none => exact fine_scalar_values.1
  | some oi => exact h oi.1 oi.2

theorem fine_batch_step_counts {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.FineBatchStepCounts (R := R) (ι := ι) (ο := ο) := by
  intro p β ell
  have hc := fine_placed_call_counts p (batchCallInputs p β ell)
    (Sum.inr : (ο ⊕ Fin p.workspace) → BatchRegisters p β) id p.callConstants (fun _ => rfl)
  have hcost : (batchSave p β ell).cost = 0 := by
    have h := placed_array_counts (batchSaveInputs p β) (fun o : ο => (Sum.inl (ell, o) : BatchRegisters p β))
      (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) Finset.univ.toList
      (fun o => (InputOperation.copy o : InputOperation ο (Option (Fin p.constantCount))))
    simpa [batchSave, InputOperation.cost] using h.1
  have hb := fine_schedule_bounds p.callConstants (batchSave p β ell)
  have hp := fine_schedule_cost_parts p.callConstants (batchSave p β ell)
  have hsC : (batchSave p β ell).fineCost p.callConstants = 0 := Nat.eq_zero_of_le_zero (hb.2.trans_eq hcost)
  have hsE : (batchSave p β ell).fineFixedScalarProducts p.callConstants = 0 := by omega
  have ha := fine_schedule_append p.callConstants (batchCall p β ell) (batchSave p β ell)
  refine ⟨?_, ?_⟩
  · change (batchCall p β ell ++ batchSave p β ell).fineCost p.callConstants = p.fineCost
    rw [ha.1, hsC, Nat.add_zero]
    exact hc.1
  · change (batchCall p β ell ++ batchSave p β ell).fineFixedScalarProducts p.callConstants = p.fineFixedScalarProducts
    rw [ha.2, hsE, Nat.add_zero]
    exact hc.2

theorem fine_batch_schedule_counts {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.FineBatchScheduleCounts (R := R) (ι := ι) (ο := ο) := by
  intro p β keys
  induction keys with
  | nil => constructor <;> simp [batchSchedule, Schedule.fineCost, Schedule.fineFixedScalarProducts]
  | cons key keys ih =>
    have h := fine_batch_step_counts p β key
    have ha := fine_schedule_append p.callConstants (batchStep p β key) (batchSchedule p β keys)
    constructor
    · change (batchStep p β key ++ batchSchedule p β keys).fineCost p.callConstants = _
      rw [ha.1, h.1, ih.1]
      simp [Nat.succ_mul, Nat.add_comm]
    · change (batchStep p β key ++ batchSchedule p β keys).fineFixedScalarProducts p.callConstants = _
      rw [ha.2, h.2, ih.2]
      simp [Nat.succ_mul, Nat.add_comm]

theorem fine_batch_program_counts {ι : Type v} {ο : Type w} [Fintype ο] :
    Statements.FineBatchProgramCounts (R := R) (ι := ι) (ο := ο) := by
  intro p β
  have hc := fine_assemble_program_counts (Fintype.equivFin (BatchRegisters p β))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants
    (batchSchedule p β Finset.univ.toList) (fun j => .inr (.inl j))
  have hs := fine_batch_schedule_counts p β Finset.univ.toList
  exact ⟨hc.1.trans (by simpa using hs.1), hc.2.trans (by simpa using hs.2)⟩

end MachineProofs.Arithmetic.Proofs
