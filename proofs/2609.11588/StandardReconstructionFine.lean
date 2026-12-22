module

public import specs.«2609.11588».StandardReconstructionFine
public import proofs.«2609.11588».SharpMultiplication
public import proofs.Arithmetic.FinePools

/-! Proofs of actual standard reconstruction fine counts specified
in `specs/2609.11588/StandardReconstructionFine.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

theorem standard_residual_pool_free [Fintype κ] [DecidableEq κ] :
    Statements.StandardResidualPoolFree (R := R) (κ := κ) := by
  intro pivot c
  let p := sharpResidualDot (R := R) pivot (fun _ => 1)
  have hp : ∀ j, fineScalarCost (p.constants j) = 0 :=
    fine_matrix_pool_free pivot (fun _ : Unit => fun i : κ => (Sum.inr (0, i) : SharpResidualTerm κ))
      (fun _ : Unit => fun _ : κ => (1 : R))
      (fun _ _ => fine_scalar_values.2.1)
  change fineScalarCost (p.callConstants ((Fintype.equivFin (Option (Fin p.constantCount))).symm c)) = 0
  exact fine_call_pool_free p hp _

theorem standard_residual_fine [Fintype κ] [DecidableEq κ] :
    Statements.StandardResidualFine (R := R) (κ := κ) := by
  intro pivot
  have he : (sharpResidualProgram (R := R) pivot (fun _ => 1)).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (standard_residual_pool_free pivot)
  have hc := sharp_residual_program_resources (R := R) pivot (fun _ => 1)
  have ht := fine_program_counts (sharpResidualProgram (R := R) pivot (fun _ => 1))
  exact ⟨he, by omega⟩

theorem standard_reconstruction_fine [Fintype κ] [DecidableEq κ] :
    Statements.StandardReconstructionFine (R := R) (κ := κ) := by
  intro pivot
  let p := sharpResidualProgram (R := R) pivot (fun _ => 1)
  have hp : ∀ c, fineScalarCost (p.callConstants c) = 0 :=
    fine_call_pool_free p (standard_residual_pool_free pivot)
  have he : (sharpScalarImaginaryProgram (R := R) pivot (fun _ => 1)).fineFixedScalarProducts = 0 := by
    apply fine_free_pool_program
    intro c
    exact hp ((Fintype.equivFin (Option (Fin p.constantCount))).symm c)
  have hc := sharp_scalar_imaginary_program_resources (R := R) pivot (fun _ => 1)
  have ht := fine_program_counts (sharpScalarImaginaryProgram (R := R) pivot (fun _ => 1))
  exact ⟨he, by omega⟩

theorem standard_multiplication_fine [Fintype κ] [DecidableEq κ] :
    Statements.StandardMultiplicationFine (R := R) (κ := κ) := by
  intro pivot child
  let p := sharpResidualProgram (R := R) pivot (fun _ => 1)
  let C := Sum.elim child.callConstants p.callConstants
  have hp : ∀ c, fineScalarCost (p.callConstants c) = 0 :=
    fine_call_pool_free p (standard_residual_pool_free pivot)
  have hraw : (sharpScalarImaginarySchedule p).fineFixedScalarProducts p.callConstants = 0 :=
    fine_free_pool_schedule p.callConstants hp _
  have hplace := fine_schedule_placement (sharpMultiplicationReconstructionInputs child p)
    (Sum.inr : SharpScalarImaginaryRegisters p → SharpMultiplicationRegisters child p)
    (Sum.inr : Option (Fin p.constantCount) → SharpMultiplicationPool child p)
    p.callConstants C (fun _ => rfl) (sharpScalarImaginarySchedule p)
  have hr : (sharpMultiplicationReconstruction child p).fineFixedScalarProducts C = 0 := hplace.2.trans hraw
  have hchild := fine_placed_call_counts child (sharpMultiplicationChildInputs child p)
    (Sum.inl : (κ ⊕ Fin child.workspace) → SharpMultiplicationRegisters child p)
    (Sum.inl : Option (Fin child.constantCount) → SharpMultiplicationPool child p) C (fun _ => rfl)
  have ha := fine_schedule_append C (sharpMultiplicationChildCall child p) (sharpMultiplicationReconstruction child p)
  have hc := fine_assemble_program_counts (Fintype.equivFin (SharpMultiplicationRegisters child p))
    (Fintype.equivFin (SharpMultiplicationPool child p)) C (sharpMultiplicationSchedule child p)
    (fun o => .inr (.inr (sharpScalarImaginaryFinalFrame p o)))
  have he : (sharpMultiplicationProgram pivot (fun _ => 1) child).fineFixedScalarProducts = child.fineFixedScalarProducts := by
    refine hc.2.trans ?_
    exact ha.2.trans (by rw [sharpMultiplicationChildCall, hchild.2, hr, Nat.add_zero])
  have hcounts := sharp_multiplication_program_counts pivot (fun _ => 1) child
  have ht := fine_program_counts (sharpMultiplicationProgram pivot (fun _ => 1) child)
  have hct := fine_program_counts child
  exact ⟨he, by omega⟩

end MachineProofs.CayleyDickson.Proofs
