module

public import specs.«2609.11588».SharpMultiplication
public import proofs.«2609.11588».SharpScalarImaginary

/-! Proofs of actual root/reconstruction composition specified in
`specs/2609.11588/SharpMultiplication.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

omit [CommRing R] in
theorem sharp_multiplication_placements : Statements.SharpMultiplicationPlacements (R := R) (κ := κ) := by
  intro child residual
  simp [SafePlacement, Function.Injective, sharpMultiplicationChildInputs, sharpMultiplicationReconstructionInputs]

theorem sharp_multiplication_reconstruction_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpMultiplicationReconstructionCounts (R := R) (κ := κ) := by
  intro pivot weights child
  let p := sharpResidualProgram pivot weights
  have h := sharp_scalar_imaginary_program_resources pivot weights
  have hc := assemble_program_counts (Fintype.equivFin (SharpScalarImaginaryRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpScalarImaginarySchedule p)
    (fun o => .inr (sharpScalarImaginaryFinalFrame p o))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpScalarImaginaryRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpScalarImaginarySchedule p)
    (fun o => .inr (sharpScalarImaginaryFinalFrame p o))
  have hp := placed_schedule_counts (sharpMultiplicationReconstructionInputs child p)
    (Sum.inr : SharpScalarImaginaryRegisters p → SharpMultiplicationRegisters child p)
    (Sum.inr : Option (Fin p.constantCount) → SharpMultiplicationPool child p) (sharpScalarImaginarySchedule p)
  have hpl := schedule_placed_linear_counts (sharpMultiplicationReconstructionInputs child p)
    (Sum.inr : SharpScalarImaginaryRegisters p → SharpMultiplicationRegisters child p)
    (Sum.inr : Option (Fin p.constantCount) → SharpMultiplicationPool child p) (sharpScalarImaginarySchedule p)
  exact ⟨hp.2.trans (hc.2.1.symm.trans h.1), hpl.1.trans (hl.1.symm.trans h.2.1), hpl.2.trans (hl.2.symm.trans h.2.2.1)⟩

theorem sharp_multiplication_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpMultiplicationScheduleCorrect (R := R) (κ := κ) := by
  intro pivot weights child state o
  let p := sharpResidualProgram pivot weights
  let c : SharpMultiplicationPool child p → R := Sum.elim child.callConstants p.callConstants
  let s := Schedule.execute c (sharpMultiplicationChildCall child p) state
  let inputs := sharpMultiplicationReconstructionInputs child p
  have hs := sharp_multiplication_placements child p
  have hz (i : κ) : s (.inr (.inl (.inl i))) = child.run (fun j => state (.inl (j.1, .inr j.2))) i :=
    placed_program_call_correct child (sharpMultiplicationChildInputs child p) Sum.inl Sum.inl hs.1 c rfl state i
  have he (side : Bool) : (fun i => s (inputs (.inl (side, i)))) = fun i => state (.inl (side, i)) := by
    funext i
    exact execute_input c (sharpMultiplicationChildCall child p) state (side, i)
  have hr := congrFun (placed_execution inputs
    (Sum.inr : SharpScalarImaginaryRegisters p → SharpMultiplicationRegisters child p)
    (Sum.inr : Option (Fin p.constantCount) → SharpMultiplicationPool child p) hs.2 c (sharpScalarImaginarySchedule p) s)
      (.inr (sharpScalarImaginaryFinalFrame p o))
  have hv := sharp_scalar_imaginary_schedule_correct pivot weights
    (s ∘ placeAddresses inputs (Sum.inr : SharpScalarImaginaryRegisters p → SharpMultiplicationRegisters child p)) o
  have hv' : Schedule.execute p.callConstants (sharpScalarImaginarySchedule p)
      (s ∘ placeAddresses inputs (Sum.inr : SharpScalarImaginaryRegisters p → SharpMultiplicationRegisters child p))
      (.inr (sharpScalarImaginaryFinalFrame p o)) = sharpMultiplicationValue weights child (fun j => state (.inl j)) o := by
    refine hv.trans ?_
    change sharpScalarImaginaryValue weights (fun i => s (inputs (.inl (false, i))))
      (fun i => s (inputs (.inl (true, i)))) (fun i => s (.inr (.inl (.inl i)))) o = _
    rw [he false, he true, show (fun i => s (.inr (.inl (.inl i)))) = child.run (fun j => state (.inl (j.1, .inr j.2))) from funext hz]
    rfl
  change Schedule.execute c (sharpMultiplicationChildCall child p ++ sharpMultiplicationReconstruction child p) state _ = _
  rw [execute_append]
  exact hr.trans hv'

theorem sharp_multiplication_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpMultiplicationProgramCorrect (R := R) (κ := κ) := by
  intro pivot weights child input
  let p := sharpResidualProgram pivot weights
  have h := assemble_program_correct (Fintype.equivFin (SharpMultiplicationRegisters child p))
    (Fintype.equivFin (SharpMultiplicationPool child p)) (Sum.elim child.callConstants p.callConstants)
    (sharpMultiplicationSchedule child p) (fun o => .inr (.inr (sharpScalarImaginaryFinalFrame p o)))
  funext o
  exact (congrFun (h input) o).trans (sharp_multiplication_schedule_correct pivot weights child (Sum.elim input (fun _ => 0)) o)

theorem sharp_multiplication_program_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpMultiplicationProgramCounts (R := R) (κ := κ) := by
  intro pivot weights child
  let p := sharpResidualProgram pivot weights
  have hc := assemble_program_counts (Fintype.equivFin (SharpMultiplicationRegisters child p))
    (Fintype.equivFin (SharpMultiplicationPool child p)) (Sum.elim child.callConstants p.callConstants)
    (sharpMultiplicationSchedule child p) (fun o => .inr (.inr (sharpScalarImaginaryFinalFrame p o)))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpMultiplicationRegisters child p))
    (Fintype.equivFin (SharpMultiplicationPool child p)) (Sum.elim child.callConstants p.callConstants)
    (sharpMultiplicationSchedule child p) (fun o => .inr (.inr (sharpScalarImaginaryFinalFrame p o)))
  have hcall := placed_program_call_counts child (sharpMultiplicationChildInputs child p)
    (Sum.inl : (κ ⊕ Fin child.workspace) → SharpMultiplicationRegisters child p)
    (Sum.inl : Option (Fin child.constantCount) → SharpMultiplicationPool child p)
  have hlin := placed_program_call_linear_counts child (sharpMultiplicationChildInputs child p)
    (Sum.inl : (κ ⊕ Fin child.workspace) → SharpMultiplicationRegisters child p)
    (Sum.inl : Option (Fin child.constantCount) → SharpMultiplicationPool child p)
  have hr := sharp_multiplication_reconstruction_counts pivot weights child
  have hp := (sharp_residual_program_resources pivot weights).2.2.2.2.2
  refine ⟨hc.2.1.trans ?_, hl.1.trans ?_, hl.2.trans ?_, hc.2.2.trans ?_⟩
  · rw [sharpMultiplicationSchedule, (schedule_append_counts _ _).2, hr.1]
    exact congrArg (fun a : ℕ => a + (3 * Fintype.card κ + 1)) hcall.2
  · rw [sharpMultiplicationSchedule, (schedule_linear_counts_append _ _).1, hr.2.1]
    exact congrArg (fun a : ℕ => a + 3 * Fintype.card κ) hlin.1
  · rw [sharpMultiplicationSchedule, (schedule_linear_counts_append _ _).2, hr.2.2]
    exact congrArg (fun a : ℕ => a + Fintype.card κ) hlin.2
  · simp only [SharpMultiplicationRegisters, SharpMultiplicationPool, SharpScalarImaginaryRegisters,
      SharpResidualIndex, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    change p.constantCount + p.workspace = _ at hp
    unfold Program.auxiliaryStorage
    omega

theorem sharp_multiplication_program_separated [Fintype κ] [DecidableEq κ] :
    Statements.SharpMultiplicationProgramSeparated (R := R) (κ := κ) := by
  intro pivot weights child hchild
  let p := sharpResidualProgram pivot weights
  let c : SharpMultiplicationPool child p → R := Sum.elim child.callConstants p.callConstants
  let C := sharpMultiplicationChildCall child p
  let Rec := sharpMultiplicationReconstruction child p
  let states : (SharpResidualIndex κ → R) → (SharpResidualIndex κ → R) →
      (Bool × SharpResidualIndex κ) ⊕ SharpMultiplicationRegisters child p → R :=
    fun x y => Sum.elim (pairedInput x y) (fun _ => 0)
  let A : (SharpResidualIndex κ → R) →ₗ[R] (κ → R) := LinearMap.pi (fun i => LinearMap.proj (.inr i))
  have hs := sharp_multiplication_placements child p
  have hC : Schedule.SeparatedFrom c C states := by
    apply placed_program_call_separated_from child (sharpMultiplicationChildInputs child p) Sum.inl Sum.inl
      hchild hs.1 c rfl A A states
    intro x y i
    exact ⟨rfl, rfl⟩
  have hRec : Schedule.SeparatedFrom c Rec (fun x y => Schedule.execute c C (states x y)) := by
    apply placed_separated_from (sharpMultiplicationReconstructionInputs child p)
      (Sum.inr : SharpScalarImaginaryRegisters p → SharpMultiplicationRegisters child p)
      (Sum.inr : Option (Fin p.constantCount) → SharpMultiplicationPool child p) hs.2 c
      (sharpScalarImaginarySchedule p) (fun x y => Schedule.execute c C (states x y))
    apply sharp_scalar_imaginary_separated_from p (sharp_residual_program_resources pivot weights).1
    intro x y side i
    change Schedule.execute c C (states x y) (.inl (side, i)) = if side then y i else x i
    rw [execute_input]
    rfl
  have hall := separated_from_append c C Rec states hC hRec
  exact assemble_program_separated (Fintype.equivFin (SharpMultiplicationRegisters child p))
    (Fintype.equivFin (SharpMultiplicationPool child p)) c (sharpMultiplicationSchedule child p)
    (fun o => .inr (.inr (sharpScalarImaginaryFinalFrame p o))) ((separated_from_zero c _).2 hall)

end MachineProofs.CayleyDickson.Proofs
