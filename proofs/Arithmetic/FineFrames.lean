module

public import specs.Arithmetic.FineFrames
public import proofs.Arithmetic.FineCounts
public import proofs.Arithmetic.Composition

/-! Proofs of fine counts for actual frame assembly and calls in
`specs/Arithmetic/FineFrames.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t v' w' z'
variable {R : Type u} [CommRing R]

theorem fine_assemble_program_counts {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
    [Fintype ο] {registerCount constantCount : ℕ} :
    Statements.FineAssembleProgramCounts (R := R) (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients constants code outputs
  let parent := fun j => constants (coefficients.symm j)
  have hraw := fine_schedule_placement (Sum.inl : ι → ι ⊕ (ο ⊕ Fin registerCount))
    (fun s => (Sum.inr (registers s) : ο ⊕ Fin registerCount)) coefficients constants parent
    (fun c => by simp only [parent, coefficients.symm_apply_apply]) code
  have hc := (frame_counts registers coefficients code outputs).2.2.1
  have hb := fine_schedule_bounds parent (copyFrameOutputs registers coefficients outputs)
  have hp := fine_schedule_cost_parts parent (copyFrameOutputs registers coefficients outputs)
  have hz : (copyFrameOutputs registers coefficients outputs).fineCost parent = 0 :=
    Nat.eq_zero_of_le_zero (hb.2.trans_eq hc)
  have he : (copyFrameOutputs registers coefficients outputs).fineFixedScalarProducts parent = 0 := by omega
  have ha := fine_schedule_append parent (placeFrameCode (ο := ο) registers coefficients code)
    (copyFrameOutputs registers coefficients outputs)
  constructor
  · change (placeFrameCode (ο := ο) registers coefficients code ++ copyFrameOutputs registers coefficients outputs).fineCost parent = _
    rw [ha.1, hz, Nat.add_zero]
    exact hraw.1
  · change (placeFrameCode (ο := ο) registers coefficients code ++ copyFrameOutputs registers coefficients outputs).fineFixedScalarProducts parent = _
    rw [ha.2, he, Nat.add_zero]
    exact hraw.2

theorem fine_placed_call_counts {ι : Type v} {ο : Type w} [Fintype ο]
    {ι' : Type v'} {σ' : Type w'} {χ : Type z} :
    Statements.FinePlacedCallCounts (R := R) (ι := ι) (ο := ο) (ι' := ι') (σ' := σ') (χ := χ) := by
  intro p inputs work coefficients parent h
  have hp := fine_schedule_placement inputs work coefficients p.callConstants parent h p.callSchedule
  have hc := fine_call_counts p
  exact ⟨hp.1.trans hc.1, hp.2.trans hc.2⟩

theorem fine_compose_program_counts {ι : Type v} {α : Type w} {ο : Type z}
    [Fintype α] [Fintype ο] :
    Statements.FineComposeProgramCounts (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q
  have h1 := fine_placed_call_counts p (Sum.inl : ι → ι ⊕ CompositionRegisters p q)
    (Sum.inl : (α ⊕ Fin p.workspace) → CompositionRegisters p q) Sum.inl
    (compositionConstants p q) (fun _ => rfl)
  have h2 := fine_placed_call_counts q (compositionSecondInputs p q)
    (Sum.inr : (ο ⊕ Fin q.workspace) → CompositionRegisters p q) Sum.inr
    (compositionConstants p q) (fun _ => rfl)
  have ha := fine_schedule_append (compositionConstants p q) (compositionFirstCall p q) (compositionSecondCall p q)
  have hc := fine_assemble_program_counts (Fintype.equivFin (CompositionRegisters p q))
    (Fintype.equivFin (CompositionPool p q)) (compositionConstants p q) (compositionSchedule p q)
    (fun o => .inr (.inr (.inl o)))
  exact ⟨hc.1.trans (ha.1.trans (congrArg₂ Nat.add h1.1 h2.1)),
    hc.2.trans (ha.2.trans (congrArg₂ Nat.add h1.2 h2.2))⟩

end MachineProofs.Arithmetic.Proofs
