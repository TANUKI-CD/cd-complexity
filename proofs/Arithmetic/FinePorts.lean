module

public import specs.Arithmetic.FinePorts
public import proofs.Arithmetic.FinePools
public import proofs.Arithmetic.Ports

/-! Proof of the actual fine selection counts specified in
`specs/Arithmetic/FinePorts.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w a b
variable {R : Type u} [CommRing R] {ι : Type v} {ο : Type w} {ι' : Type a} {ο' : Type b}

theorem fine_select_program_counts [Fintype ο] [Fintype ο'] :
    Statements.FineSelectProgramCounts (R := R) (ι := ι) (ο := ο) (ι' := ι') (ο' := ο') := by
  intro p read outputs
  have hc := fine_assemble_program_counts (Fintype.equivFin (ο ⊕ Fin p.workspace))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants
    (p.placedCall (selectedInputs p read) id id) (fun o => .inr (.inl (outputs o)))
  have hp := fine_placed_call_counts p (selectedInputs p read)
    (id : (ο ⊕ Fin p.workspace) → (ο ⊕ Fin p.workspace))
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) p.callConstants (fun _ => rfl)
  exact ⟨hc.1.trans hp.1, hc.2.trans hp.2⟩

end MachineProofs.Arithmetic.Proofs
