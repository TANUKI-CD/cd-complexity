module

public import specs.Arithmetic.Ports
public import proofs.Arithmetic.BatchedCalls

/-! Proofs of actual fixed coordinate selection specified in
`specs/Arithmetic/Ports.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w a b
variable {R : Type u} {ι : Type v} {ο : Type w} {ι' : Type a} {ο' : Type b}

theorem selected_placement : Statements.SelectedPlacement (R := R) (ι := ι) (ο := ο) (ι' := ι') := by
  intro p read
  simp [SafePlacement, selectedInputs, Function.Injective]

theorem select_program_correct [CommRing R] [Fintype ο] [Fintype ο']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq ο] [DecidableEq ο'] :
    Statements.SelectProgramCorrect (R := R) (ι := ι) (ο := ο) (ι' := ι') (ο' := ο') := by
  intro p read outputs input
  have h := assemble_program_correct (Fintype.equivFin (ο ⊕ Fin p.workspace)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (p.placedCall (selectedInputs p read) id id) (fun o => .inr (.inl (outputs o)))
  ext o
  exact (congrFun (h input) o).trans (placed_program_call_correct p (selectedInputs p read) id id
    (selected_placement p read) p.callConstants rfl (Sum.elim input (fun _ => 0)) (outputs o))

theorem select_program_counts [CommRing R] [Fintype ο] [Fintype ο'] :
    Statements.SelectProgramCounts (R := R) (ι := ι) (ο := ο) (ι' := ι') (ο' := ο') := by
  intro p read outputs
  have hc := assemble_program_counts (Fintype.equivFin (ο ⊕ Fin p.workspace)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (p.placedCall (selectedInputs p read) id id) (fun o => .inr (.inl (outputs o)))
  have hl := assemble_program_linear_counts (Fintype.equivFin (ο ⊕ Fin p.workspace)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (p.placedCall (selectedInputs p read) id id) (fun o => .inr (.inl (outputs o)))
  have hp := placed_program_call_counts p (selectedInputs p read)
    (id : (ο ⊕ Fin p.workspace) → (ο ⊕ Fin p.workspace)) (id : Option (Fin p.constantCount) → Option (Fin p.constantCount))
  have hpl := placed_program_call_linear_counts p (selectedInputs p read)
    (id : (ο ⊕ Fin p.workspace) → (ο ⊕ Fin p.workspace)) (id : Option (Fin p.constantCount) → Option (Fin p.constantCount))
  refine ⟨hc.1.trans hp.1, hc.2.1.trans hp.2, hl.1.trans hpl.1, hl.2.trans hpl.2, hc.2.2.trans ?_⟩
  simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_sum, Program.auxiliaryStorage]
  omega

theorem select_program_separated [CommRing R] [Fintype ο] [Fintype ο']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq ο] [DecidableEq ο'] :
    Statements.SelectProgramSeparated (R := R) (ι := ι) (ο := ο) (ι' := ι') (ο' := ο') := by
  intro p hp read outputs
  let A : (ι' → R) →ₗ[R] (ι → R) := LinearMap.pi (fun i => LinearMap.proj (read i))
  have hs := placed_program_call_separated_from p (selectedInputs p read)
    (id : (ο ⊕ Fin p.workspace) → (ο ⊕ Fin p.workspace)) (id : Option (Fin p.constantCount) → Option (Fin p.constantCount))
    hp (selected_placement p read) p.callConstants rfl A A
    (fun x y => Sum.elim (fun j => if j.1 then y j.2 else x j.2) (fun _ => 0)) (by intro x y i; exact ⟨rfl, rfl⟩)
  have hzero := (separated_from_zero p.callConstants _).2 hs
  exact assemble_program_separated (Fintype.equivFin (ο ⊕ Fin p.workspace)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (p.placedCall (selectedInputs p read) id id) (fun o => .inr (.inl (outputs o))) hzero

end MachineProofs.Arithmetic.Proofs
