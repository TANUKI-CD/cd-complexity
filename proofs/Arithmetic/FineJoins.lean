module

public import specs.Arithmetic.FineJoins
public import proofs.Arithmetic.FinePools
public import proofs.Arithmetic.Joins

/-! Proof of actual joined fine counts specified in
`specs/Arithmetic/FineJoins.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} [CommRing R] {ι : Type v} {α : Type w} {ο : Type z}

theorem fine_join_program_counts [Fintype α] [Fintype ο] :
    Statements.FineJoinProgramCounts (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q
  have hc := fine_assemble_program_counts (Fintype.equivFin (JoinRegisters p q))
    (Fintype.equivFin (JoinPool p q)) (joinConstants p q) (joinSchedule p q) (joinOutputs p q)
  have hp := fine_placed_call_counts p (Sum.inl : ι → ι ⊕ JoinRegisters p q) Sum.inl Sum.inl
    (joinConstants p q) (fun _ => rfl)
  have hq := fine_placed_call_counts q (Sum.inl : ι → ι ⊕ JoinRegisters p q) Sum.inr Sum.inr
    (joinConstants p q) (fun _ => rfl)
  have ha := fine_schedule_append (joinConstants p q) (joinFirstCall p q) (joinSecondCall p q)
  exact ⟨hc.1.trans (ha.1.trans (congrArg₂ (fun a b : ℕ => a + b) hp.1 hq.1)),
    hc.2.trans (ha.2.trans (congrArg₂ (fun a b : ℕ => a + b) hp.2 hq.2))⟩

end MachineProofs.Arithmetic.Proofs
