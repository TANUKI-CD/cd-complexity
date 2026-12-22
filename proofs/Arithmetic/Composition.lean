module

public import specs.Arithmetic.Composition
public import proofs.Arithmetic.Ports

/-! Proofs of actual program composition specified in
`specs/Arithmetic/Composition.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z a
variable {R : Type u} {ι : Type v} {α : Type w} {ο : Type z}

theorem composition_placements : Statements.CompositionPlacements (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q
  simp [SafePlacement, Function.Injective, compositionSecondInputs]

theorem composition_schedule_correct [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] :
    Statements.CompositionScheduleCorrect (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q state o
  let C := compositionConstants p q
  let s := Schedule.execute C (compositionFirstCall p q) state
  have hp (i : α) : s (.inr (.inl (.inl i))) = p.run (fun i => state (.inl i)) i :=
    placed_program_call_correct p Sum.inl Sum.inl Sum.inl (composition_placements p q).1 C rfl state i
  have hq := placed_program_call_correct q (compositionSecondInputs p q) Sum.inr Sum.inr
    (composition_placements p q).2 C rfl s o
  have hin : (fun i => s (compositionSecondInputs p q i)) = p.run (fun i => state (.inl i)) := funext hp
  rw [compositionSchedule, execute_append]
  exact hq.trans (congrFun (congrArg q.run hin) o)

theorem compose_program_correct [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] :
    Statements.ComposeProgramCorrect (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q input
  have h := assemble_program_correct (Fintype.equivFin (CompositionRegisters p q)) (Fintype.equivFin (CompositionPool p q))
    (compositionConstants p q) (compositionSchedule p q) (fun o => .inr (.inr (.inl o)))
  ext o
  exact (congrFun (h input) o).trans (composition_schedule_correct p q (Sum.elim input (fun _ => 0)) o)

theorem compose_program_counts [CommRing R] [Fintype α] [Fintype ο] :
    Statements.ComposeProgramCounts (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q
  have hc := assemble_program_counts (Fintype.equivFin (CompositionRegisters p q)) (Fintype.equivFin (CompositionPool p q))
    (compositionConstants p q) (compositionSchedule p q) (fun o => .inr (.inr (.inl o)))
  have hl := assemble_program_linear_counts (Fintype.equivFin (CompositionRegisters p q)) (Fintype.equivFin (CompositionPool p q))
    (compositionConstants p q) (compositionSchedule p q) (fun o => .inr (.inr (.inl o)))
  have hp := placed_program_call_counts (χ := CompositionPool p q) p
    (Sum.inl : ι → ι ⊕ CompositionRegisters p q) Sum.inl Sum.inl
  have hpl := placed_program_call_linear_counts (χ := CompositionPool p q) p
    (Sum.inl : ι → ι ⊕ CompositionRegisters p q) Sum.inl Sum.inl
  have hq := placed_program_call_counts (χ := CompositionPool p q) q (compositionSecondInputs p q) Sum.inr Sum.inr
  have hql := placed_program_call_linear_counts (χ := CompositionPool p q) q (compositionSecondInputs p q) Sum.inr Sum.inr
  refine ⟨hc.1.trans ?_, hc.2.1.trans ?_, hl.1.trans ?_, hl.2.trans ?_, hc.2.2.trans ?_⟩
  · simpa only [compositionSchedule, compositionFirstCall, compositionSecondCall, (schedule_append_counts _ _).1] using congrArg₂ (fun a b : ℕ => a + b) hp.1 hq.1
  · simpa only [compositionSchedule, compositionFirstCall, compositionSecondCall, (schedule_append_counts _ _).2] using congrArg₂ (fun a b : ℕ => a + b) hp.2 hq.2
  · simpa only [compositionSchedule, compositionFirstCall, compositionSecondCall, (schedule_linear_counts_append _ _).1] using congrArg₂ (fun a b : ℕ => a + b) hpl.1 hql.1
  · simpa only [compositionSchedule, compositionFirstCall, compositionSecondCall, (schedule_linear_counts_append _ _).2] using congrArg₂ (fun a b : ℕ => a + b) hpl.2 hql.2
  · simp only [CompositionPool, CompositionRegisters, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Program.auxiliaryStorage]
    omega

theorem compose_separated_post_linear [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] :
    Statements.ComposeSeparatedPostLinear (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q hp hq
  let states (x y : ι → R) : (Bool × ι) ⊕ CompositionRegisters p q → R := Sum.elim (pairedInput x y) (fun _ => 0)
  have hfirst : Schedule.SeparatedFrom (compositionConstants p q) (compositionFirstCall p q) states := by
    apply placed_program_call_separated_from p Sum.inl Sum.inl Sum.inl hp (composition_placements p q).1
      (compositionConstants p q) rfl LinearMap.id LinearMap.id states
    intros
    exact ⟨rfl, rfl⟩
  have hsecondM : (compositionSecondCall p q).variableProducts = 0 :=
    (placed_program_call_counts (χ := CompositionPool p q) q (compositionSecondInputs p q) Sum.inr Sum.inr).2.trans hq
  have hsecond := separated_from_no_products (compositionConstants p q) (compositionSecondCall p q)
    (fun x y => Schedule.execute (compositionConstants p q) (compositionFirstCall p q) (states x y)) hsecondM
  have hs := separated_from_append (compositionConstants p q) _ _ states hfirst hsecond
  have hraw := (separated_from_zero (compositionConstants p q) (compositionSchedule p q)).2 hs
  exact assemble_program_separated (Fintype.equivFin (CompositionRegisters p q)) (Fintype.equivFin (CompositionPool p q))
    (compositionConstants p q) (compositionSchedule p q) (fun o => .inr (.inr (.inl o))) hraw

theorem compose_separated_pre_linear [CommRing R] {κ : Type a} [Fintype κ] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] :
    Statements.ComposeSeparatedPreLinear (R := R) (ι := ι) (κ := κ) (ο := ο) := by
  intro p q A B hp hq hprep
  let C := compositionConstants p q
  let states (x y : ι → R) : (Bool × ι) ⊕ CompositionRegisters p q → R := Sum.elim (pairedInput x y) (fun _ => 0)
  have hfirstM : (compositionFirstCall p q).variableProducts = 0 :=
    (placed_program_call_counts (χ := CompositionPool p q) p
      (Sum.inl : (Bool × ι) → (Bool × ι) ⊕ CompositionRegisters p q) Sum.inl Sum.inl).2.trans hp
  have hfirst := separated_from_no_products C (compositionFirstCall p q) states hfirstM
  have hsecond : Schedule.SeparatedFrom C (compositionSecondCall p q)
      (fun x y => Schedule.execute C (compositionFirstCall p q) (states x y)) := by
    apply placed_program_call_separated_from q (compositionSecondInputs p q) Sum.inr Sum.inr hq
      (composition_placements p q).2 C rfl A B
      (fun x y => Schedule.execute C (compositionFirstCall p q) (states x y))
    intro x y j
    have h (side : Bool) := placed_program_call_correct p Sum.inl Sum.inl Sum.inl
      (composition_placements p q).1 C rfl (states x y) (side, j)
    have hv (side : Bool) := congrFun (hprep (fun i => states x y (.inl i))) (side, j)
    constructor
    · simpa only [compositionFirstCall, compositionSecondInputs, states, Sum.elim_inl, pairedInput, Bool.false_eq_true, ite_false, ite_true] using (h false).trans (hv false)
    · simpa only [compositionFirstCall, compositionSecondInputs, states, Sum.elim_inl, pairedInput, Bool.false_eq_true, ite_false, ite_true] using (h true).trans (hv true)
  have hs := separated_from_append C _ _ states hfirst hsecond
  have hraw := (separated_from_zero C (compositionSchedule p q)).2 hs
  exact assemble_program_separated (Fintype.equivFin (CompositionRegisters p q)) (Fintype.equivFin (CompositionPool p q))
    C (compositionSchedule p q) (fun o => .inr (.inr (.inl o))) hraw

end MachineProofs.Arithmetic.Proofs
