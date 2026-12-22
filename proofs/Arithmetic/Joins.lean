module

public import specs.Arithmetic.Joins
public import proofs.Arithmetic.Composition

/-! Proofs of actual joined evaluations specified in
`specs/Arithmetic/Joins.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} {ι : Type v} {α : Type w} {ο : Type z}

theorem join_placements : Statements.JoinPlacements (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q
  simp [SafePlacement, Function.Injective]

theorem join_schedule_correct [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] :
    Statements.JoinScheduleCorrect (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q state o
  let C := joinConstants p q
  let s := Schedule.execute C (joinFirstCall p q) state
  have hp (i : α) : s (.inr (.inl (.inl i))) = p.run (fun i => state (.inl i)) i :=
    placed_program_call_correct p Sum.inl Sum.inl Sum.inl (join_placements p q).1 C rfl state i
  have hq (i : ο) := placed_program_call_correct q
    (Sum.inl : ι → ι ⊕ JoinRegisters p q) Sum.inr Sum.inr (join_placements p q).2 C rfl s i
  rw [joinSchedule, execute_append]
  cases o with
  | inl i =>
    have ho := placed_program_call_outside q (Sum.inl : ι → ι ⊕ JoinRegisters p q) Sum.inr Sum.inr C s
      (.inr (.inl (.inl i))) (by intros; simp)
    exact ho.trans (hp i)
  | inr i =>
    have hin : (fun j => s (.inl j)) = fun j => state (.inl j) :=
      funext (fun j => execute_input C (joinFirstCall p q) state j)
    exact (hq i).trans (congrFun (congrArg q.run hin) i)

theorem join_program_correct [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] :
    Statements.JoinProgramCorrect (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q input
  have h := assemble_program_correct (Fintype.equivFin (JoinRegisters p q)) (Fintype.equivFin (JoinPool p q))
    (joinConstants p q) (joinSchedule p q) (joinOutputs p q)
  funext o
  exact (congrFun (h input) o).trans (join_schedule_correct p q (Sum.elim input (fun _ => 0)) o)

theorem join_program_counts [CommRing R] [Fintype α] [Fintype ο] :
    Statements.JoinProgramCounts (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q
  have hc := assemble_program_counts (Fintype.equivFin (JoinRegisters p q)) (Fintype.equivFin (JoinPool p q))
    (joinConstants p q) (joinSchedule p q) (joinOutputs p q)
  have hl := assemble_program_linear_counts (Fintype.equivFin (JoinRegisters p q)) (Fintype.equivFin (JoinPool p q))
    (joinConstants p q) (joinSchedule p q) (joinOutputs p q)
  have hp := placed_program_call_counts (χ := JoinPool p q) p (Sum.inl : ι → ι ⊕ JoinRegisters p q) Sum.inl Sum.inl
  have hpl := placed_program_call_linear_counts (χ := JoinPool p q) p (Sum.inl : ι → ι ⊕ JoinRegisters p q) Sum.inl Sum.inl
  have hq := placed_program_call_counts (χ := JoinPool p q) q (Sum.inl : ι → ι ⊕ JoinRegisters p q) Sum.inr Sum.inr
  have hql := placed_program_call_linear_counts (χ := JoinPool p q) q (Sum.inl : ι → ι ⊕ JoinRegisters p q) Sum.inr Sum.inr
  refine ⟨hc.1.trans ?_, hc.2.1.trans ?_, hl.1.trans ?_, hl.2.trans ?_, hc.2.2.trans ?_⟩
  · simpa only [joinSchedule, joinFirstCall, joinSecondCall, (schedule_append_counts _ _).1] using congrArg₂ (fun a b : ℕ => a + b) hp.1 hq.1
  · simpa only [joinSchedule, joinFirstCall, joinSecondCall, (schedule_append_counts _ _).2] using congrArg₂ (fun a b : ℕ => a + b) hp.2 hq.2
  · simpa only [joinSchedule, joinFirstCall, joinSecondCall, (schedule_linear_counts_append _ _).1] using congrArg₂ (fun a b : ℕ => a + b) hpl.1 hql.1
  · simpa only [joinSchedule, joinFirstCall, joinSecondCall, (schedule_linear_counts_append _ _).2] using congrArg₂ (fun a b : ℕ => a + b) hpl.2 hql.2
  · simp only [JoinPool, JoinRegisters, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Program.auxiliaryStorage]
    omega

theorem join_program_separated [CommRing R] [Fintype α] [Fintype ο]
    [DecidableEq ι] [DecidableEq α] [DecidableEq ο] :
    Statements.JoinProgramSeparated (R := R) (ι := ι) (α := α) (ο := ο) := by
  intro p q hp hq
  let C := joinConstants p q
  let states (x y : ι → R) : (Bool × ι) ⊕ JoinRegisters p q → R := Sum.elim (pairedInput x y) (fun _ => 0)
  have hfirst : Schedule.SeparatedFrom C (joinFirstCall p q) states := by
    apply placed_program_call_separated_from p Sum.inl Sum.inl Sum.inl hp (join_placements p q).1
      C rfl LinearMap.id LinearMap.id states
    intros
    exact ⟨rfl, rfl⟩
  have hsecond : Schedule.SeparatedFrom C (joinSecondCall p q)
      (fun x y => Schedule.execute C (joinFirstCall p q) (states x y)) := by
    apply placed_program_call_separated_from q Sum.inl Sum.inr Sum.inr hq (join_placements p q).2
      C rfl LinearMap.id LinearMap.id (fun x y => Schedule.execute C (joinFirstCall p q) (states x y))
    intro x y j
    rw [execute_input, execute_input]
    exact ⟨rfl, rfl⟩
  have hs := separated_from_append C _ _ states hfirst hsecond
  exact assemble_program_separated (Fintype.equivFin (JoinRegisters p q)) (Fintype.equivFin (JoinPool p q))
    C (joinSchedule p q) (joinOutputs p q) ((separated_from_zero C _).2 hs)

end MachineProofs.Arithmetic.Proofs
