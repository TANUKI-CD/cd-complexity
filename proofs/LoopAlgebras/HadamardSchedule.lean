module

public import specs.LoopAlgebras.HadamardSchedule
public import proofs.Arithmetic.Frames
public import proofs.LoopAlgebras.Hadamard
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring

/-! Proofs of the concrete transform schedule and reusable-frame
invariants specified in `specs/LoopAlgebras/HadamardSchedule.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem index_cardinality : Statements.IndexCardinality := by
  intro n
  simp [Index]

theorem had_register_bound : Statements.HadRegisterBound := by
  intro n
  induction n with
  | zero =>
    change Fintype.card (Index 0) ≤ 3 * 2 ^ 0
    rw [index_cardinality]
    decide
  | succ n ih =>
    have hc : Fintype.card (HadRegisters (n + 1)) =
        Fintype.card (Index (n + 1)) +
          (Fintype.card (Index n) + Fintype.card (HadRegisters n)) := by
      change Fintype.card (Index (n + 1) ⊕ (Index n ⊕ HadRegisters n)) = _
      simp only [Fintype.card_sum]
    rw [hc, index_cardinality, index_cardinality, pow_succ]
    omega

theorem had_child_placement : Statements.HadChildPlacement := by
  intro n
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro i s h
    cases Sum.inr_injective (Sum.inr_injective h)

theorem had_prepare_placement : Statements.HadPreparePlacement := by
  intro n
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Sum.inl_injective (Sum.inr_injective h)
  · intros; simp

theorem had_save_placement : Statements.HadSavePlacement := by
  intro n side
  refine ⟨?_, ?_⟩
  · intro a b h
    exact (Fin.cons_inj.mp (Sum.inl_injective h)).2
  · intro i s h
    cases Sum.inr_injective h

theorem had_prepare_correct : Statements.HadPrepareCorrect (R := R) := by
  intro n minus state i
  have h := placed_array_execution Sum.inl (hadBuffer n) id (had_prepare_placement n)
    (Fin.elim0 : Fin 0 → R) Finset.univ.toList
    (fun j => if minus then
      (InputOperation.subtract (Fin.cons false j) (Fin.cons true j) :
        InputOperation (Index (n + 1)) (Fin 0))
      else .add (Fin.cons false j) (Fin.cons true j)) state i
  cases minus <;> simpa [hadPrepare, InputOperation.eval] using h

theorem had_save_correct : Statements.HadSaveCorrect (R := R) := by
  intro n side state i
  have h := placed_array_execution
    (fun j => (.inr (hadChildRegister n (hadOutput n j)) :
      Index (n + 1) ⊕ HadRegisters (n + 1)))
    (fun j => hadOutput (n + 1) (Fin.cons side j)) id (had_save_placement n side)
    (Fin.elim0 : Fin 0 → R) Finset.univ.toList
    (fun j => (InputOperation.copy j : InputOperation (Index n) (Fin 0))) state i
  simpa [hadSave, InputOperation.eval] using h

theorem had_child_call_correct : Statements.HadChildCallCorrect (R := R) := by
  intro n child hc state i
  have h := congrFun (placed_execution (hadChildInput n) (hadChildRegister n) id
    (had_child_placement n) (Fin.elim0 : Fin 0 → R) child state) (.inr (hadOutput n i))
  have he : (Fin.elim0 : Fin 0 → R) ∘ id = Fin.elim0 := rfl
  rw [he] at h
  exact h.trans (hc _ i)

theorem had_prepare_preserves_output : Statements.HadPreparePreservesOutput (R := R) := by
  intro n minus state i
  apply placed_array_outside (Sum.inl : Index (n + 1) → _) (hadBuffer n) id
    (Fin.elim0 : Fin 0 → R) Finset.univ.toList _ state (.inr (hadOutput (n + 1) i))
  intro j h
  cases Sum.inr_injective h

theorem had_child_preserves_output : Statements.HadChildPreservesOutput (R := R) := by
  intro n child state i
  apply placed_execution_outside (hadChildInput n) (hadChildRegister n) id
    (Fin.elim0 : Fin 0 → R) child state (.inr (hadOutput (n + 1) i))
  intro j h
  cases Sum.inr_injective h

theorem had_save_preserves_other : Statements.HadSavePreservesOther (R := R) := by
  intro n side state i
  apply placed_array_outside
    (fun j => (.inr (hadChildRegister n (hadOutput n j)) :
      Index (n + 1) ⊕ HadRegisters (n + 1)))
    (fun j => hadOutput (n + 1) (Fin.cons side j)) id
    (Fin.elim0 : Fin 0 → R) Finset.univ.toList _ state
    (.inr (hadOutput (n + 1) (Fin.cons (!side) i)))
  intro j h
  have hh := congrArg (fun k : Index (n + 1) => k 0)
    (Sum.inl_injective (Sum.inr_injective h))
  cases side <;> simp at hh

theorem had_phase_counts : Statements.HadPhaseCounts := by
  intro n side
  have hp := placed_array_counts
    (Sum.inl : Index (n + 1) → Index (n + 1) ⊕ HadRegisters (n + 1))
    (hadBuffer n) (id : Fin 0 → Fin 0) Finset.univ.toList
    (fun j => if side then
      (InputOperation.subtract (Fin.cons false j) (Fin.cons true j) :
        InputOperation (Index (n + 1)) (Fin 0))
      else .add (Fin.cons false j) (Fin.cons true j))
  have hs := placed_array_counts
    (fun j => (.inr (hadChildRegister n (hadOutput n j)) :
      Index (n + 1) ⊕ HadRegisters (n + 1)))
    (fun j => hadOutput (n + 1) (Fin.cons side j)) (id : Fin 0 → Fin 0) Finset.univ.toList
    (fun j => (InputOperation.copy j : InputOperation (Index n) (Fin 0)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases side <;> simpa [hadPrepare, InputOperation.cost, index_cardinality] using hp.1
  · cases side <;> simpa [hadPrepare, InputOperation.variableProducts] using hp.2
  · simpa [hadSave, InputOperation.cost] using hs.1
  · simpa [hadSave, InputOperation.variableProducts] using hs.2

theorem had_schedule_counts : Statements.HadScheduleCounts := by
  intro n
  induction n with
  | zero =>
    have h := tabulated_counts (Finset.univ.toList : List (Index 0))
      (id : Index 0 → HadRegisters 0) (fun i => (InputOperation.copy i : InputOperation (Index 0) (Fin 0)))
    constructor
    · exact h.1.trans (by simp [InputOperation.cost])
    · exact h.2.trans (by simp [InputOperation.variableProducts])
  | succ n ih =>
    have hc := placed_schedule_counts (hadChildInput n) (hadChildRegister n)
      (id : Fin 0 → Fin 0) (hadSchedule n)
    have hplus := had_phase_counts n false
    have hminus := had_phase_counts n true
    have hcc : Schedule.cost (hadChildCall n (hadSchedule n)) = n * 2 ^ n := hc.1.trans ih.1
    have hcm : Schedule.variableProducts (hadChildCall n (hadSchedule n)) = 0 := hc.2.trans ih.2
    refine ⟨?_, ?_⟩
    · simp only [hadSchedule, (schedule_append_counts _ _).1, hplus.1, hplus.2.2.1,
        hminus.1, hminus.2.2.1, hcc, pow_succ]
      ring
    · simp only [hadSchedule, (schedule_append_counts _ _).2, hplus.2.1, hplus.2.2.2,
        hminus.2.1, hminus.2.2.2, hcm, Nat.add_zero]

theorem had_schedule_correct : Statements.HadScheduleCorrect (R := R) := by
  intro n
  induction n with
  | zero =>
    intro state i
    have hi : i = (default : Index 0) := Subsingleton.elim _ _
    subst i
    simp [hadSchedule, hadOutput, hadamard, tabulateSchedule, Schedule.execute,
      InputOperation.emit, Instruction.step]
    simp only [Function.update_apply]
    split_ifs with he
    · exact congrArg (fun j : Index 0 => state (.inl j)) (Subsingleton.elim _ _)
    · exact (he (Subsingleton.elim _ _)).elim
  | succ n ih =>
    intro state i
    let s₁ := Schedule.execute (Fin.elim0 : Fin 0 → R) (hadPrepare n false) state
    let s₂ := Schedule.execute (Fin.elim0 : Fin 0 → R) (hadChildCall n (hadSchedule n)) s₁
    let s₃ := Schedule.execute (Fin.elim0 : Fin 0 → R) (hadSave n false) s₂
    let s₄ := Schedule.execute (Fin.elim0 : Fin 0 → R) (hadPrepare n true) s₃
    let s₅ := Schedule.execute (Fin.elim0 : Fin 0 → R) (hadChildCall n (hadSchedule n)) s₄
    let s₆ := Schedule.execute (Fin.elim0 : Fin 0 → R) (hadSave n true) s₅
    have hinput (j : Index (n + 1)) : s₃ (.inl j) = state (.inl j) := by
      dsimp only [s₃, s₂, s₁]
      simp only [execute_input]
    have hplus (j : Index n) : s₃ (.inr (hadOutput (n + 1) (Fin.cons false j))) =
        hadamard n (CayleyDickson.left (fun k => state (.inl k)) +
          CayleyDickson.right (fun k => state (.inl k))) j := by
      dsimp only [s₃, s₂]
      rw [had_save_correct, had_child_call_correct n (hadSchedule n) ih]
      apply congrArg (fun x => hadamard n x j)
      funext k
      exact had_prepare_correct n false state k
    have hminus (j : Index n) : s₆ (.inr (hadOutput (n + 1) (Fin.cons true j))) =
        hadamard n (CayleyDickson.left (fun k => state (.inl k)) -
          CayleyDickson.right (fun k => state (.inl k))) j := by
      dsimp only [s₆, s₅]
      rw [had_save_correct, had_child_call_correct n (hadSchedule n) ih]
      apply congrArg (fun x => hadamard n x j)
      funext k
      dsimp only [s₄]
      rw [had_prepare_correct]
      simp only [ite_true, hinput]
      rfl
    have hkeep (j : Index n) : s₆ (.inr (hadOutput (n + 1) (Fin.cons false j))) =
        s₃ (.inr (hadOutput (n + 1) (Fin.cons false j))) := by
      have hs : s₆ (.inr (hadOutput (n + 1) (Fin.cons false j))) =
          s₅ (.inr (hadOutput (n + 1) (Fin.cons false j))) :=
        had_save_preserves_other n true s₅ j
      exact hs.trans ((had_child_preserves_output n (hadSchedule n) s₄ (Fin.cons false j)).trans
        (had_prepare_preserves_output n true s₃ (Fin.cons false j)))
    simp only [hadSchedule, execute_append]
    change s₆ (.inr (hadOutput (n + 1) i)) = _
    rcases (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective i with ⟨⟨side, j⟩, rfl⟩
    cases side
    · change s₆ (.inr (hadOutput (n + 1) (Fin.cons false j))) =
        hadamard n (CayleyDickson.left (fun k => state (.inl k)) +
          CayleyDickson.right (fun k => state (.inl k))) j
      exact (hkeep j).trans (hplus j)
    · change s₆ (.inr (hadOutput (n + 1) (Fin.cons true j))) =
        hadamard n (CayleyDickson.left (fun k => state (.inl k)) -
          CayleyDickson.right (fun k => state (.inl k))) j
      exact hminus j

theorem had_program_correct : Statements.HadProgramCorrect (R := R) := by
  intro n
  have h := assemble_program_correct (Fintype.equivFin (HadRegisters n)) (Equiv.refl (Fin 0))
    (Fin.elim0 : Fin 0 → R) (hadSchedule n) (fun i => .inr (hadOutput n i))
  have hc := assemble_program_counts (Fintype.equivFin (HadRegisters n)) (Equiv.refl (Fin 0))
    (Fin.elim0 : Fin 0 → R) (hadSchedule n) (fun i => .inr (hadOutput n i))
  refine ⟨?_, hc.1.trans (had_schedule_counts n).1,
    hc.2.1.trans (had_schedule_counts n).2, ?_⟩
  · intro input
    funext i
    exact congrFun (h input) i |>.trans (had_schedule_correct n _ i)
  · exact hc.2.2.trans_le (by simpa using had_register_bound n)

end MachineProofs.LoopAlgebras.Proofs
