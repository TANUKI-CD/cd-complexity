module

public import specs.LoopAlgebras.Schedule
public import proofs.Arithmetic.Calls
public import proofs.LoopAlgebras.XorSchedule
public import proofs.LoopAlgebras.Coefficients
public import proofs.LoopAlgebras.Algorithm

/-! Proofs of the complete counted loop-algebra schedule in
`specs/LoopAlgebras/Schedule.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem loop_register_bound : Statements.LoopRegisterBound := by
  intro n w
  simp only [LoopRegisters, XorRegisters, SignedIndex, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, index_cardinality, Fintype.card_fin]
  have h := had_register_bound n
  omega

omit [CommRing R] in
theorem loop_pool_cardinality : Statements.LoopPoolCardinality (R := R) := by
  intro n p
  simp only [LoopPool, Fintype.card_sum, Fintype.card_bool, Fintype.card_option, Fintype.card_fin]
  omega

theorem loop_preparation_correct : Statements.LoopPreparationCorrect (R := R) := by
  intro half n p state side difference i
  have hs : SafePlacement
      (Sum.inl : (Bool × SignedIndex n) → (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)
      (fun j : Bool × Bool × Index n => loopPrepared n p.workspace j.1 j.2.1 j.2.2) := by
    refine ⟨?_, by intros; simp⟩
    intro a b h
    exact Sum.inl_injective h
  have h := placed_array_execution _ _ (id : LoopPool p → LoopPool p) hs (loopConstants half n p)
    Finset.univ.toList
    (fun j => if j.2.1 then
      (InputOperation.subtract (j.1, false, j.2.2) (j.1, true, j.2.2) :
        InputOperation (Bool × SignedIndex n) (LoopPool p))
      else .add (j.1, false, j.2.2) (j.1, true, j.2.2)) state (side, difference, i)
  cases difference <;> simpa [loopPrepare, InputOperation.eval] using h

theorem loop_xor_call_correct : Statements.LoopXorCallCorrect (R := R) := by
  intro half n p state i
  have hs : SafePlacement
      (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 false j.2) :
        (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)) (loopXorRegister n p.workspace) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact Sum.inl_injective (Sum.inr_injective h)
    · intro a b h
      cases Sum.inr_injective h
  have h := congrFun (placed_execution _ _ (fun _ : Fin 1 => Sum.inl true) hs
    (loopConstants half n p) (xorSchedule n) state) (.inr (xorSaved n false i))
  have he : loopConstants half n p ∘ (fun _ : Fin 1 => Sum.inl true) =
      (fun _ : Fin 1 => half ^ n) := by
    funext j
    rfl
  rw [he] at h
  exact h.trans (xor_schedule_correct half n _ i)

theorem loop_xor_preserves_prepared : Statements.LoopXorPreservesPrepared (R := R) := by
  intro half n p state side difference i
  apply placed_execution_outside _ (loopXorRegister n p.workspace)
    (fun _ : Fin 1 => Sum.inl true) (loopConstants half n p) (xorSchedule n) state
    (.inr (loopPrepared n p.workspace side difference i))
  intro r h
  cases Sum.inr_injective h

theorem loop_cd_call_correct : Statements.LoopCDCallCorrect (R := R) := by
  intro half n p state i
  have hs : SafePlacement
      (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 true j.2) :
        (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)) (loopCDRegister n p.workspace) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
    · intro a b h
      cases Sum.inr_injective h
  have h := congrFun (placed_execution _ _ Sum.inr hs (loopConstants half n p)
    p.callSchedule state) (.inr (.inl i))
  have he : loopConstants half n p ∘ Sum.inr = p.callConstants := rfl
  rw [he] at h
  exact h.trans (program_call_correct p _ i)

theorem loop_cd_preserves_xor : Statements.LoopCDPreservesXor (R := R) := by
  intro half n p state r
  apply placed_execution_outside _ (loopCDRegister n p.workspace) Sum.inr
    (loopConstants half n p) p.callSchedule state (.inr (loopXorRegister n p.workspace r))
  intro s h
  cases Sum.inr_injective (Sum.inr_injective h)

theorem loop_combine_correct : Statements.LoopCombineCorrect (R := R) := by
  intro half n p state side i
  have hs : SafePlacement (loopRecombineInputs n p.workspace) (loopCombined n p.workspace) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
    · intro j s h
      cases hj : j.1 <;> simp only [loopRecombineInputs, hj, ite_true] at h
      · cases Sum.inr_injective (Sum.inr_injective h)
      · cases Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
  have h := placed_array_execution _ _ (id : LoopPool p → LoopPool p) hs (loopConstants half n p)
    Finset.univ.toList
    (fun j : SignedIndex n => if j.1 then
      (InputOperation.subtract (false, j.2) (true, j.2) : InputOperation (Bool × Index n) (LoopPool p))
      else .add (false, j.2) (true, j.2)) state (side, i)
  cases side <;> simpa [loopCombine, InputOperation.eval] using h

theorem loop_scale_correct : Statements.LoopScaleCorrect (R := R) := by
  intro half n p state i
  have hs : SafePlacement
      (fun j => (Sum.inr (loopCombined n p.workspace j) :
        (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)) (loopOutput n p.workspace) := by
    refine ⟨?_, ?_⟩
    · intro a b h
      exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
    · intro j s h
      cases Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
  have h := placed_array_execution _ _ (id : LoopPool p → LoopPool p) hs (loopConstants half n p)
    Finset.univ.toList
    (fun j => (InputOperation.scale (.inl false) j : InputOperation (SignedIndex n) (LoopPool p))) state i
  simpa [loopScale, InputOperation.eval, loopConstants] using h

omit [CommRing R] in
theorem loop_phase_counts : Statements.LoopPhaseCounts (R := R) := by
  intro n p
  have hp := placed_array_counts
    (Sum.inl : (Bool × SignedIndex n) → (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)
    (fun j : Bool × Bool × Index n => loopPrepared n p.workspace j.1 j.2.1 j.2.2)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j => if j.2.1 then
      (InputOperation.subtract (j.1, false, j.2.2) (j.1, true, j.2.2) :
        InputOperation (Bool × SignedIndex n) (LoopPool p))
      else .add (j.1, false, j.2.2) (j.1, true, j.2.2))
  have hx := placed_schedule_counts
    (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 false j.2) :
      (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopXorRegister n p.workspace) (fun _ : Fin 1 => (Sum.inl true : LoopPool p)) (xorSchedule n)
  have hd := placed_schedule_counts
    (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 true j.2) :
      (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopCDRegister n p.workspace) (Sum.inr : Option (Fin p.constantCount) → LoopPool p) p.callSchedule
  have hc := placed_array_counts (loopRecombineInputs n p.workspace) (loopCombined n p.workspace)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j : SignedIndex n => if j.1 then
      (InputOperation.subtract (false, j.2) (true, j.2) : InputOperation (Bool × Index n) (LoopPool p))
      else .add (false, j.2) (true, j.2))
  have hs := placed_array_counts
    (fun j => (Sum.inr (loopCombined n p.workspace j) : (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopOutput n p.workspace) (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j => (InputOperation.scale (.inl false) j : InputOperation (SignedIndex n) (LoopPool p)))
  simp only [apply_ite] at hp hc
  refine ⟨?_, hx.1.trans (xor_schedule_counts n).1,
    hd.1.trans (program_call_counts p).1, ?_, ?_⟩
  · simpa [loopPrepare, apply_ite, InputOperation.cost, index_cardinality, ← Nat.mul_assoc] using hp.1
  · simpa [loopCombine, apply_ite, InputOperation.cost, index_cardinality] using hc.1
  · simpa [loopScale, InputOperation.cost, index_cardinality] using hs.1

omit [CommRing R] in
theorem loop_schedule_counts : Statements.LoopScheduleCounts (R := R) := by
  intro n p
  rcases loop_phase_counts n p with ⟨hp, hx, hd, hc, hs⟩
  simp only [loopSchedule, (schedule_append_counts _ _).1, hp, hx, hd, hc, hs]
  ring

theorem loop_schedule_evaluation : Statements.LoopScheduleEvaluation (R := R) := by
  intro half n p state i
  let constants := loopConstants half n p
  let s₁ := Schedule.execute constants (loopPrepare n p) state
  let s₂ := Schedule.execute constants (loopXorCall n p) s₁
  let s₃ := Schedule.execute constants (loopCDCall n p) s₂
  let s₄ := Schedule.execute constants (loopCombine n p) s₃
  let s₅ := Schedule.execute constants (loopScale n p) s₄
  let x : LoopCoordinates R n := fun j => state (.inl (false, j))
  let y : LoopCoordinates R n := fun j => state (.inl (true, j))
  have hsum (side : Bool) : (fun j => s₁ (.inr (loopPrepared n p.workspace side false j))) =
      quotientCoordinates (fun j => state (.inl (side, j))) := by
    funext j
    exact loop_preparation_correct half n p state side false j
  have hdiff (side : Bool) : (fun j => s₂ (.inr (loopPrepared n p.workspace side true j))) =
      evaluationCoordinates (fun j => state (.inl (side, j))) := by
    funext j
    exact (loop_xor_preserves_prepared half n p s₁ side true j).trans
      (loop_preparation_correct half n p state side true j)
  have hf (j : Index n) : s₃ (.inr (loopXorRegister n p.workspace (xorSaved n false j))) =
      hadamardProduct half n (quotientCoordinates x) (quotientCoordinates y) j := by
    have h := (loop_cd_preserves_xor half n p s₂ (xorSaved n false j)).trans
      (loop_xor_call_correct half n p s₁ j)
    rw [hsum false, hsum true] at h
    exact h
  have hg (j : Index n) : s₃ (.inr (loopCDRegister n p.workspace (.inl j))) =
      (fun a b => p.run (fun j => if j.1 then b j.2 else a j.2)) (evaluationCoordinates x) (evaluationCoordinates y) j := by
    have h := loop_cd_call_correct half n p s₂ j
    have hin : (fun a : Bool × Index n => s₂ (.inr (loopPrepared n p.workspace a.1 true a.2))) =
        (fun a => if a.1 then evaluationCoordinates y a.2 else evaluationCoordinates x a.2) := by
      funext a
      cases hside : a.1
      · simpa only [hside, Bool.false_eq_true, ite_false] using congrFun (hdiff false) a.2
      · simpa only [hside, ite_true] using congrFun (hdiff true) a.2
    exact h.trans (congrFun (congrArg p.run hin) j)
  have hjoin : s₅ (.inr (loopOutput n p.workspace i)) =
      loopAlgorithm half n ((fun a b => p.run (fun j => if j.1 then b j.2 else a j.2))) x y i := by
    rcases i with ⟨side, j⟩
    have hs := loop_scale_correct half n p s₄ (side, j)
    have hc := loop_combine_correct half n p s₃ side j
    have ht : s₄ (.inr (loopCombined n p.workspace (side, j))) =
        if side then
          hadamardProduct half n (quotientCoordinates x) (quotientCoordinates y) j -
            (fun a b => p.run (fun j => if j.1 then b j.2 else a j.2)) (evaluationCoordinates x) (evaluationCoordinates y) j
        else hadamardProduct half n (quotientCoordinates x) (quotientCoordinates y) j +
            (fun a b => p.run (fun j => if j.1 then b j.2 else a j.2)) (evaluationCoordinates x) (evaluationCoordinates y) j := by
      simpa only [loopRecombineInputs, Bool.false_eq_true, ite_true, ite_false, hf, hg] using hc
    exact hs.trans (congrArg (fun r => half * r) ht) |>.trans
      (by cases side <;> rfl)
  simp only [loopSchedule, execute_append]
  change s₅ (.inr (loopOutput n p.workspace i)) = _
  exact hjoin

theorem loop_schedule_correct (half : R) : Statements.LoopScheduleCorrect half := by
  intro hh n p hp state i
  have hM : (fun x y => p.run (fun j => if j.1 then y j.2 else x j.2)) =
      CayleyDickson.multiply (fun _ => (-1 : R)) n := by
    funext x y
    simpa using hp (fun j => if j.1 then y j.2 else x j.2)
  rw [loop_schedule_evaluation, hM]
  exact congrFun (loop_algorithm_correct half hh n _ (by intros; rfl) _ _) i

theorem loop_program_evaluation : Statements.LoopProgramEvaluation (R := R) := by
  intro half n p
  have h := assemble_program_correct (Fintype.equivFin (LoopRegisters n p.workspace))
    (Fintype.equivFin (LoopPool p)) (loopConstants half n p) (loopSchedule n p)
    (fun i => .inr (loopOutput n p.workspace i))
  have hc := assemble_program_counts (Fintype.equivFin (LoopRegisters n p.workspace))
    (Fintype.equivFin (LoopPool p)) (loopConstants half n p) (loopSchedule n p)
    (fun i => .inr (loopOutput n p.workspace i))
  refine ⟨?_, hc.1.trans (loop_schedule_counts n p), ?_⟩
  · intro input
    funext i
    exact (congrFun (h input) i).trans
      (loop_schedule_evaluation half n p (Sum.elim input (fun _ => 0)) i)
  · apply hc.2.2.trans_le
    rw [loop_pool_cardinality]
    have hr := loop_register_bound n p.workspace
    have hpow : 0 < 2 ^ n := pow_pos (by decide) n
    dsimp only [Program.auxiliaryStorage]
    omega

theorem loop_program_correct (half : R) : Statements.LoopProgramCorrect half := by
  intro hh n p hp
  have h := assemble_program_correct (Fintype.equivFin (LoopRegisters n p.workspace))
    (Fintype.equivFin (LoopPool p)) (loopConstants half n p) (loopSchedule n p)
    (fun i => .inr (loopOutput n p.workspace i))
  have hc := assemble_program_counts (Fintype.equivFin (LoopRegisters n p.workspace))
    (Fintype.equivFin (LoopPool p)) (loopConstants half n p) (loopSchedule n p)
    (fun i => .inr (loopOutput n p.workspace i))
  refine ⟨?_, hc.1.trans (loop_schedule_counts n p), ?_⟩
  · intro input
    funext i
    exact (congrFun (h input) i).trans
      (loop_schedule_correct half hh n p hp (Sum.elim input (fun _ => 0)) i)
  · apply hc.2.2.trans_le
    rw [loop_pool_cardinality]
    have hr := loop_register_bound n p.workspace
    have hpow : 0 < 2 ^ n := pow_pos (by decide) n
    dsimp only [Program.auxiliaryStorage]
    omega

theorem loop_resources_from_standard_cd : Statements.LoopResourcesFromStandardCD (R := R) := by
  intro hcd htwo
  obtain ⟨C_time, C_space, hfamily⟩ := hcd htwo
  obtain ⟨u, hu⟩ := htwo
  let half : R := ↑(u⁻¹)
  have hh : half * 2 = 1 := by
    dsimp only [half]
    rw [← hu]
    exact u.inv_mul
  refine ⟨C_time + 13, C_space + 18, ?_⟩
  intro n hn
  obtain ⟨p, hp, _, ht, hs⟩ := hfamily n hn
  have hloop := loop_program_correct half hh n p hp
  refine ⟨loopProgram half n p, hloop.1, ?_, ?_⟩
  · rw [hloop.2.1]
    have hN : 2 ^ n ≤ n * 2 ^ n := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ n) hn
    calc
      p.cost + 3 * n * 2 ^ n + 10 * 2 ^ n ≤
          C_time * n * 2 ^ n + 3 * n * 2 ^ n + 10 * (n * 2 ^ n) :=
        Nat.add_le_add (Nat.add_le_add_right ht _) (Nat.mul_le_mul_left 10 hN)
      _ = (C_time + 13) * n * 2 ^ n := by ring
  · calc
      (loopProgram half n p).auxiliaryStorage ≤ p.auxiliaryStorage + 18 * 2 ^ n := hloop.2.2
      _ ≤ C_space * 2 ^ n + 18 * 2 ^ n := Nat.add_le_add_right hs _
      _ = (C_space + 18) * 2 ^ n := by ring

theorem loop_resources_from_general : Statements.LoopResourcesFromGeneral (R := R) := by
  intro h
  exact loop_resources_from_standard_cd (standard_cd_from_general h)

end MachineProofs.LoopAlgebras.Proofs
