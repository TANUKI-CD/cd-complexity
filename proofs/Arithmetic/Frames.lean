module

public import specs.Arithmetic.Frames
public import proofs.Arithmetic.Tabulation

/-! Correctness and resource proofs for the finite-frame compiler
specified in `specs/Arithmetic/Frames.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t
variable {R : Type u} {ι : Type v} {σ : Type z} {ο : Type w} {χ : Type t}
variable {registerCount constantCount : ℕ}

theorem frame_placement : Statements.FramePlacement (ι := ι) (σ := σ) (ο := ο)
    (registerCount := registerCount) := by
  intro registers
  refine ⟨?_, ?_⟩
  · intro a b h
    exact registers.injective (Sum.inr_injective h)
  · intros; simp

theorem output_placement : Statements.OutputPlacement (ι := ι) (σ := σ) (ο := ο)
    (registerCount := registerCount) := by
  intro registers
  refine ⟨Sum.inl_injective, ?_⟩
  intro i o
  cases i <;> simp [frameAddresses, placeAddresses]

theorem frame_initial_state [Zero R] : Statements.FrameInitialState (R := R) (ι := ι)
    (σ := σ) (ο := ο) (registerCount := registerCount) := by
  intro registers input
  funext r
  cases r <;> rfl

theorem frame_execution [CommRing R] [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] :
    Statements.FrameExecution (R := R) (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients constants code state
  have h := placed_execution (Sum.inl : ι → ι ⊕ (ο ⊕ Fin registerCount))
    (fun s : σ => (Sum.inr (registers s) : ο ⊕ Fin registerCount)) coefficients
    (frame_placement registers) (fun j => constants (coefficients.symm j)) code state
  simpa only [placeFrameCode, frameAddresses, Function.comp_def, Equiv.symm_apply_apply] using h

theorem copy_frame_outputs_execution [CommRing R]
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] [Fintype ο] :
    Statements.CopyFrameOutputsExecution (R := R) (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients constants outputs state o
  have h := placed_execution (frameAddresses (ο := ο) registers)
    (Sum.inl : ο → ο ⊕ Fin registerCount) coefficients (output_placement registers)
    (fun j => constants (coefficients.symm j))
    (tabulateSchedule Finset.univ.toList id
      (fun o => (InputOperation.copy (outputs o) : InputOperation (ι ⊕ σ) χ))) state
  have hpool : (fun j => constants (coefficients.symm j)) ∘ coefficients = constants := by
    funext c
    simp
  rw [hpool] at h
  have ho := congrFun h (.inr o)
  have ht := tabulated_execution constants Finset.univ.toList (id : ο → ο)
    (fun o => (InputOperation.copy (outputs o) : InputOperation (ι ⊕ σ) χ)) Function.injective_id
    (state ∘ placeAddresses (frameAddresses registers) (Sum.inl : ο → ο ⊕ Fin registerCount)) o
  have hr : Schedule.execute constants
      (tabulateSchedule Finset.univ.toList id
        (fun o => (InputOperation.copy (outputs o) : InputOperation (ι ⊕ σ) χ)))
      (state ∘ placeAddresses (frameAddresses registers) (Sum.inl : ο → ο ⊕ Fin registerCount))
      (.inr o) = state (frameAddresses registers (outputs o)) := by
    simpa [Function.comp_def, placeAddresses, InputOperation.eval] using ht
  simpa [copyFrameOutputs, Function.comp_def, placeAddresses] using ho.trans hr

theorem frame_counts [Fintype ο] :
    Statements.FrameCounts (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients code outputs
  have hraw := placed_schedule_counts (Sum.inl : ι → ι ⊕ (ο ⊕ Fin registerCount))
    (fun s : σ => (Sum.inr (registers s) : ο ⊕ Fin registerCount)) coefficients code
  have hcopy := placed_schedule_counts (frameAddresses (ο := ο) registers)
    (Sum.inl : ο → ο ⊕ Fin registerCount) coefficients
    (tabulateSchedule Finset.univ.toList id
      (fun o => (InputOperation.copy (outputs o) : InputOperation (ι ⊕ σ) χ)))
  have ht := tabulated_counts Finset.univ.toList id
    (fun o => (InputOperation.copy (outputs o) : InputOperation (ι ⊕ σ) χ))
  refine ⟨hraw.1, hraw.2, ?_, ?_⟩
  · dsimp only [copyFrameOutputs]
    rw [hcopy.1, ht.1]
    simp [InputOperation.cost]
  · dsimp only [copyFrameOutputs]
    rw [hcopy.2, ht.2]
    simp [InputOperation.variableProducts]

theorem assemble_program_correct [CommRing R]
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] [Fintype ο] :
    Statements.AssembleProgramCorrect (R := R) (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients constants code outputs input
  funext o
  simp only [Program.run, Program.prefixState, List.take_length]
  change Schedule.execute (fun j => constants (coefficients.symm j))
    (placeFrameCode registers coefficients code ++ copyFrameOutputs registers coefficients outputs)
    (Sum.elim input (fun _ => 0)) (.inr (.inl o)) = _
  rw [execute_append, copy_frame_outputs_execution]
  have h := frame_execution (ο := ο) registers coefficients constants code (Sum.elim input (fun _ => 0))
  rw [frame_initial_state] at h
  exact congrFun h (outputs o)

theorem assemble_program_counts [Fintype ο] :
    Statements.AssembleProgramCounts (R := R) (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients constants code outputs
  rcases frame_counts registers coefficients code outputs with ⟨hc, hm, hcc, hcm⟩
  refine ⟨?_, ?_, rfl⟩
  · simpa only [Program.cost, assembleProgram, Schedule.cost, List.map_append, List.sum_append,
      Nat.add_zero] using congrArg₂ (· + ·) hc hcc
  · simpa only [Program.variableProducts, assembleProgram, Schedule.variableProducts,
      List.map_append, List.sum_append, Nat.add_zero] using congrArg₂ (· + ·) hm hcm

theorem assemble_program_prefix [CommRing R]
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] [Fintype ο] :
    Statements.AssembleProgramPrefix (R := R) (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients constants code outputs input k hk
  change Schedule.execute (fun j => constants (coefficients.symm j))
      ((placeFrameCode registers coefficients code ++ copyFrameOutputs registers coefficients outputs).take k)
      (Sum.elim input (fun _ => 0)) ∘ frameAddresses registers = _
  rw [List.take_append_of_le_length (by simpa [placeFrameCode] using hk)]
  rw [show (placeFrameCode (ο := ο) registers coefficients code).take k =
    placeFrameCode registers coefficients (code.take k) by simp [placeFrameCode, List.map_take]]
  rw [frame_execution, frame_initial_state]

theorem copy_frame_outputs_no_multiply [Fintype ο] :
    Statements.CopyFrameOutputsNoMultiply (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients outputs d a b h
  dsimp only [copyFrameOutputs, tabulateSchedule] at h
  rcases List.mem_map.mp h with ⟨op, hop, he⟩
  rcases List.mem_map.mp hop with ⟨o, _, ho⟩
  subst op
  simp [InputOperation.emit, Instruction.place] at he

theorem assemble_program_separated [CommRing R]
    [DecidableEq ι] [DecidableEq σ] [DecidableEq ο] [Fintype ο] :
    Statements.AssembleProgramSeparated (R := R) (ι := ι) (σ := σ) (ο := ο) (χ := χ)
      (registerCount := registerCount) (constantCount := constantCount) := by
  intro registers coefficients constants code outputs hsep k d a b hcode
  change (placeFrameCode registers coefficients code ++
    copyFrameOutputs registers coefficients outputs)[k]? = some (.multiply d a b) at hcode
  by_cases hk : k < code.length
  · rw [List.getElem?_append_left (by simpa [placeFrameCode] using hk)] at hcode
    dsimp only [placeFrameCode] at hcode
    rw [List.getElem?_map, Option.map_eq_some_iff] at hcode
    rcases hcode with ⟨op, hop, he⟩
    cases op with
    | constant d c => simp [Instruction.place] at he
    | copy d a => simp [Instruction.place] at he
    | add d a b => simp [Instruction.place] at he
    | subtract d a b => simp [Instruction.place] at he
    | scale d c a => simp [Instruction.place] at he
    | multiply dst left right =>
      simp only [Instruction.place] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      obtain ⟨L, M, hLM⟩ := hsep k dst left right hop
      refine ⟨L, M, ?_⟩
      intro x y
      dsimp only
      have hp := assemble_program_prefix registers coefficients constants code outputs
        (fun j : Bool × ι => if j.1 then y j.2 else x j.2) k hk.le
      have hl := congrFun hp left
      have hr := congrFun hp right
      exact ⟨hl.trans (hLM x y).1, hr.trans (hLM x y).2⟩
  · rw [List.getElem?_append_right (by simpa [placeFrameCode] using Nat.le_of_not_gt hk)] at hcode
    exact (copy_frame_outputs_no_multiply registers coefficients outputs d a b
      (List.mem_of_getElem? hcode)).elim

end MachineProofs.Arithmetic.Proofs
