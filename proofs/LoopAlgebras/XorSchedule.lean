module

public import specs.LoopAlgebras.XorSchedule
public import proofs.LoopAlgebras.HadamardSchedule

/-! Proofs of the expanded XOR-convolution program in
`specs/LoopAlgebras/XorSchedule.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem xor_register_bound : Statements.XorRegisterBound := by
  intro n
  simp only [XorRegisters, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    index_cardinality]
  have h := had_register_bound n
  omega

theorem xor_input_placement : Statements.XorInputPlacement := by
  intro n side
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intros; simp

theorem xor_product_input_placement : Statements.XorProductInputPlacement := by
  intro n
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro i s h
    cases Sum.inr_injective (Sum.inr_injective h)

theorem xor_save_placement : Statements.XorSavePlacement := by
  intro n side
  refine ⟨?_, ?_⟩
  · intro a b h
    exact congrArg Prod.snd (Sum.inl_injective h)
  · intro i s h
    cases Sum.inr_injective h

theorem xor_multiply_placement : Statements.XorMultiplyPlacement := by
  intro n
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Sum.inl_injective (Sum.inr_injective h)
  · intro i s h
    cases Sum.inr_injective h

theorem xor_transform_correct : Statements.XorTransformCorrect (R := R) := by
  intro n inputs hs constants state i
  have h := congrFun (placed_execution inputs (xorTransformRegister n)
    (Fin.elim0 : Fin 0 → Fin 1) hs constants (hadSchedule n) state) (.inr (hadOutput n i))
  have he : constants ∘ (Fin.elim0 : Fin 0 → Fin 1) = (Fin.elim0 : Fin 0 → R) := by
    funext j
    exact j.elim0
  rw [he] at h
  exact h.trans (had_schedule_correct n _ i)

theorem xor_transform_preserves_saved : Statements.XorTransformPreservesSaved (R := R) := by
  intro n inputs constants state side i
  apply placed_execution_outside inputs (xorTransformRegister n)
    (Fin.elim0 : Fin 0 → Fin 1) constants (hadSchedule n) state (.inr (xorSaved n side i))
  intro r h
  cases Sum.inr_injective h

theorem xor_save_correct : Statements.XorSaveCorrect (R := R) := by
  intro n side constants state i
  have h := placed_array_execution
    (fun j => (.inr (xorTransformRegister n (hadOutput n j)) : (Bool × Index n) ⊕ XorRegisters n))
    (xorSaved n side) (id : Fin 1 → Fin 1) (xor_save_placement n side) constants Finset.univ.toList
    (fun j => (InputOperation.copy j : InputOperation (Index n) (Fin 1))) state i
  simpa only [xorSave, Finset.mem_toList, Finset.mem_univ, ite_true, InputOperation.eval] using h

theorem xor_save_preserves_other : Statements.XorSavePreservesOther (R := R) := by
  intro n side constants state i
  apply placed_array_outside
    (fun j => (.inr (xorTransformRegister n (hadOutput n j)) : (Bool × Index n) ⊕ XorRegisters n))
    (xorSaved n side) (id : Fin 1 → Fin 1) constants Finset.univ.toList _ state
    (.inr (xorSaved n (!side) i))
  intro j h
  have he := congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective h))
  cases side <;> simp at he

theorem xor_multiply_correct : Statements.XorMultiplyCorrect (R := R) := by
  intro n constants state i
  have h := placed_array_execution
    (fun j : Bool × Index n => (.inr (xorSaved n j.1 j.2) : (Bool × Index n) ⊕ XorRegisters n))
    (xorProducts n) (id : Fin 1 → Fin 1) (xor_multiply_placement n) constants Finset.univ.toList
    (fun j => (InputOperation.multiply (false, j) (true, j) :
      InputOperation (Bool × Index n) (Fin 1))) state i
  simpa only [xorMultiply, Finset.mem_toList, Finset.mem_univ, ite_true, InputOperation.eval] using h

theorem xor_normalize_correct : Statements.XorNormalizeCorrect (R := R) := by
  intro n constants state i
  have h := placed_array_execution
    (fun j => (.inr (xorTransformRegister n (hadOutput n j)) : (Bool × Index n) ⊕ XorRegisters n))
    (xorSaved n false) (id : Fin 1 → Fin 1) (xor_save_placement n false) constants Finset.univ.toList
    (fun j => (InputOperation.scale 0 j : InputOperation (Index n) (Fin 1))) state i
  simpa only [xorNormalize, Finset.mem_toList, Finset.mem_univ, ite_true, InputOperation.eval, Function.comp_apply,
    id_eq] using h

theorem xor_array_counts : Statements.XorArrayCounts := by
  intro n side
  have hs := placed_array_counts
    (fun j => (.inr (xorTransformRegister n (hadOutput n j)) : (Bool × Index n) ⊕ XorRegisters n))
    (xorSaved n side) (id : Fin 1 → Fin 1) Finset.univ.toList
    (fun j => (InputOperation.copy j : InputOperation (Index n) (Fin 1)))
  have hm := placed_array_counts
    (fun j : Bool × Index n => (.inr (xorSaved n j.1 j.2) : (Bool × Index n) ⊕ XorRegisters n))
    (xorProducts n) (id : Fin 1 → Fin 1) Finset.univ.toList
    (fun j => (InputOperation.multiply (false, j) (true, j) :
      InputOperation (Bool × Index n) (Fin 1)))
  have hn := placed_array_counts
    (fun j => (.inr (xorTransformRegister n (hadOutput n j)) : (Bool × Index n) ⊕ XorRegisters n))
    (xorSaved n false) (id : Fin 1 → Fin 1) Finset.univ.toList
    (fun j => (InputOperation.scale 0 j : InputOperation (Index n) (Fin 1)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [xorSave, InputOperation.cost] using hs.1
  · simpa [xorSave, InputOperation.variableProducts] using hs.2
  · simpa [xorMultiply, InputOperation.cost, index_cardinality] using hm.1
  · simpa [xorMultiply, InputOperation.variableProducts, index_cardinality] using hm.2
  · simpa [xorNormalize, InputOperation.cost, index_cardinality] using hn.1
  · simpa [xorNormalize, InputOperation.variableProducts] using hn.2

theorem xor_schedule_counts : Statements.XorScheduleCounts := by
  intro n
  have hc (inputs : Index n → (Bool × Index n) ⊕ XorRegisters n) :
      Schedule.cost (xorTransform n inputs) = n * 2 ^ n ∧
      Schedule.variableProducts (xorTransform n inputs) = 0 := by
    have h := placed_schedule_counts inputs (xorTransformRegister n)
      (Fin.elim0 : Fin 0 → Fin 1) (hadSchedule n)
    exact ⟨h.1.trans (had_schedule_counts n).1, h.2.trans (had_schedule_counts n).2⟩
  have hs := xor_array_counts n false
  have ht := xor_array_counts n true
  constructor
  · simp only [xorSchedule, (schedule_append_counts _ _).1, (hc _).1,
      hs.1, ht.1, hs.2.2.1, hs.2.2.2.2.1]
    ring
  · simp only [xorSchedule, (schedule_append_counts _ _).2, (hc _).2,
      hs.2.1, ht.2.1, hs.2.2.2.1, hs.2.2.2.2.2, Nat.zero_add, Nat.add_zero]

theorem xor_schedule_correct (half : R) : Statements.XorScheduleCorrect half := by
  intro n state i
  let constants : Fin 1 → R := fun _ => half ^ n
  let s₁ := Schedule.execute constants (xorTransform n (fun j => .inl (false, j))) state
  let s₂ := Schedule.execute constants (xorSave n false) s₁
  let s₃ := Schedule.execute constants (xorTransform n (fun j => .inl (true, j))) s₂
  let s₄ := Schedule.execute constants (xorSave n true) s₃
  let s₅ := Schedule.execute constants (xorMultiply n) s₄
  let s₆ := Schedule.execute constants (xorTransform n (fun j => .inr (xorProducts n j))) s₅
  let s₇ := Schedule.execute constants (xorNormalize n) s₆
  have hleft (j : Index n) : s₄ (.inr (xorSaved n false j)) =
      hadamard n (fun k => state (.inl (false, k))) j := by
    have hsave : s₄ (.inr (xorSaved n false j)) = s₃ (.inr (xorSaved n false j)) :=
      xor_save_preserves_other n true constants s₃ j
    exact hsave.trans ((xor_transform_preserves_saved n _ constants s₂ false j).trans
      ((xor_save_correct n false constants s₁ j).trans
        (xor_transform_correct n _ (xor_input_placement n false) constants state j)))
  have hright (j : Index n) : s₄ (.inr (xorSaved n true j)) =
      hadamard n (fun k => state (.inl (true, k))) j := by
    have h := (xor_save_correct n true constants s₃ j).trans
      (xor_transform_correct n _ (xor_input_placement n true) constants s₂ j)
    have hi : (fun k => s₂ (.inl (true, k))) = (fun k => state (.inl (true, k))) := by
      funext k
      dsimp only [s₂, s₁]
      simp only [execute_input]
    exact h.trans (congrArg (fun x => hadamard n x j) hi)
  have hp : (fun j => s₅ (.inr (xorProducts n j))) = coordinateProduct n
      (hadamard n (fun j => state (.inl (false, j))))
      (hadamard n (fun j => state (.inl (true, j)))) := by
    funext j
    exact (xor_multiply_correct n constants s₄ j).trans
      (congrArg₂ (· * ·) (hleft j) (hright j))
  have ht := xor_transform_correct n (fun j => .inr (xorProducts n j))
    (xor_product_input_placement n) constants s₅ i
  rw [hp] at ht
  have hn := xor_normalize_correct n constants s₆ i
  simp only [xorSchedule, execute_append]
  change s₇ (.inr (xorSaved n false i)) = _
  exact hn.trans (congrArg (fun r => half ^ n * r) ht)

theorem xor_program_correct (half : R) : Statements.XorProgramCorrect half := by
  intro hh n
  have h := assemble_program_correct (Fintype.equivFin (XorRegisters n)) (Equiv.refl (Fin 1))
    (fun _ => half ^ n) (xorSchedule n) (fun i => .inr (xorSaved n false i))
  have hc := assemble_program_counts (Fintype.equivFin (XorRegisters n)) (Equiv.refl (Fin 1))
    (fun _ => half ^ n) (xorSchedule n) (fun i => .inr (xorSaved n false i))
  refine ⟨?_, hc.1.trans (xor_schedule_counts n).1,
    hc.2.1.trans (xor_schedule_counts n).2, ?_⟩
  · intro input
    funext i
    have ht := xor_schedule_correct half n (Sum.elim input (fun _ => 0)) i
    have hx := congrFun (hadamard_product_correct half hh n
      (fun j => input (false, j)) (fun j => input (true, j))) i
    exact (congrFun (h input) i).trans (ht.trans hx)
  · apply hc.2.2.trans_le
    have hr := xor_register_bound n
    have hp : 0 < 2 ^ n := pow_pos (by decide) n
    omega

end MachineProofs.LoopAlgebras.Proofs
