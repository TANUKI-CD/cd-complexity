module

public import specs.LoopAlgebras.XorFine
public import proofs.LoopAlgebras.XorSchedule
public import proofs.Arithmetic.FineFrames
public import proofs.Arithmetic.LinearCounts

/-! Proofs of the actual fine transform/convolution counts
specified in `specs/LoopAlgebras/XorFine.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic Arithmetic.Proofs
universe u

theorem had_schedule_linear_counts : Statements.HadScheduleLinearCounts := by
  intro n
  have hop (op : Instruction (Index n) (HadRegisters n) (Fin 0)) : op.fixedScalarProducts = 0 := by
    cases op <;> first | rfl | exact Fin.elim0 ‹Fin 0›
  have hfun : Instruction.fixedScalarProducts (ι := Index n) (σ := HadRegisters n) (χ := Fin 0) = fun _ => 0 := funext hop
  have he : (hadSchedule n).fixedScalarProducts = 0 := by
    simp only [Schedule.fixedScalarProducts, hfun, List.map_const', List.sum_replicate, smul_zero]
  have ht := schedule_cost_parts (hadSchedule n)
  have hc := had_schedule_counts n
  exact ⟨by omega, he⟩

theorem xor_schedule_linear_counts : Statements.XorScheduleLinearCounts := by
  intro n
  have htr (inputs : Index n → (Bool × Index n) ⊕ XorRegisters n) :
      (xorTransform n inputs).fixedScalarProducts = 0 :=
    (schedule_placed_linear_counts inputs (xorTransformRegister n) Fin.elim0 (hadSchedule n)).2.trans
      (had_schedule_linear_counts n).2
  have hs (side : Bool) : (xorSave n side).fixedScalarProducts = 0 := by
    have h := placed_array_linear_counts
      (fun i => (.inr (xorTransformRegister n (hadOutput n i)) : (Bool × Index n) ⊕ XorRegisters n))
      (xorSaved n side) (id : Fin 1 → Fin 1) Finset.univ.toList
      (fun i => (InputOperation.copy i : InputOperation (Index n) (Fin 1)))
    simpa [xorSave, InputOperation.fixedScalarProducts] using h.2
  have hm : (xorMultiply n).fixedScalarProducts = 0 := by
    have h := placed_array_linear_counts
      (fun j : Bool × Index n => (.inr (xorSaved n j.1 j.2) : (Bool × Index n) ⊕ XorRegisters n))
      (xorProducts n) (id : Fin 1 → Fin 1) Finset.univ.toList
      (fun i => (InputOperation.multiply (false, i) (true, i) : InputOperation (Bool × Index n) (Fin 1)))
    simpa [xorMultiply, InputOperation.fixedScalarProducts] using h.2
  have hn : (xorNormalize n).fixedScalarProducts = 2 ^ n := by
    have h := placed_array_linear_counts
      (fun i => (.inr (xorTransformRegister n (hadOutput n i)) : (Bool × Index n) ⊕ XorRegisters n))
      (xorSaved n false) (id : Fin 1 → Fin 1) Finset.univ.toList
      (fun i => (InputOperation.scale 0 i : InputOperation (Index n) (Fin 1)))
    simpa [xorNormalize, InputOperation.fixedScalarProducts, index_cardinality] using h.2
  have he : (xorSchedule n).fixedScalarProducts = 2 ^ n := by
    simp only [xorSchedule, (schedule_linear_counts_append _ _).2, htr, hs, hm, hn, Nat.zero_add, Nat.add_zero]
  have ht := schedule_cost_parts (xorSchedule n)
  have hc := xor_schedule_counts n
  exact ⟨by omega, he⟩

theorem xor_schedule_fine_fixed_products {R : Type u} [CommRing R] :
    Statements.XorScheduleFineFixedProducts (R := R) := by
  intro r n
  have hzero (code : Schedule (Bool × Index n) (XorRegisters n) (Fin 1))
      (he : code.fixedScalarProducts = 0) : code.fineFixedScalarProducts (fun _ => r) = 0 := by
    have h := (fine_schedule_bounds (fun _ : Fin 1 => r) code).1
    rw [he] at h
    exact Nat.eq_zero_of_le_zero h
  have htr (inputs : Index n → (Bool × Index n) ⊕ XorRegisters n) :
      (xorTransform n inputs).fineFixedScalarProducts (fun _ => r) = 0 := by
    apply hzero
    exact (schedule_placed_linear_counts inputs (xorTransformRegister n) Fin.elim0 (hadSchedule n)).2.trans
      (had_schedule_linear_counts n).2
  have hs (side : Bool) : (xorSave n side).fineFixedScalarProducts (fun _ => r) = 0 := by
    have hc := (xor_array_counts n side).1
    have hb := (fine_schedule_bounds (fun _ : Fin 1 => r) (xorSave n side)).2
    have hp := fine_schedule_cost_parts (fun _ : Fin 1 => r) (xorSave n side)
    omega
  have hm : (xorMultiply n).fineFixedScalarProducts (fun _ => r) = 0 := by
    have hc := xor_array_counts n false
    have hb := (fine_schedule_bounds (fun _ : Fin 1 => r) (xorMultiply n)).2
    have hp := fine_schedule_cost_parts (fun _ : Fin 1 => r) (xorMultiply n)
    omega
  have hn : (xorNormalize n).fineFixedScalarProducts (fun _ => r) = 2 ^ n * fineScalarCost r := by
    have h := fine_schedule_placement
      (fun i => (.inr (xorTransformRegister n (hadOutput n i)) : (Bool × Index n) ⊕ XorRegisters n))
      (xorSaved n false) (id : Fin 1 → Fin 1) (fun _ => r) (fun _ => r) (fun _ => rfl)
      (tabulateSchedule Finset.univ.toList id (fun i => (InputOperation.scale 0 i : InputOperation (Index n) (Fin 1))))
    exact h.2.trans (by
      simp only [Schedule.fineFixedScalarProducts, tabulateSchedule, List.map_map]
      change (Finset.univ.toList.map (fun _ : Index n => fineScalarCost r)).sum = _
      simp)
  simp only [xorSchedule, (fine_schedule_append _ _ _).2, htr, hs, hm, hn, Nat.zero_add, Nat.add_zero]

theorem xor_program_fine_counts {R : Type u} [CommRing R] :
    Statements.XorProgramFineCounts (R := R) := by
  intro half n
  have hc := assemble_program_counts (Fintype.equivFin (XorRegisters n)) (Equiv.refl (Fin 1))
    (fun _ => half ^ n) (xorSchedule n) (fun i => .inr (xorSaved n false i))
  have hl := assemble_program_linear_counts (Fintype.equivFin (XorRegisters n)) (Equiv.refl (Fin 1))
    (fun _ => half ^ n) (xorSchedule n) (fun i => .inr (xorSaved n false i))
  have hf := fine_assemble_program_counts (Fintype.equivFin (XorRegisters n)) (Equiv.refl (Fin 1))
    (fun _ => half ^ n) (xorSchedule n) (fun i => .inr (xorSaved n false i))
  have hm : (xorProgram half n).variableProducts = 2 ^ n := hc.2.1.trans (xor_schedule_counts n).2
  have ha : (xorProgram half n).additions = 3 * n * 2 ^ n := hl.1.trans (xor_schedule_linear_counts n).1
  have he : (xorProgram half n).fineFixedScalarProducts = 2 ^ n * fineScalarCost (half ^ n) :=
    hf.2.trans (xor_schedule_fine_fixed_products (half ^ n) n)
  have ht := (fine_program_counts (xorProgram half n)).1
  exact ⟨hm, ha, he, by omega⟩

theorem real_normalization_fine_charge : Statements.RealNormalizationFineCharge := by
  intro n hn
  rcases n with _ | n
  · omega
  · have hp : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hq : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos : 0 < (1 / 2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
    have hlt : (1 / 2 : ℝ) ^ (n + 1) < 1 := by rw [pow_succ]; nlinarith
    exact fine_scalar_values.2.2.2 _ (by linarith) (by linarith) (by linarith)

theorem real_xor_fine_counts : Statements.RealXorFineCounts := by
  intro n hn
  have h := xor_program_fine_counts (1 / 2 : ℝ) n
  rw [real_normalization_fine_charge n hn, mul_one] at h
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [h.2.2.2]
  omega

end MachineProofs.LoopAlgebras.Proofs
