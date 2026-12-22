module

public import specs.«2609.11588».CariowFinal
public import proofs.«2609.11588».CariowCorrectionProgram
public import proofs.Arithmetic.FineTabulation

/-! Proofs of the actual correction final stages specified in
`specs/2609.11588/CariowFinal.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

theorem cariow_final_stages_correct : Statements.CariowFinalStagesCorrect (R := R) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro input
    apply (tabulate_program_correct 1 (fun _ => (2 : R)) (cariowDoubleRow n) input).trans
    funext o
    cases o with
    | inl k => rfl
    | inr k => by_cases hk : (cariowCorrectionSet n k).Nonempty <;> simp [cariowDoubleRow, hk, InputOperation.eval]
  · intro input
    apply (tabulate_program_correct 0 (Fin.elim0 : Fin 0 → R) (cariowSubtractRow n) input).trans
    funext k
    by_cases hk : (cariowCorrectionSet n k).Nonempty <;> simp [cariowSubtractRow, hk, InputOperation.eval]
  · intro input
    apply (tabulate_program_correct 1 (fun _ => (-1 : R)) (cariowSignRow n) input).trans
    funext k
    by_cases hk : k = indexZero n <;> simp [cariowSignRow, cariowOutputSign, hk, InputOperation.eval]

theorem cariow_final_program_correct : Statements.CariowFinalProgramCorrect (R := R) := by
  intro n input
  have hs := cariow_final_stages_correct (R := R) n
  have hi := compose_program_correct (cariowSubtractProgram (R := R) n) (cariowSignProgram n)
  have ho := compose_program_correct (cariowDoubleProgram (R := R) n)
    (composeProgram (cariowSubtractProgram n) (cariowSignProgram n))
  apply (ho input).trans
  change (composeProgram (cariowSubtractProgram (R := R) n) (cariowSignProgram n)).run
    ((cariowDoubleProgram n).run input) = _
  rw [hi]
  change (cariowSignProgram (R := R) n).run
    ((cariowSubtractProgram n).run ((cariowDoubleProgram n).run input)) = _
  rw [hs.1, hs.2.1, hs.2.2]
  funext k
  by_cases hk : (cariowCorrectionSet n k).Nonempty <;> simp [hk]

omit [CommRing R] in
theorem cariow_double_counts : Statements.CariowDoubleCounts := by
  intro n
  have hc := tabulate_program_counts 1 (fun _ => (2 : ℝ)) (cariowDoubleRow n)
  have hl := tabulate_program_linear_counts 1 (fun _ => (2 : ℝ)) (cariowDoubleRow n)
  have hf := fine_tabulate_program_counts 1 (fun _ => (2 : ℝ)) (cariowDoubleRow n)
  have hM (o : Index n ⊕ Index n) : (cariowDoubleRow n o).variableProducts = 0 := by
    cases o with
    | inl k => rfl
    | inr k => by_cases hk : (cariowCorrectionSet n k).Nonempty <;> simp [cariowDoubleRow, hk, InputOperation.variableProducts]
  have hA (o : Index n ⊕ Index n) : (cariowDoubleRow n o).additions = 0 := by
    cases o with
    | inl k => rfl
    | inr k => by_cases hk : (cariowCorrectionSet n k).Nonempty <;> simp [cariowDoubleRow, hk, InputOperation.additions]
  have htwo : fineScalarCost (2 : ℝ) = 1 := fine_scalar_values.2.2.2 _ (by norm_num) (by norm_num) (by norm_num)
  have he (o : Index n ⊕ Index n) :
      ((cariowDoubleRow n o).emit (.inl o : (Index n ⊕ Index n) ⊕ Fin 0)).fineFixedScalarProducts (fun _ => (2 : ℝ)) =
      Sum.elim (fun _ => 0) (fun k => if (cariowCorrectionSet n k).Nonempty then 1 else 0) o := by
    cases o with
    | inl k => rfl
    | inr k => by_cases hk : (cariowCorrectionSet n k).Nonempty <;>
        simp [cariowDoubleRow, hk, InputOperation.emit, Instruction.fineFixedScalarProducts, htwo]
  refine ⟨hc.2.1.trans (by simp only [hM, Finset.sum_const_zero]),
    hl.1.trans (by simp only [hA, Finset.sum_const_zero]), hf.1.trans ?_, hc.2.2⟩
  simp only [he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
  simp [cariowActiveCount]

omit [CommRing R] in
theorem cariow_subtract_counts : Statements.CariowSubtractCounts := by
  intro n
  have hc := tabulate_program_counts 0 (Fin.elim0 : Fin 0 → ℝ) (cariowSubtractRow n)
  have hl := tabulate_program_linear_counts 0 (Fin.elim0 : Fin 0 → ℝ) (cariowSubtractRow n)
  have hM (k : Index n) : (cariowSubtractRow n k).variableProducts = 0 := by
    by_cases hk : (cariowCorrectionSet n k).Nonempty <;> simp [cariowSubtractRow, hk, InputOperation.variableProducts]
  have hA (k : Index n) : (cariowSubtractRow n k).additions = if (cariowCorrectionSet n k).Nonempty then 1 else 0 := by
    by_cases hk : (cariowCorrectionSet n k).Nonempty <;> simp [cariowSubtractRow, hk, InputOperation.additions]
  have he : (cariowSubtractProgram (R := ℝ) n).fineFixedScalarProducts = 0 := by
    apply fine_free_pool_program
    intro c
    exact Fin.elim0 c
  exact ⟨hc.2.1.trans (by simp only [hM, Finset.sum_const_zero]),
    hl.1.trans (by simp only [hA]; simp [cariowActiveCount]), he, hc.2.2⟩

omit [CommRing R] in
theorem cariow_sign_counts : Statements.CariowSignCounts := by
  intro n
  have hc := tabulate_program_counts 1 (fun _ => (-1 : ℝ)) (cariowSignRow n)
  have hl := tabulate_program_linear_counts 1 (fun _ => (-1 : ℝ)) (cariowSignRow n)
  have hM (k : Index n) : (cariowSignRow n k).variableProducts = 0 := by
    by_cases hk : k = indexZero n <;> simp [cariowSignRow, hk, InputOperation.variableProducts]
  have hA (k : Index n) : (cariowSignRow n k).additions = 0 := by
    by_cases hk : k = indexZero n <;> simp [cariowSignRow, hk, InputOperation.additions]
  have he : (cariowSignProgram (R := ℝ) n).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun _ => fine_scalar_values.2.2.1)
  exact ⟨hc.2.1.trans (by simp only [hM, Finset.sum_const_zero]),
    hl.1.trans (by simp only [hA, Finset.sum_const_zero]), he, hc.2.2⟩

omit [CommRing R] in
theorem cariow_final_program_counts : Statements.CariowFinalProgramCounts := by
  intro n
  have hd := cariow_double_counts n
  have ha := cariow_subtract_counts n
  have hs := cariow_sign_counts n
  have hi := compose_program_counts (cariowSubtractProgram (R := ℝ) n) (cariowSignProgram n)
  have ho := compose_program_counts (cariowDoubleProgram (R := ℝ) n)
    (composeProgram (cariowSubtractProgram n) (cariowSignProgram n))
  have hif := fine_compose_program_counts (cariowSubtractProgram (R := ℝ) n) (cariowSignProgram n)
  have hof := fine_compose_program_counts (cariowDoubleProgram (R := ℝ) n)
    (composeProgram (cariowSubtractProgram n) (cariowSignProgram n))
  have hm : (cariowFinalProgram (R := ℝ) n).variableProducts = 0 := by
    exact ho.2.1.trans (by rw [hd.1, hi.2.1, ha.1, hs.1])
  have hA : (cariowFinalProgram (R := ℝ) n).additions = cariowActiveCount n := by
    exact ho.2.2.1.trans (by rw [hd.2.1, hi.2.2.1, ha.2.1, hs.2.1]; omega)
  have he : (cariowFinalProgram (R := ℝ) n).fineFixedScalarProducts = cariowActiveCount n := by
    exact hof.2.trans (by rw [hd.2.2.1, hif.2, ha.2.2.1, hs.2.2.1]; omega)
  have ht := (fine_program_counts (cariowFinalProgram (R := ℝ) n)).1
  refine ⟨hm, hA, he, by omega, ?_⟩
  exact ho.2.2.2.2.trans (by
    rw [hd.2.2.2, hi.2.2.2.2, ha.2.2.2, hs.2.2.2]
    simp only [Fintype.card_sum, Index, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring)

end MachineProofs.CayleyDickson.Proofs
