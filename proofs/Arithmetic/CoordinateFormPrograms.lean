module

public import specs.Arithmetic.CoordinateFormPrograms
public import proofs.Arithmetic.Tabulation
public import proofs.Arithmetic.LinearCounts
public import proofs.Arithmetic.FinePools

/-! Proofs of the actual optimal form evaluators specified in
`specs/Arithmetic/CoordinateFormPrograms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v
variable {κ : Type v}

theorem coordinate_sum_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.CoordinateSumProgramCorrect (κ := κ) := by
  intro input
  have h := tabulate_program_correct 0 (Fin.elim0 : Fin 0 → ℝ)
    (fun i : κ => InputOperation.add (false, i) (true, i)) input
  apply h.trans
  funext i
  simp [coordinatePairForm, InputOperation.eval]

theorem coordinate_sum_program_counts [Fintype κ] : Statements.CoordinateSumProgramCounts (κ := κ) := by
  have hc := tabulate_program_counts 0 (Fin.elim0 : Fin 0 → ℝ)
    (fun i : κ => InputOperation.add (false, i) (true, i))
  have hl := tabulate_program_linear_counts 0 (Fin.elim0 : Fin 0 → ℝ)
    (fun i : κ => InputOperation.add (false, i) (true, i))
  have hm : (coordinateSumProgram (κ := κ)).variableProducts = 0 :=
    hc.2.1.trans (by simp [InputOperation.variableProducts])
  have ha : (coordinateSumProgram (κ := κ)).additions = Fintype.card κ :=
    hl.1.trans (by simp [InputOperation.additions])
  have he : (coordinateSumProgram (κ := κ)).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun c => Fin.elim0 c)
  have ht := (fine_program_counts (coordinateSumProgram (κ := κ))).1
  exact ⟨hm, ha, he, by omega, hc.2.2⟩

theorem coordinate_pair_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.CoordinatePairProgramCorrect (κ := κ) := by
  intro input
  apply (tabulate_program_correct 0 (Fin.elim0 : Fin 0 → ℝ) (coordinatePairRow (κ := κ)) input).trans
  funext i
  rcases i with ⟨s, i⟩
  cases s <;> simp [coordinatePairRow, coordinatePairForm, InputOperation.eval, sub_eq_add_neg]

theorem coordinate_pair_program_counts [Fintype κ] : Statements.CoordinatePairProgramCounts (κ := κ) := by
  have hc := tabulate_program_counts 0 (Fin.elim0 : Fin 0 → ℝ) (coordinatePairRow (κ := κ))
  have hl := tabulate_program_linear_counts 0 (Fin.elim0 : Fin 0 → ℝ) (coordinatePairRow (κ := κ))
  have hM (i : Bool × κ) : (coordinatePairRow i).variableProducts = 0 := by
    rcases i with ⟨s, i⟩
    cases s <;> rfl
  have hA (i : Bool × κ) : (coordinatePairRow i).additions = 1 := by
    rcases i with ⟨s, i⟩
    cases s <;> rfl
  have hm : (coordinatePairProgram (κ := κ)).variableProducts = 0 := hc.2.1.trans (by simp only [hM, Finset.sum_const_zero])
  have ha : (coordinatePairProgram (κ := κ)).additions = 2 * Fintype.card κ :=
    hl.1.trans (by simp [hA, Fintype.card_prod])
  have he : (coordinatePairProgram (κ := κ)).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun c => Fin.elim0 c)
  have ht := (fine_program_counts (coordinatePairProgram (κ := κ))).1
  exact ⟨hm, ha, he, by omega, hc.2.2⟩

end MachineProofs.Arithmetic.Proofs
