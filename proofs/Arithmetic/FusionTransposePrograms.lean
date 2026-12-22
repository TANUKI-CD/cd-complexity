module

public import specs.Arithmetic.FusionTransposePrograms
public import proofs.Arithmetic.LinearMatrixPrograms
public import proofs.Arithmetic.FusionOutputMatrix

/-! Proofs of the source transposed fusion traces and
minimum in `specs/Arithmetic/FusionTransposePrograms.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w
variable {ο : Type v} [Fintype ο] [DecidableEq ο] {τ : Type w} [Fintype τ]

omit [DecidableEq ο] in
theorem coordinate_pair_linear_form_program : Statements.CoordinatePairLinearFormProgram (ο := ο) := by
  classical
  have hpair (pair : Bool × ο) :
      (∑ part : Bool, (if part then (if pair.1 then (-1 : ℝ) else 1) else 1) •
        (LinearMap.proj (part, pair.2) : (Bool × ο → ℝ) →ₗ[ℝ] ℝ)) = coordinatePairForm pair := by
    simp [coordinatePairForm, add_comm]
  obtain ⟨values, htrace, hretain, hrows⟩ := linear_form_program_combination_batch
    (coordinateInputForms (κ := ο)) coordinateInputForms 0 LinearFormProgram.start
    (Finset.univ : Finset (Bool × ο)) (fun _ => Finset.univ : Bool × ο → Finset Bool)
    (fun pair part => LinearMap.proj (part, pair.2))
    (fun pair part => if part then (if pair.1 then (-1 : ℝ) else 1) else 1) (by
      intro pair hp part hb
      simp [coordinateInputForms])
  refine ⟨values, by simpa using htrace, hretain, ?_⟩
  intro pair
  rw [← hpair]
  exact hrows pair (Finset.mem_univ _)

theorem fusion_transpose_linear_form_program :
    Statements.FusionTransposeLinearFormProgram (ο := ο) (τ := τ) := by
  classical
  intro row ε
  obtain ⟨values, htrace, hretain, hpairs⟩ := coordinate_pair_linear_form_program (ο := ο)
  let term : Fin 3 × τ → (Bool × ο → ℝ) →ₗ[ℝ] ℝ := fun column =>
    if column.1 = 0 then coordinatePairForm (true, row column.2)
    else if column.1 = 1 then coordinatePairForm (false, row column.2)
    else LinearMap.proj (true, row column.2)
  let scale : Fin 3 × τ → ℝ := fun column => if column.1 = 1 then -ε column.2 else ε column.2
  have htarget (column : Fin 3 × τ) : scale column • term column = fusionTransposeForm row ε column := by
    rcases column with ⟨evaluation, t⟩
    have hforms := fusion_transpose_pair_forms row ε t
    fin_cases evaluation <;> simp [term, scale, hforms.1, hforms.2.1, hforms.2.2]
  have havailable (column : Fin 3 × τ) : term column ∈ values := by
    rcases column with ⟨evaluation, t⟩
    fin_cases evaluation
    · simpa [term] using hpairs (true, row t)
    · simpa [term] using hpairs (false, row t)
    · apply hretain
      simp [term, coordinateInputForms]
  obtain ⟨final, hfinal, hretainFinal, hrows⟩ := linear_form_program_combination_batch
    coordinateInputForms values (2 * Fintype.card ο) htrace
    (Finset.univ : Finset (Fin 3 × τ)) (fun _ => Finset.univ : Fin 3 × τ → Finset Unit)
    (fun column _ => term column) (fun column _ => scale column)
    (fun column hc _ _ => havailable column)
  refine ⟨final, by simpa using hfinal, List.Subset.trans hretain hretainFinal, ?_⟩
  intro column
  have hrow := hrows column (Finset.mem_univ _)
  simpa [htarget] using hrow

theorem fusion_transpose_addition_minimum :
    Statements.FusionTransposeAdditionMinimum (ο := ο) (τ := τ) := by
  intro row ε hrow hε
  apply Nat.le_antisymm
  · obtain ⟨values, htrace, hretain, hcomplete⟩ := fusion_transpose_linear_form_program row ε
    exact linear_matrix_minimum_le (fusionOutputMatrix row ε).transpose _ ⟨values, htrace, hcomplete⟩
  · obtain ⟨values, htrace, hcomplete⟩ := linear_matrix_minimum_attained (fusionOutputMatrix row ε).transpose
    apply fusion_transpose_addition_lower_bound row ε hrow hε values _ htrace
    intro column
    exact ⟨fusionTransposeForm row ε column, hcomplete column, 1, by simp⟩

end MachineProofs.Arithmetic.Proofs
