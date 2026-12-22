module

public import specs.Arithmetic.CopySums
public import proofs.Arithmetic.LinearCounts
public import proofs.Arithmetic.FinePools

/-! Proofs of the literal first-copy sum programs in
`specs/Arithmetic/CopySums.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}

theorem copy_sum_row_correct [DecidableEq ι] [DecidableEq ο] :
    Statements.CopySumRowCorrect (R := R) (ι := ι) (ο := ο) := by
  intro rows o state
  cases hr : rows o with
  | nil => simp [copySumRow, hr, Schedule.execute, Instruction.step]
  | cons i rest =>
    have hne (j : ι) : (Sum.inl j : ι ⊕ ο) ≠ .inr o := Sum.inl_ne_inr
    have h := accumulate_correct (fun _ : Unit => (0 : R)) rest o Sum.inl hne
      (Function.update state (.inr o) (state (.inl i)))
    simp only [copySumRow, hr]
    change Schedule.execute (fun _ : Unit => (0 : R)) (accumulate rest o Sum.inl)
      (Function.update state (.inr o) (state (.inl i))) (.inr o) = _
    rw [h]
    simp

theorem copy_sum_row_preserves_other [DecidableEq ι] [DecidableEq ο] :
    Statements.CopySumRowPreservesOther (R := R) (ι := ι) (ο := ο) := by
  intro rows o o' hne state
  have hr : (Sum.inr o' : ι ⊕ ο) ≠ .inr o := fun h => hne (Sum.inr_injective h)
  cases he : rows o with
  | nil => simp [copySumRow, he, Schedule.execute, Instruction.step, hr]
  | cons i rest =>
    simp only [copySumRow, he]
    change Schedule.execute (fun _ : Unit => (0 : R)) (accumulate rest o Sum.inl)
      (Function.update state (.inr o) (state (.inl i))) (.inr o') = _
    rw [accumulate_outside _ _ _ _ _ _ hr, Function.update_of_ne hr]

theorem copy_sum_row_counts : Statements.CopySumRowCounts (ι := ι) (ο := ο) := by
  intro rows o
  cases hr : rows o with
  | nil => simp [copySumRow, hr, Schedule.cost, Schedule.variableProducts, Schedule.additions,
      Schedule.fixedScalarProducts, Instruction.cost, Instruction.variableProducts,
      Instruction.additions, Instruction.fixedScalarProducts]
  | cons i rest =>
    have hc := accumulate_counts (χ := Unit) rest o (Sum.inl : ι → ι ⊕ ο)
    have hl := accumulate_linear_counts (χ := Unit) rest o (Sum.inl : ι → ι ⊕ ο)
    simp only [copySumRow, hr]
    have ha := schedule_linear_counts_append ([.copy o (.inl i)] : Schedule ι ο Unit)
      (accumulate rest o Sum.inl)
    have ht := schedule_append_counts ([.copy o (.inl i)] : Schedule ι ο Unit)
      (accumulate rest o Sum.inl)
    rw [ht.1, ht.2, ha.1, ha.2, hc.1, hc.2, hl.1, hl.2]
    simp [Schedule.cost, Schedule.variableProducts, Schedule.additions,
      Schedule.fixedScalarProducts, Instruction.cost, Instruction.variableProducts,
      Instruction.additions, Instruction.fixedScalarProducts]

theorem copy_sum_rows_correct [DecidableEq ι] [DecidableEq ο] :
    Statements.CopySumRowsCorrect (R := R) (ι := ι) (ο := ο) := by
  intro rows keys
  induction keys with
  | nil => intro state o; simp [copySumRows, Schedule.execute]
  | cons key keys ih =>
    intro state o
    change Schedule.execute (fun _ : Unit => (0 : R)) (copySumRow rows key ++ copySumRows rows keys) state (.inr o) = _
    rw [execute_append, ih]
    by_cases ho : o ∈ keys
    · simp only [ho, ite_true, List.mem_cons, or_true]
      congr 2
      funext i
      exact execute_input _ _ _ i
    · simp only [ho, ite_false, List.mem_cons, or_false]
      by_cases he : o = key
      · subst o
        rw [copy_sum_row_correct]
        simp
      · rw [copy_sum_row_preserves_other rows key o he]
        simp [he]

theorem copy_sum_rows_counts : Statements.CopySumRowsCounts (ι := ι) (ο := ο) := by
  intro rows keys
  induction keys with
  | nil => simp [copySumRows, Schedule.cost, Schedule.variableProducts, Schedule.additions, Schedule.fixedScalarProducts]
  | cons key keys ih =>
    have hr := copy_sum_row_counts rows key
    have ht := schedule_append_counts (copySumRow rows key) (copySumRows rows keys)
    have hl := schedule_linear_counts_append (copySumRow rows key) (copySumRows rows keys)
    change (copySumRow rows key ++ copySumRows rows keys).cost = _ ∧
      (copySumRow rows key ++ copySumRows rows keys).variableProducts = 0 ∧
      (copySumRow rows key ++ copySumRows rows keys).additions = _ ∧
      (copySumRow rows key ++ copySumRows rows keys).fixedScalarProducts = 0
    rw [ht.1, ht.2, hl.1, hl.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    simp

theorem copy_sum_program_correct [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.CopySumProgramCorrect (R := R) (ι := ι) (ο := ο) := by
  intro rows input
  have h := assemble_program_correct (Fintype.equivFin ο) (Fintype.equivFin Unit) (fun _ => (0 : R))
    (copySumRows rows Finset.univ.toList) (fun o => .inr o)
  apply (h input).trans
  funext o
  simpa only [Finset.mem_toList, Finset.mem_univ, ite_true, Sum.elim_inl] using
    copy_sum_rows_correct rows Finset.univ.toList (Sum.elim input (fun _ => 0)) o

theorem copy_sum_program_counts [Fintype ο] :
    Statements.CopySumProgramCounts (R := R) (ι := ι) (ο := ο) := by
  intro rows
  have hr := copy_sum_rows_counts rows Finset.univ.toList
  have hc := assemble_program_counts (Fintype.equivFin ο) (Fintype.equivFin Unit) (fun _ => (0 : R))
    (copySumRows rows Finset.univ.toList) (fun o => .inr o)
  have hl := assemble_program_linear_counts (Fintype.equivFin ο) (Fintype.equivFin Unit) (fun _ => (0 : R))
    (copySumRows rows Finset.univ.toList) (fun o => .inr o)
  have hm : (copySumProgram (R := R) rows).variableProducts = 0 := hc.2.1.trans hr.2.1
  have ha : (copySumProgram (R := R) rows).additions = ∑ o, ((rows o).length - 1) :=
    hl.1.trans (by simpa only [Finset.sum_map_toList] using hr.2.2.1)
  have he : (copySumProgram (R := R) rows).fineFixedScalarProducts = 0 := by
    apply fine_free_pool_program
    intro c
    exact fine_scalar_values.1
  have ht := (fine_program_counts (copySumProgram (R := R) rows)).1
  refine ⟨hm, ha, he, by omega, ?_⟩
  exact hc.2.2.trans (by simp [Nat.add_comm])

end MachineProofs.Arithmetic.Proofs
