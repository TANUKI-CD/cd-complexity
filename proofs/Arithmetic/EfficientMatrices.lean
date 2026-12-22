module

public import specs.Arithmetic.EfficientMatrices
public import proofs.Arithmetic.Matrices
public import proofs.Arithmetic.LinearCounts

/-! Proofs of the fixed-form evaluator with exact row counts,
specified in `specs/Arithmetic/EfficientMatrices.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} {α : Type v} {κ : Type z} {ο : Type w}

theorem efficient_matrix_scale_correct [CommRing R] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] [DecidableEq ο] :
    Statements.EfficientMatrixScaleCorrect (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro read matrix o state i
  have hs : SafePlacement (fun i : κ => (Sum.inl (read o i) : α ⊕ MatrixRegisters κ ο))
      (Sum.inr : κ → MatrixRegisters κ ο) := ⟨Sum.inr_injective, by intros; simp⟩
  have h := placed_array_execution _ _ (id : Option (ο × κ) → Option (ο × κ)) hs
    (matrixConstants matrix) Finset.univ.toList
    (fun j => (InputOperation.scale (some (o, j)) j : InputOperation κ (Option (ο × κ)))) state i
  simpa [efficientMatrixScale, InputOperation.eval, matrixConstants] using h

theorem efficient_matrix_scale_preserves_output [CommRing R] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] [DecidableEq ο] :
    Statements.EfficientMatrixScalePreservesOutput (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro read matrix o o' state
  apply placed_array_outside (fun i : κ => (Sum.inl (read o i) : α ⊕ MatrixRegisters κ ο)) Sum.inr
    (id : Option (ο × κ) → Option (ο × κ)) (matrixConstants matrix) Finset.univ.toList
    _ state (.inr (.inl o'))
  intro i h
  cases Sum.inr_injective h

theorem efficient_matrix_scale_counts [Fintype κ] :
    Statements.EfficientMatrixScaleCounts (α := α) (κ := κ) (ο := ο) := by
  intro read o
  have hm := placed_array_counts (fun i : κ => (Sum.inl (read o i) : α ⊕ MatrixRegisters κ ο)) Sum.inr
    (id : Option (ο × κ) → Option (ο × κ)) Finset.univ.toList
    (fun i => (InputOperation.scale (some (o, i)) i : InputOperation κ (Option (ο × κ))))
  have hl := placed_array_linear_counts (fun i : κ => (Sum.inl (read o i) : α ⊕ MatrixRegisters κ ο)) Sum.inr
    (id : Option (ο × κ) → Option (ο × κ)) Finset.univ.toList
    (fun i => (InputOperation.scale (some (o, i)) i : InputOperation κ (Option (ο × κ))))
  refine ⟨?_, ?_, ?_⟩
  · simpa [efficientMatrixScale, InputOperation.variableProducts] using hm.2
  · simpa [efficientMatrixScale, InputOperation.additions] using hl.1
  · simpa [efficientMatrixScale, InputOperation.fixedScalarProducts] using hl.2

theorem efficient_matrix_row_correct [CommRing R] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] [DecidableEq ο] :
    Statements.EfficientMatrixRowCorrect (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro pivot read matrix o state
  let s₁ := Schedule.execute (matrixConstants matrix) (efficientMatrixScale read o) state
  let s₂ := Function.update s₁ (.inr (.inl o)) (s₁ (.inr (.inr pivot)))
  have hterm (i : κ) : s₂ (.inr (.inr i)) = matrix o i * state (.inl (read o i)) := by
    have hinit : s₂ (.inr (.inr i)) = s₁ (.inr (.inr i)) := by
      apply Function.update_of_ne
      intro h
      cases Sum.inr_injective h
    exact hinit.trans (efficient_matrix_scale_correct read matrix o state i)
  have hz : s₂ (.inr (.inl o)) = matrix o pivot * state (.inl (read o pivot)) :=
    (Function.update_self _ _ _).trans (efficient_matrix_scale_correct read matrix o state pivot)
  have hne (i : κ) : (Sum.inr (Sum.inr i) : α ⊕ MatrixRegisters κ ο) ≠ .inr (.inl o) := by
    intro h
    cases Sum.inr_injective h
  have h := accumulate_correct (matrixConstants matrix) (Finset.univ.erase pivot).toList (.inl o)
    (fun i : κ => .inr (.inr i)) hne s₂
  rw [hz] at h
  simp_rw [hterm] at h
  simp only [efficientMatrixRow, execute_append]
  change Schedule.execute (matrixConstants matrix)
    (accumulate (Finset.univ.erase pivot).toList (.inl o) (fun i : κ => .inr (.inr i))) s₂ (.inr (.inl o)) = _
  refine h.trans ?_
  rw [Finset.sum_map_toList]
  exact Finset.add_sum_erase Finset.univ (fun i => matrix o i * state (.inl (read o i))) (Finset.mem_univ pivot)

theorem efficient_matrix_row_preserves_other [CommRing R] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] [DecidableEq ο] :
    Statements.EfficientMatrixRowPreservesOther (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro pivot read matrix o o' hne state
  have hr : (Sum.inr (Sum.inl o') : α ⊕ MatrixRegisters κ ο) ≠ .inr (.inl o) := by
    intro h
    exact hne (Sum.inl_injective (Sum.inr_injective h))
  simp only [efficientMatrixRow, execute_append]
  have ha := accumulate_outside (ι := α) (σ := MatrixRegisters κ ο) (matrixConstants matrix)
    (Finset.univ.erase pivot).toList (Sum.inl o) (fun i : κ => Sum.inr (Sum.inr i))
    (Schedule.execute (matrixConstants matrix) [.copy (.inl o) (.inr (.inr pivot))]
      (Schedule.execute (matrixConstants matrix) (efficientMatrixScale read o) state)) (.inr (.inl o')) hr
  refine ha.trans ?_
  change Function.update (Schedule.execute (matrixConstants matrix) (efficientMatrixScale read o) state)
    (.inr (.inl o)) _ (.inr (.inl o')) = _
  rw [Function.update_of_ne hr]
  exact efficient_matrix_scale_preserves_output read matrix o o' state

theorem efficient_matrix_row_counts [Fintype κ] [DecidableEq κ] :
    Statements.EfficientMatrixRowCounts (α := α) (κ := κ) (ο := ο) := by
  intro pivot read o
  have hs := efficient_matrix_scale_counts read o
  have hm := accumulate_counts (χ := Option (ο × κ)) (ι := α) (Finset.univ.erase pivot).toList (.inl o)
    (fun i : κ => (Sum.inr (Sum.inr i) : α ⊕ MatrixRegisters κ ο))
  have hl := accumulate_linear_counts (χ := Option (ο × κ)) (ι := α) (Finset.univ.erase pivot).toList (.inl o)
    (fun i : κ => (Sum.inr (Sum.inr i) : α ⊕ MatrixRegisters κ ο))
  have hM : (efficientMatrixRow pivot read o).variableProducts = 0 := by
    simp only [efficientMatrixRow, (schedule_append_counts _ _).2]
    rw [hs.1, hm.2]
    rfl
  have hA : (efficientMatrixRow pivot read o).additions = Fintype.card κ - 1 := by
    simp only [efficientMatrixRow, (schedule_linear_counts_append _ _).1]
    rw [hs.2.1, hl.1]
    simp only [Schedule.additions, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Instruction.additions, Nat.zero_add, Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_univ pivot), Finset.card_univ]
  have hE : (efficientMatrixRow pivot read o).fixedScalarProducts = Fintype.card κ := by
    simp only [efficientMatrixRow, (schedule_linear_counts_append _ _).2]
    rw [hs.2.2, hl.2]
    rfl
  refine ⟨?_, hM, hA, hE⟩
  rw [schedule_cost_parts, hM, hA, hE]
  have hcard : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨pivot⟩
  omega

theorem efficient_matrix_rows_correct [CommRing R] [Fintype κ]
    [DecidableEq α] [DecidableEq κ] [DecidableEq ο] :
    Statements.EfficientMatrixRowsCorrect (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro pivot read matrix keys
  induction keys with
  | nil => intros; rfl
  | cons key keys ih =>
    intro state o
    change Schedule.execute (matrixConstants matrix)
      (efficientMatrixRow pivot read key ++ efficientMatrixRows pivot read keys) state _ = _
    rw [execute_append, ih]
    simp only [execute_input]
    by_cases he : o = key
    · subst o
      rw [efficient_matrix_row_correct]
      simp
    · rw [efficient_matrix_row_preserves_other pivot read matrix key o he]
      simp [List.mem_cons, he]

theorem efficient_matrix_rows_counts [Fintype κ] [DecidableEq κ] :
    Statements.EfficientMatrixRowsCounts (α := α) (κ := κ) (ο := ο) := by
  intro pivot read keys
  induction keys with
  | nil =>
    simp [efficientMatrixRows, Schedule.cost, Schedule.variableProducts, Schedule.additions, Schedule.fixedScalarProducts]
  | cons key keys ih =>
    change Schedule.cost (efficientMatrixRow pivot read key ++ efficientMatrixRows pivot read keys) = _ ∧
      Schedule.variableProducts (efficientMatrixRow pivot read key ++ efficientMatrixRows pivot read keys) = _ ∧
      Schedule.additions (efficientMatrixRow pivot read key ++ efficientMatrixRows pivot read keys) = _ ∧
      Schedule.fixedScalarProducts (efficientMatrixRow pivot read key ++ efficientMatrixRows pivot read keys) = _
    have hr := efficient_matrix_row_counts pivot read key
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(schedule_append_counts _ _).1, hr.1, ih.1]
      simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
    · rw [(schedule_append_counts _ _).2, hr.2.1, ih.2.1, Nat.zero_add]
    · rw [(schedule_linear_counts_append _ _).1, hr.2.2.1, ih.2.2.1]
      simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
    · rw [(schedule_linear_counts_append _ _).2, hr.2.2.2, ih.2.2.2]
      simp [List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem efficient_matrix_program_correct [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq α] [DecidableEq κ] [DecidableEq ο] :
    Statements.EfficientMatrixProgramCorrect (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro pivot read matrix
  have h := assemble_program_correct (Fintype.equivFin (MatrixRegisters κ ο))
    (Fintype.equivFin (Option (ο × κ))) (matrixConstants matrix) (efficientMatrixRows pivot read Finset.univ.toList)
    (fun o => .inr (.inl o))
  have hc := assemble_program_counts (Fintype.equivFin (MatrixRegisters κ ο))
    (Fintype.equivFin (Option (ο × κ))) (matrixConstants matrix) (efficientMatrixRows pivot read Finset.univ.toList)
    (fun o => .inr (.inl o))
  have hl := assemble_program_linear_counts (Fintype.equivFin (MatrixRegisters κ ο))
    (Fintype.equivFin (Option (ο × κ))) (matrixConstants matrix) (efficientMatrixRows pivot read Finset.univ.toList)
    (fun o => .inr (.inl o))
  have hr := efficient_matrix_rows_counts pivot read (Finset.univ.toList : List ο)
  refine ⟨?_, ?_, hc.2.1.trans hr.2.1, ?_, ?_, ?_⟩
  · intro input
    funext o
    have ht := efficient_matrix_rows_correct pivot read matrix Finset.univ.toList (Sum.elim input (fun _ => 0)) o
    exact (congrFun (h input) o).trans (by simpa using ht)
  · simpa only [efficientMatrixProgram, Finset.length_toList, Finset.card_univ] using hc.1.trans hr.1
  · simpa only [efficientMatrixProgram, Finset.length_toList, Finset.card_univ] using hl.1.trans hr.2.2.1
  · simpa only [efficientMatrixProgram, Finset.length_toList, Finset.card_univ] using hl.2.trans hr.2.2.2
  · apply hc.2.2.trans
    simp only [MatrixRegisters, Fintype.card_option, Fintype.card_prod, Fintype.card_sum]
    omega

theorem efficient_matrix_program_separated [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq α] [DecidableEq κ] [DecidableEq ο] :
    Statements.EfficientMatrixProgramSeparated (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro pivot read matrix
  exact program_zero_products_separated _ (efficient_matrix_program_correct pivot read matrix).2.2.1

theorem efficient_linear_form [CommRing R] [Fintype κ] [DecidableEq κ] :
    Statements.EfficientLinearForm (R := R) (κ := κ) := by
  intro pivot weight
  have h := efficient_matrix_program_correct pivot (fun _ : Unit => (id : κ → κ)) (fun _ : Unit => weight)
  refine ⟨efficientMatrixProgram pivot (fun _ : Unit => (id : κ → κ)) (fun _ : Unit => weight),
    h.1, h.2.2.1, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_unique, Nat.one_mul] using h.2.2.2.1
  · simpa only [Fintype.card_unique, Nat.one_mul] using h.2.2.2.2.1
  · simpa only [Fintype.card_unique, Nat.one_mul] using h.2.1
  · refine h.2.2.2.2.2.trans ?_
    simp only [Fintype.card_unique, Nat.one_mul]
    omega

theorem efficient_matrix_program_computes_linear_map [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq α] [DecidableEq κ] [DecidableEq ο] :
    Statements.EfficientMatrixProgramComputesLinearMap (R := R) (α := α) (κ := κ) (ο := ο) := by
  intro pivot read matrix input
  ext o
  refine (congrFun ((efficient_matrix_program_correct pivot read matrix).1 input) o).trans ?_
  change (∑ i, matrix o i * input (read o i)) =
    (∑ i, matrix o i • (LinearMap.proj (read o i) : (α → R) →ₗ[R] R)) input
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

end MachineProofs.Arithmetic.Proofs
