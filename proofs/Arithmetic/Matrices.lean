module

public import specs.Arithmetic.Matrices
public import proofs.Arithmetic.Reduction

/-! Proofs of fixed matrix evaluation and buffer reuse specified in
`specs/Arithmetic/Matrices.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} {ι : Type v} {ο : Type w} {κ : Type z}

theorem matrix_scale_correct [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq ο] :
    Statements.MatrixScaleCorrect (R := R) (ι := ι) (ο := ο) := by
  intro matrix o state i
  have hs : SafePlacement (Sum.inl : ι → ι ⊕ MatrixRegisters ι ο) (Sum.inr : ι → MatrixRegisters ι ο) :=
    ⟨Sum.inr_injective, by intros; simp⟩
  have h := placed_array_execution _ _ (id : Option (ο × ι) → Option (ο × ι)) hs
    (matrixConstants matrix) Finset.univ.toList
    (fun j => (InputOperation.scale (some (o, j)) j : InputOperation ι (Option (ο × ι)))) state i
  simpa [matrixScale, InputOperation.eval, matrixConstants] using h

theorem matrix_scale_preserves_output [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq ο] :
    Statements.MatrixScalePreservesOutput (R := R) (ι := ι) (ο := ο) := by
  intro matrix o o' state
  apply placed_array_outside (Sum.inl : ι → ι ⊕ MatrixRegisters ι ο) Sum.inr
    (id : Option (ο × ι) → Option (ο × ι)) (matrixConstants matrix) Finset.univ.toList
    _ state (.inr (.inl o'))
  intro i h
  cases Sum.inr_injective h

theorem matrix_row_correct [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq ο] :
    Statements.MatrixRowCorrect (R := R) (ι := ι) (ο := ο) := by
  intro matrix o state
  let s₁ := Schedule.execute (matrixConstants matrix) (matrixScale o) state
  let s₂ := Function.update s₁ (.inr (.inl o)) 0
  have hterm (i : ι) : s₂ (.inr (.inr i)) = matrix o i * state (.inl i) := by
    have hinit : s₂ (.inr (.inr i)) = s₁ (.inr (.inr i)) := by
      apply Function.update_of_ne
      intro h
      cases Sum.inr_injective h
    exact hinit.trans (matrix_scale_correct matrix o state i)
  have hne (i : ι) : (Sum.inr (Sum.inr i) : ι ⊕ MatrixRegisters ι ο) ≠ .inr (.inl o) := by
    intro h
    cases Sum.inr_injective h
  have h := accumulate_correct (matrixConstants matrix) Finset.univ.toList (.inl o)
    (fun i : ι => .inr (.inr i)) hne s₂
  have hz : s₂ (.inr (.inl o)) = 0 := Function.update_self _ _ _
  rw [hz, zero_add] at h
  simp_rw [hterm] at h
  simp only [matrixRow, execute_append]
  change Schedule.execute (matrixConstants matrix)
    (accumulate Finset.univ.toList (.inl o) (fun i : ι => .inr (.inr i))) s₂ (.inr (.inl o)) = _
  simpa only [Finset.sum_map_toList] using h

theorem matrix_row_preserves_other [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq ο] :
    Statements.MatrixRowPreservesOther (R := R) (ι := ι) (ο := ο) := by
  intro matrix o o' hne state
  have hr : (Sum.inr (Sum.inl o') : ι ⊕ MatrixRegisters ι ο) ≠ .inr (.inl o) := by
    intro h
    exact hne (Sum.inl_injective (Sum.inr_injective h))
  simp only [matrixRow, execute_append]
  have ha := accumulate_outside (ι := ι) (σ := MatrixRegisters ι ο) (matrixConstants matrix)
    Finset.univ.toList (Sum.inl o) (fun i : ι => Sum.inr (Sum.inr i))
    (Schedule.execute (matrixConstants matrix) [.constant (.inl o) none]
      (Schedule.execute (matrixConstants matrix) (matrixScale o) state)) (Sum.inr (Sum.inl o')) hr
  refine ha.trans ?_
  change Function.update (Schedule.execute (matrixConstants matrix) (matrixScale o) state)
    (Sum.inr (Sum.inl o)) 0 (Sum.inr (Sum.inl o')) = _
  rw [Function.update_of_ne hr]
  exact matrix_scale_preserves_output matrix o o' state

theorem matrix_row_counts [Fintype ι] : Statements.MatrixRowCounts (ι := ι) (ο := ο) := by
  intro o
  have hs := placed_array_counts (Sum.inl : ι → ι ⊕ MatrixRegisters ι ο) Sum.inr
    (id : Option (ο × ι) → Option (ο × ι)) Finset.univ.toList
    (fun i => (InputOperation.scale (some (o, i)) i : InputOperation ι (Option (ο × ι))))
  have hc : Schedule.cost (matrixScale (ι := ι) o) = Fintype.card ι := by
    simpa [matrixScale, InputOperation.cost] using hs.1
  have hm : Schedule.variableProducts (matrixScale (ι := ι) o) = 0 := by
    simpa [matrixScale, InputOperation.variableProducts] using hs.2
  have ha := accumulate_counts (χ := Option (ο × ι)) (ι := ι) Finset.univ.toList (.inl o)
    (fun i : ι => (Sum.inr (Sum.inr i) : ι ⊕ MatrixRegisters ι ο))
  have hz : Schedule.cost ([.constant (.inl o) none] : Schedule ι (MatrixRegisters ι ο) (Option (ο × ι))) = 0 := rfl
  constructor
  · simp only [matrixRow, (schedule_append_counts _ _).1, hc, ha.1, hz, Nat.add_zero,
      Finset.length_toList, Finset.card_univ]
    omega
  · simp only [matrixRow, (schedule_append_counts _ _).2, hm, ha.2]
    simp [Schedule.variableProducts, Instruction.variableProducts]

theorem matrix_rows_correct [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq ο] :
    Statements.MatrixRowsCorrect (R := R) (ι := ι) (ο := ο) := by
  intro matrix keys
  induction keys with
  | nil => intros; rfl
  | cons key keys ih =>
    intro state o
    change Schedule.execute (matrixConstants matrix) (matrixRow key ++ matrixRows keys) state _ = _
    rw [execute_append, ih]
    simp only [execute_input]
    by_cases he : o = key
    · subst o
      rw [matrix_row_correct]
      simp
    · rw [matrix_row_preserves_other matrix key o he]
      simp [List.mem_cons, he]

theorem matrix_rows_counts [Fintype ι] : Statements.MatrixRowsCounts (ι := ι) (ο := ο) := by
  intro keys
  induction keys with
  | nil => constructor <;> simp [matrixRows, Schedule.cost, Schedule.variableProducts]
  | cons key keys ih =>
    change Schedule.cost (matrixRow key ++ matrixRows keys) = _ ∧
      Schedule.variableProducts (matrixRow key ++ matrixRows keys) = _
    constructor
    · rw [(schedule_append_counts _ _).1, (matrix_row_counts key).1, ih.1]
      simp [List.length_cons, Nat.succ_mul, Nat.add_comm]
    · rw [(schedule_append_counts _ _).2, (matrix_row_counts key).2, ih.2, Nat.zero_add]

theorem matrix_program_correct [CommRing R] [Fintype ι] [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.MatrixProgramCorrect (R := R) (ι := ι) (ο := ο) := by
  intro matrix
  have h := assemble_program_correct (Fintype.equivFin (MatrixRegisters ι ο))
    (Fintype.equivFin (Option (ο × ι))) (matrixConstants matrix) (matrixRows Finset.univ.toList)
    (fun o => .inr (.inl o))
  have hc := assemble_program_counts (Fintype.equivFin (MatrixRegisters ι ο))
    (Fintype.equivFin (Option (ο × ι))) (matrixConstants matrix) (matrixRows Finset.univ.toList)
    (fun o => .inr (.inl o))
  have hr := matrix_rows_counts (ι := ι) (Finset.univ.toList : List ο)
  refine ⟨?_, ?_, hc.2.1.trans hr.2, ?_⟩
  · intro input
    funext o
    have ht := matrix_rows_correct matrix Finset.univ.toList (Sum.elim input (fun _ => 0)) o
    exact (congrFun (h input) o).trans (by simpa using ht)
  · calc
      (matrixProgram matrix).cost = Finset.univ.toList.length * (2 * Fintype.card ι) := hc.1.trans hr.1
      _ = 2 * Fintype.card ο * Fintype.card ι := by
        simp only [Finset.length_toList, Finset.card_univ]
        ring
  · apply hc.2.2.trans
    simp only [MatrixRegisters, Fintype.card_option, Fintype.card_prod, Fintype.card_sum]
    omega

theorem matrix_program_separated [CommRing R] [Fintype κ] [Fintype ο] [DecidableEq κ] [DecidableEq ο] :
    Statements.MatrixProgramSeparated (R := R) (κ := κ) (ο := ο) := by
  intro matrix
  exact program_zero_products_separated _ (matrix_program_correct matrix).2.2.1

end MachineProofs.Arithmetic.Proofs
