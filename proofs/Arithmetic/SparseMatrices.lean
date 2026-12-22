module

public import specs.Arithmetic.SparseMatrices
public import proofs.Arithmetic.Matrices

/-! Proofs of fixed sparse map evaluation and its linear resource
bounds specified in `specs/Arithmetic/SparseMatrices.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} {ι : Type v} {ο : Type w} {ε : Type z}

theorem sparse_support_count [Fintype ε] [Fintype ο] [DecidableEq ο] :
    Statements.SparseSupportCount (ε := ε) (ο := ο) := by
  intro row
  have h := Finset.card_eq_sum_card_fiberwise (f := row) (s := Finset.univ) (t := Finset.univ)
    (by intro e _; exact Finset.mem_univ _)
  simpa only [sparseKeys, Finset.length_toList, Finset.card_univ] using h.symm

theorem sparse_scale_correct [CommRing R] [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] :
    Statements.SparseScaleCorrect (R := R) (ι := ι) (ο := ο) (ε := ε) := by
  intro column weight state e
  have hs : SafePlacement (Sum.inl : ι → ι ⊕ SparseRegisters ε ο) (Sum.inr : ε → SparseRegisters ε ο) :=
    ⟨Sum.inr_injective, by intros; simp⟩
  have h := placed_array_execution _ _ (id : Option ε → Option ε) hs (dotConstants weight)
    Finset.univ.toList (fun e => (InputOperation.scale (some e) (column e) : InputOperation ι (Option ε))) state e
  simpa [sparseScale, InputOperation.eval, dotConstants] using h

theorem sparse_row_correct [CommRing R] [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] :
    Statements.SparseRowCorrect (R := R) (ι := ι) (ο := ο) (ε := ε) := by
  intro row weight o state
  have hne (e : ε) : (Sum.inr (Sum.inr e) : ι ⊕ SparseRegisters ε ο) ≠ .inr (.inl o) := by
    intro h
    cases Sum.inr_injective h
  have h := accumulate_correct (dotConstants weight) (sparseKeys row o) (.inl o)
    (fun e : ε => .inr (.inr e)) hne (Function.update state (.inr (.inl o)) 0)
  rw [Function.update_self, zero_add] at h
  have ht : (fun e : ε => Function.update state (.inr (.inl o)) 0 (.inr (.inr e))) =
      (fun e => state (.inr (.inr e))) := by
    funext e
    exact Function.update_of_ne (hne e) _ state
  rw [ht] at h
  simp only [sparseRow, execute_append]
  exact h

theorem sparse_row_preserves_terms [CommRing R] [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] :
    Statements.SparseRowPreservesTerms (R := R) (ι := ι) (ο := ο) (ε := ε) := by
  intro row weight o state e
  have hne : (Sum.inr (Sum.inr e) : ι ⊕ SparseRegisters ε ο) ≠ .inr (.inl o) := by
    intro h
    cases Sum.inr_injective h
  have h := accumulate_outside (dotConstants weight) (sparseKeys row o) (.inl o)
    (fun e : ε => .inr (.inr e)) (Function.update state (.inr (.inl o)) 0) (.inr (.inr e)) hne
  simp only [sparseRow, execute_append]
  exact h.trans (Function.update_of_ne hne _ state)

theorem sparse_row_preserves_other [CommRing R] [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] :
    Statements.SparseRowPreservesOther (R := R) (ι := ι) (ο := ο) (ε := ε) := by
  intro row weight o o' ho state
  have hne : (Sum.inr (Sum.inl o') : ι ⊕ SparseRegisters ε ο) ≠ .inr (.inl o) := by
    intro h
    exact ho (Sum.inl_injective (Sum.inr_injective h))
  have h := accumulate_outside (dotConstants weight) (sparseKeys row o) (.inl o)
    (fun e : ε => .inr (.inr e)) (Function.update state (.inr (.inl o)) 0) (.inr (.inl o')) hne
  simp only [sparseRow, execute_append]
  exact h.trans (Function.update_of_ne hne _ state)

theorem sparse_rows_correct [CommRing R] [Fintype ε] [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] :
    Statements.SparseRowsCorrect (R := R) (ι := ι) (ο := ο) (ε := ε) := by
  intro row weight keys
  induction keys with
  | nil => intros; rfl
  | cons key keys ih =>
    intro state o
    change Schedule.execute (dotConstants weight) (sparseRow row key ++ sparseRows row keys) state _ = _
    rw [execute_append, ih]
    have ht : (fun e : ε => Schedule.execute (dotConstants weight) (sparseRow row key) state (.inr (.inr e))) =
        (fun e => state (.inr (.inr e))) := by
      funext e
      exact sparse_row_preserves_terms row weight key state e
    rw [ht]
    by_cases he : o = key
    · subst o
      rw [sparse_row_correct]
      simp
    · rw [sparse_row_preserves_other row weight key o he]
      simp [List.mem_cons, he]

theorem sparse_row_counts [Fintype ε] [DecidableEq ο] :
    Statements.SparseRowCounts (ι := ι) (ο := ο) (ε := ε) := by
  intro row o
  have ha := accumulate_counts (χ := Option ε) (ι := ι) (sparseKeys row o) (.inl o)
    (fun e : ε => (Sum.inr (Sum.inr e) : ι ⊕ SparseRegisters ε ο))
  constructor
  · change Schedule.cost ([.constant (.inl o) none] ++ accumulate (sparseKeys row o) (.inl o)
      (fun e : ε => (.inr (.inr e) : ι ⊕ SparseRegisters ε ο))) = _
    rw [(schedule_append_counts _ _).1, ha.1]
    simp [Schedule.cost, Instruction.cost]
  · change Schedule.variableProducts ([.constant (.inl o) none] ++ accumulate (sparseKeys row o) (.inl o)
      (fun e : ε => (.inr (.inr e) : ι ⊕ SparseRegisters ε ο))) = _
    rw [(schedule_append_counts _ _).2, ha.2]
    rfl

theorem sparse_rows_counts [Fintype ε] [DecidableEq ο] :
    Statements.SparseRowsCounts (ι := ι) (ο := ο) (ε := ε) := by
  intro row keys
  induction keys with
  | nil => exact ⟨rfl, rfl⟩
  | cons key keys ih =>
    change Schedule.cost (sparseRow row key ++ sparseRows row keys) = _ ∧
      Schedule.variableProducts (sparseRow row key ++ sparseRows row keys) = _
    constructor
    · rw [(schedule_append_counts _ _).1, (sparse_row_counts row key).1, ih.1]
      rfl
    · rw [(schedule_append_counts _ _).2, (sparse_row_counts row key).2, ih.2, Nat.zero_add]

theorem sparse_program_correct [CommRing R] [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] :
    Statements.SparseProgramCorrect (R := R) (ι := ι) (ο := ο) (ε := ε) := by
  intro row column weight
  have h := assemble_program_correct (Fintype.equivFin (SparseRegisters ε ο)) (Fintype.equivFin (Option ε))
    (dotConstants weight) (sparseSchedule row column) (fun o => .inr (.inl o))
  have hc := assemble_program_counts (Fintype.equivFin (SparseRegisters ε ο)) (Fintype.equivFin (Option ε))
    (dotConstants weight) (sparseSchedule row column) (fun o => .inr (.inl o))
  have hs := placed_array_counts (Sum.inl : ι → ι ⊕ SparseRegisters ε ο) Sum.inr
    (id : Option ε → Option ε) Finset.univ.toList
    (fun e => (InputOperation.scale (some e) (column e) : InputOperation ι (Option ε)))
  have hscale : Schedule.cost (sparseScale (ο := ο) column) = Fintype.card ε := by
    simpa [sparseScale, InputOperation.cost] using hs.1
  have hscaleprod : Schedule.variableProducts (sparseScale (ο := ο) column) = 0 := by
    simpa [sparseScale, InputOperation.variableProducts] using hs.2
  have hr := sparse_rows_counts (ι := ι) row Finset.univ.toList
  have hsum : (Finset.univ.toList.map (fun o => (sparseKeys row o).length)).sum = Fintype.card ε := by
    rw [Finset.sum_map_toList, sparse_support_count]
  refine ⟨?_, hc.1.trans ?_, hc.2.1.trans ?_, hc.2.2.trans ?_⟩
  · intro input
    funext o
    have hv := sparse_rows_correct row weight Finset.univ.toList
      (Schedule.execute (dotConstants weight) (sparseScale column) (Sum.elim input (fun _ => 0))) o
    have ht (e : ε) : Schedule.execute (dotConstants weight) (sparseScale (ο := ο) column)
        (Sum.elim input (fun _ => 0)) (.inr (.inr e)) = weight e * input (column e) :=
      sparse_scale_correct column weight _ e
    refine (congrFun (h input) o).trans ?_
    simp only [sparseSchedule, execute_append]
    simpa only [Finset.mem_toList, Finset.mem_univ, ite_true, ht] using hv
  · simp only [sparseSchedule, (schedule_append_counts _ _).1, hscale, hr.1, hsum]
    omega
  · simp only [sparseSchedule, (schedule_append_counts _ _).2, hscaleprod, hr.2, Nat.zero_add]
  · simp only [SparseRegisters, Fintype.card_option, Fintype.card_sum]
    omega

theorem sparse_linear_map_apply [CommRing R] [Fintype ε] [DecidableEq ο] :
    Statements.SparseLinearMapApply (R := R) (ι := ι) (ο := ο) (ε := ε) := by
  intro row column weight input o
  change (((sparseKeys row o).map (fun e => weight e •
    (LinearMap.proj (column e) : (ι → R) →ₗ[R] R))).sum) input = _
  generalize sparseKeys row o = keys
  induction keys with
  | nil => rfl
  | cons e keys ih =>
    simpa only [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul] using congrArg (weight e * input (column e) + ·) ih

theorem sparse_program_linear [CommRing R] [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq ο] [DecidableEq ε] :
    Statements.SparseProgramLinear (R := R) (ι := ι) (ο := ο) (ε := ε) := by
  intro row column weight input
  funext o
  exact (congrFun ((sparse_program_correct row column weight).1 input) o).trans
    (sparse_linear_map_apply row column weight input o).symm

end MachineProofs.Arithmetic.Proofs
