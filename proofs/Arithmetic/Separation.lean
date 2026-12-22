module

public import specs.Arithmetic.Separation
public import proofs.Arithmetic.Calls

/-! Proofs of separated-product composition through arbitrary current
states and initialized child calls, specified in `specs/Arithmetic/Separation.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z a b v' w'
variable {R : Type u} [CommRing R] {α : Type a} {β : Type b}
variable {ι : Type v} {σ : Type w} {χ : Type z} {ο : Type w}
variable {ι' : Type v'} {σ' : Type w'} {χ' : Type b}

theorem separated_from_zero [DecidableEq α] [DecidableEq σ] :
    Statements.SeparatedFromZero (R := R) (α := α) (σ := σ) (χ := χ) := by
  intro constants code
  rfl

theorem separated_from_no_products [DecidableEq ι] [DecidableEq σ] :
    Statements.SeparatedFromNoProducts (R := R) (α := α) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants code states hz k d a b hk
  exact (schedule_zero_products_no_multiply code hz d a b (List.mem_of_getElem? hk)).elim

theorem separated_from_append [DecidableEq ι] [DecidableEq σ] :
    Statements.SeparatedFromAppend (R := R) (α := α) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants first second states hf hs k d a b hk
  by_cases hlt : k < first.length
  · rw [List.getElem?_append_left hlt] at hk
    obtain ⟨L, M, hLM⟩ := hf k d a b hk
    refine ⟨L, M, ?_⟩
    intro x y
    simpa only [List.take_append_of_le_length hlt.le] using hLM x y
  · have hle : first.length ≤ k := Nat.le_of_not_gt hlt
    rw [List.getElem?_append_right hle] at hk
    obtain ⟨L, M, hLM⟩ := hs (k - first.length) d a b hk
    refine ⟨L, M, ?_⟩
    intro x y
    simpa only [List.take_append, List.take_of_length_le hle, execute_append] using hLM x y

theorem placed_separated_from [DecidableEq ι] [DecidableEq σ] [DecidableEq ι'] [DecidableEq σ'] :
    Statements.PlacedSeparatedFrom (R := R) (α := α) (ι := ι) (σ := σ) (χ := χ)
      (ι' := ι') (σ' := σ') (χ' := χ') := by
  intro inputs work coefficients hs constants code states hsep k d a b hk
  rw [List.getElem?_map, Option.map_eq_some_iff] at hk
  rcases hk with ⟨op, hop, he⟩
  cases op with
  | constant dst c => simp [Instruction.place] at he
  | copy dst src => simp [Instruction.place] at he
  | add dst src₁ src₂ => simp [Instruction.place] at he
  | subtract dst src₁ src₂ => simp [Instruction.place] at he
  | scale dst c src => simp [Instruction.place] at he
  | multiply dst left right =>
    simp only [Instruction.place, Instruction.multiply.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    obtain ⟨L, M, hLM⟩ := hsep k dst left right hop
    refine ⟨L, M, ?_⟩
    intro x y
    have hp := placed_execution inputs work coefficients hs constants (code.take k) (states x y)
    have hl := congrFun hp left
    have hr := congrFun hp right
    constructor
    · simpa only [List.map_take, Function.comp_apply] using hl.trans (hLM x y).1
    · simpa only [List.map_take, Function.comp_apply] using hr.trans (hLM x y).2

theorem program_call_separated_from [DecidableEq β] [DecidableEq ο] [Fintype ο] :
    Statements.ProgramCallSeparatedFrom (R := R) (α := α) (β := β) (ο := ο) := by
  intro p hp A B states hin k d a b hk
  change (p.initialize ++ p.callBody)[k]? = some (.multiply d a b) at hk
  by_cases hlt : k < p.initialize.length
  · rw [List.getElem?_append_left hlt] at hk
    exact (program_initialization_no_multiply p d a b (List.mem_of_getElem? hk)).elim
  · have hle : p.initialize.length ≤ k := Nat.le_of_not_gt hlt
    rw [List.getElem?_append_right hle] at hk
    change (p.code.map (Instruction.place Sum.inl id some))[k - p.initialize.length]? = some (.multiply d a b) at hk
    rw [List.getElem?_map, Option.map_eq_some_iff] at hk
    rcases hk with ⟨op, hop, he⟩
    have hi : placeAddresses (Sum.inl : (Bool × β) → (Bool × β) ⊕ (ο ⊕ Fin p.workspace)) id = id := by
      funext r
      cases r <;> rfl
    cases op with
    | constant dst c => simp [Instruction.place] at he
    | copy dst src => simp [Instruction.place] at he
    | add dst src₁ src₂ => simp [Instruction.place] at he
    | subtract dst src₁ src₂ => simp [Instruction.place] at he
    | scale dst c src => simp [Instruction.place] at he
    | multiply dst left right =>
      simp only [Instruction.place, hi, id_eq, Instruction.multiply.injEq] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      obtain ⟨L, M, hLM⟩ := hp (k - p.initialize.length) dst left right hop
      refine ⟨L.comp A, M.comp B, ?_⟩
      intro x y
      have hinput : (fun j : Bool × β => states x y (.inl j)) =
          (fun j => if j.1 then B y j.2 else A x j.2) := by
        funext j
        rcases j with ⟨side, j⟩
        cases side
        · exact (hin x y j).1
        · exact (hin x y j).2
      have hpre := program_call_prefix p (states x y) (k - p.initialize.length)
      rw [show p.initialize.length + (k - p.initialize.length) = k by omega, hinput] at hpre
      exact ⟨(congrFun hpre left).trans (hLM (A x) (B y)).1,
        (congrFun hpre right).trans (hLM (A x) (B y)).2⟩

theorem placed_program_call_correct [DecidableEq ι] [DecidableEq ο] [Fintype ο]
    [DecidableEq ι'] [DecidableEq σ'] :
    Statements.PlacedProgramCallCorrect (R := R) (ι := ι) (ο := ο) (ι' := ι') (σ' := σ') (χ := χ) := by
  intro p inputs work coefficients hs constants hpool state o
  have h := congrFun (placed_execution inputs work coefficients hs constants p.callSchedule state) (.inr (.inl o))
  rw [hpool] at h
  exact h.trans (program_call_correct p _ o)

theorem placed_program_call_outside [Fintype ο] [DecidableEq ι'] [DecidableEq σ'] :
    Statements.PlacedProgramCallOutside (R := R) (ι := ι) (ο := ο) (ι' := ι') (σ' := σ') (χ := χ) := by
  intro p inputs work coefficients constants state r hr
  exact placed_execution_outside inputs work coefficients constants p.callSchedule state r hr

omit [CommRing R] in
theorem placed_program_call_counts [Fintype ο] :
    Statements.PlacedProgramCallCounts (R := R) (ι := ι) (ο := ο) (ι' := ι') (σ' := σ') (χ := χ) := by
  intro p inputs work coefficients
  have h := placed_schedule_counts inputs work coefficients p.callSchedule
  exact ⟨h.1.trans (program_call_counts p).1, h.2.trans (program_call_counts p).2⟩

theorem placed_program_call_separated_from [DecidableEq β] [DecidableEq ο] [Fintype ο]
    [DecidableEq ι'] [DecidableEq σ'] :
    Statements.PlacedProgramCallSeparatedFrom (R := R) (α := α) (β := β) (ο := ο)
      (ι' := ι') (σ' := σ') (χ := χ) := by
  intro p inputs work coefficients hp hs constants hpool A B states hin
  apply placed_separated_from inputs work coefficients hs constants p.callSchedule states
  rw [hpool]
  exact program_call_separated_from p hp A B (fun x y => states x y ∘ placeAddresses inputs work) hin

end MachineProofs.Arithmetic.Proofs
