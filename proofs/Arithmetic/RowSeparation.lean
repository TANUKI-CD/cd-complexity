module

public import specs.Arithmetic.RowSeparation
public import proofs.Arithmetic.RowPrograms
public import proofs.Arithmetic.Separation
public import proofs.Arithmetic.CoefficientExtension
public import proofs.Arithmetic.Frames
public import proofs.Arithmetic.Tabulation
public import proofs.Arithmetic.Schedules

/-! Proofs of the row-program separation statements specified in
`specs/Arithmetic/RowSeparation.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} [CommRing R] {I : Type v} {O : Type w} {J : Type z}
variable [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq O] [DecidableEq J]

omit [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem row_instruction_products : Statements.RowInstructionProducts (R := R) (I := I) (O := O) (J := J) := by
  intro p q op
  have hsave : ∀ d, Schedule.variableProducts (rowSave p q d) = 0 := by
    intro d
    have h := (placed_array_counts
      (fun j => (Sum.inr (rowTemporary p q j) : (Bool × (I × J)) ⊕ RowRegisters p q))
      (fun j => (Sum.inl (d,j) : RowRegisters p q))
      (id : RowPool p q → RowPool p q) Finset.univ.toList
      (fun j => (InputOperation.copy j : InputOperation J (RowPool p q)))).2
    simpa [rowSave, InputOperation.variableProducts] using h
  have hlin : ∀ op, Schedule.variableProducts (rowLinear p q op) = 0 := by
    intro op
    have h := (placed_array_counts (fun a => rowAddress p q a.1 a.2) (rowTemporary p q)
      (id : RowPool p q → RowPool p q)
      Finset.univ.toList (rowLinearOperation p q op)).2
    rw [rowLinear, h]
    cases op <;> simp [rowLinearOperation, InputOperation.variableProducts]
  cases op with
  | multiply d a b =>
      simp only [rowInstruction, (schedule_append_counts _ _).2, hsave, add_zero,
        Instruction.variableProducts, one_mul]
      exact (placed_program_call_counts q _ _ _).2
  | _ =>
      simp [rowInstruction, (schedule_append_counts _ _).2, hsave, hlin, Instruction.variableProducts]

omit [Fintype I] [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem row_program_products [Fintype O] : Statements.RowProgramProducts (R := R) (I := I) (O := O) (J := J) := by
  intro p q
  have he := assemble_program_counts (Fintype.equivFin (RowRegisters p q))
    (Fintype.equivFin (RowPool p q)) (rowConstants p q) (rowSchedule p q)
    (fun o : O × J => .inr (.inl (.inl o.1,o.2)))
  refine he.2.1.trans ?_
  have hc (code : Schedule (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount)) :
      Schedule.variableProducts (code.flatMap (rowInstruction p q)) =
        Schedule.variableProducts code * q.variableProducts := by
    induction code with
    | nil => simp [Schedule.variableProducts]
    | cons op code ih =>
      rw [List.flatMap_cons, (schedule_append_counts _ _).2, row_instruction_products, ih]
      simp only [Schedule.variableProducts, List.map_cons, List.sum_cons]
      ring
  exact hc p.code

theorem row_program_separated [Fintype O] : Statements.RowProgramSeparated (R := R) (I := I) (O := O) (J := J) := by
  intro p q β hp hq hqβ
  apply assemble_program_separated
  rw [separated_from_zero]
  -- the scalar rows of the two operand arrays
  let rows : ((I × J) → R) → I → (J → R) := fun X i j => X (i, j)
  have invariant (code : Schedule (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount))
      (state : (Bool × (I × J)) ⊕ RowRegisters p q → R) a j :
      Schedule.execute (rowConstants p q) (code.flatMap (rowInstruction p q)) state (rowAddress p q a j) =
      Schedule.coefficientExecute p.constants β code (fun a j => state (rowAddress p q a j)) a j := by
    induction code generalizing state with
    | nil => rfl
    | cons op code ih =>
      simp only [List.flatMap_cons, execute_append, Schedule.coefficientExecute, List.foldl_cons]
      rw [ih]
      have hstate : (fun a j => Schedule.execute (rowConstants p q) (rowInstruction p q op)
          state (rowAddress p q a j)) =
          Instruction.coefficientStep p.constants β (fun a j => state (rowAddress p q a j)) op := by
        funext a j
        exact row_instruction_correct p q β hqβ op state a j
      rw [hstate]
      rfl
  have hinit : ∀ X Y : (I × J) → R,
      (fun a j => Sum.elim (fun j : Bool × (I × J) => if j.1 then Y j.2 else X j.2)
        (fun _ : RowRegisters p q => (0 : R)) (rowAddress p q a j)) =
      Sum.elim (fun j : Bool × I => if j.1 then rows Y j.2 else rows X j.2) (fun _ => 0) := by
    intro X Y
    funext a j
    cases a with
    | inl a => rcases a with ⟨b, i⟩; cases b <;> rfl
    | inr a => rfl
  -- linear row forms
  let ext : ((I → R) →ₗ[R] R) → ((I × J) → R) →ₗ[R] (J → R) := fun L =>
    { toFun := fun X => extendLinear L (rows X)
      map_add' := by
        intro X X'
        funext j
        simp [extendLinear, rows, Finset.sum_add_distrib, smul_add, mul_add]
      map_smul' := by
        intro r X
        funext j
        simp [extendLinear, rows, Finset.mul_sum, mul_left_comm] }
  have hprefix : ∀ k, k ≤ p.code.length →
      Schedule.SeparatedFrom (rowConstants p q) ((p.code.take k).flatMap (rowInstruction p q))
        (fun X Y => Sum.elim (fun j : Bool × (I × J) => if j.1 then Y j.2 else X j.2) (fun _ => 0)) := by
    intro k
    induction k with
    | zero =>
        intro _
        intro k d a b hk
        simp at hk
    | succ k ih =>
        intro hk
        have hlt : k < p.code.length := by omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.flatMap_append,
          List.flatMap_singleton]
        refine separated_from_append _ _ _ _ (ih (by omega)) ?_
        cases hop : p.code[k] with
        | multiply d a b =>
            obtain ⟨L, M, hLM⟩ := hp k d a b (by rw [List.getElem?_eq_getElem hlt, hop])
            have hregL : p.registerFunction k a = fun x _ => L x := by
              funext x y; exact (hLM x y).1
            have hregM : p.registerFunction k b = fun _ y => M y := by
              funext x y; exact (hLM x y).2
            have hrow : ∀ (X Y : (I × J) → R) (c : (Bool × I) ⊕ (O ⊕ Fin p.workspace)) (j : J),
                Schedule.execute (rowConstants p q) ((p.code.take k).flatMap (rowInstruction p q))
                  (Sum.elim (fun j : Bool × (I × J) => if j.1 then Y j.2 else X j.2) (fun _ => 0))
                  (rowAddress p q c j) =
                extendRegister β (rows X) (rows Y) (p.registerFunction k c) j := by
              intro X Y c j
              rw [invariant, hinit]
              exact congrFun (coefficient_prefix_correct p hp β (rows X) (rows Y) k (by omega) c) j
            simp only [rowInstruction, Instruction.destination]
            refine separated_from_append _ _ _ _ ?_ ?_
            · have hsafe : SafePlacement (fun j : Bool × J => rowAddress p q (if j.1 then b else a) j.2)
                  (Sum.inr : (J ⊕ Fin q.workspace) → RowRegisters p q) := by
                refine ⟨Sum.inr_injective, fun j s h => ?_⟩
                rcases j with ⟨side, j⟩
                cases side
                · cases a <;> simp [rowAddress] at h
                · cases b <;> simp [rowAddress] at h
              apply placed_program_call_separated_from q _ _ _ hq hsafe (rowConstants p q)
                (by funext c; cases c <;> rfl) (ext L) (ext M)
              intro X Y j
              constructor
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hrow, hregL, extend_register_left]
                rfl
              · simp only [↓reduceIte]
                rw [hrow, hregM, extend_register_right]
                rfl
            · apply separated_from_no_products
              have h := (placed_array_counts
                (fun j => (Sum.inr (rowTemporary p q j) : (Bool × (I × J)) ⊕ RowRegisters p q))
                (fun j => (Sum.inl (d,j) : RowRegisters p q))
                (id : RowPool p q → RowPool p q) Finset.univ.toList
                (fun j => (InputOperation.copy j : InputOperation J (RowPool p q)))).2
              simpa [rowSave, InputOperation.variableProducts] using h
        | _ =>
            apply separated_from_no_products
            rw [row_instruction_products]
            simp [Instruction.variableProducts]
  have h := hprefix p.code.length le_rfl
  rwa [List.take_length] at h

end MachineProofs.Arithmetic.Proofs
