module

public import specs.Arithmetic.RowPrograms
public import proofs.Arithmetic.CoefficientExtension
public import proofs.Arithmetic.Separation
public import proofs.Arithmetic.Tabulation
public import proofs.Arithmetic.Counts
public import Mathlib.Tactic

/-! Correct scalar expansion of ordered row instructions, including
alias-safe copy-back, exact arithmetic, and the one reusable child frame. -/

set_option autoImplicit false

public section
namespace MachineProofs.Arithmetic.Proofs
universe u v w z
variable {R : Type u} [CommRing R] {I : Type v} {O : Type w} {J : Type z}
variable [Fintype J] [DecidableEq I] [DecidableEq O] [DecidableEq J]

theorem row_preparation_correct : Statements.RowPreparationCorrect (R := R) (I := I) (O := O) (J := J) := by
  intro p q β hq op state
  have safe : SafePlacement (fun a : ((Bool × I) ⊕ (O ⊕ Fin p.workspace)) × J => rowAddress p q a.1 a.2) (rowTemporary p q) := by
    constructor
    · intro a b h; exact Sum.inl_injective (Sum.inr_injective h)
    · rintro ⟨a,j⟩ k
      cases a <;> simp [rowAddress,rowTemporary]
  have safeProduct (a b) : SafePlacement
      (fun j : Bool × J => rowAddress p q (if j.1 then b else a) j.2)
      (Sum.inr : (J ⊕ Fin q.workspace) → RowRegisters p q) := by
    constructor
    · exact Sum.inr_injective
    · rintro ⟨s,j⟩ k
      cases s <;> cases a <;> cases b <;> simp [rowAddress]
  have linear (op) (j) := placed_array_execution (fun a : ((Bool × I) ⊕ (O ⊕ Fin p.workspace)) × J => rowAddress p q a.1 a.2)
    (rowTemporary p q) id safe (rowConstants p q) Finset.univ.toList
    (rowLinearOperation p q op) state j
  have outside (op) (a) (j) := placed_array_outside (fun a : ((Bool × I) ⊕ (O ⊕ Fin p.workspace)) × J => rowAddress p q a.1 a.2)
    (rowTemporary p q) id (rowConstants p q) Finset.univ.toList
    (rowLinearOperation p q op) state (rowAddress p q a j)
    (by intro k; cases a <;> simp [rowAddress,rowTemporary])
  cases op with
  | multiply d a b =>
    constructor
    · intro r j
      exact placed_program_call_outside q _ Sum.inr (Option.map Sum.inr) _ state _
        (by intro k; cases r <;> simp [rowAddress])
    · intro j
      have he := placed_program_call_correct q _ Sum.inr (Option.map Sum.inr)
        (safeProduct a b) (rowConstants p q) (by funext c; cases c <;> rfl) state j
      have hv := congrFun (hq (fun k : Bool × J =>
        state (rowAddress p q (if k.1 then b else a) k.2))) j
      simpa [rowProduct,rowTemporary,Instruction.coefficientStep,Instruction.destination] using he.trans hv
  | constant d c =>
    exact ⟨outside _, fun j => by simpa [rowLinear, rowLinearOperation, InputOperation.eval,
      rowConstants,Instruction.coefficientStep,Instruction.destination] using linear (.constant d c) j⟩
  | copy d a =>
    exact ⟨outside _, fun j => by simpa [rowLinear, rowLinearOperation, InputOperation.eval,
      Instruction.coefficientStep,Instruction.destination] using linear (.copy d a) j⟩
  | add d a b =>
    exact ⟨outside _, fun j => by simpa [rowLinear, rowLinearOperation, InputOperation.eval,
      Instruction.coefficientStep,Instruction.destination] using linear (.add d a b) j⟩
  | subtract d a b =>
    exact ⟨outside _, fun j => by simpa [rowLinear, rowLinearOperation, InputOperation.eval,
      Instruction.coefficientStep,Instruction.destination] using linear (.subtract d a b) j⟩
  | scale d c a =>
    exact ⟨outside _, fun j => by simpa [rowLinear, rowLinearOperation, InputOperation.eval,
      rowConstants,Instruction.coefficientStep,Instruction.destination] using linear (.scale d c a) j⟩

theorem row_save_correct : Statements.RowSaveCorrect (R := R) (I := I) (O := O) (J := J) := by
  intro p q d state a j
  have safe : SafePlacement (fun j => (Sum.inr (rowTemporary p q j) : (Bool × (I × J)) ⊕ RowRegisters p q))
      (fun j => (Sum.inl (d,j) : RowRegisters p q)) := by
    constructor
    · intro a b h; exact congrArg Prod.snd (Sum.inl_injective h)
    · intros; simp [rowTemporary]
  by_cases ha : a = .inr d
  · subst a
    simpa [rowSave,rowAddress,InputOperation.eval] using placed_array_execution
      (fun j => (Sum.inr (rowTemporary p q j) : (Bool × (I × J)) ⊕ RowRegisters p q)) (fun j => (Sum.inl (d,j) : RowRegisters p q))
      id safe (rowConstants p q) Finset.univ.toList (fun j => InputOperation.copy j) state j
  · rw [ite_eq_right (by exact fun h => (ha h).elim)]
    apply placed_array_outside
    intro k
    cases a with
    | inl a => simp [rowAddress]
    | inr a => simp only [rowAddress,ne_eq,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq]; tauto

theorem row_instruction_correct : Statements.RowInstructionCorrect (R := R) (I := I) (O := O) (J := J) := by
  intro p q β hq op state a j
  have h := row_preparation_correct p q β hq op state
  cases op <;>
    simp only [rowInstruction, execute_append, row_save_correct] <;>
    split_ifs with ha
  all_goals
    first
    | subst a; exact h.2 j
    | rw [h.1]; simp_all [Instruction.coefficientStep, Instruction.destination]

theorem row_program_correct [Fintype O] : Statements.RowProgramCorrect (R := R) (I := I) (O := O) (J := J) := by
  intro p q β hq input
  have invariant (code : Schedule (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount))
      (state : (Bool × (I × J)) ⊕ RowRegisters p q → R) a j :
      Schedule.execute (rowConstants p q) (code.flatMap (rowInstruction p q)) state (rowAddress p q a j) =
      Schedule.coefficientExecute p.constants β code (fun a j => state (rowAddress p q a j)) a j := by
    induction code generalizing state with
    | nil => rfl
    | cons op code ih =>
      simp only [List.flatMap_cons,execute_append,Schedule.coefficientExecute,List.foldl_cons]
      rw [ih]
      have hstate : (fun a j => Schedule.execute (rowConstants p q) (rowInstruction p q op)
          state (rowAddress p q a j)) =
          Instruction.coefficientStep p.constants β (fun a j => state (rowAddress p q a j)) op := by
        funext a j
        exact row_instruction_correct p q β hq op state a j
      rw [hstate]
      rfl
  have he := assemble_program_correct (Fintype.equivFin (RowRegisters p q))
    (Fintype.equivFin (RowPool p q)) (rowConstants p q) (rowSchedule p q)
    (fun o : O × J => .inr (.inl (.inl o.1,o.2)))
  funext o
  refine (congrFun (he input) o).trans ?_
  have hi := invariant p.code (Sum.elim input (fun _ => 0)) (.inr (.inl o.1)) o.2
  have hs : (fun a j => Sum.elim input (fun _ : RowRegisters p q => 0) (rowAddress p q a j)) =
      Sum.elim (fun a => if a.1 then (fun j => input (true,a.2,j)) else (fun j => input (false,a.2,j))) (fun _ => 0) := by
    funext a j
    cases a with
    | inl a => rcases a with ⟨b,i⟩; cases b <;> rfl
    | inr a => rfl
  rw [hs] at hi
  exact hi

omit [CommRing R] [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem row_instruction_cost : Statements.RowInstructionCost (R := R) (I := I) (O := O) (J := J) := by
  intro p q op
  have hs (d) := (placed_array_counts
    (fun j => (Sum.inr (rowTemporary p q j) : (Bool × (I × J)) ⊕ RowRegisters p q)) (fun j => (Sum.inl (d,j) : RowRegisters p q))
    (id : RowPool p q → RowPool p q) Finset.univ.toList (fun j => InputOperation.copy j)).1
  have hl (op) := (placed_array_counts (fun a : ((Bool × I) ⊕ (O ⊕ Fin p.workspace)) × J => rowAddress p q a.1 a.2)
    (rowTemporary p q) id Finset.univ.toList (rowLinearOperation p q op)).1
  have hp (a b) := (placed_program_call_counts (χ := RowPool p q) q
    (fun j : Bool × J => rowAddress p q (if j.1 then b else a) j.2)
    (Sum.inr : (J ⊕ Fin q.workspace) → RowRegisters p q) (Option.map Sum.inr)).1
  cases op <;> simp [rowInstruction, (schedule_append_counts _ _).1, rowSave, rowLinear,
    rowProduct, hs,hl,hp,rowLinearOperation,InputOperation.cost,Instruction.destination,
    Instruction.additions,Instruction.fixedScalarProducts,Instruction.variableProducts]

omit [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem row_program_cost [Fintype O] : Statements.RowProgramCost (R := R) (I := I) (O := O) (J := J) := by
  intro p q
  have he := assemble_program_counts (Fintype.equivFin (RowRegisters p q))
    (Fintype.equivFin (RowPool p q)) (rowConstants p q) (rowSchedule p q)
    (fun o : O × J => .inr (.inl (.inl o.1,o.2)))
  refine he.1.trans ?_
  have hc (code : Schedule (Bool × I) (O ⊕ Fin p.workspace) (Fin p.constantCount)) :
      Schedule.cost (code.flatMap (rowInstruction p q)) =
      Fintype.card J * (code.additions + code.fixedScalarProducts) + code.variableProducts * q.cost := by
    induction code with
    | nil => simp [Schedule.cost,Schedule.additions,Schedule.fixedScalarProducts,Schedule.variableProducts]
    | cons op code ih =>
      simp only [List.flatMap_cons,(schedule_append_counts _ _).1,row_instruction_cost,ih,
        Schedule.additions,Schedule.fixedScalarProducts,Schedule.variableProducts,List.map_cons,List.sum_cons]
      ring
  exact hc p.code

omit [DecidableEq I] [DecidableEq O] [DecidableEq J] in
theorem row_program_storage [Fintype O] [Nonempty J] : Statements.RowProgramStorage (R := R) (I := I) (O := O) (J := J) := by
  intro p q
  have he := assemble_program_counts (Fintype.equivFin (RowRegisters p q))
    (Fintype.equivFin (RowPool p q)) (rowConstants p q) (rowSchedule p q)
    (fun o : O × J => .inr (.inl (.inl o.1,o.2)))
  apply he.2.2.trans_le
  simp only [RowRegisters,RowPool,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option,Program.auxiliaryStorage]
  nlinarith [Nat.le_mul_of_pos_right p.constantCount (Fintype.card_pos (α := J))]

end MachineProofs.Arithmetic.Proofs
