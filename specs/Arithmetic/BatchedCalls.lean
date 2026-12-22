module

public import specs.Arithmetic.LinearCounts

/-!
# Reusing one child frame for a finite family of calls

Source: `sources/2609.11588/main.tex`, equation `eq:general-fusion`,
the `β_S` evaluations of `B_j` in Theorem `thm:arithmetic`, and the
shared-workspace convention of Proposition `prop:workspace`.

Each iteration initializes and executes the same child program, then
copies its outputs to a distinct saved row. Child workspace and fixed
coefficients occur once. Copies and initialization add no arithmetic.
The two operand sides remain explicit, so separation can be proved
at the actual prefixes even after earlier rows have been saved.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w
variable {R : Type u} {ι : Type v} {ο : Type w}

/-- Saved outputs for all calls and one reusable complete child frame. -/
abbrev BatchRegisters (p : Program R (Bool × ι) ο) (β : ℕ) := (Fin β × ο) ⊕ (ο ⊕ Fin p.workspace)

/-- Read the selected row of the two original input arrays. -/
def batchCallInputs (p : Program R (Bool × ι) ο) (β : ℕ) (ell : Fin β) (j : Bool × ι) :
    (Bool × (Fin β × ι)) ⊕ BatchRegisters p β := .inl (j.1, (ell, j.2))

/-- One complete child call, including its writable-frame reset. -/
noncomputable def batchCall [Fintype ο] (p : Program R (Bool × ι) ο) (β : ℕ) (ell : Fin β) :
    Schedule (Bool × (Fin β × ι)) (BatchRegisters p β) (Option (Fin p.constantCount)) :=
  p.placedCall (batchCallInputs p β ell) Sum.inr id

/-- The save phase reads the child outputs after that call finishes. -/
def batchSaveInputs (p : Program R (Bool × ι) ο) (β : ℕ) (o : ο) :
    (Bool × (Fin β × ι)) ⊕ BatchRegisters p β := .inr (.inr (.inl o))

/-- Save one output row before the next call overwrites the child frame. -/
noncomputable def batchSave [Fintype ο] (p : Program R (Bool × ι) ο) (β : ℕ) (ell : Fin β) :
    Schedule (Bool × (Fin β × ι)) (BatchRegisters p β) (Option (Fin p.constantCount)) :=
  placedArray (batchSaveInputs p β) (fun o => .inl (ell, o)) id Finset.univ.toList
    (fun o => (InputOperation.copy o : InputOperation ο (Option (Fin p.constantCount))))

/-- The source's one evaluation and its saved results. -/
noncomputable def batchStep [Fintype ο] (p : Program R (Bool × ι) ο) (β : ℕ) (ell : Fin β) :
    Schedule (Bool × (Fin β × ι)) (BatchRegisters p β) (Option (Fin p.constantCount)) :=
  batchCall p β ell ++ batchSave p β ell

/-- Sequential calls, all using the same child frame and pool. -/
noncomputable def batchSchedule [Fintype ο] (p : Program R (Bool × ι) ο) (β : ℕ) (keys : List (Fin β)) :
    Schedule (Bool × (Fin β × ι)) (BatchRegisters p β) (Option (Fin p.constantCount)) :=
  keys.flatMap (batchStep p β)

/-- A complete program for the batch. The pool is the child's pool
plus one shared initialization zero, independent of the batch length. -/
noncomputable def batchProgram [CommRing R] [Fintype ο] (p : Program R (Bool × ι) ο) (β : ℕ) :
    Program R (Bool × (Fin β × ι)) (Fin β × ο) :=
  assembleProgram (Fintype.equivFin (BatchRegisters p β)) (Fintype.equivFin (Option (Fin p.constantCount)))
    p.callConstants (batchSchedule p β Finset.univ.toList) (fun j => .inr (.inl j))

namespace Statements

/-- Child-call and saved-row placements are injective and disjoint
from their actual input ports. -/
abbrev BatchPlacements : Prop := ∀ (p : Program R (Bool × ι) ο) (β : ℕ) (ell : Fin β),
  SafePlacement (batchCallInputs p β ell) (Sum.inr : (ο ⊕ Fin p.workspace) → BatchRegisters p β) ∧
  SafePlacement (batchSaveInputs p β) (fun o : ο => (Sum.inl (ell, o) : BatchRegisters p β))

/-- A saved row receives the complete child result on that row's
original inputs, regardless of prior workspace contents. -/
abbrev BatchStepCorrect [CommRing R] [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (β : ℕ) (ell : Fin β)
    (state : (Bool × (Fin β × ι)) ⊕ BatchRegisters p β → R) (o : ο),
    Schedule.execute p.callConstants (batchStep p β ell) state (.inr (.inl (ell, o))) =
      p.run (fun j => state (.inl (j.1, (ell, j.2)))) o

/-- A later call and save leave every other saved row unchanged. -/
abbrev BatchStepOtherSaved [CommRing R] [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (β : ℕ) (ell ell' : Fin β), ell' ≠ ell →
    ∀ (state : (Bool × (Fin β × ι)) ⊕ BatchRegisters p β → R) (o : ο),
      Schedule.execute p.callConstants (batchStep p β ell) state (.inr (.inl (ell', o))) = state (.inr (.inl (ell', o)))

/-- Every listed row has its required result; unlisted saved rows
retain their prior values. Repeated row indices are allowed. -/
abbrev BatchScheduleCorrect [CommRing R] [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (β : ℕ) (keys : List (Fin β))
    (state : (Bool × (Fin β × ι)) ⊕ BatchRegisters p β → R) (ell : Fin β) (o : ο),
    Schedule.execute p.callConstants (batchSchedule p β keys) state (.inr (.inl (ell, o))) =
      if ell ∈ keys then p.run (fun j => state (.inl (j.1, (ell, j.2)))) o else state (.inr (.inl (ell, o)))

/-- One iteration has exactly the child's arithmetic counts.
The saved-result copies and initialization do not add arithmetic. -/
abbrev BatchStepCounts [Fintype ο] : Prop := ∀ (p : Program R (Bool × ι) ο) (β : ℕ) (ell : Fin β),
  (batchStep p β ell).cost = p.cost ∧ (batchStep p β ell).variableProducts = p.variableProducts ∧
  (batchStep p β ell).additions = p.additions ∧ (batchStep p β ell).fixedScalarProducts = p.fixedScalarProducts

/-- Counts scale by the actual number of emitted child calls. -/
abbrev BatchScheduleCounts [Fintype ο] : Prop := ∀ (p : Program R (Bool × ι) ο) (β : ℕ) (keys : List (Fin β)),
  (batchSchedule p β keys).cost = keys.length * p.cost ∧
  (batchSchedule p β keys).variableProducts = keys.length * p.variableProducts ∧
  (batchSchedule p β keys).additions = keys.length * p.additions ∧
  (batchSchedule p β keys).fixedScalarProducts = keys.length * p.fixedScalarProducts

/-- Complete actual execution of the batch program. -/
abbrev BatchProgramCorrect [CommRing R] [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο) (β : ℕ),
    (batchProgram p β).Computes (fun input j => p.run (fun a => input (a.1, (j.1, a.2))) j.2)

/-- Exact counts and storage of the complete batch. The child's
pool and frame occur once; only saved outputs grow with `β`. -/
abbrev BatchProgramCounts [CommRing R] [Fintype ο] : Prop := ∀ (p : Program R (Bool × ι) ο) (β : ℕ),
  (batchProgram p β).cost = β * p.cost ∧ (batchProgram p β).variableProducts = β * p.variableProducts ∧
  (batchProgram p β).additions = β * p.additions ∧ (batchProgram p β).fixedScalarProducts = β * p.fixedScalarProducts ∧
  (batchProgram p β).auxiliaryStorage = p.auxiliaryStorage + (β + 1) * Fintype.card ο + 1

/-- Prefix separation through all reused calls, even when old
writable values depend on both original operand arrays arbitrarily. -/
abbrev BatchScheduleSeparatedFrom [CommRing R] [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο), p.SeparatedProducts → ∀ (β : ℕ) (keys : List (Fin β))
    (states : (Fin β × ι → R) → (Fin β × ι → R) → ((Bool × (Fin β × ι)) ⊕ BatchRegisters p β → R)),
    (∀ x y side j, states x y (.inl (side, j)) = if side then y j else x j) →
      Schedule.SeparatedFrom p.callConstants (batchSchedule p β keys) states

/-- The compiled batch retains the child's separated products. -/
abbrev BatchProgramSeparated [CommRing R] [Fintype ο] [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R (Bool × ι) ο), p.SeparatedProducts → ∀ β : ℕ, (batchProgram p β).SeparatedProducts

end Statements
end MachineProofs.Arithmetic
