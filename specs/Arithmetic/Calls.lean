module

public import specs.Arithmetic.Frames
public import Mathlib.Data.Fintype.Sum

/-!
# Calling a verified program inside another register schedule

Implementation of subroutine composition used in
`sources/quasilinear-loop-algebras/main.tex`, Algorithm `alg:loop` and
Proposition `prop:loop-correctness`, and in the coefficient arithmetic
of `sources/2609.11588/main.tex`, Section 4.

A complete program is specified with zero initial writable registers.
A call first initializes its entire writable frame, then executes its
actual instructions. It therefore works in reused storage with arbitrary
old values. The extended constant pool contains one shared zero in
addition to the original constants. Initialization is assignment, with
no ring operations under the arithmetic model of `Programs.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w
variable {R : Type u} {ι : Type v} {ο : Type w}

/-- The original constants, with `none` denoting the zero used when
initializing a reusable subroutine frame. -/
def Program.callConstants [Zero R] (p : Program R ι ο) : Option (Fin p.constantCount) → R :=
  fun c => c.elim 0 p.constants

/-- Assign zero to every writable register, including the child
program's output array. Prior contents are immaterial after this phase. -/
noncomputable def Program.initialize [Fintype ο] (p : Program R ι ο) :
    Schedule ι (ο ⊕ Fin p.workspace) (Option (Fin p.constantCount)) :=
  tabulateSchedule Finset.univ.toList id (fun _ => .constant none)

/-- The original instruction list, with its constant indices embedded
in the shared extended pool. No registers are added by this translation. -/
def Program.callBody (p : Program R ι ο) :
    Schedule ι (ο ⊕ Fin p.workspace) (Option (Fin p.constantCount)) :=
  p.code.map (Instruction.place Sum.inl id some)

/-- The complete reusable subroutine schedule, including initialization. -/
noncomputable def Program.callSchedule [Fintype ο] (p : Program R ι ο) :
    Schedule ι (ο ⊕ Fin p.workspace) (Option (Fin p.constantCount)) :=
  p.initialize ++ p.callBody

namespace Statements

/-- Zero initialization preserves read-only inputs and replaces every
writable cell by zero, irrespective of the old frame contents. -/
abbrev ProgramInitialization {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] [Fintype ο] : Prop :=
  ∀ (p : Program R ι ο) (state : (ι ⊕ (ο ⊕ Fin p.workspace)) → R),
    Schedule.execute p.callConstants p.initialize state =
      Sum.elim (fun i => state (.inl i)) (fun _ => 0)

/-- Constant-pool embedding leaves the semantics of the child body unchanged. -/
abbrev ProgramCallBodyExecution {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R ι ο) (state : (ι ⊕ (ο ⊕ Fin p.workspace)) → R),
    Schedule.execute p.callConstants p.callBody state =
      Schedule.execute p.constants p.code state

/-- A subroutine call computes the child program's actual `run`
semantics, including its required zero initialization. This statement
does not assume that the calling frame was initially empty. -/
abbrev ProgramCallCorrect {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] [Fintype ο] : Prop :=
  ∀ (p : Program R ι ο) (state : (ι ⊕ (ο ⊕ Fin p.workspace)) → R) (o : ο),
    Schedule.execute p.callConstants p.callSchedule state (.inr (.inl o)) =
      p.run (fun i => state (.inl i)) o

/-- Initializing a frame introduces no ring operations or variable products. -/
abbrev ProgramInitializationCounts {R : Type u} {ι : Type v} {ο : Type w}
    [Fintype ο] : Prop := ∀ p : Program R ι ο,
  Schedule.cost p.initialize = 0 ∧ Schedule.variableProducts p.initialize = 0

/-- Calling a program preserves its exact operation and variable-product
counts. Its original output cells are part of the caller's child frame. -/
abbrev ProgramCallCounts {R : Type u} {ι : Type v} {ο : Type w}
    [Fintype ο] : Prop := ∀ p : Program R ι ο,
  Schedule.cost p.callSchedule = p.cost ∧
    Schedule.variableProducts p.callSchedule = p.variableProducts

/-- Every prefix of the relabeled body has exactly the original
instruction-prefix semantics on the same register state. -/
abbrev ProgramCallBodyPrefix {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] : Prop :=
  ∀ (p : Program R ι ο) (state : (ι ⊕ (ο ⊕ Fin p.workspace)) → R) (k : ℕ),
    Schedule.execute p.callConstants (p.callBody.take k) state =
      Schedule.execute p.constants (p.code.take k) state

/-- After initialization, every call prefix agrees with the child's
actual zero-initialized program prefix, regardless of old frame contents.
This is needed to preserve separated products when workspace is reused. -/
abbrev ProgramCallPrefix {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}
    [DecidableEq ι] [DecidableEq ο] [Fintype ο] : Prop :=
  ∀ (p : Program R ι ο) (state : (ι ⊕ (ο ⊕ Fin p.workspace)) → R) (k : ℕ),
    Schedule.execute p.callConstants (p.callSchedule.take (p.initialize.length + k)) state =
      p.prefixState (fun i => state (.inl i)) k

/-- Initializing the child frame contains no variable multiplication. -/
abbrev ProgramInitializationNoMultiply {R : Type u} {ι : Type v} {ο : Type w}
    [Fintype ο] : Prop := ∀ (p : Program R ι ο) (d : ο ⊕ Fin p.workspace)
      (a b : ι ⊕ (ο ⊕ Fin p.workspace)),
    Instruction.multiply d a b ∉ p.initialize

end Statements
end MachineProofs.Arithmetic
