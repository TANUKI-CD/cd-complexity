module

public import specs.LoopAlgebras.Main
public import specs.Arithmetic.Frames
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin

/-!
# A depth-first Hadamard schedule with reusable workspace

Source: `sources/quasilinear-loop-algebras/main.tex`, Algorithm
`alg:loop` and the transform counts in Proposition `prop:loop-correctness`.
A transform of `N=2^n` coordinates uses `nN` additions/subtractions.

At a doubled level the schedule uses one output array, one half-size
operand buffer, and a single child frame. It completes the plus call,
saves that result into the first output half, then reuses the operand
buffer and child frame for the minus call. All fixed-coefficient pools
are empty: these transforms only copy, add, and subtract.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

open Arithmetic
universe u

/-- Symbolic writable registers at a transform level. At level zero
there is one output coefficient. At level `n+1`, the summands are the
whole output array, a half-size operand buffer, and the reusable child frame. -/
abbrev HadRegisters : ℕ → Type
  | 0 => Index 0
  | n + 1 => Index (n + 1) ⊕ (Index n ⊕ HadRegisters n)

/-- The explicit finite register set obtained by the recursive array split. -/
@[instance_reducible] def hadRegisterFintype : (n : ℕ) → Fintype (HadRegisters n)
  | 0 => inferInstanceAs (Fintype (Index 0))
  | n + 1 =>
      letI := hadRegisterFintype n
      inferInstanceAs (Fintype (Index (n + 1) ⊕ (Index n ⊕ HadRegisters n)))

/-- Finiteness of the actual symbolic register names, used by the compiler. -/
instance (n : ℕ) : Fintype (HadRegisters n) := hadRegisterFintype n

/-- Equality of register names follows the same array split and is
independent of all ring inputs. -/
@[instance_reducible] def hadRegisterDecidableEq : (n : ℕ) → DecidableEq (HadRegisters n)
  | 0 => inferInstanceAs (DecidableEq (Index 0))
  | n + 1 =>
      letI := hadRegisterDecidableEq n
      inferInstanceAs (DecidableEq (Index (n + 1) ⊕ (Index n ⊕ HadRegisters n)))

/-- The compiler and schedule semantics use this fixed equality test. -/
instance (n : ℕ) : DecidableEq (HadRegisters n) := hadRegisterDecidableEq n

/-- The output location of one transform coefficient in its own frame. -/
def hadOutput : (n : ℕ) → Index n → HadRegisters n
  | 0, i => i
  | _ + 1, i => .inl i

/-- The reusable half-size operand buffer at a doubled level. -/
def hadBuffer (n : ℕ) (i : Index n) : HadRegisters (n + 1) := .inr (.inl i)

/-- Placement of the one child frame inside its parent frame. -/
def hadChildRegister (n : ℕ) (r : HadRegisters n) : HadRegisters (n + 1) := .inr (.inr r)

/-- Child input ports read from the operand buffer prepared for that call. -/
def hadChildInput (n : ℕ) (i : Index n) : Index (n + 1) ⊕ HadRegisters (n + 1) :=
  .inr (hadBuffer n i)

/-- Form `left x + right x` (`minus=false`) or `left x - right x`
(`minus=true`) in the reusable operand buffer. -/
noncomputable def hadPrepare (n : ℕ) (minus : Bool) :
    Schedule (Index (n + 1)) (HadRegisters (n + 1)) (Fin 0) :=
  placedArray Sum.inl (hadBuffer n) id Finset.univ.toList
    (fun i => if minus then
      (InputOperation.subtract (Fin.cons false i) (Fin.cons true i) : InputOperation (Index (n + 1)) (Fin 0))
      else .add (Fin.cons false i) (Fin.cons true i))

/-- Run one half-size schedule in the reusable child frame. The
two recursive calls use exactly the same writable register locations. -/
def hadChildCall (n : ℕ) (child : Schedule (Index n) (HadRegisters n) (Fin 0)) :
    Schedule (Index (n + 1)) (HadRegisters (n + 1)) (Fin 0) :=
  child.map (Instruction.place (hadChildInput n) (hadChildRegister n) id)

/-- Copy the child result into one selected output half, preserving
both the operand buffer and the other output half. -/
noncomputable def hadSave (n : ℕ) (side : Bool) :
    Schedule (Index (n + 1)) (HadRegisters (n + 1)) (Fin 0) :=
  placedArray (fun i => .inr (hadChildRegister n (hadOutput n i)))
    (fun i => hadOutput (n + 1) (Fin.cons side i)) id Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (Index n) (Fin 0)))

/-- The actual recursively generated arithmetic schedule for `H_N`.
There are two child executions but only one child workspace. -/
noncomputable def hadSchedule : (n : ℕ) → Schedule (Index n) (HadRegisters n) (Fin 0)
  | 0 => tabulateSchedule (Finset.univ.toList : List (Index 0)) id (fun i => .copy i)
  | n + 1 => hadPrepare n false ++ hadChildCall n (hadSchedule n) ++ hadSave n false ++
      hadPrepare n true ++ hadChildCall n (hadSchedule n) ++ hadSave n true

/-- The complete transform program, with every symbolic register
enumerated in its counted physical workspace and with no constant pool. -/
noncomputable def hadProgram (R : Type u) [CommRing R] (n : ℕ) :
    Program R (Index n) (Index n) :=
  assembleProgram (Fintype.equivFin (HadRegisters n)) (Equiv.refl (Fin 0))
    Fin.elim0 (hadSchedule n) (fun i => .inr (hadOutput n i))

namespace Statements

/-- The number of `n`-bit coordinate indices is exactly `2^n`. -/
abbrev IndexCardinality : Prop := ∀ n : ℕ, Fintype.card (Index n) = 2 ^ n

/-- The recursive register frame is linear in the transform size. -/
abbrev HadRegisterBound : Prop := ∀ n : ℕ, Fintype.card (HadRegisters n) ≤ 3 * 2 ^ n

/-- The child frame is disjoint from its operand buffer. -/
abbrev HadChildPlacement : Prop := ∀ n : ℕ,
  SafePlacement (hadChildInput n) (hadChildRegister n)

/-- Each preparation step writes a separate operand-buffer cell. -/
abbrev HadPreparePlacement : Prop := ∀ n : ℕ,
  SafePlacement (Sum.inl : Index (n + 1) → Index (n + 1) ⊕ HadRegisters (n + 1)) (hadBuffer n)

/-- Saving a result reads the child frame and writes a separate output half. -/
abbrev HadSavePlacement : Prop := ∀ (n : ℕ) (side : Bool),
  SafePlacement (fun i => (.inr (hadChildRegister n (hadOutput n i)) :
    Index (n + 1) ⊕ HadRegisters (n + 1)))
    (fun i => hadOutput (n + 1) (Fin.cons side i))

/-- Correct operand preparation, including reuse from arbitrary old buffer values. -/
abbrev HadPrepareCorrect {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ) (minus : Bool)
  (state : (Index (n + 1) ⊕ HadRegisters (n + 1)) → R) (i : Index n),
  Schedule.execute Fin.elim0 (hadPrepare n minus) state (.inr (hadBuffer n i)) =
    if minus then state (.inl (Fin.cons false i)) - state (.inl (Fin.cons true i))
    else state (.inl (Fin.cons false i)) + state (.inl (Fin.cons true i))

/-- Correct copying of a completed child result to its output half. -/
abbrev HadSaveCorrect {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ) (side : Bool)
  (state : (Index (n + 1) ⊕ HadRegisters (n + 1)) → R) (i : Index n),
  Schedule.execute Fin.elim0 (hadSave n side) state
    (.inr (hadOutput (n + 1) (Fin.cons side i))) =
      state (.inr (hadChildRegister n (hadOutput n i)))

/-- Passing correctness of a half-size transform through the concrete
child-frame placement, without assuming that its writable cells are zero. -/
abbrev HadChildCallCorrect {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ)
  (child : Schedule (Index n) (HadRegisters n) (Fin 0)),
  (∀ (state : (Index n ⊕ HadRegisters n) → R) (i : Index n),
    Schedule.execute Fin.elim0 child state (.inr (hadOutput n i)) =
      hadamard n (fun j => state (.inl j)) i) →
  ∀ (state : (Index (n + 1) ⊕ HadRegisters (n + 1)) → R) (i : Index n),
    Schedule.execute Fin.elim0 (hadChildCall n child) state
      (.inr (hadChildRegister n (hadOutput n i))) =
        hadamard n (fun j => state (.inr (hadBuffer n j))) i

/-- Operand preparation preserves every saved output coefficient. -/
abbrev HadPreparePreservesOutput {R : Type u} [CommRing R] : Prop :=
  ∀ (n : ℕ) (minus : Bool) (state : (Index (n + 1) ⊕ HadRegisters (n + 1)) → R)
    (i : Index (n + 1)),
    Schedule.execute Fin.elim0 (hadPrepare n minus) state (.inr (hadOutput (n + 1) i)) =
      state (.inr (hadOutput (n + 1) i))

/-- Reusing the child frame preserves all coefficients already saved
in the parent's output array. -/
abbrev HadChildPreservesOutput {R : Type u} [CommRing R] : Prop :=
  ∀ (n : ℕ) (child : Schedule (Index n) (HadRegisters n) (Fin 0))
    (state : (Index (n + 1) ⊕ HadRegisters (n + 1)) → R) (i : Index (n + 1)),
    Schedule.execute Fin.elim0 (hadChildCall n child) state (.inr (hadOutput (n + 1) i)) =
      state (.inr (hadOutput (n + 1) i))

/-- Saving the second child result preserves the first output half
(and conversely). This is the final reuse invariant of the transform. -/
abbrev HadSavePreservesOther {R : Type u} [CommRing R] : Prop :=
  ∀ (n : ℕ) (side : Bool) (state : (Index (n + 1) ⊕ HadRegisters (n + 1)) → R)
    (i : Index n),
    Schedule.execute Fin.elim0 (hadSave n side) state
        (.inr (hadOutput (n + 1) (Fin.cons (!side) i))) =
      state (.inr (hadOutput (n + 1) (Fin.cons (!side) i)))

/-- Transform phase counts: each preparation has `N/2` ring operations,
each save has zero, and neither phase performs variable multiplication. -/
abbrev HadPhaseCounts : Prop := ∀ (n : ℕ) (side : Bool),
  Schedule.cost (hadPrepare n side) = 2 ^ n ∧
  Schedule.variableProducts (hadPrepare n side) = 0 ∧
  Schedule.cost (hadSave n side) = 0 ∧
  Schedule.variableProducts (hadSave n side) = 0

/-- Exactly `n·2^n` ring operations and no variable products in the
actual recursive instruction list, as used by Proposition `prop:loop-correctness`. -/
abbrev HadScheduleCounts : Prop := ∀ n : ℕ,
  Schedule.cost (hadSchedule n) = n * 2 ^ n ∧
  Schedule.variableProducts (hadSchedule n) = 0

/-- The generated register schedule computes the Hadamard transform
on every input, for every initial value of its writable registers. -/
abbrev HadScheduleCorrect {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ)
  (state : (Index n ⊕ HadRegisters n) → R) (i : Index n),
  Schedule.execute Fin.elim0 (hadSchedule n) state (.inr (hadOutput n i)) =
    hadamard n (fun j => state (.inl j)) i

/-- Proposition `prop:loop-correctness`, transform subroutine: the
actual program computes `H_N`, uses exactly `nN` ring operations, no
variable multiplications, and at most `3N` auxiliary coefficients. -/
abbrev HadProgramCorrect {R : Type u} [CommRing R] : Prop := ∀ n : ℕ,
  (hadProgram R n).Computes (hadamard n) ∧
  (hadProgram R n).cost = n * 2 ^ n ∧
  (hadProgram R n).variableProducts = 0 ∧
  (hadProgram R n).auxiliaryStorage ≤ 3 * 2 ^ n

end Statements
end MachineProofs.LoopAlgebras
