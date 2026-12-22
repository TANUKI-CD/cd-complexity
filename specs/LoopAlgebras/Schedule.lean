module

public import specs.LoopAlgebras.XorSchedule
public import specs.LoopAlgebras.Coefficients
public import specs.Arithmetic.Calls
public import Mathlib.Data.Fintype.Option

/-!
# The complete loop-algebra arithmetic schedule

Source: `sources/quasilinear-loop-algebras/main.tex`, Algorithm
`alg:loop` and Proposition `prop:loop-correctness`.

This construction accepts an actual Cayley–Dickson arithmetic program,
rather than a unit-cost multiplication oracle. It includes the four
sum/difference arrays, the counted XOR subroutine, the entire called
program frame and constant pool, and the final additions and halvings.
The last statements isolate the source's reduction from the general
Cayley–Dickson resource theorem; they do not assume that theorem silently.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

open Arithmetic
universe u
variable {R : Type u} [CommRing R]

/-- Writable arrays for the complete algorithm: four input sum/difference
arrays; the shared XOR frame; the called Cayley–Dickson output/workspace;
and the final sum/difference and scaled result arrays. -/
abbrev LoopRegisters (n workspace : ℕ) := (Bool × Bool × Index n) ⊕
  (XorRegisters n ⊕ ((Index n ⊕ Fin workspace) ⊕ (SignedIndex n ⊕ SignedIndex n)))

/-- Register equality depends only on the fixed finite array indices. -/
noncomputable instance (n w : ℕ) : DecidableEq (LoopRegisters n w) := Classical.decEq _

/-- One of the four prepared arrays. `side` selects the operand;
`difference=false` is `c`, and `difference=true` is `d`. -/
def loopPrepared (n w : ℕ) (side difference : Bool) (i : Index n) : LoopRegisters n w :=
  .inl (side, difference, i)

/-- Placement of the counted group-algebra multiplication frame. -/
def loopXorRegister (n w : ℕ) (r : XorRegisters n) : LoopRegisters n w := .inr (.inl r)

/-- Placement of the called Cayley–Dickson program's entire writable frame. -/
def loopCDRegister (n w : ℕ) (r : Index n ⊕ Fin w) : LoopRegisters n w := .inr (.inr (.inl r))

/-- Unscaled `f+g` and `f-g` coefficients in the recombination phase. -/
def loopCombined (n w : ℕ) (i : SignedIndex n) : LoopRegisters n w := .inr (.inr (.inr (.inl i)))

/-- The final loop-algebra output coefficients after division by two. -/
def loopOutput (n w : ℕ) (i : SignedIndex n) : LoopRegisters n w := .inr (.inr (.inr (.inr i)))

/-- Shared pool indices: `inl false` is `half`, `inl true` is `half^n`,
`inr none` is zero, and `inr (some k)` references a child constant. -/
abbrev LoopPool {n : ℕ} (p : Program R (Bool × Index n) (Index n)) :=
  Bool ⊕ Option (Fin p.constantCount)

/-- The complete fixed-coefficient pool, independent of the two inputs. -/
def loopConstants (half : R) (n : ℕ) (p : Program R (Bool × Index n) (Index n)) : LoopPool p → R :=
  Sum.elim (fun side => if side then half ^ n else half) p.callConstants

/-- Algorithm `alg:loop`, the four arrays `c,d,c',d'`, computed with
one addition or subtraction per coordinate. -/
noncomputable def loopPrepare (n : ℕ) (p : Program R (Bool × Index n) (Index n)) :
    Schedule (Bool × SignedIndex n) (LoopRegisters n p.workspace) (LoopPool p) :=
  placedArray Sum.inl (fun j : Bool × Bool × Index n => loopPrepared n p.workspace j.1 j.2.1 j.2.2)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j => if j.2.1 then
      (InputOperation.subtract (j.1, false, j.2.2) (j.1, true, j.2.2) :
        InputOperation (Bool × SignedIndex n) (LoopPool p))
      else .add (j.1, false, j.2.2) (j.1, true, j.2.2))

/-- Algorithm `alg:loop`, the third line, placed in the shared XOR frame. -/
noncomputable def loopXorCall (n : ℕ) (p : Program R (Bool × Index n) (Index n)) :
    Schedule (Bool × SignedIndex n) (LoopRegisters n p.workspace) (LoopPool p) :=
  (xorSchedule n).map (Instruction.place
    (fun j : Bool × Index n => .inr (loopPrepared n p.workspace j.1 false j.2))
    (loopXorRegister n p.workspace) (fun _ : Fin 1 => Sum.inl true))

/-- Algorithm `alg:loop`, the fourth line: initialize and execute the
actual supplied Cayley–Dickson program on the two difference arrays. -/
noncomputable def loopCDCall (n : ℕ) (p : Program R (Bool × Index n) (Index n)) :
    Schedule (Bool × SignedIndex n) (LoopRegisters n p.workspace) (LoopPool p) :=
  p.callSchedule.map (Instruction.place
    (fun j : Bool × Index n => .inr (loopPrepared n p.workspace j.1 true j.2))
    (loopCDRegister n p.workspace) Sum.inr)

/-- The two recombination input ports read `f` and `g`, respectively. -/
def loopRecombineInputs (n w : ℕ) (j : Bool × Index n) :
    (Bool × SignedIndex n) ⊕ LoopRegisters n w :=
  if j.1 then .inr (loopCDRegister n w (.inl j.2))
  else .inr (loopXorRegister n w (xorSaved n false j.2))

/-- Form the two unscaled recombination arrays `f+g` and `f-g`. -/
noncomputable def loopCombine (n : ℕ) (p : Program R (Bool × Index n) (Index n)) :
    Schedule (Bool × SignedIndex n) (LoopRegisters n p.workspace) (LoopPool p) :=
  placedArray (loopRecombineInputs n p.workspace) (loopCombined n p.workspace)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j : SignedIndex n => if j.1 then
      (InputOperation.subtract (false, j.2) (true, j.2) : InputOperation (Bool × Index n) (LoopPool p))
      else .add (false, j.2) (true, j.2))

/-- Divide each recombined coefficient by two, using the fixed `half` entry. -/
noncomputable def loopScale (n : ℕ) (p : Program R (Bool × Index n) (Index n)) :
    Schedule (Bool × SignedIndex n) (LoopRegisters n p.workspace) (LoopPool p) :=
  placedArray (fun i => .inr (loopCombined n p.workspace i)) (loopOutput n p.workspace)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun i => (InputOperation.scale (.inl false) i : InputOperation (SignedIndex n) (LoopPool p)))

/-- The complete concrete instruction schedule of Algorithm `alg:loop`. -/
noncomputable def loopSchedule (n : ℕ) (p : Program R (Bool × Index n) (Index n)) :
    Schedule (Bool × SignedIndex n) (LoopRegisters n p.workspace) (LoopPool p) :=
  loopPrepare n p ++ loopXorCall n p ++ loopCDCall n p ++ loopCombine n p ++ loopScale n p

/-- Compile all arrays, the two child frames, and the complete fixed
pool into one arithmetic program with counted physical storage. -/
noncomputable def loopProgram (half : R) (n : ℕ) (p : Program R (Bool × Index n) (Index n)) :
    Program R (Bool × SignedIndex n) (SignedIndex n) :=
  assembleProgram (Fintype.equivFin (LoopRegisters n p.workspace)) (Fintype.equivFin (LoopPool p))
    (loopConstants half n p) (loopSchedule n p) (fun i => .inr (loopOutput n p.workspace i))

namespace Statements

/-- All explicit arrays and frames occupy at most `15N+w` registers. -/
abbrev LoopRegisterBound : Prop := ∀ n w : ℕ,
  Fintype.card (LoopRegisters n w) ≤ 15 * 2 ^ n + w

/-- Three shared fixed constants are added to the child program's pool. -/
abbrev LoopPoolCardinality : Prop := ∀ (n : ℕ) (p : Program R (Bool × Index n) (Index n)),
  Fintype.card (LoopPool p) = 3 + p.constantCount

/-- Correct sums and differences from arbitrary prior array contents. -/
abbrev LoopPreparationCorrect : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n))
  (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R)
  (side difference : Bool) (i : Index n),
  Schedule.execute (loopConstants half n p) (loopPrepare n p) state
      (.inr (loopPrepared n p.workspace side difference i)) =
    if difference then state (.inl (side, false, i)) - state (.inl (side, true, i))
    else state (.inl (side, false, i)) + state (.inl (side, true, i))

/-- Correctness of the complete XOR call on the prepared sum arrays. -/
abbrev LoopXorCallCorrect : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n))
  (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R) (i : Index n),
  Schedule.execute (loopConstants half n p) (loopXorCall n p) state
      (.inr (loopXorRegister n p.workspace (xorSaved n false i))) =
    hadamardProduct half n (fun j => state (.inr (loopPrepared n p.workspace false false j)))
      (fun j => state (.inr (loopPrepared n p.workspace true false j))) i

/-- The XOR call preserves the difference arrays needed by the next call. -/
abbrev LoopXorPreservesPrepared : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n))
  (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R)
  (side difference : Bool) (i : Index n),
  Schedule.execute (loopConstants half n p) (loopXorCall n p) state
      (.inr (loopPrepared n p.workspace side difference i)) =
    state (.inr (loopPrepared n p.workspace side difference i))

/-- The Cayley–Dickson call has exactly the supplied program's run
semantics on the prepared difference arrays, with initialization included. -/
abbrev LoopCDCallCorrect : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n))
  (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R) (i : Index n),
  Schedule.execute (loopConstants half n p) (loopCDCall n p) state
      (.inr (loopCDRegister n p.workspace (.inl i))) =
    p.run (fun j => state (.inr (loopPrepared n p.workspace j.1 true j.2))) i

/-- Calling Cayley–Dickson multiplication preserves the completed XOR result. -/
abbrev LoopCDPreservesXor : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n))
  (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R) (r : XorRegisters n),
  Schedule.execute (loopConstants half n p) (loopCDCall n p) state
    (.inr (loopXorRegister n p.workspace r)) = state (.inr (loopXorRegister n p.workspace r))

/-- The two recombination arrays contain the prescribed `f+g` and `f-g`. -/
abbrev LoopCombineCorrect : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n))
  (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R) (side : Bool) (i : Index n),
  Schedule.execute (loopConstants half n p) (loopCombine n p) state
      (.inr (loopCombined n p.workspace (side, i))) =
    if side then state (loopRecombineInputs n p.workspace (false, i)) -
      state (loopRecombineInputs n p.workspace (true, i))
    else state (loopRecombineInputs n p.workspace (false, i)) +
      state (loopRecombineInputs n p.workspace (true, i))

/-- The last array phase scales each combined coordinate by `half`. -/
abbrev LoopScaleCorrect : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n))
  (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R) (i : SignedIndex n),
  Schedule.execute (loopConstants half n p) (loopScale n p) state (.inr (loopOutput n p.workspace i)) =
    half * state (.inr (loopCombined n p.workspace i))

/-- Exact nonrecursive overhead: `4N` input operations, and `2N`
each for final recombination and halving. The calls retain their counts. -/
abbrev LoopPhaseCounts : Prop := ∀ (n : ℕ) (p : Program R (Bool × Index n) (Index n)),
  Schedule.cost (loopPrepare n p) = 4 * 2 ^ n ∧
  Schedule.cost (loopXorCall n p) = 3 * n * 2 ^ n + 2 * 2 ^ n ∧
  Schedule.cost (loopCDCall n p) = p.cost ∧
  Schedule.cost (loopCombine n p) = 2 * 2 ^ n ∧
  Schedule.cost (loopScale n p) = 2 * 2 ^ n

/-- Proposition `prop:loop-correctness`, exact total operation overhead. -/
abbrev LoopScheduleCounts : Prop := ∀ (n : ℕ) (p : Program R (Bool × Index n) (Index n)),
  Schedule.cost (loopSchedule n p) = p.cost + 3 * n * 2 ^ n + 10 * 2 ^ n

/-- The actual schedule evaluates the split/transform/call/recombine
procedure for any supplied scalar program, independently of its target.
This common execution theorem also serves Algorithm `alg:central`. -/
abbrev LoopScheduleEvaluation : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n))
  (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R) (i : SignedIndex n),
  Schedule.execute (loopConstants half n p) (loopSchedule n p) state (.inr (loopOutput n p.workspace i)) =
    loopAlgorithm half n (fun x y => p.run (fun j => if j.1 then y j.2 else x j.2))
      (fun j => state (.inl (false,j))) (fun j => state (.inl (true,j))) i

/-- Full compiled evaluation and exact overhead of the common algorithm.
The target product is supplied by the caller's independently proved program. -/
abbrev LoopProgramEvaluation : Prop := ∀ (half : R) (n : ℕ)
  (p : Program R (Bool × Index n) (Index n)),
  (loopProgram half n p).Computes (fun input =>
    loopAlgorithm half n (fun x y => p.run (fun j => if j.1 then y j.2 else x j.2))
      (fun j => input (false,j)) (fun j => input (true,j))) ∧
  (loopProgram half n p).cost = p.cost + 3 * n * 2 ^ n + 10 * 2 ^ n ∧
  (loopProgram half n p).auxiliaryStorage ≤ p.auxiliaryStorage + 18 * 2 ^ n

/-- The expanded schedule computes the source's loop-algebra product
when the actual called program computes standard Cayley–Dickson multiplication. -/
abbrev LoopScheduleCorrect (half : R) : Prop := half * 2 = 1 → ∀ (n : ℕ)
  (p : Program R (Bool × Index n) (Index n)),
  p.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
    (fun i => input (false, i)) (fun i => input (true, i))) →
  ∀ (state : ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R) (i : SignedIndex n),
  Schedule.execute (loopConstants half n p) (loopSchedule n p) state (.inr (loopOutput n p.workspace i)) =
    loopProduct n (fun j => state (.inl (false, j))) (fun j => state (.inl (true, j))) i

/-- The concrete composed program is correct, with exact arithmetic
overhead and at most `18N` additional auxiliary coefficients. -/
abbrev LoopProgramCorrect (half : R) : Prop := half * 2 = 1 → ∀ (n : ℕ)
  (p : Program R (Bool × Index n) (Index n)),
  p.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
    (fun i => input (false, i)) (fun i => input (true, i))) →
  (loopProgram half n p).Computes (fun input => loopProduct n
    (fun i => input (false, i)) (fun i => input (true, i))) ∧
  (loopProgram half n p).cost = p.cost + 3 * n * 2 ^ n + 10 * 2 ^ n ∧
  (loopProgram half n p).auxiliaryStorage ≤ p.auxiliaryStorage + 18 * 2 ^ n

/-- The main resource reduction in the source: any uniform counted
standard Cayley–Dickson family yields the claimed loop-algebra family. -/
abbrev LoopResourcesFromStandardCD : Prop := StandardCDResources (R := R) →
  QuasilinearLoopMultiplication (R := R)

/-- Theorem A follows from the first paper's general resource theorem,
using the fixed finite quadratic coefficient algebra verified above. -/
abbrev LoopResourcesFromGeneral : Prop :=
  CayleyDickson.Statements.QuasilinearMultiplication (R := R) (LoopCoefficientAlgebra R) →
    QuasilinearLoopMultiplication (R := R)

end Statements
end MachineProofs.LoopAlgebras
