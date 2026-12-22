module

public import specs.LoopAlgebras.HadamardSchedule

/-!
# A counted program for multiplication in the XOR group algebra

Source: `sources/quasilinear-loop-algebras/main.tex`, Algorithm
`alg:loop`, the line computing `f`, and Proposition `prop:loop-correctness`.
The schedule executes two forward transforms, `N` coordinate products,
one more transform, and `N` fixed scalings by `N⁻¹ = half^n`.

Two saved transform arrays, a product array, and one reused transform
frame are all included in the workspace. The single fixed coefficient
is also counted. No part of the recursive transform is treated as a
unit-cost oracle.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

open Arithmetic
universe u

/-- Saved transforms (two `N`-arrays), a product array, and one reused
Hadamard frame, implementing the third line of Algorithm `alg:loop`. -/
abbrev XorRegisters (n : ℕ) := (Bool × Index n) ⊕ (Index n ⊕ HadRegisters n)

/-- Location of one saved forward transform (`false` for the first input). -/
def xorSaved (n : ℕ) (side : Bool) (i : Index n) : XorRegisters n := .inl (side, i)

/-- Location of one coordinatewise product of transformed inputs. -/
def xorProducts (n : ℕ) (i : Index n) : XorRegisters n := .inr (.inl i)

/-- Placement of the single shared transform frame. -/
def xorTransformRegister (n : ℕ) (r : HadRegisters n) : XorRegisters n := .inr (.inr r)

/-- One call to the concrete Hadamard schedule, on designated operand
ports. Empty transform constants are embedded in the one-element pool. -/
noncomputable def xorTransform (n : ℕ)
    (inputs : Index n → (Bool × Index n) ⊕ XorRegisters n) :
    Schedule (Bool × Index n) (XorRegisters n) (Fin 1) :=
  (hadSchedule n).map (Instruction.place inputs (xorTransformRegister n) Fin.elim0)

/-- Save the just-completed transform in one of the two saved arrays. -/
noncomputable def xorSave (n : ℕ) (side : Bool) :
    Schedule (Bool × Index n) (XorRegisters n) (Fin 1) :=
  placedArray (fun i => .inr (xorTransformRegister n (hadOutput n i)))
    (xorSaved n side) (id : Fin 1 → Fin 1) Finset.univ.toList
    (fun i => (InputOperation.copy i : InputOperation (Index n) (Fin 1)))

/-- Form the `N` products of the two saved transform arrays. -/
noncomputable def xorMultiply (n : ℕ) :
    Schedule (Bool × Index n) (XorRegisters n) (Fin 1) :=
  placedArray (fun j : Bool × Index n => .inr (xorSaved n j.1 j.2))
    (xorProducts n) (id : Fin 1 → Fin 1) Finset.univ.toList
    (fun i => (InputOperation.multiply (false, i) (true, i) : InputOperation (Bool × Index n) (Fin 1)))

/-- Apply the fixed coefficient `half^n` to the inverse transform;
reuse the first saved array for the final result. -/
noncomputable def xorNormalize (n : ℕ) :
    Schedule (Bool × Index n) (XorRegisters n) (Fin 1) :=
  placedArray (fun i => .inr (xorTransformRegister n (hadOutput n i)))
    (xorSaved n false) (id : Fin 1 → Fin 1) Finset.univ.toList
    (fun i => (InputOperation.scale 0 i : InputOperation (Index n) (Fin 1)))

/-- The full third line of Algorithm `alg:loop`, expanded into ring
instructions using a single shared transform frame. -/
noncomputable def xorSchedule (n : ℕ) :
    Schedule (Bool × Index n) (XorRegisters n) (Fin 1) :=
  xorTransform n (fun i => .inl (false, i)) ++ xorSave n false ++
  xorTransform n (fun i => .inl (true, i)) ++ xorSave n true ++ xorMultiply n ++
  xorTransform n (fun i => .inr (xorProducts n i)) ++ xorNormalize n

/-- A complete counted XOR-convolution program. The sole fixed pool
entry is the prescribed normalization; all frame registers are counted. -/
noncomputable def xorProgram {R : Type u} [CommRing R] (half : R) (n : ℕ) :
    Program R (Bool × Index n) (Index n) :=
  assembleProgram (Fintype.equivFin (XorRegisters n)) (Equiv.refl (Fin 1))
    (fun _ => half ^ n) (xorSchedule n) (fun i => .inr (xorSaved n false i))

namespace Statements

/-- The three explicit arrays and the transform frame occupy at most `6N` cells. -/
abbrev XorRegisterBound : Prop := ∀ n : ℕ,
  Fintype.card (XorRegisters n) ≤ 6 * 2 ^ n

/-- Original input arrays are disjoint from the transform's writable frame. -/
abbrev XorInputPlacement : Prop := ∀ (n : ℕ) (side : Bool),
  SafePlacement (fun i => (.inl (side, i) : (Bool × Index n) ⊕ XorRegisters n))
    (xorTransformRegister n)

/-- The product array is disjoint from the reused transform frame. -/
abbrev XorProductInputPlacement : Prop := ∀ n : ℕ,
  SafePlacement (fun i => (.inr (xorProducts n i) : (Bool × Index n) ⊕ XorRegisters n))
    (xorTransformRegister n)

/-- Copies from the transform frame do not overwrite their sources. -/
abbrev XorSavePlacement : Prop := ∀ (n : ℕ) (side : Bool),
  SafePlacement (fun i => (.inr (xorTransformRegister n (hadOutput n i)) :
    (Bool × Index n) ⊕ XorRegisters n)) (xorSaved n side)

/-- Coordinate multiplication writes a separate product array. -/
abbrev XorMultiplyPlacement : Prop := ∀ n : ℕ,
  SafePlacement (fun j : Bool × Index n => (.inr (xorSaved n j.1 j.2) :
    (Bool × Index n) ⊕ XorRegisters n)) (xorProducts n)

/-- Execution of the concrete transform inside its reused frame. -/
abbrev XorTransformCorrect {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ)
  (inputs : Index n → (Bool × Index n) ⊕ XorRegisters n),
  SafePlacement inputs (xorTransformRegister n) →
  ∀ (constants : Fin 1 → R) (state : ((Bool × Index n) ⊕ XorRegisters n) → R) (i : Index n),
    Schedule.execute constants (xorTransform n inputs) state
      (.inr (xorTransformRegister n (hadOutput n i))) =
        hadamard n (fun j => state (inputs j)) i

/-- Every transform call preserves both saved arrays. -/
abbrev XorTransformPreservesSaved {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ)
  (inputs : Index n → (Bool × Index n) ⊕ XorRegisters n)
  (constants : Fin 1 → R) (state : ((Bool × Index n) ⊕ XorRegisters n) → R)
  (side : Bool) (i : Index n),
  Schedule.execute constants (xorTransform n inputs) state (.inr (xorSaved n side i)) =
    state (.inr (xorSaved n side i))

/-- Saving one forward transform copies the completed output values. -/
abbrev XorSaveCorrect {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ) (side : Bool)
  (constants : Fin 1 → R) (state : ((Bool × Index n) ⊕ XorRegisters n) → R) (i : Index n),
  Schedule.execute constants (xorSave n side) state (.inr (xorSaved n side i)) =
    state (.inr (xorTransformRegister n (hadOutput n i)))

/-- Saving the second transform preserves the first saved transform. -/
abbrev XorSavePreservesOther {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ) (side : Bool)
  (constants : Fin 1 → R) (state : ((Bool × Index n) ⊕ XorRegisters n) → R) (i : Index n),
  Schedule.execute constants (xorSave n side) state (.inr (xorSaved n (!side) i)) =
    state (.inr (xorSaved n (!side) i))

/-- The coordinate product phase multiplies exactly the two saved coordinates. -/
abbrev XorMultiplyCorrect {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ)
  (constants : Fin 1 → R) (state : ((Bool × Index n) ⊕ XorRegisters n) → R) (i : Index n),
  Schedule.execute constants (xorMultiply n) state (.inr (xorProducts n i)) =
    state (.inr (xorSaved n false i)) * state (.inr (xorSaved n true i))

/-- The inverse normalization uses precisely the one fixed pool entry. -/
abbrev XorNormalizeCorrect {R : Type u} [CommRing R] : Prop := ∀ (n : ℕ)
  (constants : Fin 1 → R) (state : ((Bool × Index n) ⊕ XorRegisters n) → R) (i : Index n),
  Schedule.execute constants (xorNormalize n) state (.inr (xorSaved n false i)) =
    constants 0 * state (.inr (xorTransformRegister n (hadOutput n i)))

/-- Counts of the three types of nonrecursive array phase. -/
abbrev XorArrayCounts : Prop := ∀ (n : ℕ) (side : Bool),
  Schedule.cost (xorSave n side) = 0 ∧ Schedule.variableProducts (xorSave n side) = 0 ∧
  Schedule.cost (xorMultiply n) = 2 ^ n ∧ Schedule.variableProducts (xorMultiply n) = 2 ^ n ∧
  Schedule.cost (xorNormalize n) = 2 ^ n ∧ Schedule.variableProducts (xorNormalize n) = 0

/-- Exact counts for the actual expanded instruction list: `3nN+2N`
ring operations and `N` variable multiplications, as in the source's cost proof. -/
abbrev XorScheduleCounts : Prop := ∀ n : ℕ,
  Schedule.cost (xorSchedule n) = 3 * n * 2 ^ n + 2 * 2 ^ n ∧
  Schedule.variableProducts (xorSchedule n) = 2 ^ n

/-- The expanded schedule computes the source's `N⁻¹H(Hx⊙Hy)`
expression from arbitrary initial register values. -/
abbrev XorScheduleCorrect {R : Type u} [CommRing R] (half : R) : Prop := ∀ (n : ℕ)
  (state : ((Bool × Index n) ⊕ XorRegisters n) → R) (i : Index n),
  Schedule.execute (fun _ : Fin 1 => half ^ n) (xorSchedule n) state (.inr (xorSaved n false i)) =
    hadamardProduct half n (fun j => state (.inl (false, j))) (fun j => state (.inl (true, j))) i

/-- The concrete group-algebra multiplication subroutine with all
arithmetic and auxiliary coefficients accounted for. -/
abbrev XorProgramCorrect {R : Type u} [CommRing R] (half : R) : Prop := half * 2 = 1 →
  ∀ n : ℕ, (xorProgram half n).Computes (fun input => xorProduct n
      (fun i => input (false, i)) (fun i => input (true, i))) ∧
    (xorProgram half n).cost = 3 * n * 2 ^ n + 2 * 2 ^ n ∧
    (xorProgram half n).variableProducts = 2 ^ n ∧
    (xorProgram half n).auxiliaryStorage ≤ 7 * 2 ^ n

end Statements
end MachineProofs.LoopAlgebras
