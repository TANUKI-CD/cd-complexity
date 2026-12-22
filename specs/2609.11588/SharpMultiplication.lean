module

public import specs.«2609.11588».SharpScalarImaginary

/-!
# Actual composition of an alternating root and reconstruction

Source: `sources/2609.11588/main.tex`, `Mul_n` in Algorithm
`alg:multiplication`, equation `eq:scalar--imaginary`, the
reconstruction counts in Theorem `thm:arithmetic`, and the
separation proof of Corollary `thm:rank`.

The supplied child is an actual program on the nonunit imaginary
coordinates. Its complete initialized execution is included before
reconstruction reads its output. The reconstruction's original
operand ports still read the external inputs, so its variable
products remain separated even though the saved child result
depends on both operands.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

/-- One complete alternating-child frame and the complete
scalar-imaginary reconstruction frame, including final results. -/
abbrev SharpMultiplicationRegisters (child : Program R (Bool × κ) κ)
    (residual : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :=
  (κ ⊕ Fin child.workspace) ⊕ SharpScalarImaginaryRegisters residual

/-- The two fixed pools, each with its initialization zero. -/
abbrev SharpMultiplicationPool (child : Program R (Bool × κ) κ)
    (residual : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :=
  Option (Fin child.constantCount) ⊕ Option (Fin residual.constantCount)

/-- Read the original operands' nonunit coordinates directly. -/
def sharpMultiplicationChildInputs (child : Program R (Bool × κ) κ)
    (residual : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) (j : Bool × κ) :
    (Bool × SharpResidualIndex κ) ⊕ SharpMultiplicationRegisters child residual := .inl (j.1, .inr j.2)

/-- The original operand ports remain external; the alternating
ports read the completed actual child result. -/
def sharpMultiplicationReconstructionInputs (child : Program R (Bool × κ) κ)
    (residual : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :
    SharpScalarImaginaryInput κ → (Bool × SharpResidualIndex κ) ⊕ SharpMultiplicationRegisters child residual :=
  Sum.elim Sum.inl (fun i => .inr (.inl (.inl i)))

/-- Complete root execution in its disjoint reusable frame. -/
noncomputable def sharpMultiplicationChildCall [Fintype κ] (child : Program R (Bool × κ) κ)
    (residual : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :
    Schedule (Bool × SharpResidualIndex κ) (SharpMultiplicationRegisters child residual) (SharpMultiplicationPool child residual) :=
  child.placedCall (sharpMultiplicationChildInputs child residual) Sum.inl Sum.inl

/-- Actual reconstruction schedule placed after the root call.
Its scalar/mixed child still performs its own initialization. -/
noncomputable def sharpMultiplicationReconstruction [Fintype κ] (child : Program R (Bool × κ) κ)
    (residual : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :
    Schedule (Bool × SharpResidualIndex κ) (SharpMultiplicationRegisters child residual) (SharpMultiplicationPool child residual) :=
  (sharpScalarImaginarySchedule residual).map
    (Instruction.place (sharpMultiplicationReconstructionInputs child residual) Sum.inr Sum.inr)

/-- Source evaluation order: alternating root, then reconstruction. -/
noncomputable def sharpMultiplicationSchedule [Fintype κ] (child : Program R (Bool × κ) κ)
    (residual : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)) :
    Schedule (Bool × SharpResidualIndex κ) (SharpMultiplicationRegisters child residual) (SharpMultiplicationPool child residual) :=
  sharpMultiplicationChildCall child residual ++ sharpMultiplicationReconstruction child residual

/-- The actual output value, explicitly using the actual root run. -/
noncomputable def sharpMultiplicationValue [Fintype κ] [DecidableEq κ] (weights : κ → R)
    (child : Program R (Bool × κ) κ) (input : Bool × SharpResidualIndex κ → R) : SharpResidualIndex κ → R :=
  sharpScalarImaginaryValue weights (fun i => input (false, i)) (fun i => input (true, i))
    (child.run (fun j => input (j.1, .inr j.2)))

/-- Compile the full actual evaluation with both fixed pools
and all saved child and reconstruction arrays counted. -/
noncomputable def sharpMultiplicationProgram [Fintype κ] [DecidableEq κ] (pivot : κ) (weights : κ → R)
    (child : Program R (Bool × κ) κ) : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ) :=
  let residual := sharpResidualProgram pivot weights
  assembleProgram (Fintype.equivFin (SharpMultiplicationRegisters child residual))
    (Fintype.equivFin (SharpMultiplicationPool child residual)) (Sum.elim child.callConstants residual.callConstants)
    (sharpMultiplicationSchedule child residual) (fun o => .inr (.inr (sharpScalarImaginaryFinalFrame residual o)))

namespace Statements

/-- Each stage writes injectively into a frame disjoint from
all its read locations, including the saved alternating result. -/
abbrev SharpMultiplicationPlacements : Prop := ∀ (child : Program R (Bool × κ) κ)
  (residual : Program R (Bool × SharpResidualIndex κ) (SharpResidualIndex κ)),
  SafePlacement (sharpMultiplicationChildInputs child residual)
    (Sum.inl : (κ ⊕ Fin child.workspace) → SharpMultiplicationRegisters child residual) ∧
  SafePlacement (sharpMultiplicationReconstructionInputs child residual)
    (Sum.inr : SharpScalarImaginaryRegisters residual → SharpMultiplicationRegisters child residual)

/-- Reconstruction contributes exactly the source's
`(3m+1,3m,m)` separate instruction counts outside the root. -/
abbrev SharpMultiplicationReconstructionCounts [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (weights : κ → R) (child : Program R (Bool × κ) κ),
  (sharpMultiplicationReconstruction child (sharpResidualProgram pivot weights)).variableProducts = 3 * Fintype.card κ + 1 ∧
  (sharpMultiplicationReconstruction child (sharpResidualProgram pivot weights)).additions = 3 * Fintype.card κ ∧
  (sharpMultiplicationReconstruction child (sharpResidualProgram pivot weights)).fixedScalarProducts = Fintype.card κ

/-- Complete schedule correctness from arbitrary old writable
values; the alternating vector is the actual preceding child result. -/
abbrev SharpMultiplicationScheduleCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (weights : κ → R) (child : Program R (Bool × κ) κ)
    (state : (Bool × SharpResidualIndex κ) ⊕ SharpMultiplicationRegisters child (sharpResidualProgram pivot weights) → R)
    (o : SharpResidualIndex κ),
  Schedule.execute (Sum.elim child.callConstants (sharpResidualProgram pivot weights).callConstants)
    (sharpMultiplicationSchedule child (sharpResidualProgram pivot weights)) state
    (.inr (.inr (sharpScalarImaginaryFinalFrame (sharpResidualProgram pivot weights) o))) =
    sharpMultiplicationValue weights child (fun j => state (.inl j)) o

/-- The compiled actual program executes the root and reconstruction. -/
abbrev SharpMultiplicationProgramCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (weights : κ → R) (child : Program R (Bool × κ) κ),
  (sharpMultiplicationProgram pivot weights child).Computes (sharpMultiplicationValue weights child)

/-- Exact separate counts and complete storage. No computation
of the supplied root's output is omitted from these counters. -/
abbrev SharpMultiplicationProgramCounts [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (weights : κ → R) (child : Program R (Bool × κ) κ),
  (sharpMultiplicationProgram pivot weights child).variableProducts = child.variableProducts + (3 * Fintype.card κ + 1) ∧
  (sharpMultiplicationProgram pivot weights child).additions = child.additions + 3 * Fintype.card κ ∧
  (sharpMultiplicationProgram pivot weights child).fixedScalarProducts = child.fixedScalarProducts + Fintype.card κ ∧
  (sharpMultiplicationProgram pivot weights child).auxiliaryStorage = child.auxiliaryStorage + 9 * Fintype.card κ + 10

/-- All actual products remain separated in the two original
full scalar-imaginary operands when the root's products are separated. -/
abbrev SharpMultiplicationProgramSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (weights : κ → R) (child : Program R (Bool × κ) κ), child.SeparatedProducts →
    (sharpMultiplicationProgram pivot weights child).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
