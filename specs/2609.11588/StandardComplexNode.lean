module

public import specs.«2609.11588».StandardComplexLinear
public import specs.Arithmetic.FineJoins

/-!
# One complete standard complex recursive node

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.2,
the complex-node table and its three recurrences. The actual
parent executes the sharp complex nonrecursive evaluator and
the two transformed child calls, then executes the literal
reconstruction. Both recursive calls reuse a complete child frame.

All arithmetic counts below concern the actual emitted programs.
The node's execution assertions hold for an arbitrary actual child;
the tower application supplies its alternating-product semantics.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe v
variable {κ : Type v}

/-- The actual real-port interface of a lower complex kernel. -/
abbrev StandardComplexChild (κ : Type v) := Program ℝ (Bool × (κ × Bool)) (κ × Bool)

/-- Source fixed linear operands of one selected sign, on each
of the two original operand sides independently. -/
def standardComplexChildInput (input : StandardBComplexInput κ → ℝ) (sign : Fin 2) : Bool × (κ × Bool) → ℝ :=
  fun j => standardComplexOperandMap (fun i => input (j.1, i)) (sign, j.2)

/-- Execute the preparation and the two real-port complex child
calls, with the actual batch compiler's reused initialized frame. -/
noncomputable def standardComplexRecursiveCalls [Fintype κ] (child : StandardComplexChild κ) :
    Program ℝ (StandardBComplexInput κ) (Fin 2 × (κ × Bool)) :=
  composeProgram standardComplexOperandProgram (batchProgram child 2)

/-- Retain the nonrecursive output while executing both child
calls on fixed linear transformations of the same original input. -/
noncomputable def standardComplexNodeStages [Fintype κ] [DecidableEq κ] (pivot : κ)
    (child : StandardComplexChild κ) :
    Program ℝ (StandardBComplexInput κ) (StandardComplexRecombinationInput κ) :=
  joinProgram (standardComplexBProgram pivot) (standardComplexRecursiveCalls child)

/-- All complete programs of one standard complex node,
including final reconstruction, child resets and saved results. -/
noncomputable def standardComplexNodeProgram [Fintype κ] [DecidableEq κ] (pivot : κ)
    (child : StandardComplexChild κ) : Program ℝ (StandardBComplexInput κ) (StandardBComplexOutput κ) :=
  composeProgram (standardComplexNodeStages pivot child) standardComplexRecombinationProgram

/-- Prescribed nonrecursive results and the two actual child
runs in the final reconstruction's exact real input-port order. -/
noncomputable def standardComplexNodeRaw [Fintype κ] [DecidableEq κ] (child : StandardComplexChild κ)
    (input : StandardBComplexInput κ → ℝ) : StandardComplexRecombinationInput κ → ℝ :=
  Sum.elim (complexFusionReconstructionValue (standardBThreeRealValue input))
    (fun o => child.run (standardComplexChildInput input o.1) o.2)

/-- The source complex `(F,λ,G),Z₊,Z₋` values, using the actual
two child runs and the literal standard complex split polynomial. -/
noncomputable def standardComplexNodeDecoded [Fintype κ] [DecidableEq κ] (child : StandardComplexChild κ)
    (input : StandardBComplexInput κ → ℝ) : SharpBIndex κ ⊕ (Bool × κ) → ℂ :=
  Sum.elim (sharpBValue (-1 : ℂ) (fun _ => 1)
    (standardBComplexOperand input false) (standardBComplexOperand input true))
    (fun o => ⟨child.run (standardComplexChildInput input (finTwoEquiv.symm o.1)) (o.2, false),
      child.run (standardComplexChildInput input (finTwoEquiv.symm o.1)) (o.2, true)⟩)

namespace Statements

/-- The complete two-call composition evaluates its actual child
on both prescribed fixed linear operand transformations. -/
abbrev StandardComplexRecursiveCallsCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ child : StandardComplexChild κ, (standardComplexRecursiveCalls child).Computes
    (fun input o => child.run (standardComplexChildInput input o.1) o.2)

/-- Both actual child executions are charged, and all `8m`
transformed-input additions and retained storage are counted. -/
abbrev StandardComplexRecursiveCallsCounts [Fintype κ] : Prop := ∀ child : StandardComplexChild κ,
  (standardComplexRecursiveCalls child).variableProducts = 2 * child.variableProducts ∧
  (standardComplexRecursiveCalls child).additions = 2 * child.additions + 8 * Fintype.card κ ∧
  (standardComplexRecursiveCalls child).fineFixedScalarProducts = 2 * child.fineFixedScalarProducts ∧
  (standardComplexRecursiveCalls child).fineCost = 2 * child.fineCost + 8 * Fintype.card κ ∧
  (standardComplexRecursiveCalls child).auxiliaryStorage = child.auxiliaryStorage + 18 * Fintype.card κ + 3

/-- Fixed linear preparation and the actual reused two-call batch
preserve the child's separate linear-factor certificate. -/
abbrev StandardComplexRecursiveCallsSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ child : StandardComplexChild κ, child.SeparatedProducts → (standardComplexRecursiveCalls child).SeparatedProducts

/-- Complete actual node execution, with no mathematical
correctness hypothesis imposed on the actual child. -/
abbrev StandardComplexNodeCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (child : StandardComplexChild κ), (standardComplexNodeProgram pivot child).Computes
    (fun input => standardComplexRecombinationValue (standardComplexNodeRaw child input))

/-- Decoding the actual parent gives precisely the source
complex recombination of its split polynomial and two child runs. -/
abbrev StandardComplexNodeComplex [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (child : StandardComplexChild κ) (input : StandardBComplexInput κ → ℝ) i,
    (⟨(standardComplexNodeProgram pivot child).run input (i, false),
      (standardComplexNodeProgram pivot child).run input (i, true)⟩ : ℂ) =
      sharpRecombinationValue (1 / 2) (-(Complex.I / 2)) (standardComplexNodeDecoded child input) i

/-- Proposition 4.2's exact actual complex-node recurrences,
with total cost and full child-plus-linear auxiliary storage. -/
abbrev StandardComplexNodeCounts [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (child : StandardComplexChild κ),
    (standardComplexNodeProgram pivot child).variableProducts = 2 * child.variableProducts + 18 * Fintype.card κ ∧
    (standardComplexNodeProgram pivot child).additions = 2 * child.additions + 38 * Fintype.card κ + 2 ∧
    (standardComplexNodeProgram pivot child).fineFixedScalarProducts =
      2 * child.fineFixedScalarProducts + 4 * Fintype.card κ ∧
    (standardComplexNodeProgram pivot child).fineCost = 2 * child.fineCost + 60 * Fintype.card κ + 2 ∧
    (standardComplexNodeProgram pivot child).auxiliaryStorage = child.auxiliaryStorage + 104 * Fintype.card κ + 50

/-- The complete parent retains separate linear factors in
the original operands at every actual real multiplication. -/
abbrev StandardComplexNodeSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (child : StandardComplexChild κ), child.SeparatedProducts →
    (standardComplexNodeProgram pivot child).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
