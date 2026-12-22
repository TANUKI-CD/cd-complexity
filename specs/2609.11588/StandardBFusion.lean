module

public import specs.«2609.11588».StandardBFine
public import specs.Arithmetic.ComplexFusion
public import Mathlib.Analysis.Complex.Basic

/-!
# The actual sharp nonrecursive complex evaluator

Source: `sources/literature/FastCD2026/paper.pdf`, equation (2.2)
and the attaining construction in Proposition 4.1. With
`m = |κ|` and `q = 2m+1`, prepare the real parts, imaginary parts
and their sums, execute three complete standard real `B` calls,
and reconstruct the `q` complex results. The actual programs
have `(M,A,E)=(18m,22m+2,0)` in the fine real convention.

This file states the evaluation and its exact cost. The source's
separate lower-bound assertion about all minimal-product separated
evaluations is not part of the evaluation assertion below.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe v
variable {κ : Type v}

/-- Both complex operands represented by their real and imaginary
coordinates, in the source split order `(u,γ,s)`. -/
abbrev StandardBComplexInput (κ : Type v) := Bool × (SharpBIndex κ × Bool)

/-- The `q=2m+1` complex outputs represented by two real parts. -/
abbrev StandardBComplexOutput (κ : Type v) := SharpBIndex κ × Bool

/-- The complex operand specified by the actual real input ports. -/
def standardBComplexOperand (input : StandardBComplexInput κ → ℝ) (side : Bool) : SharpBIndex κ → ℂ :=
  fun i => ⟨input (side, (i, false)), input (side, (i, true))⟩

/-- The three real operand modes used in source complex fusion. -/
def standardBComplexMode (x : SharpBIndex κ → ℂ) (mode : Fin 3) (i : SharpBIndex κ) : ℝ :=
  ![(x i).re, (x i).im, (x i).re + (x i).im] mode

/-- Values of the three literal real calls on the prepared arrays. -/
def standardBThreeRealValue [Fintype κ] (input : StandardBComplexInput κ → ℝ)
    (o : Fin 3 × SharpBIndex κ) : ℝ :=
  sharpBValue (-1) (fun _ => 1)
    (fun i => complexFusionPreparationValue input (false, (o.1, i)))
    (fun i => complexFusionPreparationValue input (true, (o.1, i))) o.2

/-- Actual preparation followed by three initialized real calls,
reusing the real child's complete writable frame and stored pool. -/
noncomputable def standardBPreparedCalls [Fintype κ] [DecidableEq κ] (pivot : κ) :
    Program ℝ (StandardBComplexInput κ) (Fin 3 × SharpBIndex κ) :=
  composeProgram (complexFusionPreparationProgram ℝ (SharpBIndex κ))
    (batchProgram (standardBProgram (R := ℝ) pivot) 3)

/-- Complete actual real program for the nonrecursive complex `B`.
All output subtractions and initialized child calls are executed. -/
noncomputable def standardComplexBProgram [Fintype κ] [DecidableEq κ] (pivot : κ) :
    Program ℝ (StandardBComplexInput κ) (StandardBComplexOutput κ) :=
  composeProgram (standardBPreparedCalls pivot) (complexFusionReconstructionProgram ℝ (SharpBIndex κ))

namespace Statements

/-- The standard split polynomial over the complex numbers obeys
the source three-real-call identity, in every output coordinate. -/
abbrev StandardBComplexFusion [Fintype κ] : Prop := ∀ (x y : SharpBIndex κ → ℂ) i,
  let values := fun o : Fin 3 × SharpBIndex κ => sharpBValue (-1 : ℝ) (fun _ => 1)
    (standardBComplexMode x o.1) (standardBComplexMode y o.1) o.2
  sharpBValue (-1 : ℂ) (fun _ => 1) x y i =
    ⟨complexFusionReconstructionValue values (i, false),
      complexFusionReconstructionValue values (i, true)⟩

/-- Actual execution computes all three real `B` results. -/
abbrev StandardBPreparedCallsCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (standardBPreparedCalls pivot).Computes standardBThreeRealValue

/-- Exact arithmetic and full storage before final reconstruction.
All source input forms on both operand sides are included. -/
abbrev StandardBPreparedCallsCounts [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (standardBPreparedCalls pivot).variableProducts = 18 * Fintype.card κ ∧
  (standardBPreparedCalls pivot).additions = 16 * Fintype.card κ - 1 ∧
  (standardBPreparedCalls pivot).fineFixedScalarProducts = 0 ∧
  (standardBPreparedCalls pivot).fineCost = 34 * Fintype.card κ - 1 ∧
  (standardBPreparedCalls pivot).auxiliaryStorage = 38 * Fintype.card κ + 24

/-- Actual execution agrees with the real-coordinate source
reconstruction formulas for the three complete real calls. -/
abbrev StandardComplexBProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (standardComplexBProgram pivot).Computes (fun input =>
    complexFusionReconstructionValue (standardBThreeRealValue input))

/-- Decoding the actual output gives the complex split map,
not only its three-real-call presentation. -/
abbrev StandardComplexBProgramComplex [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (input : StandardBComplexInput κ → ℝ) i,
    (⟨(standardComplexBProgram pivot).run input (i, false),
      (standardComplexBProgram pivot).run input (i, true)⟩ : ℂ) =
      sharpBValue (-1 : ℂ) (fun _ => 1) (standardBComplexOperand input false)
        (standardBComplexOperand input true) i

/-- Proposition 4.1's attaining evaluation has exactly `18m`
real products, `22m+2` real additions, and no charged fixed
products. Full auxiliary storage includes all compiler frames. -/
abbrev StandardComplexBProgramCounts [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (standardComplexBProgram pivot).variableProducts = 18 * Fintype.card κ ∧
  (standardComplexBProgram pivot).additions = 22 * Fintype.card κ + 2 ∧
  (standardComplexBProgram pivot).fineFixedScalarProducts = 0 ∧
  (standardComplexBProgram pivot).fineCost = 40 * Fintype.card κ + 2 ∧
  (standardComplexBProgram pivot).auxiliaryStorage = 54 * Fintype.card κ + 34

/-- Every real product of the complete actual evaluator is
separated between linear forms in its two complex operands. -/
abbrev StandardComplexBProgramSeparated [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (standardComplexBProgram pivot).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
