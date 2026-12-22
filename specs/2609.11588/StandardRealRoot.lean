module

public import specs.«2609.11588».StandardComplexCounts
public import specs.«2609.11588».SharpOneRoot

/-!
# The actual one-call real root of the standard benchmark

Source: `sources/literature/FastCD2026/paper.pdf`, Corollary 2.1
and the real-root paragraph of Proposition 4.2. The operands
`u+is,v+it` are formed by interleaving their original real
coordinates, using copies only. Exactly one complete complex
child is executed. Its real and imaginary parts are selected
by copies and passed to the already specified final vector
updates `(F+Re Z,λ,G-Im Z)`.

The independent standard real nonrecursive call is charged once.
All initialized frames, output copies, and shared fixed pools are
included, so there is no uncharged coefficient preparation or recovery.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe v
variable {κ : Type v}

/-- Read `u` as real part and `s` as imaginary part on each
original operand side; the scalar `γ` is not a child input. -/
def standardRealRootChildInput (input : Bool × SharpBIndex κ → ℝ) : Bool × (κ × Bool) → ℝ :=
  fun j => input (j.1, if j.2.2 then .inr (.inr j.2.1) else .inl j.2.1)

/-- One operand's fixed linear interleaving map. -/
def standardRealRootPreparationMap : (SharpBIndex κ → ℝ) →ₗ[ℝ] (κ × Bool → ℝ) :=
  LinearMap.pi (fun o : κ × Bool =>
    LinearMap.proj (if o.2 then .inr (.inr o.1) else .inl o.1))

/-- Each prepared coordinate is a literal original-input copy. -/
def standardRealRootPreparationRows (o : Bool × (κ × Bool)) :
    InputOperation (Bool × SharpBIndex κ) (Fin 0) :=
  .copy (o.1, if o.2.2 then .inr (.inr o.2.1) else .inl o.2.1)

/-- Actual zero-arithmetic preparation of the two complex child operands. -/
noncomputable def standardRealRootPreparationProgram [Fintype κ] :
    Program ℝ (Bool × SharpBIndex κ) (Bool × (κ × Bool)) :=
  tabulateProgram 0 Fin.elim0 standardRealRootPreparationRows

/-- Actual initialized output selection for the child's real
and imaginary parts, in the existing one-call final stage's order. -/
noncomputable def standardRealRootSelectedChild [Fintype κ] (child : StandardComplexChild κ) :
    Program ℝ (Bool × (κ × Bool)) (Bool × κ) :=
  selectProgram child id (fun o => (o.2, o.1))

/-- Preparation and exactly one actual selected child execution. -/
noncomputable def standardRealRootRecursiveProgram [Fintype κ] (child : StandardComplexChild κ) :
    Program ℝ (Bool × SharpBIndex κ) (Bool × κ) :=
  composeProgram standardRealRootPreparationProgram (standardRealRootSelectedChild child)

/-- Complete source one-call real root, including its independent
standard real `B` call and final real vector updates. -/
noncomputable def standardRealRootProgram [Fintype κ] [DecidableEq κ] (pivot : κ) (child : StandardComplexChild κ) :
    Program ℝ (Bool × SharpBIndex κ) (SharpBIndex κ) :=
  composeProgram (joinProgram (standardBProgram (R := ℝ) pivot) (standardRealRootRecursiveProgram child))
    (sharpOneRootFinalProgram (R := ℝ) (κ := κ))

/-- The exact source value with the sole actual child run
displayed explicitly, before inserting full tower coordinates. -/
noncomputable def standardRealRootValue [Fintype κ] [DecidableEq κ] (child : StandardComplexChild κ)
    (input : Bool × SharpBIndex κ → ℝ) : SharpBIndex κ → ℝ :=
  sharpOneRootFinalValue (Sum.elim
    (sharpBValue (-1) (fun _ => 1) (fun i => input (false, i)) (fun i => input (true, i)))
    (fun o => child.run (standardRealRootChildInput input) (o.2, o.1)))

namespace Statements

/-- Literal preparation computes its copied coordinate values
and is a fixed linear map on each operand independently. -/
abbrev StandardRealRootPreparationCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  (standardRealRootPreparationProgram (κ := κ)).Computes standardRealRootChildInput ∧
  (standardRealRootPreparationProgram (κ := κ)).Computes (fun input => pairedInput
    (standardRealRootPreparationMap (fun i => input (false, i)))
    (standardRealRootPreparationMap (fun i => input (true, i))))

/-- The prepared complex coordinates are exactly `u+is` or
`v+it`, with both factors coming from the indicated original side. -/
abbrev StandardRealRootInputComplex : Prop :=
  ∀ (input : Bool × SharpBIndex κ → ℝ) (side : Bool) i,
    standardComplexArray (fun j => standardRealRootChildInput input (side, j)) i =
      (input (side, .inl i) : ℂ) + Complex.I * (input (side, .inr (.inr i)) : ℂ)

/-- All interleaving instructions are copies: every arithmetic
counter and all auxiliary storage are exactly zero. -/
abbrev StandardRealRootPreparationCounts [Fintype κ] : Prop :=
  (standardRealRootPreparationProgram (κ := κ)).variableProducts = 0 ∧
  (standardRealRootPreparationProgram (κ := κ)).additions = 0 ∧
  (standardRealRootPreparationProgram (κ := κ)).fineFixedScalarProducts = 0 ∧
  (standardRealRootPreparationProgram (κ := κ)).fineCost = 0 ∧
  (standardRealRootPreparationProgram (κ := κ)).auxiliaryStorage = 0

/-- The complete recursive part is exactly one actual child
run on the prescribed interleaved original operands. -/
abbrev StandardRealRootRecursiveCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ child : StandardComplexChild κ, (standardRealRootRecursiveProgram child).Computes
    (fun input o => child.run (standardRealRootChildInput input) (o.2, o.1))

/-- Preparation and selected-output copies preserve all actual
child arithmetic; their complete frames are included in storage. -/
abbrev StandardRealRootRecursiveCounts [Fintype κ] : Prop := ∀ child : StandardComplexChild κ,
  (standardRealRootRecursiveProgram child).variableProducts = child.variableProducts ∧
  (standardRealRootRecursiveProgram child).additions = child.additions ∧
  (standardRealRootRecursiveProgram child).fineFixedScalarProducts = child.fineFixedScalarProducts ∧
  (standardRealRootRecursiveProgram child).fineCost = child.fineCost ∧
  (standardRealRootRecursiveProgram child).auxiliaryStorage = child.auxiliaryStorage + 8 * Fintype.card κ + 3

/-- The existing actual final stage has no charged fixed
products and exactly `2m` fine real operations. -/
abbrev StandardRealRootFinalFine [Fintype κ] [DecidableEq κ] : Prop :=
  (sharpOneRootFinalProgram (R := ℝ) (κ := κ)).fineFixedScalarProducts = 0 ∧
  (sharpOneRootFinalProgram (R := ℝ) (κ := κ)).fineCost = 2 * Fintype.card κ

/-- Actual one-call real-root execution computes the source
split polynomial and the real/imaginary recovery of its sole child. -/
abbrev StandardRealRootCorrect [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (child : StandardComplexChild κ), (standardRealRootProgram pivot child).Computes (standardRealRootValue child)

/-- Exact source real-root work: `6m` products, `6m-1`
additions, and no charged fixed products beyond its one actual child.
Every preparation, selection, joined and final frame is counted. -/
abbrev StandardRealRootCounts [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (child : StandardComplexChild κ),
    (standardRealRootProgram pivot child).variableProducts = child.variableProducts + 6 * Fintype.card κ ∧
    (standardRealRootProgram pivot child).additions = child.additions + (6 * Fintype.card κ - 1) ∧
    (standardRealRootProgram pivot child).fineFixedScalarProducts = child.fineFixedScalarProducts ∧
    (standardRealRootProgram pivot child).fineCost = child.fineCost + (12 * Fintype.card κ - 1) ∧
    (standardRealRootProgram pivot child).auxiliaryStorage = child.auxiliaryStorage + 30 * Fintype.card κ + 18

/-- The actual one-call root preserves the child's separated
real products in the two original real operand arrays. -/
abbrev StandardRealRootSeparated [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (child : StandardComplexChild κ), child.SeparatedProducts → (standardRealRootProgram pivot child).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
