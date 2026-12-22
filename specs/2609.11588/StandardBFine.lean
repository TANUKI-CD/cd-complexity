module

public import specs.«2609.11588».SharpNonrecursive
public import specs.Arithmetic.FinePools

/-!
# The standard nonrecursive map in fine real arithmetic

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition 4.1
and the nonrecursive rows of Proposition 4.2. Standard doubling
parameter `-1` and standard pairing weights `1` cost no fixed
products in the fine convention. The existing actual sharp
program already has exactly `6m` products and `4m-1` additions.
This file checks its entire stored pool and proves the precise
fine cost, retaining the initialized contraction child and storage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

/-- The actual source standard-tower `B_R` evaluator: parameter
`-1`, all pairing weights one, with the already specified sharp
product, vector and contraction instruction stages. -/
noncomputable def standardBProgram [Fintype κ] [DecidableEq κ] (pivot : κ) :
    Program R (Bool × SharpBIndex κ) (SharpBIndex κ) :=
  sharpBProgram pivot (-1) (fun _ => 1)

namespace Statements

/-- The actual compiled contraction pool has only its weights
and zero, so free weights make its entire stored pool free. -/
abbrev SharpDotFreePool [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (weights : κ → R), (∀ i, fineScalarCost (weights i) = 0) →
    ∀ c, fineScalarCost ((sharpDotProgram pivot weights).constants c) = 0

/-- Free parameter and weights make every actual stored
coefficient of the complete sharp nonrecursive program free. -/
abbrev SharpBFreePool [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (pivot : κ) (μ : R) (weights : κ → R), fineScalarCost μ = 0 →
    (∀ i, fineScalarCost (weights i) = 0) →
    ∀ c, fineScalarCost ((sharpBProgram pivot μ weights).constants c) = 0

/-- The standard program computes the literal source split
map on `(u,γ,s)` and `(v,δ,t)`. -/
abbrev StandardBProgramCorrect [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (standardBProgram (R := R) pivot).Computes (fun input => sharpBValue (-1) (fun _ => 1)
    (fun i => input (false, i)) (fun i => input (true, i)))

/-- Exact fine counts `(6m,4m-1,0)` and total `10m-1` for
every actual standard `B_R` evaluation. The storage is the full
existing `12m+8`, including contraction data and reused frame. -/
abbrev StandardBProgramCounts [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (standardBProgram (R := R) pivot).variableProducts = 6 * Fintype.card κ ∧
  (standardBProgram (R := R) pivot).additions = 4 * Fintype.card κ - 1 ∧
  (standardBProgram (R := R) pivot).fineFixedScalarProducts = 0 ∧
  (standardBProgram (R := R) pivot).fineCost = 10 * Fintype.card κ - 1 ∧
  (standardBProgram (R := R) pivot).auxiliaryStorage = 12 * Fintype.card κ + 8

/-- Every real product in this actual program still multiplies
a linear form in the first operand by one in the second. -/
abbrev StandardBProgramSeparated [Fintype κ] [DecidableEq κ] : Prop := ∀ pivot : κ,
  (standardBProgram (R := R) pivot).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
