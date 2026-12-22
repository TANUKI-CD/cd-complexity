module

public import specs.Arithmetic.FusionGraphLowerBound
public import specs.«2609.11588».NonrecursiveOutputMatrix

/-!
# Addition lower bounds with a graph output algorithm

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10. There are `6m` real products in each of three
evaluations, hence `18m` independent product inputs to the
complex reconstruction. The precise row/sign data already
specified for that reconstruction meet the fusion hypotheses.
These statements establish the output and total lower bounds
for the cited transposition paper's graph model. The passage
from arbitrary linear traces to that model remains separate.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic

universe v w
variable {κ : Type v} [Fintype κ] [DecidableEq κ] {V : Type w} [Fintype V]

namespace Statements

/-- The source independent-product output graph needs
at least `18m` additions, where `m = |κ| ≥ 1`. -/
abbrev SharpBGraphOutputAdditionLowerBound : Prop := ∀ _pivot : κ,
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight →
  ∀ (input : (Fin 3 × SharpBTerm κ) ≃ {vertex // vertex ∈ linearGraphInputs weight})
    (output : (Bool × SharpBIndex κ) ≃ {vertex // vertex ∈ linearGraphOutputs weight}),
    linearGraphPathMatrix weight (fun i => (input i).val) (fun o => (output o).val) =
      fusionOutputMatrix sharpBOutputRow sharpBOutputSign →
    ((18 * Fintype.card κ : ℕ) : ℤ) ≤ linearGraphAdditions weight

/-- Combining the two prescribed input traces with any
such output graph gives the source total `22m+2` bound. -/
abbrev SharpBFusedGraphAdditionLowerBound : Prop := ∀ _pivot : κ,
  ∀ (leftValues rightValues : List ((Bool × SharpBIndex κ → ℝ) →ₗ[ℝ] ℝ)) (leftCount rightCount : ℕ),
    LinearFormProgram coordinateInputForms leftValues leftCount →
    LinearFormProgram coordinateInputForms rightValues rightCount →
    (∀ t : SharpBTerm κ, ∃ value ∈ leftValues, formMultiple (coordinatePairForm (false, sharpBLeft t)) value) →
    (∀ t : SharpBTerm κ, ∃ value ∈ rightValues, formMultiple (coordinatePairForm (false, sharpBRight t)) value) →
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight →
  ∀ (input : (Fin 3 × SharpBTerm κ) ≃ {vertex // vertex ∈ linearGraphInputs weight})
    (output : (Bool × SharpBIndex κ) ≃ {vertex // vertex ∈ linearGraphOutputs weight}),
    linearGraphPathMatrix weight (fun i => (input i).val) (fun o => (output o).val) =
      fusionOutputMatrix sharpBOutputRow sharpBOutputSign →
    ((22 * Fintype.card κ + 2 : ℕ) : ℤ) ≤
      (leftCount : ℤ) + (rightCount : ℤ) + linearGraphAdditions weight

end Statements
end MachineProofs.CayleyDickson
