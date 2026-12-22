module

public import specs.Arithmetic.LinearGraphFormPrograms
public import specs.Arithmetic.FusionOutputMatrix

/-!
# The fusion output lower bound for weighted graph algorithms

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1, pp. 9–10; `sources/literature/KKB1986/paper.pdf`,
Theorem 1 and Note 2, printed pp. 5–6. Reversing a graph
computing the independent-product fusion matrix gives a
trace computing its transpose. The `2q` new-form lower
bound and the exact reversal count imply at least `3|τ|`
output additions in the original graph.

This statement quantifies over the cited paper's weighted
graph algorithms. Converting an arbitrary semantic linear
trace into such a graph is a separate remaining obligation
for the unrestricted straight-line-program conclusion.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe v w z

/-- Any acyclic graph whose actual inputs and outputs
are precisely the fusion matrix columns and rows needs at
least one addition per elementary-product column. -/
abbrev FusionGraphOutputAdditionLowerBound {V : Type v} [Fintype V]
    {ο : Type w} [Fintype ο] [DecidableEq ο] {τ : Type z} [Fintype τ] : Prop :=
  ∀ (row : τ → ο) (ε : τ → ℝ), Function.Surjective row → (∀ t, ε t ≠ 0) →
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight →
  ∀ (input : (Fin 3 × τ) ≃ {vertex // vertex ∈ linearGraphInputs weight})
    (output : (Bool × ο) ≃ {vertex // vertex ∈ linearGraphOutputs weight}),
    linearGraphPathMatrix weight (fun i => (input i).val) (fun o => (output o).val) =
      fusionOutputMatrix row ε →
    ((3 * Fintype.card τ : ℕ) : ℤ) ≤ linearGraphAdditions weight

end MachineProofs.Arithmetic.Statements
