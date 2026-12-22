module

public import specs.Arithmetic.LinearGraphVertexCounts
public import specs.Arithmetic.LinearFormCombinations

/-!
# Executing an acyclic weighted graph as a linear program

Source: `sources/literature/KKB1986/paper.pdf`, Definitions
2, 4 and 6, printed pp. 4–6. Predecessors are evaluated
before their destination. The weighted sum at each noninput
vertex uses indegree minus one additions. This file specifies
actual `LinearFormProgram` traces with exactly the source
graph count, including free fixed scaling and unrestricted reuse.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v w z
variable {V : Type v} [Fintype V]

/-- Independent original input coordinates, together with
a shared zero, under the linear-program convention used in
FastCD2026 Proposition 4.1. For `ι = Bool × κ` this is the
already specified `coordinateInputForms` list. -/
noncomputable def linearInputForms {ι : Type w} [Fintype ι] : List ((ι → ℝ) →ₗ[ℝ] ℝ) :=
  0 :: Finset.univ.toList.map (fun i : ι => LinearMap.proj i)

/-- The actual linear form at a vertex, expressed in the
independent source coordinates. By the evaluation theorem,
these are precisely Definition 2's recursively computed forms. -/
noncomputable def linearGraphVertexForm {ι : Type w} [Fintype ι]
    (weight : V → V → ℝ) (input : ι → V) (vertex : V) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : ι, linearGraphPathCoefficient weight (input i) vertex • LinearMap.proj i

namespace Statements

/-- Zero coefficients may be omitted from a predecessor
sum, leaving exactly the incoming edges counted in the graph. -/
abbrev LinearGraphPredecessorSum {W : Type z} [AddCommGroup W] [Module ℝ W] : Prop :=
  ∀ (weight : V → V → ℝ) (form : V → W) (vertex : V),
    (∑ predecessor ∈ linearGraphPredecessors weight vertex,
      weight predecessor vertex • form predecessor) =
    ∑ predecessor : V, weight predecessor vertex • form predecessor

/-- Any solution of the graph's linear-form equations can
be evaluated by an actual trace. Source forms must already be
available; every vertex and all old forms remain available.
The trace uses exactly `a(A)=|E|-|V|+|Vᴵ|` additions. -/
abbrev LinearGraphFormProgram {W : Type z} [AddCommGroup W] [Module ℝ W] : Prop :=
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight → ∀ form : V → W,
    (∀ vertex, vertex ∉ linearGraphInputs weight →
      form vertex = ∑ predecessor : V, weight predecessor vertex • form predecessor) →
    ∀ initial : List W, (∀ source ∈ linearGraphInputs weight, form source ∈ initial) →
    ∃ (final : List W) (count : ℕ), LinearFormProgram initial final count ∧
      (count : ℤ) = linearGraphAdditions weight ∧ initial ⊆ final ∧ ∀ vertex, form vertex ∈ final

/-- For distinct actual source vertices, the path form at
each source is exactly its original independent coordinate. -/
abbrev LinearGraphVertexFormInput {ι : Type w} [Fintype ι] : Prop :=
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight → ∀ input : ι → V,
    Function.Injective input → (∀ i, input i ∈ linearGraphInputs weight) → ∀ i,
      linearGraphVertexForm weight input (input i) = LinearMap.proj i

/-- The path forms satisfy the literal weighted predecessor
recursion as an identity of linear maps, with no oracle for
the graph's arithmetic or values. -/
abbrev LinearGraphVertexFormRecursion {ι : Type w} [Fintype ι] : Prop :=
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight → ∀ input : ι → V,
    (∀ i, input i ∈ linearGraphInputs weight) → ∀ vertex,
    vertex ∉ linearGraphInputs weight → linearGraphVertexForm weight input vertex =
      ∑ predecessor : V, weight predecessor vertex • linearGraphVertexForm weight input predecessor

/-- Enumerating the graph's actual inputs gives a concrete
trace on independent coordinate forms with precisely the graph
addition count and with every computed vertex form available. -/
abbrev LinearGraphVertexFormProgram {ι : Type w} [Fintype ι] : Prop :=
  ∀ weight : V → V → ℝ, acyclicLinearWeights weight →
  ∀ input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight},
    ∃ (final : List ((ι → ℝ) →ₗ[ℝ] ℝ)) (count : ℕ),
      LinearFormProgram linearInputForms final count ∧ (count : ℤ) = linearGraphAdditions weight ∧
      linearInputForms ⊆ final ∧ ∀ vertex,
        linearGraphVertexForm weight (fun i => (input i).val) vertex ∈ final

end Statements
end MachineProofs.Arithmetic
