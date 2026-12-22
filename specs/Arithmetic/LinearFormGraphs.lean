module

public import specs.Arithmetic.LinearGraphInstructionWeights
public import specs.Arithmetic.LinearMatrixPrograms

/-!
# Graph representations of available linear forms

Source: `sources/literature/KKB1986/paper.pdf`, Definitions
1–2 and 6, pp. 3–6, and the linear-program model in
`sources/literature/FastCD2026/paper.pdf`, Proposition 4.1,
pp. 9–10. A graph representation has the original independent
coordinates as its actual sources. Its vertex forms obey the
literal predecessor equations. Every nonzero value available
in the trace is represented exactly at some vertex; the freely
available zero needs no independent graph input or vertex.
The constructors below establish existence of these records.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe v

/-- The source weighted algorithm, together with its actual
linear forms and the original independent input indexing. -/
structure LinearFormGraph (ι : Type v) [Fintype ι] where
  /-- Definition 1's finite vertex set. -/
  Vertex : Type v
  /-- Its finite enumeration, also fixing the finite sums. -/
  [vertexFintype : Fintype Vertex]
  /-- Nonzero entries are the labelled directed edges. -/
  weight : Vertex → Vertex → ℝ
  /-- Definition 1's directed acyclicity certificate. -/
  acyclic : acyclicLinearWeights weight
  /-- Bijection onto precisely the actual source vertices. -/
  input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight}
  /-- Definition 2's linear form at every vertex. -/
  form : Vertex → ((ι → ℝ) →ₗ[ℝ] ℝ)
  /-- The original source values are independent coordinates. -/
  input_form : ∀ i, form (input i).val = LinearMap.proj i
  /-- Every other vertex evaluates its weighted predecessors. -/
  recursion : ∀ vertex, vertex ∉ linearGraphInputs weight →
    form vertex = ∑ predecessor : Vertex, weight predecessor vertex • form predecessor

/- The stored finite vertex enumeration supplies the
instance for graph path sums and arithmetic counts. -/
attribute [instance] LinearFormGraph.vertexFintype

namespace LinearFormGraph

variable {ι : Type v} [Fintype ι]

/-- Definition 6's exact integer graph addition count. -/
noncomputable def additions (graph : LinearFormGraph ι) : ℤ := linearGraphAdditions graph.weight

/-- A form is computed exactly at one of the graph vertices. -/
def Contains (graph : LinearFormGraph ι) (value : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ vertex, graph.form vertex = value

/-- Available zero values are free; every other available
trace value must be computed exactly somewhere in the graph. -/
def Realizes (graph : LinearFormGraph ι) (values : List ((ι → ℝ) →ₗ[ℝ] ℝ)) : Prop :=
  ∀ value ∈ values, value = 0 ∨ graph.Contains value

end LinearFormGraph

namespace Statements

variable {ι : Type v} [Fintype ι]

/-- The record's recursive forms are the already proved
path-sum forms, so representing a value is an actual graph
computation, not an independent value assignment. -/
abbrev LinearFormGraphPathForm : Prop := ∀ (graph : LinearFormGraph ι) (vertex : graph.Vertex),
  graph.form vertex = linearGraphVertexForm graph.weight (fun i => (graph.input i).val) vertex

/-- The initial independent coordinates and zero have a
graph with no edges and no additions. -/
abbrev LinearFormGraphBase : Prop := ∃ graph : LinearFormGraph ι,
  graph.Realizes linearInputForms ∧ graph.additions = 0

/-- Appending an available value amounts to retaining the
old history and representing just that one new value or zero. -/
abbrev LinearFormGraphRealizesAppend : Prop :=
  ∀ (graph : LinearFormGraph ι) (values : List ((ι → ℝ) →ₗ[ℝ] ℝ)) (value : (ι → ℝ) →ₗ[ℝ] ℝ),
    graph.Realizes (values ++ [value]) ↔ graph.Realizes values ∧ (value = 0 ∨ graph.Contains value)

/-- Append a computed weighted-sum vertex with nonempty
support. All old forms remain represented, the new sum is
represented exactly, and its precise local cost is added. -/
abbrev LinearFormGraphSink : Prop := ∀ (graph : LinearFormGraph ι) (incoming : graph.Vertex → ℝ),
  (∃ vertex, incoming vertex ≠ 0) → ∃ extended : LinearFormGraph ι,
    extended.additions = graph.additions + (((linearGraphIncomingSupport incoming).card - 1 : ℕ) : ℤ) ∧
    (∀ vertex, extended.Contains (graph.form vertex)) ∧
    extended.Contains (∑ vertex : graph.Vertex, incoming vertex • graph.form vertex)

end Statements
end MachineProofs.Arithmetic
