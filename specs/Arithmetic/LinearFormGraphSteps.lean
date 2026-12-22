module

public import specs.Arithmetic.LinearFormGraphs

/-!
# Converting each trace instruction to a graph

Source: `sources/literature/FastCD2026/paper.pdf`, Proposition
4.1's free-scalings linear programs, pp. 9–10, represented
in the graph model of `sources/literature/KKB1986/paper.pdf`,
Definitions 1–2 and 6, pp. 3–6. Copies reuse vertices and
zeros need none. A nonzero fixed scaling adds a unary vertex
at zero addition cost. Binary operations use at most two
incoming edges; equal-parent subtraction is simply zero.
These statements preserve the entire available trace history.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe v
variable {ι : Type v} [Fintype ι]

/-- Retaining every old vertex form retains the represented
trace history, including its freely available zeros. -/
abbrev LinearFormGraphPreservesRealizes : Prop := ∀ graph extended : LinearFormGraph ι,
  (∀ vertex, extended.Contains (graph.form vertex)) →
  ∀ values, graph.Realizes values → extended.Realizes values

/-- Any fixed-scalar instruction has a graph representation
with the exact same addition count as the previous graph. -/
abbrev LinearFormGraphScale : Prop := ∀ (graph : LinearFormGraph ι)
  (values : List ((ι → ℝ) →ₗ[ℝ] ℝ)) (scalar : ℝ) (value : (ι → ℝ) →ₗ[ℝ] ℝ),
  graph.Realizes values → value ∈ values → ∃ extended : LinearFormGraph ι,
    extended.Realizes (values ++ [scalar • value]) ∧ extended.additions = graph.additions

/-- Appending a sum increases the graph count by at most
the trace's one charged addition, including repeated operands. -/
abbrev LinearFormGraphAdd : Prop := ∀ (graph : LinearFormGraph ι)
  (values : List ((ι → ℝ) →ₗ[ℝ] ℝ)) (left right : (ι → ℝ) →ₗ[ℝ] ℝ),
  graph.Realizes values → left ∈ values → right ∈ values → ∃ extended : LinearFormGraph ι,
    extended.Realizes (values ++ [left + right]) ∧ extended.additions ≤ graph.additions + 1

/-- Appending a difference likewise increases the graph
count by at most one; coincident parents give the free zero. -/
abbrev LinearFormGraphSubtract : Prop := ∀ (graph : LinearFormGraph ι)
  (values : List ((ι → ℝ) →ₗ[ℝ] ℝ)) (left right : (ι → ℝ) →ₗ[ℝ] ℝ),
  graph.Realizes values → left ∈ values → right ∈ values → ∃ extended : LinearFormGraph ι,
    extended.Realizes (values ++ [left - right]) ∧ extended.additions ≤ graph.additions + 1

end MachineProofs.Arithmetic.Statements
