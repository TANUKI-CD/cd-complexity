module

public import specs.Arithmetic.LinearGraphEvaluation

/-!
# Vertex costs and an evaluation order

Source: `sources/literature/KKB1986/paper.pdf`, Definition 2,
the depth induction in Lemma 1, and Definition 6, printed
pp. 4–6. Each vertex contributes its indegree minus one,
with source vertices contributing zero. Their sum is the
source count `|E|-|V|+|Vᴵ|`. To execute the graph as a trace,
we use the number of strict ancestors as a finite level:
it strictly increases along every edge of an acyclic graph.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

/-- The actual nonzero incoming edges of one vertex,
indexed by their predecessor vertices. -/
noncomputable def linearGraphPredecessors (weight : V → V → R) (vertex : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun predecessor => weight predecessor vertex ≠ 0)

/-- Definition 6's local count: a nonempty weighted sum
of indegree `r` needs `r-1` additions; a source needs none. -/
noncomputable def linearGraphVertexAdditions (weight : V → V → R) (vertex : V) : ℕ :=
  (linearGraphPredecessors weight vertex).card - 1

/-- All vertices with a nonempty directed path to `vertex`.
Acyclicity excludes the vertex itself from this finite set. -/
noncomputable def linearGraphAncestors (weight : V → V → R) (vertex : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun predecessor =>
    Relation.TransGen (fun a b => weight a b ≠ 0) predecessor vertex)

/-- A concrete finite level for evaluating the DAG. This
counts all strict ancestors, rather than only the longest
path used in the source's induction; both increase on edges. -/
noncomputable def linearGraphLevel (weight : V → V → R) (vertex : V) : ℕ :=
  (linearGraphAncestors weight vertex).card

/-- Vertices already processed before level `k`. -/
noncomputable def linearGraphStage (weight : V → V → R) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun vertex => linearGraphLevel weight vertex < k)

/-- Vertices processed exactly at level `k`. -/
noncomputable def linearGraphLayer (weight : V → V → R) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun vertex => linearGraphLevel weight vertex = k)

namespace Statements

/-- Having no predecessors is exactly being a source. -/
abbrev LinearGraphPredecessorsEmpty : Prop := ∀ (weight : V → V → R) (vertex : V),
  (linearGraphPredecessors weight vertex).card = 0 ↔ vertex ∈ linearGraphInputs weight

/-- Counting each edge at its destination counts every
actual source edge exactly once. -/
abbrev LinearGraphIndegreeSum : Prop := ∀ weight : V → V → R,
  (linearGraphEdges weight).card = ∑ vertex : V, (linearGraphPredecessors weight vertex).card

/-- The actual nonnegative local predecessor-sum costs
sum to the paper's integer addition-count formula. -/
abbrev LinearGraphVertexAdditionSum : Prop := ∀ weight : V → V → R,
  ((∑ vertex : V, linearGraphVertexAdditions weight vertex : ℕ) : ℤ) = linearGraphAdditions weight

/-- Every nonzero edge strictly increases the level, so
all operands of a vertex have been computed at earlier levels. -/
abbrev LinearGraphLevelStrict : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ (predecessor vertex : V), weight predecessor vertex ≠ 0 →
    linearGraphLevel weight predecessor < linearGraphLevel weight vertex

/-- All levels lie below the total number of vertices. -/
abbrev LinearGraphLevelBound : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → ∀ vertex : V, linearGraphLevel weight vertex < Fintype.card V

/-- Consecutive stages split disjointly into the previous
stage and the current level, allowing addition counts to sum. -/
abbrev LinearGraphStageSuccessor : Prop := by
  classical
  exact ∀ (weight : V → V → R) (k : ℕ),
  linearGraphStage weight (k + 1) = linearGraphStage weight k ∪ linearGraphLayer weight k ∧
    Disjoint (linearGraphStage weight k) (linearGraphLayer weight k)

/-- After `|V|` levels every vertex has been processed. -/
abbrev LinearGraphStageExhaustive : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights weight → linearGraphStage weight (Fintype.card V) = Finset.univ

end Statements
end MachineProofs.Arithmetic
