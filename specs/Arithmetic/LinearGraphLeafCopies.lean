module

public import specs.Arithmetic.LinearGraphOutputPruning
public import Mathlib.Data.Fintype.Sum

/-!
# Free copies as fresh output leaves

Source: `sources/literature/KKB1986/paper.pdf`, Note 1
following Definition 6, printed p. 6. A requested form can
occur at an interior vertex or be requested more than once.
Attach a distinct leaf with one coefficient-one edge for
each requested occurrence. The leaves copy the selected
forms, preserve acyclicity, and add no additions or charged
scalar multiplications. Ancestor pruning can then remove
unrequested old leaves while retaining this exact output list.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w
variable {R : Type u} [CommRing R] {V : Type v} {ο : Type w}

/-- Old vertices occupy `Sum.inl`; each requested output
gets its own `Sum.inr` leaf. The only new edges are unit
copies from the selected old vertex to that output occurrence. -/
noncomputable def linearGraphLeafCopyWeights (weight : V → V → R) (selected : ο → V) :
    V ⊕ ο → V ⊕ ο → R := by
  classical
  exact fun predecessor vertex => match predecessor, vertex with
    | .inl a, .inl b => weight a b
    | .inl a, .inr o => if a = selected o then 1 else 0
    | .inr _, _ => 0

namespace Statements

/-- No nonempty directed path can start at a new leaf. -/
abbrev LinearGraphLeafCopyNoReach : Prop := ∀ (weight : V → V → R) (selected : ο → V) (o : ο)
  (finish : V ⊕ ο),
    ¬Relation.TransGen (fun a b => linearGraphLeafCopyWeights weight selected a b ≠ 0) (.inr o) finish

/-- A path ending at an old vertex starts at an old vertex
and consists entirely of original edges. This excludes any
new cycle involving output-copy leaves. -/
abbrev LinearGraphLeafCopyOldReach : Prop := ∀ (weight : V → V → R) (selected : ο → V)
  (start : V ⊕ ο) (finish : V),
    Relation.TransGen (fun a b => linearGraphLeafCopyWeights weight selected a b ≠ 0) start (.inl finish) →
    ∃ original : V, start = .inl original ∧
      Relation.TransGen (fun a b => weight a b ≠ 0) original finish

/-- Attaching the requested copies preserves the source
acyclicity requirement, even for repeated selected vertices. -/
abbrev LinearGraphLeafCopyAcyclic : Prop := ∀ (weight : V → V → R) (selected : ο → V),
  acyclicLinearWeights weight → acyclicLinearWeights (linearGraphLeafCopyWeights weight selected)

/-- Old vertices retain exactly their original input status. -/
abbrev LinearGraphLeafCopyInput [Fintype V] [Fintype ο] : Prop := ∀ (weight : V → V → R)
  (selected : ο → V) (vertex : V),
    Sum.inl vertex ∈ linearGraphInputs (linearGraphLeafCopyWeights weight selected) ↔
      vertex ∈ linearGraphInputs weight

/-- Each new vertex is an output leaf and is not an input,
because its one incoming unit edge is nonzero. -/
abbrev LinearGraphLeafCopyLeaf [Nontrivial R] [Fintype V] [Fintype ο] : Prop :=
  ∀ (weight : V → V → R) (selected : ο → V) (o : ο),
    Sum.inr o ∈ linearGraphOutputs (linearGraphLeafCopyWeights weight selected) ∧
    Sum.inr o ∉ linearGraphInputs (linearGraphLeafCopyWeights weight selected)

/-- No new edge enters an old vertex, so its local
indegree-minus-one addition count stays the same. -/
abbrev LinearGraphLeafCopyOldCost [Fintype V] [Fintype ο] : Prop := ∀ (weight : V → V → R)
  (selected : ο → V) (vertex : V),
    linearGraphVertexAdditions (linearGraphLeafCopyWeights weight selected) (.inl vertex) =
      linearGraphVertexAdditions weight vertex

/-- Each new leaf copies one term and costs zero additions. -/
abbrev LinearGraphLeafCopyNewCost [Nontrivial R] [Fintype V] [Fintype ο] : Prop :=
  ∀ (weight : V → V → R) (selected : ο → V) (o : ο),
    linearGraphVertexAdditions (linearGraphLeafCopyWeights weight selected) (.inr o) = 0

/-- The complete augmented graph has exactly the original
addition count, before any unused vertices are pruned. -/
abbrev LinearGraphLeafCopyAdditions [Nontrivial R] [Fintype V] [Fintype ο] : Prop :=
  ∀ (weight : V → V → R) (selected : ο → V),
    linearGraphAdditions (linearGraphLeafCopyWeights weight selected) = linearGraphAdditions weight

/-- Unit-labelled copy edges add no scalar products under
Definition 6's convention, so this exact count is preserved. -/
abbrev LinearGraphLeafCopyScalarProducts [Fintype V] [Fintype ο] : Prop :=
  ∀ (weight : V → V → R) (selected : ο → V),
    linearGraphScalarProducts (linearGraphLeafCopyWeights weight selected) = linearGraphScalarProducts weight

/-- Every original evaluation extends to the new graph by
giving each leaf exactly its selected old value. The arbitrary
zero assignment at new nonsource vertices is never read. -/
abbrev LinearGraphLeafCopyEvaluation [Nontrivial R] [Fintype V] [Fintype ο] : Prop :=
  ∀ (weight : V → V → R) (selected : ο → V) (initial value : V → R),
    LinearGraphEvaluation weight initial value →
    LinearGraphEvaluation (linearGraphLeafCopyWeights weight selected)
      (Sum.elim initial (fun _ => 0)) (Sum.elim value (fun o => value (selected o)))

end Statements
end MachineProofs.Arithmetic
