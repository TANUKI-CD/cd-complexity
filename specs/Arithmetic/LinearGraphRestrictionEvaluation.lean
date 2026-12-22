module

public import specs.Arithmetic.LinearGraphRestriction

/-!
# Pruning preserves the computed forms

Source: `sources/literature/KKB1986/paper.pdf`, Definition 2,
Lemmas 1–2 and Note 1 following Definition 6, printed pp. 4–6.
Predecessor-closed restriction keeps every summand needed at
a retained vertex. The restricted evaluation therefore agrees
with the original evaluation. Uniqueness identifies their
finite path formulas, giving equality of every retained source
coefficient and hence of the selected output matrix.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic.Statements

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

/-- The original weighted predecessor sum of a retained
vertex has no nonzero contribution from outside the retained set. -/
abbrev LinearGraphRestrictionWeightedSum : Prop := ∀ (weight : V → V → R) (active : Finset V),
  LinearGraphPredecessorClosed weight active → ∀ (value : V → R) (vertex : ↥active),
    (∑ predecessor : ↥active, linearGraphRestrictedWeights weight active predecessor vertex * value predecessor.val) =
    ∑ predecessor : V, weight predecessor vertex.val * value predecessor

/-- Restricting an actual graph evaluation still satisfies
the literal source and predecessor equations at every retained vertex. -/
abbrev LinearGraphRestrictionEvaluation : Prop := ∀ (weight : V → V → R) (active : Finset V),
  LinearGraphPredecessorClosed weight active → ∀ initial value : V → R,
    LinearGraphEvaluation weight initial value →
    LinearGraphEvaluation (linearGraphRestrictedWeights weight active)
      (fun vertex => initial vertex.val) (fun vertex => value vertex.val)

/-- In an acyclic algorithm, the restricted path formula
is the original vertex value for every assignment of the inputs. -/
abbrev LinearGraphRestrictionPathValue : Prop := ∀ (weight : V → V → R) (active : Finset V),
  acyclicLinearWeights weight → LinearGraphPredecessorClosed weight active →
  ∀ (initial : V → R) (vertex : ↥active),
    linearGraphPathValue (linearGraphRestrictedWeights weight active) (fun vertex => initial vertex.val) vertex =
      linearGraphPathValue weight initial vertex.val

/-- Every retained original input has the same coefficient
at every retained vertex, before and after pruning. -/
abbrev LinearGraphRestrictionSourceCoefficient : Prop := ∀ (weight : V → V → R) (active : Finset V),
  acyclicLinearWeights weight → LinearGraphPredecessorClosed weight active →
  ∀ source vertex : ↥active, source.val ∈ linearGraphInputs weight →
    linearGraphPathCoefficient (linearGraphRestrictedWeights weight active) source vertex =
      linearGraphPathCoefficient weight source.val vertex.val

/-- Pruning preserves the computed matrix whenever all
selected input and output vertices are retained. Inputs here
are actual original source vertices, as in the cited Lemma 2. -/
abbrev LinearGraphRestrictionMatrix {ι : Type w} {ο : Type z} : Prop :=
  ∀ (weight : V → V → R) (active : Finset V),
    acyclicLinearWeights weight → LinearGraphPredecessorClosed weight active →
  ∀ (input : ι → V) (output : ο → V), (∀ i, input i ∈ linearGraphInputs weight) →
  ∀ (hinput : ∀ i, input i ∈ active) (houtput : ∀ o, output o ∈ active),
    linearGraphPathMatrix (linearGraphRestrictedWeights weight active)
      (fun i => ⟨input i, hinput i⟩) (fun o => ⟨output o, houtput o⟩) =
    linearGraphPathMatrix weight input output

end MachineProofs.Arithmetic.Statements
