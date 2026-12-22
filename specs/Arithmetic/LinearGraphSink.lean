module

public import specs.Arithmetic.LinearGraphLeafCopies

/-!
# Adjoining one computed vertex to a linear algorithm

Source: `sources/literature/KKB1986/paper.pdf`, Definitions
1–2 and 6, printed pp. 3–6; the linear-program convention
in `sources/literature/FastCD2026/paper.pdf`, Proposition 4.1,
pp. 9–10. A new instruction reads earlier values only. Model
it by a fresh sink with one edge for each nonzero incoming
coefficient. Its addition cost is support size minus one.
Unary fixed scaling is therefore free, and a binary operation
costs at most one addition. The original sources and vertex
equations are preserved whenever the new support is nonempty.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v w
variable {R : Type u} [CommRing R] {V : Type v}

/-- Original vertices are left summands; the sole right
summand is the new instruction. Its incoming labels are
`incoming`, and no edge leaves the new vertex. -/
def linearGraphSinkWeights (weight : V → V → R) (incoming : V → R) :
    V ⊕ Unit → V ⊕ Unit → R := fun predecessor vertex => match predecessor, vertex with
  | .inl a, .inl b => weight a b
  | .inl a, .inr _ => incoming a
  | .inr _, _ => 0

/-- Exactly the earlier vertices contributing nonzero
terms to the newly computed weighted sum. -/
noncomputable def linearGraphIncomingSupport [Fintype V] (incoming : V → R) : Finset V := by
  classical
  exact Finset.univ.filter (fun vertex => incoming vertex ≠ 0)

/-- The extended vertex forms: retain every old form and
assign the new vertex the indicated weighted sum. -/
noncomputable def linearGraphSinkForms [Fintype V] {W : Type w} [AddCommGroup W] [Module R W]
    (incoming : V → R) (form : V → W) : V ⊕ Unit → W :=
  Sum.elim form (fun _ => ∑ vertex : V, incoming vertex • form vertex)

namespace Statements

/-- The new sink cannot begin a nonempty directed path. -/
abbrev LinearGraphSinkNoReach : Prop := ∀ (weight : V → V → R) (incoming : V → R) (finish : V ⊕ Unit),
  ¬Relation.TransGen (fun a b => linearGraphSinkWeights weight incoming a b ≠ 0) (.inr ()) finish

/-- A path ending at an original vertex uses only old
vertices and edges, so adjoining the instruction adds no cycles. -/
abbrev LinearGraphSinkOldReach : Prop := ∀ (weight : V → V → R) (incoming : V → R)
  (start : V ⊕ Unit) (finish : V),
  Relation.TransGen (fun a b => linearGraphSinkWeights weight incoming a b ≠ 0) start (.inl finish) →
  ∃ original : V, start = .inl original ∧ Relation.TransGen (fun a b => weight a b ≠ 0) original finish

/-- Appending an instruction preserves acyclicity. -/
abbrev LinearGraphSinkAcyclic : Prop := ∀ (weight : V → V → R) (incoming : V → R),
  acyclicLinearWeights weight → acyclicLinearWeights (linearGraphSinkWeights weight incoming)

/-- The original source vertices retain their input status. -/
abbrev LinearGraphSinkInput [Fintype V] : Prop := ∀ (weight : V → V → R) (incoming : V → R) (vertex : V),
  Sum.inl vertex ∈ linearGraphInputs (linearGraphSinkWeights weight incoming) ↔
    vertex ∈ linearGraphInputs weight

/-- Nonempty incoming support ensures the instruction is
a computed vertex, not an additional independent input. -/
abbrev LinearGraphSinkNotInput [Fintype V] : Prop := ∀ (weight : V → V → R) (incoming : V → R),
  (∃ vertex, incoming vertex ≠ 0) → Sum.inr () ∉ linearGraphInputs (linearGraphSinkWeights weight incoming)

/-- No old indegree or local addition cost changes. -/
abbrev LinearGraphSinkOldCost [Fintype V] : Prop := ∀ (weight : V → V → R) (incoming : V → R) (vertex : V),
  linearGraphVertexAdditions (linearGraphSinkWeights weight incoming) (.inl vertex) =
    linearGraphVertexAdditions weight vertex

/-- The new weighted sum costs its number of nonzero
terms minus one, including zero cost for an empty support. -/
abbrev LinearGraphSinkNewCost [Fintype V] : Prop := ∀ (weight : V → V → R) (incoming : V → R),
  linearGraphVertexAdditions (linearGraphSinkWeights weight incoming) (.inr ()) =
    (linearGraphIncomingSupport incoming).card - 1

/-- Definition 6's total graph addition count changes by
exactly the new instruction's local weighted-sum count. -/
abbrev LinearGraphSinkAdditions [Fintype V] : Prop := ∀ (weight : V → V → R) (incoming : V → R),
  linearGraphAdditions (linearGraphSinkWeights weight incoming) = linearGraphAdditions weight +
    (((linearGraphIncomingSupport incoming).card - 1 : ℕ) : ℤ)

/-- Every indexing of the original independent inputs
lifts to an indexing of precisely the extended graph's sources. -/
abbrev LinearGraphSinkInputIndexing {ι : Type w} [Fintype V] : Prop :=
  ∀ (weight : V → V → R) (incoming : V → R), (∃ vertex, incoming vertex ≠ 0) →
  ∀ input : ι ≃ {vertex // vertex ∈ linearGraphInputs weight},
  ∃ input' : ι ≃ {vertex // vertex ∈ linearGraphInputs (linearGraphSinkWeights weight incoming)},
    ∀ i, (input' i).val = Sum.inl (input i).val

/-- The extended forms satisfy the literal vertex equations
as identities in any real module, hence in particular for the
linear forms recorded by an actual straight-line trace. -/
abbrev LinearGraphSinkFormRecursion [Fintype V] {W : Type w} [AddCommGroup W] [Module ℝ W] : Prop :=
  ∀ (weight : V → V → ℝ) (incoming : V → ℝ) (form : V → W),
    (∀ vertex, vertex ∉ linearGraphInputs weight →
      form vertex = ∑ predecessor : V, weight predecessor vertex • form predecessor) →
    ∀ vertex, vertex ∉ linearGraphInputs (linearGraphSinkWeights weight incoming) →
      linearGraphSinkForms incoming form vertex = ∑ predecessor : V ⊕ Unit,
        linearGraphSinkWeights weight incoming predecessor vertex • linearGraphSinkForms incoming form predecessor

end Statements
end MachineProofs.Arithmetic
