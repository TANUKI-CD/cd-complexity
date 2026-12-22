module

public import specs.Arithmetic.FineCounts
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

/-!
# The transposition paper's weighted graphs and exact counts

Source: `sources/literature/KKB1986/paper.pdf`, Definitions 1,
5–6 and Note 2 following Definition 6, printed pp. 3, 5–6.
This is the authors' technical-report version of the 1988
transposition result used in FastCD2026 Proposition 4.1.

The matrix entry `weight u v` is the label of the edge from
`u` to `v`; its nonzero support is exactly the graph edge set.
The explicit acyclicity predicate distinguishes linear algorithms
from arbitrary weighted graphs. Reversal swaps inputs and
outputs and preserves edges and their labels. The numerical
count identities hold for every finite support, so their
proofs do not need the extra acyclicity hypothesis.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic

universe u v
variable {R : Type u} [CommRing R] {V : Type v}

/-- Definition 1's acyclicity requirement: no nonempty
directed walk in the nonzero support returns to its start. -/
def acyclicLinearWeights (weight : V → V → R) : Prop :=
  ∀ vertex : V, ¬Relation.TransGen (fun u v => weight u v ≠ 0) vertex vertex

/-- The source edge set `E`, with zero entries representing
absent edges and all actual edge labels therefore nonzero. -/
noncomputable def linearGraphEdges [Fintype V] (weight : V → V → R) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun edge => weight edge.1 edge.2 ≠ 0)

/-- Definition 1's input set `Vᴵ`: vertices with no incoming edge. -/
noncomputable def linearGraphInputs [Fintype V] (weight : V → V → R) : Finset V := by
  classical
  exact Finset.univ.filter (fun vertex => ∀ u, weight u vertex = 0)

/-- Definition 1's output set `Vᴼ`: vertices with no outgoing edge. -/
noncomputable def linearGraphOutputs [Fintype V] (weight : V → V → R) : Finset V := by
  classical
  exact Finset.univ.filter (fun vertex => ∀ v, weight vertex v = 0)

/-- Definition 6's exact addition count `a(A)=|E|-|V|+|Vᴵ|`.
Integer subtraction retains the source formula literally;
nonnegativity is a separate theorem below. -/
noncomputable def linearGraphAdditions [Fintype V] (weight : V → V → R) : ℤ :=
  ((linearGraphEdges weight).card : ℤ) - Fintype.card V + (linearGraphInputs weight).card

/-- Definition 6's scalar count `e(A)`: actual edges whose
fixed labels differ from one, under the cited paper's convention. -/
noncomputable def linearGraphScalarProducts [Fintype V] (weight : V → V → R) : ℕ := by
  classical
  exact ((linearGraphEdges weight).filter (fun edge => weight edge.1 edge.2 ≠ 1)).card

namespace Statements

/-- Reversing every edge preserves the source acyclicity
requirement, so the transposed graph is again an algorithm. -/
abbrev LinearGraphTransposeAcyclic : Prop := ∀ weight : V → V → R,
  acyclicLinearWeights (Function.swap weight) ↔ acyclicLinearWeights weight

/-- Definition 5's reversal is precisely endpoint exchange
on the finite edge set, preserving each edge once. -/
abbrev LinearGraphTransposeEdges [Fintype V] : Prop := ∀ weight : V → V → R,
  linearGraphEdges (Function.swap weight) = (linearGraphEdges weight).map (Equiv.prodComm V V).toEmbedding

/-- Inputs and outputs of the source algorithm exchange
under reversal, including isolated input/output vertices. -/
abbrev LinearGraphTransposeEndpoints [Fintype V] : Prop := ∀ weight : V → V → R,
  linearGraphInputs (Function.swap weight) = linearGraphOutputs weight ∧
  linearGraphOutputs (Function.swap weight) = linearGraphInputs weight

/-- Note 2's exact addition-count change for graph reversal:
`a(Aᵀ)=a(A)+s-t`, with `s` outputs and `t` inputs. -/
abbrev LinearGraphTransposeAdditions [Fintype V] : Prop := ∀ weight : V → V → R,
  linearGraphAdditions (Function.swap weight) = linearGraphAdditions weight +
    (linearGraphOutputs weight).card - (linearGraphInputs weight).card

/-- The same reversal preserves the cited paper's exact
fixed-scalar count because every edge retains its label. -/
abbrev LinearGraphTransposeScalarProducts [Fintype V] : Prop := ∀ weight : V → V → R,
  linearGraphScalarProducts (Function.swap weight) = linearGraphScalarProducts weight

/-- The source integer count is nonnegative: each vertex
outside the input set has at least one incoming edge. -/
abbrev LinearGraphAdditionsNonnegative [Fintype V] : Prop := ∀ weight : V → V → R,
  0 ≤ linearGraphAdditions weight

end Statements
end MachineProofs.Arithmetic
