module

public import specs.Arithmetic.LinearGraphCounts
public import Mathlib.Tactic

/-! Proofs of the cited graph reversal and exact arithmetic
counts in `specs/Arithmetic/LinearGraphCounts.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {R : Type u} [CommRing R] {V : Type v}

theorem linear_graph_transpose_acyclic : Statements.LinearGraphTransposeAcyclic (R := R) (V := V) := by
  intro weight
  change (∀ vertex : V, ¬Relation.TransGen (Function.swap (fun u v => weight u v ≠ 0)) vertex vertex) ↔ _
  constructor
  · intro h vertex hp
    exact h vertex (Relation.transGen_swap.mpr hp)
  · intro h vertex hp
    exact h vertex (Relation.transGen_swap.mp hp)

theorem linear_graph_transpose_edges [Fintype V] :
    Statements.LinearGraphTransposeEdges (R := R) (V := V) := by
  classical
  intro weight
  ext edge
  rcases edge with ⟨u, v⟩
  simp [linearGraphEdges]

theorem linear_graph_transpose_endpoints [Fintype V] :
    Statements.LinearGraphTransposeEndpoints (R := R) (V := V) := by
  intro weight
  exact ⟨rfl, rfl⟩

theorem linear_graph_transpose_additions [Fintype V] :
    Statements.LinearGraphTransposeAdditions (R := R) (V := V) := by
  intro weight
  simp only [linearGraphAdditions, linear_graph_transpose_edges, Finset.card_map,
    (linear_graph_transpose_endpoints weight).1]
  ring

theorem linear_graph_transpose_scalar_products [Fintype V] :
    Statements.LinearGraphTransposeScalarProducts (R := R) (V := V) := by
  classical
  intro weight
  have he : (linearGraphEdges (Function.swap weight)).filter (fun edge => (Function.swap weight) edge.1 edge.2 ≠ 1) =
      ((linearGraphEdges weight).filter (fun edge => weight edge.1 edge.2 ≠ 1)).map
        (Equiv.prodComm V V).toEmbedding := by
    ext edge
    rcases edge with ⟨u, v⟩
    simp [linearGraphEdges]
  change ((linearGraphEdges (Function.swap weight)).filter (fun edge => (Function.swap weight) edge.1 edge.2 ≠ 1)).card = _
  rw [he, Finset.card_map]
  rfl

theorem linear_graph_additions_nonnegative [Fintype V] :
    Statements.LinearGraphAdditionsNonnegative (R := R) (V := V) := by
  classical
  intro weight
  have he : (linearGraphEdges weight).image Prod.snd = Finset.univ \ linearGraphInputs weight := by
    ext vertex
    simp [linearGraphEdges, linearGraphInputs, not_forall]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (linearGraphInputs weight))
  rw [← he, Finset.card_univ] at hc
  have hle := Finset.card_image_le (s := linearGraphEdges weight) (f := Prod.snd)
  unfold linearGraphAdditions
  omega

end MachineProofs.Arithmetic.Proofs
