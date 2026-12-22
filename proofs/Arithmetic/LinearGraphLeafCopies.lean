module

public import specs.Arithmetic.LinearGraphLeafCopies
public import proofs.Arithmetic.LinearGraphOutputPruning

/-! Proofs of the source free output-copy construction in
`specs/Arithmetic/LinearGraphLeafCopies.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w
variable {R : Type u} [CommRing R] {V : Type v} {ο : Type w}

theorem linear_graph_leaf_copy_no_reach : Statements.LinearGraphLeafCopyNoReach (R := R) (V := V) (ο := ο) := by
  intro weight selected o finish hreach
  induction hreach with
  | single hedge => simp [linearGraphLeafCopyWeights] at hedge
  | tail hreach hedge ih => exact ih

theorem linear_graph_leaf_copy_old_reach : Statements.LinearGraphLeafCopyOldReach (R := R) (V := V) (ο := ο) := by
  intro weight selected start finish hreach
  have hmap : ∀ {a b : V ⊕ ο},
      Relation.TransGen (fun a b => linearGraphLeafCopyWeights weight selected a b ≠ 0) a b →
      ∀ original : V, b = .inl original → ∃ old : V, a = .inl old ∧
        Relation.TransGen (fun a b => weight a b ≠ 0) old original := by
    intro a b hr
    induction hr with
    | @single b hedge =>
      intro original he
      subst b
      cases a with
      | inl old => exact ⟨old, rfl, Relation.TransGen.single hedge⟩
      | inr o => simp [linearGraphLeafCopyWeights] at hedge
    | @tail b c hreach hedge ih =>
      intro original he
      subst c
      cases b with
      | inl middle =>
        obtain ⟨old, hold, hpath⟩ := ih middle rfl
        exact ⟨old, hold, hpath.tail hedge⟩
      | inr o => simp [linearGraphLeafCopyWeights] at hedge
  exact hmap hreach finish rfl

theorem linear_graph_leaf_copy_acyclic : Statements.LinearGraphLeafCopyAcyclic (R := R) (V := V) (ο := ο) := by
  intro weight selected hacyclic vertex hreach
  cases vertex with
  | inl vertex =>
    obtain ⟨old, he, hp⟩ := linear_graph_leaf_copy_old_reach weight selected (.inl vertex) vertex hreach
    have hold : vertex = old := Sum.inl.inj he
    exact hacyclic vertex (hold.symm ▸ hp)
  | inr o => exact linear_graph_leaf_copy_no_reach weight selected o (.inr o) hreach

theorem linear_graph_leaf_copy_input [Fintype V] [Fintype ο] :
    Statements.LinearGraphLeafCopyInput (R := R) (V := V) (ο := ο) := by
  classical
  intro weight selected vertex
  constructor
  · intro hsource
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun predecessor =>
      (Finset.mem_filter.mp hsource).2 (.inl predecessor)⟩
  · intro hsource
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro predecessor
    cases predecessor with
    | inl predecessor => exact (Finset.mem_filter.mp hsource).2 predecessor
    | inr o => rfl

theorem linear_graph_leaf_copy_leaf [Nontrivial R] [Fintype V] [Fintype ο] :
    Statements.LinearGraphLeafCopyLeaf (R := R) (V := V) (ο := ο) := by
  classical
  intro weight selected o
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  · intro hsource
    have hzero := (Finset.mem_filter.mp hsource).2 (.inl (selected o))
    simp [linearGraphLeafCopyWeights] at hzero

theorem linear_graph_leaf_copy_old_cost [Fintype V] [Fintype ο] :
    Statements.LinearGraphLeafCopyOldCost (R := R) (V := V) (ο := ο) := by
  classical
  intro weight selected vertex
  have hcard : (linearGraphPredecessors weight vertex).card =
      (linearGraphPredecessors (linearGraphLeafCopyWeights weight selected) (.inl vertex)).card := by
    apply Finset.card_bij (fun predecessor _ => Sum.inl predecessor)
    · intro predecessor hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro predecessor hp other ho he
      exact Sum.inl.inj he
    · intro predecessor hp
      cases predecessor with
      | inl predecessor =>
        exact ⟨predecessor, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
      | inr o =>
        have hedge := (Finset.mem_filter.mp hp).2
        simp [linearGraphLeafCopyWeights] at hedge
  exact congrArg (fun count => count - 1) hcard.symm

theorem linear_graph_leaf_copy_new_cost [Nontrivial R] [Fintype V] [Fintype ο] :
    Statements.LinearGraphLeafCopyNewCost (R := R) (V := V) (ο := ο) := by
  classical
  intro weight selected o
  have hpred : linearGraphPredecessors (linearGraphLeafCopyWeights weight selected) (.inr o) =
      {Sum.inl (selected o)} := by
    ext predecessor
    simp only [linearGraphPredecessors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases predecessor <;> simp [linearGraphLeafCopyWeights]
  simp only [linearGraphVertexAdditions, hpred, Finset.card_singleton, Nat.sub_self]

theorem linear_graph_leaf_copy_additions [Nontrivial R] [Fintype V] [Fintype ο] :
    Statements.LinearGraphLeafCopyAdditions (R := R) (V := V) (ο := ο) := by
  intro weight selected
  rw [← linear_graph_vertex_addition_sum, ← linear_graph_vertex_addition_sum]
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [linear_graph_leaf_copy_old_cost, linear_graph_leaf_copy_new_cost, Finset.sum_const_zero, add_zero]

theorem linear_graph_leaf_copy_scalar_products [Fintype V] [Fintype ο] :
    Statements.LinearGraphLeafCopyScalarProducts (R := R) (V := V) (ο := ο) := by
  classical
  intro weight selected
  have hentry (a b : V ⊕ ο) :
      (if linearGraphLeafCopyWeights weight selected a b ≠ 0 ∧
        linearGraphLeafCopyWeights weight selected a b ≠ 1 then 1 else 0 : ℕ) =
      match a, b with
      | .inl a, .inl b => if weight a b ≠ 0 ∧ weight a b ≠ 1 then 1 else 0
      | _, _ => 0 := by
    cases a with
    | inl a =>
      cases b with
      | inl b => rfl
      | inr o => by_cases he : a = selected o <;> simp [linearGraphLeafCopyWeights, he]
    | inr o => simp [linearGraphLeafCopyWeights]
  simp only [linearGraphScalarProducts, linearGraphEdges, Finset.filter_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [hentry]
  simp [Fintype.sum_sum_type]

theorem linear_graph_leaf_copy_evaluation [Nontrivial R] [Fintype V] [Fintype ο] :
    Statements.LinearGraphLeafCopyEvaluation (R := R) (V := V) (ο := ο) := by
  classical
  intro weight selected initial value heval
  constructor
  · intro vertex hsource
    cases vertex with
    | inl vertex => exact heval.1 vertex ((linear_graph_leaf_copy_input weight selected vertex).mp hsource)
    | inr o => exact ((linear_graph_leaf_copy_leaf weight selected o).2 hsource).elim
  · intro vertex hnotsource
    cases vertex with
    | inl vertex =>
      have horiginal : vertex ∉ linearGraphInputs weight :=
        fun hs => hnotsource ((linear_graph_leaf_copy_input weight selected vertex).mpr hs)
      simpa [linearGraphLeafCopyWeights, Fintype.sum_sum_type] using heval.2 vertex horiginal
    | inr o => simp [linearGraphLeafCopyWeights, Fintype.sum_sum_type, ite_mul]

end MachineProofs.Arithmetic.Proofs
