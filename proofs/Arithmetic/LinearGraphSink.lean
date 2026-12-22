module

public import specs.Arithmetic.LinearGraphSink
public import proofs.Arithmetic.LinearGraphLeafCopies

/-! Proofs of the source instruction-extension statements
in `specs/Arithmetic/LinearGraphSink.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w
variable {R : Type u} [CommRing R] {V : Type v}

theorem linear_graph_sink_no_reach : Statements.LinearGraphSinkNoReach (R := R) (V := V) := by
  intro weight incoming finish hreach
  induction hreach with
  | single hedge => simp [linearGraphSinkWeights] at hedge
  | tail hreach hedge ih => exact ih

theorem linear_graph_sink_old_reach : Statements.LinearGraphSinkOldReach (R := R) (V := V) := by
  intro weight incoming start finish hreach
  have hmap : ∀ {a b : V ⊕ Unit},
      Relation.TransGen (fun a b => linearGraphSinkWeights weight incoming a b ≠ 0) a b →
      ∀ original : V, b = .inl original → ∃ old : V, a = .inl old ∧
        Relation.TransGen (fun a b => weight a b ≠ 0) old original := by
    intro a b hr
    induction hr with
    | @single b hedge =>
      intro original he
      subst b
      cases a with
      | inl old => exact ⟨old, rfl, Relation.TransGen.single hedge⟩
      | inr o => simp [linearGraphSinkWeights] at hedge
    | @tail b c hreach hedge ih =>
      intro original he
      subst c
      cases b with
      | inl middle =>
        obtain ⟨old, hold, hpath⟩ := ih middle rfl
        exact ⟨old, hold, hpath.tail hedge⟩
      | inr o => simp [linearGraphSinkWeights] at hedge
  exact hmap hreach finish rfl

theorem linear_graph_sink_acyclic : Statements.LinearGraphSinkAcyclic (R := R) (V := V) := by
  intro weight incoming hacyclic vertex hreach
  cases vertex with
  | inl vertex =>
    obtain ⟨old, he, hp⟩ := linear_graph_sink_old_reach weight incoming (.inl vertex) vertex hreach
    have hold : vertex = old := Sum.inl.inj he
    exact hacyclic vertex (hold.symm ▸ hp)
  | inr o => cases o; exact linear_graph_sink_no_reach weight incoming (.inr ()) hreach

theorem linear_graph_sink_input [Fintype V] : Statements.LinearGraphSinkInput (R := R) (V := V) := by
  classical
  intro weight incoming vertex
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

theorem linear_graph_sink_not_input [Fintype V] : Statements.LinearGraphSinkNotInput (R := R) (V := V) := by
  classical
  intro weight incoming hnonzero hsource
  obtain ⟨vertex, hv⟩ := hnonzero
  exact hv ((Finset.mem_filter.mp hsource).2 (.inl vertex))

theorem linear_graph_sink_old_cost [Fintype V] : Statements.LinearGraphSinkOldCost (R := R) (V := V) := by
  classical
  intro weight incoming vertex
  have hcard : (linearGraphPredecessors weight vertex).card =
      (linearGraphPredecessors (linearGraphSinkWeights weight incoming) (.inl vertex)).card := by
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
        simp [linearGraphSinkWeights] at hedge
  exact congrArg (fun count => count - 1) hcard.symm

theorem linear_graph_sink_new_cost [Fintype V] : Statements.LinearGraphSinkNewCost (R := R) (V := V) := by
  classical
  intro weight incoming
  have hcard : (linearGraphIncomingSupport incoming).card =
      (linearGraphPredecessors (linearGraphSinkWeights weight incoming) (.inr ())).card := by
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
        simp [linearGraphSinkWeights] at hedge
  exact congrArg (fun count => count - 1) hcard.symm

theorem linear_graph_sink_additions [Fintype V] : Statements.LinearGraphSinkAdditions (R := R) (V := V) := by
  intro weight incoming
  rw [← linear_graph_vertex_addition_sum, ← linear_graph_vertex_addition_sum]
  rw [Fintype.sum_sum_type]
  simp only [linear_graph_sink_old_cost, Fintype.sum_unique, Nat.cast_add]
  congr 1
  exact congrArg (fun count : ℕ => (count : ℤ)) (linear_graph_sink_new_cost weight incoming)

theorem linear_graph_sink_input_indexing {ι : Type w} [Fintype V] :
    Statements.LinearGraphSinkInputIndexing (R := R) (V := V) (ι := ι) := by
  intro weight incoming hnonzero input
  let inputMap : ι → {vertex // vertex ∈ linearGraphInputs (linearGraphSinkWeights weight incoming)} := fun i =>
    ⟨Sum.inl (input i).val, (linear_graph_sink_input weight incoming _).mpr (input i).property⟩
  have hinjective : Function.Injective inputMap := by
    intro i j he
    apply input.injective
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))
  have hsurjective : Function.Surjective inputMap := by
    rintro ⟨vertex, hsource⟩
    cases vertex with
    | inl vertex =>
      have hs := (linear_graph_sink_input weight incoming vertex).mp hsource
      obtain ⟨i, hi⟩ := input.surjective ⟨vertex, hs⟩
      refine ⟨i, ?_⟩
      apply Subtype.ext
      change Sum.inl (input i).val = Sum.inl vertex
      exact congrArg Sum.inl (congrArg Subtype.val hi)
    | inr o =>
      cases o
      exact (linear_graph_sink_not_input weight incoming hnonzero hsource).elim
  exact ⟨Equiv.ofBijective inputMap ⟨hinjective, hsurjective⟩, fun _ => rfl⟩

omit [CommRing R] in
theorem linear_graph_sink_form_recursion [Fintype V] {W : Type w} [AddCommGroup W] [Module ℝ W] :
    Statements.LinearGraphSinkFormRecursion (V := V) (W := W) := by
  classical
  intro weight incoming form hrec vertex hnotsource
  cases vertex with
  | inl vertex =>
    have horiginal : vertex ∉ linearGraphInputs weight :=
      fun hs => hnotsource ((linear_graph_sink_input weight incoming vertex).mpr hs)
    simpa [linearGraphSinkWeights, linearGraphSinkForms, Fintype.sum_sum_type] using hrec vertex horiginal
  | inr o => cases o; simp [linearGraphSinkWeights, linearGraphSinkForms, Fintype.sum_sum_type]

end MachineProofs.Arithmetic.Proofs
