module

public import specs.Arithmetic.LinearGraphOutputNormalization
public import proofs.Arithmetic.LinearGraphLeafCopies
public import proofs.Arithmetic.LinearGraphMatrixPrograms

/-! Proofs of the source output normalization and transpose
bound in `specs/Arithmetic/LinearGraphOutputNormalization.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V] {ο : Type w} [Fintype ο]

theorem linear_graph_leaf_copy_source_coefficient [Nontrivial R] :
    Statements.LinearGraphLeafCopySourceCoefficient (R := R) (V := V) (ο := ο) := by
  classical
  intro weight selected hacyclic source o hsource
  let initial : V → R := fun vertex => if vertex = source then 1 else 0
  have hdelta (vertex : V ⊕ ο) : Sum.elim initial (fun _ => 0) vertex =
      if vertex = Sum.inl source then 1 else 0 := by
    cases vertex <;> simp [initial]
  have hcopiedSource := (linear_graph_leaf_copy_input weight selected source).mpr hsource
  have heval := linear_graph_leaf_copy_evaluation weight selected initial (linearGraphPathValue weight initial)
    (linear_graph_path_value_evaluation weight hacyclic initial)
  have he := linear_graph_evaluation_path_formula (linearGraphLeafCopyWeights weight selected)
    (linear_graph_leaf_copy_acyclic weight selected hacyclic) _ _ heval (.inr o)
  change linearGraphPathValue weight initial (selected o) =
    linearGraphPathValue (linearGraphLeafCopyWeights weight selected) (Sum.elim initial (fun _ => 0)) (.inr o) at he
  simpa [linearGraphPathValue, hdelta, initial, mul_ite, hsource, hcopiedSource] using he.symm

theorem linear_graph_leaf_copy_input_indexing {ι : Type z} [Nontrivial R] :
    Statements.LinearGraphLeafCopyInputIndexing (R := R) (V := V) (ο := ο) (ι := ι) := by
  intro weight selected input
  let inputMap : ι → {vertex // vertex ∈ linearGraphInputs (linearGraphLeafCopyWeights weight selected)} := fun i =>
    ⟨Sum.inl (input i).val, (linear_graph_leaf_copy_input weight selected _).mpr (input i).property⟩
  have hinjective : Function.Injective inputMap := by
    intro i j he
    apply input.injective
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))
  have hsurjective : Function.Surjective inputMap := by
    rintro ⟨vertex, hsource⟩
    cases vertex with
    | inl vertex =>
      have hs := (linear_graph_leaf_copy_input weight selected vertex).mp hsource
      obtain ⟨i, hi⟩ := input.surjective ⟨vertex, hs⟩
      refine ⟨i, ?_⟩
      apply Subtype.ext
      change Sum.inl (input i).val = Sum.inl vertex
      exact congrArg Sum.inl (congrArg Subtype.val hi)
    | inr o => exact ((linear_graph_leaf_copy_leaf weight selected o).2 hsource).elim
  exact ⟨Equiv.ofBijective inputMap ⟨hinjective, hsurjective⟩, fun _ => rfl⟩

theorem linear_graph_leaf_copy_matrix {ι : Type z} [Nontrivial R] :
    Statements.LinearGraphLeafCopyMatrix (R := R) (V := V) (ο := ο) (ι := ι) := by
  intro weight selected hacyclic input hsource
  funext o i
  exact linear_graph_leaf_copy_source_coefficient weight selected hacyclic (input i) o (hsource i)

theorem linear_graph_normalize_outputs {ι : Type z} [Nontrivial R] :
    Statements.LinearGraphNormalizeOutputs (R := R) (V := V) (ο := ο) (ι := ι) := by
  classical
  intro weight hacyclic input selected hused
  let copied := linearGraphLeafCopyWeights weight selected
  obtain ⟨copiedInput, hcopiedInput⟩ := linear_graph_leaf_copy_input_indexing weight selected input
  have husedCopy (i : ι) : ∃ o : ο, linearGraphPathCoefficient copied (copiedInput i).val (.inr o) ≠ 0 := by
    obtain ⟨o, ho⟩ := hused i
    refine ⟨o, ?_⟩
    rw [hcopiedInput i]
    exact fun he => ho ((linear_graph_leaf_copy_source_coefficient weight selected hacyclic _ o
      (input i).property).symm.trans he)
  have hmatrix : linearGraphPathMatrix copied (fun i => (copiedInput i).val) Sum.inr =
      linearGraphPathMatrix weight (fun i => (input i).val) selected := by
    funext o i
    change linearGraphPathCoefficient copied (copiedInput i).val (.inr o) = _
    rw [hcopiedInput i]
    exact linear_graph_leaf_copy_source_coefficient weight selected hacyclic _ o (input i).property
  obtain ⟨input', output', hac, hi, ho, hm, hcost, hscalar⟩ := linear_graph_prune_outputs copied
    (linear_graph_leaf_copy_acyclic weight selected hacyclic) copiedInput Sum.inr Sum.inr_injective
    (fun o => (linear_graph_leaf_copy_leaf weight selected o).1) husedCopy
  refine ⟨input', output', hac, (fun i => (hi i).trans (hcopiedInput i)), ho, hm.trans hmatrix, ?_, ?_⟩
  · simpa only [copied, linear_graph_leaf_copy_additions] using hcost
  · simpa only [copied, linear_graph_leaf_copy_scalar_products] using hscalar

omit [CommRing R] in
theorem linear_graph_normalized_transpose_minimum_bound {ι : Type z} [Fintype ι] :
    Statements.LinearGraphNormalizedTransposeMinimumBound (V := V) (ο := ο) (ι := ι) := by
  intro weight hacyclic input selected hused
  obtain ⟨input', output', hac, hi, ho, hmatrix, hcost, hscalar⟩ :=
    linear_graph_normalize_outputs weight hacyclic input selected hused
  have hbound := linear_graph_transpose_matrix_minimum_bound _ hac input' output' _ hmatrix
  linarith

end MachineProofs.Arithmetic.Proofs
