module

public import specs.Arithmetic.LinearGraphPathAppend
public import proofs.Arithmetic.LinearGraphPathSums

/-! Proofs of the source last-edge path decomposition in
`specs/Arithmetic/LinearGraphPathAppend.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

omit [Fintype V] in
theorem linear_path_append_validity : Statements.LinearPathAppendValidity (R := R) (V := V) := by
  intro weight n vertices finish
  constructor
  · intro h
    constructor
    · intro i
      simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using h i.castSucc
    · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using h (Fin.last n)
  · rintro ⟨hprefix, hlast⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using hlast
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hprefix j

omit [Fintype V] in
theorem linear_path_append_weight : Statements.LinearPathAppendWeight (R := R) (V := V) := by
  intro weight n vertices finish
  unfold linearPathWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

theorem linear_graph_path_append_bound : Statements.LinearGraphPathAppendBound (R := R) (V := V) := by
  intro weight hacyclic path finish hvalid hedge
  have hp := (linear_path_append_validity weight path.1.val path.2 finish).mpr ⟨hvalid, hedge⟩
  have hc := linear_path_length_bound weight hacyclic (path.1.val + 1) (Fin.snoc path.2 finish) hp
  omega

theorem linear_graph_path_append_membership : Statements.LinearGraphPathAppendMembership (R := R) (V := V) := by
  classical
  intro weight start middle finish path hbound hp hedge
  have hpath : linearPathValid weight path.1.val path.2 ∧
      path.2 0 = start ∧ path.2 (Fin.last path.1.val) = middle := (Finset.mem_filter.mp hp).2
  have hvalid := (linear_path_append_validity weight path.1.val path.2 finish).mpr
    ⟨hpath.1, by rw [hpath.2.2]; exact hedge⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hvalid, ?_, ?_⟩
  · change Fin.snoc (α := fun _ => V) path.2 finish
      ((0 : Fin (path.1.val + 1)).castSucc) = start
    rw [Fin.snoc_castSucc]
    exact hpath.2.1
  · simp only [linearGraphPathAppend, Fin.snoc_last]

theorem linear_graph_path_prefix_membership : Statements.LinearGraphPathPrefixMembership (R := R) (V := V) := by
  classical
  intro weight start finish path hpositive hp
  rcases path with ⟨⟨length, hbound⟩, vertices⟩
  cases length with
  | zero => simp at hpositive
  | succ n =>
    have hpath : linearPathValid weight (n + 1) vertices ∧
        vertices 0 = start ∧ vertices (Fin.last (n + 1)) = finish := (Finset.mem_filter.mp hp).2
    have hsplit := (linear_path_append_validity weight n (Fin.init vertices) (vertices (Fin.last (n + 1)))).mp
      (by simpa only [Fin.snoc_init_self] using hpath.1)
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hsplit.1, ?_, rfl⟩
      exact hpath.2.1
    · simpa only [linearGraphPathPrefix, hpath.2.2] using hsplit.2

omit [CommRing R] in
theorem linear_graph_path_prefix_append : Statements.LinearGraphPathPrefixAppend (V := V) := by
  rintro ⟨⟨length, hlength⟩, vertices⟩ finish hbound
  simp [linearGraphPathPrefix, linearGraphPathAppend]

omit [CommRing R] in
theorem linear_graph_path_append_prefix : Statements.LinearGraphPathAppendPrefix (V := V) := by
  rintro ⟨⟨length, hlength⟩, vertices⟩ hpositive hbound
  cases length with
  | zero => simp at hpositive
  | succ n => simp [linearGraphPathPrefix, linearGraphPathAppend, Fin.snoc_init_self]

omit [CommRing R] in
theorem linear_graph_path_prefix_length : Statements.LinearGraphPathPrefixLength (V := V) := by
  rintro ⟨⟨length, hlength⟩, vertices⟩ hpositive
  cases length with
  | zero => simp at hpositive
  | succ n => rfl

end MachineProofs.Arithmetic.Proofs
