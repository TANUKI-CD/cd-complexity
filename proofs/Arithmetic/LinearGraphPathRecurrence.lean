module

public import specs.Arithmetic.LinearGraphPathRecurrence
public import proofs.Arithmetic.LinearGraphPathAppend

/-! Proofs of the source path decomposition and coefficient
recurrence in `specs/Arithmetic/LinearGraphPathRecurrence.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

theorem linear_graph_empty_path_membership : Statements.LinearGraphEmptyPathMembership (R := R) (V := V) := by
  classical
  intro weight vertex start finish
  simp only [linearGraphPaths, Finset.mem_filter, Finset.mem_univ, true_and]
  change (linearPathValid weight 0 (fun _ => vertex) ∧ vertex = start ∧ vertex = finish) ↔ _
  simp [linearPathValid]

omit [CommRing R] in
theorem linear_graph_empty_path_characterization : Statements.LinearGraphEmptyPathCharacterization (V := V) := by
  rintro ⟨⟨length, hbound⟩, vertices⟩ start hzero hstart
  change length = 0 at hzero
  subst length
  have he : vertices = fun _ => start := by
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hlt : i.val < 1 := i.isLt
      change i.val = 0
      omega
    simpa only [hi] using hstart
  subst vertices
  rfl

theorem linear_graph_zero_path_set : Statements.LinearGraphZeroPathSet (R := R) (V := V) := by
  classical
  intro weight start finish
  ext path
  by_cases he : start = finish
  · simp only [he, ite_true, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hzero⟩
      exact linear_graph_empty_path_characterization path finish hzero (Finset.mem_filter.mp hp).2.2.1
    · rintro rfl
      exact ⟨(linear_graph_empty_path_membership weight finish finish finish).mpr ⟨rfl, rfl⟩, rfl⟩
  · simp only [he, ite_false, Finset.notMem_empty, iff_false, Finset.mem_filter]
    rintro ⟨hp, hzero⟩
    have hpath := (Finset.mem_filter.mp hp).2
    have hpzero := linear_graph_empty_path_characterization path start hzero hpath.2.1
    subst path
    exact he hpath.2.2

theorem linear_graph_extension_sum : Statements.LinearGraphExtensionSum (R := R) (V := V) := by
  classical
  intro weight start finish
  unfold linearGraphPathExtensions
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro middle hm
  unfold linearGraphPathCoefficient
  rw [Finset.sum_mul]
  change (∑ path : LinearGraphPathData V,
    if path ∈ linearGraphPaths weight start middle ∧ weight middle finish ≠ 0 then
      linearPathWeight weight path.1.val path.2 * weight middle finish else 0) =
    ∑ path ∈ linearGraphPaths weight start middle,
      linearPathWeight weight path.1.val path.2 * weight middle finish
  rw [← Finset.sum_filter]
  unfold linearGraphPaths
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro path hp
  by_cases hpath : linearPathValid weight path.1.val path.2 ∧
    path.2 0 = start ∧ path.2 (Fin.last path.1.val) = middle
  · by_cases hedge : weight middle finish = 0 <;> simp [hpath, hedge]
  · simp [hpath]

theorem linear_graph_positive_path_sum : Statements.LinearGraphPositivePathSum (R := R) (V := V) := by
  classical
  intro weight hacyclic start finish
  have hparts : ∀ candidate ∈ linearGraphPathExtensions weight start finish,
      candidate.2 ∈ linearGraphPaths weight start candidate.1 ∧ weight candidate.1 finish ≠ 0 := by
    intro candidate hc
    exact (Finset.mem_filter.mp hc).2
  have hbound : ∀ candidate ∈ linearGraphPathExtensions weight start finish,
      candidate.2.1.val + 1 < Fintype.card V := by
    intro candidate hc
    have hp := (Finset.mem_filter.mp (hparts candidate hc).1).2
    apply linear_graph_path_append_bound weight hacyclic candidate.2 finish hp.1
    rw [hp.2.2]
    exact (hparts candidate hc).2
  have hsum :
      (∑ candidate ∈ linearGraphPathExtensions weight start finish,
        linearPathWeight weight candidate.2.1.val candidate.2.2 * weight candidate.1 finish) =
      ∑ path ∈ (linearGraphPaths weight start finish).filter (fun path => 0 < path.1.val),
        linearPathWeight weight path.1.val path.2 := by
    apply Finset.sum_bij (fun candidate hc => linearGraphPathAppend candidate.2 finish (hbound candidate hc))
    · intro candidate hc
      apply Finset.mem_filter.mpr
      exact ⟨linear_graph_path_append_membership weight start candidate.1 finish candidate.2
        (hbound candidate hc) (hparts candidate hc).1 (hparts candidate hc).2, Nat.succ_pos _⟩
    · intro candidate hc other ho he
      have hp := congrArg linearGraphPathPrefix he
      simp only [linear_graph_path_prefix_append] at hp
      have hend : candidate.1 = other.1 := by
        have hlast := congrArg (fun path : LinearGraphPathData V => path.2 (Fin.last path.1.val)) hp
        have hcend := (Finset.mem_filter.mp (hparts candidate hc).1).2.2.2
        have hoend := (Finset.mem_filter.mp (hparts other ho).1).2.2.2
        exact hcend.symm.trans (hlast.trans hoend)
      exact Prod.ext hend hp
    · intro path hp
      have hpositive := (Finset.mem_filter.mp hp).2
      have hmem := (Finset.mem_filter.mp hp).1
      let prefixPath := linearGraphPathPrefix path
      let middle := prefixPath.2 (Fin.last prefixPath.1.val)
      have hprefix := linear_graph_path_prefix_membership weight start finish path hpositive hmem
      have hc : (middle, prefixPath) ∈ linearGraphPathExtensions weight start finish := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprefix⟩
      refine ⟨(middle, prefixPath), hc, ?_⟩
      have he := linear_graph_path_append_prefix path hpositive (hbound (middle, prefixPath) hc)
      have hlast := (Finset.mem_filter.mp hmem).2.2.2
      rw [hlast] at he
      exact he
    · intro candidate hc
      have hlast := (Finset.mem_filter.mp (hparts candidate hc).1).2.2.2
      change linearPathWeight weight candidate.2.1.val candidate.2.2 * weight candidate.1 finish =
        linearPathWeight weight (candidate.2.1.val + 1) (Fin.snoc candidate.2.2 finish)
      rw [linear_path_append_weight, hlast]
  rw [← hsum]
  exact linear_graph_extension_sum weight start finish

theorem linear_graph_path_coefficient_recurrence : Statements.LinearGraphPathCoefficientRecurrence (R := R) (V := V) := by
  classical
  intro weight hacyclic start finish
  have hzero :
      (∑ path ∈ (linearGraphPaths weight start finish).filter (fun path => path.1.val = 0),
        linearPathWeight weight path.1.val path.2) = if start = finish then 1 else 0 := by
    rw [linear_graph_zero_path_set]
    split <;> simp [linearGraphEmptyPath, linearPathWeight]
  have hsplit : linearGraphPathCoefficient weight start finish =
      (∑ path ∈ (linearGraphPaths weight start finish).filter (fun path => path.1.val = 0),
        linearPathWeight weight path.1.val path.2) +
      ∑ path ∈ (linearGraphPaths weight start finish).filter (fun path => 0 < path.1.val),
        linearPathWeight weight path.1.val path.2 := by
    unfold linearGraphPathCoefficient
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro path hp
    by_cases hzero : path.1.val = 0
    · simp [hzero]
    · simp [hzero, Nat.pos_of_ne_zero hzero]
  rw [hsplit, hzero, linear_graph_positive_path_sum weight hacyclic]

end MachineProofs.Arithmetic.Proofs
