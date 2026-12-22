module

public import specs.Arithmetic.LinearGraphPathSums
public import proofs.Arithmetic.LinearGraphPaths

/-! Proofs of the source finite weighted-path transpose
identities in `specs/Arithmetic/LinearGraphPathSums.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} [CommRing R] {V : Type v} [Fintype V]

omit [CommRing R] in
theorem linear_graph_path_reverse_involution : Statements.LinearGraphPathReverseInvolution (V := V) := by
  intro path
  rcases path with ⟨length, vertices⟩
  simp [linearGraphPathReverse, linear_path_reverse_involution]

theorem linear_graph_path_reverse_membership : Statements.LinearGraphPathReverseMembership (R := R) (V := V) := by
  classical
  intro weight start finish path
  have he := linear_path_reverse_endpoints path.1.val path.2
  simp [linearGraphPaths, linearGraphPathReverse, linear_path_reverse_validity,
    he.1, he.2, and_assoc, and_comm]

theorem linear_graph_path_coefficient_transpose : Statements.LinearGraphPathCoefficientTranspose (R := R) (V := V) := by
  classical
  intro weight start finish
  unfold linearGraphPathCoefficient
  apply Finset.sum_bij (fun path _ => linearGraphPathReverse path)
  · intro path hp
    exact (linear_graph_path_reverse_membership (Function.swap weight) finish start path).mpr hp
  · intro p hp q hq he
    have h := congrArg linearGraphPathReverse he
    simpa only [linear_graph_path_reverse_involution] using h
  · intro path hp
    exact ⟨linearGraphPathReverse path, (linear_graph_path_reverse_membership weight start finish path).mpr hp,
      linear_graph_path_reverse_involution path⟩
  · intro path hp
    exact (linear_path_reverse_weight (Function.swap weight) path.1.val path.2).symm

theorem linear_graph_path_matrix_transpose {ι : Type w} {ο : Type z} :
    Statements.LinearGraphPathMatrixTranspose (R := R) (V := V) (ι := ι) (ο := ο) := by
  intro weight input output
  funext i j
  exact linear_graph_path_coefficient_transpose weight (input i) (output j)

end MachineProofs.Arithmetic.Proofs
