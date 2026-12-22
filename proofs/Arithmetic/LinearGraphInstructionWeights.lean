module

public import specs.Arithmetic.LinearGraphInstructionWeights
public import proofs.Arithmetic.LinearGraphSink

/-! Proofs of the source instruction coefficients and costs
in `specs/Arithmetic/LinearGraphInstructionWeights.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v w
variable {V : Type v}

theorem linear_graph_unary_support [Fintype V] : Statements.LinearGraphUnarySupport (V := V) := by
  classical
  intro source scalar hscalar
  ext vertex
  simp only [linearGraphIncomingSupport, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases he : vertex = source <;> simp [linearGraphUnaryIncoming, he, hscalar]

theorem linear_graph_unary_sum [Fintype V] {W : Type w} [AddCommGroup W] [Module ℝ W] :
    Statements.LinearGraphUnarySum (V := V) (W := W) := by
  classical
  intro source scalar form
  simp [linearGraphUnaryIncoming, ite_smul]

theorem linear_graph_binary_support [Fintype V] : Statements.LinearGraphBinarySupport (V := V) := by
  classical
  intro left right a b vertex hv
  have hnonzero := (Finset.mem_filter.mp hv).2
  by_cases hl : vertex = left
  · simp [hl]
  · by_cases hr : vertex = right
    · simp [hr]
    · simp [linearGraphBinaryIncoming, hl, hr] at hnonzero

theorem linear_graph_binary_cost [Fintype V] : Statements.LinearGraphBinaryCost (V := V) := by
  classical
  intro left right a b
  have hc := Finset.card_le_card (linear_graph_binary_support left right a b)
  by_cases he : left = right
  · subst left
    simp at hc
    omega
  · simp [he] at hc
    omega

theorem linear_graph_binary_sum [Fintype V] {W : Type w} [AddCommGroup W] [Module ℝ W] :
    Statements.LinearGraphBinarySum (V := V) (W := W) := by
  classical
  intro left right a b form
  simp only [linearGraphBinaryIncoming, add_smul, Finset.sum_add_distrib]
  simp [ite_smul]

theorem linear_graph_binary_nonzero : Statements.LinearGraphBinaryNonzero (V := V) := by
  classical
  intro left right a b hdistinct ha
  exact ⟨left, by simpa [linearGraphBinaryIncoming, hdistinct] using ha⟩

theorem linear_graph_binary_same_parent : Statements.LinearGraphBinarySameParent (V := V) := by
  classical
  intro source a b
  funext vertex
  by_cases he : vertex = source <;> simp [linearGraphBinaryIncoming, linearGraphUnaryIncoming, he]

end MachineProofs.Arithmetic.Proofs
