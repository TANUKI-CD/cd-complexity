module

public import specs.Arithmetic.LinearFormGraphSteps
public import proofs.Arithmetic.LinearFormGraphs

/-! Proofs of the source trace-instruction conversion in
`specs/Arithmetic/LinearFormGraphSteps.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe v
variable {ι : Type v} [Fintype ι]

theorem linear_form_graph_preserves_realizes : Statements.LinearFormGraphPreservesRealizes (ι := ι) := by
  intro graph extended hretain values hvalues value hv
  rcases hvalues value hv with hzero | ⟨vertex, he⟩
  · exact Or.inl hzero
  · exact Or.inr (he ▸ hretain vertex)

theorem linear_form_graph_scale : Statements.LinearFormGraphScale (ι := ι) := by
  classical
  intro graph values scalar value hvalues hv
  by_cases hscalar : scalar = 0
  · refine ⟨graph, (linear_form_graph_realizes_append graph values _).mpr ⟨hvalues, ?_⟩, rfl⟩
    exact Or.inl (by simp [hscalar])
  · rcases hvalues value hv with hzero | ⟨vertex, hvertex⟩
    · refine ⟨graph, (linear_form_graph_realizes_append graph values _).mpr ⟨hvalues, ?_⟩, rfl⟩
      exact Or.inl (by simp [hzero])
    · have hnonzero : ∃ predecessor, linearGraphUnaryIncoming vertex scalar predecessor ≠ 0 :=
        ⟨vertex, by simpa [linearGraphUnaryIncoming] using hscalar⟩
      obtain ⟨extended, hcost, hretain, hnew⟩ :=
        linear_form_graph_sink graph (linearGraphUnaryIncoming vertex scalar) hnonzero
      have hsame : extended.additions = graph.additions := by
        rw [linear_graph_unary_support vertex scalar hscalar] at hcost
        simpa using hcost
      rw [linear_graph_unary_sum vertex scalar graph.form, hvertex] at hnew
      exact ⟨extended, (linear_form_graph_realizes_append extended values _).mpr
        ⟨linear_form_graph_preserves_realizes graph extended hretain values hvalues, Or.inr hnew⟩, hsame⟩

theorem linear_form_graph_add : Statements.LinearFormGraphAdd (ι := ι) := by
  classical
  intro graph values left right hvalues hl hr
  rcases hvalues left hl with hleftzero | ⟨leftVertex, hleft⟩
  · refine ⟨graph, (linear_form_graph_realizes_append graph values _).mpr ⟨hvalues, ?_⟩, by linarith⟩
    simpa [hleftzero] using hvalues right hr
  · rcases hvalues right hr with hrightzero | ⟨rightVertex, hright⟩
    · refine ⟨graph, (linear_form_graph_realizes_append graph values _).mpr ⟨hvalues, ?_⟩, by linarith⟩
      simpa [hrightzero] using hvalues left hl
    · have hnonzero : ∃ predecessor, linearGraphBinaryIncoming leftVertex rightVertex 1 1 predecessor ≠ 0 := by
        refine ⟨leftVertex, ?_⟩
        by_cases he : leftVertex = rightVertex <;> simp [linearGraphBinaryIncoming, he]
      obtain ⟨extended, hcost, hretain, hnew⟩ :=
        linear_form_graph_sink graph (linearGraphBinaryIncoming leftVertex rightVertex 1 1) hnonzero
      rw [linear_graph_binary_sum leftVertex rightVertex 1 1 graph.form, one_smul, one_smul, hleft, hright] at hnew
      refine ⟨extended, (linear_form_graph_realizes_append extended values _).mpr
        ⟨linear_form_graph_preserves_realizes graph extended hretain values hvalues, Or.inr hnew⟩, ?_⟩
      have hc : (((linearGraphIncomingSupport (linearGraphBinaryIncoming leftVertex rightVertex 1 1)).card - 1 : ℕ) : ℤ) ≤ 1 := by
        exact_mod_cast linear_graph_binary_cost leftVertex rightVertex 1 1
      rw [hcost]
      omega

theorem linear_form_graph_subtract : Statements.LinearFormGraphSubtract (ι := ι) := by
  classical
  intro graph values left right hvalues hl hr
  rcases hvalues left hl with hleftzero | ⟨leftVertex, hleft⟩
  · obtain ⟨extended, hnew, hcost⟩ := linear_form_graph_scale graph values (-1) right hvalues hr
    refine ⟨extended, ?_, by linarith⟩
    rw [neg_one_smul ℝ right] at hnew
    simpa [hleftzero] using hnew
  · rcases hvalues right hr with hrightzero | ⟨rightVertex, hright⟩
    · refine ⟨graph, (linear_form_graph_realizes_append graph values _).mpr ⟨hvalues, ?_⟩, by linarith⟩
      simpa [hrightzero] using hvalues left hl
    · by_cases he : leftVertex = rightVertex
      · refine ⟨graph, (linear_form_graph_realizes_append graph values _).mpr ⟨hvalues, Or.inl ?_⟩, by linarith⟩
        rw [← hleft, ← hright, he, sub_self]
      · have hnonzero := linear_graph_binary_nonzero leftVertex rightVertex 1 (-1) he one_ne_zero
        obtain ⟨extended, hcost, hretain, hnew⟩ :=
          linear_form_graph_sink graph (linearGraphBinaryIncoming leftVertex rightVertex 1 (-1)) hnonzero
        rw [linear_graph_binary_sum leftVertex rightVertex 1 (-1) graph.form,
          one_smul, neg_one_smul ℝ (graph.form rightVertex), hleft, hright] at hnew
        have hnew' : extended.Contains (left - right) := by simpa only [sub_eq_add_neg] using hnew
        refine ⟨extended, (linear_form_graph_realizes_append extended values _).mpr
          ⟨linear_form_graph_preserves_realizes graph extended hretain values hvalues, Or.inr hnew'⟩, ?_⟩
        have hc : (((linearGraphIncomingSupport (linearGraphBinaryIncoming leftVertex rightVertex 1 (-1))).card - 1 : ℕ) : ℤ) ≤ 1 := by
          exact_mod_cast linear_graph_binary_cost leftVertex rightVertex 1 (-1)
        rw [hcost]
        omega

end MachineProofs.Arithmetic.Proofs
