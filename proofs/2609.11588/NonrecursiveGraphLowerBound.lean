module

public import specs.«2609.11588».NonrecursiveGraphLowerBound
public import proofs.Arithmetic.FusionGraphLowerBound
public import proofs.«2609.11588».NonrecursiveOutputMatrix

/-! Proofs of the source graph-model lower bounds in
`specs/2609.11588/NonrecursiveGraphLowerBound.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic

universe v w
variable {κ : Type v} [Fintype κ] [DecidableEq κ] {V : Type w} [Fintype V]

theorem sharp_b_graph_output_addition_lower_bound :
    Statements.SharpBGraphOutputAdditionLowerBound (κ := κ) (V := V) := by
  intro pivot weight hacyclic input output hmatrix
  have h := Arithmetic.Proofs.fusion_graph_output_addition_lower_bound
    sharpBOutputRow sharpBOutputSign (sharp_b_output_rows_surjective pivot)
      (fun t => (sharp_b_output_signs t).1) weight hacyclic input output hmatrix
  simpa only [Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc] using h

theorem sharp_b_fused_graph_addition_lower_bound :
    Statements.SharpBFusedGraphAdditionLowerBound (κ := κ) (V := V) := by
  intro pivot leftValues rightValues leftCount rightCount hl hr hleft hright
    weight hacyclic input output hmatrix
  have hinput := sharp_b_fused_input_lower_bound pivot leftValues rightValues leftCount rightCount hl hr hleft hright
  have houtput := sharp_b_graph_output_addition_lower_bound pivot weight hacyclic input output hmatrix
  have hc : ((2 * (2 * Fintype.card κ + 1) : ℕ) : ℤ) ≤ (leftCount + rightCount : ℕ) :=
    Int.ofNat_le.mpr hinput
  push_cast at hc houtput ⊢
  linarith

end MachineProofs.CayleyDickson.Proofs
