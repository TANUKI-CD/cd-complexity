module

public import specs.«2609.11588».QuadraticTensorRanks
public import proofs.«2609.11588».QuadraticRanks
public import proofs.«2609.11588».TensorRank

/-! Proofs of the tensor-rank forms specified in
`specs/2609.11588/QuadraticTensorRanks.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v

theorem square_parameter_tensor_ranks (F : Type u) [Field F] :
    Statements.SquareParameterTensorRanks F := by
  intro μ hchar hμ hsq n hn
  exact (multiplication_tensor_rank_iff μ n _).mpr (square_parameter_ranks F μ hchar hμ hsq n hn)

theorem leaf_improved_tensor_rank (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] :
    Statements.LeafImprovedTensorRank F K := by
  intro ν θ hν hθ hdeg μ hchar hμ ι τ ρ hι hτ hρ n hn
  exact (multiplication_tensor_rank_iff μ n _).mpr
    (leaf_improved_bilinear_bound F K ν θ hν hθ hdeg μ hchar hμ ι τ ρ hι hτ hρ n hn)

theorem finite_field_leaf_improved_tensor_ranks (F : Type u) [Field F] [Finite F] :
    Statements.FiniteFieldLeafImprovedTensorRanks F := by
  intro hchar μ hμ n hn
  exact (multiplication_tensor_rank_iff μ n _).mpr (finite_field_leaf_improved_ranks F hchar μ hμ n hn)

theorem real_leaf_improved_tensor_ranks : Statements.RealLeafImprovedTensorRanks := by
  intro μ hμ n hn
  exact (multiplication_tensor_rank_iff μ n _).mpr ((parameterized_multiplication_ranks μ hμ).2.2.2 n hn)

end MachineProofs.CayleyDickson.Proofs
