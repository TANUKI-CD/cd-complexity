import CDComplexity.TheoremB
import CDComplexity.Parameters
import CDComplexity.Walsh.Linear
import CDComplexity.CubeArithmetic
import CDComplexity.TheoremC
import CDComplexity.Cube.SharedRank
import CDComplexity.Cube.ExactSelection
import CDComplexity.TheoremD
import CDComplexity.Border.Linear
import CDComplexity.Loops
import CDComplexity.Shared
import CDComplexity.Consequences.Rank
import CDComplexity.Consequences.LinearCost
import Lean.Util.CollectAxioms

/-!
# Draft results with the Walsh lower estimate as an explicit hypothesis

Theorem A for J products uses the joint linear-circuit estimate at batch size J.
The single-product statements, the two limits and the two little-o results
only require the case J = 1. Theorems B, C and D are independent of this input.
Import `CDComplexity` to supply the estimate from its proof.
-/

-- Fail the build if a main proof uses a placeholder or an additional axiom.
open CDComplexity in
run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for result in [
    ``fourier_upper, ``walshLinearCost_spec, ``walsh_linear_upper, ``walsh_ring,
    ``walsh_direct_sum_of_fourier, ``theoremA_of_walsh, ``theoremA_of_fourier, ``transferConstant_pos,
    ``theoremA_of_walsh_algebra, ``parameter_lower_of_walsh,
    ``fixed_multiplier_lower_of_walsh, ``batch_lower_of_fourier,
    ``cd_arith_lower_of_walsh, ``loop_arith_lower_of_walsh,
    ``theoremB, ``cube_arithmetic_all, ``Clifford.shared_multiplier, ``theoremC,
    ``cube_rank_all, ``Cube.selection_bound, ``Cube.shared_matrix_rank,
    ``Cube.uniform_copies, ``formalRank_add, ``formalRank_linear,
    ``formalRank_minor, ``formalRank_restriction,
    ``mirror_rank_bound, ``cdRank_lower, ``theoremD, ``theoremD_field, ``theoremD_real,
    ``theoremD_mirrors, ``theoremD_mirrors_field, ``theoremD_mirrors_real,
    ``loop_rank_bound, ``loop_formal, ``loop_field, ``loop_real,
    ``cd_exponent_of_walsh, ``loop_exponent_of_walsh,
    ``cd_rank_small_of_walsh, ``loop_rank_small_of_walsh,
    ``linear_cost_required, ``program_cost_split, ``linear_gates_of_walsh,
    ``mirror_sublog, ``linear_rank_iff] do
    for ax in ← Lean.collectAxioms result do
      unless standard.contains ax do
        throwError "{result} depends on the unexpected axiom {ax}"
