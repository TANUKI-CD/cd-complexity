import CDComplexity.Conditional
import CDComplexity.Fourier
import CDComplexity.Consequences
import CDComplexity.SmallPower.Adjacency
import CDComplexity.SmallPower.Mirror
import CDComplexity.Endpoint.Asymptotics
import CDComplexity.Endpoint.Equivalence
import CDComplexity.Endpoint.SameLevel
import CDComplexity.Endpoint.Programs
import CDComplexity.Endpoint.Characteristic
import CDComplexity.Endpoint.FiniteValues
import CDComplexity.Endpoint.Joint
import CDComplexity.Endpoint.JointValues
import CDComplexity.Endpoint.Triangular
import Lean.Util.CollectAxioms

/-!
# Arithmetic complexity and tensor rank for Cayley–Dickson multiplication

Entry point for the December 2026 manuscript and the sharp bounds over ℚ-algebras.
See CDComplexity/README.md for the proof guide and the precise
hypotheses of the main statements.
-/

-- Conditional checks the reductions and the independent results. Here we
-- also check the lower bound and each consequence supplied by its proof.
open CDComplexity in
run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for result in [
    ``fourier_lower, ``walsh_direct_sum, ``walsh_lower_single, ``theoremA, ``lowerConstant_pos,
    ``theoremA_over_field, ``parameter_lower,
    ``fixed_multiplier_lower, ``batch_lower, ``fixed_arith_lower,
    ``cd_arith_lower, ``loop_arith_lower, ``cd_exponent, ``loop_exponent,
    ``cube_arithmetic_pos, ``cube_arithmetic_all_pos, ``cube_map_arithmetic_pos,
    ``omega_arithmetic_pos, ``Triangular.walsh_cut,
    ``walsh_rational, ``theoremB_rational, ``arithmetic_theta_rational,
    ``cd_isTheta, ``loop_isTheta, ``cd_sharp_iff_walsh, ``loop_sharp_iff_walsh, ``sharp_iff_dyadic,
    ``walshArith_halves, ``Endpoint.walshArith_iff_program, ``arithmetic_vs_walsh,
    ``theoremB_height, ``arithmetic_large_characteristic,
    ``cd_arith_iff_prime, ``loop_arith_iff_prime,
    ``cd_arith_iff_pointwise, ``loop_arith_iff_pointwise, ``programs_theta,
    ``products_theta, ``parameter_theta, ``real_parameter_theta,
    ``products_iff_pointwise, ``parameter_iff_pointwise,
    ``cd_rank_small, ``loop_rank_small, ``linear_gates] do
    for ax in ← Lean.collectAxioms result do
      unless standard.contains ax do
        throwError "{result} depends on the unexpected axiom {ax}"
