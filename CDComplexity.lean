import CDComplexity.Conditional
import CDComplexity.Fourier
import CDComplexity.Consequences
import Lean.Util.CollectAxioms

/-!
# Arithmetic complexity and tensor rank for Cayley–Dickson multiplication

Entry point for the Lean proofs of the December 2026 manuscript.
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
    ``cd_rank_small, ``loop_rank_small, ``linear_gates] do
    for ax in ← Lean.collectAxioms result do
      unless standard.contains ax do
        throwError "{result} depends on the unexpected axiom {ax}"
