module

public import proofs.«2609.11588».RootProgram

/-! Proof of the main counted multiplication theorem specified in
`specs/2609.11588/Main.lean`, using the concrete expanded program. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem quasilinear_multiplication [Module.Finite R S] :
    Statements.QuasilinearMultiplication (R := R) S := by
  intro μ htwo hμ hext
  obtain ⟨ρ, π, hρ, hπ⟩ := hext
  obtain ⟨model⟩ := coefficient_model_exists (R := R) (S := S)
  obtain ⟨half, ρinv, hh, hparam⟩ := choose_kernel_parameters μ ρ htwo hμ hρ
  refine ⟨kernelTimeConstant model + 14 + 6 * model.dimension,
    kernelStorageConstant model + 27 + 11 * model.dimension, ?_⟩
  intro n hn
  refine ⟨multiplicationProgram model μ (algebraMap R S half) ρ ρinv π n,
    multiplication_program_correct model μ half ρ ρinv π hh hparam hπ n, ?_⟩
  exact multiplication_program_resources model μ (algebraMap R S half) ρ ρinv π n hn

end MachineProofs.CayleyDickson.Proofs
