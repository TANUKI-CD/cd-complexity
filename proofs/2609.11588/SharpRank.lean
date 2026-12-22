module

public import specs.«2609.11588».SharpRank
public import proofs.«2609.11588».SharpArithmetic

/-! Proofs of the sharp source-hypothesis rank corollary specified
in `specs/2609.11588/SharpRank.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem sharp_bilinear_source_bound : Statements.SharpBilinearSourceBound (R := R) (S := S) := by
  intro model unit β hβ formula μ ρ π htwo hμ hρ hπ n hn
  obtain ⟨data, _hunit, _hβ, _hformula, _hμ, _hρ, _hπ, hc, hcounts, _hspace⟩ :=
    sharp_arithmetic_source_evaluation model unit β hβ formula μ ρ π htwo hμ hρ hπ
  obtain ⟨f, hf⟩ := multiplication_bilinear_map μ n
  let p := sharpPreparedMultiplication model data n
  have hCompute : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change p.run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact (hc n).1 input
  have h := separated_program_bilinear_rank p f (hc n).2 hCompute
  have hm := (hcounts n hn).1
  rw [(weight_prepared_counts μ n (packedMultiplicationProgram model data n)).1] at hm
  have hcount : p.variableProducts = (generalProductBound β n).toNat := by
    change (weightPreparedProgram data.kernel.parameter n (packedMultiplicationProgram model data n)).variableProducts = _
    rw [weight_prepared_program_eq]
    simpa using congrArg Int.toNat hm
  rw [hcount] at h
  simpa only [hf] using h

theorem sharp_one_bilinear_source_bound : Statements.SharpOneBilinearSourceBound (R := R) (S := S) := by
  intro model unit β hβ formula μ ρ π₀ π₁ htwo hμ hρ n hn hπ
  by_cases hn2 : 2 ≤ n
  · obtain ⟨data, _hunit, _hβ, _hformula, _hμ, _hρ, hc, hs, hM, _hA, _hE⟩ :=
      sharp_one_arithmetic_source_evaluation model unit β hβ formula μ ρ π₀ π₁ htwo hμ hρ n (by omega) hπ
    obtain ⟨f, hf⟩ := multiplication_bilinear_map μ n
    let p := sharpPreparedOneMultiplication model data n
    have hCompute : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
      intro input
      change p.run input = f (fun i => input (false, i)) (fun i => input (true, i))
      rw [hf]
      exact hc input
    have h := separated_program_bilinear_rank p f hs hCompute
    rw [(weight_prepared_counts μ n (packedOneMultiplicationProgram model data n)).1] at hM
    have hcount : p.variableProducts = (oneCallProductBound β n).toNat := by
      change (weightPreparedProgram data.kernel.parameter n (packedOneMultiplicationProgram model data n)).variableProducts = _
      rw [weight_prepared_program_eq]
      simpa using congrArg Int.toNat hM
    rw [hcount] at h
    simpa only [hf] using h
  · have he : n = 1 := by omega
    subst n
    rw [one_call_product_bound_one]
    obtain ⟨half, _inv, hh, _hp⟩ := choose_kernel_parameters μ ρ htwo hμ hρ
    exact packed_multiplication_bilinear_rank_one μ half hh

end MachineProofs.CayleyDickson.Proofs
