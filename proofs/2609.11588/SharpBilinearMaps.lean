module

public import specs.«2609.11588».SharpBilinearMaps
public import proofs.«2609.11588».SharpNonrecursive
public import proofs.«2609.11588».SharpResidual
public import proofs.Arithmetic.Bilinear

/-! Proofs of the two local bilinear decompositions specified in
`specs/2609.11588/SharpBilinearMaps.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

theorem sharp_b_bilinear_map [Fintype κ] : Statements.SharpBBilinearMap (R := R) (κ := κ) := by
  intro μ weights
  refine ⟨LinearMap.mk₂ R (sharpBValue μ weights) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  all_goals
    intros a b c
    funext o
    rcases o with i | (_ | i)
    all_goals
      simp [sharpBValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, mul_sub,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  all_goals ring

theorem sharp_residual_bilinear_map [Fintype κ] : Statements.SharpResidualBilinearMap (R := R) (κ := κ) := by
  intro weights
  refine ⟨LinearMap.mk₂ R (sharpResidualValue weights) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  all_goals
    intros a b c
    funext o
    cases o
    all_goals
      simp [sharpResidualValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, mul_sub,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  all_goals ring

theorem sharp_b_product_rank [Fintype κ] [DecidableEq κ] :
    Statements.SharpBProductRank (R := R) (κ := κ) := by
  intro pivot μ weights
  obtain ⟨f, hf⟩ := sharp_b_bilinear_map μ weights
  have hc : (sharpBProgram pivot μ weights).Computes
      (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change (sharpBProgram pivot μ weights).run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact sharp_b_program_correct pivot μ weights input
  have h := separated_program_bilinear_rank _ f (sharp_b_program_separated pivot μ weights) hc
  rw [(sharp_b_program_counts pivot μ weights).1] at h
  simpa only [hf] using h

theorem sharp_residual_product_rank [Fintype κ] [DecidableEq κ] :
    Statements.SharpResidualProductRank (R := R) (κ := κ) := by
  intro pivot weights
  obtain ⟨f, hf⟩ := sharp_residual_bilinear_map weights
  have hc : (sharpResidualProgram pivot weights).Computes
      (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change (sharpResidualProgram pivot weights).run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact sharp_residual_program_correct pivot weights input
  have hp := sharp_residual_program_resources pivot weights
  have h := separated_program_bilinear_rank _ f hp.1 hc
  rw [hp.2.1] at h
  simpa only [hf] using h

end MachineProofs.CayleyDickson.Proofs
