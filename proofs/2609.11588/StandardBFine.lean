module

public import specs.«2609.11588».StandardBFine
public import proofs.«2609.11588».SharpNonrecursive
public import proofs.Arithmetic.FinePools

/-! Proofs of the standard actual nonrecursive fine counts in
`specs/2609.11588/StandardBFine.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} [CommRing R] {κ : Type v}

theorem sharp_dot_free_pool [Fintype κ] [DecidableEq κ] :
    Statements.SharpDotFreePool (R := R) (κ := κ) := by
  intro pivot weights h
  exact fine_matrix_pool_free pivot sharpDotRead (fun _ => weights) (fun _ i => h i)

theorem sharp_b_free_pool [Fintype κ] [DecidableEq κ] :
    Statements.SharpBFreePool (R := R) (κ := κ) := by
  intro pivot μ weights hμ hw c
  let p := sharpDotProgram pivot weights
  have hp : ∀ j, fineScalarCost (p.constants j) = 0 := sharp_dot_free_pool pivot weights hw
  change fineScalarCost (sharpBConstants p μ ((Fintype.equivFin (SharpBPool p)).symm c)) = 0
  cases he : (Fintype.equivFin (SharpBPool p)).symm c with
  | inl u => exact hμ
  | inr j => exact fine_call_pool_free p hp j

theorem standard_b_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardBProgramCorrect (R := R) (κ := κ) := by
  intro pivot
  exact sharp_b_program_correct pivot (-1) (fun _ => 1)

theorem standard_b_program_counts [Fintype κ] [DecidableEq κ] :
    Statements.StandardBProgramCounts (R := R) (κ := κ) := by
  intro pivot
  have hc := sharp_b_program_counts pivot (-1 : R) (fun _ : κ => 1)
  have he : (standardBProgram (R := R) pivot).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (sharp_b_free_pool pivot (-1) (fun _ => 1)
      fine_scalar_values.2.2.1 (fun _ => fine_scalar_values.2.1))
  have hp := fine_program_counts (standardBProgram (R := R) pivot)
  have hmpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨pivot⟩
  refine ⟨hc.1, hc.2.1, he, ?_, hc.2.2.2.2⟩
  have hm : (standardBProgram (R := R) pivot).variableProducts = 6 * Fintype.card κ := hc.1
  have ha : (standardBProgram (R := R) pivot).additions = 4 * Fintype.card κ - 1 := hc.2.1
  omega

theorem standard_b_program_separated [Fintype κ] [DecidableEq κ] :
    Statements.StandardBProgramSeparated (R := R) (κ := κ) := by
  intro pivot
  exact sharp_b_program_separated pivot (-1) (fun _ => 1)

end MachineProofs.CayleyDickson.Proofs
