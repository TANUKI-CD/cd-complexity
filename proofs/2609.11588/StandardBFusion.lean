module

public import specs.«2609.11588».StandardBFusion
public import proofs.«2609.11588».StandardBFine
public import proofs.Arithmetic.ComplexFusion

/-! Proofs of the actual standard complex nonrecursive evaluator
specified in `specs/2609.11588/StandardBFusion.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe v
variable {κ : Type v}

theorem standard_b_complex_fusion [Fintype κ] :
    Statements.StandardBComplexFusion (κ := κ) := by
  intro x y o
  dsimp only
  have hre (f : κ → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
    map_sum Complex.reAddGroupHom f Finset.univ
  have him (f : κ → ℂ) : (∑ i, f i).im = ∑ i, (f i).im :=
    map_sum Complex.imAddGroupHom f Finset.univ
  rcases o with i | (u | i)
  all_goals
    apply Complex.ext <;>
      simp [sharpBValue, standardBComplexMode, complexFusionReconstructionValue,
        Complex.mul_re, Complex.mul_im, hre, him, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, mul_add, add_mul] <;> ring

theorem standard_b_prepared_calls_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardBPreparedCallsCorrect (κ := κ) := by
  intro pivot input
  have h := compose_program_correct (complexFusionPreparationProgram ℝ (SharpBIndex κ))
    (batchProgram (standardBProgram (R := ℝ) pivot) 3) input
  change (standardBPreparedCalls pivot).run input =
    (batchProgram (standardBProgram (R := ℝ) pivot) 3).run
      ((complexFusionPreparationProgram ℝ (SharpBIndex κ)).run input) at h
  rw [complex_fusion_preparation_correct, batch_program_correct] at h
  rw [h]
  funext ⟨mode, i⟩
  exact congrFun (standard_b_program_correct pivot _) i

theorem standard_b_prepared_calls_counts [Fintype κ] [DecidableEq κ] :
    Statements.StandardBPreparedCallsCounts (κ := κ) := by
  intro pivot
  have hmpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨pivot⟩
  have hq : Fintype.card (SharpBIndex κ) = 2 * Fintype.card κ + 1 := by
    simp only [SharpBIndex, Fintype.card_sum, Fintype.card_unit]
    omega
  have hr := standard_b_program_counts (R := ℝ) pivot
  have hp := complex_fusion_preparation_counts (R := ℝ) (ι := SharpBIndex κ)
  have hb := batch_program_counts (standardBProgram (R := ℝ) pivot) 3
  have hbf := fine_batch_program_counts (standardBProgram (R := ℝ) pivot) 3
  have hc := compose_program_counts (complexFusionPreparationProgram ℝ (SharpBIndex κ))
    (batchProgram (standardBProgram (R := ℝ) pivot) 3)
  have hf := fine_compose_program_counts (complexFusionPreparationProgram ℝ (SharpBIndex κ))
    (batchProgram (standardBProgram (R := ℝ) pivot) 3)
  have hm : (standardBPreparedCalls pivot).variableProducts = 18 * Fintype.card κ := by
    change (composeProgram _ _).variableProducts = _
    rw [hc.2.1, hp.1, hb.2.1, hr.1]
    omega
  have ha : (standardBPreparedCalls pivot).additions = 16 * Fintype.card κ - 1 := by
    change (composeProgram _ _).additions = _
    rw [hc.2.2.1, hp.2.1, hb.2.2.1, hr.2.1, hq]
    omega
  have he : (standardBPreparedCalls pivot).fineFixedScalarProducts = 0 := by
    change (composeProgram _ _).fineFixedScalarProducts = _
    rw [hf.2, hp.2.2.1, hbf.2, hr.2.2.1]
  have ht := fine_program_counts (standardBPreparedCalls pivot)
  refine ⟨hm, ha, he, by omega, ?_⟩
  calc
    (standardBPreparedCalls pivot).auxiliaryStorage =
        (complexFusionPreparationProgram ℝ (SharpBIndex κ)).auxiliaryStorage +
        (batchProgram (standardBProgram (R := ℝ) pivot) 3).auxiliaryStorage +
        Fintype.card (Bool × (Fin 3 × SharpBIndex κ)) + Fintype.card (Fin 3 × SharpBIndex κ) + 2 := hc.2.2.2.2
    _ = 38 * Fintype.card κ + 24 := by
      rw [hp.2.2.2.2, hb.2.2.2.2, hr.2.2.2.2]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hq]
      omega

theorem standard_complex_b_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexBProgramCorrect (κ := κ) := by
  intro pivot input
  have h := compose_program_correct (standardBPreparedCalls pivot)
    (complexFusionReconstructionProgram ℝ (SharpBIndex κ)) input
  change (standardComplexBProgram pivot).run input =
    (complexFusionReconstructionProgram ℝ (SharpBIndex κ)).run
      ((standardBPreparedCalls pivot).run input) at h
  rw [standard_b_prepared_calls_correct, complex_fusion_reconstruction_correct] at h
  exact h

theorem standard_complex_b_program_complex [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexBProgramComplex (κ := κ) := by
  intro pivot input i
  rw [standard_complex_b_program_correct]
  have h := standard_b_complex_fusion (standardBComplexOperand input false)
    (standardBComplexOperand input true) i
  exact h.symm

theorem standard_complex_b_program_counts [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexBProgramCounts (κ := κ) := by
  intro pivot
  have hmpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨pivot⟩
  have hq : Fintype.card (SharpBIndex κ) = 2 * Fintype.card κ + 1 := by
    simp only [SharpBIndex, Fintype.card_sum, Fintype.card_unit]
    omega
  have hp := standard_b_prepared_calls_counts pivot
  have hr := complex_fusion_reconstruction_counts (R := ℝ) (ι := SharpBIndex κ)
  have hc := compose_program_counts (standardBPreparedCalls pivot)
    (complexFusionReconstructionProgram ℝ (SharpBIndex κ))
  have hf := fine_compose_program_counts (standardBPreparedCalls pivot)
    (complexFusionReconstructionProgram ℝ (SharpBIndex κ))
  have hm : (standardComplexBProgram pivot).variableProducts = 18 * Fintype.card κ := by
    change (composeProgram _ _).variableProducts = _
    rw [hc.2.1, hp.1, hr.1, Nat.add_zero]
  have ha : (standardComplexBProgram pivot).additions = 22 * Fintype.card κ + 2 := by
    change (composeProgram _ _).additions = _
    rw [hc.2.2.1, hp.2.1, hr.2.1, hq]
    omega
  have he : (standardComplexBProgram pivot).fineFixedScalarProducts = 0 := by
    change (composeProgram _ _).fineFixedScalarProducts = _
    rw [hf.2, hp.2.2.1, hr.2.2.1]
  have ht := fine_program_counts (standardComplexBProgram pivot)
  refine ⟨hm, ha, he, by omega, ?_⟩
  calc
    (standardComplexBProgram pivot).auxiliaryStorage =
        (standardBPreparedCalls pivot).auxiliaryStorage +
        (complexFusionReconstructionProgram ℝ (SharpBIndex κ)).auxiliaryStorage +
        Fintype.card (Fin 3 × SharpBIndex κ) + Fintype.card (SharpBIndex κ × Bool) + 2 := hc.2.2.2.2
    _ = 54 * Fintype.card κ + 34 := by
      rw [hp.2.2.2.2, hr.2.2.2.2]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hq]
      omega

theorem standard_complex_b_program_separated [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexBProgramSeparated (κ := κ) := by
  intro pivot
  have hb := batch_program_separated (standardBProgram (R := ℝ) pivot)
    (standard_b_program_separated pivot) 3
  have hp := compose_separated_pre_linear (complexFusionPreparationProgram ℝ (SharpBIndex κ))
    (batchProgram (standardBProgram (R := ℝ) pivot) 3)
    complexFusionPreparationMap complexFusionPreparationMap
    complex_fusion_preparation_counts.1 hb complex_fusion_preparation_linear
  exact compose_separated_post_linear (standardBPreparedCalls pivot)
    (complexFusionReconstructionProgram ℝ (SharpBIndex κ)) hp complex_fusion_reconstruction_counts.1

end MachineProofs.CayleyDickson.Proofs
