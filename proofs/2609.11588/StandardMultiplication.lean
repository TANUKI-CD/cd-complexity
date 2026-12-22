module

public import specs.«2609.11588».StandardMultiplication
public import proofs.«2609.11588».StandardRealKernel
public import proofs.«2609.11588».StandardReconstructionFine
public import proofs.«2609.11588».PackedMultiplication

/-! Proofs of the complete actual standard benchmark family
specified in `specs/2609.11588/StandardMultiplication.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem standard_multiplication_correct : Statements.StandardMultiplicationCorrect := by
  intro choices n
  rcases n with _ | (_ | n)
  · exact packed_multiplication_zero_correct.1
  · have h := packed_multiplication_one_correct (fun _ => (-1 : ℝ)) (1 / 2) choices.tower (by norm_num)
    rw [packedMultiplicationOne, standard_pairing_weights] at h
    exact h.1
  · intro input
    let N := n + 2
    let x : Coordinates ℝ N := fun i => input (false, i)
    let y : Coordinates ℝ N := fun i => input (true, i)
    let pivot := choices.tower.pivot (n + 1)
    let child := standardRealKernelProgram choices N
    let rootInput : Bool × NonunitIndex N → ℝ := fun j => input (j.1, j.2.val)
    have hk := standard_real_kernel_program_alternating choices N rootInput
    change insertNonunit N (child.run rootInput) = alternating (fun _ => (-1 : ℝ)) (1 / 2) N
      (insertNonunit N (restrictNonunit N x)) (insertNonunit N (restrictNonunit N y)) at hk
    rw [insert_restrict_nonunit, insert_restrict_nonunit] at hk
    have hz : child.run rootInput = fun i => alternating (fun _ => (-1 : ℝ)) (1 / 2) N
        (imaginaryPart x) (imaginaryPart y) i.val := by
      have h := congrArg (restrictNonunit N) hk
      rw [restrict_insert_nonunit] at h
      exact h
    have hrec := packed_reconstruction_program_correct (fun _ => (-1 : ℝ)) (1 / 2) (by norm_num) N pivot x y
    rw [packedReconstructionProgram, standard_pairing_weights, sharp_scalar_imaginary_program_correct] at hrec
    have hrun : (standardMultiplicationProgram choices N).run input = unpackScalarVector N
        ((sharpMultiplicationProgram pivot (fun _ => 1) child).run
          (fun j => input (j.1, scalarVectorFullIndex N j.2))) := by
      rw [standardMultiplicationProgram, select_program_correct]
      change (fun i => (sharpMultiplicationProgram pivot (fun _ => 1) child).run
        (fun j => input (j.1, scalarVectorFullIndex N j.2)) (scalarVectorReadIndex N i)) = _
      funext i
      by_cases hi : i = (fun _ => false) <;> simp [scalarVectorReadIndex, unpackScalarVector, hi]
    rw [hrun, sharp_multiplication_program_correct]
    change unpackScalarVector N (sharpScalarImaginaryValue (fun _ => 1) (packScalarVector N x) (packScalarVector N y)
      (child.run rootInput)) = _
    rw [hz]
    exact hrec

theorem standard_multiplication_overhead : Statements.StandardMultiplicationOverhead := by
  intro choices n hn
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 2 := ⟨n - 2, by omega⟩
  let pivot := choices.tower.pivot (j + 1)
  let child := standardRealKernelProgram choices (j + 2)
  have hc := sharp_multiplication_program_counts pivot (fun _ => 1) child
  have hf := standard_multiplication_fine pivot child
  have hs := select_program_counts (sharpMultiplicationProgram pivot (fun _ => 1) child)
    (scalarVectorFullIndex (j + 2)) (scalarVectorReadIndex (j + 2))
  have hsf := fine_select_program_counts (sharpMultiplicationProgram pivot (fun _ => 1) child)
    (scalarVectorFullIndex (j + 2)) (scalarVectorReadIndex (j + 2))
  have hp : 1 ≤ 2 ^ (j + 2) := by have h : 0 < 2 ^ (j + 2) := pow_pos (by decide) _; omega
  rw [nonunit_index_card] at hc hf
  refine ⟨hs.2.1.trans ?_, hs.2.2.1.trans ?_, hsf.2.trans hf.1, hsf.1.trans hf.2, ?_⟩
  · rw [hc.1]
    change child.variableProducts + (3 * (2 ^ (j + 2) - 1) + 1) =
      child.variableProducts + (3 * 2 ^ (j + 2) - 2)
    omega
  · rw [hc.2.1]
    change child.additions + 3 * (2 ^ (j + 2) - 1) = child.additions + (3 * 2 ^ (j + 2) - 3)
    omega
  · calc
      (standardMultiplicationProgram choices (j + 2)).auxiliaryStorage =
          (sharpMultiplicationProgram pivot (fun _ => 1) child).auxiliaryStorage +
          Fintype.card (SharpResidualIndex (NonunitIndex (j + 2))) + 1 := hs.2.2.2.2
      _ = (standardRealKernelProgram choices (j + 2)).auxiliaryStorage + 10 * (2 ^ (j + 2) - 1) + 12 := by
        rw [hc.2.2.2]
        simp only [SharpResidualIndex, Fintype.card_sum, Fintype.card_unit, nonunit_index_card]
        change child.auxiliaryStorage + 9 * (2 ^ (j + 2) - 1) + 10 + (1 + (2 ^ (j + 2) - 1)) + 1 =
          child.auxiliaryStorage + 10 * (2 ^ (j + 2) - 1) + 12
        omega

theorem standard_multiplication_small_counts : Statements.StandardMultiplicationSmallCounts := by
  intro choices
  have hcard : Fintype.card (NonunitIndex 1) = 1 := by rw [nonunit_index_card]; norm_num
  have hp := sharp_residual_program_resources (R := ℝ) (choices.tower.pivot 0) (fun _ => 1)
  have hpf := standard_residual_fine (R := ℝ) (choices.tower.pivot 0)
  rw [hcard] at hp hpf
  norm_num at hp hpf
  have hs := select_program_counts (sharpResidualProgram (R := ℝ) (choices.tower.pivot 0) (fun _ => 1))
    (scalarVectorFullIndex 1) (scalarVectorReadIndex 1)
  have hf := fine_select_program_counts (sharpResidualProgram (R := ℝ) (choices.tower.pivot 0) (fun _ => 1))
    (scalarVectorFullIndex 1) (scalarVectorReadIndex 1)
  have hroot := standard_real_kernel_small_counts choices
  have h2 := standard_multiplication_overhead choices 2 (by decide)
  rw [hroot.1, hroot.2.1, hroot.2.2.1, hroot.2.2.2.1, hroot.2.2.2.2.1] at h2
  norm_num at h2
  have h3 := standard_multiplication_overhead choices 3 (by decide)
  rw [hroot.2.2.2.2.2.1, hroot.2.2.2.2.2.2.1, hroot.2.2.2.2.2.2.2.1,
    hroot.2.2.2.2.2.2.2.2.1, hroot.2.2.2.2.2.2.2.2.2] at h3
  norm_num at h3
  refine ⟨hs.2.1.trans hp.2.1, hs.2.2.1.trans hp.2.2.1, hf.2.trans hpf.1, hf.1.trans hpf.2,
    ?_, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
  calc
    (standardMultiplicationProgram choices 1).auxiliaryStorage =
        (sharpResidualProgram (R := ℝ) (choices.tower.pivot 0) (fun _ => 1)).auxiliaryStorage +
        Fintype.card (SharpResidualIndex (NonunitIndex 1)) + 1 := hs.2.2.2.2
    _ = 15 := by rw [hp.2.2.2.2.2]; norm_num [SharpResidualIndex, hcard]

theorem standard_multiplication_storage : Statements.StandardMultiplicationStorage := by
  intro choices n
  rcases n with _ | (_ | n)
  · rw [show (standardMultiplicationProgram choices 0).auxiliaryStorage = 0 from
      packed_multiplication_zero_correct.2.2.2.2.1]
    norm_num
  · rw [(standard_multiplication_small_counts choices).2.2.2.2.1]
    norm_num
  · rw [(standard_multiplication_overhead choices (n + 2) (by omega)).2.2.2.2]
    change (standardRealKernelProgram choices (n + 2)).auxiliaryStorage + 10 * (2 ^ (n + 2) - 1) + 12 ≤ 82 * 2 ^ (n + 2)
    have h := standard_real_kernel_storage choices (n + 2)
    have hp : 0 < 2 ^ (n + 2) := pow_pos (by decide) _
    omega

end MachineProofs.CayleyDickson.Proofs
