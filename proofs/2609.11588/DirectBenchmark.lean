module

public import specs.«2609.11588».DirectBenchmark
public import proofs.LoopAlgebras.Decomposition
public import proofs.Arithmetic.EfficientMatrices
public import proofs.Arithmetic.ProductResources
public import proofs.Arithmetic.FinePools

/-! Proofs of the actual direct benchmark specified in
`specs/2609.11588/DirectBenchmark.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem direct_product_coordinates : Statements.DirectProductCoordinates (R := R) := by
  intro n x y
  rw [LoopAlgebras.Proofs.standard_product_convolution]
  funext k
  simp [LoopAlgebras.twistedProduct, LoopAlgebras.Proofs.xor_solve, mul_comm]

theorem direct_basis_reconstruction_counts : Statements.DirectBasisReconstructionCounts (R := R) := by
  intro n
  have hcard : Fintype.card (LoopAlgebras.Index n) = 2 ^ n := by simp [LoopAlgebras.Index]
  have hc := efficient_matrix_program_correct (R := R) (fun _ : Fin n => false) (fun k i => (k, i))
    (fun k i => LoopAlgebras.signCoefficient R (LoopAlgebras.twist n i (LoopAlgebras.xorIndex i k)))
  have hm : (directBasisReconstruction (R := R) n).variableProducts = 0 := hc.2.2.1
  have ha : (directBasisReconstruction (R := R) n).additions = (2 ^ n) ^ 2 - 2 ^ n := by
    simpa only [directBasisReconstruction, hcard, Nat.mul_sub_left_distrib, mul_one, pow_two] using hc.2.2.2.1
  have he : (directBasisReconstruction (R := R) n).fineFixedScalarProducts = 0 := by
    apply fine_free_pool_program
    apply fine_matrix_pool_free
    intro k i
    cases LoopAlgebras.twist n i (LoopAlgebras.xorIndex i k) <;>
      simp only [LoopAlgebras.signCoefficient, Bool.false_eq_true, ite_false, ite_true]
    · exact fine_scalar_values.2.1
    · exact fine_scalar_values.2.2.1
  have ht := (fine_program_counts (directBasisReconstruction (R := R) n)).1
  refine ⟨hm, ha, he, by omega, ?_⟩
  simpa only [directBasisReconstruction, hcard, pow_two, two_mul, Nat.add_assoc] using hc.2.2.2.2.2

theorem direct_multiplication_program_correct : Statements.DirectMultiplicationProgramCorrect (R := R) := by
  intro n input
  have hp := product_program_correct (directBasisReconstruction (R := R) n) (directBasisLeft n) (directBasisRight n)
  change (productProgram (directBasisReconstruction (R := R) n) (directBasisLeft n) (directBasisRight n)).run input = _
  apply (hp.1 input).trans
  have hc := efficient_matrix_program_correct (R := R) (fun _ : Fin n => false) (fun k i => (k, i))
    (fun k i => LoopAlgebras.signCoefficient R (LoopAlgebras.twist n i (LoopAlgebras.xorIndex i k)))
  have hrec := hc.1 (fun t : DirectBasisTerm n => input (false, directBasisLeft n t) * input (true, directBasisRight n t))
  simp only [directBasisLeft, directBasisRight] at hrec
  exact hrec.trans (direct_product_coordinates n (fun i => input (false, i)) (fun i => input (true, i))).symm

theorem direct_multiplication_program_counts : Statements.DirectMultiplicationProgramCounts (R := R) := by
  intro n
  have hcard : Fintype.card (LoopAlgebras.Index n) = 2 ^ n := by simp [LoopAlgebras.Index]
  have hc := direct_basis_reconstruction_counts (R := R) n
  have hp := product_program_correct (directBasisReconstruction (R := R) n) (directBasisLeft n) (directBasisRight n)
  have hl := product_program_linear_counts (directBasisReconstruction (R := R) n) (directBasisLeft n) (directBasisRight n)
  have hf := product_program_fine_counts (directBasisReconstruction (R := R) n) (directBasisLeft n) (directBasisRight n)
  have hk : Fintype.card (DirectBasisTerm n) = (2 ^ n) ^ 2 := by
    simp only [DirectBasisTerm, Fintype.card_prod, hcard, pow_two]
  have hm : (directMultiplicationProgram (R := R) n).variableProducts = (2 ^ n) ^ 2 := by
    simpa only [directMultiplicationProgram, hk, hc.1, Nat.add_zero] using hp.2.2.2.1
  have ha : (directMultiplicationProgram (R := R) n).additions = (2 ^ n) ^ 2 - 2 ^ n := hl.1.trans hc.2.1
  have he : (directMultiplicationProgram (R := R) n).fineFixedScalarProducts = 0 := hf.1.trans hc.2.2.1
  refine ⟨hm, ha, he, ?_, ?_⟩
  · have ht : (directMultiplicationProgram (R := R) n).fineCost =
        (2 ^ n) ^ 2 + ((2 ^ n) ^ 2 - 2 ^ n) := by
      simpa only [directMultiplicationProgram, hk, hc.2.2.2.1] using hf.2
    have hpos : 0 < 2 ^ n := pow_pos (by decide) n
    have hs : 2 ^ n ≤ (2 ^ n) ^ 2 := by nlinarith
    omega
  · calc
      (directMultiplicationProgram (R := R) n).auxiliaryStorage =
          (directBasisReconstruction (R := R) n).auxiliaryStorage +
            Fintype.card (DirectBasisTerm n) + Fintype.card (LoopAlgebras.Index n) + 1 := hp.2.2.2.2
      _ = 2 * (2 ^ n) ^ 2 + 3 * 2 ^ n + 2 := by rw [hc.2.2.2.2, hk, hcard]; ring

theorem direct_multiplication_program_separated : Statements.DirectMultiplicationProgramSeparated (R := R) := by
  intro n
  exact (product_program_correct (directBasisReconstruction (R := R) n)
    (directBasisLeft n) (directBasisRight n)).2.1 (direct_basis_reconstruction_counts n).1

theorem direct_benchmark_recurrences : Statements.DirectBenchmarkRecurrences (R := R) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (direct_multiplication_program_counts (R := R) 0).1
  · simpa using (direct_multiplication_program_counts (R := R) 0).2.1
  · intro n
    have hc := direct_multiplication_program_counts (R := R) n
    have hd := direct_multiplication_program_counts (R := R) (n + 1)
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    constructor
    · rw [hd.1, hc.1, hpow]
      ring
    · rw [hd.2.1, hc.2.1, hpow]
      have hpos : 0 < 2 ^ n := pow_pos (by decide) n
      have hs : 2 ^ n ≤ (2 ^ n) ^ 2 := by nlinarith
      have ht := Nat.sub_add_cancel hs
      have hu : 2 ^ n * 2 ≤ (2 ^ n * 2) ^ 2 := by nlinarith
      have hv := Nat.sub_add_cancel hu
      nlinarith

end MachineProofs.CayleyDickson.Proofs
