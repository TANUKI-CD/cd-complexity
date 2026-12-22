module

public import specs.«2609.11588».CariowSource
public import proofs.«2609.11588».CariowBenchmark

/-! Proofs of the original-source matrix and procedure correspondence
specified in `specs/2609.11588/CariowSource.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open LoopAlgebras LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem cariow_right_matrix_product : Statements.CariowRightMatrixProduct (R := R) := by
  intro n x y
  rw [direct_product_coordinates]
  funext k
  simp only [Matrix.mulVec, dotProduct, cariowRightMatrix]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cariow_toeplitz_matrix_product : Statements.CariowToeplitzMatrixProduct (R := R) := by
  intro n x y
  rw [xor_product_single]
  funext k
  simp only [Matrix.mulVec, dotProduct, cariowToeplitzMatrix]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem cariow_sparse_matrix_product : Statements.CariowSparseMatrixProduct (R := R) := by
  intro n x y
  funext k
  simp [Matrix.mulVec, dotProduct, cariowSparseMatrix, mul_comm]

theorem cariow_hadamard_matrix_product : Statements.CariowHadamardMatrixProduct (R := R) := by
  intro n x
  let H : Coordinates R n →ₗ[R] Coordinates R n :=
    { toFun := hadamard n
      map_add' := hadamard_add n
      map_smul' := hadamard_smul n }
  have hsum : ∑ i : Index n, x i • Pi.single i (1 : R) = x := by
    funext k
    simp [Pi.single_apply, smul_eq_mul]
  calc
    (cariowHadamardMatrix n).mulVec x =
        ∑ i : Index n, x i • hadamard n (Pi.single i 1) := by
      funext k
      simp [Matrix.mulVec, dotProduct, cariowHadamardMatrix, smul_eq_mul, mul_comm]
    _ = H (∑ i : Index n, x i • Pi.single i 1) := by
      simp only [_root_.map_sum, H.map_smul]
      rfl
    _ = hadamard n x := by rw [hsum]; rfl

theorem cariow_sign_matrix_involution : Statements.CariowSignMatrixInvolution (R := R) := by
  intro n
  simp only [cariowSignMatrix, Matrix.diagonal_mul_diagonal]
  have h : (fun k : Index n => cariowOutputSign (R := R) n k * cariowOutputSign n k) =
      fun _ => 1 := by
    funext k
    by_cases hk : k = indexZero n <;> simp [cariowOutputSign, hk]
  rw [h]
  rfl

theorem cariow_signed_matrix_decomposition : Statements.CariowSignedMatrixDecomposition (R := R) := by
  intro n y
  ext k i
  rw [cariowSignMatrix, Matrix.diagonal_mul]
  change cariowOutputSign n k *
      (signCoefficient R (twist n i (xorIndex i k)) * y (xorIndex i k)) =
    y (xorIndex i k) - (2 : R) *
      (if i ∈ cariowCorrectionSet n k then y (xorIndex i k) else 0)
  rw [cariow_correction_coefficient]
  by_cases hk : k = indexZero n
  · subst k
    by_cases hi : i ∈ cariowCorrectionSet n (indexZero n) <;>
      simp [cariowOutputSign, hi]
    ring
  · by_cases hi : i ∈ cariowCorrectionSet n k <;>
      simp [cariowOutputSign, hk, hi]
    ring

theorem cariow_right_matrix_factorization : Statements.CariowRightMatrixFactorization (R := R) := by
  intro n y
  rw [← cariow_signed_matrix_decomposition, ← Matrix.mul_assoc, cariow_sign_matrix_involution,
    one_mul]

theorem cariow_source_normalization : Statements.CariowSourceNormalization (R := R) := by
  intro half n x y
  have h : coordinateProduct n (hadamard n x) ((half ^ n) • hadamard n y) =
      (half ^ n) • coordinateProduct n (hadamard n x) (hadamard n y) := by
    funext k
    simp only [coordinateProduct, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, hadamard_smul]
  rfl

theorem cariow_toeplitz_hadamard_factorization :
    Statements.CariowToeplitzHadamardFactorization (R := R) := by
  intro half hh n y
  apply Matrix.mulVec_injective
  funext x
  simp only [← Matrix.mulVec_mulVec, cariow_hadamard_matrix_product,
    cariow_toeplitz_matrix_product]
  have h : (Matrix.diagonal ((half ^ n) • hadamard n y)).mulVec (hadamard n x) =
      coordinateProduct n (hadamard n x) ((half ^ n) • hadamard n y) := by
    funext k
    simp only [Matrix.mulVec_diagonal, coordinateProduct]
    exact mul_comm _ _
  rw [h, cariow_source_normalization, hadamard_product_correct half hh]

theorem cariow_source_matrix_factorization : Statements.CariowSourceMatrixFactorization (R := R) := by
  intro half hh n y
  rw [← cariow_toeplitz_hadamard_factorization half hh n y]
  exact cariow_right_matrix_factorization n y

theorem cariow_source_product_correct : Statements.CariowSourceProductCorrect (R := R) := by
  intro half hh n x y
  rw [cariowSourceProduct, cariow_source_normalization, hadamard_product_correct half hh,
    cariow_sparse_matrix_product, cariow_corrected_convolution]
  funext k
  simp [cariowSignMatrix, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

theorem cariow_program_source_product : Statements.CariowProgramSourceProduct (R := R) := by
  intro half hh n input
  rw [cariow_multiplication_program_correct half hh n input]
  exact (cariow_source_product_correct half hh n
    (fun i => input (false, i)) (fun i => input (true, i))).symm

theorem cariow_published_arithmetic_counts : Statements.CariowPublishedArithmeticCounts := by
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hc := cariow_correction_total_closed n hn1
  have ha : ((cariowMultiplicationProgram (1 / 2 : ℝ) n).additions : ℤ) =
      3 * (n : ℤ) * 2 ^ n + Fintype.card (CariowCorrectionTerm n) := by
    exact_mod_cast (cariow_multiplication_program_counts n hn1).2.1
  refine ⟨(cariow_benchmark_counts n hn).1, ?_, (cariow_benchmark_counts n hn).2.2.1⟩
  omega

theorem cariow_published_dimension_256 : Statements.CariowPublishedDimension256 := by
  have hm := (cariow_benchmark_counts 8 (by omega)).1
  have ha := (cariow_benchmark_counts 8 (by omega)).2.1
  norm_num at hm ha
  exact ⟨hm, ha, by omega, by omega, by omega⟩

end MachineProofs.CayleyDickson.Proofs
