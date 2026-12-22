module

public import specs.«2609.11588».RootArithmetic
public import proofs.«2609.11588».KernelProgram

/-! Proofs of the root-stage programs specified in
`specs/2609.11588/RootArithmetic.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem root_residual_sparse_correct (μ : ℕ → R) : Statements.RootResidualSparseCorrect μ := by
  intro n x y
  funext i
  simp only [rootResidualSparse, sparseKeys, Finset.sum_map_toList, Finset.sum_filter,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, rootRow, rootWeight, rootLeft, rootRight]
  rw [show rootResidual μ n x y i =
      (if i = (fun _ => false) then realPart x * realPart y - pairing μ n (imaginaryPart x) (imaginaryPart y) else 0) +
      realPart x * imaginaryPart y i + realPart y * imaginaryPart x i by
    simp only [rootResidual, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scalar_coordinate_formula]]
  rw [pairing_weight_formula]
  simp only [realPart, ← imaginary_mask_apply]
  by_cases hi : i = (fun _ => false)
  · simp [hi, imaginaryMask, mul_comm, mul_assoc]
    rw [sub_eq_add_neg]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = (fun _ => false) <;> simp [hj]
  · simp [hi, Ne.symm hi, imaginaryMask, mul_comm, mul_left_comm]

theorem root_residual_program_correct (μ : ℕ → R) : Statements.RootResidualProgramCorrect μ := by
  intro n
  have h := bilinear_sparse_program_correct (rootRow n) id (rootWeight μ n) (rootLeft n) (rootRight n)
  have hc : Fintype.card (RootTerm n) = 4 * 2 ^ n := by simp [RootTerm]
  have ho : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  refine ⟨?_, h.2.1, h.2.2.1.trans ?_, h.2.2.2.1.trans hc, h.2.2.2.2.trans ?_⟩
  · intro input
    refine (h.1 input).trans ?_
    change rootResidualSparse μ n (fun i => input (false, i)) (fun i => input (true, i)) = _
    exact root_residual_sparse_correct μ n _ _
  · rw [hc]; ring
  · rw [hc, ho]; ring

theorem imaginary_inclusion_map_apply : Statements.ImaginaryInclusionMapApply (R := R) (S := S) := by
  intro model n x j
  rw [imaginaryInclusionMap, sparse_linear_map_apply]
  simp only [sparseKeys, Finset.sum_map_toList, Finset.sum_filter]
  simp

theorem imaginary_inclusion_decode : Statements.ImaginaryInclusionDecode (R := R) (S := S) := by
  intro model n x
  funext i
  change coefficientDecode model (fun h => imaginaryInclusionMap model n x (i, h)) = _
  have he : (fun h => imaginaryInclusionMap model n x (i, h)) = coefficientInclude model (imaginaryPart x i) := by
    funext h
    rw [imaginary_inclusion_map_apply, ← imaginary_mask_apply]
    dsimp [imaginaryInclusionWeight, coefficientInclude]
    ring
  rw [he, decode_include]
  rw [imaginary_coordinate_formula, imaginary_coordinate_formula]
  by_cases hi : i = (fun _ => false) <;> simp [hi, mapCoefficients]

theorem imaginary_inclusion_program_correct : Statements.ImaginaryInclusionProgramCorrect (R := R) (S := S) := by
  intro model n
  have h := sparse_program_correct (id : (Bool × CoefficientIndex model n) → _)
    (fun j => (j.1, j.2.1)) (fun j => imaginaryInclusionWeight model n j.2)
  have hc : Fintype.card (Bool × CoefficientIndex model n) = 2 * 2 ^ n * model.dimension := by
    simp [CoefficientIndex, Nat.mul_assoc]
  refine ⟨?_, h.2.1.trans ?_, h.2.2.1, h.2.2.2.trans ?_⟩
  · intro input
    funext j
    unfold imaginaryInclusionProgram
    rw [congrFun (h.1 input) j]
    dsimp only
    rw [imaginary_inclusion_map_apply]
    simp only [sparseKeys, Finset.sum_map_toList, Finset.sum_filter]
    simp
  · rw [hc]; ring
  · rw [hc]; ring

theorem root_recovery_program_correct : Statements.RootRecoveryProgramCorrect (R := R) (S := S) := by
  intro model π n
  have h := sparse_program_correct (rootRecoveryRow model n) id (rootRecoveryWeight model π n)
  have hc : Fintype.card ((Fin n → Bool) ⊕ CoefficientIndex model n) = 2 ^ n + 2 ^ n * model.dimension := by
    simp [CoefficientIndex]
  have ho : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  refine ⟨?_, h.2.1.trans ?_, h.2.2.1, h.2.2.2.trans ?_⟩
  · intro input
    funext i
    unfold rootRecoveryProgram
    rw [congrFun (h.1 input) i]
    simp only [sparseKeys, Finset.sum_map_toList, Finset.sum_filter, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [rootRecoveryRow, rootRecoveryWeight, Sum.elim_inl, Sum.elim_inr, id_eq, one_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp only [decodeArray]
    rw [← projection_decode]
    simp only [coefficientProjection]
    congr 1
    rw [Finset.sum_comm]
    change (∑ h : Fin model.dimension, ∑ j : Fin n → Bool,
      if j = i then π (model.generator h) * input (.inr (j, h)) else 0) = _
    simp [mul_comm]
  · rw [hc]; ring
  · rw [hc, ho]; ring

end MachineProofs.CayleyDickson.Proofs
