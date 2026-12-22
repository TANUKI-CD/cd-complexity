module

public import specs.«2609.11588».PackedReconstruction
public import proofs.«2609.11588».SharpScalarImaginary
public import proofs.«2609.11588».PackedNonrecursive

/-! Proofs of the full-coordinate reconstruction specified in
`specs/2609.11588/PackedReconstruction.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem scalar_vector_packing_inverse : Statements.ScalarVectorPackingInverse (R := R) := by
  intro n
  constructor
  · intro x
    funext i
    by_cases hi : i = (fun _ => false) <;> simp [packScalarVector, unpackScalarVector, scalarVectorFullIndex, hi]
  · intro x
    funext o
    cases o with
    | inl o => cases o; simp [packScalarVector, unpackScalarVector, scalarVectorFullIndex]
    | inr i => simp [packScalarVector, unpackScalarVector, scalarVectorFullIndex, i.property]

theorem reconstruction_nonunit_pairing : Statements.ReconstructionNonunitPairing (R := R) := by
  intro μ n x y
  rw [nonunit_pairing μ n _ _ (by simp [realPart, imaginary_coordinate_formula])]
  apply Finset.sum_congr rfl
  intro i _
  simp [imaginary_coordinate_formula, i.property]

theorem sharp_reconstruction_bridge : Statements.SharpReconstructionBridge (R := R) := by
  intro μ n x y z hz
  rw [reconstruction_nonunit_pairing]
  funext i
  by_cases hi : i = (fun _ => false)
  · subst i
    simp [unpackScalarVector, sharpScalarImaginaryValue, packScalarVector, scalarVectorFullIndex,
      scalar_coordinate_formula, imaginary_coordinate_formula, realPart] at hz ⊢
    exact hz
  · simp [unpackScalarVector, sharpScalarImaginaryValue, packScalarVector, scalarVectorFullIndex,
      scalar_coordinate_formula, imaginary_coordinate_formula, realPart, hi, mul_comm]

theorem packed_reconstruction_program_correct : Statements.PackedReconstructionProgramCorrect (R := R) := by
  intro μ half hh n pivot x y
  rw [packedReconstructionProgram, sharp_scalar_imaginary_program_correct]
  change unpackScalarVector n (sharpScalarImaginaryValue (fun i : NonunitIndex n => pairingWeights μ n i.val)
    (packScalarVector n x) (packScalarVector n y)
    (fun i => alternating μ half n (imaginaryPart x) (imaginaryPart y) i.val)) = _
  have him := alternating_is_imaginary μ half n (imaginaryPart x) (imaginaryPart y)
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)
  rw [sharp_reconstruction_bridge μ n x y _ ((imaginary_iff half hh n _).mp him)]
  have h := scalar_imaginary_product μ half hh n (realPart x) (realPart y) (imaginaryPart x) (imaginaryPart y)
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)
  rw [← scalar_imaginary_split n x, ← scalar_imaginary_split n y] at h
  exact h.symm

theorem packed_reconstruction_program_resources : Statements.PackedReconstructionProgramResources (R := R) := by
  intro μ n pivot
  have h := sharp_scalar_imaginary_program_resources pivot (fun i => pairingWeights μ n i.val)
  have hp : 0 < 2 ^ n := pow_pos (by decide) n
  have hm := Nat.sub_add_cancel (show 1 ≤ 2 ^ n by omega)
  rw [nonunit_index_card] at h
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · rw [packedReconstructionProgram, h.1]
    omega
  · rw [packedReconstructionProgram, h.2.1]
    omega

end MachineProofs.CayleyDickson.Proofs
