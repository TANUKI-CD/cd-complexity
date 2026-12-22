module

public import specs.«2609.11588».PackedFusion
public import proofs.«2609.11588».SharpFusion
public import proofs.«2609.11588».PackedNonrecursive

/-! Proofs of the tower-coordinate fusion evaluator specified in
`specs/2609.11588/PackedFusion.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem decode_pack_coefficient_sharp : Statements.DecodePackCoefficientSharp (R := R) (S := S) := by
  intro model n input
  rfl

theorem decode_unpack_coefficient_sharp : Statements.DecodeUnpackCoefficientSharp (R := R) (S := S) := by
  intro model n input
  funext i
  cases hi : sharpBReadIndex n i with
  | none =>
    simp [decodeArray, unpackCoefficientSharp, unpackSharp, hi]
    exact (coefficientDecode model).map_zero
  | some j => simp [decodeArray, unpackCoefficientSharp, unpackSharp, hi]

theorem pack_unpack_coefficient_sharp : Statements.PackUnpackCoefficientSharp (R := R) (S := S) := by
  intro model n input
  ext j
  simp [packCoefficientSharp, unpackCoefficientSharp, sharp_b_read_full_index]

theorem imaginary_coefficient_sharp : Statements.ImaginaryCoefficientSharp (R := R) (S := S) := by
  intro model half hh n input him
  rw [decode_unpack_coefficient_sharp, decode_pack_coefficient_sharp]
  apply imaginary_unpack_pack_sharp (algebraMap R S half) _ n _ him
  simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap R S) hh

theorem packed_fusion_program_correct : Statements.PackedFusionProgramCorrect (R := R) (S := S) := by
  intro model β hβ formula μ n pivot input
  simp_rw [decode_unpack_coefficient_sharp]
  rw [packedFusionProgram, sharp_fusion_program_correct]
  have hw : (fun i : NonunitIndex n => algebraMap R S (pairingWeights μ n i.val)) =
      (fun i : NonunitIndex n => pairingWeights (fun k => algebraMap R S (μ k)) n i.val) := by
    funext i
    exact congrFun (map_pairing_weights (algebraMap R S) μ n) i.val
  rw [hw]
  exact packed_nonrecursive_bridge (fun k => algebraMap R S (μ k)) n _ _

theorem packed_fusion_program_resources : Statements.PackedFusionProgramResources (R := R) (S := S) := by
  intro model β hβ formula μ n pivot
  have h := sharp_fusion_program_resources model β hβ formula pivot (μ (n + 1)) (fun i => pairingWeights μ n i.val)
  have hs := sharp_fusion_program_storage_bound model β hβ formula pivot (μ (n + 1)) (fun i => pairingWeights μ n i.val)
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · simpa only [packedFusionProgram, nonunit_index_card] using h.2.1
  · simpa only [packedFusionProgram, nonunit_index_card] using h.2.2.1
  · simpa only [packedFusionProgram, nonunit_index_card] using h.2.2.2.1
  · simpa only [packedFusionProgram, nonunit_index_card] using hs

theorem coefficient_nonrecursive_source_evaluation : Statements.CoefficientNonrecursiveSourceEvaluation (R := R) (S := S) := by
  intro model β hβ formula μ n hn
  obtain ⟨pivot⟩ := nonunit_index_nonempty n hn
  have h := packed_fusion_program_resources model β hβ formula μ n pivot
  exact ⟨packedFusionProgram model β hβ formula μ n pivot, packed_fusion_program_correct model β hβ formula μ n pivot,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end MachineProofs.CayleyDickson.Proofs
