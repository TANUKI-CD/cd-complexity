module

public import specs.«2609.11588».RankCoordinateMaps
public import proofs.«2609.11588».ComplexKernelRank
public import proofs.«2609.11588».SharpBilinearMaps

/-! Proofs of the rank-coordinate maps specified in
`specs/2609.11588/RankCoordinateMaps.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem rank_split_halves : Statements.RankSplitHalves (R := R) := by
  intro layout n x
  have hu := unpack_sharp_left_nonunit n (splitNonunit layout n x)
  have hs := unpack_sharp_right_imaginary_nonunit n (splitNonunit layout n x)
  rw [unpack_split_nonunit] at hu hs
  exact ⟨hu.symm, hs.symm⟩

theorem rank_real_child_decode : Statements.RankRealChildDecode (R := R) := by
  intro layout n ρ x
  change insertNonunit n (rankUpperPart layout n x + ρ • rankLowerPart layout n x) = _
  rw [(insertNonunit n).map_add, (insertNonunit n).map_smul,
    (rank_split_halves layout n x).1, (rank_split_halves layout n x).2]

omit [CommRing R] in
theorem rank_complex_child_decode : Statements.RankComplexChildDecode := by
  intro layout n ρ x
  change insertNonunit n ((fun i => algebraMap ℝ ℂ (rankUpperPart layout n x i)) +
    ρ • (fun i => algebraMap ℝ ℂ (rankLowerPart layout n x i))) = _
  rw [(insertNonunit (R := ℂ) n).map_add, (insertNonunit (R := ℂ) n).map_smul,
    ← map_insert_nonunit, ← map_insert_nonunit, (rank_split_halves layout n x).1,
    (rank_split_halves layout n x).2]

theorem rank_real_output_decode : Statements.RankRealOutputDecode (R := R) := by
  intro n a b z
  funext i
  cases hi : i 0 <;> simp [rankRealOutput, pair, hi]

omit [CommRing R] in
theorem rank_complex_output_decode : Statements.RankComplexOutputDecode := by
  intro n π₀ π₁ z
  funext i
  cases hi : i 0 <;> simp [rankComplexOutput, pair, hi, projectCoefficients]

theorem rank_two_call_output_sum : Statements.RankTwoCallOutputSum (R := R) := by
  intro n a c zPlus zMinus
  rw [rank_real_output_decode, rank_real_output_decode]
  funext i
  cases hi : i 0 <;> simp [pair, hi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem nonrecursive_imaginary_rank : Statements.NonrecursiveImaginaryRank (R := R) := by
  intro μ n hn
  obtain ⟨layout⟩ := packed_tower_layout_exists
  let pivot := Classical.choice (nonunit_index_nonempty n hn)
  have hb := sharp_b_product_rank pivot (μ (n + 1)) (fun i => pairingWeights μ n i.val)
  have h := bilinear_rank_linear_composition
    (sharpBValue (μ (n + 1)) (fun i : NonunitIndex n => pairingWeights μ n i.val))
    (6 * Fintype.card (NonunitIndex n)) hb (splitNonunit layout n) (splitNonunit layout n) (unpackSharp n)
  rw [nonunit_index_card] at h
  simpa only [packed_nonrecursive_bridge, unpack_split_nonunit] using h

end MachineProofs.CayleyDickson.Proofs
