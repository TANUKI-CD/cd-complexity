module

public import specs.«2609.11588».PackedMultiplication
public import proofs.«2609.11588».PackedRoot
public import proofs.«2609.11588».SharpMultiplication
public import proofs.«2609.11588».PackedReconstruction
public import proofs.«2609.11588».Bilinear

/-! Proofs of complete sharp multiplication and its two-call
rank bound specified in `specs/2609.11588/PackedMultiplication.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem packed_multiplication_zero_correct : Statements.PackedMultiplicationZeroCorrect (R := R) := by
  have hc := tabulate_program_correct (R := R) 0 Fin.elim0
    (fun i : Fin 0 → Bool => InputOperation.multiply (false, i) (true, i))
  have hm := tabulate_program_counts (R := R) 0 Fin.elim0
    (fun i : Fin 0 → Bool => InputOperation.multiply (false, i) (true, i))
  have hl := tabulate_program_linear_counts (R := R) 0 Fin.elim0
    (fun i : Fin 0 → Bool => InputOperation.multiply (false, i) (true, i))
  refine ⟨hc, ?_, ?_, ?_, rfl, ?_⟩
  · simpa [packedMultiplicationZero, InputOperation.variableProducts] using hm.2.1
  · simpa [packedMultiplicationZero, InputOperation.additions] using hl.1
  · simpa [packedMultiplicationZero, InputOperation.fixedScalarProducts] using hl.2
  · apply tabulate_program_separated
    intro o a b h
    cases h
    exact ⟨rfl, rfl⟩

theorem packed_multiplication_one_correct : Statements.PackedMultiplicationOneCorrect (R := R) := by
  intro μ half choices hh
  let weights : NonunitIndex 1 → R := fun i => pairingWeights μ 1 i.val
  let p := sharpResidualProgram (choices.pivot 0) weights
  have hs := select_program_counts p (scalarVectorFullIndex 1) (scalarVectorReadIndex 1)
  have hp := sharp_residual_program_resources (choices.pivot 0) weights
  have hcard : Fintype.card (NonunitIndex 1) = 1 := by rw [nonunit_index_card]; decide
  rw [hcard] at hp
  refine ⟨?_, hs.2.1.trans hp.2.1, hs.2.2.1.trans hp.2.2.1, hs.2.2.2.1.trans hp.2.2.2.1, ?_,
    select_program_separated p hp.1 _ _⟩
  · intro input
    let x : Coordinates R 1 := fun i => input (false, i)
    let y : Coordinates R 1 := fun i => input (true, i)
    have hrun : (packedMultiplicationOne μ choices).run input =
        unpackScalarVector 1 (p.run (fun j => input (j.1, scalarVectorFullIndex 1 j.2))) := by
      rw [packedMultiplicationOne, select_program_correct]
      change (fun i => p.run (fun j => input (j.1, scalarVectorFullIndex 1 j.2)) (scalarVectorReadIndex 1 i)) = _
      funext i
      by_cases hi : i = (fun _ => false) <;> simp [scalarVectorReadIndex, unpackScalarVector, hi]
    have hrec := packed_reconstruction_program_correct μ half hh 1 (choices.pivot 0) x y
    rw [packedReconstructionProgram, sharp_scalar_imaginary_program_correct] at hrec
    change unpackScalarVector 1 (sharpScalarImaginaryValue weights (packScalarVector 1 x) (packScalarVector 1 y)
      (fun i => alternating μ half 1 (imaginaryPart x) (imaginaryPart y) i.val)) = multiply μ 1 x y at hrec
    rw [alternating_one μ half hh _ _ (imaginary_part_is_imaginary 1 x) (imaginary_part_is_imaginary 1 y)] at hrec
    rw [hrun, sharp_residual_program_correct]
    change unpackScalarVector 1 (sharpResidualValue weights (packScalarVector 1 x) (packScalarVector 1 y)) = _
    have hv : sharpResidualValue weights (packScalarVector 1 x) (packScalarVector 1 y) =
        sharpScalarImaginaryValue weights (packScalarVector 1 x) (packScalarVector 1 y) (fun _ => 0) := by
      funext o
      cases o <;> simp [sharpResidualValue, sharpScalarImaginaryValue]
    rw [hv]
    exact hrec
  · rw [packedMultiplicationOne, hs.2.2.2.2, hp.2.2.2.2.2]
    simp [SharpResidualIndex, hcard]

theorem packed_multiplication_program_correct : Statements.PackedMultiplicationProgramCorrect (R := R) (S := S) := by
  intro model data hh hp n
  cases n with
  | zero => exact packed_multiplication_zero_correct.1
  | succ n =>
    cases n with
    | zero => exact (packed_multiplication_one_correct data.kernel.parameter data.kernel.half data.kernel.choices hh).1
    | succ n =>
      intro input
      let N := n + 2
      let x : Coordinates R N := fun i => input (false, i)
      let y : Coordinates R N := fun i => input (true, i)
      let pivot := data.kernel.choices.pivot (n + 1)
      let weights : NonunitIndex N → R := fun i => pairingWeights data.kernel.parameter N i.val
      let child := packedRootProgram model data N
      let rootInput : Bool × NonunitIndex N → R := fun j => input (j.1, j.2.val)
      have hk := packed_root_program_correct model data hh hp N rootInput
      change insertNonunit N (child.run rootInput) = alternating data.kernel.parameter data.kernel.half N
        (insertNonunit N (restrictNonunit N x)) (insertNonunit N (restrictNonunit N y)) at hk
      rw [insert_restrict_nonunit, insert_restrict_nonunit] at hk
      have hz : child.run rootInput = fun i => alternating data.kernel.parameter data.kernel.half N
          (imaginaryPart x) (imaginaryPart y) i.val := by
        have h := congrArg (restrictNonunit N) hk
        rw [restrict_insert_nonunit] at h
        exact h
      have hrec := packed_reconstruction_program_correct data.kernel.parameter data.kernel.half hh N pivot x y
      rw [packedReconstructionProgram, sharp_scalar_imaginary_program_correct] at hrec
      have hrun : (packedMultiplicationProgram model data N).run input = unpackScalarVector N
          ((sharpMultiplicationProgram pivot weights child).run (fun j => input (j.1, scalarVectorFullIndex N j.2))) := by
        rw [packedMultiplicationProgram, select_program_correct]
        change (fun i => (sharpMultiplicationProgram pivot weights child).run
          (fun j => input (j.1, scalarVectorFullIndex N j.2)) (scalarVectorReadIndex N i)) = _
        funext i
        by_cases hi : i = (fun _ => false) <;> simp [scalarVectorReadIndex, unpackScalarVector, hi]
      rw [hrun, sharp_multiplication_program_correct]
      change unpackScalarVector N (sharpScalarImaginaryValue weights (packScalarVector N x) (packScalarVector N y)
        (child.run rootInput)) = _
      rw [hz]
      exact hrec

theorem packed_multiplication_program_separated : Statements.PackedMultiplicationProgramSeparated (R := R) (S := S) := by
  intro model data n
  cases n with
  | zero => exact packed_multiplication_zero_correct.2.2.2.2.2
  | succ n =>
    cases n with
    | zero =>
      exact select_program_separated _
        (sharp_residual_program_resources (data.kernel.choices.pivot 0)
          (fun i => pairingWeights data.kernel.parameter 1 i.val)).1 _ _
    | succ n =>
      exact select_program_separated _ (sharp_multiplication_program_separated _ _ _
        (packed_root_program_separated model data (n + 2))) _ _

theorem packed_multiplication_program_counts : Statements.PackedMultiplicationProgramCounts (R := R) (S := S) := by
  intro model data n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  let child := packedRootProgram model data (k + 2)
  let p := sharpMultiplicationProgram (data.kernel.choices.pivot (k + 1))
    (fun i => pairingWeights data.kernel.parameter (k + 2) i.val) child
  have hs := select_program_counts p (scalarVectorFullIndex (k + 2)) (scalarVectorReadIndex (k + 2))
  have hp := sharp_multiplication_program_counts (data.kernel.choices.pivot (k + 1))
    (fun i => pairingWeights data.kernel.parameter (k + 2) i.val) child
  rw [nonunit_index_card] at hp
  have hpow : 1 ≤ 2 ^ (k + 2) := by have : 0 < 2 ^ (k + 2) := pow_pos (by decide) _; omega
  have hcard : Fintype.card (SharpResidualIndex (NonunitIndex (k + 2))) = 2 ^ (k + 2) := by
    simp only [SharpResidualIndex, Fintype.card_sum, Fintype.card_unit, nonunit_index_card]
    omega
  refine ⟨hs.2.1.trans (hp.1.trans ?_), hs.2.2.1.trans (hp.2.1.trans ?_), hs.2.2.2.1.trans hp.2.2.1, ?_⟩
  · change child.variableProducts + (3 * (2 ^ (k + 2) - 1) + 1) = child.variableProducts + (3 * 2 ^ (k + 2) - 2)
    omega
  · change child.additions + 3 * (2 ^ (k + 2) - 1) = child.additions + (3 * 2 ^ (k + 2) - 3)
    omega
  · change (selectProgram p (scalarVectorFullIndex (k + 2)) (scalarVectorReadIndex (k + 2))).auxiliaryStorage = _
    rw [hs.2.2.2.2, hp.2.2.2, hcard]
    change child.auxiliaryStorage + 9 * (2 ^ (k + 2) - 1) + 10 + 2 ^ (k + 2) + 1 =
      child.auxiliaryStorage + 10 * (2 ^ (k + 2) - 1) + 12
    omega

theorem packed_multiplication_program_variable_products : Statements.PackedMultiplicationProgramVariableProducts (R := R) (S := S) := by
  intro model data n hn
  rw [(packed_multiplication_program_counts model data n hn).1, Nat.cast_add,
    packed_root_program_variable_products model data n hn]
  have hpow : 1 ≤ 2 ^ n := by have : 0 < 2 ^ n := pow_pos (by decide) _; omega
  have hcast : ((3 * 2 ^ n - 2 : ℕ) : ℤ) = 3 * (2 : ℤ) ^ n - 2 := by
    rw [Nat.cast_sub (show 2 ≤ 3 * 2 ^ n by omega)]
    push_cast
    rfl
  rw [hcast]
  exact general_product_budget_identity data.kernel.beta n hn

theorem packed_multiplication_evaluation_linear_bounds : Statements.PackedMultiplicationEvaluationLinearBounds (R := R) (S := S) := by
  intro model data n hn
  have hc := packed_multiplication_program_counts model data n hn
  have hb := packed_root_program_linear_bounds model data n hn
  rw [hc.2.1, hc.2.2.1]
  exact ⟨Nat.add_le_add_right hb.1 _, Nat.add_le_add_right hb.2 _⟩

theorem packed_multiplication_program_storage : Statements.PackedMultiplicationProgramStorage (R := R) (S := S) := by
  intro model data n
  cases n with
  | zero =>
    change (packedMultiplicationZero (R := R)).auxiliaryStorage ≤ _
    rw [packed_multiplication_zero_correct.2.2.2.2.1]
    omega
  | succ n =>
    cases n with
    | zero =>
      have hs := (select_program_counts
        (sharpResidualProgram (data.kernel.choices.pivot 0) (fun i => pairingWeights data.kernel.parameter 1 i.val))
        (scalarVectorFullIndex 1) (scalarVectorReadIndex 1)).2.2.2.2
      have hb := (sharp_residual_program_resources (data.kernel.choices.pivot 0)
        (fun i => pairingWeights data.kernel.parameter 1 i.val)).2.2.2.2.2
      rw [nonunit_index_card] at hb
      change (packedMultiplicationOne data.kernel.parameter data.kernel.choices).auxiliaryStorage ≤ _
      rw [packedMultiplicationOne, hs, hb]
      simp only [SharpResidualIndex, Fintype.card_sum, Fintype.card_unit, nonunit_index_card]
      norm_num
      omega
    | succ n =>
      rw [(packed_multiplication_program_counts model data (n + 2) (by omega)).2.2.2]
      have h := packed_root_program_storage model data (n + 2)
      have hp : 1 ≤ 2 ^ (n + 2) := by have : 0 < 2 ^ (n + 2) := pow_pos (by decide) _; omega
      have hm : 2 ^ (n + 2) - 1 ≤ 2 ^ (n + 2) := Nat.sub_le _ _
      nlinarith

theorem packed_multiplication_bilinear_rank : Statements.PackedMultiplicationBilinearRank (R := R) (S := S) := by
  intro model data hh hp n hn
  obtain ⟨f, hf⟩ := multiplication_bilinear_map data.kernel.parameter n
  let p := packedMultiplicationProgram model data n
  have hc : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change p.run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact packed_multiplication_program_correct model data hh hp n input
  have h := separated_program_bilinear_rank p f (packed_multiplication_program_separated model data n) hc
  have hcount : p.variableProducts = (generalProductBound data.kernel.beta n).toNat := by
    have h' := congrArg Int.toNat (packed_multiplication_program_variable_products model data n hn)
    simpa using h'
  rw [hcount] at h
  simpa only [hf] using h

theorem packed_multiplication_bilinear_rank_one : Statements.PackedMultiplicationBilinearRankOne (R := R) := by
  intro μ half hh
  obtain ⟨choices⟩ := packed_kernel_choices_exist
  obtain ⟨f, hf⟩ := multiplication_bilinear_map μ 1
  have hp := packed_multiplication_one_correct μ half choices hh
  have hc : (packedMultiplicationOne μ choices).Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change (packedMultiplicationOne μ choices).run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact hp.1 input
  have h := separated_program_bilinear_rank (packedMultiplicationOne μ choices) f hp.2.2.2.2.2 hc
  rw [hp.2.1] at h
  simpa only [hf] using h

theorem packed_multiplication_quadratic_rank : Statements.PackedMultiplicationQuadraticRank (R := R) (S := S) := by
  intro model data hβ hh hp n hn
  have h := packed_multiplication_bilinear_rank model data hh hp n hn
  rw [hβ, quadratic_product_budget n] at h
  exact h

end MachineProofs.CayleyDickson.Proofs
