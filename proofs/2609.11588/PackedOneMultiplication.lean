module

public import specs.«2609.11588».PackedOneMultiplication
public import proofs.«2609.11588».PackedOneRoot
public import proofs.«2609.11588».PackedMultiplication

/-! Proofs of full one-call multiplication and rank specified in
`specs/2609.11588/PackedOneMultiplication.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem packed_one_multiplication_program_correct : Statements.PackedOneMultiplicationProgramCorrect (R := R) (S := S) := by
  intro model data hh hp n hπ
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
      let child := packedOneRootProgram model data N
      let rootInput : Bool × NonunitIndex N → R := fun j => input (j.1, j.2.val)
      have hk := packed_one_root_program_correct_at model data hh hp N hπ rootInput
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
      have hrun : (packedOneMultiplicationProgram model data N).run input = unpackScalarVector N
          ((sharpMultiplicationProgram pivot weights child).run (fun j => input (j.1, scalarVectorFullIndex N j.2))) := by
        rw [packedOneMultiplicationProgram, select_program_correct]
        change (fun i => (sharpMultiplicationProgram pivot weights child).run
          (fun j => input (j.1, scalarVectorFullIndex N j.2)) (scalarVectorReadIndex N i)) = _
        funext i
        by_cases hi : i = (fun _ => false) <;> simp [scalarVectorReadIndex, unpackScalarVector, hi]
      rw [hrun, sharp_multiplication_program_correct]
      change unpackScalarVector N (sharpScalarImaginaryValue weights (packScalarVector N x) (packScalarVector N y)
        (child.run rootInput)) = _
      rw [hz]
      exact hrec

theorem packed_one_multiplication_program_separated : Statements.PackedOneMultiplicationProgramSeparated (R := R) (S := S) := by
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
        (packed_one_root_program_separated model data (n + 2))) _ _

theorem packed_one_multiplication_program_counts : Statements.PackedOneMultiplicationProgramCounts (R := R) (S := S) := by
  intro model data n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  let child := packedOneRootProgram model data (k + 2)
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

theorem packed_one_multiplication_program_variable_products : Statements.PackedOneMultiplicationProgramVariableProducts (R := R) (S := S) := by
  intro model data n hn
  rw [(packed_one_multiplication_program_counts model data n hn).1, Nat.cast_add,
    packed_one_root_program_variable_products model data n hn]
  have hpow : 1 ≤ 2 ^ n := by have : 0 < 2 ^ n := pow_pos (by decide) _; omega
  have hcast : ((3 * 2 ^ n - 2 : ℕ) : ℤ) = 3 * (2 : ℤ) ^ n - 2 := by
    rw [Nat.cast_sub (show 2 ≤ 3 * 2 ^ n by omega)]
    push_cast
    rfl
  rw [hcast]
  exact one_call_product_budget_identity data.kernel.beta n hn

theorem packed_one_multiplication_evaluation_linear_bounds : Statements.PackedOneMultiplicationEvaluationLinearBounds (R := R) (S := S) := by
  intro model data n hn
  have hc := packed_one_multiplication_program_counts model data n hn
  have hb := packed_one_root_program_linear_bounds model data n hn
  rw [hc.2.1, hc.2.2.1]
  exact ⟨Nat.add_le_add_right hb.1 _, Nat.add_le_add_right hb.2 _⟩

theorem packed_one_multiplication_program_storage : Statements.PackedOneMultiplicationProgramStorage (R := R) (S := S) := by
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
      rw [(packed_one_multiplication_program_counts model data (n + 2) (by omega)).2.2.2]
      have h := packed_one_root_program_storage model data (n + 2)
      have hp : 1 ≤ 2 ^ (n + 2) := by have : 0 < 2 ^ (n + 2) := pow_pos (by decide) _; omega
      have hm : 2 ^ (n + 2) - 1 ≤ 2 ^ (n + 2) := Nat.sub_le _ _
      nlinarith

theorem packed_one_multiplication_bilinear_rank : Statements.PackedOneMultiplicationBilinearRank (R := R) (S := S) := by
  intro model data hh hp n hn hπ
  obtain ⟨f, hf⟩ := multiplication_bilinear_map data.kernel.parameter n
  let p := packedOneMultiplicationProgram model data n
  have hc : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change p.run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact packed_one_multiplication_program_correct model data hh hp n hπ input
  have h := separated_program_bilinear_rank p f (packed_one_multiplication_program_separated model data n) hc
  have hcount : p.variableProducts = (oneCallProductBound data.kernel.beta n).toNat := by
    have h' := congrArg Int.toNat (packed_one_multiplication_program_variable_products model data n hn)
    simpa using h'
  rw [hcount] at h
  simpa only [hf] using h

omit [CommRing R] [CommRing S] [Algebra R S] in
theorem one_call_product_bound_one : Statements.OneCallProductBoundOne := by
  intro β
  unfold oneCallProductBound
  norm_num
  ring

theorem packed_one_multiplication_bilinear_rank_all : Statements.PackedOneMultiplicationBilinearRankAll (R := R) (S := S) := by
  intro model data hh hp n hn hπ
  by_cases htwo : 2 ≤ n
  · exact packed_one_multiplication_bilinear_rank model data hh hp n htwo hπ
  · have he : n = 1 := by omega
    subst n
    rw [one_call_product_bound_one]
    exact packed_multiplication_bilinear_rank_one data.kernel.parameter data.kernel.half hh

omit [CommRing R] [CommRing S] [Algebra R S] in
theorem quadratic_one_call_product_budget : Statements.QuadraticOneCallProductBudget := by
  intro n
  unfold oneCallProductBound
  ring

theorem packed_one_multiplication_quadratic_rank : Statements.PackedOneMultiplicationQuadraticRank (R := R) (S := S) := by
  intro model data hβ hh hp n hn hπ
  by_cases htwo : 2 ≤ n
  · have h := packed_one_multiplication_bilinear_rank model data hh hp n htwo hπ
    rw [hβ, quadratic_one_call_product_budget n] at h
    exact h
  · have he : n = 1 := by omega
    subst n
    norm_num
    exact packed_multiplication_bilinear_rank_one data.kernel.parameter data.kernel.half hh

end MachineProofs.CayleyDickson.Proofs
