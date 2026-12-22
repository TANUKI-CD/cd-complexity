module

public import specs.«2609.11588».BranchMultiplication
public import proofs.«2609.11588».BranchRoot
public import proofs.«2609.11588».SharpArithmetic

/-! Proofs of complete multiplication with the branching routine
`AltR_n`, specified in `specs/2609.11588/BranchMultiplication.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem branch_multiplication_program_correct : Statements.BranchMultiplicationProgramCorrect (R := R) (S := S) := by
  intro model data policy hh hp hpol n
  cases n with
  | zero => exact packed_multiplication_program_correct model data hh hp 0
  | succ n =>
    cases n with
    | zero => exact packed_multiplication_program_correct model data hh hp 1
    | succ n =>
      intro input
      let N := n + 2
      let x : Coordinates R N := fun i => input (false, i)
      let y : Coordinates R N := fun i => input (true, i)
      let pivot := data.kernel.choices.pivot (n + 1)
      let weights : NonunitIndex N → R := fun i => pairingWeights data.kernel.parameter N i.val
      let child := branchRootProgram model data policy N
      let rootInput : Bool × NonunitIndex N → R := fun j => input (j.1, j.2.val)
      have hk := branch_root_program_correct model data policy hh hp hpol N rootInput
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
      have hrun : (branchMultiplicationProgram model data policy N).run input = unpackScalarVector N
          ((sharpMultiplicationProgram pivot weights child).run (fun j => input (j.1, scalarVectorFullIndex N j.2))) := by
        rw [branchMultiplicationProgram, select_program_correct]
        change (fun i => (sharpMultiplicationProgram pivot weights child).run
          (fun j => input (j.1, scalarVectorFullIndex N j.2)) (scalarVectorReadIndex N i)) = _
        funext i
        by_cases hi : i = (fun _ => false) <;> simp [scalarVectorReadIndex, unpackScalarVector, hi]
      rw [hrun, sharp_multiplication_program_correct]
      change unpackScalarVector N (sharpScalarImaginaryValue weights (packScalarVector N x) (packScalarVector N y)
        (child.run rootInput)) = _
      rw [hz]
      exact hrec

theorem branch_multiplication_program_separated : Statements.BranchMultiplicationProgramSeparated (R := R) (S := S) := by
  intro model data policy n
  cases n with
  | zero => exact packed_multiplication_program_separated model data 0
  | succ n =>
    cases n with
    | zero => exact packed_multiplication_program_separated model data 1
    | succ n =>
      exact select_program_separated _ (sharp_multiplication_program_separated _ _ _
        (branch_root_program_separated model data policy (n + 2))) _ _

theorem branch_multiplication_program_counts : Statements.BranchMultiplicationProgramCounts (R := R) (S := S) := by
  intro model data policy n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  let child := branchRootProgram model data policy (k + 2)
  let p := sharpMultiplicationProgram (data.kernel.choices.pivot (k + 1))
    (fun i => pairingWeights data.kernel.parameter (k + 2) i.val) child
  have hs := select_program_counts p (scalarVectorFullIndex (k + 2)) (scalarVectorReadIndex (k + 2))
  have hp := sharp_multiplication_program_counts (data.kernel.choices.pivot (k + 1))
    (fun i => pairingWeights data.kernel.parameter (k + 2) i.val) child
  rw [nonunit_index_card] at hp
  have hpow : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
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

theorem branch_arithmetic_counts : Statements.BranchArithmeticCounts (R := R) (S := S) := by
  intro model data policy n hn
  have h := weight_prepared_counts data.kernel.parameter n (branchMultiplicationProgram model data policy n)
  rw [h.1, h.2.1, h.2.2.1]
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      let weights : NonunitIndex 1 → R := fun i => pairingWeights data.kernel.parameter 1 i.val
      let p := sharpResidualProgram (data.kernel.choices.pivot 0) weights
      have hs := select_program_counts p (scalarVectorFullIndex 1) (scalarVectorReadIndex 1)
      have hr := sharp_residual_program_resources (data.kernel.choices.pivot 0) weights
      have hcard : Fintype.card (NonunitIndex 1) = 1 := by rw [nonunit_index_card]; decide
      rw [hcard] at hr
      change ((selectProgram p _ _).variableProducts : ℤ) ≤ _ ∧
        (selectProgram p _ _).additions + (2 ^ 1 - 1) + 4 ≤ _ ∧
        (selectProgram p _ _).fixedScalarProducts + (2 ^ 1 - 1) + 2 ≤ _
      rw [hs.2.1, hs.2.2.1, hs.2.2.2.1, hr.2.1, hr.2.2.1, hr.2.2.2.1]
      refine ⟨?_, ?_, ?_⟩
      · unfold generalProductBound
        push_cast
        linarith
      · norm_num
      · norm_num
    | succ n =>
      have hc := branch_multiplication_program_counts model data policy (n + 2) (by omega)
      have hv := branch_root_program_variable_products model data policy (n + 2) (by omega)
      have hl := branch_root_program_linear_bounds model data policy (n + 2) (by omega)
      have hb := general_linear_budget_identities model.dimension data.kernel.beta (n + 2) (by omega)
      have hg := general_product_budget_identity data.kernel.beta (n + 2) (by omega)
      rw [hc.1, hc.2.1, hc.2.2.1]
      have hpow : 2 ≤ 3 * 2 ^ (n + 2) := by have : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_sub hpow]
        push_cast
        rw [← hg]
        linarith
      · calc
          _ ≤ ((n + 2 - 1) * arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n + 2 - 1) +
            (3 * 2 ^ (n + 2) - 3) + (2 ^ (n + 2) - 1)) + 4 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hl.1 _) _) _
          _ = _ := hb.1
      · calc
          _ ≤ ((n + 2 - 1) * arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n + 2 - 1) +
            (2 ^ (n + 2) - 1) + (2 ^ (n + 2) - 1)) + 2 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hl.2 _) _) _
          _ = _ := hb.2

theorem branch_prepared_multiplication_correct : Statements.BranchPreparedMultiplicationCorrect (R := R) (S := S) := by
  intro model data policy hh hp hpol n
  rw [branchPreparedMultiplication, weight_prepared_program_eq]
  exact ⟨branch_multiplication_program_correct model data policy hh hp hpol n,
    branch_multiplication_program_separated model data policy n⟩

theorem branch_prepared_multiplication_storage : Statements.BranchPreparedMultiplicationStorage (R := R) (S := S) := by
  intro model data policy n
  have h := weight_prepared_storage_bound data.kernel.parameter n (branchMultiplicationProgram model data policy n)
  have hp : (branchMultiplicationProgram model data policy n).auxiliaryStorage ≤
      (branchRootStorageConstant model data + 22) * 2 ^ n := by
    cases n with
    | zero =>
      change (packedMultiplicationProgram model data 0).auxiliaryStorage ≤ _
      exact (packed_multiplication_program_storage model data 0).trans
        (Nat.mul_le_mul_right _ (by unfold branchRootStorageConstant; omega))
    | succ n =>
      cases n with
      | zero =>
        change (packedMultiplicationProgram model data 1).auxiliaryStorage ≤ _
        exact (packed_multiplication_program_storage model data 1).trans
          (Nat.mul_le_mul_right _ (by unfold branchRootStorageConstant; omega))
      | succ n =>
        rw [(branch_multiplication_program_counts model data policy (n + 2) (by omega)).2.2.2]
        have hr := branch_root_program_storage model data policy (n + 2)
        have hm : 2 ^ (n + 2) - 1 ≤ 2 ^ (n + 2) := Nat.sub_le _ _
        have hq : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
        nlinarith
  calc
    _ ≤ 8 * 2 ^ n + 3 * (branchRootStorageConstant model data + 22) * 2 ^ n := by nlinarith only [h, hp]
    _ = _ := by ring

theorem branch_multiplication_bilinear_rank : Statements.BranchMultiplicationBilinearRank (R := R) (S := S) := by
  intro model data policy hh hp hpol n hn
  obtain ⟨f, hf⟩ := multiplication_bilinear_map data.kernel.parameter n
  let p := branchMultiplicationProgram model data policy n
  have hc : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change p.run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact branch_multiplication_program_correct model data policy hh hp hpol n input
  have h := separated_program_bilinear_rank p f (branch_multiplication_program_separated model data policy n) hc
  have hcount : p.variableProducts ≤ (generalProductBound data.kernel.beta n).toNat := by
    have hb := (branch_arithmetic_counts model data policy n hn).1
    rw [(weight_prepared_counts data.kernel.parameter n p).1] at hb
    omega
  have h' := bilinear_rank_monotone _ _ _ hcount h
  simpa only [hf] using h'

theorem branch_arithmetic_source_evaluation : Statements.BranchArithmeticSourceEvaluation (R := R) (S := S) := by
  intro model unit β hβ formula μ ρ π htwo hμ hρ hπ
  obtain ⟨half, ρinv, hh, hp⟩ := choose_kernel_parameters μ ρ htwo hμ hρ
  obtain ⟨choices⟩ := packed_kernel_choices_exist
  let kernel : PackedKernelData model := {
    choices := choices
    beta := β
    beta_pos := hβ
    formula := formula
    parameter := μ
    half := half
    root := ρ
    rootInv := ρinv
  }
  let data : PackedRootData model := { kernel := kernel, unit := unit, projection := π, projection_one := hπ }
  refine ⟨data, rfl, rfl, HEq.rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro policy hpol
    exact branch_prepared_multiplication_correct model data policy hh hp hpol
  · intro policy n hn
    exact branch_arithmetic_counts model data policy n hn
  · exact ⟨3 * branchRootStorageConstant model data + 74, branch_prepared_multiplication_storage model data⟩

end MachineProofs.CayleyDickson.Proofs
