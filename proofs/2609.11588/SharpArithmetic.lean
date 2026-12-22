module

public import specs.«2609.11588».SharpArithmetic
public import proofs.«2609.11588».PreparedWeights
public import proofs.«2609.11588».PackedOneMultiplication

/-! Proofs of the complete sharp arithmetic bounds specified in
`specs/2609.11588/SharpArithmetic.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem sharp_arithmetic_counts : Statements.SharpArithmeticCounts (R := R) (S := S) := by
  intro model data n hn
  have h := weight_prepared_counts data.kernel.parameter n (packedMultiplicationProgram model data n)
  have hl := packed_multiplication_evaluation_linear_bounds model data n hn
  have hb := general_linear_budget_identities model.dimension data.kernel.beta n hn
  rw [h.1, h.2.1, h.2.2.1]
  refine ⟨packed_multiplication_program_variable_products model data n hn, ?_, ?_⟩
  · calc
      _ ≤ ((n - 1) * arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n - 1) +
        (3 * 2 ^ n - 3) + (2 ^ n - 1)) + 4 := by omega
      _ = _ := hb.1
  · calc
      _ ≤ ((n - 1) * arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n - 1) +
        (2 ^ n - 1) + (2 ^ n - 1)) + 2 := by omega
      _ = _ := hb.2

theorem sharp_one_arithmetic_counts : Statements.SharpOneArithmeticCounts (R := R) (S := S) := by
  intro model data n hn
  have h := weight_prepared_counts data.kernel.parameter n (packedOneMultiplicationProgram model data n)
  have hl := packed_one_multiplication_evaluation_linear_bounds model data n hn
  have hb := general_linear_budget_identities model.dimension data.kernel.beta n hn
  rw [h.1, h.2.1, h.2.2.1]
  refine ⟨packed_one_multiplication_program_variable_products model data n hn, ?_, ?_⟩
  · calc
      _ ≤ ((n - 1) * arithmeticKappaA model.dimension data.kernel.beta * 2 ^ (n - 1) +
        (3 * 2 ^ n - 3) + (2 ^ n - 1)) + 4 := by omega
      _ = _ := hb.1
  · calc
      _ ≤ ((n - 1) * arithmeticKappaE model.dimension data.kernel.beta * 2 ^ (n - 1) +
        (2 ^ n - 1) + (2 ^ n - 1)) + 2 := by omega
      _ = _ := hb.2

theorem sharp_prepared_multiplication_correct : Statements.SharpPreparedMultiplicationCorrect (R := R) (S := S) := by
  intro model data hh hp n
  rw [sharpPreparedMultiplication, weight_prepared_program_eq]
  exact ⟨packed_multiplication_program_correct model data hh hp n, packed_multiplication_program_separated model data n⟩

theorem sharp_prepared_one_multiplication_correct : Statements.SharpPreparedOneMultiplicationCorrect (R := R) (S := S) := by
  intro model data hh hp n hπ
  rw [sharpPreparedOneMultiplication, weight_prepared_program_eq]
  exact ⟨packed_one_multiplication_program_correct model data hh hp n hπ, packed_one_multiplication_program_separated model data n⟩

theorem sharp_prepared_multiplication_storage : Statements.SharpPreparedMultiplicationStorage (R := R) (S := S) := by
  intro model data n
  have h := weight_prepared_storage_bound data.kernel.parameter n (packedMultiplicationProgram model data n)
  have hp := packed_multiplication_program_storage model data n
  calc
    _ ≤ 8 * 2 ^ n + 3 * (packedRootStorageConstant model data + 22) * 2 ^ n := by nlinarith only [h, hp]
    _ = _ := by ring

theorem sharp_prepared_one_multiplication_storage : Statements.SharpPreparedOneMultiplicationStorage (R := R) (S := S) := by
  intro model data n
  have h := weight_prepared_storage_bound data.kernel.parameter n (packedOneMultiplicationProgram model data n)
  have hp := packed_one_multiplication_program_storage model data n
  calc
    _ ≤ 8 * 2 ^ n + 3 * (packedOneRootStorageConstant model data + 22) * 2 ^ n := by nlinarith only [h, hp]
    _ = _ := by ring

theorem sharp_prepared_small_counts : Statements.SharpPreparedSmallCounts (R := R) := by
  intro μ half choices hh
  have h₀ := weight_prepared_counts μ 0 (packedMultiplicationZero (R := R))
  have h₁ := weight_prepared_counts μ 1 (packedMultiplicationOne μ choices)
  have hp₀ := packed_multiplication_zero_correct (R := R)
  have hp₁ := packed_multiplication_one_correct μ half choices hh
  rw [h₀.1, h₀.2.1, h₀.2.2.1, h₁.1, h₁.2.1, h₁.2.2.1,
    hp₀.2.1, hp₀.2.2.1, hp₀.2.2.2.1, hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.1]
  norm_num

theorem sharp_arithmetic_source_evaluation : Statements.SharpArithmeticSourceEvaluation (R := R) (S := S) := by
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
  · exact sharp_prepared_multiplication_correct model data hh hp
  · intro n hn
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · obtain rfl : n = 1 := by omega
      have hs := sharp_prepared_small_counts μ half choices hh
      change (weightPreparedVariableProducts μ 1 (packedMultiplicationOne μ choices) : ℤ) = _ ∧
        weightPreparedAdditions μ 1 (packedMultiplicationOne μ choices) + 4 ≤ _ ∧
        weightPreparedFixedProducts μ 1 (packedMultiplicationOne μ choices) + 2 ≤ _
      rw [hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
      refine ⟨?_, by norm_num, by norm_num⟩
      simp only [generalProductBound]
      push_cast
      ring
    · exact sharp_arithmetic_counts model data n hge
  · exact ⟨3 * packedRootStorageConstant model data + 74, sharp_prepared_multiplication_storage model data⟩

theorem sharp_one_arithmetic_source_evaluation : Statements.SharpOneArithmeticSourceEvaluation (R := R) (S := S) := by
  intro model unit β hβ formula μ ρ π₀ π₁ htwo hμ hρ n hn hπ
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
  let data : PackedOneRootData model := {
    kernel := kernel
    unit := unit
    projectionZero := fun _ => π₀
    projectionOne := fun _ => π₁
  }
  have hc := sharp_prepared_one_multiplication_correct model data hh hp n hπ
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · obtain rfl : n = 1 := by omega
    have hs := sharp_prepared_small_counts μ half choices hh
    refine ⟨data, rfl, rfl, HEq.rfl, rfl, rfl, hc.1, hc.2, ?_, ?_, ?_⟩
    · change (weightPreparedVariableProducts μ 1 (packedMultiplicationOne μ choices) : ℤ) = _
      rw [hs.2.2.2.1]
      simp only [oneCallProductBound]
      push_cast
      ring
    · change weightPreparedAdditions μ 1 (packedMultiplicationOne μ choices) + 4 ≤ _
      rw [hs.2.2.2.2.1]
      norm_num
    · change weightPreparedFixedProducts μ 1 (packedMultiplicationOne μ choices) + 2 ≤ _
      rw [hs.2.2.2.2.2]
      norm_num
  · have hb := sharp_one_arithmetic_counts model data n hge
    exact ⟨data, rfl, rfl, HEq.rfl, rfl, rfl, hc.1, hc.2, hb.1, hb.2.1, hb.2.2⟩

end MachineProofs.CayleyDickson.Proofs
