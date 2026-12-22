module

public import specs.«2609.11588».StandardBenchmark
public import proofs.«2609.11588».StandardMultiplication

/-! Proofs of the exact actual standard real benchmark evaluation
specified in `specs/2609.11588/StandardBenchmark.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem standard_multiplication_kernel_overhead : Statements.StandardMultiplicationKernelOverhead := by
  intro choices k hk
  have hf := standard_multiplication_overhead choices (k + 1) (by omega)
  have hr := standard_real_kernel_recursive_counts choices k hk
  have hp : 0 < 2 ^ k - 1 := by
    have h := Fintype.card_pos_iff.mpr (nonunit_index_nonempty k (by omega))
    rw [nonunit_index_card] at h
    exact h
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  refine ⟨?_, ?_, hf.2.2.1.trans hr.2.2.1, ?_⟩
  · rw [hf.1, hr.1, hpow]
    omega
  · rw [hf.2.1, hr.2.1, hpow]
    omega
  · rw [hf.2.2.2.1, hr.2.2.2.1, hpow]
    omega

theorem standard_multiplication_closed_counts : Statements.StandardMultiplicationClosedCounts := by
  intro choices n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 3 ≤ k := by omega
  have hc := standard_complex_kernel_closed_counts choices k hk
  have ho := standard_multiplication_kernel_overhead choices k (by omega)
  have hp : 0 < 2 ^ k := pow_pos (by decide) _
  have hpn : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hcastM : ((6 * 2 ^ (k + 1) - 8 : ℕ) : ℤ) = 6 * (2 : ℤ) ^ (k + 1) - 8 := by
    rw [Nat.cast_sub (by omega : 8 ≤ 6 * 2 ^ (k + 1)), Nat.cast_mul, Nat.cast_pow]
    norm_num
  have hcastA : ((6 * 2 ^ (k + 1) - 10 : ℕ) : ℤ) = 6 * (2 : ℤ) ^ (k + 1) - 10 := by
    rw [Nat.cast_sub (by omega : 10 ≤ 6 * 2 ^ (k + 1)), Nat.cast_mul, Nat.cast_pow]
    norm_num
  have hpow : (2 : ℤ) ^ (k + 1) = 8 * 2 ^ (k - 2) := by
    conv_lhs => rw [show k + 1 = (k - 2) + 3 by omega]
    rw [pow_add]
    ring
  have hM : ((standardMultiplicationProgram choices (k + 1)).variableProducts : ℤ) =
      (36 * (k : ℤ) - 33) * 2 ^ (k - 2) + 10 := by
    rw [ho.1, Nat.cast_add, hcastM, hc.1, hpow]
    ring
  have hA : ((standardMultiplicationProgram choices (k + 1)).additions : ℤ) =
      (76 * (k : ℤ) - 120) * 2 ^ (k - 2) + 26 := by
    rw [ho.2.1, Nat.cast_add, hcastA, hc.2.1, hpow]
    ring
  have hE : ((standardMultiplicationProgram choices (k + 1)).fineFixedScalarProducts : ℤ) =
      (16 * (k : ℤ) - 37) * 2 ^ (k - 3) + 4 := by rw [ho.2.2.1, hc.2.2]
  have hpow' : (2 : ℤ) ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]
    ring
  have hT : ((standardMultiplicationProgram choices (k + 1)).fineCost : ℤ) =
      (240 * (k : ℤ) - 343) * 2 ^ (k - 3) + 40 := by
    rw [(fine_program_counts (standardMultiplicationProgram choices (k + 1))).1,
      Nat.cast_add, Nat.cast_add, hM, hA, hE, hpow']
    ring
  rw [show k + 1 - 3 = k - 2 by omega, show k + 1 - 4 = k - 3 by omega]
  simp only [Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM]
    ring
  · rw [hA]
    ring
  · rw [hE]
    ring
  · rw [hT]
    ring

theorem standard_benchmark_evaluation : Statements.StandardBenchmarkEvaluation := by
  intro n hn
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  have h := standard_multiplication_closed_counts choices n hn
  exact ⟨standardMultiplicationProgram choices n, standard_multiplication_correct choices n,
    h.1, h.2.1, h.2.2.1, h.2.2.2, standard_multiplication_storage choices n⟩

end MachineProofs.CayleyDickson.Proofs
