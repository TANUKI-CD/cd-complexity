module

public import specs.«2609.11588».BenchmarkComparisons
public import proofs.«2609.11588».StandardBenchmark
public import proofs.«2609.11588».DirectBenchmark
public import proofs.«2609.11588».CariowBenchmark

/-! Proofs of the actual comparison identities and bounds in
`specs/2609.11588/BenchmarkComparisons.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic

theorem paper_real_operation_count_table : Statements.PaperRealOperationCountTable := by
  intro choices
  have qs := standard_multiplication_small_counts choices
  have cs := cariow_benchmark_small_counts
  have q4 := standard_multiplication_closed_counts choices 4 (by decide)
  have q5 := standard_multiplication_closed_counts choices 5 (by decide)
  have q6 := standard_multiplication_closed_counts choices 6 (by decide)
  have q7 := standard_multiplication_closed_counts choices 7 (by decide)
  have q8 := standard_multiplication_closed_counts choices 8 (by decide)
  have q9 := standard_multiplication_closed_counts choices 9 (by decide)
  have q10 := standard_multiplication_closed_counts choices 10 (by decide)
  have c2 := cariow_benchmark_counts 2 (by decide)
  have c3 := cariow_benchmark_counts 3 (by decide)
  have c4 := cariow_benchmark_counts 4 (by decide)
  have c5 := cariow_benchmark_counts 5 (by decide)
  have c6 := cariow_benchmark_counts 6 (by decide)
  have c7 := cariow_benchmark_counts 7 (by decide)
  have c8 := cariow_benchmark_counts 8 (by decide)
  have c9 := cariow_benchmark_counts 9 (by decide)
  have c10 := cariow_benchmark_counts 10 (by decide)
  have d1 := direct_multiplication_program_counts (R := ℝ) 1
  have d2 := direct_multiplication_program_counts (R := ℝ) 2
  have d3 := direct_multiplication_program_counts (R := ℝ) 3
  have d4 := direct_multiplication_program_counts (R := ℝ) 4
  have d5 := direct_multiplication_program_counts (R := ℝ) 5
  have d6 := direct_multiplication_program_counts (R := ℝ) 6
  have d7 := direct_multiplication_program_counts (R := ℝ) 7
  have d8 := direct_multiplication_program_counts (R := ℝ) 8
  have d9 := direct_multiplication_program_counts (R := ℝ) 9
  have d10 := direct_multiplication_program_counts (R := ℝ) 10
  norm_num at q4 q5 q6 q7 q8 q9 q10 c2 c3 c4 c5 c6 c7 c8 c9 c10 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  dsimp only
  norm_num [List.range_succ]
  simp_all [Statements.CariowBenchmarkSmallCounts]
  omega

theorem benchmark_small_one_call_counts : Statements.BenchmarkSmallOneCallCounts := by
  intro choices n hn hupper
  have hs := standard_multiplication_small_counts choices
  interval_cases n <;> norm_num <;> omega

theorem benchmark_octonion_product_saving : Statements.BenchmarkOctonionProductSaving := by
  intro choices n hn
  have hM := (standard_multiplication_closed_counts choices n hn).1
  have hp : (2 : ℤ) ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega]
    rw [pow_add]
    ring
  have hsave : ((standardMultiplicationProgram choices n).variableProducts : ℤ) + 9 * 2 ^ (n - 3) =
      (9 * (n : ℤ) - 15) * 2 ^ (n - 1) + 10 := by
    rw [hM, hp]
    ring
  refine ⟨hsave, ?_⟩
  have hpos : (0 : ℤ) < 2 ^ (n - 3) := pow_pos (by decide) _
  linarith only [hsave, hpos]

theorem benchmark_operation_ratios_at_1024 : Statements.BenchmarkOperationRatiosAt1024 := by
  intro choices
  have hq : (standardMultiplicationProgram choices 10).fineCost = 116328 := by
    have h := (standard_multiplication_closed_counts choices 10 (by decide)).2.2.2
    norm_num at h
    omega
  have hd : (directMultiplicationProgram (R := ℝ) 10).fineCost = 2096128 := by
    have h := (direct_multiplication_program_counts (R := ℝ) 10).2.2.2.1
    norm_num at h
    exact h
  have hc : (cariowMultiplicationProgram (1 / 2 : ℝ) 10).fineCost = 1079300 := by
    have h := (cariow_benchmark_counts 10 (by decide)).2.2.2
    norm_num at h
    exact h
  dsimp only
  rw [hd, hc, hq]
  norm_num

theorem benchmark_power_growth : Statements.BenchmarkPowerGrowth := by
  intro j
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hp4 : 2 ^ (j + 1 + 4) = 2 ^ (j + 4) * 2 := by
      rw [show j + 1 + 4 = (j + 4) + 1 by omega]
      exact pow_succ 2 (j + 4)
    have hp5 : 2 ^ (j + 1 + 5) = 2 ^ (j + 5) * 2 := by
      rw [show j + 1 + 5 = (j + 5) + 1 by omega]
      exact pow_succ 2 (j + 5)
    rw [hp4, hp5]
    constructor <;> omega

theorem benchmark_integer_counts : Statements.BenchmarkIntegerCounts := by
  intro choices n hn
  have hq := standard_multiplication_closed_counts choices n hn
  have hd := direct_multiplication_program_counts (R := ℝ) n
  have hc := cariow_multiplication_program_counts n (by omega)
  have hcor := cariow_correction_total_closed n (by omega)
  have hactive := cariow_active_counts.2 n (by omega)
  have hp8 : (2 : ℤ) ^ n = 8 * 2 ^ (n - 3) := by
    conv_lhs => rw [show n = (n - 3) + 3 by omega]
    rw [pow_add]
    ring
  have hp16 : (2 : ℤ) ^ n = 16 * 2 ^ (n - 4) := by
    conv_lhs => rw [show n = (n - 4) + 4 by omega]
    rw [pow_add]
    ring
  have hcm := congrArg (fun r : ℕ => (r : ℤ)) hc.1
  have hca := congrArg (fun r : ℕ => (r : ℤ)) hc.2.1
  have hct := congrArg (fun r : ℕ => (r : ℤ)) hc.2.2.2.1
  rw [hactive] at hct
  push_cast at hcm hca hct
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq.1, hp8]
    ring
  · rw [hq.2.2.2, hp16]
    ring
  · exact_mod_cast hd.1
  · have hp : 0 < 2 ^ n := pow_pos (by decide) n
    have hle : 2 ^ n ≤ 2 * (2 ^ n) ^ 2 := by nlinarith only [hp]
    rw [hd.2.2.2.1, Nat.cast_sub hle]
    push_cast
    rfl
  · linear_combination 2 * hcm + hcor
  · linear_combination hcm + hca + hcor
  · linear_combination hct + hcor

theorem benchmark_large_comparisons : Statements.BenchmarkLargeComparisons := by
  intro choices n hn
  rcases benchmark_integer_counts choices n hn with ⟨hqm, hqt, hdm, hdt, hcm, hcma, hct⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = j + 4 := ⟨n - 4, by omega⟩
  have hg' : (12 : ℤ) * j + 16 ≤ (2 : ℤ) ^ (j + 4) := by
    exact_mod_cast (benchmark_power_growth j).1
  have hg : 12 * (n : ℤ) - 32 ≤ (2 : ℤ) ^ n := by rw [hj]; push_cast; linarith only [hg']
  have hnZ : (4 : ℤ) ≤ n := by exact_mod_cast hn
  have hN : (16 : ℤ) ≤ 2 ^ n := by linarith only [hg, hnZ]
  have hN0 : (0 : ℤ) ≤ 2 ^ n := by linarith only [hN]
  have hbM : (53 : ℤ) ≤ 8 * 2 ^ n - 36 * (n : ℤ) + 69 := by linarith only [hg, hnZ]
  have hbD : (119 : ℤ) ≤ 32 * 2 ^ n - 240 * (n : ℤ) + 567 := by linarith only [hg, hnZ]
  have hbC : (71 : ℤ) ≤ 16 * 2 ^ n - 192 * (n : ℤ) + 583 := by linarith only [hg, hnZ]
  have hbA : (39 : ℤ) ≤ 16 * 2 ^ n - 192 * (n : ℤ) + 551 := by linarith only [hg, hnZ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hz : ((standardMultiplicationProgram choices n).variableProducts : ℤ) <
        (directMultiplicationProgram (R := ℝ) n).variableProducts := by
      nlinarith only [hqm, hdm, hN, mul_le_mul_of_nonneg_left hbM hN0]
    exact_mod_cast hz
  · have hz : ((standardMultiplicationProgram choices n).fineCost : ℤ) <
        (directMultiplicationProgram (R := ℝ) n).fineCost := by
      nlinarith only [hqt, hdt, hN, mul_le_mul_of_nonneg_left hbD hN0]
    exact_mod_cast hz
  · have hz : ((standardMultiplicationProgram choices n).fineCost : ℤ) <
        (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineCost := by
      nlinarith only [hqt, hct, hN, mul_le_mul_of_nonneg_left hbC hN0]
    exact_mod_cast hz
  · have hz : ((standardMultiplicationProgram choices n).fineCost : ℤ) <
        (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts +
          ((cariowMultiplicationProgram (1 / 2 : ℝ) n).additions : ℤ) := by
      nlinarith only [hqt, hcma, hN, mul_le_mul_of_nonneg_left hbA hN0]
    exact_mod_cast hz

theorem benchmark_cariow_product_comparison : Statements.BenchmarkCariowProductComparison := by
  intro choices n hn
  rcases benchmark_integer_counts choices n (by omega) with ⟨hqm, hqt, hdm, hdt, hcm, hcma, hct⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n = j + 5 := ⟨n - 5, by omega⟩
  have hg' : (9 : ℤ) * j + 32 ≤ (2 : ℤ) ^ (j + 5) := by
    exact_mod_cast (benchmark_power_growth j).2
  have hg : 9 * (n : ℤ) - 13 ≤ (2 : ℤ) ^ n := by rw [hj]; push_cast; linarith only [hg']
  have hnZ : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hN : (32 : ℤ) ≤ 2 ^ n := by linarith only [hg, hnZ]
  have hN0 : (0 : ℤ) ≤ 2 ^ n := by linarith only [hN]
  have hb : (13 : ℤ) ≤ 4 * 2 ^ n - 36 * (n : ℤ) + 65 := by linarith only [hg, hnZ]
  have hz : ((standardMultiplicationProgram choices n).variableProducts : ℤ) <
      (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts := by
    nlinarith only [hqm, hcm, hN, mul_le_mul_of_nonneg_left hb hN0]
  exact_mod_cast hz

theorem benchmark_thresholds : Statements.BenchmarkThresholds := by
  intro choices n hn
  by_cases hlarge : 5 ≤ n
  · have hl := benchmark_large_comparisons choices n (by omega)
    have hm := benchmark_cariow_product_comparison choices n hlarge
    omega
  · have hupper : n ≤ 4 := by omega
    have hs := standard_multiplication_small_counts choices
    have hd1 := direct_multiplication_program_counts (R := ℝ) 1
    have hd2 := direct_multiplication_program_counts (R := ℝ) 2
    have hd3 := direct_multiplication_program_counts (R := ℝ) 3
    have hc1 := cariow_benchmark_small_counts
    have hc2 := cariow_benchmark_counts 2 (by omega)
    have hc3 := cariow_benchmark_counts 3 (by omega)
    have hi4 := benchmark_integer_counts choices 4 (by omega)
    norm_num at hd1 hd2 hd3 hc2 hc3 hi4
    interval_cases n <;> omega

theorem benchmark_dimension_sixteen_counts : Statements.BenchmarkDimensionSixteenCounts := by
  intro choices
  have h := benchmark_integer_counts choices 4 (by omega)
  norm_num at h
  omega

end MachineProofs.CayleyDickson.Proofs
