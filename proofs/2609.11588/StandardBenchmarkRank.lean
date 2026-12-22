module

public import specs.«2609.11588».StandardBenchmarkRank
public import proofs.«2609.11588».StandardBenchmark
public import proofs.«2609.11588».OctonionSeparation

/-! Proofs of actual standard prefix separation and rank extraction
specified in `specs/2609.11588/StandardBenchmarkRank.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem standard_complex_kernel_separated : Statements.StandardComplexKernelSeparated := by
  intro choices n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | (_ | (_ | n)))
    · exact program_zero_products_separated _ (standard_complex_kernel_zero_correct 0).2.1
    · exact program_zero_products_separated _ (standard_complex_kernel_zero_correct 1).2.1
    · exact select_program_separated _ (standard_complex_b_program_separated (choices.tower.pivot 0)) _ _
    · exact octonion_coordinates_program_separated choices.octonion
    · exact select_program_separated _ (standard_complex_node_separated _ _ (ih (n + 3) (by omega))) _ _

theorem standard_real_kernel_separated : Statements.StandardRealKernelSeparated := by
  intro choices n
  rcases n with _ | (_ | (_ | n))
  · exact program_zero_products_separated _ (packed_root_zero_correct 0).2.1
  · exact program_zero_products_separated _ (packed_root_zero_correct 1).2.1
  · exact select_program_separated _ (standard_b_program_separated (choices.tower.pivot 0)) _ _
  · exact select_program_separated _ (standard_real_root_separated _ _ (standard_complex_kernel_separated choices (n + 2))) _ _

theorem standard_multiplication_separated : Statements.StandardMultiplicationSeparated := by
  intro choices n
  rcases n with _ | (_ | n)
  · exact packed_multiplication_zero_correct.2.2.2.2.2
  · exact select_program_separated _ (sharp_residual_program_resources (choices.tower.pivot 0) (fun _ => 1)).1 _ _
  · exact select_program_separated _ (sharp_multiplication_program_separated _ _ _
      (standard_real_kernel_separated choices (n + 2))) _ _

theorem standard_benchmark_rank : Statements.StandardBenchmarkRank := by
  intro n hn
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  obtain ⟨f, hf⟩ := multiplication_bilinear_map (fun _ => (-1 : ℝ)) n
  let p := standardMultiplicationProgram choices n
  have hc : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change p.run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact standard_multiplication_correct choices n input
  have h := separated_program_bilinear_rank p f (standard_multiplication_separated choices n) hc
  have hcount : p.variableProducts = (((36 * (n : ℤ) - 69) * 2 ^ (n - 3) + 10).toNat) := by
    have he := congrArg Int.toNat (standard_multiplication_closed_counts choices n hn).1
    simpa only [Int.toNat_natCast] using he
  rw [hcount] at h
  simpa only [hf] using h

theorem standard_benchmark_small_ranks : Statements.StandardBenchmarkSmallRanks := by
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  have hr (n : ℕ) : HasBilinearRankAtMost (R := ℝ) (multiply (fun _ => (-1 : ℝ)) n)
      (standardMultiplicationProgram choices n).variableProducts := by
    obtain ⟨f, hf⟩ := multiplication_bilinear_map (fun _ => (-1 : ℝ)) n
    have hc : (standardMultiplicationProgram choices n).Computes
        (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
      intro input
      change (standardMultiplicationProgram choices n).run input = f (fun i => input (false, i)) (fun i => input (true, i))
      rw [hf]
      exact standard_multiplication_correct choices n input
    have h := separated_program_bilinear_rank _ f (standard_multiplication_separated choices n) hc
    simpa only [hf] using h
  have h1 := hr 1
  have h2 := hr 2
  have h3 := hr 3
  have hs := standard_multiplication_small_counts choices
  rw [hs.1] at h1
  rw [hs.2.2.2.2.2.1] at h2
  rw [hs.2.2.2.2.2.2.2.2.2.2.1] at h3
  exact ⟨h1, h2, h3⟩

end MachineProofs.CayleyDickson.Proofs
