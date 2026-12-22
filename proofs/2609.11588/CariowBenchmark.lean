module

public import specs.«2609.11588».CariowBenchmark
public import proofs.«2609.11588».CariowFinal
public import proofs.LoopAlgebras.XorFine
public import proofs.Arithmetic.FineJoins

/-! Proofs of the complete actual comparison schedule in
`specs/2609.11588/CariowBenchmark.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs LoopAlgebras LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem cariow_multiplication_program_correct : Statements.CariowMultiplicationProgramCorrect (R := R) := by
  intro half hh n input
  have hx := (xor_program_correct half hh n).1
  have hc := cariow_correction_program_correct (R := R) n
  have hj := join_program_correct (xorProgram half n) (cariowCorrectionProgram (R := R) n)
  have hf := cariow_final_program_correct (R := R) n
  have hp := compose_program_correct (joinProgram (xorProgram half n) (cariowCorrectionProgram (R := R) n))
    (cariowFinalProgram n)
  apply (hp input).trans
  change (cariowFinalProgram (R := R) n).run
    ((joinProgram (xorProgram half n) (cariowCorrectionProgram n)).run input) = _
  rw [hj]
  change (cariowFinalProgram (R := R) n).run
    (Sum.elim ((xorProgram half n).run input) ((cariowCorrectionProgram n).run input)) = _
  rw [hx input, hc input, hf]
  funext k
  have hsource := congrFun (cariow_corrected_convolution n
    (fun i => input (false, i)) (fun i => input (true, i))) k
  by_cases hk : (cariowCorrectionSet n k).Nonempty
  · simpa only [hk, ite_true, Sum.elim_inl, Sum.elim_inr] using hsource.symm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hk
    simpa only [hk, ite_false, Sum.elim_inl, Sum.elim_inr, he, Finset.sum_empty, mul_zero, sub_zero, ite_self] using hsource.symm

omit [CommRing R] in
theorem cariow_multiplication_program_counts : Statements.CariowMultiplicationProgramCounts := by
  intro n hn
  have hx := real_xor_fine_counts n hn
  have hc := cariow_correction_program_counts (R := ℝ) n
  have hf := cariow_final_program_counts n
  have hj := join_program_counts (xorProgram (1 / 2 : ℝ) n) (cariowCorrectionProgram n)
  have hjf := fine_join_program_counts (xorProgram (1 / 2 : ℝ) n) (cariowCorrectionProgram n)
  have hp := compose_program_counts
    (joinProgram (xorProgram (1 / 2 : ℝ) n) (cariowCorrectionProgram n)) (cariowFinalProgram n)
  have hpf := fine_compose_program_counts
    (joinProgram (xorProgram (1 / 2 : ℝ) n) (cariowCorrectionProgram n)) (cariowFinalProgram n)
  have hm : (cariowMultiplicationProgram (1 / 2 : ℝ) n).variableProducts =
      2 ^ n + Fintype.card (CariowCorrectionTerm n) :=
    hp.2.1.trans (by rw [hj.2.1, hx.1, hc.1, hf.1, Nat.add_zero])
  have ha : (cariowMultiplicationProgram (1 / 2 : ℝ) n).additions =
      3 * n * 2 ^ n + Fintype.card (CariowCorrectionTerm n) := by
    have h := hp.2.2.1
    rw [hj.2.2.1, hx.2.1, hf.2.1] at h
    exact h.trans (by omega)
  have he : (cariowMultiplicationProgram (1 / 2 : ℝ) n).fineFixedScalarProducts =
      2 ^ n + cariowActiveCount n :=
    hpf.2.trans (by rw [hjf.2, hx.2.2.1, hc.2.2.1, hf.2.2.1, Nat.add_zero])
  have ht := (fine_program_counts (cariowMultiplicationProgram (1 / 2 : ℝ) n)).1
  refine ⟨hm, ha, he, by omega, ?_⟩
  have hstorage : (xorProgram (1 / 2 : ℝ) n).auxiliaryStorage ≤ 7 * 2 ^ n :=
    (xor_program_correct (1 / 2 : ℝ) (by norm_num) n).2.2.2
  calc
    (cariowMultiplicationProgram (1 / 2 : ℝ) n).auxiliaryStorage =
        (xorProgram (1 / 2 : ℝ) n).auxiliaryStorage +
          (cariowCorrectionProgram (R := ℝ) n).auxiliaryStorage +
          Fintype.card (Index n) + Fintype.card (Index n) + 2 +
          (cariowFinalProgram (R := ℝ) n).auxiliaryStorage +
          Fintype.card (Index n ⊕ Index n) + Fintype.card (Index n) + 2 := by
      exact hp.2.2.2.2.trans (by rw [hj.2.2.2.2])
    _ ≤ _ := by
      rw [hc.2.2.2.2, hf.2.2.2.2]
      simp only [Fintype.card_sum, Index, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega

omit [CommRing R] in
theorem cariow_product_budget_closed : Statements.CariowProductBudgetClosed := by
  intro n hn
  have hc := cariow_correction_total_closed n hn
  have hp : 1 ≤ 2 ^ n := by have h : 0 < 2 ^ n := pow_pos (by decide) n; omega
  have he : 2 * (2 ^ n + Fintype.card (CariowCorrectionTerm n)) =
      2 ^ n * (2 ^ n - 1) + 4 := by
    zify [hp]
    nlinarith [hc]
  omega

omit [CommRing R] in
theorem cariow_benchmark_counts : Statements.CariowBenchmarkCounts := by
  intro n hn
  have h := cariow_multiplication_program_counts n (by omega)
  have hd := cariow_correction_total n (by omega)
  have ha := cariow_active_counts.2 n hn
  refine ⟨h.1.trans (cariow_product_budget_closed n (by omega)), ?_, ?_, ?_⟩
  · rw [h.2.1, hd]
  · rw [h.2.2.1, ha]
    omega
  · rw [h.2.2.2.1, hd, ha]
    ring

omit [CommRing R] in
theorem cariow_benchmark_small_counts : Statements.CariowBenchmarkSmallCounts := by
  have h := cariow_multiplication_program_counts 1 (by omega)
  rw [cariow_corrections_small.1, cariow_active_counts.1] at h
  norm_num at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end MachineProofs.CayleyDickson.Proofs
