module

public import specs.«2609.11588».ParameterizedAlternatingRank
public import proofs.«2609.11588».RealRankSteps

/-! Proofs of the source parameterized real alternating rank
specified in `specs/2609.11588/ParameterizedAlternatingRank.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem complex_rank_budget_closed : Statements.ComplexRankBudgetClosed := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 3 := ⟨n - 3, by omega⟩
  change (((36 * j + 27) * 2 ^ (j + 1) + 18 : ℕ) : ℤ) = _
  rw [show j + 3 - 2 = j + 1 by omega]
  push_cast
  ring

theorem real_rank_budget_closed : Statements.RealRankBudgetClosed := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 4 := ⟨n - 4, by omega⟩
  change (((36 * j + 51) * 2 ^ (j + 1) + 12 : ℕ) : ℤ) = _
  rw [show j + 4 - 3 = j + 1 by omega]
  push_cast
  ring

theorem complex_to_real_rank_budget : Statements.ComplexToRealRankBudget := by
  intro n hn
  rcases n with _ | (_ | (_ | n))
  · omega
  · norm_num [complexAlternatingRankBudget, realAlternatingRankBudget]
  · norm_num [complexAlternatingRankBudget, realAlternatingRankBudget]
  · change 6 * (2 ^ (n + 3) - 1) + ((36 * n + 27) * 2 ^ (n + 1) + 18) =
      (36 * n + 51) * 2 ^ (n + 1) + 12
    have hp : 1 ≤ 2 ^ (n + 3) := by have h : 0 < 2 ^ (n + 3) := pow_pos (by decide) _; omega
    have hs := Nat.sub_add_cancel hp
    have hpow : 2 ^ (n + 3) = 4 * 2 ^ (n + 1) := by
      conv_lhs => rw [show n + 3 = (n + 1) + 2 by omega]
      rw [pow_add]
      ring
    rw [hpow] at hs ⊢
    nlinarith

theorem two_real_rank_budget : Statements.TwoRealRankBudget := by
  intro n hn
  rcases n with _ | (_ | (_ | (_ | n)))
  · omega
  · norm_num [realAlternatingRankBudget]
  · norm_num [realAlternatingRankBudget]
  · norm_num [realAlternatingRankBudget]
  · change 6 * (2 ^ (n + 4) - 1) +
      (((36 * n + 51) * 2 ^ (n + 1) + 12) + ((36 * n + 51) * 2 ^ (n + 1) + 12)) ≤
      (36 * (n + 1) + 51) * 2 ^ (n + 2) + 12
    have hp : 1 ≤ 2 ^ (n + 4) := by have h : 0 < 2 ^ (n + 4) := pow_pos (by decide) _; omega
    have hs := Nat.sub_add_cancel hp
    have hpow : 2 ^ (n + 4) = 8 * 2 ^ (n + 1) := by
      conv_lhs => rw [show n + 4 = (n + 1) + 3 by omega]
      rw [pow_add]
      ring
    have hpow' : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ (n + 1) := pow_pos (by decide) _
    rw [hpow] at hs
    rw [hpow, hpow']
    nlinarith

theorem parameterized_complex_budget_rank : Statements.ParameterizedComplexBudgetRank := by
  intro μ hμ n
  rcases n with _ | (_ | (_ | n))
  · change HasBilinearRankAtMost (R := ℝ) _ 0
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
    intro x y
    rw [Finset.sum_eq_zero (fun j _ => Fin.elim0 j)]
    exact alternating_zero (fun k => (μ k : ℂ)) (1 / 2) (insertNonunit 0 x) (insertNonunit 0 y)
  · change HasBilinearRankAtMost (R := ℝ) _ 0
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
    intro x y
    rw [Finset.sum_eq_zero (fun j _ => Fin.elim0 j)]
    exact alternating_one (fun k => (μ k : ℂ)) (1 / 2) (by norm_num)
      (insertNonunit 1 x) (insertNonunit 1 y) (insert_nonunit_is_imaginary 1 x) (insert_nonunit_is_imaginary 1 y)
  · exact (parameterized_complex_kernel_ranks μ hμ).1
  · have h := (parameterized_complex_kernel_ranks μ hμ).2 (n + 3) (by omega)
    have hc := congrArg Int.toNat (complex_rank_budget_closed (n + 3) (by omega))
    simp only [Int.toNat_natCast] at hc
    rw [← hc] at h
    exact h

theorem parameterized_real_budget_rank : Statements.ParameterizedRealBudgetRank := by
  intro μ hμ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | n)
    · change HasBilinearRankAtMost (R := ℝ) _ 0
      refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      intro x y
      rw [Finset.sum_eq_zero (fun j _ => Fin.elim0 j)]
      exact alternating_zero μ (1 / 2) (insertNonunit 0 x) (insertNonunit 0 y)
    · change HasBilinearRankAtMost (R := ℝ) _ 0
      refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      intro x y
      rw [Finset.sum_eq_zero (fun j _ => Fin.elim0 j)]
      exact alternating_one μ (1 / 2) (by norm_num) (insertNonunit 1 x) (insertNonunit 1 y)
        (insert_nonunit_is_imaginary 1 x) (insert_nonunit_is_imaginary 1 y)
    · rcases lt_or_gt_of_ne (hμ (n + 2) (by omega)) with hneg | hpos
      · have h := negative_parameter_rank_step μ (n + 1) (by omega) hneg (complexAlternatingRankBudget (n + 1))
          (parameterized_complex_budget_rank μ hμ (n + 1))
        rw [complex_to_real_rank_budget (n + 1) (by omega)] at h
        exact h
      · have h := positive_parameter_rank_step μ (n + 1) (by omega) hpos (realAlternatingRankBudget (n + 1))
          (ih (n + 1) (by omega))
        exact bilinear_rank_monotone _ _ _ (two_real_rank_budget (n + 1) (by omega)) h

theorem parameterized_real_alternating_ranks : Statements.ParameterizedRealAlternatingRanks := by
  intro μ hμ
  have h := parameterized_real_budget_rank μ hμ
  refine ⟨h 1, h 2, h 3, ?_⟩
  intro n hn
  have hc := congrArg Int.toNat (real_rank_budget_closed n hn)
  simp only [Int.toNat_natCast] at hc
  rw [← hc]
  exact h n

end MachineProofs.CayleyDickson.Proofs
