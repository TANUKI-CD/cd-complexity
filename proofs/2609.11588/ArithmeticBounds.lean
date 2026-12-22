module

public import specs.«2609.11588».ArithmeticBounds
public import proofs.«2609.11588».PackedFusion

/-! Proofs of the source's numerical arithmetic bookkeeping,
specified in `specs/2609.11588/ArithmeticBounds.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v

theorem call_addition_table_total : Statements.CallAdditionTableTotal := by
  intro d β m hd hβ hm
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨β', rfl⟩ := Nat.exists_eq_add_of_le hβ
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  have hc : (1 + d') ^ 3 - (1 + d') = 2 * d' + 3 * d' ^ 2 + d' ^ 3 := by
    apply Nat.sub_eq_of_eq_add
    ring
  have hm' : 4 * (1 + m') - 1 = 3 + 4 * m' := by omega
  simp only [callAdditionTable, arithmeticKappaA, Nat.add_sub_cancel_left, hc, hm']
  ring

theorem call_fixed_table_total : Statements.CallFixedTableTotal := by
  intro d β m
  unfold callFixedTable arithmeticKappaE
  ring

theorem call_constant_absorption : Statements.CallConstantAbsorption := by
  intro d β
  have h := Nat.mul_le_mul_left (3 * β) (Nat.sub_le d 1)
  unfold arithmeticKappaA arithmeticKappaE
  constructor
  · apply h.trans
    have h' : 3 * β * d ≤ 6 * d * β := by nlinarith
    exact h'.trans (by omega)
  · nlinarith

theorem call_table_bound : Statements.CallTableBound := by
  intro d β m hd hβ hm
  have hA := call_addition_table_total d β m hd hβ hm
  have hE := call_fixed_table_total d β m
  have h := call_constant_absorption d β
  constructor <;> nlinarith

theorem root_table_total : Statements.RootTableTotal := by
  intro d m hd hm
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  have hc : (1 + d') ^ 3 - (1 + d') = 2 * d' + 3 * d' ^ 2 + d' ^ 3 := by
    apply Nat.sub_eq_of_eq_add
    ring
  have hm' : 4 * (1 + m') - 1 = 3 + 4 * m' := by omega
  constructor
  · simp only [rootAdditionTable, Nat.add_sub_cancel_left, hc, hm']
    ring
  · unfold rootFixedTable
    ring

theorem root_constants_dominated : Statements.RootConstantsDominated := by
  intro d β hd hβ
  have h := Nat.mul_le_mul_left (6 * d + 3) hβ
  unfold arithmeticKappaA arithmeticKappaE
  constructor <;> nlinarith

theorem root_table_bound : Statements.RootTableBound := by
  intro d β m hd hβ hm
  have h := root_table_total d m hd hm
  have hc := root_constants_dominated d β hd hβ
  have hA := Nat.mul_le_mul_right m hc.1
  have hE := Nat.mul_le_mul_right m hc.2
  constructor <;> nlinarith

theorem packed_fusion_call_bound {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] :
    Statements.PackedFusionCallBound (R := R) (S := S) := by
  intro model β hβ formula μ n pivot
  have hm : 1 ≤ 2 ^ n - 1 := by
    have h := Fintype.card_pos_iff.mpr (⟨pivot⟩ : Nonempty (NonunitIndex n))
    rw [nonunit_index_card] at h
    exact h
  have h := packed_fusion_program_resources model β hβ formula μ n pivot
  have hb := call_table_bound model.dimension β (2 ^ n - 1) model.dimension_pos hβ hm
  have hp : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel (by have : 0 < 2 ^ n := pow_pos (by decide) n; omega)
  rw [hp] at hb
  constructor
  · rw [h.2.2.1]
    exact le_trans (by unfold callAdditionTable; omega) hb.1
  · rw [h.2.2.2.1]
    exact le_trans (by unfold callFixedTable; omega) hb.2

theorem same_level_linear_budget : Statements.SameLevelLinearBudget := by
  intro n j κ hj hjn
  have he : n - j + (j - 1) = n - 1 := by omega
  rw [twoRootLevelCalls, ite_eq_left ⟨hj, hjn⟩]
  calc
    2 ^ (n - j) * (κ * 2 ^ (j - 1)) = κ * (2 ^ (n - j) * 2 ^ (j - 1)) := by ring
    _ = κ * 2 ^ (n - 1) := by rw [← pow_add, he]

theorem kernel_level_calls_formula : Statements.KernelLevelCallsFormula := by
  intro n j
  induction n using Nat.twoStepInduction with
  | zero => simp [kernelLevelCalls]; omega
  | one => simp [kernelLevelCalls]; omega
  | more n _ ih =>
    rw [kernelLevelCalls, ih]
    by_cases he : j = n + 2
    · subst j
      simp
    · by_cases hj : 2 ≤ j ∧ j ≤ n + 1
      · have hj' : 2 ≤ j ∧ j ≤ n + 2 := by omega
        simp only [ite_eq_right he, ite_eq_left hj, ite_eq_left hj', zero_add]
        rw [show n + 2 - j = (n + 1 - j) + 1 by omega, pow_succ]
        omega
      · have hj' : ¬ (2 ≤ j ∧ j ≤ n + 2) := by omega
        simp [he, hj, hj']

theorem root_level_calls_formula : Statements.RootLevelCallsFormula := by
  intro n j
  rw [kernel_level_calls_formula]
  by_cases hj : 2 ≤ j ∧ j < n
  · have hj' : 2 ≤ j ∧ j ≤ n - 1 := by omega
    have he : n - j = (n - 1 - j) + 1 := by omega
    simp [twoRootLevelCalls, oneRootLevelCalls, hj, hj', he, pow_succ, Nat.mul_comm]
  · have hj' : ¬ (2 ≤ j ∧ j ≤ n - 1) := by omega
    simp [twoRootLevelCalls, oneRootLevelCalls, hj, hj']

theorem half_level_calls : Statements.HalfLevelCalls := by
  intro n j hj hjn
  have he : n - j = (n - 1 - j) + 1 := by omega
  rw [twoRootLevelCalls, oneRootLevelCalls, ite_eq_left ⟨hj, hjn⟩, ite_eq_left ⟨hj, hjn⟩, he, pow_succ]
  omega

theorem all_levels_linear_budget : Statements.AllLevelsLinearBudget := by
  intro n κ hn
  have hs : (∑ j ∈ Finset.Ico 2 n, twoRootLevelCalls n j * (κ * 2 ^ (j - 1))) =
      (n - 2) * (κ * 2 ^ (n - 1)) := by
    calc
      _ = ∑ _j ∈ Finset.Ico 2 n, κ * 2 ^ (n - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact same_level_linear_budget n j κ (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
      _ = _ := by simp
  rw [hs]
  have he : n - 2 + 1 = n - 1 := by omega
  calc
    _ = (n - 2 + 1) * κ * 2 ^ (n - 1) := by ring
    _ = _ := by rw [he]

theorem two_root_product_sum_formula : Statements.TwoRootProductSumFormula := by
  intro β n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [twoRootProductSum]
  | succ n hn ih =>
    have he : n + 1 - 1 = n := by omega
    have hp : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]
      ring
    have hs : (∑ j ∈ Finset.Ico 2 n, (2 : ℤ) ^ (n + 1 - j) *
        (6 * (β : ℤ) * ((2 : ℤ) ^ (j - 1) - 1))) = 2 * twoRootProductSum β n := by
      rw [twoRootProductSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn := (Finset.mem_Ico.mp hj).2
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
      ring
    rw [twoRootProductSum, Finset.sum_Ico_succ_top (by omega), hs, ih]
    rw [show n + 1 - n = 1 by omega, pow_one, he, hp]
    push_cast
    ring

theorem one_root_product_sum_formula : Statements.OneRootProductSumFormula := by
  intro β n hn
  have htwo := two_root_product_sum_formula β n hn
  have hhalf : 2 * oneRootProductSum β n = twoRootProductSum β n := by
    rw [oneRootProductSum, twoRootProductSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := (Finset.mem_Ico.mp hj).2
    rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]
    ring
  have hp : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring
  rw [hp] at htwo
  nlinarith

theorem general_product_budget_identity : Statements.GeneralProductBudgetIdentity := by
  intro β n hn
  rw [two_root_product_sum_formula β n hn, generalProductBound]
  have hp : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [hp]
  ring

theorem one_call_product_budget_identity : Statements.OneCallProductBudgetIdentity := by
  intro β n hn
  rw [one_root_product_sum_formula β n hn, oneCallProductBound]
  have hp : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring
  have hp' : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega]
    rw [pow_add]
    norm_num
    ring
  rw [hp, hp']
  ring

theorem general_linear_budget_identities : Statements.GeneralLinearBudgetIdentities := by
  intro d β n hn
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hpos : 1 ≤ 2 ^ n := by have : 0 < 2 ^ n := pow_pos (by decide) n; omega
  have hA : 3 * 2 ^ n - 3 + 3 = 3 * 2 ^ n := Nat.sub_add_cancel (by omega)
  have hE : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel hpos
  constructor <;> nlinarith

theorem quadratic_product_budget : Statements.QuadraticProductBudget := by
  intro n
  unfold generalProductBound
  norm_num
  ring

theorem pairing_weight_total_length : Statements.PairingWeightTotalLength := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem level_le_dimension : Statements.LevelLeDimension := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 0 < 2 ^ n := pow_pos (by decide) n
    rw [pow_succ]
    omega

end MachineProofs.CayleyDickson.Proofs
