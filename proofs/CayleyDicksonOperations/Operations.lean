module

public import specs.CayleyDicksonOperations.Operations
public import proofs.CayleyDicksonOperations.Programs
public import proofs.«2609.11588».StandardBenchmark
public import proofs.«2609.11588».StandardMultiplication
public import proofs.«2609.11588».StandardRealKernel
public import proofs.«2609.11588».StandardComplexKernel
public import proofs.«2609.11588».DirectBenchmark
public import proofs.LoopAlgebras.ScalarSchedule
public import Mathlib.Tactic

/-! Proofs of the propositions stated in `specs/CayleyDicksonOperations/Operations.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDicksonOperations.Proofs

open Arithmetic Arithmetic.Proofs CayleyDickson CayleyDickson.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem conjugation_operations : Statements.ConjugationOperations (R := R) := by
  intro n
  exact ⟨conjugationProgram n, (conjugation_program_counts n).1,
    (conjugation_program_counts n).2.le⟩

theorem norm_operations : Statements.NormOperations (R := R) := by
  intro n
  exact ⟨normProgram n, (norm_program_counts n).1, (norm_program_counts n).2.2.le⟩

theorem squaring_operations : Statements.SquaringOperations (R := R) := by
  intro n
  exact ⟨squaringProgram n, (squaring_program_counts n).1, (squaring_program_counts n).2.le⟩

theorem commutator_operations_direct : Statements.CommutatorOperationsDirect (R := R) := by
  intro n
  have hp := direct_multiplication_program_correct (R := R) n
  have hc := commutator_program_counts n (directMultiplicationProgram n) hp
  refine ⟨_, hc.1, ?_⟩
  rw [hc.2, (direct_multiplication_program_counts (R := R) n).2.2.2.1]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ n ≤ (2 ^ n) ^ 2 := by nlinarith
  generalize (2 ^ n) ^ 2 = b at *
  generalize 2 ^ n = a at *
  omega

theorem associator_operations_direct : Statements.AssociatorOperationsDirect (R := R) := by
  intro n
  have hp := direct_multiplication_program_correct (R := R) n
  have hc := associator_program_counts n (directMultiplicationProgram n) hp
  refine ⟨_, hc.1, ?_⟩
  rw [hc.2, (direct_multiplication_program_counts (R := R) n).2.2.2.1]

theorem commutator_operations_quasilinear : Statements.CommutatorOperationsQuasilinear (R := R) := by
  intro htwo
  obtain ⟨C, _, h⟩ := LoopAlgebras.Proofs.standard_scalar_schedules (R := R) htwo
  refine ⟨C + 1, fun n hn => ?_⟩
  obtain ⟨p, hp, _, hcost, _⟩ := h n hn
  have hc := commutator_program_counts n p hp
  refine ⟨_, hc.1, ?_⟩
  rw [hc.2]
  have hfine := (fine_program_counts p).2.2
  have h1 : 2 ^ n - 1 ≤ n * 2 ^ n := le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left _ hn)
  calc p.fineCost + (2 ^ n - 1) ≤ C * n * 2 ^ n + n * 2 ^ n :=
        Nat.add_le_add (hfine.trans hcost) h1
    _ = (C + 1) * n * 2 ^ n := by ring

theorem associator_operations_quasilinear : Statements.AssociatorOperationsQuasilinear (R := R) := by
  intro htwo
  obtain ⟨C, _, h⟩ := LoopAlgebras.Proofs.standard_scalar_schedules (R := R) htwo
  refine ⟨4 * C + 1, fun n hn => ?_⟩
  obtain ⟨p, hp, _, hcost, _⟩ := h n hn
  have hc := associator_program_counts n p hp
  refine ⟨_, hc.1, ?_⟩
  rw [hc.2]
  have hfine := (fine_program_counts p).2.2
  have h1 : 2 ^ n ≤ n * 2 ^ n := Nat.le_mul_of_pos_left _ hn
  calc 4 * p.fineCost + 2 ^ n ≤ 4 * (C * n * 2 ^ n) + n * 2 ^ n :=
        Nat.add_le_add (Nat.mul_le_mul_left 4 (hfine.trans hcost)) h1
    _ = (4 * C + 1) * n * 2 ^ n := by ring

theorem real_kernel_fine_cost : Statements.RealKernelFineCost := by
  intro choices n hn
  have hm := (standard_multiplication_closed_counts choices n hn).2.2.2
  have ho := (standard_multiplication_overhead choices n (by omega)).2.2.2.1
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [Nat.add_sub_cancel] at hm ⊢
  rw [ho] at hm
  have h2 : (2 : ℕ) ^ (m + 4) = 16 * 2 ^ m := by rw [pow_add]; ring
  have hsub : 240 * (m + 4) - 679 = 240 * m + 281 := Nat.sub_eq_of_eq_add (by ring)
  rw [hsub]
  rw [h2] at hm
  have hpos : 1 ≤ 16 * 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
  push_cast [Nat.cast_sub hpos] at hm
  have hm' : ((standardRealKernelProgram choices (m + 4)).fineCost : ℤ) =
      (240 * m + 281) * 2 ^ m + 45 := by linear_combination hm
  exact_mod_cast hm'

theorem real_commutator_operations : Statements.RealCommutatorOperations := by
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  have hk : ∀ n : ℕ, ∀ input, insertNonunit n ((standardRealKernelProgram choices n).run input) =
      alternating (fun _ => (-1 : ℝ)) (1 / 2) n
        (insertNonunit n (fun i => input (false, i))) (insertNonunit n (fun i => input (true, i))) :=
    fun n input => standard_real_kernel_program_alternating choices n input
  have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have hc := fun n => kernel_commutator_program_counts (1 / 2 : ℝ) hhalf n
    (standardRealKernelProgram choices n) (hk n)
  have hs := standard_real_kernel_small_counts choices
  refine ⟨⟨_, (hc 2).1, ?_⟩, ⟨_, (hc 3).1, ?_⟩, fun n hn => ⟨_, (hc n).1, ?_⟩⟩
  · rw [(hc 2).2, hs.2.2.2.1]
    all_goals norm_num
  · rw [(hc 3).2, hs.2.2.2.2.2.2.2.2.1]
    all_goals norm_num
  · rw [(hc n).2, real_kernel_fine_cost choices n hn]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℕ) ^ (m + 4) = 16 * 2 ^ m := by rw [pow_add]; ring
    have hsub1 : 240 * (m + 4) - 679 = 240 * m + 281 := Nat.sub_eq_of_eq_add (by ring)
    have hsub2 : 240 * (m + 4) - 663 = 240 * m + 297 := Nat.sub_eq_of_eq_add (by ring)
    rw [hsub1, hsub2, h2]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : (240 * m + 281) * 2 ^ m + 45 + (16 * 2 ^ m - 1) =
        (240 * m + 297) * 2 ^ m + 44 := by
      zify [show 1 ≤ 16 * 2 ^ m by omega]
      ring
    exact this.le

theorem real_multiplication_operations : Statements.RealMultiplicationOperations := by
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  have hc := standard_multiplication_correct choices
  have hs := standard_multiplication_small_counts choices
  refine ⟨⟨_, hc 1, ?_⟩, ⟨_, hc 2, ?_⟩, ⟨_, hc 3, ?_⟩, fun n hn => ⟨_, hc n, ?_⟩⟩
  · rw [hs.2.2.2.1]
  · rw [hs.2.2.2.2.2.2.2.2.1]
  · rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · have hm := (standard_multiplication_closed_counts choices n hn).2.2.2
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel] at hm ⊢
    have hsub : 240 * (m + 4) - 583 = 240 * m + 377 := Nat.sub_eq_of_eq_add (by ring)
    rw [hsub]
    have hm' : ((standardMultiplicationProgram choices (m + 4)).fineCost : ℤ) =
        ((240 * m + 377) * 2 ^ m + 40 : ℕ) := by push_cast at hm ⊢; linear_combination hm
    exact (Nat.cast_inj.mp hm').le

theorem real_associator_operations : Statements.RealAssociatorOperations := by
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  have hc := fun n => associator_program_counts n (standardMultiplicationProgram choices n)
    (standard_multiplication_correct choices n)
  have hs := standard_multiplication_small_counts choices
  refine ⟨⟨_, (hc 1).1, ?_⟩, ⟨_, (hc 2).1, ?_⟩, ⟨_, (hc 3).1, ?_⟩, fun n hn => ⟨_, (hc n).1, ?_⟩⟩
  · rw [(hc 1).2, hs.2.2.2.1]
    all_goals norm_num
  · rw [(hc 2).2, hs.2.2.2.2.2.2.2.2.1]
    all_goals norm_num
  · rw [(hc 3).2, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    all_goals norm_num
  · rw [(hc n).2]
    have hm := (standard_multiplication_closed_counts choices n hn).2.2.2
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel] at hm ⊢
    have hsub : 960 * (m + 4) - 2316 = 960 * m + 1524 := Nat.sub_eq_of_eq_add (by ring)
    rw [hsub]
    have h2 : (2 : ℕ) ^ (m + 4) = 16 * 2 ^ m := by rw [pow_add]; ring
    rw [h2]
    have hm' : ((standardMultiplicationProgram choices (m + 4)).fineCost : ℤ) =
        (240 * m + 377) * 2 ^ m + 40 := by push_cast at hm ⊢; linear_combination hm
    have : ((4 * (standardMultiplicationProgram choices (m + 4)).fineCost + 16 * 2 ^ m : ℕ) : ℤ) =
        (((960 * m + 1524) * 2 ^ m + 160 : ℕ) : ℤ) := by
      push_cast
      rw [hm']
      ring
    exact (Nat.cast_inj.mp this).le

end MachineProofs.CayleyDicksonOperations.Proofs
