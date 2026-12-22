module

public import specs.«2609.11588».StandardComplexCounts
public import proofs.«2609.11588».StandardComplexKernel

/-! Proofs of the actual recursive kernel's closed fine counts
specified in `specs/2609.11588/StandardComplexCounts.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem standard_complex_kernel_closed_counts : Statements.StandardComplexKernelClosedCounts := by
  intro choices k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hs := standard_complex_kernel_small_counts choices
    rw [hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1]
    norm_num
  | succ k hk ih =>
    have hr := standard_complex_kernel_recurrences choices k hk
    have hp : 1 ≤ 2 ^ k := by have h : 0 < 2 ^ k := pow_pos (by decide) _; omega
    have hcast : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
      rw [Nat.cast_sub hp, Nat.cast_pow]
      norm_num
    have hpow2 : (2 : ℤ) ^ k = 4 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega]
      rw [pow_add]
      ring
    have hpow3 : (2 : ℤ) ^ k = 8 * 2 ^ (k - 3) := by
      conv_lhs => rw [show k = (k - 3) + 3 by omega]
      rw [pow_add]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hr.1]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcast]
      rw [ih.1, hpow2, show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
      ring
    · rw [hr.2.1]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcast]
      rw [ih.2.1, hpow2, show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
      ring
    · rw [hr.2.2.1]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcast]
      rw [ih.2.2, hpow3, show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ]
      ring

theorem standard_complex_kernel_fine_total : Statements.StandardComplexKernelFineTotal := by
  intro choices k hk
  have h := standard_complex_kernel_closed_counts choices k hk
  have hp : (2 : ℤ) ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]
    ring
  rw [(fine_program_counts (standardComplexKernelProgram choices k)).1,
    Nat.cast_add, Nat.cast_add, h.1, h.2.1, h.2.2, hp]
  ring

end MachineProofs.CayleyDickson.Proofs
