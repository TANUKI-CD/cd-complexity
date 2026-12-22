module

public import specs.«2609.11588».KernelProgram
public import proofs.«2609.11588».KernelStep

/-! Proofs of the expanded recursive program family specified in
`specs/2609.11588/KernelProgram.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem kernel_zero_program_correct : Statements.KernelZeroProgramCorrect (R := R) (S := S) := by
  intro model n
  have h := tabulate_program_counts (R := R) (ι := Bool × CoefficientIndex model n)
    1 (fun _ => 0) (fun _ : CoefficientIndex model n => .constant 0)
  refine ⟨?_, ?_, ?_, h.2.2⟩
  · exact tabulate_program_correct 1 (fun _ => 0) (fun _ => .constant 0)
  · simpa only [kernelZeroProgram, InputOperation.cost, Finset.sum_const_zero] using h.1
  · simpa only [kernelZeroProgram, InputOperation.variableProducts, Finset.sum_const_zero] using h.2.1

theorem kernel_zero_program_decode : Statements.KernelZeroProgramDecode (R := R) (S := S) := by
  intro model n input
  rw [(kernel_zero_program_correct model n).1 input]
  funext i
  exact (coefficientDecode model).map_zero

theorem kernel_program_correct : Statements.KernelProgramCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact kernel_zero_program_decode model 0
    | succ n =>
      cases n with
      | zero => exact kernel_zero_program_decode model 1
      | succ n =>
        cases n with
        | zero => exact nonrecursive_extension_correct model μ 1
        | succ n =>
          intro input
          change decodeArray model ((kernelStepProgram model μ half (ρ (n + 3))
            (ρinv (n + 3)) (n + 2) (kernelProgram model μ half ρ ρinv (n + 2))).run input) = _
          rw [(kernel_step_program_correct model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2) _).1 input]
          exact (kernel_step_decode_result model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2) _
            (recursiveAlternating (fun k => algebraMap R S (μ k)) half ρ ρinv (n + 2))
            (ih (n + 2) (by omega)) input).trans
              (kernel_step_value_recursion _ half ρ ρinv n _ _)

theorem kernel_program_separated : Statements.KernelProgramSeparated (R := R) (S := S) := by
  intro model μ half ρ ρinv n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact program_zero_products_separated _ (kernel_zero_program_correct model 0).2.2.1
    | succ n =>
      cases n with
      | zero => exact program_zero_products_separated _ (kernel_zero_program_correct model 1).2.2.1
      | succ n =>
        cases n with
        | zero => exact (nonrecursive_extension_counts model μ 1).1
        | succ n =>
          exact kernel_step_separated model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2) _
            (ih (n + 2) (by omega))

theorem kernel_program_variable_products : Statements.KernelProgramVariableProducts (R := R) (S := S) := by
  intro model μ half ρ ρinv n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (kernel_zero_program_correct model 0).2.2.1
    | succ n =>
      cases n with
      | zero => exact (kernel_zero_program_correct model 1).2.2.1
      | succ n =>
        cases n with
        | zero =>
          change (nonrecursiveExtensionProgram model μ 1).variableProducts = _
          rw [(nonrecursive_extension_counts model μ 1).2.2.1]
          norm_num
          ring
        | succ n =>
          change (kernelStepProgram model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2) _).variableProducts = _
          rw [(kernel_step_program_correct model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2) _).2.2,
            ih (n + 2) (by omega)]
          rw [show n + 2 - 1 = n + 1 by omega,
            show n + 1 + 1 + 1 - 1 = n + 2 by omega]
          simp only [pow_succ]
          ring

theorem kernel_program_resources : Statements.KernelProgramResources (R := R) (S := S) := by
  intro model μ half ρ ρinv n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      change (kernelZeroProgram model 0).cost ≤ _ ∧ (kernelZeroProgram model 0).auxiliaryStorage ≤ _
      rw [(kernel_zero_program_correct model 0).2.1, (kernel_zero_program_correct model 0).2.2.2]
      simp only [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.le_refl, true_and]
      dsimp [kernelStorageConstant]
      omega
    | succ n =>
      cases n with
      | zero =>
        change (kernelZeroProgram model 1).cost ≤ _ ∧ (kernelZeroProgram model 1).auxiliaryStorage ≤ _
        rw [(kernel_zero_program_correct model 1).2.1, (kernel_zero_program_correct model 1).2.2.2]
        constructor
        · exact Nat.zero_le _
        · dsimp [kernelStorageConstant]
          omega
      | succ n =>
        cases n with
        | zero =>
          change (nonrecursiveExtensionProgram model μ 1).cost ≤ _ ∧
            (nonrecursiveExtensionProgram model μ 1).auxiliaryStorage ≤ _
          rw [(nonrecursive_extension_counts model μ 1).2.1,
            (nonrecursive_extension_counts model μ 1).2.2.2]
          norm_num [kernelTimeConstant, kernelStorageConstant]
          constructor <;> omega
        | succ n =>
          change (kernelStepProgram model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2) _).cost ≤ _ ∧
            (kernelStepProgram model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2) _).auxiliaryStorage ≤ _
          rw [(kernel_step_program_correct model μ half (ρ (n + 3)) (ρinv (n + 3)) (n + 2) _).2.1,
            kernel_step_storage]
          have ht := (ih (n + 2) (by omega)).1
          have hs := (ih (n + 2) (by omega)).2
          have hp : 0 < 2 ^ (n + 2) := pow_pos (by decide) _
          constructor
          · calc
              _ ≤ 2 * (kernelTimeConstant model * (n + 2) * 2 ^ (n + 2)) +
                  (34 * model.dimension ^ 2 + 12 * model.dimension ^ 3) * 2 ^ (n + 2) := by omega
              _ = kernelTimeConstant model * (n + 3) * 2 ^ (n + 3) := by
                simp only [kernelTimeConstant, pow_succ]
                ring
          · calc
              _ ≤ kernelStorageConstant model * 2 ^ (n + 2) +
                  (12 * model.dimension ^ 3 + 26 * model.dimension ^ 2 + 18 * model.dimension) * 2 ^ (n + 2) + 10 := by omega
              _ ≤ kernelStorageConstant model * 2 ^ (n + 2) +
                  (12 * model.dimension ^ 3 + 26 * model.dimension ^ 2 + 18 * model.dimension) * 2 ^ (n + 2) + 10 * 2 ^ (n + 2) := by omega
              _ = kernelStorageConstant model * 2 ^ (n + 3) := by
                simp only [kernelStorageConstant, pow_succ]
                ring

end MachineProofs.CayleyDickson.Proofs
