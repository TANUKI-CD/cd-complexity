module

public import specs.«2609.11588».RecursiveLinear
public import proofs.«2609.11588».SparseExtension
public import proofs.«2609.11588».NonrecursiveProgram

/-! Proofs of the counted operand and recombination stages specified
in `specs/2609.11588/RecursiveLinear.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem operand_expansion (ρ : S) : Statements.OperandExpansion ρ := by
  intro n x i
  simp only [sparseKeys, Finset.sum_map_toList, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp [operandRow, operandColumn, operandWeight]
  rw [← imaginary_mask_apply]
  simp only [left, right]
  ring

theorem operand_program_correct : Statements.OperandProgramCorrect (R := R) (S := S) := by
  intro model ρ n
  have h := lifted_linear_program_correct model (operandRow n) (operandColumn n) (operandWeight ρ n)
  have he : Fintype.card (OperandEdge n) = 2 * 2 ^ n := by simp [OperandEdge, Fintype.card_prod]
  have ho : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  refine ⟨h.2.1, ?_, h.2.2.1.trans ?_, h.2.2.2.1, h.2.2.2.2.trans ?_⟩
  · intro input
    have hd := lifted_linear_program_decode model (operandRow n) (operandColumn n) (operandWeight ρ n) input
    refine hd.trans ?_
    funext i
    exact operand_expansion ρ n _ i
  · rw [he]
    ring
  · rw [he, ho]
    ring

theorem operand_linear_map_decode : Statements.OperandLinearMapDecode (R := R) (S := S) := by
  intro model ρ n input
  have h := (operand_program_correct model ρ n).2.1 input
  rw [(operand_program_correct model ρ n).1 input] at h
  exact h

theorem recombination_expansion (half ρinv : S) : Statements.RecombinationExpansion half ρinv := by
  intro n input i
  rcases (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective i with ⟨⟨side, j⟩, rfl⟩
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  cases side
  all_goals
    simp only [sparseKeys, Finset.sum_map_toList, Finset.sum_filter, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp [recombinationRow, recombinationColumn, recombinationWeight, recombinationValue, pair, Fin.cons_inj]
    ring

theorem recombination_program_correct : Statements.RecombinationProgramCorrect (R := R) (S := S) := by
  intro model half ρinv n
  have h := lifted_linear_program_correct model (recombinationRow n) (recombinationColumn n)
    (recombinationWeight half ρinv n)
  have he : Fintype.card (RecombinationEdge n) = 6 * 2 ^ n := by
    simp [RecombinationEdge, Fintype.card_sum, Fintype.card_prod, pow_succ]
    ring
  have ho : Fintype.card (Fin (n + 1) → Bool) = 2 * 2 ^ n := by simp [pow_succ, Nat.mul_comm]
  refine ⟨h.2.1, ?_, h.2.2.1.trans ?_, h.2.2.2.1, h.2.2.2.2.trans ?_⟩
  · intro input
    have hd := lifted_linear_program_decode model (recombinationRow n) (recombinationColumn n)
      (recombinationWeight half ρinv n) input
    refine hd.trans ?_
    funext i
    exact recombination_expansion half ρinv n _ i
  · rw [he]
    ring
  · rw [he, ho]
    ring

end MachineProofs.CayleyDickson.Proofs
