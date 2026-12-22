module

public import specs.«2609.11588».StandardComplexNode
public import proofs.«2609.11588».StandardComplexLinear
public import proofs.Arithmetic.FineJoins

/-! Proofs of the complete standard complex recursive node
specified in `specs/2609.11588/StandardComplexNode.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe v
variable {κ : Type v}

theorem standard_complex_recursive_calls_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexRecursiveCallsCorrect (κ := κ) := by
  intro child input
  have h := compose_program_correct (standardComplexOperandProgram (κ := κ)) (batchProgram child 2) input
  change (standardComplexRecursiveCalls child).run input =
    (batchProgram child 2).run (standardComplexOperandProgram.run input) at h
  rw [standard_complex_operand_correct, batch_program_correct] at h
  rw [h]
  funext o
  apply congrFun (congrArg child.run ?_) o.2
  funext ⟨side, i⟩
  cases side <;> rfl

theorem standard_complex_recursive_calls_counts [Fintype κ] :
    Statements.StandardComplexRecursiveCallsCounts (κ := κ) := by
  intro child
  have hp := standard_complex_operand_counts (κ := κ)
  have hb := batch_program_counts child 2
  have hbf := fine_batch_program_counts child 2
  have hc := compose_program_counts (standardComplexOperandProgram (κ := κ)) (batchProgram child 2)
  have hf := fine_compose_program_counts (standardComplexOperandProgram (κ := κ)) (batchProgram child 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (composeProgram _ _).variableProducts = _
    rw [hc.2.1, hp.1, hb.2.1, Nat.zero_add]
  · change (composeProgram _ _).additions = _
    rw [hc.2.2.1, hp.2.1, hb.2.2.1]
    omega
  · change (composeProgram _ _).fineFixedScalarProducts = _
    rw [hf.2, hp.2.2.1, hbf.2, Nat.zero_add]
  · change (composeProgram _ _).fineCost = _
    rw [hf.1, hp.2.2.2.1, hbf.1]
    omega
  · calc
      (standardComplexRecursiveCalls child).auxiliaryStorage =
          standardComplexOperandProgram.auxiliaryStorage + (batchProgram child 2).auxiliaryStorage +
          Fintype.card (StandardComplexOperandOutput κ) + Fintype.card (Fin 2 × (κ × Bool)) + 2 := hc.2.2.2.2
      _ = child.auxiliaryStorage + 18 * Fintype.card κ + 3 := by
        rw [hp.2.2.2.2, hb.2.2.2.2]
        simp only [StandardComplexOperandOutput, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega

theorem standard_complex_recursive_calls_separated [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexRecursiveCallsSeparated (κ := κ) := by
  intro child hc
  exact compose_separated_pre_linear (standardComplexOperandProgram (κ := κ)) (batchProgram child 2)
    standardComplexOperandMap standardComplexOperandMap standard_complex_operand_counts.1
    (batch_program_separated child hc 2) standard_complex_operand_correct

theorem standard_complex_node_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexNodeCorrect (κ := κ) := by
  intro pivot child input
  have hs : (standardComplexNodeStages pivot child).run input = standardComplexNodeRaw child input := by
    have h := join_program_correct (standardComplexBProgram pivot) (standardComplexRecursiveCalls child) input
    change (standardComplexNodeStages pivot child).run input =
      Sum.elim ((standardComplexBProgram pivot).run input) ((standardComplexRecursiveCalls child).run input) at h
    rw [standard_complex_b_program_correct, standard_complex_recursive_calls_correct] at h
    exact h
  have h := compose_program_correct (standardComplexNodeStages pivot child)
    (standardComplexRecombinationProgram (κ := κ)) input
  change (standardComplexNodeProgram pivot child).run input =
    standardComplexRecombinationProgram.run ((standardComplexNodeStages pivot child).run input) at h
  rw [hs, standard_complex_recombination_correct] at h
  exact h

theorem standard_complex_node_complex [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexNodeComplex (κ := κ) := by
  intro pivot child input i
  have hd : standardComplexRecombinationDecoded (standardComplexNodeRaw child input) =
      standardComplexNodeDecoded child input := by
    funext o
    cases o with
    | inl o =>
      have h := standard_complex_b_program_complex pivot input o
      rw [standard_complex_b_program_correct] at h
      exact h
    | inr o => rfl
  rw [standard_complex_node_correct]
  exact (standard_complex_recombination_decode _ i).trans
    (congrArg (fun values => sharpRecombinationValue (1 / 2) (-(Complex.I / 2)) values i) hd)

theorem standard_complex_node_counts [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexNodeCounts (κ := κ) := by
  intro pivot child
  have hb := standard_complex_b_program_counts pivot
  have hr := standard_complex_recursive_calls_counts child
  have hl := standard_complex_recombination_counts (κ := κ)
  have hp := join_program_counts (standardComplexBProgram pivot) (standardComplexRecursiveCalls child)
  have hpf := fine_join_program_counts (standardComplexBProgram pivot) (standardComplexRecursiveCalls child)
  have hc := compose_program_counts (standardComplexNodeStages pivot child)
    (standardComplexRecombinationProgram (κ := κ))
  have hf := fine_compose_program_counts (standardComplexNodeStages pivot child)
    (standardComplexRecombinationProgram (κ := κ))
  have hq : Fintype.card (SharpBIndex κ) = 2 * Fintype.card κ + 1 := by
    simp only [SharpBIndex, Fintype.card_sum, Fintype.card_unit]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (composeProgram _ _).variableProducts = _
    rw [hc.2.1, standardComplexNodeStages, hp.2.1, hb.1, hr.1, hl.1]
    omega
  · change (composeProgram _ _).additions = _
    rw [hc.2.2.1, standardComplexNodeStages, hp.2.2.1, hb.2.1, hr.2.1, hl.2.1]
    omega
  · change (composeProgram _ _).fineFixedScalarProducts = _
    rw [hf.2, standardComplexNodeStages, hpf.2, hb.2.2.1, hr.2.2.1, hl.2.2.1]
    omega
  · change (composeProgram _ _).fineCost = _
    rw [hf.1, standardComplexNodeStages, hpf.1, hb.2.2.2.1, hr.2.2.2.1, hl.2.2.2.1]
    omega
  · calc
      (standardComplexNodeProgram pivot child).auxiliaryStorage =
          (standardComplexNodeStages pivot child).auxiliaryStorage + standardComplexRecombinationProgram.auxiliaryStorage +
          Fintype.card (StandardComplexRecombinationInput κ) + Fintype.card (SharpBIndex κ × Bool) + 2 := hc.2.2.2.2
      _ = child.auxiliaryStorage + 104 * Fintype.card κ + 50 := by
        rw [standardComplexNodeStages, hp.2.2.2.2, hb.2.2.2.2, hr.2.2.2.2, hl.2.2.2.2]
        simp only [StandardComplexRecombinationInput, StandardBComplexOutput, Fintype.card_sum,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hq]
        omega

theorem standard_complex_node_separated [Fintype κ] [DecidableEq κ] :
    Statements.StandardComplexNodeSeparated (κ := κ) := by
  intro pivot child hc
  have hs := join_program_separated (standardComplexBProgram pivot) (standardComplexRecursiveCalls child)
    (standard_complex_b_program_separated pivot) (standard_complex_recursive_calls_separated child hc)
  exact compose_separated_post_linear (standardComplexNodeStages pivot child)
    (standardComplexRecombinationProgram (κ := κ)) hs standard_complex_recombination_counts.1

end MachineProofs.CayleyDickson.Proofs
