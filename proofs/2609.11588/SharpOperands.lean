module

public import specs.«2609.11588».SharpOperands
public import proofs.«2609.11588».CoefficientArithmetic

/-! Proofs of shared fixed-root operand preparation specified in
`specs/2609.11588/SharpOperands.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

theorem sharp_operand_scale_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpOperandScaleCorrect (R := R) (S := S) (κ := κ) := by
  intro model ρ
  have h := efficient_matrix_program_correct (coefficientPivot model)
    (sharpOperandScaleRead (κ := κ) model) (sharpOperandScaleMatrix model ρ)
  refine ⟨efficient_matrix_program_computes_linear_map (coefficientPivot model)
    (sharpOperandScaleRead model) (sharpOperandScaleMatrix model ρ), h.2.2.1, ?_, ?_, ?_⟩
  · simpa only [sharpOperandScaleProgram, SharpOperandScaleIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using h.2.2.2.1
  · simpa only [sharpOperandScaleProgram, SharpOperandScaleIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_two,
      Nat.mul_assoc] using h.2.2.2.2.1
  · simpa only [sharpOperandScaleProgram, SharpOperandScaleIndex, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_two,
      Nat.mul_assoc] using h.2.2.2.2.2

theorem sharp_operand_scale_value : Statements.SharpOperandScaleValue (R := R) (S := S) (κ := κ) := by
  intro model ρ input o
  simp only [sharpOperandScaleMap, efficientMatrixMap, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, sharpOperandScaleMatrix, sharpOperandScaleRead,
    coefficientFixedMultiply, coefficientLinearCombination]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem sharp_operand_placements [Fintype κ] : Statements.SharpOperandPlacements (R := R) (S := S) (κ := κ) := by
  intro model ρ
  constructor
  · simp [SafePlacement, Function.Injective]
  · constructor
    · exact Sum.inr_injective
    · intro j o he
      rcases j with ⟨side, j⟩
      cases side <;> simp [sharpOperandFinalInputs] at he

theorem sharp_operand_final_counts [Fintype κ] :
    Statements.SharpOperandFinalCounts (R := R) (S := S) (κ := κ) := by
  intro model ρ
  have hm := placed_array_counts (sharpOperandFinalInputs (κ := κ) model ρ)
    (Sum.inr : SharpOperandOutput model κ → SharpOperandRegisters (κ := κ) model ρ)
    (id : Option (Fin (sharpOperandScaleProgram (κ := κ) model ρ).constantCount) → _) Finset.univ.toList
    (sharpOperandFinalRow model ρ)
  have hl := placed_array_linear_counts (sharpOperandFinalInputs (κ := κ) model ρ)
    (Sum.inr : SharpOperandOutput model κ → SharpOperandRegisters (κ := κ) model ρ)
    (id : Option (Fin (sharpOperandScaleProgram (κ := κ) model ρ).constantCount) → _) Finset.univ.toList
    (sharpOperandFinalRow model ρ)
  have hz (o : SharpOperandOutput model κ) : (sharpOperandFinalRow model ρ o).variableProducts = 0 := by
    unfold sharpOperandFinalRow; split <;> rfl
  have ha (o : SharpOperandOutput model κ) : (sharpOperandFinalRow model ρ o).additions = 1 := by
    unfold sharpOperandFinalRow; split <;> rfl
  have he (o : SharpOperandOutput model κ) : (sharpOperandFinalRow model ρ o).fixedScalarProducts = 0 := by
    unfold sharpOperandFinalRow; split <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [sharpOperandFinal, hz] using hm.2
  · simpa [sharpOperandFinal, ha, SharpOperandOutput, ← Nat.mul_assoc] using hl.1
  · simpa [sharpOperandFinal, he] using hl.2

theorem sharp_operand_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpOperandScheduleCorrect (R := R) (S := S) (κ := κ) := by
  intro model ρ state o
  let p := sharpOperandScaleProgram (κ := κ) model ρ
  let s := Schedule.execute p.callConstants (sharpOperandScaleCall model ρ) state
  have hp (j : SharpOperandScaleIndex model κ) : s (.inr (.inl (.inl j))) =
      sharpOperandScaleMap model ρ (fun a => state (.inl a)) j := by
    have h := placed_program_call_correct p Sum.inl
      (Sum.inl : (SharpOperandScaleIndex model κ ⊕ Fin p.workspace) → SharpOperandRegisters (κ := κ) model ρ) id
      (sharp_operand_placements model ρ).1 p.callConstants rfl state j
    exact h.trans (congrFun ((sharp_operand_scale_correct model ρ).1 (fun a => state (.inl a))) j)
  have hf := placed_array_execution (sharpOperandFinalInputs (κ := κ) model ρ)
    (Sum.inr : SharpOperandOutput model κ → SharpOperandRegisters (κ := κ) model ρ)
    (id : Option (Fin p.constantCount) → Option (Fin p.constantCount)) (sharp_operand_placements model ρ).2
    p.callConstants Finset.univ.toList (sharpOperandFinalRow model ρ) s o
  have hfin : Schedule.execute p.callConstants (sharpOperandFinal model ρ) s (.inr (.inr o)) =
      (sharpOperandFinalRow model ρ o).eval p.callConstants (fun j => s (sharpOperandFinalInputs model ρ j)) := by
    simpa [sharpOperandFinal] using hf
  rw [sharpOperandSchedule, execute_append]
  refine hfin.trans ?_
  rcases o with ⟨⟨sign, side, i⟩, h⟩
  cases sign <;>
    simp only [sharpOperandFinalRow, sharpOperandFinalInputs, Bool.false_eq_true, ite_false, ite_true,
      InputOperation.eval, sharpOperandMap, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
  all_goals
    rw [hp]
    simp only [s, execute_input]

theorem sharp_operand_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpOperandProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model ρ input
  let p := sharpOperandScaleProgram (κ := κ) model ρ
  have h := assemble_program_correct (Fintype.equivFin (SharpOperandRegisters (κ := κ) model ρ))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpOperandSchedule model ρ)
    (fun o => .inr (.inr o))
  ext o
  exact (congrFun (h input) o).trans (sharp_operand_schedule_correct model ρ (Sum.elim input (fun _ => 0)) o)

theorem sharp_operand_program_decode [Fintype κ] [DecidableEq κ] :
    Statements.SharpOperandProgramDecode (R := R) (S := S) (κ := κ) := by
  intro model ρ input sign side i
  rw [sharp_operand_program_correct model ρ input]
  have hv : (fun h => sharpOperandMap model ρ input ((sign, (side, i)), h)) =
      if sign then (fun h => input (side, (.inl i, h))) -
        coefficientFixedMultiply model ρ (fun h => input (side, (.inr (.inr i), h)))
      else (fun h => input (side, (.inl i, h))) +
        coefficientFixedMultiply model ρ (fun h => input (side, (.inr (.inr i), h))) := by
    funext h
    cases sign <;> simp [sharpOperandMap, sharp_operand_scale_value]
  change coefficientDecode model (fun h => sharpOperandMap model ρ input ((sign, (side, i)), h)) = _
  rw [hv]
  cases sign with
  | false =>
    exact ((coefficientDecode model).map_add _ _).trans (congrArg
      (fun z => coefficientDecode model (fun h => input (side, (.inl i, h))) + z)
      (decode_fixed_multiply model ρ (fun h => input (side, (.inr (.inr i), h)))))
  | true =>
    exact ((coefficientDecode model).map_sub _ _).trans (congrArg
      (fun z => coefficientDecode model (fun h => input (side, (.inl i, h))) - z)
      (decode_fixed_multiply model ρ (fun h => input (side, (.inr (.inr i), h)))))

theorem sharp_operand_program_resources [Fintype κ] [DecidableEq κ] :
    Statements.SharpOperandProgramResources (R := R) (S := S) (κ := κ) := by
  intro model ρ
  let p := sharpOperandScaleProgram (κ := κ) model ρ
  have hp := sharp_operand_scale_correct (κ := κ) model ρ
  have hf := sharp_operand_final_counts (κ := κ) model ρ
  have hcall := placed_program_call_counts p
    (Sum.inl : (Bool × (SharpBIndex κ × Fin model.dimension)) →
      (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpOperandRegisters (κ := κ) model ρ)
    Sum.inl (id : Option (Fin p.constantCount) → Option (Fin p.constantCount))
  have hlin := placed_program_call_linear_counts p
    (Sum.inl : (Bool × (SharpBIndex κ × Fin model.dimension)) →
      (Bool × (SharpBIndex κ × Fin model.dimension)) ⊕ SharpOperandRegisters (κ := κ) model ρ)
    Sum.inl (id : Option (Fin p.constantCount) → Option (Fin p.constantCount))
  have hc := assemble_program_counts (Fintype.equivFin (SharpOperandRegisters (κ := κ) model ρ))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpOperandSchedule model ρ) (fun o => .inr (.inr o))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpOperandRegisters (κ := κ) model ρ))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (sharpOperandSchedule model ρ) (fun o => .inr (.inr o))
  have hM : (sharpOperandProgram (κ := κ) model ρ).variableProducts = 0 := by
    refine hc.2.1.trans ?_
    rw [sharpOperandSchedule, (schedule_append_counts _ _).2, hf.1, Nat.add_zero]
    exact hcall.2.trans hp.2.1
  refine ⟨program_zero_products_separated _ hM, hM, ?_, ?_, ?_⟩
  · refine hl.1.trans ?_
    rw [sharpOperandSchedule, (schedule_linear_counts_append _ _).1, hf.2.1]
    exact congrArg (fun a => a + 4 * Fintype.card κ * model.dimension) (hlin.1.trans hp.2.2.1)
  · refine hl.2.trans ?_
    rw [sharpOperandSchedule, (schedule_linear_counts_append _ _).2, hf.2.2, Nat.add_zero]
    exact hlin.2.trans hp.2.2.2.1
  · have hs : (sharpOperandProgram (κ := κ) model ρ).auxiliaryStorage =
        p.auxiliaryStorage + 6 * Fintype.card κ * model.dimension + 1 := by
      refine hc.2.2.trans ?_
      simp only [SharpOperandRegisters, SharpOperandScaleIndex, SharpOperandOutput, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, Program.auxiliaryStorage]
      ring
    rw [hs, hp.2.2.2.2]
    ring

theorem sharp_operand_program_source_bounds [Fintype κ] [DecidableEq κ] :
    Statements.SharpOperandProgramSourceBounds (R := R) (S := S) (κ := κ) := by
  intro model ρ
  have h := sharp_operand_program_resources (κ := κ) model ρ
  have hb := coefficient_fixed_source_bounds model ρ
  have hc := efficient_coefficient_fixed_correct model ρ
  rw [hc.2.2.1] at hb
  have hA := Nat.mul_le_mul_left (2 * Fintype.card κ) hb.2.1
  have hE := Nat.mul_le_mul_left (2 * Fintype.card κ) (show model.dimension ^ 2 ≤ model.dimension ^ 3 + model.dimension ^ 2 by omega)
  constructor
  · rw [h.2.2.1]
    nlinarith only [hA]
  · rw [h.2.2.2.1]
    nlinarith only [hE]

end MachineProofs.CayleyDickson.Proofs
