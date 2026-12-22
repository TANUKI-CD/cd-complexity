module

public import specs.«2609.11588».SharpRecombination
public import proofs.«2609.11588».SharpOperands

/-! Proofs of sharp recursive recombination specified in
`specs/2609.11588/SharpRecombination.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

theorem sharp_recombination_scale_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationScaleCorrect (R := R) (S := S) (κ := κ) := by
  intro model c
  have h := efficient_matrix_program_correct (coefficientPivot model)
    (fun o : κ × Fin model.dimension => fun h => (o.1, h)) (fun o h => model.represent (c * model.generator h) o.2)
  refine ⟨efficient_matrix_program_computes_linear_map (coefficientPivot model) _ _, h.2.2.1, ?_, ?_, ?_, ?_⟩
  · simpa only [sharpRecombinationScaleProgram, Fintype.card_prod, Fintype.card_fin] using h.2.2.2.1
  · simpa only [sharpRecombinationScaleProgram, Fintype.card_prod, Fintype.card_fin, pow_two, Nat.mul_assoc] using h.2.2.2.2.1
  · simp only [sharpRecombinationScaleProgram, efficientMatrixProgram, assembleProgram,
      Fintype.card_option, Fintype.card_prod, Fintype.card_fin, pow_two, Nat.mul_assoc]
  · simp only [sharpRecombinationScaleProgram, efficientMatrixProgram, assembleProgram, MatrixRegisters,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem sharp_recombination_scale_value : Statements.SharpRecombinationScaleValue (R := R) (S := S) (κ := κ) := by
  intro model c input o
  simp only [sharpRecombinationScaleMap, efficientMatrixMap, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, coefficientFixedMultiply, coefficientLinearCombination]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem sharp_recombination_placements [Fintype κ] :
    Statements.SharpRecombinationPlacements (R := R) (S := S) (κ := κ) := by
  intro model c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [SafePlacement, Function.Injective, sharpRecombinationPairInputs, sharpRecombinationPairFrame]
  · simp [SafePlacement, Function.Injective, sharpRecombinationHalfInputs, sharpRecombinationPairFrame,
      sharpRecombinationHalfFrame]
  · simp [SafePlacement, Function.Injective, sharpRecombinationScaleInputs, sharpRecombinationPairFrame,
      sharpRecombinationScaleFrame]
  · constructor
    · intro a b h
      exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
    · intro j o he
      rcases j with ⟨a | ⟨side, i⟩, h⟩
      · simp [sharpRecombinationFinalInputs, sharpRecombinationFinalFrame] at he
      · cases side <;> simp [sharpRecombinationFinalInputs, sharpRecombinationFinalFrame,
          sharpRecombinationHalfFrame, sharpRecombinationScaleFrame] at he

theorem sharp_recombination_pairs_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationPairsCorrect (R := R) (S := S) (κ := κ) := by
  intro model half c state o
  have h := placed_array_execution (sharpRecombinationPairInputs (κ := κ) model c) (sharpRecombinationPairFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) (sharp_recombination_placements model c).1
    (sharpRecombinationConstants model half c) Finset.univ.toList (sharpRecombinationPairRow model c) state o
  rcases o with ⟨⟨side, i⟩, hidx⟩
  cases side <;> simpa [sharpRecombinationPairs, sharpRecombinationPairRow, InputOperation.eval,
    sharpRecombinationPairInputs] using h

theorem sharp_recombination_half_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationHalfCorrect (R := R) (S := S) (κ := κ) := by
  intro model half c state o
  have h := placed_array_execution (sharpRecombinationHalfInputs (κ := κ) model c) (sharpRecombinationHalfFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) (sharp_recombination_placements model c).2.1
    (sharpRecombinationConstants model half c) Finset.univ.toList
    (fun o => (InputOperation.scale (.inl ()) o : InputOperation (κ × Fin model.dimension) (SharpRecombinationPool (κ := κ) model c))) state o
  simpa [sharpRecombinationHalf, InputOperation.eval, sharpRecombinationConstants] using h

theorem sharp_recombination_final_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationFinalCorrect (R := R) (S := S) (κ := κ) := by
  intro model half c state o
  have h := placed_array_execution (sharpRecombinationFinalInputs (κ := κ) model c) (sharpRecombinationFinalFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) (sharp_recombination_placements model c).2.2.2
    (sharpRecombinationConstants model half c) Finset.univ.toList (sharpRecombinationFinalRow model c) state o
  simpa [sharpRecombinationFinal] using h

theorem sharp_recombination_array_counts [Fintype κ] :
    Statements.SharpRecombinationArrayCounts (R := R) (S := S) (κ := κ) := by
  intro model c
  have hp := placed_array_counts (sharpRecombinationPairInputs (κ := κ) model c) (sharpRecombinationPairFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) Finset.univ.toList (sharpRecombinationPairRow model c)
  have hpl := placed_array_linear_counts (sharpRecombinationPairInputs (κ := κ) model c) (sharpRecombinationPairFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) Finset.univ.toList (sharpRecombinationPairRow model c)
  have hh := placed_array_counts (sharpRecombinationHalfInputs (κ := κ) model c) (sharpRecombinationHalfFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) Finset.univ.toList
    (fun o => (InputOperation.scale (.inl ()) o : InputOperation (κ × Fin model.dimension) (SharpRecombinationPool (κ := κ) model c)))
  have hhl := placed_array_linear_counts (sharpRecombinationHalfInputs (κ := κ) model c) (sharpRecombinationHalfFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) Finset.univ.toList
    (fun o => (InputOperation.scale (.inl ()) o : InputOperation (κ × Fin model.dimension) (SharpRecombinationPool (κ := κ) model c)))
  have hf := placed_array_counts (sharpRecombinationFinalInputs (κ := κ) model c) (sharpRecombinationFinalFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) Finset.univ.toList (sharpRecombinationFinalRow model c)
  have hfl := placed_array_linear_counts (sharpRecombinationFinalInputs (κ := κ) model c) (sharpRecombinationFinalFrame model c)
    (id : SharpRecombinationPool (κ := κ) model c → SharpRecombinationPool (κ := κ) model c) Finset.univ.toList (sharpRecombinationFinalRow model c)
  have hpm (o : SharpRecombinationPairs model κ) : (sharpRecombinationPairRow model c o).variableProducts = 0 := by
    unfold sharpRecombinationPairRow; split <;> rfl
  have hpa (o : SharpRecombinationPairs model κ) : (sharpRecombinationPairRow model c o).additions = 1 := by
    unfold sharpRecombinationPairRow; split <;> rfl
  have hpe (o : SharpRecombinationPairs model κ) : (sharpRecombinationPairRow model c o).fixedScalarProducts = 0 := by
    unfold sharpRecombinationPairRow; split <;> rfl
  have hfm (o : SharpBIndex κ × Fin model.dimension) : (sharpRecombinationFinalRow model c o).variableProducts = 0 := by
    rcases o with ⟨a | (_ | i), h⟩ <;> rfl
  have hfe (o : SharpBIndex κ × Fin model.dimension) : (sharpRecombinationFinalRow model c o).fixedScalarProducts = 0 := by
    rcases o with ⟨a | (_ | i), h⟩ <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sharpRecombinationPairs, hpm] using hp.2
  · simpa [sharpRecombinationPairs, hpa, SharpRecombinationPairs] using hpl.1
  · simpa [sharpRecombinationPairs, hpe] using hpl.2
  · simpa [sharpRecombinationHalf, InputOperation.variableProducts] using hh.2
  · simpa [sharpRecombinationHalf, InputOperation.additions] using hhl.1
  · simpa [sharpRecombinationHalf, InputOperation.fixedScalarProducts] using hhl.2
  · simpa [sharpRecombinationFinal, hfm] using hf.2
  · simpa [sharpRecombinationFinal, Fintype.sum_prod_type, SharpBIndex, Fintype.sum_sum_type,
      sharpRecombinationFinalRow, InputOperation.additions, two_mul, Nat.add_mul, Nat.mul_add] using hfl.1
  · simpa [sharpRecombinationFinal, hfe] using hfl.2

theorem sharp_recombination_map_values : Statements.SharpRecombinationMapValues (R := R) (S := S) (κ := κ) := by
  intro model half c input i h
  refine ⟨rfl, rfl, ?_⟩
  change input (.inl (.inr (.inr i)), h) -
    sharpRecombinationScaleMap model c (sharpRecombinationDifferenceMap model input) (i, h) = _
  rw [sharp_recombination_scale_value]
  rfl

theorem sharp_recombination_schedule_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationScheduleCounts (R := R) (S := S) (κ := κ) := by
  intro model c
  have hs := sharp_recombination_scale_correct (κ := κ) model c
  have ha := sharp_recombination_array_counts (κ := κ) model c
  have hc := placed_program_call_counts (sharpRecombinationScaleProgram (κ := κ) model c)
    (sharpRecombinationScaleInputs model c) (sharpRecombinationScaleFrame model c)
    (Sum.inr : Option (Fin (sharpRecombinationScaleProgram (κ := κ) model c).constantCount) → SharpRecombinationPool (κ := κ) model c)
  have hl := placed_program_call_linear_counts (sharpRecombinationScaleProgram (κ := κ) model c)
    (sharpRecombinationScaleInputs model c) (sharpRecombinationScaleFrame model c)
    (Sum.inr : Option (Fin (sharpRecombinationScaleProgram (κ := κ) model c).constantCount) → SharpRecombinationPool (κ := κ) model c)
  have hM : (sharpRecombinationScaleCall (κ := κ) model c).variableProducts = 0 := hc.2.trans hs.2.1
  have hA : (sharpRecombinationScaleCall (κ := κ) model c).additions =
      (Fintype.card κ * model.dimension) * (model.dimension - 1) := hl.1.trans hs.2.2.1
  have hE : (sharpRecombinationScaleCall (κ := κ) model c).fixedScalarProducts = Fintype.card κ * model.dimension ^ 2 := hl.2.trans hs.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [sharpRecombinationSchedule, (schedule_append_counts _ _).2, ha.1, ha.2.2.2.1, hM,
      ha.2.2.2.2.2.2.1, Nat.zero_add]
  · simp only [sharpRecombinationSchedule, (schedule_linear_counts_append _ _).1, ha.2.1, ha.2.2.2.2.1, hA,
      ha.2.2.2.2.2.2.2.1, Nat.add_zero]
    ring
  · simp only [sharpRecombinationSchedule, (schedule_linear_counts_append _ _).2, ha.2.2.1, ha.2.2.2.2.2.1, hE,
      ha.2.2.2.2.2.2.2.2, Nat.zero_add, Nat.add_zero]
    omega

theorem sharp_recombination_schedule_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationScheduleCorrect (R := R) (S := S) (κ := κ) := by
  intro model half c state o
  let p := sharpRecombinationScaleProgram (κ := κ) model c
  let C := sharpRecombinationConstants (κ := κ) model half c
  let s₁ := Schedule.execute C (sharpRecombinationPairs model c) state
  let s₂ := Schedule.execute C (sharpRecombinationHalf model c) s₁
  let s₃ := Schedule.execute C (sharpRecombinationScaleCall model c) s₂
  have hp₁ (j : SharpRecombinationPairs model κ) :
      s₁ (.inr (sharpRecombinationPairFrame model c j)) =
      if j.1.1 then state (.inl (.inr (false, j.1.2), j.2)) - state (.inl (.inr (true, j.1.2), j.2))
      else state (.inl (.inr (false, j.1.2), j.2)) + state (.inl (.inr (true, j.1.2), j.2)) :=
    sharp_recombination_pairs_correct model half c state j
  have hp₂ (j : SharpRecombinationPairs model κ) :
      s₂ (.inr (sharpRecombinationPairFrame model c j)) =
      if j.1.1 then state (.inl (.inr (false, j.1.2), j.2)) - state (.inl (.inr (true, j.1.2), j.2))
      else state (.inl (.inr (false, j.1.2), j.2)) + state (.inl (.inr (true, j.1.2), j.2)) := by
    have h := placed_array_outside (sharpRecombinationHalfInputs (κ := κ) model c) (sharpRecombinationHalfFrame model c)
      (id : SharpRecombinationPool (κ := κ) model c → _) C Finset.univ.toList
      (fun o => (InputOperation.scale (.inl ()) o :
        InputOperation (κ × Fin model.dimension) (SharpRecombinationPool (κ := κ) model c))) s₁
      (.inr (sharpRecombinationPairFrame model c j))
      (by intro a; simp [sharpRecombinationPairFrame, sharpRecombinationHalfFrame])
    exact h.trans (hp₁ j)
  have hh₂ (j : κ × Fin model.dimension) : s₂ (.inr (sharpRecombinationHalfFrame model c j)) =
      half * (state (.inl (.inr (false, j.1), j.2)) + state (.inl (.inr (true, j.1), j.2))) := by
    have h := sharp_recombination_half_correct model half c s₁ j
    exact h.trans (congrArg (fun r => half * r) (hp₁ ((false, j.1), j.2)))
  have hh₃ (j : κ × Fin model.dimension) : s₃ (.inr (sharpRecombinationHalfFrame model c j)) =
      half * (state (.inl (.inr (false, j.1), j.2)) + state (.inl (.inr (true, j.1), j.2))) := by
    have h := placed_program_call_outside p (sharpRecombinationScaleInputs model c) (sharpRecombinationScaleFrame model c)
      Sum.inr C s₂ (.inr (sharpRecombinationHalfFrame model c j))
      (by intro r; simp [sharpRecombinationHalfFrame, sharpRecombinationScaleFrame])
    exact h.trans (hh₂ j)
  have hd : (fun j => s₂ (sharpRecombinationScaleInputs model c j)) =
      sharpRecombinationDifferenceMap model (fun j => state (.inl j)) := by
    funext j
    exact hp₂ ((true, j.1), j.2)
  have hc₃ (j : κ × Fin model.dimension) : s₃ (.inr (sharpRecombinationScaleFrame model c (.inl j))) =
      sharpRecombinationScaleMap model c (sharpRecombinationDifferenceMap model (fun j => state (.inl j))) j := by
    have h := placed_program_call_correct p (sharpRecombinationScaleInputs model c) (sharpRecombinationScaleFrame model c)
      Sum.inr (sharp_recombination_placements model c).2.2.1 C rfl s₂ j
    have hv := congrFun ((sharp_recombination_scale_correct (κ := κ) model c).1
      (fun j => s₂ (sharpRecombinationScaleInputs model c j))) j
    exact (h.trans hv).trans (congrFun (congrArg (sharpRecombinationScaleMap model c) hd) j)
  have hin (j : SharpRecombinationInput model κ) : s₃ (.inl j) = state (.inl j) := by
    simp only [s₃, s₂, s₁, execute_input]
  rw [sharpRecombinationSchedule, execute_append, execute_append, execute_append]
  rw [sharp_recombination_final_correct]
  change (sharpRecombinationFinalRow model c o).eval C (fun j => s₃ (sharpRecombinationFinalInputs model c j)) = _
  rcases o with ⟨i | (_ | i), h⟩
  · simp only [sharpRecombinationFinalRow, InputOperation.eval, sharpRecombinationFinalInputs]
    rw [hin, hh₃]
    rfl
  · simp only [sharpRecombinationFinalRow, InputOperation.eval, sharpRecombinationFinalInputs]
    rw [hin]
    rfl
  · simp only [sharpRecombinationFinalRow, InputOperation.eval, sharpRecombinationFinalInputs]
    rw [hin, hc₃]
    rfl

theorem sharp_recombination_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model half c input
  have h := assemble_program_correct (Fintype.equivFin (SharpRecombinationRegisters (κ := κ) model c))
    (Fintype.equivFin (SharpRecombinationPool (κ := κ) model c)) (sharpRecombinationConstants model half c)
    (sharpRecombinationSchedule model c) (fun o => .inr (sharpRecombinationFinalFrame model c o))
  ext o
  exact (congrFun (h input) o).trans (sharp_recombination_schedule_correct model half c (Sum.elim input (fun _ => 0)) o)

theorem sharp_recombination_program_decode [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationProgramDecode (R := R) (S := S) (κ := κ) := by
  intro model half c input
  rw [sharp_recombination_program_correct model half c input]
  funext o
  rcases o with i | (_ | i)
  · have hv : (fun h => sharpRecombinationMap model half c input (.inl i, h)) =
        (fun h => input (.inl (.inl i), h)) + half •
          ((fun h => input (.inr (false, i), h)) + (fun h => input (.inr (true, i), h))) := by
      funext h
      exact (sharp_recombination_map_values model half c input i h).1
    change coefficientDecode model (fun h => sharpRecombinationMap model half c input (.inl i, h)) = _
    rw [hv, (coefficientDecode model).map_add, (coefficientDecode model).map_smul, (coefficientDecode model).map_add]
    simp only [Algebra.smul_def, sharpRecombinationValue, decodeArray, Sum.elim_inl]
  · rfl
  · have hv : (fun h => sharpRecombinationMap model half c input (.inr (.inr i), h)) =
        (fun h => input (.inl (.inr (.inr i)), h)) - coefficientFixedMultiply model c
          ((fun h => input (.inr (false, i), h)) - (fun h => input (.inr (true, i), h))) := by
      funext h
      exact (sharp_recombination_map_values model half c input i h).2.2
    change coefficientDecode model (fun h => sharpRecombinationMap model half c input (.inr (.inr i), h)) = _
    rw [hv, (coefficientDecode model).map_sub, decode_fixed_multiply, (coefficientDecode model).map_sub]
    rfl

theorem sharp_recombination_program_resources [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationProgramResources (R := R) (S := S) (κ := κ) := by
  intro model half c
  have hs := sharp_recombination_schedule_counts (κ := κ) model c
  have hp := sharp_recombination_scale_correct (κ := κ) model c
  have hc := assemble_program_counts (Fintype.equivFin (SharpRecombinationRegisters (κ := κ) model c))
    (Fintype.equivFin (SharpRecombinationPool (κ := κ) model c)) (sharpRecombinationConstants model half c)
    (sharpRecombinationSchedule model c) (fun o => .inr (sharpRecombinationFinalFrame model c o))
  have hl := assemble_program_linear_counts (Fintype.equivFin (SharpRecombinationRegisters (κ := κ) model c))
    (Fintype.equivFin (SharpRecombinationPool (κ := κ) model c)) (sharpRecombinationConstants model half c)
    (sharpRecombinationSchedule model c) (fun o => .inr (sharpRecombinationFinalFrame model c o))
  refine ⟨hc.2.1.trans hs.1, hl.1.trans hs.2.1, hl.2.trans hs.2.2, hc.2.2.trans ?_⟩
  have hpool : Fintype.card (SharpRecombinationPool (κ := κ) model c) =
      (sharpRecombinationScaleProgram (κ := κ) model c).constantCount + 2 := by
    simp only [SharpRecombinationPool, Fintype.card_sum, Fintype.card_unit, Fintype.card_option, Fintype.card_fin]
    omega
  have hregs : Fintype.card (SharpRecombinationRegisters (κ := κ) model c) =
      (sharpRecombinationScaleProgram (κ := κ) model c).workspace +
        6 * Fintype.card κ * model.dimension + model.dimension := by
    simp only [SharpRecombinationRegisters, SharpRecombinationPairs, SharpBIndex, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]
    ring
  rw [hpool, hregs, hp.2.2.2.2.1, hp.2.2.2.2.2]
  ring

theorem sharp_recombination_source_bounds [Fintype κ] [DecidableEq κ] :
    Statements.SharpRecombinationSourceBounds (R := R) (S := S) (κ := κ) := by
  intro model half c
  have h := sharp_recombination_program_resources (κ := κ) model half c
  have hb := coefficient_fixed_source_bounds model c
  rw [(efficient_coefficient_fixed_correct model c).2.2.1] at hb
  have hA := Nat.mul_le_mul_left (Fintype.card κ) hb.2.1
  have hE := Nat.mul_le_mul_left (Fintype.card κ)
    (show model.dimension ^ 2 ≤ model.dimension ^ 3 + model.dimension ^ 2 by omega)
  constructor
  · rw [h.2.1]
    nlinarith only [hA]
  · rw [h.2.2.1]
    nlinarith only [hE]

theorem sharp_linear_work_source_bounds [Fintype κ] [DecidableEq κ] :
    Statements.SharpLinearWorkSourceBounds (R := R) (S := S) (κ := κ) := by
  intro model ρ c half
  have hp := sharp_operand_program_source_bounds (κ := κ) model ρ
  have hr := sharp_recombination_source_bounds (κ := κ) model half c
  constructor <;> nlinarith

end MachineProofs.CayleyDickson.Proofs
