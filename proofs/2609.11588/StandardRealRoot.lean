module

public import specs.«2609.11588».StandardRealRoot
public import proofs.«2609.11588».StandardComplexCounts
public import proofs.«2609.11588».SharpOneRoot

/-! Proofs of the actual standard one-call real root specified in
`specs/2609.11588/StandardRealRoot.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe v
variable {κ : Type v}

theorem standard_real_root_preparation_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardRealRootPreparationCorrect (κ := κ) := by
  have h := tabulate_program_correct 0 (Fin.elim0 : Fin 0 → ℝ) (standardRealRootPreparationRows (κ := κ))
  have hc : (standardRealRootPreparationProgram (κ := κ)).Computes standardRealRootChildInput := h
  refine ⟨hc, ?_⟩
  intro input
  rw [hc input]
  funext ⟨side, i, part⟩
  cases side <;> rfl

theorem standard_real_root_input_complex : Statements.StandardRealRootInputComplex (κ := κ) := by
  intro input side i
  apply Complex.ext <;> simp [standardComplexArray, standardRealRootChildInput, Complex.mul_re, Complex.mul_im]

theorem standard_real_root_preparation_counts [Fintype κ] :
    Statements.StandardRealRootPreparationCounts (κ := κ) := by
  have hc := tabulate_program_counts 0 (Fin.elim0 : Fin 0 → ℝ) (standardRealRootPreparationRows (κ := κ))
  have hl := tabulate_program_linear_counts 0 (Fin.elim0 : Fin 0 → ℝ) (standardRealRootPreparationRows (κ := κ))
  have hm : (standardRealRootPreparationProgram (κ := κ)).variableProducts = 0 := by
    simpa [standardRealRootPreparationProgram, standardRealRootPreparationRows, InputOperation.variableProducts] using hc.2.1
  have ha : (standardRealRootPreparationProgram (κ := κ)).additions = 0 := by
    simpa [standardRealRootPreparationProgram, standardRealRootPreparationRows, InputOperation.additions] using hl.1
  have he : (standardRealRootPreparationProgram (κ := κ)).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun c => Fin.elim0 c)
  have ht := fine_program_counts (standardRealRootPreparationProgram (κ := κ))
  exact ⟨hm, ha, he, by omega, hc.2.2⟩

theorem standard_real_root_recursive_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardRealRootRecursiveCorrect (κ := κ) := by
  intro child input
  have h := compose_program_correct (standardRealRootPreparationProgram (κ := κ))
    (standardRealRootSelectedChild child) input
  change (standardRealRootRecursiveProgram child).run input =
    (standardRealRootSelectedChild child).run (standardRealRootPreparationProgram.run input) at h
  rw [standard_real_root_preparation_correct.1, standardRealRootSelectedChild, select_program_correct] at h
  exact h

theorem standard_real_root_recursive_counts [Fintype κ] :
    Statements.StandardRealRootRecursiveCounts (κ := κ) := by
  intro child
  have hp := standard_real_root_preparation_counts (κ := κ)
  have hs := select_program_counts child id (fun o : Bool × κ => (o.2, o.1))
  have hsf := fine_select_program_counts child id (fun o : Bool × κ => (o.2, o.1))
  have hc := compose_program_counts (standardRealRootPreparationProgram (κ := κ)) (standardRealRootSelectedChild child)
  have hf := fine_compose_program_counts (standardRealRootPreparationProgram (κ := κ)) (standardRealRootSelectedChild child)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (composeProgram _ _).variableProducts = _
    rw [hc.2.1, hp.1, standardRealRootSelectedChild, hs.2.1, Nat.zero_add]
  · change (composeProgram _ _).additions = _
    rw [hc.2.2.1, hp.2.1, standardRealRootSelectedChild, hs.2.2.1, Nat.zero_add]
  · change (composeProgram _ _).fineFixedScalarProducts = _
    rw [hf.2, hp.2.2.1, standardRealRootSelectedChild, hsf.2, Nat.zero_add]
  · change (composeProgram _ _).fineCost = _
    rw [hf.1, hp.2.2.2.1, standardRealRootSelectedChild, hsf.1, Nat.zero_add]
  · calc
      (standardRealRootRecursiveProgram child).auxiliaryStorage =
          standardRealRootPreparationProgram.auxiliaryStorage + (standardRealRootSelectedChild child).auxiliaryStorage +
          Fintype.card (Bool × (κ × Bool)) + Fintype.card (Bool × κ) + 2 := hc.2.2.2.2
      _ = child.auxiliaryStorage + 8 * Fintype.card κ + 3 := by
        rw [hp.2.2.2.2, standardRealRootSelectedChild, hs.2.2.2.2]
        simp only [Fintype.card_prod, Fintype.card_bool]
        omega

theorem standard_real_root_final_fine [Fintype κ] [DecidableEq κ] :
    Statements.StandardRealRootFinalFine (κ := κ) := by
  have hc := sharp_one_root_final_correct (R := ℝ) (κ := κ)
  have he : (sharpOneRootFinalProgram (R := ℝ) (κ := κ)).fineFixedScalarProducts = 0 :=
    fine_free_pool_program _ (fun c => Fin.elim0 c)
  have ht := fine_program_counts (sharpOneRootFinalProgram (R := ℝ) (κ := κ))
  exact ⟨he, by omega⟩

theorem standard_real_root_correct [Fintype κ] [DecidableEq κ] :
    Statements.StandardRealRootCorrect (κ := κ) := by
  intro pivot child input
  let b := standardBProgram (R := ℝ) pivot
  let r := standardRealRootRecursiveProgram child
  let f := sharpOneRootFinalProgram (R := ℝ) (κ := κ)
  have hj : (joinProgram b r).run input = Sum.elim (b.run input) (r.run input) := join_program_correct b r input
  have h : (standardRealRootProgram pivot child).run input = f.run ((joinProgram b r).run input) :=
    compose_program_correct (joinProgram b r) f input
  rw [hj] at h
  change (standardRealRootProgram pivot child).run input =
    sharpOneRootFinalProgram.run (Sum.elim ((standardBProgram (R := ℝ) pivot).run input)
      ((standardRealRootRecursiveProgram child).run input)) at h
  rw [standard_b_program_correct, standard_real_root_recursive_correct, sharp_one_root_final_correct.1] at h
  exact h

theorem standard_real_root_counts [Fintype κ] [DecidableEq κ] :
    Statements.StandardRealRootCounts (κ := κ) := by
  intro pivot child
  have hmpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨pivot⟩
  let b := standardBProgram (R := ℝ) pivot
  let r := standardRealRootRecursiveProgram child
  let f := sharpOneRootFinalProgram (R := ℝ) (κ := κ)
  have hb := standard_b_program_counts (R := ℝ) pivot
  have hr := standard_real_root_recursive_counts child
  have hfin := sharp_one_root_final_correct (R := ℝ) (κ := κ)
  have hff := standard_real_root_final_fine (κ := κ)
  have hj := join_program_counts b r
  have hjf := fine_join_program_counts b r
  have hc := compose_program_counts (joinProgram b r) f
  have hf := fine_compose_program_counts (joinProgram b r) f
  change (composeProgram (joinProgram b r) f).variableProducts = _ ∧
    (composeProgram (joinProgram b r) f).additions = _ ∧
    (composeProgram (joinProgram b r) f).fineFixedScalarProducts = _ ∧
    (composeProgram (joinProgram b r) f).fineCost = _ ∧
    (composeProgram (joinProgram b r) f).auxiliaryStorage = _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hc.2.1, hj.2.1, hb.1, hr.1, hfin.2.1]
    omega
  · rw [hc.2.2.1, hj.2.2.1, hb.2.1, hr.2.1, hfin.2.2.1]
    omega
  · rw [hf.2, hjf.2, hb.2.2.1, hr.2.2.1, hff.1]
    omega
  · rw [hf.1, hjf.1, hb.2.2.2.1, hr.2.2.2.1, hff.2]
    omega
  · rw [hc.2.2.2.2, hj.2.2.2.2, hb.2.2.2.2, hr.2.2.2.2, hfin.2.2.2.2]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool, SharpBIndex]
    omega

theorem standard_real_root_separated [Fintype κ] [DecidableEq κ] :
    Statements.StandardRealRootSeparated (κ := κ) := by
  intro pivot child hc
  have hs := select_program_separated child hc id (fun o : Bool × κ => (o.2, o.1))
  have hr := compose_separated_pre_linear (standardRealRootPreparationProgram (κ := κ)) (standardRealRootSelectedChild child)
    standardRealRootPreparationMap standardRealRootPreparationMap standard_real_root_preparation_counts.1
    hs standard_real_root_preparation_correct.2
  have hj := join_program_separated (standardBProgram (R := ℝ) pivot) (standardRealRootRecursiveProgram child)
    (standard_b_program_separated pivot) hr
  exact compose_separated_post_linear _ (sharpOneRootFinalProgram (R := ℝ) (κ := κ)) hj sharp_one_root_final_correct.2.1

end MachineProofs.CayleyDickson.Proofs
