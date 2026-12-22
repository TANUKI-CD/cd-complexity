module

public import specs.«2609.11588».UnitCoordinates
public import proofs.«2609.11588».CoefficientArithmetic
public import proofs.Arithmetic.Composition

/-! Proofs of the source's unit-generator arithmetic specified in
`specs/2609.11588/UnitCoordinates.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w z
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type w} {ο : Type z}

theorem unit_coefficient_model_exists [Module.Finite R S] : Statements.UnitCoefficientModelExists (R := R) (S := S) := by
  obtain ⟨model⟩ := coefficient_model_exists (R := R) (S := S)
  let next : CoefficientModel R S := {
    dimension := model.dimension + 1
    dimension_pos := Nat.succ_pos _
    generator := Fin.cons 1 model.generator
    represent := fun s => Fin.cons 0 (model.represent s)
    represent_correct := by
      intro s
      simp only [Fintype.linearCombination_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add]
      exact model.represent_correct s
  }
  exact ⟨next, ⟨{ index := ⟨0, Nat.succ_pos _⟩, generator_eq_one := rfl }⟩⟩

theorem unit_coordinates_decode : Statements.UnitCoordinatesDecode (R := R) (S := S) := by
  intro model unit r
  simp only [unitCoordinates, coefficientDecode, Fintype.linearCombination_apply, Pi.single_apply]
  simp_rw [ite_smul, zero_smul]
  simp [unit.generator_eq_one, Algebra.smul_def]

theorem unit_coordinates_read : Statements.UnitCoordinatesRead (R := R) (S := S) := by
  intro model unit r
  simp [unitCoordinates]

theorem unit_array_map_coordinates : Statements.UnitArrayMapCoordinates (R := R) (S := S) (ι := ι) := by
  intro model unit input i
  funext h
  by_cases hh : h = unit.index <;> simp [unitArrayMap, unitCoordinates, hh, eq_comm]

theorem unit_array_program_correct [Fintype ι] [DecidableEq ι] :
    Statements.UnitArrayProgramCorrect (R := R) (S := S) (ι := ι) := by
  intro model unit
  let rows (j : ι × Fin model.dimension) : InputOperation ι (Fin 1) := if j.2 = unit.index then .copy j.1 else .constant 0
  have h := tabulate_program_correct 1 (fun _ : Fin 1 => (0 : R)) rows
  have hm := tabulate_program_counts 1 (fun _ : Fin 1 => (0 : R)) rows
  have hl := tabulate_program_linear_counts 1 (fun _ : Fin 1 => (0 : R)) rows
  have hcost (j) : (rows j).cost = 0 := by unfold rows; split <;> rfl
  have hM (j) : (rows j).variableProducts = 0 := by unfold rows; split <;> rfl
  have hA (j) : (rows j).additions = 0 := by unfold rows; split <;> rfl
  have hE (j) : (rows j).fixedScalarProducts = 0 := by unfold rows; split <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro input
    ext j
    have hv := congrFun (h input) j
    by_cases hh : j.2 = unit.index <;> simpa [unitArrayProgram, rows, InputOperation.eval, unitArrayMap, hh] using hv
  · simpa [unitArrayProgram, rows, hcost] using hm.1
  · simpa [unitArrayProgram, rows, hM] using hm.2.1
  · simpa [unitArrayProgram, rows, hA] using hl.1
  · simpa [unitArrayProgram, rows, hE] using hl.2

theorem unit_binary_array_program_correct [Fintype ι] [DecidableEq ι] :
    Statements.UnitBinaryArrayProgramCorrect (R := R) (S := S) (ι := ι) := by
  intro model unit
  let rows (j : Bool × (ι × Fin model.dimension)) : InputOperation (Bool × ι) (Fin 1) :=
    if j.2.2 = unit.index then .copy (j.1, j.2.1) else .constant 0
  have h := tabulate_program_correct 1 (fun _ : Fin 1 => (0 : R)) rows
  have hm := tabulate_program_counts 1 (fun _ : Fin 1 => (0 : R)) rows
  have hl := tabulate_program_linear_counts 1 (fun _ : Fin 1 => (0 : R)) rows
  have hcost (j) : (rows j).cost = 0 := by unfold rows; split <;> rfl
  have hM (j) : (rows j).variableProducts = 0 := by unfold rows; split <;> rfl
  have hA (j) : (rows j).additions = 0 := by unfold rows; split <;> rfl
  have hE (j) : (rows j).fixedScalarProducts = 0 := by unfold rows; split <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro input
    ext j
    have hv := congrFun (h input) j
    rcases j with ⟨side, i, h⟩
    cases side <;> by_cases hh : h = unit.index <;>
      simpa [unitBinaryArrayProgram, rows, InputOperation.eval, unitArrayMap, pairedInput, hh] using hv
  · simpa [unitBinaryArrayProgram, rows, hcost] using hm.1
  · simpa [unitBinaryArrayProgram, rows, hM] using hm.2.1
  · simpa [unitBinaryArrayProgram, rows, hA] using hl.1
  · simpa [unitBinaryArrayProgram, rows, hE] using hl.2

theorem unit_array_program_decode [Fintype ι] [DecidableEq ι] :
    Statements.UnitArrayProgramDecode (R := R) (S := S) (ι := ι) := by
  intro model unit input
  rw [(unit_array_program_correct model unit).1 input]
  funext i
  change coefficientDecode model (fun h => unitArrayMap model unit input (i, h)) = _
  rw [unit_array_map_coordinates, unit_coordinates_decode]

theorem unit_lift_program_correct [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.UnitLiftProgramCorrect (R := R) (S := S) (ι := ι) (ο := ο) := by
  intro model unit p input
  have hc := compose_program_correct (selectProgram p (fun i => (i, unit.index)) (id : ο → ο)) (unitArrayProgram model unit) input
  have hu := (unit_array_program_correct model unit).1 ((selectProgram p (fun i => (i, unit.index)) (id : ο → ο)).run input)
  refine (hc.trans hu).trans ?_
  rw [select_program_correct]
  ext o
  exact congrFun (unit_array_map_coordinates model unit _ o.1) o.2

theorem unit_lift_program_decode [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.UnitLiftProgramDecode (R := R) (S := S) (ι := ι) (ο := ο) := by
  intro model unit p input
  rw [unit_lift_program_correct]
  funext o
  change coefficientDecode model (unitCoordinates model unit (p.run (fun j => input (j.1, (j.2, unit.index))) o)) = _
  exact unit_coordinates_decode model unit _

theorem unit_lift_program_counts [Fintype ο] :
    Statements.UnitLiftProgramCounts (R := R) (S := S) (ι := ι) (ο := ο) := by
  classical
  intro model unit p
  have hs := select_program_counts p (fun i => (i, unit.index)) (id : ο → ο)
  have hu := unit_array_program_correct (ι := ο) model unit
  have hc := compose_program_counts (selectProgram p (fun i => (i, unit.index)) (id : ο → ο)) (unitArrayProgram model unit)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [unitLiftProgram, hs.1, hu.2.1, Nat.add_zero] using hc.1
  · simpa only [unitLiftProgram, hs.2.1, hu.2.2.1, Nat.add_zero] using hc.2.1
  · simpa only [unitLiftProgram, hs.2.2.1, hu.2.2.2.1, Nat.add_zero] using hc.2.2.1
  · simpa only [unitLiftProgram, hs.2.2.2.1, hu.2.2.2.2.1, Nat.add_zero] using hc.2.2.2.1
  · refine hc.2.2.2.2.trans ?_
    rw [hs.2.2.2.2, hu.2.2.2.2.2]
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega

theorem unit_lift_program_separated [Fintype ο] [DecidableEq ι] [DecidableEq ο] :
    Statements.UnitLiftProgramSeparated (R := R) (S := S) (ι := ι) (ο := ο) := by
  intro model unit p hp
  exact compose_separated_post_linear _ _ (select_program_separated p hp _ _) (unit_array_program_correct (ι := ο) model unit).2.2.1

end MachineProofs.CayleyDickson.Proofs
