module

public import specs.«2609.11588».SharpRootStep
public import proofs.«2609.11588».SharpRootProjection
public import proofs.«2609.11588».SharpKernelStep
public import proofs.«2609.11588».ArithmeticBounds

/-! Proofs of the actual sharp base-ring root specified in
`specs/2609.11588/SharpRootStep.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

theorem sharp_root_included_read : Statements.SharpRootIncludedRead (R := R) (S := S) (κ := κ) := by
  intro model data input
  funext j
  rcases j with ⟨side, i⟩
  cases side <;> simp [sharpRootIncluded, pairedInput, unitArrayMap]

theorem sharp_root_included_decode : Statements.SharpRootIncludedDecode (R := R) (S := S) (κ := κ) := by
  intro model data input side
  funext i
  cases side
  · change coefficientDecode model (fun h => unitArrayMap model data.unit (fun j => input (false, j)) (i, h)) = _
    rw [unit_array_map_coordinates, unit_coordinates_decode]
  · change coefficientDecode model (fun h => unitArrayMap model data.unit (fun j => input (true, j)) (i, h)) = _
    rw [unit_array_map_coordinates, unit_coordinates_decode]

theorem sharp_root_step_scalar_representative [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootStepScalarRepresentative (R := R) (S := S) (κ := κ) := by
  intro model data input
  let b := sharpBProgram data.pivot data.parameter data.weights
  let k := sharpRootKernelData model data
  let I := sharpRootIncluded model data input
  have hread : (fun j => I (j.1, (j.2, data.unit.index))) = input := sharp_root_included_read model data input
  funext h
  calc
    _ = k.nonrecursive.run I (.inr (.inl ()), h) := by
      rw [sharp_kernel_step_program_correct]
      rfl
    _ = unitCoordinates model data.unit (b.run (fun j => I (j.1, (j.2, data.unit.index))) (.inr (.inl ()))) h :=
      congrFun (unit_lift_program_correct model data.unit b I) (.inr (.inl ()), h)
    _ = _ := by
      rw [hread, sharp_b_program_correct]

theorem sharp_root_step_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootStepProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model data input
  let b := sharpBProgram data.pivot data.parameter data.weights
  let k := sharpRootKernelData model data
  let p := unitBinaryArrayProgram (ι := SharpBIndex κ) model data.unit
  let c := sharpKernelStepProgram model k
  let q := sharpRootProjectionProgram (κ := κ) model data.unit data.projection
  let I := sharpRootIncluded model data input
  let bval := sharpBValue data.parameter data.weights (fun i => input (false, i)) (fun i => input (true, i))
  have hread : (fun j => I (j.1, (j.2, data.unit.index))) = input := sharp_root_included_read model data input
  have hrun : (sharpRootStepProgram model data).run input = q.run (c.run I) := by
    have h₁ := compose_program_correct (composeProgram p c) q input
    have h₂ := compose_program_correct p c input
    have h₃ := (unit_binary_array_program_correct (ι := SharpBIndex κ) model data.unit).1 input
    exact h₁.trans (congrArg q.run (h₂.trans (congrArg c.run h₃)))
  have hproj : q.run (c.run I) = fun o => data.projection (decodeArray model (c.run I) o) :=
    sharp_root_projection_unit_scalar model data.unit data.projection data.projection_one (c.run I) (bval (.inr (.inl ())))
      (sharp_root_step_scalar_representative model data input)
  have hb : decodeArray model (k.nonrecursive.run I) = fun o => algebraMap R S (bval o) := by
    have h := unit_lift_program_decode model data.unit b I
    rw [hread, sharp_b_program_correct] at h
    exact h
  have hd : decodeArray model (sharpStepData model k I) =
      Sum.elim (fun o => algebraMap R S (bval o))
        (fun j => sharpRootChildResult model data input j.1 j.2) := by
    funext j
    rcases j with o | ⟨sign, i⟩
    · exact congrFun hb o
    · rfl
  have hv : decodeArray model (c.run I) =
      sharpRecombinationValue (algebraMap R S data.half) data.inverseTwoRoot
        (Sum.elim (fun o => algebraMap R S (bval o)) (fun j => sharpRootChildResult model data input j.1 j.2)) :=
    (sharp_kernel_step_program_decode model k I).trans (congrArg (sharpRecombinationValue (algebraMap R S data.half) data.inverseTwoRoot) hd)
  have hπ (r : R) : data.projection (algebraMap R S r) = r := by
    rw [Algebra.algebraMap_eq_smul_one, data.projection.map_smul, data.projection_one, smul_eq_mul, mul_one]
  change (sharpRootStepProgram model data).run input = sharpRootStepValue model data input
  rw [hrun, hproj]
  funext o
  rw [hv]
  rcases o with i | (_ | i) <;>
    simp only [sharpRecombinationValue, sharpRootStepValue, Sum.elim_inl, Sum.elim_inr,
      data.projection.map_add, data.projection.map_sub, hπ, bval]

theorem sharp_root_step_projection [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootStepProjection (R := R) (S := S) (κ := κ) := by
  intro model data input
  let p := unitBinaryArrayProgram (ι := SharpBIndex κ) model data.unit
  let c := sharpKernelStepProgram model (sharpRootKernelData model data)
  let q := sharpRootProjectionProgram (κ := κ) model data.unit data.projection
  let I := sharpRootIncluded model data input
  have h₁ := compose_program_correct (composeProgram p c) q input
  have h₂ := compose_program_correct p c input
  have h₃ := (unit_binary_array_program_correct (ι := SharpBIndex κ) model data.unit).1 input
  have hrun : (sharpRootStepProgram model data).run input = q.run (c.run I) :=
    h₁.trans (congrArg q.run (h₂.trans (congrArg c.run h₃)))
  exact hrun.trans (sharp_root_projection_unit_scalar model data.unit data.projection data.projection_one (c.run I)
    (sharpBValue data.parameter data.weights (fun i => input (false, i)) (fun i => input (true, i)) (.inr (.inl ())))
    (sharp_root_step_scalar_representative model data input))

theorem sharp_root_step_program_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootStepProgramCounts (R := R) (S := S) (κ := κ) := by
  intro model data
  let b := sharpBProgram data.pivot data.parameter data.weights
  let k := sharpRootKernelData model data
  let p := unitBinaryArrayProgram (ι := SharpBIndex κ) model data.unit
  let c := sharpKernelStepProgram model k
  let q := sharpRootProjectionProgram (κ := κ) model data.unit data.projection
  have hb := sharp_b_program_counts data.pivot data.parameter data.weights
  have hu := unit_lift_program_counts model data.unit b
  have hk := sharp_kernel_step_program_counts model k
  have hp := unit_binary_array_program_correct (ι := SharpBIndex κ) model data.unit
  have hq := sharp_root_projection_program_resources (κ := κ) model data.unit data.projection
  have h₁ := compose_program_counts p c
  have h₂ := compose_program_counts (composeProgram p c) q
  have hM : c.variableProducts = 6 * Fintype.card κ + 2 * data.child.variableProducts := by
    have h := hk.1
    change c.variableProducts = (unitLiftProgram model data.unit b).variableProducts + 2 * data.child.variableProducts at h
    rw [hu.2.1, hb.1] at h
    exact h
  have hA : c.additions = (4 * Fintype.card κ - 1) + 2 * data.child.additions +
      3 * Fintype.card κ * model.dimension * (model.dimension - 1) + 8 * Fintype.card κ * model.dimension := by
    have h := hk.2.1
    change c.additions = (unitLiftProgram model data.unit b).additions + 2 * data.child.additions +
      3 * Fintype.card κ * model.dimension * (model.dimension - 1) + 8 * Fintype.card κ * model.dimension at h
    rw [hu.2.2.1, hb.2.1] at h
    exact h
  have hE : c.fixedScalarProducts = 3 * Fintype.card κ + 2 * data.child.fixedScalarProducts +
      3 * Fintype.card κ * model.dimension ^ 2 + Fintype.card κ * model.dimension := by
    have h := hk.2.2
    change c.fixedScalarProducts = (unitLiftProgram model data.unit b).fixedScalarProducts + 2 * data.child.fixedScalarProducts +
      3 * Fintype.card κ * model.dimension ^ 2 + Fintype.card κ * model.dimension at h
    rw [hu.2.2.2.1, hb.2.2.1] at h
    exact h
  change (composeProgram (composeProgram p c) q).variableProducts = _ ∧
    (composeProgram (composeProgram p c) q).additions = _ ∧ (composeProgram (composeProgram p c) q).fixedScalarProducts = _
  refine ⟨?_, ?_, ?_⟩
  · rw [h₂.2.1, h₁.2.1, hp.2.2.1, hM, hq.1, zero_add, Nat.add_zero]
  · rw [h₂.2.2.1, h₁.2.2.1, hp.2.2.2.1, hA, hq.2.1, zero_add]
  · rw [h₂.2.2.2.1, h₁.2.2.2.1, hp.2.2.2.2.1, hE, hq.2.2.1, zero_add]
    ring

theorem sharp_root_step_program_storage [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootStepProgramStorage (R := R) (S := S) (κ := κ) := by
  intro model data
  let b := sharpBProgram data.pivot data.parameter data.weights
  let k := sharpRootKernelData model data
  let p := unitBinaryArrayProgram (ι := SharpBIndex κ) model data.unit
  let c := sharpKernelStepProgram model k
  let q := sharpRootProjectionProgram (κ := κ) model data.unit data.projection
  have hb := sharp_b_program_counts data.pivot data.parameter data.weights
  have hu := unit_lift_program_counts model data.unit b
  have hk := sharp_kernel_step_program_storage model k
  have hp := (unit_binary_array_program_correct (ι := SharpBIndex κ) model data.unit).2.2.2.2.2
  have hq := (sharp_root_projection_program_resources (κ := κ) model data.unit data.projection).2.2.2
  have h₁ := (compose_program_counts p c).2.2.2.2
  have h₂ := (compose_program_counts (composeProgram p c) q).2.2.2.2
  have hc : c.auxiliaryStorage = (unitLiftProgram model data.unit b).auxiliaryStorage + data.child.auxiliaryStorage +
      3 * Fintype.card κ * model.dimension ^ 2 + 28 * Fintype.card κ * model.dimension + 5 * model.dimension + 10 := hk
  change (composeProgram (composeProgram p c) q).auxiliaryStorage = _
  rw [h₂, h₁, hc, hu.2.2.2.2, hb.2.2.2.2, hp, hq]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, sharp_b_index_card]
  ring

theorem sharp_root_step_source_bounds [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootStepSourceBounds (R := R) (S := S) (κ := κ) := by
  intro model data
  have h := sharp_root_step_program_counts model data
  have hf := (coefficient_fixed_source_bounds model data.inverseTwoRoot).2.1
  rw [(efficient_coefficient_fixed_correct model data.inverseTwoRoot).2.2.1] at hf
  have ha := Nat.mul_le_mul_left (3 * Fintype.card κ) hf
  have he := Nat.mul_le_mul_left (3 * Fintype.card κ)
    (show model.dimension ^ 2 ≤ model.dimension ^ 3 + model.dimension ^ 2 by omega)
  constructor
  · rw [h.2.1]
    unfold rootAdditionTable
    nlinarith only [ha]
  · rw [h.2.2]
    unfold rootFixedTable
    nlinarith only [he]

theorem sharp_root_step_kappa_bound [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootStepKappaBound (R := R) (S := S) (κ := κ) := by
  intro model data β hβ
  have hm : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨data.pivot⟩
  have hb := root_table_bound model.dimension β (Fintype.card κ) model.dimension_pos hβ hm
  have h := sharp_root_step_source_bounds model data
  exact ⟨h.1.trans (Nat.add_le_add_right hb.1 _), h.2.trans (Nat.add_le_add_right hb.2 _)⟩

theorem sharp_root_step_program_separated [Fintype κ] [DecidableEq κ] :
    Statements.SharpRootStepProgramSeparated (R := R) (S := S) (κ := κ) := by
  intro model data hchild
  let k := sharpRootKernelData model data
  let p := unitBinaryArrayProgram (ι := SharpBIndex κ) model data.unit
  let c := sharpKernelStepProgram model k
  let q := sharpRootProjectionProgram (κ := κ) model data.unit data.projection
  have hb := unit_lift_program_separated model data.unit (sharpBProgram data.pivot data.parameter data.weights)
    (sharp_b_program_separated data.pivot data.parameter data.weights)
  have hk : c.SeparatedProducts := sharp_kernel_step_program_separated model k hb hchild
  have hp := unit_binary_array_program_correct (ι := SharpBIndex κ) model data.unit
  have hpc := compose_separated_pre_linear p c (unitArrayMap model data.unit) (unitArrayMap model data.unit) hp.2.2.1 hk hp.1
  exact compose_separated_post_linear (composeProgram p c) q hpc
    (sharp_root_projection_program_resources (κ := κ) model data.unit data.projection).1

end MachineProofs.CayleyDickson.Proofs
