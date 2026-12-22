module

public import specs.«2609.11588».OctonionSeparation
public import proofs.«2609.11588».OctonionCoordinates

/-! Proofs of the actual octonion prefix separation specified in
`specs/2609.11588/OctonionSeparation.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs

theorem octonion_prepared_linear : Statements.OctonionPreparedLinear := by
  let C : (Fin 7 × Bool → ℝ) →ₗ[ℝ] (Fin 7 → ℂ) :=
    { toFun := fun x k => ⟨x (k, false), x (k, true)⟩
      map_add' := by intro x y; funext k; apply Complex.ext <;> rfl
      map_smul' := by intro r x; funext k; apply Complex.ext <;> simp }
  let L : Fin 4 → (Fin 7 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := fun j =>
    { toFun := octonionLeafMap Complex.I j
      map_add' := fun x y => (octonion_leaf_linear Complex.I 0 j x y 0 0).1
      map_smul' := fun r x => (octonion_leaf_linear Complex.I r j x 0 0 0).2.1 }
  let F (j : Fin 4) (k : Fin 3) : (Fin 7 × Bool → ℝ) →ₗ[ℝ] ℂ :=
    (LinearMap.proj k).comp (((L j).restrictScalars ℝ).comp C)
  let A : (Fin 7 × Bool → ℝ) →ₗ[ℝ] (OctonionPreparedOne → ℝ) :=
    LinearMap.pi (fun o : OctonionPreparedOne => match o with
      | .inl (j, k, part) => (if part then Complex.imLm else Complex.reLm).comp (F j k)
      | .inr i => (Complex.reLm + Complex.imLm).comp (F (octonionSumKey i).1 (octonionSumKey i).2))
  refine ⟨A, ?_⟩
  intro input
  rw [octonion_input_program_correct]
  funext ⟨side, o⟩
  cases side
  all_goals
    rcases o with ⟨j, k, part⟩ | i
    · cases part <;> rfl
    · rfl

theorem octonion_cross_code_separated : Statements.OctonionCrossCodeSeparated := by
  intro k d a b hk
  let tail := octonionCrossDifferenceCode ++ (octonionCrossRealCode ++
    (octonionCrossTemporaryCode ++ octonionCrossImaginaryCode))
  have ht : tail.variableProducts = 0 := by
    simp [tail, Schedule.variableProducts, octonionCrossDifferenceCode, octonionCrossRealCode,
      octonionCrossTemporaryCode, octonionCrossImaginaryCode, readArray, Function.comp_def,
      octonionCrossDifferenceRows, octonionCrossRealRows, octonionCrossTemporaryRows,
      octonionCrossImaginaryRows, InputOperation.emitAt, Instruction.variableProducts]
  simp only [octonionCrossCode, List.append_assoc] at hk
  change (octonionCrossProductCode ++ tail)[k]? = some (.multiply d a b) at hk
  have hlt : k < octonionCrossProductCode.length := by
    by_contra hn
    rw [List.getElem?_append_right (by omega)] at hk
    exact (schedule_zero_products_no_multiply tail ht d a b (List.mem_of_getElem? hk)).elim
  rw [List.getElem?_append_left hlt] at hk
  have hmem := List.mem_of_getElem? hk
  simp only [octonionCrossProductCode, readArray] at hmem
  obtain ⟨key, _, he⟩ := List.mem_map.mp hmem
  simp only [octonionCrossProductRows, InputOperation.emitAt, Instruction.multiply.injEq] at he
  rcases he with ⟨rfl, rfl, rfl⟩
  refine ⟨LinearMap.proj (octonionCrossSource false key.1 key.2.1 (cross3LeftCoordinate key.2.2)).2,
    LinearMap.proj (octonionCrossSource true key.1 key.2.1 (cross3RightCoordinate key.2.2)).2, ?_⟩
  intro x y
  dsimp only
  rw [execute_input, execute_input]
  exact ⟨rfl, rfl⟩

theorem octonion_cross_program_separated : Statements.OctonionCrossProgramSeparated := by
  exact assemble_program_separated (Fintype.equivFin OctonionCrossRegisters) (Equiv.refl (Fin 0))
    (Fin.elim0 : Fin 0 → ℝ) octonionCrossCode octonionCrossOutputs octonion_cross_code_separated

theorem octonion_leaf_program_separated : Statements.OctonionLeafProgramSeparated := by
  obtain ⟨A, hA⟩ := octonion_prepared_linear
  have hp := compose_separated_pre_linear octonionInputProgram octonionCrossProgram A A
    octonion_input_program_counts.1 octonion_cross_program_separated hA
  exact compose_separated_post_linear octonionPreparedCrossProgram octonionReconstructionProgram hp
    octonion_reconstruction_program_counts.1

theorem octonion_coordinates_program_separated : Statements.OctonionCoordinatesProgramSeparated := by
  intro layout
  exact select_program_separated octonionLeafProgram octonion_leaf_program_separated
    (fun j => (layout.address j.1, j.2)) (fun o : NonunitIndex 3 × Bool => (layout.address.symm o.1, o.2))

end MachineProofs.CayleyDickson.Proofs
