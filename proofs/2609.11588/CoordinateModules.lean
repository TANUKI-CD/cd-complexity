module

public import specs.«2609.11588».CoordinateModules
public import proofs.«2609.11588».PackedCoordinates
public import proofs.LoopAlgebras.Decomposition

/-! Proofs of the source free-module and imaginary-basis
claims in `specs/2609.11588/CoordinateModules.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem coordinate_module_basis_apply : Statements.CoordinateModuleBasisApply (R := R) := by
  intro n i j
  simp [coordinateModuleBasis, Pi.basisFun_apply, Pi.single_apply, eq_comm]

omit [CommRing R] in
theorem coordinate_module_basis_card : Statements.CoordinateModuleBasisCard := by
  intro n
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem coordinate_module_unit_basis : Statements.CoordinateModuleUnitBasis (R := R) := by
  intro n
  funext i
  rw [coordinate_module_basis_apply]
  exact (scalar_coordinate_formula n 1 i).symm

theorem coordinate_module_loop_basis : Statements.CoordinateModuleLoopBasis (R := R) := by
  intro n i
  funext j
  rw [coordinate_module_basis_apply, LoopAlgebras.Proofs.coefficient_basis_apply]

theorem coordinate_module_free : Statements.CoordinateModuleFree (R := R) := by
  intro n
  exact Module.Free.of_basis (coordinateModuleBasis R n)

theorem imaginary_coordinate_submodule_iff : Statements.ImaginaryCoordinateSubmoduleIff (R := R) := by
  intro half hhalf n x
  change realPart x = 0 ↔ IsImaginary x
  exact (imaginary_iff half hhalf n x).symm

theorem imaginary_coordinates_read_insert : Statements.ImaginaryCoordinatesReadInsert (R := R) := by
  intro n x
  exact restrict_insert_nonunit n x

theorem imaginary_coordinates_insert_read : Statements.ImaginaryCoordinatesInsertRead (R := R) := by
  intro n x
  apply Subtype.ext
  change insertNonunit n (restrictNonunit n x.val) = x.val
  rw [insert_restrict_nonunit, imaginaryPart]
  have hzero : realPart x.val = 0 := x.property
  rw [hzero, scalar_zero, sub_zero]

theorem imaginary_coordinates_equiv : Statements.ImaginaryCoordinatesEquiv (R := R) := by
  intro n
  let equiv : imaginaryCoordinateSubmodule R n ≃ₗ[R] (NonunitIndex n → R) := {
    toLinearMap := readImaginaryCoordinates n
    invFun := insertImaginaryCoordinates n
    left_inv := imaginary_coordinates_insert_read n
    right_inv := imaginary_coordinates_read_insert n }
  exact ⟨equiv, rfl, rfl⟩

theorem scalar_imaginary_module_equiv : Statements.ScalarImaginaryModuleEquiv (R := R) := by
  intro n
  have himaginary (x : Coordinates R n) : imaginaryPart x ∈ imaginaryCoordinateSubmodule R n := by
    change imaginaryPart x (fun _ => false) = 0
    rw [imaginary_coordinate_formula]
    simp
  let equiv : Coordinates R n ≃ₗ[R] (R × imaginaryCoordinateSubmodule R n) := {
    toLinearMap := {
      toFun := fun x => (realPart x, ⟨imaginaryPart x, himaginary x⟩)
      map_add' := by
        intro x y
        apply Prod.ext
        · exact (real_part_linear n).1 x y
        · apply Subtype.ext
          change imaginaryPart (x + y) = imaginaryPart x + imaginaryPart y
          simp only [imaginaryPart, (real_part_linear n).1, scalar_add]
          abel
      map_smul' := by
        intro r x
        apply Prod.ext
        · exact (real_part_linear n).2.1 r x
        · apply Subtype.ext
          change imaginaryPart (r • x) = r • imaginaryPart x
          simp only [imaginaryPart, (real_part_linear n).2.1, scalar_smul, smul_sub] }
    invFun := fun x => scalar n x.1 + x.2.val
    left_inv := by
      intro x
      exact (scalar_imaginary_split n x).symm
    right_inv := by
      rintro ⟨r, imaginary⟩
      have hzero : realPart imaginary.val = 0 := imaginary.property
      apply Prod.ext
      · change realPart (scalar n r + imaginary.val) = r
        rw [(real_part_linear n).1, real_part_scalar, hzero, add_zero]
      · apply Subtype.ext
        change imaginaryPart (scalar n r + imaginary.val) = imaginary.val
        rw [imaginaryPart, (real_part_linear n).1, real_part_scalar, hzero, add_zero]
        abel }
  exact ⟨equiv, (fun _ => ⟨rfl, rfl⟩), fun _ _ => rfl⟩

theorem imaginary_coordinate_basis : Statements.ImaginaryCoordinateBasis (R := R) := by
  classical
  intro n
  obtain ⟨equiv, hread, hinsert⟩ := imaginary_coordinates_equiv (R := R) n
  let basis := (Pi.basisFun R (NonunitIndex n)).map equiv.symm
  refine ⟨basis, ?_⟩
  intro i
  change (equiv.symm ((Pi.basisFun R (NonunitIndex n)) i)).val = _
  rw [Pi.basisFun_apply]
  have he := congrArg (fun map => map (Pi.single i 1)) hinsert
  exact congrArg Subtype.val he

theorem imaginary_coordinate_module_free : Statements.ImaginaryCoordinateModuleFree (R := R) := by
  intro n
  obtain ⟨basis, hcoordinates⟩ := imaginary_coordinate_basis (R := R) n
  exact Module.Free.of_basis basis

theorem coordinate_module_finrank [Nontrivial R] : Statements.CoordinateModuleFinrank (R := R) := by
  intro n
  rw [Module.finrank_eq_card_basis (coordinateModuleBasis R n), coordinate_module_basis_card]

theorem imaginary_coordinate_module_finrank [Nontrivial R] : Statements.ImaginaryCoordinateModuleFinrank (R := R) := by
  intro n
  obtain ⟨basis, hcoordinates⟩ := imaginary_coordinate_basis (R := R) n
  rw [Module.finrank_eq_card_basis basis, nonunit_index_card]

end MachineProofs.CayleyDickson.Proofs
