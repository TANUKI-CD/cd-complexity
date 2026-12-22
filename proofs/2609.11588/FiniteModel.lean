module

public import specs.«2609.11588».FiniteModel

/-! Proofs of the finite-generator coordinate formulas specified in
`specs/2609.11588/FiniteModel.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v w
variable {R : Type u} {S : Type v} {κ : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]

theorem coefficient_model_exists [Module.Finite R S] :
    Statements.CoefficientModelExists (R := R) (S := S) := by
  obtain ⟨n, generators, hg⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let vectors : Fin (n + 1) → S := Fin.cons 1 generators
  have hv : Submodule.span R (Set.range vectors) = ⊤ := by
    apply le_antisymm le_top
    rw [← hg]
    apply Submodule.span_mono
    rintro s ⟨i, rfl⟩
    exact ⟨i.succ, by simp [vectors]⟩
  have hs := (span_range_eq_top_iff_surjective_fintypeLinearCombination R vectors).mp hv
  exact ⟨{
    dimension := n + 1
    dimension_pos := Nat.succ_pos n
    generator := vectors
    represent := fun s => Classical.choose (hs s)
    represent_correct := fun s => Classical.choose_spec (hs s)
  }⟩

theorem decode_representation : Statements.DecodeRepresentation (R := R) (S := S) := by
  intro model s
  exact model.represent_correct s

theorem decode_add : Statements.DecodeAdd (R := R) (S := S) := by
  intro model a b
  exact (coefficientDecode model).map_add a b

theorem decode_sub : Statements.DecodeSub (R := R) (S := S) := by
  intro model a b
  exact (coefficientDecode model).map_sub a b

theorem decode_smul : Statements.DecodeSMul (R := R) (S := S) := by
  intro model r a
  exact (coefficientDecode model).map_smul r a

theorem decode_linear_combination [Fintype κ] :
    Statements.DecodeLinearCombination (R := R) (S := S) (κ := κ) := by
  intro model vectors weights
  change (∑ h, (∑ i, weights i * model.represent (vectors i) h) • model.generator h) = _
  simp_rw [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum]
  exact congrArg (fun s => weights i • s) (model.represent_correct (vectors i))

theorem coefficient_decomposition : Statements.CoefficientDecomposition (R := R) (S := S) := by
  intro model a b
  simp only [coefficientDecode, Fintype.linearCombination_apply, coefficientProducts,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
  rw [Finset.sum_comm]

theorem decode_product : Statements.DecodeProduct (R := R) (S := S) := by
  intro model a b
  rw [coefficientProduct, decode_linear_combination, ← coefficient_decomposition]

theorem decode_fixed_multiply : Statements.DecodeFixedMultiply (R := R) (S := S) := by
  intro model c a
  rw [coefficientFixedMultiply, decode_linear_combination]
  simp only [coefficientDecode, Fintype.linearCombination_apply, Finset.mul_sum, mul_smul_comm]

theorem decode_include : Statements.DecodeInclude (R := R) (S := S) := by
  intro model r
  change coefficientDecode model (r • model.represent 1) = _
  rw [decode_smul, decode_representation, Algebra.algebraMap_eq_smul_one]

theorem projection_decode : Statements.ProjectionDecode (R := R) (S := S) := by
  intro model π a
  simp only [coefficientProjection, coefficientDecode, Fintype.linearCombination_apply,
    map_sum, map_smul, smul_eq_mul]

theorem coefficient_products_separated : Statements.CoefficientProductsSeparated (R := R) (S := S) := by
  intro model ij
  exact ⟨LinearMap.proj ij.1, LinearMap.proj ij.2, fun _ _ => rfl⟩

theorem coefficient_product_count : Statements.CoefficientProductCount (R := R) (S := S) := by
  intro model
  constructor
  · simp [Fintype.card_prod, pow_two]
  · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.ne_of_gt model.dimension_pos))

end MachineProofs.CayleyDickson.Proofs
