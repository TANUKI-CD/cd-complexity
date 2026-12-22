module

public import specs.«2609.11588».OctonionRank
public import proofs.«2609.11588».Octonion
public import proofs.Arithmetic.BilinearOperations

/-! Proofs of the octonion product-formula and real rank claims
specified in `specs/2609.11588/OctonionRank.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
universe u
variable {S : Type u} [CommRing S]

theorem cross3_six_products : Statements.Cross3SixProducts (S := S) := by
  intro x y
  funext k
  fin_cases k <;>
    simp [cross3, cross3Weight, cross3LeftCoordinate, cross3RightCoordinate,
      Fin.sum_univ_succ, Finset.sum_apply] <;> ring

theorem cross3_bilinear_rank : Statements.Cross3BilinearRank (S := S) := by
  have h := Arithmetic.Proofs.finite_indexed_bilinear_rank (Fin 6) (cross3 (S := S))
    (fun j => LinearMap.proj (cross3LeftCoordinate j))
    (fun j => LinearMap.proj (cross3RightCoordinate j)) cross3Weight cross3_six_products
  simpa only [Fintype.card_fin] using h

theorem octonion_leaf_bilinear_rank : Statements.OctonionLeafBilinearRank (S := S) := by
  intro ι half
  let L : Fin 4 → (Fin 7 → S) →ₗ[S] (Fin 3 → S) := fun j =>
    { toFun := octonionLeafMap ι j
      map_add' := fun x y => (octonion_leaf_linear ι 0 j x y 0 0).1
      map_smul' := fun r x => (octonion_leaf_linear ι r j x 0 0 0).2.1 }
  let T : Fin 4 → (Fin 3 → S) →ₗ[S] (Fin 7 → S) := fun j =>
    { toFun := octonionLeafTranspose ι j
      map_add' := fun v w => (octonion_leaf_linear ι 0 j 0 0 v w).2.2.1
      map_smul' := fun r v => (octonion_leaf_linear ι r j 0 0 v 0).2.2.2 }
  let c : Fin 4 → S := ![-ι, half, half, half]
  have hf (x y : Fin 7 → S) : octonionLeaf ι half x y =
      ∑ j, c j • T j (cross3 (L j x) (L j y)) := by
    simp [Fin.sum_univ_succ, c, L, T, octonionLeaf, smul_add, add_assoc]
  have h := Arithmetic.Proofs.finite_indexed_bilinear_rank (Fin 4 × Fin 6) (octonionLeaf ι half)
    (fun j => (LinearMap.proj (cross3LeftCoordinate j.2)).comp (L j.1))
    (fun j => (LinearMap.proj (cross3RightCoordinate j.2)).comp (L j.1))
    (fun j => c j.1 • T j.1 (cross3Weight j.2)) (by
      intro x y
      rw [hf, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [cross3_six_products, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [map_smul, LinearMap.comp_apply, LinearMap.proj_apply]
      exact smul_comm _ _ _)
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

omit [CommRing S] in
theorem complex_coefficient_bilinear_rank : Statements.ComplexCoefficientBilinearRank := by
  let A : Fin 3 → ℂ →ₗ[ℝ] ℝ := ![Complex.reLm, Complex.imLm, Complex.reLm + Complex.imLm]
  refine ⟨A, A, ![1 - Complex.I, -1 - Complex.I, Complex.I], ?_⟩
  intro x y
  simp only [Fin.sum_univ_succ, A,
    Matrix.cons_val_zero, Matrix.cons_val_succ, LinearMap.add_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

omit [CommRing S] in
theorem complex_octonion_coordinate_rank : Statements.ComplexOctonionCoordinateRank := by
  have h := Arithmetic.Proofs.bilinear_rank_restrict_scalars
    (R := ℝ) (S := ℂ) (octonionLeaf Complex.I (1 / 2)) 24 3
    (octonion_leaf_bilinear_rank Complex.I (1 / 2)) complex_coefficient_bilinear_rank
  have he : octonionCross (S := ℂ) = octonionLeaf Complex.I (1 / 2) := by
    funext x y
    exact octonion_leaf_formula Complex.I (1 / 2) Complex.I_mul_I (by norm_num) x y
  rw [← he] at h
  exact h

omit [CommRing S] in
theorem complex_octonion_bilinear_rank : Statements.ComplexOctonionBilinearRank := by
  let E : (Fin 7 → ℂ) →ₗ[ℂ] Coordinates ℂ 3 :=
    { toFun := octonionInsert
      map_add' := fun x y => (octonion_insert_linear 0 x y).1
      map_smul' := fun r x => (octonion_insert_linear r x 0).2 }
  have h := Arithmetic.Proofs.bilinear_rank_linear_composition (R := ℝ)
    (octonionCross (S := ℂ)) 72 complex_octonion_coordinate_rank
    (LinearMap.id : (Fin 7 → ℂ) →ₗ[ℝ] (Fin 7 → ℂ))
    (LinearMap.id : (Fin 7 → ℂ) →ₗ[ℝ] (Fin 7 → ℂ)) (E.restrictScalars ℝ)
  have he : (fun x y : Fin 7 → ℂ => alternating (fun _ => (-1 : ℂ)) (1 / 2) 3
      (octonionInsert x) (octonionInsert y)) =
      fun x y => (E.restrictScalars ℝ) (octonionCross x y) := by
    funext x y
    exact octonion_alternating_formula (1 / 2) (by norm_num) x y
  unfold Statements.ComplexOctonionBilinearRank
  rw [he]
  exact h

end MachineProofs.CayleyDickson.Proofs
