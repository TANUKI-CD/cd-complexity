module

public import specs.«2609.11588».BrownHopkins
public import proofs.«2609.11588».CoordinateModules

/-! Proofs of the explicit matrix-coordinate and trace comparisons in
`specs/2609.11588/BrownHopkins.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

theorem brown_hopkins_vector_normalization : Statements.BrownHopkinsVectorNormalization := by
  intro n u v
  funext j
  simp [brownHopkinsVectorProduct, alternating, restrictNonunit, smul_eq_mul]
  ring

theorem brown_hopkins_coordinates_inverse : Statements.BrownHopkinsCoordinatesInverse := by
  intro n
  constructor
  · intro x
    apply halves_ext n <;> funext j
    all_goals by_cases hj : j = (fun _ => false)
    all_goals simp [brownHopkinsInverse, brownHopkinsCoordinates, realPart, scalar_coordinate_formula,
      insertNonunit, restrictNonunit, hj, smul_eq_mul]
    all_goals ring_nf
    all_goals simp
  · rintro ⟨⟨a,b⟩,α,β⟩
    apply Prod.ext
    · apply Prod.ext <;>
        simp [brownHopkinsCoordinates, brownHopkinsInverse, realPart,
          scalar_coordinate_formula, insertNonunit, smul_eq_mul] <;>
        ring_nf <;> simp <;> ring
    · apply Prod.ext <;> funext j <;>
        simp [brownHopkinsCoordinates, brownHopkinsInverse, restrictNonunit,
          scalar_coordinate_formula, insertNonunit, j.property, smul_eq_mul] <;>
        ring_nf <;> simp <;> ring

theorem brown_hopkins_coordinates_equivalence : Statements.BrownHopkinsCoordinatesEquivalence := by
  intro n
  let E : Coordinates ℂ (n + 1) ≃ₗ[ℂ] BrownHopkinsMatrix n :=
    { toFun := brownHopkinsCoordinates n
      invFun := brownHopkinsInverse n
      left_inv := (brown_hopkins_coordinates_inverse n).1
      right_inv := (brown_hopkins_coordinates_inverse n).2
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Prod.ext <;> simp [brownHopkinsCoordinates, realPart] <;> ring
        · apply Prod.ext <;> funext j <;> simp [brownHopkinsCoordinates, restrictNonunit, smul_eq_mul] <;> ring
      map_smul' := by
        intro r x
        apply Prod.ext
        · apply Prod.ext <;> simp [brownHopkinsCoordinates, realPart, smul_eq_mul] <;> ring
        · apply Prod.ext <;> funext j <;> simp [brownHopkinsCoordinates, restrictNonunit, smul_eq_mul] <;> ring }
  refine ⟨E, (fun _ => rfl), (fun _ => rfl), ?_⟩
  apply Prod.ext
  · apply Prod.ext <;> simp [E, brownHopkinsCoordinates, brownHopkinsUnit, unitVector,
      scalar, realPart, scalar_coordinate_formula]
  · apply Prod.ext <;> funext j <;>
      simp [E, brownHopkinsCoordinates, brownHopkinsUnit, unitVector, scalar,
        restrictNonunit, scalar_coordinate_formula, j.property]

theorem brown_hopkins_trace_coordinates : Statements.BrownHopkinsTraceCoordinates := by
  intro n x
  simp only [brownHopkinsTrace, brownHopkinsCoordinates, real_part_left]
  ring

theorem brown_hopkins_trace_zero : Statements.BrownHopkinsTraceZero := by
  intro n x
  rw [brown_hopkins_trace_coordinates]
  exact (imaginary_trace_zero (1 / 2 : ℂ) (by norm_num) (n + 1) x).symm

theorem product_real_part_imaginary : Statements.ProductRealPartImaginary := by
  intro μ n x y
  have hu := imaginary_part_is_imaginary n x
  have hv := imaginary_part_is_imaginary n y
  have halt := (imaginary_iff (1 / 2 : ℂ) (by norm_num) n _).mp
    (alternating_is_imaginary μ (1 / 2) n _ _ hu hv)
  have hprod := scalar_imaginary_product μ (1 / 2) (by norm_num) n
    (realPart x) (realPart y) (imaginaryPart x) (imaginaryPart y) hu hv
  rw [← scalar_imaginary_split n x, ← scalar_imaginary_split n y] at hprod
  have h := congrArg realPart hprod
  simpa only [(real_part_linear n).1, (real_part_linear n).2.1, real_part_scalar,
    (imaginary_iff (1 / 2 : ℂ) (by norm_num) n _).mp hu,
    (imaginary_iff (1 / 2 : ℂ) (by norm_num) n _).mp hv, halt, mul_zero, add_zero] using h

theorem brown_hopkins_trace_product_coordinates : Statements.BrownHopkinsTraceProductCoordinates := by
  intro n x y
  let μ : ℕ → ℂ := fun _ => -1
  have hstar (z : Coordinates ℂ n) : imaginaryPart (conjugate n z) = -imaginaryPart z := by
    have ht := trace_identity n z
    rw [show 2 * realPart z = realPart z + realPart z by ring, scalar_add] at ht
    have hc : conjugate n z = (scalar n (realPart z) + scalar n (realPart z)) - z := by
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using ht
    change conjugate n z - scalar n (realPart (conjugate n z)) = -(z - scalar n (realPart z))
    rw [real_part_conjugate, hc]
    abel
  have hneg₁ (u v : Coordinates ℂ n) : pairing μ n (-u) v = -pairing μ n u v := by
    simpa only [neg_one_smul, neg_one_mul] using (pairing_homogeneous μ n).1 (-1) u v
  have hneg₂ (u v : Coordinates ℂ n) : pairing μ n u (-v) = -pairing μ n u v := by
    simpa only [neg_one_smul, neg_one_mul] using (pairing_homogeneous μ n).2 (-1) u v
  change _ = 2 * realPart (pair
    (multiply μ n (left x) (left y) + (-1 : ℂ) • multiply μ n (conjugate n (right y)) (right x))
    (multiply μ n (right y) (left x) + multiply μ n (right x) (conjugate n (left y))))
  simp only [real_part_pair, (real_part_linear n).1, (real_part_linear n).2.1,
    product_real_part_imaginary, real_part_conjugate, hstar]
  change brownHopkinsTrace n (brownHopkinsMultiply n (brownHopkinsCoordinates n x)
    (brownHopkinsCoordinates n y)) =
      2 * ((realPart (left x) * realPart (left y) - pairing μ n (imaginaryPart (left x)) (imaginaryPart (left y))) +
        (-1) * (realPart (right y) * realPart (right x) - pairing μ n (-imaginaryPart (right y)) (imaginaryPart (right x))))
  dsimp [μ] at hneg₁ hneg₂ ⊢
  simp only [brownHopkinsTrace, brownHopkinsMultiply, brownHopkinsCoordinates, brownHopkinsForm,
    _root_.map_add, _root_.map_neg, _root_.map_smul, insert_restrict_nonunit,
    (pairing_additive (fun _ => (-1 : ℂ)) n).1, (pairing_additive (fun _ => (-1 : ℂ)) n).2,
    (pairing_homogeneous (fun _ => (-1 : ℂ)) n).1,
    (pairing_homogeneous (fun _ => (-1 : ℂ)) n).2, hneg₁, hneg₂]
  rw [pairing_symmetric (fun _ => (-1 : ℂ)) n (imaginaryPart (right y)) (imaginaryPart (right x))]
  ring_nf
  simp
  ring

theorem brown_hopkins_imaginary_trace_form : Statements.BrownHopkinsImaginaryTraceForm := by
  intro n x y hx hy
  rw [brown_hopkins_trace_product_coordinates]
  have h := imaginary_trace_pairing (fun _ => (-1 : ℂ)) (1 / 2) (by norm_num) (n + 1) x y hx hy
  rw [h]
  ring

theorem brown_hopkins_matrix_multiplication : Statements.BrownHopkinsMatrixMultiplication := by
  intro n x y
  let μ : ℕ → ℂ := fun _ => -1
  have hscalar (r : ℂ) : restrictNonunit n (scalar n r) = 0 := by
    funext j
    simp [restrictNonunit, scalar_coordinate_formula, j.property]
  have him (z : Coordinates ℂ n) : restrictNonunit n (imaginaryPart z) = restrictNonunit n z := by
    simp only [imaginaryPart, _root_.map_sub, hscalar, sub_zero]
  have hcoords (z w : Coordinates ℂ n) :
      restrictNonunit n (multiply μ n z w) =
        realPart z • restrictNonunit n w + realPart w • restrictNonunit n z +
          restrictNonunit n (alternating μ (1 / 2) n (imaginaryPart z) (imaginaryPart w)) := by
    have hprod := scalar_imaginary_product μ (1 / 2) (by norm_num) n
      (realPart z) (realPart w) (imaginaryPart z) (imaginaryPart w)
      (imaginary_part_is_imaginary n z) (imaginary_part_is_imaginary n w)
    rw [← scalar_imaginary_split n z, ← scalar_imaginary_split n w] at hprod
    have h := congrArg (restrictNonunit (R := ℂ) n) hprod
    simpa only [_root_.map_add, _root_.map_smul, hscalar, zero_add, him] using h
  have hstar (z : Coordinates ℂ n) : imaginaryPart (conjugate n z) = -imaginaryPart z := by
    have ht := trace_identity n z
    rw [show 2 * realPart z = realPart z + realPart z by ring, scalar_add] at ht
    have hc : conjugate n z = (scalar n (realPart z) + scalar n (realPart z)) - z := by
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using ht
    change conjugate n z - scalar n (realPart (conjugate n z)) = -(z - scalar n (realPart z))
    rw [real_part_conjugate, hc]
    abel
  have hrstar (z : Coordinates ℂ n) : restrictNonunit n (conjugate n z) = -restrictNonunit n z := by
    rw [← him (conjugate n z), hstar, _root_.map_neg, him]
  have hPa := pairing_additive μ n
  have hPh := pairing_homogeneous μ n
  have hAa := alternating_bilinear μ (1 / 2) n
  have hAs := (alternating_alternating μ (1 / 2) n).2
  have hnegP₁ (u v : Coordinates ℂ n) : pairing μ n (-u) v = -pairing μ n u v := by
    simpa only [neg_one_smul, neg_one_mul] using hPh.1 (-1) u v
  have hnegP₂ (u v : Coordinates ℂ n) : pairing μ n u (-v) = -pairing μ n u v := by
    simpa only [neg_one_smul, neg_one_mul] using hPh.2 (-1) u v
  have hnegA₁ (u v : Coordinates ℂ n) : alternating μ (1 / 2) n (-u) v = -alternating μ (1 / 2) n u v := by
    simpa only [neg_one_smul] using hAa.2.2.1 (-1) u v
  have hnegA₂ (u v : Coordinates ℂ n) : alternating μ (1 / 2) n u (-v) = -alternating μ (1 / 2) n u v := by
    simpa only [neg_one_smul] using hAa.2.2.2 (-1) u v
  have hPvv := pairing_symmetric μ n (imaginaryPart (right y)) (imaginaryPart (right x))
  have hPvu := pairing_symmetric μ n (imaginaryPart (right y)) (imaginaryPart (left x))
  have hAvv := hAs (imaginaryPart (right y)) (imaginaryPart (right x))
  have hAvu := hAs (imaginaryPart (right y)) (imaginaryPart (left x))
  dsimp [μ] at hcoords hPa hPh hAa hnegP₁ hnegP₂ hnegA₁ hnegA₂ hPvv hPvu hAvv hAvu
  apply Prod.ext <;> apply Prod.ext
  all_goals try (apply funext; intro j)
  all_goals
    simp only [brownHopkinsCoordinates, brownHopkinsMultiply, brownHopkinsForm, brownHopkinsVectorProduct,
      multiply, left_pair, right_pair, (real_part_linear n).1, (real_part_linear n).2.1,
      product_real_part_imaginary, real_part_conjugate,
      _root_.map_add, _root_.map_neg, _root_.map_smul,
      hcoords, hstar, hrstar, insert_restrict_nonunit,
      hPa.1, hPa.2, hPh.1, hPh.2, hAa.1, hAa.2.1, hAa.2.2.1, hAa.2.2.2,
      hnegP₁, hnegP₂, hnegA₁, hnegA₂, hPvv, hPvu, hAvv, hAvu,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  all_goals ring_nf
  all_goals simp
  all_goals ring

theorem brown_hopkins_algebra_equivalence : Statements.BrownHopkinsAlgebraEquivalence := by
  intro n
  obtain ⟨E, hE, hInv, hUnit⟩ := brown_hopkins_coordinates_equivalence n
  refine ⟨E, hE, hInv, hUnit, ?_, ?_⟩
  · intro x y
    simp only [hE]
    exact brown_hopkins_matrix_multiplication n x y
  · intro x
    rw [hE]
    exact brown_hopkins_trace_coordinates n x

end MachineProofs.CayleyDickson.Proofs
