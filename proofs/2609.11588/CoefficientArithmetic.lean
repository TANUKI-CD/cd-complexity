module

public import specs.«2609.11588».CoefficientArithmetic
public import proofs.«2609.11588».CoefficientFormula
public import proofs.Arithmetic.EfficientMatrices

/-! Proofs of the counted coefficient arithmetic specified in
`specs/2609.11588/CoefficientArithmetic.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem coefficient_linear_form_coordinates : Statements.CoefficientLinearFormCoordinates (R := R) (S := S) := by
  intro model L a
  calc
    _ = ∑ i, a i • L (Pi.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = L (∑ i, a i • Pi.single i 1) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (L.map_smul (a i) (Pi.single i 1)).symm
    _ = L a := congrArg L (pi_eq_sum_univ' a).symm

theorem efficient_coefficient_fixed_correct : Statements.EfficientCoefficientFixedCorrect (R := R) (S := S) := by
  intro model c
  have h := Arithmetic.Proofs.efficient_matrix_program_correct (coefficientPivot model)
    (fun _ : Fin model.dimension => (id : Fin model.dimension → Fin model.dimension))
    (fun h i => model.represent (c * model.generator i) h)
  refine ⟨?_, h.2.2.1, ?_, ?_, ?_⟩
  · intro input
    ext o
    refine (congrFun (h.1 input) o).trans ?_
    change (∑ i, model.represent (c * model.generator i) o * input i) =
      ∑ i, input i * model.represent (c * model.generator i) o
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · simpa only [efficientCoefficientFixedProgram, Fintype.card_fin] using h.2.2.2.1
  · simpa only [efficientCoefficientFixedProgram, Fintype.card_fin, pow_two] using h.2.2.2.2.1
  · refine h.2.2.2.2.2.trans ?_
    simp only [Fintype.card_fin]
    ring

theorem efficient_coefficient_fixed_decode : Statements.EfficientCoefficientFixedDecode (R := R) (S := S) := by
  intro model c a
  rw [(efficient_coefficient_fixed_correct model c).1 a, decode_fixed_multiply]

theorem coefficient_fixed_source_bounds : Statements.CoefficientFixedSourceBounds (R := R) (S := S) := by
  intro model c
  have h := efficient_coefficient_fixed_correct model c
  refine ⟨h.2.1, ?_, ?_⟩
  · rw [h.2.2.1, Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_two]
    apply Nat.sub_le_sub_right
    have hd : 1 ≤ model.dimension := model.dimension_pos
    nlinarith [Nat.mul_le_mul_left (model.dimension ^ 2) hd]
  · rw [h.2.2.2.1]
    omega

theorem efficient_coefficient_projection_correct : Statements.EfficientCoefficientProjectionCorrect (R := R) (S := S) := by
  intro model π
  have h := Arithmetic.Proofs.efficient_matrix_program_correct (coefficientPivot model)
    (fun _ : Unit => (id : Fin model.dimension → Fin model.dimension)) (fun _ i => π (model.generator i))
  refine ⟨?_, h.2.2.1, ?_, ?_, ?_⟩
  · intro input
    ext o
    refine (congrFun (h.1 input) o).trans ?_
    change (∑ i, π (model.generator i) * input i) = ∑ i, input i * π (model.generator i)
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · simpa only [efficientCoefficientProjectionProgram, Fintype.card_unique, Fintype.card_fin, Nat.one_mul] using h.2.2.2.1
  · simpa only [efficientCoefficientProjectionProgram, Fintype.card_unique, Fintype.card_fin, Nat.one_mul] using h.2.2.2.2.1
  · refine h.2.2.2.2.2.trans ?_
    simp only [Fintype.card_unique, Fintype.card_fin, Nat.one_mul]
    omega

theorem efficient_coefficient_projection_decode : Statements.EfficientCoefficientProjectionDecode (R := R) (S := S) := by
  intro model π a
  have h := congrFun ((efficient_coefficient_projection_correct model π).1 a) ()
  exact h.trans (projection_decode model π a)

theorem coefficient_forms_program_correct {κ : Type w} [Fintype κ] [DecidableEq κ] :
    Statements.CoefficientFormsProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model β forms
  have h := Arithmetic.Proofs.efficient_matrix_program_correct (coefficientPivot model)
    (fun o : κ × Fin β => fun h => (o.1, h)) (fun o h => forms o.1 o.2 (Pi.single h 1))
  refine ⟨?_, h.2.2.1, ?_, ?_, ?_⟩
  · intro input
    ext o
    exact (congrFun (h.1 input) o).trans (coefficient_linear_form_coordinates model _ _)
  · simpa only [coefficientFormsProgram, Fintype.card_prod, Fintype.card_fin] using h.2.2.2.1
  · simpa only [coefficientFormsProgram, Fintype.card_prod, Fintype.card_fin] using h.2.2.2.2.1
  · simpa only [coefficientFormsProgram, Fintype.card_prod, Fintype.card_fin] using h.2.2.2.2.2

theorem coefficient_reconstruction_correct {κ : Type w} [Fintype κ] [DecidableEq κ] :
    Statements.CoefficientReconstructionCorrect (R := R) (S := S) (κ := κ) := by
  intro model β hβ weights
  have h := Arithmetic.Proofs.efficient_matrix_program_correct (⟨0, hβ⟩ : Fin β)
    (fun o : κ × Fin model.dimension => fun j => (o.1, j)) (fun o j => model.represent (weights j) o.2)
  refine ⟨?_, h.2.2.1, ?_, ?_, ?_⟩
  · intro input
    ext o
    refine (congrFun (h.1 input) o).trans ?_
    change (∑ j, model.represent (weights j) o.2 * input (o.1, j)) =
      ∑ j, input (o.1, j) * model.represent (weights j) o.2
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · simpa only [coefficientFormulaReconstructionProgram, Fintype.card_prod, Fintype.card_fin] using h.2.2.2.1
  · simpa only [coefficientFormulaReconstructionProgram, Fintype.card_prod, Fintype.card_fin] using h.2.2.2.2.1
  · simpa only [coefficientFormulaReconstructionProgram, Fintype.card_prod, Fintype.card_fin] using h.2.2.2.2.2

theorem coefficient_reconstruction_decode {κ : Type w} [Fintype κ] [DecidableEq κ] :
    Statements.CoefficientReconstructionDecode (R := R) (S := S) (κ := κ) := by
  intro model β hβ weights input
  rw [(coefficient_reconstruction_correct model β hβ weights).1 input]
  funext i
  exact decode_linear_combination model weights (fun j => input (i, j))

theorem coefficient_scale_program_correct : Statements.CoefficientScaleProgramCorrect (R := R) (S := S) := by
  intro model r
  have hc := Arithmetic.Proofs.tabulate_program_correct (ι := Fin model.dimension) 1 (fun _ => r) (fun i => .scale 0 i)
  have hm := Arithmetic.Proofs.tabulate_program_counts (ι := Fin model.dimension) 1 (fun _ => r) (fun i => .scale 0 i)
  have hl := Arithmetic.Proofs.tabulate_program_linear_counts (ι := Fin model.dimension) 1 (fun _ => r) (fun i => .scale 0 i)
  have hcomp : (coefficientScaleProgram model r).Computes (fun a => r • a) := by
    intro a
    ext i
    exact congrFun (hc a) i
  refine ⟨hcomp, ?_, ?_, ?_, rfl, ?_⟩
  · simpa [coefficientScaleProgram, InputOperation.variableProducts] using hm.2.1
  · simpa [coefficientScaleProgram, InputOperation.additions] using hl.1
  · simpa [coefficientScaleProgram, InputOperation.fixedScalarProducts] using hl.2
  · intro a
    rw [hcomp a, decode_smul]

theorem coefficient_addition_source_counts : Statements.CoefficientAdditionSourceCounts (R := R) (S := S) := by
  intro model
  have ha := Arithmetic.Proofs.tabulate_program_counts (ι := Bool × Fin model.dimension) 0
    (Fin.elim0 : Fin 0 → R) (fun i => .add (false, i) (true, i))
  have hs := Arithmetic.Proofs.tabulate_program_counts (ι := Bool × Fin model.dimension) 0
    (Fin.elim0 : Fin 0 → R) (fun i => .subtract (false, i) (true, i))
  have hla := Arithmetic.Proofs.tabulate_program_linear_counts (ι := Bool × Fin model.dimension) 0
    (Fin.elim0 : Fin 0 → R) (fun i => .add (false, i) (true, i))
  have hls := Arithmetic.Proofs.tabulate_program_linear_counts (ι := Bool × Fin model.dimension) 0
    (Fin.elim0 : Fin 0 → R) (fun i => .subtract (false, i) (true, i))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pointwiseAddProgram, InputOperation.variableProducts] using ha.2.1
  · simpa [pointwiseAddProgram, InputOperation.additions] using hla.1
  · simpa [pointwiseAddProgram, InputOperation.fixedScalarProducts] using hla.2
  · simpa [pointwiseSubtractProgram, InputOperation.variableProducts] using hs.2.1
  · simpa [pointwiseSubtractProgram, InputOperation.additions] using hls.1
  · simpa [pointwiseSubtractProgram, InputOperation.fixedScalarProducts] using hls.2

end MachineProofs.CayleyDickson.Proofs
