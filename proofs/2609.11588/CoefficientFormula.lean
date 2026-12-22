module

public import specs.«2609.11588».CoefficientFormula
public import proofs.«2609.11588».NonrecursiveExtension
public import proofs.«2609.11588».Fields
public import proofs.Arithmetic.Bilinear

/-! Proofs of general coefficient formulas and their fusion,
specified in `specs/2609.11588/CoefficientFormula.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem coefficient_formula_exists : Statements.CoefficientFormulaExists (R := R) (S := S) := by
  intro model
  let e : Fin (model.dimension ^ 2) ≃ (Fin model.dimension × Fin model.dimension) :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin, pow_two])).symm
  refine ⟨model.dimension ^ 2, (coefficient_product_count model).2, le_rfl, ⟨{
    left := fun j => LinearMap.proj (e j).1
    right := fun j => LinearMap.proj (e j).2
    weight := fun j => model.generator (e j).1 * model.generator (e j).2
    correct := ?_
  }⟩⟩
  intro a b
  exact (coefficient_decomposition model a b).trans (e.sum_comp (fun ij =>
    (a ij.1 * b ij.2) • (model.generator ij.1 * model.generator ij.2))).symm

theorem decode_coefficient_formula_product : Statements.DecodeCoefficientFormulaProduct (R := R) (S := S) := by
  intro model β formula a b
  rw [coefficientFormulaProduct, decode_linear_combination, ← formula.correct]

theorem coefficient_formula_bilinear_rank : Statements.CoefficientFormulaBilinearRank (R := R) (S := S) := by
  intro model β h
  obtain ⟨formula⟩ := h
  exact ⟨formula.left, formula.right, formula.weight, formula.correct⟩

theorem coefficient_formula_list_fusion {ε : Type w} :
    Statements.CoefficientFormulaListFusion (R := R) (S := S) (ε := ε) := by
  intro model β formula keys weight a b
  induction keys with
  | nil => simp only [List.map_nil, List.sum_nil, zero_smul, Finset.sum_const_zero]
  | cons e keys ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, formula.correct, Finset.smul_sum, smul_smul,
      add_smul, Finset.sum_add_distrib]

theorem nonrecursive_general_fusion : Statements.NonrecursiveGeneralFusion (R := R) (S := S) := by
  intro model β formula μ n x y
  ext o
  simp_rw [← nonrecursive_sparse_correct]
  unfold nonrecursiveSparse
  have hw := map_nonrecursive_weight (algebraMap R S) μ n
  simp_rw [← hw]
  simpa only [decodeArray, Algebra.smul_def] using
    coefficient_formula_list_fusion model β formula (Arithmetic.sparseKeys (nonrecursiveRow n) o)
    (nonrecursiveWeight μ n) (fun e h => x (nonrecursiveLeft n e, h))
    (fun e h => y (nonrecursiveRight n e, h))

theorem scalar_coefficient_formula_exists : Statements.ScalarCoefficientFormulaExists (R := R) (S := S) := by
  intro model e hgen
  have hd (a : Fin model.dimension → R) : coefficientDecode model a = algebraMap R S (a (e.symm 0)) := by
    change (∑ i, a i • model.generator i) = _
    rw [← e.symm.sum_comp (fun i => a i • model.generator i)]
    simp [hgen, Algebra.smul_def]
  refine ⟨{
    left := fun _ => LinearMap.proj (e.symm 0)
    right := fun _ => LinearMap.proj (e.symm 0)
    weight := fun _ => 1
    correct := ?_
  }⟩
  intro a b
  simp only [hd, LinearMap.proj_apply, Algebra.smul_def, Fin.sum_univ_one, _root_.map_mul, mul_one]

theorem quadratic_coefficient_formula_exists : Statements.QuadraticCoefficientFormulaExists (R := R) (S := S) := by
  intro model e ε ρ hgen₀ hgen₁ hρ
  have hd (a : Fin model.dimension → R) : coefficientDecode model a =
      algebraMap R S (a (e.symm 0)) + algebraMap R S (a (e.symm 1)) * ρ := by
    change (∑ i, a i • model.generator i) = _
    rw [← e.symm.sum_comp (fun i => a i • model.generator i)]
    simp [Fin.sum_univ_succ, hgen₀, hgen₁, Algebra.smul_def]
  let l₀ : (Fin model.dimension → R) →ₗ[R] R := LinearMap.proj (e.symm 0)
  let l₁ : (Fin model.dimension → R) →ₗ[R] R := LinearMap.proj (e.symm 1)
  let forms : Fin 3 → (Fin model.dimension → R) →ₗ[R] R := ![l₀, l₁, l₀ + l₁]
  refine ⟨{
    left := forms
    right := forms
    weight := ![1 - ρ, algebraMap R S ε - ρ, ρ]
    correct := ?_
  }⟩
  intro a b
  rw [hd, hd]
  simpa [forms, l₀, l₁, Fin.sum_univ_succ, Algebra.smul_def, add_assoc] using
    quadratic_three_products ε ρ hρ (a (e.symm 0)) (a (e.symm 1)) (b (e.symm 0)) (b (e.symm 1))

end MachineProofs.CayleyDickson.Proofs
