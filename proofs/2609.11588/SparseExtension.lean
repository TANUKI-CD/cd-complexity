module

public import specs.«2609.11588».SparseExtension
public import proofs.«2609.11588».FiniteModel
public import proofs.Arithmetic.Products

/-! Proofs of finite-generator sparse bilinear scalar extension,
specified in `specs/2609.11588/SparseExtension.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v a b c d
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type a} {ο : Type b} {κ : Type c} {ε : Type d}

theorem lifted_bilinear_coordinate_formula [Fintype ε] [DecidableEq ο] :
    Statements.LiftedBilinearCoordinateFormula (R := R) (S := S) (ι := ι) (ο := ο) (κ := κ) (ε := ε) := by
  intro model row column weight left right input oh
  rcases oh with ⟨o, h⟩
  simp only [liftedBilinearValue, sparseKeys, Finset.sum_map_toList, Finset.sum_filter,
    Fintype.sum_prod_type, liftBilinearRow, liftBilinearColumn, liftBilinearWeight,
    liftBilinearLeft, liftBilinearRight, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : row e = o
  · simp only [he, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [coefficientProduct, coefficientLinearCombination, coefficientProducts, coefficientTable,
      Finset.mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [he]

theorem lifted_bilinear_program_correct [Fintype κ] [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] [DecidableEq ο] :
    Statements.LiftedBilinearProgramCorrect (R := R) (S := S) (ι := ι) (ο := ο) (κ := κ) (ε := ε) := by
  intro model row column weight left right
  have h := bilinear_sparse_program_correct (liftBilinearRow model row) (liftBilinearColumn model column)
    (liftBilinearWeight model weight) (liftBilinearLeft model left) (liftBilinearRight model right)
  have hp : Fintype.card (LiftProducts model κ) = Fintype.card κ * model.dimension ^ 2 := by
    simp [LiftProducts, Fintype.card_prod, pow_two]
  have he : Fintype.card (LiftEdges model ε) = Fintype.card ε * model.dimension ^ 3 := by
    simp only [LiftEdges, Fintype.card_prod, Fintype.card_fin]
    ring
  have ho : Fintype.card (ο × Fin model.dimension) = Fintype.card ο * model.dimension := by simp
  refine ⟨?_, h.2.1, h.2.2.1.trans ?_, h.2.2.2.1.trans hp, h.2.2.2.2.trans ?_⟩
  · intro input
    funext oh
    exact (congrFun (h.1 input) oh).trans
      (lifted_bilinear_coordinate_formula model row column weight left right input oh)
  · rw [hp, he]
    ring
  · rw [hp, he, ho]
    ring

theorem decode_lifted_bilinear_value [Fintype ε] [DecidableEq ο] :
    Statements.DecodeLiftedBilinearValue (R := R) (S := S) (ι := ι) (ο := ο) (κ := κ) (ε := ε) := by
  intro model row column weight left right input o
  let products (e : ε) := coefficientProduct model
    (fun i => input (false, (left (column e), i))) (fun j => input (true, (right (column e), j)))
  have hp (e : ε) : coefficientDecode model (products e) =
      decodeArray model (fun ih => input (false, ih)) (left (column e)) *
        decodeArray model (fun ih => input (true, ih)) (right (column e)) :=
    decode_product model _ _
  change coefficientDecode model (fun h => ((sparseKeys row o).map (fun e => weight e * products e h)).sum) = _
  generalize sparseKeys row o = keys
  induction keys with
  | nil => exact (coefficientDecode model).map_zero
  | cons e keys ih =>
    change coefficientDecode model (weight e • products e +
      (fun h => (keys.map (fun e => weight e * products e h)).sum)) = _
    rw [decode_add, decode_smul, hp, ih]
    simp only [List.map_cons, List.sum_cons, Algebra.smul_def]

theorem lifted_bilinear_program_decode [Fintype κ] [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] [DecidableEq ο] :
    Statements.LiftedBilinearProgramDecode (R := R) (S := S) (ι := ι) (ο := ο) (κ := κ) (ε := ε) := by
  intro model row column weight left right input
  funext o
  have h := (lifted_bilinear_program_correct model row column weight left right).1 input
  exact (congrArg (fun g : (ο × Fin model.dimension) → R => coefficientDecode model (fun h => g (o, h))) h).trans
    (decode_lifted_bilinear_value model row column weight left right input o)

theorem lifted_linear_coordinate_formula [Fintype ε] [DecidableEq ο] :
    Statements.LiftedLinearCoordinateFormula (R := R) (S := S) (ι := ι) (ο := ο) (ε := ε) := by
  intro model row column weight input oh
  rcases oh with ⟨o, h⟩
  simp only [liftedLinearValue, sparseKeys, Finset.sum_map_toList, Finset.sum_filter,
    Fintype.sum_prod_type, liftLinearRow, liftLinearColumn, liftLinearWeight, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : row e = o
  · simp only [he, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [coefficientFixedMultiply, coefficientLinearCombination]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · simp [he]

theorem lifted_linear_program_correct [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq ε] [DecidableEq ο] :
    Statements.LiftedLinearProgramCorrect (R := R) (S := S) (ι := ι) (ο := ο) (ε := ε) := by
  intro model row column weight
  have h := sparse_program_correct (liftLinearRow model row) (liftLinearColumn model column) (liftLinearWeight model weight)
  have hl := sparse_program_linear (liftLinearRow model row) (liftLinearColumn model column) (liftLinearWeight model weight)
  have he : Fintype.card (LinearLiftEdges model ε) = Fintype.card ε * model.dimension ^ 2 := by
    simp [LinearLiftEdges, Fintype.card_prod, pow_two]
  have ho : Fintype.card (ο × Fin model.dimension) = Fintype.card ο * model.dimension := by simp
  refine ⟨?_, hl, h.2.1.trans ?_, h.2.2.1, h.2.2.2.trans ?_⟩
  · intro input
    funext oh
    exact (congrFun (h.1 input) oh).trans (lifted_linear_coordinate_formula model row column weight input oh)
  · rw [he]
    ring
  · rw [he, ho]
    ring

theorem decode_lifted_linear_value [Fintype ε] [DecidableEq ο] :
    Statements.DecodeLiftedLinearValue (R := R) (S := S) (ι := ι) (ο := ο) (ε := ε) := by
  intro model row column weight input o
  let terms (e : ε) := coefficientFixedMultiply model (weight e) (fun i => input (column e, i))
  have ht (e : ε) : coefficientDecode model (terms e) = weight e * decodeArray model input (column e) :=
    decode_fixed_multiply model _ _
  change coefficientDecode model (fun h => ((sparseKeys row o).map (fun e => terms e h)).sum) = _
  generalize sparseKeys row o = keys
  induction keys with
  | nil => exact (coefficientDecode model).map_zero
  | cons e keys ih =>
    change coefficientDecode model (terms e + (fun h => (keys.map (fun e => terms e h)).sum)) = _
    rw [decode_add, ht, ih]
    rfl

theorem lifted_linear_program_decode [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq ε] [DecidableEq ο] :
    Statements.LiftedLinearProgramDecode (R := R) (S := S) (ι := ι) (ο := ο) (ε := ε) := by
  intro model row column weight input
  funext o
  have h := (lifted_linear_program_correct model row column weight).1 input
  exact (congrArg (fun g : (ο × Fin model.dimension) → R => coefficientDecode model (fun h => g (o, h))) h).trans
    (decode_lifted_linear_value model row column weight input o)

end MachineProofs.CayleyDickson.Proofs
