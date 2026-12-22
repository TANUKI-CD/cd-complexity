module

public import specs.LoopAlgebras.BasisAlgebra
public import proofs.LoopAlgebras.Structure

/-! Proofs of the source basis, bilinearity and unit statements
specified in `specs/LoopAlgebras/BasisAlgebra.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem loop_basis_expansion : Statements.LoopBasisExpansion (R := R) := by
  intro n x
  funext a
  simp [loopBasis, Finset.sum_apply, Pi.single_apply, smul_eq_mul]

theorem loop_basis_product : Statements.LoopBasisProduct (R := R) := by
  intro n a b
  funext k
  have hs (u v : SignedIndex n) :
      (if signedMultiply n u v = k then loopBasis n a u * loopBasis n b v else 0) =
        if u = a then if v = b then if signedMultiply n a b = k then (1 : R) else 0 else 0 else 0 := by
    by_cases hu : u = a <;> by_cases hv : v = b <;>
      simp [loopBasis, hu, hv, eq_comm]
  change (∑ u, ∑ v, if signedMultiply n u v = k then loopBasis n a u * loopBasis n b v else 0) = _
  simp_rw [hs]
  simp [loopBasis, Pi.single_apply, eq_comm]

theorem loop_product_add : Statements.LoopProductAdd (R := R) := by
  intro n x y z
  constructor <;> funext k
  all_goals
    simp only [loopProduct, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : signedMultiply n a b = k <;> simp [h, add_mul, mul_add]

theorem loop_product_smul : Statements.LoopProductSMul (R := R) := by
  intro n r x y
  constructor <;> funext k
  all_goals
    simp only [loopProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : signedMultiply n a b = k
    · simp only [ite_eq_left h]
      ring
    · simp [h]

theorem loop_product_unit : Statements.LoopProductUnit (R := R) := by
  intro n x
  constructor <;> funext k
  · have hs (a b : SignedIndex n) :
        (if signedMultiply n a b = k then loopBasis n (signedOne n) a * x b else 0) =
          if a = signedOne n then if b = k then x k else 0 else 0 := by
      by_cases ha : a = signedOne n
      · subst a
        rw [(signed_one_identity n b).1]
        by_cases hb : b = k <;> simp [loopBasis, hb]
      · simp [loopBasis, ha, eq_comm]
    change (∑ a, ∑ b, if signedMultiply n a b = k then loopBasis n (signedOne n) a * x b else 0) = x k
    simp_rw [hs]
    simp
  · have hs (a b : SignedIndex n) :
        (if signedMultiply n a b = k then x a * loopBasis n (signedOne n) b else 0) =
          if b = signedOne n then if a = k then x k else 0 else 0 := by
      by_cases hb : b = signedOne n
      · subst b
        rw [(signed_one_identity n a).2]
        by_cases ha : a = k <;> simp [loopBasis, ha]
      · simp [loopBasis, hb, eq_comm]
    change (∑ a, ∑ b, if signedMultiply n a b = k then x a * loopBasis n (signedOne n) b else 0) = x k
    simp_rw [hs]
    simp

theorem loop_basis_projections : Statements.LoopBasisProjections (R := R) := by
  intro n a
  rcases a with ⟨side, p⟩
  cases side <;> constructor <;> funext i
  all_goals
    by_cases hi : i = p
    · subst i
      simp [quotientCoordinates, evaluationCoordinates, loopBasis,
        coefficient_basis_apply, signCoefficient]
    · have hpi : p ≠ i := Ne.symm hi
      simp_all [quotientCoordinates, evaluationCoordinates, loopBasis,
        coefficient_basis_apply, signCoefficient]

theorem coefficient_basis_zero : Statements.CoefficientBasisZero (R := R) := by
  intro n
  funext i
  rw [coefficient_basis_apply, CayleyDickson.Proofs.scalar_coordinate_formula]
  rfl

theorem hadamard_unit : Statements.HadamardUnit (R := R) := by
  intro n
  induction n with
  | zero =>
    funext i
    change coefficientBasis R 0 (indexZero 0) i = 1
    have hi : i = indexZero 0 := Subsingleton.elim _ _
    simp [coefficient_basis_apply, hi]
  | succ n ih =>
    have hb : coefficientBasis R (n + 1) (indexZero (n + 1)) =
        CayleyDickson.pair (coefficientBasis R n (indexZero n)) 0 := by
      rw [show indexZero (n + 1) = Fin.cons false (indexZero n) from CayleyDickson.Proofs.zero_index_cons n]
      change CayleyDickson.mapCoefficients (Int.castRingHom R) (n + 1)
        (integerBasis (n + 1) (Fin.cons false (indexZero n))) = _
      rw [integer_basis_false, CayleyDickson.Proofs.map_pair, CayleyDickson.Proofs.map_zero]
      rfl
    rw [hb, hadamard]
    simp only [CayleyDickson.Proofs.left_pair, CayleyDickson.Proofs.right_pair,
      add_zero, sub_zero, ih]
    funext i
    cases hi : i 0 <;> simp [CayleyDickson.pair, hi]

theorem loop_decomposition_units : Statements.LoopDecompositionUnits (R := R) := by
  intro n
  have h := loop_basis_projections (R := R) n (signedOne n)
  have hq : quotientCoordinates (loopUnit (R := R) n) = coefficientBasis R n (indexZero n) := h.1
  have he : evaluationCoordinates (loopUnit (R := R) n) = coefficientBasis R n (indexZero n) := by
    simpa only [loopUnit, signedOne, signedSign, Prod.fst, Prod.snd, signCoefficient, Bool.false_eq_true,
      ite_false, one_smul] using h.2
  refine ⟨hq.trans (coefficient_basis_zero n), he.trans (coefficient_basis_zero n), ?_⟩
  rw [hq, hadamard_unit]

end MachineProofs.LoopAlgebras.Proofs
