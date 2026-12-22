module

public import specs.«2609.11588».StandardBasisGeometry
public import proofs.LoopAlgebras.Decomposition
public import proofs.LoopAlgebras.SignedLoop
public import proofs.«2609.11588».Imaginary
public import proofs.«2609.11588».StandardComplexKernel

/-! Proofs of the standard basis geometry specified in
`specs/2609.11588/StandardBasisGeometry.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open LoopAlgebras LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

omit [CommRing R] in
theorem nonunit_conjugation_sign : Statements.NonunitConjugationSign := by
  intro n p hp
  have h : ¬∀ i : Fin n, p i = false := by
    intro hi
    exact hp (funext hi)
  simp [conjugationSign, h]

theorem standard_basis_imaginary : Statements.StandardBasisImaginary (R := R) := by
  intro n p hp
  have h := map_conjugate (Int.castRingHom R) n (integerBasis n p)
  rw [conjugate_integer_basis, nonunit_conjugation_sign n p hp, ite_eq_left rfl] at h
  simpa only [coefficientBasis, map_neg] using h.symm

theorem standard_basis_pairing : Statements.StandardBasisPairing (R := R) := by
  intro n p q
  rw [pairing_weight_formula, standard_pairing_weights]
  simp [coefficient_basis_apply, eq_comm]

omit [CommRing R] in
theorem standard_basis_diagonal_sign : Statements.StandardBasisDiagonalSign := by
  intro n p hp
  have h := imaginary_square (fun _ => (-1 : ℤ)) n (coefficientBasis ℤ n p)
    (standard_basis_imaginary n p hp)
  rw [quadratic, standard_basis_pairing, ite_eq_left rfl, coefficient_basis_product] at h
  have he := congrFun h (indexZero n)
  change signCoefficient ℤ (twist n p p) * coefficientBasis ℤ n (xorIndex p p) (indexZero n) =
    -scalar n (1 : ℤ) (indexZero n) at he
  rw [xor_index_self] at he
  rw [coefficient_basis_apply, ite_eq_left rfl, scalar_coordinate_formula,
    ite_eq_left (show indexZero n = (fun _ => false) from rfl), mul_one] at he
  cases hs : twist n p p <;>
    simp [signCoefficient, hs] at he ⊢

omit [CommRing R] in
theorem standard_basis_opposite_signs : Statements.StandardBasisOppositeSigns := by
  intro n p q hp hq hpq
  have h := imaginary_anticommutator (fun _ => (-1 : ℤ)) n
    (coefficientBasis ℤ n p) (coefficientBasis ℤ n q)
    (standard_basis_imaginary n p hp) (standard_basis_imaginary n q hq)
  rw [standard_basis_pairing, ite_eq_right hpq, mul_zero, scalar_zero, neg_zero,
    coefficient_basis_product, coefficient_basis_product] at h
  have he := congrFun h (xorIndex p q)
  rw [xor_commutative n q p] at he
  cases hs : twist n p q <;> cases ht : twist n q p <;>
    simp [coefficient_basis_apply, signCoefficient, hs, ht] at he ⊢

end MachineProofs.CayleyDickson.Proofs
