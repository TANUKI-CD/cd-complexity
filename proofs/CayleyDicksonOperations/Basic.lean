module

public import specs.CayleyDicksonOperations.Basic
public import proofs.«2609.11588».Basic
public import proofs.«2609.11588».Imaginary
public import proofs.«2609.11588».PackedCoordinates
public import proofs.«2609.11588».Bilinear
public import proofs.LoopAlgebras.Convolution
public import Mathlib.Tactic

/-! Proofs of the propositions stated in `specs/CayleyDicksonOperations/Basic.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDicksonOperations.Proofs

open CayleyDickson CayleyDickson.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem standard_pairing_sum : Statements.StandardPairingSum (R := R) := by
  intro n
  induction n with
  | zero =>
    intro x y
    rw [Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Bool)]
    rfl
  | succ n ih =>
    intro x y
    rw [LoopAlgebras.Proofs.bit_sum n (fun i => x i * y i)]
    simp only [pairing, ih]
    simp only [left, right]
    ring

theorem norm_product_scalar : Statements.NormProductScalar (R := R) := by
  intro n x
  have h := (quadratic_identity (fun _ => (-1 : R)) n x).1
  rw [cdNorm, h, real_part_scalar]

theorem norm_sum_squares : Statements.NormSumSquares (R := R) := by
  intro n x
  have h := (quadratic_identity (fun _ => (-1 : R)) n x).1
  rw [cdNorm, h, real_part_scalar, quadratic, standard_pairing_sum]

theorem conjugate_coordinates : Statements.ConjugateCoordinates (R := R) := by
  intro n
  induction n with
  | zero =>
    intro x i
    have hi : i = (fun _ : Fin 0 => false) := Subsingleton.elim _ _
    simp [conjugate, hi]
  | succ n ih =>
    intro x i
    rcases (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective i with ⟨⟨side, j⟩, rfl⟩
    cases side
    · change pair (conjugate n (left x)) (-right x) (Fin.cons false j) =
        if Fin.cons false j = (fun _ : Fin (n + 1) => false) then x (Fin.cons false j)
        else -x (Fin.cons false j)
      rw [zero_index_cons n]
      simp only [pair, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false,
        Fin.cons_inj, true_and]
      rw [ih]
      rfl
    · change pair (conjugate n (left x)) (-right x) (Fin.cons true j) =
        if Fin.cons true j = (fun _ : Fin (n + 1) => false) then x (Fin.cons true j)
        else -x (Fin.cons true j)
      rw [zero_index_cons n]
      simp [pair, Fin.cons_inj, right]

theorem commutator_imaginary_parts : Statements.CommutatorImaginaryParts (R := R) := by
  intro n x y
  have hx := scalar_imaginary_split n x
  have hy := scalar_imaginary_split n y
  rw [cdCommutator]
  conv_lhs => rw [hx, hy]
  simp only [add_multiply, multiply_add, (scalar_multiplication (fun _ => (-1 : R)) n).1,
    (scalar_multiplication (fun _ => (-1 : R)) n).2]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scalar_coordinate_formula]
  split_ifs <;> ring

theorem commutator_imaginary_product : Statements.CommutatorImaginaryProduct (R := R) := by
  intro n x y
  rw [commutator_imaginary_parts]
  have hu : conjugate n (imaginaryPart x) = -imaginaryPart x := imaginary_part_is_imaginary n x
  have hv : conjugate n (imaginaryPart y) = -imaginaryPart y := imaginary_part_is_imaginary n y
  have hvu : multiply (fun _ => (-1 : R)) n (imaginaryPart y) (imaginaryPart x) =
      conjugate n (multiply (fun _ => (-1 : R)) n (imaginaryPart x) (imaginaryPart y)) := by
    rw [conjugate_multiply, hu, hv, neg_multiply, multiply_neg, neg_neg]
  rw [hvu]
  generalize multiply (fun _ => (-1 : R)) n (imaginaryPart x) (imaginaryPart y) = w
  have hwi : conjugate n (imaginaryPart w) = -imaginaryPart w := imaginary_part_is_imaginary n w
  have hsplit := scalar_imaginary_split n w
  generalize realPart w = r at hsplit
  generalize imaginaryPart w = t at hsplit hwi ⊢
  subst hsplit
  rw [conjugate_add, conjugate_scalar, hwi, two_smul]
  abel

theorem commutator_alternating (half : R) : Statements.CommutatorAlternating half := by
  intro hhalf n x y
  rw [insert_restrict_nonunit, insert_restrict_nonunit,
    alternating_commutator_normalization (fun _ => (-1 : R)) half hhalf,
    commutator_imaginary_parts]

theorem commutator_bilinear : Statements.CommutatorBilinear (R := R) := by
  intro n
  obtain ⟨f, hf⟩ := multiplication_bilinear_map (fun _ => (-1 : R)) n
  refine ⟨f - f.flip, fun x y => ?_⟩
  simp [cdCommutator, hf]

theorem square_formula : Statements.SquareFormula (R := R) := by
  intro n x
  have hx := scalar_imaginary_split n x
  have hvv : multiply (fun _ => (-1 : R)) n (imaginaryPart x) (imaginaryPart x) =
      -scalar n (quadratic (fun _ => (-1 : R)) n (imaginaryPart x)) :=
    imaginary_square (fun _ => (-1 : R)) n (imaginaryPart x) (imaginary_part_is_imaginary n x)
  have hv : ∀ i, imaginaryPart x i = if i = (fun _ => false) then 0 else x i :=
    fun i => imaginary_coordinate_formula n x i
  have hsq : cdSquare n x = scalar n (realPart x * realPart x) + realPart x • imaginaryPart x +
      realPart x • imaginaryPart x - scalar n (quadratic (fun _ => (-1 : R)) n (imaginaryPart x)) := by
    rw [cdSquare]
    conv_lhs => rw [hx]
    simp only [add_multiply, multiply_add, (scalar_multiplication (fun _ => (-1 : R)) n).1,
      (scalar_multiplication (fun _ => (-1 : R)) n).2, hvv]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      scalar_coordinate_formula]
    split_ifs <;> ring
  have hnorm : cdNorm n x = realPart x * realPart x +
      quadratic (fun _ => (-1 : R)) n (imaginaryPart x) := by
    rw [norm_sum_squares, quadratic, standard_pairing_sum]
    have hsplit : ∀ i, x i * x i = imaginaryPart x i * imaginaryPart x i +
        (if i = (fun _ => false) then realPart x * realPart x else 0) := by
      intro i
      rw [hv i]
      by_cases hi : i = (fun _ => false)
      · subst hi; simp [CayleyDickson.realPart]
      · simp [hi]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hsq, hnorm]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scalar_coordinate_formula, hv]
  by_cases hi : i = (fun _ => false)
  · subst hi; simp only [CayleyDickson.realPart, ite_true]; ring
  · simp only [hi, ite_false]; ring

end MachineProofs.CayleyDicksonOperations.Proofs
