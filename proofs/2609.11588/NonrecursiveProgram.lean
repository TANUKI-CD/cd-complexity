module

public import specs.«2609.11588».NonrecursiveProgram
public import proofs.«2609.11588».PairingSchedule
public import proofs.«2609.11588».Imaginary
public import proofs.«2609.11588».Coefficients
public import proofs.Arithmetic.Products

/-! Proofs of the concrete nonrecursive bilinear program specified
in `specs/2609.11588/NonrecursiveProgram.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

theorem map_pairing_weights (f : R →+* S) (μ : ℕ → R) : Statements.MapPairingWeights f μ := by
  intro n
  induction n with
  | zero => funext i; simp [pairingWeights, mapCoefficients]
  | succ n ih =>
    simp only [pairingWeights, map_pair, map_smul, _root_.map_neg, ih]

theorem map_imaginary_mask (f : R →+* S) : Statements.MapImaginaryMask f := by
  intro n i
  by_cases hi : i = (fun _ => false) <;> simp [imaginaryMask, hi]

theorem map_nonrecursive_weight (f : R →+* S) (μ : ℕ → R) : Statements.MapNonrecursiveWeight f μ := by
  intro n term
  rcases term with ⟨tag, i⟩
  have hw : f (pairingWeights μ n i) = pairingWeights (fun k => f (μ k)) n i :=
    congrFun (map_pairing_weights f μ n) i
  fin_cases tag <;> simp [nonrecursiveWeight, map_imaginary_mask, hw]

theorem imaginary_mask_apply : Statements.ImaginaryMaskApply (R := R) := by
  intro n x i
  rw [imaginary_coordinate_formula]
  by_cases hi : i = (fun _ => false) <;> simp [imaginaryMask, hi]

theorem nonrecursive_sparse_left (μ : ℕ → R) : Statements.NonrecursiveSparseLeft μ := by
  intro n x y i
  simp only [nonrecursiveSparse, Arithmetic.sparseKeys, Finset.sum_map_toList, Finset.sum_filter,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, nonrecursiveRow, nonrecursiveWeight,
    nonrecursiveLeft, nonrecursiveRight, Fin.cons_inj]
  simp only [realPart, right, ← imaginary_mask_apply]
  ring

theorem nonrecursive_sparse_right (μ : ℕ → R) : Statements.NonrecursiveSparseRight μ := by
  intro n x y i
  simp only [nonrecursiveSparse, Arithmetic.sparseKeys, Finset.sum_map_toList, Finset.sum_filter,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, nonrecursiveRow, nonrecursiveWeight,
    nonrecursiveLeft, nonrecursiveRight, Fin.cons_inj]
  rw [scalar_coordinate_formula, pairing_weight_formula, pairing_weight_formula]
  simp only [realPart, left, right, ← imaginary_mask_apply]
  by_cases hi : i = (fun _ => false)
  · simp [hi, mul_comm, mul_left_comm, mul_assoc]
    ring
  · simp [hi, Ne.symm hi]
    ring

theorem nonrecursive_sparse_correct (μ : ℕ → R) : Statements.NonrecursiveSparseCorrect μ := by
  intro n x y
  apply halves_ext n <;> funext i
  · simpa [nonrecursive, left, pair] using nonrecursive_sparse_left μ n x y i
  · simpa [nonrecursive, right, pair] using nonrecursive_sparse_right μ n x y i

theorem nonrecursive_program_correct (μ : ℕ → R) : Statements.NonrecursiveProgramCorrect μ := by
  intro n
  have h := Arithmetic.Proofs.bilinear_sparse_program_correct (nonrecursiveRow n) id
    (nonrecursiveWeight μ n) (nonrecursiveLeft n) (nonrecursiveRight n)
  have hc : Fintype.card (NonrecursiveTerm n) = 6 * 2 ^ n := by
    simp [NonrecursiveTerm, Fintype.card_prod]
  have ho : Fintype.card (Fin (n + 1) → Bool) = 2 * 2 ^ n := by
    simp [pow_succ, Nat.mul_comm]
  refine ⟨?_, h.2.1, ?_, ?_, ?_⟩
  · intro input
    refine (h.1 input).trans ?_
    change nonrecursiveSparse μ n (fun i => input (false, i)) (fun i => input (true, i)) = _
    exact nonrecursive_sparse_correct μ n _ _
  · exact h.2.2.1.trans (by rw [hc]; ring)
  · simpa [nonrecursiveProgram, hc] using h.2.2.2.1
  · exact h.2.2.2.2.trans (by rw [hc, ho]; ring)

end MachineProofs.CayleyDickson.Proofs
