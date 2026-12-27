-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.FiniteFourier.WeightedCoefficients
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import OAI.LinearAlgebra.FiniteFourier.SlotMatrix
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import OAI.LinearAlgebra.FiniteFourier.ForceLift
import Mathlib.Data.Fintype.Sort
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

-- OAI/LinearAlgebra/FiniteFourier/PhaseSublevels.lean
section

/-! # Closed sublevels of the controlled-phase rectangle value

The four-leg lift is polynomial in matrix coordinates: each coefficient is
either zero or one matrix entry. The closed-sublevel theorem for a normalized
spectral point therefore applies in each fixed matrix format. The rectangle
value assigns zero to the zero matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

section

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

/-- Matrices in affine coordinates indexed by a row-column pair. -/
abbrev matrixPoint (M : Matrix R C K) (q : R × C) : K := M q.1 q.2

/-- The phase lift carries matrix Zariski closure to tensor Zariski closure. -/
theorem phaseRaw_mem_closure {S : Set (Matrix R C K)} {M : Matrix R C K}
    (h : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' S)) :
    (phaseRaw M).coeff ∈ affineZariskiClosure ((fun A : Matrix R C K => (phaseRaw A).coeff) '' S) := by
  let f (z : ∀ i, phaseLeg R C i) : MvPolynomial (R × C) K :=
    if (z 0 : R) = z 2 ∧ (z 1 : C) = z 3 then MvPolynomial.X (z 0, z 1) else 0
  have he (A : Matrix R C K) :
      (fun z => MvPolynomial.eval (matrixPoint A) (f z)) = (phaseRaw A).coeff := by
    funext z
    rw [phaseRaw_coeff]
    dsimp only [f, phaseEntry]
    split_ifs <;> simp [matrixPoint]
    all_goals
      rename_i h₁ h₂
      first | exact (h₁ h₂).elim | exact (h₂ h₁).elim
  rw [← he]
  apply mapsTo_affineZariskiClosure_of_polynomial f _ h
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, hA, (he A).symm⟩

omit [Fintype R] [Fintype C] in
private theorem exists_member_of_mem_matrixClosure {S : Set (Matrix R C K)} {M : Matrix R C K}
    (h : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' S)) : S.Nonempty := by
  by_contra! hn
  have hf := h (1 : MvPolynomial (R × C) K) (by simp [hn])
  simp at hf

omit [Fintype R] [Fintype C] in
private theorem exists_nonzero_of_mem_matrixClosure {S : Set (Matrix R C K)} {M : Matrix R C K}
    (h : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' S)) (hne : M ≠ 0) :
    ∃ A ∈ S, A ≠ 0 := by
  by_contra! hz
  apply hne
  ext r c
  have hr := h (MvPolynomial.X (r, c)) (by
    rintro _ ⟨A, hA, rfl⟩
    simp [hz A hA, matrixPoint])
  simpa [matrixPoint] using hr

/-- The placed price bound persists on all nonzero matrices in the closure,
even when some of the four placement sites coincide. -/
theorem fourierPhasePrice_le_of_mem_closure (P : SpectralPlacementPrices K Plane)
    (x : Fin 4 → Plane) {S : Set (Matrix R C K)} {M : Matrix R C K}
    (h : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' S)) (hne : M ≠ 0)
    {B : ℝ} (hb : ∀ A ∈ S, A ≠ 0 → fourierPhasePrice P A x ≤ B) :
    fourierPhasePrice P M x ≤ B := by
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ, a, ha, he⟩
  · obtain ⟨A, hA, hAn⟩ := exists_nonzero_of_mem_matrixClosure h hne
    simpa [fourierPhasePrice, hc] using hb A hA hAn
  · change P.price (phaseRaw M) x ≤ B
    rw [he]
    apply logPrice_le_of_mem_closure φ (phaseRaw_mem_closure h) (phaseRaw_coeff_ne_zero.mpr hne) ha.le
    rintro _ ⟨A, hA, rfl⟩ hAn
    have hb' := hb A hA (phaseRaw_coeff_ne_zero.mp hAn)
    change P.price (phaseRaw A) x ≤ B at hb'
    rw [he] at hb'
    exact hb'

omit [Fintype R] [Fintype C] in
private theorem sublevel_polynomials {v : Matrix R C K → ℝ} {B : ℝ}
    (closed : ∀ M, matrixPoint M ∈ affineZariskiClosure (matrixPoint '' {A | v A ≤ B}) → v M ≤ B) :
    ∃ polys : Set (MvPolynomial (R × C) K), ∀ M,
      v M ≤ B ↔ ∀ p ∈ polys, MvPolynomial.eval (matrixPoint M) p = 0 := by
  let polys : Set (MvPolynomial (R × C) K) := {p | ∀ A, v A ≤ B → MvPolynomial.eval (matrixPoint A) p = 0}
  refine ⟨polys, fun M => ⟨fun h p hp => hp M h, ?_⟩⟩
  intro h
  apply closed
  intro p hp
  exact h p (fun A hA => hp _ ⟨A, hA, rfl⟩)

/-- Polynomial equations for the sublevel of the four-site phase price itself. -/
theorem fourierPhasePrice_sublevel_polynomials (P : SpectralPlacementPrices K Plane)
    (x : Fin 4 → Plane) (B : ℝ) :
    ∃ polys : Set (MvPolynomial (R × C) K), ∀ M : Matrix R C K,
      fourierPhasePrice P M x ≤ B ↔ ∀ p ∈ polys, MvPolynomial.eval (matrixPoint M) p = 0 := by
  apply sublevel_polynomials
  intro M hM
  by_cases hne : M = 0
  · obtain ⟨A, hA⟩ := exists_member_of_mem_matrixClosure hM
    change fourierPhasePrice P A x ≤ B at hA
    subst M
    change P.price (phaseRaw (0 : Matrix R C K)) x ≤ B
    have hz : (phaseRaw (0 : Matrix R C K)).coeff = 0 := not_ne_iff.mp fun hn =>
      phaseRaw_coeff_ne_zero.mp hn rfl
    rw [P.zero_tensor _ hz]
    have ha : 0 ≤ fourierPhasePrice P A x := by
      rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ, a, ha, he⟩
      · simp [fourierPhasePrice, hc]
      · simpa only [fourierPhasePrice, he] using rawLogPrice_nonneg φ ha.le (phaseRaw A)
    exact ha.trans hA
  · exact fourierPhasePrice_le_of_mem_closure P x hM hne (fun _ h _ => h)

/-- Polynomial equations for the rectangle-value sublevel. The positive denominator
is the normalized rectangle diagonal price. -/
theorem rectangleValue_sublevel_polynomials (P : SpectralPlacementPrices K Plane) (s c B : ℝ)
    (hpos : 0 < c + s) :
    ∃ polys : Set (MvPolynomial (R × C) K), ∀ M : Matrix R C K,
      rectangleValue (fourierPhasePrice P) M s c ≤ B ↔
        ∀ p ∈ polys, MvPolynomial.eval (matrixPoint M) p = 0 := by
  apply sublevel_polynomials
  intro M hM
  let v (A : Matrix R C K) := rectangleValue (fourierPhasePrice P) A s c
  by_cases hn : M = 0
  · obtain ⟨A, hA⟩ := exists_member_of_mem_matrixClosure hM
    change v A ≤ B at hA
    have ha : 0 ≤ v A := by dsimp [v, rectangleValue]; split <;> positivity
    simpa [hn, rectangleValue] using ha.trans hA
  · obtain ⟨A, hA, hAn⟩ := exists_nonzero_of_mem_matrixClosure hM hn
    change v A ≤ B at hA
    have ha : 0 < v A := by dsimp [v, rectangleValue]; rw [ite_eq_right hAn]; positivity
    have hB := ha.trans_le hA
    let d := 2 * (c + s)
    have hd : 0 < d := mul_pos (by norm_num) hpos
    have eqv (N : Matrix R C K) (hN : N ≠ 0) : v N ≤ B ↔
        fourierPhasePrice P N (rectangleSites (2 * s) (2 * c)) ≤ Real.logb 2 B * d := by
      dsimp only [v, rectangleValue, rectanglePrice, d]
      rw [ite_eq_right hN, ← Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hB,
        div_le_iff₀ hd]
    apply (eqv M hn).mpr
    exact fourierPhasePrice_le_of_mem_closure P _ hM hn (fun N hN hnz => (eqv N hnz).mp hN)

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedListTensor.lean
section

/-! # Spectral tests on the doubled list

The two column-index legs are distinct tensor sites with the same label. Pairing
the vector legs of two lists gives the four-terminal phase tensor of their Gram
matrix. The list value is subadditive, bounded by the number of columns, and has
Zariski-closed sublevels.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical BigOperators Matrix NNReal
noncomputable section

abbrev listLeg (R C : Type) : Fin 3 → Type := ![R,C,C]

private def triple {F : Fin 3 → Sort*} (a : F 0) (b : F 1) (c : F 2) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

instance listLegFintype (R C : Type) [Fintype R] [Fintype C] (i : Fin 3) :
    Fintype (listLeg R C i) :=
  triple (F := fun j => Fintype (listLeg R C j)) (inferInstance : Fintype R)
    (inferInstance : Fintype C) (inferInstance : Fintype C) i

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

/-- The list tensor with coefficients of ∑ⱼ uⱼ ⊗ eⱼ ⊗ eⱼ. -/
def listRaw (U : Matrix R C K) : Raw (Fin 3) K where
  Leg := listLeg R C
  finiteLeg := listLegFintype R C
  coeff z := if (z 1 : C) = z 2 then U (z 0) (z 1) else 0

def listCoordinates (r : R) (a b : C) : ∀ i, listLeg R C i :=
  triple r a b

/-- Contracting the vector index is exactly the phase lift of the bilinear pairing. -/
theorem listRaw_pair (U : Matrix R C K) (V : Matrix R D K) (z : ∀ i, phaseLeg C D i) :
    (phaseRaw (Uᵀ * V)).coeff z =
      ∑ r, (listRaw U).coeff (listCoordinates r (z 0 : C) (z 2 : C)) *
        (listRaw V).coeff (listCoordinates r (z 1 : D) (z 3 : D)) := by
  rw [phaseRaw_coeff]
  change (if (z 0 : C) = z 2 ∧ (z 1 : D) = z 3 then (Uᵀ * V) (z 0) (z 1) else 0) =
    ∑ r, (if (z 0 : C) = z 2 then U r (z 0) else 0) *
      (if (z 1 : D) = z 3 then V r (z 1) else 0)
  generalize (z 0 : C) = a, (z 2 : C) = b, (z 1 : D) = c, (z 3 : D) = d
  change C at a b
  change D at c d
  split_ifs with h h' h'' <;> simp_all [Matrix.mul_apply]
  exact (h rfl rfl).elim

private abbrev listCoeffs (U : Matrix R C K) : ((i : Fin 3) → listLeg R C i) → K :=
  (listRaw U).coeff

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

/-- Evaluation of the list at a normalized spectral point on its three sites. -/
def listValue (U : Matrix R C K) : ℝ≥0 := φ.val (ofRaw (listRaw U))

theorem listValue_add_le (U V : Matrix R C K) :
    listValue φ (U + V) ≤ listValue φ U + listValue φ V := by
  have hc : listCoeffs (U + V) = listCoeffs U + listCoeffs V := by
    funext z
    change (if (z 1 : C) = z 2 then U (z 0) (z 1) + V (z 0) (z 1) else 0) =
      (if (z 1 : C) = z 2 then U (z 0) (z 1) else 0) +
      (if (z 1 : C) = z 2 then V (z 0) (z 1) else 0)
    generalize (z 1 : C) = c, (z 2 : C) = d
    change C at c d
    split_ifs <;> simp
  have hr : (listRaw (U + V)).Restricts ((listRaw U).add (listRaw V)) := by
    change Crossing.IsRestriction (listCoeffs (U + V)) (sumCoeff (listCoeffs U) (listCoeffs V))
    rw [hc]
    exact ordinary_add_restricts _ _
  simpa only [listValue, ofRaw_add, φ.2.2.2.1] using φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr)

omit [Fintype R] in
private theorem column_sum (U : Matrix R C K) (r : R) (a b : C) :
    (if a = b then U r a else 0) =
      ∑ c : C, U r c * (if a = c then 1 else 0) * (if b = c then 1 else 0) := by
  rw [Finset.sum_eq_single b]
  · by_cases h : a = b <;> simp_all
  · intro c _ hc
    simp [hc.symm]
  · simp

omit [Fintype R] in
private theorem supported_column_sum (U : Matrix R C K) (s : Finset C)
    (hs : ∀ r c, c ∉ s → U r c = 0) (r : R) (a b : C) :
    (if a = b then U r a else 0) =
      ∑ c : s, U r c.val * (if a = c.val then 1 else 0) * (if b = c.val then 1 else 0) := by
  let f (c : C) := U r c * (if a = c then 1 else 0) * (if b = c then 1 else 0)
  rw [column_sum]
  exact (Finset.sum_subset (Finset.subset_univ s)
    (f := f) (fun c _ hc => by simp [f, hs r c hc])).symm.trans (Finset.sum_attach s f).symm

/-- Only the labels of nonzero columns have to be supplied to the three legs. -/
theorem listRaw_restricts_supported (U : Matrix R C K) (s : Finset C)
    (hs : ∀ r c, c ∉ s → U r c = 0) :
    (listRaw U).Restricts (Raw.diagonal (Fin 3) K s) := by
  let term (c : s) (_ : Fin 3) := c
  have hd : (Raw.diagonal (Fin 3) K s).coeff =
      Crossing.basisTensor (A := fun _ : Fin 3 => s) term := by
    funext x
    simp only [Raw.diagonal, Crossing.basisTensor, term]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> rfl
  change Crossing.IsRestriction (listCoeffs U) (Raw.diagonal (Fin 3) K s).coeff
  rw [hd]
  apply (Crossing.restriction_basisTensor_iff term _).mpr
  let eqLabel : C → s → K := fun i j => if i = j.val then 1 else 0
  refine ⟨triple (F := fun j => listLeg R C j → s → K)
    (fun r c => U r c.val) eqLabel eqLabel, ?_⟩
  intro z
  simp only [Fin.prod_univ_three]
  change (if (z 1 : C) = z 2 then U (z 0) (z 1) else 0) =
    ∑ c : s, U (z 0) c.val * (if (z 1 : C) = c.val then 1 else 0) *
      (if (z 2 : C) = c.val then 1 else 0)
  exact supported_column_sum U s hs (z 0) (z 1) (z 2)

/-- Sending the column index to each leg supplies the whole list at cost at most
its number of columns, independently of the number of vector coordinates. -/
theorem listValue_le_columns (U : Matrix R C K) : listValue φ U ≤ Fintype.card C := by
  have hr := listRaw_restricts_supported U Finset.univ (by simp)
  have h := φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr)
  rw [ofRaw_diagonal_eq_natCast, Fintype.card_coe, Finset.card_univ,
    show φ.val (Fintype.card C : TensorClass (Fin 3) K) =
    Fintype.card C from map_natCast (normalizedSpectrum.toRingHom φ) _] at h
  exact h

private def listCoordinatesEquiv (R C : Type) : ((i : Fin 3) → listLeg R C i) ≃ R × C × C where
  toFun z := (z 0, z 1, z 2)
  invFun p := listCoordinates p.1 p.2.1 p.2.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

omit [Fintype D] in
private theorem sum_list_project (Q : Matrix D R K) (U : Matrix R C K) (d : D) (a b : C) :
    (if a = b then (Q * U) d a else 0) =
      ∑ r, ∑ i : C, ∑ j : C, (if i = j then U r i else 0) *
        (Q d r * (if a = i then 1 else 0) * (if b = j then 1 else 0)) := by
  by_cases eq : a = b
  · subst b
    simp [Matrix.mul_apply, mul_ite, mul_comm]
  · simp [mul_ite, ite_mul, eq]

theorem listRaw_mul_restricts (Q : Matrix D R K) (U : Matrix R C K) :
    (listRaw (Q * U)).Restricts (listRaw U) := by
  change Crossing.IsRestriction (listCoeffs (Q * U)) (listCoeffs U)
  let eqLabel (i j : C) : K := if i = j then 1 else 0
  refine ⟨triple (F := fun i => listLeg D C i → listLeg R C i → K) Q eqLabel eqLabel, ?_⟩
  intro z
  let : DecidableEq (Fin 3) := Classical.decEq _
  let localMaps := triple (F := fun i => listLeg D C i → listLeg R C i → K) Q eqLabel eqLabel
  let summand (a : ∀ i, listLeg R C i) := listCoeffs U a * ∏ i, localMaps i (z i) (a i)
  apply Eq.trans _ ((listCoordinatesEquiv R C).symm.sum_comp summand)
  simp only [Fintype.sum_prod_type]
  simp only [summand, Fin.prod_univ_three]
  exact sum_list_project Q U (z 0) (z 1) (z 2)

/-- A row quotient acts locally on the vector leg and cannot increase list value. -/
theorem listValue_mul_le (Q : Matrix D R K) (U : Matrix R C K) :
    listValue φ (Q * U) ≤ listValue φ U :=
  φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (listRaw_mul_restricts Q U))

/-- Sublevel sets remain closed when the two label legs are constrained to coincide. -/
theorem listValue_le_of_mem_closure {S : Set (Matrix R C K)} {M : Matrix R C K}
    (h : matrixPoint M ∈ affineZariskiClosure (matrixPoint '' S)) {b : ℝ≥0}
    (hb : ∀ A ∈ S, listValue φ A ≤ b) : listValue φ M ≤ b := by
  let f (z : ∀ i, listLeg R C i) : MvPolynomial (R × C) K :=
    if (z 1 : C) = z 2 then MvPolynomial.X (z 0, z 1) else 0
  have he (A : Matrix R C K) :
      (fun z => MvPolynomial.eval (matrixPoint A) (f z)) = listCoeffs A := by
    funext z
    change MvPolynomial.eval (matrixPoint A) (if (z 1 : C) = z 2 then MvPolynomial.X (z 0, z 1) else 0) =
      (if (z 1 : C) = z 2 then A (z 0) (z 1) else 0)
    generalize (z 1 : C) = a, (z 2 : C) = c
    change C at a c
    split_ifs <;> simp [matrixPoint]
  apply coeffValue_le_of_mem_closure (A := listLeg R C) φ (T := listCoeffs M) (S := listCoeffs '' S)
  · rw [← he M]
    apply mapsTo_affineZariskiClosure_of_polynomial f _ h
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨A, hA, (he A).symm⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hb A hA

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedProjectedList.lean
section

/-! # Rank lost by projecting the vector leg of a list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped NNReal

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

/-- Extend a right inverse on the image to a matrix on the whole target space. -/
theorem exists_matrix_inner_inverse (Q : Matrix D R K) :
    ∃ E : Matrix R D K, Q * E * Q = Q := by
  classical
  let f := Matrix.toLin' Q
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let e := g.comp ((LinearMap.range f).projectionOnto p hp)
  refine ⟨LinearMap.toMatrix' e, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  change (f.comp e).comp f = f
  apply LinearMap.ext
  intro x
  change f (g ((LinearMap.range f).projectionOnto p hp (f x))) = f x
  rw [Submodule.projectionOnto_apply_of_mem_left hp (LinearMap.mem_range_self f x)]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

/-- The unrecovered part of the list fits in the lost rank. Its spectral value
pays for the entire difference between the original and projected list values. -/
theorem exists_low_rank_list_remainder
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (Q : Matrix D R K) (U : Matrix R C K) :
    ∃ W : Matrix R C K, Q * W = 0 ∧ Q.rank + W.rank ≤ Fintype.card R ∧
      listValue φ U ≤ listValue φ (Q * U) + listValue φ W := by
  obtain ⟨E, hE⟩ := exists_matrix_inner_inverse Q
  let W := U - E * (Q * U)
  have hW : Q * W = 0 := by
    simp only [W, Matrix.mul_sub, ← Matrix.mul_assoc, hE, sub_self]
  refine ⟨W, hW, Matrix.rank_add_rank_le_card_of_mul_eq_zero hW, ?_⟩
  calc
    listValue φ U = listValue φ (E * (Q * U) + W) := by rw [show E * (Q * U) + W = U by dsimp [W]; abel]
    _ ≤ listValue φ (E * (Q * U)) + listValue φ W := listValue_add_le φ _ _
    _ ≤ _ := add_le_add_left (listValue_mul_le φ E (Q * U)) _

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedPairing.lean
section

/-! # Pairing two triangle lists at the center of the rectangle -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix
noncomputable section

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]

private def leftSites : Fin 3 → Fin 5 := ![4,0,2]
private def rightSites : Fin 3 → Fin 5 := ![4,1,3]
private def corners : Fin 4 → Fin 5 := ![0,1,2,3]

private abbrev pairedLeg (R C : Type) (s : Fin 3 → Fin 5) (j : Fin 5) :=
  (i : {i // s i = j}) → listLeg R C i.val

private abbrev cornerLeg (C D : Type) (j : Fin 5) :=
  (i : {i // corners i = j}) → phaseLeg C D i.val

private def eqWeight {A : Type} (a b : A) : K := if a = b then 1 else 0

private def pairMap (K : Type*) [Field K] (R C D : Type) (j : Fin 5) :
    cornerLeg C D j → pairedLeg R C leftSites j × pairedLeg R D rightSites j → K := by
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))))
  · exact fun x t => eqWeight (A := C) (x ⟨0,rfl⟩) (t.1 ⟨1,rfl⟩)
  · exact fun x t => eqWeight (A := D) (x ⟨1,rfl⟩) (t.2 ⟨1,rfl⟩)
  · exact fun x t => eqWeight (A := C) (x ⟨2,rfl⟩) (t.1 ⟨2,rfl⟩)
  · exact fun x t => eqWeight (A := D) (x ⟨3,rfl⟩) (t.2 ⟨2,rfl⟩)
  · exact fun _ t => eqWeight (A := R) (t.1 ⟨0,rfl⟩) (t.2 ⟨0,rfl⟩)

private theorem paired_sum (U : Matrix R C K) (V : Matrix R D K) (a b : C) (c d : D) :
    (∑ r, (if a = b then U r a else 0) * (if c = d then V r c else 0)) =
    ∑ r, ∑ i, ∑ j, ∑ s, ∑ k, ∑ l, (if i = j then U r i else 0) *
      (if k = l then V s k else 0) * (eqWeight a i * eqWeight c k *
        eqWeight b j * eqWeight d l * eqWeight r s) := by
  simp [eqWeight, mul_ite, ite_mul, Finset.sum_ite_irrel]

theorem paired_list_restricts (U : Matrix R C K) (V : Matrix R D K) :
    ((phaseRaw (Uᵀ * V)).group corners).Restricts
      (((listRaw U).group leftSites).mul ((listRaw V).group rightSites)) := by
  let coord (A : Type) : (R × A × A) ≃ (∀ i, listLeg R A i) :=
    { toFun := fun p => listCoordinates p.1 p.2.1 p.2.2
      invFun := fun z => (z 0, z 1, z 2)
      left_inv := fun _ => rfl
      right_inv := fun z => by funext i; fin_cases i <;> rfl }
  let T := ((listRaw U).group leftSites).mul ((listRaw V).group rightSites)
  let e : ((R × C × C) × (R × D × D)) ≃ (∀ j, T.Leg j) :=
    ((coord C).prodCongr (coord D)).trans
      (((groupIndexEquiv leftSites (listRaw U).Leg).prodCongr
        (groupIndexEquiv rightSites (listRaw V).Leg)).trans
        (Equiv.arrowProdEquivProdArrow (Fin 5) ((listRaw U).group leftSites).Leg
          ((listRaw V).group rightSites).Leg).symm)
  refine ⟨pairMap K R C D, fun x => ?_⟩
  let f (q : ∀ j, T.Leg j) := T.coeff q * ∏ j, pairMap K R C D j (x j) (q j)
  let : DecidableEq (Fin 5) := Classical.decEq _
  refine Eq.trans ?_ (e.sum_comp f)
  simp only [Fintype.sum_prod_type]
  let z : ∀ i, phaseLeg C D i := fun i => x (corners i) ⟨i,rfl⟩
  refine (listRaw_pair U V z).trans ?_
  simp only [f, Fin.prod_univ_five]
  exact paired_sum U V (z 0) (z 2) (z 1) (z 3)

theorem paired_list_price_le (P : SpectralPlacementPrices K Plane)
    (U : Matrix R C K) (V : Matrix R D K)
    (hu : (listRaw U).coeff ≠ 0) (hv : (listRaw V).coeff ≠ 0)
    (a b c d x : Plane) :
    fourierPhasePrice P (Uᵀ * V) ![a,c,b,d] ≤
      P.price (listRaw U) ![x,a,b] + P.price (listRaw V) ![x,c,d] := by
  let sites : Fin 5 → Plane := ![a,c,b,d,x]
  have h := placed_price_mono P sites (paired_list_restricts U V)
  have hc : sites ∘ corners = ![a,c,b,d] := by funext i; fin_cases i <;> rfl
  have hl : sites ∘ leftSites = ![x,a,b] := by funext i; fin_cases i <;> rfl
  have hr : sites ∘ rightSites = ![x,c,d] := by funext i; fin_cases i <;> rfl
  rw [placed_price_mul P sites _ _ (((listRaw U).group_ne_zero_iff _).mpr hu)
    (((listRaw V).group_ne_zero_iff _).mpr hv), ← P.group, ← P.group, ← P.group,
    hc, hl, hr] at h
  exact h

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedListSpecialization.lean
section

/-! # The spectral value of the diagonal blocks of an echelon quotient -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical BigOperators NNReal

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

private theorem scale_tensor {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    (T : (∀ i, A i) → K) (w : ∀ i, A i → K) :
    Crossing.IsRestriction (fun x => T x * ∏ i, w i (x i)) T := by
  refine ⟨fun i x y => if x = y then w i x else 0, fun x => ?_⟩
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have diff : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hy (funext h).symm
    obtain ⟨i, hi⟩ := diff
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

/-- Multiplying each row and each column by its own scalar acts on separate
tensor legs. This is valid even when some scalars are zero. -/
theorem listValue_scale_le
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (A : Matrix R C K) (r : R → K) (c : C → K) :
    listValue φ (Matrix.of (fun i j => r i * A i j * c j)) ≤ listValue φ A := by
  let w : ∀ i, listLeg R C i → K :=
    Fin.cases r (Fin.cases c (Fin.cases (fun _ => 1) (fun i => i.elim0)))
  apply φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr ?_)
  change Crossing.IsRestriction (listRaw (Matrix.of (fun i j => r i * A i j * c j))).coeff
    (listRaw A).coeff
  have h := scale_tensor (A := listLeg R C) (listRaw A).coeff w
  have hc : (listRaw (Matrix.of (fun i j => r i * A i j * c j))).coeff =
      (fun x : ∀ i, listLeg R C i => (listRaw A).coeff x * ∏ i, w i (x i)) := by
    funext x
    rw [Fin.prod_univ_three]
    change (if (x 1 : C) = x 2 then r (x 0) * A (x 0) (x 1) * c (x 1) else 0) =
      (if (x 1 : C) = x 2 then A (x 0) (x 1) else 0) * (r (x 0) * c (x 1) * 1)
    split_ifs <;> ring
  rw [hc]
  exact h

/-- Passing from an upper block triangular list to its block diagonal cannot
increase its spectral value. Row and column blocks may have different sizes. -/
theorem listValue_diagonalBlocks_le [Infinite K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (A : Matrix R C K) (row : R → ℕ) (col : C → ℕ)
    (upper : ∀ i j, col j < row i → A i j = 0) :
    listValue φ (Matrix.of (fun i j => if row i = col j then A i j else 0)) ≤ listValue φ A := by
  let scaled (z : K) := Matrix.of (fun i j => (z ^ row i)⁻¹ * A i j * z ^ col j)
  let S := scaled '' {z | z ≠ 0}
  apply listValue_le_of_mem_closure φ (S := S)
  · intro p hp
    exact block_diagonal_specialization A row col upper p fun z hz =>
      hp _ ⟨scaled z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, _, rfl⟩
    exact listValue_scale_le φ A _ _

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedListPrice.lean
section

/-! # Transport of the vector leg of a list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D : Type} [Fintype R] [Fintype C] [Fintype D]
variable (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)

include hflat in
theorem listPrice_factor_le (A : Matrix R D K) (U : Matrix D C K)
    (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) (x a b hub : Plane) :
    P.price (listRaw (A * U)) ![x,a,b] ≤
      (dist hub a + dist hub b + dist a b) / 2 * Real.logb 2 s.card +
      dist x hub * Real.logb 2 (Fintype.card D) := by
  have ht := P.transport (listRaw U) ![x,a,b] ![hub,a,b]
  rw [Real.dist_eq, Fin.sum_univ_three] at ht
  change |P.price (listRaw U) ![x,a,b] - P.price (listRaw U) ![hub,a,b]| ≤
    dist x hub * Real.logb 2 (Fintype.card D) + dist a a * Real.logb 2 (Fintype.card C) +
    dist b b * Real.logb 2 (Fintype.card C) at ht
  simp only [dist_self, zero_mul, add_zero] at ht
  have hl := placed_price_mono P ![hub,a,b] (listRaw_restricts_supported U s hs)
  rw [triangle_label_price P hflat, Fintype.card_coe] at hl
  apply (placed_price_mono P ![x,a,b] (listRaw_mul_restricts A U)).trans
  linarith [le_abs_self (P.price (listRaw U) ![x,a,b] - P.price (listRaw U) ![hub,a,b])]

include hflat in
theorem listPrice_rank_le (W : Matrix R C K) (x a b hub : Plane) :
    P.price (listRaw W) ![x,a,b] ≤
      (dist hub a + dist hub b + dist a b) / 2 * Real.logb 2 (Fintype.card C) +
      dist x hub * Real.logb 2 W.rank := by
  obtain ⟨A, U, _, _, hfac, _⟩ := matrix_wire_factors W
  have ht := listPrice_factor_le P hflat A U Finset.univ (by simp) x a b hub
  simpa only [← hfac, Finset.card_univ, Fintype.card_fin] using ht

include hflat in
theorem listPrice_single_le (A : Matrix R (Fin 1) K) (U : Matrix (Fin 1) C K)
    (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) (x a b : Plane) :
    P.price (listRaw (A * U)) ![x,a,b] ≤ dist a b * Real.logb 2 s.card := by
  have ht := listPrice_factor_le P hflat A U s hs x a b a
  simpa only [dist_self, zero_add, add_self_div_two, Fintype.card_fin, Nat.cast_one,
    Real.logb_one, mul_zero, add_zero] using ht

variable {x a b : Plane} {δ : ℝ}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

def PricesListsAt (x a b : Plane) (δ : ℝ) : Prop :=
  ∀ (R C : Type) [Fintype R] [Fintype C] (U : Matrix R C K),
    P.price (listRaw U) ![x,a,b] = δ * Real.logb 2 (listValue φ U : ℝ)

include hflat in
theorem exists_list_triangle_point (x a b : Plane) (hab : 0 < dist a b) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop),
      PricesListsAt P ψ x a b ((dist x a + dist x b + dist a b) / 2) := by
  let diag := Raw.diagonal (Fin 3) K (Fin 2)
  have hd : P.price diag ![x,a,b] = (dist x a + dist x b + dist a b) / 2 := by
    simp [diag, triangle_label_price P hflat]
  rcases placed_price_normalized_or_collapsed P ![x,a,b] with hc | ⟨ψ, c, _, he⟩
  · linarith [hc diag, dist_nonneg (x := x) (y := a), dist_nonneg (x := x) (y := b)]
  have hc : P.price diag ![x,a,b] = c := by
    rw [he, rawLogPrice]
    unfold diag
    rw [ofRaw_diagonal_eq_natCast, show ψ.val (Fintype.card (Fin 2) : TensorClass (Fin 3) K) =
      Fintype.card (Fin 2) from map_natCast (normalizedSpectrum.toRingHom ψ) _]
    simp
  refine ⟨ψ, ?_⟩
  intro R C _ _ U
  rw [← hd, hc, he]
  rfl

theorem listValue_zero : listValue φ (0 : Matrix R C K) = 0 := by
  have hz : (listRaw (0 : Matrix R C K)).coeff = 0 := by
    funext z
    change (if (z 1 : C) = z 2 then (0 : K) else 0) = 0
    exact ite_self _
  exact (congrArg φ.val ((ofRaw_eq_zero_iff _).mpr hz)).trans φ.2.1

theorem listValue_le_of_price_le (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (U : Matrix R C K) {t : ℝ} (ht : 0 < t)
    (h : P.price (listRaw U) ![x,a,b] ≤ δ * Real.logb 2 t) :
    (listValue φ U : ℝ) ≤ t := by
  rcases (listValue φ U).coe_nonneg.eq_or_lt with hz | hu
  · exact hz.symm.trans_le ht.le
  rw [hp R C U] at h
  by_contra! hlt
  exact (not_lt_of_ge (le_of_mul_le_mul_left h hd))
    ((Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) ht hu).mpr hlt)

include hflat in
theorem listValue_single_le (hp : PricesListsAt P φ x a b δ) (hd : 0 < δ)
    (A : Matrix R (Fin 1) K) (U : Matrix (Fin 1) C K)
    (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) :
    (listValue φ (A * U) : ℝ) ≤ (s.card : ℝ) ^ (dist a b / δ) := by
  by_cases hempty : s = ∅
  · have hU : U = 0 := Matrix.ext (fun r c => hs r c (by simp [hempty]))
    rw [hU, Matrix.mul_zero, listValue_zero, NNReal.coe_zero]
    positivity
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  apply listValue_le_of_price_le P φ hp hd _ (by positivity)
  apply (listPrice_single_le P hflat A U s hs x a b).trans
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos]
  exact le_of_eq (by field_simp)

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedListBlocks.lean
section

/-! # Additivity of list values across independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} [Field K] {R C D E : Type}
    [Fintype R] [Fintype C] [Fintype D] [Fintype E]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))

private def legTriple {F : Fin 3 → Sort*} (a : F 0) (b : F 1) (c : F 2) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => i.elim0)))

omit [Fintype R] [Fintype C] [Fintype D] [Fintype E] in
private theorem list_reindex_entry (U : Matrix R C K) (r : D ≃ R) (c : E ≃ C)
    (i : D) (j k : E) :
    (if j = k then U (r i) (c j) else 0) = (if c j = c k then U (r i) (c j) else 0) := by
  simp

theorem listValue_reindex (U : Matrix R C K) (r : D ≃ R) (c : E ≃ C) :
    listValue φ (U.submatrix r c) = listValue φ U := by
  unfold listValue
  apply congrArg φ.val
  let e := legTriple (F := fun i => listLeg D E i ≃ listLeg R C i) r c c
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  exact list_reindex_entry U r c (z 0) (z 1) (z 2)

private theorem mixed_sum_zero {A B : Fin 3 → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i)
    (i j : Fin 3) (a : A i) (b : B j) (hi : y i = Sum.inl a) (hj : y j = Sum.inr b) :
    sumCoeff T U y = 0 := by
  apply sumCoeff_mixed
  · intro x he
    exact Sum.inl_ne_inr ((congrFun he j).trans hj)
  · intro x he
    exact Sum.inr_ne_inl ((congrFun he i).trans hi)

private theorem list_block_coeff (U : Matrix R C K) (V : Matrix D E K)
    (r : R ⊕ D) (a b : C ⊕ E) :
    (if a = b then (Matrix.fromBlocks U 0 0 V) r a else 0) =
    sumCoeff (A := listLeg R C) (B := listLeg D E) (listRaw U).coeff (listRaw V).coeff
      (legTriple (F := fun i => listLeg R C i ⊕ listLeg D E i) r a b) := by
  cases r with
  | inl r =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [Sum.inl.injEq, Matrix.fromBlocks_apply₁₁]
        refine (sumCoeff_inl (A := listLeg R C) (B := listLeg D E)
          (listRaw U).coeff (listRaw V).coeff (listCoordinates r a b)).symm.trans ?_
        apply congrArg (sumCoeff (A := listLeg R C) (B := listLeg D E)
          (listRaw U).coeff (listRaw V).coeff)
        funext i
        fin_cases i <;> rfl
      | inr b =>
        rw [ite_eq_right Sum.inl_ne_inr]
        exact (mixed_sum_zero _ _ _ 0 2 r b rfl rfl).symm
    | inr a =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ite_self]
      exact (mixed_sum_zero _ _ _ 0 1 r a rfl rfl).symm
  | inr r =>
    cases a with
    | inl a =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ite_self]
      exact (mixed_sum_zero _ _ _ 1 0 a r rfl rfl).symm
    | inr a =>
      cases b with
      | inl b =>
        rw [ite_eq_right Sum.inr_ne_inl]
        exact (mixed_sum_zero _ _ _ 2 0 b r rfl rfl).symm
      | inr b =>
        simp only [Sum.inr.injEq, Matrix.fromBlocks_apply₂₂]
        refine (sumCoeff_inr (A := listLeg R C) (B := listLeg D E)
          (listRaw U).coeff (listRaw V).coeff (listCoordinates r a b)).symm.trans ?_
        apply congrArg (sumCoeff (A := listLeg R C) (B := listLeg D E)
          (listRaw U).coeff (listRaw V).coeff)
        funext i
        fin_cases i <;> rfl

theorem listValue_fromBlocks (U : Matrix R C K) (V : Matrix D E K) :
    listValue φ (Matrix.fromBlocks U 0 0 V) = listValue φ U + listValue φ V := by
  let e := legTriple (F := fun i => listLeg (R ⊕ D) (C ⊕ E) i ≃
    listLeg R C i ⊕ listLeg D E i) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  unfold listValue
  rw [← φ.2.2.2.1, ← ofRaw_add]
  apply congrArg φ.val
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  have he : (fun i => e i (z i)) =
      legTriple (F := fun i => listLeg R C i ⊕ listLeg D E i) (z 0) (z 1) (z 2) := by
    funext i
    fin_cases i <;> rfl
  refine Eq.trans ?_ ((list_block_coeff U V (z 0) (z 1) (z 2)).trans
    (congrArg (sumCoeff (A := listLeg R C) (B := listLeg D E)
      (listRaw U).coeff (listRaw V).coeff) he.symm))
  unfold listRaw
  dsimp only
  congr 1

private def splitFirstBlock (R : Type) (J : ℕ) : R ⊕ (R × Fin J) ≃ R × Fin (J+1) where
  toFun := Sum.elim (fun r => (r, 0)) (fun p => (p.1, p.2.succ))
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv p := by rcases p with r | ⟨r,j⟩ <;> simp
  right_inv p := by rcases p with ⟨r,j⟩; cases j using Fin.cases <;> simp

theorem listValue_blockDiagonal {J : ℕ} (U : Fin J → Matrix R C K) :
    listValue φ (Matrix.blockDiagonal U) = ∑ j, listValue φ (U j) := by
  induction J with
  | zero =>
    have he : Matrix.blockDiagonal U = 0 := by ext ⟨_, j⟩; exact j.elim0
    rw [he, listValue_zero]
    simp
  | succ J ih =>
    have he : (Matrix.blockDiagonal U).submatrix (splitFirstBlock R J) (splitFirstBlock C J) =
        Matrix.fromBlocks (U 0) 0 0 (Matrix.blockDiagonal (fun j => U (Fin.succ j))) := by
      ext r c
      rcases r with r | ⟨r,i⟩ <;> rcases c with c | ⟨c,j⟩ <;>
        simp [splitFirstBlock, Matrix.blockDiagonal_apply, Ne.symm (Fin.succ_ne_zero _)]
    rw [← listValue_reindex φ (Matrix.blockDiagonal U) (splitFirstBlock R J) (splitFirstBlock C J),
      he, listValue_fromBlocks, ih, Fin.sum_univ_succ]

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/SlotProducts.lean
section

/-! # Matrix indices in tensor products of phases

Selecting some slots and their complement is one reindexing of each of the
row and column bases in the matrix of a powered array.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {R C K : Type*}

private def splitSlots {k : ℕ} (s : Finset (Fin k)) (A : Type*) :
    (Fin k → A) ≃ (Fin s.card → A) × (Fin sᶜ.card → A) :=
  ((finSumEquivOfFinset (s := s) rfl rfl).symm.arrowCongr (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Interleaving two arrays gives their Kronecker product after splitting both bases. -/
theorem slotMatrix_interleaved [Mul K] {k : ℕ} (s : Finset (Fin k)) (a : (Fin s.card → R × C) → K)
    (b : (Fin sᶜ.card → R × C) → K) :
    slotMatrix (fun x ↦ a (selectSlots s x) * b (selectSlots sᶜ x)) =
      ((slotMatrix a).kronecker (slotMatrix b)).submatrix (splitSlots s R) (splitSlots s C) := rfl

private def headTail (k : ℕ) (A : Type*) : (Fin (k + 1) → A) ≃ A × (Fin k → A) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := rfl

/-- Splitting off a single slot implements the induction for tensor powers. -/
theorem slotMatrix_power_succ [CommMonoid K] (a : R × C → K) (k : ℕ) :
    slotMatrix (slotPower a (k + 1)) =
      ((Matrix.of (fun r c ↦ a (r, c))).kronecker (slotMatrix (slotPower a k))).submatrix
         (headTail k R) (headTail k C) := by
  ext x y
  exact Fin.prod_univ_succ fun i ↦ a (x i, y i)

private def singletonSlot (A : Type*) : (Fin 1 → A) ≃ A := Equiv.funUnique _ _

/-- The first power represents the original matrix. -/
theorem slotMatrix_power_one [CommMonoid K] (a : R × C → K) :
    slotMatrix (slotPower a 1) = (Matrix.of (fun r c ↦ a (r,c))).submatrix
      (singletonSlot R) (singletonSlot C) := by
  ext x y
  simp [slotMatrix, slotPower, singletonSlot, Matrix.submatrix, Equiv.funUnique]

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/PhaseUnitValue.lean
section

/-! # The value of the empty matrix tensor power -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical
variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

/-- Every local format in the empty product has one basis element. Its
coefficient is the empty product `1`, giving the tensor semiring unit. -/
theorem phasePointValue_slotPower_zero
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))
    (a : R × C → K) : phasePointValue φ (slotMatrix (slotPower a 0)) = 1 := by
  let T := phaseRaw (slotMatrix (slotPower a 0))
  have equiv_nonempty (i : Fin 4) : Nonempty (T.Leg i ≃ PUnit) := by
    change Nonempty (phaseLeg (Fin 0 → R) (Fin 0 → C) i ≃ PUnit)
    fin_cases i <;> first | exact ⟨Equiv.ofUnique (Fin 0 → R) _⟩ | exact ⟨Equiv.ofUnique (Fin 0 → C) _⟩
  let eqv i := (equiv_nonempty i).some
  have hT : ofRaw T = (1 : TensorClass.{0} (Fin 4) K) := by
    rw [← ofRaw_one]
    apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent eqv ?_)
    intro z
    change (phaseRaw (slotMatrix (slotPower a 0))).coeff z = 1
    change phaseEntry (slotMatrix (slotPower a 0)) (z 2) (z 3) (z 0) (z 1) = 1
    have hr : z 2 = z 0 := Subsingleton.elim (α := Fin 0 → R) _ _
    have hc : z 3 = z 1 := Subsingleton.elim (α := Fin 0 → C) _ _
    simp [phaseEntry, slotMatrix, slotPower, hr, hc]
    exact ⟨rfl, rfl⟩
  change (φ.val (ofRaw T) : ℝ) = 1
  rw [hT, φ.property.2.1, NNReal.coe_one]

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/PhaseTensorValue.lean
section

/-! # Tensor values obtained from the spectrum of controlled phases -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))
variable {R C S D : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype D]

theorem phasePointValue_submatrix (M : Matrix R C K) (r : S ≃ R) (c : D ≃ C) :
    phasePointValue φ (M.submatrix r c) = phasePointValue φ M := by
  simp only [phasePointValue, ofRaw_phaseRaw_submatrix]

theorem phasePointValue_kronecker (M : Matrix R C K) (N : Matrix S D K) :
    phasePointValue φ (M.kronecker N) = phasePointValue φ M * phasePointValue φ N := by
  simp only [Matrix.kronecker, phasePointValue, ofRaw_phaseRaw_kronecker, φ.2.2.2.2.1, NNReal.coe_mul]

theorem phasePointValue_slotPower_one (a : R × C → K) :
    phasePointValue φ (slotMatrix (slotPower a 1)) = phasePointValue φ (Matrix.of fun r c ↦ a (r, c)) := by
  rw [slotMatrix_power_one, phasePointValue_submatrix]

private theorem phasePointValue_interleave {k : ℕ} (s : Finset (Fin k))
    (a : (Fin s.card → R × C) → K) (b : (Fin sᶜ.card → R × C) → K) :
    phasePointValue φ (slotMatrix (fun x ↦ a (selectSlots s x) * b (selectSlots sᶜ x))) =
      phasePointValue φ (slotMatrix a) * phasePointValue φ (slotMatrix b) := by
  rw [slotMatrix_interleaved, phasePointValue_submatrix, phasePointValue_kronecker]

private theorem phasePointValue_power (a : R × C → K) (k : ℕ) :
    phasePointValue φ (slotMatrix (slotPower a k)) = phasePointValue φ (slotMatrix (slotPower a 1)) ^ k := by
  induction k with
  | zero => rw [phasePointValue_slotPower_zero, pow_zero]
  | succ k ih =>
    rw [slotMatrix_power_succ, phasePointValue_submatrix, phasePointValue_kronecker, ih,
      phasePointValue_slotPower_one, pow_succ']

/-- Evaluating all powered matrix formats by the same normalized phase point
gives the value used in the weighted coefficient estimates. -/
def tensorValueOfPhasePoint (O I : Type) [Fintype O] [Fintype I] :
    TensorValue K (O × I) where
  price _ a := phasePointValue φ (slotMatrix a)
  nonneg _ := phasePointValue_nonneg φ _
  zero _ := phasePointValue_zero φ
  add a b := phasePointValue_add_le φ (slotMatrix a) (slotMatrix b)
  scale c a := phasePointValue_smul_le φ c (slotMatrix a)
  interleave := phasePointValue_interleave φ
  power := phasePointValue_power φ

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedGramValue.lean
section

/-! # Detecting the two Fourier phases in the paired lists -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical Matrix Kronecker NNReal

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

private def legs {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => i.elim0))))

private theorem diagonal_coeff [DecidableEq R] (x : Fin 4 → R) :
    (Raw.diagonal (Fin 4) K R).coeff x =
      if x 0 = x 2 ∧ x 1 = x 3 then (1 : Matrix R R K) (x 0) (x 1) else 0 := by
  have he (r : R) : x = (fun _ => r) ↔ x 0 = r ∧ x 1 = r ∧ x 2 = r ∧ x 3 = r := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h₀,h₁,h₂,h₃⟩
      funext i
      fin_cases i <;> assumption
  simp only [Raw.diagonal, he, Matrix.one_apply]
  rw [Finset.sum_eq_single (x 0)]
  · split_ifs <;> grind
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem phasePointValue_identity (R : Type) [Fintype R] [DecidableEq R] :
    phasePointValue ψ (1 : Matrix R R K) = Fintype.card R := by
  let e := legs (F := fun i => phaseLeg R R i ≃ R)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  have he : ofRaw (phaseRaw (1 : Matrix R R K)) = ofRaw (Raw.diagonal (Fin 4) K R) := by
    apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
    intro z
    refine (phaseRaw_coeff (1 : Matrix R R K) z).trans ?_
    refine Eq.trans ?_ (diagonal_coeff (K := K) (fun i => e i (z i))).symm
    unfold phaseEntry
    congr 1
  rw [phasePointValue, he, ofRaw_diagonal_eq_natCast,
    show ψ.val (Fintype.card R : TensorClass (Fin 4) K) = Fintype.card R from
      map_natCast (normalizedSpectrum.toRingHom ψ) _, NNReal.coe_natCast]

omit [Fintype C] in
private theorem row_supported_sum (M : Matrix R C K) (f : R → C)
    (hf : ∀ i j, j ≠ f i → M i j = 0) (a b : R) (c d : C) :
    phaseEntry M a c b d = ∑ r, (if a = r then M r (f r) else 0) *
      (if c = f r then 1 else 0) * (if b = r then 1 else 0) * (if d = f r then 1 else 0) := by
  rw [Finset.sum_eq_single a]
  · by_cases hc : c = f a
    · subst c
      simp [phaseEntry, eq_comm]
      split_ifs <;> grind
    · simp [phaseEntry, hc, hf a c hc]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem phasePointValue_le_of_row_supported (M : Matrix R C K) (f : R → C)
    (hf : ∀ i j, j ≠ f i → M i j = 0) : phasePointValue ψ M ≤ Fintype.card R := by
  have hr : (phaseRaw M).Restricts (Raw.diagonal (Fin 4) K R) := by
    let term (r : R) (_ : Fin 4) := r
    have hd : (Raw.diagonal (Fin 4) K R).coeff =
        Crossing.basisTensor (A := fun _ : Fin 4 => R) term := by
      funext x
      simp only [Raw.diagonal, Crossing.basisTensor, term]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> rfl
    change Crossing.IsRestriction (phaseRaw M).coeff (Raw.diagonal (Fin 4) K R).coeff
    rw [hd]
    apply (Crossing.restriction_basisTensor_iff term _).mpr
    let col (c : C) (r : R) : K := if c = f r then 1 else 0
    refine ⟨legs (F := fun i => phaseLeg R C i → R → K)
      (fun a r => if (a : R) = r then M r (f r) else 0) col
      (fun b r => if (b : R) = r then 1 else 0) col, ?_⟩
    intro z
    refine (phaseRaw_coeff M z).trans ?_
    simp only [Fin.prod_univ_four]
    exact row_supported_sum M f hf (z 0) (z 2) (z 1) (z 3)
  have h := ψ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr)
  rw [ofRaw_diagonal_eq_natCast, show ψ.val (Fintype.card R : TensorClass (Fin 4) K) =
    Fintype.card R from map_natCast (normalizedSpectrum.toRingHom ψ) _] at h
  simpa [phasePointValue] using NNReal.coe_le_coe.mpr h

theorem phasePointValue_double (H : Matrix R R K) :
    phasePointValue ψ (Matrix.fromBlocks H 0 0 H) = 2 * phasePointValue ψ H := by
  let e := (Equiv.boolProdEquivSum R).symm
  have he : Matrix.fromBlocks H 0 0 H = (Matrix.kronecker (1 : Matrix Bool Bool K) H).submatrix e e := by
    ext i j
    cases i <;> cases j <;> simp [e, Equiv.boolProdEquivSum, Matrix.kronecker]
  rw [he, phasePointValue_submatrix, phasePointValue_kronecker, phasePointValue_identity]
  simp

theorem paired_augmented_phase_bound [DecidableEq R] (H : Matrix R R K)
    (hs : Hᵀ = H) (f : R → R) (hf : ∀ i j, j ≠ f i → (Hᵀ * H) i j = 0) :
    2 * phasePointValue ψ H ≤ phasePointValue ψ ((Matrix.fromCols (1 : Matrix R R K) H)ᵀ *
      Matrix.fromCols H (1 : Matrix R R K)) +
      2 * Fintype.card R := by
  let G := (Matrix.fromCols (1 : Matrix R R K) H)ᵀ * Matrix.fromCols H (1 : Matrix R R K)
  let E := Matrix.fromBlocks H 0 0 H - G
  let p : R ⊕ R → R ⊕ R := Sum.elim Sum.inr (fun i => Sum.inl (f i))
  have hg : G = Matrix.fromBlocks H 1 (Hᵀ * H) H := by
    simp [G, Matrix.transpose_fromCols, hs]
  have he : ∀ i j, j ≠ p i → E i j = 0 := by
    intro i j h
    cases i <;> cases j <;> simp [p] at h <;> simp [E, hg]
    · rw [Matrix.one_apply, ite_eq_right (Ne.symm h)]
    · exact hf _ _ h
  have hb := phasePointValue_le_of_row_supported ψ E p he
  have ha := phasePointValue_add_le ψ G E
  rw [show G + E = Matrix.fromBlocks H 0 0 H from add_sub_cancel ..,
    phasePointValue_double] at ha
  apply ha.trans
  apply add_le_add le_rfl
  simpa [two_mul] using hb

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedDetection.lean
section

/-! # Quantitative detection of a high-rank projection of the doubled list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal Matrix

private theorem gram_ratio_bound :
    (181/50 : ℝ) ^ (51/100 : ℝ) ≤ 193/100 := by
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 193/100)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 181/50)]
  norm_num

private theorem large_list_of_paired_logs {n δ Δ u v g : ℝ}
    (hn : 0 < n) (hd : 0 < δ) (hD : 0 < Δ) (hratio : δ / Δ ≤ 51/100)
    (hgap : 5 * Δ ≤ (2*δ - Δ) * Real.logb 2 n)
    (hu : 0 < u) (hv : 0 < v) (hvmax : v ≤ 2*n)
    (hpair : Δ * Real.logb 2 g ≤ δ * Real.logb 2 u + δ * Real.logb 2 v)
    (hgram : 2 * (2:ℝ) ^ (2*δ * Real.logb 2 n / Δ) ≤ g + 2*n) :
    181/100*n ≤ u := by
  let F := (2:ℝ) ^ (2*δ * Real.logb 2 n / Δ)
  have hf : 32*n ≤ F := by
    have he : 5 + Real.logb 2 n ≤ 2*δ * Real.logb 2 n / Δ :=
      (le_div_iff₀ hD).mpr (by nlinarith)
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_logb (by norm_num) (by norm_num) hn] at h
    norm_num at h
    exact h
  by_contra! hsmall
  have hgpos : 0 < g := by unfold F at hf; linarith
  have huv : u*v ≤ (181/50)*n*n := by
    nlinarith [mul_le_mul_of_nonneg_left hvmax hu.le, mul_lt_mul_of_pos_right hsmall hn]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (mul_pos hu hv) huv
  rw [Real.logb_mul hu.ne' hv.ne', Real.logb_mul (by positivity) hn.ne',
    Real.logb_mul (by norm_num) hn.ne'] at hlog
  have hexp : Real.logb 2 g ≤ δ / Δ * Real.logb 2 (181/50) + 2*δ * Real.logb 2 n / Δ := by
    rw [div_mul_eq_mul_div, ← add_div]
    exact (le_div_iff₀ hD).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog hd.le])
  have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hgpos).mp hexp
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)] at hpow
  have hrat : (2:ℝ) ^ (δ / Δ * Real.logb 2 (181/50)) ≤ 193/100 := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0:ℝ) < 181/50),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 181/50) hratio).trans gram_ratio_bound
  have hupper : g ≤ 193/100 * F := hpow.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
  unfold F at *
  linarith

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]

theorem listRaw_coeff_ne_zero {U : Matrix R C K} : (listRaw U).coeff ≠ 0 ↔ U ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    ext i j
    have he := congrFun h (listCoordinates i j j)
    change (if j = j then U i j else 0) = 0 at he
    simpa using he
  · rintro rfl
    funext z
    change (if (z 1 : C) = z 2 then (0 : K) else 0) = 0
    exact ite_self _

variable (P : SpectralPlacementPrices K Plane)
    (φ χ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

theorem full_list_detection [Nonempty R] [DecidableEq R]
    {x a b c d : Plane} {δ Δ : ℝ}
    (hl : PricesListsAt P φ x a b δ) (hr : PricesListsAt P χ x c d δ)
    (hrect : ∀ (I : Type) [Fintype I] (M : Matrix I I K),
      fourierPhasePrice P M ![a,c,b,d] = Δ * Real.logb 2 (phasePointValue ψ M))
    (hd : 0 < δ) (hD : 0 < Δ) (hratio : δ / Δ ≤ 51/100)
    (hgap : 5 * Δ ≤ (2*δ - Δ) * Real.logb 2 (Fintype.card R))
    (H : Matrix R R K) (hs : Hᵀ = H)
    (f : R → R) (hf : ∀ i j, j ≠ f i → (Hᵀ * H) i j = 0)
    (hsat : phasePointValue ψ H = (2:ℝ) ^ (2*δ * Real.logb 2 (Fintype.card R) / Δ)) :
    (181/100 : ℝ) * Fintype.card R ≤ listValue φ (Matrix.fromCols (1 : Matrix R R K) H) := by
  let U := Matrix.fromCols (1 : Matrix R R K) H
  let V := Matrix.fromCols H (1 : Matrix R R K)
  let i := Classical.arbitrary R
  have hu : (listRaw U).coeff ≠ 0 := listRaw_coeff_ne_zero.mpr (by
    intro h; simpa [U] using congrFun (congrFun h i) (.inl i))
  have hv : (listRaw V).coeff ≠ 0 := listRaw_coeff_ne_zero.mpr (by
    intro h; simpa [V] using congrFun (congrFun h i) (.inr i))
  have hpair := paired_list_price_le P U V hu hv a b c d x
  rw [hrect, hl R (R ⊕ R) U, hr R (R ⊕ R) V] at hpair
  have hgram := paired_augmented_phase_bound ψ H hs f hf
  rw [hsat] at hgram
  apply large_list_of_paired_logs (by positivity) hd hD hratio hgap _ _ _ hpair hgram
  · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ _ hu)
  · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue χ _ hv)
  · simpa [two_mul] using NNReal.coe_le_coe.mpr (listValue_le_columns χ V)

theorem projected_list_detection [Nonempty R] [DecidableEq R]
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {x a b hub : Plane} {δ τ : ℝ}
    (hl : PricesListsAt P φ x a b δ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hτ : (dist hub a + dist hub b + dist a b) / 2 = τ) (ht : τ ≤ 1)
    (hhub : dist x hub = 1/4)
    (hexcess : (τ + 1/4 - δ) * Real.logb 2 (Fintype.card R) ≤ 11)
    (H Q : Matrix R R K)
    (hfull : (181/100 : ℝ) * Fintype.card R ≤
      listValue φ (Matrix.fromCols (1 : Matrix R R K) H))
    (hQ : ((Fintype.card R - Q.rank : ℕ) : ℝ) ≤
      (2:ℝ) ^ (-(100:ℤ)) * Fintype.card R) :
    (9/5 : ℝ) * Fintype.card R ≤ listValue φ (Q * Matrix.fromCols (1 : Matrix R R K) H) := by
  let U := Matrix.fromCols (1 : Matrix R R K) H
  obtain ⟨W, _, hr, hv⟩ := exists_low_rank_list_remainder φ Q U
  have hn : (0:ℝ) < Fintype.card R := by positivity
  have hw : (listValue φ W : ℝ) ≤ (Fintype.card R : ℝ) / 128 := by
    by_cases hz : W = 0
    · rw [hz, listValue_zero, NNReal.coe_zero]
      positivity
    have hrpos : 0 < W.rank := by
      by_contra! he
      have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he :
        Module.finrank K (LinearMap.range W.mulVecLin) = 0)
      apply hz
      apply Matrix.toLin'.injective
      rw [map_zero]
      exact LinearMap.range_eq_bot.mp hbot
    have hrle : (W.rank : ℝ) ≤ (Fintype.card R : ℝ) / 2^100 := by
      apply (show (W.rank : ℝ) ≤ ((Fintype.card R - Q.rank : ℕ) : ℝ) by exact_mod_cast (by omega :
        W.rank ≤ Fintype.card R - Q.rank)).trans
      simpa [zpow_neg, div_eq_inv_mul] using hQ
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (show (0:ℝ) < W.rank by positivity) hrle
    rw [Real.logb_div hn.ne' (by positivity), Real.logb_pow] at hlog
    simp only [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one] at hlog
    apply listValue_le_of_price_le P φ hl hd W (by positivity)
    apply (listPrice_rank_le P hflat W x a b hub).trans
    rw [hτ, hhub, Fintype.card_sum, Nat.cast_add, ← two_mul,
      Real.logb_mul (by norm_num) hn.ne', Real.logb_div hn.ne' (by norm_num)]
    have h128 : Real.logb 2 128 = 7 := by
      rw [show (128:ℝ) = 2^7 by norm_num, Real.logb_pow]
      norm_num
    rw [h128, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    norm_num at hlog
    nlinarith
  have hval : (listValue φ U : ℝ) ≤ (listValue φ (Q * U) : ℝ) + listValue φ W :=
    NNReal.coe_le_coe.mpr hv
  change _ ≤ (listValue φ (Q * U) : ℝ)
  change _ ≤ (listValue φ U : ℝ) at hfull
  linarith

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedGeometry.lean
section

/-! # The common triangle and rectangle placements for the batch -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical
noncomputable section

def batchCenter : Plane := WithLp.toLp 2 ![0,0]
def batchHub : Plane := WithLp.toLp 2 ![-1/4,0]

private theorem batch_plane_dist (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a,b] : Plane) (WithLp.toLp 2 ![c,d]) =
      Real.sqrt ((a-c)^2 + (b-d)^2) := by
  simp [PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]

theorem batch_vertical {L : ℝ} (hL : 0 ≤ L) :
    dist (rectangleSites L 1 0) (rectangleSites L 1 2) = L ∧
    dist (rectangleSites L 1 1) (rectangleSites L 1 3) = L := by
  constructor <;> simp [rectangleSites, batch_plane_dist, show L/2 - -L/2 = L by ring, Real.sqrt_sq hL]

theorem batch_center_dist (L : ℝ) (i : Fin 4) :
    dist batchCenter (rectangleSites L 1 i) = Real.sqrt (L^2 + 1) / 2 := by
  have he : Real.sqrt ((L^2 + 1)/4) = Real.sqrt (L^2 + 1) / 2 := by
    rw [Real.sqrt_div (by positivity)]
    norm_num
  rw [← he]
  fin_cases i
  · exact (batch_plane_dist 0 0 (-1/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (batch_plane_dist 0 0 (1/2) (L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (batch_plane_dist 0 0 (-1/2) (-L/2)).trans (congrArg Real.sqrt (by ring))
  · exact (batch_plane_dist 0 0 (1/2) (-L/2)).trans (congrArg Real.sqrt (by ring))

theorem batch_hub_dist : dist batchCenter batchHub = 1/4 := by
  rw [batchCenter, batchHub, batch_plane_dist]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  norm_num

theorem batch_hub_semiperimeter {L : ℝ} (hL : 0 ≤ L) :
    (dist batchHub (rectangleSites L 1 0) + dist batchHub (rectangleSites L 1 2) +
      dist (rectangleSites L 1 0) (rectangleSites L 1 2)) / 2 = batchHubTriangle L := by
  rw [(batch_vertical hL).1]
  have he (y : ℝ) (hy : y^2 = L^2/4) :
      dist batchHub (WithLp.toLp 2 ![-1/2,y]) = Real.sqrt (1/16 + L^2/4) := by
    rw [batchHub, batch_plane_dist]
    exact congrArg Real.sqrt (by nlinarith)
  change (dist batchHub (WithLp.toLp 2 ![-1/2,L/2]) +
    dist batchHub (WithLp.toLp 2 ![-1/2,-L/2]) + L) / 2 = _
  rw [he _ (by ring), he _ (by ring), batchHubTriangle]
  ring

variable {K : Type*} [Field K] (P : SpectralPlacementPrices K Plane)

theorem exists_batch_triangle_points
    (hflat : ∀ (s : Finset Plane) (hs : s.Nonempty), P.diagonal s = meanWidth s hs)
    {L : ℝ} (hL : 0 < L) :
    ∃ φ χ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop),
      PricesListsAt P φ batchCenter (rectangleSites L 1 0) (rectangleSites L 1 2) (batchTriangle L) ∧
      PricesListsAt P χ batchCenter (rectangleSites L 1 1) (rectangleSites L 1 3) (batchTriangle L) := by
  obtain ⟨hl, hr⟩ := batch_vertical hL.le
  obtain ⟨φ, hφ⟩ := exists_list_triangle_point P hflat batchCenter _ _ (hl.symm ▸ hL)
  obtain ⟨χ, hχ⟩ := exists_list_triangle_point P hflat batchCenter _ _ (hr.symm ▸ hL)
  rw [batch_center_dist, batch_center_dist, hl] at hφ
  rw [batch_center_dist, batch_center_dist, hr] at hχ
  have he : (Real.sqrt (L^2+1)/2 + Real.sqrt (L^2+1)/2 + L)/2 = batchTriangle L := by
    unfold batchTriangle
    ring
  rw [he] at hφ hχ
  exact ⟨φ, χ, hφ, hχ⟩

theorem exists_batch_rectangle_point {L : ℝ} (hL : 0 < L)
    (hnorm : P.price (Raw.diagonal (Fin 4) K (Fin 2)) (rectangleSites L 1) = L+1) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop),
      ∀ (I : Type) [Fintype I] (M : Matrix I I K),
      fourierPhasePrice P M (rectangleSites L 1) = (L+1) * Real.logb 2 (phasePointValue ψ M) := by
  rcases placed_price_normalized_or_collapsed P (rectangleSites L 1) with hc | ⟨ψ, t, _, he⟩
  · rw [hc] at hnorm
    linarith
  have ht : t = L+1 := by
    rw [he, rawLogPrice, ofRaw_diagonal_eq_natCast,
      show ψ.val (Fintype.card (Fin 2) : TensorClass (Fin 4) K) = Fintype.card (Fin 2) from
        map_natCast (normalizedSpectrum.toRingHom ψ) _] at hnorm
    simpa using hnorm
  subst t
  exact ⟨ψ, fun _ _ M => he (phaseRaw M)⟩

end
end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/PhaseTriangleBounds.lean
section

/-! # Single-leg and grouped bounds for phase placements

Transporting one tensor leg from a collapsed placement costs at most its
distance times the base-two logarithm of the leg dimension. For a controlled
phase with a repeated site, choosing that site as the common center reduces
the two triangle bounds to a single semiperimeter.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks

variable {E K : Type*} [NormedAddCommGroup E] [Field K]

/-- The actual one-leg transport estimate, for any finite tensor format. -/
theorem spectralPrice_single_le {I : Type} [Fintype I] [DecidableEq I]
    (P : SpectralPlacementPrices K E) (T : SiteTensor.Raw.{0} I K)
    (i : I) (v : E) :
    P.price T (Pi.single i v) ≤ Real.logb 2 (Fintype.card (T.Leg i)) * ‖v‖ := by
  have h := P.transport T (Pi.single i v) (fun _ ↦ 0)
  rw [P.collapsed, Real.dist_0_eq_abs] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- A common upper bound on log leg dimensions gives the one-leg hypothesis
in the first-phase force estimate. -/
theorem spectralPrice_single_le_of_logCard_le {I : Type} [Fintype I] [DecidableEq I]
    (P : SpectralPlacementPrices K E) (T : SiteTensor.Raw.{0} I K) {m : ℝ}
    (hdim : ∀ i, Real.logb 2 (Fintype.card (T.Leg i)) ≤ m) (i : I) (v : E) :
    P.price T (Pi.single i v) ≤ m * ‖v‖ :=
  (spectralPrice_single_le P T i v).trans
    (mul_le_mul_of_nonneg_right (hdim i) (norm_nonneg _))

/-- Subadditivity and the collapsed placement law allow the common-label
upper bound at the origin to be used at any center. -/
theorem common_labels_le_at_center {P : (Fin 4 → E) → ℝ} {m : ℝ}
    (hadd : ∀ x y, P (x + y) ≤ P x + P y)
    (hcollapse : ∀ U, P (fun _ ↦ U) = 0)
    (hcommon : ∀ x, P x ≤ m / 2 *
      (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖))
    (x : Fin 4 → E) (U : E) :
    P x ≤ m / 2 * (dist (x 0) (x 2) + dist (x 0) U + dist (x 2) U +
      dist (x 1) (x 3) + dist (x 1) U + dist (x 3) U) := by
  let c : Fin 4 → E := fun _ ↦ U
  have h := hadd (x - c) c
  rw [sub_add_cancel, show P c = 0 from hcollapse U, add_zero] at h
  simpa [c, dist_eq_norm, sub_sub_sub_cancel_right] using h.trans (hcommon (x - c))

/-- In either three-site grouping the triangle on the collapsed pair has
zero perimeter. The two bounds are ordered as in the first-phase argument. -/
theorem grouped_phase_semiperimeters {P : (Fin 4 → E) → ℝ} {m : ℝ}
    (hcommon : ∀ x (U : E), P x ≤ m / 2 *
      (dist (x 0) (x 2) + dist (x 0) U + dist (x 2) U +
        dist (x 1) (x 3) + dist (x 1) U + dist (x 3) U)) :
    (∀ A U A' : E, P ![A,U,A',U] ≤ m / 2 * (‖A-A'‖ + ‖A'-U‖ + ‖U-A‖)) ∧
    (∀ B U B' : E, P ![U,B,U,B'] ≤ m / 2 * (‖B'-B‖ + ‖B-U‖ + ‖U-B'‖)) := by
  constructor
  · intro A U A'
    simpa [dist_eq_norm, norm_sub_rev U A, add_comm, add_left_comm, add_assoc] using
      hcommon ![A,U,A',U] U
  · intro B U B'
    simpa [dist_eq_norm, norm_sub_rev B' B, norm_sub_rev U B', add_comm, add_left_comm, add_assoc] using
      hcommon ![U,B,U,B'] U

end FiniteFourier
end LinearAlgebra
end OAI

end
