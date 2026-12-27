-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.FiniteFourier.PhaseKernel
import OAI.LinearAlgebra.FiniteFourier.ForceLift
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import Mathlib.LinearAlgebra.Matrix.Kronecker
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Finset.Sort

-- OAI/LinearAlgebra/FiniteFourier/PhasePrice.lean
section

/-! # Spectral placement of a controlled phase

The input and output copies of the row label occupy legs 0 and 2.
The two copies of the column label occupy legs 1 and 3. At coincident
positions the spectral placement groups the corresponding coordinate spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

/-- Input row, input column, output row, output column. -/
def phaseLeg (R C : Type) : Fin 4 → Type := ![R, C, R, C]

private def fourLegs {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i ↦ i.elim0))))

instance phaseLegFintype (R C : Type) [Fintype R] [Fintype C] (i : Fin 4) :
    Fintype (phaseLeg R C i) := by
  exact fourLegs (F := fun j ↦ Fintype (phaseLeg R C j)) (inferInstance : Fintype R) (inferInstance : Fintype C)
    (inferInstance : Fintype R) (inferInstance : Fintype C) i

variable {K : Type*} [Field K] {R C S D : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype D]

/-- The four-leg tensor associated with an ordinary operator on two registers. -/
def operatorRaw (T : Matrix (R × C) (R × C) K) : Raw (Fin 4) K where
  Leg := phaseLeg R C
  finiteLeg := phaseLegFintype R C
  coeff z := T (z 2, z 3) (z 0, z 1)

/-- The tensor of the diagonal operator associated with `M`. -/
def phaseRaw (M : Matrix R C K) : Raw (Fin 4) K := operatorRaw (phaseWidthZero M)

omit [Fintype R] [Fintype C] in
private theorem phaseEntry_flip (M : Matrix R C K) (r r' : R) (c c' : C) :
    phaseEntry M r' c' r c = phaseEntry M r c r' c' := by
  by_cases hr : r = r' <;> by_cases hc : c = c' <;> simp_all [phaseEntry, eq_comm]

theorem phaseRaw_coeff (M : Matrix R C K) (z : ∀ i, phaseLeg R C i) :
    (phaseRaw M).coeff z = phaseEntry M (z 0) (z 1) (z 2) (z 3) := by
  exact phaseEntry_flip M _ _ _ _

/-- The manuscript's price `P_M(A,B,A',B')`. -/
def fourierPhasePrice (P : SpectralPlacementPrices K Plane) : PhasePrice (Matrix R C K) :=
  fun M x ↦ P.price (phaseRaw M) x

/-- An assignment in the four chosen coordinate bases. -/
def phaseCoordinates (r : R) (c : C) (s : R) (d : C) (i : Fin 4) : phaseLeg R C i :=
  fourLegs r c s d i

theorem phaseRaw_coeff_ne_zero {M : Matrix R C K} : (phaseRaw M).coeff ≠ 0 ↔ M ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    ext r c
    change M r c = (0 : K)
    have he := congrFun h (phaseCoordinates r c r c)
    change phaseEntry M r c r c = 0 at he
    simpa only [phaseEntry, eq_self, and_self, ite_true] using he
  · rintro rfl
    funext z
    change (phaseRaw (0 : Matrix R C K)).coeff (show ∀ i, phaseLeg R C i from z) = 0
    rw [phaseRaw_coeff]
    change (if z 0 = z 2 ∧ z 1 = z 3 then (0 : K) else 0) = 0
    exact ite_self _

/-- A single spectral point at the occupied sites computes every grouped
nonzero phase price for every finite choice of row and column labels. -/
theorem fourierPhasePrice_normalized_group (P : SpectralPlacementPrices K Plane)
    {J : Type} [Fintype J] [Nontrivial J] (x : J ↪ Plane) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop),
      0 < P.price (Raw.diagonal J K (Fin 2)) x ∧
        ∀ (σ : Fin 4 → J) (R C : Type) [Fintype R] [Fintype C] (M : Matrix R C K), M ≠ 0 →
          fourierPhasePrice P M (x ∘ σ) = rawLogPrice φ
            (P.price (Raw.diagonal J K (Fin 2)) x) ((phaseRaw M).group σ) := by
  obtain ⟨φ, hc, hφ⟩ := P.normalized_group x
  exact ⟨φ, hc, fun σ _ _ _ _ M hM ↦ hφ σ (phaseRaw M) (phaseRaw_coeff_ne_zero.mpr hM)⟩

section Placement

variable {I X : Type} [Fintype I] [Nonempty I] [MetricSpace X]

/-- Either all legs are at a single site or one normalized spectral point
on the original labels computes every tensor after identifying co-located sites. -/
theorem placed_price_normalized_or_collapsed (P : SpectralPlacementPrices K X) (x : I → X) :
    (∀ T : Raw.{0} I K, P.price T x = 0) ∨
      ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ), 0 < c ∧
        ∀ T : Raw.{0} I K, P.price T x = rawLogPrice φ c T := by
  classical
  let J := Set.range x
  let σ : I → J := Set.rangeFactorization x
  let y : J ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  cases subsingleton_or_nontrivial J with
  | inl h =>
    left
    let i₀ : I := Classical.arbitrary I
    have he : x = fun _ ↦ x i₀ := funext fun i ↦ congrArg y (h.elim (σ i) (σ i₀))
    exact fun T ↦ he ▸ P.collapsed T (x i₀)
  | inr h =>
    right
    let : Fintype J := Fintype.ofFinite _
    obtain ⟨φ, hpos, hφ⟩ := P.normalized_group y
    refine ⟨groupSpectralPoint σ Set.rangeFactorization_surjective φ, _, hpos, ?_⟩
    intro T
    by_cases hT : T.coeff = 0
    · rw [P.zero_tensor T hT, rawLogPrice_zero _ _ _ hT]
    · exact hφ σ T hT

theorem placed_price_mono (P : SpectralPlacementPrices K X) (x : I → X)
    {T S : Raw.{0} I K} (h : T.Restricts S) : P.price T x ≤ P.price S x := by
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ, c, hc, he⟩
  · simp only [hc, le_refl]
  · rw [he, he]; exact rawLogPrice_mono φ hc.le h

theorem placed_price_class_eq (P : SpectralPlacementPrices K X) (x : I → X)
    {T S : Raw.{0} I K} (h : ofRaw T = ofRaw S) : P.price T x = P.price S x :=
  le_antisymm (placed_price_mono P x (ofRaw_eq_iff.mp h).1)
    (placed_price_mono P x (ofRaw_eq_iff.mp h).2)

theorem placed_price_mul (P : SpectralPlacementPrices K X) (x : I → X)
    (T S : Raw.{0} I K) (hT : T.coeff ≠ 0) (hS : S.coeff ≠ 0) :
    P.price (T.mul S) x = P.price T x + P.price S x := by
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ, c, _, he⟩
  · simp [hc]
  · rw [he, he, he, rawLogPrice_mul φ c T S hT hS]

end Placement

omit [Fintype R] [Fintype C] [Fintype S] [Fintype D] in
private theorem phaseEntry_submatrix (M : Matrix R C K) (r : S ≃ R) (c : D ≃ C)
    (s t : S) (d e : D) :
    phaseEntry (M.submatrix r c) s d t e = phaseEntry M (r s) (c d) (r t) (c e) := by
  simp [phaseEntry]

/-- Independent permutations or reindexings of each of the two matrix labels
act by basis changes at all four sites. -/
theorem ofRaw_phaseRaw_submatrix (M : Matrix R C K) (r : S ≃ R) (c : D ≃ C) :
    ofRaw (phaseRaw (M.submatrix r c)) = ofRaw (phaseRaw M) := by
  let e := fourLegs (F := fun i ↦ phaseLeg S D i ≃ phaseLeg R C i) r c r c
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  change phaseEntry (M.submatrix r c) (z 2) (z 3) (z 0) (z 1) =
    phaseEntry M (r (z 2)) (c (z 3)) (r (z 0)) (c (z 1))
  exact phaseEntry_submatrix M r c _ _ _ _

theorem fourierPhasePrice_reindex (P : SpectralPlacementPrices K Plane) (x : Fin 4 → Plane)
    (M : Matrix R C K) (r : S ≃ R) (c : D ≃ C) :
    fourierPhasePrice P (M.submatrix r c) x = fourierPhasePrice P M x :=
  placed_price_class_eq P x (ofRaw_phaseRaw_submatrix M r c)

open scoped Kronecker

omit [Fintype R] [Fintype C] [Fintype S] [Fintype D] in
private theorem phaseEntry_kronecker (M : Matrix R C K) (N : Matrix S D K)
    (r r' : R × S) (c c' : C × D) :
    phaseEntry (M ⊗ₖ N) r c r' c' = phaseEntry M r.1 c.1 r'.1 c'.1 * phaseEntry N r.2 c.2 r'.2 c'.2 := by
  simp only [phaseEntry, Prod.ext_iff, Matrix.kroneckerMap_apply]
  split_ifs <;> simp_all

/-- The phase of a Kronecker product is the sitewise tensor product, with
paired coordinate labels in each of the four local spaces. -/
theorem ofRaw_phaseRaw_kronecker (M : Matrix R C K) (N : Matrix S D K) :
    ofRaw (phaseRaw (M ⊗ₖ N)) = ofRaw (phaseRaw M) * ofRaw (phaseRaw N) := by
  rw [← ofRaw_mul]
  let e := fourLegs (F := fun i ↦ phaseLeg (R × S) (C × D) i ≃
    phaseLeg R C i × phaseLeg S D i) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro z
  change phaseEntry (M ⊗ₖ N) (z 2) (z 3) (z 0) (z 1) =
    phaseEntry M (z 2).1 (z 3).1 (z 0).1 (z 1).1 * phaseEntry N (z 2).2 (z 3).2 (z 0).2 (z 1).2
  exact phaseEntry_kronecker M N _ _ _ _

theorem fourierPhasePrice_kronecker (P : SpectralPlacementPrices K Plane) (x : Fin 4 → Plane)
    (M : Matrix R C K) (N : Matrix S D K) (hM : M ≠ 0) (hN : N ≠ 0) :
    fourierPhasePrice P (M ⊗ₖ N) x = fourierPhasePrice P M x + fourierPhasePrice P N x := by
  exact (placed_price_class_eq P x (ofRaw_phaseRaw_kronecker M N : _ =
    ofRaw ((phaseRaw M).mul (phaseRaw N)))).trans (placed_price_mul P x _ _
      (phaseRaw_coeff_ne_zero.mpr hM) (phaseRaw_coeff_ne_zero.mpr hN))

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/PhaseValueLaws.lean
section

/-! # Spectral values of sums and scalar multiples of controlled phases -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop))

/-- The real-valued evaluation of a controlled phase by a normalized point. -/
def phasePointValue (M : Matrix R C K) : ℝ := φ.val (ofRaw (phaseRaw M))

theorem phasePointValue_nonneg (M : Matrix R C K) : 0 ≤ phasePointValue φ M :=
  NNReal.coe_nonneg _

@[simp] theorem phasePointValue_zero : phasePointValue φ (0 : Matrix R C K) = 0 := by
  have h : (phaseRaw (0 : Matrix R C K)).coeff = 0 := by
    by_contra hn
    exact (phaseRaw_coeff_ne_zero.mp hn) rfl
  simp [phasePointValue, (ofRaw_eq_zero_iff _).mpr h, φ.2.1]

private abbrev phaseCoeffs (M : Matrix R C K) : ((i : Fin 4) → phaseLeg R C i) → K :=
  (phaseRaw M).coeff

private theorem phaseRaw_coeff_add (M N : Matrix R C K) : phaseCoeffs (M + N) =
    phaseCoeffs M + phaseCoeffs N := by
  funext z
  change (phaseRaw (M + N)).coeff z = (phaseRaw M).coeff z + (phaseRaw N).coeff z
  rw [phaseRaw_coeff (M + N) z, phaseRaw_coeff M z, phaseRaw_coeff N z]
  simp only [phaseEntry]
  split <;> simp_all
  rfl

/-- Local block addition maps the direct sum of the two phases to the phase
of the matrix sum. -/
theorem phasePointValue_add_le (M N : Matrix R C K) :
    phasePointValue φ (M + N) ≤ phasePointValue φ M + phasePointValue φ N := by
  have hr : (phaseRaw (M + N)).Restricts ((phaseRaw M).add (phaseRaw N)) := by
    change Crossing.IsRestriction (phaseCoeffs (M + N)) (sumCoeff (phaseCoeffs M) (phaseCoeffs N))
    rw [phaseRaw_coeff_add]
    exact ordinary_add_restricts _ _
  have h := φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr)
  simpa [phasePointValue, φ.2.2.2.1] using (NNReal.coe_le_coe.mpr h)

private theorem phaseRaw_coeff_smul (a : K) (M : Matrix R C K) :
    phaseCoeffs (a • M) = a • phaseCoeffs M := by
  funext z
  change (phaseRaw (a • M)).coeff z = a * (phaseRaw M).coeff z
  rw [phaseRaw_coeff (a • M) z, phaseRaw_coeff M z]
  simp only [phaseEntry]
  split <;> simp_all
  rfl

/-- Scaling one local map realizes the phase of an arbitrary scalar multiple. -/
theorem phasePointValue_smul_le (a : K) (M : Matrix R C K) :
    phasePointValue φ (a • M) ≤ phasePointValue φ M := by
  have hr : (phaseRaw (a • M)).Restricts (phaseRaw M) := by
    change Crossing.IsRestriction (phaseCoeffs (a • M)) (phaseCoeffs M)
    rw [phaseRaw_coeff_smul]
    exact scalar_mul_restricts a _
  exact NNReal.coe_le_coe.mpr (φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr hr))

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/TriangleLabelPrice.lean
section

/-!
# A common label on a triangle

The price of an arbitrary finite label is the binary price multiplied by
its base-two logarithmic dimension. This computation applies when sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical NNReal

variable {K : Type*} {X : Type} [Field K] [MetricSpace X]

/-- A common label on any finite placement, whose sites may coincide. -/
theorem placed_diagonal_log_card (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] [Nonempty I] (x : I → X) (O : Type) [Fintype O] :
    P.price (Raw.diagonal I K O) x =
      P.price (Raw.diagonal I K (Fin 2)) x * Real.logb 2 (Fintype.card O) := by
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ, c, _, he⟩
  · simp only [hc, zero_mul]
  · have eval (A : Type) [Fintype A] : φ.val (ofRaw (Raw.diagonal I K A)) =
        (Fintype.card A : ℝ≥0) := by
      rw [ofRaw_diagonal_eq_natCast]
      exact map_natCast (normalizedSpectrum.toRingHom φ) _
    simp only [he, rawLogPrice, eval, NNReal.coe_natCast, Fintype.card_fin,
      Nat.cast_ofNat, NNReal.coe_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

noncomputable local instance triangleLabelPriceDecidableEq : DecidableEq Plane := Classical.decEq _

private theorem triangle_range (a b z : Plane) :
    Finset.univ.image (![a,b,z] : Fin 3 → Plane) = {a,b,z} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The three-site price in the common-label construction is logarithmic
dimension times Euclidean semiperimeter. -/
theorem triangle_label_price (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (S : Finset Plane) (hS : S.Nonempty), P.diagonal S = meanWidth S hS)
    (O : Type) [Fintype O] (a b z : Plane) :
    P.price (Raw.diagonal (Fin 3) K O) ![a,b,z] =
      (dist a b + dist a z + dist b z) / 2 * Real.logb 2 (Fintype.card O) := by
  rw [placed_diagonal_log_card, P.price_binaryDiagonal_eq, triangle_range,
    hflat _ (Finset.insert_nonempty _ _), meanWidth_triangle, dist_comm z a]
  ring

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/SwapPrice.lean
section

/-! # The four-leg tensor of a weighted swap

The extra basis coordinate at the center records the pair of output
labels. When these two labels have been copied there, a single local
functional changes all nonzero swap weights to one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} {K : Type*} [Field K] [Fintype G]

/-- The four-leg coefficient of a weighted swap, with the weight indexed by
the pair of output labels as in the two-phase construction. -/
def weightedSwapEntry (w : G × G → K) (i j i' j' : G) : K :=
  if i = j' ∧ j = i' then w (i',j') else 0

/-- The corresponding two-register operator matrix. -/
def weightedSwapMatrix (w : G × G → K) : Matrix (G × G) (G × G) K :=
  fun y x ↦ weightedSwapEntry w x.1 x.2 y.1 y.2

/-- The four-site tensor of the weighted swap. -/
def swapRaw (w : G × G → K) : Raw (Fin 4) K := operatorRaw (weightedSwapMatrix w)

theorem swapRaw_coeff (w : G × G → K) (z : ∀ i, phaseLeg G G i) :
    (swapRaw w).coeff z = weightedSwapEntry w (z 0) (z 1) (z 2) (z 3) := rfl

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/RectanglePoint.lean
section

/-! # A common normalized point for a Fourier rectangle

At distinct corners the spectral placement supplies a single spectral point
for all matrix formats. The diagonal semiperimeter gives its normalization.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K]

private theorem rectangle_injective {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Function.Injective (rectangleSites (2*s) (2*c)) := by
  intro i j hij
  have hx := congrArg (fun p : Plane ↦ p 0) hij
  have hy := congrArg (fun p : Plane ↦ p 1) hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first
    | change -(2*c)/2 = (2*c)/2 at hx; linarith
    | change (2*c)/2 = -(2*c)/2 at hx; linarith
    | change -(2*s)/2 = (2*s)/2 at hy; linarith
    | change (2*s)/2 = -(2*s)/2 at hy; linarith)

/-- The spectral point and all rectangle matrix values agree on every finite
matrix format, with the usual zero value at the zero matrix. -/
theorem exists_rectangle_point (P : SpectralPlacementPrices K Plane) {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c)
    (hnormal : P.price (Raw.diagonal (Fin 4) K (Fin 2)) (rectangleSites (2*s) (2*c)) = 2*(c+s)) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 4) K → _ → Prop),
      ∀ (O I : Type) [Fintype O] [Fintype I] (M : Matrix O I K),
        (φ.val (ofRaw (phaseRaw M)) : ℝ) = rectangleValue (fourierPhasePrice P) M s c := by
  let x : Fin 4 ↪ Plane := ⟨rectangleSites (2*s) (2*c), rectangle_injective hs hc⟩
  obtain ⟨φ, hφ⟩ := P.normalized x
  refine ⟨φ, ?_⟩
  intro O I _ _ M
  by_cases hM : M = 0
  · have hzero : (phaseRaw M).coeff = 0 := not_not.mp fun h ↦ phaseRaw_coeff_ne_zero.mp h hM
    rw [(ofRaw_eq_zero_iff _).mpr hzero, φ.property.1, rectangleValue, ite_eq_left hM]
    rfl
  · rw [rectangleValue, ite_eq_right hM]
    change _ = 2 ^ (P.price (phaseRaw M) x / (2 * (c+s)))
    have hd : P.price (Raw.diagonal (Fin 4) K (Fin 2)) x = 2*(c+s) := hnormal
    rw [hφ _ (phaseRaw_coeff_ne_zero.mpr hM), hd, mul_div_cancel_left₀ _ (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num)]
    exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ _ (phaseRaw_coeff_ne_zero.mpr hM))

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/PhaseContraction.lean
section

/-! # Local contraction of two controlled phases

The six sites carry the four outer legs and the two internal register wires.
At an internal site the local functional pairs the output of the first
phase with the input of the second through the intermediate basis change.
At an outer site it applies the given input or output matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical BigOperators

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- Sites in the concatenation are input, intermediate, and output pairs. -/
def phaseInputSites : Fin 4 → Fin 6 := ![0,1,2,3]
def phaseOutputSites : Fin 4 → Fin 6 := ![2,3,4,5]
def phaseBoundarySites : Fin 4 → Fin 6 := ![0,1,4,5]

variable {K : Type*} [Field K] {G : Type} [Fintype G]

private abbrev Full (G : Type) := (i : Fin 4) → phaseLeg G G i

private def fullEquiv (G : Type) : Full G ≃ (G × G) × (G × G) where
  toFun z := ((z 0,z 1),(z 2,z 3))
  invFun z := phaseCoordinates z.1.1 z.1.2 z.2.1 z.2.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

private abbrev matching (p : G × G) : Full G := phaseCoordinates p.1 p.2 p.1 p.2

private theorem sum_phase (M : Matrix G G K) (F : Full G → K) :
    ∑ a : Full G, (phaseRaw M).coeff a * F a =
      ∑ p : G × G, M p.1 p.2 * F (matching p) := by
  rw [← (fullEquiv G).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single p]
  · change phaseEntry M p.1 p.2 p.1 p.2 * _ = _
    rw [show phaseEntry M p.1 p.2 p.1 p.2 = M p.1 p.2 by simp [phaseEntry]]
    rfl
  · intro q _ hq
    have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun h ↦ hq (Prod.ext h.1 h.2)
    change (if q.1 = p.1 ∧ q.2 = p.2 then _ else 0) * _ = _
    simp [hne]
  · simp

private theorem sum_pair_phases (M D : Matrix G G K)
    (w : (∀ i, (phaseRaw M).Leg i) → (∀ i, (phaseRaw D).Leg i) → K) :
    (∑ a, ∑ b, (phaseRaw M).coeff a * (phaseRaw D).coeff b * w a b) =
      ∑ i : G × G, ∑ j : G × G, M i.1 i.2 * (D j.1 j.2 * w (matching i) (matching j)) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hf (T : Matrix G G K) (f : (∀ i, (phaseRaw T).Leg i) → K) :
      (∑ a, (phaseRaw T).coeff a * f a) = ∑ p : G × G, T p.1 p.2 * f (matching p) := by
    exact sum_phase T f
  simp_rw [hf D, hf M]

private abbrev GroupLeg (G : Type) (s : Fin 4 → Fin 6) (j : Fin 6) :=
  (t : {i // s i = j}) → phaseLeg G G t.1

private def localContraction (A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (j : Fin 6) :
    GroupLeg G phaseBoundarySites j →
      GroupLeg G phaseInputSites j × GroupLeg G phaseOutputSites j → K := by
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0))))))
  · exact fun x t ↦ A₀ (t.1 ⟨0,rfl⟩) (x ⟨0,rfl⟩)
  · exact fun x t ↦ B₀ (t.1 ⟨1,rfl⟩) (x ⟨1,rfl⟩)
  · exact fun _ t ↦ A₁ (t.2 ⟨0,rfl⟩) (t.1 ⟨2,rfl⟩)
  · exact fun _ t ↦ B₁ (t.2 ⟨1,rfl⟩) (t.1 ⟨3,rfl⟩)
  · exact fun x t ↦ A₂ (x ⟨2,rfl⟩) (t.2 ⟨2,rfl⟩)
  · exact fun x t ↦ B₂ (x ⟨3,rfl⟩) (t.2 ⟨3,rfl⟩)

private def pairGrouping {I J : Type} [Fintype I] [Fintype J] (σ τ : I → J)
    (T U : Raw.{0} I K) :
    ((∀ i, T.Leg i) × (∀ i, U.Leg i)) ≃
      (∀ j, ((T.group σ).mul (U.group τ)).Leg j) :=
  ((groupIndexEquiv σ T.Leg).prodCongr (groupIndexEquiv τ U.Leg)).trans
    (Equiv.arrowProdEquivProdArrow J (T.group σ).Leg (U.group τ).Leg).symm

private theorem sum_grouped_mul {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (σ τ : I → J)
    (T U : Raw.{0} I K) (w : (∀ j, ((T.group σ).mul (U.group τ)).Leg j) → K) :
    (∑ q, ((T.group σ).mul (U.group τ)).coeff q * w q) =
      ∑ a, ∑ b, T.coeff a * U.coeff b * w (pairGrouping σ τ T U (a,b)) := by
  let f := fun q ↦ ((T.group σ).mul (U.group τ)).coeff q * w q
  change (∑ q, f q) = _
  calc
    _ = ∑ z, f (pairGrouping σ τ T U z) :=
      ((pairGrouping σ τ T U).sum_comp f).symm
    _ = _ := (Fintype.sum_prod_type _).trans (by rfl)

/-- The product of the two phase tensors supplies the complete network
operator by six local linear maps, including arbitrary maps on each
register before, between and after the phases. -/
theorem twoPhase_operatorRaw_restricts {W : Matrix (G × G) (G × G) K}
    (M D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K)
    (hW : ∀ x y, W x y = ∑ i : G × G, ∑ j : G × G, D j.1 j.2 * M i.1 i.2 *
      A₀ i.1 y.1 * B₀ i.2 y.2 * A₁ j.1 i.1 * B₁ j.2 i.2 * A₂ x.1 j.1 * B₂ x.2 j.2) :
    ((operatorRaw W).group phaseBoundarySites).Restricts
      (((phaseRaw M).group phaseInputSites).mul ((phaseRaw D).group phaseOutputSites)) := by
  let act := localContraction A₀ B₀ A₁ B₁ A₂ B₂
  refine ⟨act, fun x ↦ ?_⟩
  let e := pairGrouping phaseInputSites phaseOutputSites (phaseRaw M) (phaseRaw D)
  let Wt (a b : Full G) := ∏ j, act j (x j) (e (a,b) j)
  apply Eq.trans _ (sum_grouped_mul phaseInputSites phaseOutputSites (phaseRaw M) (phaseRaw D)
    (fun q ↦ ∏ j, act j (x j) (q j))).symm
  apply Eq.trans _ (sum_pair_phases M D Wt).symm
  change W _ _ = _
  rw [hW]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Wt, Fin.prod_univ_six]
  change _ = M i.1 i.2 * (D j.1 j.2 *
    (A₀ i.1 (x 0 ⟨0,rfl⟩) * B₀ i.2 (x 1 ⟨1,rfl⟩) *
      A₁ j.1 i.1 * B₁ j.2 i.2 * A₂ (x 4 ⟨2,rfl⟩) j.1 * B₂ (x 5 ⟨3,rfl⟩) j.2))
  change D j.1 j.2 * M i.1 i.2 * A₀ i.1 (x 0 ⟨0,rfl⟩) * B₀ i.2 (x 1 ⟨1,rfl⟩) *
    A₁ j.1 i.1 * B₁ j.2 i.2 * A₂ (x 4 ⟨2,rfl⟩) j.1 * B₂ (x 5 ⟨3,rfl⟩) j.2 = _
  ring

/-- The price of a two-phase kernel is bounded by the sum of the phase prices
for any intermediate positions, even when some of the six sites coincide. -/
theorem twoPhase_price_le (P : SpectralPlacementPrices K Plane)
    (M D A₀ B₀ A₁ B₁ A₂ B₂ : Matrix G G K) (hM : M ≠ 0) (hD : D ≠ 0)
    (A B U V C F : Plane) :
    P.price (operatorRaw (twoPhaseKernel M D A₀ B₀ A₁ B₁ A₂ B₂)) ![A,B,C,F] ≤
      fourierPhasePrice P M ![A,B,U,V] + fourierPhasePrice P D ![U,V,C,F] := by
  let x : Fin 6 → Plane := ![A,B,U,V,C,F]
  have hext : x ∘ phaseBoundarySites = ![A,B,C,F] := by funext i; fin_cases i <;> rfl
  have hin : x ∘ phaseInputSites = ![A,B,U,V] := by funext i; fin_cases i <;> rfl
  have hout : x ∘ phaseOutputSites = ![U,V,C,F] := by funext i; fin_cases i <;> rfl
  let W := twoPhaseKernel M D A₀ B₀ A₁ B₁ A₂ B₂
  have hl := twoPhase_operatorRaw_restricts (W := W) M D A₀ B₀ A₁ B₁ A₂ B₂
    (twoPhaseKernel_apply M D A₀ B₀ A₁ B₁ A₂ B₂)
  have h := placed_price_mono P x hl
  rw [placed_price_mul P x _ _ (((phaseRaw M).group_ne_zero_iff _).mpr (phaseRaw_coeff_ne_zero.mpr hM))
    (((phaseRaw D).group_ne_zero_iff _).mpr (phaseRaw_coeff_ne_zero.mpr hD)),
    ← P.group, ← P.group, ← P.group, hext, hin, hout] at h
  exact h

/-- A concrete two-phase realization gives one weighted swap whose price is
bounded by those of the phases at every placement of the internal registers. -/
theorem TwoPhasesGiveWeightedSwap.exists_price_le {M : Matrix G G K}
    (h : TwoPhasesGiveWeightedSwap M) (P : SpectralPlacementPrices K Plane) (hM : M ≠ 0) :
    ∃ w : G × G → Kˣ, ∀ A B U V C F : Plane,
      P.price (swapRaw (fun t ↦ (w t : K))) ![A,B,C,F] ≤
        fourierPhasePrice P M ![A,B,U,V] + fourierPhasePrice P M ![U,V,C,F] := by
  obtain ⟨A₀,B₀,A₁,B₁,A₂,B₂,w,hw⟩ := h.exists_kernel_eq
  change twoPhaseKernel M M A₀ B₀ A₁ B₁ A₂ B₂ = weightedSwapMatrix (fun t ↦ (w t : K)) at hw
  refine ⟨w, fun A B U V C F ↦ ?_⟩
  simpa only [hw, swapRaw] using twoPhase_price_le P M M A₀ B₀ A₁ B₁ A₂ B₂ hM hM A B U V C F

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/PhaseCommonLabels.lean
section

/-! # Construction of a phase from two shared triangle labels

The fifth site receives both labels and evaluates the coefficient `M x y`.
The four terminal maps keep the two prescribed copies of each label. Grouping
permits the center to coincide with any terminal.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

private def rowTriangle : Fin 3 ↪ Fin 5 := ⟨![0, 2, 4], by decide⟩
private def colTriangle : Fin 3 ↪ Fin 5 := ⟨![1, 3, 4], by decide⟩
private def rows : Finset (Fin 5) := {0, 2, 4}
private def cols : Finset (Fin 5) := {1, 3, 4}
private abbrev PairLeg (O I : Type) (j : Fin 5) := MaskLeg rows O j × MaskLeg cols I j
private instance pairLegFintype {O I : Type} [Fintype O] [Fintype I] (j : Fin 5) :
    Fintype (PairLeg O I j) := Fintype.ofFinite _
private def pairTerm {O I : Type} (p : O × I) (j : Fin 5) : PairLeg O I j :=
  (fun _ ↦ p.1, fun _ ↦ p.2)
private def five {B : Fin 5 → Sort*} (v₀ : B 0) (v₁ : B 1) (v₂ : B 2) (v₃ : B 3) (v₄ : B 4) : ∀ i, B i :=
  Fin.cases v₀ (Fin.cases v₁ (Fin.cases v₂ (Fin.cases v₃ (Fin.cases v₄ (fun i ↦ i.elim0)))))

variable {K : Type*} {O I : Type} [Field K] [Fintype O] [Fintype I]

/-- The four-site phase padded by a trivial center is a restriction of the two
three-site common diagonals in their indicated local formats. -/
theorem phase_restricts_triangle_labels (M : Matrix O I K) :
    ((phaseRaw M).group Fin.castSucc).Restricts
      (((Raw.diagonal (Fin 3) K O).group rowTriangle).mul
        ((Raw.diagonal (Fin 3) K I).group colTriangle)) := by
  let T : Raw (Fin 5) K := ⟨PairLeg O I, inferInstance, Crossing.basisTensor pairTerm⟩
  have hprod : ofRaw T = ofRaw ((Raw.diagonal (Fin 3) K O).group rowTriangle) *
      ofRaw ((Raw.diagonal (Fin 3) K I).group colTriangle) := by
    rw [Raw.ofRaw_group_diagonal_eq_mask rowTriangle rows (by decide),
      Raw.ofRaw_group_diagonal_eq_mask colTriangle cols (by decide)]
    exact basisTensor_eq_maskDiagonal_mul rows cols pairTerm (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl)
  apply ofRaw_le_iff.mp
  rw [ofRaw_mul, ← hprod]
  apply ofRaw_le_iff.mpr
  apply (Crossing.restriction_basisTensor_iff (pairTerm (O := O) (I := I)) _).mpr
  let G := (phaseRaw M).group Fin.castSucc
  let mat : ∀ j, G.Leg j → PairLeg O I j → K := five
    (fun r y ↦ if r ⟨0,rfl⟩ = y.1 (by decide) then 1 else 0)
    (fun r y ↦ if r ⟨1,rfl⟩ = y.2 (by decide) then 1 else 0)
    (fun r y ↦ if r ⟨2,rfl⟩ = y.1 (by decide) then 1 else 0)
    (fun r y ↦ if r ⟨3,rfl⟩ = y.2 (by decide) then 1 else 0)
    (fun _ y ↦ M (y.1 (by decide)) (y.2 (by decide)))
  refine ⟨mat, fun x ↦ ?_⟩
  let u : O := x 0 ⟨0,rfl⟩
  let v : I := x 1 ⟨1,rfl⟩
  let u' : O := x 2 ⟨2,rfl⟩
  let v' : I := x 3 ⟨3,rfl⟩
  change (phaseRaw M).coeff (fun i ↦ x i.castSucc ⟨i,rfl⟩) = _
  apply (phaseRaw_coeff M (fun i ↦ x i.castSucc ⟨i,rfl⟩)).trans
  change phaseEntry M u v u' v' = _
  rw [Fintype.sum_prod_type]
  rw [← phaseEntry_common_labels]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change _ = (if u = o then 1 else 0) * ((if v = i then 1 else 0) *
    ((if u' = o then 1 else 0) * ((if v' = i then 1 else 0) * M o i)))
  ring

private theorem triangle_diagonal_ne_zero (A : Type) [Fintype A] [Nonempty A] :
    (Raw.diagonal (Fin 3) K A).coeff ≠ 0 := by
  intro h
  have hh := congrFun h (fun _ ↦ Classical.arbitrary A)
  change (Raw.diagonal (Fin 3) K A).coeff _ = 0 at hh
  rw [Raw.diagonal_coeff_at (0 : Fin 3)] at hh
  simp at hh

/-- Sharing the two labels over triangles meeting at the origin yields the
common-label upper bound, also when some of the terminal positions coincide. -/
theorem phaseCommonLabel_le (P : SpectralPlacementPrices K Plane)
    (hflat : ∀ (S : Finset Plane) (hS : S.Nonempty), P.diagonal S = meanWidth S hS)
    (M : Matrix O I K) (hcard : Fintype.card I = Fintype.card O) (x : Fin 4 → Plane) :
    fourierPhasePrice P M x ≤ Real.logb 2 (Fintype.card O) / 2 *
      (dist (x 0) (x 2) + ‖x 0‖ + ‖x 2‖ + dist (x 1) (x 3) + ‖x 1‖ + ‖x 3‖) := by
  by_cases hn : Fintype.card O = 0
  · have hM : M = 0 := funext fun o ↦ (Fintype.card_eq_zero_iff.mp hn).false o |>.elim
    have hzero : (phaseRaw M).coeff = 0 := not_not.mp fun h ↦ phaseRaw_coeff_ne_zero.mp h hM
    simp [fourierPhasePrice, hn, P.zero_tensor _ hzero]
  let : Nonempty O := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
  let : Nonempty I := Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.pos_of_ne_zero hn)
  let sites : Fin 5 → Plane := Fin.lastCases 0 x
  have hsite : sites ∘ Fin.castSucc = x := by funext i; simp [sites]
  have hrow : sites ∘ rowTriangle = ![x 0,x 2,0] := by funext i; fin_cases i <;> rfl
  have hcol : sites ∘ colTriangle = ![x 1,x 3,0] := by funext i; fin_cases i <;> rfl
  have hr := ((Raw.diagonal (Fin 3) K O).group_ne_zero_iff rowTriangle).2 (triangle_diagonal_ne_zero O)
  have hc := ((Raw.diagonal (Fin 3) K I).group_ne_zero_iff colTriangle).2 (triangle_diagonal_ne_zero I)
  have h := placed_price_mono P sites (phase_restricts_triangle_labels M)
  rw [placed_price_mul P sites _ _ hr hc, ← P.group, ← P.group, ← P.group,
    hsite, hrow, hcol, triangle_label_price P hflat, triangle_label_price P hflat, hcard] at h
  simp only [dist_zero_right] at h
  exact h.trans_eq (by ring)

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/SwapWeights.lean
section

/-! # Price of the unweighted swap

The swap of two independent registers is the product of identity wires from
the first input to the second output and from the second input to the first
output. Its price therefore counts these two distances with the logarithm of
the register dimension as their common weight.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {G : Type} [Fintype G]

private def leftWireLeg {I : Type} {A B : Finset I} {i : I} (ha : i ∈ A) (hb : i ∉ B) :
    G ≃ MaskLeg A G i × MaskLeg B G i where
  toFun g := (fun _ ↦ g, fun h ↦ (hb h).elim)
  invFun z := z.1 ha
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun h ↦ (hb h).elim)

private def rightWireLeg {I : Type} {A B : Finset I} {i : I} (ha : i ∉ A) (hb : i ∈ B) :
    G ≃ MaskLeg A G i × MaskLeg B G i where
  toFun g := (fun h ↦ (ha h).elim, fun _ ↦ g)
  invFun z := z.2 hb
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun h ↦ (ha h).elim) rfl

/-- On the four legs `(input row, input column, output row, output column)`
the plain swap is equivalent to the product of the two crossing identity wires. -/
theorem swapRaw_one_equivalent :
    (swapRaw (fun _ : G × G ↦ (1 : K))).Equivalent
      ((Raw.maskDiagonal K ({0,3} : Finset (Fin 4)) G).mul
        (Raw.maskDiagonal K ({1,2} : Finset (Fin 4)) G)) := by
  let A : Finset (Fin 4) := {0,3}
  let B : Finset (Fin 4) := {1,2}
  let four {F : Fin 4 → Type} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
    Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i ↦ i.elim0))))
  let e := four (F := fun i ↦ phaseLeg G G i ≃ MaskLeg A G i × MaskLeg B G i)
    (leftWireLeg (A := A) (B := B) (i := 0) (by decide) (by decide))
    (rightWireLeg (A := A) (B := B) (i := 1) (by decide) (by decide))
    (rightWireLeg (A := A) (B := B) (i := 2) (by decide) (by decide))
    (leftWireLeg (A := A) (B := B) (i := 3) (by decide) (by decide))
  apply Raw.reindex_equivalent e
  intro z
  change weightedSwapEntry (fun _ : G × G ↦ (1 : K)) (z 0) (z 1) (z 2) (z 3) =
    (Raw.maskDiagonal K A G).coeff (fun i ↦ (e i (z i)).1) *
    (Raw.maskDiagonal K B G).coeff (fun i ↦ (e i (z i)).2)
  rw [Raw.maskDiagonal_coeff_at (K := K) A (i₀ := 0) (by decide),
      Raw.maskDiagonal_coeff_at (K := K) B (i₀ := 1) (by decide)]
  have hA : (∀ i (h : i ∈ A), (e i (z i)).1 h = (e 0 (z 0)).1 (by decide)) ↔ z 0 = z 3 := by
    constructor
    · exact fun h ↦ (h 3 (by decide)).symm
    · intro h i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rfl
      · obtain rfl := Finset.mem_singleton.mp hi
        exact h.symm
  have hB : (∀ i (h : i ∈ B), (e i (z i)).2 h = (e 1 (z 1)).2 (by decide)) ↔ z 1 = z 2 := by
    constructor
    · exact fun h ↦ (h 2 (by decide)).symm
    · intro h i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rfl
      · obtain rfl := Finset.mem_singleton.mp hi
        exact h.symm
  simp [weightedSwapEntry, hA, hB, ite_and]
  change (if (z 0 : G) = z 3 then if (z 1 : G) = z 2 then (1 : K) else 0 else 0) =
    (if (z 1 : G) = z 2 then if (z 0 : G) = z 3 then (1 : K) else 0 else 0)
  split_ifs <;> rfl

variable {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- The arbitrary-dimensional identity wire costs its length times the base-two
logarithm of the label dimension, including coincident endpoints. -/
theorem placed_wire_price [Nonempty G] (x : Fin 2 → X) :
    P.price (Raw.diagonal (Fin 2) K G) x = dist (x 0) (x 1) * Real.logb 2 (Fintype.card G) := by
  rw [← P.wire x]
  rcases placed_price_normalized_or_collapsed P x with hc | ⟨φ,c,_,he⟩
  · simp only [hc, zero_mul]
  · simp only [he, rawLogPrice, ofRaw_diagonal_eq_natCast]
    have hcast (n : ℕ) : φ.val (n : TensorClass.{0} (Fin 2) K) = n := map_natCast (normalizedSpectrum.toRingHom φ) n
    rw [hcast, hcast]
    push_cast
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- Two-site support in an ambient list, including repeated placement points. -/
theorem placed_pair_mask_price {I : Type} [DecidableEq I] [Fintype I] [Nonempty I] [Nonempty G]
    (x : I → X) {a b : I} (hab : a ≠ b) :
    P.price (Raw.maskDiagonal K {a,b} G) x = dist (x a) (x b) * Real.logb 2 (Fintype.card G) := by
  let σ : Fin 2 ↪ I := ⟨![a,b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]⟩
  have hs (i) : i ∈ ({a,b} : Finset I) ↔ ∃ j, σ j = i := by
    rw [Fin.exists_fin_two]
    change i ∈ ({a,b} : Finset I) ↔ a = i ∨ b = i
    simp only [Finset.mem_insert, Finset.mem_singleton, eq_comm]
  rw [← placed_price_class_eq P x (Raw.ofRaw_group_diagonal_eq_mask σ {a,b} hs G), ← P.group,
    placed_wire_price]
  rfl

/-- Exact price of the plain swap on any placement of four sites. -/
theorem swapRaw_one_price [Nonempty G] (x : Fin 4 → X) :
    P.price (swapRaw (fun _ : G × G ↦ (1 : K))) x =
      (dist (x 0) (x 3) + dist (x 1) (x 2)) * Real.logb 2 (Fintype.card G) := by
  rw [placed_price_class_eq P x (ofRaw_eq_iff.mpr swapRaw_one_equivalent),
    placed_price_mul P x _ _ (Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty ..) G)
      (Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty ..) G), add_mul]
  exact congrArg₂ (· + ·) (placed_pair_mask_price (G := G) P x (by decide : (0 : Fin 4) ≠ 3))
    (placed_pair_mask_price (G := G) P x (by decide : (1 : Fin 4) ≠ 2))

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/SwapReweight.lean
section

/-! # Reweighting two copied swap labels at a common site -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {I G : Type} {K : Type*} [Field K] [Fintype I] [Fintype G]

/-- A tensor with one extra label at an extra site. -/
def withCentralLabel (A : I → Type) [∀ i, Fintype (A i)] (C : Type) [Fintype C]
    (coeff : C → (∀ i, A i) → K) : Raw (Option I) K where
  Leg := fun i ↦ i.elim C A
  finiteLeg := fun i ↦ by
    cases i with
    | none => exact inferInstanceAs (Fintype C)
    | some i => exact inferInstanceAs (Fintype (A i))
  coeff b := coeff (b none) (fun i ↦ b (some i))

/-- Erasing the central leg with a functional is an actual tensor restriction,
including when the other four sites are subsequently identified. -/
theorem centralLabel_contracts (T : Raw.{0} I K) (C : Type) [Fintype C]
    (a : C → K) (b : C → (∀ i, T.Leg i) → K)
    (h : ∀ z, T.coeff z = ∑ j, b j z * a j) :
    (T.group some).Restricts (withCentralLabel T.Leg C b) := by
  classical
  let _ : DecidableEq (Option I) := Classical.decEq _
  let W := withCentralLabel T.Leg C b
  let A (i : Option I) : (T.group some).Leg i → W.Leg i → K :=
    match i with
    | none => fun _ z ↦ a z
    | some i => fun t z ↦ if z = t ⟨i,rfl⟩ then 1 else 0
  refine ⟨A, fun x ↦ ?_⟩
  let z : ∀ i, T.Leg i := fun i ↦ x (some i) ⟨i,rfl⟩
  let e := Equiv.piOptionEquivProd (β := W.Leg)
  change T.coeff z = _
  rw [h]
  trans ∑ y : C × (∀ i, T.Leg i), W.coeff (e.symm y) * ∏ i, A i (x i) (e.symm y i)
  swap
  · exact Fintype.sum_equiv e.symm
      (fun y ↦ W.coeff (e.symm y) * ∏ i, A i (x i) (e.symm y i))
      (fun y ↦ W.coeff y * ∏ i, A i (x i) (y i)) (fun _ ↦ rfl)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  change b j z * a j = ∑ y : ∀ i, T.Leg i, b j y * ∏ i, A i (x i) (e.symm (j,y) i)
  simp only [Fintype.prod_option]
  change b j z * a j = ∑ y : ∀ i, T.Leg i, b j y *
    ((a j) * ∏ i, (if y i = z i then (1:K) else 0))
  simp [Fintype.prod_boole, ← funext_iff, mul_ite]

/-- Both output labels have been copied to the central site. -/
def copiedSwapRaw (w : G × G → K) : Raw (Option (Fin 4)) K :=
  withCentralLabel (phaseLeg G G) (G × G) fun j z ↦
    if j = (z 2, z 3) then (swapRaw w).coeff z else 0

/-- A nonzero local multiplier on the copied labels can erase the weights. -/
theorem unweightedSwap_restricts_copied (w : G × G → Kˣ) :
    ((swapRaw (fun _ : G × G ↦ (1:K))).group some).Restricts
      (copiedSwapRaw (fun j ↦ (w j : K))) := by
  apply centralLabel_contracts _ (G × G) (fun j ↦ ((w j : K)⁻¹))
  intro x
  let x₀ : G := x 0
  let x₁ : G := x 1
  let x₂ : G := x 2
  let x₃ : G := x 3
  have h (z₀ z₁ z₂ z₃ : G) :
      weightedSwapEntry (fun _ : G × G ↦ (1 : K)) z₀ z₁ z₂ z₃ =
      ∑ j : G × G, @ite K (j = (z₂,z₃)) (Classical.propDecidable _)
        (weightedSwapEntry (fun k ↦ (w k : K)) z₀ z₁ z₂ z₃) 0 * (w j : K)⁻¹ := by
    by_cases hz : z₀ = z₃ ∧ z₁ = z₂ <;> simp [weightedSwapEntry, hz, ite_mul]
  exact h x₀ x₁ x₂ x₃

/-- At the intersection of two diameter wires, deleting nonzero weights costs
at most the price of making copies of their labels at the intersection. -/
theorem unweightedSwap_price_le_copied (P : SpectralPlacementPrices K Plane)
    (w : G × G → Kˣ) (x : Fin 4 → Plane) (O : Plane) :
    P.price (swapRaw (fun _ : G × G ↦ (1:K))) x ≤
      P.price (copiedSwapRaw fun j ↦ (w j : K)) (fun j ↦ j.elim O x) := by
  let y (j : Option (Fin 4)) := j.elim O x
  calc
    _ = P.price ((swapRaw (fun _ : G × G ↦ (1:K))).group some) y := P.group _ some y
    _ ≤ _ := placed_price_mono P y (unweightedSwap_restricts_copied w)

/-- At a placement on two diameters, free copying of the matching labels to
the common center gives the lower bound by the price of the two wires. -/
theorem weightedSwap_diameter_lower [Nonempty G] (P : SpectralPlacementPrices K Plane)
    (w : G × G → Kˣ) {p r : Plane} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (hcopy : P.price (copiedSwapRaw fun j ↦ (w j : K))
        (fun j ↦ j.elim 0 (![p,r,-r,-p] : Fin 4 → Plane)) ≤
      P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p]) :
    4 * Real.logb 2 (Fintype.card G) ≤ P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p] := by
  have h := (unweightedSwap_price_le_copied P w ![p,r,-r,-p] 0).trans hcopy
  rw [swapRaw_one_price] at h
  change (dist p (-p) + dist r (-r)) * _ ≤ _ at h
  have he (v : Plane) (hv : ‖v‖ = 1) : dist v (-v) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]
    norm_num
  simpa only [he _ hp, he _ hr, show (2:ℝ)+2=4 by norm_num] using h

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/CopySwapCoordinates.lean
section

/-! # Coordinates of the two successive label copies on a weighted swap -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} [Fintype G] {K : Type*} [Field K]

/-- Encode the fourth coordinate of the original swap. -/
def thirdSwapLabel (w : G × G → K) (b : ((swapRaw w).group some).Leg (some 3)) :
    Fin (Fintype.card G) := Fintype.equivFin G (b ⟨3,rfl⟩)

/-- Copy the fourth coordinate to the center. -/
def firstSwapCopy (w : G × G → K) : Raw (Option (Fin 4)) K :=
  ((swapRaw w).group some).appendLabel none (Fin (Fintype.card G))
    (fun x ↦ thirdSwapLabel w (x (some 3)))

/-- Encode the third coordinate of the original swap after the first copy. -/
def secondSwapLabel (w : G × G → K) (b : (firstSwapCopy w).Leg (some 2)) :
    Fin (Fintype.card G) := Fintype.equivFin G (b.1 ⟨2,rfl⟩)

/-- Copy the third coordinate to the same center. -/
def secondSwapCopy (w : G × G → K) : Raw (Option (Fin 4)) K :=
  (firstSwapCopy w).appendLabel none (Fin (Fintype.card G))
    (fun x ↦ secondSwapLabel w (x (some 2)))

private def swapCopyLegEquiv (w : G × G → K) (i : Option (Fin 4)) :
    (secondSwapCopy w).Leg i ≃ (copiedSwapRaw w).Leg i := by
  cases i with
  | none =>
    exact {
      toFun := fun b ↦ ((Fintype.equivFin G).symm (b.2 ⟨(),rfl⟩),
        (Fintype.equivFin G).symm (b.1.2 ⟨(),rfl⟩))
      invFun := fun p ↦ ((fun t ↦ (nomatch t.property), fun _ ↦ Fintype.equivFin G p.2),
        fun _ ↦ Fintype.equivFin G p.1)
      left_inv := by
        rintro ⟨⟨a,b⟩,c⟩
        apply Prod.ext
        · apply Prod.ext
          · funext t
            exact nomatch t.property
          · funext ⟨⟨⟩,_⟩
            exact (Fintype.equivFin G).apply_symm_apply _
        · funext ⟨⟨⟩,_⟩
          exact (Fintype.equivFin G).apply_symm_apply _
      right_inv := by
        rintro ⟨p,q⟩
        exact Prod.ext ((Fintype.equivFin G).symm_apply_apply p)
          ((Fintype.equivFin G).symm_apply_apply q) }
  | some i =>
    exact {
      toFun := fun b ↦ b.1.1 ⟨i,rfl⟩
      invFun := fun a ↦ ((fun t ↦ (Option.some.inj t.property).symm ▸ a,
        fun t ↦ (nomatch t.property)), fun t ↦ (nomatch t.property))
      left_inv := by
        rintro ⟨⟨a,b⟩,c⟩
        apply Prod.ext
        · apply Prod.ext
          · funext ⟨k,hk⟩
            cases Option.some.inj hk
            rfl
          · funext t
            exact nomatch t.property
        · funext t
          exact nomatch t.property
      right_inv := fun _ ↦ rfl }

/-- Reindexing the two appended central coordinates recovers the copied swap. -/
theorem secondSwapCopy_equivalent (w : G × G → K) :
    (secondSwapCopy w).Equivalent (copiedSwapRaw w) := by
  apply Raw.reindex_equivalent (swapCopyLegEquiv w)
  intro x
  let z (i : Fin 4) := (x (some i)).1.1 ⟨i,rfl⟩
  let e := Fintype.equivFin G
  let a := (x none).2 ⟨(),rfl⟩
  let b := (x none).1.2 ⟨(),rfl⟩
  have agree (u v : G) (c : K) :
      (@ite K (a = e u) (Classical.propDecidable _)
        (@ite K (b = e v) (Classical.propDecidable _) c 0) 0) =
      @ite K ((e.symm a, e.symm b) = (u,v)) (Classical.propDecidable _) c 0 := by
    simp only [Prod.mk.injEq, Equiv.symm_apply_eq]
    by_cases ha : a = e u <;> simp [ha]
  exact agree (z 2) (z 3) ((swapRaw w).coeff z)

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/MatrixWire.lean
section

/-! # A two-site matrix tensor is equivalent to the wire of its rank -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K O I : Type*} [Field K] [Fintype O] [Fintype I]

/-- The rank factorization and its reverse, given by a projection to the image
and a section from it. Both use the same wire dimension. -/
theorem matrix_wire_factors (M : Matrix O I K) :
    ∃ (P : Matrix O (Fin M.rank) K) (Q : Matrix (Fin M.rank) I K)
      (P' : Matrix (Fin M.rank) O K) (Q' : Matrix I (Fin M.rank) K),
      M = P * Q ∧ (1 : Matrix (Fin M.rank) (Fin M.rank) K) = P' * M * Q' := by
  classical
  let f := M.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin M.rank → K) :=
    (Module.finBasis K (LinearMap.range f)).equivFun
  let p := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let q := e.toLinearMap.comp f.rangeRestrict
  have hcomp : p.comp q = f := by ext v i; simp [p, q]
  obtain ⟨p', hp'⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (Subtype.val_injective.comp e.symm.injective))
  obtain ⟨q', hq'⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)))
  have hM : LinearMap.toMatrix' f = M := by
    change LinearMap.toMatrix' M.mulVecLin = M
    rw [← Matrix.toLin'_apply']
    exact LinearMap.toMatrix'.apply_symm_apply M
  refine ⟨LinearMap.toMatrix' p, LinearMap.toMatrix' q, LinearMap.toMatrix' p',
    LinearMap.toMatrix' q', ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hcomp, hM]
  · have h : (p'.comp f).comp q' = LinearMap.id := by
      rw [← hcomp]
      change ((p'.comp p).comp q).comp q' = LinearMap.id
      rw [hp', LinearMap.id_comp, hq']
    simpa only [LinearMap.toMatrix'_comp, hM, LinearMap.toMatrix'_id] using
      congrArg (fun g ↦ LinearMap.toMatrix' g) h.symm


/-- The coefficient matrix of a two-site tensor in its given local bases. -/
def twoSiteMatrix (T : Raw (Fin 2) K) : Matrix (T.Leg 0) (T.Leg 1) K :=
  fun o i ↦ T.coeff ((piFinTwoEquiv T.Leg).symm (o, i))

/-- A matrix factorization by left and right multipliers gives a tensor
restriction with those two local maps. -/
theorem twoSite_restricts_of_factor {X Y : Raw (Fin 2) K}
    (P : Matrix (X.Leg 0) (Y.Leg 0) K) (Q : Matrix (Y.Leg 1) (X.Leg 1) K)
    (h : twoSiteMatrix X = P * twoSiteMatrix Y * Q) : X.Restricts Y := by
  let L : ∀ i, X.Leg i → Y.Leg i → K :=
    Fin.cons P (Fin.cons (fun i j ↦ Q j i) (fun i ↦ i.elim0))
  refine ⟨L, fun x ↦ ?_⟩
  have hx : X.coeff x = twoSiteMatrix X (x 0) (x 1) :=
    congrArg X.coeff ((piFinTwoEquiv X.Leg).symm_apply_apply x).symm
  have hsum := Equiv.sum_comp (piFinTwoEquiv Y.Leg).symm
    (fun a ↦ Y.coeff a * ∏ i, L i (x i) (a i))
  rw [hx, h]
  trans ∑ p : Y.Leg 0 × Y.Leg 1, Y.coeff ((piFinTwoEquiv Y.Leg).symm p) *
    ∏ i, L i (x i) ((piFinTwoEquiv Y.Leg).symm p i)
  rotate_left
  · convert! hsum
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul, Fin.prod_univ_two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change P _ i * twoSiteMatrix Y i j * Q j _ = twoSiteMatrix Y i j * (P _ i * Q j _)
  ring

/-- A two-site diagonal has the identity matrix as its coefficient matrix. -/
theorem twoSiteMatrix_diagonal (D : Type*) [Fintype D] [DecidableEq D] :
    twoSiteMatrix (Raw.diagonal (Fin 2) K D) = (1 : Matrix D D K) := by
  classical
  funext (i : D) (j : D)
  change (∑ d : D, @ite K ((piFinTwoEquiv (fun _ : Fin 2 ↦ D)).symm (i,j) = (fun _ ↦ d))
    (Classical.propDecidable _) 1 0) = (1 : Matrix D D K) i j
  have he (d : D) : (piFinTwoEquiv (fun _ : Fin 2 ↦ D)).symm (i,j) = (fun _ ↦ d) ↔
      i = d ∧ j = d := by rw [Equiv.symm_apply_eq, Prod.ext_iff]; rfl
  simp only [he, ite_and]
  simp [Matrix.one_apply, eq_comm]

/-- The tensor of two local spaces is mutually restricted with the wire of
its matrix rank. -/
theorem twoSite_equivalent_wire (T : Raw.{0} (Fin 2) K) :
    T.Equivalent (Raw.diagonal (Fin 2) K (Fin (twoSiteMatrix T).rank)) := by
  obtain ⟨P, Q, P', Q', hT, hI⟩ := matrix_wire_factors (twoSiteMatrix T)
  constructor
  · apply twoSite_restricts_of_factor P Q
    rw [twoSiteMatrix_diagonal]
    change twoSiteMatrix T = P * (1 : Matrix (Fin (twoSiteMatrix T).rank) (Fin (twoSiteMatrix T).rank) K) * Q
    simpa only [Matrix.mul_one] using hT
  · apply twoSite_restricts_of_factor P' Q'
    rw [twoSiteMatrix_diagonal]
    exact hI

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/WeightedCoefficients.lean
section

/-! # Weighted coefficients of powered matrices

A slot is indexed by one matrix entry (an output–input pair). All slots use the same
indeterminate in their power series. A matrix value multiplies under juxtaposing two
arrays on disjoint, arbitrarily interleaved sets of slots.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open scoped BigOperators
open PowerSeries

variable {K ι : Type*} [Field K]

/-- Restrict a tuple to a subset of its slots in increasing order. -/
def selectSlots {k : ℕ} (s : Finset (Fin k)) (x : Fin k → ι) (j : Fin s.card) : ι :=
  x (s.orderEmbOfFin rfl j)

/-- The tensor power of an array of single-slot values. -/
def slotPower {R : Type*} [CommMonoid R] (a : ι → R) (k : ℕ) (x : Fin k → ι) : R :=
  ∏ t, a (x t)

/-- The value on powered formats. The interleaving law packages multiplicativity and
simultaneous permutation invariance. The scalar law includes the zero scalar. -/
structure TensorValue (K ι : Type*) [Field K] where
  price (k : ℕ) : ((Fin k → ι) → K) → ℝ
  nonneg {k} (a) : 0 ≤ price k a
  zero (k) : price k 0 = 0
  add {k} (a b) : price k (a + b) ≤ price k a + price k b
  scale {k} (c : K) (a) : price k (c • a) ≤ price k a
  interleave {k} (s : Finset (Fin k)) (a : (Fin s.card → ι) → K)
    (b : (Fin sᶜ.card → ι) → K) :
    price k (fun x => a (selectSlots s x) * b (selectSlots sᶜ x)) =
      price s.card a * price sᶜ.card b
  power (a : ι → K) (k : ℕ) : price k (slotPower a k) = price 1 (slotPower a 1) ^ k

/-- The Taylor coefficient of the entry-wise tensor power, indexed by total degree. -/
def powerCoeff (a : ι → PowerSeries K) (k i : ℕ) (x : Fin k → ι) : K :=
  coeff i (slotPower a k x)

/-- A uniform weighted coefficient estimate allowing polynomial overhead in the slot count
and coefficient index. Only indices through `dk` will be used for a degree-`d` polynomial. -/
def WeightedBound (ν : TensorValue K ι) (w L : ℝ) (a : ι → PowerSeries K) : Prop :=
  ∃ q : ℕ, ∀ k i : ℕ, w ^ i * ν.price k (powerCoeff a k i) ≤
    ((k : ℝ) + i + 1) ^ q * L ^ k

theorem TensorValue.price_sum (ν : TensorValue K ι) {k : ℕ} {α : Type*} (s : Finset α)
    (f : α → (Fin k → ι) → K) : ν.price k (∑ t ∈ s, f t) ≤ ∑ t ∈ s, ν.price k (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ν.zero]
  | insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    exact (ν.add _ _).trans (add_le_add_right ih _)

private theorem slotPower_select {R : Type*} [CommMonoid R] (a : ι → R) {k : ℕ}
    (s : Finset (Fin k)) (x : Fin k → ι) :
    slotPower a s.card (selectSlots s x) = ∏ t ∈ s, a (x t) := by
  rw [← Finset.prod_attach]
  exact (s.orderIsoOfFin rfl).toEquiv.prod_comp (fun t : s => a (x t.val))

private theorem coeff_interleaved (a b : ι → PowerSeries K) {k : ℕ} (i : ℕ)
    (s : Finset (Fin k)) (x : Fin k → ι) :
    coeff i ((∏ t ∈ s, a (x t)) * ∏ t ∈ sᶜ, b (x t)) =
      ∑ t ∈ Finset.antidiagonal i,
        powerCoeff a s.card t.1 (selectSlots s x) *
          powerCoeff b sᶜ.card t.2 (selectSlots sᶜ x) := by
  simp only [coeff_mul, powerCoeff, slotPower_select]

private theorem powerCoeff_add (a b : ι → PowerSeries K) (k i : ℕ) :
    powerCoeff (a + b) k i =
      ∑ s : Finset (Fin k), ∑ t ∈ Finset.antidiagonal i, fun x =>
        powerCoeff a s.card t.1 (selectSlots s x) * powerCoeff b sᶜ.card t.2 (selectSlots sᶜ x) := by
  funext x
  simp only [Finset.sum_apply, powerCoeff, slotPower, Pi.add_apply, Fintype.prod_add, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact coeff_interleaved a b i s x

/-- In a mixed tensor the Cauchy convolution introduces at most one factor `i+1`.
Summing over all partitions of the slots gives the binomial theorem for the bases `L,U`. -/
theorem WeightedBound.add {ν : TensorValue K ι} {w L U : ℝ} {a b : ι → PowerSeries K}
    (ha : WeightedBound ν w L a) (hb : WeightedBound ν w U b)
    (hw : 0 ≤ w) (hL : 0 ≤ L) (hU : 0 ≤ U) : WeightedBound ν w (L + U) (a + b) := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  refine ⟨p + q + 1, fun k i => ?_⟩
  let H := (k : ℝ) + i + 1
  have hH : 0 ≤ H := by positivity
  let mixed (s : Finset (Fin k)) (t : ℕ × ℕ) (x : Fin k → ι) :=
    powerCoeff a s.card t.1 (selectSlots s x) * powerCoeff b sᶜ.card t.2 (selectSlots sᶜ x)
  have hm (s : Finset (Fin k)) (u : ℕ × ℕ) (hu : u ∈ Finset.antidiagonal i) :
      w ^ i * ν.price k (mixed s u) ≤ H ^ (p + q) * (L ^ s.card * U ^ sᶜ.card) := by
    obtain he : u.1 + u.2 = i := Finset.mem_antidiagonal.mp hu
    have hca : s.card ≤ k := (Finset.card_le_univ s).trans_eq (Fintype.card_fin k)
    have hcb : sᶜ.card ≤ k := (Finset.card_le_univ sᶜ).trans_eq (Fintype.card_fin k)
    have ha : (s.card : ℝ) + u.1 + 1 ≤ H := by dsimp [H]; exact_mod_cast (by omega : s.card + u.1 + 1 ≤ k + i + 1)
    have hb : (sᶜ.card : ℝ) + u.2 + 1 ≤ H := by dsimp [H]; exact_mod_cast (by omega : sᶜ.card + u.2 + 1 ≤ k + i + 1)
    have h₁ := (hp s.card u.1).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ha p) (pow_nonneg hL _))
    have h₂ := (hq sᶜ.card u.2).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hb q) (pow_nonneg hU _))
    dsimp only [mixed]
    rw [ν.interleave, ← he, pow_add, pow_add]
    calc
      _ = (w ^ u.1 * ν.price s.card (powerCoeff a s.card u.1)) *
          (w ^ u.2 * ν.price sᶜ.card (powerCoeff b sᶜ.card u.2)) := by ring
      _ ≤ _ := (mul_le_mul h₁ h₂ (mul_nonneg (pow_nonneg hw _) (ν.nonneg _))
        (mul_nonneg (pow_nonneg hH _) (pow_nonneg hL _))).trans_eq (by ring)
  rw [powerCoeff_add]
  change w ^ i * ν.price k (∑ s, ∑ t ∈ Finset.antidiagonal i, mixed s t) ≤ _
  calc
    _ ≤ w ^ i * ∑ s : Finset (Fin k), ∑ t ∈ Finset.antidiagonal i, ν.price k (mixed s t) :=
      mul_le_mul_of_nonneg_left ((ν.price_sum _ _).trans (Finset.sum_le_sum
        fun s _ => ν.price_sum _ _)) (pow_nonneg hw _)
    _ = ∑ s : Finset (Fin k), ∑ t ∈ Finset.antidiagonal i, w ^ i * ν.price k (mixed s t) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ s : Finset (Fin k), ∑ _t ∈ Finset.antidiagonal i, H ^ (p + q) *
        (L ^ s.card * U ^ sᶜ.card) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t ht => hm s t ht
    _ = ((i : ℝ) + 1) * H ^ (p + q) * (L + U) ^ k := by
      simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_succ,
        Finset.card_compl, Fintype.card_fin]
      rw [← show ∑ s : Finset (Fin k), L ^ s.card * U ^ (k - s.card) = (L + U) ^ k by
        simpa only [Fintype.card_fin] using Fintype.sum_pow_mul_eq_add_pow (Fin k) L U]
      simp [Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      change _ ≤ H ^ (p + q + 1) * (L + U) ^ k
      rw [pow_succ, mul_comm (H ^ (p + q)) H]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show (i : ℝ) + 1 ≤ H by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) k]) (pow_nonneg hH _))
        (pow_nonneg (add_nonneg hL hU) _)

private theorem powerCoeff_scalarSeries (B : PowerSeries K) (a : ι → PowerSeries K) (k i : ℕ) :
    powerCoeff (fun z => B * a z) k i =
      ∑ t ∈ Finset.antidiagonal i, coeff t.1 (B ^ k) • powerCoeff a k t.2 := by
  funext x
  simp [powerCoeff, slotPower, Finset.prod_mul_distrib, coeff_mul, smul_eq_mul]

/-- Multiplication by a common scalar series preserves the exponential base on degrees
linear in the slot count. The Cauchy convolution adds one power to the overhead. -/
theorem WeightedBound.scalarSeries {ν : TensorValue K ι} {w L : ℝ} {a : ι → PowerSeries K}
    (h : WeightedBound ν w L a) (hw : 0 ≤ w) (hw' : w ≤ 1) (hL : 0 ≤ L) (B : PowerSeries K) :
    WeightedBound ν w L (fun z => B * a z) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q+1, fun k i => ?_⟩
  let H := (k : ℝ) + i + 1
  have hH : 0 ≤ H := by positivity
  rw [powerCoeff_scalarSeries]
  calc
    _ ≤ w ^ i * ∑ t ∈ Finset.antidiagonal i,
        ν.price k (coeff t.1 (B ^ k) • powerCoeff a k t.2) :=
      mul_le_mul_of_nonneg_left (ν.price_sum _ _) (pow_nonneg hw _)
    _ ≤ ∑ _t ∈ Finset.antidiagonal i, H ^ q * L ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      obtain he : t.1 + t.2 = i := Finset.mem_antidiagonal.mp ht
      have hwt : w ^ i ≤ w ^ t.2 := pow_le_pow_of_le_one hw hw' (by omega)
      have hHt : (k : ℝ) + t.2 + 1 ≤ H := by dsimp [H]; exact_mod_cast (by omega : k+t.2+1 ≤ k+i+1)
      exact (mul_le_mul hwt (ν.scale _ _) (ν.nonneg _) (pow_nonneg hw _)).trans
        ((hq _ _).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hHt _) (pow_nonneg hL _)))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_succ]
      change _ ≤ H ^ (q+1) * L ^ k
      rw [pow_succ, mul_comm (H ^ q) H, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (show (i : ℝ) + 1 ≤ H by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (mul_nonneg (pow_nonneg hH _) (pow_nonneg hL _))

private theorem polynomial_eval_bound (p : Polynomial ℝ) :
    ∃ q : ℕ, ∀ k : ℕ, 1 ≤ k → p.eval (k : ℝ) ≤ ((k : ℝ) + 1) ^ q := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (|c|) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨r+n, fun k hk => ?_⟩
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hc : c ≤ ((k : ℝ) + 1)^r :=
      (le_abs_self _).trans (hr.le.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))
    rw [Polynomial.eval_monomial, pow_add]
    exact mul_le_mul hc (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by positivity) (by positivity)
  | add p r hp hr =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hr
    refine ⟨max a b + 1, fun k hk => ?_⟩
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ k + 1 := by linarith
    have hp' := (ha k hk).trans (pow_le_pow_right₀ hk1 (le_max_left a b))
    have hr' := (hb k hk).trans (pow_le_pow_right₀ hk1 (le_max_right a b))
    rw [Polynomial.eval_add, pow_succ]
    calc
      _ ≤ 2 * ((k : ℝ) + 1) ^ max a b := by linarith
      _ ≤ _ := by rw [mul_comm]; gcongr; linarith

/-- The manuscript's walk hypothesis, with a polynomial in the nonempty slot count, implies
the uniform weighted bound. The empty tensor product contributes at coefficient zero. -/
theorem weightedBound_of_walk_estimate {ν : TensorValue K ι} {w L : ℝ}
    (a : ι → PowerSeries K) (p : Polynomial ℝ) (hL : 0 ≤ L)
    (h : ∀ k i : ℕ, 1 ≤ k →
      w ^ i * ν.price k (powerCoeff a k i) ≤ p.eval (k : ℝ) * L ^ k) :
    WeightedBound ν w L a := by
  obtain ⟨q, hq⟩ := polynomial_eval_bound p
  refine ⟨q, fun k i => ?_⟩
  cases k with
  | zero =>
    by_cases hi : i = 0
    · subst i
      have he : powerCoeff a 0 0 = slotPower (fun _ : ι => (1 : K)) 0 := by
        funext x
        simp [powerCoeff, slotPower, coeff_one]
      rw [he, ν.power]
      norm_num
    · have he : powerCoeff a 0 i = 0 := by funext x; simp [powerCoeff, slotPower, coeff_one, hi]
      simp [he, ν.zero]
      positivity
  | succ k =>
    apply (h _ _ (by omega)).trans
    exact mul_le_mul_of_nonneg_right ((hq _ (by omega)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i]) _))
      (pow_nonneg hL _)

end

end FiniteFourier
end LinearAlgebra
end OAI

end
