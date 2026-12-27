-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.IncrementLimit
import OAI.LinearAlgebra.SpectralBooks.GridPlacementSum
import OAI.LinearAlgebra.SpectralBooks.BookPlacement
import OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionUltrapower
import OAI.LinearAlgebra.SpectralBooks.FiniteIntervalExtension
import OAI.LinearAlgebra.SpectralBooks.PriceBlowup
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import OAI.Geometry.HyperbolicGroups.TangentRay
import OAI.LinearAlgebra.SpectralBooks.SquaredDistance
import Mathlib.Analysis.Calculus.Gradient.Basic
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import OAI.LinearAlgebra.SpectralBooks.AngularWidth
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

-- OAI/LinearAlgebra/SpectralBooks/GridDiagonalFormat.lean
section

/-! # The diagonal classes on the two grids used in doubling -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

open SiteTensor SiteTensor.BookFactors PermutationStretch

variable (F : Type*) [Field F]

private theorem grouped_support_of_range {A J : Type} [Fintype A] [Fintype J]
    (σ : A → J) (hσ : Function.Injective σ) (S : Finset J) (hS : ∀ j, j ∈ S ↔ ∃ a, j = σ a) :
    ofRaw ((Raw.diagonal S F (Fin 2)).group Subtype.val) =
      ofRaw ((Raw.diagonal A F (Fin 2)).group σ) := by
  let f (a : A) : S := ⟨σ a, (hS _).2 ⟨a, rfl⟩⟩
  let e := Equiv.ofBijective f ⟨fun _ _ h ↦ hσ (congrArg Subtype.val h), by
    intro ⟨j, hj⟩
    obtain ⟨a, rfl⟩ := (hS j).1 hj
    exact ⟨a, rfl⟩⟩
  exact ofRaw_eq_iff.mpr (Raw.grouped_diagonal_reindex F (Fin 2) e Subtype.val)

variable (ι : Type) [Fintype ι] (n : ℕ)

/-- The joint grid labels are precisely the book sites. Auxiliary sites have scalar slots. -/
theorem ofRaw_gridLabels_union_diagonal :
    ofRaw ((Raw.diagonal ↥(gridLabels ι n false ∪ gridLabels ι n true) F (Fin 2)).group Subtype.val) =
      classOfProduct (jointDiagonal F (NoncentralGrid ι n) (NoncentralGrid ι n) (coordinateCubeCorners ι 1)) := by
  apply (grouped_support_of_range F Sum.inl Sum.inl_injective _ (fun _ ↦ mem_gridLabels_union_iff)).trans
  apply (ofRaw_eq_iff.mpr (Raw.group_inl_equivalent _ _)).trans
  exact ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.2,
    Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.1⟩

private def leftIndex {B C O : Type} : Unit ⊕ B → BookSite B C ⊕ O
  | .inl u => .inl (.inl u)
  | .inr b => .inl (.inr (.inl b))

private theorem leftIndex_injective {B C O : Type} : Function.Injective (@leftIndex B C O) := by
  rintro (u | b) (v | d) h <;> simp_all [leftIndex]

private theorem ofRaw_leftIndex_diagonal {B C O : Type} [Fintype B] [Fintype C] [Fintype O] :
    ofRaw ((Raw.diagonal (Unit ⊕ B) F (Fin 2)).group (@leftIndex B C O)) =
      classOfProduct ((privateDiagonal F B).left O C) := by
  let σ := @leftIndex B C O
  let T := (Raw.diagonal (Unit ⊕ B) F (Fin 2)).group σ
  let U := Raw.withTrivial O (bookRaw (placeB C (privateDiagonal F B).coeff))
  let e (i : BookSite B C ⊕ O) : T.Leg i ≃ U.Leg i := by
    rcases i with ((u | (b | c)) | o)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inl u) (fun _ h ↦ leftIndex_injective h)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inr b) (fun _ h ↦ leftIndex_injective h)
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftIndex])
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftIndex])
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let z (i : Unit ⊕ B) : Fin 2 := x (σ i) ⟨i, rfl⟩
  change (Raw.diagonal (Unit ⊕ B) F (Fin 2)).coeff z = diagonalCoeff (z (.inl ())) (fun b ↦ z (.inr b))
  rw [Raw.diagonal_coeff_at (.inl ()), diagonalCoeff]
  have hiff : (∀ i, z i = z (.inl ())) ↔ ∀ b, z (.inr b) = z (.inl ()) := by
    constructor
    · exact fun h b ↦ h (.inr b)
    · rintro h (⟨⟩ | b)
      · rfl
      · exact h b
  by_cases h : ∀ b, z (.inr b) = z (.inl ())
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun ht ↦ h (hiff.mp ht)), ite_eq_right h]

/-- The left grid labels are the common center and the sites of the first private diagonal. -/
theorem ofRaw_gridLabels_false_diagonal :
    ofRaw ((Raw.diagonal (gridLabels ι n false) F (Fin 2)).group Subtype.val) =
      classOfProduct ((privateDiagonal F (NoncentralGrid ι n)).left (coordinateCubeCorners ι 1)
        (NoncentralGrid ι n)) := by
  apply (grouped_support_of_range F leftIndex leftIndex_injective _ ?_).trans (ofRaw_leftIndex_diagonal F)
  intro j
  rw [mem_gridLabels_false_iff]
  constructor
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr b, rfl⟩
  · rintro ⟨(⟨⟩ | b), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPriceSelection.lean
section

/-! # Applying tensor doubling to the three finite grids

The mean width of the original cube is positive. Its two private sides and its
joint diagonal have the same convex hull in the shared placement. This gives
the equality and positivity hypotheses for the tensor doubling theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section
open SiteTensor SiteTensor.BookFactors

variable {F : Type*} [Field F] {ι : Type} [Fintype ι]

/-- The tensor prices selected on one mesh, before the CAT(0) extension. -/
structure SelectedGridPrice (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)) (n : ℕ) where
  price : NonzeroProduct.{0} (DoubledGridSite ι n) F →+ ℝ
  spectral : IsSpectralPrice unit_le_nonzeroClass price
  upper : ∀ T : Raw.{0} (DoubledGridSite ι n) F, classPrice price (ofRaw T) ≤ sumGridTensorPrices H T
  private_eq : ∀ k (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (∀ i ∉ gridLabels ι n k, Subsingleton (T.Leg i)) → classPrice price (ofRaw T) = sumGridTensorPrices H T
  joint_eq : let T := gridSupportDiagonal F (gridLabels ι n false ∪ gridLabels ι n true)
    classPrice price (ofRaw T) = sumGridTensorPrices H T

private theorem price_congr_class {I : Type} [Fintype I] [Nonempty I] {X : Type*} [MetricSpace X]
    (H : SpectralPlacementPrices F X) {T V : Raw.{0} I F} (he : ofRaw T = ofRaw V) (x : I → X) :
    H.price T x = H.price V x := by
  obtain ⟨g, _, hg⟩ := H.exists_spectralPrice_of_placement x
  rw [hg, hg, he]

private theorem sumGridTensorPrices_congr {n : ℕ} (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    {T V : Raw.{0} (DoubledGridSite ι n) F} (h : ofRaw T = ofRaw V) : sumGridTensorPrices H T = sumGridTensorPrices H V := by
  unfold sumGridTensorPrices
  rw [price_congr_class H h, price_congr_class H h, price_congr_class H h]

/-- Apply doubling to the actual three placements in the original Euclidean spectral space. -/
theorem exists_selected_gridPrice [Nonempty ι] (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (n : ℕ) : Nonempty (SelectedGridPrice H n) := by
  let B := NoncentralGrid ι n
  let O := ↥(coordinateCubeCorners ι 1)
  let S := gridLabels ι n false ∪ gridLabels ι n true
  have hS : S.Nonempty := (gridLabels_nonempty ι n false).mono Finset.subset_union_left
  have hj : ofRaw (gridSupportDiagonal F S) = ofRaw (jointRaw F B B O) :=
    ofRaw_gridLabels_union_diagonal F ι n
  have hl : ofRaw (gridSupportDiagonal F (gridLabels ι n false)) = ofRaw ((privateDiagonal F B).leftRaw O B) :=
    ofRaw_gridLabels_false_diagonal F ι n
  have hjoint : H.price (jointRaw F B B O) (gridPlacement none) = innerCubeWidth ι := by
    rw [← price_congr_class H hj, gridSupport_price _ _ hS]
    exact (hflat _ (hS.image _)).trans (meanWidth_gridLabels_union ι n none)
  have hleft : H.price ((privateDiagonal F B).leftRaw O B) (gridPlacement none) = innerCubeWidth ι := by
    rw [← price_congr_class H hl, gridSupport_price _ _ (gridLabels_nonempty ι n false)]
    exact (hflat _ ((gridLabels_nonempty ι n false).image _)).trans (by simpa using meanWidth_gridLabels ι n none false)
  obtain ⟨g, hg, hu, heB, heC, hjoint'⟩ := doubling_of_placements H
    (gridPlacement (ι := ι) (n := n) none) (gridPlacement (some false)) (gridPlacement (some true))
    rfl rfl (by simp) (by simp) (by simp) (by simp)
    (hjoint.trans hleft.symm) (hleft ▸ innerCubeWidth_pos) 1 zero_le_one
  simp only [one_mul] at hu heB heC hjoint'
  refine ⟨⟨g, hg, hu, ?_, ?_⟩⟩
  · intro k T hT hsupport
    cases k
    · obtain ⟨p, hp⟩ := exists_privateData_left_of_subsingleton T hT
        (fun c ↦ hsupport _ (by simp [mem_gridLabels_false_iff, gridCenter]))
        (fun o ↦ hsupport _ (by simp [mem_gridLabels_false_iff, gridCenter]))
      change ofRaw (p.leftRaw O B) = ofRaw T at hp
      exact (congrArg (classPrice g) hp.symm).trans ((heB p).trans (sumGridTensorPrices_congr H hp))
    · obtain ⟨p, hp⟩ := exists_privateData_right_of_subsingleton T hT
        (fun b ↦ hsupport _ (by simp [mem_gridLabels_true_iff, gridCenter]))
        (fun o ↦ hsupport _ (by simp [mem_gridLabels_true_iff, gridCenter]))
      change ofRaw (p.rightRaw O B) = ofRaw T at hp
      exact (congrArg (classPrice g) hp.symm).trans ((heC p).trans (sumGridTensorPrices_congr H hp))
  · exact (congrArg (classPrice g) hj).trans (hjoint'.trans (sumGridTensorPrices_congr H hj.symm))

/-- Any price-preserving realization of the selected finite spectral prices gives the finite
configuration required for the CAT(0) and price ultralimits. -/
def realizedGridDoublingOfSelected {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} (Q : ∀ n, SpectralPlacementPrices F (X n))
    (g : ∀ n, SelectedGridPrice H n) (p : ∀ n, DoubledGridSite ι n → X n)
    (hp : ∀ n (T : Raw.{0} (DoubledGridSite ι n) F), (Q n).price T (p n) = classPrice (g n).price (ofRaw T)) :
    RealizedGridDoubling H Q where
  place := p
  upper n T _ := (hp n T).le.trans ((g n).upper _)
  private_eq n k T ht hs := (hp n T).trans ((g n).private_eq k T ht hs)
  joint_eq n := (hp n _).trans (g n).joint_eq

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPriceRealization.lean
section

/-! # Realizing the selected grid prices as metric spaces

Every selected grid price is realized on a finite metric spectral space over
the same field. A CAT(0) extension preserving all its prices then gives the
spaces and the two grids in the book construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction
section
open SiteTensor

variable {F : Type*} [Field F]

/-- The finite wire-metric quotient realizes all raw evaluations of a spectral
price on a finite set of labels, including the zero price. -/
theorem IsSpectralPrice.exists_finite_metric_realization {I : Type} [Fintype I] [Nontrivial I]
    {g : NonzeroProduct.{0} I F →+ ℝ} (hg : IsSpectralPrice unit_le_nonzeroClass g) :
    ∃ (A : FinitePriceSpace F) (p : I → A.carrier), Function.Surjective p ∧
      ∀ T : Raw.{0} I F, A.prices.price T p = classPrice g (ofRaw T) := by
  have hrep : ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → _)) (c : ℝ),
      0 ≤ c ∧ ∀ T : Raw.{0} I F, rawLogPrice φ c T = classPrice g (ofRaw T) := by
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · exact ⟨(spectrum_nonempty I F).to_subtype.some, 0, le_rfl, fun _ ↦ by simp [rawLogPrice]⟩
    · exact ⟨φ, c, hc.le, fun _ ↦ (classPrice_scaled_log _ _ _).symm⟩
  obtain ⟨φ, c, hc, hφ⟩ := hrep
  obtain ⟨X, m, P, j, hj, _, he⟩ := exists_metric_price_realization φ c hc
  let A : FinitePriceSpace F := ⟨X, m, Finite.of_surjective j hj, P⟩
  refine ⟨A, j, hj, fun T ↦ ?_⟩
  have h := he T id
  rw [hφ, ofRaw_eq_iff.mpr (Raw.group_id_equivalent T)] at h
  exact h

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- From a Euclidean spectral space satisfying the flat law, produce the
selected prices on actual finite metric spaces at every mesh. -/
theorem exists_finite_realizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS) :
    ∃ (A : ℕ → FinitePriceSpace F), Nonempty (RealizedGridDoubling H (fun n ↦ (A n).prices)) := by
  let g (n : ℕ) := (exists_selected_gridPrice H hflat n).some
  have : Nonempty (coordinateCubeCorners ι 1) := (coordinateCubeCorners_nonempty ι 1).to_subtype
  choose A p _ hp using fun n ↦ (g n).spectral.exists_finite_metric_realization
  exact ⟨A, ⟨realizedGridDoublingOfSelected (fun n ↦ (A n).prices) g p hp⟩⟩

/-- A price-preserving CAT(0) enlargement of every finite spectral space gives
actual CAT(0) spaces containing the doubled grids at all mesh sizes. -/
theorem exists_catZero_realizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (extendPrice : ∀ (A : FinitePriceSpace F), Nonempty A.carrier →
      ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y),
        CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q)) :
    ∃ (X : ℕ → Type) (_ : ∀ n, MetricSpace (X n)) (Q : ∀ n, SpectralPlacementPrices F (X n)),
      (∀ n, CATZero (X n)) ∧ Nonempty (RealizedGridDoubling H Q) := by
  obtain ⟨A, ⟨G⟩⟩ := exists_finite_realizedGridDoubling H hflat
  choose X m Q hc embed using fun n ↦ extendPrice (A n) ⟨G.place n gridCenter⟩
  let e n := (embed n).some
  let p n := (e n).map ∘ G.place n
  refine ⟨X, m, Q, hc, ⟨⟨p, ?_, ?_, ?_⟩⟩⟩
  · exact fun n T ht ↦ ((e n).price T _).le.trans (G.upper n T ht)
  · exact fun n k T ht hs ↦ ((e n).price T _).trans (G.private_eq n k T ht hs)
  · exact fun n ↦ ((e n).price _ _).trans (G.joint_eq n)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book/BookBlowup.lean
section

/-!
# Pointed blow-ups with placement prices

A transport-controlled price on a finite list of sites descends to the pointed
metric ultralimit. Its value is the limit for every bounded representative
of a placement, so one can use the explicit page and geodesic representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter
open scoped Topology Classical

variable {X : Type*} [MetricSpace X]

/-- Blow-up at `o` along positive scales `s n`, with distances divided by `s n`. -/
abbrev Blowup (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Space (U := ω) (X := fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X)
    (o := fun _ ↦ ⟨o⟩)

/-- CAT(0) comparison holds in the pointed blow-up. -/
theorem blowup_catZero (hX : CATZero X) (ω : Ultrafilter ℕ) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (o : X) : CATZero (Blowup ω hs o) :=
  MetricLimit.catZero (fun _ ↦ MetricScale.catZero hX)

/-- Bounded representatives in the rescaled spaces. -/
abbrev BlowupSection (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Bounded ω (fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X) (fun _ ↦ ⟨o⟩)

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)

private noncomputable def representative (b : Blowup ω hs o) : BlowupSection ω hs o :=
  (SeparationQuotient.surjective_mk b).choose

private theorem representative_point (b : Blowup ω hs o) :
    MetricLimit.point (representative ω hs o b) = b :=
  (SeparationQuotient.surjective_mk b).choose_spec

private theorem section_dist_tendsto (p q : BlowupSection ω hs o) :
    Tendsto (fun n ↦ dist (p.val n).val (q.val n).val / s n) (ω : Filter ℕ)
      (𝓝 (dist (MetricLimit.point p) (MetricLimit.point q))) := by
  simpa only [div_eq_inv_mul, ← MetricScale.dist_eq] using MetricLimit.tendsto_point_dist p q

private abbrev Stage (n : ℕ) (X : Type*) := MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X

private noncomputable def stagePrice {I : Type*} (price : (I → X) → ℝ) (n : ℕ) (u : I → Stage hs n X) : ℝ :=
  price (fun i ↦ (u i).val) / s n

private theorem stagePrice_transport {I : Type*} [Fintype I] (price : (I → X) → ℝ) (w : I → ℝ)
    (ht : ∀ u v, dist (price u) (price v) ≤ ∑ i, dist (u i) (v i) * w i)
    (n : ℕ) (u v : I → Stage hs n X) :
    dist (stagePrice hs price n u) (stagePrice hs price n v) ≤ ∑ i, dist (u i) (v i) * w i := by
  simp only [stagePrice, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hs n)]
  rw [div_eq_inv_mul]
  simpa only [Real.dist_eq, MetricScale.dist_eq, mul_assoc, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (ht (fun i ↦ (u i).val) (fun i ↦ (v i).val)) (inv_nonneg.mpr (hs n).le)

/-- A finite placement price has a common value on the ultralimit for all
representatives of each site. The collapsed price and weighted transport
inequality are inherited from the original space. -/
theorem exists_blowup_placement_price {I : Type*} [Fintype I]
    (w : I → ℝ) (price : (I → X) → ℝ)
    (hz : ∀ p : X, price (fun _ ↦ p) = 0)
    (ht : ∀ u v, dist (price u) (price v) ≤ ∑ i, dist (u i) (v i) * w i) :
    ∃ D : (I → Blowup ω hs o) → ℝ,
      (∀ z : I → BlowupSection ω hs o,
        Tendsto (fun n ↦ price (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
          (𝓝 (D (fun i ↦ MetricLimit.point (z i))))) ∧
      (∀ b, D (fun _ ↦ b) = 0) ∧
      ∀ u v, dist (D u) (D v) ≤ ∑ i, dist (u i) (v i) * w i := by
  let H := stagePrice hs price
  have hzero (n : ℕ) (p : Stage hs n X) : H n (fun _ ↦ p) = 0 := by
    simp [H, stagePrice, hz]
  have hmove := stagePrice_transport hs price w ht
  exact ⟨_, tendsto_metricLimitPrice w H hzero hmove,
    metricLimitPrice_spec w H hzero hmove⟩

/-- A single diagonal price on all finite subsets of the blow-up. -/
noncomputable def blowupDiagonal (δ : Finset X → ℝ) (S : Finset (Blowup ω hs o)) : ℝ :=
  limUnder (ω : Filter ℕ) (fun n ↦ δ (S.image fun b ↦ ((representative ω hs o b).val n).val) / s n)

/-- Repeated limiting sites and different representatives give the same
diagonal price. Only the transport inequality at the given arity is needed. -/
theorem tendsto_blowupDiagonal {I : Type*} [Fintype I] [Nonempty I]
    (δ : Finset X → ℝ) (hz : ∀ x, δ {x} = 0)
    (ht : ∀ u v : I → X, dist (δ (Finset.univ.image u)) (δ (Finset.univ.image v))
      ≤ ∑ i, dist (u i) (v i)) (z : I → BlowupSection ω hs o) :
    Tendsto (fun n ↦ δ (Finset.univ.image fun i ↦ ((z i).val n).val) / s n)
      (ω : Filter ℕ)
      (𝓝 (blowupDiagonal ω hs o δ (Finset.univ.image fun i ↦ MetricLimit.point (z i)))) := by
  let b (i : I) := MetricLimit.point (z i)
  let r (i : I) := representative ω hs o (b i)
  obtain ⟨D, hD, _, _⟩ := exists_blowup_placement_price ω hs o (fun _ : I ↦ 1)
    (fun u ↦ δ (Finset.univ.image u))
    (by simpa only [Finset.image_const Finset.univ_nonempty] using hz) (by simpa using ht)
  have hc := hD r
  have he : (fun i ↦ MetricLimit.point (r i)) = b := funext (fun i ↦ representative_point _ _ _ _)
  rw [he] at hc
  have hval : blowupDiagonal ω hs o δ (Finset.univ.image b) = D b := by
    simpa only [blowupDiagonal, Finset.image_image, Function.comp_def, r] using hc.limUnder_eq
  rw [show (fun i ↦ MetricLimit.point (z i)) = b from rfl, hval]
  exact hD z

/-- The spectral prices on the complete list of sites of the pointed blow-up,
obtained from the field's original spectral prices at each rescaling. -/
noncomputable def blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (Blowup ω hs o) :=
  H.blowup ω s hs (fun n b ↦ ((representative ω hs o b).val n).val)
    (MetricLimit.point (⟨fun _ ↦ ⟨o⟩, 0, fun _ ↦ by simp⟩ : BlowupSection ω hs o))
    (fun p q ↦ by simpa only [representative_point] using
      section_dist_tendsto ω hs o (representative ω hs o p) (representative ω hs o q))

/-- Every choice of bounded representatives computes the constructed spectral
price of every placed tensor in the pointed blow-up. -/
theorem tendsto_blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K) (z : I → BlowupSection ω hs o) :
    Tendsto (fun n ↦ H.price T (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
      (𝓝 ((blowupSpectralPrices ω hs o H).price T (MetricLimit.point ∘ z))) := by
  refine tendsto_metricLimitPrice (fun i ↦ Real.logb 2 (Fintype.card (T.Leg i)))
    (stagePrice hs (H.price T)) ?_ ?_ z
  · intro n p
    simp [stagePrice, H.collapsed]
  · exact stagePrice_transport hs (H.price T) _ (H.transport T)

/-- Synchronized geodesic convexity of a tensor price persists for that
tensor in the pointed blow-up. -/
theorem blowupSpectralPrices_jointConvex {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (hX : CATZero X) {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K)
    (hc : ∀ u v : I → X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      P.price T (fun i ↦ CATZero.segment hX (u i) (v i) t) ≤
        (1 - t) * P.price T u + t * P.price T v)
    (u v : I → Blowup ω hs o) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (blowupSpectralPrices ω hs o P).price T
        (fun i ↦ CATZero.segment (blowup_catZero hX ω hs o) (u i) (v i) t) ≤
      (1 - t) * (blowupSpectralPrices ω hs o P).price T u +
        t * (blowupSpectralPrices ω hs o P).price T v := by
  refine metricLimitPrice_jointConvex (fun _ ↦ MetricScale.catZero hX)
    (fun i ↦ Real.logb 2 (Fintype.card (T.Leg i))) (stagePrice hs (P.price T))
    (fun _ _ ↦ by simp [stagePrice, P.collapsed])
    (stagePrice_transport hs _ _ (P.transport T)) ?_ u v ht
  intro n x y r hr
  dsimp only [stagePrice]
  simp only [MetricScale.val_segment hX _ _ hr]
  simpa only [add_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (hc (fun i ↦ (x i).val) (fun i ↦ (y i).val) r hr) (hs n).le

/-- Taking the price of the occupied diagonal commutes with the pointed blow-up.
The equality holds for every finite set of limit sites, regardless of its
ambient universe. -/
theorem blowupDiagonal_spectralPrices {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (S : Finset (Blowup ω hs o)) (hS : S.Nonempty) :
    blowupDiagonal ω hs o P.diagonal S = (blowupSpectralPrices ω hs o P).diagonal S := by
  let b (i : Fin S.card) := (S.equivFin.symm i).val
  let z (i : Fin S.card) := representative ω hs o (b i)
  let _ : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp hS.card_pos
  have hb : Finset.univ.image b = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).prop
    · intro hy
      exact ⟨S.equivFin ⟨y, hy⟩, by simp [b]⟩
  have hr : MetricLimit.point ∘ z = b := funext (fun i ↦ representative_point _ _ _ _)
  have h₁ := tendsto_blowupDiagonal ω hs o P.diagonal P.diagonal_singleton P.diagonal_transport z
  have hzset : (Finset.univ.image fun i ↦ MetricLimit.point (z i)) = S := by
    change Finset.univ.image (MetricLimit.point ∘ z) = S
    rw [hr, hb]
  rw [hzset] at h₁
  have h₂ := tendsto_blowupSpectralPrices ω hs o P (SiteTensor.Raw.diagonal (Fin S.card) K (Fin 2)) z
  rw [hr, SpectralPlacementPrices.price_binaryDiagonal_eq, hb] at h₂
  exact tendsto_nhds_unique h₁ (by simpa only [P.price_binaryDiagonal_eq] using h₂)

end Book

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book/BookTangent.lean
section

/-!
# Tangent distances from an isometric patch to an ambient geodesic

At a point where the distance to a fixed ambient point is differentiable in
flat coordinates, its gradient determines the distances between the rescaled
flat and the rescaled geodesic toward that point. This proves the limit in
`eq:book-tangent` using squared-distance comparison at the two opposite
directions of the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open Filter Set HyperbolicObstruction
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative of the squared distance along a line, in difference quotient form. -/
private theorem sq_slope {f : E → ℝ} {y g : E} (hg : HasGradientAt f g y) (w : E) :
    Tendsto (fun h : ℝ ↦ (f (y + h • w) ^ 2 - f y ^ 2) / h)
      (𝓝[>] 0) (𝓝 (2 * f y * ⟪g, w⟫)) := by
  have hline : HasDerivAt (fun h : ℝ ↦ y + h • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hf := hg.hasFDerivAt
  have hcomp : HasDerivAt (fun h : ℝ ↦ f (y + h • w)) ⟪g,w⟫ 0 := by
    exact (show HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (y + (0 : ℝ) • w) by
      simpa using hf).comp_hasDerivAt 0 hline
  simpa [div_eq_inv_mul, mul_assoc] using (hcomp.pow 2).tendsto_slope_zero_right

/-- For `h ↓ 0`, the square of the rescaled distance from the point at
fraction `hM` on the geodesic to the point with flat coordinates `y + hv`
converges to the polarized Euclidean expression in `eq:book-tangent`. -/
theorem tendsto_tangent_dist_sq (hX : CATZero X) {U : Set E} {φ : E → X}
    (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X)
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun h : ℝ ↦ (dist (CATZero.segment hX (φ y) x (h * M))
      (φ (y + h • v)) / h) ^ 2) (𝓝[>] 0)
      (𝓝 (M ^ 2 * dist (φ y) x ^ 2 + ‖v‖ ^ 2 + 2 * M * dist (φ y) x * ⟪g, v⟫)) := by
  let f (z : E) := dist (φ z) x
  let P (h : ℝ) := CATZero.segment hX (φ y) x (h * M)
  let Z (w : E) (h : ℝ) := φ (y + h • w)
  let A (w : E) (h : ℝ) := (dist (P h) (Z w h) / h) ^ 2
  let B (w : E) (h : ℝ) := M ^ 2 * f y ^ 2 + (1 - h * M) * ‖w‖ ^ 2 +
    M * ((f (y + h • w) ^ 2 - f y ^ 2) / h)
  let L (w : E) := M ^ 2 * f y ^ 2 + ‖w‖ ^ 2 + 2 * M * f y * ⟪g,w⟫
  change Tendsto (A v) _ (𝓝 (L v))
  have hzero : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hscale : Tendsto (fun h : ℝ ↦ h * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using hzero.mul_const M
  have hpar : ∀ᶠ h : ℝ in 𝓝[>] 0, h * M ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, hscale.eventually_lt_const zero_lt_one]
      with h hh h₁
    exact ⟨mul_nonneg (le_of_lt hh) hM, h₁.le⟩
  have hin (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, y + h • w ∈ U := by
    have hlim : Tendsto (fun h : ℝ ↦ y + h • w) (𝓝[>] 0) (𝓝 y) := by
      simpa using (hzero.smul_const w).const_add y
    exact hlim hy
  have hdist (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, dist (Z w h) (φ y) = h * ‖w‖ := by
    filter_upwards [hin w, self_mem_nhdsWithin] with h hin' hh
    dsimp only [Z]
    rw [hφ _ hin' y (mem_of_mem_nhds hy), dist_eq_norm]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < h from hh)]
  have hupper (w : E) : ∀ᶠ h : ℝ in 𝓝[>] 0, A w h ≤ B w h := by
    filter_upwards [hpar, hdist w, self_mem_nhdsWithin] with h hp hd hh
    have hc := CATZero.segment_cn hX (φ y) x (Z w h) hp
    rw [hd, dist_comm (Z w h)] at hc
    change dist (P h) (Z w h) ^ 2 ≤ _ at hc
    change (dist (P h) (Z w h) / h) ^ 2 ≤ _
    dsimp only [B, f]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (show 0 < h from hh))]
    calc
      _ ≤ _ := hc
      _ = _ := by dsimp only [Z]; field_simp [(show 0 < h from hh).ne']; ring
  have hB (w : E) : Tendsto (B w) (𝓝[>] 0) (𝓝 (L w)) := by
    have hs := (sq_slope hg w).const_mul M
    have hl := (tendsto_const_nhds (x := M ^ 2 * f y ^ 2)).add
      (((tendsto_const_nhds (x := 1)).sub hscale).mul_const (‖w‖ ^ 2))
    convert! hl.add hs using 2
    dsimp [L, f]
    ring
  let D := M ^ 2 * f y ^ 2 + ‖v‖ ^ 2
  have hpair : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * D ≤ A v h + A (-v) h := by
    filter_upwards [hin v, hin (-v), hdist v, hdist (-v), hpar, self_mem_nhdsWithin]
      with h hv hn hd hd' hp hh
    have hh' : 0 < h := hh
    have hdiff : y + h • v - (y + h • -v) = (2 * h) • v := by
      rw [smul_neg, two_mul, add_smul]; abel
    have hspan : dist (Z v h) (Z (-v) h) = 2 * h * ‖v‖ := by
      dsimp only [Z]
      rw [hφ _ hv _ hn, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [norm_neg] at hd'
    have hc := CATZero.cn_of_dist hX (x := Z v h) (y := Z (-v) h)
      (p := φ y) (P h) (t := 1 / 2) (by norm_num)
      (by rw [hd, hspan]; ring) (by rw [dist_comm, hd', hspan]; ring)
    rw [dist_comm (P h) (φ y), CATZero.segment_left hX (φ y) x hp, hspan] at hc
    dsimp only [D, A, f]
    rw [div_pow, div_pow, ← add_div, le_div_iff₀ (sq_pos_of_pos hh')]
    linarith only [hc]
  have hlower : ∀ᶠ h : ℝ in 𝓝[>] 0, 2 * D - B (-v) h ≤ A v h := by
    filter_upwards [hpair, hupper (-v)] with h hp hu
    linarith
  have hlowlim : Tendsto (fun h ↦ 2 * D - B (-v) h) (𝓝[>] 0) (𝓝 (L v)) := by
    have heq : 2 * D - L (-v) = L v := by
      dsimp [D, L]
      rw [norm_neg, inner_neg_right]
      ring
    rw [← heq]
    exact tendsto_const_nhds.sub (hB (-v))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim (hB v) hlower (hupper v)

/-- Rescaled distances converge to the actual Euclidean distance between the
lifted direction and the horizontal test point. -/
theorem tendsto_tangent_dist (hX : CATZero X) {U : Set E} {φ : E → X}
    (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X)
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun h : ℝ ↦ dist (CATZero.segment hX (φ y) x (h * M)) (φ (y + h • v)) / h)
      (𝓝[>] 0) (𝓝 (dist (M • liftedDirection g (dist (φ y) x)) (horizontal v))) := by
  have hlip : LipschitzOnWith 1 (fun u ↦ dist (φ u) x) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu z hz
    simpa [hφ u hu z hz] using dist_dist_dist_le_left (φ u) (φ z) x
  have hgnorm : ‖g‖ ≤ 1 := by simpa using hg.hasFDerivAt.le_of_lipschitzOn hy hlip
  have hs := tendsto_tangent_dist_sq hX hφ hy x hg v hM
  rw [← liftedDirection_dist_sq _ _ _ _ hgnorm] at hs
  have hr := hs.sqrt
  rw [Real.sqrt_sq dist_nonneg] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Real.sqrt_sq (div_nonneg dist_nonneg (le_of_lt hh))

end Book

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book/BookTangentLimit.lean
section

/-!
# The tangent flat and the point on the other page in the metric ultralimit

In the pointed ultralimit with distances divided by `hₙ`, the points with
coordinates `y + hₙ v` realize a whole Euclidean flat. The points at fraction
`hₙ M` on the geodesic toward `x` realize the point `b_M` in `eq:book-tangent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
  {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
  {y : E} (hy : U ∈ 𝓝 y)

/-- The bounded representative of a page direction, using the center until
the coordinates are inside the patch. -/
noncomputable def pageSection (v : E) : BlowupSection ω hs (φ y) := by
  classical
  refine ⟨fun n ↦ ⟨if y + s n • v ∈ U then φ (y + s n • v) else φ y⟩, ‖v‖, fun n ↦ ?_⟩
  rw [MetricScale.dist_eq]
  dsimp only
  split_ifs with hn
  · rw [hφ y (mem_of_mem_nhds hy) _ hn, dist_comm, dist_eq_norm]
    simp [norm_smul, Real.norm_of_nonneg (hs n).le, (hs n).ne']
  · simp

/-- The page coordinates in the pointed ultralimit. -/
noncomputable def tangentFlat (v : E) : Blowup ω hs (φ y) :=
  MetricLimit.point (pageSection ω hs hφ hy v)

variable (hX : CATZero X) (x : X) {M : ℝ} (hM : 0 ≤ M)

/-- The bounded representative on the segment to the fixed ambient point. -/
noncomputable def raySection : BlowupSection ω hs (φ y) := by
  classical
  refine ⟨fun n ↦ ⟨if s n * M ≤ 1 then CATZero.segment hX (φ y) x (s n * M) else φ y⟩,
    M * dist (φ y) x, fun n ↦ ?_⟩
  rw [MetricScale.dist_eq]
  dsimp only
  split_ifs with hn
  · rw [CATZero.segment_left hX (φ y) x ⟨mul_nonneg (hs n).le hM, hn⟩]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hs n).ne', one_mul]
  · simpa using mul_nonneg hM (dist_nonneg (x := φ y) (y := x))

/-- The manuscript's `b_M` in the metric ultralimit. -/
noncomputable def tangentRayPoint : Blowup ω hs (φ y) :=
  MetricLimit.point (raySection ω hs hX x hM)

variable (hω : (ω : Filter ℕ) ≤ atTop) (h₀ : Tendsto s atTop (𝓝 0))

include hy h₀ in
private theorem eventually_in_patch (v : E) : ∀ᶠ n in atTop, y + s n • v ∈ U := by
  have hlim : Tendsto (fun n ↦ y + s n • v) atTop (𝓝 y) := by
    simpa using (h₀.smul_const v).const_add y
  exact hlim hy

include h₀ in
/-- The representative of a fixed flat direction eventually has the manuscript's
unclamped coordinates. -/
theorem eventually_pageSection (v : E) :
    ∀ᶠ n in atTop, ((pageSection ω hs hφ hy v).val n).val = φ (y + s n • v) := by
  classical
  filter_upwards [eventually_in_patch hy h₀ v] with n hn
  simp [pageSection, hn]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
include h₀ in
/-- The apex representative eventually equals the point at fraction `s n * M`
on the original geodesic. -/
theorem eventually_raySection :
    ∀ᶠ n in atTop, ((raySection (φ := φ) (y := y) ω hs hX x hM).val n).val =
      CATZero.segment hX (φ y) x (s n * M) := by
  classical
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [hscale.eventually_lt_const zero_lt_one] with n hn
  simp [raySection, hn.le]

include h₀ hM in
/-- For a corner of the original patch, its contracted displacement in the
blow-up is represented by the same fractional geodesic construction used for
the apex. This identifies the two descriptions of the sites `A_{h,M}`. -/
theorem eventually_pageSection_segment {z : E} (hz : z ∈ U) :
    ∀ᶠ n in atTop, ((pageSection ω hs hφ hy (M • (z - y))).val n).val =
      CATZero.segment hX (φ y) (φ z) (s n * M) := by
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [eventually_pageSection ω hs hφ hy h₀ (M • (z - y)),
    eventually_in_patch hy h₀ (M • (z - y)), hscale.eventually_lt_const zero_lt_one]
    with n he hin hn
  rw [he]
  let t := s n * M
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (hs n).le hM, hn.le⟩
  have hcoord : y + s n • M • (z - y) = AffineMap.lineMap y z t := by
    rw [smul_smul, AffineMap.lineMap_apply_module', add_comm]
  apply CATZero.eq_segment_of_dist hX ht
  · rw [hφ y (mem_of_mem_nhds hy) _ hin, hφ y (mem_of_mem_nhds hy) z hz, hcoord,
      dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [hφ _ hin z hz, hφ y (mem_of_mem_nhds hy) z hz, hcoord, dist_comm, dist_right_lineMap,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

include hω h₀ in
/-- The rescaled page gives an isometric copy of the entire Euclidean space. -/
theorem isometry_tangentFlat : Isometry (tangentFlat ω hs hφ hy) := by
  classical
  apply Isometry.of_dist_eq
  intro v w
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist _ _)
  apply (tendsto_const_nhds (x := dist v w)).congr'
  filter_upwards [hω (eventually_in_patch hy h₀ v), hω (eventually_in_patch hy h₀ w)]
    with n hv hw
  rw [MetricScale.dist_eq]
  dsimp only [pageSection]
  rw [ite_eq_left hv, ite_eq_left hw, hφ _ hv _ hw, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (hs n).le, ← mul_assoc,
    inv_mul_cancel₀ (hs n).ne', one_mul]

include hω h₀ in
/-- Equation `eq:book-tangent` in the actual pointed metric ultralimit. -/
theorem tangentRayPoint_dist_tangentFlat [CompleteSpace E] {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) (v : E) :
    dist (tangentRayPoint (φ := φ) (y := y) ω hs hX x hM) (tangentFlat ω hs hφ hy v) =
      dist (M • liftedDirection g (dist (φ y) x)) (horizontal v) := by
  classical
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist _ _)
  have hpos : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀, Eventually.of_forall hs⟩
  have ht := (tendsto_tangent_dist hX hφ hy x hg v hM).comp (hpos.mono_left hω)
  apply ht.congr'
  have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
  filter_upwards [hω (eventually_in_patch hy h₀ v), hω (hscale.eventually_lt_const zero_lt_one)]
    with n hv hn
  rw [MetricScale.dist_eq]
  dsimp only [pageSection, raySection, Function.comp_apply]
  rw [ite_eq_left hv, ite_eq_left hn.le, div_eq_inv_mul]

include hω h₀ in
/-- The convex hull of the full flat and the Euclidean point `MX` embeds
isometrically in the rescaled ultralimit, taking the marked sites to their
actual bounded representatives. -/
theorem exists_tangentHull_isometry [CompleteSpace E] {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) :
    let A := M • liftedDirection g (dist (φ y) x)
    ∃ F : flatApexHull A.fst A.snd → Blowup ω hs (φ y), Isometry F ∧
      (∀ v, F ⟨horizontal v, flatApexHull_base_mem _ _ v⟩ = tangentFlat ω hs hφ hy v) ∧
      F ⟨A, flatApexHull_apex_mem _ _⟩ = tangentRayPoint (φ := φ) (y := y) ω hs hX x hM := by
  let A := M • liftedDirection g (dist (φ y) x)
  refine cat0_flatApexHull_isometry (isCAT0_of_catZero (blowup_catZero hX ω hs (φ y)))
    (isometry_tangentFlat ω hs hφ hy hω h₀) _ A.fst A.snd ?_ ?_
  · change 0 ≤ M * (dist (φ y) x * Real.sqrt (1 - ‖g‖ ^ 2))
    positivity
  · intro v
    rw [tangentRayPoint_dist_tangentFlat ω hs hφ hy hX x hM hω h₀ hg v]
    change dist A (horizontal v) ^ 2 = _
    rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
    simp [horizontal]

include hω h₀ in
/-- Spectral prices on the Euclidean convex hull of the tangent flat and `MX`.
They compute the limits of the original placed tensor prices for any bounded
representatives of the marked sites. -/
theorem exists_tangentHull_spectralPrices [CompleteSpace E] {K : Type*} [Field K]
    (P : SpectralPlacementPrices K X) {g : E}
    (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y) :
    let A := M • liftedDirection g (dist (φ y) x)
    ∃ (F : flatApexHull A.fst A.snd → Blowup ω hs (φ y))
      (Q : SpectralPlacementPrices K (flatApexHull A.fst A.snd)), Isometry F ∧
      (∀ v, F ⟨horizontal v, flatApexHull_base_mem _ _ v⟩ = tangentFlat ω hs hφ hy v) ∧
      F ⟨A, flatApexHull_apex_mem _ _⟩ = tangentRayPoint (φ := φ) (y := y) ω hs hX x hM ∧
      ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I K) (p : I → flatApexHull A.fst A.snd)
        (z : I → BlowupSection ω hs (φ y)), (∀ i, MetricLimit.point (z i) = F (p i)) →
        Tendsto (fun n ↦ P.price T (fun i ↦ ((z i).val n).val) / s n) (ω : Filter ℕ)
          (𝓝 (Q.price T p)) := by
  obtain ⟨F, hF, hb, ha⟩ := exists_tangentHull_isometry ω hs hφ hy hX x hM hω h₀ hg
  refine ⟨F, (blowupSpectralPrices ω hs (φ y) P).pullback F hF, hF, hb, ha, ?_⟩
  intro I _ T p z hz
  have h := tendsto_blowupSpectralPrices ω hs (φ y) P T z
  rwa [show MetricLimit.point ∘ z = F ∘ p from funext hz] at h

end Book

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GeodesicExtension.lean
section

/-! # Complete geodesic extensions of finite spectral configurations

Finite one-party interpolation suffices to realize every finite spectral price
in a complete geodesic space over the same ground field. The embedding
preserves the prices of all tensors, including placements with repeated sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open HyperbolicObstruction SiteTensor

variable {K : Type*} [Field K]

/-- Pass from finite one-point interpolation to a complete geodesic spectral
space preserving every old placement price. -/
theorem HasFiniteMidpointExtensions.complete_geodesic_extension
    (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K) (o : A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding A.prices Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  obtain ⟨T, ⟨f⟩⟩ := h.tower A
  obtain ⟨X, _, P, ⟨g⟩, hm⟩ := T.exists_midpoint_union (f.map o)
  obtain ⟨Y, met, Q, ⟨j⟩, complete, geodesic⟩ :=
    exists_complete_geodesic_price_extension P (g.map (f.map o)) hm
  exact ⟨Y, met, Q, ⟨(f.trans g).trans j⟩, complete, geodesic⟩

/-- A single complete geodesic space realizes all the finite placed values
at the prescribed scaled normalized spectral point. -/
theorem HasFiniteMidpointExtensions.realize_point (h : HasFiniteMidpointExtensions K)
    {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (p : J → Y),
      CompleteSpace Y ∧ IsGeodesic Y ∧
      (∀ a b, dist (p a) (p b) = rawWireDistance φ c a b) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (v : I → J),
        Q.price T (p ∘ v) = rawLogPrice φ c (T.group v) := by
  obtain ⟨X, met, P, q, hq, hd, hp⟩ := exists_metric_price_realization φ c hc
  let A : FinitePriceSpace K := ⟨X, met, Finite.of_surjective q hq, P⟩
  obtain ⟨Y, metY, Q, ⟨f⟩, hy, hgeo⟩ := h.complete_geodesic_extension A (q (Classical.arbitrary J))
  exact ⟨Y, metY, Q, f.map ∘ q, hy, hgeo, fun a b ↦ (f.isometry.dist_eq _ _).trans (hd a b),
    fun T v ↦ (f.price T (q ∘ v)).trans (hp T v)⟩

/-- Every nonempty finite spectral space over any field embeds in a complete
geodesic spectral space over that field, with all original prices preserved. -/
theorem FinitePriceSpace.exists_complete_geodesic_extension (A : FinitePriceSpace K)
    (o : A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding A.prices Q) ∧ CompleteSpace Y ∧ IsGeodesic Y :=
  SpectralPlacementPrices.exists_finite_midpoint_extension.complete_geodesic_extension A o

/-- Every finite normalized point, at any nonnegative scale, has a complete
geodesic metric realization. The same placement computes all raw tensor
prices and all wire distances. -/
theorem SpectralPlacementPrices.realize_finite_point_geodesic
    {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (p : J → Y),
      CompleteSpace Y ∧ IsGeodesic Y ∧
      (∀ a b, dist (p a) (p b) = rawWireDistance φ c a b) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (v : I → J),
        Q.price T (p ∘ v) = rawLogPrice φ c (T.group v) :=
  exists_finite_midpoint_extension.realize_point φ c hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book/BookMarginal.lean
section

/-!
# The two outward width increments

For a finite configuration containing the origin, dilating its old sites sends
the width increment for a new site to an integral on the normal cone.
Submodularity lets us include the additional tangent direction in this cone
when the contracted sites can be added at no cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Classical

section Width

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The limit of the width increment, integrated over the supporting directions. -/
def sphereMarginal [MeasurableSpace (Metric.sphere (0 : V) 1)]
    (σ : Measure (Metric.sphere (0 : V) 1)) (S : Finset V) (v : V) : ℝ :=
  ∫ n in Subtype.val ⁻¹' normalConeAtZero S, max 0 ⟪(n : V), v⟫_ℝ ∂σ

/-- Adjoining a direction cuts the old supporting normals by its hemisphere. -/
theorem sphereMarginal_insert [MeasurableSpace (Metric.sphere (0 : V) 1)]
    (σ : Measure (Metric.sphere (0 : V) 1)) (S : Finset V) (v X : V) :
    sphereMarginal σ (insert X S) v =
      ∫ n in (Subtype.val ⁻¹' normalConeAtZero S) ∩ {n | ⟪(n : V), X⟫_ℝ ≤ 0},
        max 0 ⟪(n : V), v⟫_ℝ ∂σ := by
  have heq : (Subtype.val : Metric.sphere (0 : V) 1 → V) ⁻¹' normalConeAtZero (insert X S) =
      (Subtype.val ⁻¹' normalConeAtZero S) ∩ {n | ⟪(n : V), X⟫_ℝ ≤ 0} := by
    ext n
    simp [normalConeAtZero, and_comm]
  simp only [sphereMarginal, heq]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The finite width difference from adjoining `v` to `a • S`. -/
def widthIncrement (S : Finset V) (hS : S.Nonempty) (v : V) (a : ℝ) : ℝ :=
  meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
    meanWidth (S.image (a • ·)) (hS.image _)

omit [BorelSpace V] in
/-- Rescaling about the occupied origin identifies the right difference quotient
with a width increment at reciprocal dilation. -/
theorem widthIncrement_inv (S : Finset V) (hS : S.Nonempty) (v : V) {h : ℝ}
    (hh : 0 < h) :
    (meanWidth (insert (h • v) S) (Finset.insert_nonempty _ _) - meanWidth S hS) / h =
      widthIncrement S hS v h⁻¹ := by
  have heq := meanWidth_smul (insert (h • v) S) (Finset.insert_nonempty _ _)
    (inv_nonneg.mpr hh.le)
  simp only [Finset.image_insert, inv_smul_smul₀ hh.ne'] at heq
  rw [widthIncrement, heq, meanWidth_smul S hS (inv_nonneg.mpr hh.le)]
  ring

/-- Equation `eq:width-marginal` for the manuscript's normalized sphere measure. -/
theorem tendsto_widthIncrement_sphere (b : Metric.sphere (0 : V) 1) {S : Finset V}
    (h0 : 0 ∈ S) (v : V) :
    Tendsto (widthIncrement S ⟨0, h0⟩ v) atTop (𝓝 (sphereMarginal (widthSphereMeasure b) S v)) := by
  have hl := tendsto_meanWidth_insert_smul_sub h0 v
  rw [gaussian_normalConeIntegral_eq_sphereIntegral b S v] at hl
  unfold widthIncrement
  simpa only [sphereMarginal, max_comm (0 : ℝ)] using hl

/-- Independence removes the point on the other page from the old diagonal.
The old flat then gives the first width increment. The contracted configurations
`A M i` have the tangent width as their rescaled limit. Together with
submodularity and enclosure of these sites at no cost, these facts imply the
comparison of normal-cone integrals in the book proof. -/
theorem sphereMarginal_le_with_tangent (b : Metric.sphere (0 : V) 1) {α ι : Type*} [DecidableEq α]
    (δ : Finset α → ℝ) (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {l : Filter ι} [l.NeBot] (h : ι → ℝ) (hh : Tendsto h l (𝓝[>] 0))
    (P : Finset α) (z : ι → α) (A : ℝ → ι → Finset α)
    {S : Finset V} (h0 : 0 ∈ S) (v X : V)
    (hflat : ∀ᶠ i in l, δ (insert (z i) P) - δ P =
      meanWidth (insert (h i • v) S) (Finset.insert_nonempty _ _) -
        meanWidth S ⟨0, h0⟩)
    (hadd : ∀ M > 0, ∀ᶠ i in l, (A M i).Nonempty ∧ δ (P ∪ A M i) = δ P)
    (htangent : ∀ M > 0, Tendsto (fun i => (δ (insert (z i) (A M i)) - δ (A M i)) / h i)
      l (𝓝 (widthIncrement (insert X S) (Finset.insert_nonempty _ _) v M))) :
    sphereMarginal (widthSphereMeasure b) S v ≤ sphereMarginal (widthSphereMeasure b) (insert X S) v := by
  have hlim : Tendsto (fun i => (δ (insert (z i) P) - δ P) / h i) l
      (𝓝 (sphereMarginal (widthSphereMeasure b) S v)) := by
    apply ((tendsto_widthIncrement_sphere b h0 v).comp (tendsto_inv_nhdsGT_zero.comp hh)).congr'
    filter_upwards [hflat, hh.eventually self_mem_nhdsWithin] with i hi hh'
    rw [hi]
    exact (widthIncrement_inv S ⟨0, h0⟩ v hh').symm
  apply ge_of_tendsto (tendsto_widthIncrement_sphere b (Finset.mem_insert_of_mem h0) v)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  apply le_of_tendsto_of_tendsto hlim (htangent M hM)
  filter_upwards [hadd M hM, hh.eventually self_mem_nhdsWithin] with i hi hi0
  apply div_le_div_of_nonneg_right _ (le_of_lt (show 0 < h i from hi0))
  have hinc := intersectingSubmodular_union_increment hsub hmono hi.1
    (Finset.subset_union_right (s₁ := P)) {z i}
  have hpinc := hmono (Finset.insert_nonempty (z i) P)
    (Finset.insert_subset_insert (z i) (Finset.subset_union_left (s₂ := A M i)))
  simp only [Finset.union_singleton, hi.2] at hinc
  linarith

end Width

section CornerCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The occupied origin and the centered corners of the common cube. -/
def centeredCorners (C : Finset E) (y : E) : Finset (Lift E) :=
  insert 0 (C.image fun z => horizontal (z - y))

omit [InnerProductSpace ℝ E] in
theorem zero_mem_centeredCorners (C : Finset E) (y : E) : 0 ∈ centeredCorners C y :=
  Finset.mem_insert_self _ _

/-- Passing to the convex hull preserves the supporting normal directions. -/
theorem normalCone_convexHull (C : Set E) (y : E) :
    normalCone (convexHull ℝ C) y = normalCone C y := by
  ext n
  constructor
  · exact fun h z hz => h z (subset_convexHull ℝ C hz)
  · intro hn z hz
    let u := (n : Lift E).fst
    have hf (x : E) : ⟪(n : Lift E), horizontal (x - y)⟫_ℝ = ⟪u, x⟫_ℝ - ⟪u, y⟫_ℝ := by
      simp [horizontal, u, inner_sub_right]
    rw [hf, sub_nonpos]
    apply convexHull_min (t := {x | ⟪u, x⟫_ℝ ≤ ⟪u, y⟫_ℝ}) _ _ hz
    · intro w hw
      exact sub_nonpos.mp ((hf w) ▸ (hn w hw))
    · exact convex_halfSpace_le (.mk (fun a b => inner_add_right _ _ _)
        (fun r a => real_inner_smul_right _ _ _)) _

theorem centeredCorners_normalCone (C : Finset E) (y : E) :
    (Subtype.val : LiftSphere E → Lift E) ⁻¹' normalConeAtZero (centeredCorners C y) =
      normalCone (convexHull ℝ (C : Set E)) y := by
  rw [normalCone_convexHull]
  ext n
  simp [normalConeAtZero, centeredCorners, normalCone]

/-- The finite configuration after adding the opposite-page tangent vector
has the old normal cone intersected with one more closed hemisphere. -/
theorem centeredCorners_normalCone_insert (C : Finset E) (y : E) (X : Lift E) :
    (Subtype.val : LiftSphere E → Lift E) ⁻¹' normalConeAtZero (insert X (centeredCorners C y)) =
      normalCone (convexHull ℝ (C : Set E)) y ∩ {n | ⟪(n : Lift E), X⟫_ℝ ≤ 0} := by
  rw [← centeredCorners_normalCone]
  ext n
  simp [normalConeAtZero, and_comm]

/-- At an exterior point of the common cube, the comparison for its finite
corner configurations implies the unit-gradient and sign conclusions used at
the facet. The cube can be any polytope presented by its finite corner set. -/
theorem unit_gradient_of_corner_marginal
    [FiniteDimensional ℝ E] [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (C : Finset E) {y e g : E} {r : ℝ} (he : ‖e‖ = 1) (hr : 0 < r) (hg : ‖g‖ ≤ 1)
    (hbelow : ∀ z ∈ C, ⟪e, z - y⟫_ℝ < 0)
    (hcmp : sphereMarginal σ (centeredCorners C y) (horizontal e) ≤
      sphereMarginal σ (insert (liftedDirection g r) (centeredCorners C y)) (horizontal e)) :
    ‖g‖ = 1 ∧ 0 ≤ ⟪e, g⟫_ℝ := by
  apply unit_gradient_of_outward_integral σ C.finite_toSet.isCompact he hr hg hbelow
  simpa only [sphereMarginal, centeredCorners_normalCone, centeredCorners_normalCone_insert,
    normalCone_convexHull, outwardWeight] using hcmp

end CornerCone

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book/BookPriceFlat.lean
section

/-! # The increment on the old page

Independence removes the opposite-page point from the difference of prices.
The flat law on the original chart and invariance of mean width under
translation and isometric embedding then give the required lifted increment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Book

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def horizontalLinearIsometry : E →ₗᵢ[ℝ] Lift E where
  toFun := horizontal
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    change (u + v, (0 : ℝ)) = (u + v, 0 + 0)
    simp
  map_smul' r u := by
    apply WithLp.ofLp_injective 2
    change (r • u, (0 : ℝ)) = (r • u, r • 0)
    simp
  norm_map' v := by simp [horizontal]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem meanWidth_centeredHorizontal (T : Finset E) (hT : T.Nonempty) (y : E) :
    meanWidth (T.image fun z => horizontal (z - y)) (hT.image _) = meanWidth T hT := by
  have h := meanWidth_linearIsometry (horizontalLinearIsometry (E := E))
    (T.image (· + -y)) (hT.image _)
  rw [meanWidth_translate T hT] at h
  change meanWidth ((T.image (· + -y)).image horizontal) _ = _ at h
  simpa only [Finset.image_image, Function.comp_def, sub_eq_add_neg] using h

/-- The finite old configuration includes the center `y`, the points of `C`
in the chart, and the point `x` in the other page. -/
def oldConfiguration {X : Type*} (c : E → X) (x : X) (C : Finset E) (y : E) : Finset X :=
  insert x ((insert y C).image c)

/-- The `hflat` identity of the outward increment. The additive constant
`k` is the price of adjoining `x` over the corners, independent of the
other chart sites by equation `eq:book-independence`. -/
theorem price_increment_on_old_page {X : Type*}
    (δ : Finset X → ℝ) (c : E → X) (x : X) {U : Set E} (C : Finset E) (k : ℝ)
    (hC : (C : Set E) ⊆ U)
    (hflat : ∀ T : Finset E, ∀ hT : T.Nonempty, (T : Set E) ⊆ U →
      δ (T.image c) = meanWidth T hT)
    (hind : ∀ T : Finset E, C ⊆ T → (T : Set E) ⊆ U →
      δ (insert x (T.image c)) = δ (T.image c) + k)
    (y e : E) (h : ℝ) (hy : y ∈ U) (hz : y + h • e ∈ U) :
    δ (insert (c (y + h • e)) (oldConfiguration c x C y)) - δ (oldConfiguration c x C y) =
      meanWidth (insert (h • horizontal e) (centeredCorners C y)) (Finset.insert_nonempty _ _) -
        meanWidth (centeredCorners C y) (Finset.insert_nonempty _ _) := by
  let T := insert y C
  let z := y + h • e
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hCT : C ⊆ T := Finset.subset_insert _ _
  have hTU : (T : Set E) ⊆ U := by simpa [T] using Set.insert_subset hy hC
  have hzU : (↑(insert z T) : Set E) ⊆ U := by simpa only [Finset.coe_insert] using Set.insert_subset hz hTU
  have hOld := hind T hCT hTU
  have hNew := hind (insert z T) (hCT.trans (Finset.subset_insert _ _)) hzU
  have hW := meanWidth_centeredHorizontal T hT y
  have hW' := meanWidth_centeredHorizontal (insert z T) (Finset.insert_nonempty _ _) y
  have hA : T.image (fun w => horizontal (w - y)) = centeredCorners C y := by
    simpa only [T, Finset.image_insert, sub_self] using
      show insert (horizontal (0 : E)) (C.image fun w => horizontal (w - y)) = centeredCorners C y from rfl
  have hB : (insert z T).image (fun w => horizontal (w - y)) =
      insert (h • horizontal e) (centeredCorners C y) := by
    rw [Finset.image_insert, hA]
    congr 1
    change horizontal (y + h • e - y) = h • horizontal e
    simp [horizontal, ← WithLp.toLp_smul]
  rw [show meanWidth (centeredCorners C y) (Finset.insert_nonempty _ _) = meanWidth T hT by
    simpa only [hA] using hW]
  rw [show meanWidth (insert (h • horizontal e) (centeredCorners C y)) (Finset.insert_nonempty _ _) =
      meanWidth (insert z T) (Finset.insert_nonempty _ _) by simpa only [hB] using hW']
  rw [← hflat T hT hTU, ← hflat (insert z T) (Finset.insert_nonempty _ _) hzU]
  change δ (insert (c z) (insert x (T.image c))) - δ (insert x (T.image c)) = _
  rw [Finset.insert_comm, ← Finset.image_insert, hOld, hNew]
  ring

variable {X : Type*}

/-- The contracted configuration at fraction `t`, based at the chart point `y`. -/
def contractedSites (γ : X → X → ℝ → X) (y : X) (P : Finset X) (t : ℝ) : Finset X :=
  insert y (P.image fun q => γ y q t)

/-- Contracting occupied sites toward an occupied center costs nothing to
adjoin. Each contraction lies between two of the original sites. -/
theorem price_union_contractedSites (δ : Finset X → ℝ) (γ : X → X → ℝ → X)
    (hseg : ∀ (T : Finset X) (u v : X), u ∈ T → v ∈ T → ∀ t ∈ Icc (0 : ℝ) 1,
      δ (insert (γ u v t) T) = δ T)
    (P : Finset X) {y : X} (hy : y ∈ P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    δ (P ∪ contractedSites γ y P t) = δ P := by
  have h (T : Finset X) (hT : T ⊆ P) : δ (P ∪ T.image (fun q => γ y q t)) = δ P := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T _ ih =>
      rw [Finset.image_insert, Finset.union_insert, hseg _ y q
        (Finset.mem_union_left _ hy)
        (Finset.mem_union_left _ (hT (Finset.mem_insert_self _ _))) _ ht]
      exact ih ((Finset.subset_insert _ _).trans hT)
  unfold contractedSites
  rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hy)]
  exact h P (Finset.Subset.refl _)

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book/BookFacetPrice.lean
section

/-!
# Outward comparison for a doubled cube

The old increment is computed in page coordinates, and contracted placements
have limiting prices in the tangent hull. These data give the normal-cone
inequality required by the cross-distance theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Classical

variable {X : Type*}

private theorem evaluate_insert_congr {V A : Type*}
    (f : (T : Finset V) → T.Nonempty → A) {d₁ d₂ : DecidableEq V} {v : V} {T : Finset V}
    {h₁ : (@insert V _ (@Finset.instInsert V d₁) v T).Nonempty}
    {h₂ : (@insert V _ (@Finset.instInsert V d₂) v T).Nonempty} :
    f (@insert V _ (@Finset.instInsert V d₁) v T) h₁ =
      f (@insert V _ (@Finset.instInsert V d₂) v T) h₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

section Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 700000 in
/-- At each exterior differentiability point, the tangent price is the limiting
price of the configurations at fractions `hM`, divided by `h`. The flat page
law, corner independence and the segment property then yield
`FacetOutwardComparison` for the chart's distance to the fixed opposite point. -/
theorem facetOutwardComparison_of_contracted_prices [MetricSpace X]
    (δ : Finset X → ℝ) (γ : X → X → ℝ → X) (c : E → X) (x : X) (i : ι)
    (b : LiftSphere E)
    (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T : Finset X⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hseg : ∀ (T : Finset X) (u v : X), u ∈ T → v ∈ T → ∀ t ∈ Icc (0 : ℝ) 1,
      δ (insert (γ u v t) T) = δ T)
    (hflat : ∀ T : Finset E, ∀ hT : T.Nonempty, (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image c) = meanWidth T hT)
    (k : ℝ) (hind : ∀ T : Finset E, coordinateCubeCorners ι 1 ⊆ T →
      (T : Set E) ⊆ coordinateCube ι 2 → δ (insert x (T.image c)) = δ (T.image c) + k)
    {J : Type*} {l : Filter J} [l.NeBot] (h : J → ℝ) (hh : Tendsto h l (𝓝[>] 0))
    (htangent : ∀ y ∈ interior (coordinateCube ι 2), 1 < y i → 0 < dist (c y) x →
      DifferentiableAt ℝ (fun w => dist (c w) x) y → ∀ M > 0,
      let e := EuclideanSpace.single i (1 : ℝ)
      let P := oldConfiguration c x (coordinateCubeCorners ι 1) y
      let Xy := liftedDirection (gradient (fun w => dist (c w) x) y) (dist (c y) x)
      let S := insert Xy (centeredCorners (coordinateCubeCorners ι 1) y)
      Tendsto (fun j =>
        let A := contractedSites γ (c y) P (h j * M)
        (δ (insert (c (y + h j • e)) A) - δ A) / h j) l
        (𝓝 (widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M))) :
    FacetOutwardComparison (widthSphereMeasure b) i (fun w => dist (c w) x) := by
  intro y hy hyi hpos hdiff
  let C := coordinateCubeCorners ι 1
  let e := EuclideanSpace.single i (1 : ℝ)
  let P := oldConfiguration c x C y
  let Xy := liftedDirection (gradient (fun w => dist (c w) x) y) (dist (c y) x)
  have hC : (C : Set E) ⊆ coordinateCube ι 2 := by
    refine Subset.trans ?_ (coordinateCube_one_subset_interior_two.trans interior_subset)
    rw [← convexHull_coordinateCubeCorners (ι := ι) (show 0 ≤ (1 : ℝ) by norm_num)]
    exact subset_convexHull _ _
  have hh0 : Tendsto h l (𝓝 0) := (tendsto_nhdsWithin_iff.mp hh).1
  have hfn : Tendsto (fun j => y + h j • e) l (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (hh0.smul (tendsto_const_nhds (x := e)))
  have hlimit := sphereMarginal_le_with_tangent b δ hsub hmono h hh P
    (fun j => c (y + h j • e)) (fun M j => contractedSites γ (c y) P (h j * M))
    (S := centeredCorners C y) (zero_mem_centeredCorners C y) (horizontal e) Xy
    (by
      filter_upwards [hfn (mem_interior_iff_mem_nhds.mp hy)] with j hz
      refine (price_increment_on_old_page δ c x C k hC hflat hind y e (h j)
        (interior_subset hy) hz).trans ?_
      apply congrArg (· - meanWidth (centeredCorners C y) ⟨0, zero_mem_centeredCorners C y⟩)
      exact evaluate_insert_congr (fun T hT => meanWidth T hT))
    (by
      intro M hM
      have hprod : Tendsto (fun j => h j * M) l (𝓝 0) := by
        simpa using hh0.mul_const M
      filter_upwards [hprod (Iio_mem_nhds (zero_lt_one' ℝ)), hh.eventually self_mem_nhdsWithin]
        with j hj hp
      refine ⟨Finset.insert_nonempty _ _, price_union_contractedSites δ γ hseg _ ?_
        ⟨mul_nonneg (le_of_lt (show 0 < h j from hp)) hM.le, le_of_lt hj⟩⟩
      simp [P, oldConfiguration])
    (by
      intro M hM
      have hl := htangent y hy hyi hpos hdiff M hM
      convert hl using 2
      exact evaluate_insert_congr (fun T hT => widthIncrement T hT (horizontal e) M))
  rw [sphereMarginal_insert] at hlimit
  simpa only [sphereMarginal, centeredCorners_normalCone, C,
    convexHull_coordinateCubeCorners (zero_le_one' ℝ), outwardWeight, Xy, e] using hlimit

end Chart
end Book

end

end SpectralBooks
end LinearAlgebra
end OAI

end
