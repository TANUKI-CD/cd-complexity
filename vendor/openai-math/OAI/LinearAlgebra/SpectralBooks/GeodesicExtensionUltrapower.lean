-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.GridPlacementSum
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import OAI.Geometry.HyperbolicGroups.MetricProduct
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import OAI.LinearAlgebra.SpectralBooks.PriceBlowup
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionSegments

-- OAI/LinearAlgebra/SpectralBooks/DoubledGridPrices.lean
section

/-! # The diagonal prices in the finite doubled-grid construction

The inputs are the diagonal evaluations of the price selected by the doubling
theorem, after placement in a metric space preserving its wire distances. The
three old prices are written as the widths of their Euclidean placements. From
the private and joint equalities we compute the price of the fixed number of
corners and centers in every grid.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

/-- The diagonal consequences of doubling at `λ = 1`, for the three concrete
placements on the grids. Local distances are the binary wire prices. -/
structure DoubledGridPrices (ι : Type*) [Fintype ι] (X : ℕ → Type*) [∀ n, MetricSpace (X n)] where
  place : ∀ n, DoubledGridSite ι n → X n
  diagonal : ∀ n, Finset (X n) → ℝ
  wire : ∀ n x y, diagonal n {x, y} = dist x y
  mono : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → diagonal n S ≤ diagonal n T
  submod : ∀ n, IntersectingSubmodular (diagonal n)
  upper : ∀ n (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty),
    diagonal n (S.image (place n)) ≤ sumPlacedDiagonal S hS
  private_eq : ∀ n k (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty), S ⊆ gridLabels ι n k →
    diagonal n (S.image (place n)) = sumPlacedDiagonal S hS
  joint_eq : ∀ n, let S := gridLabels ι n false ∪ gridLabels ι n true
    diagonal n (S.image (place n)) = sumPlacedDiagonal S ((gridLabels_nonempty ι n false).mono Finset.subset_union_left)

namespace DoubledGridPrices

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (P : DoubledGridPrices ι X)

/-- Realize the two finite, privately doubled grids and their auxiliary midpoints. -/
def family : DoubledGridFamily ι (fun n ↦ P.place n gridCenter) :=
  doubledGridFamilyOfWires P.place (by
    intro n s t
    have h := P.upper n {s,t} (Finset.insert_nonempty ..)
    simpa only [Finset.image_insert, Finset.image_singleton, P.wire, sumPlacedDiagonal_pair] using h)
    (by
      intro n k x y
      have hsub : {gridLabel k x, gridLabel k y} ⊆ gridLabels ι n k := by
        apply Finset.insert_subset_iff.mpr
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have h := P.private_eq n k _ (Finset.insert_nonempty ..) hsub
      simpa only [Finset.image_insert, Finset.image_singleton, P.wire, sumPlacedDiagonal_pair] using h)

theorem image_gridLabels (n : ℕ) (k : Bool) :
    (gridLabels ι n k).image (P.place n) = P.family.gridSites n k := by
  simp only [gridLabels, Finset.image_image, DoubledGridFamily.gridSites]
  rfl

theorem image_cornerLabels (n : ℕ) (k : Bool) :
    (cornerLabels ι n k).image (P.place n) = P.family.cornerSites n k := by
  simp only [cornerLabels, Finset.image_insert, Finset.image_image, DoubledGridFamily.cornerSites]
  rfl

/-- Each full private grid has twice the original cube price. -/
theorem grid_price (n : ℕ) (k : Bool) : P.diagonal n (P.family.gridSites n k) = 2 * innerCubeWidth ι := by
  rw [← P.image_gridLabels, P.private_eq n k _ (gridLabels_nonempty ι n k) Finset.Subset.rfl]
  cases k <;> simp [sumPlacedDiagonal, meanWidth_gridLabels] <;> ring

/-- The price of each private grid is attained on its center and corners. -/
theorem corner_price (n : ℕ) (k : Bool) : P.diagonal n (P.family.cornerSites n k) = 2 * innerCubeWidth ι := by
  rw [← P.image_cornerLabels, P.private_eq n k _ (cornerLabels_nonempty ι n k) (cornerLabels_subset_gridLabels ι n k)]
  cases k <;> simp [sumPlacedDiagonal, meanWidth_cornerLabels] <;> ring

/-- The doubled price of all grid indices is the sum of three full cube widths. -/
theorem grid_union_price (n : ℕ) :
    P.diagonal n (P.family.gridSites n false ∪ P.family.gridSites n true) = 3 * innerCubeWidth ι := by
  have h := P.joint_eq n
  simp only [Finset.image_union, P.image_gridLabels] at h
  rw [h, sumPlacedDiagonal, meanWidth_gridLabels_union, meanWidth_gridLabels_union, meanWidth_gridLabels_union]
  ring

/-- The mixed price is already attained by the two finite sets of corners and the shared center,
with the same number of labels for every mesh. -/
theorem corner_union_price (n : ℕ) :
    P.diagonal n (P.family.cornerSites n false ∪ P.family.cornerSites n true) = 3 * innerCubeWidth ι := by
  rw [← P.family.grid_union_price_eq_corner_union_price n (P.diagonal n) (P.submod n) (P.mono n)
    (fun k ↦ (P.corner_price n k).trans (P.grid_price n k).symm)]
  exact P.grid_union_price n

end DoubledGridPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPrivateWidth.lean
section

/-! # Diagonal price on an arbitrary subset of one private grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical

section

variable {ι : Type*} [Fintype ι]

/-- In a single page the private sites are either at half scale or at zero. -/
private theorem meanWidth_private_placement (n : ℕ) (page : Option Bool) (k : Bool)
    (T : Finset (cubeGrid ι n)) (hT : T.Nonempty) :
    meanWidth ((T.image (gridLabel k)).image (gridPlacement page)) ((hT.image _).image _) =
      (if page = none ∨ page = some k then (1 / 2 : ℝ) else 0) *
        meanWidth (T.image Subtype.val) (hT.image _) := by
  let r : ℝ := if page = none ∨ page = some k then 1 / 2 else 0
  have hr : 0 ≤ r := by dsimp [r]; split <;> norm_num
  have he : (T.image (gridLabel k)).image (gridPlacement page) =
      (T.image Subtype.val).image (fun x : EuclideanSpace ℝ ι ↦ r • x) := by
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro x _
    by_cases h : page = none ∨ page = some k <;> simp [r, h]
  simp only [he]
  convert! meanWidth_smul (T.image Subtype.val) (hT.image _) hr using 2
  ext x
  simp only [Finset.mem_image]

/-- Two active half-scale placements and one zero placement sum to the
Euclidean width of any nonempty subset of one private grid. -/
theorem sumPlacedDiagonal_gridLabel_image (n : ℕ) (k : Bool) (T : Finset (cubeGrid ι n))
    (hT : T.Nonempty) :
    sumPlacedDiagonal (T.image (gridLabel k)) (hT.image _) =
      meanWidth (T.image Subtype.val) (hT.image _) := by
  cases k <;> simp [sumPlacedDiagonal, meanWidth_private_placement n _ _ T hT] <;> ring

namespace DoubledGridPrices

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] (P : DoubledGridPrices ι X)

/-- The selected price restricted to one private grid agrees with Gaussian
mean width on every nonempty subset of its Euclidean coordinates. -/
theorem private_grid_price (n : ℕ) (k : Bool) (T : Finset (cubeGrid ι n)) (hT : T.Nonempty) :
    P.diagonal n (T.image (P.family.site n k)) = meanWidth (T.image Subtype.val) (hT.image _) := by
  have h := P.private_eq n k (T.image (gridLabel k)) (hT.image _)
    (Finset.image_mono _ (Finset.subset_univ T))
  rw [sumPlacedDiagonal_gridLabel_image n k T hT, Finset.image_image] at h
  exact h

end DoubledGridPrices
end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridTensorDoubling.lean
section

/-! # From the tensor evaluations in the doubling theorem to the finite grids

All three comparison prices come from the same Euclidean spectral space. The
resulting tensor evaluations, after isometric extension, give the input to the
metric and diagonal ultralimit constructions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section
open SiteTensor

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

/-- Place the binary diagonal on the specified labels, with scalar slots at all other labels. -/
def gridSupportDiagonal (F : Type*) [Field F] {n : ℕ} (S : Finset (DoubledGridSite ι n)) :
    Raw.{0} (DoubledGridSite ι n) F := (Raw.diagonal S F (Fin 2)).group Subtype.val

theorem gridSupportDiagonal_ne_zero {n : ℕ} {S : Finset (DoubledGridSite ι n)} (hS : S.Nonempty) :
    (gridSupportDiagonal F S).coeff ≠ 0 := by
  apply (Raw.group_ne_zero_iff ..).mpr
  intro he
  obtain ⟨i, hi⟩ := hS
  have h := congrFun he (fun _ ↦ (0 : Fin 2))
  rw [Raw.diagonal_coeff_at (⟨i, hi⟩ : S)] at h
  rw [ite_eq_left (fun _ ↦ rfl)] at h
  exact one_ne_zero (α := F) h

/-- A privately supported diagonal has scalar coordinate spaces outside the private grid. -/
theorem gridSupportDiagonal_private {n : ℕ} {S : Finset (DoubledGridSite ι n)} {k : Bool}
    (hs : S ⊆ gridLabels ι n k) (i : DoubledGridSite ι n) (hi : i ∉ gridLabels ι n k) :
    Subsingleton ((gridSupportDiagonal F S).Leg i) := by
  have : IsEmpty {j : S // (j : DoubledGridSite ι n) = i} :=
    ⟨fun j ↦ hi (j.property ▸ hs j.val.property)⟩
  exact inferInstanceAs (Subsingleton ({j : S // (j : DoubledGridSite ι n) = i} → Fin 2))

/-- The candidate upper price on tensors is the sum of the three original placed prices. -/
def sumGridTensorPrices (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    {n : ℕ} (T : Raw.{0} (DoubledGridSite ι n) F) : ℝ :=
  H.price T (gridPlacement none) + H.price T (gridPlacement (some false)) +
    H.price T (gridPlacement (some true))

/-- Tensor evaluations supplied by doubling at `λ = 1` and an extension preserving them.
The global inequality applies to all nonzero tensors. Private tensors, and the full
diagonal on the two grids with the auxiliary sites excluded, attain equality. -/
structure RealizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (Q : ∀ n, SpectralPlacementPrices F (X n)) where
  place : ∀ n, DoubledGridSite ι n → X n
  upper : ∀ n (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (Q n).price T (place n) ≤ sumGridTensorPrices H T
  private_eq : ∀ n k (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (∀ i ∉ gridLabels ι n k, Subsingleton (T.Leg i)) →
    (Q n).price T (place n) = sumGridTensorPrices H T
  joint_eq : ∀ n, let T := gridSupportDiagonal F (gridLabels ι n false ∪ gridLabels ι n true)
    (Q n).price T (place n) = sumGridTensorPrices H T

/-- The grouped diagonal has the price of the occupied set, including collisions. -/
theorem gridSupport_price {n : ℕ} {Y : Type*} [MetricSpace Y] [DecidableEq Y]
    (P : SpectralPlacementPrices F Y) (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (p : DoubledGridSite ι n → Y) : P.price (gridSupportDiagonal F S) p = P.diagonal (S.image p) := by
  let : Nonempty S := hS.to_subtype
  rw [gridSupportDiagonal, ← P.group, P.price_binaryDiagonal_eq]
  congr 1
  ext t
  simp

/-- The flat law computes the target on every grid-label diagonal, including colliding placements. -/
theorem sumGridTensorPrices_gridSupport {n : ℕ} (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty) :
    sumGridTensorPrices H (gridSupportDiagonal F S) = sumPlacedDiagonal S hS := by
  have h (p : Option Bool) : H.price (gridSupportDiagonal F S) (gridPlacement p) =
      meanWidth (S.image (gridPlacement p)) (hS.image _) :=
    by
      rw [gridSupport_price H S hS]
      exact hflat (S.image (gridPlacement p)) (hS.image (gridPlacement p))
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h none) (h (some false))) (h (some true))

namespace RealizedGridDoubling

variable {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} {Q : ∀ n, SpectralPlacementPrices F (X n)}

/-- After applying the Euclidean flat law, the realized tensor inequalities supply
all finite grid price hypotheses with the canonical binary diagonal of each space. -/
def gridPrices (G : RealizedGridDoubling H Q)
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → (Q n).diagonal S ≤ (Q n).diagonal T)
    (hs : ∀ n, IntersectingSubmodular (Q n).diagonal) : DoubledGridPrices ι X where
  place := G.place
  diagonal n := (Q n).diagonal
  wire n := (Q n).diagonal_pair
  mono := hm
  submod := hs
  upper n S hS := by
    simpa only [gridSupport_price _ S hS, sumGridTensorPrices_gridSupport H hflat S hS] using
      G.upper n _ (gridSupportDiagonal_ne_zero hS)
  private_eq n k S hS hpriv := by
    simpa only [gridSupport_price _ S hS, sumGridTensorPrices_gridSupport H hflat S hS] using
      G.private_eq n k _ (gridSupportDiagonal_ne_zero hS) (gridSupportDiagonal_private hpriv)
  joint_eq n := by
    let S := gridLabels ι n false ∪ gridLabels ι n true
    have hS : S.Nonempty := (gridLabels_nonempty ι n false).mono Finset.subset_union_left
    exact (gridSupport_price (Q n) S hS _).symm.trans
      ((G.joint_eq n).trans (sumGridTensorPrices_gridSupport H hflat S hS))

end RealizedGridDoubling
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MetricLimitPrice.lean
section

/-!
# Placement prices on a pointed metric ultralimit

For a fixed tensor, the vanishing of its price at a collapsed placement and
the finite-index transport inequality both pass to the metric ultralimit.
Every choice of bounded representatives yields the same price. The proof
uses a single ultrafilter for all finite index types and all price functions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology HyperbolicObstruction MetricLimit

universe u v
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}
variable {A : Type v} [Fintype A]

private def sectionCost (w : A → ℝ) (p q : A → Bounded U X o) (n : ℕ) : ℝ :=
  ∑ a, dist ((p a).val n) ((q a).val n) * w a

private theorem tendsto_sectionCost (w : A → ℝ) (p q : A → Bounded U X o) :
    Tendsto (sectionCost w p q) (U : Filter ℕ)
      (𝓝 (∑ a, dist (point (p a)) (point (q a)) * w a)) :=
  tendsto_finsetSum _ (fun a _ ↦ (tendsto_point_dist (p a) (q a)).mul_const (w a))

private def sectionPrice (H : (n : ℕ) → (A → X n) → ℝ) (p : A → Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n ↦ H n (fun a ↦ (p a).val n))

private theorem tendsto_sectionPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ) (𝓝 (sectionPrice H p)) := by
  let base : Bounded U X o := ⟨o, 0, by simp⟩
  let B := (∑ a, dist (point (p a)) (point base) * w a) + 1
  have hb : ∀ᶠ n in (U : Filter ℕ), sectionCost w p (fun _ ↦ base) n < B :=
    (tendsto_sectionCost w p (fun _ ↦ base)).eventually_lt_const (lt_add_one _)
  let f (n : ℕ) := H n (fun a ↦ (p a).val n)
  have hm : Metric.closedBall (0 : ℝ) B ∈ U.map f := by
    apply hb.mono
    intro n hn
    have h := hmove n (fun a ↦ (p a).val n) (fun _ ↦ o n)
    rw [hzero] at h
    exact h.trans hn.le
  obtain ⟨_, _, ht⟩ := (isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨_, ht⟩

private theorem dist_sectionPrice_le (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p q : A → Bounded U X o) :
    dist (sectionPrice H p) (sectionPrice H q) ≤ ∑ a, dist (point (p a)) (point (q a)) * w a :=
  le_of_tendsto_of_tendsto' ((tendsto_sectionPrice w H hzero hmove p).dist
    (tendsto_sectionPrice w H hzero hmove q)) (tendsto_sectionCost w p q)
    (fun n ↦ hmove n _ _)

private def representative (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

private theorem point_representative (x : Space (U := U) (X := X) (o := o)) :
    point (representative x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- The ultralimit price at a placement of points of the separated metric ultralimit. -/
def metricLimitPrice (H : (n : ℕ) → (A → X n) → ℝ)
    (q : A → Space (U := U) (X := X) (o := o)) : ℝ :=
  sectionPrice H (representative ∘ q)

/-- For any bounded representatives of the placed indices, the prices
converge to their value on the separated metric ultralimit. -/
theorem tendsto_metricLimitPrice (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (p : A → Bounded U X o) :
    Tendsto (fun n ↦ H n (fun a ↦ (p a).val n)) (U : Filter ℕ)
      (𝓝 (metricLimitPrice H (point ∘ p))) := by
  have h := dist_sectionPrice_le w H hzero hmove p (representative ∘ point ∘ p)
  simp only [Function.comp_apply, point_representative, dist_self, zero_mul, Finset.sum_const_zero,
    dist_le_zero] at h
  rw [metricLimitPrice, ← h]
  exact tendsto_sectionPrice w H hzero hmove p

/-- The weighted transport inequality and the zero price for a collapsed
placement hold on all points of the metric ultralimit. -/
theorem metricLimitPrice_spec (w : A → ℝ) (H : (n : ℕ) → (A → X n) → ℝ)
    (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a) :
    (∀ x : Space (U := U) (X := X) (o := o), metricLimitPrice H (fun _ ↦ x) = 0) ∧
    ∀ p q : A → Space (U := U) (X := X) (o := o),
      dist (metricLimitPrice H p) (metricLimitPrice H q) ≤ ∑ a, dist (p a) (q a) * w a := by
  refine ⟨fun x ↦ ?_, fun p q ↦ ?_⟩
  · apply tendsto_nhds_unique (tendsto_sectionPrice w H hzero hmove (fun _ ↦ representative x))
    exact tendsto_const_nhds.congr (fun n ↦ (hzero n _).symm)
  · simpa only [metricLimitPrice, Function.comp_apply, point_representative] using
      dist_sectionPrice_le w H hzero hmove (representative ∘ p) (representative ∘ q)

/-- Convexity along synchronized geodesics passes to the quotient prices in a
CAT(0) ultralimit. -/
theorem metricLimitPrice_jointConvex (hX : ∀ n, CATZero (X n)) (w : A → ℝ)
    (H : (n : ℕ) → (A → X n) → ℝ) (hzero : ∀ n (x : X n), H n (fun _ ↦ x) = 0)
    (hmove : ∀ n p q, dist (H n p) (H n q) ≤ ∑ a, dist (p a) (q a) * w a)
    (hconv : ∀ n p q t, t ∈ Set.Icc (0 : ℝ) 1 →
      H n (fun a ↦ CATZero.segment (hX n) (p a) (q a) t) ≤ (1-t) * H n p + t * H n q)
    (p q : A → Space (U := U) (X := X) (o := o)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    metricLimitPrice H (fun a ↦ CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t) ≤
      (1-t) * metricLimitPrice H p + t * metricLimitPrice H q := by
  let m (a : A) := MetricLimit.segment hX (representative (p a)) (representative (q a)) t
  have hm := tendsto_metricLimitPrice w H hzero hmove m
  have he (a : A) : point (m a) = CATZero.segment (MetricLimit.catZero hX) (p a) (q a) t := by
    simp only [m, point_segment hX _ _ ht, point_representative]
  rw [show point ∘ m = _ by exact funext he] at hm
  apply le_of_tendsto_of_tendsto' hm
    (((tendsto_sectionPrice w H hzero hmove (representative ∘ p)).const_mul (1-t)).add
      ((tendsto_sectionPrice w H hzero hmove (representative ∘ q)).const_mul t))
  intro n
  simpa only [Function.comp_apply, m, segment_val hX _ _ ht] using
    hconv n (fun a ↦ (representative (p a)).val n) (fun a ↦ (representative (q a)).val n) t ht

/-- A unit binary wire has price equal to the distance in the actual metric ultralimit. -/
theorem metricLimitPrice_wire (p : Fin 2 → Space (U := U) (X := X) (o := o)) :
    metricLimitPrice (fun _ q ↦ dist (q 0) (q 1)) p = dist (p 0) (p 1) := by
  have h := tendsto_point_dist (representative (p 0)) (representative (p 1))
  rw [point_representative, point_representative] at h
  exact h.limUnder_eq

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPriceLimit.lean
section

/-! # Diagonal prices in the ultralimit of the doubled grids

A placement of binary diagonal indices pays at most the sum of their displacements.
This gives a price on finite sets of points of the separated ultralimit, even when
indices with different representatives coincide in the limit. For the fixed list
of marked corners its price is exactly the price of the union of the finite grids.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open Filter HyperbolicObstruction MetricLimit
open scoped Topology Classical

section

/-- Transport of the binary diagonal, whose local dimensions are two. -/
def DiagonalTransport {Y : Type*} [MetricSpace Y] (δ : Finset Y → ℝ) : Prop :=
  ∀ (k : ℕ) (p q : Fin k → Y),
    dist (δ (Finset.univ.image p)) (δ (Finset.univ.image q)) ≤ ∑ a, dist (p a) (q a)

theorem DiagonalTransport.finite {Y A : Type*} [MetricSpace Y] [Fintype A]
    {δ : Finset Y → ℝ} (h : DiagonalTransport δ) (p q : A → Y) :
    dist (δ (Finset.univ.image p)) (δ (Finset.univ.image q)) ≤ ∑ a, dist (p a) (q a) := by
  let e := (Fintype.equivFin A).symm
  have himage (f : A → Y) : Finset.univ.image (f ∘ e) = Finset.univ.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, e.surjective.exists]
  simpa only [himage, Function.comp_apply, e.sum_comp (fun a ↦ dist (p a) (q a))] using
    h _ (p ∘ e) (q ∘ e)

/-- For a diagonal, the transport bound also follows directly from the wire
law and the inequality for intersecting sets. -/
theorem diagonalTransport_of_wire {Y : Type*} [MetricSpace Y] (δ : Finset Y → ℝ)
    (hw : ∀ x y, δ {x, y} = dist x y) (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T) : DiagonalTransport δ := by
  have hz (x : Y) : δ {x} = 0 := by simpa using hw x x
  intro k p q
  by_cases hk : Nonempty (Fin k)
  · have bound (f g : Fin k → Y) : δ (Finset.univ.image f) - δ (Finset.univ.image g) ≤
        ∑ i, dist (f i) (g i) := by
      let Q := Finset.univ.image g
      have step (T : Finset (Fin k)) :
          δ (Q ∪ T.image f) ≤ δ Q + ∑ i ∈ T, dist (f i) (g i) := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T hi ih =>
          have hsub : {g i} ⊆ Q ∪ T.image f :=
            Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          have h := intersectingSubmodular_union_increment hs hm
            (Finset.singleton_nonempty (g i)) hsub {f i}
          rw [Finset.singleton_union, hw, hz, sub_zero, dist_comm (g i)] at h
          rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
          rw [Finset.union_singleton] at h
          linarith
      have hh := hm (Finset.univ_nonempty.image f) (Finset.subset_union_right (s₁ := Q))
      linarith [step Finset.univ]
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, bound p q⟩
    have h := bound q p
    simp_rw [dist_comm (q _) (p _)] at h
    linarith
  · have : IsEmpty (Fin k) := not_nonempty_iff.mp hk
    simp

variable {U : Ultrafilter ℕ} {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

private def diagRep (x : Space (U := U) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

private theorem point_diagRep (x : Space (U := U) (o := o)) : point (diagRep x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

/-- The price of the binary diagonal on a finite set in the separated ultralimit. -/
def metricLimitDiagonal (δ : ∀ n, Finset (X n) → ℝ)
    (S : Finset (Space (U := U) (o := o))) : ℝ :=
  limUnder (U : Filter ℕ) fun n ↦ δ n (S.image fun x ↦ (diagRep x).val n)

/-- A finite list of bounded representatives computes the price on its set of limit sites. -/
theorem tendsto_metricLimitDiagonal {A : Type*} [Fintype A] [Nonempty A]
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (hm : ∀ n, DiagonalTransport (δ n)) (p : A → Bounded U X o) :
    Tendsto (fun n ↦ δ n (Finset.univ.image fun a ↦ (p a).val n)) (U : Filter ℕ)
      (𝓝 (metricLimitDiagonal δ (Finset.univ.image (point ∘ p)))) := by
  let H := fun n (x : A → X n) ↦ δ n (Finset.univ.image x)
  have hzero (n : ℕ) (x : X n) : H n (fun _ ↦ x) = 0 := by
    dsimp [H]
    rw [Finset.image_const Finset.univ_nonempty, hz]
  have hmove (n : ℕ) (x y : A → X n) :
      dist (H n x) (H n y) ≤ ∑ a, dist (x a) (y a) * 1 := by
    simpa [H] using (hm n).finite x y
  let q := diagRep ∘ point ∘ p
  have he : point ∘ q = point ∘ p := funext fun _ ↦ point_diagRep _
  have h := tendsto_metricLimitPrice (fun _ ↦ (1 : ℝ)) H hzero hmove q
  rw [he] at h
  have hq : metricLimitDiagonal δ (Finset.univ.image (point ∘ p)) =
      metricLimitPrice H (point ∘ p) := by
    simpa only [metricLimitDiagonal, Finset.image_image, H, q, Function.comp_def] using h.limUnder_eq
  rw [hq]
  exact tendsto_metricLimitPrice _ H hzero hmove p

private theorem image_subtype_univ {A B : Type*} (S : Finset A) (f : A → B) :
    Finset.univ.image (fun x : S ↦ f x.val) = S.image f := by
  ext b
  simp

private theorem tendsto_diagRep (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (hm : ∀ n, DiagonalTransport (δ n)) (S : Finset (Space (U := U) (o := o))) (hS : S.Nonempty) :
    Tendsto (fun n ↦ δ n (S.image fun x ↦ (diagRep x).val n)) (U : Filter ℕ) (𝓝 (metricLimitDiagonal δ S)) := by
  let := hS.to_subtype
  have h := tendsto_metricLimitDiagonal δ hz hm (fun x : S ↦ diagRep x.val)
  have he (n : ℕ) := image_subtype_univ S (fun x ↦ (diagRep x).val n)
  simp only [Function.comp_def, point_diagRep, he] at h
  simpa only [Finset.univ_eq_attach, Finset.attach_image_val] using h

/-- Monotonicity of diagonal prices on nonempty finite sets passes to the ultralimit. -/
theorem metricLimitDiagonal_mono (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n))
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → δ n S ≤ δ n T)
    {S T : Finset (Space (U := U) (o := o))} (hS : S.Nonempty) (hST : S ⊆ T) :
    metricLimitDiagonal δ S ≤ metricLimitDiagonal δ T := by
  apply le_of_tendsto_of_tendsto' (tendsto_diagRep δ hz ht S hS) (tendsto_diagRep δ hz ht T (hS.mono hST))
  exact fun n ↦ hm n (hS.image _) (Finset.image_subset_image hST)

/-- Intersecting submodularity also passes to the separated ultralimit. -/
theorem metricLimitDiagonal_submodular (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n))
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → δ n S ≤ δ n T)
    (hs : ∀ n, IntersectingSubmodular (δ n)) :
    IntersectingSubmodular (metricLimitDiagonal (U := U) (o := o) δ) := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto' ((tendsto_diagRep δ hz ht _ hU).add (tendsto_diagRep δ hz ht _ hI))
    ((tendsto_diagRep δ hz ht _ hA).add (tendsto_diagRep δ hz ht _ hB))
  intro n
  let f := fun x : Space (U := U) (o := o) ↦ (diagRep x).val n
  have hsub : (A ∩ B).image f ⊆ A.image f ∩ B.image f :=
    Finset.subset_inter (Finset.image_subset_image Finset.inter_subset_left)
      (Finset.image_subset_image Finset.inter_subset_right)
  have hi := hm n (hI.image f) hsub
  have hh := hs n ((hI.image f).mono hsub)
  change δ n ((A ∪ B).image f) + δ n ((A ∩ B).image f) ≤ δ n (A.image f) + δ n (B.image f)
  rw [Finset.image_union]
  linarith

namespace DoubledGridFamily

variable {ι : Type*} [Fintype ι] (G : DoubledGridFamily ι o)

/-- Private equality for a finite diagonal expressed in the doubled coordinates. -/
def HasPrivateDiagonalPrices (δ : ∀ n, Finset (X n) → ℝ) : Prop :=
  ∀ n k (T : Finset (cubeGrid ι n)) (hT : T.Nonempty),
    δ n (T.image (G.site n k)) = meanWidth (T.image Subtype.val) (hT.image _)

/-- A private page in the ultralimit has its Euclidean diagonal price on every
nonempty finite configuration of the doubled cube. -/
theorem chart_diagonal_price (hU : (U : Filter ℕ) ≤ atTop)
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n)) (hpriv : G.HasPrivateDiagonalPrices δ)
    (k : Bool) (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty)
    (hc : (S : Set _) ⊆ coordinateCube ι 2) :
    metricLimitDiagonal δ (S.image (G.chart U k)) = meanWidth S hS := by
  let := hS.to_subtype
  let a (n : ℕ) (x : S) : cubeGrid ι n := ⟨_, gridPoint_mem n x.val⟩
  let p (x : S) := G.gridSection U k x.val
  have hl := tendsto_metricLimitDiagonal δ hz ht p
  have hw := tendsto_meanWidth_image (fun x : S ↦ tendsto_gridPoint (hc x.property))
  have he (n : ℕ) : δ n (Finset.univ.image (fun x : S ↦ (p x).val n)) =
      meanWidth (Finset.univ.image (fun x : S ↦ gridPoint n x.val)) (Finset.univ_nonempty.image _) := by
    simpa only [Finset.image_image, Function.comp_def, p, gridSection, a] using
      hpriv n k (Finset.univ.image (a n)) (Finset.univ_nonempty.image _)
  have hh := tendsto_nhds_unique hl ((hw.mono_left hU).congr fun n ↦ (he n).symm)
  change metricLimitDiagonal δ (Finset.univ.image (fun x : S ↦ G.chart U k x.val)) = _ at hh
  rw [image_subtype_univ S (G.chart U k)] at hh
  simp only [Finset.univ_eq_attach, Finset.attach_image_val] at hh
  exact hh

private theorem corners_mem_grid (n : ℕ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordinateCubeCorners ι 2) : z ∈ cubeGrid ι n := by
  rw [doubled_cube_corners] at hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  exact double_corner_mem_cubeGrid n hv

private theorem width_cubeGrid_eq_corners (n : ℕ) :
    meanWidth (cubeGrid ι n) ⟨_, zero_mem_cubeGrid ι n⟩ =
      meanWidth (coordinateCubeCorners ι 2) (coordinateCubeCorners_nonempty ι 2) := by
  have hsub : coordinateCubeCorners ι 2 ⊆ cubeGrid ι n := fun _ hz ↦ corners_mem_grid n hz
  have h := meanWidth_union_of_subset_convexHull (coordinateCubeCorners_nonempty ι 2)
    (T := cubeGrid ι n) (by rw [convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)]
                            exact cubeGrid_subset ι n)
  convert! h using 1
  congr 1
  convert! (Finset.union_eq_right.mpr hsub).symm using 1
  congr! 3

private theorem image_bool_prod {A Y : Type*} [Fintype A] (f : Bool → A → Y) :
    Finset.univ.image (fun j : Bool × A ↦ f j.1 j.2) =
      Finset.univ.image (f false) ∪ Finset.univ.image (f true) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Prod.exists, Bool.exists_bool]

/-- The diagonal on the union of the outer corner sets in the two limiting
pages costs three times the width of the inner cube. The finite grid unions
are allowed to have unbounded cardinality. -/
theorem corner_union_limit_price
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n))
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → δ n S ≤ δ n T)
    (hs : ∀ n, IntersectingSubmodular (δ n))
    (hpriv : G.HasPrivateDiagonalPrices δ)
    (hfull : ∀ n, δ n (G.gridSites n false ∪ G.gridSites n true) = 3 * innerCubeWidth ι) :
    metricLimitDiagonal δ ((coordinateCubeCorners ι 2).image (G.chart U false) ∪
      (coordinateCubeCorners ι 2).image (G.chart U true)) = 3 * innerCubeWidth ι := by
  let W := coordinateCubeCorners ι 2
  have hW : W.Nonempty := coordinateCubeCorners_nonempty ι 2
  let := hW.to_subtype
  let a (n : ℕ) (z : W) : cubeGrid ι n := ⟨z.val, corners_mem_grid n z.property⟩
  let p (j : Bool × W) := G.gridSection U j.1 j.2.val
  have hfix (n : ℕ) (k : Bool) (z : W) :
      (p (k,z)).val n = G.site n k (a n z) :=
    congrArg (G.site n k) (Subtype.ext (gridPoint_eq_of_mem (corners_mem_grid n z.property)))
  have hlim := tendsto_metricLimitDiagonal δ hz ht p
  have him : Finset.univ.image (point ∘ p) =
      W.image (G.chart U false) ∪ W.image (G.chart U true) := by
    change Finset.univ.image (fun j : Bool × W ↦ G.chart U j.1 j.2.val) = _
    rw [image_bool_prod (fun k (z : W) ↦ G.chart U k z.val),
      image_subtype_univ W (G.chart U false), image_subtype_univ W (G.chart U true)]
  rw [him] at hlim
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr
  intro n
  let T := Finset.univ.image (a n)
  have hT : T.Nonempty := Finset.univ_nonempty.image _
  have ha : T.image Subtype.val = W := by
    simp only [T, Finset.image_image, Function.comp_def, a, Finset.univ_eq_attach, Finset.attach_image_val]
  let : Nonempty (cubeGrid ι n) := ⟨⟨0, zero_mem_cubeGrid ι n⟩⟩
  have he (k : Bool) : δ n (T.image (G.site n k)) = δ n (G.gridSites n k) := by
    rw [hpriv n k T hT, gridSites, hpriv n k _ Finset.univ_nonempty]
    simpa only [ha, Finset.univ_eq_attach, Finset.attach_image_val, W] using
      (width_cubeGrid_eq_corners (ι := ι) n).symm
  have hi (k : Bool) : T.image (G.site n k) ⊆ G.gridSites n k :=
    Finset.image_subset_image (Finset.subset_univ _)
  have hfinite := union_price_eq_of_eq_on_subsets (hs n) (hm n) (hT.image _) (hT.image _)
    (hi false) (hi true) (he false) (he true)
  have hj : Finset.univ.image (fun j : Bool × W ↦ (p j).val n) =
      T.image (G.site n false) ∪ T.image (G.site n true) := by
    rw [image_bool_prod (fun k (z : W) ↦ (p (k,z)).val n)]
    simp only [hfix, T, Finset.image_image, Function.comp_def]
  rw [hj, hfinite, hfull]

end DoubledGridFamily

namespace DoubledGridPrices

variable {ι : Type*} [Fintype ι] (P : DoubledGridPrices ι X)

/-- The price retained on finite sets of points in the pointed ultralimit of
the doubled configurations. -/
abbrev limitDiagonal (U : Ultrafilter ℕ) :=
  metricLimitDiagonal (U := U) (o := fun n ↦ P.place n gridCenter) P.diagonal

theorem diagonal_singleton (n : ℕ) (x : X n) : P.diagonal n {x} = 0 := by
  simpa using P.wire n x x

theorem diagonal_transport (n : ℕ) : DiagonalTransport (P.diagonal n) :=
  diagonalTransport_of_wire _ (P.wire n) (P.submod n) (P.mono n)

theorem chart_width (hU : (U : Filter ℕ) ≤ atTop) (k : Bool)
    (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty) (hc : (S : Set _) ⊆ coordinateCube ι 2) :
    P.limitDiagonal U (S.image (P.family.chart U k)) = meanWidth S hS :=
  P.family.chart_diagonal_price hU _ P.diagonal_singleton P.diagonal_transport
    P.private_grid_price k S hS hc

theorem chart_corner_union_price (U : Ultrafilter ℕ) :
    P.limitDiagonal U ((coordinateCubeCorners ι 2).image (P.family.chart U false) ∪
      (coordinateCubeCorners ι 2).image (P.family.chart U true)) = 3 * innerCubeWidth ι :=
  P.family.corner_union_limit_price _ P.diagonal_singleton P.diagonal_transport
    P.mono P.submod P.private_grid_price P.grid_union_price

/-- Equation (book-independence) for the actual limit price from the finite
doubled grids in CAT(0) spaces. -/
theorem chart_independence (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n))
    (L N : Finset (EuclideanSpace ℝ ι)) (hL : (L : Set _) ⊆ coordinateCube ι 2)
    (hN : (N : Set _) ⊆ coordinateCube ι 2) :
    let f := P.family.chart U false
    let g := P.family.chart U true
    let K := (coordinateCubeCorners ι 1).image f
    P.limitDiagonal U (K ∪ L.image f ∪ N.image g) =
      P.limitDiagonal U (K ∪ L.image f) + P.limitDiagonal U (K ∪ N.image g) - P.limitDiagonal U K :=
  doubled_cube_diagonal_independence
    (metricLimitDiagonal_submodular _ P.diagonal_singleton P.diagonal_transport P.mono P.submod)
    (fun _ _ hS hST ↦ metricLimitDiagonal_mono _ P.diagonal_singleton P.diagonal_transport P.mono hS hST)
    _ _ (P.family.charts_agree U hU hX) (P.chart_width hU false) (P.chart_width hU true)
    (P.chart_corner_union_price U) L N hL hN

end DoubledGridPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralMetricLimit.lean
section

/-! # Spectral structure on the pointed ultralimit of varying spectral spaces

Using the coordinate representatives with unit scale in the spectral blowup
construction puts spectral prices on the separated metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

private def rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

private theorem point_rep {U : Ultrafilter ℕ} (x : Space (U := U) (X := X) (o := o)) :
    point (rep x) = x := (SeparationQuotient.surjective_mk x).choose_spec

/-- All tensor prices on the actual separated ultralimit of the varying
pointed spaces `(X n, o n)`. -/
def metricLimit (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n)) :
    SpectralPlacementPrices K (Space (U := U) (X := X) (o := o)) :=
  blowupFamily P U (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun n x ↦ (rep x).val n)
    (point (⟨o, 0, by simp⟩ : Bounded U X o))
    (fun x y ↦ by simpa only [div_one, point_rep] using tendsto_point_dist (rep x) (rep y))

/-- The ultralimit prices simultaneously agree with the limits on every
bounded representative of every finite placed tensor. -/
theorem metricLimit_price_tendsto (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → Bounded U X o) :
    Tendsto (fun n ↦ (P n).price T (fun i ↦ (p i).val n)) (U : Filter ℕ)
      (𝓝 ((metricLimit U P).price T (point ∘ p))) := by
  change Tendsto _ _ (𝓝 (limUnder (U : Filter ℕ)
    (fun n ↦ (P n).price T (fun i ↦ (rep (point (p i))).val n) / 1)))
  simp only [div_one]
  exact tendsto_metricLimitPrice _ _ (fun n ↦ (P n).collapsed T) (fun n ↦ (P n).transport T) p

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralGridLimit.lean
section

/-! # The spectral diagonal on the doubled-grid ultralimit

The joint ultralimit of all placed tensor prices and the finite-set
construction for the grids give the same diagonal price on every finite set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

/-- The binary diagonal of the full spectral structure on the metric ultralimit
agrees with the representative-based finite-set price of the grids. -/
theorem metricLimit_diagonal (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n))
    (S : Finset (Space (U := U) (o := o))) :
    (metricLimit U P).diagonal S = metricLimitDiagonal (fun n ↦ (P n).diagonal) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [metricLimitDiagonal]
    exact tendsto_const_nhds.limUnder_eq.symm
  let z (i : Fin S.card) := (S.equivFin.symm i).val
  have : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hS)
  let r (i : Fin S.card) := (SeparationQuotient.surjective_mk (z i)).choose
  have hr (i) : point (r i) = z i := (SeparationQuotient.surjective_mk (z i)).choose_spec
  have hset : Finset.univ.image (point ∘ r) = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hr]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).prop
    · intro hx
      exact ⟨S.equivFin ⟨x,hx⟩, by simp [z]⟩
  have hd := tendsto_metricLimitDiagonal (fun n ↦ (P n).diagonal)
    (fun n ↦ (P n).diagonal_singleton) (fun n _ p q ↦ (P n).diagonal_transport p q) r
  have hp := metricLimit_price_tendsto U P (Raw.diagonal (Fin S.card) K (Fin 2)) r
  simp only [price_binaryDiagonal_eq, hset] at hp hd
  exact tendsto_nhds_unique hp hd

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MidpointTower/GeodesicExtensionUnion.lean
section

/-! # The increasing union of finite spectral extensions

Each stage embeds into a single pointed ultralimit by following the site
through all later stages. The union of these images is closed under taking
midpoints and inherits every tensor price from the ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace MidpointTower

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor

variable {K : Type*} [Field K] (T : MidpointTower K)

private def push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) : (T.stage m).carrier :=
  Nat.leRecOn (C := fun i ↦ (T.stage i).carrier) h (fun {i} ↦ (T.step i).map) x

private theorem push_trans {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (x : (T.stage n).carrier) :
    T.push (h.trans h') x = T.push h' (T.push h x) :=
  Nat.leRecOn_trans (C := fun i ↦ (T.stage i).carrier) h h' x

private def pushEmbedding {n m : ℕ} (h : n ≤ m) :
    PriceEmbedding (T.stage n).prices (T.stage m).prices where
  map := T.push h
  isometry := by
    induction m, h using Nat.le_induction with
    | base =>
      apply Isometry.of_dist_eq
      intro x y
      simp only [push, Nat.leRecOn_self]
    | succ m h ih =>
      apply Isometry.of_dist_eq
      intro x y
      simpa only [push, Nat.leRecOn_succ h, (T.step m).isometry.dist_eq] using ih.dist_eq x y
  price := by
    intro I _ R p
    induction m, h using Nat.le_induction with
    | base => simp [push, Function.comp_def, Nat.leRecOn_self]
    | succ m h ih =>
      rw [← ih, ← (T.step m).price R (T.push h ∘ p)]
      simp only [push, Function.comp_def, Nat.leRecOn_succ h]

variable (o : (T.stage 0).carrier)

private abbrev basepoint (n : ℕ) := T.push (Nat.zero_le n) o

private abbrev tailU := Ultrafilter.of (atTop : Filter ℕ)

private def sectionAt (n : ℕ) (x : (T.stage n).carrier) :
    Bounded tailU (fun i ↦ (T.stage i).carrier) (T.basepoint o) where
  val k := if h : n ≤ k then T.push h x else T.basepoint o k
  bound := by
    refine ⟨dist (T.basepoint o n) x, fun k ↦ ?_⟩
    split_ifs with h
    · change dist (T.push (Nat.zero_le k) o) _ ≤ _
      rw [T.push_trans (Nat.zero_le n) h]
      exact ((T.pushEmbedding h).isometry.dist_eq _ _).le
    · simp [dist_nonneg]

private abbrev ambient := Space (U := tailU) (X := fun i ↦ (T.stage i).carrier) (o := T.basepoint o)

private abbrev prices : SpectralPlacementPrices K (T.ambient o) :=
  SpectralPlacementPrices.metricLimit tailU (fun n ↦ (T.stage n).prices)

private def embed (n : ℕ) : PriceEmbedding (T.stage n).prices (T.prices o) where
  map x := point (T.sectionAt o n x)
  isometry := by
    apply Isometry.of_dist_eq
    intro x y
    apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o n x) (T.sectionAt o n y))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    simpa only [sectionAt, dite_eq_left hk, pushEmbedding] using ((T.pushEmbedding hk).isometry.dist_eq x y).symm
  price := by
    intro I _ R p
    apply tendsto_nhds_unique (SpectralPlacementPrices.metricLimit_price_tendsto tailU
      (fun k ↦ (T.stage k).prices) R (T.sectionAt o n ∘ p))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop n)] with k hk
    exact (by simpa only [Function.comp_def, sectionAt, dite_eq_left hk, pushEmbedding] using
      ((T.pushEmbedding hk).price R p).symm)

private theorem embed_push {n m : ℕ} (h : n ≤ m) (x : (T.stage n).carrier) :
    (T.embed o m).map (T.push h x) = (T.embed o n).map x := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_point_dist (T.sectionAt o m (T.push h x)) (T.sectionAt o n x))
  apply tendsto_const_nhds.congr'
  filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop m)] with k hk
  simp only [sectionAt, dite_eq_left hk, dite_eq_left (h.trans hk), T.push_trans h hk, dist_self]

/-- The union of the finite stages is a metric spectral space with exact
midpoints, preserving the placement prices of the first stage. -/
theorem exists_midpoint_union (o : (T.stage 0).carrier) :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X),
      Nonempty (PriceEmbedding (T.stage 0).prices P) ∧
      ∀ a b : X, ∃ m, IsWireMidpoint a b m := by
  classical
  let S : Set (T.ambient o) := ⋃ n, Set.range (T.embed o n).map
  let ι (n : ℕ) (x : (T.stage n).carrier) : S :=
    ⟨(T.embed o n).map x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩
  let P := (T.prices o).pullback (Subtype.val : S → _) isometry_subtype_coe
  let f : PriceEmbedding (T.stage 0).prices P := {
    map := ι 0
    isometry := (T.embed o 0).isometry
    price := (T.embed o 0).price }
  refine ⟨S, inferInstance, P, ⟨f⟩, ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, y, rfl⟩ := Set.mem_iUnion.mp hb
  let k := max i j
  let u := T.push (le_max_left i j) x
  let v := T.push (le_max_right i j) y
  obtain ⟨m, hm⟩ := T.midpoint k u v
  refine ⟨ι (k+1) m, ?_⟩
  change IsWireMidpoint ((T.embed o i).map x) ((T.embed o j).map y) ((T.embed o (k+1)).map m)
  have eqstep (w : (T.stage k).carrier) :
      (T.embed o (k+1)).map ((T.step k).map w) = (T.embed o k).map w := by
    simpa only [push, Nat.leRecOn_succ'] using T.embed_push o (Nat.le_succ k) w
  have h := hm.map (T.embed o (k+1)).isometry
  rw [eqstep, eqstep] at h
  dsimp only [u, v, k] at h
  rwa [T.embed_push, T.embed_push] at h

end MidpointTower

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MetricLimitComplete.lean
section

/-! # Completeness of the countable pointed ultralimit

A Cauchy sequence in a cofinal ultralimit converges by following increasingly
long finite lists of representatives on an ultrafilter-large set of indices.
The factor spaces need only be metric spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction MetricLimit

/-- The separated metric ultralimit along any ultrafilter on the naturals
finer than the tail filter is complete. -/
theorem completeSpace_metricLimit {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n} :
    CompleteSpace (Space (U := U) (X := X) (o := o)) := by
  classical
  let b (j : ℕ) : ℝ := 1 / (j + 1)
  have hb (j : ℕ) : 0 < b j := by dsimp [b]; positivity
  apply Metric.complete_of_convergent_controlled_sequences b hb
  intro q hq
  choose r hr using fun j ↦ SeparationQuotient.surjective_mk (q j)
  have hd (i j : ℕ) (hij : i ≤ j) :
      ∀ᶠ n in (U : Filter ℕ), dist ((r i).val n) ((r j).val n) ≤ 2 * b i := by
    have h := tendsto_point_dist (r i) (r j)
    change Tendsto _ _ (𝓝 (dist (SeparationQuotient.mk (r i)) (SeparationQuotient.mk (r j)))) at h
    rw [hr, hr] at h
    exact (h.eventually_lt_const (by linarith [hq i i j le_rfl hij, hb i])).mono
      (fun _ ↦ le_of_lt)
  let Good (n k : ℕ) : Prop := ∀ i ∈ Finset.range (k+1), ∀ j ∈ Finset.range (k+1),
    i ≤ j → dist ((r i).val n) ((r j).val n) ≤ 2 * b i
  have hevent (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), Good n k := by
    apply (Finset.eventually_all _).2
    intro i _
    apply (Finset.eventually_all _).2
    intro j _
    by_cases hij : i ≤ j
    · exact (hd i j hij).mono (fun _ hn _ ↦ hn)
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  let diag (n : ℕ) := Nat.findGreatest (Good n) n
  have hg (n : ℕ) : Good n (diag n) := by
    apply Nat.findGreatest_spec (Nat.zero_le _)
    simp [Good, mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (hb 0).le]
  have hdiag (i : ℕ) : ∀ᶠ n in (U : Filter ℕ), i ≤ diag n := by
    filter_upwards [hU (eventually_ge_atTop i), hevent i] with n hin hgood
    exact Nat.le_findGreatest hin hgood
  obtain ⟨R, hR⟩ := (r 0).bound
  let x : Bounded U X o := ⟨fun n ↦ (r (diag n)).val n, R + 2 * b 0, fun n ↦
    (dist_triangle _ ((r 0).val n) _).trans (add_le_add (hR n)
      (hg n 0 (by simp) (diag n) (by simp) (Nat.zero_le _)))⟩
  have hclose (i : ℕ) : dist (q i) (point x) ≤ 2 * b i := by
    rw [← hr i]
    apply le_of_tendsto (tendsto_point_dist (r i) x)
    filter_upwards [hdiag i] with n hn
    exact hg n i (Finset.mem_range.mpr (by omega)) (diag n) (by simp) hn
  refine ⟨point x, Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)⟩
  have hlim : Tendsto (fun n ↦ 2 * b n) atTop (𝓝 0) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact (hlim.eventually_lt_const hε).mono (fun i hi ↦ (hclose i).trans_lt hi)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GeodesicExtensionUltrapower.lean
section

/-! # A complete geodesic extension of a spectral space with exact midpoints

Constant sequences preserve every finite placement price in the metric ultrapower.
Choosing midpoints coordinatewise gives exact midpoints in that complete space.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

open Filter Topology HyperbolicObstruction MetricLimit

universe u
variable {X : Type u} [MetricSpace X]

private theorem metricLimit_has_midpoints (U : Ultrafilter ℕ) (o : X)
    (hm : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∀ a b : Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o), ∃ m, IsWireMidpoint a b m := by
  intro a b
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  choose v hv using fun n ↦ hm (a.val n) (b.val n)
  obtain ⟨R, hR⟩ := a.bound
  obtain ⟨D, hD⟩ := bounded_dist a b
  let m : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨v, R + D / 2, fun n ↦ by
    have ht := dist_triangle o (a.val n) (v n)
    rw [(hv n).1] at ht
    linarith [hR n, (hD n).2]⟩
  refine ⟨point m, ?_, ?_⟩
  · apply tendsto_nhds_unique (tendsto_point_dist a m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).1.symm
  · apply tendsto_nhds_unique (tendsto_point_dist b m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).2.symm

/-- A complete geodesic spectral space containing a price-preserving isometric copy
of a pointed spectral space with exact midpoints. -/
theorem exists_complete_geodesic_price_extension {K : Type*} [Field K]
    (P : SpectralPlacementPrices K X) (o : X) (hmid : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let Y := Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o)
  let c (x : X) : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨fun _ ↦ x, dist o x, fun _ ↦ le_rfl⟩
  let Q : SpectralPlacementPrices K Y := SpectralPlacementPrices.metricLimit U (fun _ ↦ P)
  let f : PriceEmbedding P Q := {
    map := point ∘ c
    isometry := Isometry.of_dist_eq fun x y ↦ tendsto_nhds_unique
      (tendsto_point_dist (c x) (c y)) tendsto_const_nhds
    price := fun T p ↦ tendsto_nhds_unique
      (SpectralPlacementPrices.metricLimit_price_tendsto U (fun _ ↦ P) T (c ∘ p)) tendsto_const_nhds }
  let : CompleteSpace Y := completeSpace_metricLimit (Ultrafilter.of_le atTop)
  choose mid h using metricLimit_has_midpoints U o hmid
  refine ⟨Y, inferInstance, Q, ⟨f⟩, inferInstance, isGeodesic_of_exactMidpoints mid ?_⟩
  exact fun a b ↦ ⟨(h a b).1, (dist_comm _ _).trans (h a b).2⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
