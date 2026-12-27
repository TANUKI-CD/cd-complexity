-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.Book.BookFacetPrice
import OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionUltrapower
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
import OAI.LinearAlgebra.SpectralBooks.GridPlacementSum

-- OAI/LinearAlgebra/SpectralBooks/Book/BookTangentMarginal.lean
section

/-!
# The contracted configurations in the tangent hull

The original points at fraction `hM` toward the corners and toward `x` have
bounded representatives in the rescaled ultralimit. The flat law on the
Euclidean hull computes the two limits of their diagonal prices, before and
after adjoining the point displaced by `he`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology RealInnerProductSpace Classical

private theorem image_univ_subtype {U V : Type*} (T : Finset U) (f : U → V) :
    (Finset.univ.image fun p : T ↦ f p.val) = T.image f := by
  ext v
  simp

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace (Lift E)]

/-- The contraction of the occupied center, all corners, and the opposite
point realizes the width increment in `eq:book-marginal`. The flat-law
hypothesis applies to finite configurations in isometrically embedded
Euclidean apex hulls of the limiting price. -/
theorem tendsto_contractedSites_widthIncrement (hX : CATZero X) (ω : Ultrafilter ℕ)
    (hω : (ω : Filter ℕ) ≤ atTop) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X) (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y)
    (C : Finset E) (hC : (C : Set E) ⊆ U) (e : E) {M : ℝ} (hM : 0 ≤ M)
    (δ : Finset X → ℝ) (hz : ∀ p, δ {p} = 0) (hmove : DiagonalTransport δ)
    (hflat : ∀ (a : E) (H : ℝ) (F : flatApexHull a H → Blowup ω hs (φ y)), Isometry F →
      ∀ (V : Finset (flatApexHull a H)) (hV : V.Nonempty),
      blowupDiagonal ω hs (φ y) δ (V.image F) = meanWidth (V.image Subtype.val) (hV.image _)) :
    let S := insert (liftedDirection g (dist (φ y) x)) (centeredCorners C y)
    Tendsto (fun n ↦
      let A := contractedSites (CATZero.segment hX) (φ y) (oldConfiguration φ x C y) (s n * M)
      (δ (insert (φ (y + s n • e)) A) - δ A) / s n) (ω : Filter ℕ)
      (𝓝 (widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M)) := by
  let Xy := liftedDirection g (dist (φ y) x)
  let A := M • Xy
  let B := flatApexHull A.fst A.snd
  let apex : B := ⟨A, flatApexHull_apex_mem _ _⟩
  let base (v : E) : B := ⟨horizontal v, flatApexHull_base_mem _ _ _⟩
  let ray := raySection (φ := φ) (y := y) ω hs hX x hM
  let page := pageSection ω hs hφ hy
  obtain ⟨F, hF, hbase, hapex⟩ := exists_tangentHull_isometry ω hs hφ hy hX x hM hω h₀ hg
  let Pair := BlowupSection ω hs (φ y) × B
  let horizontalPair (v : E) : Pair := (page v, base v)
  let rayPair : Pair := (ray, apex)
  let R : Finset Pair := insert rayPair (insert (horizontalPair 0)
    (C.image (fun z ↦ horizontalPair (M • (z - y)))))
  let S := insert Xy (centeredCorners C y)
  let raw (n : ℕ) (p : Pair) := (p.1.val n).val
  let coords (p : Pair) : Lift E := p.2.val
  have paired (p : Pair) (hp : p ∈ insert (horizontalPair e) R) : MetricLimit.point p.1 = F p.2 := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (hbase e).symm
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hapex.symm
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (hbase 0).symm
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hbase _).symm
  have limit (T : Finset Pair) (hT : T.Nonempty) (hsub : T ⊆ insert (horizontalPair e) R) :
      Tendsto (fun n ↦ δ (T.image (raw n)) / s n) (ω : Filter ℕ)
        (𝓝 (meanWidth (T.image coords) (hT.image _))) := by
    let := hT.to_subtype
    let z (p : T) := p.val.1
    have hc := tendsto_blowupDiagonal ω hs (φ y) δ hz hmove.finite z
    have hl : (Finset.univ.image fun p : T ↦ MetricLimit.point (z p)) = (T.image Prod.snd).image F := by
      rw [Finset.image_image, ← image_univ_subtype T (F ∘ Prod.snd)]
      exact Finset.image_congr fun p _ ↦ paired p.val (hsub p.prop)
    rw [hl, hflat _ _ F hF _ (hT.image Prod.snd)] at hc
    have heval (n : ℕ) :
        Finset.univ.image (fun i ↦ ((z i).val n).val) = T.image (raw n) :=
      image_univ_subtype T (raw n)
    simpa only [heval, Finset.image_image, Function.comp_def, coords] using hc
  have hnR : R.Nonempty := Finset.insert_nonempty _ _
  let Cₙ (n : ℕ) := contractedSites (CATZero.segment hX) (φ y) (oldConfiguration φ x C y) (s n * M)
  have rawEq : ∀ᶠ n in atTop, R.image (raw n) = Cₙ n := by
    have hscale : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by simpa using h₀.mul_const M
    filter_upwards [eventually_raySection (φ := φ) (y := y) ω hs hX x hM h₀,
      eventually_pageSection ω hs hφ hy h₀ (0 : E),
      (C.eventually_all).mpr (fun z hz ↦ eventually_pageSection_segment ω hs hφ hy hX
        hM h₀ (hC hz)), hscale.eventually_lt_const zero_lt_one] with n hr hc hz hn
    have hself : CATZero.segment hX (φ y) (φ y) (s n * M) = φ y :=
      dist_eq_zero.mp (by rw [dist_comm, CATZero.segment_left hX _ _
        ⟨mul_nonneg (hs n).le hM, hn.le⟩, dist_self, mul_zero])
    simp only [raw, R, Cₙ, contractedSites, oldConfiguration, Finset.image_insert,
      Finset.image_image, Function.comp_def, rayPair, horizontalPair, ray, page, hr, hc,
      smul_zero, add_zero, hself]
    rw [Finset.image_congr hz]
    simp [Finset.insert_comm]
  have Rcoords : R.image coords = S.image (M • ·) := by
    simp only [coords, R, S, Finset.image_insert, Finset.image_image, Function.comp_def,
      centeredCorners, horizontalPair, rayPair, base, apex, A, smul_zero]
    have hzero : horizontal (0 : E) = 0 := rfl
    have hsm (z : E) : horizontal (M • z) = M • horizontal z := by
      apply (WithLp.equiv 2 _).injective
      exact Prod.ext rfl (by simp [horizontal])
    simp only [hzero, hsm]
  have rc := limit R hnR (Finset.subset_insert (horizontalPair e) R)
  have re := limit (insert (horizontalPair e) R) (Finset.insert_nonempty _ _) (Finset.Subset.refl _)
  have he : (insert (horizontalPair e) R).image coords = insert (horizontal e) (S.image (M • ·)) := by
    rw [Finset.image_insert, Rcoords]
  simp only [he, Rcoords] at rc re
  have hwidth : meanWidth (insert (horizontal e) (S.image (M • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (M • ·)) ((Finset.insert_nonempty _ _).image _) =
      widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M := by
    unfold widthIncrement
    congr!
  have hw := re.sub rc
  rw [hwidth] at hw
  apply hw.congr'
  filter_upwards [hω rawEq, hω (eventually_pageSection ω hs hφ hy h₀ e)] with n hr hpe
  simp only [Finset.image_insert, hr, raw, horizontalPair, page, hpe, Cₙ, sub_div]

/-- The contracted limit for the actual spectral-space diagonal follows from
the flat law on convex Euclidean hulls over the same field. -/
theorem spectral_contractedSites_widthIncrement {K : Type*} [Field K] (P : SpectralPlacementPrices K X)
    (hX : CATZero X) (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    {U : Set E} {φ : E → X} (hφ : ∀ u ∈ U, ∀ z ∈ U, dist (φ u) (φ z) = dist u z)
    {y g : E} (hy : U ∈ 𝓝 y) (x : X) (hg : HasGradientAt (fun u ↦ dist (φ u) x) g y)
    (C : Finset E) (hC : (C : Set E) ⊆ U) (e : E) {M : ℝ} (hM : 0 ≤ M)
    (hflat : ∀ (a : E) (H : ℝ) (Q : SpectralPlacementPrices K (flatApexHull a H))
      (T : Finset (flatApexHull a H)) (hT : T.Nonempty),
      Q.diagonal T = meanWidth (T.image Subtype.val) (hT.image _)) :
    let S := insert (liftedDirection g (dist (φ y) x)) (centeredCorners C y)
    Tendsto (fun n ↦
      let A := contractedSites (CATZero.segment hX) (φ y) (oldConfiguration φ x C y) (s n * M)
      (P.diagonal (insert (φ (y + s n • e)) A) - P.diagonal A) / s n) (ω : Filter ℕ)
      (𝓝 (widthIncrement S (Finset.insert_nonempty _ _) (horizontal e) M)) := by
  apply tendsto_contractedSites_widthIncrement hX ω hω hs h₀ hφ hy x hg C hC e hM
    P.diagonal P.diagonal_singleton (fun _ ↦ P.diagonal_transport)
  intro a H F hF V hV
  rw [blowupDiagonal_spectralPrices _ _ _ _ _ (hV.image F),
    ← SpectralPlacementPrices.diagonal_pullback _ F hF]
  exact hflat a H _ V hV

/-- On an isometrically embedded Euclidean hull, the field's spectral diagonal
has its normalized width over every field. Geodesic convexity is inherited
from the original price before rescaling. -/
theorem blowupDiagonal_flatApexHull {X E K : Type} [Field K] [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (Lift E)] [BorelSpace (Lift E)]
    (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)
    (a : E) (H : ℝ) (F : flatApexHull a H → Blowup ω hs o) (hF : Isometry F)
    (V : Finset (flatApexHull a H)) (hV : V.Nonempty) :
    blowupDiagonal ω hs o P.diagonal (V.image F) = meanWidth (V.image Subtype.val) (hV.image _) := by
  let Q := blowupSpectralPrices ω hs o P
  let hB := blowup_catZero hX ω hs o
  have hQ : Q.JointlyConvexDiagonal hB := fun x y t ht ↦
    blowupSpectralPrices_jointConvex ω hs o P hX _ hjoint x y ht
  let C := flatApexHull a H
  let f (v : Lift E) := if h : v ∈ C then F ⟨v, h⟩ else F ⟨_, flatApexHull_apex_mem a H⟩
  have hf (v : C) : f v.val = F v := dite_eq_left v.prop
  have hd (v : Lift E) (hv : v ∈ C) (w : Lift E) (hw : w ∈ C) :
      dist (f v) (f w) = dist v w := by
    rw [hf ⟨v,hv⟩, hf ⟨w,hw⟩, hF.dist_eq]; rfl
  have hVC : (↑(V.image Subtype.val) : Set (Lift E)) ⊆ C := by
    rintro _ hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    exact v.prop
  rw [blowupDiagonal_spectralPrices _ _ _ _ _ (hV.image F)]
  have h := Q.flatDiagonalLaw_chart hB hQ (convex_convexHull _ _) hd
    (V.image Subtype.val) (hV.image _) hVC
  simpa only [Finset.image_image, Function.comp_def, hf] using h

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book/BookOutward.lean
section

/-! # The outward sphere comparison from the doubled cubes

The equalities on the corner diagonals give independence. The tangent
construction and the flat law on its Euclidean hull compute the contracted
price limits required for the opposite-page distance function.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Book

open HyperbolicObstruction Filter Set
open scoped Topology Classical

/-- The flat diagonal law for finite placements on the Euclidean hull of the
tangent flat and the opposite-page apex. -/
def TangentHullWidth (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace (Lift V)] [MetricSpace X]
    (δ : Finset X → ℝ) (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (p : X) : Prop :=
  ∀ (a : V) (H : ℝ) (F : flatApexHull a H → Blowup ω hs p), Isometry F →
    ∀ (T : Finset (flatApexHull a H)) (hT : T.Nonempty),
      blowupDiagonal ω hs p δ (T.image F) = meanWidth (T.image Subtype.val) (hT.image _)

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 600000 in
/-- The outward comparison for an opposite point of a doubled chart.
The flat diagonal law is used on the two original cubes and on the isometric
Euclidean apex hulls at points of the second cube. -/
theorem facetOutwardComparison_of_doubled_cube_prices
    (δ : Finset X → ℝ) (hX : CATZero X) (b c : E → X) (i : ι) (v₀ : LiftSphere E)
    (hsub : IntersectingSubmodular δ)
    (hmono : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hpair : ∀ u v : X, δ {u, v} = dist u v) (hmove : DiagonalTransport δ)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hflatb : ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image b) = meanWidth T hT)
    (hflatc : ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ coordinateCube ι 2 →
      δ (T.image c) = meanWidth T hT)
    (hboth : δ ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    (hflatTangent : ∀ y ∈ interior (coordinateCube ι 2), 1 < y i →
      TangentHullWidth E X δ ω hs (c y))
    {z : E} (hz : z ∈ coordinateCube ι 2) :
    FacetOutwardComparison (widthSphereMeasure v₀) i (fun w => dist (c w) (b z)) := by
  have hs' : Tendsto s (ω : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀.mono_left hω, Eventually.of_forall hs⟩
  have hcorn : (coordinateCubeCorners ι 1 : Set E) ⊆ coordinateCube ι 2 := by
    refine Subset.trans ?_ (coordinateCube_one_subset_interior_two.trans interior_subset)
    rw [← convexHull_coordinateCubeCorners (ι := ι) (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  apply facetOutwardComparison_of_contracted_prices δ (CATZero.segment hX) c (b z) i v₀ hsub
    hmono (price_insert_catZero_segment hX hsub hmono hpair) hflatc
    (δ (insert (b z) ((coordinateCubeCorners ι 1).image b)) - δ ((coordinateCubeCorners ι 1).image b))
    (fun _ hCT hT => opposite_tip_price_of_corner_prices hsub hmono b c hbc hflatb hflatc hboth hz hCT hT)
    s hs'
  intro y hy hyi _ hdiff M hM
  have hl := tendsto_contractedSites_widthIncrement hX ω hω hs h₀ hc
    (mem_interior_iff_mem_nhds.mp hy) (b z) hdiff.hasGradientAt
    (coordinateCubeCorners ι 1) hcorn (EuclideanSpace.single i (1 : ℝ)) hM.le δ
    (fun p => by simpa using hpair p p) hmove (hflatTangent y hy hyi)
  dsimp only at hl ⊢
  convert hl using 2
  congr!

end Book

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralBookOutward.lean
section

/-!
# Outward comparison for spectral placement prices

We specialize the two-cube calculation to actual prices in a field. The
geometric price input of Proposition `prop:plane` is joint convexity.
The flat law for the charts and the tangent hulls follows from it.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open HyperbolicObstruction Filter Set Book
open scoped Topology Classical

variable {K X ι : Type} [Field K] [MetricSpace X] [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 500000 in
/-- The outward comparison in the proof of the book theorem, for a spectral
space over any field. The outer corners have the price supplied by doubling. -/
theorem spectral_facetOutwardComparison
    (P : SpectralPlacementPrices K X) (hX : CATZero X) (hjoint : P.JointlyConvexDiagonal hX)
    (b c : E → X) (i : ι) (v₀ : LiftSphere E)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hboth : P.diagonal ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (h₀ : Tendsto s atTop (𝓝 0))
    {z : E} (hz : z ∈ coordinateCube ι 2) :
    FacetOutwardComparison (widthSphereMeasure v₀) i (fun w => dist (c w) (b z)) := by
  let C := coordinateCube ι 2
  have hC : Convex ℝ C := convex_coordinateCube (by norm_num)
  have flat (e : E → X) (he : ∀ u ∈ C, ∀ v ∈ C, dist (e u) (e v) = dist u v) :
      ∀ (T : Finset E) (hT : T.Nonempty), (T : Set E) ⊆ C →
        P.diagonal (T.image e) = meanWidth T hT := by
    exact P.flatDiagonalLaw_chart hX hjoint hC he
  apply facetOutwardComparison_of_doubled_cube_prices P.diagonal hX b c i v₀ P.intersectingSubmodular
    (fun _ _ _ h => P.diagonal_mono h) P.diagonal_pair (fun _ => P.diagonal_transport)
    hc hbc (flat b hb) (flat c hc) hboth ω hω s hs h₀ _ hz
  intro y _ _ a H F hF T hT
  exact blowupDiagonal_flatApexHull P hX hjoint ω hs (c y) a H F hF T hT

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridSpectralLimit.lean
section

/-! # The two doubled cubes with their spectral prices

The placements selected on the finite grids induce two isometric cube charts
in the pointed ultralimit, with mean-width prices on each chart and price
three times the inner cube width on their combined outer corners.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Filter Set HyperbolicObstruction
open scoped Topology Classical

section

variable {F ι Y : Type} [Field F] [Fintype ι] [MetricSpace Y]

/-- The two cube charts used in the slab comparison, with the canonical
binary diagonal of the ambient spectral space. -/
structure SpectralCubeCharts (ι : Type) [Fintype ι] (P : SpectralPlacementPrices F Y) where
  chart : Bool → EuclideanSpace ℝ ι → Y
  dist_eq : ∀ k, ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2,
    dist (chart k x) (chart k y) = dist x y
  agree : (coordinateCube ι 1).EqOn (chart false) (chart true)
  width : ∀ k (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
    (S : Set _) ⊆ coordinateCube ι 2 → P.diagonal (S.image (chart k)) = meanWidth S hS
  corner_union : P.diagonal ((coordinateCubeCorners ι 2).image (chart false) ∪
    (coordinateCubeCorners ι 2).image (chart true)) = 3 * innerCubeWidth ι

namespace SpectralCubeCharts

variable {P : SpectralPlacementPrices F Y} (C : SpectralCubeCharts ι P)

/-- The diagonal independence equation in the actual ambient spectral space. -/
theorem independence (L N : Finset (EuclideanSpace ℝ ι))
    (hL : (L : Set _) ⊆ coordinateCube ι 2) (hN : (N : Set _) ⊆ coordinateCube ι 2) :
    let K := (coordinateCubeCorners ι 1).image (C.chart false)
    P.diagonal (K ∪ L.image (C.chart false) ∪ N.image (C.chart true)) =
      P.diagonal (K ∪ L.image (C.chart false)) + P.diagonal (K ∪ N.image (C.chart true)) -
      P.diagonal K :=
  doubled_cube_diagonal_independence P.intersectingSubmodular (fun _ _ _ h ↦ P.diagonal_mono h)
    _ _ C.agree (C.width false) (C.width true) C.corner_union L N hL hN

end SpectralCubeCharts

variable {X : ℕ → Type} [∀ n, MetricSpace (X n)]

/-- Joint convexity of the binary-diagonal tensor passes to the full spectral
structure of the pointed metric ultralimit. -/
theorem SpectralPlacementPrices.metricLimit_jointlyConvexDiagonal
    (U : Ultrafilter ℕ) (Q : ∀ n, SpectralPlacementPrices F (X n)) {o : ∀ n, X n}
    (hX : ∀ n, CATZero (X n)) (hQ : ∀ n, (Q n).JointlyConvexDiagonal (hX n)) :
    (metricLimit (o := o) U Q).JointlyConvexDiagonal (MetricLimit.catZero hX) := by
  intro I _ _ p q t ht
  let D := SiteTensor.Raw.diagonal I F (Fin 2)
  have eq (v : I → MetricLimit.Space (U := U) (o := o)) :
      (metricLimit U Q).price D v = metricLimitPrice (fun n ↦ (Q n).price D) v := by
    choose r hr using fun i ↦ SeparationQuotient.surjective_mk (v i)
    have he : MetricLimit.point ∘ r = v := funext hr
    rw [← he]
    exact tendsto_nhds_unique (metricLimit_price_tendsto U Q D r)
      (tendsto_metricLimitPrice _ _ (fun n ↦ (Q n).collapsed D) (fun n ↦ (Q n).transport D) r)
  change (metricLimit U Q).price D _ ≤ (1 - t) * (metricLimit U Q).price D p +
    t * (metricLimit U Q).price D q
  simpa only [eq] using! (metricLimitPrice_jointConvex hX _ (fun n ↦ (Q n).price D)
    (fun n ↦ (Q n).collapsed D) (fun n ↦ (Q n).transport D) (fun n ↦ hQ n) p q ht)

namespace RealizedGridDoubling

variable {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} {Q : ∀ n, SpectralPlacementPrices F (X n)}

/-- The realized finite doubling yields the two cube charts inside the
spectral ultralimit of the very same finite configurations. -/
def spectralCubeCharts (G : RealizedGridDoubling H Q)
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n)) :
    SpectralCubeCharts ι (SpectralPlacementPrices.metricLimit (o := fun n ↦ G.place n gridCenter) U Q) := by
  let P := G.gridPrices hflat (fun n _ _ _ h ↦ (Q n).diagonal_mono h) (fun n ↦ (Q n).intersectingSubmodular)
  exact {
    chart := P.family.chart U
    dist_eq := fun k _ hx _ hy ↦ P.family.chart_dist U hU k hx hy
    agree := P.family.charts_agree U hU hX
    width := fun k S hS hc ↦ (SpectralPlacementPrices.metricLimit_diagonal U Q _).trans
      (P.chart_width hU k S hS hc)
    corner_union := (SpectralPlacementPrices.metricLimit_diagonal U Q _).trans
      (P.chart_corner_union_price U) }

end RealizedGridDoubling
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridCubeConstruction.lean
section

/-! # Construction of the two doubled spectral cubes

Starting from Euclidean flat prices, extend each finite configuration selected
by doubling to a CAT(0) spectral space. Their pointed ultralimit contains both
charts and retains joint diagonal convexity and all marked corner prices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter HyperbolicObstruction

section

variable {F ι : Type} [Field F] [Fintype ι] [Nonempty ι]

/-- The doubled cube charts with their common inner cube and mixed outer
corner price, in a CAT(0) spectral space over the original field. -/
theorem exists_spectralCubeCharts_of_flat (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (extendPrice : ∀ (A : FinitePriceSpace F), Nonempty A.carrier →
      ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y),
        CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q))
    (hjoint : ∀ {Y : Type} [MetricSpace Y] (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY) :
    ∃ (Y : Type) (_ : MetricSpace Y) (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY ∧ Nonempty (SpectralCubeCharts ι P) := by
  obtain ⟨X, m, Q, hX, ⟨G⟩⟩ := exists_catZero_realizedGridDoubling H hflat extendPrice
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let o n := G.place n gridCenter
  let P := SpectralPlacementPrices.metricLimit (o := o) U Q
  refine ⟨MetricLimit.Space (U := U) (o := o), inferInstance, P, MetricLimit.catZero hX, ?_, ?_⟩
  · exact SpectralPlacementPrices.metricLimit_jointlyConvexDiagonal U Q hX (fun n ↦ hjoint (Q n) (hX n))
  · exact ⟨G.spectralCubeCharts hflat U (Ultrafilter.of_le _) hX⟩

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridCubeExtension.lean
section

/-! # The geometric hypotheses for opening two cubes

A finite midpoint extension suffices for the complete geodesic enlargement.
When all complete geodesic spectral spaces are CAT(0), this gives the two
charts, and joint convexity gives the flat-law hypothesis of the construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction
section

/-- Real inner product spaces satisfy the squared-distance CAT(0) comparison with equality. -/
theorem innerProductSpace_catZero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : CATZero E := by
  intro a b
  refine ⟨AffineMap.lineMap a b, ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩, fun z t ht ↦ ?_⟩
  · rw [dist_lineMap_lineMap, Real.dist_eq]
  · rw [dist_comm z, euclidean_dist_lineMap_sq a b z ht, dist_comm a z, dist_comm b z]

/-- The CAT(0) enlargement required for the finite grids follows from exact finite
midpoint insertion and the CAT(0) property for complete geodesic spectral spaces. -/
theorem HasFiniteMidpointExtensions.exists_catZero_extension {F : Type*} [Field F]
    (h : HasFiniteMidpointExtensions F)
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], SpectralPlacementPrices F Y → IsGeodesic Y → CATZero Y)
    (A : FinitePriceSpace F) (hne : Nonempty A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y), CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q) := by
  obtain ⟨Y, m, Q, e, complete, geo⟩ := h.complete_geodesic_extension A hne.some
  exact ⟨Y, m, Q, hCN Y Q geo, e⟩

/-- The complete doubled-cube and mixed-price conclusions follow from the three general
spectral geometry inputs. Joint convexity supplies the Euclidean flat law at the start.
The finite grids, selected spectral prices, and chart comparisons are constructed internally. -/
theorem exists_spectralCubeCharts_of_midpointExtensions {F ι : Type} [Field F] [Fintype ι] [Nonempty ι]
    (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)) (hmid : HasFiniteMidpointExtensions F)
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], SpectralPlacementPrices F Y → IsGeodesic Y → CATZero Y)
    (hjoint : ∀ {Y : Type} [MetricSpace Y] (P : SpectralPlacementPrices F Y) (hY : CATZero Y),
      P.JointlyConvexDiagonal hY) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y) (hY : CATZero Y),
      Q.JointlyConvexDiagonal hY ∧ Nonempty (SpectralCubeCharts ι Q) := by
  apply exists_spectralCubeCharts_of_flat H _ (hmid.exists_catZero_extension hCN) hjoint
  intro S hS
  have hE := innerProductSpace_catZero (EuclideanSpace ℝ ι)
  simpa using H.flatDiagonalLaw_isometry hE (hjoint H hE) isometry_id S hS

end

end SpectralBooks
end LinearAlgebra
end OAI

end
