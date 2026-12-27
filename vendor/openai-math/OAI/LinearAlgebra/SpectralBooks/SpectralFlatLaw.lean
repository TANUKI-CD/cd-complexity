-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.AffinePatch
import OAI.LinearAlgebra.SpectralBooks.AngularWidth
import OAI.LinearAlgebra.SpectralBooks.FiniteIntervalExtension
import OAI.LinearAlgebra.SpectralBooks.CenteredFlatLaw
import Mathlib.Data.Finset.Preimage
import OAI.Geometry.HyperbolicGroups.TangentRay
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter

-- OAI/LinearAlgebra/SpectralBooks/FlatLaw.lean
section

/-! # The flat diagonal law on an arbitrary convex Euclidean patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical RealInnerProductSpace
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On every convex Euclidean patch satisfying the diagonal price laws, the
price of a nonempty finite configuration equals its normalized Gaussian mean width. -/
theorem flatDiagonalLaw {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)
    (hC : Convex ℝ C) (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S hS := by
  let K := convexHull ℝ (S : Set E)
  have hSK : (S : Set E) ⊆ K := subset_convexHull ℝ (S : Set E)
  have hKC : K ⊆ C := convexHull_min hSC hC
  obtain ⟨i, hrange, hint⟩ := exists_centered_affinePatch (convex_convexHull ℝ (S : Set E))
    (hS.to_set.mono hSK)
  let P := S.preimage i i.injective.injOn
  have himage : P.image i = S := by
    rw [Finset.image_preimage]
    exact Finset.filter_eq_self.mpr fun _ hx ↦ hrange (hSK hx)
  have h0K : (0 : (affineSpan ℝ K).direction) ∈ i ⁻¹' K := interior_subset hint
  have hup : (↑(insert 0 P) : Set (affineSpan ℝ K).direction) ⊆ i ⁻¹' C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hKC h0K
    · exact hSC (Finset.mem_preimage.mp hx)
  have hh := centeredFlatDiagonalLaw (H.comp_affineIsometry i) (hC.affine_preimage i.toAffineMap)
    (interior_mono (Set.preimage_mono hKC) hint) (insert 0 P) (Finset.mem_insert_self _ _) hup
  have hi : (insert 0 P).image i = insert (i 0) S := by rw [Finset.image_insert, himage]
  have hprice := H.jointlyConvex.price_insert_of_mem_convexHull hC
    (fun _ _ _ h _ ↦ H.monotone h) S hS hSC h0K
  calc
    δ S = δ ((insert 0 P).image i) := by rw [hi, hprice]
    _ = meanWidth (insert 0 P) (Finset.insert_nonempty _ _) := hh
    _ = meanWidth ((insert 0 P).image i) ((Finset.insert_nonempty _ _).image _) :=
      (meanWidth_affineIsometry i _ (Finset.insert_nonempty _ _)).symm
    _ = meanWidth S hS := by
      have hmem : (({i 0} : Finset E) : Set E) ⊆ K := by
        simp only [Finset.coe_singleton, Set.singleton_subset_iff]
        exact h0K
      simpa only [hi, Finset.union_singleton] using meanWidth_union_of_subset_convexHull hS hmem

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean
section

/-! # The flat diagonal law for spectral placement prices

Synchronized geodesic convexity is the geometric input. Monotonicity,
intersecting submodularity, and the triangle semiperimeter upper bound follow
from the evaluations of the concrete tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open HyperbolicObstruction Set
open scoped Classical

section

theorem IntersectingSubmodular.image_of_monotone {A B : Type*} {δ : Finset B → ℝ}
    (h : IntersectingSubmodular δ) (hmono : Monotone δ) (f : A → B) :
    IntersectingSubmodular (fun S : Finset A ↦ δ (S.image f)) := by
  intro S T hST
  have hsub := Finset.image_inter_subset f S T
  have hi := h (A := S.image f) (B := T.image f) ((hST.image f).mono hsub)
  dsimp only
  rw [Finset.image_union]
  exact (add_le_add_right (hmono hsub) _).trans hi

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : CATZero X)

/-- Joint price convexity for the binary common diagonal along geodesics.
This is the specialization of the cited joint convexity theorem to a placed
diagonal tensor. -/
def JointlyConvexDiagonal : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p q : I → X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    P.price (Raw.diagonal I K (Fin 2)) (fun i ↦ CATZero.segment hX (p i) (q i) t) ≤
      (1-t) * P.price (Raw.diagonal I K (Fin 2)) p + t * P.price (Raw.diagonal I K (Fin 2)) q

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euclidean convex combinations in the patch follow the unique geodesics.
The price of their binary diagonal is therefore jointly convex. -/
theorem jointlyConvexPriceOn_chart (hjoint : P.JointlyConvexDiagonal hX) {C : Set E}
    (hc : Convex ℝ C) {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) :
    JointlyConvexPriceOn C (fun S ↦ P.diagonal (S.image e)) := by
  intro T hT hTC a b ha hb hab
  let : Nonempty T := hT.to_subtype
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hba : 1-b = a := by linarith
  have hcomb (p : T) : CATZero.segment hX (e p.val.1) (e p.val.2) b = e (a • p.val.1 + b • p.val.2) := by
    obtain ⟨hx,hy⟩ := hTC _ p.property
    rw [← hba, ← AffineMap.lineMap_apply_module]
    have hz := hc.lineMap_mem hx hy ht
    symm
    apply CATZero.eq_segment_of_dist hX ht
    · rw [he _ hx _ hz, he _ hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hb]
    · rw [he _ hz _ hy, he _ hx _ hy, dist_comm (AffineMap.lineMap _ _ _), dist_right_lineMap,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h := hjoint (I := T) (fun p ↦ e p.val.1) (fun p ↦ e p.val.2) b ht
  simp only [hcomb, P.price_binaryDiagonal_eq, hba] at h
  have him (f : E × E → E) :
      Finset.univ.image (fun p : T ↦ e (f p.val)) = (T.image f).image e := by
    ext x
    simp
  simpa only [him (fun p ↦ a • p.1 + b • p.2), him Prod.fst, him Prod.snd] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Flat diagonal law on a convex Euclidean patch, from the spectral geometry
inputs for that patch and intersecting submodularity of the ambient diagonal. -/
theorem flatDiagonalLaw_chart_of_submodular
    (hsub : IntersectingSubmodular P.diagonal) (hjoint : P.JointlyConvexDiagonal hX)
    {C : Set E} (hc : Convex ℝ C) {e : E → X}
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (htriangle : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
      P.diagonal {e a, e b, e c} = (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    P.diagonal (S.image e) = meanWidth S hS := by
  apply flatDiagonalLaw (C := C) (δ := fun T ↦ P.diagonal (T.image e)) _ hc S hS hSC
  exact ⟨fun _ _ h ↦ P.diagonal_mono (Finset.image_subset_image h),
    hsub.image_of_monotone P.diagonal_mono e, P.jointlyConvexPriceOn_chart hX hjoint hc he,
    fun a ha b hb ↦ by simpa [he a ha b hb] using P.diagonal_pair (e a) (e b),
    fun a ha b hb c hc ↦ by simpa using (htriangle a ha b hb c hc).le⟩

/-- The flat diagonal law for a genuine spectral price over any field, given
synchronized geodesic convexity of its placed binary diagonal. -/
theorem flatDiagonalLaw_chart (hjoint : P.JointlyConvexDiagonal hX)
    {C : Set E} (hc : Convex ℝ C) {e : E → X}
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    P.diagonal (S.image e) = meanWidth S hS := by
  apply flatDiagonalLaw (C := C) (δ := fun T ↦ P.diagonal (T.image e)) _ hc S hS hSC
  exact ⟨fun _ _ h ↦ P.diagonal_mono (Finset.image_subset_image h),
    P.intersectingSubmodular.image_of_monotone P.diagonal_mono e,
    P.jointlyConvexPriceOn_chart hX hjoint hc he,
    fun a ha b hb ↦ by simpa [he a ha b hb] using P.diagonal_pair (e a) (e b),
    fun a ha b hb c hc ↦ by
      simpa [he a ha b hb, he b hb c hc, he c hc a ha] using
        P.diagonal_triangle_le_half_perimeter (e a) (e b) (e c)⟩

/-- The specialization to a complete Euclidean flat in a spectral space. -/
theorem flatDiagonalLaw_isometry (hjoint : P.JointlyConvexDiagonal hX)
    {e : E → X} (he : Isometry e) (S : Finset E) (hS : S.Nonempty) :
    P.diagonal (S.image e) = meanWidth S hS :=
  P.flatDiagonalLaw_chart hX hjoint convex_univ (fun x _ y _ ↦ he.dist_eq x y)
    S hS (subset_univ _)

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
