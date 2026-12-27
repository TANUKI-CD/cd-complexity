-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.NonTreePlane
import OAI.LinearAlgebra.SpectralBooks.Theorem
import OAI.LinearAlgebra.SpectralBooks.Book.BookFacetPrice
import OAI.LinearAlgebra.SpectralBooks.StudentHeight
import OAI.LinearAlgebra.SpectralBooks.WireEvaluation
import Mathlib.Algebra.Algebra.ZMod
import OAI.LinearAlgebra.SpectralBooks.SpectralBookConstruction
import OAI.LinearAlgebra.SpectralBooks.FiniteIntervalExtension
import OAI.LinearAlgebra.SpectralBooks.GridCubeExtension

-- OAI/LinearAlgebra/SpectralBooks/FinitePlaneCriterion.lean
section

/-!
# The plane side of the spectral tree-or-plane alternative

The four-point defect is measured at an actual normalized point of the
finite-party tensor spectrum. Its complete geodesic realization is CAT(0).
The geometric non-tree implication produces a Euclidean spectral plane, and
the price of every fixed tensor is convex in the tuple of all its positions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

/-- A characteristic is on the plane side when some finite tensor spectrum in
that characteristic violates the four-point condition of a tree metric. -/
def HasNonTreeWireMetric (K : Type*) [Field K] : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (a b z w : J),
    let d := rawWireDistance φ 1
    max (d a z + d b w) (d a w + d b z) < d a b + d z w

/-- A single finite non-tree wire metric gives a jointly convex spectral
price system on the whole Euclidean plane, over its original field. -/
theorem exists_jointly_convex_spectral_plane {K : Type*} [Field K]
    (h : HasNonTreeWireMetric K) :
    ∃ P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)),
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ Set.univ (P.price T) := by
  obtain ⟨J, _, _, φ, a, b, z, w, hbad⟩ := h
  obtain ⟨Y, _, P, p, _, hg, hdist, _⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ 1 zero_le_one
  obtain ⟨Q⟩ := spectralPlane_of_fourPointDefect P (P.catZero hg) (p a) (p b) (p z) (p w)
    (by simpa only [hdist] using hbad)
  exact ⟨Q, fun T ↦ Q.convexOn_price T⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WireMetricBaseChange.lean
section

/-! # Characteristic invariance of the tree four-point condition

Restriction and extension of a spectral point preserve its entire matrix of
binary wire distances. In particular a witness over the algebraic closure of
the prime field gives a witness over each field of that characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Pullback along the field map preserves every binary wire distance. -/
theorem rawWireDistance_pullbackSpectrum {J : Type} [Fintype J] [Nonempty J]
    (ψ : normalizedSpectrum (S := TensorClass.{0} J L) (· ≤ ·)) (c : ℝ) (s t : J) :
    rawWireDistance (pullbackSpectrum (algebraMap K L) ψ) c s t = rawWireDistance ψ c s t := by
  simp only [rawWireDistance, rawLogPrice, pullbackSpectrum_apply, mapScalars_ofRaw,
    Raw.mapScalars_group_diagonal]

/-- A non-tree witness exists over the extension precisely when one exists
over the ground field. Both directions keep the same finite set of sites. -/
theorem hasNonTreeWireMetric_baseChange (K L : Type*) [Field K] [Field L] [Algebra K L] :
    HasNonTreeWireMetric K ↔ HasNonTreeWireMetric L := by
  constructor
  · rintro ⟨J, _, _, φ, a, b, z, w, h⟩
    obtain ⟨ψ, hψ⟩ := exists_spectrum_mapScalars (K := L) φ
    have heq : pullbackSpectrum (algebraMap K L) ψ = φ := Subtype.ext (funext hψ)
    refine ⟨J, inferInstance, inferInstance, ψ, a, b, z, w, ?_⟩
    simpa only [← heq, rawWireDistance_pullbackSpectrum] using h
  · rintro ⟨J, _, _, ψ, a, b, z, w, h⟩
    refine ⟨J, inferInstance, inferInstance, pullbackSpectrum (algebraMap K L) ψ, a, b, z, w, ?_⟩
    simpa only [rawWireDistance_pullbackSpectrum] using h

/-- The tree four-point condition on normalized spectral points is a property
of the characteristic, including in characteristic zero. -/
theorem hasNonTreeWireMetric_iff_of_ringChar_eq {K L : Type*} [Field K] [Field L]
    (hchar : ringChar K = ringChar L) : HasNonTreeWireMetric K ↔ HasNonTreeWireMetric L := by
  by_cases hzero : ringChar K = 0
  · let : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp hzero
    let : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp (hchar.symm.trans hzero)
    exact (hasNonTreeWireMetric_baseChange ℚ K).symm.trans (hasNonTreeWireMetric_baseChange ℚ L)
  · let : Fact (ringChar K).Prime :=
      ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hzero⟩
    let : CharP L (ringChar K) := ringChar.eq_iff.mp hchar.symm
    let : Algebra (ZMod (ringChar K)) K := ZMod.algebra _ _
    let : Algebra (ZMod (ringChar K)) L := ZMod.algebra _ _
    exact (hasNonTreeWireMetric_baseChange (ZMod (ringChar K)) K).symm.trans
      (hasNonTreeWireMetric_baseChange (ZMod (ringChar K)) L)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BinaryJointConvexity.lean
section

/-! # Joint convexity of placed binary diagonals

The coupled relocation bound for general tensors specializes to the common
binary label. Its synchronized coupling gives the geodesic price inequality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor
open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

/-- Binary diagonal placement prices are bounded by every coupling of the
prescribed interval parameters. -/
theorem binaryDiagonal_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 < c)
    (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c ((Raw.diagonal (Fin r) K (Fin 2)).group z) ≤ CubeTable.cost π
      (fun e ↦ rawLogPrice φ c ((Raw.diagonal (Fin r) K (Fin 2)).group (cornerAt a b e))) :=
  rawLogPrice_coupled_relocation φ c hc.le _ a z b t ht hza hzb π hπ

/-- Synchronized placement convexity of the binary diagonal, over every field. -/
theorem rawDiagonalJointConvexity (K : Type*) [Field K] : RawDiagonalJointConvexity K := by
  intro J _ _ φ c hc r _ a z b t ht hza hzb
  let T := Raw.diagonal (Fin r) K (Fin 2)
  let M : CubeTable r := fun e ↦ rawLogPrice φ c (T.group (cornerAt a b e))
  have h := CubeTable.synchronized_of_forall_couplings (M := M) ht
    (binaryDiagonal_coupled_relocation φ c hc a z b (fun _ ↦ t) (fun _ ↦ ht) hza hzb)
  have h0 : cornerAt a b (fun _ ↦ false) = a := rfl
  have h1 : cornerAt a b (fun _ ↦ true) = b := rfl
  simpa only [M, h0, h1, T] using h


end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralBookTheorem.lean
section

/-! # From a Euclidean spectral flat to the three-page book

The remaining geometric input asserts that complete geodesic spectral spaces
are CAT(0). Finite midpoint extension, joint convexity of placed diagonals,
and doubling supply the cube charts over the original field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open HyperbolicObstruction
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- Theorem `thm:book` from CAT(0) comparison on geodesic spectral spaces.
The index `none` is the normal axis and `ι` indexes the Euclidean spine. -/
theorem exists_book_prices_of_flat
    (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option ι)))
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y],
      SpectralPlacementPrices K Y → IsGeodesic Y → CATZero Y) :
    Nonempty (SpectralPlacementPrices K (Book (EuclideanSpace ℝ ι))) := by
  obtain ⟨Y, m, P, hY, hP, ⟨C⟩⟩ :=
    exists_spectralCubeCharts_of_midpointExtensions H
      SpectralPlacementPrices.exists_finite_midpoint_extension hCN
      (fun P hY => P.jointlyConvexDiagonal_of_raw hY (SiteTensor.rawDiagonalJointConvexity K))
  exact exists_book_prices_of_doubled_cubes P hY hP (C.chart false) (C.chart true)
    (C.dist_eq false) (C.dist_eq true) C.agree C.corner_union

/-- A spectral Euclidean plane supplies the planar book on a scalar spine. -/
theorem exists_planarBook_prices_of_plane
    (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit)))
    (hCN : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y],
      SpectralPlacementPrices K Y → IsGeodesic Y → CATZero Y) :
    Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨Q⟩ := exists_book_prices_of_flat H hCN
  exact ⟨Q.pullback (planarBookEquiv Unit) (planarBookEquiv Unit).isometry⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
