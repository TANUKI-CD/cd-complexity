-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatRigidity
import OAI.LinearAlgebra.SpectralBooks.SpectralBookConstruction
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.AffinePatch
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable
import OAI.LinearAlgebra.SpectralBooks.VNP.BorderStretchReduction
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
import OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem
import OAI.LinearAlgebra.SpectralBooks.GridCubeExtension
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
import OAI.LinearAlgebra.SpectralBooks.Book.BookFacetPrice
import OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnEmbedding
import OAI.LinearAlgebra.SpectralBooks.Curvature
import OAI.LinearAlgebra.SpectralBooks.Theorem
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
import OAI.Geometry.HyperbolicGroups.PlanarFacePartition
import Mathlib.GroupTheory.Perm.Fin
import OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnWord
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals

-- OAI/LinearAlgebra/SpectralBooks/StudentMatrixRank.lean
section

/-! # Matrix rank and the higher-dimensional book

The field enters through the normalized spectral evaluation on each placement
of the three wires. Multiplicativity evaluates the matrix multiplication tensor
and the flattenings give each individual load bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open scoped NNReal Classical

variable (F : Type*) [Field F] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The individual loads in the finite Student theorem are bounded by the base-two
logarithm of asymptotic rank over the original field. -/
theorem matrix_load_le_log_asymptoticRank {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (i : Fin 3) :
    loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z) i ≤
      Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
  have hlog {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
      (hprod : ((a*b : ℕ) : ℝ) ≤ asymptoticRank (matrixTensor F x y z)) :
      Real.logb 2 a + Real.logb 2 b ≤ Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
    rw [← Real.logb_mul (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    simpa using hprod
  have hh := matrix_flattening_le_asymptoticRank F hx hy hz
  push_cast at hh
  obtain ⟨h₁, h₂, h₃⟩ := (max_le_iff.mp hh).imp_right max_le_iff.mp
  fin_cases i
  · exact hlog hz hx (by simpa using h₁)
  · exact hlog hx hy (by simpa using h₂)
  · exact hlog hy hz (by simpa using h₃)

/-- The finite higher-dimensional theorem on a book whose diagonal has the flat
law and whose three tips admit a normalized spectral evaluation pricing each wire. -/
theorem matrix_student_bound_of_book {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    (δ : Finset (Book E) → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    (wires : ∀ (a : Fin 3 → ℝ≥0), (∀ i, 0 < a i) →
      let p := fun i ↦ bookPoint i (a i) (0 : E)
      PlacedWires F p (δ (Finset.univ.image p)))
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m := loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z)
    let L := Real.logb 2 (asymptoticRank (matrixTensor F x y z))
    (∀ i, m i ≤ L) ∧ StudentBound (q + 1) m L := by
  dsimp only
  have hlog (n : ℕ) (hn : 0 < n) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hn : 1 ≤ (n : ℝ))
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hmL := matrix_load_le_log_asymptoticRank F hx hy hz
  refine ⟨hmL, student_bound_of_page_law hE hq δ hmono hsub hflat hm hmL ?_⟩
  intro a ha
  have hw := (wires a ha).wireSum_le hx hy hz
  simp only [book_dist_distinct_tips (by decide : (0 : Fin 3) ≠ 1),
    book_dist_distinct_tips (by decide : (1 : Fin 3) ≠ 2),
    book_dist_distinct_tips (by decide : (2 : Fin 3) ≠ 0)] at hw
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) hw
  simp [Fin.sum_univ_three, loads]
  ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CharacteristicAlternative.lean
section

/-!
# The characteristic-wise alternative

The matrix branch quantifies over every finite format and the circuit branch uses the degree-`n`
component of the explicit signed-path polynomial. The exponent in the circuit branch is chosen
before the field. `CharacteristicAlternative` is the statement of the theorem in the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter

/-- The Gaussian inequality in every finite rectangular format over `F`. -/
def GaussianMatrixTest (F : Type*) [Field F] : Prop :=
  ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
    GaussianBound (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
      (Real.logb 2 (asymptoticRank (matrixTensor F x y z)))

/-- The Student inequality in dimension `D` over `F`. -/
def StudentMatrixTest (F : Type*) [Field F] (D : ℕ) : Prop :=
  ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
    StudentBound D (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
      (Real.logb 2 (asymptoticRank (matrixTensor F x y z)))

universe u

/-- The matrix multiplication or circuit hardness alternative in characteristic `p`. -/
def CharacteristicAlternative (p : ℕ) : Prop :=
  (∀ (F : Type u) [Field F] [CharP F p], GaussianMatrixTest F ∧
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ divisionOmega F 1 1 1) ∨
  ∃ ε : ℝ, 0 < ε ∧ ∀ (F : Type u) [Field F] [CharP F p], SignedWitnessHardness F ε

/-- Unbounded dimensions satisfying the finite Student tests give the finite Gaussian branch. -/
theorem gaussianMatrixTest_of_unbounded_student (F : Type*) [Field F]
    (h : ∃ᶠ D : ℕ in atTop, StudentMatrixTest F D) : GaussianMatrixTest F := by
  intro x y z hx hy hz
  apply gaussianBound_of_frequently_studentBound (matrix_load_le_log_asymptoticRank F hx hy hz)
  exact h.mono fun _ hD ↦ hD x y z hx hy hz

/-- One algebraic closure of a prime field suffices for the matrix branch as well. -/
theorem gaussianMatrixTest_iff_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] : GaussianMatrixTest F ↔ GaussianMatrixTest G := by
  simp only [GaussianMatrixTest, matrix_asymptoticRank_eq_of_charP F G p]

universe v

/-- The price-preserving realization of the marked sites used from the CAT(0) extension theorem.
Every nonzero tensor on the old sites retains its normalized log price. -/
def HasSpectralAxisExtensions (F : Type*) [Field F] (D : ℕ) : Prop :=
  ∀ φ : Crossing.AxisSpectrum F D, ∃ (X : Type v) (metric : MetricSpace X),
    letI := metric
    ∃ (_ : HyperbolicObstruction.CATZero X) (P : SpectralPlacementPrices F X)
        (y : Crossing.AxisSite D → X),
      ∀ T : SiteTensor.Raw.{0} (Crossing.AxisSite D) F, T.coeff ≠ 0 →
        P.price T y = Real.logb 2 (φ.val (SiteTensor.ofRaw T) : ℝ)

/-- The missing-flat branch produces a genuine finite fixed-format shortening. -/
theorem shortenedCrossing_of_no_flat (F : Type*) [Field F] {D : ℕ} (hD : 2 ≤ D)
    (extend : HasSpectralAxisExtensions.{v} F D)
    (missing : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin D)))) :
    ∃ m : ℕ, 0 < m ∧ Crossing.ShortenedCrossing F D m := by
  apply Crossing.exists_shortenedCrossing_of_spectral_gap hD
  intro φ
  obtain ⟨X, metric, hcat, P, y, hold⟩ := extend φ
  let := metric
  exact Crossing.exists_strict_wire_of_missing_flat (by omega) φ P hcat y hold missing

/-- Reduction of the characteristic-wise theorem to the per-dimension geometric test and the
companion paper's border stretch theorem for profiled shortenings. Both resulting branches use exactly the
ranks, field quantifiers, and exponents from the manuscript. -/
theorem characteristicAlternative_of_student_or_shortened (k : Type*) [Field k] (p : ℕ)
    [CharP k p]
    (dimensionAlternative : ∀ D : ℕ, 2 ≤ D → StudentMatrixTest k D ∨
      ∃ m : ℕ, 0 < m ∧ Crossing.ShortenedCrossing k D m)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness k ε) : CharacteristicAlternative.{u} p := by
  by_cases hs : ∃ D m : ℕ, 2 ≤ D ∧ 0 < m ∧ Crossing.ShortenedCrossing k D m
  · obtain ⟨D, m, hD, hm, hs⟩ := hs
    obtain ⟨ε, hε, hard⟩ := borderStretch D hD (hs.hasProfileShortening hD hm)
    exact Or.inr ⟨ε, hε, fun F _ _ ↦ (signedWitnessHardness_iff_of_charP k F p ε).mp hard⟩
  · left
    have hstudent : ∀ᶠ D : ℕ in atTop, StudentMatrixTest k D := by
      filter_upwards [eventually_ge_atTop 2] with D hD
      obtain h | ⟨m, hm, h⟩ := dimensionAlternative D hD
      · exact h
      · exact False.elim (hs ⟨D, m, hD, hm, h⟩)
    intro F _ _
    have hgauss := (gaussianMatrixTest_iff_of_charP k F p).mp
      (gaussianMatrixTest_of_unbounded_student k hstudent.frequently)
    exact ⟨hgauss, by rw [divisionOmega_square_eq_formalOmega]; exact formalOmega_gaussian_square_lower_bound hgauss⟩

/-- With price-preserving extensions, the higher-flat rank theorem and the border stretch theorem
suffice for the full characteristic-wise alternative. In the manuscript `k` is the algebraic
closure of the prime field in characteristic `p`. -/
theorem characteristicAlternative_of_spectral_extensions (k : Type*) [Field k] (p : ℕ)
    [CharP k p] (extend : ∀ D : ℕ, 2 ≤ D → HasSpectralAxisExtensions.{v} k D)
    (flatTest : ∀ D : ℕ, 2 ≤ D → Nonempty (SpectralPlacementPrices k (EuclideanSpace ℝ (Fin D))) →
      StudentMatrixTest k D)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness k ε) : CharacteristicAlternative.{u} p := by
  apply characteristicAlternative_of_student_or_shortened k p _ borderStretch
  intro D hD
  by_cases h : Nonempty (SpectralPlacementPrices k (EuclideanSpace ℝ (Fin D)))
  · exact Or.inl (flatTest D hD h)
  · exact Or.inr (shortenedCrossing_of_no_flat k hD (extend D hD) h)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentTestFromBook.lean
section

/-! # The finite Student test from a spectral book -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open HyperbolicObstruction
open scoped Classical NNReal

/-- The three-page book over `ℝ^q` gives the Student test in dimension
`q + 1`. Pulling prices back to each isometric Euclidean chart allows the
flat diagonal law to be applied inside that chart. -/
theorem studentMatrixTest_of_spectral_book (K : Type) [Field K] {q : ℕ} (hq : 0 < q)
    (P : SpectralPlacementPrices K (Book (EuclideanSpace ℝ (Fin q)))) : StudentMatrixTest K (q+1) := by
  let E := EuclideanSpace ℝ (Fin q)
  have hflat (e : Book.Lift E → Book E) (he : Isometry e) (S : Finset (Book.Lift E))
      (hS : S.Nonempty) : P.diagonal (S.image e) = meanWidth S hS := by
    let Q := P.pullback e he
    let hY := innerProductSpace_catZero (Book.Lift E)
    rw [← P.diagonal_pullback e he]
    have hjoint : Q.JointlyConvexDiagonal hY := Q.jointlyConvexDiagonal_of_raw hY (SiteTensor.rawDiagonalJointConvexity K)
    simpa using Q.flatDiagonalLaw_isometry hY hjoint isometry_id S hS
  have hwires (a : Fin 3 → ℝ≥0) (ha : ∀ i, 0 < a i) :
      let p := fun i => bookPoint i (a i) (0 : E)
      PlacedWires K p (P.diagonal (Finset.univ.image p)) := by
    let e : Fin 3 ↪ Book E := ⟨fun i => bookPoint i (a i) 0, by
      intro i j h
      by_contra hij
      have hd := book_dist_distinct_tips hij (a i) (a j) (0 : E)
      change bookPoint i (a i) (0 : E) = bookPoint j (a j) 0 at h
      rw [h, dist_self] at hd
      have hi : 0 < (a i : ℝ) := ha i
      have hj : 0 < (a j : ℝ) := ha j
      linarith⟩
    exact P.placedWires e
  intro x y z hx hy hz
  refine (matrix_student_bound_of_book K (E := E) (by simp [E]) hq P.diagonal P.diagonal_mono
    ?_ ?_ ?_ hx hy hz).2
  · convert P.intersectingSubmodular using 1
  · intro e he S hS
    convert hflat e he S hS using 2
    congr!
  · intro a ha
    convert hwires a ha using 1
    dsimp only
    congr!

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralAxisExtension.lean
section

/-!
# Spectral axis extensions from curvature

The finite midpoint-extension theorem realizes each normalized point in one
complete geodesic spectral space. Curvature of that space suffices for
axis rigidity. Busemann convexity holds for its wires and for rescaled wires
in each blow-up, so the shifted crossing estimate supplies that curvature.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor HyperbolicObstruction

/-- The geodesic extension at scale one preserves the original normalized
point on every tensor on the marked sites. -/
theorem hasSpectralAxisExtensions_of_curvature (K : Type*) [Field K]
    (curv : ∀ (X : Type) [MetricSpace X] [CompleteSpace X], SpectralPlacementPrices K X →
      IsGeodesic X → CATZero X) (D : ℕ) : HasSpectralAxisExtensions.{0} K D := by
  intro φ
  obtain ⟨X, metric, P, y, hc, hg, _, hp⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ 1 zero_le_one
  let := metric
  let := hc
  refine ⟨X, metric, curv X P hg, P, y, ?_⟩
  intro T _
  have hclass := ofRaw_eq_iff.mpr (Raw.group_id_equivalent T)
  simpa only [Function.comp_id, rawLogPrice, one_mul, hclass] using hp T id

/-- Shifted crossing costs force the curvature needed by every axis
extension. The same synchronized wire estimate applies in each blow-up. -/
theorem hasSpectralAxisExtensions_of_shiftedCost (K : Type*) [Field K]
    (cost : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E)
    (D : ℕ) : HasSpectralAxisExtensions.{0} K D := by
  apply hasSpectralAxisExtensions_of_curvature
  intro X _ _ P hg
  apply P.catZero_of_shiftedCost hg P.sectorBusemann _ cost
  intro o
  exact (Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o P).sectorBusemann

universe u

/-- Reduction of the characteristic-wise conclusion to shifted crossing
cost, the Student test for spectral flats, and border stretch for profiled
shortenings. All finite-point extensions are constructed over the same field. -/
theorem characteristicAlternative_of_shiftedCost (K : Type*) [Field K] (p : ℕ) [CharP K p]
    (cost : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E)
    (flatTest : ∀ D : ℕ, 2 ≤ D → Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D))) →
      StudentMatrixTest K D)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_spectral_extensions K p
    (fun D _ => hasSpectralAxisExtensions_of_shiftedCost K cost D) flatTest borderStretch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentTestFromFlat.lean
section

/-! # The characteristic alternative from spectral curvature and border stretch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

/-- The finite Student matrix inequality in dimension `D` follows from a
spectral Euclidean `D`-flat using curvature in the doubled-space construction. -/
theorem studentMatrixTest_of_spectral_flat (K : Type) [Field K]
    (hCN : ∀ (X : Type) [MetricSpace X] [CompleteSpace X], SpectralPlacementPrices K X →
      IsGeodesic X → CATZero X)
    {D : ℕ} (hD : 2 ≤ D) (flat : Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D)))) :
    StudentMatrixTest K D := by
  obtain _ | q := D
  · omega
  obtain ⟨P⟩ := flat
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv q).symm
  obtain ⟨Q⟩ := exists_book_prices_of_flat (P.pullback e e.isometry) hCN
  exact studentMatrixTest_of_spectral_book K (by omega) Q

universe u

/-- The complete geodesic extension supplies the missing-flat branch, while
a spectral flat supplies the finite Student inequality. Border stretch is
used on exactly the field and profiled shorter crossing produced here. -/
theorem characteristicAlternative_of_spectral_curvature (K : Type) [Field K] (p : ℕ)
    [CharP K p]
    (hCN : ∀ (X : Type) [MetricSpace X] [CompleteSpace X], SpectralPlacementPrices K X →
      IsGeodesic X → CATZero X)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_spectral_extensions K p
    (fun D _ => hasSpectralAxisExtensions_of_curvature K hCN D)
    (fun _ hD => studentMatrixTest_of_spectral_flat K hCN hD) borderStretch

/-- The integral truncated crossing identity and border stretch for profiled
shortenings suffice over every characteristic. -/
theorem characteristicAlternative_of_truncatedIdentity (K : Type) [Field K] (p : ℕ)
    [CharP K p] (hcross : Fermion.TruncatedIdentity)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_spectral_curvature K p
    (fun _ _ _ Q hg => Q.catZero_of_truncatedIdentity hg hcross) borderStretch

/-- The companion's border stretch theorem is sufficient for the characteristic-wise
alternative. The finite spectral geometry, Student test, profiled shortening and transfer from
one reference field to all fields of the characteristic are included in the reduction. -/
theorem characteristicAlternative_of_borderStretch (K : Type) [Field K] (p : ℕ) [CharP K p]
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_truncatedIdentity K p Fermion.truncatedIdentity borderStretch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/VNPCharacteristicAlternative.lean
section

/-! # The characteristic alternative via the effective boundary and weighted simulation

This reduction exposes the two remaining VNP constructions behind the circuit branch. The
conclusion quantifies over every field of the chosen characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open VNP

universe u

theorem characteristicAlternative_of_boundary_protocols
    (k : Type) [Field k] (p : ℕ) [CharP k p]
    (protocols : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ ∃ allowed : ∀ n, Set (PinLayout n (stretchBudget ε n)),
        WeightedProgramSimulation ε allowed ∧ EffectivePrimeDescent k ε allowed) :
    CharacteristicAlternative.{u} p := by
  apply characteristicAlternative_of_borderStretch k p
  intro D hD hs
  exact borderStretch_of_simulation_and_descent k D hD hs (protocols D)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Manuscript.lean
section

/-! # The rectangular theorem from the spectral geometry input

A spectral plane over a field implies the finite rank theorem in every positive format.
The inequalities subsequently hold over any field of the same characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

/-- A spectral plane over the field gives the manuscript’s full
finite rectangular rank inequality, including border and ordinary rank. -/
theorem rectangularRankBound_of_spectral_plane {K : Type} [Field K]
    (plane : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) :
    RectangularRankBound K := by
  let e : Option Unit ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  obtain ⟨book⟩ := exists_planarBook_prices_of_plane (plane.pullback E E.isometry)
    (fun _ _ _ Q hg => Q.catZero hg)
  exact book.toPlanarBookPrices.rectangularRankBound

/-- A four-point defect in any spectral space over the field suffices. The
complete CAT(0) extension preserves the four distances. -/
theorem rectangularRankBound_of_four_point {K : Type} [Field K]
    {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X) (a b z w : X)
    (hbad : max (dist a z + dist b w) (dist a w + dist b z) < dist a b + dist z w) :
    RectangularRankBound K := by
  obtain ⟨Y, _, Q, ⟨e⟩, _, hY⟩ := P.exists_complete_catZero_extension
  have he := e.isometry
  obtain ⟨plane⟩ := spectralPlane_of_fourPointDefect Q hY (e.map a) (e.map b)
    (e.map z) (e.map w) (by simpa only [he.dist_eq] using hbad)
  exact rectangularRankBound_of_spectral_plane plane

/-- The rectangular rank theorem and the square exponent bound, for every
field of the characteristic, with formal arithmetic over finite fields. -/
theorem rank_and_exponent_of_spectral_plane {K : Type} [Field K]
    (plane : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)))
    (F : Type*) [Field F] (hchar : ringChar K = ringChar F) :
    RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have hr := (rectangularRankBound_of_spectral_plane plane).of_ringChar_eq hchar
  exact ⟨hr, hr.square_exponents⟩

/-- Sharp's non-tree alternative in one field of the characteristic gives
the rectangular inequalities and both square arithmetic exponent bounds. -/
theorem rank_and_exponent_of_nonTreeWireMetric {K : Type} [Field K]
    (hw : HasNonTreeWireMetric K) (F : Type*) [Field F] (hchar : ringChar K = ringChar F) :
    RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  obtain ⟨P, _⟩ := exists_jointly_convex_spectral_plane hw
  exact rank_and_exponent_of_spectral_plane P F hchar

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TreeProfileShortening.lean
section

/-! # Profile shortening in the tree case

The four corners of a unit square violate the tree four-point inequality.
The diagonal normalization transfers this strict inequality to a single
finite spectral point. Consequently the tree case lacks a spectral plane
and gives a profile shortening of the two-dimensional crossing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

noncomputable section

/-- A square of a spectral plane gives a finite non-tree wire metric over the same field. -/
theorem hasNonTreeWireMetric_of_spectralPlane {K : Type*} [Field K]
    (P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) : HasNonTreeWireMetric K := by
  let p : Fin 2 × Fin 2 ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun x ↦ WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)], by
      intro x y h
      apply Prod.ext <;> apply Fin.ext
      · have hx : (x.1 : ℝ) = (y.1 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        exact_mod_cast hx
      · have hx : (x.2 : ℝ) = (y.2 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
        exact_mod_cast hx⟩
  obtain ⟨φ, hpos, hprice⟩ := P.normalized_group p
  let c := P.price (Raw.diagonal (Fin 2 × Fin 2) K (Fin 2)) p
  have hc : 0 < c := hpos
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have hW : W.coeff ≠ 0 := by
    intro h
    have h0 := congrFun h (fun _ ↦ (0 : Fin 2))
    change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = (0 : K) at h0
    rw [Raw.diagonal_coeff_at (0 : Fin 2)] at h0
    simp at h0
  have hdist (i j : Fin 2 × Fin 2) : c * rawWireDistance φ 1 i j = dist (p i) (p j) := by
    have h := (hprice ![i, j] W hW).symm.trans (P.wire (p ∘ ![i, j]))
    simpa only [rawWireDistance, rawLogPrice, one_mul, c, W, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h
  refine ⟨Fin 2 × Fin 2, inferInstance, inferInstance, φ, (0, 0), (1, 1), (0, 1), (1, 0), ?_⟩
  dsimp only
  apply (mul_lt_mul_iff_of_pos_left hc).mp
  rw [mul_max_of_nonneg _ _ hc.le]
  simp only [mul_add, hdist, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hx (i : Fin 2 × Fin 2) : (p i).ofLp 0 = (i.1 : ℝ) := rfl
  have hy (i : Fin 2 × Fin 2) : (p i).ofLp 1 = (i.2 : ℝ) := rfl
  norm_num [hx, hy, Real.dist_eq]
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg 2]

/-- A field with exclusively tree wire metrics admits profile shortening in dimension two. -/
theorem hasProfileShortening_of_tree {K : Type*} [Field K] (tree : ¬ HasNonTreeWireMetric K) :
    Crossing.HasProfileShortening K 2 := by
  obtain ⟨m, hm, h⟩ := shortenedCrossing_of_no_flat K (D := 2) (by norm_num)
    (hasSpectralAxisExtensions_of_curvature K (fun _ _ _ P hg ↦ P.catZero hg) 2)
    (fun ⟨P⟩ ↦ tree (hasNonTreeWireMetric_of_spectralPlane P))
  exact h.hasProfileShortening (by norm_num) hm

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/TreeFourPoint.lean
section

/-! # The four-point condition for finite wire prices

A violation at a normalized point persists in its geodesic spectral
realization. Curvature then produces a spectral Euclidean plane.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

variable {K : Type*} [Field K] {I : Type} [Fintype I] [Nonempty I]

/-- On the tree side, the sum on the two crossing pairs is at most the
larger of the sums on the two side matchings. -/
theorem rawWireDistance_fourPoint_of_tree (tree : ¬ HasNonTreeWireMetric K)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I) :
    rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c) := by
  apply le_of_not_gt
  intro h
  apply tree
  refine ⟨I, inferInstance, inferInstance, φ, a, c, b, d, ?_⟩
  simpa only [rawWireDistance_symm φ 1 c b] using h

/-- Over a field admitting no spectral Euclidean plane, the binary wire
distances of each finite normalized point satisfy the tree four-point inequality. -/
theorem rawWireDistance_fourPoint_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I) :
    rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c) := by
  exact rawWireDistance_fourPoint_of_tree
    (fun h ↦ noPlane ⟨(exists_jointly_convex_spectral_plane h).choose⟩) φ a b c d

/-- Absence of a spectral plane gives ordinary tree straightening of a packet
of parallel crossing bits, at every positive tolerance. -/
theorem exists_wire_packet_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (a b c d : I) {σ : ℝ} (hσ : 0 < σ) : HasWirePacket K a b c d σ :=
  exists_tree_wire_packet K a b c d
    (fun φ ↦ rawWireDistance_fourPoint_of_no_plane noPlane φ a b c d) hσ

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarPortRotation.lean
section

/-! # Balanced separators for spherical port graphs

Turning around each vertex gives a permutation of the darts. Crossing an edge
and turning once gives the face permutation. This realizes a port graph as a
finite rotation system so that the planar separator theorem applies.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open HyperbolicObstruction.PictureSwitch
open SpectralBooks.PlanarPatch

variable {V E : Type*} (G : PortGraph V E)

/-- The cyclic successor on ports has exactly one cycle at each nonisolated vertex. -/
structure Rotation where
  turn : Equiv.Perm (E × Bool)
  sameCycle : ∀ a b, turn.SameCycle a b ↔ G.vertex a.1 a.2 = G.vertex b.1 b.2

/-- Switch to the port at the other end of this edge. -/
def cross : Equiv.Perm (E × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := by rintro ⟨e, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨e, b⟩; cases b <;> rfl

private theorem cross_sq : (cross (E := E)) * cross = 1 := by
  apply Equiv.ext
  rintro ⟨e, b⟩
  cases b <;> rfl

namespace Rotation

variable {G} (ρ : G.Rotation)

/-- The boundary permutation of an oriented ribbon graph turns immediately
after crossing the edge. -/
def picture : PictureMap (E × Bool) where
  face := ρ.turn * cross
  edge := cross
  edge_sq := cross_sq
  edge_ne := by
    rintro ⟨e, b⟩ h
    have := congrArg Prod.snd h
    cases b <;> contradiction

@[simp] theorem picture_vertex : ρ.picture.vertex = ρ.turn := by
  change (ρ.turn * cross) * cross = ρ.turn
  rw [mul_assoc, cross_sq, mul_one]

/-- Map each vertex to its literal dart cycle. All vertices are incident when
a connected graph has more than one vertex. -/
noncomputable def vertexCycle (hp : ∀ v, Nonempty (G.Port v)) (v : V) : ρ.picture.GraphVertex :=
  ρ.picture.vertexClass (Classical.choice (hp v)).val

@[simp] theorem vertexCycle_port (hp : ∀ v, Nonempty (G.Port v)) (p : E × Bool) :
    ρ.vertexCycle hp (G.vertex p.1 p.2) = ρ.picture.vertexClass p := by
  apply (ρ.picture.vertexClass_eq_iff _ _).mpr
  rw [ρ.picture_vertex, ρ.sameCycle]
  exact (Classical.choice (hp _)).property

theorem vertexCycle_injective (hp : ∀ v, Nonempty (G.Port v)) :
    Function.Injective (ρ.vertexCycle hp) := by
  intro v w h
  have h' := (ρ.picture.vertexClass_eq_iff _ _).mp h
  rw [ρ.picture_vertex, ρ.sameCycle] at h'
  exact (Classical.choice (hp v)).property.symm.trans (h'.trans (Classical.choice (hp w)).property)

/-- Parallel edges retain their darts, and loops induce no simple adjacency. -/
noncomputable def graphHom (hp : ∀ v, Nonempty (G.Port v)) :
    underlying G.tail G.head →g ρ.picture.underlyingGraph where
  toFun := ρ.vertexCycle hp
  map_rel' := by
    rintro v w ⟨hne, e, he⟩
    refine ⟨(ρ.vertexCycle_injective hp).ne hne, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(e, false), (ρ.vertexCycle_port hp (e, false)).symm,
        (ρ.vertexCycle_port hp (e, true)).symm⟩
    · exact ⟨(e, true), (ρ.vertexCycle_port hp (e, true)).symm,
        (ρ.vertexCycle_port hp (e, false)).symm⟩

theorem ports_nonempty [Nontrivial V] (hc : (underlying G.tail G.head).Preconnected) (v : V) :
    Nonempty (G.Port v) := by
  obtain ⟨w, _, e, he⟩ := hc.exists_adj_of_nontrivial v
  rcases he with ⟨hh, _⟩ | ⟨_, hh⟩
  · exact ⟨(e, false), hh⟩
  · exact ⟨(e, true), hh⟩

variable [DecidableEq E] [Fintype E] [DecidableEq V]

/-- The hereditary separator bound follows from genus zero of the rotation
system. The subsingleton case also includes the isolated root with no darts. -/
theorem balancedSeparators (hc : (underlying G.tail G.head).Connected)
    (hg : ρ.picture.GenusZero) (S : Finset V) :
    BalancedSeparators (underlying G.tail G.head) S 11 := by
  classical
  intro T _ hn
  cases subsingleton_or_nontrivial V with
  | inl h =>
    refine ⟨T, Finset.Subset.refl _, ∅, ?_, ?_, ?_⟩
    · rw [Finset.sdiff_self]
      exact ⟨by simp, by simp, by simp, by simp, by simp⟩
    · have hcard : T.card = 1 := by
        have hle := Finset.card_le_one_of_subsingleton T
        have hpos := Finset.card_pos.mpr hn
        omega
      rw [hcard]
      norm_num
    · simp
  | inr h =>
    let hp := ports_nonempty hc.preconnected
    obtain ⟨D, hD, hcost, hparts⟩ := HyperbolicObstruction.PlanarRecursion.component_separator_pullback
      _ _ (ρ.graphHom hp) (ρ.vertexCycle_injective hp) 11 (ρ.picture.genusZero_component_separator hg) T
    obtain ⟨blocks, hblocks⟩ := componentPieces_exists (underlying G.tail G.head) (T \ D)
    refine ⟨D, hD, blocks, hblocks, ?_, ?_⟩
    · calc
        (D.card : ℝ) ≤ 11 * (Nat.sqrt T.card : ℝ) := by exact_mod_cast hcost
        _ ≤ 11 * Real.sqrt T.card := by gcongr; exact Real.nat_sqrt_le_real_sqrt
    · intro P hP
      have hp := hblocks.subset P hP
      have hh := hparts P (hp.trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hp hv)).2) (hblocks.connected P hP).preconnected
      omega

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarNumberedRotation.lean
section

/-! # The rotation obtained by reading port numbers cyclically -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : PortGraph V E)

/-- The ports at each vertex are numbered consecutively, starting from zero. -/
abbrev Numbering := (v : V) → G.Port v ≃ Fin (Fintype.card (G.Port v))

namespace Numbering

variable {G} (num : G.Numbering)

/-- The next local port number, with wrapping at the last port. -/
def successor (v : V) : Perm (G.Port v) := (num v).symm.permCongr (finRotate _)

private def groupPorts : (Σ v, G.Port v) ≃ E × Bool :=
  Equiv.sigmaFiberEquiv (fun p : E × Bool => G.vertex p.1 p.2)

/-- Apply the cyclic successor in the appropriate vertex fiber. -/
def turn : Perm (E × Bool) :=
  (groupPorts (G := G)).permCongr (Equiv.sigmaCongrRight num.successor)

theorem turn_port {v : V} (p : G.Port v) : num.turn p.val = (num.successor v p).val := by
  rcases p with ⟨p, rfl⟩
  rfl

private theorem finRotate_sameCycle {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => exact (show a = b by apply Fin.ext; omega).sameCycle _
    | succ n => exact isCycle_finRotate.sameCycle (by simp) (by simp)

/-- The cyclic order obtained from port numbers has precisely the vertex fibers as cycles. -/
def rotation : G.Rotation where
  turn := num.turn
  sameCycle := by
    intro a b
    constructor
    · intro h
      apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm V))
        (j := fun p => G.vertex p.1 p.2) ?_ h)
      intro p
      have ht := num.turn_port (⟨p, rfl⟩ : G.Port (G.vertex p.1 p.2))
      change G.vertex (num.turn p).1 (num.turn p).2 = G.vertex p.1 p.2
      rw [ht]
      exact (num.successor _ ⟨p, rfl⟩).property
    · intro h
      let v := G.vertex a.1 a.2
      let f : Fin (Fintype.card (G.Port v)) → E × Bool := fun i => ((num v).symm i).val
      have hh : ∀ i, f (finRotate _ i) = num.turn (f i) := by
        intro i
        rw [show num.turn (f i) = _ from num.turn_port ((num v).symm i)]
        simp [f, successor]
      have t := semiconj_perm_sameCycle hh
        (finRotate_sameCycle (num v ⟨a, rfl⟩) (num v ⟨b, h.symm⟩))
      simpa [f] using t

end Numbering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarPortEuler.lean
section

/-!
# Euler's test on the port graph

For a connected rotation system with edges, its vertex cycles are the
graph vertices, and its darts give two representatives of each edge. The
count of certified face minima therefore gives the exact graph-level Euler
test. For the isolated vertex, the convention of one exterior face is used.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

private theorem port_eq_of_number_eq (num : (v : V) → G.Port v ↪ Fin 4)
    {v w : V} (p : G.Port v) (q : G.Port w) (hv : v = w)
    (hn : num v p = num w q) : p.val = q.val := by
  subst w
  exact congrArg Subtype.val ((num v).injective hn)

/-- Name a port by the name of its incident vertex followed by its number
there. Injectivity holds for the two distinct ports of a loop as well. -/
def namedPortKey (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) :
    (E × Bool) ↪ (ℕ ×ₗ Fin 4) where
  toFun d := toLex (key (G.vertex d.1 d.2), num _ ⟨d, rfl⟩)
  inj' := by
    intro a b h
    have h₁ := congrArg (fun k : ℕ ×ₗ Fin 4 => (ofLex k).1) h
    have h₂ := congrArg (fun k : ℕ ×ₗ Fin 4 => (ofLex k).2) h
    exact port_eq_of_number_eq G num ⟨a, rfl⟩ ⟨b, rfl⟩ (key.injective h₁) h₂

/-- The exact port order used to identify the least port on a face. -/
@[instance_reducible] def namedPortOrder (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) : LinearOrder (E × Bool) :=
  LinearOrder.lift' (G.namedPortKey key num) (G.namedPortKey key num).injective

theorem namedPortOrder_lt (key : V ↪ ℕ) (num : (v : V) → G.Port v ↪ Fin 4) (a b : E × Bool) :
    letI := G.namedPortOrder key num
    a < b ↔ key (G.vertex a.1 a.2) < key (G.vertex b.1 b.2) ∨
      (key (G.vertex a.1 a.2) = key (G.vertex b.1 b.2) ∧ num _ ⟨a, rfl⟩ < num _ ⟨b, rfl⟩) :=
  Prod.Lex.toLex_lt_toLex

namespace Rotation

open Equiv HyperbolicObstruction.PictureSwitch PlanarPatch

variable {G} (ρ : G.Rotation)

theorem nonempty_ports_of_connected [Nonempty E] (hc : (underlying G.tail G.head).Connected)
    (v : V) : Nonempty (G.Port v) := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨(Classical.choice ‹Nonempty E›, false), Subsingleton.elim _ _⟩
  | inr h => exact ports_nonempty hc.preconnected v

variable [DecidableEq E] [Fintype E]

omit [DecidableEq E] [Fintype E] in
/-- Every vertex-cycle in the picture is the cycle of an original vertex. -/
theorem vertexCycle_bijective (hp : ∀ v, Nonempty (G.Port v)) :
    Function.Bijective (ρ.vertexCycle hp) := by
  refine ⟨ρ.vertexCycle_injective hp, ?_⟩
  intro a
  induction a using Quotient.inductionOn with
  | h p => exact ⟨G.vertex p.1 p.2, ρ.vertexCycle_port hp p⟩

omit [DecidableEq E] in
/-- All the darts of a connected graph with edges belong to a single
component of the picture. -/
theorem picture_component_card [Nonempty E] (hc : (underlying G.tail G.head).Connected) :
    Nat.card (Quotient ρ.picture.components) = 1 := by
  let hp := nonempty_ports_of_connected hc
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk _ (Classical.choice ‹Nonempty E›, false)⟩⟩
  intro a b
  induction a,b using Quotient.inductionOn₂ with
  | h p q =>
    apply Quotient.sound
    apply (ρ.picture.underlying_reachable_iff p q).mp
    have h := (hc (G.vertex p.1 p.2) (G.vertex q.1 q.2)).map (ρ.graphHom hp)
    change ρ.picture.underlyingGraph.Reachable (ρ.vertexCycle hp (G.vertex p.1 p.2))
      (ρ.vertexCycle hp (G.vertex q.1 q.2)) at h
    simpa only [vertexCycle_port] using h

variable [Fintype V]

/-- The vertex term in the side-pairing Euler formula is the graph's actual
vertex count when every vertex is incident to a port. -/
theorem picture_vertex_count (hp : ∀ v, Nonempty (G.Port v)) :
    cycles ρ.picture.vertex = (Fintype.card V : ℤ) := by
  rw [cycles_eq_card_classes]
  have he := Nat.card_congr (Equiv.ofBijective (ρ.vertexCycle hp) (ρ.vertexCycle_bijective hp))
  exact_mod_cast he.symm.trans Nat.card_eq_fintype_card

omit [DecidableEq E] [Fintype E] in
private theorem isolated_vertex_card [IsEmpty E] (hc : (underlying G.tail G.head).Connected) :
    Fintype.card V = 1 := by
  have hg : underlying G.tail G.head = ⊥ := by
    ext v w
    simp [underlying]
  rw [hg] at hc
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_eq_one_iff_unique.mpr (SimpleGraph.connected_bot_iff.mp hc)

omit [Fintype V] in
private theorem picture_genusZero_of_no_edges [IsEmpty E] : ρ.picture.GenusZero := by
  simp [PictureMap.GenusZero, PictureMap.euler, cycles_eq_card_classes]

/-- With the manuscript's single-face convention on the isolated vertex, the
reported graph counts test precisely genus zero of the connected rotation system. -/
theorem certifiedEuler_iff_genusZero [LinearOrder (E × Bool)]
    (hc : (underlying G.tail G.head).Connected) {record : (E × Bool) → (E × Bool) × ℕ}
    (h : PlanarFace.Valid ρ.picture.face record) :
    (Fintype.card V : ℤ) - Fintype.card E + PlanarFace.faceCount record = 2 ↔ ρ.picture.GenusZero := by
  cases isEmpty_or_nonempty E with
  | inl hE =>
    rw [isolated_vertex_card hc]
    simp [PlanarFace.faceCount_dartless, ρ.picture_genusZero_of_no_edges]
  | inr hE =>
    have hcounts := ρ.picture_vertex_count (nonempty_ports_of_connected hc)
    have hfaces := PlanarFace.faceCount_eq_cycles h
    rw [hfaces, ← hcounts, PictureMap.GenusZero, PictureMap.euler, ρ.picture_component_card hc]
    simp only [cycles_eq_card_classes, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    omega

end Rotation
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarFaceTotals.lean
section

/-! # The root Euler test from local port counts

At a vertex each outgoing port contributes one wire, and each port reporting
itself as face minimum contributes one marked dart. The two subtree totals
aggregate these local contributions. A connected map whose root has no ports
uses the single exterior face.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : PortGraph V E) {r : V} {parent : V → V} {depth total : V → ℕ}

/-- The wire contribution counts only tail ports at this vertex. -/
def edgeWeight (v : V) : ℕ :=
  (univ.filter (fun p : G.Port v => p.val.2 = false)).card

theorem edgeTotal_root_eq (ht : SubtreeTotals r parent (edgeWeight G) total) :
    total r = Fintype.card E := by
  simp only [SubtreeTotals, edgeWeight, count_tail_ports] at ht
  exact rootTotal_eq_card_fibers (s := univ) (owner := G.tail) (parent := parent) ht

theorem edgeTotal_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (edgeWeight G) total) (v : V) : total v ≤ Fintype.card E :=
  (subtreeTotal_le_root hd ht v).trans_eq (edgeTotal_root_eq G ht)

/-- The adjustment for a root of degree zero uses only its own port count. -/
def observedFaces (root : V) (rawFaces : ℕ) : ℕ :=
  if Fintype.card (G.Port root) = 0 then 1 else rawFaces

variable [LinearOrder (E × Bool)]

/-- The face contribution counts the ports reporting themselves as the minimum. -/
def faceWeight (record : E × Bool → (E × Bool) × ℕ) (v : V) : ℕ :=
  (univ.filter (fun p : G.Port v => (record p.val).1 = p.val)).card

/-- The raw face total counts each reported minimum once at its own vertex. -/
theorem rawFaceTotal_root_eq (record : E × Bool → (E × Bool) × ℕ)
    (ht : SubtreeTotals r parent (faceWeight G record) total) :
    total r = (univ.filter (fun d => (record d).1 = d)).card := by
  let _ : DecidableEq E := Classical.decEq E
  let marked := univ.filter (fun d => (record d).1 = d)
  have hweight (v : V) : faceWeight G record v =
      (marked.filter (fun p => G.vertex p.1 p.2 = v)).card := by
    rw [← count_marked_ports G marked v]
    apply congrArg card
    ext p
    simp [marked]
  calc
    total r = marked.card := rootTotal_eq_card_fibers (s := marked)
      (owner := fun p : E × Bool => G.vertex p.1 p.2) (parent := parent)
      (by simpa only [SubtreeTotals, hweight] using ht)
    _ = _ := congrArg card (by ext d; simp [marked])

theorem rawFaceTotal_le_card (record : E × Bool → (E × Bool) × ℕ)
    (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (faceWeight G record) total) (v : V) :
    total v ≤ Fintype.card (E × Bool) :=
  (subtreeTotal_le_root hd ht v).trans ((rawFaceTotal_root_eq G record ht).le.trans (card_le_univ _))

/-- The root recovers precisely the face count including the isolated vertex. -/
theorem observedFaces_eq_faceCount (hc : (underlying G.tail G.head).Connected)
    {record : E × Bool → (E × Bool) × ℕ} (ht : SubtreeTotals r parent (faceWeight G record) total) :
    observedFaces G r (total r) = PlanarFace.faceCount record := by
  cases isEmpty_or_nonempty E with
  | inl hempty =>
    simp [observedFaces, PlanarFace.faceCount_dartless]
  | inr hne =>
    have := PortGraph.Rotation.nonempty_ports_of_connected hc r
    simp [observedFaces, PlanarFace.faceCount, rawFaceTotal_root_eq G record ht]

/-- Checking the three local aggregate records at the root implements the
integer Euler test on the rotation system. -/
theorem rootEuler_iff_genusZero [DecidableEq E] (ρ : G.Rotation)
    (hc : (underlying G.tail G.head).Connected) {record : E × Bool → (E × Bool) × ℕ}
    (hrec : PlanarFace.Valid ρ.picture.face record) {size edges faces : V → ℕ}
    (hs : SubtreeTotals r parent (fun _ => 1) size)
    (he : SubtreeTotals r parent (edgeWeight G) edges)
    (hf : SubtreeTotals r parent (faceWeight G record) faces) :
    (size r : ℤ) - edges r + observedFaces G r (faces r) = 2 ↔ ρ.picture.GenusZero := by
  rw [root_subtreeSize_eq_card hs, edgeTotal_root_eq G he, observedFaces_eq_faceCount G hc hf]
  exact ρ.certifiedEuler_iff_genusZero hc hrec

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPin/GridPinGeometry.lean
section

/-! # The rooted rectangular grid with numbered ports

Horizontal edges point to the right, and vertical edges point down. At a
crossing the ports appear in left, top, right, bottom order. Each end of
a line has a single port.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace GridPin

open PortGraph

abbrev Vertex (m n : ℕ) := (Fin m × Bool) ⊕ ((Fin n × Bool) ⊕ (Fin m × Fin n))
abbrev Edge (m n : ℕ) := (Fin m × Fin (n+1)) ⊕ (Fin n × Fin (m+1))

variable {m n : ℕ}

abbrev rowEnd (i : Fin m) (b : Bool) : Vertex m n := Sum.inl (i,b)
abbrev colEnd (j : Fin n) (b : Bool) : Vertex m n := Sum.inr (Sum.inl (j,b))
abbrev cell (i : Fin m) (j : Fin n) : Vertex m n := Sum.inr (Sum.inr (i,j))
abbrev hor (i : Fin m) (k : Fin (n+1)) : Edge m n := Sum.inl (i,k)
abbrev ver (j : Fin n) (k : Fin (m+1)) : Edge m n := Sum.inr (j,k)

def graph (m n : ℕ) : PortGraph (Vertex m n) (Edge m n) where
  tail := Sum.elim (fun (i,k) => Fin.cases (rowEnd i false) (cell i) k)
    (fun (j,k) => Fin.cases (colEnd j false) (fun i => cell i j) k)
  head := Sum.elim (fun (i,k) => Fin.lastCases (rowEnd i true) (cell i) k)
    (fun (j,k) => Fin.lastCases (colEnd j true) (fun i => cell i j) k)

abbrev arity : Vertex m n → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr _) => 4

def dart : (v : Vertex m n) → Fin (arity v) → Edge m n × Bool
  | .inl (i,false), _ => (hor i 0,false)
  | .inl (i,true), _ => (hor i (Fin.last n),true)
  | .inr (.inl (j,false)), _ => (ver j 0,false)
  | .inr (.inl (j,true)), _ => (ver j (Fin.last m),true)
  | .inr (.inr (i,j)), r => ![(hor i j.castSucc,true), (ver j i.castSucc,true),
                                (hor i j.succ,false), (ver j i.succ,false)] r

theorem dart_incident (v : Vertex m n) (r : Fin (arity v)) :
    (graph m n).vertex (dart v r).1 (dart v r).2 = v := by
  rcases v with ⟨i, _|_⟩ | (⟨j, _|_⟩ | ⟨i,j⟩)
  all_goals first | rfl | (change Fin 4 at r; fin_cases r <;> simp [dart, PortGraph.vertex, graph]) |
    simp [dart, PortGraph.vertex, graph]

private theorem dart_injective (v : Vertex m n) : Function.Injective (dart v) := by
  rcases v with ⟨i,b⟩ | (⟨j,b⟩ | ⟨i,j⟩)
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact fun _ _ _ => Subsingleton.elim _ _
  · change Function.Injective (fun r : Fin 4 => dart (cell i j) r)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [dart]

private theorem dart_surjective (p : Edge m n × Bool) :
    ∃ r, dart ((graph m n).vertex p.1 p.2) r = p := by
  rcases p with ⟨⟨i,k⟩ | ⟨j,k⟩, _|_⟩
  · induction k using Fin.cases with
    | zero => exact ⟨(0 : Fin 1),rfl⟩
    | succ k => exact ⟨(2 : Fin 4),rfl⟩
  · change ∃ r, dart (Fin.lastCases (rowEnd i true) (cell i) k) r = _
    induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ⟨(0 : Fin 1), rfl⟩
    | cast k => rw [Fin.lastCases_castSucc]; exact ⟨(0 : Fin 4),rfl⟩
  · induction k using Fin.cases with
    | zero => exact ⟨(0 : Fin 1),rfl⟩
    | succ k => exact ⟨(3 : Fin 4),rfl⟩
  · change ∃ r, dart (Fin.lastCases (colEnd j true) (fun i => cell i j) k) r = _
    induction k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact ⟨(0 : Fin 1), rfl⟩
    | cast k => rw [Fin.lastCases_castSucc]; exact ⟨(1 : Fin 4),rfl⟩

/-- The four crossing ports are explicitly numbered. Unary vertices have number zero. -/
noncomputable def ports (v : Vertex m n) : Fin (arity v) ≃ (graph m n).Port v :=
  Equiv.ofBijective (fun r => ⟨dart v r, dart_incident v r⟩)
    ⟨fun _ _ h => dart_injective v (congrArg Subtype.val h), by
      rintro ⟨p,rfl⟩
      obtain ⟨r,hr⟩ := dart_surjective p
      exact ⟨r, Subtype.ext hr⟩⟩

theorem port_card (v : Vertex m n) : Fintype.card ((graph m n).Port v) = arity v := by
  simpa using Fintype.card_congr (ports v).symm

noncomputable def numbering (m n : ℕ) : (graph m n).Numbering :=
  fun v => (ports v).symm.trans (finCongr (port_card v).symm)

theorem degree_bound (v : Vertex m n) : Fintype.card ((graph m n).Port v) ≤ 4 := by
  rw [port_card]
  rcases v with _ | (_ | _) <;> simp [arity]

theorem vertex_count (m n : ℕ) : Fintype.card (Vertex m n) = m*n + 2*(m+n) := by
  simp [Vertex]
  omega

theorem edge_count (m n : ℕ) : Fintype.card (Edge m n) = m*(n+1) + n*(m+1) := by
  simp [Edge]

@[simp] theorem hor_tail_zero (i : Fin m) :
    (graph m n).tail (hor i 0) = rowEnd i false := rfl
@[simp] theorem hor_tail_succ (i : Fin m) (j : Fin n) :
    (graph m n).tail (hor i j.succ) = cell i j := rfl
@[simp] theorem hor_head_last (i : Fin m) :
    (graph m n).head (hor i (Fin.last n)) = rowEnd i true := by
  simp [graph, hor, Fin.lastCases_last]
@[simp] theorem hor_head_cast (i : Fin m) (j : Fin n) :
    (graph m n).head (hor i j.castSucc) = cell i j := by
  simp [graph, hor, Fin.lastCases_castSucc]
@[simp] theorem ver_tail_zero (j : Fin n) :
    (graph m n).tail (ver j 0) = colEnd j false := rfl
@[simp] theorem ver_tail_succ (j : Fin n) (i : Fin m) :
    (graph m n).tail (ver j i.succ) = cell i j := rfl
@[simp] theorem ver_head_last (j : Fin n) :
    (graph m n).head (ver j (Fin.last m)) = colEnd j true := by
  simp [graph, ver, Fin.lastCases_last]
@[simp] theorem ver_head_cast (j : Fin n) (i : Fin m) :
    (graph m n).head (ver j i.castSucc) = cell i j := by
  simp [graph, ver, Fin.lastCases_castSucc]

private theorem forward (e : Edge m n) :
    (graph m n).Adj ((graph m n).tail e) ((graph m n).head e) :=
  ⟨e, false, rfl, rfl⟩

private theorem backward (e : Edge m n) :
    (graph m n).Adj ((graph m n).head e) ((graph m n).tail e) :=
  ⟨e, true, rfl, rfl⟩

/-- Every grid vertex is reachable from the first crossing when both classes are nonempty. -/
theorem connected (m n : ℕ) : (graph (m+1) (n+1)).ConnectedFrom (cell 0 0) := by
  let G := graph (m+1) (n+1)
  have vert (j : Fin (n+1)) (i : Fin m) : G.Adj (cell i.castSucc j) (cell i.succ j) := by
    have h := forward (ver j i.castSucc.succ)
    rw [ver_tail_succ, Fin.succ_castSucc, ver_head_cast] at h
    exact h
  have horiz (i : Fin (m+1)) (j : Fin n) : G.Adj (cell i j.castSucc) (cell i j.succ) := by
    have h := forward (hor i j.castSucc.succ)
    rw [hor_tail_succ, Fin.succ_castSucc, hor_head_cast] at h
    exact h
  have cross (i : Fin (m+1)) (j : Fin (n+1)) : Relation.ReflTransGen G.Adj (cell 0 0) (cell i j) := by
    have col0 (i : Fin (m+1)) : Relation.ReflTransGen G.Adj (cell 0 0) (cell i 0) :=
      Fin.inductionOn i .refl fun t ih => ih.tail (vert 0 t)
    exact Fin.inductionOn j (col0 i) fun t ih => ih.tail (horiz i t)
  rintro (⟨i,_|_⟩ | (⟨j,_|_⟩ | ⟨i,j⟩))
  · apply (cross i 0).tail
    have h := backward (hor i (0 : Fin (n+1)).castSucc)
    rw [hor_head_cast, Fin.castSucc_zero, hor_tail_zero] at h
    exact h
  · apply (cross i (Fin.last n)).tail
    have h := forward (hor i (Fin.last n).succ)
    rw [hor_tail_succ, Fin.succ_last, hor_head_last] at h
    exact h
  · apply (cross 0 j).tail
    have h := backward (ver j (0 : Fin (m+1)).castSucc)
    rw [ver_head_cast, Fin.castSucc_zero, ver_tail_zero] at h
    exact h
  · apply (cross (Fin.last m) j).tail
    have h := forward (ver j (Fin.last m).succ)
    rw [ver_tail_succ, Fin.succ_last, ver_head_last] at h
    exact h
  · exact cross i j

end GridPin

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/RootedMap.lean
section

/-! # The finite set of rooted, numbered spherical maps

A map includes the edge directions and the consecutive numbers of all ports.
A drawing supplies no extra data. The root and port numbers make the
isomorphism between any two named presentations unique.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph

variable {V E W D X Y : Type*}

/-- A connected, rooted, oriented multigraph with at most four numbered ports
at each vertex. The root supplies a vertex even when the graph has no edges. -/
structure RootedMap (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] where
  graph : PortGraph V E
  root : V
  num : graph.Numbering
  degree : ∀ v, Fintype.card (graph.Port v) ≤ 4
  connected : graph.ConnectedFrom root

namespace RootedMap

variable [Fintype V] [Fintype E] [DecidableEq V]
variable [Fintype W] [Fintype D] [DecidableEq W]
variable [Fintype X] [Fintype Y] [DecidableEq X]
variable (M : RootedMap V E) (H : RootedMap W D)

/-- The genus of the rotation determined by the numbering is zero. -/
def Spherical [DecidableEq E] : Prop := M.num.rotation.picture.GenusZero

/-- The root flag and port directions read in order of the port numbers. -/
def typeAt (v : V) : MapType where
  degree := ⟨_, Nat.lt_succ_of_le (M.degree v)⟩
  root := decide (v = M.root)
  direction i := ((M.num v).symm i).val.2

/-- Number of the given end of an oriented edge at its incident vertex. -/
def portNumber (e : E) (b : Bool) : ℕ := (M.num _ ⟨(e,b),rfl⟩).val

theorem portNumber_injective {e d : E} {b : Bool}
    (hv : M.graph.vertex e b = M.graph.vertex d b)
    (hn : M.portNumber e b = M.portNumber d b) : e = d := by
  have h := port_eq_of_number_eq' ⟨(e,b),rfl⟩ ⟨(d,b),rfl⟩ hv hn
  exact congrArg Prod.fst h
where
  port_eq_of_number_eq' {v w : V} (p : M.graph.Port v) (q : M.graph.Port w)
      (h : v = w) (hs : (M.num v p).val = (M.num w q).val) : p.val = q.val := by
    subst w
    exact congrArg Subtype.val ((M.num v).injective (Fin.ext hs))

/-- A named presentation satisfies the graph-level Euler test exactly when it
is spherical, including the convention at an isolated root. -/
theorem spherical_iff_euler [DecidableEq E] [LinearOrder (E × Bool)]
    {record : E × Bool → (E × Bool) × ℕ}
    (h : PlanarFace.Valid M.num.rotation.picture.face record) :
    M.Spherical ↔ (Fintype.card V : ℤ) - Fintype.card E + PlanarFace.faceCount record = 2 :=
  (M.num.rotation.certifiedEuler_iff_genusZero
    (PlanarPatch.underlying_connected_of_connectedFrom _ _ M.connected) h).symm

/-- A map isomorphism preserves the root, orientation, and each port number. -/
@[ext] structure Iso where
  vertex : V ≃ W
  edge : E ≃ D
  incidence : ∀ e b, vertex (M.graph.vertex e b) = H.graph.vertex (edge e) b
  root : vertex M.root = H.root
  number : ∀ e b, M.portNumber e b = H.portNumber (edge e) b

namespace Iso

variable {M H} {T : RootedMap X Y}

def refl (M : RootedMap V E) : Iso M M :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

def symm (f : Iso M H) : Iso H M where
  vertex := f.vertex.symm
  edge := f.edge.symm
  incidence e b := by
    apply f.vertex.injective
    simpa using (f.incidence (f.edge.symm e) b).symm
  root := f.vertex.symm_apply_eq.mpr f.root.symm
  number e b := by simpa using (f.number (f.edge.symm e) b).symm

def trans (f : Iso M H) (g : Iso H T) : Iso M T where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  incidence e b := (congrArg g.vertex (f.incidence e b)).trans (g.incidence _ _)
  root := (congrArg g.vertex f.root).trans g.root
  number e b := (f.number e b).trans (g.number _ _)

/-- The isomorphism supplies the incidence-by-incidence covering used in
the pinning argument. -/
def covering (f : Iso M H) : Covering M.graph H.graph where
  vertexName := f.vertex
  edgeName := f.edge
  incidence := f.incidence
  lift d b v hv := by
    refine ⟨f.edge.symm d, ⟨f.vertex.injective ?_, f.edge.apply_symm_apply _⟩, ?_⟩
    · simpa [f.incidence] using hv.symm
    · exact fun e he => f.edge.eq_symm_apply.mpr he.2

/-- Pinning identifies even parallel edges and the separate ports of loops. -/
instance : Subsingleton (Iso M H) where
  allEq f g := by
    obtain ⟨hv,he⟩ := f.covering.names_unique g.covering H.portNumber
      (fun _ _ _ => H.portNumber_injective) (fun e b => (f.number e b).symm.trans (g.number e b))
      M.connected (f.root.trans g.root.symm)
    exact Iso.ext (Equiv.ext (congrFun hv)) (Equiv.ext (congrFun he))

/-- A consistent covering preserving the numbered ports, with exactly one
preimage of the root, identifies the two maps. -/
def ofCovering (f : Covering M.graph H.graph) (root : f.vertexName M.root = H.root)
    (pinned : ∃! v, f.vertexName v = H.root)
    (number : ∀ e b, M.portNumber e b = H.portNumber (f.edgeName e) b) :
    Iso M H :=
  let h := f.bijective_names H.connected pinned
  ⟨Equiv.ofBijective _ h.1, Equiv.ofBijective _ h.2, f.incidence, root, number⟩

end Iso

private instance : Finite (PortGraph V E) :=
  Finite.of_injective (fun G : PortGraph V E => (G.tail, G.head)) (by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    simpa using h)

instance : Finite (RootedMap V E) :=
  Finite.of_injective (fun M : RootedMap V E => (⟨M.graph, (M.root, M.num)⟩ :
    Σ G : PortGraph V E, V × G.Numbering)) (by
      rintro ⟨G,r,n,d,c⟩ ⟨G',r',n',d',c'⟩ h
      cases h
      rfl)

end RootedMap

/-- A representative with finite integer vertex and edge names. Both
cardinalities are bounded because each edge uses two ports. -/
structure MapRep (N : ℕ) where
  vertexCount : Fin (N+1)
  edgeCount : Fin (2*N+1)
  map : RootedMap (Fin vertexCount.val) (Fin edgeCount.val)
  spherical : map.Spherical

namespace MapRep

variable {N : ℕ}

instance : Finite (MapRep N) :=
  Finite.of_injective (fun M : MapRep N => (⟨M.vertexCount, M.edgeCount, M.map⟩ :
    Σ n : Fin (N+1), Σ e : Fin (2*N+1), RootedMap (Fin n.val) (Fin e.val))) (by
      rintro ⟨v,e,m,h⟩ ⟨v',e',m',h'⟩ h
      cases h
      rfl)

def isoSetoid (N : ℕ) : Setoid (MapRep N) where
  r M H := Nonempty (RootedMap.Iso M.map H.map)
  iseqv := ⟨fun M => ⟨.refl M.map⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end MapRep

/-- The manuscript's finite set `𝓜_N` of spherical maps up to isomorphism. -/
abbrev MapClass (N : ℕ) := Quotient (MapRep.isoSetoid N)

namespace MapClass

variable {N : ℕ}

noncomputable instance : Fintype (MapClass N) := Fintype.ofFinite _

/-- Equality of map classes is equivalent to an incidence-, numbering-, and
root-preserving isomorphism of their representatives. -/
theorem eq_iff_iso (M H : MapRep N) :
    (Quotient.mk (MapRep.isoSetoid N) M = Quotient.mk _ H) ↔ Nonempty (RootedMap.Iso M.map H.map) :=
  Quotient.eq

end MapClass
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end
