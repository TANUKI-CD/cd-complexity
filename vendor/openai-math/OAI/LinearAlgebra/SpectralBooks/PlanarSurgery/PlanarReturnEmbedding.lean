-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnWord
import OAI.LinearAlgebra.SpectralBooks.Sector
import OAI.LinearAlgebra.SpectralBooks.StudentThreshold
import OAI.LinearAlgebra.SpectralBooks.Fermion.WickKernel
import OAI.LinearAlgebra.SpectralBooks.MachineLookup
import OAI.LinearAlgebra.SpectralBooks.SpectralBookConstruction
import OAI.LinearAlgebra.SpectralBooks.SectorTriangle
import OAI.Geometry.HyperbolicGroups.DipoleStepChain

-- OAI/LinearAlgebra/SpectralBooks/SectorRays.lean
section

/-! # Euclidean sectors spanned by rays of linear separation -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- The pullback of ambient distance between points of the ray sector is a seminorm. -/
theorem sectorMap_ray_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c : ℝ}
    (ha : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r : ℝ, 0 ≤ r → dist (a r) (b r) = r*c) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q, 0 ≤ p → 0 ≤ q →
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p - q) := by
  let H := sectorMap g a b
  have hdom {p : ℝ × ℝ} (hp : 0 ≤ p) : p ∈ sectorDomain (Ici 0) :=
    ⟨hp.1, hp.2, add_nonneg hp.1 hp.2⟩
  have hfrac (p q : ℝ × ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Ici (0 : ℝ))
      (fun r hr s hs ↦ ha r s hr hs) (fun r hr s hs ↦ hb r s hr hs)
      (fun r hr ↦ (hsep r hr).trans (mul_comm r c)) (hdom hp) (hdom hq) ht]
    exact sectorSegment_fraction g _ _ ht
  apply quadrant_seminorm_of_affine H
  · exact fun p q hp hq _ ht ↦ (hfrac p q hp hq ht).1
  · intro z p q hz hp hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac z p hz hp ht) (hfrac z q hz hq ht)

/-- Linear separation of two Busemann rays gives the Euclidean law of cosines
when every finitely realized normed space obeys spectral norm rigidity. -/
theorem quadraticRaySectors_of_normRigidity (g : IsGeodesic X)
    (hB : SectorBusemann X) (hX : SectorNormRigidity X) : QuadraticRaySectors X := by
  intro a b A B c ho ha hb hsep t ht
  let H := sectorMap g a b
  obtain ⟨N, hN⟩ := sectorMap_ray_seminorm g hB ha hb hsep
  change ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p-q) at hN
  have haxes (r : ℝ) (hr : 0 ≤ r) : H (r,0) = a r ∧ H (0,r) = b r :=
    sectorMap_axes g (D := Ici 0) (fun s hs ↦ (hsep s hs).trans (mul_comm s c)) hr hr
  have hzero : H 0 = a 0 := (haxes 0 le_rfl).1
  let e : ℝ × ℝ := (1,0)
  let f : ℝ × ℝ := (0,1)
  have he : 0 ≤ e := ⟨zero_le_one, le_rfl⟩
  have hf : 0 ≤ f := ⟨le_rfl, zero_le_one⟩
  have ha₁ : N e = A := by
    have hh := hN e 0 he le_rfl
    rw [sub_zero] at hh
    rw [←hh, (haxes 1 zero_le_one).1, hzero, ha 1 0 zero_le_one le_rfl]
    norm_num
  have hb₁ : N f = B := by
    have hh := hN f 0 hf le_rfl
    rw [sub_zero] at hh
    rw [←hh, (haxes 1 zero_le_one).2, hzero, ho, hb 1 0 zero_le_one le_rfl]
    norm_num
  have hc₁ : N (e-f) = c := by
    rw [← hN _ _ he hf, (haxes 1 zero_le_one).1, (haxes 1 zero_le_one).2, hsep 1 zero_le_one,
      one_mul]
  have hte : t • e = (t,0) := by simp [e]
  have hdiag := quadrant_seminorm_sq_of_rigidity hX H N hN e f t 1
  simp only [one_smul, one_pow, one_mul, mul_one] at hdiag
  rw [←hN _ _ (smul_nonneg ht.le he) hf, hte, (haxes t ht.le).1, (haxes 1 zero_le_one).2,
    ha₁, hb₁, hc₁] at hdiag
  simpa only [mul_pow] using hdiag

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Rigidity.lean
section

/-! # From shifted crossing costs to spectral curvature

The shifted crossing bounds imply rigidity of the norm on every finite-dimensional
spectral normed patch. Applying rigidity to tangent sectors gives CAT(0) for
a geodesic spectral space satisfying Busemann comparison together with its blow-ups.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

/-- The two crossed placements force the norm to come from a real inner product. -/
theorem ShiftedCrossingCost.innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (cost : ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨InnerProductSpace.ofNorm ℝ (fun a b ↦ ?_)⟩
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  | inr h =>
    apply innerProductSpace_of_dualBallParallelogramLe
    exact fun t u ht hu ↦ dualBall_crossingBound_of_smooth t u
      (fun _ _ _ _ hx hy hf hg ↦ cost.smooth_dual hx hy hf hg ht hu)

/-- A common start in Busemann's four-endpoint estimate gives radial contraction. -/
theorem SectorBusemann.radial {X : Type*} [MetricSpace X]
    (hB : SectorBusemann X) : RadialBusemann X := by
  intro o x y a b ha hb t ht
  have hf {p : X} {r : ℝ → X} (hr : IsSegment r o p) : SectorFraction o p (r t) t := by
    refine ⟨hr.dist_from_source ht, ?_⟩
    have hh := hr.2.2 t ht 1 (by norm_num)
    simpa [hr.2.1, abs_of_nonpos (sub_nonpos.mpr ht.2)] using hh
  simpa using hB o x o y (a t) (b t) t ht (hf ha) (hf hb)

variable {K X : Type*} [Field K] [MetricSpace X]

/-- A positively scaled realization of each finite configuration suffices for
norm rigidity in a spectral space, given the two-cut asymptotic price comparison. -/
theorem SpectralPlacementPrices.normRigidity_of_shiftedCost
    (P : SpectralPlacementPrices K X)
    (hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E) : ScaledSectorNormRigidity X := by
  intro E _ _ _ h
  obtain ⟨Q⟩ := spectralPrices_of_finite_scaled_models h P
  exact (hc E Q).innerProductSpace

/-- Whole-segment comparison follows from the crossed-wire cost test in each normed
space and Busemann convexity both in the space and in its infinitesimal rescalings. -/
theorem SpectralPlacementPrices.catZero_of_shiftedCost (P : SpectralPlacementPrices K X)
    (g : IsGeodesic X) (hB : SectorBusemann X)
    (hB' : ∀ o : X, SectorBusemann (CurvatureBlowup.Space o))
    (hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E) : CATZero X := by
  apply catZero_of_quadratic_blowups g hB.radial
  intro o
  apply quadraticRaySectors_of_normRigidity (CurvatureBlowup.isGeodesic g o) (hB' o)
  intro E _ _ _ hE
  let Q := Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o P
  obtain ⟨R⟩ := hE.spectralPrices Q
  exact (hc E R).innerProductSpace

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SectorTriangleMetric.lean
section

/-! # The metric of a bounded Euclidean sector, including degenerate sectors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

/-- All squared distances on the closed parameter triangle agree with the Euclidean
quadratic form determined by the two radial speeds and the equal-radius separation.
This includes the semidefinite case in which some parameter points coincide. -/
theorem sectorMap_triangle_dist_sq {X : Type*} [MetricSpace X]
    (g : IsGeodesic X) (hB : SectorBusemann X) (hX : ScaledSectorNormRigidity X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R)) (hq : q ∈ sectorDomain (Icc 0 R)) :
    dist (sectorMap g a b p) (sectorMap g a b q) ^ 2 =
      (p.1-q.1)^2*A^2 + (p.2-q.2)^2*B^2 + (p.1-q.1)*(p.2-q.2)*(A^2+B^2-c^2) := by
  classical
  let H := sectorMap g a b
  let C := sectorDomain (Icc 0 R)
  obtain ⟨N, hN⟩ := sectorMap_triangle_seminorm g hB hR ha hb hsep
  change ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) at hN
  have hfit {I : Type} [Fintype I] (u : I → ℝ × ℝ) :
      ∃ k : ℝ × ℝ, ∃ s : ℝ, 0 < s ∧ ∀ i, k+s • u i ∈ C := by
    obtain ⟨k,s,hs,hk⟩ := exists_scaled_configuration_in_open
      (sectorDomain_Icc_interior_nonempty hR) isOpen_interior (Finset.univ.image u)
    exact ⟨k,s,hs,fun i ↦ interior_subset (hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  let e : ℝ × ℝ := (1,0)
  let f : ℝ × ℝ := (0,1)
  have he : R • e = (R,0) := by simp [e]
  have hf : R • f = (0,R) := by simp [f]
  have hRe : R • e ∈ C := by
    rw [he]
    exact ⟨hR.le, le_rfl, by simpa using hR.le, by simp⟩
  have hRf : R • f ∈ C := by
    rw [hf]
    exact ⟨le_rfl, hR.le, by simpa using hR.le, by simp⟩
  have h0 : (0 : ℝ × ℝ) ∈ C := ⟨le_rfl, le_rfl, by norm_num, by simpa using hR.le⟩
  have hR' : R ∈ Icc 0 R := ⟨hR.le, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
  have haxes (r : ℝ) (hr : r ∈ Icc 0 R) : H (r,0) = a r ∧ H (0,r) = b r :=
    sectorMap_axes g hsep hr.1 hr
  have ha0 : H 0 = a 0 := (haxes 0 h0').1
  have hb0 : H 0 = b 0 := (haxes 0 h0').2
  have hA := hN _ hRe _ h0
  rw [sub_zero, map_smul_eq_mul, Real.norm_of_nonneg hR.le, he, (haxes R hR').1,
    ha0, ha R hR' 0 h0', sub_zero, abs_of_pos hR] at hA
  have hB' := hN _ hRf _ h0
  rw [sub_zero, map_smul_eq_mul, Real.norm_of_nonneg hR.le, hf, (haxes R hR').2,
    hb0, hb R hR' 0 h0', sub_zero, abs_of_pos hR] at hB'
  have hc := hN _ hRe _ hRf
  rw [←smul_sub, map_smul_eq_mul, Real.norm_of_nonneg hR.le, he, hf, (haxes R hR').1,
    (haxes R hR').2, hsep R hR', mul_comm c R] at hc
  have heN := (mul_left_cancel₀ hR.ne' hA).symm
  have hfN := (mul_left_cancel₀ hR.ne' hB').symm
  have hdN := (mul_left_cancel₀ hR.ne' hc).symm
  have hid : (p.1-q.1) • e - (q.2-p.2) • f = p-q := by ext <;> simp [e, f]
  have hpoly := patch_seminorm_sq_of_rigidity hX hfit H N hN e f (p.1-q.1) (q.2-p.2)
  rw [hid, heN, hfN, hdN, ←hN _ hp _ hq] at hpoly
  change dist (H p) (H q) ^ 2 = _
  rw [hpoly]
  ring

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SectorEquality.lean
section

/-! # The equality case of the squared midpoint inequality -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- The closed sector spanned by two segments of unit parameter length has
Euclidean distances, with all coefficients fixed by the distances at the vertices. -/
def EuclideanSegmentSector (g : IsGeodesic X) (a b : ℝ → X) (m x z : X) : Prop :=
  ∀ p ∈ sectorDomain (Icc 0 1), ∀ q ∈ sectorDomain (Icc 0 1),
    dist (sectorMap g a b p) (sectorMap g a b q) ^ 2 =
      (p.1-q.1)^2 * dist m x ^ 2 + (p.2-q.2)^2 * dist m z ^ 2 +
      (p.1-q.1)*(p.2-q.2)*(dist m x ^ 2 + dist m z ^ 2 - dist x z ^ 2)

/-- At equality in the squared midpoint inequality, both sectors between the
midpoint-to-endpoint segments and the segment to the third point are Euclidean.
The conclusion also covers zero-length and collinear sides. -/
theorem euclideanSegmentSectors_of_midpoint_equality (g : IsGeodesic X)
    (hB : SectorBusemann X) (hX : ScaledSectorNormRigidity X)
    {m x y z : X} (hsec : QuadraticRaySectors (CurvatureBlowup.Space m))
    {a b w : ℝ → X} (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2)
    (hsharp : 2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2) :
    EuclideanSegmentSector g a w m x z ∧ EuclideanSegmentSector g b w m y z := by
  have h := (midpoint_comparison_of_quadratic_blowup hB.radial hsec ha hb hw hmx hmy).2 hsharp
  have oneSector {u : X} {r : ℝ → X} (hr : IsSegment r m u)
      (hsep : ∀ t ∈ Icc (0 : ℝ) 1, dist (r t) (w t) = t * dist u z) :
      EuclideanSegmentSector g r w m u z := by
    intro p hp q hq
    exact sectorMap_triangle_dist_sq g hB hX zero_lt_one hr.2.2 hw.2.2
      (fun t ht ↦ (hsep t ht).trans (mul_comm _ _)) hp hq
  exact ⟨oneSector ha fun t ht ↦ (h t ht).1, oneSector hb fun t ht ↦ (h t ht).2⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarSurgery/PlanarReturnEmbedding.lean
section

/-! # The return permutation inside each glued occurrence -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D A S T : Type*} [Fintype D] [Fintype A] (p : Perm D) (q : Perm A)
  (j : S ↪ D) (k : T ↪ A) (hp : Covers p j) (hq : Covers q k)
  (ι : D → A) (ιs : S → T)
  (hturn : ∀ x, ι (p x) = q (ι x)) (hmark : ∀ s, ι (j s) = k (ιs s))
  (hreflect : ∀ x, ι x ∈ Set.range k → x ∈ Set.range j)

include hturn hmark hreflect in
theorem firstStub_map (x : D) : firstStub q k hq (ι x) = ιs (firstStub p j hp x) := by
  induction x using (measure (arrivalTime p j hp)).wf.induction with
  | h x ih =>
    by_cases hx : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := hx
      rw [hmark, firstStub_mark, firstStub_mark]
    · have h₁ : ι x ∉ Set.range k := fun h => hx (hreflect x h)
      have h₂ : arrivalTime p j hp (p x) < arrivalTime p j hp x := by
        rw [arrivalTime_advance p j hp hx]
        exact Nat.lt_succ_self _
      rw [← firstStub_advance q k hq h₁, ← hturn, ← firstStub_advance p j hp hx]
      exact ih _ h₂

include hturn hmark hreflect in
theorem onStubs_map [Fintype S] [Fintype T] (s : S) :
    onStubs q k hq (ιs s) = ιs (onStubs p j hp s) := by
  rw [onStubs_apply, ← hmark, ← hturn]
  exact firstStub_map p q j k hp hq ι ιs hturn hmark hreflect _

/-- Surjectivity on genuine stubs and equality of the local rotation words
identify two maps' returns on the common boundary. -/
theorem onStubs_eq_of_local [Fintype S] {B : Type*} [Fintype B]
    (j' : S ↪ B) (q' : Perm B) (hq' : Covers q' j') {I : Type*} {U : I → Type*}
    [∀ i, DecidableEq (U i)] (index : (i : I) → U i → S)
    (cover : ∀ s, ∃ i u, index i u = s) (word : ∀ i, List (U i))
    (old : ∀ i u, onStubs p j hp (index i u) = index i ((word i).formPerm u))
    (new_ : ∀ i u, onStubs q' j' hq' (index i u) = index i ((word i).formPerm u)) :
    onStubs p j hp = onStubs q' j' hq' := by
  ext s
  obtain ⟨i,u,rfl⟩ := cover s
  exact (old i u).trans (new_ i u).symm

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI

end
