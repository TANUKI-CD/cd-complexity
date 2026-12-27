-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Geometry.IntegralFillings.Geometry.Comparison
import OAI.LinearAlgebra.SpectralBooks.SquaredDistance
import Mathlib.Analysis.Convex.Strong
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import OAI.Geometry.HyperbolicGroups.TangentRay
import OAI.LinearAlgebra.SpectralBooks.BookPlacement
import OAI.Geometry.HyperbolicGroups.MetricProduct
import OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl

-- OAI/LinearAlgebra/SpectralBooks/BookCAT0.lean
section

/-!
# Geodesic uniqueness and squared-distance convexity on the doubled cubes

We use the repository's metric triangle-comparison formulation of CAT(0).
Its squared-distance inequality yields the midpoint identification and the
agreement on the inner cube used in the proof of the book theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

/-- A point at prescribed complementary fractions of the endpoint distance
coincides with the comparison geodesic at the same parameter. -/
theorem cat0_eq_fraction_point
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 → dist (γ a b t) q ^ 2 ≤
      (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    {a b q : X} {t : ℝ} (ht : t ∈ Icc 0 1)
    (ha : dist a q = t * dist a b) (hb : dist b q = (1 - t) * dist a b) :
    γ a b t = q := by
  have h := hγ a b q t ht
  rw [ha, hb] at h
  ring_nf at h
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := γ a b t) (y := q)])

/-- The auxiliary site between the center and an outer corner is their unique
midpoint as soon as both wire distances are bounded by half the total. -/
theorem cat0_auxiliary_midpoint (hX : IsCAT0 X) {a b q : X} {r : ℝ}
    (hab : dist a b = 2 * r) (ha : dist a q ≤ r) (hb : dist b q ≤ r) :
    dist a q = r ∧ dist b q = r ∧
      ∀ p, dist a p ≤ r → dist b p ≤ r → p = q := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have mid {p : X} (h₁ : dist a p ≤ r) (h₂ : dist b p ≤ r) :
      dist a p = r ∧ dist b p = r := by
    have h := dist_triangle a p b
    rw [dist_comm p b, hab] at h
    constructor <;> linarith
  obtain ⟨ha', hb'⟩ := mid ha hb
  refine ⟨ha', hb', fun p hp₁ hp₂ ↦ ?_⟩
  obtain ⟨hp₁', hp₂'⟩ := mid hp₁ hp₂
  have hq := cat0_eq_fraction_point hγ (a := a) (b := b) (q := q) (t := 1 / 2) (by norm_num)
    (by rw [ha', hab]; ring) (by rw [hb', hab]; ring)
  have hp := cat0_eq_fraction_point hγ (a := a) (b := b) (q := p) (t := 1 / 2) (by norm_num)
    (by rw [hp₁', hab]; ring) (by rw [hp₂', hab]; ring)
  exact hp.symm.trans hq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f g : E → X}

/-- The image of a Euclidean line segment in a convex isometric patch follows
the comparison geodesic in the ambient CAT(0) space. -/
private theorem map_lineMap_eq_fraction
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 → dist (γ a b t) q ^ 2 ≤
      (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    (hc : Convex ℝ C) (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Icc 0 1) :
    γ (f x) (f y) t = f (AffineMap.lineMap x y t) := by
  have hz := hc.lineMap_mem hx hy ht
  apply cat0_eq_fraction_point hγ ht
  · rw [hf x hx _ hz, hf x hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
  · rw [hf y hy _ hz, hf x hx _ hy, dist_right_lineMap, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]

/-- Isometric embeddings of a convex Euclidean patch into the same CAT(0)
space agree on the convex hull of any sites at which they agree. -/
theorem cat0_patch_eqOn_convexHull (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y) = dist x y)
    {V : Set E} (hVC : V ⊆ C) (hfg : V.EqOn f g) : (convexHull ℝ V).EqOn f g := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hconv : Convex ℝ {x : E | x ∈ C ∧ f x = g x} := by
    intro x hx y hy a b ha hb hab
    have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have heq := map_lineMap_eq_fraction hγ hc hf hx.1 hy.1 ht
    rw [hx.2, hy.2, map_lineMap_eq_fraction hγ hc hg hx.1 hy.1 ht] at heq
    refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
    simpa only [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using heq.symm
  have hV : V ⊆ {x : E | x ∈ C ∧ f x = g x} := fun v hv ↦ ⟨hVC hv, hfg hv⟩
  exact fun _ hx ↦ (convexHull_min hV hconv hx).2

/-- On a convex isometric patch, the squared distance to any ambient point
is strongly convex with parameter two. -/
theorem cat0_patch_strongConvexOn_dist_sq (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    StrongConvexOn C 2 (fun x ↦ dist (f x) q ^ 2) := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have h := hγ (f x) (f y) q b ht
  rw [map_lineMap_eq_fraction hγ hc hf hx hy ht, AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith, hf x hx y hy, dist_eq_norm] at h
  simpa [mul_comm b a] using h

omit [NormedSpace ℝ E] in
/-- Distance to a fixed point is 1-Lipschitz on an isometric patch. -/
theorem patch_lipschitzOn_dist
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    LipschitzOnWith 1 (fun x ↦ dist (f x) q) C := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simpa [hf _ hx _ hy] using dist_dist_dist_le_left (f x) (f y) q

/-- Distance to a fixed point is convex on a Euclidean patch in a CAT(0) space. -/
theorem cat0_patch_convexOn_dist (hX : IsCAT0 X) (hc : Convex ℝ C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    ConvexOn ℝ C (fun x ↦ dist (f x) q) := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have hstrong := (cat0_patch_strongConvexOn_dist_sq hX hc hf q).2 hx hy ha hb hab
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self, one_mul,
    smul_eq_mul] at hstrong
  have hd := abs_dist_sub_le (f x) (f y) q
  rw [hf _ hx _ hy, dist_eq_norm] at hd
  have hsquare := (sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2)
  have hprod := mul_le_mul_of_nonneg_left hsquare (mul_nonneg ha hb)
  simp only [smul_eq_mul]
  refine (sq_le_sq₀ dist_nonneg
    (add_nonneg (mul_nonneg ha dist_nonneg) (mul_nonneg hb dist_nonneg))).mp ?_
  apply hstrong.trans
  calc
    _ ≤ a * dist (f x) q ^ 2 + b * dist (f y) q ^ 2 -
        a * b * (dist (f x) q - dist (f y) q) ^ 2 := by linarith
    _ = _ := by rw [show a = 1 - b by linarith]; ring

section Cubes

variable {ι : Type*} [Fintype ι]

/-- The finite family of corners of the cube of half-side length `a`. -/
noncomputable def coordinateCubeCorners (ι : Type*) [Fintype ι] (a : ℝ) :
    Finset (EuclideanSpace ℝ ι) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ ({-a, a} : Finset ℝ)).map
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toEmbedding

/-- Each coordinate interval is the segment between its endpoints, so the
coordinate cube is the convex hull of the finite family of sign choices. -/
theorem convexHull_coordinateCubeCorners {a : ℝ} (ha : 0 ≤ a) :
    convexHull ℝ (coordinateCubeCorners ι a : Set (EuclideanSpace ℝ ι)) =
      coordinateCube ι a := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  rw [coordinateCubeCorners, Finset.coe_map, Fintype.coe_piFinset]
  change convexHull ℝ (e.toLinearMap '' _) = _
  rw [← e.toLinearMap.image_convexHull, convexHull_pi]
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by linarith : -a ≤ a)]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact hy j (mem_univ j)
  · intro hx
    exact ⟨WithLp.ofLp x, fun j _ ↦ hx j, rfl⟩

theorem convex_coordinateCube {a : ℝ} (ha : 0 ≤ a) : Convex ℝ (coordinateCube ι a) := by
  rw [← convexHull_coordinateCubeCorners ha]
  exact convex_convexHull _ _

/-- Agreement at the inner corners forces agreement at every point of the
inner cube for two isometries on the doubled cube in the same CAT(0) space. -/
theorem cat0_doubled_charts_agree (hX : IsCAT0 X) {f g : EuclideanSpace ℝ ι → X}
    (hf : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (g x) (g y) = dist x y)
    (hfg : (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)).EqOn f g) :
    (coordinateCube ι 1).EqOn f g := by
  have hcorners : (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
    exact subset_convexHull _ _
  have hinner : coordinateCube ι 1 ⊆ coordinateCube ι 2 :=
    coordinateCube_one_subset_interior_two.trans interior_subset
  rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 1)]
  exact cat0_patch_eqOn_convexHull hX (convex_coordinateCube (by norm_num)) hf hg
    (hcorners.trans hinner) hfg

/-- In the doubled-grid construction each auxiliary corner has wire distances
at most `‖z‖` to the center and to both outer copies of `2z`. These wire bounds
alone identify the two embeddings on the entire inner cube. -/
theorem cat0_doubled_charts_agree_of_auxiliaries (hX : IsCAT0 X)
    {f g : EuclideanSpace ℝ ι → X}
    (hf : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (f x) (f y) = dist x y)
    (hg : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (g x) (g y) = dist x y)
    (hc : f 0 = g 0)
    (ho : ∀ z ∈ coordinateCubeCorners ι 1, ∃ o : X, dist (f 0) o ≤ ‖z‖ ∧
      dist (f ((2 : ℝ) • z)) o ≤ ‖z‖ ∧ dist (g ((2 : ℝ) • z)) o ≤ ‖z‖) :
    (coordinateCube ι 1).EqOn f g := by
  apply cat0_doubled_charts_agree hX hf hg
  intro z hz
  have hz₁ : z ∈ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _ hz
  have hz₂ := interior_subset (coordinateCube_one_subset_interior_two hz₁)
  have h0 : (0 : EuclideanSpace ℝ ι) ∈ coordinateCube ι 2 := fun _ ↦ by constructor <;> norm_num
  have h2z : (2 : ℝ) • z ∈ coordinateCube ι 2 := by
    intro j
    change -2 ≤ 2 * z j ∧ 2 * z j ≤ 2
    exact ⟨by linarith [(hz₁ j).1], by linarith [(hz₁ j).2]⟩
  obtain ⟨o, hcenter, hfo, hgo⟩ := ho z hz
  have identify {k : EuclideanSpace ℝ ι → X}
      (hk : ∀ x ∈ coordinateCube ι 2, ∀ y ∈ coordinateCube ι 2, dist (k x) (k y) = dist x y)
      (hko : dist (k 0) o ≤ ‖z‖) (hzo : dist (k ((2 : ℝ) • z)) o ≤ ‖z‖) : k z = o := by
    apply (cat0_auxiliary_midpoint hX (a := k 0) (b := k ((2 : ℝ) • z))
      (by rw [hk _ h0 _ h2z, dist_zero_left, norm_smul]; norm_num) hko hzo).2.2
    · rw [hk _ h0 _ hz₂, dist_zero_left]
    · rw [hk _ h2z _ hz₂, dist_eq_norm, two_smul, add_sub_cancel_right]
  exact (identify hf hcenter hfo).trans (identify hg (hc ▸ hcenter) hgo).symm

end Cubes

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CubeGrid.lean
section

/-! # Finite approximations to the doubled coordinate cube

At every mesh size one can retain the center and all the doubled corners.
Chosen grid approximations of cube points converge as the mesh goes to zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Metric
open scoped Topology

section

variable {ι : Type*} [Fintype ι]

private theorem exists_cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) :
    ∃ s : Finset (EuclideanSpace ℝ ι),
      (s : Set _) ⊆ coordinateCube ι 2 ∧ 0 ∈ s ∧
      (∀ z ∈ coordinateCubeCorners ι 1, (2 : ℝ) • z ∈ s) ∧
      ∀ x ∈ coordinateCube ι 2, ∃ y ∈ s, dist x y < 1 / ((n : ℝ) + 1) := by
  classical
  obtain ⟨t, hsub, hfin, hcov⟩ :=
    (isCompact_coordinateCube (ι := ι) 2).finite_cover_balls
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  let corners := (coordinateCubeCorners ι 1).image (fun z ↦ (2 : ℝ) • z)
  have hcsub : (coordinateCubeCorners ι 1 : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : 0 ≤ (1 : ℝ))]
    exact subset_convexHull _ _
  refine ⟨insert 0 (corners ∪ hfin.toFinset), ?_, Finset.mem_insert_self .., ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · intro i
      norm_num
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_image.mp h with ⟨z, hz, rfl⟩
      intro i
      have hi := hcsub hz i
      change -2 ≤ 2 * z i ∧ 2 * z i ≤ 2
      constructor <;> linarith [hi.1, hi.2]
    · exact hsub (hfin.mem_toFinset.mp h)
  · intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  · intro x hx
    obtain ⟨y, hy, he⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hy)), he⟩

/-- A finite mesh of the doubled coordinate cube, including its center and doubled corners. -/
noncomputable def cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) : Finset (EuclideanSpace ℝ ι) :=
  (exists_cubeGrid ι n).choose

theorem cubeGrid_subset (ι : Type*) [Fintype ι] (n : ℕ) :
    (cubeGrid ι n : Set _) ⊆ coordinateCube ι 2 :=
  (exists_cubeGrid ι n).choose_spec.1

theorem zero_mem_cubeGrid (ι : Type*) [Fintype ι] (n : ℕ) :
    0 ∈ cubeGrid ι n :=
  (exists_cubeGrid ι n).choose_spec.2.1

theorem double_corner_mem_cubeGrid (n : ℕ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordinateCubeCorners ι 1) : (2 : ℝ) • z ∈ cubeGrid ι n :=
  (exists_cubeGrid ι n).choose_spec.2.2.1 z hz

private theorem exists_gridPoint (n : ℕ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ coordinateCube ι 2) :
    ∃ y ∈ cubeGrid ι n, dist x y < 1 / ((n : ℝ) + 1) :=
  (exists_cubeGrid ι n).choose_spec.2.2.2 x hx

/-- Choose a nearby grid point for each point of the cube, fixing all grid points. -/
noncomputable def gridPoint (n : ℕ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact if x ∈ cubeGrid ι n then x else
    if hx : x ∈ coordinateCube ι 2 then (exists_gridPoint n hx).choose else 0

theorem gridPoint_eq_of_mem {n : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubeGrid ι n) : gridPoint n x = x := by
  classical
  simp [gridPoint, hx]

theorem gridPoint_mem (n : ℕ) (x : EuclideanSpace ℝ ι) :
    gridPoint n x ∈ cubeGrid ι n := by
  classical
  by_cases hx : x ∈ cubeGrid ι n
  · rwa [gridPoint_eq_of_mem hx]
  by_cases hc : x ∈ coordinateCube ι 2
  · simpa [gridPoint, hx, hc] using (exists_gridPoint n hc).choose_spec.1
  · simpa [gridPoint, hx, hc] using zero_mem_cubeGrid ι n

theorem dist_gridPoint_lt (n : ℕ) {x : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) :
    dist (gridPoint n x) x < 1 / ((n : ℝ) + 1) := by
  classical
  by_cases h : x ∈ cubeGrid ι n
  · rw [gridPoint_eq_of_mem h, dist_self]
    positivity
  · simpa [dist_comm x, gridPoint, h, hx] using (exists_gridPoint n hx).choose_spec.2

theorem tendsto_gridPoint {x : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) :
    Tendsto (fun n ↦ gridPoint n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  exact h.mono fun n hn ↦ (dist_gridPoint_lt n hx).trans hn

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookFlat.lean
section

/-!
# Distances to the base of the Euclidean tangent hull

If an apex has the distances of a Euclidean model point to an entire flat in
a CAT(0) space, the same is true along every ruling from the apex to the flat.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The squared distance to a point along an affine segment in a real inner product space. -/
theorem euclidean_dist_lineMap_sq (a v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel, norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
  ring

/-- For an isometrically embedded entire flat and an apex with the Euclidean
squared distances to that flat, every point on an apex-to-base segment has the
Euclidean squared distances to the flat. The model apex has foot `a` and altitude `H`. -/
theorem cat0_segment_dist_flat_sq (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    {b P : X} {a v : E} {H t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2)
    (hPb : dist b P = t * dist b (g v)) (hPv : dist (g v) P = (1 - t) * dist b (g v))
    (w : E) : dist P (g w) ^ 2 = dist (AffineMap.lineMap a v t) w ^ 2 + ((1 - t) * H) ^ 2 := by
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hP := cat0_eq_fraction_point hγ ht hPb hPv
  let c := AffineMap.lineMap a v t
  let F := fun z ↦ dist (g z) P ^ 2 - ‖z - c‖ ^ 2
  have major (z : E) : F z ≤ ((1 - t) * H) ^ 2 := by
    have h := hγ b (g v) (g z) t ht
    rw [hP, hb z, hb v, hg.dist_eq] at h
    dsimp only [F, c]
    rw [← dist_eq_norm, dist_comm z, euclidean_dist_lineMap_sq _ _ _ ht, dist_comm (g z) P]
    linarith
  have touch : F v = ((1 - t) * H) ^ 2 := by
    dsimp only [F, c]
    rw [hPv, mul_pow, hb v, ← dist_eq_norm, dist_right_lineMap,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  have hc : ConvexOn ℝ univ F := convexOn_sq_distance_sub_norm_sq
    (cat0_patch_strongConvexOn_dist_sq hX (convex_univ) (fun x _ y _ ↦ hg.dist_eq x y) P) c
  have lower : ((1 - t) * H) ^ 2 ≤ F w := by
    let z := v + (v - w)
    have hm := hc.2 (mem_univ w) (mem_univ z) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    have hv : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z = v := by dsimp only [z]; module
    rw [hv, touch] at hm
    simp only [smul_eq_mul] at hm
    linarith [major z]
  have heq := le_antisymm (major w) lower
  dsimp only [F, c] at heq
  rw [← dist_eq_norm, dist_comm w, dist_comm (g w) P] at heq
  linarith

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookFlatHull.lean
section

/-!
# The Euclidean hull of a flat and a tangent point

CAT(0) comparison gives the upper estimate between any two points on the
segments from the apex to the flat. The already determined distances to
the whole flat give the matching lower estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set SharpIntegralFillings

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]

/-- The distances between arbitrary points on two rulings of the tangent hull
agree with the Euclidean model. -/
theorem cat0_segment_pair_dist_sq (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    {b P Q : X} {a u v : E} {H s t : ℝ} (hH : 0 ≤ H)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2)
    (hPb : dist b P = s * dist b (g u)) (hPu : dist (g u) P = (1 - s) * dist b (g u))
    (hQb : dist b Q = t * dist b (g v)) (hQv : dist (g v) Q = (1 - t) * dist b (g v)) :
    dist P Q ^ 2 = dist (AffineMap.lineMap a u s) (AffineMap.lineMap a v t) ^ 2 +
      ((1 - s) * H - (1 - t) * H) ^ 2 := by
  have dP := cat0_segment_dist_flat_sq hX hg hs hb hPb hPu
  have dQ := cat0_segment_dist_flat_sq hX hg ht hb hQb hQv
  apply le_antisymm _ (euclidean_halfSpace_dist_sq_le g
    (mul_nonneg (sub_nonneg.mpr hs.2) hH) (mul_nonneg (sub_nonneg.mpr ht.2) hH) dP dQ)
  obtain ⟨γ, _, hγ⟩ := hX.exists_squared_distance_convex
  have hc := hγ b (g v) P t ht
  rw [cat0_eq_fraction_point hγ ht hQb hQv, dist_comm Q P, hPb, mul_pow, hb u,
    dist_comm (g v) P, dP v, hb v] at hc
  rw [dist_comm (AffineMap.lineMap a u s), euclidean_dist_lineMap_sq _ _ _ ht,
    dist_left_lineMap, Real.norm_of_nonneg hs.1, dist_comm v]
  linarith

/-- A point whose squared distances to an isometrically embedded flat have
the Euclidean formula spans an isometric copy of its entire Euclidean convex
hull with the flat. The embedding extends the given flat and sends the
Euclidean apex to the prescribed point. -/
theorem cat0_flatApexHull_isometry (hX : IsCAT0 X) {g : E → X} (hg : Isometry g)
    (b : X) (a : E) (H : ℝ) (hH : 0 ≤ H)
    (hb : ∀ w, dist b (g w) ^ 2 = dist a w ^ 2 + H ^ 2) :
    ∃ f : flatApexHull a H → X, Isometry f ∧
      (∀ v, f ⟨WithLp.toLp 2 (v, 0), flatApexHull_base_mem a H v⟩ = g v) ∧
      f ⟨WithLp.toLp 2 (a, H), flatApexHull_apex_mem a H⟩ = b := by
  obtain ⟨γ, hends, hd, _⟩ := id hX
  have start (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      dist b (γ b (g v) t) = t * dist b (g v) := by
    have h := hd b (g v) 0 t (by simp) ht
    simpa [(hends b (g v)).1, abs_of_nonneg ht.1] using h
  have finish (v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (g v) (γ b (g v) t) = (1 - t) * dist b (g v) := by
    have h := hd b (g v) 1 t (by simp) ht
    simpa [(hends b (g v)).2, abs_of_nonneg (sub_nonneg.mpr ht.2)] using h
  exact flatApexHull_isometry_of_segments g b a H (fun v t ↦ γ b (g v) t)
    (fun v ↦ (hends b (g v)).1) (fun v ↦ (hends b (g v)).2)
    (fun u v _ _ hs ht ↦ cat0_segment_pair_dist_sq hX hg hH hs ht hb
      (start u hs) (finish u hs) (start v ht) (finish v ht))

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookCubePrices.lean
section

/-!
# Diagonal independence for the finite sites of two doubled cubes

The flat law on each doubled cube determines its diagonal price even after
inner corners and arbitrary sites of the cube have been adjoined. Together
with the joint corner price these facts imply equation `eq:book-independence`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Set
open scoped RealInnerProductSpace Classical

section

variable {ι : Type*} [Fintype ι]

theorem mem_coordinateCubeCorners_iff {a : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ coordinateCubeCorners ι a ↔ ∀ j, x j = -a ∨ x j = a := by
  rw [coordinateCubeCorners, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    simpa using (Fintype.mem_piFinset.mp hy j)
  · intro h
    refine ⟨WithLp.ofLp x, Fintype.mem_piFinset.mpr (fun j ↦ ?_), rfl⟩
    simpa using h j

theorem coordinateCubeCorners_nonempty (ι : Type*) [Fintype ι] (a : ℝ) :
    (coordinateCubeCorners ι a).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ a), mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl)⟩

theorem doubled_cube_corners :
    coordinateCubeCorners ι 2 = (coordinateCubeCorners ι 1).image ((2 : ℝ) • ·) := by
  ext x
  rw [mem_coordinateCubeCorners_iff, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨(1 / 2 : ℝ) • x, mem_coordinateCubeCorners_iff.mpr (fun j ↦ ?_), ?_⟩
    · rcases hx j with h | h <;> simp [PiLp.smul_apply, h]
    · rw [smul_smul]; norm_num
  · rintro ⟨v, hv, rfl⟩ j
    rcases mem_coordinateCubeCorners_iff.mp hv j with h | h <;> simp [PiLp.smul_apply, h]

/-- The number designated by `D` in the cube construction. -/
def innerCubeWidth (ι : Type*) [Fintype ι] : ℝ :=
  meanWidth (coordinateCubeCorners ι 1) (coordinateCubeCorners_nonempty ι 1)

theorem meanWidth_doubled_cube_corners :
    meanWidth (coordinateCubeCorners ι 2) (coordinateCubeCorners_nonempty ι 2) =
      2 * innerCubeWidth ι := by
  simp only [doubled_cube_corners, innerCubeWidth]
  convert! (meanWidth_smul (coordinateCubeCorners ι 1) (coordinateCubeCorners_nonempty ι 1)
      (show (0 : ℝ) ≤ 2 by norm_num)) using 1
  congr! 3

variable {X : Type*} [DecidableEq X] {δ : Finset X → ℝ}

/-- In the two doubled cube charts, the flat law and the joint price on the
outer corners imply independence for all finite choices of sites. -/
theorem doubled_cube_diagonal_independence (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (f g : EuclideanSpace ℝ ι → X) (hcharts : (coordinateCube ι 1).EqOn f g)
    (hf : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image f) = meanWidth S hS)
    (hg : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image g) = meanWidth S hS)
    (hboth : δ ((coordinateCubeCorners ι 2).image f ∪ (coordinateCubeCorners ι 2).image g) =
      3 * innerCubeWidth ι)
    (L N : Finset (EuclideanSpace ℝ ι))
    (hL : (L : Set _) ⊆ coordinateCube ι 2) (hN : (N : Set _) ⊆ coordinateCube ι 2) :
    let K := (coordinateCubeCorners ι 1).image f
    δ (K ∪ L.image f ∪ N.image g) = δ (K ∪ L.image f) + δ (K ∪ N.image g) - δ K := by
  let V := coordinateCubeCorners ι 1
  let W := coordinateCubeCorners ι 2
  have hV := coordinateCubeCorners_nonempty ι 1
  have hW := coordinateCubeCorners_nonempty ι 2
  have hsmall : (V : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  have hsmall' : (V : Set _) ⊆ coordinateCube ι 2 :=
    hsmall.trans (coordinateCube_one_subset_interior_two.trans interior_subset)
  have hlarge : (W : Set _) ⊆ coordinateCube ι 2 := by
    rw [← convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)]
    exact subset_convexHull _ _
  have hside (k : EuclideanSpace ℝ ι → X) (hk : ∀ (S : Finset (EuclideanSpace ℝ ι))
      (hS : S.Nonempty), (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image k) = meanWidth S hS)
      (T : Finset (EuclideanSpace ℝ ι)) (hT : (T : Set _) ⊆ coordinateCube ι 2) :
      δ (V.image k ∪ T.image k ∪ W.image k) = 2 * innerCubeWidth ι := by
    have hVT : (↑(V ∪ T) : Set _) ⊆ coordinateCube ι 2 := by
      simpa only [Finset.coe_union] using Set.union_subset hsmall' hT
    have hVT' : (↑(V ∪ T) : Set _) ⊆ convexHull ℝ (W : Set (EuclideanSpace ℝ ι)) := by
      simpa only [W, convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)] using hVT
    have h := hk (W ∪ (V ∪ T)) (hW.mono Finset.subset_union_left)
      (by simpa only [Finset.coe_union] using Set.union_subset hlarge hVT)
    simp only [Finset.image_union] at h
    rw [Finset.union_comm (W.image k)] at h
    apply h.trans
    convert! (meanWidth_union_of_subset_convexHull hW hVT').trans meanWidth_doubled_cube_corners using 1
    congr! 3
  have hK : V.image f = V.image g := Finset.image_congr (fun x hx ↦ hcharts (hsmall hx))
  apply book_independence_of_corner_bounds hs hm (V.image f) (W.image f) (W.image g)
    (L.image f) (N.image g) (hV.image f) (innerCubeWidth ι)
  · exact hf V hV hsmall'
  · exact (hside f hf L hL).le
  · rw [hK]
    exact (hside g hg N hN).le
  · rw [← hboth]
    apply hm ((hW.image f).mono Finset.subset_union_left)
    exact Finset.union_subset_union_left Finset.subset_union_right

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookCornerIncrement.lean
section

/-! # Diagonal price increments in the doubled cubes

Over any finite set in the second doubled cube containing the inner corners,
a fixed point of the first chart contributes precisely its increment over
the corners alone. Adjoining a point between two occupied sites has zero
increment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical

variable {ι X : Type*} [Fintype ι] {δ : Finset X → ℝ}

/-- The corner independence equation gives a single additive increment for
adjoining the opposite tip to every finite configuration over the corners. -/
theorem opposite_tip_price_of_corner_prices (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (b c : EuclideanSpace ℝ ι → X) (hbc : (coordinateCube ι 1).EqOn b c)
    (hb : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image b) = meanWidth S hS)
    (hc : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty),
      (S : Set _) ⊆ coordinateCube ι 2 → δ (S.image c) = meanWidth S hS)
    (hboth : δ ((coordinateCubeCorners ι 2).image b ∪ (coordinateCubeCorners ι 2).image c) =
      3 * innerCubeWidth ι)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ coordinateCube ι 2)
    {T : Finset (EuclideanSpace ℝ ι)} (hCT : coordinateCubeCorners ι 1 ⊆ T)
    (hT : (T : Set _) ⊆ coordinateCube ι 2) :
    let C := (coordinateCubeCorners ι 1).image b
    δ (insert (b z) (T.image c)) = δ (T.image c) + (δ (insert (b z) C) - δ C) := by
  let C := (coordinateCubeCorners ι 1).image b
  have hcorners : (↑(coordinateCubeCorners ι 1) : Set _) ⊆ coordinateCube ι 1 := by
    rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
    exact subset_convexHull _ _
  have hsub : C ⊆ T.image c := by
    have heq : C = (coordinateCubeCorners ι 1).image c :=
      Finset.image_congr (fun x hx ↦ hbc (hcorners hx))
    exact heq ▸ Finset.image_subset_image hCT
  have h := doubled_cube_diagonal_independence hs hm b c hbc hb hc hboth {z} T
    (by simpa using hz) hT
  change δ (C ∪ ({z} : Finset _).image b ∪ T.image c) =
    δ (C ∪ ({z} : Finset _).image b) + δ (C ∪ T.image c) - δ C at h
  simp only [Finset.image_singleton, Finset.union_singleton, Finset.insert_union,
    Finset.union_eq_right.mpr hsub] at h
  dsimp only
  linarith

/-- A point between two occupied sites has zero marginal price. The two wire
prices sum to the wire price between the endpoints, so submodularity leaves
no room for a price increase. -/
theorem price_insert_of_dist_add [PseudoMetricSpace X] (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hp : ∀ u v : X, δ {u, v} = dist u v)
    (T : Finset X) {u v z : X} (hu : u ∈ T) (hv : v ∈ T)
    (hz : dist u z + dist z v = dist u v) :
    δ (insert z T) = δ T := by
  by_cases h : z ∈ T
  · simp [h]
  have he : ({u, v} : Finset X) ⊆ T := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have hn : ({u, v} : Finset X).Nonempty := Finset.insert_nonempty ..
  have hi : ({z} : Finset X) ⊆ {u, z} ∩ {z, v} := by simp
  have hsub := hs ((Finset.singleton_nonempty z).mono hi)
  have h0 : δ {z} = 0 := by simpa using hp z z
  have hunion : ({u, z} : Finset X) ∪ {z, v} = insert z {u, v} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hunion, hp, hp, hz, ← hp u v] at hsub
  have hin := intersectingSubmodular_iff_diminishingIncrements.mp hs hn he h
  have hnonneg := hm (Finset.singleton_nonempty z) hi
  rw [h0] at hnonneg
  exact le_antisymm (by linarith) (hm ⟨u, hu⟩ (Finset.subset_insert ..))

/-- In a CAT(0) space, contracting an occupied site toward another occupied
site creates a point with zero marginal price. -/
theorem price_insert_catZero_segment [MetricSpace X] (hX : HyperbolicObstruction.CATZero X)
    (hs : IntersectingSubmodular δ) (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hp : ∀ u v : X, δ {u, v} = dist u v) (T : Finset X) (u v : X)
    (hu : u ∈ T) (hv : v ∈ T) (t : ℝ) (ht : t ∈ Icc 0 1) :
    δ (insert (HyperbolicObstruction.CATZero.segment hX u v t) T) = δ T := by
  apply price_insert_of_dist_add hs hm hp _ hu hv
  rw [HyperbolicObstruction.CATZero.segment_left hX _ _ ht,
    HyperbolicObstruction.CATZero.segment_right hX _ _ ht]
  ring

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FacetChart.lean
section

/-! # Cross distances in the doubled Euclidean cubes

The normal-cone comparison is needed only at interior differentiability
points above the facet, for feet in the relative interior and positive
heights. The lower bound then extends to the entire closed slab.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SharpIntegralFillings Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]

/-- The sphere integral comparison of the outward-increment argument, stated
in the coordinates of the doubled cube. Here `f` measures the distance to a
fixed point on the other page. -/
def FacetOutwardComparison (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) (i : ι) (f : (EuclideanSpace ℝ ι) → ℝ) : Prop :=
  ∀ y ∈ interior (coordinateCube ι 2), 1 < y i → 0 < f y → DifferentiableAt ℝ f y →
    ∫ n in normalCone (coordinateCube ι 1) y, outwardWeight (EuclideanSpace.single i 1) n ∂σ ≤
    ∫ n in normalCone (coordinateCube ι 1) y ∩
      {n | ⟪(n : Lift (EuclideanSpace ℝ ι)), liftedDirection (gradient f y) (f y)⟫_ℝ ≤ 0},
      outwardWeight (EuclideanSpace.single i 1) n ∂σ

variable (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {b c : (EuclideanSpace ℝ ι) → X} {i : ι}

private theorem chart_lower_at_interior_foot (hX : IsCAT0 X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c) {p : (EuclideanSpace ℝ ι)} (hp : p ∈ upperUnitCubeFacet i)
    (hint : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hcmp : FacetOutwardComparison σ i (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {z : (EuclideanSpace ℝ ι)} (hz : z ∈ coordinateCube ι 2) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤
      dist (c z) (b (p + r • EuclideanSpace.single i 1)) ^ 2 := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let x := b (p + r • e)
  have hip : p ∈ interior (coordinateCube ι 2) := coordinateCube_one_subset_interior_two hp.1
  have hsub : coordinateCube ι 1 ⊆ coordinateCube ι 2 :=
    coordinateCube_one_subset_interior_two.trans interior_subset
  have ht := outward_tip_mem_coordinateCube_two hp (r := r) ⟨hr.le, hr₁⟩
  have he : ‖e‖ = 1 := by simp [e]
  have hface (w : (EuclideanSpace ℝ ι)) (hw : w ∈ upperUnitCubeFacet i) :
      dist (c w) x = ‖w - (p + r • e)‖ := by
    rw [← hbc hw.1, show x = b (p + r • e) from rfl, hb _ (hsub hw.1) _ ht, dist_eq_norm]
  have hfp : dist (c p) x = r := by
    rw [hface p hp, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul, he,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hcv := convex_coordinateCube (ι := ι) (by norm_num : 0 ≤ (2 : ℝ))
  apply facet_sq_distance_of_outward_integral σ (patch_lipschitzOn_dist hc x)
    (cat0_patch_convexOn_dist hX hcv hc x) (cat0_patch_strongConvexOn_dist_sq hX hcv hc x)
    hip hr hfp he (isCompact_coordinateCube 1) _ _ (eventually_tangent_line_facet_distance
      hsub hp.2 hint hface) hz
  · intro w hw
    simpa [e, EuclideanSpace.inner_single_left, PiLp.sub_apply, hp.2] using
      sub_nonpos.mpr (hw i).2
  · intro y hy hout hpos hd
    apply hcmp y hy _ hpos hd
    simpa [e, EuclideanSpace.inner_single_right, PiLp.sub_apply, hp.2] using hout

/-- Equation (book-cross-distance) for two doubled charts in a CAT(0) space
agreeing on the inner cube. The comparison of normal-cone integrals is required
only for positive heights and relative interior feet. -/
theorem chart_sq_cross_distance_lower_bound (hX : IsCAT0 X)
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet i, (∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) →
      ∀ r ∈ Ioc (0 : ℝ) 1, FacetOutwardComparison σ i
        (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {p : (EuclideanSpace ℝ ι)} (hp : p ∈ upperUnitCubeFacet i) {r : ℝ} (hr : r ∈ Icc 0 1)
    {z : (EuclideanSpace ℝ ι)} (hz : z ∈ coordinateCube ι 2) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤
      dist (c z) (b (p + r • EuclideanSpace.single i 1)) ^ 2 := by
  rcases hr.1.eq_or_lt with hzero | hpos
  · subst r
    simp [hbc hp.1, hc _ hz _ (interior_subset (coordinateCube_one_subset_interior_two hp.1)),
      dist_eq_norm]
  let e := EuclideanSpace.single i (1 : ℝ)
  obtain ⟨u, hu, hui⟩ := exists_seq_in_facet_relative_interior hp
  have hbLip : LipschitzOnWith 1 b (coordinateCube ι 2) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun _ hx _ hy ↦ by simp [hb _ hx _ hy])
  have htip : Tendsto (fun n ↦ b (u n + r • e)) atTop (𝓝 (b (p + r • e))) := by
    apply (hbLip.continuousOn _ (outward_tip_mem_coordinateCube_two hp hr)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hu.add tendsto_const_nhds, Eventually.of_forall
      (fun n ↦ outward_tip_mem_coordinateCube_two (hui n).1 hr)⟩
  have hzsub : Tendsto (fun n ↦ z - u n) atTop (𝓝 (z - p)) := tendsto_const_nhds.sub hu
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_const_nhds.inner hzsub))).add (hzsub.norm.pow 2))
    ((tendsto_const_nhds.dist htip).pow 2)
    (fun n ↦ chart_lower_at_interior_foot σ hX hb hc hbc (hui n).1 (hui n).2 hpos hr.2
      (hcmp _ (hui n).1 (hui n).2 _ ⟨hpos, hr.2⟩) hz)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookComparison.lean
section

/-! # Equivalent CAT(0) comparisons for the metric ultralimits and the Euclidean pages -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction SharpIntegralFillings

variable {X : Type*} [MetricSpace X]

/-- Squared-distance convexity along geodesics implies the full comparison
between points on two sides of a triangle. -/
theorem isCAT0_of_catZero (h : CATZero X) : IsCAT0 X := by
  refine ⟨CATZero.segment h, fun x y ↦ ⟨(CATZero.segment_spec h x y).1,
    (CATZero.segment_spec h x y).2.1⟩, fun x y s t hs ht ↦
      (CATZero.segment_spec h x y).2.2 s hs t ht, ?_⟩
  intro o x y s t hs ht
  have h₁ := CATZero.segment_cn h o x (CATZero.segment h o y t) hs
  have h₂ := CATZero.segment_cn h o y x ht
  rw [dist_comm (CATZero.segment h o y t) (CATZero.segment h o x s),
    dist_comm (CATZero.segment h o y t) o, CATZero.segment_left h o y ht,
    dist_comm (CATZero.segment h o y t) x] at h₁
  rw [dist_comm x o] at h₂
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hs.1]

/-- The triangle comparison implies the selected geodesic's squared-distance
inequality, by using the endpoint of the second side. -/
theorem catZero_of_isCAT0 (h : IsCAT0 X) : CATZero X := by
  obtain ⟨γ, hend, hdist, hcmp⟩ := h
  intro o x
  refine ⟨γ o x, ⟨(hend o x).1, (hend o x).2, fun s hs t ht ↦ hdist o x s t hs ht⟩, ?_⟩
  intro z t ht
  have h := hcmp o x z t 1 ht (by norm_num)
  rw [(hend o z).2, dist_comm (γ o x t) z, dist_comm o z, dist_comm x z] at h
  linarith only [h]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DoubledCubes.lean
section

/-! # The two doubled cubes in the pointed metric ultralimit

The input to this construction is the pair of finite grids after private wire
prices have doubled. Grid points are indexed in doubled coordinates in `[-2,2]^ι`,
so their distances within each grid are the ordinary Euclidean distances of the
indices. Every inner corner comes with a common auxiliary site whose distances
to the center and the two copies of the corresponding outer corner are bounded.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set HyperbolicObstruction SharpIntegralFillings
open scoped Topology

section

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

/-- Metric data from the finite configurations produced by doubling on successively finer grids. -/
structure DoubledGridFamily (ι : Type*) [Fintype ι] {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  site : ∀ n, Bool → (cubeGrid ι n) → X n
  center : ∀ n k, site n k ⟨0, zero_mem_cubeGrid ι n⟩ = o n
  wire : ∀ n k x y, dist (site n k x) (site n k y) = dist (x : EuclideanSpace ℝ ι) y
  auxiliary : ∀ n z (hz : z ∈ coordinateCubeCorners ι 1), ∃ p : X n,
    dist (o n) p ≤ ‖z‖ ∧ ∀ k, dist (site n k ⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩) p ≤ ‖z‖

namespace DoubledGridFamily

variable {o : ∀ n, X n} (G : DoubledGridFamily ι o) (U : Ultrafilter ℕ)

/-- The bounded sequence of approximating points for a fixed point of either chart. -/
noncomputable def gridSection (k : Bool) (x : EuclideanSpace ℝ ι) : MetricLimit.Bounded U X o where
  val n := G.site n k ⟨_, gridPoint_mem n x⟩
  bound := by
    obtain ⟨R, hR⟩ := (isCompact_coordinateCube (ι := ι) 2).isBounded.subset_closedBall 0
    refine ⟨R, fun n ↦ ?_⟩
    rw [← G.center n k, G.wire, dist_comm]
    exact hR (cubeGrid_subset ι n (gridPoint_mem n x))

private theorem gridSection_at_grid {n : ℕ} (k : Bool) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubeGrid ι n) : (G.gridSection U k x).val n = G.site n k ⟨x, hx⟩ :=
  congrArg (G.site n k) (Subtype.ext (gridPoint_eq_of_mem hx))

/-- Each chart of the doubled cube in the same pointed metric ultralimit. -/
noncomputable def chart (k : Bool) (x : EuclideanSpace ℝ ι) :
    MetricLimit.Space (U := U) (X := X) (o := o) := MetricLimit.point (G.gridSection U k x)

/-- The whole doubled cube appears isometrically, by convergence of the grid coordinates. -/
theorem chart_dist (hU : (U : Filter ℕ) ≤ atTop) (k : Bool)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) (hy : y ∈ coordinateCube ι 2) :
    dist (G.chart U k x) (G.chart U k y) = dist x y := by
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist (G.gridSection U k x) (G.gridSection U k y))
  exact (((tendsto_gridPoint hx).dist (tendsto_gridPoint hy)).mono_left hU).congr
    (fun n ↦ (G.wire n k ⟨_, gridPoint_mem n x⟩ ⟨_, gridPoint_mem n y⟩).symm)

/-- The two ultralimit charts of the doubled cube agree at every point of the inner cube. -/
theorem charts_agree (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n)) :
    (coordinateCube ι 1).EqOn (G.chart U false) (G.chart U true) := by
  have hcat := isCAT0_of_catZero (MetricLimit.catZero (U := U) (o := o) hX)
  apply cat0_doubled_charts_agree_of_auxiliaries hcat
    (fun _ hx _ hy ↦ G.chart_dist U hU false hx hy) (fun _ hx _ hy ↦ G.chart_dist U hU true hx hy)
  · apply congrArg MetricLimit.point
    ext n
    rw [G.gridSection_at_grid U false (zero_mem_cubeGrid ι n),
      G.gridSection_at_grid U true (zero_mem_cubeGrid ι n), G.center, G.center]
  · intro z hz
    choose p hp htip using fun n ↦ G.auxiliary n z hz
    let aux : MetricLimit.Bounded U X o := ⟨p, ‖z‖, hp⟩
    refine ⟨MetricLimit.point aux, ?_, ?_⟩
    · apply le_of_tendsto' (MetricLimit.tendsto_point_dist (G.gridSection U false 0) aux)
      intro n
      rw [G.gridSection_at_grid U false (zero_mem_cubeGrid ι n), G.center]
      exact hp n
    · have h (k : Bool) : dist (G.chart U k ((2 : ℝ) • z)) (MetricLimit.point aux) ≤ ‖z‖ := by
        apply le_of_tendsto' (MetricLimit.tendsto_point_dist (G.gridSection U k _) aux)
        intro n
        rw [G.gridSection_at_grid U k (double_corner_mem_cubeGrid n hz)]
        exact htip n k
      exact ⟨h false, h true⟩

end DoubledGridFamily
end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridCornerPrice.lean
section

/-! # The mixed diagonal price on finite grids

Diminishing returns lets each page of a union be replaced by a nonempty
subset of equal diagonal price. For the doubled grids these subsets are the
center and outer corners, a fixed number of sites as the mesh is refined.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

section FiniteSets
variable {X : Type*} [DecidableEq X] {δ : Finset X → ℝ}

/-- Replacing two nonempty sets by larger sets of the same prices preserves
the price of their union, for a monotone intersecting-submodular price. -/
theorem union_price_eq_of_eq_on_subsets (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {A B C D : Finset X} (hA : A.Nonempty) (hC : C.Nonempty)
    (hAB : A ⊆ B) (hCD : C ⊆ D) (eAB : δ A = δ B) (eCD : δ C = δ D) :
    δ (A ∪ C) = δ (B ∪ D) := by
  have h₁ := intersectingSubmodular_union_increment hs hm hA
    (Finset.subset_union_left (s₂ := C)) B
  rw [Finset.union_right_comm, Finset.union_eq_right.mpr hAB, eAB] at h₁
  have h₂ := intersectingSubmodular_union_increment hs hm hC
    (Finset.subset_union_right (s₁ := B)) D
  rw [Finset.union_assoc, Finset.union_eq_right.mpr hCD, eCD] at h₂
  exact le_antisymm (hm (hA.mono Finset.subset_union_left) (Finset.union_subset_union hAB hCD))
    (by linarith)

end FiniteSets

noncomputable section

open scoped Classical

namespace DoubledGridFamily

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {o : ∀ n, X n} (G : DoubledGridFamily ι o)

/-- The complete finite grid of sites on one doubled page. -/
def gridSites (n : ℕ) (k : Bool) : Finset (X n) :=
  Finset.univ.image (G.site n k)

/-- The shared center and the outer corners of one doubled page. -/
def cornerSites (n : ℕ) (k : Bool) : Finset (X n) :=
  insert (o n) (Finset.univ.image (fun z : coordinateCubeCorners ι 1 ↦
    G.site n k ⟨(2 : ℝ) • z.val, double_corner_mem_cubeGrid n z.property⟩))

theorem center_mem_cornerSites (n : ℕ) (k : Bool) : o n ∈ G.cornerSites n k :=
  Finset.mem_insert_self ..

theorem cornerSites_subset_gridSites (n : ℕ) (k : Bool) :
    G.cornerSites n k ⊆ G.gridSites n k := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, G.center n k⟩
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- When the individual page prices are already achieved on their corners
and center, the mixed corner configuration achieves the full grid union price. -/
theorem grid_union_price_eq_corner_union_price (n : ℕ) (δ : Finset (X n) → ℝ)
    (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hpages : ∀ k, δ (G.cornerSites n k) = δ (G.gridSites n k)) :
    δ (G.gridSites n false ∪ G.gridSites n true) =
      δ (G.cornerSites n false ∪ G.cornerSites n true) :=
  (union_price_eq_of_eq_on_subsets hs hm
    ⟨_, G.center_mem_cornerSites n false⟩ ⟨_, G.center_mem_cornerSites n true⟩
    (G.cornerSites_subset_gridSites n false) (G.cornerSites_subset_gridSites n true)
    (hpages false) (hpages true)).symm

end DoubledGridFamily
end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPlacement.lean
section

/-! # The three finite placements of the doubled-grid construction

The indices consist of one shared center, a private copy of every other grid
index on each side, and one auxiliary index for each inner corner. The shared
placement is `none` and the two private placements are `some false` and `some true`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The private list in each copy of the grid excludes its center. -/
abbrev NoncentralGrid (ι : Type*) [Fintype ι] (n : ℕ) :=
  {x : cubeGrid ι n // (x : EuclideanSpace ℝ ι) ≠ 0}

/-- The center, the two lists of noncentral grid indices, and the corner auxiliary indices. -/
abbrev DoubledGridSite (ι : Type*) [Fintype ι] (n : ℕ) :=
  BookSite (NoncentralGrid ι n) (NoncentralGrid ι n) ⊕ (coordinateCubeCorners ι 1)

/-- The common center index. -/
abbrev gridCenter : DoubledGridSite ι n := .inl (.inl ())

/-- Use the single center index for the origin in both grids. -/
def gridLabel (k : Bool) (x : cubeGrid ι n) : DoubledGridSite ι n :=
  if hx : (x : EuclideanSpace ℝ ι) = 0 then gridCenter else
    if k then .inl (.inr (.inr ⟨x,hx⟩)) else .inl (.inr (.inl ⟨x,hx⟩))

/-- The three placements in the manuscript's original unit cube. -/
def gridPlacement (page : Option Bool) : DoubledGridSite ι n → EuclideanSpace ℝ ι
  | .inl (.inl _) => 0
  | .inl (.inr (.inl x)) =>
    if page = none ∨ page = some false then (1 / 2 : ℝ) • (x.val : EuclideanSpace ℝ ι) else 0
  | .inl (.inr (.inr x)) =>
    if page = none ∨ page = some true then (1 / 2 : ℝ) • (x.val : EuclideanSpace ℝ ι) else 0
  | .inr z => if page = none then z.val else 0

@[simp] theorem gridPlacement_gridLabel (page : Option Bool) (k : Bool) (x : cubeGrid ι n) :
    gridPlacement page (gridLabel k x) =
      if page = none ∨ page = some k then (1 / 2 : ℝ) • (x : EuclideanSpace ℝ ι) else 0 := by
  cases k <;> by_cases hx : (x : EuclideanSpace ℝ ι) = 0 <;> simp [gridLabel, gridPlacement, gridCenter, hx]

/-- The upper sum of the three wire prices before doubling. -/
def sumPlacedWires (s t : DoubledGridSite ι n) : ℝ :=
  dist (gridPlacement none s) (gridPlacement none t) +
    dist (gridPlacement (some false) s) (gridPlacement (some false) t) +
    dist (gridPlacement (some true) s) (gridPlacement (some true) t)

/-- Exactly two placements retain the original distances of a private grid. -/
theorem sumPlacedWires_gridLabel (k : Bool) (x y : cubeGrid ι n) :
    sumPlacedWires (gridLabel k x) (gridLabel k y) = dist (x : EuclideanSpace ℝ ι) y := by
  cases k <;> simp [sumPlacedWires, dist_smul₀] <;> ring

/-- The finite metric family furnished by a doubled price with the private
equalities and the global upper bound on binary wires. -/
def doubledGridFamilyOfWires {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (p : ∀ n, DoubledGridSite ι n → X n)
    (hupper : ∀ n s t, dist (p n s) (p n t) ≤ sumPlacedWires s t)
    (hprivate : ∀ n k (x y : cubeGrid ι n), dist (p n (gridLabel k x)) (p n (gridLabel k y)) =
      sumPlacedWires (gridLabel k x) (gridLabel k y)) :
    DoubledGridFamily ι (fun n ↦ p n gridCenter) where
  site n k x := p n (gridLabel k x)
  center _ _ := by simp [gridLabel]
  wire n k x y := (hprivate n k x y).trans (sumPlacedWires_gridLabel k x y)
  auxiliary n z hz := by
    refine ⟨p n (.inr ⟨z, hz⟩), ?_, fun k ↦ ?_⟩
    · exact (hupper ..).trans (by simp [sumPlacedWires, gridPlacement])
    · apply (hupper ..).trans
      have he : (1 / 2 : ℝ) • (2 : ℝ) • z = z := by rw [smul_smul]; norm_num
      simp only [sumPlacedWires, gridPlacement_gridLabel, he]
      cases k <;> simp [gridPlacement]

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPlacementWidth.lean
section

/-! # Mean widths of the finite doubled-grid placements

In each active grid, the corner labels attain all vertices of the unit cube,
and the remaining labels stay inside their convex hull. In an inactive grid
every label is placed at zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Set
open scoped Classical

section

variable (ι : Type*) [Fintype ι]

/-- Center and private labels of a grid in the finite doubling construction. -/
def gridLabels (n : ℕ) (k : Bool) : Finset (DoubledGridSite ι n) :=
  Finset.univ.image (gridLabel k)

/-- The common center and the corner labels of a single grid. -/
def cornerLabels (n : ℕ) (k : Bool) : Finset (DoubledGridSite ι n) :=
  insert gridCenter (Finset.univ.image (fun z : coordinateCubeCorners ι 1 ↦
    gridLabel k ⟨(2 : ℝ) • z.val, double_corner_mem_cubeGrid n z.property⟩))

theorem cornerLabels_nonempty (n : ℕ) (k : Bool) : (cornerLabels ι n k).Nonempty :=
  Finset.insert_nonempty _ _

theorem cornerLabels_subset_gridLabels (n : ℕ) (k : Bool) :
    cornerLabels ι n k ⊆ gridLabels ι n k := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_image.mpr ⟨⟨0, zero_mem_cubeGrid ι n⟩, Finset.mem_univ _, by simp [gridLabel]⟩
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem gridLabels_nonempty (n : ℕ) (k : Bool) : (gridLabels ι n k).Nonempty :=
  (cornerLabels_nonempty ι n k).mono (cornerLabels_subset_gridLabels ι n k)

private theorem gridPlacement_grid_mem (n : ℕ) (page : Option Bool) (k : Bool)
    {s : DoubledGridSite ι n} (hs : s ∈ gridLabels ι n k) :
    gridPlacement page s ∈ coordinateCube ι 1 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
  rw [gridPlacement_gridLabel]
  split
  · intro j
    have hj := cubeGrid_subset ι n x.property j
    change -1 ≤ 1 / 2 * (x.val j) ∧ 1 / 2 * (x.val j) ≤ 1
    constructor <;> linarith [hj.1, hj.2]
  · intro j
    norm_num

private theorem corners_subset_placed (n : ℕ) {page : Option Bool} {k : Bool}
    (hpage : page = none ∨ page = some k) :
    coordinateCubeCorners ι 1 ⊆ (cornerLabels ι n k).image (gridPlacement page) := by
  intro z hz
  let x : cubeGrid ι n := ⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩
  refine Finset.mem_image.mpr ⟨gridLabel k x, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩)
  · simp [x, hpage, smul_smul]

private theorem placed_width_of_corners_subset (n : ℕ) (page : Option Bool)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (hc : coordinateCubeCorners ι 1 ⊆ S.image (gridPlacement page))
    (hs : ∀ s ∈ S, gridPlacement page s ∈ coordinateCube ι 1) :
    meanWidth (S.image (gridPlacement page)) (hS.image _) = innerCubeWidth ι := by
  classical
  have ht : ((S.image (gridPlacement page)) : Set _) ⊆
      convexHull ℝ (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) := by
    rw [convexHull_coordinateCubeCorners (by norm_num : 0 ≤ (1 : ℝ))]
    intro x hx
    obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp hx
    exact hs s h
  have he := meanWidth_union_of_subset_convexHull (coordinateCubeCorners_nonempty ι 1) ht
  convert! he using 1
  congr 1
  have eq := (Finset.union_eq_right.mpr hc).symm
  convert! eq using 1
  congr! 3

private theorem meanWidth_grid_subset (n : ℕ) (page : Option Bool) (k : Bool)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (hcorner : cornerLabels ι n k ⊆ S) (hgrid : S ⊆ gridLabels ι n k) :
    meanWidth (S.image (gridPlacement page)) (hS.image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 := by
  split
  next h =>
    exact placed_width_of_corners_subset ι n page S hS
      ((corners_subset_placed ι n h).trans (Finset.image_mono _ hcorner))
      (fun _ hs ↦ gridPlacement_grid_mem ι n page k (hgrid hs))
  next h =>
    have he : S.image (gridPlacement page) = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      have hz : ∀ s ∈ S, gridPlacement page s = 0 := by
        intro s hs
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hgrid hs)
        simp [h]
      obtain ⟨s, hs⟩ := hS
      refine ⟨Finset.mem_image.mpr ⟨s, hs, hz s hs⟩, ?_⟩
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hz t ht
    simp [he, meanWidth, support]

theorem meanWidth_gridLabels (n : ℕ) (page : Option Bool) (k : Bool) :
    meanWidth ((gridLabels ι n k).image (gridPlacement page)) ((gridLabels_nonempty ι n k).image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 :=
  meanWidth_grid_subset ι n page k _ (gridLabels_nonempty ι n k) (cornerLabels_subset_gridLabels ι n k) Finset.Subset.rfl

theorem meanWidth_cornerLabels (n : ℕ) (page : Option Bool) (k : Bool) :
    meanWidth ((cornerLabels ι n k).image (gridPlacement page)) ((cornerLabels_nonempty ι n k).image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 :=
  meanWidth_grid_subset ι n page k _ (cornerLabels_nonempty ι n k) Finset.Subset.rfl (cornerLabels_subset_gridLabels ι n k)

theorem meanWidth_gridLabels_union (n : ℕ) (page : Option Bool) :
    meanWidth ((gridLabels ι n false ∪ gridLabels ι n true).image (gridPlacement page))
      (((gridLabels_nonempty ι n false).mono Finset.subset_union_left).image _) = innerCubeWidth ι := by
  refine placed_width_of_corners_subset ι n page (gridLabels ι n false ∪ gridLabels ι n true) ((gridLabels_nonempty ι n false).mono Finset.subset_union_left) ?_ ?_
  · obtain ⟨k, hk⟩ : ∃ k, page = none ∨ page = some k := by cases page <;> simp
    apply (corners_subset_placed ι n hk).trans
    apply Finset.image_mono
    apply (cornerLabels_subset_gridLabels ι n k).trans
    cases k
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact gridPlacement_grid_mem ι n page false h
    · exact gridPlacement_grid_mem ι n page true h

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridLabelSets.lean
section

/-! # The occupied labels for the private and joint doubled-grid tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Every doubled grid in positive dimension has a private noncentral site. -/
instance noncentralGrid_nonempty [Nonempty ι] : Nonempty (NoncentralGrid ι n) := by
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hz : z ∈ coordinateCubeCorners ι 1 :=
    mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl)
  refine ⟨⟨⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩, ?_⟩⟩
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) h
  norm_num [PiLp.smul_apply, z] at this

@[simp] theorem gridPlacement_center (page : Option Bool) :
    gridPlacement (n := n) (ι := ι) page gridCenter = 0 := rfl

@[simp] theorem gridPlacement_left (page : Option Bool) (b : NoncentralGrid ι n) :
    gridPlacement page (.inl (.inr (.inl b)) : DoubledGridSite ι n) =
      if page = none ∨ page = some false then (1 / 2 : ℝ) • (b.val : EuclideanSpace ℝ ι) else 0 := rfl

@[simp] theorem gridPlacement_right (page : Option Bool) (c : NoncentralGrid ι n) :
    gridPlacement page (.inl (.inr (.inr c)) : DoubledGridSite ι n) =
      if page = none ∨ page = some true then (1 / 2 : ℝ) • (c.val : EuclideanSpace ℝ ι) else 0 := rfl

@[simp] theorem gridPlacement_aux (page : Option Bool) (z : coordinateCubeCorners ι 1) :
    gridPlacement (n := n) page (.inr z) = if page = none then z.val else 0 := rfl

theorem mem_gridLabels_false_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n false ↔ s = gridCenter ∨ ∃ b : NoncentralGrid ι n, s = .inl (.inr (.inl b)) := by
  simp only [gridLabels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : EuclideanSpace ℝ ι) = 0
    · exact Or.inl (by simp [gridLabel, hx])
    · exact Or.inr ⟨⟨x, hx⟩, by simp [gridLabel, hx]⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨⟨0, zero_mem_cubeGrid ι n⟩, by simp [gridLabel]⟩
    · exact ⟨b.val, by simp [gridLabel, b.property]⟩

theorem mem_gridLabels_true_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n true ↔ s = gridCenter ∨ ∃ c : NoncentralGrid ι n, s = .inl (.inr (.inr c)) := by
  simp only [gridLabels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : EuclideanSpace ℝ ι) = 0
    · exact Or.inl (by simp [gridLabel, hx])
    · exact Or.inr ⟨⟨x, hx⟩, by simp [gridLabel, hx]⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact ⟨⟨0, zero_mem_cubeGrid ι n⟩, by simp [gridLabel]⟩
    · exact ⟨c.val, by simp [gridLabel, c.property]⟩

theorem mem_gridLabels_union_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n false ∪ gridLabels ι n true ↔ ∃ t, s = .inl t := by
  rw [Finset.mem_union, mem_gridLabels_false_iff, mem_gridLabels_true_iff]
  rcases s with ((⟨⟩ | (b | c)) | o) <;> simp [gridCenter]

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GridPlacementSum.lean
section

/-! # The three original diagonal prices of a family of grid labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
open MeasureTheory

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The sum `a + b + c` on a binary diagonal, computed by the flat law in the original cube. -/
def sumPlacedDiagonal (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty) : ℝ :=
  meanWidth (S.image (gridPlacement none)) (hS.image _) +
    meanWidth (S.image (gridPlacement (some false))) (hS.image _) +
    meanWidth (S.image (gridPlacement (some true))) (hS.image _)

theorem sumPlacedDiagonal_pair (x y : DoubledGridSite ι n) :
    sumPlacedDiagonal {x,y} (Finset.insert_nonempty ..) = sumPlacedWires x y := by
  simp only [sumPlacedDiagonal, Finset.image_insert, Finset.image_singleton, meanWidth_pair, sumPlacedWires]

/-- In positive dimension the original cube has strictly positive diagonal price,
as required in the doubling theorem. Its corners include two distinct endpoints. -/
theorem innerCubeWidth_pos [Nonempty ι] : 0 < innerCubeWidth ι := by
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hne : a ≠ b := by
    intro he
    have h := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) he
    norm_num [a, b] at h
  have hsub : ({a,b} : Finset _) ⊆ coordinateCubeCorners ι 1 := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inl rfl),
      Finset.singleton_subset_iff.mpr (mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl))⟩
  have hmono : meanWidth {a,b} (Finset.insert_nonempty ..) ≤ innerCubeWidth ι := by
    unfold meanWidth innerCubeWidth
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply integral_mono (integrable_support _ _) (integrable_support _ _)
    intro u
    exact Finset.sup'_le _ _ (fun _ hx ↦ Finset.le_sup' _ (hsub hx))
  exact (dist_pos.mpr hne).trans_le ((meanWidth_pair a b) ▸ hmono)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
