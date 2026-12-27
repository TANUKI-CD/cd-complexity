-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalSpan
import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Spectrum.StateObstruction
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Lp.ProdLp
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.IncrementLimit

-- OAI/LinearAlgebra/SpectralBooks/ComparisonStates.lean
section

/-! # A spectral point from absence of additive compression

We apply the compact state-space construction with a zero detector. The
resulting multiplicative state takes nonnegative real values, so it defines a
point of the normalized spectrum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.AuxiliarySeparation

/-- A bounded Strassen preorder which cannot absorb a positive scalar into an
additive catalyst admits a normalized monotone semiring homomorphism. -/
theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have hstates := normalizedStates_nonempty_of_no_catalyst R 0 0 hzero hbound hadd
    (fun D s m hm => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hno D m hm)
  have hdom (z x : S) : z * x ≤ (R x : S) * z :=
    (hmul z _ _ (hbound x)).trans_eq (mul_comm _ _)
  obtain ⟨f, hf, hfbound, _⟩ :=
    exists_monotone_semiringHom_of_normalizedStates R 0 0 hunit hmul hdom (by simpa only [Nat.cast_zero] using hstates)
  refine ⟨fun x => ⟨f x, (hfbound x).1⟩, ?_⟩
  exact ⟨Subtype.ext (map_zero f), Subtype.ext (map_one f),
    fun x y => Subtype.ext (map_add f x y), fun x y => Subtype.ext (map_mul f x y),
    fun _ _ h => hf h⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GroundFieldComparison.lean
section

/-!
# Strict spectral comparison over every field

Adjoin the comparison `y ≤ x` to the restriction order. A normalized spectral
point for the enlarged order would contradict the strict price gap. The state
existence theorem therefore supplies a compression in that order, which pays
for the tensor powers in the original order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal

/-- Strict separation by all spectral points forces one uniform comparison for
all positive powers. Boundedness by naturals and the unit lower bound on
nonzero elements are the rank hypotheses in Strassen's restriction semiring. -/
theorem powerComparison_of_spectral_lt {S : Type*} [CommSemiring S] [Preorder S]
    [IsOrderedAddMonoid S] [IsOrderedMonoid S] (hzero : ∀ z : S, 0 ≤ z)
    (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S)) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {x y : S} (hy : y ≠ 0)
    (hgap : ∀ f : normalizedSpectrum ((· ≤ ·) : S → S → Prop), f.val x < f.val y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  classical
  by_contra hnone
  let R (a : S) : ℕ := (hbound a).choose
  have hno (D : S) (m : ℕ) (hm : 0 < m) : ¬ TradeLE x y (D + m) D :=
    fun h => hnone (powerComparison_of_tradeCompression hzero hbound (hunit y hy) hm h)
  obtain ⟨f, hf⟩ := @spectralPoint_of_no_compression S _ (tradePreorder x y) R
    (fun a => TradeLE.of_le (hzero a)) (fun a => TradeLE.of_le (hbound a).choose_spec)
    (fun _ _ _ _ h g => TradeLE.add h g) (fun z _ _ h => TradeLE.mul_left z h)
    (fun z hz => TradeLE.of_le (hunit z hz)) hno
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : S → S → Prop) :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun a b h => hf.2.2.2.2 a b (TradeLE.of_le h)⟩
  exact (hgap ⟨f, point⟩).not_ge (hf.2.2.2.2 y x (TradeLE.reversed x y))

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [Field K]

/-- Strict comparison in Proposition 2.1, for local linear restriction of
actual finite tensors, over the given ground field. -/
theorem strictSpectralComparison : StrictSpectralComparison.{v} I K :=
  fun _ _ _ hy hgap => powerComparison_of_spectral_lt zero_le_tensor exists_le_natCast
    (fun _ => one_le_of_ne_zero) hy hgap

/-- The finite-family ordinary-sum expansion now has no external
strict-comparison hypothesis. -/
theorem expandedStrictComparison :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum :=
  expandedStrictComparison_of_strict (strictSpectralComparison I K)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteFlattening.lean
section

/-! # Matrix flattenings of finite-party coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped BigOperators Classical

namespace Crossing

variable {I : Type*} (s : I → Prop) [DecidablePred s]

/-- Separate the indices across the two sides of a cut. -/
abbrev cutEquiv (B : I → Type*) := Equiv.piEquivPiSubtypeProd s B

private theorem cut_symm_left {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // s i}) :
      (cutEquiv s D).symm (u,v) i = u i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
private theorem cut_symm_right {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // ¬ s i}) :
      (cutEquiv s D).symm (u,v) i = v i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

/-- Flattening places the indices from the first side of the cut in the rows
and those from the other side in the columns. -/
def cutMatrix {K : Type*} {B : I → Type*} (T : (∀ i, B i) → K) :
    Matrix (∀ i : {i // s i}, B i) (∀ i : {i // ¬ s i}, B i) K :=
  fun r c ↦ T ((cutEquiv s B).symm (r, c))

variable {K : Type*} [Field K] [Fintype I] {A B : I → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [∀ i, Fintype (B i)] in
/-- Local linear maps multiply the flattened matrix on its left and right.
Both multipliers are products of the local entries on their respective sides. -/
theorem cutMatrix_factor_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) :
    ∃ P Q, cutMatrix s X = P * cutMatrix s Y * Q := by
  classical
  obtain ⟨M, hm⟩ := h
  let P : Matrix (∀ i : {i // s i}, B i) (∀ i : {i // s i}, A i) K :=
    fun r a ↦ ∏ i : {i // s i}, M i.val (r i) (a i)
  let Q : Matrix (∀ i : {i // ¬ s i}, A i) (∀ i : {i // ¬ s i}, B i) K :=
    fun a c ↦ ∏ i : {i // ¬ s i}, M i.val (c i) (a i)
  refine ⟨P, Q, ?_⟩
  ext r c
  rw [cutMatrix, hm, ← Equiv.sum_comp (cutEquiv s A).symm, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype s]
  simp only [cut_symm_left, cut_symm_right, P, Q, cutMatrix]
  ring
/-- Matrix rank across any cut decreases under tensor restriction. -/
theorem cutMatrix_rank_le_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) : (cutMatrix s X).rank ≤ (cutMatrix s Y).rank := by
  obtain ⟨P, Q, e⟩ := cutMatrix_factor_of_restriction s X Y h
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteFlatteningProduct.lean
section

/-! # Multiplicativity of matrix rank across a cut of tensor sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical Kronecker
noncomputable section

namespace SiteTensor

open Crossing

variable {I K : Type*} (s : I → Prop) [DecidablePred s]
  {A B : I → Type*}

/-- Flattening a sitewise tensor product pairs the row coordinates of its two
factors, and likewise pairs their column coordinates. -/
theorem cutMatrix_product [Mul K] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2)) =
      ((cutMatrix s T) ⊗ₖ (cutMatrix s U)).submatrix
        (Equiv.arrowProdEquivProdArrow {i // s i} (fun i ↦ A i.val) (fun i ↦ B i.val))
        (Equiv.arrowProdEquivProdArrow {i // ¬s i} (fun i ↦ A i.val) (fun i ↦ B i.val)) := by
  ext r c
  change T _ * U _ = T _ * U _
  apply congrArg₂ (· * ·)
  · apply congrArg T
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]
  · apply congrArg U
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]

/-- The flattening rank across any fixed cut is multiplicative under sitewise
tensor product. -/
theorem cutMatrix_rank_product [Field K] [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2))).rank =
      (cutMatrix s T).rank * (cutMatrix s U).rank := by
  rw [cutMatrix_product, Matrix.rank_submatrix, rank_kronecker]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FlatHullDistance.lean
section

/-!
# Determining distances above a Euclidean hyperplane

If distances to every point of a flat agree with those in a Euclidean
half-space, the triangle inequality gives the Euclidean lower bound between
any two points on its upper side. This gives the lower metric estimate for
the filled hull of the flat and the tangent point in the book construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

private theorem norm_sub_extension (u v : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖u - (v + t • (v - u))‖ = (1 + t) * ‖u - v‖ ∧
    ‖v - (v + t • (v - u))‖ = t * ‖u - v‖ := by
  rw [show u - (v + t • (v - u)) = (1 + t) • (u - v) by module,
    show v - (v + t • (v - u)) = t • (u - v) by module]
  simp [norm_smul, abs_of_nonneg ht, abs_of_nonneg (show 0 ≤ 1 + t by linarith)]

private theorem sqrt_sq_dilate (c d h : ℝ) (hc : 0 ≤ c) :
    Real.sqrt ((c * d) ^ 2 + (c * h) ^ 2) = c * Real.sqrt (d ^ 2 + h ^ 2) := by
  rw [show (c * d) ^ 2 + (c * h) ^ 2 = c ^ 2 * (d ^ 2 + h ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private theorem upper_flat_dist_le_of_lt (flat : E → X) {x y : X} {u v : E}
    {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hx : ∀ w, dist x (flat w) = Real.sqrt (‖u - w‖ ^ 2 + a ^ 2))
    (hy : ∀ w, dist y (flat w) = Real.sqrt (‖v - w‖ ^ 2 + b ^ 2)) :
    Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2) ≤ dist x y := by
  let t := b / (a - b)
  have ht : 0 ≤ t := div_nonneg hb (sub_nonneg.mpr hba.le)
  have ht₀ : t * (a - b) = b := div_mul_cancel₀ _ (sub_ne_zero.mpr hba.ne')
  have ht₁ : (1 + t) * (a - b) = a := by linarith [add_mul 1 t (a - b)]
  let w := v + t • (v - u)
  obtain ⟨hu, hv⟩ := norm_sub_extension u v ht
  have h := dist_triangle x y (flat w)
  rw [hx, hy, hu, hv] at h
  have hx' : Real.sqrt (((1 + t) * ‖u - v‖) ^ 2 + a ^ 2) =
      (1 + t) * Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2) := by
    conv_lhs => rw [← ht₁]
    exact sqrt_sq_dilate _ _ _ (by linarith)
  have hy' : Real.sqrt ((t * ‖u - v‖) ^ 2 + b ^ 2) =
      t * Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2) := by
    conv_lhs => rw [← ht₀]
    exact sqrt_sq_dilate _ _ _ ht
  rw [hx', hy'] at h
  linarith

private theorem upper_flat_dist_le_of_eq (flat : E → X) {x y : X} {u v : E} {a : ℝ}
    (hx : ∀ w, dist x (flat w) = Real.sqrt (‖u - w‖ ^ 2 + a ^ 2))
    (hy : ∀ w, dist y (flat w) = Real.sqrt (‖v - w‖ ^ 2 + a ^ 2)) :
    ‖u - v‖ ≤ dist x y := by
  by_contra! h
  let d := ‖u - v‖
  let ε := d - dist x y
  have hε : 0 < ε := sub_pos.mpr h
  have hd : 0 < d := lt_of_le_of_lt dist_nonneg h
  let t := a ^ 2 / (d * ε)
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) (mul_pos hd hε).le
  have ht' : t * (d * ε) = a ^ 2 := div_mul_cancel₀ _ (mul_pos hd hε).ne'
  let w := v + t • (v - u)
  have htri := dist_triangle x y (flat w)
  obtain ⟨hu, hv⟩ := norm_sub_extension u v ht
  rw [hx, hy, hu, hv] at htri
  have hlow : (1 + t) * d ≤ Real.sqrt (((1 + t) * d) ^ 2 + a ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    linarith [sq_nonneg a]
  have hhigh : t * d + ε ≤ Real.sqrt ((t * d) ^ 2 + a ^ 2) := by
    change _ ≤ dist x y + Real.sqrt ((t * d) ^ 2 + a ^ 2) at htri
    dsimp only [ε]
    linarith
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ t * d + ε) (Real.sqrt_nonneg _)).mpr hhigh
  rw [Real.sq_sqrt (by positivity)] at hsq
  nlinarith [sq_pos_of_pos hε, sq_nonneg a]

/-- Two points on the same side of a Euclidean flat, whose distances to that
flat are known, are separated by at least the Euclidean distance between
their model positions. For different heights the joining line meets the
flat, and for equal heights one tests points arbitrarily far along the flat. -/
theorem euclidean_halfSpace_dist_le (flat : E → X) {x y : X} {u v : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ w, dist x (flat w) = Real.sqrt (‖u - w‖ ^ 2 + a ^ 2))
    (hy : ∀ w, dist y (flat w) = Real.sqrt (‖v - w‖ ^ 2 + b ^ 2)) :
    Real.sqrt (‖u - v‖ ^ 2 + (a - b) ^ 2) ≤ dist x y := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [norm_sub_rev, ← neg_sub b a, neg_sq, dist_comm]
    exact upper_flat_dist_le_of_lt flat ha h hy hx
  · simpa [Real.sqrt_sq (norm_nonneg (u - v))] using upper_flat_dist_le_of_eq flat hx hy
  · exact upper_flat_dist_le_of_lt flat hb h hx hy

/-- Squared version in metric coordinates, for use with CAT(0) comparison. -/
theorem euclidean_halfSpace_dist_sq_le (flat : E → X) {x y : X} {u v : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ w, dist x (flat w) ^ 2 = dist u w ^ 2 + a ^ 2)
    (hy : ∀ w, dist y (flat w) ^ 2 = dist v w ^ 2 + b ^ 2) :
    dist u v ^ 2 + (a - b) ^ 2 ≤ dist x y ^ 2 := by
  have root {q : X} {v : E} {c : ℝ}
      (hq : ∀ w, dist q (flat w) ^ 2 = dist v w ^ 2 + c ^ 2) (w : E) :
      dist q (flat w) = Real.sqrt (‖v - w‖ ^ 2 + c ^ 2) := by
    rw [← dist_eq_norm, ← hq, Real.sqrt_sq dist_nonneg]
  have h := euclidean_halfSpace_dist_le flat ha hb (root hx) (root hy)
  rw [← dist_eq_norm] at h
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ dist u v ^ 2 + (a - b) ^ 2)] using (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mpr h

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FlatHullEmbedding.lean
section

/-!
# Isometric realization of the hull of a flat and an apex

Every point of the convex hull of the horizontal base and an apex lies on
an apex-to-base segment. The Euclidean pairwise distance formula on these
segments determines an isometric realization of the entire hull.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]

/-- The convex hull of the horizontal copy of `E` and the point `(a,H)` in the
Euclidean product of `E` with a line. -/
def flatApexHull (a : E) (H : ℝ) : Set (WithLp 2 (E × ℝ)) :=
  convexHull ℝ (insert (WithLp.toLp 2 (a, H)) (range (fun v : E ↦ WithLp.toLp 2 (v, (0 : ℝ)))))

theorem flatApexHull_base_mem (a : E) (H : ℝ) (v : E) :
    WithLp.toLp 2 (v, (0 : ℝ)) ∈ flatApexHull a H :=
  subset_convexHull _ _ (mem_insert_of_mem _ ⟨v, rfl⟩)

theorem flatApexHull_apex_mem (a : E) (H : ℝ) :
    WithLp.toLp 2 (a, H) ∈ flatApexHull a H :=
  subset_convexHull _ _ (mem_insert _ _)

private theorem horizontal_convex :
    Convex ℝ (range (fun v : E ↦ WithLp.toLp 2 (v, (0 : ℝ)))) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ c d _ _ _
  refine ⟨c • u + d • v, ?_⟩
  apply WithLp.ofLp_injective
  simp

private theorem flatApexHull_segment (a : E) (H : ℝ) (z : flatApexHull a H) :
    ∃ v : E, ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (WithLp.toLp 2 (a,H))
      (WithLp.toLp 2 (v, (0 : ℝ))) t = z.val := by
  have hz : z.val ∈ convexHull ℝ (insert (WithLp.toLp 2 (a, H))
      (range (fun v : E ↦ WithLp.toLp 2 (v, (0 : ℝ))))) := z.property
  rw [convexHull_insert (range_nonempty _), horizontal_convex.convexHull_eq,
    mem_convexJoin] at hz
  rcases hz with ⟨_, rfl : _ = _, _, ⟨v, rfl⟩, hz⟩
  rw [segment_eq_image_lineMap] at hz
  exact ⟨v, hz⟩

private theorem model_ruling_dist_sq (a u v : E) (H s t : ℝ) :
    dist (AffineMap.lineMap (WithLp.toLp 2 (a, H)) (WithLp.toLp 2 (u, (0 : ℝ))) s)
      (AffineMap.lineMap (WithLp.toLp 2 (a, H)) (WithLp.toLp 2 (v, (0 : ℝ))) t) ^ 2 =
      dist (AffineMap.lineMap a u s) (AffineMap.lineMap a v t) ^ 2 +
        ((1 - s) * H - (1 - t) * H) ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- A family of apex-to-base segments satisfying the Euclidean distance formula
induces an isometry of the model convex hull with its prescribed endpoint values. -/
theorem flatApexHull_isometry_of_segments (g : E → X) (b : X) (a : E) (H : ℝ) (P : E → ℝ → X)
    (hzero : ∀ v, P v 0 = b) (hone : ∀ v, P v 1 = g v)
    (hdist : ∀ u v {s t : ℝ}, s ∈ Icc 0 1 → t ∈ Icc 0 1 →
      dist (P u s) (P v t) ^ 2 = dist (AffineMap.lineMap a u s) (AffineMap.lineMap a v t) ^ 2 +
        ((1 - s) * H - (1 - t) * H) ^ 2) :
    ∃ f : flatApexHull a H → X, Isometry f ∧
      (∀ v, f ⟨WithLp.toLp 2 (v, 0), flatApexHull_base_mem a H v⟩ = g v) ∧
      f ⟨WithLp.toLp 2 (a, H), flatApexHull_apex_mem a H⟩ = b := by
  choose foot frac hfrac hrep using flatApexHull_segment a H
  let f (z : flatApexHull a H) := P (foot z) (frac z)
  have metric (u v : E) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      dist (P u s) (P v t) =
        dist (AffineMap.lineMap (WithLp.toLp 2 (a,H)) (WithLp.toLp 2 (u, (0 : ℝ))) s)
          (AffineMap.lineMap (WithLp.toLp 2 (a,H)) (WithLp.toLp 2 (v, (0 : ℝ))) t) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      ((hdist u v hs ht).trans (model_ruling_dist_sq a u v H s t).symm)
  refine ⟨f, Isometry.of_dist_eq (fun x y ↦ ?_), ?_, ?_⟩
  · change dist (f x) (f y) = dist x.val y.val
    simpa only [f, hrep] using metric (foot x) (foot y) (hfrac x) (hfrac y)
  · intro v
    let z : flatApexHull a H := ⟨_, flatApexHull_base_mem a H v⟩
    have h := metric (foot z) v (hfrac z) (right_mem_Icc.mpr zero_le_one)
    rw [hrep, AffineMap.lineMap_apply_one, hone] at h
    exact dist_eq_zero.mp (h.trans (dist_self _))
  · let z : flatApexHull a H := ⟨_, flatApexHull_apex_mem a H⟩
    have h := metric (foot z) a (hfrac z) (left_mem_Icc.mpr zero_le_one)
    rw [hrep, AffineMap.lineMap_apply_zero, hzero] at h
    exact dist_eq_zero.mp (h.trans (dist_self _))

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ContractSum.lean
section

/-! # Contraction of a block direct sum -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

universe v
variable {I : Type*}

private abbrev extendIndex {L : Option I → Type v} (b : L none) (a : ∀ i, L (some i)) :
    ∀ j, L j := Equiv.piOptionEquivProd.symm (b, a)

private theorem extendIndex_inl {A B : Option I → Type v} (b : A none) (a : ∀ i, A (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inl b) (fun i => Sum.inl (a i)) =
      (fun j => Sum.inl (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

private theorem extendIndex_inr {A B : Option I → Type v} (b : B none) (a : ∀ i, B (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inr b) (fun i => Sum.inr (a i)) =
      (fun j => Sum.inr (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

variable {K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Contracting the new site of a direct sum contracts each of its two blocks
against the corresponding part of the covector. -/
theorem ofRaw_contractNew_add (X Y : Raw.{v} (Option I) K) (ξ : X.Leg none ⊕ Y.Leg none → K) :
    ofRaw ((X.add Y).contractNew ξ) =
      ofRaw (X.contractNew (ξ ∘ Sum.inl)) + ofRaw (Y.contractNew (ξ ∘ Sum.inr)) := by
  classical
  rw [← ofRaw_add, ofRaw_eq_iff]
  apply Raw.reindex_equivalent (X := (X.add Y).contractNew ξ)
    (Y := (X.contractNew (ξ ∘ Sum.inl)).add (Y.contractNew (ξ ∘ Sum.inr)))
    (fun _ => Equiv.refl _)
  intro (a : ∀ i, X.Leg (some i) ⊕ Y.Leg (some i))
  change (∑ z : X.Leg none ⊕ Y.Leg none, ξ z * sumCoeff X.coeff Y.coeff
    (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) z a)) =
      sumCoeff (fun x => ∑ b, ξ (Sum.inl b) * X.coeff (extendIndex b x))
        (fun y => ∑ b, ξ (Sum.inr b) * Y.coeff (extendIndex b y)) a
  rw [Fintype.sum_sum_type]
  by_cases hl : ∃ x : ∀ i, X.Leg (some i), (fun i => Sum.inl (x i)) = a
  · obtain ⟨x, rfl⟩ := hl
    rw [sumCoeff_inl]
    simp_rw [extendIndex_inl, sumCoeff_inl]
    have hm (b : Y.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inr b) (fun i => Sum.inl (x i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz none
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
    simp [hm]
  by_cases hr : ∃ y : ∀ i, Y.Leg (some i), (fun i => Sum.inr (y i)) = a
  · obtain ⟨y, rfl⟩ := hr
    rw [sumCoeff_inr]
    simp_rw [extendIndex_inr, sumCoeff_inr]
    have hm (b : X.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inl b) (fun i => Sum.inr (y i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
      · intro z hz
        cases congrFun hz none
    simp [hm]
  have hm (b : X.Leg none ⊕ Y.Leg none) : sumCoeff X.coeff Y.coeff
      (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) b a) = 0 := by
    apply sumCoeff_mixed
    · intro z hz
      exact hl ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
    · intro z hz
      exact hr ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
  rw [sumCoeff_mixed _ _ a (not_exists.mp hl) (not_exists.mp hr)]
  simp [hm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DiagonalContraction.lean
section

/-! # Contraction prices of repeated tensors

In a block direct sum, a covector is a pair of independent covectors on its
summands. Thus the supremum of the ordinary spectral values is additive.
Taking logarithms gives the exact price increase for a positive number of
copies of a nonzero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

private def contractedValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : ℝ :=
  φ.val (ofRaw (T.contractNew ξ))

private def rawContractionValue (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ, contractedValue φ T ξ

private theorem rawContractionValue_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range (contractedValue φ T)) := by
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨(φ.val (ofRaw (Raw.diagonal I K (ULift.{v} (Fin d)))) : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr ((T.contractNew ξ).restricts_diagonal I))

private theorem le_rawContractionValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    contractedValue φ T ξ ≤ rawContractionValue φ T :=
  le_ciSup (rawContractionValue_bdd φ T) ξ

private theorem rawContractionValue_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    rawContractionValue φ X ≤ rawContractionValue φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  apply le_trans _ (le_rawContractionValue φ Y η)
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr hη)

/-- The supremum of the ordinary values of all contractions at the extra site. -/
def classContractionValue (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (rawContractionValue φ) fun _ _ h ↦
    le_antisymm (rawContractionValue_mono φ h.1) (rawContractionValue_mono φ h.2)

theorem classContractionPrice_eq_logb {X : TensorClass.{v} (Option I) K}
    (h : 1 ≤ classContractionValue φ X) :
    classContractionPrice φ X = Real.logb 2 (classContractionValue φ X) := by
  induction X using Quotient.inductionOn with | _ T =>
    change 1 ≤ rawContractionValue φ T at h
    change contractionPrice φ T = Real.logb 2 (rawContractionValue φ T)
    apply le_antisymm
    · apply ciSup_le
      intro ξ
      change 1 * Real.logb 2 (contractedValue φ T ξ) ≤ _
      rw [one_mul]
      by_cases hz : contractedValue φ T ξ = 0
      · simpa [hz] using Real.logb_nonneg (b := 2) (by norm_num) h
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        exact Real.logb_le_logb_of_le (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))
          (le_rawContractionValue φ T ξ)
    · apply (Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le h)).mpr
      apply ciSup_le
      intro ξ
      by_cases hz : contractedValue φ T ξ = 0
      · rw [hz]
        positivity
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        apply (Real.logb_le_iff_le_rpow (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))).mp
        simpa only [rawLogPrice, one_mul, contractedValue] using le_contractionPrice φ T ξ

theorem one_le_classContractionValue {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    1 ≤ classContractionValue φ X := by
  induction X using Quotient.inductionOn with | _ T =>
    obtain ⟨ξ, hξ⟩ := T.exists_contractNew_ne_zero (fun h ↦ hX ((ofRaw_eq_zero_iff T).mpr h))
    apply le_trans _ (le_rawContractionValue φ T ξ)
    exact_mod_cast one_le_raw_spectralValue φ (T.contractNew ξ) hξ

/-- The old spectral values of the blocks add, and their covectors can be
chosen independently. -/
theorem classContractionValue_add (X Y : TensorClass.{v} (Option I) K) :
    classContractionValue φ (X + Y) = classContractionValue φ X + classContractionValue φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    change rawContractionValue φ (X.add Y) = rawContractionValue φ X + rawContractionValue φ Y
    have hv (ζ : X.Leg none ⊕ Y.Leg none → K) :
        contractedValue φ (X.add Y) ζ =
          contractedValue φ X (ζ ∘ Sum.inl) + contractedValue φ Y (ζ ∘ Sum.inr) := by
      simp only [contractedValue, ofRaw_contractNew_add, φ.property.2.2.1, NNReal.coe_add]
    apply le_antisymm
    · apply ciSup_le
      intro ζ
      apply (hv ζ).le.trans
      exact add_le_add (le_rawContractionValue φ X _) (le_rawContractionValue φ Y _)
    · apply le_sub_iff_add_le.mp
      apply ciSup_le
      intro ξ
      apply le_sub_iff_add_le.mpr
      apply le_sub_iff_add_le'.mp
      apply ciSup_le
      intro η
      apply le_sub_iff_add_le'.mpr
      exact (hv (Sum.elim ξ η)).symm.le.trans (le_rawContractionValue φ (X.add Y) _)

theorem classContractionValue_natCast_mul (k : ℕ) (X : TensorClass.{v} (Option I) K) :
    classContractionValue φ (k * X) = k * classContractionValue φ X := by
  induction k with
  | zero =>
    have h := classContractionValue_add φ (0 : TensorClass.{v} (Option I) K) 0
    simp only [add_zero] at h
    simpa using (show classContractionValue φ (0 : TensorClass.{v} (Option I) K) = 0 by linarith)
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, classContractionValue_add, ih,
      Nat.cast_succ, add_mul, one_mul]

/-- A positive full diagonal at all sites raises the contraction price of a
nonzero enlarged tensor by the logarithm of its number of labels. -/
theorem classContractionPrice_natCast_mul {k : ℕ} (hk : 0 < k)
    {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    classContractionPrice φ (k * X) = Real.logb 2 k + classContractionPrice φ X := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hval := one_le_classContractionValue φ hX
  have hmul : 1 ≤ classContractionValue φ (k * X) := by
    rw [classContractionValue_natCast_mul]
    exact one_le_mul_of_one_le_of_one_le hk' hval
  rw [classContractionPrice_eq_logb φ hmul, classContractionPrice_eq_logb φ hval,
    classContractionValue_natCast_mul, Real.logb_mul (by positivity) (zero_lt_one.trans_le hval).ne']

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionPlacement.lean
section

/-! # Old placements after adjoining a site

Grouping along the inclusion of the old sites contributes an empty product of
coordinate bases at the new site. This scalar factor realizes the old tensor
embedding, including when several slots occupy the same old site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable {A I : Type} {K : Type*} [Fintype A] [Fintype I] [CommSemiring K]

private def groupSomeLegEquiv (T : Raw.{v} I K) (j : Option I) :
    (T.group some).Leg j ≃ T.embedOld.Leg j := by
  cases j with
  | none =>
    exact ⟨fun _ => PUnit.unit, fun _ t => (nomatch t.property),
      fun _ => funext fun t => (nomatch t.property), fun _ => rfl⟩
  | some i =>
    exact ⟨fun x => x ⟨i, rfl⟩,
      fun x t => (Option.some.inj t.property).symm ▸ x,
      fun x => by
        funext ⟨k, hk⟩
        cases Option.some.inj hk
        rfl,
      fun _ => rfl⟩

/-- The tensor with a trivial new slot is the old tensor placed by inclusion. -/
theorem ofRaw_embedOld_eq_group_some (T : Raw.{v} I K) :
    ofRaw T.embedOld = ofRaw (T.group some) := by
  symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent (groupSomeLegEquiv T) (fun _ => rfl))

/-- Any placement using the old sites agrees with its composite with the inclusion. -/
theorem ofRaw_embedOld_group (T : Raw.{v} A K) (σ : A → I) :
    ofRaw (T.group σ).embedOld = ofRaw (T.group (some ∘ σ)) :=
  (ofRaw_embedOld_eq_group_some _).trans (ofRaw_eq_iff.mpr (Raw.group_group_equivalent T σ some))

section Prices

variable {F : Type*} [Field F] [Nonempty I]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I F → _ → Prop))
variable (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) F → _ → Prop))

/-- Agreement on the nonzero old tensors gives agreement for all their placements,
including zero tensors, at the respective price scales. -/
theorem rawLogPrice_group_some_comp (c d : ℝ)
    (h : ∀ X : Raw.{v} I F, X.coeff ≠ 0 →
      rawLogPrice ψ d X.embedOld = rawLogPrice φ c X)
    (T : Raw.{v} A F) (σ : A → I) :
    rawLogPrice ψ d (T.group (some ∘ σ)) = rawLogPrice φ c (T.group σ) := by
  by_cases hT : T.coeff = 0
  · have hzero {J : Type} (p : A → J) : (T.group p).coeff = 0 :=
      funext fun x => congrFun hT _
    rw [rawLogPrice_zero ψ _ _ (hzero _), rawLogPrice_zero φ _ _ (hzero _)]
  · have he := h (T.group σ) ((T.group_ne_zero_iff σ).mpr hT)
    simpa only [rawLogPrice, ofRaw_embedOld_group] using he

end Prices
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchCollapse.lean
section

/-! # Diagonals and private vectors at a collapsed placement

At a grouped site a single linear map can multiply by the indicator of
agreement with its central label. Any nonzero private vector at that site
is mutually obtainable with the scalar unit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
section
open PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

private def weightedRead {I J : Type} (read : J → I) (weight : J → K) :
    (I → K) →ₗ[K] (J → K) where
  toFun f := fun j => weight j * f (read j)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

/-- On nonzero scalar units product additivity forces the price to vanish. -/
theorem SitePriceEval.value_unit_eq_zero (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive) :
    p.value (fun (_ : Unit) (_ : B → Unit) (_ : C → Unit) => (1 : K)) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  have hn : T ≠ 0 := by
    intro hz
    exact one_ne_zero (congrFun (congrFun (congrFun hz ()) (fun _ => ())) (fun _ => ()))
  have h : p.value T = p.value (SitePriceEval.splitProduct T T) := by
    apply p.value_reindex (Equiv.prodPUnit Unit).symm (fun _ => (Equiv.prodPUnit Unit).symm)
      (fun _ => (Equiv.prodPUnit Unit).symm)
    intros
    simp [T, SitePriceEval.splitProduct]
  rw [hmul T T hn hn] at h
  change p.value T = 0
  linarith

/-- In a placement grouping the common site with `C`, the full diagonal
has the price of the `B` diagonal. -/
theorem SitePriceEval.MonoGroupedC.value_diagAll_eq_diagB {p : SitePriceEval K B C}
    (hg : p.MonoGroupedC) (W : Type) [Fintype W] :
    p.value (diagAll (K := K) B C W) = p.value (diagB (K := K) B C W) := by
  apply le_antisymm
  · let A := weightedRead (fun (z : W × (C → W)) => (z.1, (fun _ : C => ())))
        (fun z => diagonalCoeff (K := K) z.1 z.2)
    convert hg (diagB (K := K) B C W) A using 2
    funext v x y
    simp [A, weightedRead, diagAll, diagB, placeB, mul_comm]
  · let A := LinearMap.funLeft K K (fun (z : W × (C → Unit)) => (z.1, (fun _ : C => z.1)))
    convert hg (diagAll (K := K) B C W) A using 2
    funext v x y
    simp [A, diagAll, diagB, placeB, diagonalCoeff]

/-- In a placement grouping the common site with `B`, the full diagonal
has the price of the `C` diagonal. -/
theorem SitePriceEval.MonoGroupedB.value_diagAll_eq_diagC {p : SitePriceEval K B C}
    (hg : p.MonoGroupedB) (W : Type) [Fintype W] :
    p.value (diagAll (K := K) B C W) = p.value (diagC (K := K) B C W) := by
  apply le_antisymm
  · let A := weightedRead (fun (z : W × (B → W)) => (z.1, (fun _ : B => ())))
        (fun z => diagonalCoeff (K := K) z.1 z.2)
    convert hg (diagC (K := K) B C W) A using 2
    rfl
  · let A := LinearMap.funLeft K K (fun (z : W × (B → Unit)) => (z.1, (fun _ : B => z.1)))
    convert hg (diagAll (K := K) B C W) A using 2
    funext v x y
    simp [A, diagAll, diagC, placeC, diagonalCoeff]

/-- A nonzero tensor private to the grouped `C` side is a vector at that site. -/
theorem SitePriceEval.MonoGroupedC.value_placeC_eq_zero {p : SitePriceEval K B C}
    (hg : p.MonoGroupedC) (hmul : p.BinaryProductAdditive)
    {U : Type} {Y : C → Type} [Fintype U] [∀ i, Fintype (Y i)]
    (Q : U → (∀ i, Y i) → K) (hQ : Q ≠ 0) : p.value (placeC B Q) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  rw [← p.value_unit_eq_zero hmul]
  change p.value (placeC B Q) = p.value T
  apply le_antisymm
  · let A := weightedRead (fun _ : U × (∀ c, Y c) => ((), (fun _ : C => ())))
        (fun z => Q z.1 z.2)
    convert hg T A using 2
    funext v x y
    simp [A, weightedRead, T, placeC]
  · obtain ⟨u, y, hy⟩ : ∃ u y, Q u y ≠ 0 := by
      by_contra! hh
      exact hQ (funext fun u => funext (hh u))
    let A := weightedRead (fun _ : Unit × (C → Unit) => (u, y)) (fun _ => (Q u y)⁻¹)
    convert hg (placeC B Q) A using 2
    funext v x y
    simp [A, weightedRead, T, placeC, hy]

/-- A nonzero tensor private to the grouped `B` side is a vector at that site. -/
theorem SitePriceEval.MonoGroupedB.value_placeB_eq_zero {p : SitePriceEval K B C}
    (hg : p.MonoGroupedB) (hmul : p.BinaryProductAdditive)
    {U : Type} {X : B → Type} [Fintype U] [∀ i, Fintype (X i)]
    (P : U → (∀ i, X i) → K) (hP : P ≠ 0) : p.value (placeB C P) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  rw [← p.value_unit_eq_zero hmul]
  change p.value (placeB C P) = p.value T
  apply le_antisymm
  · let A := weightedRead (fun _ : U × (∀ b, X b) => ((), (fun _ : B => ())))
        (fun z => P z.1 z.2)
    convert hg T A using 2
    funext v x y
    simp [A, weightedRead, T, placeB]
  · obtain ⟨u, x, hx⟩ : ∃ u x, P u x ≠ 0 := by
      by_contra! hh
      exact hP (funext fun u => funext (hh u))
    let A := weightedRead (fun _ : Unit × (B → Unit) => (u, x)) (fun _ => (P u x)⁻¹)
    convert hg (placeB C P) A using 2
    funext v x y
    simp [A, weightedRead, T, placeB, hx]

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PermutationStretch/StretchDiagonals.lean
section

/-! # Diagonal price as a function of the label count

A label is copied to every occupied site. At the two families of private sites
we allow a family of label coordinates, with one coordinate on an occupied
site and none on an unoccupied site. This treats the full diagonal and both
private diagonals with the same product and restriction argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

private def copies (B C H J W : Type) : Tensor K W (B → H → W) (C → J → W) :=
  fun w x y => if (∀ b h, x b h = w) ∧ (∀ c j, y c j = w) then 1 else 0

omit [Fintype B] [Fintype C] in
private theorem copies_ne_zero (B C H J W : Type) [Nonempty W] :
    copies (K := K) B C H J W ≠ 0 := by
  obtain ⟨w⟩ := ‹Nonempty W›
  intro he
  simpa [copies] using congrFun (congrFun (congrFun he w) (fun _ _ => w)) (fun _ _ => w)

variable (p : SitePriceEval K B C) (H J : Type) [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J]

private theorem value_copies_mono {V W : Type} [Fintype V] [Fintype W] (e : V ↪ W) :
    p.value (copies (K := K) B C H J V) ≤ p.value (copies (K := K) B C H J W) := by
  apply p.mono
  convert siteRestriction_pullback e (fun _ : B => fun (x : H → V) => e ∘ x)
    (fun _ : C => fun (y : J → V) => e ∘ y) (copies (K := K) B C H J W) using 1
  funext w x y
  simp [copies, Tensor.pullback]

private theorem value_copies_mul (hmul : p.BinaryProductAdditive) (V W : Type)
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] :
    p.value (copies (K := K) B C H J (V × W)) =
      p.value (copies (K := K) B C H J V) + p.value (copies (K := K) B C H J W) := by
  rw [← hmul _ _ (copies_ne_zero B C H J V) (copies_ne_zero B C H J W)]
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.arrowProdEquivProdArrow H _ _)
    (fun _ => Equiv.arrowProdEquivProdArrow J _ _)
  intro w x y
  have he : ((∀ b h, x b h = w) ∧ (∀ c j, y c j = w)) ↔
      (((∀ b h, (x b h).1 = w.1) ∧ (∀ c j, (y c j).1 = w.1)) ∧
       ((∀ b h, (x b h).2 = w.2) ∧ (∀ c j, (y c j).2 = w.2))) := by
    simp only [Prod.ext_iff, forall_and]
    tauto
  simp only [copies, he, SitePriceEval.splitProduct, Equiv.refl_apply,
    Equiv.arrowProdEquivProdArrow_apply]
  split_ifs <;> simp_all

private theorem value_copies_eq_logb (hmul : p.BinaryProductAdditive) (W : Type)
    [Fintype W] [Nonempty W] :
    p.value (copies (K := K) B C H J W) =
      p.value (copies (K := K) B C H J (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  let f (n : ℕ) := p.value (copies (K := K) B C H J (Fin n))
  have hc {V Z : Type} [Fintype V] [Fintype Z] (e : V ≃ Z) :
      p.value (copies (K := K) B C H J V) = p.value (copies (K := K) B C H J Z) :=
    le_antisymm (value_copies_mono p H J e.toEmbedding) (value_copies_mono p H J e.symm.toEmbedding)
  have hm (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : f (i*j) = f i + f j := by
    have : Nonempty (Fin i) := Fin.pos_iff_nonempty.mp hi
    have : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
    exact (hc (finProdFinEquiv (m := i) (n := j)).symm).trans (value_copies_mul p H J hmul _ _)
  have hone : f 1 = 0 := by have h := hm 1 1 (by decide) (by decide); norm_num at h; exact h
  exact (hc (Fintype.equivFin W)).trans (dimension_price_eq_logb (p := f)
    (fun _ _ _ hij => value_copies_mono p H J (Fin.castLEEmb hij)) hone hm Fintype.card_pos)

private theorem all_unit {P : Unit → Prop} : (∀ u, P u) ↔ P PUnit.unit :=
  ⟨fun h => h (), fun h u => by cases u; exact h⟩

private theorem value_copies_B (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Unit Empty W) = p.value (diagB (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.funUnique Unit W)
    (fun _ => Equiv.ofUnique _ _)
  intro w x y
  simp [copies, diagB, placeB, diagonalCoeff, Equiv.funUnique, Equiv.piUnique, all_unit]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem value_copies_C (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Empty Unit W) = p.value (diagC (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.ofUnique _ _)
    (fun _ => Equiv.funUnique Unit W)
  intro w x y
  simp [copies, diagC, placeC, diagonalCoeff, Equiv.funUnique, Equiv.piUnique, all_unit]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem value_copies_all (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Unit Unit W) = p.value (diagAll (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.funUnique Unit W)
    (fun _ => Equiv.funUnique Unit W)
  intro w x y
  simp only [copies, diagAll, diagonalCoeff, Equiv.refl_apply]
  by_cases hx : ∀ b, x b PUnit.unit = w <;> by_cases hy : ∀ c, y c PUnit.unit = w <;>
    simp [Equiv.funUnique, Equiv.piUnique, all_unit, hx, hy]

/-- Every private diagonal on the left has logarithmic price determined by the
two-label diagonal on that side. -/
theorem value_diagB_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagB (K := K) B C W) =
      p.value (diagB (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_B] using value_copies_eq_logb p Unit Empty hmul W

/-- The same price formula for a diagonal on the right. -/
theorem value_diagC_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagC (K := K) B C W) =
      p.value (diagC (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_C] using value_copies_eq_logb p Empty Unit hmul W

/-- The full shared diagonal is priced by its binary value. -/
theorem value_diagAll_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagAll (K := K) B C W) =
      p.value (diagAll (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_all] using value_copies_eq_logb p Unit Unit hmul W

/-- The binary diagonal price on the right is nonnegative, since the
one-label diagonal is its restriction and has zero log price. -/
theorem value_diagC_two_nonneg (hmul : p.BinaryProductAdditive) :
    0 ≤ p.value (diagC (K := K) B C (Fin 2)) := by
  have h1 : p.value (diagC (K := K) B C (Fin 1)) = 0 := by
    simpa only [Fintype.card_fin, Nat.cast_one, Real.logb_one, mul_zero] using
      value_diagC_eq_logb p hmul (Fin 1)
  rw [← h1, ← value_copies_C, ← value_copies_C]
  exact value_copies_mono p Empty Unit (Fin.castLEEmb (by decide))

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionContraction.lean
section

/-! # Contraction prices for the two wires through the new party

A contraction yields an arbitrary matrix on the two old endpoints. Both the
row-label and the column-label wire supply this matrix. When the two label
types agree, the equality covector attains the old wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

omit [Nonempty I] in
private theorem contractNew_newStar_eq (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) :
    (Raw.newStar K a b A B).contractNew ξ =
      Raw.endpointMatrix a b A B (fun s t ↦ ξ (s,t)) := by
  exact congrArg (Raw.mk _ _) (funext (Raw.contractNew_newStar_coeff K a b A B ξ))

/-- Every covector on the two new-party wires yields a matrix supplied by
either old endpoint wire. -/
theorem contractionPrice_newStar_le (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    contractionPrice φ (Raw.newStar K a b A B) ≤
      min (rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K A).group ![a,b]))
          (rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K B).group ![a,b])) := by
  apply ciSup_le
  intro ξ
  rw [contractNew_newStar_eq a b A B ξ]
  exact le_min (rawLogPrice_mono φ zero_le_one (Raw.endpointMatrix_restricts_leftWire a b _))
    (rawLogPrice_mono φ zero_le_one (Raw.endpointMatrix_restricts_rightWire a b _))

/-- Choosing the equality covector on a pair of wires with the same label
space realizes exactly the old wire joining their other endpoints. -/
theorem contractionPrice_newStar_self (a b : I) (A : Type) [Fintype A] :
    contractionPrice φ (Raw.newStar K a b A A) =
      rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K A).group ![a,b]) := by
  apply le_antisymm ((contractionPrice_newStar_le φ a b A A).trans (min_le_left _ _))
  let ξ (s : A × A) : K := if s.1 = s.2 then 1 else 0
  have h := le_contractionPrice φ (Raw.newStar K a b A A) ξ
  rw [contractNew_newStar_eq, rawLogPrice, Raw.ofRaw_endpointMatrix_diagonal] at h
  exact h

private theorem logPrice_wire_power (a b : I) (n : ℕ) :
    rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K (Fin n → Fin 2)).group ![a,b]) =
      n * rawWireDistance φ 1 a b := by
  rw [rawLogPrice, ofRaw_group_diagonal_fun_fin]
  change 1 * Real.logb 2 (normalizedSpectrum.toRingHom φ (_ ^ n) : ℝ≥0) = _
  rw [map_pow, NNReal.coe_pow, Real.logb_pow, one_mul]
  simp [rawWireDistance, rawLogPrice, normalizedSpectrum.toRingHom]

private theorem ofRaw_newStar_words (a b : I) (m n : ℕ) :
    ofRaw (Raw.newStar K a b (Fin m → Fin 2) (Fin n → Fin 2)) =
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ n := by
  rw [ofRaw_newStar, ofRaw_group_diagonal_fun_fin, ofRaw_group_diagonal_fun_fin]

/-- The smaller of the two wire multiplicities bounds the old contraction
price in units of the old endpoint distance. -/
theorem classContractionPrice_wire_powers_le (a b : I) (m n : ℕ) :
    classContractionPrice φ
      (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
       ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ n) ≤
      min (m : ℝ) n * rawWireDistance φ 1 a b := by
  rw [← ofRaw_newStar_words]
  have h := contractionPrice_newStar_le φ a b (Fin m → Fin 2) (Fin n → Fin 2)
  have hdist : 0 ≤ rawWireDistance φ 1 a b := rawLogPrice_nonneg φ zero_le_one _
  rw [logPrice_wire_power, logPrice_wire_power, ← min_mul_of_nonneg _ _ hdist] at h
  exact h

/-- Equal powers of the new wires attain the prescribed old distance. -/
theorem classContractionPrice_wire_powers_self (a b : I) (m : ℕ) :
    classContractionPrice φ
      (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
       ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ m) =
      (m : ℝ) * rawWireDistance φ 1 a b := by
  rw [← ofRaw_newStar_words]
  exact (contractionPrice_newStar_self φ a b (Fin m → Fin 2)).trans
    (logPrice_wire_power φ a b m)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IntersectingSubmodularity.lean
section

/-! # Intersecting submodularity at a spectral placement

The four partial diagonals are evaluated by a single point of the tensor
spectrum on the same placement. We apply the finite common-label degeneration
at that point, eliminate its linear label overhead and telescope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

section

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- In every characteristic, the diagonal prices in a spectral space are
intersecting submodular (Lemma `lem:submod`). -/
theorem SpectralPlacementPrices.intersectingSubmodular
    (P : SpectralPlacementPrices K X) [DecidableEq X] :
    IntersectingSubmodular P.diagonal := by
  classical
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  let k := I.card - 1
  let m := (A \ I).card
  obtain ⟨e, hj, ho, ha, hu⟩ := exists_incrementSite_embedding hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  have hk : k + 1 = I.card := by dsimp [k]; omega
  have hjne : (incrementJointMask k m).Nonempty := ⟨.inl 0, by simp [incrementJointMask]⟩
  have hone : (incrementOldMask k m).Nonempty := ⟨.inl 0, by simp [incrementOldMask]⟩
  have hane : (incrementAuxMask k m).Nonempty := Finset.insert_nonempty _ _
  have hune : (Finset.univ : Finset (IncrementSite k m)).Nonempty := Finset.univ_nonempty
  obtain ⟨φ, c, hc, hd⟩ := P.exists_point_diagonal_map e
  apply priceIncrement_of_finite_diagonal hcard (P.diagonal_nonneg _)
  intro q hq
  let L := 2 * (k+1) * (q-1) + 1
  have hqpos : 0 < q := by omega
  have hL : 0 < L := Nat.zero_lt_succ _
  let D (S : Finset (IncrementSite k m)) (n : ℕ) :=
    (φ.val (ofRaw (Raw.maskDiagonal K S (Fin n))) : ℝ)
  have hD (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      0 < D S n := by
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h := φ.property.2.2.2.2 _ _
      (show (1 : TensorClass.{0} (IncrementSite k m) K) ≤ ofRaw (Raw.maskDiagonal K S (Fin n)) from
        Raw.one_restricts_of_nonzero _ (Raw.maskDiagonal_ne_zero S hs (Fin n)))
    rw [φ.property.2.1] at h
    exact_mod_cast zero_lt_one.trans_le h
  have comp := commonLabel_value_le K q k m φ
  unfold coeffValue at comp
  rw [ofCoeffs_incrementTargetBasis, ofCoeffs_incrementSourceBasis,
    φ.property.2.2.2.1, φ.property.2.2.2.1] at comp
  have hr : D Finset.univ q * D (incrementJointMask k m) q ≤
      D (incrementOldMask k m) q * D (incrementAuxMask k m) L := by exact_mod_cast comp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (hD _ hune q hqpos) (hD _ hjne q hqpos)) hr
  rw [Real.logb_mul (hD _ hune _ hqpos).ne' (hD _ hjne _ hqpos).ne',
    Real.logb_mul (hD _ hone _ hqpos).ne' (hD _ hane _ hL).ne'] at hlog
  have hp (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      c * Real.logb 2 (D S n) = P.diagonal (S.map e) * Real.logb 2 n := by
    dsimp only [D]
    rw [maskDiagonal_log_price φ S hs hn, hd S hs, mul_assoc]
  have res := mul_le_mul_of_nonneg_left hlog hc
  rw [mul_add, mul_add, hp _ hune _ hqpos, hp _ hjne _ hqpos, hp _ hone _ hqpos,
    hp _ hane _ hL, hu, hj, ho, ha, ← add_mul] at res
  simpa only [L, hk] using res

/-- Equation `eq:width-increment` for the cost of adjoining one new site. -/
theorem SpectralPlacementPrices.diminishingIncrements
    (P : SpectralPlacementPrices K X) [DecidableEq X] : DiminishingIncrements P.diagonal :=
  intersectingSubmodular_iff_diminishingIncrements.mp P.intersectingSubmodular

end

end SpectralBooks
end LinearAlgebra
end OAI

end
