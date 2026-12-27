-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import Mathlib.Analysis.Convex.Hull
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Basis.Defs

-- OAI/LinearAlgebra/SpectralBooks/TangentPrice.lean
section

/-! # One-sided tangent prices of convex dilation profiles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- At the center of a dilation the price vanishes. Nonnegativity then bounds
its increasing secant slopes from below, giving a finite tangent price. -/
theorem exists_tangentPrice {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Icc 0 R) f) (hzero : f 0 = 0)
    (hnonneg : ∀ h ∈ Icc 0 R, 0 ≤ f h) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D) := by
  have hm : MonotoneOn (slope f 0) (Ioo 0 R) :=
    (hconv.monotoneOn_slope_gt ⟨le_rfl, hR.le⟩).mono
      (fun _ hh ↦ ⟨Ioo_subset_Icc_self hh, hh.1⟩)
  have hl : 0 ∈ lowerBounds (slope f 0 '' Ioo 0 R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa only [slope_def_field, hzero, sub_zero] using
      div_nonneg (hnonneg _ (Ioo_subset_Icc_self hh)) hh.1.le
  have hne : (Ioo 0 R).Nonempty := nonempty_Ioo.mpr hR
  refine ⟨_, le_csInf (hne.image _) hl, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    hm.tendsto_nhdsWithin_Ioo_right hne ⟨0, hl⟩

/-- Dilating the configuration by a positive factor multiplies its tangent
price by the same factor. -/
theorem tangentPrice_rescale {f : ℝ → ℝ} {D t : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D)) (ht : 0 < t) :
    Tendsto (fun h ↦ f (t * h) / h) (𝓝[>] 0) (𝓝 (t * D)) := by
  have hscale : Tendsto (fun h ↦ t * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge
  apply ((hf.comp hscale).const_mul t).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp
  field_simp

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ConvexPatch.lean
section

/-! # Recovering a convex dilation profile from its one-sided slopes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

private theorem convexPatch_tendsto_increment {f : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi t) t)) := by
  have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hti
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right t hh
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp hshift

/-- The last real-variable step of the flat diagonal law. Here `f t` is the price
of the configuration dilated by `t` and `W` is its normalized mean width. -/
theorem convexPatch_price_eq_of_increment_limsup {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1,
      limsup (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) ≤ W) :
    f 1 = W := by
  have hderiv₀ : HasDerivWithinAt f W (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun h ↦ slope f 0 h) _ _
    simpa only [slope_def_field, hzero, sub_zero] using htangent
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
    have hlim := convexPatch_tendsto_increment hconv ht
    have hupper := hinc t ht
    rw [hlim.limsup_eq] at hupper
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlo := hconv.le_slope_of_hasDerivWithinAt_Ioi h₀ (interior_subset hti) ht.1 hderiv₀
    have hhi := (hconv.slope_le_leftDeriv_of_mem_interior h₀ hti ht.1).trans
      ((hconv.leftDeriv_le_rightDeriv_of_mem_interior hti).trans hupper)
    have heq := le_antisymm hhi hlo
    simp only [slope_def_field, hzero, sub_zero] at heq
    exact (div_eq_iff ht.1.ne').mp heq
  have hclosed := hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)

/-- Version of the convex patch argument using an eventual epsilon bound for
each interior difference quotient. -/
theorem convexPatch_price_eq_of_eventually_increment_le {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1, ∀ ε > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (t + h) - f t) / h ≤ W + ε) :
    f 1 = W := by
  apply convexPatch_price_eq_of_increment_limsup hconv hcont hzero htangent
  intro t ht
  have hlim := convexPatch_tendsto_increment hconv ht
  rw [hlim.limsup_eq]
  exact le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hlim (hinc t ht ε hε)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GaussianTies.lean
section

/-! # Uniqueness of projections of a finite set in a Gaussian direction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A tie between two distinct points has Gaussian measure zero, since their
difference gives a one-dimensional projection of positive variance. -/
theorem measure_projection_tie_eq_zero {x y : E} (hxy : x ≠ y) :
    stdGaussian E {u : E | ⟪u, x⟫ = ⟪u, y⟫} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ (x - y)
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos hnorm
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  convert hzero using 2
  ext u
  change ⟪u, x⟫ = ⟪u, y⟫ ↔ ⟪x - y, u⟫ = 0
  rw [real_inner_comm u (x - y), inner_sub_right, sub_eq_zero]

/-- Almost every Gaussian direction separates every pair in a finite point set. -/
theorem ae_no_ties (S : Finset E) :
    ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [ae_iff, not_not] using measure_projection_tie_eq_zero hxy
  filter_upwards [h] with u hu heq using False.elim (hu heq)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WidthPartition.lean
section

/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the sites so that the specified vertex is the origin. -/
def centeredSites (S : Finset E) (v : E) : Finset E := S.image (· - v)

theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E) :
    u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]

theorem sum_normalCone_indicators {S : Finset E} (h0 : 0 ∈ S) (u : E)
    (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y) :
    ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u =
      support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦
    (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Summing over all original sites gives the width exactly when the origin is
among the sites. The Gaussian hyperplanes on which the maximizer ties are null. -/
theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S) :
    ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
      ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E =
      meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v |>.sup
      (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/LocalPatch.lean
section

/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized prices of translated and contracted finite configurations have
the specified Gaussian mean width as their tangent price at `y`. -/
def HasTangentMeanWidth (δ : Finset E → ℝ) (y : E) : Prop :=
  ∀ (U : Finset E) (hU : U.Nonempty),
    Tendsto (fun h : ℝ ↦ δ (U.image (fun w ↦ y + h • w)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth U hU))

variable (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
  (hsub : IntersectingSubmodular δ)
  {S : Finset E}
  (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) →
    δ (S ∪ T) = δ S)

include hmono hsub hhull

omit [BorelSpace E] in
/-- At a fixed dilation `M`, the price increment at a site is bounded to
first order by the width increment of the centered dilate. -/
theorem eventually_price_increment_div_le_dilated {y : E} (hy : y ∈ S) (v : E)
    (htangent : HasTangentMeanWidth δ y) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    let U := (centeredSites S y).image (M • ·)
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      meanWidth (insert v U) (Finset.insert_nonempty _ _) -
      meanWidth U ((Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _) + ε := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  have hlim := (htangent (insert v U) (Finset.insert_nonempty _ _)).sub (htangent U hU)
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM), happ] with h hh hbound
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.1.le hM.le, ((lt_div_iff₀ hM).mp hh.2).le⟩
  have hinc := price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS
    (y + h • v)
  simp only [Finset.image_insert, ← sub_div] at hbound
  exact (div_le_div_of_nonneg_right hinc hh.1.le).trans hbound.le

/-- Upper right marginal price at a site in terms of the positive part of the
motion projected onto directions supporting that site. -/
theorem eventually_price_increment_div_le_normalCone {y : E} (hy : y ∈ S)
    (v : E) (htangent : HasTangentMeanWidth δ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      Real.sqrt (2 * Real.pi) *
        (∫ u in normalConeAtZero (centeredSites S y), max ⟪u, v⟫ 0 ∂stdGaussian E) + ε := by
  have h0 : 0 ∈ centeredSites S y := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  have hlim := tendsto_meanWidth_insert_smul_sub h0 v
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hnear⟩ := ((eventually_gt_atTop (0 : ℝ)).and happ).exists
  filter_upwards [eventually_price_increment_div_le_dilated δ hmono hsub hhull hy v htangent
    hM (half_pos hε)] with h hbound
  linarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FlatPatch.lean
section

/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dilation about the origin preserves the normal cone at the corresponding site. -/
theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t) :
    normalConeAtZero (centeredSites (S.image (t • ·)) (t • v)) =
      normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def marginal (S : Finset E) (v : E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u in normalConeAtZero (centeredSites S v),
    max ⟪u, v⟫ 0 ∂stdGaussian E

/-- The collective dilation increment is at most the sum of the individual
normal-cone marginals, even when several of the new sites coincide. -/
private theorem eventually_dilation_increment_div_le
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (t : ℝ)
    (hlocal : ∀ v ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (insert (t • v + h • v) (S.image (t • ·))) - δ (S.image (t • ·))) / h ≤
        marginal S v + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (S.image ((t + h) • ·)) - δ (S.image (t • ·))) / h ≤ meanWidth S ⟨0, h0⟩ + ε := by
  intro ε hε
  have hS : S.Nonempty := ⟨0, h0⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset S).mpr
    (fun v hv ↦ hlocal v hv (ε / S.card) (div_pos hε hcard))]
    with h (hh : 0 < h) hbound
  have hc := conditioning_image_le hmono hsub (hS.image (t • ·)) S ((t + h) • ·)
  calc
    _ ≤ (∑ v ∈ S, (δ (insert ((t + h) • v) (S.image (t • ·))) - δ (S.image (t • ·)))) / h :=
      div_le_div_of_nonneg_right (by linarith only [hc]) hh.le
    _ = ∑ v ∈ S, (δ (insert (t • v + h • v) (S.image (t • ·))) -
        δ (S.image (t • ·))) / h := by rw [Finset.sum_div]; simp_rw [add_smul]
    _ ≤ ∑ v ∈ S, (marginal S v + ε / S.card) := Finset.sum_le_sum hbound
    _ = meanWidth S ⟨0, h0⟩ + ε := by
      rw [Finset.sum_add_distrib, show ∑ v ∈ S, marginal S v = meanWidth S ⟨0, h0⟩ from
        sum_normalCone_marginals h0, Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- The patch reduction of the flat diagonal law. Translate a relative interior
site to the origin and include it in `S`. The tangent hypothesis is used only at
strictly interior dilations of its vertices. The hull condition concerns the
dilated configurations inside the given patch. -/
theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E) →
      δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v)) :
    δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have h := convexPatch_price_eq_of_eventually_increment_le hconv hcont
    (by simpa [Finset.image_const hS] using hzero) (by simpa using htan₀ S hS) ?_
  · simpa using h
  · intro t ht
    apply eventually_dilation_increment_div_le δ hmono hsub h0 t
    intro v hv ε hε
    have hy := Finset.mem_image_of_mem (t • ·) hv
    have hlocal := eventually_price_increment_div_le_normalCone δ
      (fun _ _ _ h ↦ hmono h) hsub (hhull t ht) hy v
      (htan t ⟨ht.1.le, ht.2⟩ v hv) hε
    simpa only [marginal, normalConeAtZero_centeredSites_smul S v ht.1] using hlocal

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TriangleDensity.lean
section

/-! # Gaussian smoothing of the absolute projections in the triangle-density argument -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section

/-- The one-variable profile used to recover the even moments of a hemisphere restriction. -/
noncomputable def gaussianAbsProfile (a : ℝ) : ℝ :=
  ∫ x, |x + a| ∂gaussianReal 0 1

private theorem gaussianAbsProfile_hasDerivAt (a : ℝ) :
    HasDerivAt gaussianAbsProfile (1 - 2 * (gaussianReal 0 1).real (Iic (-a))) a := by
  let μ := gaussianReal 0 1
  let s := Iic (-a)
  let q := s.indicator (fun _ => (2 : ℝ))
  have hms : MeasurableSet s := measurableSet_Iic
  have hq : Integrable q μ := (integrable_const (2 : ℝ)).indicator hms
  have hqint : ∫ x, (1 - q x) ∂μ = 1 - 2 * μ.real s := by
    rw [integral_sub (integrable_const _) hq, integral_indicator hms]
    simp [mul_comm]
  rw [← hqint]
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := fun t x : ℝ => |x + t|)
    (F' := fun x => 1 - q x) (bound := fun _ => (1 : ℝ)) (s := univ)
    univ_mem ?_ ?_ ?_ ?_ (integrable_const 1) ?_).2
  · exact Eventually.of_forall fun t => by fun_prop
  · exact (IsGaussian.integrable_id.add (integrable_const a)).abs
  · exact (integrable_const (1 : ℝ) |>.sub hq).aestronglyMeasurable
  · refine ae_of_all _ fun x => LipschitzOnWith.of_dist_le_mul ?_
    intro t ht u hu
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (x + t) (x + u)
  · let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [μ.ae_ne (-a)] with x hx
    have H := (hasDerivAt_id a).const_add x
    rcases lt_or_gt_of_ne hx with hl | hl
    · have hmem : x ∈ s := hl.le
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_neg (show x + a < 0 by linarith)).comp a H
    · have hmem : x ∉ s := not_le_of_gt hl
      norm_num [q, hmem]
      simpa [Function.comp_def] using
        (hasDerivAt_abs_pos (show 0 < x + a by linarith)).comp a H

private theorem stdGaussian_cdf_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t => (gaussianReal 0 1).real (Iic t)) (gaussianPDFReal 0 1 a) a := by
  let p := gaussianPDFReal 0 1
  have hp : Continuous p := by unfold p gaussianPDFReal; fun_prop
  have hpint : Integrable p := integrable_gaussianPDFReal 0 1
  have heq : (fun t => (gaussianReal 0 1).real (Iic t)) =
      fun t => (∫ x in Iic 0, p x) + ∫ x in (0 : ℝ)..t, p x := by
    funext t
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x),
      ← intervalIntegral.integral_Iic_sub_Iic hpint.integrableOn hpint.integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).const_add _

/-- Differentiating the smoothed absolute value twice gives twice the standard Gaussian density. -/
theorem gaussianAbsProfile_hasDerivAt_deriv (a : ℝ) :
    HasDerivAt (deriv gaussianAbsProfile) (2 * gaussianPDFReal 0 1 a) a := by
  have hdf := funext fun t => (gaussianAbsProfile_hasDerivAt t).deriv
  rw [hdf]
  have h := (hasDerivAt_const a (1 : ℝ)).sub
    (((stdGaussian_cdf_hasDerivAt (-a)).comp a (hasDerivAt_id a).neg).const_mul 2)
  simpa [Function.comp_def, gaussianPDFReal] using! h

theorem gaussianAbsProfile_smooth : ContDiff ℝ ∞ gaussianAbsProfile := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun a => (gaussianAbsProfile_hasDerivAt a).differentiableAt, ?_⟩
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun a => (gaussianAbsProfile_hasDerivAt_deriv a).differentiableAt, ?_⟩
  rw [funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
  unfold gaussianPDFReal
  fun_prop

/-- All even derivatives at the origin detect a moment, including the constant moment. -/
theorem gaussianAbsProfile_even_deriv_ne_zero (j : ℕ) :
    iteratedDeriv (2 * j) gaussianAbsProfile 0 ≠ 0 := by
  cases j with
  | zero =>
    simp only [Nat.mul_zero, iteratedDeriv_zero, gaussianAbsProfile, add_zero]
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply ne_of_gt
    rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) IsGaussian.integrable_id.abs]
    have hs : Function.support (fun x : ℝ => |x|) = ({0} : Set ℝ)ᶜ := by ext x; simp
    simp [hs, measure_compl]
  | succ k =>
    rw [show 2 * (k+1) = 2 * k + 1 + 1 by omega,
      iteratedDeriv_succ', iteratedDeriv_succ',
      funext fun a => (gaussianAbsProfile_hasDerivAt_deriv a).deriv]
    have hp : (fun a => 2 * gaussianPDFReal 0 1 a) =
        fun a : ℝ => (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-(a^2 / 2)) := by
      funext a
      simp [gaussianPDFReal, div_eq_mul_inv, mul_assoc]
    rw [hp, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
      ← Polynomial.coeff_zero_eq_aeval_zero']
    have hc := Polynomial.coeff_hermite_explicit k 0
    simp at hc
    rw [hc]
    simp [Nat.doubleFactorial_pos _ |>.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Differentiation on compact parameter sets with an integrable signed weight.
The bound on the derivative comes from the continuous kernel on a compact rectangle. -/
private theorem integral_weightedKernel_hasDerivAt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) (K K' : ℝ × X → ℝ)
    (hK : Continuous K) (hK' : Continuous K')
    (hd : ∀ t x, HasDerivAt (fun s => K (s,x)) (K' (t,x)) t) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, w x * K (t,x) ∂μ) (∫ x, w x * K' (a,x) ∂μ) a := by
  let s := Icc (a - 1) (a + 1)
  have hs : s ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a - 1) (b := a + 1)).prod (isCompact_univ (X := X))).bddAbove_image
    (f := fun p : ℝ × X => |K' p|) hK'.abs.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_univ (X := X)).bddAbove_image
    (f := fun x : X => |K (a,x)|) (hK.comp (continuous_const.prodMk continuous_id)).abs.continuousOn
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => w x * K (t,x)) μ :=
    hw.aestronglyMeasurable.mul (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => w x * K (t,x)) (F' := fun t x => w x * K' (t,x))
    (bound := fun x => |w x| * M) hs (.of_forall hm) ?_ ?_ ?_ (hw.abs.mul_const M) ?_).2
  · apply (hw.abs.mul_const N).mono' (hm a)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hN ⟨x, mem_univ _, rfl⟩) (abs_nonneg _)
  · exact hw.aestronglyMeasurable.mul
      (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ae_of_all _ fun x t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨(t,x), ⟨ht, mem_univ _⟩, rfl⟩) (abs_nonneg _)
  · exact ae_of_all _ fun x t _ => (hd t x).const_mul (w x)

/-- The Gaussian averages used in the proof of triangle density determine every even
moment of a bounded continuous projection. An integrable real weight allows signed measures. -/
theorem even_moments_zero_of_gaussianAbsProfile {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) {u : X → ℝ} (hu : Continuous u)
    (hann : ∀ t : ℝ, ∫ x, w x * gaussianAbsProfile (t * u x) ∂μ = 0) (j : ℕ) :
    ∫ x, w x * u x ^ (2 * j) ∂μ = 0 := by
  let K (n : ℕ) (p : ℝ × X) :=
    u p.2 ^ n * iteratedDeriv n gaussianAbsProfile (p.1 * u p.2)
  have hc (n : ℕ) : Continuous (K n) :=
    ((hu.comp continuous_snd).pow n).mul
      ((gaussianAbsProfile_smooth.continuous_iteratedDeriv n (by simp)).comp
        (continuous_fst.mul (hu.comp continuous_snd)))
  have hz (n : ℕ) : ∀ t : ℝ, ∫ x, w x * K n (t,x) ∂μ = 0 := by
    induction n with
    | zero => simpa [K] using hann
    | succ n ih =>
      intro t
      have hd (a : ℝ) (x : X) : HasDerivAt (fun s => K n (s,x)) (K (n+1) (a,x)) a := by
        have hl := (gaussianAbsProfile_smooth.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
          (a * u x)).hasDerivAt
        convert! ((hl.comp a ((hasDerivAt_id a).mul_const (u x))).const_mul (u x ^ n)) using 1
        simp [K, iteratedDeriv_succ, pow_succ]
        ring
      have H := integral_weightedKernel_hasDerivAt hw (K n) (K (n+1)) (hc n) (hc (n+1)) hd t
      rw [funext ih] at H
      simpa using H.deriv.symm
  have H := hz (2 * j) 0
  simp only [K, zero_mul, ← mul_assoc, integral_mul_const, mul_eq_zero] at H
  exact H.resolve_right (gaussianAbsProfile_even_deriv_ne_zero j)

open scoped RealInnerProductSpace

/-- A finite signed weight on unit vectors annihilating all absolute projections
also annihilates every even power of every linear projection. -/
theorem even_moments_zero_of_abs_projections {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (hw : Integrable w μ) {u : X → E} (hu : Continuous u)
    (hunit : ∀ x, ‖u x‖ = 1) (hann : ∀ g : E, ∫ x, w x * |⟪u x, g⟫| ∂μ = 0)
    (z : E) (j : ℕ) : ∫ x, w x * ⟪u x, z⟫ ^ (2 * j) ∂μ = 0 := by
  apply even_moments_zero_of_gaussianAbsProfile hw (hu.inner continuous_const) _ j
  intro t
  let γ := stdGaussian E
  let F (x : X) (g : E) := w x * |⟪u x, g + t • z⟫|
  have hdist (x : X) : γ.map (innerSL ℝ (u x)) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal]
    simp only [γ, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      innerSL_apply_norm, hunit, one_pow, Real.toNNReal_one]
  have hinner (x : X) : w x * gaussianAbsProfile (t * ⟪u x, z⟫) = ∫ g, F x g ∂γ := by
    unfold F gaussianAbsProfile
    rw [← hdist x, integral_map (by fun_prop) (by fun_prop), integral_const_mul]
    simp [inner_add_right, real_inner_smul_right, innerSL_apply_apply ℝ]
  simp_rw [hinner]
  have hFi : Integrable (Function.uncurry F) (μ.prod γ) := by
    refine (hw.abs.mul_prod ((IsGaussian.integrable_id (μ := γ)).norm.add
      (integrable_const ‖t • z‖))).mono' ?_ ?_
    · apply hw.aestronglyMeasurable.comp_fst.mul
      exact ((hu.comp continuous_fst).inner
        (continuous_snd.add continuous_const) (𝕜 := ℝ)).abs.aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      change ‖w p.1 * |⟪u p.1, p.2 + t • z⟫|‖ ≤ |w p.1| * (‖p.2‖ + ‖t • z‖)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ‖u p.1‖ * ‖p.2 + t • z‖ := abs_real_inner_le_norm _ _
        _ = ‖p.2 + t • z‖ := by rw [hunit, one_mul]
        _ ≤ _ := norm_add_le _ _
  rw [integral_integral_swap hFi]
  simp only [F, hann, integral_zero]

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IntervalMoments.lean
section

/-! # Moment determinacy for measures concentrated on a bounded interval -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- Two finite measures concentrated on a bounded interval and having equal moments
in every natural degree are equal. -/
theorem measure_eq_of_moments_of_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hdom (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      integrableExpSet id ξ = univ :=
    eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc aemeasurable_id hξ
  have hhol (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      AnalyticOnNhd ℂ (complexMGF id ξ) univ := by
    simpa [hdom ξ hξ] using (analyticOnNhd_complexMGF (X := id) (μ := ξ))
  have hder (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) (n : ℕ) :
      iteratedDeriv n (complexMGF id ξ) 0 = ((∫ x, x ^ n ∂ξ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simp [hdom ξ hξ])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal]
  apply Measure.ext_of_complexMGF_id_eq
  apply (hhol μ hμ).eq_of_eventuallyEq (hhol ν hν) (z₀ := 0)
  have hμseries := ((hhol μ hμ) 0 (mem_univ _)).hasFPowerSeriesAt
  have hνseries := ((hhol ν hν) 0 (mem_univ _)).hasFPowerSeriesAt
  simp_rw [hder μ hμ, hm] at hμseries
  simp_rw [hder ν hν] at hνseries
  filter_upwards [hμseries.eventually_hasSum_sub, hνseries.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SphereProjections.lean
section

/-! # Determining a sphere measure from half-line projections -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric Set
open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

/-- The projected laws on closed negative hemispheres determine a finite sphere measure.
The opposite direction recovers the positive hemisphere. -/
theorem sphereMeasure_eq_of_negative_projection (ξ η : Measure S)
    [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (h : ∀ z : E, (ξ.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)
      = (η.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)) :
    ξ = η := by
  let p (z : E) (x : S) := ⟪(x : E), z⟫_ℝ
  have hp (z : E) : Measurable (p z) := (continuous_subtype_val.inner continuous_const).measurable
  have hneg (z : E) : (ξ.map (p z)).restrict (Iic 0) = (η.map (p z)).restrict (Iic 0) := by
    rw [Measure.restrict_map (hp z) measurableSet_Iic, Measure.restrict_map (hp z) measurableSet_Iic]
    simpa [p, preimage, Iic] using h z
  have hpos (z : E) : (ξ.map (p z)).restrict (Ici 0) = (η.map (p z)).restrict (Ici 0) := by
    have H := congrArg (Measure.map (fun t : ℝ ↦ -t)) (h (-z))
    rw [Measure.map_map measurable_neg (hp (-z)), Measure.map_map measurable_neg (hp (-z))] at H
    rw [Measure.restrict_map (hp z) measurableSet_Ici, Measure.restrict_map (hp z) measurableSet_Ici]
    simpa [p, Function.comp_def, preimage, Ici] using H
  have hproj (z : E) : ξ.map (p z) = η.map (p z) := by
    have H := Measure.restrict_union_congr.mpr ⟨hneg z, hpos z⟩
    simpa using H
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_map_eq_charFun_map_inner_one measurable_subtype_coe.aemeasurable,
    charFun_map_eq_charFun_map_inner_one (μ := η) measurable_subtype_coe.aemeasurable]
  exact congrArg (fun μ : Measure ℝ ↦ charFun μ 1) (hproj z)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/HemisphereMoments.lean
section

/-! # Recovery of a sphere measure from even moments on hemispheres

On the negative hemisphere for a given projection, the squared projection determines
the projection by the negative square root. Its law is compactly supported, so
its moments determine its law. The scalar projections then determine the measure.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Set
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negativeProjection_eq_of_even_moments
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η] (z : E)
    (hmom : ∀ j : ℕ,
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    (ξ.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) =
    (η.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) := by
  let p (x : Metric.sphere (0 : E) 1) := ⟪(x : E), z⟫
  let H := {x | p x ≤ 0}
  let q := fun x ↦ p x ^ 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hH : MeasurableSet H := measurableSet_le hp measurable_const
  have hq : Measurable q := hp.pow_const 2
  have hbound (μ : Measure (Metric.sphere (0 : E) 1)) :
      ∀ᵐ s ∂μ.map q, s ∈ Icc 0 (‖z‖ ^ 2) := by
    apply (ae_map_iff hq.aemeasurable measurableSet_Icc).2
    refine ae_of_all _ fun x ↦ ⟨sq_nonneg _, ?_⟩
    have hpx : |p x| ≤ ‖z‖ := by simpa [p] using abs_real_inner_le_norm (x : E) z
    simpa only [q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have heq : (ξ.restrict H).map q = (η.restrict H).map q := by
    apply measure_eq_of_moments_of_mem_Icc (hbound _) (hbound _)
    intro j
    rw [integral_map hq.aemeasurable (by fun_prop), integral_map hq.aemeasurable (by fun_prop)]
    simpa only [q, p, H, ← pow_mul] using hmom j
  have hrecover (μ : Measure (Metric.sphere (0 : E) 1)) :
      ((μ.restrict H).map q).map (fun t : ℝ ↦ - Real.sqrt t) = (μ.restrict H).map p := by
    rw [Measure.map_map (by fun_prop) hq]
    refine Measure.map_congr ((ae_restrict_mem hH).mono fun x hx ↦ ?_)
    change -Real.sqrt (p x ^ 2) = p x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  exact (hrecover ξ).symm.trans ((congrArg (Measure.map (fun t : ℝ ↦ -Real.sqrt t)) heq).trans
    (hrecover η))

/-- Even projection moments on all closed hemispheres determine a finite measure
on the sphere. -/
theorem sphereMeasure_eq_of_hemisphere_even_moments [FiniteDimensional ℝ E]
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (hmom : ∀ (z v : E) (j : ℕ),
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    ξ = η := by
  apply sphereMeasure_eq_of_negative_projection
  intro z
  exact negativeProjection_eq_of_even_moments ξ η z (hmom z z)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TriangleMeasure.lean
section

/-! # Hemisphere projections determined by triangle supports -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere {ρ : Measure Sph} [IsFiniteMeasure ρ]
    {f : Sph → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]

private theorem abs_projection_hemisphere_eq {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂ν := by
  have hinge (b : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂ν := by
    refine tendsto_nhds_unique (hemisphere_hinge_limit μ v b)
      ((hemisphere_hinge_limit ν v b).congr fun a => ?_)
    rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
    have h0 := h (a • v) 0
    simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
    simpa only [real_inner_smul_right, h0] using congrArg
      (· - ∫ x : Sph, max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) b).symm
  have ha (x : Sph) : |⟪(x:E), w⟫| = max 0 ⟪(x:E), w⟫ + max 0 ⟪(x:E), -w⟫ := by
    rw [inner_neg_right]
    rcases le_total 0 ⟪(x:E), w⟫ with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr, abs_of_nonpos, abs_of_nonneg]
  simp_rw [ha]
  rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)), hinge, hinge]

/-- Finite triangle integrals determine every even moment of the projections of
each closed hemisphere restriction. -/
theorem hemisphere_moments_eq_of_triangle_integrals {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (z v : E) (j : ℕ) :
    (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂μ) =
    ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂ν := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  let α := μ.restrict H
  let β := ν.restrict H
  let ρ := α + β
  let : IsFiniteMeasure α := inferInstanceAs (IsFiniteMeasure (μ.restrict H))
  let : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (ν.restrict H))
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (α + β))
  let : α.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite α ρ
  let : β.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite β ρ
  let w (x : Sph) := (α.rnDeriv ρ x).toReal - (β.rnDeriv ρ x).toReal
  have hα : α ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hβ : β ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw : Integrable w ρ := by
    have ha := (integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_const (1:ℝ))
    have hb := (integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_const (1:ℝ))
    simpa [w, Pi.sub_def] using ha.sub hb
  have hd {f : Sph → ℝ} (hf : Continuous f) :
      (∫ x, w x * f x ∂ρ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    simp only [w, sub_mul]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_sphere hf))
      ((integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_sphere hf)),
      integral_toReal_rnDeriv_mul hα, integral_toReal_rnDeriv_mul hβ]
  have he := even_moments_zero_of_abs_projections (u := fun x : Sph => (x:E)) hw
    continuous_subtype_val (fun x => by simp) (fun g => ?_) z j
  · rw [hd (by fun_prop)] at he
    exact sub_eq_zero.mp he
  · rw [hd (by fun_prop)]
    exact sub_eq_zero.mpr (abs_projection_hemisphere_eq h v g)

theorem eq_of_triangle_integrals (μ ν : Measure Sph)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν :=
  sphereMeasure_eq_of_hemisphere_even_moments μ ν (hemisphere_moments_eq_of_triangle_integrals h)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/RieszSplit.lean
section

/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TriangleSpan.lean
section

/-! # Uniform density from separation of finite Borel measures -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set MeasureTheory
open scoped CompactlySupported

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ P f.toContinuousMap
      map_add' := fun f g ↦ P.map_add _ _
      map_smul' := fun c f ↦ P.map_smul _ _
      monotone' := fun _ _ h ↦ P.monotone h }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc

/-- A family which determines finite Borel measures on a compact Hausdorff
space spans a uniformly dense subspace of the real continuous functions. -/
theorem dense_span_of_separates_measures (S : Set C(X, ℝ))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν) :
    Dense (Submodule.span ℝ S : Set C(X, ℝ)) := by
  intro f
  by_contra hf
  let M := (Submodule.span ℝ S).topologicalClosure
  have hf' : f ∉ M := hf
  obtain ⟨L, c, hM, hfc⟩ := geometric_hahn_banach_closed_point M.convex
    (Submodule.isClosed_topologicalClosure _) hf'
  have hzero (g : C(X, ℝ)) (hg : g ∈ M) : L g = 0 := by
    by_contra h
    have hc := hM ((c / L g) • g) (M.smul_mem _ hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hc
    exact hc.false
  obtain ⟨P, N, hL⟩ := exists_positiveLinearMap_sub L
  obtain ⟨μ, hμ, hP⟩ := exists_measure_of_positiveLinearMap P
  obtain ⟨ν, hν, hN⟩ := exists_measure_of_positiveLinearMap N
  have heq := hsep μ ν fun g hg ↦ by
    rw [hP, hN]
    exact sub_eq_zero.mp ((hL g).symm.trans
      (hzero g ((Submodule.span ℝ S).le_topologicalClosure (Submodule.subset_span hg))))
  have hLf : L f = 0 := by rw [hL, ← hP, ← hN, heq, sub_self]
  have h0 := hM 0 M.zero_mem
  simp only [map_zero] at h0
  exact (h0.trans hfc).ne' hLf

section

open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Triangle support functions, including degenerate triangles, span a uniformly
dense subspace of the continuous functions on the unit sphere. -/
theorem dense_span_triangleSupports :
    Dense (Submodule.span ℝ (triangleSupports E) : Set C(Metric.sphere (0 : E) 1, ℝ)) := by
  apply dense_span_of_separates_measures
  intro μ ν _ _ h
  apply eq_of_triangle_integrals μ ν
  intro v w
  have htri := h _ ⟨0, v, w, rfl⟩
  simpa only [sphereSupport, ContinuousMap.coe_mk, support,
    Finset.sup'_insert (Finset.insert_nonempty _ _), Finset.sup'_insert (Finset.singleton_nonempty _),
    Finset.sup'_singleton, inner_zero_right, max_assoc] using htri

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BlockDiagRank.lean
section

/-! # Ranks of matrices with two independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The rank of a rectangular block diagonal matrix is the sum of its block ranks. -/
theorem rank_fromBlocks_diagonal {F I J I' J' : Type*} [Field F] [Fintype J] [Fintype J']
    (A : Matrix I J F) (B : Matrix I' J' F) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I I' F F
  let d := LinearEquiv.sumArrowLequivProdArrow J J' F F
  have h : (Matrix.fromBlocks A 0 0 B).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ d.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, e, d] <;> rfl
  rw [Matrix.rank, h, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  rfl

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PermutationCoverBound.lean
section

/-! # Probability estimate for covering ordered pairs by permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The number of independent permutations used in Lemma `lem:stretch`
makes the union bound over all ordered pairs strictly less than one. -/
theorem missedPairs_lt_one (N : ℕ) (hN : 0 < N) :
    (N : ℝ)^2 * (1 - 1 / (N : ℝ))^(⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊) < 1 := by
  let M := ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊
  change (N : ℝ)^2 * (1 - 1 / (N : ℝ))^M < 1
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hn'
  have hlogb : Real.log 2 + Real.log N ≤ Real.logb 2 (2 * (N : ℝ)) := by
    rw [Real.logb, Real.log_mul (by norm_num) hn.ne']
    apply (le_div_iff₀ hlog2).2
    exact mul_le_of_le_one_right (by positivity) hlog2'
  have hexp : 2 * Real.log N < (M : ℝ) / N := by
    apply (lt_div_iff₀ hn).2
    calc
      2 * Real.log N * N < 3 * (N : ℝ) * (Real.log 2 + Real.log N) := by
        nlinarith [mul_pos hn hlog2, mul_nonneg hn.le hlog]
      _ ≤ 3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ)) := by gcongr
      _ ≤ (M : ℝ) := Nat.le_ceil _
  have hbase : 0 ≤ 1 - 1 / (N : ℝ) := sub_nonneg.mpr ((div_le_one hn).mpr hn')
  calc
    (N : ℝ)^2 * (1 - 1 / (N : ℝ))^M ≤
        (N : ℝ)^2 * (Real.exp (-(1 / (N : ℝ))))^M := by
      gcongr
      linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
    _ = Real.exp (Real.log ((N : ℝ)^2) - (M : ℝ) / N) := by
      rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
      congr 2
      ring
    _ < 1 := by
      rw [Real.exp_lt_one_iff, Real.log_pow]
      norm_num at *
      linarith

/-- For words of length `m` on `R` letters, the base-two logarithm of the
union-bound list size exceeds `m * logb 2 R` by at most a logarithmic term. -/
theorem permutationCover_logb_le {R m N M : ℕ}
    (hR : 0 < R) (hm : 0 < m) (hN : 0 < N) (hM : 0 < M)
    (hwords : N ≤ R^m) (hcover : M ≤ ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊) :
    Real.logb 2 M ≤ m * Real.logb 2 R + Real.logb 2 (4 * (1 + Real.logb 2 R)) +
      Real.logb 2 m := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hR1 : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogR := Real.logb_nonneg base hR1
  have hlogN := Real.logb_nonneg base hn1
  have hnle : (N : ℝ) ≤ (R : ℝ)^m := by exact_mod_cast hwords
  have hlogs := Real.logb_le_logb_of_le base (by positivity) hnle
  rw [Real.logb_pow] at hlogs
  have htwice : Real.logb 2 (2 * (N : ℝ)) = 1 + Real.logb 2 N := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (N : ℝ) * (1 + Real.logb 2 N))
  rw [htwice] at hcover
  have hM' : (M : ℝ) ≤ ⌈3 * (N : ℝ) * (1 + Real.logb 2 N)⌉₊ := by exact_mod_cast hcover
  have hfactor : 1 + Real.logb 2 N ≤ (1 + Real.logb 2 R) * m := by linarith
  have hMle : (M : ℝ) ≤ (R : ℝ)^m * (4 * (1 + Real.logb 2 R)) * m := by
    calc
      (M : ℝ) ≤ 3 * (N : ℝ) * (1 + Real.logb 2 N) + 1 := (hM'.trans hceil.le)
      _ ≤ 4 * (N : ℝ) * (1 + Real.logb 2 N) := by nlinarith [mul_nonneg (Nat.cast_nonneg N) hlogN]
      _ ≤ 4 * (R : ℝ)^m * ((1 + Real.logb 2 R) * m) :=
        mul_le_mul (by gcongr) hfactor (by positivity) (by positivity)
      _ = _ := by ring
  have h := Real.logb_le_logb_of_le base (by positivity) hMle
  rwa [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h

open Filter
open scoped Topology

/-- The logarithmic overhead in the permutation-cover bound vanishes after
normalization by word length for every fixed alphabet size. -/
theorem tendsto_permutationCover_error (R : ℕ) :
    Tendsto (fun m : ℕ ↦ (Real.logb 2 (4 * (1 + Real.logb 2 R)) + Real.logb 2 m) / m)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ ↦ Real.logb 2 m / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [add_div, add_zero] using
    (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 (4 * (1 + Real.logb 2 R)))).add hlog

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FactorialEstimate.lean
section

/-! # Size of a balanced word class

For words on `R` letters with each letter occurring `k` times, the multinomial
identity controls the loss from `R * k * log₂ R` by an explicit logarithmic
error. This gives the word-count estimate in the permutation stretch lemma.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real Filter
open scoped Topology

private theorem log_factorial_upper {n : ℕ} (hn : 0 < n) :
    log n.factorial ≤ n * log n - n + 1 + log n / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  change log (Stirling.stirlingSeq (j+1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by norm_num)] at h
  rw [log_div (by positivity) (exp_pos 1).ne', log_exp, log_mul (by norm_num) (by positivity)] at h
  linarith

/-- A balanced multinomial coefficient has at most a logarithmic loss in its
base-two logarithm compared with the number of all words. -/
theorem balanced_logb_lower {R k N : ℕ} (hR : 0 < R) (hk : 0 < k)
    (hN : N * k.factorial ^ R = (R * k).factorial) :
    (R : ℝ) * k * logb 2 R - R * (1 / log 2 + logb 2 k / 2) ≤ logb 2 N := by
  have hNpos : 0 < N := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hN
    exact Nat.factorial_ne_zero _ hN.symm
  have hreal : (N : ℝ) * (k.factorial : ℝ) ^ R = ((R*k).factorial : ℝ) := by
    exact_mod_cast hN
  have hlog := congrArg log hreal
  rw [log_mul (by positivity) (by positivity), log_pow] at hlog
  have lo := Stirling.le_log_factorial_stirling (Nat.mul_pos hR hk).ne'
  have hmk : 0 ≤ log ((R*k : ℕ) : ℝ) := log_nonneg (by exact_mod_cast Nat.mul_pos hR hk)
  have hpi : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.two_le_pi])
  have a : ((R*k : ℕ) : ℝ) * log ((R*k : ℕ) : ℝ) - ((R*k : ℕ) : ℝ) ≤
      log (N : ℝ) + (R : ℝ) * log (k.factorial : ℝ) := by linarith
  have b := mul_le_mul_of_nonneg_left (log_factorial_upper hk) (Nat.cast_nonneg (α := ℝ) R)
  push_cast at a
  rw [log_mul (by positivity) (by positivity)] at a
  have hass : (R : ℝ) * k * log R - R * (1 + log k / 2) ≤ log N := by linarith
  simpa only [logb, sub_div, mul_div_assoc, add_div, div_right_comm (log k) 2 (log 2)]
    using div_le_div_of_nonneg_right hass (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

/-- The exponential growth rate of the number of balanced words, normalized
by word length along multiples of the alphabet size. -/
theorem tendsto_balanced_logb_div_length {R : ℕ} (hR : 0 < R) (N : ℕ → ℕ)
    (hfactorial : ∀ k, 0 < k → N k * k.factorial ^ R = (R * k).factorial)
    (hcard : ∀ k, 0 < k → N k ≤ R ^ (R * k)) :
    Tendsto (fun k : ℕ ↦ logb 2 (N k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)) := by
  have hlog : Tendsto (fun k : ℕ ↦ logb 2 k / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have herr : Tendsto (fun k : ℕ ↦ (1 / log 2) / k + (logb 2 k / k) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 / log 2)).add (hlog.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ ↦
      logb 2 R - ((1 / log 2) / k + (logb 2 k / k) / 2)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub herr
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have h := balanced_logb_lower hR hk (hfactorial k hk)
    apply (le_div_iff₀ (by positivity)).mpr
    convert h using 1
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hN : 0 < N k := by
      have h := hfactorial k hk
      exact Nat.pos_of_mul_pos_right (h ▸ Nat.factorial_pos _)
    have hc : (N k : ℝ) ≤ (R : ℝ) ^ (R * k) := by exact_mod_cast hcard k hk
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hN) hc
    rw [logb_pow, Nat.cast_mul] at h
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WordPermutations.lean
section

/-! # Coordinate permutations of words of fixed content

The balanced words in the permutation stretch are the special case where every
letter has the same multiplicity. The coordinate permutation carrying one word
to another is assembled from bijections between their corresponding fibers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Words on the alphabet `α` with positions indexed by `ι` and prescribed
multiplicity for each letter. -/
def WordsOfContent (ι α : Type*) [Fintype ι] [DecidableEq α] (counts : α → ℕ) :=
  {w : ι → α // ∀ a, Fintype.card {i : ι // w i = a} = counts a}

namespace WordsOfContent

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {counts : α → ℕ}

noncomputable instance [Fintype α] : Fintype (WordsOfContent ι α counts) := by
  classical
  unfold WordsOfContent
  infer_instance

/-- Move each coordinate of a word from position `i` to position `π i`. -/
def permute (π : Equiv.Perm ι) (w : WordsOfContent ι α counts) : WordsOfContent ι α counts :=
  ⟨w.1 ∘ π.symm, fun a ↦ (Fintype.card_congr
    (Equiv.subtypeEquivOfSubtype (p := fun i ↦ w.1 i = a) π.symm)).trans (w.2 a)⟩

instance : MulAction (Equiv.Perm ι) (WordsOfContent ι α counts) where
  smul := permute
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

@[simp] theorem smul_apply (π : Equiv.Perm ι) (w : WordsOfContent ι α counts) (i : ι) :
    (π • w).1 i = w.1 (π.symm i) := rfl

/-- A bijection of each pair of letter fibers gives a permutation of all positions. -/
instance : MulAction.IsPretransitive (Equiv.Perm ι) (WordsOfContent ι α counts) where
  exists_smul_eq v w := by
    let e (a : α) : {i : ι // w.1 i = a} ≃ {i : ι // v.1 i = a} :=
      Fintype.equivOfCardEq ((w.2 a).trans (v.2 a).symm)
    exact ⟨(Equiv.ofFiberEquiv e).symm,
      Subtype.ext (funext fun i ↦ Equiv.ofFiberEquiv_map e i)⟩

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GroupedSlices.lean
section

/-!
# Changing the grouped site to a basis of slices

The rows of a grouped tensor are its coordinate slices. Replacing these rows
by a basis of their span gives mutual restrictions by linear maps on the
grouped factor. The coordinate indexing the ungrouped factors can itself be
a product, and the maps below leave every such coordinate fixed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

variable {K A B I : Type*} [Field K] [Fintype A] [Fintype I]

/-- The grouped-site coefficient maps in both directions between a tensor's
family of slices and a basis of their span. -/
theorem groupedSliceBasis_mutualRestriction (rows : A → B → K)
    (w : Module.Basis I K (Submodule.span K (Set.range rows))) :
    (∃ expand : A → I → K, ∀ a b,
      ∑ i, expand a i * (w i).val b = rows a b) ∧
    (∃ compress : I → A → K, ∀ i b,
      ∑ a, compress i a * rows a b = (w i).val b) := by
  classical
  let row (a : A) : Submodule.span K (Set.range rows) :=
    ⟨rows a, Submodule.subset_span (Set.mem_range_self a)⟩
  constructor
  · refine ⟨fun a => w.repr (row a), ?_⟩
    intro a b
    have h := congrArg (fun x : Submodule.span K (Set.range rows) => x.val b)
      (w.sum_repr (row a))
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, row] using h
  · have h (i : I) := (Submodule.mem_span_range_iff_exists_fun K).mp (w i).property
    choose compress hcompress using h
    refine ⟨compress, fun i b => ?_⟩
    simpa [Finset.sum_apply] using congrFun (hcompress i) b

end SpectralBooks
end LinearAlgebra
end OAI

end
