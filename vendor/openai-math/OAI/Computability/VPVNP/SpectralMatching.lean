-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.ExtensionAmplification
import OAI.Computability.VPVNP.WireGeodesic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import OAI.Computability.VPVNP.PermanentRegroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Monotone
import OAI.Computability.VPVNP.SpectralPolynomialBound
import Mathlib.Algebra.MvPolynomial.Eval

-- OAI/Computability/VPVNP/ConfigurationCompletion.lean
section

/-!
# Realizable configurations in completions and limits of rescaled arrays

In Corollary 2.5 and Lemma 4.1 of *VP and VNP differ over every field*,
realizability of finite configurations passes to the metric completion.
Corollary 5.2 uses the same closedness to turn failure to realize the
distances of a cube into uniform exclusion over a class of metric spaces.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RealizableUpToScale

open Filter Set
open scoped Topology

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- The coordinatewise closed set of realizable distance matrices on a
fixed finite label set. -/
theorem isClosed : IsClosed {d : ι → ι → ℝ | RealizableUpToScale k d} :=
  IsSeqClosed.isClosed fun x _ hx hlim ↦ RealizableUpToScale.limit x hx
    fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j

/-- Realizability of every finite configuration passes from a pseudometric
space to its metric completion. -/
theorem completion {X : Type*} [PseudoMetricSpace X]
    (hX : ∀ y : ι → X, RealizableUpToScale k (fun i j ↦ dist (y i) (y j)))
    (z : ι → UniformSpace.Completion X) :
    RealizableUpToScale k (fun i j ↦ dist (z i) (z j)) := by
  let D (w : ι → UniformSpace.Completion X) := fun i j ↦ dist (w i) (w j)
  have hc : Continuous D := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).dist (continuous_apply j)
  let embed (y : ι → X) : ι → UniformSpace.Completion X := fun i ↦ ↑(y i)
  have hdense : DenseRange embed :=
    DenseRange.piMap (fun _ : ι ↦ UniformSpace.Completion.denseRange_coe (α := X))
  refine hdense.induction_on (p := fun w ↦ RealizableUpToScale k (D w)) z
    (isClosed.preimage hc) ?_
  intro y
  simpa only [D, embed, UniformSpace.Completion.dist_eq] using hX y

/-- A class of spaces whose finite configurations are realizable uniformly
excludes any distance matrix which fails realizability, allowing arbitrary
positive rescalings of the marked configurations. -/
theorem notMem_closure_markedDistances {κ : Type*} (X : κ → Type*)
    [∀ j, PseudoMetricSpace (X j)]
    (hX : ∀ (j : κ) (y : ι → X j), RealizableUpToScale k (fun a b ↦ dist (y a) (y b)))
    {d : ι → ι → ℝ} (hd : ¬ RealizableUpToScale k d) :
    d ∉ closure (VPVNP.Grassmann.markedDistances X ι) := by
  intro hm
  apply hd
  refine closure_minimal (t := {D : ι → ι → ℝ | RealizableUpToScale k D}) ?_ isClosed hm
  rintro _ ⟨j, scale, hscale, y, rfl⟩
  exact (hX j y).smul hscale

end WireTensor.RealizableUpToScale

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralTangent.lean
section

/-!
# Rescaling at a basepoint of a wire metric space

Lemma 4.1 passes to a simultaneous limit of rescaled configurations. An
ultrafilter tending to infinity takes that limit for all bounded marked
sequences at once. Its pseudometric retains every finite configuration when
the cone of spectral configurations is closed. Fractional points can be
chosen term by term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The rescaling factors at the successive terms of a marked sequence. -/
def tangentScale (n : ℕ) : ℝ := n + 1

theorem tangentScale_pos (n : ℕ) : 0 < tangentScale n := by unfold tangentScale; positivity

/-- The filter used for simultaneous convergence of all marked distances. -/
noncomputable def tangentFilter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem tangentFilter_le_atTop : (tangentFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

/-- Sequences at uniformly bounded rescaled distance from the basepoint. -/
structure Tangent (o : X) where
  /-- Sequence of marked points whose rescaled distances to the basepoint have a common upper
  bound. -/
  point : ℕ → X
  bounded : ∃ C : ℝ, ∀ n, tangentScale n * dist o (point n) ≤ C

variable {o : X}

private theorem bounded_pair (a b : Tangent o) :
    ∃ C : ℝ, ∀ n, tangentScale n * dist (a.point n) (b.point n) ≤ C := by
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨B, hB⟩ := b.bounded
  refine ⟨A+B, fun n ↦ ?_⟩
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (a.point n) o (b.point n))
    (tangentScale_pos n).le
  rw [dist_comm (a.point n) o, mul_add] at ht
  exact ht.trans (add_le_add (hA n) (hB n))

private noncomputable def tangentDist (a b : Tangent o) : ℝ :=
  limUnder tangentFilter (fun n ↦ tangentScale n * dist (a.point n) (b.point n))

private theorem tangentDist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter
      (𝓝 (tangentDist a b)) := by
  obtain ⟨C, hC⟩ := bounded_pair a b
  let d (n : ℕ) := tangentScale n * dist (a.point n) (b.point n)
  have hI : Icc (0 : ℝ) C ∈ tangentFilter.map d := by
    change ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ), d n ∈ Icc 0 C
    exact Eventually.of_forall fun n ↦ ⟨mul_nonneg (tangentScale_pos n).le dist_nonneg, hC n⟩
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (tangentFilter.map d) hI
  exact tendsto_nhds_limUnder ⟨v, hv⟩

noncomputable instance (o : X) : PseudoMetricSpace (Tangent o) where
  dist := tangentDist
  dist_self a := (tendsto_nhds_unique (tangentDist_tendsto a a) (by simp))
  dist_comm a b := by simp only [tangentDist, dist_comm (a.point _) (b.point _)]
  dist_triangle a b c := le_of_tendsto_of_tendsto (tangentDist_tendsto a c)
    ((tangentDist_tendsto a b).add (tangentDist_tendsto b c)) <| Eventually.of_forall fun n ↦ by
      simpa only [Pi.add_apply, ← mul_add] using
        mul_le_mul_of_nonneg_left (dist_triangle (a.point n) (b.point n) (c.point n))
          (tangentScale_pos n).le

/-- Rescaled distances converge to the distance in the tangent pseudometric. -/
theorem tangent_dist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter (𝓝 (dist a b)) :=
  tangentDist_tendsto a b

theorem tangent_dist_eq_of_tendsto {a b : Tangent o} {v : ℝ}
    (h : Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) atTop (𝓝 v)) :
    dist a b = v :=
  tendsto_nhds_unique (tangent_dist_tendsto a b) (h.mono_left tangentFilter_le_atTop)

/-- A geodesic fraction can be taken independently at each term. -/
theorem tangent_hasFractions (hf : HasFractions X) (o : X) : HasFractions (Tangent o) := by
  intro a b t ht ht'
  choose p hp using fun n ↦ hf (a.point n) (b.point n) t ht ht'
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨C, hC⟩ := bounded_pair a b
  have hbounded (n : ℕ) : tangentScale n * dist o (p n) ≤ A + t*C := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle o (a.point n) (p n)) (tangentScale_pos n).le
    rw [mul_add, (hp n).1, mul_left_comm] at htri
    exact htri.trans (add_le_add (hA n) (mul_le_mul_of_nonneg_left (hC n) ht))
  let q : Tangent o := ⟨p, A+t*C, hbounded⟩
  refine ⟨q, ?_, ?_⟩
  · apply tendsto_nhds_unique (tangent_dist_tendsto a q)
    exact ((tangent_dist_tendsto a b).const_mul t).congr fun n ↦ by simp [q, (hp n).1, mul_left_comm]
  · apply tendsto_nhds_unique (tangent_dist_tendsto q b)
    exact ((tangent_dist_tendsto a b).const_mul (1-t)).congr fun n ↦ by simp [q, (hp n).2, mul_left_comm]

/-- Finite configurations pass to the tangent space by closedness of each
realizable cone. The common positive scale absorbs the rescaling factor. -/
theorem tangent_realizableConfigurations {k : Type*} [Field k]
    (h : RealizableConfigurations k X) (o : X) : RealizableConfigurations k (Tangent o) := by
  intro n p
  apply (WireTensor.RealizableUpToScale.isClosed (k := k) (ι := Fin n)).mem_of_tendsto (f := fun i a b ↦
    tangentScale i * dist ((p a).point i) ((p b).point i)) (b := (tangentFilter : Filter ℕ))
  · exact tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ tangent_dist_tendsto _ _
  · exact Eventually.of_forall fun i ↦ (h n (fun a ↦ (p a).point i)).smul (tangentScale_pos i)

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralTangentRay.lean
section

/-!
# Rays in the rescaled tangent space

The rescaling of three geodesic segments in Lemma 4.1 produces rays. For
each pair with common origin their equal-parameter distance is exactly
linear, with slope the infimum of the original positive-parameter ratios.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [MetricSpace X]

/-- A constant-speed geodesic on the unit interval, represented by a total
function on the real line for the coordinate sector constructions. -/
structure RadialSegment (o x : X) where
  /-- Parametrized path that runs at constant speed from the basepoint at zero to its endpoint
  at one. -/
  path : ℝ → X
  start : path 0 = o
  finish : path 1 = x
  speed : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    dist (path r) (path s) = dist o x * |r-s|

theorem exists_radialSegment (hf : HasFractions X) (hT : FractionTransport X) (o x : X) :
    Nonempty (RadialSegment o x) := by
  obtain ⟨g, hg0, hg1, hg⟩ := SpectralGeometry.exists_constantSpeedSegment
    (fun a b t ↦ by
      obtain ⟨z, hz⟩ := hf a b t t.property.1 t.property.2
      exact ⟨z, hz, fun w hw ↦ atFraction_unique hT t.property.1 t.property.2 hw hz⟩) o x
  let p (t : ℝ) := if h : t ∈ Icc (0 : ℝ) 1 then g ⟨t,h⟩ else o
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩
  · simpa [p] using hg0
  · simpa [p] using hg1
  · intro r hr s hs
    simpa only [p, dite_eq_left hr, dite_eq_left hs, mul_comm] using hg ⟨r,hr⟩ ⟨s,hs⟩

variable {o x y : X}

private theorem RadialSegment.origin_dist (a : RadialSegment o x) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    dist o (a.path r) = r * dist o x := by
  simpa only [zero_sub, abs_neg, abs_of_nonneg hr.1, a.start, mul_comm] using a.speed 0 (by simp) r hr

private theorem RadialSegment.fraction (a : RadialSegment o x) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 < t) (ht' : t ≤ 1) : AtFraction o (a.path t) (s/t) (a.path s) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs, hst.trans ht'⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.le, ht'⟩
  constructor
  · rw [a.origin_dist _ hs', a.origin_dist _ htI]
    field_simp
  · rw [a.speed s hs' t htI, a.origin_dist _ htI, abs_of_nonpos (sub_nonpos.mpr hst)]
    field_simp
    ring

theorem radial_ratio_mono (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y) :
    MonotoneOn (fun t ↦ dist (a.path t) (b.path t) / t) (Ioc 0 1) := by
  intro s hs t ht hst
  have h := hT (div_nonneg hs.1.le ht.1.le) ((div_le_one ht.1).mpr hst)
    (a.fraction hs.1.le hst ht.1 ht.2) (b.fraction hs.1.le hst ht.1 ht.2)
  rw [dist_self, mul_zero, zero_add] at h
  apply (div_le_iff₀ hs.1).mpr
  convert h using 1
  ring

/-- The speed of separation in the tangent cone. -/
noncomputable def radialSlope (a : RadialSegment o x) (b : RadialSegment o y) : ℝ :=
  sInf ((fun t ↦ dist (a.path t) (b.path t)/t) '' Ioc 0 1)

theorem radialSlope_le_ratio (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    radialSlope a b ≤ dist (a.path t) (b.path t)/t := by
  apply csInf_le _ (mem_image_of_mem _ ht)
  exact ⟨0, fun _ ⟨s, hs, h⟩ ↦ h ▸ div_nonneg dist_nonneg hs.1.le⟩

theorem radialSlope_le_dist (a : RadialSegment o x) (b : RadialSegment o y) :
    radialSlope a b ≤ dist x y := by
  simpa only [a.finish, b.finish, div_one] using
    radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩

private noncomputable def rayValue (a : RadialSegment o x) (r : ℝ) (n : ℕ) : X :=
  if r / tangentScale n ∈ Icc 0 1 then a.path (r / tangentScale n) else o

/-- Rescaling a segment produces a ray defined at every nonnegative time. -/
noncomputable def tangentRay (a : RadialSegment o x) (r : ℝ) : Tangent o := by
  refine ⟨rayValue a r, max 0 r * dist o x, fun n ↦ ?_⟩
  unfold rayValue
  split_ifs with ht
  · rw [a.origin_dist _ ht, ← mul_assoc, mul_div_cancel₀ r (tangentScale_pos n).ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · simp only [dist_self, mul_zero]
    exact mul_nonneg (le_max_left _ _) dist_nonneg

private theorem parameter_eventually (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / tangentScale n ∈ Icc 0 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn
  exact ⟨div_nonneg hr (tangentScale_pos n).le, (div_le_one (tangentScale_pos n)).mpr
    (by unfold tangentScale; linarith)⟩

/-- The ray inherits the speed of its original segment. -/
theorem tangentRay_speed (a : RadialSegment o x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (tangentRay a r) (tangentRay a s) = dist o x * |r-s| := by
  apply tangent_dist_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [parameter_eventually r hr, parameter_eventually s hs] with n hnr hns
  change _ = tangentScale n * dist (rayValue a r n) (rayValue a s n)
  rw [rayValue, rayValue, ite_eq_left hnr, ite_eq_left hns, a.speed _ hnr _ hns,
    ← sub_div, abs_div, abs_of_pos (tangentScale_pos n)]
  field_simp [(tangentScale_pos n).ne']

/-- The distance between two rays at time `r` is exactly `r` times their
common infinitesimal separation. -/
theorem tangentRay_cross (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y)
    {r : ℝ} (hr : 0 ≤ r) : dist (tangentRay a r) (tangentRay b r) = radialSlope a b * r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · apply tangent_dist_eq_of_tendsto
    simp [tangentRay, rayValue, a.start, b.start]
  let d := dist (tangentRay a r) (tangentRay b r)
  have hd := tangent_dist_tendsto (tangentRay a r) (tangentRay b r)
  let q := fun t ↦ dist (a.path t) (b.path t)/t
  have heq : ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ),
      tangentScale n * dist ((tangentRay a r).point n) ((tangentRay b r).point n) =
      r * q (r / tangentScale n) := by
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n ht
    simp only [tangentRay, rayValue, ite_eq_left ht, q]
    field_simp [hr.ne']
  have hlim : Tendsto (fun n ↦ r * q (r / tangentScale n)) tangentFilter (𝓝 d) := hd.congr' heq
  apply le_antisymm
  · rw [← div_le_iff₀ hr]
    apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    apply (div_le_iff₀ hr).mpr
    apply le_of_tendsto hlim
    have htend : ∀ᶠ n : ℕ in atTop, r / tangentScale n ≤ t := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r / t)] with n hn
      apply (div_le_iff₀ (tangentScale_pos n)).mpr
      have := (div_le_iff₀ ht.1).mp hn
      unfold tangentScale
      nlinarith only [this, ht.1.le]
    filter_upwards [tangentFilter_le_atTop htend, tangentFilter_le_atTop (parameter_eventually r hr.le)]
      with n hn hi
    exact (mul_le_mul_of_nonneg_left (radial_ratio_mono hT a b ⟨div_pos hr (tangentScale_pos n), hi.2⟩ ht hn)
      hr.le).trans_eq (mul_comm _ _)
  · rw [mul_comm]
    apply ge_of_tendsto hlim
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n hn
    exact mul_le_mul_of_nonneg_left (radialSlope_le_ratio a b ⟨div_pos hr (tangentScale_pos n), hn.2⟩) hr.le

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralOppositeRays.lean
section

/-! # Opposite rays in the spectral tangent space

At a midpoint the rays toward the two original endpoints separate at twice
the speed of either ray. Applying the triangle inequality to points arbitrarily
far along those rays gives the quadratic comparison of Lemma 4.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable {X : Type*} [MetricSpace X] {x y o : X}

/-- Equal-parameter points on the two halves of a segment have exactly the
sum of their distances from the midpoint. -/
theorem opposite_segment_distance (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (a.path t) (b.path t) = 2 * t * dist o x := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hxy : dist x y = 2 * dist o x := by linarith only [hx]
  have hy : dist o y = dist o x := by linarith only [ho.2, hx]
  have hxa := a.speed 1 (by simp) t ht
  have hby := b.speed t ht 1 (by simp)
  have hao := a.speed t ht 0 (by simp)
  have hob := b.speed 0 (by simp) t ht
  rw [a.finish, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hxa
  rw [b.finish, hy, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hby
  rw [a.start, sub_zero, abs_of_nonneg ht.1] at hao
  rw [b.start, hy, zero_sub, abs_neg, abs_of_nonneg ht.1] at hob
  have hu := dist_triangle (a.path t) o (b.path t)
  have hl := (dist_triangle x (a.path t) y).trans
    (add_le_add (le_rfl (a := dist x (a.path t))) (dist_triangle (a.path t) (b.path t) y))
  rw [hxa, hby, hxy] at hl
  rw [hao, hob] at hu
  linarith only [hl, hu]

/-- Opposite directions at a midpoint attain the full separation speed. -/
theorem radialSlope_opposite (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) : radialSlope a b = 2 * dist o x := by
  have hratio (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      dist (a.path t) (b.path t) / t = 2 * dist o x := by
    rw [opposite_segment_distance ho a b ⟨ht.1.le, ht.2⟩]
    field_simp [ht.1.ne']
  apply le_antisymm
  · exact (radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩).trans_eq
      (hratio 1 ⟨zero_lt_one, le_rfl⟩)
  · apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    exact (hratio t ht).ge

/-- Opposite rays in the tangent space have linear separation at every
nonnegative parameter, including parameters beyond the original endpoints. -/
theorem tangentRay_opposite (hT : FractionTransport X) (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay b t) = 2 * t * dist o x := by
  rw [tangentRay_cross hT a b ht, radialSlope_opposite ho a b]
  ring

/-- If the two distances to the opposite rays obey the Euclidean quadratic
formula, the triangle inequality at arbitrarily large parameters bounds the
sum of the two squared distances at unit parameter. -/
theorem opposite_ray_quadratic_bound {A B α β : ℝ} (hA : 0 ≤ A) (a b : ℝ → ℝ)
    (htri : ∀ t, 0 ≤ t → 2 * t * A ≤ a t + b t)
    (ha : ∀ t, 0 ≤ t → a t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (α ^ 2 - A ^ 2 - B ^ 2))
    (hb : ∀ t, 0 ≤ t → b t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (β ^ 2 - A ^ 2 - B ^ 2)) :
    2 * (A ^ 2 + B ^ 2) ≤ α ^ 2 + β ^ 2 := by
  by_contra! h
  let gap := 2 * (A ^ 2 + B ^ 2) - (α ^ 2 + β ^ 2)
  have hgap : 0 < gap := sub_pos.mpr h
  let t := (2 * B ^ 2 + 1) / gap
  have ht : 0 ≤ t := div_nonneg (by positivity) hgap.le
  have hmul : t * gap = 2 * B ^ 2 + 1 := div_mul_cancel₀ _ hgap.ne'
  have hsq := (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) ht) hA)
    ((mul_nonneg (mul_nonneg (by norm_num) ht) hA).trans (htri t ht))).mpr (htri t ht)
  dsimp only [gap] at hmul
  nlinarith only [hsq, sq_nonneg (a t - b t), ha t ht, hb t ht, hmul]

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TangentRatio.lean
section

/-! # The radial slope and its equality case

The proof of Lemma 4.1 of *VP and VNP differ over every field* compares
the endpoint distance with the right limit of the equal-parameter ratios.
Equality forces the original segments to have the same equal-parameter
distances as their tangent rays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {o x y : X}

theorem radialSlope_nonneg (a : RadialSegment o x) (b : RadialSegment o y) : 0 ≤ radialSlope a b := by
  refine le_csInf ((nonempty_Ioc.mpr (zero_lt_one : (0 : ℝ) < 1)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg dist_nonneg ht.1.le

/-- The radial ratios converge from the right at zero to their infimum. -/
theorem radialRatio_tendsto (hT : FractionTransport X)
    (a : RadialSegment o x) (b : RadialSegment o y) :
    Tendsto (fun t ↦ dist (a.path t) (b.path t) / t) (𝓝[>] (0 : ℝ)) (𝓝 (radialSlope a b)) := by
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hl.trans_le (radialSlope_le_ratio a b ⟨ht.1, ht.2.le⟩)
  · obtain ⟨_, ⟨t, ht, rfl⟩, htu⟩ := exists_lt_of_csInf_lt
      ((nonempty_Ioc.mpr (zero_lt_one : (0 : ℝ) < 1)).image _) hu
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact (radial_ratio_mono hT a b ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le).trans_lt htu

/-- The distance between endpoints attains the radial slope exactly when the
equal-parameter distance between the two original segments grows linearly. -/
theorem radialSlope_eq_endpoint (hT : FractionTransport X)
    (a : RadialSegment o x) (b : RadialSegment o y) :
    radialSlope a b = dist x y ↔
      ∀ t ∈ Icc (0 : ℝ) 1, dist (a.path t) (b.path t) = radialSlope a b * t := by
  constructor
  · intro heq t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp [a.start, b.start]
    · apply (div_eq_iff hpos.ne').mp
      apply le_antisymm _ (radialSlope_le_ratio a b ⟨hpos, ht.2⟩)
      have h := radial_ratio_mono hT a b ⟨hpos, ht.2⟩ (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) ht.2
      simpa [heq, a.finish, b.finish] using h
  · intro heq
    simpa [a.finish, b.finish] using (heq 1 ⟨zero_le_one, le_rfl⟩).symm

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralLocalization.lean
section

/-!
# Clearing spectral comparison in the tensor semiring

The denominators in Appendix A.1 are images of nonzero tensors, even if their
images in the group completion are zero divisors. Equality after localization
first supplies a multiplicative factor and then a common additive term. Both
are elements of the original semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The multiplicative system in the ring of formal differences. For a tensor
semiring without zero divisors it is exactly the image of the nonzero tensors. -/
def denominators (S : Type*) [CommSemiring S] : Submonoid (G S) :=
  (nonZeroDivisors S).map toG.toMonoidHom

/-- Ring of formal differences localized at the images of the non-zero-divisors of the
semiring. -/
abbrev A (S : Type*) [CommSemiring S] := Localization (denominators S)

variable {S : Type*} [CommSemiring S]

/-- The canonical map to the ring in which every nonzero tensor is invertible. -/
def toA : S →+* A S := (algebraMap (G S) (A S)).comp toG

instance [Countable S] : Countable (A S) :=
  (IsLocalization.mk'_surjective (denominators S) (S := A S)).countable

variable [NoZeroDivisors S]

theorem toA_isUnit {s : S} (hs : s ≠ 0) : IsUnit (toA s) :=
  IsLocalization.map_units (M := denominators S) (A S)
    ⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩

instance [CharZero S] : Algebra ℚ (A S) :=
  ratAlgebraOfUnits _ fun n hn => by
    simpa only [map_natCast] using toA_isUnit (S := S) (Nat.cast_ne_zero.mpr hn)

/-- The inverse of the image of a nonzero tensor, chosen as the fraction with
numerator one. -/
def fractionInverse (s : S) (hs : s ≠ 0) : A S :=
  IsLocalization.mk' (A S) (1 : G S)
    (⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩ :
      denominators S)

theorem fraction_inverse_spec (s : S) (hs : s ≠ 0) :
    fractionInverse s hs * toA s = 1 := by
  unfold fractionInverse toA
  rw [RingHom.comp_apply]
  simpa only [map_one] using IsLocalization.mk'_spec (A S) (1 : G S)
    (⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩ :
      denominators S)

omit [NoZeroDivisors S] in
theorem one_add_ne_zero_of_rank (rank : S →+* ℕ) (s : S) : 1 + s ≠ 0 := by
  intro he
  have h := congrArg rank he
  simp only [map_add, map_one, map_zero] at h
  omega

variable [Nontrivial S]

/-- A localized element has one denominator and a difference of two original
semiring elements as numerator. -/
theorem exists_fraction (x : A S) :
    ∃ a b s : S, s ≠ 0 ∧ x * toA s = toA a - toA b := by
  obtain ⟨⟨g, ⟨m, hm⟩⟩, h⟩ := IsLocalization.surj (denominators S) x
  obtain ⟨s, hs, rfl⟩ : ∃ s : S, s ∈ nonZeroDivisors S ∧ toG s = m := hm
  obtain ⟨a,b,rfl⟩ := exists_sub g
  exact ⟨a,b,s, mem_nonZeroDivisors_iff_ne_zero.mp hs, by simpa only [toA, RingHom.comp_apply,
    map_sub] using h⟩

/-- Clearing an equality of images in the localized completion produces both
a common nonzero factor and a common summand in the original semiring. -/
theorem toA_eq_iff (a b : S) : toA a = toA b ↔
    ∃ c : S, c ≠ 0 ∧ ∃ w : S, c*a + w = c*b + w := by
  change algebraMap (G S) (A S) (toG a) = algebraMap (G S) (A S) (toG b) ↔ _
  rw [IsLocalization.eq_iff_exists (denominators S)]
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    obtain ⟨c,hc,rfl⟩ : ∃ c : S, c ∈ nonZeroDivisors S ∧ toG c = m := hm
    refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp hc, (toG_eq_iff _ _).mp ?_⟩
    simpa only [map_mul] using h
  · rintro ⟨c,hc,w,hw⟩
    refine ⟨⟨toG c, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hc)⟩, ?_⟩
    simpa only [map_mul] using (toG_eq_iff _ _).mpr ⟨w,hw⟩

variable [Preorder S]

/-- Membership of a difference in the order cone clears to a single
restriction with a multiplicative catalyst and a common additive term. -/
theorem clear_comparison (H : OrderBounds S) {x y : S}
    (h : FractionPositive toA (toA y - toA x)) :
    ∃ c : S, c ≠ 0 ∧ ∃ w : S, c*x+w ≤ c*y+w := by
  obtain ⟨a,b,s,hab,hs,h⟩ := h
  have he : toA (s*y + b) = toA (s*x + a) := by
    simp only [map_mul, map_add]
    linear_combination h
  obtain ⟨c,hc,w,hw⟩ := (toA_eq_iff _ _).mp he
  refine ⟨c*s, mul_ne_zero hc hs, c*b+w, ?_⟩
  calc
    _ = c*(s*x+b)+w := by ring
    _ ≤ c*(s*x+a)+w := H.add_mono (H.mul_mono c (H.add_mono (le_refl _) hab)) (le_refl _)
    _ = c*(s*y+b)+w := hw.symm
    _ = _ := by ring

variable [CharZero S]

theorem orderCone_bound (H : OrderBounds S) (x : A S) :
    ∃ n : ℕ, n • (1 : A S) + x ∈ orderCone toA H :=
  fractionPositive_bound toA H x (exists_fraction x)

theorem one_mem_orderCone (H : OrderBounds S) : (1 : A S) ∈ orderCone toA H :=
  fractionPositive_one toA H

/-- A monotone flattening rank excludes minus the unit from the order cone. -/
theorem neg_one_notMem_orderCone (H : OrderBounds S) (rank : S →+* ℕ)
    (hmono : Monotone rank) : (-1 : A S) ∉ orderCone toA H := by
  intro h
  have hp : FractionPositive toA (toA (0:S) - toA (1:S)) := by
    simpa only [map_zero, map_one, zero_sub, mem_orderCone] using h
  obtain ⟨c,hc,w,hw⟩ := clear_comparison H hp
  have hr := hmono hw
  have hrc := hmono (H.one_le hc)
  simp only [mul_zero, zero_add, mul_one, map_add, map_one] at hr hrc
  omega

/-- All tensor fractions, including the two multipliers in the extreme-state
argument, preserve the order cone. -/
theorem orderCone_mul_of_fraction (H : OrderBounds S) {x y : A S}
    (hx : x ∈ orderCone toA H) (t u : S) (hu : u ≠ 0) (hy : y * toA u = toA t) :
    y*x ∈ orderCone toA H :=
  fractionPositive_mul H hx t u hu hy

theorem orderCone_mul_tensor (H : OrderBounds S) (s : S) {x : A S}
    (hx : x ∈ orderCone toA H) : toA s * x ∈ orderCone toA H :=
  orderCone_mul_of_fraction H hx s 1 one_ne_zero (by simp)

theorem orderCone_mul_inv (H : OrderBounds S) (s : S) (hs : s ≠ 0) {x : A S}
    (hx : x ∈ orderCone toA H) : fractionInverse s hs * x ∈ orderCone toA H :=
  orderCone_mul_of_fraction H hx 1 s hs (by simpa using fraction_inverse_spec s hs)

end

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralStateHom.lean
section

/-!
# Multiplicativity of extreme states on tensor fractions

In Appendix A.1 the reciprocal of `1 + s` splits the normalized unit into
two positive summands. Extremality makes each summand act multiplicatively.
Restricting the resulting state to the original semiring gives a spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A unit whose multiplication preserves an order-unit cone has strictly
positive value at every normalized positive state. -/
theorem state_pos_of_unit_multiplier {P : PointedCone ℚ A} {f : A → ℝ}
    (hf : f ∈ states P) (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    {v : A} (hv : IsUnit v) (hstable : ∀ x ∈ P, v * x ∈ P) : 0 < f v := by
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  obtain ⟨n, hn⟩ := orderUnit (-w)
  have hp := hstable _ hn
  simp only [mul_add, mul_smul_comm, mul_one, mul_neg, hw] at hp
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hval : 0 ≤ L (n • v + -(1 : A)) := hf.2.2.2 _ hp
  simp only [map_add, map_neg, map_nsmul, h1] at hval
  rw [nsmul_eq_mul] at hval
  change 0 < L v
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h
  linarith

/-- A tensor unit acts multiplicatively on every extreme state when it and
the reciprocal of its sum with the unit preserve the cone. -/
theorem extreme_state_mul_of_unit_denominator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    {s v : A} (hs : IsUnit s) (hden : v * (1 + s) = 1)
    (ss : ∀ x ∈ P, s * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) (x : A) :
    f (s * x) = f s * f x := by
  have hv : IsUnit v := .of_mul_eq_one _ hden
  have su (y : A) (hy : y ∈ P) : (v * s) * y ∈ P := by
    rw [mul_assoc]
    exact sv _ (ss _ hy)
  apply extreme_state_mul_generator he (u := v * s) (v := v) _ rfl
    (state_pos_of_unit_multiplier he.1 orderUnit (hv.mul hs) su)
    (state_pos_of_unit_multiplier he.1 orderUnit hv sv) su sv x
  simpa only [mul_add, mul_one, add_comm v] using hden

section Tensor

variable {S : Type*} [CommSemiring S] [NoZeroDivisors S] [Nontrivial S] [Preorder S] [CharZero S]
variable {H : OrderBounds S} {f : Spectral.A S → ℝ}

/-- Extreme states multiply by every tensor in the localization. -/
theorem extreme_state_mul_tensor
    (he : f ∈ (states (orderCone toA H)).extremePoints ℝ) (rank : S →+* ℕ)
    (s : S) (x : Spectral.A S) : f (toA s * x) = f (toA s) * f x := by
  by_cases hs : s = 0
  · subst s
    have hzero : f 0 = 0 := map_zero (stateLinearMap he.1)
    simp only [map_zero, zero_mul, hzero]
  · let hn := one_add_ne_zero_of_rank rank s
    let v := fractionInverse (1 + s) hn
    have hden : v * (1 + toA s) = 1 := by
      simpa only [v, map_add, map_one] using fraction_inverse_spec (1 + s) hn
    exact extreme_state_mul_of_unit_denominator he (orderCone_bound H) (toA_isUnit hs) hden
      (fun _ => orderCone_mul_tensor H s) (fun _ => orderCone_mul_inv H _ hn) x

/-- Restriction of an extreme state to the original tensor semiring. -/
noncomputable def extremeStateHom (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) : S →+* ℝ where
  toFun s := f (toA s)
  map_zero' := by rw [map_zero]; exact map_zero (stateLinearMap he.1)
  map_one' := by rw [map_one]; exact he.1.1
  map_add' a b := by rw [map_add]; exact he.1.2.1 _ _
  map_mul' a b := by rw [map_mul]; exact extreme_state_mul_tensor he rank _ _

@[simp] theorem extremeStateHom_apply (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) (s : S) : extremeStateHom he rank s = f (toA s) := rfl

theorem monotone_extremeStateHom (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) : Monotone (extremeStateHom he rank) := by
  intro a b hab
  let L := stateLinearMap he.1
  have hp : toA b - toA a ∈ orderCone toA H := fractionPositive_difference hab
  have h : 0 ≤ L (toA b - toA a) := he.1.2.2.2 _ hp
  exact sub_nonneg.mp (by rwa [map_sub] at h)

/-- Strict comparison at every spectral point places the corresponding
difference inside the order cone of the localization. -/
theorem fractionPositive_of_spectrum_lt (H : OrderBounds S)
    (rank : S →+* ℕ) (hmono : Monotone rank) (x y : S)
    (hlt : ∀ F : S →+* ℝ, Monotone F → F x < F y) :
    FractionPositive toA (toA y - toA x) := by
  let P := orderCone toA H
  let z := toA y - toA x
  change z ∈ P
  by_contra hz
  obtain ⟨L, hL1, hLp, hLz⟩ := separate_order_unit P 1 z (one_mem_orderCone H)
    (neg_one_notMem_orderCone H rank hmono) (orderCone_bound H) hz
  have hL : (⇑L : Spectral.A S → ℝ) ∈ states P :=
    ⟨hL1, L.map_add, L.map_smul, hLp⟩
  obtain ⟨f, he, hfle⟩ := exists_extreme_state_le P (orderCone_bound H) z hL
  have hneg : f z ≤ 0 := hfle.trans hLz
  have hpos := hlt (extremeStateHom he rank) (monotone_extremeStateHom he rank)
  let g := stateLinearMap he.1
  have hpos' : 0 < g (toA y) - g (toA x) := sub_pos.mpr hpos
  rw [← map_sub] at hpos'
  exact hpos'.not_ge hneg

end Tensor

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralStrictComparison.lean
section

/-!
# Uniform comparison of powers from spectral separation

A strict inequality at every point of the compact spectrum gives an integer
margin. Detecting this stronger inequality in the rational order cone, clearing
denominators, and removing additive slack gives a restriction with a single
number of copies for all powers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S : Type*} [CommSemiring S] [Preorder S] [NoZeroDivisors S] [Nontrivial S]

/-- Lemma 2.1 in the ordered-semiring setting of Appendix A.1. A monotone
natural-valued rank is a witness that the negative unit is outside the
localized order cone. Strict comparison at every spectral point gives the
same finite copy bound for all powers. -/
theorem strict_spectral_comparison [CharZero S] (H : OrderBounds S)
    (rank : S →+* ℕ) (hmono : Monotone rank)
    {x y : S} (hy : y ≠ 0)
    (h : ∀ F : S →+* ℝ, Monotone F → F x < F y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, x ^ m ≤ (K : S) * y ^ m := by
  have hs : ∀ F ∈ spectrumValues S, F x < F y := by
    rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  obtain ⟨b, hb⟩ := compact_strict_comparison_margin (spectrumValues_isCompact H) hs
  have hm : ∀ F : S →+* ℝ, Monotone F →
      F (((b : S) + 1) * x) < F ((b : S) * y) := by
    intro F hF
    simpa only [map_add, map_mul, map_one, map_natCast] using hb F ⟨F, hF, rfl⟩
  obtain ⟨c, hc, w, hw⟩ := clear_comparison H (fractionPositive_of_spectrum_lt H rank hmono _ _ hm)
  obtain ⟨D, hD, htrade⟩ := remove_additive_slack H hc hy b hw
  exact catalyst_uniform_bound H hD htrade

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralMatching.lean
section

/-!
# Matching the prescribed generator values in an exact extension

Section 2.3 uses a compactness argument to test a finite list of generators.
If every spectral point misses a target, one polynomial supply dominates the
balanced monomial at every spectral point. Its contraction bound contradicts
the exponential growth of contractions of that monomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

variable {S ι : Type*} [CommSemiring S] [Preorder S]

/-- A comparison between all powers bounds their contracted growth. The supply
is evaluated as a polynomial in the chosen generators, so its monomial bounds
apply even to covectors acting jointly on all factors. -/
theorem contraction_budget_of_power_comparison
    (G : ι → S) (target : ι → ℝ) (Φ : S → ℝ)
    (hmono : Monotone Φ) (hnonneg : ∀ x, 0 ≤ Φ x)
    (hcopies : ∀ (n : ℕ) x, Φ ((n : S) * x) = (n : ℝ) * Φ x)
    (hpoly : ∀ P : MvPolynomial ι ℕ,
      Φ (P.eval₂ (Nat.castRingHom S) G) ≤ P.eval₂ (Nat.castRingHom ℝ) target)
    (M : S) (f : ℝ) (L K : ℕ) (hK : 0 < K) (P : MvPolynomial ι ℕ)
    (hlim : Tendsto (fun m : ℕ => (Φ (M ^ m)) ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hcompare : ∀ m : ℕ, ((L : S) * M) ^ m ≤ (K : S) * (P.eval₂ (Nat.castRingHom S) G) ^ m) :
    (L : ℝ) * f ≤ P.eval₂ (Nat.castRingHom ℝ) target := by
  have hbudget : 0 ≤ P.eval₂ (Nat.castRingHom ℝ) target :=
    (hnonneg _).trans (hpoly P)
  apply limit_le_of_half_power_bound (Nat.cast_nonneg L) hbudget
    (Nat.cast_pos.mpr hK) (Filter.Eventually.of_forall fun m => hnonneg (M ^ m)) hlim
  apply Filter.Frequently.of_forall
  intro m
  have hp : Φ (P.eval₂ (Nat.castRingHom S) G ^ m) ≤ P.eval₂ (Nat.castRingHom ℝ) target ^ m := by
    simpa only [MvPolynomial.eval₂_pow] using hpoly (P ^ m)
  have h := hmono (hcompare m)
  rw [mul_pow, ← Nat.cast_pow, hcopies, hcopies, Nat.cast_pow] at h
  calc
    (L : ℝ) ^ m * (Φ (M ^ m) / 2) ≤ (L : ℝ) ^ m * Φ (M ^ m) :=
      mul_le_mul_of_nonneg_left (by linarith [hnonneg (M ^ m)]) (by positivity)
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K))

private noncomputable def variantSupply {ι : Type*} (s : Finset ι) [DecidableEq s] (e : ℕ) (c : s × Bool → ℕ) :
    MvPolynomial ι ℕ :=
  ∑ j, (c j : MvPolynomial ι ℕ) * ∏ i : s, MvPolynomial.X (i : ι) ^ amplificationExponent e j i

private theorem eval_variantSupply {ι R : Type*} [CommSemiring R] (g : ι → R)
    (s : Finset ι) [DecidableEq s] (e : ℕ) (c : s × Bool → ℕ) :
    (variantSupply s e c).eval₂ (Nat.castRingHom R) g =
      ∑ j, (c j : R) * ∏ i : s, g i ^ amplificationExponent e j i := by
  simp [variantSupply]

variable [NoZeroDivisors S] [Nontrivial S] [CharZero S]

/-- Finite-generator matching in the proof of Theorem 2.4. A contraction
functional bounds all monomials by their target products. If the bound is
asymptotically attained on each balanced reference monomial, some spectral
point realizes every generator target simultaneously. -/
theorem exists_matching_spectral_point
    (H : OrderBounds S) (rank : S →+* ℕ) (hrank : Monotone rank)
    (G : ι → S) (hG : ∀ i, G i ≠ 0) (target : ι → ℝ) (ht : ∀ i, 0 < target i)
    (required : Finset ι) (hreq : required.Nonempty) (Φ : S → ℝ)
    (hmono : Monotone Φ) (hnonneg : ∀ x, 0 ≤ Φ x)
    (hadd : ∀ a b, Φ (a + b) ≤ Φ a + Φ b)
    (hcopies : ∀ (n : ℕ) x, Φ ((n : S) * x) = (n : ℝ) * Φ x)
    (hmonomial : ∀ d : ι →₀ ℕ, Φ (d.prod fun i n => G i ^ n) ≤ d.prod fun i n => target i ^ n)
    (hbalanced : ∀ s : Finset ι, required ⊆ s → ∀ e : ℕ, 0 < e →
      Tendsto (fun m : ℕ => Φ ((∏ i : s, G i ^ e) ^ m) ^ (m : ℝ)⁻¹)
        atTop (𝓝 (∏ i : s, target i ^ e))) :
    ∃ F : S →+* ℝ, Monotone F ∧ ∀ i, F (G i) = target i := by
  classical
  by_contra hnone
  have miss : ∀ f ∈ spectrumValues S, ∃ i, f (G i) ≠ target i := by
    rintro _ ⟨F, hF, rfl⟩
    by_contra! h
    exact hnone ⟨F, hF, h⟩
  have hpos (F : S →+* ℝ) (hF : Monotone F) (i : ι) : 0 < F (G i) := by
    have h := hF (H.one_le (hG i))
    rw [map_one] at h
    exact zero_lt_one.trans_le h
  obtain ⟨s, hs, δ, hδ, hgap⟩ := compact_finite_generator_gap (spectrumValues_isCompact H)
    (fun i f => f (G i)) target (fun i => continuous_apply (G i)) ht
    (fun _ ⟨F, hF, eq⟩ i => eq ▸ hpos F hF i) miss required
  let : Nonempty s := (hreq.mono hs).coe_sort
  let Ω := { F : S →+* ℝ // Monotone F }
  let v (F : Ω) (i : s) : ℝ := F.val (G i)
  have hgap' (F : Ω) : ∃ i : s, 1 + δ ≤ v F i / target i ∨ 1 + δ ≤ target i / v F i := by
    obtain ⟨i, hi, h⟩ := hgap F.val ⟨F.val, F.property, rfl⟩
    exact ⟨⟨i, hi⟩, h⟩
  obtain ⟨e, L, c, he, hL, _, hdom, hbudget⟩ :=
    finiteProfileAmplification (H := Ω) (fun i : s => target i) v (fun i => ht i) (fun (F : Ω) i => hpos F.val F.property i)
      δ hδ hgap'
  let M : S := ∏ i : s, G i ^ e
  let P := variantSupply s e c
  let Y := P.eval₂ (Nat.castRingHom S) G
  have hyStrict (F : S →+* ℝ) (hF : Monotone F) : F ((L : S) * M) < F Y := by
    obtain ⟨j, hj⟩ := hdom (⟨F, hF⟩ : Ω)
    have hterm (l : s × Bool) :
        0 ≤ (c l : ℝ) * ∏ i : s, F (G i) ^ amplificationExponent e l i :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hpos F hF i).le _)
    have hle := Finset.single_le_sum (fun l _ => hterm l) (Finset.mem_univ j)
    simpa only [M, Y, P, eval_variantSupply, map_sum, map_prod, map_mul, map_natCast, map_pow, v]
      using hj.trans_le hle
  have hY : Y ≠ 0 := by
    intro hz
    let R := (Nat.castRingHom ℝ).comp rank
    have hm : Monotone R := by
      intro a b hab
      change (rank a : ℝ) ≤ (rank b : ℝ)
      exact_mod_cast hrank hab
    have hy := hyStrict R hm
    rw [hz, map_zero] at hy
    have hzero := hm (H.zero_le ((L : S) * M))
    rw [map_zero] at hzero
    exact hy.not_ge hzero
  obtain ⟨K, hK, hrestrict⟩ := strict_spectral_comparison H rank hrank hY hyStrict
  have hpoly (p : MvPolynomial ι ℕ) : Φ (p.eval₂ (Nat.castRingHom S) G) ≤ p.eval₂ (Nat.castRingHom ℝ) target :=
    polynomial_target_bound Φ G target hadd (fun n a => (hcopies n a).le) hmonomial p
  have h := contraction_budget_of_power_comparison G target Φ hmono hnonneg hcopies hpoly
    M (∏ i : s, target i ^ e) L K hK P (hbalanced s hs e he) hrestrict
  rw [show P = variantSupply s e c by rfl, eval_variantSupply] at h
  have hM : 0 < (∏ i : s, target i ^ e) :=
    Finset.prod_pos fun i _ => pow_pos (ht i) _
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  linarith [mul_pos hLp hM]

end Spectral

end VPVNP
end Computability
end OAI

end
