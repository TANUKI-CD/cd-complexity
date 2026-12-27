-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.MotifSupplyEnergy
import OAI.Computability.VPVNP.SpectralMatching
import OAI.Computability.VPVNP.SpectralMidpointToCAT
import OAI.Computability.VPVNP.QueryTape
import OAI.Computability.VPVNP.GeodesicExtension
import OAI.Computability.VPVNP.WireGeodesic
import OAI.Computability.VPVNP.SpectralSectorMap
import OAI.Computability.VPVNP.ExtensionAmplification

-- OAI/Computability/VPVNP/SpectralCurvature.lean
section

/-!
# The squared midpoint inequality for wire metric spaces

Section 4.1 rescales the three segments from a midpoint to the three
marked vertices. In each tangent sector the distance from the first ray at
time `t` to the second ray at time one obeys a Euclidean quadratic law.
The triangle inequality between the opposite rays at arbitrary `t` forces
the comparison at the original midpoint. Saturation forces each original
sector to have its Euclidean distances at every parameter.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable (k : Type*) [Field k] {X : Type*} [MetricSpace X] {o x y z : X}

private theorem tangentRay_vertex_sq (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (a : RadialSegment o x) (c : RadialSegment o z) (t : ℝ) (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay c 1) ^ 2 =
      t ^ 2 * dist o x ^ 2 + dist o z ^ 2 +
        t * (radialSlope a c ^ 2 - dist o x ^ 2 - dist o z ^ 2) := by
  let f := tangent_hasFractions hf o
  let A := tangentRay a
  let C := tangentRay c
  have hc (r : ℝ) (hr : r ∈ Ici 0) : dist (A r) (C r) = radialSlope a c * r :=
    tangentRay_cross hT a c hr
  have haxis₁ := sectorPoint_axis_left f A C hc ht (show t ∈ Ici 0 from ht)
  have haxis₂ := sectorPoint_axis_right f A C hc (r := 1) zero_le_one (by norm_num : (1 : ℝ) ∈ Ici 0)
  let p : ℝ × ℝ := (t, 0)
  let q : ℝ × ℝ := (0, 1)
  have hp : p ∈ sectorDomain (Ici 0) := ⟨ht, le_rfl, by simpa [p] using ht⟩
  have hq : q ∈ sectorDomain (Ici 0) := ⟨le_rfl, zero_le_one, by norm_num [q]⟩
  have hsq := sectorPoint_dist_sq k f hTT (tangent_realizableConfigurations hr o)
    (convex_Ici _) (by norm_num : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 : ℝ) ∈ Ici 0)
    (fun _ hr _ hs ↦ tangentRay_speed a hr hs) (fun _ hr _ hs ↦ tangentRay_speed c hr hs)
    hc hp hq
  have heq : dist (A t) (C 1) = dist (sectorPoint f A C p) (sectorPoint f A C q) := calc
    dist (A t) (C 1) = dist (C 1) (A t) := dist_comm _ _
    _ = dist (C 1) (sectorPoint f A C p) := PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₁
    _ = dist (sectorPoint f A C p) (C 1) := dist_comm _ _
    _ = _ := (PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₂).symm
  change dist (A t) (C 1) ^ 2 = _
  rw [heq, hsq]
  dsimp only [p,q]
  ring

private theorem opposite_slopes (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) :
    2 * (dist o x ^ 2 + dist o z ^ 2) ≤ radialSlope a c ^ 2 + radialSlope b c ^ 2 := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hy : dist o y = dist o x := by linarith only [hx, ho.2]
  apply opposite_ray_quadratic_bound dist_nonneg
    (fun t ↦ dist (tangentRay a t) (tangentRay c 1)) (fun t ↦ dist (tangentRay b t) (tangentRay c 1))
  · intro t ht
    rw [← tangentRay_opposite hT ho a b ht, dist_comm (tangentRay b t) (tangentRay c 1)]
    exact dist_triangle _ _ _
  · exact tangentRay_vertex_sq k hf hT hTT hr a c
  · intro t ht
    simpa only [hy] using tangentRay_vertex_sq k hf hT hTT hr b c t ht

/-- Lemma 4.1's inequality when the segment transport inequalities (2.2)
are given in the space and its rescaling at the marked midpoint. -/
theorem squared_midpoint_of_transport (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (z : X) :
    2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  obtain ⟨a⟩ := exists_radialSegment hf hT o x
  obtain ⟨b⟩ := exists_radialSegment hf hT o y
  obtain ⟨c⟩ := exists_radialSegment hf hT o z
  have h := opposite_slopes k hf hT hTT hr ho a b c
  have h₁ := (sq_le_sq₀ (radialSlope_nonneg a c) dist_nonneg).mpr (radialSlope_le_dist a c)
  have h₂ := (sq_le_sq₀ (radialSlope_nonneg b c) dist_nonneg).mpr (radialSlope_le_dist b c)
  have hx := ho.1
  rw [dist_comm x o] at hx
  rw [dist_comm z x, dist_comm z y, dist_comm z o]
  rw [hx] at h
  linarith only [h, h₁, h₂]

/-- Euclidean (possibly degenerate) distances throughout the filled sector
of two segments. The mixed coefficient is determined by the three boundary
lengths, as in the Euclidean cosine rule. -/
def IsEuclideanSector (hf : HasFractions X) (a : RadialSegment o x) (c : RadialSegment o z) : Prop :=
  ∀ p ∈ sectorDomain (Icc (0 : ℝ) 1), ∀ q ∈ sectorDomain (Icc (0 : ℝ) 1),
    dist (sectorPoint hf a.path c.path p) (sectorPoint hf a.path c.path q) ^ 2 =
      (p.1 - q.1) ^ 2 * dist o x ^ 2 + (p.2 - q.2) ^ 2 * dist o z ^ 2 +
      (p.1 - q.1) * (p.2 - q.2) * (dist o x ^ 2 + dist o z ^ 2 - dist x z ^ 2)

private theorem euclideanSector_of_endpointSlope (hf : HasFractions X) (hT : FractionTransport X)
    (hr : RealizableConfigurations k X) (a : RadialSegment o x) (c : RadialSegment o z)
    (h : radialSlope a c = dist x z) : IsEuclideanSector hf a c := by
  have hc := (radialSlope_eq_endpoint hT a c).mp h
  rw [h] at hc
  intro p hp q hq
  exact sectorPoint_dist_sq k hf hT hr (convex_Icc _ _) (by simp) (by simp)
    a.speed c.speed hc hp hq

/-- At equality in Lemma 4.1, both sectors based at the midpoint, joining
the third vertex to each endpoint, are Euclidean throughout. -/
theorem euclideanSectors_of_midpoint_eq (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c := by
  have h := opposite_slopes k hf hT hTT hr ho a b c
  have h₁ := (sq_le_sq₀ (radialSlope_nonneg a c) dist_nonneg).mpr (radialSlope_le_dist a c)
  have h₂ := (sq_le_sq₀ (radialSlope_nonneg b c) dist_nonneg).mpr (radialSlope_le_dist b c)
  have hx := ho.1
  rw [dist_comm x o] at hx
  rw [dist_comm z x, dist_comm z y, dist_comm z o] at heq
  rw [hx] at h
  constructor
  · apply euclideanSector_of_endpointSlope k hf hT hr
    apply (sq_eq_sq₀ (radialSlope_nonneg a c) dist_nonneg).mp
    linarith only [h, h₁, h₂, heq]
  · apply euclideanSector_of_endpointSlope k hf hT hr
    apply (sq_eq_sq₀ (radialSlope_nonneg b c) dist_nonneg).mp
    linarith only [h, h₁, h₂, heq]

/-- Equation (4.2) from spectral configurations, using the six-point wire
transport law of Lemma 2.2. No completeness assumption on the target is needed. -/
theorem hasCATZeroSegments_of_wire_transport
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : WireTensor.SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hf : HasFractions X) (hr : RealizableConfigurations k X) :
    SpectralGeometry.HasCATZeroSegments X := by
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hr
  apply hasCATZeroSegments_of_midpoint hf hT
  intro x y z o ho
  exact squared_midpoint_of_transport k hf hT
    (fractionTransport_of_realizable hwire (tangent_realizableConfigurations hr o)) hr ho z

/-- The equality assertion of Lemma 4.1 under the same six-point wire
transport law. The formula applies to every marked point in both sectors. -/
theorem euclideanSectors_of_wire_transport
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : WireTensor.SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hf : HasFractions X) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c :=
  euclideanSectors_of_midpoint_eq k hf (fractionTransport_of_realizable hwire hr)
    (fractionTransport_of_realizable hwire (tangent_realizableConfigurations hr o)) hr ho a b c heq

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/WireCATZero.lean
section

/-!
# CAT(0) completion and the six-party wire inequality

Combining Corollary 2.5, the shifted crossing rigidity, and the squared
midpoint comparison yields a complete CAT(0) target for each spectral point.
The completion still has finite configurations realized by spectral points
over the same coefficient field. Lemma 6.2 then applies to its six wire parties.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor SpectralGeometry

/-- Every geodesic space with finite configurations realized by wire metrics
satisfies the CAT(0) squared-distance comparison (4.2). -/
theorem hasCATZeroSegments_of_realizable (k : Type*) [Field k] {X : Type*} [MetricSpace X]
    (hf : HasFractions X) (hr : RealizableConfigurations k X) : HasCATZeroSegments X :=
  hasCATZeroSegments_of_wire_transport k (fun _ _ _ G ↦ G.fractionTransport) hf hr

/-- At equality in Lemma 4.1, the sectors based at the midpoint and ending
at the third vertex are Euclidean throughout. -/
theorem euclideanSectors_of_realizable (k : Type*) [Field k] {X : Type*} [MetricSpace X]
    (hf : HasFractions X) (hr : RealizableConfigurations k X) {o x y z : X}
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c :=
  euclideanSectors_of_wire_transport k (fun _ _ _ G ↦ G.fractionTransport) hf hr ho a b c heq

end WireGeometry

namespace WireTensor.SpectralPoint

open WireGeometry SpectralGeometry

variable {k : Type*} [Field k] {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J)

/-- A complete CAT(0) space realizes all the distances of the given wire
pseudometric. Its own finite distance arrays remain spectrally realizable. -/
theorem exists_catZero_completion :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasCATZeroSegments X := by
  obtain ⟨X, _, _, e, he, hr, hf, _, _⟩ :=
    exists_geodesic_completion_of_wire_transport F (fun _ _ _ G ↦ G.fractionTransport)
  exact ⟨X, inferInstance, inferInstance, e, he, hr, hasCATZeroSegments_of_realizable k hf hr⟩

/-- Distance-preserving CAT(0) realization used in the cube obstruction. -/
theorem catZero_embedding :
    ∃ (X : Type) (_ : MetricSpace X) (_ : HasCATZeroSegments X) (e : J → X),
      ∀ a b, dist (e a) (e b) = F.wireDistance a b := by
  obtain ⟨X, _, _, e, he, _, hc⟩ := F.exists_catZero_completion
  exact ⟨X, inferInstance, hc, e, he⟩

/-- Lemma 6.2 for the actual six-party wire distances of a spectral point. -/
theorem sixParty_wire_energy (a b c d m n : J) :
    (1 / 3 : ℝ) * F.wireDistance a b ^ 2 + F.wireDistance c d ^ 2 ≤
      (31 / 16 : ℝ) * ((8 / 31 : ℝ) * (F.wireDistance a c ^ 2 + F.wireDistance b c ^ 2) +
        (4 / 31 : ℝ) * (F.wireDistance a m ^ 2 + F.wireDistance b n ^ 2) +
        (40 / 93 : ℝ) * (F.wireDistance c m ^ 2 + F.wireDistance c n ^ 2) +
        (16 / 31 : ℝ) * (F.wireDistance d m ^ 2 + F.wireDistance d n ^ 2)) := by
  obtain ⟨X, _, hc, e, he⟩ := F.catZero_embedding
  simpa only [he] using sixParty_energy hc (e a) (e b) (e c) (e d) (e m) (e n)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MotifBase.lean
section

/-!
# Fixed base identities for wire motifs

In Theorem 6.1, a finite supply grid beats each demand grid point at every
spectral point. The supply witness may depend on the spectral point.
Taking the direct sum of the supply grid and applying strict comparison
yields one copy bound for all powers. Distributing the powers yields actual
ordinary sums of local maps. Each summand is indexed by one copy and an
ordered list of grid points, with widths added edge by edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifBase

open WireTensor WireTensor.RestrictionClass

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]
variable {D S : Type} [Fintype D] [Fintype S] {W Z : Type*} [Fintype W] [Finite Z]

/-- The ordinary tensor of binary equality wires with a given integer width profile. -/
noncomputable abbrev binaryWires {k : Type u} [CommSemiring k] {E : Type} [Fintype E]
    (a b : E → J) (width : E → ℕ) :
    Tensor.{u,v,0} k J := wireNetwork a b (fun e ↦ Fin (2 ^ width e))

/-- The supply widths of a selector are the totals of the selected grid profiles. -/
def payload {h : ℕ} (w : W → S → ℕ) (σ : Fin h → W) (e : S) : ℕ := ∑ i, w (σ i) e

/-- The base identity (6.2) before grouping repeated copies by payload. -/
def BaseIdentity (k : Type u) [CommSemiring k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) (K h : ℕ) : Prop :=
  let X := binaryWires (k := k) a b (fun e ↦ h * z e)
  let T (σ : Fin K × (Fin h → W)) := binaryWires (k := k) c d (payload w σ.2)
  ∃ L : ∀ σ j, X.Basis j → (T σ).Basis j → k, X.coeff = ∑ σ, applyLocal (L σ) (T σ).coeff

/-- The supply profile in the strict width comparison can vary with the spectral point. -/
def StrictAtSpectrum (k : Type u) [Field k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) : Prop :=
  ∀ F : SpectralPoint k J, ∃ i : W,
    (∑ e, (z e : ℝ) * F.wireDistance (a e) (b e)) <
      ∑ e, (w i e : ℝ) * F.wireDistance (c e) (d e)

private theorem selector_expansion {A : Type*} [CommSemiring A] (y : W → A) (K h : ℕ) :
    (K : A) * (∑ i, y i) ^ h =
      ∑ σ : Fin K × (Fin h → W), ∏ j, y (σ.2 j) := by
  rw [Fintype.sum_pow, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem copy_bound (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ)
    (hs : StrictAtSpectrum k a b c d z w) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ h : ℕ,
      binaryNetworkClass (k := k) a b z ^ h ≤
        (K : RestrictionClass k J) * (∑ i, binaryNetworkClass c d (w i)) ^ h := by
  classical
  let a₀ := Classical.choice (inferInstance : Nonempty J)
  let rank := flatteningRankHom (k := k) a₀
  let : CharZero (RestrictionClass k J) := rank.charZero
  let X := binaryNetworkClass (k := k) a b z
  let Y : RestrictionClass k J := ∑ i, binaryNetworkClass c d (w i)
  have comp (f : RestrictionClass k J →+* ℝ) (hf : Monotone f) : f X < f Y := by
    let F := toSpectralPoint f hf
    obtain ⟨i, hi⟩ := hs F
    have h₁ : f X < f (binaryNetworkClass c d (w i)) := by
      change (F.value (binaryWires a b z) : ℝ) < (F.value (binaryWires c d (w i)) : ℝ)
      rw [F.value_binary_wireNetwork, F.value_binary_wireNetwork]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hi
    change _ < f (∑ j, binaryNetworkClass c d (w j))
    rw [map_sum]
    exact h₁.trans_le (Finset.single_le_sum
      (fun j _ ↦ by simpa using hf (orderBounds.zero_le (binaryNetworkClass c d (w j))))
      (Finset.mem_univ i))
  have hy : Y ≠ 0 := by
    intro hY
    let F := flatteningPoint (k := k) a₀
    have hm := ofSpectralPoint_monotone F
    have hx := comp (ofSpectralPoint F) hm
    rw [hY, map_zero] at hx
    exact hx.not_ge (by simpa using hm (orderBounds.zero_le X))
  exact Spectral.strict_spectral_comparison orderBounds rank (flatteningRankHom_monotone a₀) hy comp

private theorem baseIdentity_of_bound (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ)
    {K h : ℕ} (bound : binaryNetworkClass (k := k) a b z ^ h ≤
      (K : RestrictionClass k J) * (∑ i, binaryNetworkClass c d (w i)) ^ h) :
    BaseIdentity k a b c d z w K h := by
  classical
  apply ordinary_sum_of_class_le
  change binaryNetworkClass (k := k) a b (fun e ↦ h * z e) ≤
    ∑ σ : Fin K × (Fin h → W), binaryNetworkClass c d (payload w σ.2)
  rw [binaryNetworkClass_pow]
  rw [selector_expansion] at bound
  have term (σ : Fin K × (Fin h → W)) :
      binaryNetworkClass (k := k) c d (payload w σ.2) =
        ∏ j, binaryNetworkClass c d (w (σ.2 j)) :=
    binaryNetworkClass_sum c d Finset.univ (fun j ↦ w (σ.2 j))
  simp_rw [term]
  exact bound

private theorem cast_mono {n m : ℕ} (h : n ≤ m) :
    (n : RestrictionClass k J) ≤ (m : RestrictionClass k J) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [Nat.cast_add, add_zero] using
    orderBounds.add_mono (le_refl (n : RestrictionClass k J)) (orderBounds.zero_le (r : _))

/-- A single copy count gives base identities for every demand profile in a
finite grid and every power, over the specified field. -/
theorem uniform_base_identity (a b : D → J) (c d : S → J) (z : Z → D → ℕ) (w : W → S → ℕ)
    (hs : ∀ j, StrictAtSpectrum k a b c d (z j) w) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ j h, BaseIdentity k a b c d (z j) w K h := by
  classical
  let := Fintype.ofFinite Z
  choose K _ hbound using fun j ↦ copy_bound a b c d (z j) w (hs j)
  let N := (∑ j, K j) + 1
  refine ⟨N, Nat.le_add_left _ _, fun j h ↦ baseIdentity_of_bound _ _ _ _ _ _ ?_⟩
  have hj : K j ≤ N := (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (K i))
    (Finset.mem_univ j)).trans (Nat.le_succ _)
  apply (hbound j h).trans
  simpa only [mul_comm] using
    orderBounds.mul_mono ((∑ i, binaryNetworkClass (k := k) c d (w i)) ^ h) (cast_mono hj)

open MotifGrid

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

/-- The weighted comparison (6.1) gives a simultaneous base identity on the
integer width grid at every positive denominator multiple. -/
theorem connected_grid_base_identity (G : StrictGrids p q H R) (a b : D → J)
    (P : MotifSelector.Supply J S) (hq : ∀ e, 0 < q e)
    (hcomp : ∀ F : SpectralPoint k J, distanceEnergy p (fun i ↦ F.wireDistance (a i) (b i)) ≤
      H * distanceEnergy q (fun i ↦ F.wireDistance (P.src i) (P.dst i)))
    {t : ℕ} (ht : 0 < t) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (z : G.demands) h, BaseIdentity k a b P.src P.dst
      (G.demandWidths t z) (G.supplyWidths t) K h := by
  apply uniform_base_identity
  intro z F
  exact G.integer_strict ht z _ _ (fun e ↦ F.wireDistance_nonneg _ _)
    (F.connected_distanceEnergy_pos P.src P.dst P.color_eq_of_connected q hq) (hcomp F)

/-- Choosing the denominator multiple before the tensor power makes the
selector fraction as small as prescribed. The same base identity works for
all rounded demand profiles and bounds the norm of every selector's payload. -/
theorem exists_base_block (G : StrictGrids p q H R) (a b : D → J)
    (P : MotifSelector.Supply J S) (hq : ∀ e, 0 < q e)
    (hcomp : ∀ F : SpectralPoint k J, distanceEnergy p (fun i ↦ F.wireDistance (a i) (b i)) ≤
      H * distanceEnergy q (fun i ↦ F.wireDistance (P.src i) (P.dst i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t h K : ℕ), 0 < t ∧ 0 < h ∧ 1 ≤ K ∧
      (MotifWidths.selectorBits K G.supplies.card h : ℝ) / (h * (t * G.denominator) : ℝ) < δ ∧
      (∀ z : G.demands, BaseIdentity k a b P.src P.dst
        (G.demandWidths t z) (G.supplyWidths t) K h) ∧
      ∀ σ : Fin h → G.supplies, widthNorm q (fun e ↦ (payload (G.supplyWidths t) σ e : ℝ)) ≤
        (h * (t * G.denominator) : ℕ) * R := by
  classical
  have atScale (t : ℕ) : ∃ K : ℕ, 1 ≤ K ∧ (0 < t → ∀ (z : G.demands) h,
      BaseIdentity k a b P.src P.dst (G.demandWidths t z) (G.supplyWidths t) K h) := by
    by_cases ht : 0 < t
    · obtain ⟨K, hK, hbase⟩ := connected_grid_base_identity G a b P hq hcomp ht
      exact ⟨K, hK, fun _ ↦ hbase⟩
    · exact ⟨1, le_rfl, fun h ↦ (ht h).elim⟩
  choose K hK hbase using atScale
  obtain ⟨t, h, ht, hh, hover⟩ := MotifWidths.exists_selector_block G.denominator
    G.supplies.card G.denominator_pos K hδ
  exact ⟨t, h, K t, ht, hh, hK t, hover, fun z ↦ hbase t ht z h,
    MotifWidths.base_payload_bound G hq t h⟩

end MotifBase

end VPVNP
end Computability
end OAI

end
