-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverLorentzTile
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Normed.Module.Connected
import OAI.Computability.BorderVNP.PackedInitialLayout
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

-- OAI/Computability/BorderVNP/CoverLorentzPlaneTile.lean
section

/-!
# Exact Borel Dirichlet tiles

Ties are resolved by the lexicographically least point of the orbit in the
closed tile. This choice uses only position, hence pulling the tile back to frames
retains every direction at the selected positions. The seams of the resulting
Borel tile lie on the same finite collection of geodesic lines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped Pointwise MatrixGroups

/-- The Borel σ-algebra on the real frame group. -/
local instance positionFrameMeasurableSpace : MeasurableSpace SL(2,ℝ) := borel _
/-- The frame-group measurable structure is its topological Borel structure. -/
local instance positionFrameBorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

private def pointRank (z : ℍ) : ℝ ×ₗ ℝ := toLex (z.re,z.im)

private theorem pointRank_injective : Function.Injective pointRank := by
  intro z w h
  have e : (z.re,z.im) = (w.re,w.im) := h
  exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

/-- The canonical position tile at positive depth, using a fixed choice on boundary ties. -/
noncomputable def planeTile (l : ℕ) : Set ℍ :=
  {z | z ∈ dirichlet (l+1) ∧ ∀ u : gamma (l+1), gammaSL (l+1) u • z ∈ dirichlet (l+1) →
    pointRank z ≤ pointRank (gammaSL (l+1) u • z)}

/-- Borel measurability of the position tile with all ties resolved. -/
theorem planeTile_measurable (l : ℕ) : MeasurableSet (planeTile l) := by
  have hD := (dirichlet_compact (l+1)).isClosed.measurableSet
  change MeasurableSet (dirichlet (l+1) ∩ {z : ℍ | ∀ u : gamma (l+1),
    gammaSL (l+1) u • z ∈ dirichlet (l+1) → pointRank z ≤ pointRank (gammaSL (l+1) u • z)})
  apply hD.inter
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro u
  let f : ℍ → ℍ := fun z => gammaSL (l+1) u • z
  have hf : Continuous f := continuous_const_smul _
  change MeasurableSet {z : ℍ | f z ∈ dirichlet (l+1) → pointRank z ≤ pointRank (f z)}
  simp only [imp_iff_not_or,pointRank,Prod.Lex.toLex_le_toLex]
  exact ((hf.measurable hD).compl).union ((isOpen_lt continuous_re (continuous_re.comp hf)).measurableSet.union
    ((isClosed_eq continuous_re (continuous_re.comp hf)).measurableSet.inter
    (isClosed_le continuous_im (continuous_im.comp hf)).measurableSet))

/-- Every point has exactly one group element taking it into the chosen position tile. -/
theorem existsUnique_mem_planeTile (l : ℕ) (z : ℍ) :
    ∃! u : gamma (l+1), gammaSL (l+1) u • z ∈ planeTile l := by
  classical
  have hs := finite_movers (l+1) (isCompact_singleton (x := z)) (dirichlet_compact (l+1))
  let s := hs.toFinset
  have hmem (u : gamma (l+1)) : u ∈ s ↔ gammaSL (l+1) u • z ∈ dirichlet (l+1) := by
    rw [hs.mem_toFinset]
    simp [movers]
  obtain ⟨j,hj⟩ := exists_mem_dirichlet (l+1) z
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun v => pointRank (gammaSL (l+1) v • z)) ⟨j,(hmem _).2 hj⟩
  have htile : gammaSL (l+1) u • z ∈ planeTile l := by
    refine ⟨(hmem _).1 hu,?_⟩
    intro v hv
    rw [← mul_smul,← map_mul] at hv ⊢
    exact hmin (v*u) ((hmem _).2 hv)
  refine ⟨u,htile,?_⟩
  intro v hv
  have huv := htile.2 (v*u⁻¹)
  have hvu := hv.2 (u*v⁻¹)
  simp only [map_mul,map_inv,mul_smul,inv_smul_smul] at huv hvu
  have hpos := pointRank_injective (le_antisymm (hvu htile.1) (huv hv.1))
  have he := eq_one_of_fix (u⁻¹*v) z (by rw [map_mul,map_inv,mul_smul,hpos,inv_smul_smul])
  exact eq_of_inv_mul_eq_one he |>.symm

/-- The exact frame tile over the Borel position tile, with every angle included. -/
theorem exact_position_frame_tile (l : ℕ) :
    MeasurableSet ((fun g : SL(2,ℝ) => g • I) ⁻¹' planeTile l) ∧
    BorderVNP.Hecke.ExactTile (frameGroup (l+1)) ((fun g : SL(2,ℝ) => g • I) ⁻¹' planeTile l) := by
  refine ⟨(show Continuous (fun g : SL(2,ℝ) => g • I) by fun_prop).measurable (planeTile_measurable l),?_⟩
  intro g
  obtain ⟨u,hu,huniq⟩ := existsUnique_mem_planeTile l (g • I)
  refine ⟨⟨gammaSL (l+1) u,u,rfl⟩,?_,?_⟩
  · change ((gammaSL (l+1) u)*g) • I ∈ planeTile l
    rwa [mul_smul]
  · rintro ⟨_,v,rfl⟩ hv
    change (gammaSL (l+1) v * g) • I ∈ planeTile l at hv
    rw [mul_smul] at hv
    exact Subtype.ext (congrArg (gammaSL (l+1)) (huniq v hv))

/-- Every tie removed from the closed tile belongs to a nontrivial site bisector. -/
theorem removed_point_bisector {l : ℕ} {z : ℍ} (h : z ∈ dirichlet (l+1))
    (hz : z ∉ planeTile l) : ∃ u : gamma (l+1), u ≠ 1 ∧ dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  have h' : ¬ ∀ u : gamma (l+1), gammaSL (l+1) u • z ∈ dirichlet (l+1) →
      pointRank z ≤ pointRank (gammaSL (l+1) u • z) := fun hu => hz ⟨h,hu⟩
  push Not at h'
  obtain ⟨v,hv,hlt⟩ := h'
  have hn : v ≠ 1 := fun h => by simp [h] at hlt
  refine ⟨v⁻¹,inv_ne_one.mpr hn,le_antisymm (h _) ?_⟩
  have he := hv v
  rw [dist_smul] at he
  rw [← dist_smul (gammaSL (l+1) v) z,map_inv,smul_inv_smul]
  exact he

/-- Boundary ties preserve the finite geodesic seam description of the exact Borel tile. -/
theorem planeTile_frontier_bisectors (l : ℕ) :
    ∃ s : Finset (gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧ ∀ z ∈ frontier (planeTile l),
      ∃ u ∈ s, dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  obtain ⟨a,ha,had⟩ := dirichlet_frontier_bisectors l
  obtain ⟨R,_,hR⟩ := dirichlet_bounded (l+1)
  have hf := finite_sites (l+1) (ProperSpace.isCompact_closedBall I (2*R))
  let b := hf.toFinset.erase 1
  let s := a ∪ b
  let S : Set ℍ := ⋃ u ∈ s, {z | dist z I = dist z (gammaSL (l+1) u • I)}
  have hS : IsClosed S := s.finite_toSet.isClosed_biUnion
    (fun _ _ => isClosed_eq (by fun_prop) (by fun_prop))
  have hsubset : planeTile l ⊆ dirichlet (l+1) := fun _ hz => hz.1
  have hremoved (z : ℍ) (hz : z ∈ dirichlet (l+1)) (hn : z ∉ planeTile l) : z ∈ S := by
    obtain ⟨u,hu,he⟩ := removed_point_bisector hz hn
    have hd := dist_triangle (gammaSL (l+1) u • I) z I
    rw [dist_comm (gammaSL (l+1) u • I) z, ← he] at hd
    have hr : dist z I ≤ R := hR hz
    have hb : u ∈ b := Finset.mem_erase.mpr ⟨hu,hf.mem_toFinset.mpr (by
      change dist (gammaSL (l+1) u • I) I ≤ 2*R; linarith)⟩
    exact mem_iUnion₂.mpr ⟨u,Finset.mem_union_right _ hb,he⟩
  refine ⟨s,?_,?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with h|h
    exacts [ha u h,(Finset.mem_erase.mp h).1]
  · intro z hz
    suffices hzS : z ∈ S by
      obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp hzS
      exact ⟨u,hu,he⟩
    by_contra h
    have hD : z ∈ dirichlet (l+1) := closure_minimal hsubset (dirichlet_compact _).isClosed hz.1
    have hI : z ∈ interior (dirichlet (l+1)) := by
      by_contra hn
      obtain ⟨u,hu,he⟩ := had z ((mem_frontier_iff_notMem_interior hD).2 hn)
      exact h (mem_iUnion₂.mpr ⟨u,Finset.mem_union_left _ hu,he⟩)
    have hU : interior (dirichlet (l+1)) ∩ Sᶜ ⊆ planeTile l := by
      intro x hx
      by_contra hn
      exact hx.2 (hremoved x (interior_subset hx.1) hn)
    exact hz.2 (interior_maximal hU (isOpen_interior.inter hS.isOpen_compl) ⟨hI,h⟩)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochDirichlet.lean
section

/-!
# Linear boundary-strip bound on the arithmetic host

The Dirichlet polygon for the arithmetic congruence subgroup has a compact
frontier on finitely many hyperbolic bisectors. The unit-speed side covers
below yield a single constant for all small rounding radii, computed with
the invariant area measure of the actual upper half-plane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open UpperHalfPlane Real Set Metric MeasureTheory

/-- The radius-`r` strip around the frontier of a set of lifted positions. -/
def tileStrip (tile : Set UpperHalfPlane) (r : ℝ) : Set UpperHalfPlane :=
  {z | ∃ w ∈ frontier tile, dist z w ≤ r}

/-- The radius-`r` boundary strip of the level-`l` closed Dirichlet tile. -/
def dirichletStrip (l : ℕ) := tileStrip (Cover.dirichlet l)

private theorem arithmetic_strip_area (l : ℕ) (tile : Set UpperHalfPlane)
    (ht : tile ⊆ Cover.dirichlet (l+1))
    (hboundary : ∃ s : Finset (Cover.gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧
      ∀ z ∈ frontier tile, ∃ u ∈ s, dist z I = dist z (Cover.gammaSL (l+1) u • I)) :
    ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip tile r) ≤ ENNReal.ofReal (C*r) := by
  classical
  obtain ⟨s,hn,hcover⟩ := hboundary
  let K := Cover.dirichlet (l+1)
  have hK : IsCompact K := Cover.dirichlet_compact _
  have hline (u : s) :
      ∃ L ≥ (0 : ℝ), ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, dist z I = dist z (Cover.gammaSL (l+1) u.val • I) →
        ∃ t ∈ Icc (0 : ℝ) L, γ t = z := by
    have hsite : Cover.gammaSL (l+1) u.val • I ≠ I := fun he =>
      hn u.val u.property (Cover.eq_one_of_fix _ _ he)
    rcases Cover.bisector_line_or_circle hsite with ⟨a,ha⟩ | ⟨a,R,hR,ha⟩
    · obtain ⟨L,hL,γ,hi,h⟩ := vertical_bounded_arc hK a
      exact ⟨L,hL,γ,hi,fun z hz he => h z hz (ha z he)⟩
    · obtain ⟨L,hL,γ,hi,h⟩ := semicircle_bounded_arc hK a R hR
      exact ⟨L,hL,γ,hi,fun z hz he => h z hz (ha z he)⟩
  choose L hL γ hγ hline using hline
  refine ⟨∑ u, 4 * (exp 1 * cosh 1)^2 * Real.pi * (L u+1), ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro u _
    have := hL u
    positivity
  · intro r hr hr1
    apply le_trans (measure_mono ?_) (polygonStrip_area_le γ L (fun u => (hγ u).lipschitzWith) hL hr hr1)
    rintro z ⟨w, hw, hzw⟩
    have hwK : w ∈ K := closure_minimal ht hK.isClosed hw.1
    obtain ⟨u,hu,hwu⟩ := hcover w hw
    obtain ⟨t,ht,he⟩ := hline ⟨u,hu⟩ w hwK hwu
    exact mem_iUnion.mpr ⟨⟨u,hu⟩, t,ht,by simpa only [he] using hzw⟩

/-- Uniform linear area bound for the closed tile. -/
theorem dirichletStrip_area_le (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    volume (dirichletStrip (l+1) r) ≤ ENNReal.ofReal (C*r) :=
  arithmetic_strip_area l _ Subset.rfl (Cover.dirichlet_frontier_bisectors l)

/-- Uniform linear area bound on the frontier of the actual tie-resolved Borel tile. -/
theorem planeTileStrip_area_le (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    volume (tileStrip (Cover.planeTile l) r) ≤ ENNReal.ofReal (C*r) :=
  arithmetic_strip_area l _ (fun _ hz => hz.1) (Cover.planeTile_frontier_bisectors l)

/-- Any endpoint starting in a tile and leaving its interior is within the
length of the segment of the tile frontier. This works for arbitrary seam conventions. -/
theorem mem_tileStrip_of_leaving {K : Set UpperHalfPlane} {z w : UpperHalfPlane} {r : ℝ}
    (hz : z ∈ K) (hw : w ∉ interior K) (hd : dist z w ≤ r) : z ∈ tileStrip K r := by
  let S := closedBall z r
  have hcon : IsPreconnected S := by
    rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
      UpperHalfPlane.image_coe_closedBall]
    exact isPreconnected_closedBall
  have hzS : z ∈ S := mem_closedBall_self (dist_nonneg.trans hd)
  have hwS : w ∈ S := by simpa only [S, mem_closedBall, dist_comm w z] using hd
  by_contra! h
  have hsub : S ⊆ interior K ∪ interior Kᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro x hx hxf
    exact h ⟨x,hxf,by simpa only [S, mem_closedBall, dist_comm x z] using hx⟩
  have hdis : Disjoint (interior K) (interior Kᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hcon.subset_or_subset isOpen_interior isOpen_interior hdis hsub with h | h
  · exact hw (h hwS)
  · exact (interior_subset (h hzS)) hz

/-- The area of starting points on the base polygon for a move of length
at most `r` leaving the tile is bounded by a constant times `r`. -/
theorem dirichlet_rounding_area (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 2*r ≤ 1 →
    ∀ (endpoint : UpperHalfPlane → UpperHalfPlane),
      (∀ z ∈ Cover.dirichlet (l+1), dist z (endpoint z) ≤ r) →
      volume {z | z ∈ Cover.dirichlet (l+1) ∧ endpoint z ∉ interior (Cover.dirichlet (l+1))} ≤
        ENNReal.ofReal (C*r) := by
  obtain ⟨C,hC,h⟩ := dirichletStrip_area_le l
  refine ⟨C,hC,fun r hr hr1 e he => (measure_mono ?_).trans (h r hr hr1)⟩
  intro z hz
  exact mem_tileStrip_of_leaving hz.1 hz.2 (he z hz.1)

open Filter
open scoped Topology

private theorem null_frontier_of_strip {K : Set UpperHalfPlane} {C : ℝ}
    (h : ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip K r) ≤ ENNReal.ofReal (C*r)) :
    volume (frontier K) = 0 := by
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_const.mul continuousAt_id : ContinuousAt (fun r : ℝ => C*r) 0))
  apply le_antisymm _ bot_le
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with r hr
  apply le_trans (measure_mono ?_) (h r hr.1 (by linarith only [hr.2]))
  exact fun z hz => ⟨z,hz,by simpa using hr.1.le⟩

/-- The seams of the closed Dirichlet tile are null for hyperbolic area. -/
theorem dirichlet_frontier_null (l : ℕ) : volume (frontier (Cover.dirichlet (l+1))) = 0 := by
  obtain ⟨_,_,h⟩ := dirichletStrip_area_le l
  exact null_frontier_of_strip h

/-- The seams of the actual tie-resolved tile are null for hyperbolic area. -/
theorem planeTile_frontier_null (l : ℕ) : volume (frontier (Cover.planeTile l)) = 0 := by
  obtain ⟨_,_,h⟩ := planeTileStrip_area_le l
  exact null_frontier_of_strip h

private theorem rounding_test_of_strip {K : Set UpperHalfPlane} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r > (0 : ℝ), 2*r ≤ 1 → volume (tileStrip K r) ≤ ENNReal.ofReal (C*r)) :
    ∃ A ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set UpperHalfPlane, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (A*r) ∧
      ∀ z ∈ K, ∀ w, w ∉ interior K → dist z w ≤ r → z ∈ S := by
  refine ⟨2*C, by positivity, ?_⟩
  intro r hr hr1
  obtain ⟨ρ,hρ,hn⟩ := exists_null_frontier_thickening volume (frontier K)
    (show r < 2*r by linarith)
  refine ⟨thickening ρ (frontier K), isOpen_thickening, hn, ?_, ?_⟩
  · have hsub : thickening ρ (frontier K) ⊆ tileStrip K (2*r) := by
      intro z hz
      obtain ⟨w,hw,he⟩ := mem_thickening_iff.mp hz
      exact ⟨w,hw,(he.trans hρ.2).le⟩
    convert (measure_mono hsub).trans (h (2*r) (by positivity) (by linarith)) using 1
    congr 1
    ring
  · intro z hz w hw hd
    obtain ⟨a,ha,hza⟩ := mem_tileStrip_of_leaving hz hw hd
    exact mem_thickening_iff.mpr ⟨a,ha,hza.trans_lt hρ.1⟩

/-- Open null-frontier test bounding every failure of rounding on the actual
Borel tile, with linear area and a constant independent of the segment lengths. -/
theorem exists_planeTile_rounding_test (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set UpperHalfPlane, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (C*r) ∧
      ∀ z ∈ Cover.planeTile l, ∀ w, w ∉ interior (Cover.planeTile l) → dist z w ≤ r → z ∈ S := by
  obtain ⟨C,hC,h⟩ := planeTileStrip_area_le l
  exact rounding_test_of_strip hC h

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierCountRanks.lean
section

/-!
# Positions of the end markers in a sorted list of parameter uses

A marker is sorted after all uses of its own label. Its zero-based position
is the number of earlier markers plus the number of uses at labels through
this label. Thus adjacent marker positions recover the entire histogram,
even for an empty run. Lower sort-key fields may carry guessed marker
positions: the check against the actual output position forces those guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

variable {U P : Type*} [Fintype U] [Fintype P] {k L : ℕ}

/-- Original unsorted rows consist of uses, one end marker per key, and padding. -/
abbrev Rows (U : Type*) (k : ℕ) (P : Type*) := U ⊕ (Fin k ⊕ P)

/-- Uses precede their marker; all padding lies at the end. -/
def key (label : U → Fin k) : Rows U k P → ℕ
  | .inl u => 2 * (label u).val
  | .inr (.inl i) => 2 * i.val + 1
  | .inr (.inr _) => 2 * k

/-- Number of uses of a given parameter label. -/
def useCount (label : U → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun u => label u = i)).card

/-- The required position of a given end marker. -/
def markerRank (label : U → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun u => label u ≤ i)).card + i.val

private theorem filter_lt {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun i => i < j) = Finset.Iio j := by
  ext i
  simp

/-- A sorted bijection of all the records places each marker at its prescribed
rank. There is no choice of order within an equal run that can alter this rank. -/
theorem marker_rank_eq (label : U → Fin k) (order : Fin L ≃ Rows U k P)
    (hm : Monotone (fun j => key label (order j))) (i : Fin k) :
    (order.symm (.inr (.inl i))).val = markerRank label i := by
  classical
  let m := order.symm (.inr (.inl i))
  have atMarker : key label (order m) = 2 * i.val + 1 := by simp [m, key]
  have only {z : Rows U k P} (hz : key label z = 2 * i.val + 1) : z = .inr (.inl i) := by
    rcases z with u | j | p
    · simp only [key] at hz; omega
    · simp only [key] at hz
      have : j = i := Fin.ext (by omega)
      simp [this]
    · simp only [key] at hz; omega
  have comp (j : Fin L) : j < m ↔ key label (order j) < 2 * i.val + 1 := by
    constructor
    · intro h
      have hle := (hm h.le).trans (le_of_eq atMarker)
      apply lt_of_le_of_ne hle
      intro he
      exact h.ne (order.injective ((only he).trans (order.apply_symm_apply _).symm))
    · intro h
      by_contra! hj
      exact (not_lt_of_ge ((le_of_eq atMarker.symm).trans (hm hj))) h
  have left : (Finset.Iio m).card =
      ∑ j : Fin L, if key label (order j) < 2 * i.val + 1 then 1 else 0 := by
    simp_rw [← comp]
    simp [filter_lt]
  rw [Fin.card_Iio] at left
  change m.val = _
  rw [left, order.sum_comp (fun z => if key label z < 2 * i.val + 1 then 1 else 0),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have uses (u : U) : 2 * (label u).val < 2 * i.val + 1 ↔ label u ≤ i := by
    change _ ↔ (label u).val ≤ i.val
    omega
  have markers (j : Fin k) : 2 * j.val + 1 < 2 * i.val + 1 ↔ j < i := by
    change _ ↔ j.val < i.val
    omega
  have pad : ¬ (2 * k < 2 * i.val + 1) := by omega
  simp [key, uses, markers, pad, markerRank, filter_lt]

/-- The first marker has no preceding marker; its position is the first count. -/
theorem markerRank_zero {k : ℕ} (label : U → Fin (k + 1)) :
    markerRank label 0 = useCount label 0 := by
  simp [markerRank, useCount]

/-- Adjacent end markers have one position of their own between the two cumulative counts. -/
theorem markerRank_succ {k : ℕ} (label : U → Fin (k + 1)) (i : Fin k) :
    markerRank label i.succ = markerRank label i.castSucc + 1 + useCount label i.succ := by
  classical
  let s := Finset.univ.filter (fun u => label u ≤ i.castSucc)
  let t := Finset.univ.filter (fun u => label u = i.succ)
  have hset : Finset.univ.filter (fun u => label u ≤ i.succ) = s ∪ t := by
    ext u
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (label u).val ≤ i.val + 1 ↔ (label u).val ≤ i.val ∨ label u = i.succ
    rw [Fin.ext_iff]
    simp only [Fin.val_succ]
    omega
  have disj : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun u hu ht => ?_
    have hle : label u ≤ i.castSucc := (Finset.mem_filter.mp hu).2
    have he : label u = i.succ := (Finset.mem_filter.mp ht).2
    rw [he] at hle
    exact Fin.castSucc_lt_succ.not_ge hle
  simp only [markerRank, useCount, hset, Finset.card_union_of_disjoint disj, Fin.val_succ, Fin.val_castSucc]
  change s.card + t.card + (i.val + 1) = s.card + i.val + 1 + t.card
  omega

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end
