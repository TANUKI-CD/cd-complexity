-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.CoverMotionProgram
import OAI.Computability.BorderVNP.CoverLorentzSiteLoad
import Mathlib.MeasureTheory.Constructions.Pi
import OAI.Computability.BorderVNP.PackedDeckEnergyRun
import OAI.Computability.BorderVNP.ShortenEpochLocality
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.DiagonalExternalSewVolume
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology

-- OAI/Computability/BorderVNP/CoverLorentzHopFrames.lean
section

/-!
# The actual frames and modular table lookups of a subdivided cable

One real frame and one speed per factor recover both endpoints of each catalog
hop. Transporting these frames uses the same single quaternion motion throughout
a pack. The carries of a fixed catalog slot are computed by the checked modular
quaternion multiplication program at every level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix UpperHalfPlane BorderVNP.Epoch BorderVNP.Cover.Frame
open RationalHitting RationalHitting.StackLanguage

variable {I : Type*} [Fintype I] {L h : ℝ}

/-- The component speeds of a fixed oriented catalog segment. -/
noncomputable def templateSpeed (hh : 0 < h) (t : Hop I L h) (i : I) :=
  ‖(framedHop hh t).direction i‖

/-- The frame locating and orienting this segment in one factor. -/
noncomputable def templateFrame (hh : 0 < h) (t : Hop I L h) (i : I) : SL :=
  frameOfTangent ((framedHop hh t).center i) ((framedHop hh t).direction i)

/-- The fixed tuple of component speeds is normalized to product speed one. -/
theorem templateSpeed_unit (hh : 0 < h) (t : Hop I L h) : ∑ i, templateSpeed hh t i ^ 2 = 1 := by
  rw [show (∑ i, templateSpeed hh t i ^ 2) = ‖(framedHop hh t).direction‖^2 from
    (PiLp.norm_sq_eq_of_L2 _ _).symm,(framedHop hh t).unit,one_pow]

/-- The table's orientation and elapsed time reconstruct both actual segment endpoints. -/
theorem template_endpoints (hh : 0 < h) (t : Hop I L h) :
    framePoint (templateSpeed hh t) (templateFrame hh t) (-(hopLength h t.1/2)) = hopPosition t 0 ∧
    framePoint (templateSpeed hh t) (templateFrame hh t) (hopLength h t.1/2) = hopPosition t 1 := by
  constructor
  · exact (framePoint_ofTangent _ _ _).trans (framedHop hh t).first
  · exact (framePoint_ofTangent _ _ _).trans (framedHop hh t).last

/-- A whole-pack product motion sends the catalog frame tuple to the actual output
geodesic, including the selected factor permutation and the wire's initial tile. -/
theorem motion_template (hh : 0 < h) (t : Hop I L h) (k : ℝ) (b : I → gamma 1)
    {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a) :
    productMotion d e hg (productProjection (d+2*a)
      (translatePoint b (framePoint (templateSpeed hh t) (templateFrame hh t) k))) =
      productProjection d (framePoint (templateSpeed hh t ∘ e)
        (fun i => g i * (gammaSL 1 (b (e i)) * templateFrame hh t (e i))) k) := by
  apply PiLp.ext
  intro i
  change projectPoint d (g i • (gammaSL 1 (b (e i)) •
    (templateFrame hh t (e i) • tangentLine 1 (k*templateSpeed hh t (e i))))) =
    projectPoint d ((g i * (gammaSL 1 (b (e i)) * templateFrame hh t (e i))) • _)
  rw [mul_smul,mul_smul]
  rfl

/-- For any fixed finite motion list, all relative frames of the resulting hops belong
to a single finite catalog, independently of depth, input tile and factor permutation. -/
theorem finite_moved_template_frames (hh : 0 < h) {a : ℕ} {M : Type*} [Finite M]
    (g : M → SL) (hg : ∀ m, Clears (g m) a) :
    ∃ S : Set SL, S.Finite ∧ ∀ (m : M) (t : Hop I L h) (i : I) (b : gamma 1),
      relativeFrame (g m * (gammaSL 1 b * templateFrame hh t i)) ∈ S := by
  obtain ⟨S,hS,he⟩ := finite_relative_catalog g hg
    (fun ti : Hop I L h × I => templateFrame hh ti.1 ti.2)
  exact ⟨S,hS,fun m t i b => he m (t,i) b⟩

/-- The actual tile name of a translated slot is obtained by one modular
quaternion product in each factor. -/
theorem hop_binaryAddress {t : Hop I L h} (f : ℝ) (d : ℕ) (b : I → gamma 1) (i : I) :
    binaryProduct (⟨7^(d+1),by positivity⟩,
      binaryCoords (d+1) (reduce (d+1) (b i).val.val),
      binaryCoords (d+1) (reduce (d+1) (hopCarry t f i).val.val)) =
    binaryCoords (d+1) (deckAddress (d+1) (productAddress d
      (productProjection (d+1) (translatePoint b (hopPosition t f))) i)).val := by
  rw [binaryProduct_correct,hopAddress]
  change _ = binaryCoords (d+1) (deckAddress (d+1) (reduceMove d b i * reduceMove d (hopCarry t f) i)).val
  rw [map_mul]; rfl

/-- The same single stack program computes a slot address in polynomially many bit steps
at every level; the slot displacement is one fixed entry of the catalog. -/
theorem hop_binary_steps (hh : 0 < h) :
    ∃ p : Procedure code code binaryProduct, ∀ (d : ℕ) (t : Hop I L h) (b : I → gamma 1)
      (i : I), ∃ n ≤ p.bound.eval (80*(d+2)), Eval p.program
        (single p.input (code ((⟨7^(d+1),by positivity⟩,
          binaryCoords (d+1) (reduce (d+1) (b i).val.val),
          binaryCoords (d+1) (reduce (d+1) (centerCarry hh t i).val.val)) : ProductInput)))
        (single p.output (code (binaryCoords (d+1) (deckAddress (d+1) (productAddress d
          (productProjection (d+1) (translatePoint b (framedHop hh t).center)) i)).val))) n := by
  obtain ⟨p,hp⟩ := binaryProduct_bit_steps
  refine ⟨p,?_⟩
  intro d t b i
  obtain ⟨n,hn,he⟩ := hp (d+1) (reduce (d+1) (b i).val.val) (reduce (d+1) (centerCarry hh t i).val.val)
  refine ⟨n,hn,?_⟩
  rw [centerAddress]
  change Eval _ _ (single p.output (code (binaryCoords (d+1)
    (deckAddress (d+1) (reduceMove d b i * reduceMove d (centerCarry hh t) i)).val))) n
  rw [map_mul]
  exact he

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverSiteRoundingLaw.lean
section

/-!
# Ideal position probabilities for site rounding

Take the normalized hyperbolic area of the canonical base tile in every
coordinate. One open null-boundary test contains all failures of simultaneous
site rounding and has probability at most a constant times the segment length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset MeasureTheory UpperHalfPlane
open scoped ENNReal

/-- The ideal position marginal in the product host, after returning each coordinate
to the base tile by its integral address. -/
noncomputable def productPositionLaw (q : ℕ) : Measure (Fin q → ℍ) :=
  Measure.pi fun _ => Frame.positionLaw 0

/-- A common linear probability estimate for every quotient level and every endpoint
pair in the product. The number of surface factors enters only by the union bound. -/
theorem product_rounding_test : ∃ C ≥ (0 : ℝ), ∀ (q : ℕ) (r : ℝ), 0 < r → 4*r ≤ 1 →
    ∃ T : Set (Fin q → ℍ), IsOpen T ∧ productPositionLaw q (frontier T) = 0 ∧
      productPositionLaw q T ≤ ENNReal.ofReal (q*C*r) ∧
      ∀ d (x y : Fin q → Surface (d+1)), (∀ i, dist (x i) (y i) ≤ r) →
        (fun i => roundedSite d (x i)) ≠ (fun i => roundedSite d (y i)) →
        (fun i => relativePosition d (x i)) ∈ T := by
  obtain ⟨K,hK,hT⟩ := surface_rounding_test
  let m := ((volume : Measure ℍ) (planeTile 0))⁻¹
  have hm : m ≠ ∞ := ENNReal.inv_ne_top.mpr (Frame.planeTile_volume_ne_zero 0)
  refine ⟨m.toReal*K,by positivity,?_⟩
  intro q r hr hr'
  obtain ⟨S,ho,hn,hp,hc⟩ := hT r hr hr'
  let E (i : Fin q) := (Function.eval i : (Fin q → ℍ) → ℍ) ⁻¹' S
  let T := ⋃ i, E i
  have he (i : Fin q) : MeasurePreserving (Function.eval i) (productPositionLaw q) (Frame.positionLaw 0) :=
    measurePreserving_eval (fun _ => Frame.positionLaw 0) i
  have hnull : Frame.positionLaw 0 (frontier S) = 0 := by
    apply le_zero_iff.mp
    exact (Frame.positionLaw_le 0 _).trans (by simp [hn])
  have hmass : Frame.positionLaw 0 S ≤ ENNReal.ofReal (m.toReal*K*r) := by
    calc
      Frame.positionLaw 0 S ≤ m * volume S := Frame.positionLaw_le 0 S
      _ ≤ m * ENNReal.ofReal (K*r) := by gcongr
      _ = ENNReal.ofReal (m.toReal*K*r) := by
        rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm]
  refine ⟨T,isOpen_iUnion (fun i => ho.preimage (continuous_apply i)),?_,?_,?_⟩
  · have hsub : frontier T ⊆ ⋃ i, frontier (E i) := by
      simpa [T] using (Finset.univ : Finset (Fin q)).frontier_biUnion_subset E
    apply measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hfront : frontier (E i) ⊆ (Function.eval i : (Fin q → ℍ) → ℍ) ⁻¹' frontier S :=
      (show Continuous (Function.eval i : (Fin q → ℍ) → ℍ) from continuous_apply i).frontier_preimage_subset S
    apply measure_mono_null hfront
    rw [(he i).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet, hnull]
  · calc
      _ ≤ ∑ i : Fin q, productPositionLaw q (E i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin q, ENNReal.ofReal (m.toReal*K*r) := Finset.sum_le_sum fun i _ => by
        rw [(he i).measure_preimage ho.measurableSet.nullMeasurableSet]; exact hmass
      _ = _ := by simp [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  · intro d x y hxy hne
    obtain ⟨i,hi⟩ : ∃ i, roundedSite d (x i) ≠ roundedSite d (y i) := by
      by_contra! h
      exact hne (funext h)
    exact mem_iUnion.mpr ⟨i,hc d _ _ (hxy i) hi⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverSiteMotionNeighbors.lean
section

/-!
# Uniform fan-in and fan-out at the final site rounding

Fix a segment radius and a denominator. The source point determines one source
site, and the motion sends its neighborhood into a bounded neighborhood of
the image of that site. Conversely, every destination site has a fixed finite
number of inverse images. Lifting its neighborhood to those points bounds
the number of possible source tiles independently of the level and pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped Classical

/-- The surface address at any specified positive level, including noncanonical sums
of depths. -/
noncomputable def addressAt : (d : ℕ) → 0 < d → Surface d → Deck d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => surfaceAddress d

/-- The surface site of an address at any positive level. -/
noncomputable def siteAt : (d : ℕ) → 0 < d → Deck d → Surface d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => deckSite d

/-- Every endpoint is within a fixed distance of its own site, uniformly in the depth. -/
theorem uniform_site_distance : ∃ R ≥ (0:ℝ), ∀ d (x : Surface (d+1)), dist x (roundedSite d x) ≤ R := by
  obtain ⟨R,hR,hb⟩ := dirichlet_bounded 1
  refine ⟨R,hR,?_⟩
  rintro d ⟨x⟩
  let u := Frame.toBaseTile x
  change dist (projectPoint _ x) (projectPoint _ (gammaSL 1 u⁻¹ • I)) ≤ R
  apply (dist_projectPoint_le _ _ _).trans
  rw [← dist_smul (gammaSL 1 u),map_inv,smul_inv_smul]
  exact hb (toBaseTile_mem x).1

private theorem site_distance_all : ∃ R ≥ (0:ℝ), ∀ l (hl : 0 < l) (x : Surface l),
    dist x (siteAt l hl (addressAt l hl x)) ≤ R := by
  obtain ⟨R,hR,h⟩ := uniform_site_distance
  refine ⟨R,hR,?_⟩
  rintro (_|l) hl x
  · omega
  · exact h l x

private theorem rounding_moves_all (r : ℝ) : ∃ M : Finset (gamma 1), ∀ l (hl : 0 < l)
    (x y : Surface l), dist x y ≤ r → ∃ m ∈ M,
      addressAt l hl y = addressAt l hl x * (m : Deck l) := by
  obtain ⟨_,M,_,_,h⟩ := finite_rounding_moves r
  refine ⟨M,?_⟩
  rintro (_|l) hl x y hxy
  · omega
  · exact h l x y hxy

/-- Uniform forward and inverse tile neighborhoods for moving all points within `ρ`
of a source point. The choices cover every possible source and endpoint at once. -/
theorem single_motion_neighbors (ρ : ℝ) (a : ℕ) : ∃ N : ℕ, ∀ d {g : SL} (hg : Clears g a),
    ∃ (forward : Deck (d+2+2*a) → Finset (Deck (d+2)))
      (backward : Deck (d+2) → Finset (Deck (d+2+2*a))),
      (∀ s, (forward s).card ≤ N) ∧ (∀ t, (backward t).card ≤ N) ∧
      ∀ x y : Surface (d+2+2*a), dist x y ≤ ρ →
        let s := addressAt (d+2+2*a) (by omega) x
        let t := addressAt (d+2) (by omega) (surfaceMotion hg (d+2) y)
        t ∈ forward s ∧ s ∈ backward t := by
  classical
  obtain ⟨R,_,hR⟩ := site_distance_all
  obtain ⟨M,hM⟩ := rounding_moves_all (R+ρ)
  let D : ℕ := (7^3)^(2*a)
  refine ⟨D*M.card,?_⟩
  intro d g hg
  let inLevel := d+2+2*a
  let outLevel := d+2
  let f := surfaceMotion hg (d+2)
  let X (t : Deck (d+2)) := {z : Surface (d+2+2*a) // f z = siteAt outLevel (by dsimp [outLevel]; omega) t}
  have hx (t : Deck (d+2)) : Nat.card (X t) = D := surfaceMotion_card hg d _
  let finX (t : Deck (d+2)) : Fintype (X t) := by
    have : Finite (X t) := Nat.finite_of_card_ne_zero ((hx t).trans_ne (by dsimp [D]; positivity))
    exact Fintype.ofFinite _
  let forward (s : Deck (d+2+2*a)) := M.image (fun m : gamma 1 =>
    addressAt outLevel (by dsimp [outLevel]; omega) (f (siteAt inLevel (by dsimp [inLevel]; omega) s)) * (m : Deck (d+2)))
  let backward (t : Deck (d+2)) := (Finset.univ : Finset (X t × ↥M)).image
    (fun p => addressAt inLevel (by dsimp [inLevel]; omega) p.1.val * (p.2.val : Deck (d+2+2*a)))
  refine ⟨forward,backward,?_,?_,?_⟩
  · intro s
    exact card_image_le.trans (Nat.le_mul_of_pos_left _ (by dsimp [D]; positivity))
  · intro t
    have hc : Fintype.card (X t) = D := (Nat.card_eq_fintype_card.symm).trans (hx t)
    exact card_image_le.trans (by simp [hc])
  · intro x y hxy
    dsimp only
    let z := f y
    let S := addressAt inLevel (by dsimp [inLevel]; omega) x
    let T := addressAt outLevel (by dsimp [outLevel]; omega) z
    have hforward : dist (f (siteAt inLevel (by dsimp [inLevel]; omega) S)) z ≤ R+ρ := by
      apply (surfaceMotion_dist_le hg _ _ _).trans
      have hxR := hR inLevel (by dsimp [inLevel]; omega) x
      rw [dist_comm] at hxR
      exact (dist_triangle _ x y).trans (add_le_add hxR hxy)
    obtain ⟨m,hm,e⟩ := hM outLevel (by dsimp [outLevel]; omega) _ _ hforward
    have hback : siteAt outLevel (by dsimp [outLevel]; omega) T ∈ Metric.closedBall (f x) (R+ρ) := by
      have hzR := hR outLevel (by dsimp [outLevel]; omega) z
      rw [dist_comm] at hzR
      have hzX : dist z (f x) ≤ ρ := by
        rw [dist_comm]; exact (surfaceMotion_dist_le hg _ _ _).trans hxy
      exact (dist_triangle _ z _).trans (add_le_add hzR hzX)
    rw [← surfaceMotion_closedBall hg (d+2) x] at hback
    obtain ⟨w,hw,hwf⟩ := hback
    obtain ⟨v,hv,ev⟩ := hM inLevel (by dsimp [inLevel]; omega) w x hw
    exact ⟨mem_image.mpr ⟨m,hm,e.symm⟩,
      mem_image.mpr ⟨(⟨w,hwf⟩,⟨v,hv⟩),mem_univ _,ev.symm⟩⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
private theorem product_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) := by
  classical
  obtain ⟨B,hB⟩ := single_motion_neighbors ρ a
  refine ⟨B^(Fintype.card I),?_⟩
  intro d g hg
  choose f b hf hb hr using fun k => hB d (hg k)
  let src (t : I → Deck (d+2)) := (Fintype.piFinset (fun k => b k (t k))).filter
    fun s => ∀ k, t k ∈ f k (s k)
  refine ⟨src,?_,?_,?_⟩
  · intro t
    apply (card_filter_le _ _).trans
    rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
    exact prod_le_prod fun k _ => hb k _
  · intro s
    apply (card_le_card (t := Fintype.piFinset (fun k => f k (s k))) ?_).trans
    · rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
      exact prod_le_prod fun k _ => hf k _
    · intro t ht
      exact Fintype.mem_piFinset.mpr (mem_filter.mp (mem_filter.mp ht).2).2
  · intro x y hxy
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => (hr k _ _ (hxy k)).2),
      fun k => (hr k _ _ (hxy k)).1⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem finite_product_motion_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a I

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem product_motion_neighbors (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (Fin q → Deck (d+2)) → Finset (Fin q → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : Fin q → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a (Fin q)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverSiteRoundingLoads.lean
section

/-!
# Concentration and retained records after rounding

Each input record has a center and a nonnegative mass. Its copies (the two
endpoints for a charged wire, or a single retained record) lie at bounded
distance from that center. Actual geometric tile neighborhoods bound both
the maximum final tile load and the normalized squared-load concentration.
Dropping the wires that round locally only decreases the endpoint counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

/-- Sum of the masses of records with a given address. -/
noncomputable def tileMass {E T : Type*} [Fintype E] [DecidableEq T]
    (loc : E → T) (mass : E → ℝ) (t : T) : ℝ :=
  ∑ e, if loc e = t then mass e else 0

/-- Concentration norm in the paper, scaled by the square root of the number of tiles. -/
noncomputable def tileConcentration {T : Type*} [Fintype T] (mass : T → ℝ) : ℝ :=
  Real.sqrt (Fintype.card T) * Real.sqrt (Epoch.binEnergy mass)

private theorem tileMass_nonneg {E T : Type*} [Fintype E] [DecidableEq T]
    (loc : E → T) {m : E → ℝ} (hm : ∀ e, 0 ≤ m e) (t : T) : 0 ≤ tileMass loc m t := by
  apply sum_nonneg
  intro e _
  split_ifs <;> simp [hm]

private theorem tileMass_local {E S T : Type*} [Fintype E] [DecidableEq S] [DecidableEq T]
    (src : E → S) (dest : E → T) (m n : E → ℝ) (hm : ∀ e, 0 ≤ m e)
    (hn : ∀ e, n e ≤ m e) (near : T → Finset S) (h : ∀ e, src e ∈ near (dest e)) (t : T) :
    tileMass dest n t ≤ ∑ s ∈ near t, tileMass src m s := by
  simp only [tileMass]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  by_cases he : dest e = t
  · have hs := he ▸ h e
    simpa [he,hs] using hn e
  · simp [he]
    split_ifs <;> simp [hm]

private theorem duplicateMass {W J T : Type*} [Fintype W] [Fintype J] [DecidableEq T]
    (src : W → T) (width : W → ℝ) (s : T) :
    tileMass (fun p : W × J => src p.1) (fun p => width p.1) s =
      (Fintype.card J : ℝ) * tileMass src width s := by
  simp [tileMass, Fintype.sum_prod_type, mul_sum]

/-- Uniform estimates for moving a bounded number of copies of each record. The choice
`J = Bool` gives both ends of every wire. The choice `J = Unit` gives the per-tile
descriptor and expanded-weight bounds for all retained data. -/
theorem rounding_load_bounds (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a)
      {W J : Type*} [Fintype W] [Fintype J] (width : W → ℝ) (charge : W × J → ℝ),
      (∀ w, 0 ≤ width w) → (∀ p, 0 ≤ charge p ∧ charge p ≤ width p.1) →
      ∀ (center : W → Fin q → Surface (d+2+2*a))
        (point : W × J → Fin q → Surface (d+2+2*a)),
        (∀ p k, dist (center p.1 k) (point p k) ≤ ρ) →
        let src (w : W) (k : Fin q) := addressAt (d+2+2*a) (by omega) (center w k)
        let dest (p : W × J) (k : Fin q) := surfaceAddress (d+1) (surfaceMotion (hg k) (d+2) (point p k))
        (∀ M ≥ (0:ℝ), (∀ s, tileMass src width s ≤ M) →
          ∀ t, tileMass dest charge t ≤ (N:ℝ)*Fintype.card J*M) ∧
        tileConcentration (tileMass dest charge) ≤
          (N:ℝ)*Fintype.card J * tileConcentration (tileMass src width) := by
  classical
  obtain ⟨N,hN⟩ := product_motion_neighbors ρ a q
  refine ⟨N,?_⟩
  intro d g hg W J _ _ width charge hw hp center point hdist src dest
  obtain ⟨near,hin,hout,hrel⟩ := hN d g hg
  let old := tileMass src width
  let new := tileMass dest charge
  let c : ℝ := Fintype.card J
  have hl (t) : new t ≤ ∑ s ∈ near t, c * old s := by
    have h := tileMass_local (fun p : W × J => src p.1) dest (fun p => width p.1) charge
      (fun p => hw p.1) (fun p => (hp p).2) near
      (fun p => hrel (center p.1) (point p) (hdist p)) t
    simpa only [duplicateMass,old,c] using h
  have hc : 0 ≤ c := by positivity
  constructor
  · intro M hM hcap t
    calc
      _ ≤ ∑ s ∈ near t, c*old s := hl t
      _ ≤ ∑ _s ∈ near t, c*M := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcap s) hc
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hin t) (mul_nonneg hc hM)
  · have e := Epoch.sum_sq_locality near (fun s => c*old s) new N N
      (tileMass_nonneg dest (fun p => (hp p).1)) hl hin hout
    have he : Epoch.binEnergy new ≤ ((N:ℝ)*c)^2 * Epoch.binEnergy old := by
      simp only [mul_pow, ← mul_sum] at e
      simpa [Epoch.binEnergy, pow_two, mul_assoc, mul_left_comm, mul_comm] using e
    have hs := Real.sqrt_le_sqrt he
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hc)] at hs
    have hcard : Fintype.card (Fin q → Deck (d+2)) ≤ Fintype.card (Fin q → Deck (d+2+2*a)) :=
      Fintype.card_le_of_surjective _ (productReduction_surjective q (by omega))
    have hroot := Real.sqrt_le_sqrt (show (Fintype.card (Fin q → Deck (d+2)) : ℝ) ≤
      Fintype.card (Fin q → Deck (d+2+2*a)) by exact_mod_cast hcard)
    change Real.sqrt _ * Real.sqrt (Epoch.binEnergy new) ≤ (N:ℝ)*c * (Real.sqrt _ * Real.sqrt (Epoch.binEnergy old))
    calc
      _ ≤ Real.sqrt (Fintype.card (Fin q → Deck (d+2+2*a))) * ((N:ℝ)*c * Real.sqrt (Epoch.binEnergy old)) :=
        mul_le_mul hroot hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundInitial.lean
section

/-!
# The site potential and its initial segment realization

The nonlocal site width `B` counts each active wire once. The incidence
histogram counts both ends. The subdivision of the actual input pack turns the
site potential into the two initial bounds used in the shortening recurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Epoch Finset
open scoped Classical

variable {D : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {d : ℕ} {L h : ℝ}
  {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- Total nonlocal charged width of the site pack. -/
noncomputable def nonlocalWidth : ℝ := ∑ e, if s.active e then (p.layout.width e : ℝ) else 0

/-- Incidence concentration at the start and end sites of every active wire. -/
noncomputable def incidenceConcentration : ℝ := tileConcentration s.incidence

/-- The quantity `I = B + λ Xsite` of Lemma 6.1, evaluated on an actual pack. -/
noncomputable def potential (weight : ℝ) : ℝ := s.nonlocalWidth + weight * s.incidenceConcentration

/-- Nonlocal width and incidence concentration are both nonnegative. -/
theorem nonneg_width_concentration : 0 ≤ s.nonlocalWidth ∧ 0 ≤ s.incidenceConcentration := by
  refine ⟨sum_nonneg (fun _ _ => ?_),mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

/-- Initial length and concentration in the precise normalization expected by
`Shortening.exists_shortening_epoch`. Both estimates use the actual geodesic subdivision. -/
theorem initial_for_recurrence (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hweight : 0 < weight)
    (hM : s.potential weight ≤ M) :
    chargedLength (p.layout.subdivide (s.routes h)) (s.physical h) (fun j => s.active j.1) ≤ M*L ∧
    tileConcentration (s.midpointBits hh) ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hw,hx⟩ := s.nonneg_width_concentration
  change s.nonlocalWidth + weight * s.incidenceConcentration ≤ M at hM
  have h1 : s.nonlocalWidth ≤ M := by linarith [mul_nonneg hweight.le hx]
  have h2 : s.incidenceConcentration ≤ M / weight := (le_div_iff₀ hweight).mpr (by linarith)
  constructor
  · apply (s.chargedLength_subdivided hh).trans
    simpa only [nonlocalWidth,mul_comm L] using (mul_le_mul_of_nonneg_right h1 hL)
  have he : tileConcentration (s.midpointBits hh) ≤
      (Fintype.card (Hop I L h) : ℝ)*s.incidenceConcentration := s.initial_midpoint_concentration hh
  exact he.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Subdivision preserves the exact tensor and bounds both modes of the physical record count
with one catalog-dependent constant. -/
theorem initial_tensor_records [Fintype P] [CommSemiring R] (prior payload : p.layout.Site → ℕ) :
    (s.subdivided h).tensor = p.tensor ∧
    ∀ (expanded : Bool) (M : ℕ), (∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (s.origin v) = a) ≤ M) →
      ∀ b, 1 + localRecords (s.subdivided h).layout expanded
        (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => productAddress d (s.physical h v) = b) ≤
        (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*(1+M) := by
  refine ⟨s.tensor_subdivided h,?_⟩
  intro ex M hold b
  have hr := s.localRecords_subdivided_le (h := h) ex prior payload M hold b
  apply (Nat.add_le_add_left hr 1).trans
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundPlacedInitial.lean
section

/-!
# Starting a physical epoch at the actual subdivided site pack

The initial midpoint of each charged subsegment is the projection of its
catalog frame center. Only positive-length segments enter the population
used by the combining step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.CombiningStep BorderVNP.Epoch BorderVNP.Crossing Finset
open scoped Classical

variable {D d : ℕ} {I P : Type} [Fintype I] {R : Type*} [CommSemiring R]
  {bits : P → ℕ} {L h : ℝ} {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- The physical input pack, with its true retained sites and translated catalog midpoints. -/
noncomputable def initialPlacedPack (hh : 0 < h) : PlacedPack D P bits R I d where
  pack := s.subdivided h
  site := s.physical h
  charged e := s.active e.1
  midpoint e := if he : s.active e.1 then productProjection (d+1)
    (translatePoint (s.origin (p.layout.src e.1)) (framedHop hh
      (s.step e.1 he,⟨e.2.val,s.hop_index he e.2⟩)).center)
    else surfaceMidpoint (s.physical h ((s.subdivided h).layout.src e)) (s.physical h ((s.subdivided h).layout.dst e))

private theorem pop_le (hh : 0 < h) (t : I → Deck (d+1)) :
    (testedWidth (s.initialPlacedPack hh).pack.layout.width ((s.initialPlacedPack hh).occupies t) : ℝ) ≤
      s.midpointBits hh t := by
  classical
  let F (e : p.layout.Edge) := if he : s.active e then
    ∑ j : Fin (hopCount L h), if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0 else 0
  have hF : (∑ e, F e) = s.midpointBits hh t := by
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => s.active e = true) F]
    have hn : (∑ e : {e // ¬ s.active e = true}, F e.val) = 0 :=
      sum_eq_zero (fun e _ => by simp [F,e.property])
    rw [hn,add_zero]
    apply sum_congr rfl
    intro e _
    simp [F,e.property]
  rw [← hF]
  unfold testedWidth
  push_cast
  change (∑ x : Σ e, Fin ((s.routes h).interior e + 1), if (s.initialPlacedPack hh).occupies t x then (p.layout.width x.1 : ℝ) else 0) ≤ _
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  by_cases he : s.active e
  · have hn : (s.routes h).interior e + 1 = hopCount L h := by simp [routes,he,hopCount]
    simp only [F,he,reduceDIte]
    rw [← Equiv.sum_comp (finCongr hn) (fun j => if s.segmentAddress hh ⟨e,he⟩ j = t then (p.layout.width e : ℝ) else 0)]
    apply sum_le_sum
    intro j _
    by_cases ho : (s.initialPlacedPack hh).occupies t ⟨e,j⟩
    · have ht := ho.2.2
      change productTileName d (if hh' : s.active e then _ else _) = t at ht
      simp only [he,reduceDIte] at ht
      have haddr : s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t := ht
      change (if (s.initialPlacedPack hh).occupies t ⟨e,j⟩ then (p.layout.width e : ℝ) else 0) ≤
        (if s.segmentAddress hh ⟨e,he⟩ (finCongr hn j) = t then (p.layout.width e : ℝ) else 0)
      simp only [ho,haddr,ite_true,le_refl]
    · simp [ho]
      split_ifs <;> positivity
  · simp only [F,he]
    have hn (j : Fin ((s.routes h).interior e + 1)) : ¬(s.initialPlacedPack hh).occupies t ⟨e,j⟩ :=
      fun hh' => he hh'.1
    simp [hn]

/-- Actual input coordinates for the recurrence. The input tensor is exactly the
site pack tensor. The initial concentration omits any geometrically coincident edge. -/
theorem initial_placed_bounds (hh : 0 < h) (hL : 0 ≤ L) {weight M : ℝ} (hw : 0 < weight)
    (hM : s.potential weight ≤ M) :
    (s.initialPlacedPack hh).pack.tensor = p.tensor ∧ (s.initialPlacedPack hh).length ≤ M*L ∧
    (s.initialPlacedPack hh).concentration ≤ M * (Fintype.card (Hop I L h) / weight) := by
  obtain ⟨hlen,hx⟩ := s.initial_for_recurrence hh hL hw hM
  refine ⟨s.tensor_subdivided h,hlen,le_trans ?_ hx⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact sum_le_sum (fun t _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (s.pop_le hh t) 2)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenProfileCatalog.lean
section

/-!
# Catalogs for the output of an arbitrary actual combining step

Every histogram uses the same bank sites and terminal positions. A moved old
site and an inserted site therefore have relative types in a finite catalog
chosen before the input fan-in or profile multiplicities. The old site case
covers every retained local box, including ends of uncharged cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Epoch Cover Cover.Frame Hecke Set CombiningStep
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {D m : ℕ} {K : Type*} [Field K]

/-- Sites of the common one-copy banks and control spokes, before any histogram is selected. -/
abbrev BankSite (e : PaidIdentity K D m) :=
  Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site

/-- The histogram-independent position of a bank or terminal site. -/
noncomputable def bankPosition (e : PaidIdentity K D m) :
    BankSite e → EuclideanSpace ℝ (Fin D)
  | .inl _ => 0
  | .inr (.inl u) => antipodalPosition u
  | .inr (.inr ⟨a,v⟩) => (e.net a).position v

/-- Every physical profile site occupies its fixed bank position for every count tuple. -/
theorem profile_position (e : PaidIdentity K D m) (j : ℕ) (hist : Fin e.count → ℕ)
    (v : (e.profile j hist).Site) :
    (e.profile j hist).position v = bankPosition e (show BankSite e from v) := by
  change BankSite e at v
  rcases v with _ | _ | ⟨_,_⟩ <;> rfl

/-- A round's finite choices, prepared from the previous catalog. Chart
representatives use lifted base-tile coordinates; their tile address is separate. -/
structure Pattern (I : Type*) [Fintype I] (D : ℕ) where
  /-- Number of whole-pack motions in the finite frame list. -/
  moves : ℕ
  /-- Common congruence depth needed to clear all motion denominators. -/
  depth : ℕ
  /-- Permutation of surface factors for each motion. -/
  perm : Fin moves → Equiv.Perm I
  /-- Frame motion on each factor. -/
  matrix : Fin moves → I → SL
  /-- Each motion uses this fixed low residue window. -/
  clears : ∀ n i, Clears (matrix n i) depth
  /-- Number of relative bin representatives. -/
  bins : ℕ
  /-- Placement of the canonical crossing at a relative representative. -/
  chart : Fin bins → SeedChart I D

/-- Relative sites in every moved copy, obtained from the finite low frame tables. -/
noncomputable def Pattern.movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  h.choose_spec.1.toFinset

/-- The low-window table covers every retained site after every possible deck translation. -/
theorem Pattern.mem_movedSites (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (n : Fin p.moves) (x : HyperbolicHost I) (hx : normalize x ∈ S) (deck : I → gamma 1) :
    normalize (translatePoint deck (motion (p.perm n) (p.matrix n) x)) ∈ p.movedSites S := by
  let h := finite_moved_points p.perm p.matrix p.clears S.finite_toSet
  exact h.choose_spec.1.mem_toFinset.mpr (h.choose_spec.2 n x hx deck)

/-- Relative positions of all retained and inserted sites after one step.
Its parameters contain neither fan-in nor histogram counts. -/
noncomputable def Pattern.nextSites (p : Pattern I D) (e : PaidIdentity K D m) (S : Finset (HyperbolicHost I)) :
    Finset (HyperbolicHost I) :=
  p.movedSites S ∪ Finset.univ.image (fun t : Fin p.bins × BankSite e =>
    normalize ((p.chart t.1).atSite (bankPosition e t.2)))

/-- Prepare all successive relative site catalogs before selecting the fan-in.
The next motion and chart list can be chosen from the current catalog. -/
noncomputable def siteCatalogs (e : PaidIdentity K D m) (initial : Finset (HyperbolicHost I))
    (round : ℕ → Finset (HyperbolicHost I) → Pattern I D) : ℕ → Finset (HyperbolicHost I)
  | 0 => initial
  | n+1 =>
    let s := siteCatalogs e initial round n
    (round n s).nextSites e s

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] [NeZero D]
variable (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (d : ℕ)

/-- The catalog applies to the concrete post-step quotient sites. Retained
old records are moved in their own copy; every joint histogram bank is
installed at the canonical representative of its seed's relative bin. -/
theorem actual_sites (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)
    (copyMotion : p.layout.Site → Fin pat.moves) (oldLift : p.layout.Site → HyperbolicHost I)
    (oldDeck : p.layout.Site → I → gamma 1) (ho : ∀ v, normalize (oldLift v) ∈ initial)
    (hm : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
      (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v))))
    (code : A → Fin pat.bins) (chartEq : ∀ a, g.chart a = pat.chart (code a))
    (deck : A → I → gamma 1)
    (hp : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)) :
    ∀ v : (physical p bin perm e positive q).Site,
      relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial := by
  rintro (v | ⟨a,v⟩)
  · change relative d (g.old v) ∈ _
    erw [hm v,relative_projection]
    exact Finset.mem_union_left _ (pat.mem_movedSites initial _ _ (ho v) _)
  · change relative d (g.project a ((g.chart a).atSite
      ((e.profile (SeedIntervals.blocks p.layout bin perm m a) (q a).val).position v))) ∈ _
    erw [hp,relative_projection,normalize_translate,chartEq,profile_position e _ _ v]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(code a,(v : BankSite e)),Finset.mem_univ _,rfl⟩)

/-- The next segment catalog follows from the finite site list using bounded
relative carries. It represents actual distances even for winding quotient
graphs, by choosing one jointly lifted endpoint pair per charged edge. -/
theorem actual_segments (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (L : ℝ) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
      (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
      (positive : p.layout.Edge → Bool) (d : ℕ)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm),
      (∀ v, relative d (g.postSites p bin perm e positive q v) ∈ pat.nextSites e initial) →
      ∀ c : (physical p bin perm e positive q).Edge,
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      z (N.src c) ≠ z (N.dst c) → dist (z (N.src c)) (z (N.dst c)) ≤ L →
        ∃ s ∈ V, Realizes (z (N.src c)) (z (N.dst c)) s.ends := by
  obtain ⟨V,hV,h⟩ := finite_segments (pat.nextSites e initial).finite_toSet L
  refine ⟨V,hV,?_⟩
  intro P bits A _ p bin perm positive d g q hs c N z hne hlen
  exact h d _ _ (hs (N.src c)) (hs (N.dst c)) hne hlen

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCatalogBounds.lean
section

/-!
# Uniform charged-wire types in the next round

Finite chart templates bound every inserted interior wire. A hook uses its
own old endpoint lift, so its length is bounded by the bin tolerance plus a
template distance. Retained charged wires keep their old length bound.
Consequently the finite catalog of relative segments contains every positive
charged output and has a positive minimum length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Catalog Set
open scoped Classical

namespace AddressPartition

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {A : Type} [Fintype A]
variable {Q : Type*} [PseudoMetricSpace Q]

/-- Every charged wire in the sewn pack is a retained wire, a named hook,
or one of the profile's internal cables. Bounds on these three classes suffice. -/
theorem edge_bound (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (old : N.Site → Q) (sites : ∀ a, (G a).Site → Q) (charged : N.Edge → Bool) {L : ℝ}
    (hret : ∀ c, charged c = true → dist (old (N.src c)) (old (N.dst c)) ≤ L)
    (hhook : ∀ a k, dist (oldEndpoint N (t.part a) old k) (sites a ((G a).attach k)) ≤ L)
    (hint : ∀ a c, dist (sites a ((G a).src c)) (sites a ((G a).dst c)) ≤ L) :
    let out := (N.cut t.selected).sew (t.parallel G)
    let z : out.Site → Q := Sum.elim old (t.parallelSites G sites)
    ∀ c : out.Edge, profileCharges N t.selected (t.parallel G) charged c = true →
      dist (z (out.src c)) (z (out.dst c)) ≤ L := by
  intro out z c hc
  rcases c with k | c | ⟨a,c⟩
  · obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
    change dist (oldEndpoint N t.selected old (t.includePort a u))
      (t.parallelSites G sites ((t.parallel G).attach (t.includePort a u))) ≤ L
    rw [t.attach_include]
    cases u with
    | inl e => exact hhook a (.inl e)
    | inr e => exact hhook a (.inr e)
  · exact hret c.val hc
  · exact hint a c

end AddressPartition

namespace Catalog

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type*} [Fintype I]

/-- The finite catalog's radii are the actual half-lengths of its wires. -/
theorem SegmentType.distance_ends (v : SegmentType I) : dist v.ends.1 v.ends.2 = 2*v.radius := by
  unfold SegmentType.ends
  rw [(shiftTo_isometry v.center).dist_eq, dist_productLine, v.unit, mul_one]
  rw [show -v.radius-v.radius = -(2*v.radius) by ring,abs_neg,abs_of_nonneg (by linarith [v.positive])]

/-- A finite positive segment catalog gives a positive minimum for the next
step's bins, including the case in which there are no charged segments. -/
theorem minimum_length {V : Set (SegmentType I)} (hv : V.Finite) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ d (x y : SurfaceHost I (d+1)) v, v ∈ V → Realizes x y v.ends → μ ≤ dist x y := by
  let s := insert (1 : ℝ) (hv.toFinset.image fun v => 2*v.radius)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hn,?_,?_⟩
  · have h := Finset.min'_mem s hn
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; norm_num
    · obtain ⟨v,_,h⟩ := Finset.mem_image.mp h
      rw [← h]; linarith only [v.positive]
  · intro d x y v h hxy
    obtain ⟨_,_,_,hd⟩ := hxy
    rw [← hd,v.distance_ends]
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (hv.mem_toFinset.mpr h)))

/-- Actual output widths do not affect the uniform geometric length bound.
Old endpoints may live in any quotient admitting the indicated local lifts. -/
theorem uniform_wire_length (e : PaidIdentity K D m) (pat : Pattern I D) (L δ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      {A : Type} [Fintype A] (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
      (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
      (g : CombiningStep.Placement (m := m) p bin perm I Q) (q : CombiningStep.Counts e p bin perm)
      (code : A → Fin pat.bins), (∀ a, g.chart a = pat.chart (code a)) →
      (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ L) →
      (∀ a u, dist (g.lift a u) ((g.chart a).atTerminal ((SeedIntervals.bundle p.layout bin perm m positive a).terminal u)) ≤ δ) →
      ∀ c, CombiningStep.postMask p bin perm e positive q c = true →
        let N := CombiningStep.physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        dist (z (N.src c)) (z (N.dst c)) ≤ R := by
  let inner := fun u : Fin pat.bins × BankSite e => (pat.chart u.1).atSite (bankPosition e u.2)
  let term := fun u : Fin pat.bins × (Fin D × Bool) => (pat.chart u.1).atTerminal u.2
  let window := (range inner) ∪ (range term)
  have hw : window.Finite := (finite_range inner).union (finite_range term)
  obtain ⟨C,hC⟩ := ((hw.prod hw).image (fun z => dist z.1 z.2)).bddAbove
  have bound {x y} (hx : x ∈ window) (hy : y ∈ window) : dist x y ≤ C := hC ⟨(x,y),⟨hx,hy⟩,rfl⟩
  let R := max (max 0 L) (max C (δ+C))
  have hR : 0 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro Q _ P bits A _ p bin perm positive g q code hcharts hret hnear
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := CombiningStep.pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  have hin (a : A) (v : (G a).Site) : up a v ∈ window := by
    left
    exact ⟨(code a,(v : BankSite e)),congrArg₂ SeedChart.atSite (hcharts a).symm
      (profile_position e (j a) (q a).val v).symm⟩
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc
    exact (hret _ hc).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro a k
    rw [← g.projects a k]
    refine (g.nonexpanding a _ _).trans ?_
    let mid := (g.chart a).atTerminal ((b a).terminal k)
    have hmid : mid ∈ window := Or.inr ⟨(code a,(b a).terminal k),
      congrArg (fun c : SeedChart I D => c.atTerminal ((b a).terminal k)) (hcharts a).symm⟩
    have hdist := dist_triangle (g.lift a k) mid (up a ((G a).attach k))
    exact (hdist.trans (add_le_add (hnear _ _) (bound hmid (hin _ _)))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro a c
    exact (g.nonexpanding a _ _).trans ((bound (hin a ((G a).src c)) (hin a ((G a).dst c))).trans
      ((le_max_left _ _).trans (le_max_right _ _)))

end Catalog
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCatalogStep.lean
section

/-!
# Preparing the next shortening round

The site's finite-type data, segment lengths, frames, and minimum positive
length are chosen from the previous catalog and its finite motions and
canonical crossings. They work for every pack size, every deep quotient,
and every histogram, including paths on which earlier selectors are cut.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Cover Epoch CombiningStep Set
open scoped Classical

variable {I : Type*} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]
variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]

/-- Realization of the public finite motion and relative-bin table in a physical
combining step. Each old record and each new seed has its own tile address. -/
structure PublicPlacement (pat : Pattern I D) (initial : Finset (HyperbolicHost I))
    (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (d : ℕ) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) where
  /-- Index of the chosen motion of the copy containing the site. -/
  copyMotion : p.layout.Site → Fin pat.moves
  /-- A lift of the old site in its own copy's tile. -/
  oldLift : p.layout.Site → HyperbolicHost I
  /-- Extra post-motion deck translation of that copy. -/
  oldDeck : p.layout.Site → I → gamma 1
  /-- Every old site's relative position is already catalogued. -/
  oldType : ∀ v, normalize (oldLift v) ∈ initial
  /-- The public motion takes the old lifted site to the displayed quotient position. -/
  moved : ∀ v, g.old v = productProjection (d+1) (translatePoint (oldDeck v)
    (motion (pat.perm (copyMotion v)) (pat.matrix (copyMotion v)) (oldLift v)))
  /-- Relative seed address, after stripping the absolute tile index. -/
  code : A → Fin pat.bins
  /-- The lifted chart is the chart of the prepared relative seed address. -/
  chartEq : ∀ a, g.chart a = pat.chart (code a)
  /-- Absolute tile containing the seed representative. -/
  deck : A → I → gamma 1
  /-- Inserting sites uses exactly the specified deck shift and quotient projection. -/
  projects : ∀ a z, g.project a z = productProjection (d+1) (translatePoint (deck a) z)

/-- The successor catalog and its positive lower length cutoff hold uniformly
through every actual histogram branch. All data in the conclusion are chosen
before the quotient level, fan-in, site records and histogram counts. -/
theorem prepared_step (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (e : PaidIdentity K D m)
    (L h ν : ℝ) (hν : 0 ≤ ν) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ V : Set (SegmentType I), V.Finite ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (d : ℕ)
        (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
        PublicPlacement pat initial p bin perm d g →
        (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ L) →
        g.fits p bin perm positive h ν → ∀ q : Counts e p bin perm,
        let out := physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        (∀ v : out.Site, relative d (z v) ∈ pat.nextSites e initial) ∧
        ∀ c : out.Edge, postMask p bin perm e positive q c = true →
          dist (z (out.src c)) (z (out.dst c)) ≤ R ∧
          (z (out.src c) ≠ z (out.dst c) → μ ≤ dist (z (out.src c)) (z (out.dst c)) ∧
            ∃ v ∈ V, Realizes (z (out.src c)) (z (out.dst c)) v.ends) := by
  obtain ⟨R,hR,wire⟩ := uniform_wire_length e pat L (ν/4*h)
  obtain ⟨V,hV,seg⟩ := finite_segments (pat.nextSites e initial).finite_toSet R
  obtain ⟨μ,hμ,hmin⟩ := minimum_length hV
  refine ⟨R,hR,V,hV,μ,hμ,?_⟩
  intro P bits A _ p bin perm positive d g data oldLen fits q out z
  have sites := actual_sites e p bin perm positive d pat initial g q data.copyMotion data.oldLift
    data.oldDeck data.oldType data.moved data.code data.chartEq data.deck data.projects
  have lengths := wire p bin perm positive g q data.code data.chartEq oldLen (fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_left (fits.1 a).2 (by positivity)))
  refine ⟨sites,?_⟩
  intro c hc
  have hlen := lengths c hc
  refine ⟨hlen,?_⟩
  intro hne
  obtain ⟨v,hv,hxy⟩ := seg d _ _ (sites (out.src c)) (sites (out.dst c)) hne hlen
  exact ⟨hmin d _ _ v hv hxy,v,hv,hxy⟩

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenWireCap.lean
section

/-!
# The small wire-length cap is invariant across shortening rounds

The distance between the spatial chart and the corresponding geodesic at
radius `r` is at most `r` times the tangent norm. Thus the endpoint hook
and each interior cable stay within the old cap `2h` whenever the canonical
half-lengths lie in `[0,h]`. This same scale can be fixed before the epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Catalog CombiningStep
open scoped Classical

variable {I : Type*} [Fintype I]

/-- At every nonnegative radius, the chart-to-geodesic discrepancy costs
at most the radius times the full product tangent norm. -/
theorem product_hook_le_radius {r : ℝ} (hr : 0 ≤ r) (v : PiLp 2 (fun _ : I => ℂ)) :
    dist (productChart (r • v)) (productLine v r) ≤ r * ‖v‖ := by
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hr (norm_nonneg _)), host_dist_sq, mul_pow,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  have hi : 0 ≤ r * ‖v i‖ := mul_nonneg hr (norm_nonneg _)
  have hpt : (r * ‖v i‖) • unitDirection (v i) = r • v i := by
    rw [mul_smul, norm_smul_unitDirection]
  change dist (tangentChart (r • v i)) (tangentLine (unitDirection (v i)) (r * ‖v i‖)) ≤ _
  rw [← hpt,tangentChart_hook _ (unitDirection_norm _) hi]
  exact sub_le_self _ (Real.arsinh_nonneg_iff.mpr hi)

variable {D : ℕ}

/-- Two sites in the Euclidean unit ball install at distance at most one
full original segment length. -/
theorem SeedChart.atSite_dist (c : SeedChart I D) (hr : 0 ≤ c.radius)
    {u v : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    dist (c.atSite u) (c.atSite v) ≤ 2*c.radius := by
  unfold atSite
  rw [(shiftTo_isometry c.center).dist_eq]
  refine (productChart_dist_le _ _).trans ?_
  rw [dist_smul₀,c.axes.isometry.dist_eq,Real.norm_eq_abs,abs_of_nonneg hr]
  have hlen : dist u v ≤ 2 := (dist_le_norm_add_norm _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left hlen hr).trans_eq (mul_comm _ _)

/-- Bound the discrepancy at an actual physical terminal. -/
theorem SeedChart.atTerminal_dist (c : SeedChart I D) (hr : 0 ≤ c.radius) (u : Fin D × Bool) :
    dist (c.atTerminal u) (c.atSite (antipodalPosition u)) ≤ c.radius := by
  unfold atTerminal atSite
  rw [(shiftTo_isometry c.center).dist_eq,dist_comm]
  refine (product_hook_le_radius hr _).trans (mul_le_of_le_one_right hr ?_)
  rw [c.axes.norm_map]
  rcases u with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}
variable {A : Type} [Fintype A] {Q : Type*} [PseudoMetricSpace Q]

/-- A single cap `2h` is preserved by every actual joint histogram. The
endpoint tolerance can always be narrowed to `min ν 1`, in which case the
hypothesis `η ≤ 4` holds independently of the paid identity. -/
theorem preserved_wire_cap (e : PaidIdentity K D m) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {η h : ℝ} (hη : η ≤ 4)
    (fits : g.fits p bin perm positive h η)
    (hret : ∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ 2*h)
    (q : Counts e p bin perm) :
    ∀ c : (physical p bin perm e positive q).Edge, postMask p bin perm e positive q c = true →
      let N := physical p bin perm e positive q
      let z := g.postSites p bin perm e positive q
      dist (z (N.src c)) (z (N.dst c)) ≤ 2*h := by
  let t := SeedIntervals.partition p.layout bin perm m
  let b := SeedIntervals.bundle p.layout bin perm m positive
  let j := SeedIntervals.blocks p.layout bin perm m
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  let up := fun a v => (g.chart a).atSite ((G a).position v)
  let down := fun a v => g.project a (up a v)
  apply t.edge_bound G g.old down (fun c => (bin c.1).isSome)
  · intro c hc; exact hret _ hc
  · intro a u
    rw [← g.projects a u]
    refine (g.nonexpanding a _ _).trans ?_
    let c := g.chart a
    have hterm : (G a).position ((G a).attach u) = antipodalPosition ((b a).terminal u) :=
      e.profile_placedAt (j a) (q a).val ((b a).terminal u)
    change dist (g.lift a u) (c.atSite ((G a).position ((G a).attach u))) ≤ 2*h
    rw [hterm]
    have hnear := fits.2 a u
    have hh := c.atTerminal_dist (fits.1 a).1 ((b a).terminal u)
    have hfrac : (η/4) * c.radius ≤ c.radius :=
      mul_le_of_le_one_left (fits.1 a).1 (by linarith)
    exact (dist_triangle _ (c.atTerminal ((b a).terminal u)) _).trans
      ((add_le_add (hnear.trans hfrac) hh).trans (by linarith only [(fits.1 a).2]))
  · intro a x
    refine (g.nonexpanding a _ _).trans ?_
    exact ((g.chart a).atSite_dist (fits.1 a).1 ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x))).trans
      (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num))

omit [Field K] [Fintype A] in
/-- Tightening the bin and hook tolerances preserves all conditions for the
original savings. -/
theorem CombiningStep.Placement.fits_mono (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I Q) {h h' ν ν' : ℝ}
    (hh : h ≤ h') (hν : ν ≤ ν') (fits : g.fits p bin perm positive h ν) :
    g.fits p bin perm positive h' ν' :=
  ⟨fun a => ⟨(fits.1 a).1, (fits.1 a).2.trans hh⟩, fun a u =>
    (fits.2 a u).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hν (by norm_num))
      (fits.1 a).1)⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCatalogFixed.lean
section

/-!
# A successor catalog at the fixed epoch cap

A charged input segment of length at most twice the chart scale produces
only charged segments obeying that very same cap. The finite successor
catalog and its positive minimum are selected uniformly at the fixed cap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Catalog

open Crossing Cover Epoch CombiningStep Set
open scoped Classical

variable {I : Type*} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]

/-- The successor catalog and its positive lower length cutoff hold uniformly
through every actual histogram branch. All data in the conclusion are chosen
before the quotient level, fan-in, site records and histogram counts. -/
theorem prepared_step_preserving_cap (pat : Pattern I D) (initial : Finset (HyperbolicHost I)) (e : PaidIdentity K D m)
    (h ν : ℝ) (hν : ν ≤ 4) :
    ∃ V : Set (SegmentType I), V.Finite ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A]
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (d : ℕ)
        (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
        PublicPlacement pat initial p bin perm d g →
        (∀ c, (bin c).isSome = true → dist (g.old (p.layout.src c)) (g.old (p.layout.dst c)) ≤ 2*h) →
        g.fits p bin perm positive h ν → ∀ q : Counts e p bin perm,
        let out := physical p bin perm e positive q
        let z := g.postSites p bin perm e positive q
        (∀ v : out.Site, relative d (z v) ∈ pat.nextSites e initial) ∧
        ∀ c : out.Edge, postMask p bin perm e positive q c = true →
          dist (z (out.src c)) (z (out.dst c)) ≤ 2*h ∧
          (z (out.src c) ≠ z (out.dst c) → μ ≤ dist (z (out.src c)) (z (out.dst c)) ∧
            ∃ v ∈ V, Realizes (z (out.src c)) (z (out.dst c)) v.ends) := by
  obtain ⟨V,hV,seg⟩ := finite_segments (pat.nextSites e initial).finite_toSet (2*h)
  obtain ⟨μ,hμ,hmin⟩ := minimum_length hV
  refine ⟨V,hV,μ,hμ,?_⟩
  intro P bits A _ p bin perm positive d g data oldLen fits q out z
  have sites := actual_sites e p bin perm positive d pat initial g q data.copyMotion data.oldLift
    data.oldDeck data.oldType data.moved data.code data.chartEq data.deck data.projects
  have lengths := preserved_wire_cap e p bin perm positive g hν fits oldLen q
  refine ⟨sites,?_⟩
  intro c hc
  have hlen := lengths c hc
  refine ⟨hlen,?_⟩
  intro hne
  obtain ⟨v,hv,hxy⟩ := seg d _ _ (sites (out.src c)) (sites (out.dst c)) hne hlen
  exact ⟨hmin d _ _ v hv hxy,v,hv,hxy⟩

end Shortening.Catalog

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSpecializedStep.lean
section

/-! # Tagged tables after specialization on fixed reference-field geometry

The selected bin, seed orientations, interval order and profile indices are
those already chosen by the geometric step over the reference field. The
finite-field entries are then read at their true positions in the joint
gadget table. This lets the geometric constants precede the prime used by
the diagonal argument in characteristic zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k l next exp : ℕ} [NeZero D] {P I B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type*} [Fintype Team] [Fintype Param]
    [Field K] [Field E] (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) {child : Fin k → PlacedPack D P bits K I l}
    (step : PlacedStep m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)

/-- Apply the specialized profile identity at exactly the chosen public move.
The temporary scalar tables only fix the type of the geometry. The actual
private tags and original power words are supplied by `input`. -/
noncomputable def specializedOutput (q : step.Index e) :
    Tracked (Fin k × Team) Param Gadget exp (step.result e q).pack.layout :=
  output (e.specialize y hy) pos (step.retable fun _ _ _ _ => (0:E)) input q

/-- Over the selected scalar field, the reference-field histograms expand
the product exactly, including all choices whose weight specializes to zero. -/
theorem sum_specializedOutput (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : step.Index e, ((specializedOutput e y hy pos step input q).valued values).tensor x :=
  sum_output (e.specialize y hy) pos (step.retable fun _ _ _ _ => (0:E)) input values lookup x

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSpecializedHistory.lean
section

/-! # Exact finite-field expansion over fixed reference-field histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance specializedReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Reuse the actual successor storage bijection from the reference program
after applying its joint profile with the specialized crossing tables. -/
noncomputable def specializedMove :
    PublicTransition F.system (fun n a => (view n a).pack.layout) Team Param Gadget exp :=
  fun n hn c tags q =>
    (save ⟨n,hn⟩ c q).tracked (Tracked.specializedOutput e y hy pos (F.step ⟨n,hn⟩ c) tags q)

/-- All local sums are exact on the very same saved layouts and histograms. -/
theorem specializedMove_exact (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) :
    PublicTransition.Exact F.system (fun n a => (view n a).pack.layout)
      (specializedMove (Team := Team) (Param := Param) (exp := exp) F save y hy pos) values := by
  intro n hn c tags x
  let i : Fin steps := ⟨n,hn⟩
  refine (Tracked.sum_specializedOutput e y hy pos (F.step i c) tags values lookup x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i c q)
    (Tracked.specializedOutput e y hy pos (F.step i c) tags q) values x).symm)
  exact congrArg (@Fintype.elems ((F.step i c).Index e)) (Subsingleton.elim _ _)

/-- The tagged table for a complete history selected over the reference field. -/
noncomputable def specializedReplay (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) :
    Tracked (Port k Team n) Param Gadget exp (view n (state F n hn a q)).pack.layout :=
  publicReplay F.system _ (specializedMove F save y hy pos) n hn a t q

/-- Specialization may be chosen after the public program. The reference-field
geometric estimates and the finite-field tensor identity have identical
indices and preserve every private assignment and original power word. -/
theorem sum_specializedReplay (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (fun a => (view 0 a).pack.layout) values n a t x =
      ∑ q, ((specializedReplay F save y hy pos n hn a t q).valued values).tensor x :=
  sum_publicReplay F.system _ _ values (specializedMove_exact F save y hy pos values lookup) n hn a t x

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPayloadBound.lean
section

/-! # Scalar occurrence counts carried by the physical box records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped BigOperators Classical

variable {D : ℕ} {P Param Gadget : Type*} {bits : P → ℕ} {N M : Network D P bits}

/-- The physical expanded payload at this box accounts for every scalar
occurrence at any assignment of its local wires and external inputs. -/
def PayloadBound (tags : N.Tables (Entry Param Gadget)) (payload : N.Site → ℕ) : Prop :=
  ∀ v z x g, (counters (tags v z x)).2 g ≤ payload v

/-- Moving a box and its payload through the same actual storage bijection
preserves the occurrence bound for all local choices. -/
theorem PayloadBound.stored {tags : N.Tables (Entry Param Gadget)} {payload : N.Site → ℕ}
    (h : PayloadBound tags payload) (save : Storage N M) :
    PayloadBound (save.tables tags) (payload ∘ save.site.symm) := fun v _ _ g => h (save.site.symm v) _ _ g

/-- A tag table with no scalar entries fits the zero initial scalar payload. -/
theorem PayloadBound.of_zero (tags : N.Tables (Entry Param Gadget))
    (h : ∀ v z x, (counters (tags v z x)).2 = 0) : PayloadBound tags (fun _ => 0) := by
  intro v z x g
  rw [h]
  rfl

namespace PowerWords

variable {b : ℕ} {Team Extra : Type*} [Fintype Team] [Fintype Param] [Fintype Extra]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N) (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- Summing the owners' scalar subtotals counts every host box and each
additional cube site once, for any selector-dependent assignment of owners. -/
theorem counts_le_payload {payload : N.Site → ℕ} (h : PayloadBound tags payload)
    (single : ∀ i g, (counters (extra i)).2 g ≤ 1) (g : Gadget) :
    (∑ t, (words.localTally edges ports extra owner).counts t g) ≤
      (∑ v, payload v) + Fintype.card Extra := by
  let val := fun i : N.Site ⊕ Extra =>
    (counters (i.elim (fun v => tags v (edges v) (ports v)) extra)).2 g
  change (∑ t, ∑ i : {i : N.Site ⊕ Extra // owner i = t}, val i.val) ≤ _
  rw [Fintype.sum_fiberwise owner val,Fintype.sum_sum_type]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun v _ => h v _ _ g
  · change (∑ i : Extra, (counters (extra i)).2 g) ≤ Fintype.card Extra
    calc
      _ ≤ ∑ _ : Extra, (1 : ℕ) := Finset.sum_le_sum fun i _ => single i g
      _ = _ := by simp

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end
